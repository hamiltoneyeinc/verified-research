#!/usr/bin/env python3
"""ramsey_v2.py -- independent blind verifier (V2) for Ramsey lower-bound witnesses.

Two-color witness for R(s, t) >= n + 1   (s >= 2, t >= 2, n >= 1)
    n x n symmetric 0/1 matrix, zero diagonal. '1' = red edge, off-diagonal '0' =
    blue edge. Valid iff the red graph has no K_s and the blue graph (complement)
    has no K_t. When t > n the blue check is vacuous (no K_t can exist).

Multicolor witness for R(r_0, ..., r_{c-1}) >= n + 1
    n x n symmetric matrix, diagonal in {'.', '-', '0'}, every off-diagonal entry a
    color in {0, ..., c-1}. Each color class k is checked by the same exact
    two-color checker with (s, t) = (r_k, n + 1).

Input formats
    two-color : text matrix (n lines of n '0'/'1' characters; trailing whitespace
                ignored), JSON {"n", "s", "t", "matrix": [...]}, graph6 (.g6).
    multicolor: text matrix (one character per cell, or cells separated by
                whitespace/commas), JSON {"matrix": [...], optional "n", "targets"}.

Exactness
    Every clique search is exhaustive over all n vertices (no sampling, no
    heuristic cut-off). Find mode prunes only with two exact rules:
      1. size  : a candidate set with fewer than `need` vertices holds no
                 `need`-clique;
      2. colors: the candidate set is split greedily into independent sets. A
                 `need`-clique puts its vertices in `need` different sets, so it
                 has a vertex outside the first need-1 sets; only those vertices
                 are branched on (Tomita MCQ / San Segundo BBMC rule). The
                 re-coloring step (BBMCR) only moves vertices between independent
                 sets, so the rule stays exact.
    --exact-count uses plain forward-ordered bitset recursion with rule 1 only and
    cross-checks (count > 0) against the find-mode result.
    Every witness is re-checked against the raw input matrix before output.
    Witnesses are 0-based vertex indices, sorted ascending.

CLI
    ramsey_v2.py --self-test
    ramsey_v2.py --verify PATH --s S --t T [--n N] [--exact-count] [--format F]
    ramsey_v2.py --verify-multicolor PATH --targets r0,r1,... [--n N] [--exact-count]

Exit codes
    0  valid (with --exact-count: structurally valid); --self-test: all controls pass
    1  invalid witness, structural failure, or failed self-test control
    2  usage error or unreadable input
    3  internal consistency failure (the verifier never passes in this case)
"""

import argparse
import itertools
import json
import os
import random
import re
import sys
import tempfile
import time

VERSION = "ramsey_v2/1.0"
_RECOLOR_MIN_NEED = 4
_DIAG_TOKENS = frozenset((".", "-", "0"))
_SEP_RE = re.compile(r"[\s,]")
_SPLIT_RE = re.compile(r"[\s,]+")
_DIGITS_RE = re.compile(r"[0-9]+")


class UsageError(Exception):
    """Bad command-line parameters."""


class StructuralError(Exception):
    """Malformed or structurally invalid witness input."""


class InternalError(Exception):
    """A self-consistency check inside the verifier failed."""


def _is_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def _ensure_recursion(depth):
    want = depth + 200
    if sys.getrecursionlimit() < want:
        sys.setrecursionlimit(want)


# ---------------------------------------------------------------------------
# Exact clique engine (Python int bitsets)
# ---------------------------------------------------------------------------

def _smallest_last(adj, n):
    """Smallest-last (degeneracy) removal sequence of the vertices."""
    deg = [x.bit_count() for x in adj]
    alive = [True] * n
    alive_mask = (1 << n) - 1
    seq = []
    for _ in range(n):
        best = -1
        best_deg = n + 1
        for v in range(n):
            if alive[v] and deg[v] < best_deg:
                best_deg = deg[v]
                best = v
        seq.append(best)
        alive[best] = False
        alive_mask ^= 1 << best
        x = adj[best] & alive_mask
        while x:
            lsb = x & -x
            deg[lsb.bit_length() - 1] -= 1
            x ^= lsb
    return seq


def _relabel(adj, order):
    """Adjacency bitsets after renaming vertex order[i] to i."""
    pos = [0] * len(order)
    for i, v in enumerate(order):
        pos[v] = i
    out = []
    for v in order:
        x = adj[v]
        m = 0
        while x:
            lsb = x & -x
            m |= 1 << pos[lsb.bit_length() - 1]
            x ^= lsb
        out.append(m)
    return out


def _complement(adj, n):
    full = (1 << n) - 1
    return [full ^ adj[i] ^ (1 << i) for i in range(n)]


def find_clique(adj, n, k):
    """Return a sorted k-clique (0-based vertices) of the graph, or None.

    Exhaustive and exact over all n vertices. adj[v] is the neighbour bitmask of
    v (symmetric, no self-loops)."""
    if k <= 0:
        return []
    if k > n:
        return None
    if k == 1:
        return [0]
    _ensure_recursion(k)
    order = _smallest_last(adj, n)[::-1]
    A = _relabel(adj, order)
    full = (1 << n) - 1
    NA = [full ^ A[i] ^ (1 << i) for i in range(n)]
    stack = []
    recolor_min = _RECOLOR_MIN_NEED

    def expand(P, need):
        # Precondition: need >= 3 and P.bit_count() >= need.
        U = P
        hi = []
        if need >= recolor_min:
            km1 = need - 1
            classes = []
            while U:
                Q = U
                C = 0
                while Q:
                    lsb = Q & -Q
                    U ^= lsb
                    C |= lsb
                    Q &= NA[lsb.bit_length() - 1]
                classes.append(C)
                if len(classes) == km1:
                    break
            if not U:
                return False  # P is (need-1)-colourable: no need-clique
            # Re-colouring: try to move leftover vertices into the first need-1
            # independent sets (each move keeps every set independent).
            R = U
            while R:
                lsb = R & -R
                R ^= lsb
                Av = A[lsb.bit_length() - 1]
                for k1 in range(km1):
                    X = classes[k1] & Av
                    if not X:
                        classes[k1] |= lsb
                        U ^= lsb
                        break
                    if X & (X - 1):
                        continue
                    Aw = A[X.bit_length() - 1]
                    moved = False
                    for k2 in range(km1):
                        if k2 != k1 and not (classes[k2] & Aw):
                            classes[k2] |= X
                            classes[k1] ^= X | lsb
                            U ^= lsb
                            moved = True
                            break
                    if moved:
                        break
            while U:
                Q = U
                while Q:
                    lsb = Q & -Q
                    U ^= lsb
                    v = lsb.bit_length() - 1
                    Q &= NA[v]
                    hi.append(v)
        else:
            color = 0
            while U:
                color += 1
                Q = U
                if color < need:
                    while Q:
                        lsb = Q & -Q
                        U ^= lsb
                        Q &= NA[lsb.bit_length() - 1]
                else:
                    while Q:
                        lsb = Q & -Q
                        U ^= lsb
                        v = lsb.bit_length() - 1
                        Q &= NA[v]
                        hi.append(v)
            if not hi:
                return False
        need1 = need - 1
        for idx in range(len(hi) - 1, -1, -1):
            v = hi[idx]
            NP = P & A[v]
            if NP.bit_count() >= need1:
                if need1 == 2:
                    Q = NP
                    while Q:
                        lsb = Q & -Q
                        Q ^= lsb
                        u = lsb.bit_length() - 1
                        X = A[u] & Q
                        if X:
                            stack.extend((v, u, (X & -X).bit_length() - 1))
                            return True
                else:
                    stack.append(v)
                    if expand(NP, need1):
                        return True
                    stack.pop()
            P ^= 1 << v
        return False

    if k == 2:
        Q = full
        while Q:
            lsb = Q & -Q
            Q ^= lsb
            v = lsb.bit_length() - 1
            X = A[v] & Q
            if X:
                return sorted((order[v], order[(X & -X).bit_length() - 1]))
        return None
    if expand(full, k):
        return sorted(order[v] for v in stack)
    return None


def count_cliques(adj, n, k):
    """Exact number of k-cliques: forward-ordered bitset recursion, size bound only."""
    if k <= 0:
        return 1
    if k > n:
        return 0
    if k == 1:
        return n
    _ensure_recursion(k)
    A = _relabel(adj, _smallest_last(adj, n))

    def rec(P, need):
        total = 0
        if need == 2:
            while P:
                lsb = P & -P
                P ^= lsb
                total += (A[lsb.bit_length() - 1] & P).bit_count()
            return total
        need1 = need - 1
        while P.bit_count() >= need:
            lsb = P & -P
            P ^= lsb
            NP = A[lsb.bit_length() - 1] & P
            if NP.bit_count() >= need1:
                total += rec(NP, need1)
        return total

    return rec((1 << n) - 1, k)


def _is_clique(adj, w, k, n):
    if not isinstance(w, list) or len(w) != k:
        return False
    if any((not _is_int(v)) or v < 0 or v >= n for v in w):
        return False
    if any(w[i] >= w[i + 1] for i in range(k - 1)):
        return False
    return all((adj[a] >> b) & 1 for a, b in itertools.combinations(w, 2))


def analyze_two_color(red_adj, n, s, t, exact_count=False):
    """Exact two-color check on bitsets: red must avoid K_s, blue must avoid K_t."""
    red_edges = sum(x.bit_count() for x in red_adj) // 2
    red_w = find_clique(red_adj, n, s)
    if red_w is not None and not _is_clique(red_adj, red_w, s, n):
        raise InternalError("red witness failed the bitset re-check")
    blue_adj = None
    blue_w = None
    if t <= n:
        blue_adj = _complement(red_adj, n)
        blue_w = find_clique(blue_adj, n, t)
        if blue_w is not None and not _is_clique(blue_adj, blue_w, t, n):
            raise InternalError("blue witness failed the bitset re-check")
    red_count = None
    blue_count = None
    if exact_count:
        red_count = count_cliques(red_adj, n, s)
        blue_count = count_cliques(blue_adj, n, t) if blue_adj is not None else 0
        if (red_count > 0) != (red_w is not None):
            raise InternalError("red: exact count and witness search disagree")
        if (blue_count > 0) != (blue_w is not None):
            raise InternalError("blue: exact count and witness search disagree")
    has_red = red_w is not None
    has_blue = blue_w is not None
    return {
        "valid": not (has_red or has_blue),
        "n": n,
        "s": s,
        "t": t,
        "red_edges": red_edges,
        "has_red_ks": has_red,
        "has_blue_kt": has_blue,
        "red_witness": red_w,
        "blue_witness": blue_w,
        "red_count": red_count,
        "blue_count": blue_count,
    }


# ---------------------------------------------------------------------------
# Input parsing: two-color
# ---------------------------------------------------------------------------

def _read_text(path):
    with open(path, "rb") as fh:
        data = fh.read()
    try:
        return data.decode("utf-8-sig")
    except UnicodeDecodeError as exc:
        raise StructuralError(f"input is not UTF-8 text: {exc}") from None


def _decode_graph6(text):
    s = text.strip()
    if s.startswith(">>graph6<<"):
        s = s[len(">>graph6<<"):]
    if not s:
        raise StructuralError("empty graph6 input")
    if any(ch.isspace() for ch in s):
        raise StructuralError("graph6 input must hold exactly one graph on one line")
    if s[0] in ":;&":
        raise StructuralError("sparse6/incremental/digraph6 input is not supported; expected graph6")
    vals = []
    for pos, ch in enumerate(s):
        o = ord(ch)
        if o < 63 or o > 126:
            raise StructuralError(f"invalid graph6 character {ch!r} at offset {pos}")
        vals.append(o - 63)
    if vals[0] < 63:
        n, p = vals[0], 1
    elif len(vals) >= 4 and vals[1] < 63:
        n, p = (vals[1] << 12) | (vals[2] << 6) | vals[3], 4
    elif len(vals) >= 8 and vals[1] == 63:
        n = 0
        for x in vals[2:8]:
            n = (n << 6) | x
        p = 8
    else:
        raise StructuralError("truncated graph6 size header")
    nbits = n * (n - 1) // 2
    nbytes = (nbits + 5) // 6
    body = vals[p:]
    if len(body) != nbytes:
        raise StructuralError(
            f"graph6 length mismatch: n={n} needs {nbytes} data characters, found {len(body)}")
    bitstr = "".join(format(x, "06b") for x in body)
    if "1" in bitstr[nbits:]:
        raise StructuralError("graph6 padding bits must be zero")
    m = [["0"] * n for _ in range(n)]
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bitstr[k] == "1":
                m[i][j] = "1"
                m[j][i] = "1"
            k += 1
    return ["".join(r) for r in m]


def _encode_graph6(rows):
    n = len(rows)
    if n <= 62:
        head = [n]
    elif n <= 258047:
        head = [63, (n >> 12) & 63, (n >> 6) & 63, n & 63]
    else:
        head = [63, 63] + [(n >> (6 * (5 - i))) & 63 for i in range(6)]
    bits = "".join(rows[i][j] for j in range(1, n) for i in range(j))
    bits += "0" * ((-len(bits)) % 6)
    body = [int(bits[q:q + 6], 2) for q in range(0, len(bits), 6)]
    return "".join(chr(x + 63) for x in head + body)


def _detect_binary_format(text, path, fmt):
    if fmt != "auto":
        return fmt
    ext = os.path.splitext(path)[1].lower() if path else ""
    if ext == ".json":
        return "json"
    if ext in (".g6", ".graph6"):
        return "g6"
    st = text.strip()
    if st.startswith("{"):
        return "json"
    if st.startswith(">>graph6<<"):
        return "g6"
    lines = [ln for ln in st.splitlines() if ln.strip()]
    if len(lines) == 1 and not set(lines[0].strip()) <= {"0", "1"}:
        return "g6"
    return "matrix"


def _cell01(x, i, j):
    if isinstance(x, str) and x in ("0", "1"):
        return x
    if _is_int(x) and x in (0, 1):
        return str(x)
    raise StructuralError(f"matrix entry ({i},{j}) must be 0 or 1, got {x!r}")


def _load_binary(text, path, fmt):
    used = _detect_binary_format(text, path, fmt)
    meta = {}
    if used == "json":
        try:
            obj = json.loads(text)
        except json.JSONDecodeError as exc:
            raise StructuralError(f"invalid JSON: {exc}") from None
        if not isinstance(obj, dict) or not isinstance(obj.get("matrix"), list):
            raise StructuralError('JSON input must be an object with a "matrix" list')
        rows = []
        for i, r in enumerate(obj["matrix"]):
            if isinstance(r, str):
                rows.append(r)
            elif isinstance(r, list):
                rows.append("".join(_cell01(x, i, j) for j, x in enumerate(r)))
            else:
                raise StructuralError(f"matrix row {i} must be a string or a list")
        for key in ("n", "s", "t"):
            v = obj.get(key)
            if v is not None:
                if not _is_int(v):
                    raise StructuralError(f'JSON "{key}" must be an integer')
                meta[key] = v
    elif used == "g6":
        rows = _decode_graph6(text)
    else:
        rows = [ln.rstrip() for ln in text.splitlines()]
        rows = [ln for ln in rows if ln]
    return rows, meta, used


def _validate_binary_rows(rows):
    n = len(rows)
    if n == 0:
        raise StructuralError("empty matrix (n must be >= 1)")
    for i, row in enumerate(rows):
        if not isinstance(row, str):
            raise StructuralError(f"row {i} is not a string")
        if len(row) != n:
            raise StructuralError(f"row {i} has length {len(row)}, expected {n} (matrix must be n x n)")
        if row.count("0") + row.count("1") != n:
            j = next(j for j, ch in enumerate(row) if ch not in ("0", "1"))
            raise StructuralError(f"row {i} column {j}: invalid character {row[j]!r} (only '0' and '1' allowed)")
        if row[i] != "0":
            raise StructuralError(f"nonzero diagonal at ({i},{i})")
    cols = ["".join(c) for c in zip(*rows)]
    if cols != rows:
        for i in range(n):
            if rows[i] != cols[i]:
                j = next(j for j in range(n) if rows[i][j] != cols[i][j])
                a, b = (i, j) if i < j else (j, i)
                raise StructuralError(
                    f"asymmetric matrix: A[{a}][{b}]={rows[a][b]!r} but A[{b}][{a}]={rows[b][a]!r}")
    return n


def _rows_to_adj(rows):
    return [int(r[::-1], 2) for r in rows]


def _rows_clique_ok(rows, w, k, want):
    if w is None or not isinstance(w, list) or len(w) != k:
        return False
    n = len(rows)
    if any((not _is_int(v)) or v < 0 or v >= n for v in w):
        return False
    if w != sorted(set(w)):
        return False
    return all(rows[a][b] == want and rows[b][a] == want for a, b in itertools.combinations(w, 2))


def _two_color_core(rows, s, t, exact_count=False):
    n = _validate_binary_rows(rows)
    a = analyze_two_color(_rows_to_adj(rows), n, s, t, exact_count)
    if a["red_witness"] is not None and not _rows_clique_ok(rows, a["red_witness"], s, "1"):
        raise InternalError("red witness failed the raw-matrix re-check")
    if a["blue_witness"] is not None and not _rows_clique_ok(rows, a["blue_witness"], t, "0"):
        raise InternalError("blue witness failed the raw-matrix re-check")
    return a


def _merge_param(name, cli, file_val):
    if cli is None:
        return file_val
    if file_val is not None and file_val != cli:
        raise StructuralError(f'--{name} {cli} disagrees with JSON "{name}" = {file_val}')
    return cli


def run_verify(path, s=None, t=None, n_expected=None, exact_count=False, fmt="auto"):
    t0 = time.perf_counter()
    res = {
        "valid": False, "n": None, "s": s, "t": t, "red_edges": None,
        "has_red_ks": None, "has_blue_kt": None, "red_witness": None,
        "blue_witness": None, "red_count": None, "blue_count": None,
        "elapsed_sec": 0.0,
        "mode": "exact-count" if exact_count else "verify",
        "structurally_valid": False, "format": None, "path": path,
        "indexing": "0-based", "verifier": VERSION, "error": None,
    }
    code = 1
    try:
        text = _read_text(path)
        rows, meta, used = _load_binary(text, path, fmt)
        res["format"] = used
        res["n"] = len(rows)
        s_eff = _merge_param("s", s, meta.get("s"))
        t_eff = _merge_param("t", t, meta.get("t"))
        res["s"], res["t"] = s_eff, t_eff
        if s_eff is None or t_eff is None:
            raise UsageError('--s and --t are required (or give "s" and "t" in the JSON file)')
        if s_eff < 2 or t_eff < 2:
            raise UsageError("s and t must both be >= 2")
        n = _validate_binary_rows(rows)
        if meta.get("n") is not None and meta["n"] != n:
            raise StructuralError(f'JSON "n" = {meta["n"]} but the matrix has {n} rows')
        if n_expected is not None and n_expected != n:
            raise StructuralError(f"--n {n_expected} but the matrix has {n} vertices")
        res["structurally_valid"] = True
        res.update(_two_color_core(rows, s_eff, t_eff, exact_count))
        code = 0 if (exact_count or res["valid"]) else 1
    except UsageError as exc:
        res["error"] = f"usage: {exc}"
        code = 2
    except OSError as exc:
        res["error"] = f"cannot read input: {exc}"
        code = 2
    except StructuralError as exc:
        res["structurally_valid"] = False
        res["valid"] = False
        res["error"] = f"structural: {exc}"
        code = 1
    except InternalError as exc:
        res["valid"] = False
        res["error"] = f"internal consistency failure: {exc}"
        code = 3
    except Exception as exc:  # any crash is reported, never a pass
        res["valid"] = False
        res["error"] = f"internal error: {type(exc).__name__}: {exc}"
        code = 3
    res["elapsed_sec"] = round(time.perf_counter() - t0, 6)
    return res, code


# ---------------------------------------------------------------------------
# Input parsing: multicolor
# ---------------------------------------------------------------------------

def _tokenize_row(line):
    s = line.rstrip()
    if _SEP_RE.search(s):
        s = s.strip(" \t\r\n\f\v,")
        return _SPLIT_RE.split(s) if s else []
    return list(s)


def _mc_token(x, i, j):
    if _is_int(x):
        return str(x)
    if isinstance(x, str):
        return x.strip()
    raise StructuralError(f"matrix entry ({i},{j}) must be an integer or a string")


def _load_multicolor(text, path, fmt):
    if fmt == "g6":
        raise UsageError("graph6 cannot encode a multicolor matrix; use a text or JSON matrix")
    if fmt == "auto":
        ext = os.path.splitext(path)[1].lower() if path else ""
        fmt = "json" if (ext == ".json" or text.lstrip().startswith("{")) else "matrix"
    meta = {}
    if fmt == "json":
        try:
            obj = json.loads(text)
        except json.JSONDecodeError as exc:
            raise StructuralError(f"invalid JSON: {exc}") from None
        if not isinstance(obj, dict) or not isinstance(obj.get("matrix"), list):
            raise StructuralError('JSON input must be an object with a "matrix" list')
        rows = []
        for i, r in enumerate(obj["matrix"]):
            if isinstance(r, str):
                rows.append(_tokenize_row(r))
            elif isinstance(r, list):
                rows.append([_mc_token(x, i, j) for j, x in enumerate(r)])
            else:
                raise StructuralError(f"matrix row {i} must be a string or a list")
        if obj.get("n") is not None:
            if not _is_int(obj["n"]):
                raise StructuralError('JSON "n" must be an integer')
            meta["n"] = obj["n"]
        if obj.get("targets") is not None:
            tv = obj["targets"]
            if not isinstance(tv, list) or not all(_is_int(x) for x in tv):
                raise StructuralError('JSON "targets" must be a list of integers')
            meta["targets"] = tv
    else:
        rows = [_tokenize_row(ln) for ln in text.splitlines() if ln.strip()]
    return rows, meta, fmt


def _validate_multicolor(rows, c):
    n = len(rows)
    if n == 0:
        raise StructuralError("empty matrix (n must be >= 1)")
    color_of = {str(k): k for k in range(c)}
    cm = []
    for i, row in enumerate(rows):
        if len(row) != n:
            raise StructuralError(f"row {i} has {len(row)} entries, expected {n} (matrix must be n x n)")
        out = [0] * n
        for j, tok in enumerate(row):
            if i == j:
                if tok not in _DIAG_TOKENS:
                    raise StructuralError(f"diagonal entry ({i},{i}) = {tok!r} is not one of '.', '-', '0'")
                out[j] = -1
            else:
                k = color_of.get(tok)
                if k is None:
                    raise StructuralError(f"entry ({i},{j}) = {tok!r} is not a color in 0..{c - 1}")
                out[j] = k
        cm.append(out)
    for i in range(n):
        ri = cm[i]
        for j in range(i + 1, n):
            if ri[j] != cm[j][i]:
                raise StructuralError(
                    f"asymmetric matrix: entry ({i},{j}) = {ri[j]} but ({j},{i}) = {cm[j][i]}")
    return cm


def _cm_clique_ok(cm, w, k, color):
    if w is None or not isinstance(w, list) or len(w) != k:
        return False
    n = len(cm)
    if any((not _is_int(v)) or v < 0 or v >= n for v in w):
        return False
    if w != sorted(set(w)):
        return False
    return all(cm[a][b] == color and cm[b][a] == color for a, b in itertools.combinations(w, 2))


def _multicolor_analyze(cm, targets, exact_count=False):
    n = len(cm)
    c = len(targets)
    adjs = [[0] * n for _ in range(c)]
    for i in range(n):
        row = cm[i]
        for j in range(i + 1, n):
            k = row[j]
            adjs[k][i] |= 1 << j
            adjs[k][j] |= 1 << i
    edge_counts = [sum(x.bit_count() for x in a) // 2 for a in adjs]
    if sum(edge_counts) != n * (n - 1) // 2:
        raise InternalError("color classes do not partition all n(n-1)/2 pairs")
    per = []
    for k, r in enumerate(targets):
        a = analyze_two_color(adjs[k], n, r, n + 1, exact_count)
        w = a["red_witness"]
        if w is not None and not _cm_clique_ok(cm, w, r, k):
            raise InternalError(f"color {k} witness failed the raw-matrix re-check")
        entry = {"color": k, "target": r}
        entry.update(a)
        per.append(entry)
    return per, edge_counts, all(e["valid"] for e in per)


def _parse_targets(spec):
    if spec is None:
        raise UsageError("--targets r0,r1,... is required with --verify-multicolor")
    body = spec.strip().strip("[]()")
    parts = [p for p in _SPLIT_RE.split(body) if p]
    if not parts:
        raise UsageError("--targets must list at least one clique size")
    out = []
    for p in parts:
        if not _DIGITS_RE.fullmatch(p):
            raise UsageError(f"invalid target {p!r}")
        v = int(p)
        if v < 2:
            raise UsageError("every target must be >= 2")
        out.append(v)
    return out


def run_verify_multicolor(path, targets_spec, n_expected=None, exact_count=False, fmt="auto"):
    t0 = time.perf_counter()
    res = {
        "valid": False, "n": None, "colors": None, "targets": None, "per_color": [],
        "elapsed_sec": 0.0,
        "mode": "exact-count" if exact_count else "verify",
        "structurally_valid": False, "color_edge_counts": None, "format": None,
        "path": path, "indexing": "0-based", "verifier": VERSION, "error": None,
    }
    code = 1
    try:
        targets = _parse_targets(targets_spec)
        res["targets"] = targets
        res["colors"] = len(targets)
        text = _read_text(path)
        rows, meta, used = _load_multicolor(text, path, fmt)
        res["format"] = used
        res["n"] = len(rows)
        if meta.get("targets") is not None and meta["targets"] != targets:
            raise StructuralError(f'JSON "targets" = {meta["targets"]} disagrees with --targets {targets}')
        cm = _validate_multicolor(rows, len(targets))
        n = len(cm)
        if meta.get("n") is not None and meta["n"] != n:
            raise StructuralError(f'JSON "n" = {meta["n"]} but the matrix has {n} rows')
        if n_expected is not None and n_expected != n:
            raise StructuralError(f"--n {n_expected} but the matrix has {n} vertices")
        res["structurally_valid"] = True
        per, edge_counts, valid = _multicolor_analyze(cm, targets, exact_count)
        res["per_color"] = per
        res["color_edge_counts"] = edge_counts
        res["valid"] = valid
        code = 0 if (exact_count or valid) else 1
    except UsageError as exc:
        res["error"] = f"usage: {exc}"
        code = 2
    except OSError as exc:
        res["error"] = f"cannot read input: {exc}"
        code = 2
    except StructuralError as exc:
        res["structurally_valid"] = False
        res["valid"] = False
        res["per_color"] = []
        res["error"] = f"structural: {exc}"
        code = 1
    except InternalError as exc:
        res["valid"] = False
        res["error"] = f"internal consistency failure: {exc}"
        code = 3
    except Exception as exc:  # any crash is reported, never a pass
        res["valid"] = False
        res["error"] = f"internal error: {type(exc).__name__}: {exc}"
        code = 3
    res["elapsed_sec"] = round(time.perf_counter() - t0, 6)
    return res, code


# ---------------------------------------------------------------------------
# Self-test fixtures
# ---------------------------------------------------------------------------

def _paley_rows(q):
    residues = {(x * x) % q for x in range(1, q)}
    return ["".join("1" if (i != j and (j - i) % q in residues) else "0" for j in range(q))
            for i in range(q)]


def _k5_four_color_rows():
    """K_5 = pentagon (colors 0/1) + pentagram (colors 2/3); no monochromatic K_3."""
    m = [["-"] * 5 for _ in range(5)]
    for i in range(5):
        a, b = i, (i + 1) % 5
        m[a][b] = m[b][a] = str(i % 2)
        a, b = i, (i + 2) % 5
        m[a][b] = m[b][a] = str(2 + i % 2)
    return ["".join(r) for r in m]


def _gf16_three_color_rows():
    """Greenwood-Gleason 3-coloring of K_16 (cubic-residue cosets in GF(16))."""
    log = {}
    e = 1
    for i in range(15):
        if e in log:
            raise InternalError("GF(16) generator is not primitive")
        log[e] = i
        e <<= 1
        if e & 0x10:
            e ^= 0x13  # x^4 + x + 1
    if len(log) != 15 or e != 1:
        raise InternalError("GF(16) log table construction failed")
    return ["".join("-" if x == y else str(log[x ^ y] % 3) for y in range(16)) for x in range(16)]


def _random_rows(rng, n, p):
    m = [["0"] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if rng.random() < p:
                m[i][j] = "1"
                m[j][i] = "1"
    return ["".join(r) for r in m]


def _plant(rows, verts, ch):
    m = [list(r) for r in rows]
    for a, b in itertools.combinations(verts, 2):
        m[a][b] = ch
        m[b][a] = ch
    return ["".join(r) for r in m]


def _set_cell(rows, i, j, ch):
    m = [list(r) for r in rows]
    m[i][j] = ch
    return ["".join(r) for r in m]


def _multicolor_check_tokens(token_rows, targets, exact_count=False):
    cm = _validate_multicolor(token_rows, len(targets))
    per, edge_counts, valid = _multicolor_analyze(cm, targets, exact_count)
    return {"valid": valid, "per_color": per, "color_edge_counts": edge_counts, "cm": cm}


def _write(directory, name, body):
    p = os.path.join(directory, name)
    with open(p, "w", encoding="utf-8") as fh:
        fh.write(body)
    return p


def run_self_test():
    t0 = time.perf_counter()
    checks = []

    def record(name, fn):
        t1 = time.perf_counter()
        try:
            ok, detail = fn()
        except Exception as exc:  # a crash is a failed control, never a pass
            ok, detail = False, f"unexpected {type(exc).__name__}: {exc}"
        checks.append({"name": name, "passed": bool(ok), "detail": detail,
                       "elapsed_sec": round(time.perf_counter() - t1, 6)})

    p17 = _paley_rows(17)
    asym = _set_cell(p17, 0, 1, "0" if p17[0][1] == "1" else "1")
    diag = _set_cell(p17, 5, 5, "1")
    k5 = _k5_four_color_rows()

    def paley_positive():
        a = _two_color_core(p17, 4, 4, False)
        ok = (a["valid"] is True and a["red_witness"] is None and a["blue_witness"] is None
              and not a["has_red_ks"] and not a["has_blue_kt"] and a["red_edges"] == 68)
        return ok, {"valid": a["valid"], "red_edges": a["red_edges"]}

    def paley_counts():
        a = _two_color_core(p17, 4, 4, True)
        red = _rows_to_adj(p17)
        blue = _complement(red, 17)
        tr = count_cliques(red, 17, 3)
        tb = count_cliques(blue, 17, 3)
        ok = a["red_count"] == 0 and a["blue_count"] == 0 and tr == 68 and tb == 68
        return ok, {"red_K4": a["red_count"], "blue_K4": a["blue_count"],
                    "red_K3": tr, "blue_K3": tb}

    def planted(ch):
        def fn():
            rows = _plant(p17, (0, 1, 2, 3), ch)
            a = _two_color_core(rows, 4, 4, False)
            if ch == "1":
                w, hit, other = a["red_witness"], a["has_red_ks"], a["has_blue_kt"]
            else:
                w, hit, other = a["blue_witness"], a["has_blue_kt"], a["has_red_ks"]
            ok = ((not a["valid"]) and hit and not other and w is not None
                  and _rows_clique_ok(rows, w, 4, ch))
            return ok, {"valid": a["valid"], "witness": w}
        return fn

    def structural_reject(rows, keyword):
        def fn():
            try:
                _two_color_core(rows, 4, 4, False)
            except StructuralError as exc:
                return keyword in str(exc), str(exc)
            return False, "matrix was accepted"
        return fn

    def single_color():
        a = _two_color_core(p17, 4, 18, False)
        b = _two_color_core(p17, 3, 18, True)
        ok = (a["valid"] and not a["has_blue_kt"] and a["blue_witness"] is None
              and not b["valid"] and b["has_red_ks"] and b["red_count"] == 68
              and b["blue_count"] == 0 and _rows_clique_ok(p17, b["red_witness"], 3, "1"))
        return ok, {"s4_t18_valid": a["valid"], "s3_t18_valid": b["valid"],
                    "s3_red_count": b["red_count"], "s3_witness": b["red_witness"]}

    def g6_codec():
        k4 = ["0111", "1011", "1101", "1110"]
        vectors = (_decode_graph6("C~") == k4 and _decode_graph6("A_") == ["01", "10"]
                   and _decode_graph6("@") == ["0"] and _decode_graph6(">>graph6<<C~") == k4)
        rt17 = _decode_graph6(_encode_graph6(p17)) == p17
        big = _random_rows(random.Random(6), 70, 0.5)
        rtbig = _decode_graph6(_encode_graph6(big)) == big
        rejects = 0
        bad_inputs = ("C~~", "B@", "C\x7f", ":Fa@x^")
        for bad in bad_inputs:
            try:
                _decode_graph6(bad)
            except StructuralError:
                rejects += 1
        ok = vectors and rt17 and rtbig and rejects == len(bad_inputs)
        return ok, {"known_vectors": vectors, "roundtrip_17": rt17, "roundtrip_70": rtbig,
                    "malformed_rejected": f"{rejects}/{len(bad_inputs)}"}

    def file_io():
        with tempfile.TemporaryDirectory(prefix="ramsey_v2_selftest_") as d:
            p_txt = _write(d, "paley17.txt", "\n".join(p17) + "\n")
            p_json = _write(d, "paley17.json", json.dumps({"n": 17, "s": 4, "t": 4, "matrix": p17}))
            p_g6 = _write(d, "paley17.g6", _encode_graph6(p17) + "\n")
            p_bad = _write(d, "planted.txt", "\n".join(_plant(p17, (0, 1, 2, 3), "1")) + "\n")
            p_asym = _write(d, "asym.txt", "\n".join(asym) + "\n")
            runs = {
                "text": run_verify(p_txt, 4, 4, 17),
                "json_params_from_file": run_verify(p_json, None, None, None),
                "graph6": run_verify(p_g6, 4, 4, None),
                "planted_text": run_verify(p_bad, 4, 4, None),
                "exact_count_text": run_verify(p_txt, 4, 4, None, True),
                "exact_count_planted": run_verify(p_bad, 4, 4, None, True),
                "exact_count_asym": run_verify(p_asym, 4, 4, None, True),
                "n_mismatch": run_verify(p_txt, 4, 4, 18),
                "json_param_conflict": run_verify(p_json, 5, 4, None),
            }
        r = {k: v[0] for k, v in runs.items()}
        c = {k: v[1] for k, v in runs.items()}
        ok = (c["text"] == 0 and r["text"]["valid"] and r["text"]["format"] == "matrix"
              and c["json_params_from_file"] == 0 and r["json_params_from_file"]["valid"]
              and r["json_params_from_file"]["format"] == "json"
              and c["graph6"] == 0 and r["graph6"]["valid"] and r["graph6"]["format"] == "g6"
              and c["planted_text"] == 1 and r["planted_text"]["has_red_ks"] is True
              and r["planted_text"]["red_witness"] is not None
              and c["exact_count_text"] == 0 and r["exact_count_text"]["red_count"] == 0
              and r["exact_count_text"]["blue_count"] == 0
              and c["exact_count_planted"] == 0 and r["exact_count_planted"]["valid"] is False
              and (r["exact_count_planted"]["red_count"] or 0) >= 1
              and c["exact_count_asym"] == 1 and r["exact_count_asym"]["structurally_valid"] is False
              and c["n_mismatch"] == 1 and c["json_param_conflict"] == 1)
        return ok, {k: {"exit": c[k], "valid": r[k]["valid"], "error": r[k]["error"]} for k in runs}

    def mc_positive():
        r = _multicolor_check_tokens([list(x) for x in k5], [3, 3, 3, 3], False)
        ok = (r["valid"] and all(pc["red_witness"] is None for pc in r["per_color"])
              and sum(r["color_edge_counts"]) == 10 and all(x > 0 for x in r["color_edge_counts"]))
        return ok, {"valid": r["valid"], "color_edge_counts": r["color_edge_counts"]}

    def mc_planted():
        m = [list(x) for x in k5]
        m[0][4] = m[4][0] = "2"
        r = _multicolor_check_tokens(m, [3, 3, 3, 3], False)
        pc = r["per_color"][2]
        w = pc["red_witness"]
        ok = ((not r["valid"]) and pc["has_red_ks"] and w == [0, 2, 4]
              and _cm_clique_ok(r["cm"], w, 3, 2)
              and all(r["per_color"][k]["valid"] for k in (0, 1, 3)))
        return ok, {"valid": r["valid"], "color": 2, "witness": w}

    def mc_gf16():
        gf = _gf16_three_color_rows()
        r = _multicolor_check_tokens([list(x) for x in gf], [3, 3, 3], True)
        ok1 = (r["valid"] and r["color_edge_counts"] == [40, 40, 40]
               and all(pc["red_count"] == 0 and pc["red_witness"] is None for pc in r["per_color"]))
        r2 = _multicolor_check_tokens([list(x) for x in gf], [3, 3, 2], False)
        w2 = r2["per_color"][2]["red_witness"]
        ok2 = (not r2["valid"]) and _cm_clique_ok(r2["cm"], w2, 2, 2)
        return ok1 and ok2, {"R333_valid": r["valid"], "color_edge_counts": r["color_edge_counts"],
                             "R332_valid": r2["valid"], "R332_witness": w2}

    def mc_struct():
        cases = {}
        m = [list(x) for x in k5]
        m[0][1] = "3"
        cases["asymmetric"] = m
        m = [list(x) for x in k5]
        m[1][3] = m[3][1] = "4"
        cases["color_out_of_range"] = m
        m = [list(x) for x in k5]
        m[2][2] = "x"
        cases["bad_diagonal"] = m
        m = [list(x) for x in k5]
        m[0] = m[0][:4]
        cases["ragged_row"] = m
        out = {}
        for name, rows in cases.items():
            try:
                _validate_multicolor(rows, 4)
                out[name] = "accepted"
            except StructuralError as exc:
                out[name] = "rejected: " + str(exc)
        return all(v.startswith("rejected") for v in out.values()), out

    def mc_files():
        gf = _gf16_three_color_rows()
        m = [list(x) for x in k5]
        m[0][4] = m[4][0] = "2"
        with tempfile.TemporaryDirectory(prefix="ramsey_v2_selftest_") as d:
            p_txt = _write(d, "k5.txt", "\n".join(k5) + "\n")
            p_bad = _write(d, "k5_planted.txt", "\n".join("".join(r) for r in m) + "\n")
            p_json = _write(d, "k5.json", json.dumps({"n": 5, "targets": [3, 3, 3, 3], "matrix": k5}))
            p_tok = _write(d, "gf16.txt", "\n".join(" ".join(r) for r in gf) + "\n")
            runs = {
                "k5_text": run_verify_multicolor(p_txt, "3,3,3,3"),
                "k5_planted_text": run_verify_multicolor(p_bad, "3,3,3,3"),
                "k5_json": run_verify_multicolor(p_json, "3,3,3,3", 5),
                "gf16_tokens": run_verify_multicolor(p_tok, "3,3,3", 16),
                "json_targets_conflict": run_verify_multicolor(p_json, "3,3,3"),
            }
        r = {k: v[0] for k, v in runs.items()}
        c = {k: v[1] for k, v in runs.items()}
        planted_w = (r["k5_planted_text"]["per_color"][2]["red_witness"]
                     if len(r["k5_planted_text"]["per_color"]) == 4 else None)
        ok = (c["k5_text"] == 0 and r["k5_text"]["valid"]
              and c["k5_planted_text"] == 1 and not r["k5_planted_text"]["valid"]
              and planted_w == [0, 2, 4]
              and c["k5_json"] == 0 and r["k5_json"]["valid"]
              and c["gf16_tokens"] == 0 and r["gf16_tokens"]["valid"]
              and c["json_targets_conflict"] == 1)
        return ok, {k: {"exit": c[k], "valid": r[k]["valid"], "error": r[k]["error"]} for k in runs}

    def brute_force():
        rng = random.Random(20261128)
        cases = 0
        bad = []
        for trial in range(24):
            n = rng.randint(5, 13)
            p = rng.choice((0.2, 0.35, 0.5, 0.65, 0.8))
            rows = _random_rows(rng, n, p)
            adj = _rows_to_adj(rows)
            mat = [[ch == "1" for ch in r] for r in rows]
            for k in range(2, 7):
                truth = 0
                for comb in itertools.combinations(range(n), k):
                    if all(mat[a][b] for a, b in itertools.combinations(comb, 2)):
                        truth += 1
                cnt = count_cliques(adj, n, k)
                w = find_clique(adj, n, k)
                good = (cnt == truth and (w is not None) == (truth > 0)
                        and (w is None or _is_clique(adj, w, k, n)))
                cases += 1
                if not good:
                    bad.append({"trial": trial, "n": n, "p": p, "k": k,
                                "truth": truth, "count": cnt, "witness": w})
        return not bad, {"cases": cases, "mismatches": bad[:5]}

    def find_vs_count():
        rng = random.Random(1128)
        report = []
        ok = True
        for n, p in ((40, 0.5), (36, 0.65), (45, 0.3), (30, 0.75)):
            rows = _random_rows(rng, n, p)
            adj = _rows_to_adj(rows)
            k = 1
            while find_clique(adj, n, k + 1) is not None:
                k += 1
            w = find_clique(adj, n, k)
            c_k = count_cliques(adj, n, k)
            c_k1 = count_cliques(adj, n, k + 1)
            good = c_k > 0 and c_k1 == 0 and _is_clique(adj, w, k, n)
            ok = ok and good
            report.append({"n": n, "p": p, "clique_number": k, "count_at_omega": c_k,
                           "count_above_omega": c_k1, "ok": good})
        return ok, report

    record("paley17_R44_positive", paley_positive)
    record("paley17_exact_counts", paley_counts)
    record("paley17_planted_red_K4_negative", planted("1"))
    record("paley17_planted_blue_K4_negative", planted("0"))
    record("asymmetric_matrix_negative", structural_reject(asym, "asymmetric"))
    record("nonzero_diagonal_negative", structural_reject(diag, "diagonal"))
    record("single_color_case_t_gt_n", single_color)
    record("graph6_codec", g6_codec)
    record("file_io_text_json_graph6", file_io)
    record("multicolor_K5_4color_positive", mc_positive)
    record("multicolor_planted_color2_triangle_negative", mc_planted)
    record("multicolor_GF16_R333_positive", mc_gf16)
    record("multicolor_structural_negatives", mc_struct)
    record("multicolor_file_io", mc_files)
    record("random_bruteforce_crosscheck", brute_force)
    record("random_find_vs_count_crosscheck", find_vs_count)

    passed = sum(1 for c in checks if c["passed"])
    failed = len(checks) - passed
    out = {
        "self_test": "PASS" if failed == 0 else "FAIL",
        "verifier": VERSION,
        "passed": passed,
        "failed": failed,
        "checks": checks,
        "elapsed_sec": round(time.perf_counter() - t0, 6),
    }
    return out, 0 if failed == 0 else 1


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def main(argv=None):
    parser = argparse.ArgumentParser(
        prog="ramsey_v2.py",
        description="Independent exact verifier for two-color and multicolor Ramsey lower-bound witnesses.",
        allow_abbrev=False,
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--self-test", action="store_true",
                      help="run the built-in positive and negative controls")
    mode.add_argument("--verify", metavar="PATH",
                      help="verify a two-color witness for R(s,t) >= n+1")
    mode.add_argument("--verify-multicolor", metavar="PATH",
                      help="verify a multicolor witness for R(r0,...,r_{c-1}) >= n+1")
    parser.add_argument("--s", type=int, help="red clique size that must be absent")
    parser.add_argument("--t", type=int, help="blue clique size that must be absent")
    parser.add_argument("--n", type=int, help="expected number of vertices")
    parser.add_argument("--targets", help="comma-separated clique sizes r0,r1,... (one per color)")
    parser.add_argument("--exact-count", action="store_true",
                        help="count every forbidden clique exactly; exit 0 iff structurally valid")
    parser.add_argument("--format", choices=("auto", "matrix", "json", "g6"), default="auto",
                        help="input format (default: auto-detect)")
    args = parser.parse_args(argv)

    if args.self_test:
        out, code = run_self_test()
    elif args.verify is not None:
        out, code = run_verify(args.verify, args.s, args.t, args.n, args.exact_count, args.format)
    else:
        out, code = run_verify_multicolor(args.verify_multicolor, args.targets, args.n,
                                          args.exact_count, args.format)
    sys.stdout.write(json.dumps(out, indent=2) + "\n")
    sys.stdout.flush()
    return code


if __name__ == "__main__":
    sys.exit(main())
