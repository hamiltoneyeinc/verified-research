"""Independent bitset verifier for classical and multicolor Ramsey witnesses."""

import argparse
import json
from itertools import combinations
from pathlib import Path
from time import perf_counter


def check_order(n, expected_n):
    if n < 1:
        raise ValueError("vertex count must be positive")
    if expected_n is not None and n != expected_n:
        raise ValueError(f"expected {expected_n} vertices, found {n}")


def graph6_adjacency(data, expected_n):
    record = data.removesuffix("\n").removeprefix(">>graph6<<")
    if not record or any(not 63 <= ord(char) <= 126 for char in record):
        raise ValueError("expected one graph6 record using ASCII bytes 63 through 126")
    values = [ord(char) - 63 for char in record]
    if values[0] != 63:
        n, start = values[0], 1
    else:
        wide = values[1:2] == [63]
        prefix, start = (2, 8) if wide else (1, 4)
        if len(values) < start:
            raise ValueError("truncated graph6 vertex count")
        n = 0
        for value in values[prefix:start]:
            n = (n << 6) | value
        if n < (258048 if wide else 63):
            raise ValueError("noncanonical graph6 vertex count")
    check_order(n, expected_n)
    edge_slots = n * (n - 1) // 2
    if len(values) != start + (edge_slots + 5) // 6:
        raise ValueError("wrong graph6 payload length")
    padding = -edge_slots % 6
    if values[-1] & ((1 << padding) - 1):
        raise ValueError("nonzero graph6 padding")

    adjacency = [0] * n
    offset = 0
    for j in range(n):
        for i in range(j):
            if values[start + offset // 6] & (1 << (5 - offset % 6)):
                adjacency[i] |= 1 << j
                adjacency[j] |= 1 << i
            offset += 1
    return adjacency


def matrix_classes(rows, colors, expected_n, *, multicolor=False):
    if not isinstance(rows, list):
        raise ValueError("matrix must be a list of rows")
    n = len(rows)
    check_order(n, expected_n)
    symbols = {str(color): color for color in range(colors)}
    matrix = []
    for i, row in enumerate(rows):
        if isinstance(row, str):
            if multicolor and (" " in row or "\t" in row):
                row = row.split()
        elif not (multicolor and isinstance(row, list)):
            raise ValueError(f"invalid matrix row {i}")
        if len(row) != n:
            raise ValueError(f"row {i} has length {len(row)}, expected {n}")

        decoded = []
        for j, entry in enumerate(row):
            symbol = str(entry) if type(entry) is int else entry
            if i == j:
                if symbol != "0" and not (multicolor and symbol in ("-", ".")):
                    raise ValueError(f"invalid diagonal entry at vertex {i}")
                decoded.append(0)
            elif isinstance(symbol, str) and symbol in symbols:
                decoded.append(symbols[symbol])
            else:
                raise ValueError(f"invalid color symbol at ({i}, {j})")
        matrix.append(decoded)

    classes = [[0] * n for _ in range(colors)]
    for i in range(n):
        for j in range(i):
            color = matrix[i][j]
            if matrix[j][i] != color:
                raise ValueError(f"matrix is not symmetric at ({i}, {j})")
            classes[color][i] |= 1 << j
            classes[color][j] |= 1 << i
    return classes


def unique_json_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def read_graph(path, targets, expected_n, *, multicolor=False):
    suffix = path.suffix.lower()
    if suffix not in (".txt", ".json") and (multicolor or suffix != ".g6"):
        raise ValueError(f"unsupported file extension {suffix!r}")
    data = path.read_text(encoding="utf-8")
    if suffix == ".g6":
        return graph6_adjacency(data, expected_n)

    colors = len(targets)
    if suffix == ".json":
        document = json.loads(data, object_pairs_hook=unique_json_object)
        if not isinstance(document, dict):
            raise ValueError("JSON graph must be an object")
        if type(document.get("n")) is not int:
            raise ValueError("JSON field 'n' must be an integer")
        check_order(document["n"], expected_n)
        expected_n = document["n"]
        metadata = {"colors": colors}
        if not multicolor:
            metadata.update(s=targets[0], t=targets[1])
        elif "targets" in document:
            supplied = document["targets"]
            if (
                not isinstance(supplied, list)
                or any(type(target) is not int for target in supplied)
                or supplied != targets
            ):
                raise ValueError("JSON field 'targets' must match --targets")
        for key, value in metadata.items():
            if type(document.get(key)) is not int or document[key] != value:
                raise ValueError(f"JSON field {key!r} must equal {value}")
        rows = document.get("matrix")
    else:
        rows = data.removesuffix("\n").split("\n")
    classes = matrix_classes(rows, colors, expected_n, multicolor=multicolor)
    return classes if multicolor else classes[1]


def find_clique(adjacency, size):
    n = len(adjacency)
    if size > n:
        return None
    order = sorted(range(n), key=lambda vertex: -adjacency[vertex].bit_count())
    bits = [1 << index for index in range(n)]
    original_bits = [1 << vertex for vertex in order]
    neighbors = [
        sum(bit for bit, original in zip(bits, original_bits) if adjacency[vertex] & original)
        for vertex in order
    ]

    def search(candidates, needed):
        if candidates.bit_count() < needed:
            return None
        if needed == 1:
            return ((candidates & -candidates).bit_length() - 1,)

        remaining = candidates
        colored = []
        color = 0
        while remaining:
            color += 1
            available = remaining
            while available:
                bit = available & -available
                vertex = bit.bit_length() - 1
                colored.append((bit, vertex, color))
                remaining ^= bit
                available &= ~(bit | neighbors[vertex])

        # Each color class is independent, so its prefix bounds the clique size.
        for bit, vertex, bound in reversed(colored):
            if bound < needed:
                break
            suffix = search(candidates & neighbors[vertex], needed - 1)
            if suffix is not None:
                return (vertex, *suffix)
            candidates ^= bit
        return None

    witness = search((1 << n) - 1, size)
    return None if witness is None else sorted(order[vertex] for vertex in witness)


def count_cliques(adjacency, size):
    def count(candidates, needed):
        if needed == 1:
            return candidates.bit_count()
        total = 0
        # Choose vertices in increasing order to count each clique once.
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            total += count(candidates & adjacency[bit.bit_length() - 1], needed - 1)
        return total

    n = len(adjacency)
    return 0 if size > n else count((1 << n) - 1, size)


def verify(adjacency, s, t, *, exact_count=False):
    start = perf_counter()
    n = len(adjacency)
    all_vertices = (1 << n) - 1
    complement = [all_vertices ^ (1 << i) ^ row for i, row in enumerate(adjacency)]
    red = find_clique(adjacency, s)
    blue = find_clique(complement, t)
    return {
        "valid": red is None and blue is None,
        "n": n,
        "s": s,
        "t": t,
        "red_edges": sum(row.bit_count() for row in adjacency) // 2,
        "has_red_ks": red is not None,
        "has_blue_kt": blue is not None,
        "red_witness": red,
        "blue_witness": blue,
        "red_count": count_cliques(adjacency, s) if exact_count else None,
        "blue_count": count_cliques(complement, t) if exact_count else None,
        "elapsed_sec": perf_counter() - start,
    }


def verify_multicolor(classes, targets):
    n = len(classes[0])
    all_vertices = (1 << n) - 1
    for vertex, row in enumerate(zip(*classes, strict=True)):
        assigned = 0
        for mask in row:
            if assigned & mask:
                raise ValueError(f"overlapping color classes at vertex {vertex}")
            assigned |= mask
        if assigned != all_vertices ^ (1 << vertex):
            raise ValueError(f"incomplete off-diagonal partition at vertex {vertex}")

    results = [
        {"color": color, **verify(adjacency, target, n + 1)}
        for color, (adjacency, target) in enumerate(zip(classes, targets, strict=True))
    ]
    return {
        "valid": all(result["valid"] for result in results),
        "n": n,
        "colors": len(classes),
        "targets": targets,
        "partition_valid": True,
        "color_results": results,
    }


def planted_clique(rows, vertices, symbol):
    changed = [list(row) for row in rows]
    for i, j in combinations(vertices, 2):
        changed[i][j] = changed[j][i] = symbol
    return ["".join(row) for row in changed]


def witness_matches(rows, witness, size, symbol):
    return (
        witness is not None
        and len(witness) == size
        and witness == sorted(set(witness))
        and all(0 <= vertex < len(rows) for vertex in witness)
        and all(rows[i][j] == symbol for i, j in combinations(witness, 2))
    )


def self_test():
    squares = {i * i % 17 for i in range(1, 17)}
    paley = [
        "".join("1" if (j - i) % 17 in squares else "0" for j in range(17))
        for i in range(17)
    ]
    checks = {"paley_17": verify(matrix_classes(paley, 2, 17)[1], 4, 4)["valid"]}
    for color, symbol, witness_key in (
        ("red", "1", "red_witness"),
        ("blue", "0", "blue_witness"),
    ):
        rows = planted_clique(paley, range(4), symbol)
        result = verify(matrix_classes(rows, 2, 17)[1], 4, 4)
        checks[f"planted_{color}_k4"] = (
            not result["valid"] and witness_matches(rows, result[witness_key], 4, symbol)
        )

    asymmetric = paley.copy()
    asymmetric[0] = paley[0][:1] + "0" + paley[0][2:]
    diagonal = paley.copy()
    diagonal[0] = "1" + paley[0][1:]
    for label, rows, reason in (
        ("asymmetric_matrix", asymmetric, "symmetric"),
        ("nonzero_diagonal", diagonal, "diagonal"),
    ):
        checks[label] = False
        try:
            matrix_classes(rows, 2, 17)
        except ValueError as error:
            checks[label] = reason in str(error)

    # Color each pair by its highest differing bit. Each color is bipartite.
    rows = [
        "".join("." if i == j else str((i ^ j).bit_length() - 1) for j in range(16))
        for i in range(16)
    ]
    targets = [3] * 4
    result = verify_multicolor(matrix_classes(rows, 4, 16, multicolor=True), targets)
    checks["four_color_partition"] = result["valid"] and result["partition_valid"]
    rows = planted_clique(rows, (0, 1, 2), "2")
    result = verify_multicolor(matrix_classes(rows, 4, 16, multicolor=True), targets)
    checks["planted_color_2_triangle"] = (
        not result["valid"]
        and result["partition_valid"]
        and witness_matches(rows, result["color_results"][2]["red_witness"], 3, "2")
    )
    return {"passed": all(checks.values()), "checks": checks}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--self-test", action="store_true")
    mode.add_argument("--verify", type=Path)
    mode.add_argument("--verify-multicolor", type=Path)
    parser.add_argument("--s", type=int)
    parser.add_argument("--t", type=int)
    parser.add_argument("--n", type=int)
    parser.add_argument("--targets")
    parser.add_argument("--exact-count", action="store_true")
    args = parser.parse_args()

    try:
        if args.self_test:
            options = (args.s, args.t, args.n, args.targets)
            if any(value is not None for value in options) or args.exact_count:
                parser.error("--self-test takes no verification arguments")
            result = self_test()
            success = result["passed"]
        elif args.verify is not None:
            if args.s is None or args.t is None or args.targets is not None:
                parser.error("--verify requires --s and --t")
            targets = [args.s, args.t]
            if min(targets) < 2:
                raise ValueError("clique targets must be at least 2")
            adjacency = read_graph(args.verify, targets, args.n)
            result = verify(adjacency, args.s, args.t, exact_count=args.exact_count)
            success = result["valid"] or args.exact_count
        else:
            if args.targets is None or args.s is not None or args.t is not None or args.exact_count:
                parser.error("--verify-multicolor requires --targets")
            targets = [int(part) for part in args.targets.split(",")]
            if len(targets) < 2 or min(targets) < 2:
                raise ValueError("expected at least two clique targets, each at least 2")
            classes = read_graph(args.verify_multicolor, targets, args.n, multicolor=True)
            result = verify_multicolor(classes, targets)
            success = result["valid"]
    except (OSError, ValueError) as error:
        result = {"valid": False, "error": str(error)}
        success = False
    print(json.dumps(result))
    return 0 if success else 1


if __name__ == "__main__":
    raise SystemExit(main())
