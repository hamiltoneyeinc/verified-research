#!/usr/bin/env python3
"""Generate Figures 1 and 2 of paper/main.tex as vector PDFs.

Run from the experiment root:

    python3 paper/make_figures.py          # writes paper/figures/*.pdf
    python3 paper/make_figures.py --png    # also writes 300-DPI PNG previews

Every plotted value is computed from controls/, src/ and lean/. Before drawing, the check functions
recompute the counts and digests printed in the paper and stop the run on any disagreement. They do
not replay the LRAT proof or build the Lean package; verify_all.py and lake do that.
Figures are drawn at their placed width (6.50 in), so font sizes print at true size.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import importlib.util
import re
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib import font_manager  # noqa: E402
from matplotlib.collections import PolyCollection  # noqa: E402
from matplotlib.lines import Line2D  # noqa: E402
from matplotlib.patches import Patch  # noqa: E402
from matplotlib.ticker import FuncFormatter, MaxNLocator  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "paper" / "figures"
CONTROLS = ROOT / "controls"
LEAN = ROOT / "lean"
PROOFS = ROOT / "proofs"

WIDTH = 6.50  # inches: US Letter with 1 in side margins

BLACK = "#000000"
WHITE = "#ffffff"
GRID = "#5a6772"
# Okabe-Ito colors
VERMILLION = "#D55E00"
SKY = "#56B4E9"

# Numbers printed in paper/main.tex.
N = 134
RED_EDGES = 3913
GRAPH_SHA256 = {
    "n134-gpt-6.1-sol.txt": "8ef378ad4d66478c33939e438d3a64572ec2cf7d1647ae29d3568817fedfc982",
    "n133_control_recovered.txt": "2f9a895126851426075b205018171d2aef503e5da665eaf9b317c13e3126247e",
    "n134_planted_k6.txt": "a0bd0b0e43d6fbe4ea4c77961bed57371f6798eae2a5ded2fe254b029419ecf5",
}
# variables -> (red K5 clauses, blue K7 clauses, CNF SHA-256, canonical multiset SHA-256 prefix)
PAPER_CNF = {
    133: (57509, 234102, "5b27b00983d68f671e49803fd4919fcb538bace6ecb522a909fac8b879ea201e", "91a600fb755c59ee"),
    134: (57919, 254907, "3bfc4b7ceacf06a58b3a86789abf7bc0fc019524f43a286de8d6c3febb9c4fe7", "d0d351caf97c7015"),
}
CNF_BYTES_134 = 7631608
LAST_VERTEX_CLAUSES = (410, 20805)
RECOVERED_FLIPS = {20, 61, 86, 107}
PROOF_SHA256 = {
    "lrat": "65d614252a72401518a60f5210c4780b45d04bf6e94fc50c10335cfd4b961636",
    "drat": "09653e4bb3a435e146d9ba65aac4810c6c47a4367f0039ff1f6bcabbae8934cb",
    "blrat": "07d60bc33af918d3f03692c46a11ea03086b0da43cec857fcc64892a3c624e6c",
}
RED_NODES = (1228, 1533, 1494, 1495, 698)
RED_BRANCHES = (22, 7, 9, 20, 41)
BLUE_NODES = (1082, 709, 619, 1174, 996, 760, 954, 1203, 767, 884, 1177, 810, 1125, 1125, 1006, 1055, 1057, 1030)
BLUE_BRANCHES = (2, 1, 1, 2, 2, 2, 2, 3, 2, 2, 3, 2, 4, 5, 5, 6, 12, 44)
P, C, Q = "propext", "Classical.choice", "Quot.sound"
# (name, source file under lean/, line, axioms) in the order of lean/AXIOM_AUDIT.txt
THEOREMS = (
    ("noUnorderedClique_of_noOrderedClique", "RamseyN134Certs/Defs.lean", 142, (P, Q)),
    ("no_oneVertexExt_of_cnf_unsat", "RamseyN134Certs/Defs.lean", 279, (P, Q)),
    ("checkCert_sound", "RamseyN134Certs/CliqueCert.lean", 354, (P, C, Q)),
    ("checkBranchChunk_sound", "RamseyN134Certs/CliqueCert.lean", 401, (P, C, Q)),
    ("cremer_masks_valid", "RamseyN134Certs/CremerGraph.lean", 17, (P,)),
    ("cremer_blue_complement", "RamseyN134Certs/CremerGraph.lean", 18, (P,)),
    ("cremer_red_edges_eq_3913", "RamseyN134Certs/CremerGraph.lean", 24, (P,)),
    ("cremer_no_red_k6", "RamseyN134Certs.lean", 78, (P, C, Q)),
    ("cremer_no_blue_k8", "RamseyN134Certs.lean", 90, (P, C, Q)),
    ("ramsey_6_8_gt_134", "RamseyN134Certs.lean", 121, (P, C, Q)),
    ("cremer_no_oneVertexExt_of_cnf_unsat", "RamseyN134Certs.lean", 127, (P, Q)),
)

plt.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["Liberation Sans", "DejaVu Sans"],
    "mathtext.fontset": "custom",
    "mathtext.rm": "Liberation Sans",
    "mathtext.it": "Liberation Sans:italic",
    "mathtext.bf": "Liberation Sans:bold",
    "mathtext.cal": "Liberation Sans",
    "mathtext.sf": "Liberation Sans",
    "mathtext.tt": "DejaVu Sans",
    "mathtext.fallback": None,
    "font.size": 8.5,
    "axes.titlesize": 9,
    "axes.titlepad": 5,
    "axes.labelsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.5,
    "text.color": BLACK,
    "axes.edgecolor": BLACK,
    "axes.labelcolor": BLACK,
    "xtick.color": BLACK,
    "ytick.color": BLACK,
    "axes.linewidth": 0.6,
    "xtick.major.width": 0.6,
    "ytick.major.width": 0.6,
    "xtick.major.size": 3,
    "ytick.major.size": 3,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.axisbelow": True,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def require(condition: bool, message: str) -> None:
    if not condition:
        raise SystemExit(f"Receipt check failed: {message}")


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def load_matrix(name: str) -> list[str]:
    """Read one control graph, checking its digest, shape, symmetry and diagonal."""
    data = (CONTROLS / name).read_bytes()
    require(sha256(data) == GRAPH_SHA256[name], f"{name}: SHA-256")
    rows = data.decode("ascii").split()
    require(len(rows) == N and all(len(r) == N and set(r) <= {"0", "1"} for r in rows), f"{name}: shape")
    require(all(rows[u][v] == rows[v][u] for u in range(N) for v in range(u)), f"{name}: symmetry")
    require(all(rows[u][u] == "0" for u in range(N)), f"{name}: zero diagonal")
    return rows


def differing_pairs(a: list[str], b: list[str]) -> list[tuple[int, int]]:
    return [(u, v) for v in range(N) for u in range(v) if a[u][v] != b[u][v]]


def load_reference_encoder():
    """Import src/encode_n134_ext_ref.py without writing bytecode next to it."""
    sys.dont_write_bytecode = True
    path = ROOT / "src" / "encode_n134_ext_ref.py"
    spec = importlib.util.spec_from_file_location("encode_n134_ext_ref", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check_formula(encoder, rows: list[str], n: int) -> list[tuple[int, ...]]:
    """Rebuild one formula and compare its counts and digests with the paper."""
    clauses, n_red, n_blue = encoder.enum_cliques_clauses(rows, n, 6, 8)
    red, blue, cnf_sha, canonical_prefix = PAPER_CNF[n]
    require((n_red, n_blue) == (red, blue), f"n={n}: clause counts")
    cnf = f"p cnf {n} {len(clauses)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses)
    require(sha256(cnf.encode("ascii")) == cnf_sha, f"n={n}: CNF SHA-256")
    if n == N:
        require(len(cnf) == CNF_BYTES_134, "target CNF size")
    canonical = sorted(tuple(sorted(c)) for c in clauses)
    text = "".join(" ".join(map(str, c)) + "\n" for c in canonical)
    require(sha256(text.encode("ascii")).startswith(canonical_prefix), f"n={n}: canonical multiset")
    return clauses


def check_graph() -> tuple[list[int], list[list[int]]]:
    """Check the controls and both formulas. Return red masks and per-vertex [red, blue] clause counts."""
    cremer = load_matrix("n134-gpt-6.1-sol.txt")
    red = [sum(1 << v for v in range(N) if cremer[u][v] == "1") for u in range(N)]
    blue = [((1 << N) - 1) ^ red[u] ^ (1 << u) for u in range(N)]
    degrees = [m.bit_count() for m in red]
    require(sum(degrees) == 2 * RED_EDGES, "3,913 red edges")
    require((min(degrees), max(degrees)) == (36, 65), "red degree range")
    require(degrees.index(36) == 103 and degrees[133] == 45, "red degrees of vertices 103 and 133")

    recovered = differing_pairs(cremer, load_matrix("n133_control_recovered.txt"))
    require(recovered == [(u, 133) for u in sorted(RECOVERED_FLIPS)], "recovered control: four changed edges")
    require(all(cremer[u][133] == "1" for u in RECOVERED_FLIPS), "recovered control: red to blue")
    planted = load_matrix("n134_planted_k6.txt")
    changed = differing_pairs(cremer, planted)
    require(len(changed) == 8 and all(v < 6 for _, v in changed), "planted control: eight changed edges")
    require(all(planted[u][v] == "1" for v in range(6) for u in range(v)), "planted control: red K6")

    encoder = load_reference_encoder()
    full = check_formula(encoder, cremer, 134)
    control = check_formula(encoder, cremer, 133)
    require([c for c in full if abs(c[-1]) != 134] == control, "control = target without vertex 133")

    # Each clause is a monochromatic clique (the Lean hypothesis hclauses) with no common neighbor
    # of its color, which rules out a red K6 and a blue K8.
    loads = [[0, 0] for _ in range(N)]
    for clause in full:
        is_blue = clause[0] > 0
        require(len(clause) == (7 if is_blue else 5) and all((x > 0) == is_blue for x in clause), "clause form")
        adjacency = blue if is_blue else red
        members = [abs(x) - 1 for x in clause]
        mask = sum(1 << v for v in members)
        common = (1 << N) - 1
        for v in members:
            require((mask & ~adjacency[v]) == 1 << v, "clause is a monochromatic clique")
            common &= adjacency[v]
            loads[v][is_blue] += 1
        require(common == 0, "clique does not extend inside the graph")
    require(tuple(loads[133]) == LAST_VERTEX_CLAUSES, "clauses containing vertex 133")

    # Vertex 133 of the original graph and of the recovered graph both solve the control formula.
    original_row = {v for v in range(133) if cremer[133][v] == "1"}
    for assignment in (original_row, original_row - RECOVERED_FLIPS):
        ok = all(any((abs(x) - 1 in assignment) == (x > 0) for x in c) for c in control)
        require(ok, "control assignment satisfies every clause")
    return red, loads


def check_lean(red: list[int]) -> dict[str, tuple[tuple[int, ...], tuple[int, ...]]]:
    """Check masks, cover modules and the axiom audit. Return nodes and root branches by color."""
    blue = [((1 << N) - 1) ^ red[u] ^ (1 << u) for u in range(N)]
    masks = (LEAN / "RamseyN134Certs" / "CremerGraph.lean").read_text(encoding="utf-8")
    root = (LEAN / "RamseyN134Certs.lean").read_text(encoding="utf-8")
    result = {}
    for color, adjacency, nodes, branches in (
        ("Red", red, RED_NODES, RED_BRANCHES),
        ("Blue", blue, BLUE_NODES, BLUE_BRANCHES),
    ):
        line = re.search(rf"^def cremer{color}Masks : MaskTree := (.*)$", masks, re.MULTILINE)
        require(line is not None, f"{color} mask definition")
        leaves = [int(x) for x in re.findall(r"\(L (\d+)\)", line.group(1))]
        require(leaves == adjacency + [0] * (256 - N), f"{color} masks equal the control graph")

        found_nodes, found_branches = [], []
        for path in sorted((LEAN / "RamseyN134Certs").glob(f"{color}Cover_*.lean")):
            text = path.read_text(encoding="utf-8")
            found_nodes.append(text.count("C ["))
            found_branches.append(text.count("private def br_"))
        require(tuple(found_nodes) == nodes, f"{color} cover nodes")
        require(tuple(found_branches) == branches, f"{color} root branches")

        sets = re.search(rf"def {color.lower()}TopCols : List \(List Nat\) := (.*)$", root, re.MULTILINE)
        require(sets is not None, f"{color} root cover")
        cover = ast.literal_eval(sets.group(1))
        vertices = [v for s in cover for v in s]
        require(len(cover) == (5 if color == "Red" else 7), f"{color} root cover size")
        require(len(set(vertices)) == len(vertices) == N - sum(branches), f"{color} root cover vertices")
        require(all(not adjacency[u] >> v & 1 for s in cover for u in s for v in s), f"{color} independent sets")
        result[color] = (nodes, branches)

    audit = re.findall(r"^'RamseyN134Certs\.(?:Cremer\.)?(\w+)' depends on axioms: \[(.*)\]$",
                       (LEAN / "AXIOM_AUDIT.txt").read_text(encoding="utf-8"), re.MULTILINE)
    require([(name, tuple(a.split(", "))) for name, a in audit] == [(t[0], t[3]) for t in THEOREMS], "axiom audit")
    for name, file, number, _ in THEOREMS:
        source = (LEAN / file).read_text(encoding="utf-8").splitlines()
        require(re.match(rf"theorem {name}\b", source[number - 1]) is not None, f"{name} at {file}:{number}")
    return result


def check_recorded_digests() -> None:
    """Compare the recorded proof digests with the paper. The proofs themselves are not in the repository."""
    transcript = (PROOFS / "cake_lpr_transcript.txt").read_text(encoding="utf-8")
    for digest in (*PROOF_SHA256.values(), PAPER_CNF[133][2], PAPER_CNF[134][2]):
        require(digest in transcript, f"transcript records {digest[:12]}")
    for phrase in ("59,300,872 bytes", "26,452,776 bytes", "7,631,608", "s VERIFIED UNSAT"):
        require(phrase in transcript, f"transcript records {phrase!r}")
    for name, digest in (
        ("n133_control.cnf", PAPER_CNF[133][2]), ("n134_ext.cnf", PAPER_CNF[134][2]),
        ("n134_ext.lrat", PROOF_SHA256["lrat"]), ("n134_ext.drat", PROOF_SHA256["drat"]),
    ):
        require(digest in (PROOFS / f"{name}.sha256").read_text(encoding="utf-8"), f"{name}.sha256")


def add_axes_inches(fig, left: float, bottom: float, width: float, height: float):
    """Add axes at a position given in inches."""
    fig_w, fig_h = fig.get_size_inches()
    return fig.add_axes([left / fig_w, bottom / fig_h, width / fig_w, height / fig_h])


def add_grid(ax, axis: str) -> None:
    ax.grid(axis=axis, linestyle="--", linewidth=0.5, color=GRID, alpha=0.35)


def save(fig, name: str, png: bool) -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    pdf_path = OUT / f"{name}.pdf"
    fig.savefig(pdf_path, metadata={"CreationDate": None})
    print(f"Generated {pdf_path.relative_to(ROOT)}")
    if png:
        png_path = OUT / f"{name}.png"
        fig.savefig(png_path, dpi=300)
        print(f"Generated {png_path.relative_to(ROOT)}")
    plt.close(fig)


def cell_run(u: int, first: int, last: int) -> list[tuple[float, float]]:
    """Rectangle covering columns first..last of row u, with cells centered on integers."""
    return [(first - 0.5, u - 0.5), (last + 0.5, u - 0.5), (last + 0.5, u + 0.5), (first - 0.5, u + 0.5)]


def fig1_graph_and_clause_loads(red: list[int], loads: list[list[int]], png: bool) -> None:
    height = 3.30
    fig = plt.figure(figsize=(WIDTH, height))

    # (a) Adjacency matrix: one blue background square, merged red runs, and a white diagonal.
    ax = add_axes_inches(fig, 0.52, 0.45, 2.42, 2.42)
    runs = []
    for u in range(N):
        bits = format(red[u], f"0{N}b")[::-1]
        runs += [cell_run(u, m.start(), m.end() - 1) for m in re.finditer("1+", bits)]
    background = [(-0.5, -0.5), (N - 0.5, -0.5), (N - 0.5, N - 0.5), (-0.5, N - 0.5)]
    ax.add_collection(PolyCollection([background], facecolors=SKY, edgecolors="none", zorder=1))
    ax.add_collection(PolyCollection(runs, facecolors=VERMILLION, edgecolors=VERMILLION, linewidths=0.1, zorder=2))
    ax.add_collection(PolyCollection([cell_run(u, u, u) for u in range(N)], facecolors=WHITE,
                                     edgecolors="none", zorder=3))
    ax.set_xlim(-0.5, N - 0.5)
    ax.set_ylim(N - 0.5, -0.5)
    ax.set_xticks([0, 25, 50, 75, 100, 133])
    ax.set_yticks([0, 25, 50, 75, 100, 133])
    ax.spines[["top", "right"]].set_visible(True)
    ax.set_xlabel("Vertex")
    ax.set_ylabel("Vertex")
    ax.set_title("(a) Cremer's coloring of $K_{134}$")
    fig.legend(handles=[Patch(facecolor=VERMILLION, edgecolor=BLACK, linewidth=0.6, label="Red edge"),
                        Patch(facecolor=SKY, edgecolor=BLACK, linewidth=0.6, label="Blue edge")],
               loc="center", bbox_to_anchor=(1.73 / WIDTH, 3.18 / height), ncol=2, frameon=False,
               handlelength=1.0, handletextpad=0.4, columnspacing=1.6, borderpad=0)

    # (b, c) Number of clauses that contain each vertex, against its red degree.
    degrees = [m.bit_count() for m in red]
    for bottom, index, color, title in (
        (1.80, 0, VERMILLION, "(b) Red $K_5$ clauses per vertex"),
        (0.45, 1, SKY, "(c) Blue $K_7$ clauses per vertex"),
    ):
        ax = add_axes_inches(fig, 3.95, bottom, 2.40, 1.07)
        counts = [load[index] for load in loads]
        ax.scatter(degrees, counts, s=13, color=color, edgecolors=BLACK, linewidths=0.4, zorder=2)
        ax.scatter([degrees[133]], [counts[133]], s=62, facecolors="none", edgecolors=BLACK, linewidths=1.1, zorder=3)
        ax.set_xlim(34, 67)
        ax.set_xticks([40, 50, 60])
        ax.set_ylim(0, max(counts) * 1.10)
        ax.yaxis.set_major_locator(MaxNLocator(nbins=3, steps=[1, 2, 2.5, 5, 10], integer=True))
        ax.yaxis.set_major_formatter(FuncFormatter(lambda value, _: f"{value:,.0f}"))
        ax.set_ylabel("Clauses")
        ax.set_title(title)
        add_grid(ax, "y")
        if index == 0:
            ax.tick_params(axis="x", labelbottom=False)
        else:
            ax.set_xlabel("Red degree")
    ring = Line2D([], [], linestyle="none", marker="o", markersize=7.9, markerfacecolor="none",
                  markeredgecolor=BLACK, markeredgewidth=1.1, label="Vertex 133, withheld in the control")
    fig.legend(handles=[ring], loc="center", bbox_to_anchor=(5.15 / WIDTH, 3.18 / height), frameon=False,
               handlelength=1.0, handletextpad=0.4, borderpad=0)
    save(fig, "fig1_graph_and_clause_loads", png)


def fig2_cover_modules(covers: dict, png: bool) -> None:
    fig = plt.figure(figsize=(WIDTH, 2.15))
    for left, width, color_name, fill, title in (
        (0.62, 1.35, "Red", VERMILLION, "(a) No red $K_6$"),
        (2.62, 3.75, "Blue", SKY, "(b) No blue $K_8$"),
    ):
        nodes, branches = covers[color_name]
        ax = add_axes_inches(fig, left, 0.42, width, 1.40)
        ax.bar(range(len(nodes)), nodes, width=0.74, color=fill, edgecolor=BLACK, linewidth=0.6, zorder=2)
        for x, (count, branch) in enumerate(zip(nodes, branches)):
            ax.text(x, count + 30, str(branch), ha="center", va="bottom", zorder=3)
        ax.set_xlim(-0.6, len(nodes) - 0.4)
        ax.set_xticks(range(len(nodes)))
        ax.tick_params(axis="x", length=0)
        ax.set_ylim(0, 1800)
        ax.set_yticks([0, 500, 1000, 1500])
        ax.yaxis.set_major_formatter(FuncFormatter(lambda value, _: f"{value:,.0f}"))
        ax.set_xlabel("Module")
        ax.set_title(f"{title}: {sum(nodes):,} nodes")
        add_grid(ax, "y")
        if color_name == "Red":
            ax.set_ylabel("Cover nodes")
    save(fig, "fig2_cover_modules", png)


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate the vector figures of paper/main.tex")
    parser.add_argument("--png", action="store_true", help="also write 300-DPI PNG previews")
    args = parser.parse_args()

    for family in ("Liberation Sans", "DejaVu Sans"):
        font_manager.findfont(family, fallback_to_default=False)  # raises ValueError if absent

    red, loads = check_graph()
    covers = check_lean(red)
    check_recorded_digests()
    print("Receipt checks passed: 3 graphs, 2 formulas, 312,826 clause tests, 23 cover modules, 11 theorems")
    fig1_graph_and_clause_loads(red, loads, args.png)
    fig2_cover_modules(covers, args.png)


if __name__ == "__main__":
    main()
