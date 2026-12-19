"""The certificate module of the first rung at level 18, `CenterRung18.lean`, and the same certificates at levels 19
and 20: in the evolution from a single black cell, the Lean kernel computes the past light cone of one center cell and
reads two center cells off it.

The first rung at level k says that the center column c is not 2^k-periodic from 2^(k-1): some m >= 2^(k-1) has
c(m) != c(m + 2^k). At level 18 the witness is m = 2^17 = 131,072, with c(131,072) = 0 and c(393,216) = 1. The kernel
reads both cells off its run of the past light cone of the cell (n, 0), n = 393,216, by the step laws of
`PackedCone.lean`:

* times 0 .. n/2, the whole row, cells -s .. s at bits 0 .. 2s, stepped by x -> (x << 2) ^ ((x << 1) | x);
* times n/2 .. n, the window [-(n - s), n - s] of row s, stepped by x -> x ^ ((x >> 1) | (x >> 2)) and cut to the
  window, which loses one cell a side per step.

`schedule` splits the run at checkpoints, a multiple of 8 steps apart, so that each part costs at most `budget`
bit-steps (one cell of the packed number for one step), which bounds the kernel's memory; the reads of the center fall
on checkpoints. `cone_literals` computes the packed rows and windows at the checkpoints with Python integers, and
`module_text` prints the module: one `decide +kernel` equality per part, between a loop of 8-step rounds applied to one
checkpoint literal and the next literal, then the center cells, the rung, and the rung theorems up to that level.
`literal` writes each number as hexadecimal pieces of `chunk` bits joined by `|||` and `<<<`, because the time Lean
takes to read one literal grows faster than linearly in its length.

Levels 19 and 20 use the witnesses 2^18 = 262,144 and 2^19 + 128 = 524,416, the least witness at level 20 divisible by
16 (the reads fall on checkpoints, at multiples of 8, and the apex must be divisible by 16); their apexes are 786,432
and 1,572,992, and their modules, 8.5 MB and 67 MB, are not part of the repository, so print them outside it.

    python -m computations.center_rung              # parts of levels 18-20, center cells of level 18, 15 s
    python -m computations.center_rung --cells 19   # the center cells the certificate of level 19 reads, 1 min
    python -m computations.center_rung --cells 20   # the same for level 20, 4 min
    python -m computations.center_rung --lean 18 > Rule30Open/Complexity/CenterRung18.lean   # 10 s, 1.4 MB
    python -m computations.center_rung --lean 19 > /tmp/CenterRung19.lean                    # 1 min, 8.5 MB
    python -m computations.center_rung --lean 20 > /tmp/CenterRung20.lean                    # 3 min, 67 MB
"""

from __future__ import annotations

import argparse
import sys
import textwrap

from dataclasses import dataclass
from tqdm.auto import tqdm


@dataclass(frozen=True)
class Level:
    """The certificate of one level: its apex, its witnesses, the bit-steps per part and the bits per literal piece."""

    apex: int
    witnesses: dict[int, int]  # level k -> the witness m, with c(m) != c(m + 2^k)
    budget: int
    chunk: int


LEVELS = {
    18: Level(393216, {18: 131072}, 4 * 10**9, 16384),
    19: Level(786432, {18: 131072, 19: 262144}, 5 * 10**9, 16384),
    20: Level(1572992, {18: 131072, 19: 262144, 20: 524416}, 5 * 10**9, 8192),
}
WORDS = {17: "seventeen", 18: "eighteen", 19: "nineteen", 20: "twenty"}


def reads_of(level: Level) -> list[int]:
    """The times at which the certificate reads the center: every witness m and m + 2^k except the apex."""
    times = {m for m in level.witnesses.values()} | {m + 2**k for k, m in level.witnesses.items()}
    return sorted(times - {level.apex})


def schedule(apex: int, budget: int, reads: list[int]) -> tuple[list[int], list[int]]:
    """The checkpoints of the whole rows, 0 .. apex/2 with every read among them, and of the windows, apex/2 .. apex.

    A part of the whole rows from s runs S steps, a multiple of 8, the largest with S (2s + S) <= budget that does not
    pass the next target; a part of the windows from u runs the largest multiple of 8 with S (2(apex - u) + 1) <= budget
    and 2S <= 2(apex - u) + 1."""
    assert apex % 16 == 0, "the apex must be divisible by 16"
    half = apex // 2
    for t in reads:
        assert t % 8 == 0 and 0 < t <= half, f"a read at {t} must be a multiple of 8 in (0, apex/2]"
    rows, s = [0], 0
    for target in sorted(set(reads) | {half}):
        while s < target:
            steps = 8
            while steps + 8 <= target - s and (steps + 8) * (2 * s + steps + 8) <= budget:
                steps += 8
            s += steps
            rows.append(s)
    windows, u = [half], half
    while u < apex:
        width = 2 * (apex - u) + 1
        steps = 8
        while steps + 8 <= apex - u and (steps + 8) * width <= budget and 2 * (steps + 8) <= width:
            steps += 8
        u += steps
        windows.append(u)
    assert windows[-1] == apex
    return rows, windows


def cone_literals(apex: int, rows: list[int], windows: list[int],
                  progress: bool = False) -> tuple[dict[int, int], dict[int, int]]:
    """The packed whole rows at the checkpoints `rows` (cell -s + b at bit b) and the packed windows at the
    checkpoints `windows` (cell -(apex - u) + b at bit b), from Python integers stepped one step at a time."""
    half = apex // 2
    wanted, packed_rows = set(rows), {0: 1}
    row = 1
    for s in tqdm(range(half), desc="whole rows", file=sys.stderr, disable=not progress, mininterval=1.0):
        row = (row << 2) ^ ((row << 1) | row)  # the row at s + 1, its left end one cell further left
        if s + 1 in wanted:
            packed_rows[s + 1] = row
    wanted, packed_windows = set(windows), {half: packed_rows[half]}
    window, width = packed_rows[half], 2 * half + 1
    for u in tqdm(range(half, apex), desc="windows", file=sys.stderr, disable=not progress, mininterval=1.0):
        width -= 2
        window = (window ^ ((window >> 1) | (window >> 2))) & ((1 << width) - 1)
        if u + 1 in wanted:
            packed_windows[u + 1] = window
    assert width == 1
    return packed_rows, packed_windows


def literal(x: int, chunk: int) -> str:
    """A Lean term for the natural number x: hexadecimal pieces of `chunk` bits, the lowest first, joined by `|||`
    and `<<<`; zero pieces are left out."""
    if x.bit_length() <= chunk:
        return hex(x)
    pieces, i = [], 0
    while x >> (i * chunk):
        piece = (x >> (i * chunk)) & ((1 << chunk) - 1)
        if piece:
            pieces.append(hex(piece) if i == 0 else f"({hex(piece)} <<< {i * chunk})")
        i += 1
    return " |||\n    ".join(pieces)


def center_cells(apex: int, reads: list[int], packed_rows: dict[int, int],
                 packed_windows: dict[int, int]) -> dict[int, int]:
    """The center cells the certificate reads: bit t of the whole row at each read t, and the last window at the
    apex."""
    cells = {t: (packed_rows[t] >> t) & 1 for t in reads}
    cells[apex] = packed_windows[apex] & 1
    return cells


def certificate_text(name: str, apex: int, budget: int, chunk: int, reads: list[int],
                     progress: bool = False) -> tuple[str, dict[int, int], int]:
    """The definitions and theorems of the certificate in `namespace <name>`: the literals, the parts, and the
    theorems `center_<t>` for the reads and the apex; with the center cells and the number of parts."""
    rows, windows = schedule(apex, budget, reads)
    packed_rows, packed_windows = cone_literals(apex, rows, windows, progress)
    cells = center_cells(apex, reads, packed_rows, packed_windows)
    half = apex // 2
    out = [f"namespace {name}", "", "open PackedCone", ""]
    for s in rows:
        out += [f"/-- The row at time {s}, cells {-s} .. {s}. -/", f"def R{s} : Nat :=\n    {literal(packed_rows[s], chunk)}"]
    for u in windows[1:]:
        out += [f"/-- The window of the row at time {u}, cells {-(apex - u)} .. {apex - u}. -/",
                f"def V{u} : Nat :=\n    {literal(packed_windows[u], chunk)}"]
    out += ["", "theorem row0 : singleRow 0 = R0 := single_row_zero", ""]
    for a, b in zip(rows, rows[1:]):
        m = (b - a) // 8
        out += [f"theorem part{b} : expLoop {m} R{a} = R{b} := by decide +kernel",
                f"theorem row{b} : singleRow {b} = R{b} := single_row_next (by decide) row{a} part{b}", ""]
    out += [f"theorem win{half} : coneWin {half} {half} = R{half} := cone_win_of_row row{half}", ""]
    previous = f"R{half}"
    for a, b in zip(windows, windows[1:]):
        m = (b - a) // 8
        out += [f"theorem wpart{b} : shrLoop {m} {previous} % 2 ^ {2 * (apex - b) + 1} = V{b} := by decide +kernel",
                f"theorem win{b} : coneWin {b} {apex - b} = V{b} :=",
                f"  cone_win_next (by decide) (by decide) (by decide) win{a} wpart{b}", ""]
        previous = f"V{b}"
    for t in reads:
        out += [f"theorem center_{t} : Rule30Prize.center {t} = {'true' if cells[t] else 'false'} := by",
                f"  rw [center_of_row row{t}]", "  decide +kernel", ""]
    out += [f"theorem center_{apex} : Rule30Prize.center {apex} = {'true' if cells[apex] else 'false'} := by",
            f"  rw [center_of_cone_win win{apex}]", "  decide +kernel", "", f"end {name}"]
    return "\n".join(out), cells, len(rows) + len(windows) - 2


def module_text(top: int, progress: bool = False) -> str:
    """The module `CenterRung<top>`: the certificate of `LEVELS[top]` and the rung theorems up to level `top`."""
    level = LEVELS[top]
    name = f"CenterRung{top}"
    reads = reads_of(level)
    body, cells, parts = certificate_text(name, level.apex, level.budget, level.chunk, reads, progress)
    for k, m in level.witnesses.items():
        assert cells[m] != cells[m + 2**k], f"no rung at level {k} from the witness {m}"
    word, levels = WORDS[top], sorted(level.witnesses)
    pairs = "; ".join(f"c({m}) = {cells[m]} (`center_{m}`) and c({m + 2**k}) = {cells[m + 2**k]}"
                      f" (`center_{m + 2**k}`), so `rung_{WORDS[k]}`" for k, m in sorted(level.witnesses.items()))
    out = [
        "module",
        "",
        "public import Rule30Open.Complexity.PackedCone",
        "public import Rule30Open.Complexity.PairReading",
        "",
        "/-!",
        f"# The first rung up to level {top}: the center column is not 2^(k+1)-periodic from 2^k for k < {top}",
        "",
        *textwrap.wrap(
            f"From a single black cell, the kernel computes the past light cone of cell 0 at time {level.apex} in"
            f" {parts} parts of at most {level.budget:,} bit-steps each, by the step laws of `PackedCone`, and reads"
            f" {pairs}. With"
            f" `center_rung_le_seventeen` of `BinomialDuality` below that, `center_rung_le_{word}`: for every"
            f" k < {top} some t >= 2^k has c(t + 2^(k+1)) != c(t). `center_window_time_le_{word}`: every machine"
            " computing the center column takes more than a steps on some input of every window of 2^a inputs"
            f" above 2^(a-1), for 1 <= a <= {top} (`window_period` of `PairReading`), and `gamma_rung_le_{word}` is"
            " the dual statement for the binomial transform.",
            116, break_long_words=False, break_on_hyphens=False),
        "",
        f"Generated by `python -m computations.center_rung --lean {top}`.",
        "",
        f"The natural-language argument is `{name}.md`, beside this file.",
        "-/",
        "",
        "@[expose] public section",
        "",
        "-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.",
        "set_option Elab.async false",
        "",
        "namespace Rule30Open",
        "",
        "open Ruliology.CellularAutomata",
        "",
        body,
        "",
    ]
    for k in levels:
        m = level.witnesses[k]
        out += [f"/-- **The rung at level {k}**: c({m}) != c({m} + 2^{k}). -/",
                f"theorem rung_{WORDS[k]} : Rule30Prize.center ({m} + 2 ^ {k}) ≠ Rule30Prize.center {m} := by",
                f"  rw [show {m} + 2 ^ {k} = {m + 2**k} by decide, {name}.center_{m + 2**k}, {name}.center_{m}]",
                "  decide", ""]
    cases = ["  by_cases h : k ≤ 16", "  · exact center_rung_le_seventeen k h"]
    for k in levels:
        m = level.witnesses[k]
        if k < levels[-1]:
            cases += [f"  by_cases h{k} : k = {k - 1}", f"  · subst h{k}", f"    exact ⟨{m}, by decide, rung_{WORDS[k]}⟩"]
        else:
            cases += [f"  have h{k} : k = {k - 1} := by omega", f"  subst h{k}", f"  exact ⟨{m}, by decide, rung_{WORDS[k]}⟩"]
    out += [
        f"/-- **The first rung up to level {top}**: for `k < {top}` the center column is not `2^(k+1)`-periodic from",
        f"`2^k` (`center_rung_le_seventeen` for `k ≤ 16`). -/",
        f"theorem center_rung_le_{word} (k : Nat) (hk : k ≤ {top - 1}) :",
        "    ∃ t, 2 ^ k ≤ t ∧ Rule30Prize.center (t + 2 ^ (k + 1)) ≠ Rule30Prize.center t := by",
        *cases,
        "",
        f"/-- **Every machine computing the center column takes more than `a` steps on some input of every window",
        f"`[A, A + 2^a)` above `2^(a-1)`, for `1 ≤ a ≤ {top}`**: `window_period` with `center_rung_le_{word}`. -/",
        f"theorem center_window_time_le_{word} {{M : Rule30Problem3.Machine}} {{T : Nat → Nat}}",
        "    (hM : Rule30Problem3.Computes M Rule30Prize.center T)",
        f"    {{a A : Nat}} (ha : 1 ≤ a) (ha{top} : a ≤ {top}) (hA : 2 ^ (a - 1) ≤ A) :",
        "    ∃ n, A ≤ n ∧ n < A + 2 ^ a ∧ a + 1 ≤ T n := by",
        "  refine Classical.byContradiction fun hno => ?_",
        "  have hwin : ∀ n, A ≤ n → n < A + 2 ^ a → T n ≤ a := fun n h1 h2 =>",
        "    Nat.le_of_not_lt fun hlt => hno ⟨n, h1, h2, hlt⟩",
        "  have hper := window_period hM hA hwin",
        f"  obtain ⟨t, ht, hne⟩ := center_rung_le_{word} (a - 1) (by omega)",
        "  rw [Nat.sub_add_cancel ha] at hne",
        "  exact hne (hper t ht)",
        "",
        f"/-- **The dual rung up to level {top}**: for `k < {top}`, `gamma` is not `2^k`-periodic from `2^(k+1)`. -/",
        f"theorem gamma_rung_le_{word} (k : Nat) (hk : k ≤ {top - 1}) :",
        "    ∃ n, 2 ^ (k + 1) ≤ n ∧ BinomialDuality.gamma (n + 2 ^ k) ≠ BinomialDuality.gamma n :=",
        f"  (center_binomial_rung_iff k).1 (center_rung_le_{word} k hk)",
        "",
        "end Rule30Open",
        "",
    ]
    return "\n".join(out)


def level_cells(top: int, progress: bool = False) -> dict[int, int]:
    """The center cells that the certificate of `LEVELS[top]` reads, from its cone run in Python."""
    level = LEVELS[top]
    reads = reads_of(level)
    rows, windows = schedule(level.apex, level.budget, reads)
    packed_rows, packed_windows = cone_literals(level.apex, rows, windows, progress)
    return center_cells(level.apex, reads, packed_rows, packed_windows)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--lean", type=int, choices=sorted(LEVELS), help="print the module of this level")
    parser.add_argument("--cells", type=int, choices=sorted(LEVELS), help="print the center cells this level reads")
    args = parser.parse_args()
    if args.lean is not None:
        sys.stdout.write(module_text(args.lean, progress=True))
        return
    if args.cells is not None:
        cells = level_cells(args.cells, progress=True)
        print(f"level {args.cells}: center cells {cells}")
        for k, m in sorted(LEVELS[args.cells].witnesses.items()):
            print(f"  level {k}: c({m}) = {cells[m]}, c({m + 2**k}) = {cells[m + 2**k]}")
        return

    for top, level in LEVELS.items():
        reads = reads_of(level)
        rows, windows = schedule(level.apex, level.budget, reads)
        cost = sum((b - a) * (a + b + 1) for a, b in zip(rows, rows[1:]))
        cost += sum((b - a) * (2 * (level.apex - a) + 1) for a, b in zip(windows, windows[1:]))
        print(f"level {top}: apex {level.apex}, reads {reads}, {len(rows) - 1} whole-row parts and"
              f" {len(windows) - 1} window parts, about {cost:.3e} bit-steps")
    level = LEVELS[18]
    reads = reads_of(level)
    rows, windows = schedule(level.apex, level.budget, reads)
    packed_rows, packed_windows = cone_literals(level.apex, rows, windows, progress=True)
    cells = center_cells(level.apex, reads, packed_rows, packed_windows)
    bits = sum(packed_rows[s].bit_length() for s in rows) + sum(packed_windows[u].bit_length() for u in windows[1:])
    print(f"level 18: center cells {cells}; {bits} bits in the literals")


if __name__ == "__main__":
    main()
