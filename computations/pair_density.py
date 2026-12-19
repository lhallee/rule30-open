"""The white density of two and four adjacent columns: the tables and the text of
`Rule30Open.Foundations.QuadWhiteDensity` and `Rule30Open.Foundations.PairStability`, the critical graphs of the strip
graphs and their lifts, the periodic extensions of the core pair to the right, and the column map that shows that the
core pair has no time-periodic right extension.

The strip graph G(J, k) is the graph of `strip_cycle_mean`: a state is the cells a .. a+J+k-1 at one time (cell a the
most significant bit), and a step goes to the next state for each value of the free cells a - 1 and a + J + k. A cycle
of mean A/B (white cells of the strip per step) is a cycle of weight 0 for the weight B * whites - A. When Bellman-Ford
converges for that weight, the least cycle mean is at least A/B, and the critical graph (the tight edges inside a
strongly connected part with a cycle) holds exactly the edges on cycles of weight 0, so it is nonempty exactly when the
least cycle mean is A/B. For two columns at A/B = 10/18 per step (5/18 per cell) the critical graph of G(2, 4) is the
core: 12 states and 15 edges, layered modulo 9, whose columns a, a + 1 read the core pair x = 011111111,
y = 110101010 (time 0 first, 1 black).

- `quad_table`: the potential of QuadWhiteDensity, `strip_cycle_mean.potential(4, 4, 11, 28)` divided by 4, on the cells
  a + 1 .. a + 7 (it does not depend on cell a).
- `critical`: the critical graph of G(J, k) in Python. `core`, `core_layers`: the core and its layering.
- `stability`: the least factor K and the potential of PairStability, `phi(next) + 10 K + [step not a core edge] <=
  phi(now) + 18 K (white cells of a, a + 1)`.
- `quad_fields`, `stability_fields`: the generated parts of the two Lean modules (tables and constants), which
  `emit_quad` and `emit_stability` put into the text of the modules.
- `strip_levels`: `pair_density.c`, the critical graph of G(J, k0) found directly and then lifted to the levels up to
  k1, with the number of its states and the number of their projections onto the first m columns.
- `lift_python`, `core_cycles`: the same lift in Python for small levels, and the simple cycles of the core.
- `column_map`, `preperiod`: the leftward column map F(u, v) = (w, u), w(t) = u(t + 1) xor (u(t) or v(t)), on pairs of
  words of one period (`space_time_periodic.column_map`), and the preperiod and cycle length of the F-orbit of a pair.
- `extension`: `pair_density_extension.c`, the longest periodic extension of period P of the core pair to the right: a
  list of columns of period P whose first two are the core pair, whose inner columns obey Rule 30 with their two
  neighbors, and whose last column has a right neighbor at every time. `EXTENSION36` is the extension of 87 columns
  of period 36 that it prints, and `check_extension` checks an extension independently.
- `quad_words`: the four-column words of the closed walks of length P of the critical graph of G(4, k) at 11/7, and
  whether the right pair of each lies on a cycle of F.

    python -m computations.pair_density tables                      # tab4, the core, the stability table: 1 s
    python -m computations.pair_density --lean QuadWhiteDensity > Rule30Open/Foundations/QuadWhiteDensity.lean
    python -m computations.pair_density --lean PairStability > Rule30Open/Foundations/PairStability.lean
    python -m computations.pair_density levels 2 0 3 1 2            # G(2, k), k <= 3: mean 1/2 per step, 1/4 per cell
    python -m computations.pair_density direct 2 4 20 10 18         # G(2, k), 4 <= k <= 20, each found directly: 10 s
    python -m computations.pair_density levels 2 4 40 10 18         # the lift of G(2, 4) to level 40: 5 s
    python -m computations.pair_density levels 2 4 49 10 18         # to level 49: about 2 minutes and 3.5 GB
    python -m computations.pair_density levels 4 0 3 3 2            # G(4, k), k <= 3: mean 3/2 per step, 3/8 per cell
    python -m computations.pair_density direct 4 4 18 11 7          # G(4, k), 4 <= k <= 18 at 11/7 per step: 15 s
    python -m computations.pair_density levels 4 4 30 11 7          # the lift of G(4, 4) to level 30: 20 s, 0.5 GB
    python -m computations.pair_density left                        # the F-orbit of the core pair: 1 s
    python -m computations.pair_density right                       # EXTENSION36 checked: 1 s
    python -m computations.pair_density right 9 18 27               # the longest periodic extensions: 2 s
    python -m computations.pair_density right 36 --path             # the extension of 87 columns: 1 minute, 1.7 GB
    python -m computations.pair_density words 4 35                  # the four-column words to P = 35: 3 minutes, 1.2 GB
"""

from __future__ import annotations

import argparse
import subprocess
import sys
import numpy as np

from collections import defaultdict
from functools import cache
from pathlib import Path
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from tqdm.auto import tqdm

from computations.strip_cycle_mean import graph, potential


X = "011111111"  # the core pair: column a, read from time 0, 1 black
Y = "110101010"  # column a + 1
LEAN_DIR = Path(__file__).resolve().parents[1] / "Rule30Open" / "Foundations"


@cache
def _strip_binary() -> Path:
    """computations/pair_density.c, compiled once and kept for later processes (`c_programs.compiled`)."""
    from computations.c_programs import compiled
    return compiled("pair_density", ("-O2",))


@cache
def _extension_binary() -> Path:
    """computations/pair_density_extension.c, compiled once and kept for later processes (`c_programs.compiled`)."""
    from computations.c_programs import compiled
    return compiled("pair_density_extension", ("-O2",))


# --- the tables of the Lean modules -------------------------------------------------------------------------------


def quad_table() -> list[int]:
    """The potential of QuadWhiteDensity on the cells a + 1 .. a + 7 (cell a + 1 the most significant bit):
    psi(next) + 11 <= psi(now) + 7 (white cells of a .. a + 3) on every step of G(4, 4)."""
    phi = potential(4, 4, 11, 28)  # weights 28 whites - 44 = 4 (7 whites - 11)
    values = [phi[i] for i in range(256)]
    assert all(v % 4 == 0 for v in values)
    table = [v // 4 for v in values]
    assert table[:128] == table[128:], "the potential depends on cell a"
    return table[:128]


def edges(J: int, k: int) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """The edges of G(J, k) as arrays (source, target, white cells of the strip at the source, right input)."""
    src, dst, wt = graph(J, k)  # each (4 N,), blocks of N for (fl, fr) = (0, 0), (0, 1), (1, 0), (1, 1)
    N = 1 << (J + k)
    fr = (np.arange(4 * N) // N) % 2  # (4 N,)
    return src, dst, wt, fr


def shortest(src: np.ndarray, dst: np.ndarray, w: np.ndarray, N: int) -> np.ndarray | None:
    """Bellman-Ford from the all-zero potential for the weights w, shifted to least value 0; None on a negative
    cycle. Then d[dst] <= d[src] + w on every edge."""
    d = np.zeros(N, dtype=np.int64)  # (N,)
    for _ in range(N + 1):
        nd = d.copy()  # (N,)
        np.minimum.at(nd, dst, d[src] + w)
        if np.array_equal(nd, d):
            return d - d.min()
        d = nd
    return None


def critical(J: int, k: int, A: int, B: int) -> set[tuple[int, int, int]] | None:
    """The critical graph of G(J, k) for the weight B * whites - A, as edges (state, next state, right input); None
    when some cycle has negative weight."""
    src, dst, wt, fr = edges(J, k)
    N = 1 << (J + k)
    w = B * wt - A  # (4 N,)
    d = shortest(src, dst, w, N)
    if d is None:
        return None
    tight = d[dst] == d[src] + w  # (4 N,)
    ts, td = src[tight], dst[tight]  # (m,) each, the m tight edges
    _, lab = connected_components(csr_matrix((np.ones(len(ts)), (ts, td)), shape=(N, N)), directed=True,
                                  connection="strong")  # (N,), the strongly connected part of each state
    size = np.bincount(lab)  # (parts,)
    keep = (lab[ts] == lab[td]) & ((size[lab[ts]] > 1) | (ts == td))  # (m,)
    return {(int(a), int(b), int(f)) for a, b, f in zip(ts[keep], td[keep], fr[tight][keep])}


def core() -> tuple[list[int], list[tuple[int, int]]]:
    """The core: the states and the (state, next state) edges of the critical graph of G(2, 4) at 5/18."""
    crit = critical(2, 4, 10, 18)
    assert crit is not None
    pairs = sorted({(s, d) for s, d, _ in crit})
    return sorted({s for s, _ in pairs} | {d for _, d in pairs}), pairs


def core_layers(states: list[int], pairs: list[tuple[int, int]]) -> dict[int, int]:
    """The layer l in Z/9 of each core state, with every core edge from layer l to l + 1 and the cells a, a + 1 of a
    state of layer l equal to x(l), y(l)."""
    x, y = [int(c) for c in X], [int(c) for c in Y]
    start = states[0]
    for l0 in range(9):
        layer = {start: l0}
        todo, good = [start], True
        while todo and good:
            u = todo.pop()
            for a, b in pairs:
                for p, q, dl in ((a, b, 1), (b, a, -1)):
                    if p != u:
                        continue
                    lq = (layer[u] + dl) % 9
                    if q in layer:
                        good = good and layer[q] == lq
                    else:
                        layer[q] = lq
                        todo.append(q)
        if good and len(layer) == len(states) and all((s >> 5, (s >> 4) & 1) == (x[layer[s]], y[layer[s]])
                                                      for s in states):
            return layer
    raise ValueError("the core is not layered with the pair (x, y)")


def stability() -> tuple[int, list[int], list[tuple[int, int]]]:
    """The least K with an integer potential phi on the 64 states (the cells a .. a + 5) of G(2, 4) such that
    phi(next) + 10 K + [step not a core edge] <= phi(now) + 18 K (white cells of a, a + 1) on every step of G(2, 4);
    returns K, the table of phi shifted to least value 0, and the core edges."""
    _, pairs = core()
    src, dst, wt, _ = edges(2, 4)
    bad = np.array([0 if (int(s), int(d)) in set(pairs) else 1 for s, d in zip(src, dst)])  # (256,)
    for K in range(1, 40):
        d = shortest(src, dst, K * (18 * wt - 10) - bad, 64)  # (64,), or None
        if d is not None:
            table = [int(v) for v in d]
            assert all(table[b] + 10 * K + c <= table[a] + 18 * K * w for a, b, w, c in zip(src, dst, wt, bad))
            return K, table, pairs
    raise ValueError("no factor up to 39")


# --- the text of the Lean modules ---------------------------------------------------------------------------------


def lean_list(values: list[int] | list[str], indent: str = "  ", width: int = 118, first: int = 0) -> str:
    """A Lean list literal, broken into lines of at most `width` characters; the first line starts at column
    `first` and the others at the indentation `indent`."""
    lines, line, room = [], "[", width - first
    for i, v in enumerate(values):
        item = f"{v}" + (", " if i + 1 < len(values) else "]")
        if len(line) + len(item.rstrip()) > room:
            lines.append(line.rstrip())
            line, room = indent, width
        line += item
    lines.append(line)
    return "\n".join(lines)


QUAD = '''module

public import Rule30Open.Foundations.PairWhiteDensity

/-!
# Four adjacent columns of every orbit are at least 11/28 white

In every orbit of Rule 30 (any initial row), the columns `a .. a + 3` have `W` white cells at the
times `0 .. n - 1` with `11 n ≤ 7 W + 15` (`quad_white`), so lower white density at least `11/28`.
The proof is the one of `PairWhiteDensity.pair_white` with four columns and four more to their right:
a table `psi7` on the seven cells `a + 1 .. a + 7`, with values in `[0, 15]`, satisfies

  `psi7(next) + 11 ≤ psi7(now) + 7 (white cells of a .. a + 3 now)`

for every value of the nine cells `a .. a + 8` (`quad_step`, 512 cases by `decide`), and the sum over
the times telescopes (`quad_aux`). The table is the shortest-path potential of the strip graph at
the cycle mean `11/7` white cells per step, printed with this module by
`python -m computations.pair_density --lean QuadWhiteDensity`.

The natural-language argument is `QuadWhiteDensity.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open
namespace QuadWhiteDensity

open Ruliology.CellularAutomata.Rule30Jen
open PairWhiteDensity (wh bit IsOrbit nxt)

/-- The potential of the cells `a + 1 .. a + 7`, indexed with cell `a + 1` as the most significant bit. -/
def tab4 : List Nat := TABLE

/-- The potential of seven cells. -/
def psi7 (c1 c2 c3 c4 c5 c6 c7 : Bool) : Nat :=
  tab4.getD (64 * bit c1 + 32 * bit c2 + 16 * bit c3 + 8 * bit c4 + 4 * bit c5 + 2 * bit c6 + bit c7) 0

theorem psi7_le (c1 c2 c3 c4 c5 c6 c7 : Bool) : psi7 c1 c2 c3 c4 c5 c6 c7 ≤ MAX := by
  revert c1 c2 c3 c4 c5 c6 c7
  decide

/-- **One step for four columns**: `psi(next) + 11 ≤ psi(now) + 7 (white cells of a .. a + 3)`, whatever
the cells `a` (beyond its white count) and `a + 8` are. -/
theorem quad_step (p0 p1 p2 p3 p4 p5 p6 p7 r : Bool) :
    psi7 (rule p0 p1 p2) (rule p1 p2 p3) (rule p2 p3 p4) (rule p3 p4 p5) (rule p4 p5 p6) (rule p5 p6 p7)
        (rule p6 p7 r) + 11 ≤
      psi7 p1 p2 p3 p4 p5 p6 p7 + 7 * (wh p0 + wh p1 + wh p2 + wh p3) := by
  revert p0 p1 p2 p3 p4 p5 p6 p7 r
  decide

/-- White cells of the columns `a .. a + 3` at the times `0 .. n - 1`. -/
def quadW (f : Nat → Int → Bool) (a : Int) : Nat → Nat
  | 0 => 0
  | n + 1 => quadW f a n + wh (f n a) + wh (f n (a + 1)) + wh (f n (a + 2)) + wh (f n (a + 3))

/-- The potential of the row at time `n`. -/
def pot4 (f : Nat → Int → Bool) (a : Int) (n : Nat) : Nat :=
  psi7 (f n (a + 1)) (f n (a + 2)) (f n (a + 3)) (f n (a + 4)) (f n (a + 5)) (f n (a + 6)) (f n (a + 7))

theorem quad_aux (f : Nat → Int → Bool) (hf : IsOrbit f) (a : Int) :
    ∀ n, 11 * n + pot4 f a n ≤ pot4 f a 0 + 7 * quadW f a n
  | 0 => by simp [quadW]
  | n + 1 => by
    have ih := quad_aux f hf a n
    have h := quad_step (f n a) (f n (a + 1)) (f n (a + 2)) (f n (a + 3)) (f n (a + 4)) (f n (a + 5))
      (f n (a + 6)) (f n (a + 7)) (f n (a + 8))
    have e1 := nxt f hf n a (a + 1) (a + 2) (a + 1) (by omega) (by omega) (by omega)
    have e2 := nxt f hf n (a + 1) (a + 2) (a + 3) (a + 2) (by omega) (by omega) (by omega)
    have e3 := nxt f hf n (a + 2) (a + 3) (a + 4) (a + 3) (by omega) (by omega) (by omega)
    have e4 := nxt f hf n (a + 3) (a + 4) (a + 5) (a + 4) (by omega) (by omega) (by omega)
    have e5 := nxt f hf n (a + 4) (a + 5) (a + 6) (a + 5) (by omega) (by omega) (by omega)
    have e6 := nxt f hf n (a + 5) (a + 6) (a + 7) (a + 6) (by omega) (by omega) (by omega)
    have e7 := nxt f hf n (a + 6) (a + 7) (a + 8) (a + 7) (by omega) (by omega) (by omega)
    have hp : pot4 f a (n + 1) = psi7 (rule (f n a) (f n (a + 1)) (f n (a + 2)))
        (rule (f n (a + 1)) (f n (a + 2)) (f n (a + 3)))
        (rule (f n (a + 2)) (f n (a + 3)) (f n (a + 4)))
        (rule (f n (a + 3)) (f n (a + 4)) (f n (a + 5)))
        (rule (f n (a + 4)) (f n (a + 5)) (f n (a + 6)))
        (rule (f n (a + 5)) (f n (a + 6)) (f n (a + 7)))
        (rule (f n (a + 6)) (f n (a + 7)) (f n (a + 8))) := by
      unfold pot4; rw [e1, e2, e3, e4, e5, e6, e7]
    have hq : pot4 f a n = psi7 (f n (a + 1)) (f n (a + 2)) (f n (a + 3)) (f n (a + 4))
        (f n (a + 5)) (f n (a + 6)) (f n (a + 7)) := rfl
    simp only [quadW]
    omega

/-- **Every four adjacent columns of every orbit**: `11 n ≤ 7 W + 15`, so the strip has lower white
density at least `11/28`. -/
theorem quad_white (f : Nat → Int → Bool) (hf : IsOrbit f) (a : Int) (n : Nat) :
    11 * n ≤ 7 * quadW f a n + MAX := by
  have h := quad_aux f hf a n
  have : pot4 f a 0 ≤ MAX := psi7_le _ _ _ _ _ _ _
  omega

end QuadWhiteDensity
end Rule30Open
'''


STABILITY = '''module

public import Rule30Open.Foundations.PairWhiteDensity

/-!
# Two adjacent columns near the white density 5/18 follow one periodic pair

`PairWhiteDensity.pair_white` gives `10 n ≤ 18 W + 18` for the white cells `W` of two adjacent
columns `a, a + 1` at the times `0 .. n - 1`. Here every step at which the state of the cells
`a .. a + 5` does not move along one of FIFTEEN core edges costs extra, and along core edges the pair
is the pair of period 9

  `x = 011111111`, `y = 110101010`  (`1` black, time `0` first; column `a` reads `x`, column `a + 1` reads `y`).

* `pair_stability`: `TWENTY n + B ≤ THIRTYSIX W + MAX`, where `B` counts the steps `t < n` that do not move along a
  core edge (`badCount`).
* `core_run`: along `m ≥ 1` consecutive steps on core edges from the time `t`, the columns `a, a + 1`
  at the times `t .. t + m` read `x, y` from one phase on.

The core edges are the edges of the strip graph of the cells `a .. a + 5` (`PairWhiteDensity.md`) on
its cycles of mean exactly `5/18` per cell, layered modulo 9 (`core_edge_layer`, `core_state_pair`).
The tables are printed with this module by `python -m computations.pair_density --lean PairStability`.
So if `W ≤ 5 n / 9 + ε n`, all but at most `THIRTYSIX ε n + MAX` of the steps are on core edges, and
along each run of steps on core edges the pair reads `(x, y)`.

The natural-language argument is `PairStability.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open
namespace PairStability

open Ruliology.CellularAutomata.Rule30Jen
open PairWhiteDensity (wh bit IsOrbit nxt pairW)

/-- The index of six cells, the first the most significant bit. -/
def idx6 (c0 c1 c2 c3 c4 c5 : Bool) : Nat :=
  32 * bit c0 + 16 * bit c1 + 8 * bit c2 + 4 * bit c3 + 2 * bit c4 + bit c5

/-- The core edges, as pairs (index of the state now, index of the state next) of states of the cells
`a .. a + 5`. -/
def coreEdges : List (Nat × Nat) :=
  EDGES

/-- `1` for a step that is not a core edge. -/
def bad (i j : Nat) : Nat := if (i, j) ∈ coreEdges then 0 else 1

/-- The potential of the state of the cells `a .. a + 5`, shortest paths for the weights
`K (18 (white cells of a, a + 1) - 10) - bad` with `K = FACTOR`. -/
def tabS : List Nat := TABLE

/-- The potential of six cells. -/
def phi6 (c0 c1 c2 c3 c4 c5 : Bool) : Nat := tabS.getD (idx6 c0 c1 c2 c3 c4 c5) 0

theorem phi6_le (c0 c1 c2 c3 c4 c5 : Bool) : phi6 c0 c1 c2 c3 c4 c5 ≤ MAX := by
  revert c0 c1 c2 c3 c4 c5
  decide

/-- **One step**: `phi(next) + TWENTY + bad ≤ phi(now) + THIRTYSIX (white cells of a, a + 1)` for all values of
the cells `a - 1 .. a + 6` (256 cases). -/
theorem stab_step (l p0 p1 p2 p3 p4 p5 r : Bool) :
    phi6 (rule l p0 p1) (rule p0 p1 p2) (rule p1 p2 p3) (rule p2 p3 p4) (rule p3 p4 p5) (rule p4 p5 r) + TWENTY +
        bad (idx6 p0 p1 p2 p3 p4 p5)
          (idx6 (rule l p0 p1) (rule p0 p1 p2) (rule p1 p2 p3) (rule p2 p3 p4) (rule p3 p4 p5) (rule p4 p5 r)) ≤
      phi6 p0 p1 p2 p3 p4 p5 + THIRTYSIX * (wh p0 + wh p1) := by
  revert l p0 p1 p2 p3 p4 p5 r
  decide

/-- The index of the state of the cells `a .. a + 5` at the time `t`. -/
def stateAt (f : Nat → Int → Bool) (a : Int) (t : Nat) : Nat :=
  idx6 (f t a) (f t (a + 1)) (f t (a + 2)) (f t (a + 3)) (f t (a + 4)) (f t (a + 5))

/-- The number of steps `t < n` that do not move along a core edge. -/
def badCount (f : Nat → Int → Bool) (a : Int) : Nat → Nat
  | 0 => 0
  | n + 1 => badCount f a n + bad (stateAt f a n) (stateAt f a (n + 1))

/-- The potential of the state at the time `n`. -/
def phiW (f : Nat → Int → Bool) (a : Int) (n : Nat) : Nat :=
  phi6 (f n a) (f n (a + 1)) (f n (a + 2)) (f n (a + 3)) (f n (a + 4)) (f n (a + 5))

theorem stab_aux (f : Nat → Int → Bool) (hf : IsOrbit f) (a : Int) :
    ∀ n, TWENTY * n + badCount f a n + phiW f a n ≤ phiW f a 0 + THIRTYSIX * pairW f a n
  | 0 => by simp [badCount, pairW]
  | n + 1 => by
    have ih := stab_aux f hf a n
    have h := stab_step (f n (a - 1)) (f n a) (f n (a + 1)) (f n (a + 2)) (f n (a + 3)) (f n (a + 4))
      (f n (a + 5)) (f n (a + 6))
    have e0 := nxt f hf n (a - 1) a (a + 1) a (by omega) (by omega) (by omega)
    have e1 := nxt f hf n a (a + 1) (a + 2) (a + 1) (by omega) (by omega) (by omega)
    have e2 := nxt f hf n (a + 1) (a + 2) (a + 3) (a + 2) (by omega) (by omega) (by omega)
    have e3 := nxt f hf n (a + 2) (a + 3) (a + 4) (a + 3) (by omega) (by omega) (by omega)
    have e4 := nxt f hf n (a + 3) (a + 4) (a + 5) (a + 4) (by omega) (by omega) (by omega)
    have e5 := nxt f hf n (a + 4) (a + 5) (a + 6) (a + 5) (by omega) (by omega) (by omega)
    have hp : phiW f a (n + 1) = phi6 (rule (f n (a - 1)) (f n a) (f n (a + 1)))
        (rule (f n a) (f n (a + 1)) (f n (a + 2))) (rule (f n (a + 1)) (f n (a + 2)) (f n (a + 3)))
        (rule (f n (a + 2)) (f n (a + 3)) (f n (a + 4))) (rule (f n (a + 3)) (f n (a + 4)) (f n (a + 5)))
        (rule (f n (a + 4)) (f n (a + 5)) (f n (a + 6))) := by
      unfold phiW; rw [e0, e1, e2, e3, e4, e5]
    have hw : stateAt f a (n + 1) = idx6 (rule (f n (a - 1)) (f n a) (f n (a + 1)))
        (rule (f n a) (f n (a + 1)) (f n (a + 2))) (rule (f n (a + 1)) (f n (a + 2)) (f n (a + 3)))
        (rule (f n (a + 2)) (f n (a + 3)) (f n (a + 4))) (rule (f n (a + 3)) (f n (a + 4)) (f n (a + 5)))
        (rule (f n (a + 4)) (f n (a + 5)) (f n (a + 6))) := by
      unfold stateAt; rw [e0, e1, e2, e3, e4, e5]
    have hq : phiW f a n = phi6 (f n a) (f n (a + 1)) (f n (a + 2)) (f n (a + 3)) (f n (a + 4))
        (f n (a + 5)) := rfl
    have hwn : stateAt f a n = idx6 (f n a) (f n (a + 1)) (f n (a + 2)) (f n (a + 3)) (f n (a + 4))
        (f n (a + 5)) := rfl
    simp only [badCount, pairW]
    rw [hw, hwn]
    omega

/-- **Stability of 5/18**: for every orbit, every column `a` and every `n`, `TWENTY n + B ≤ THIRTYSIX W + MAX`,
where `W` counts the white cells of the columns `a, a + 1` at the times `0 .. n - 1` and `B` the steps
among them that do not move along a core edge. -/
theorem pair_stability (f : Nat → Int → Bool) (hf : IsOrbit f) (a : Int) (n : Nat) :
    TWENTY * n + badCount f a n ≤ THIRTYSIX * pairW f a n + MAX := by
  have h := stab_aux f hf a n
  have : phiW f a 0 ≤ MAX := phi6_le _ _ _ _ _ _
  omega

/-! ### Along core edges the pair is `(x, y)` -/

/-- The pair of period 9: column `a` reads `x = 011111111`, column `a + 1` reads `y = 110101010`
(`true` is black). -/
def xs : List Bool := [false, true, true, true, true, true, true, true, true]
def ys : List Bool := [true, true, false, true, false, true, false, true, false]

/-- The phase of a core state (the other entries are not used). -/
def layerTab : List Nat := LAYERS

def layerOf (i : Nat) : Nat := layerTab.getD i 0 % 9

/-- The core states. -/
def coreStates : List Nat := STATES

/-- **Core edges go from one phase to the next.** -/
theorem core_edge_layer : ∀ e ∈ coreEdges, layerOf e.2 = (layerOf e.1 + 1) % 9 := by decide

theorem core_edge_states : ∀ e ∈ coreEdges, e.1 ∈ coreStates ∧ e.2 ∈ coreStates := by decide

/-- **A core state of phase `l` has the cells `x(l), y(l)` in the columns `a, a + 1`.** -/
theorem core_state_pair (c0 c1 c2 c3 c4 c5 : Bool) :
    idx6 c0 c1 c2 c3 c4 c5 ∈ coreStates →
      c0 = xs.getD (layerOf (idx6 c0 c1 c2 c3 c4 c5)) false ∧
        c1 = ys.getD (layerOf (idx6 c0 c1 c2 c3 c4 c5)) false := by
  revert c0 c1 c2 c3 c4 c5
  decide

theorem mem_of_bad_zero {i j : Nat} (h : bad i j = 0) : (i, j) ∈ coreEdges := by
  unfold bad at h
  split at h
  · assumption
  · exact absurd h (by decide)

/-- Along `m ≥ 1` consecutive steps on core edges from the time `t` the states stay in the core and their phase
advances by one per step. -/
theorem core_run_layer (f : Nat → Int → Bool) (a : Int) (t m : Nat) (hm : 1 ≤ m)
    (h : ∀ k, k < m → bad (stateAt f a (t + k)) (stateAt f a (t + k + 1)) = 0) :
    ∀ k, k ≤ m → stateAt f a (t + k) ∈ coreStates ∧
      layerOf (stateAt f a (t + k)) = (layerOf (stateAt f a t) + k) % 9
  | 0, _ => by
    refine ⟨?_, ?_⟩
    · have e := mem_of_bad_zero (h 0 (by omega))
      exact (core_edge_states _ e).1
    · have : layerOf (stateAt f a t) < 9 := Nat.mod_lt _ (by decide)
      simp only [Nat.add_zero]
      omega
  | k + 1, hk => by
    have ih := core_run_layer f a t m hm h k (by omega)
    have e := mem_of_bad_zero (h k (by omega))
    have hs := (core_edge_states _ e).2
    have hl := core_edge_layer _ e
    simp only at hs hl
    refine ⟨hs, ?_⟩
    show layerOf (stateAt f a (t + k + 1)) = _
    rw [hl, ih.2]
    omega

/-- **Core runs follow `(x, y)`**: along `m ≥ 1` consecutive steps on core edges from the time `t`, the
columns `a, a + 1` at the times `t .. t + m` are `x, y` read from the phase of the state at the time `t`. -/
theorem core_run (f : Nat → Int → Bool) (a : Int) (t m : Nat) (hm : 1 ≤ m)
    (h : ∀ k, k < m → bad (stateAt f a (t + k)) (stateAt f a (t + k + 1)) = 0) (k : Nat) (hk : k ≤ m) :
    f (t + k) a = xs.getD ((layerOf (stateAt f a t) + k) % 9) false ∧
      f (t + k) (a + 1) = ys.getD ((layerOf (stateAt f a t) + k) % 9) false := by
  have hr := core_run_layer f a t m hm h k hk
  have hp := core_state_pair (f (t + k) a) (f (t + k) (a + 1)) (f (t + k) (a + 2)) (f (t + k) (a + 3))
    (f (t + k) (a + 4)) (f (t + k) (a + 5)) hr.1
  have e : stateAt f a (t + k) = idx6 (f (t + k) a) (f (t + k) (a + 1)) (f (t + k) (a + 2)) (f (t + k) (a + 3))
    (f (t + k) (a + 4)) (f (t + k) (a + 5)) := rfl
  rw [← e, hr.2] at hp
  exact hp

end PairStability
end Rule30Open
'''


def fill(template: str, fields: dict[str, str]) -> str:
    """The template with each key of `fields` replaced by its value, in the order of `fields`."""
    for key, value in fields.items():
        template = template.replace(key, value)
    return template


def quad_fields() -> dict[str, str]:
    """The generated parts of QuadWhiteDensity.lean: the list literal of `tab4` and its largest value."""
    table = quad_table()
    return {"TABLE": lean_list(table, first=len("def tab4 : List Nat := ")), "MAX": str(max(table))}


def emit_quad() -> str:
    """The text of Rule30Open/Foundations/QuadWhiteDensity.lean."""
    return fill(QUAD, quad_fields())


def stability_fields() -> dict[str, str]:
    """The generated parts of PairStability.lean: the list literals of `coreEdges`, `tabS`, `layerTab` and
    `coreStates`, and the constants of the step inequality."""
    K, table, pairs = stability()
    states, _ = core()
    layer = core_layers(states, pairs)
    layers = [layer.get(i, 0) for i in range(64)]
    return {"EDGES": lean_list([f"({a}, {b})" for a, b in pairs], indent="   ", first=2),
            "TABLE": lean_list(table, first=len("def tabS : List Nat := ")),
            "LAYERS": lean_list(layers, first=len("def layerTab : List Nat := ")),
            "STATES": lean_list(states, first=len("def coreStates : List Nat := ")),
            "FIFTEEN": str(len(pairs)), "TWENTY": str(10 * K), "THIRTYSIX": str(18 * K), "FACTOR": str(K),
            "MAX": str(max(table))}


def emit_stability() -> str:
    """The text of Rule30Open/Foundations/PairStability.lean."""
    return fill(STABILITY, stability_fields())


# --- critical graphs, lifts and cycles ----------------------------------------------------------------------------


def strip_levels(J: int, k0: int, k1: int, A: int, B: int, ms: tuple[int, ...] = ()) -> list[dict[str, object]]:
    """Run pair_density.c: the critical graph of G(J, k0) at A/B found directly, then lifted to the levels up to k1.
    Returns one record per level: 'level', 'states', 'edges' and 'proj' (m -> distinct projections onto the cells
    a .. a+m-1); an empty list when some cycle of G(J, k0) has mean below A/B."""
    out = subprocess.run([str(_strip_binary()), str(J), str(k0), str(k1), str(A), str(B), *map(str, ms)],
                         check=True, capture_output=True, text=True).stdout
    levels: list[dict[str, object]] = []
    for line in out.splitlines():
        if line.startswith("level"):
            parts = line.split()
            proj = {int(m): int(c) for m, c in (p.split(":") for p in parts[parts.index("proj") + 1:])}
            levels.append({"level": int(parts[1]), "states": int(parts[3]), "edges": int(parts[5]), "proj": proj})
    return levels


def lift_python(crit: set[tuple[int, int, int]]) -> set[tuple[int, int, int]]:
    """One level of the lift in Python: the critical part of the lifts of the critical edges (s, s2, fr) of a level,
    (2 s + fr, 2 s2 + (last(s) xor (fr or f)), f) for f = 0, 1."""
    lifted = {((s << 1) | fr, (s2 << 1) | ((s & 1) ^ (fr | f)), f) for s, s2, fr in crit for f in (0, 1)}
    return critical_part(lifted)


def critical_part(edge_set: set[tuple[int, int, int]]) -> set[tuple[int, int, int]]:
    """The edges of a graph that lie inside a strongly connected part with a cycle."""
    if not edge_set:
        return set()
    nodes = sorted({e[0] for e in edge_set} | {e[1] for e in edge_set})
    index = {v: i for i, v in enumerate(nodes)}
    rows = np.array([index[e[0]] for e in edge_set])  # (m,)
    cols = np.array([index[e[1]] for e in edge_set])  # (m,)
    n = len(nodes)
    _, lab = connected_components(csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(n, n)), directed=True,
                                  connection="strong")  # (n,), the strongly connected part of each node
    size = np.bincount(lab)  # (parts,)
    return {e for e, r, c in zip(edge_set, rows, cols) if lab[r] == lab[c] and (size[lab[r]] > 1 or r == c)}


def core_cycles() -> list[tuple[str, str]]:
    """The simple cycles of the core, each as the words of the columns a, a + 1 along it from its least state."""
    states, pairs = core()
    adj: dict[int, list[int]] = defaultdict(list)
    for s, d in pairs:
        adj[s].append(d)
    cycles: list[list[int]] = []

    def walk(start: int, v: int, path: list[int]) -> None:
        for w in adj[v]:
            if w == start:
                cycles.append(list(path))
            elif w > start and w not in path:
                walk(start, w, path + [w])

    for s in states:
        walk(s, s, [s])
    return [("".join(str(s >> 5) for s in c), "".join(str((s >> 4) & 1) for s in c)) for c in cycles]


# --- the column map and the periodic extensions -------------------------------------------------------------------


def word(text: str) -> tuple[int, ...]:
    """A word given as a string of 0 and 1, time 0 first."""
    return tuple(int(c) for c in text)


def column_map(u: tuple[int, ...], v: tuple[int, ...]) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """F(u, v) = (w, u): the column left of two adjacent columns u, v of one period, by left permutivity,
    w(t) = u(t + 1) xor (u(t) or v(t)); `space_time_periodic.column_map` is the same map on integers."""
    P = len(u)
    return tuple(u[(t + 1) % P] ^ (u[t] | v[t]) for t in range(P)), u


def preperiod(u: tuple[int, ...], v: tuple[int, ...]) -> tuple[int, int]:
    """The preperiod and the cycle length of the F-orbit of the pair (u, v)."""
    seen: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = {}
    p = (u, v)
    while p not in seen:
        seen[p] = len(seen)
        p = column_map(*p)
    return seen[p], len(seen) - seen[p]


def extension(P: int, path: bool = False) -> tuple[int, list[int], list[int]]:
    """Run pair_density_extension.c from the core pair repeated to period P (a multiple of 9): the number of columns
    of the longest periodic extension of period P of the pair, the number of pairs at each depth, and with `path` one
    longest extension as a list of words (bit t the cell at the time t)."""
    assert P % 9 == 0
    args = [str(_extension_binary()), str(P), X * (P // 9), Y * (P // 9)] + (["path"] if path else [])
    out = subprocess.run(args, check=True, capture_output=True, text=True).stdout.splitlines()
    depths = [int(line.split()[3]) for line in out if line.startswith("depth")]
    longest = next(int(line.split()[3]) for line in out if "longest" in line)
    rows = [line for line in out if line and set(line) <= set("#.")]
    columns = [sum((row[j] == "#") << t for t, row in enumerate(rows)) for j in range(len(rows[0]))] if rows else []
    return longest, depths, columns


# The periodic extension of 87 columns of period 36 that `extension(36, path=True)` prints, column a first, bit t the
# cell at the time t.
EXTENSION36 = (
    0xff7fbfdfe, 0x55aad56ab, 0x45229148a, 0x763b1d8ec, 0x5a2d168b4, 0x432190c86, 0x79bcde6f3, 0xaed76bb5d,
    0x209048241, 0x3e1f0f87c, 0x2b95cae57, 0x88c462311, 0xef77bbdde, 0x351a8d46a, 0xd1e8f47a3, 0x1c4e07138,
    0xd78bf5e2f, 0x650959425, 0x40e41039, 0xe70a79c29, 0x318b0c62c, 0xdecdf7b37, 0x4a6952985, 0x73b11cef1,
    0xa281c0a5d, 0x82f17cb96, 0xe35906d14, 0xb24dfb418, 0x9876a8710, 0xee548f190, 0xa318e1ed8, 0xbdd0bea6c,
    0xd46094ba6, 0x47a0e4d3b, 0x7030a6128, 0x1f98b3d8f, 0xeaecdd6e1, 0xa2a6144be, 0x3b3bc708a, 0x8d2975cf3,
    0xf58e59602, 0x26e0413f2, 0xc4be79d5b, 0x44830d44d, 0x66fdf6774, 0x3355505a7, 0xdd165e425, 0x41da6b7b1,
    0x7c6b09adc, 0x57adee897, 0x903434e11, 0x9f87d0b9e, 0xcaf09c8ca, 0x725f16f73, 0x539513502, 0x58119d1f2,
    0x6f9cc9d5b, 0xa0c77164d, 0x3f7a51074, 0x805259e57, 0xff136c31a, 0x15d9a7dc2, 0xe46eba97b, 0x47a4d212d,
    0x538939c9, 0xc42898c09, 0x672ccf7cc, 0xb1b675067, 0x9ed3a5fba, 0xea1d26a92, 0x4bc1348e3, 0x4d7d98e02,
    0x6156e8be2, 0x3d94acab3, 0xd698b6c99, 0x90c0d34ee, 0x9e789d6a0, 0xc3ac95b3e, 0x7d26c6a2b, 0x543b70c22,
    0x472a5e838, 0x718c4b02e, 0x5ee072023, 0x94bc5203d, 0x10865b029, 0x1cfb6d821, 0x960988c39,
)


def check_extension(columns: list[int] | tuple[int, ...], P: int) -> tuple[int, int]:
    """Check a periodic extension of period P: the first two columns are the core pair from one phase, every inner
    column obeys Rule 30 with its two neighbors at every time (cyclically), and the last pair is valid (where the last
    column is black, its next cell is the negation of the cell left of it). Returns the white cells of the first two
    columns in one period and the largest k such that the extension is a cycle of G(2, k), which is the number of
    columns less 2: the cell left of column a is then chosen by left permutivity and the cell right of the last column
    exists."""
    def cell(j: int, t: int) -> int:
        return (columns[j] >> (t % P)) & 1

    c = len(columns)
    phases = [ph for ph in range(9)
              if all(cell(0, t) == int(X[(t + ph) % 9]) and cell(1, t) == int(Y[(t + ph) % 9]) for t in range(P))]
    assert phases, "the first two columns are not the core pair"
    for j in range(1, c - 1):
        for t in range(P):
            assert cell(j, t + 1) == cell(j - 1, t) ^ (cell(j, t) | cell(j + 1, t)), (j, t)
    for t in range(P):
        if cell(c - 1, t):
            assert cell(c - 1, t + 1) == 1 - cell(c - 2, t), t
    return sum(2 - cell(0, t) - cell(1, t) for t in range(P)), c - 2


# --- four columns -------------------------------------------------------------------------------------------------


def quad_words(k: int, P_max: int, progress: bool = False) -> dict[int, tuple[int, int, int]]:
    """For each P <= P_max that is a length of a closed walk of the critical graph of G(4, k) at 11/7 white cells per
    step: the number of distinct words (columns a .. a + 3 over one period, up to rotation) of its closed walks of
    length P, their white cells, and how many of them have their right pair (columns a + 2, a + 3) on a cycle of the
    column map F (a time-periodic right extension needs that). The words are found by a subset construction: the
    walks are grouped by the word read so far, with their (first state, current state) pairs."""
    crit = critical(4, k, 11, 7)
    assert crit is not None
    W = 4 + k
    succ: dict[int, set[int]] = defaultdict(set)
    for s, d, _ in crit:
        succ[s].add(d)
    label = {s: tuple((s >> (W - 1 - j)) & 1 for j in range(4)) for s in succ}
    front: dict[tuple[tuple[int, ...], ...], frozenset[tuple[int, int]]] = {(): frozenset((s, s) for s in succ)}
    result: dict[int, tuple[int, int, int]] = {}
    for P in tqdm(range(1, P_max + 1), desc="period", file=sys.stderr, disable=not progress):
        nf: dict[tuple[tuple[int, ...], ...], set[tuple[int, int]]] = defaultdict(set)
        for prefix, pairs in front.items():
            for s0, s in pairs:
                for t in succ[s]:
                    nf[prefix + (label[s],)].add((s0, t))
        front = {p: frozenset(v) for p, v in nf.items()}
        words = set()
        for prefix, pairs in front.items():
            if any(s0 == s for s0, s in pairs):
                cols = [tuple(lab[j] for lab in prefix) for j in range(4)]
                words.add(min(tuple(tuple(col[(r + t) % P] for t in range(P)) for col in cols) for r in range(P)))
        if words:
            whites = {sum(P - sum(col) for col in w) for w in words}
            assert len(whites) == 1
            on_cycle = sum(1 for w in words if preperiod(w[2], w[3])[0] == 0)
            result[P] = (len(words), whites.pop(), on_cycle)
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("command", nargs="?", choices=("tables", "levels", "direct", "left", "right", "words"))
    parser.add_argument("numbers", nargs="*", type=int)
    parser.add_argument("--lean", choices=("QuadWhiteDensity", "PairStability"))
    parser.add_argument("--path", action="store_true", help="with right: print and check one longest extension")
    args = parser.parse_args()
    if args.lean == "QuadWhiteDensity":
        print(emit_quad(), end="")
    elif args.lean == "PairStability":
        print(emit_stability(), end="")
    elif args.command == "tables":
        table = quad_table()
        print(f"tab4 (QuadWhiteDensity), max {max(table)}: {table}")
        states, pairs = core()
        layer = core_layers(states, pairs)
        print(f"core of G(2, 4) at 5/18: {len(states)} states, {len(pairs)} edges, layered modulo 9 with (x, y)")
        print("  layer of each core state:", {s: layer[s] for s in states})
        K, tab, _ = stability()
        print(f"stability: least K = {K}, so {10 * K} n + B <= {18 * K} W + {max(tab)}; tabS = {tab}")
        cycles = core_cycles()
        print(f"simple cycles of the core: {len(cycles)}, lengths {sorted(len(c[0]) for c in cycles)}, all reading "
              f"(x, y) up to phase: {all(c[0] in X + X and c[1] in Y + Y for c in cycles)}")
    elif args.command in ("levels", "direct"):
        J, k0, k1, A, B = args.numbers[:5]
        ms = tuple(args.numbers[5:]) or (15, 18, 22, 26)
        ks = range(k0, k1 + 1) if args.command == "direct" else [k0]
        for k in tqdm(ks, desc="levels", file=sys.stderr, disable=len(ks) < 4):
            levels = strip_levels(J, k, k if args.command == "direct" else k1, A, B, ms)
            if not levels:
                print(f"J={J} k={k}: a cycle has mean below {A}/{B} per step")
            for rec in levels:
                print(f"J={J} k={rec['level']} at {A}/{B} per step: critical states {rec['states']}, edges "
                      f"{rec['edges']}, projections {rec['proj']}", flush=True)
    elif args.command == "left":
        mu, lam = preperiod(word(X), word(Y))
        print(f"F-orbit of the core pair (x, y) on pairs of period 9: preperiod {mu}, cycle length {lam}")
        same = all(preperiod(word(X[r:] + X[:r]), word(Y[r:] + Y[:r])) == (mu, lam) for r in range(9))
        print(f"  the same for every phase: {same}")
    elif args.command == "right" and not args.numbers:
        whites, kmax = check_extension(EXTENSION36, 36)
        print(f"EXTENSION36: {len(EXTENSION36)} columns of period 36, core pair white cells {whites} of 72, a cycle of "
              f"mean 5/18 of G(2, k) for every k <= {kmax}")
    elif args.command == "right":
        for P in args.numbers:
            longest, depths, columns = extension(P, args.path)
            print(f"P={P}: longest periodic extension of period P of the core pair: {longest} columns; pairs by depth "
                  f"{depths}", flush=True)
            if args.path:
                whites, kmax = check_extension(columns, P)
                print(f"  checked: core pair white cells {whites} of {2 * P}, a cycle of G(2, k) for k <= {kmax}; "
                      f"equal to EXTENSION36: {tuple(columns) == EXTENSION36}")
    elif args.command == "words":
        k, P_max = args.numbers[:2]
        for P, (count, whites, on_cycle) in quad_words(k, P_max, progress=True).items():
            print(f"P={P}: {count} words up to rotation, white cells {whites} of {4 * P}, right pair on a cycle of F: "
                  f"{on_cycle}", flush=True)
    else:
        parser.print_help()


if __name__ == "__main__":
    main()
