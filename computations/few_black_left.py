"""The left-half statements of the kit for periods three and four, and `LeftLatch`, for starts with few black cells at
any depths: the horizons of their light-cone trees, the Lean modules that check the trees, and the counts quoted
beside them.

A start packs the left half into an integer y whose bit j is the cell at depth j + 1. Beside a driver column of period
p, one step at the phase q is y -> (y >> 1) ^ (y | (y << 1) | d_q) (the kit's `Rule30DrivenLeft.L`), and column -1 at
step t is bit 0 of the row. A statement fixes the driver d and, per phase, a forbidden value of column -1 (2 for a free
phase); `SPECS` lists the kit's six. Read from the phase phi, a start breaks the statement at the first step t at which
bit 0 has the forbidden value of the phase phi + t.

Bit 0 at step t reads only the bits 0 .. t of the start, so the starts with at most M black cells that matter form a
tree: the children of a start y whose black cells lie below bit n are y + 2^b for n <= b <= d(y), d(y) its first break.
H(M) is 1 + the largest first break over the tree of M: every start black at no more than M depths breaks the
statement before step H(M), and some start black at no more than M depths breaks it at step H(M) - 1 exactly. The node
counts N(M) (nodes with exactly M black cells) do not depend on H. `LeftLatch` (Rule30Open/Columns/LeftLatch.lean)
has the same tree, with the greedy checker of `FewBlackLatch.lf` in place of the first break.

`tables` runs computations/few_black_left.c on every statement and phase to M = 22 (Q001: 12) and prints H(M), N(M),
the nodes and simulated steps of the tree of M, the black depths of a start attaining H(M), the growth of the tree (the
geometric mean of N(M) / N(M - 1) over the last ten levels), the least-squares slope of H(M) over M >= 8, and the least
value of H(M) - 7M with the number of values of M that attain it. These describe the computed range and are not
asymptotic rates. `latch` runs the 91 primitive blocks of the periods 3, 5, 6, 7 and 9 at M = 16. `lean` prints the
module of a statement for M = 16 (Q001: 8), whose trees Lean checks as a top part and groups of subtrees of at most
`LIMIT` simulated steps, one `decide +kernel` per group, and `lean-latch` the module of the 91 blocks for M = 6, one
`decide +kernel` per block and phase. `late` counts the black cells of random nonzero starts at late steps, and `ether`
runs the truncations of the kit's period-three ether (`Rule30EtherThree.etherLeft`) under `C3w w011` and the starts of
period 7, with at most one depth flipped, under the statements of period four.

    python -m computations.few_black_left tables                # every statement and phase: 10 to 20 s
    python -m computations.few_black_left tables --only C3w011  # one statement
    python -m computations.few_black_left latch                 # the 91 blocks at M = 16: about 1 min
    python -m computations.few_black_left lean C3s001 > Rule30Open/Columns/FewBlackC3s001.lean
    python -m computations.few_black_left lean-latch > Rule30Open/Columns/FewBlackLatchBlocks.lean
    python -m computations.few_black_left late                  # black cells at late steps: about 10 s
    python -m computations.few_black_left ether                 # cut ethers and starts of period 7: under 1 s
"""

from __future__ import annotations

import argparse
import math
import random
import subprocess
import sys

from collections.abc import Callable
from functools import cache
from pathlib import Path

from tqdm.auto import tqdm


# name: (period, driver per kit phase, forbidden value of column -1 per kit phase, 2 for a free phase)
SPECS: dict[str, tuple[int, tuple[int, ...], tuple[int, ...]]] = {
    "C3s001": (3, (0, 0, 0), (1, 2, 0)),  # Rule30EtherThree.C3s001: (0, *, 1) beside the zero driver
    "Q001": (3, (0, 0, 0), (0, 2, 2)),  # Rule30EtherThree.Q001: black at every step 3k, zero driver
    "C3w011": (3, (0, 1, 0), (2, 1, 0)),  # Rule30EtherThree.C3w w011: (*, 0, 1) beside the driver 010
    "0001": (4, (0, 0, 0, 0), (1, 2, 1, 0)),  # Rule30PeriodFourSkeleton.C3 w0001: (0, *, 0, 1), zero driver
    "0011": (4, (0, 0, 1, 0), (2, 1, 1, 0)),  # C3 w0011: (*, 0, 0, 1) beside the driver 0010
    "0111": (4, (0, 1, 1, 0), (2, 1, 1, 0)),  # C3 w0111: (*, 0, 0, 1) beside the driver 0110
}
TABLE_BLACK = {"Q001": 12}  # the largest M of `tables`, 22 for the others
LEAN_BLACK = {"Q001": 8}  # the M of the Lean modules, 16 for the others
LATCH_PERIODS = (3, 5, 6, 7, 9)  # the periods that no window lock reaches
LATCH_BLACK = 16  # the M of the survey of `latch`
LATCH_LEAN_BLACK = 6  # the M of the Lean module of the blocks
CAP = 250  # the steps a start is run before it counts as a survivor
LIMIT = 150_000  # the largest simulated steps of one kernel check
ETHER3 = ((0, 0, 1), (0, 0, 1), (0, 1, 1), (1, 1, 0), (0, 1, 0), (0, 1, 0), (1, 1, 0), (1, 0, 1), (1, 0, 0), (1, 0, 0),
          (1, 0, 1), (0, 1, 1))  # the kit's Rule30EtherThree.ether3Table: columns 0 .. 11 at the phases 0, 1, 2

Row = tuple[int, int, int, int, int, int]  # M, H(M), N(M), nodes of the tree of M, its steps, a start attaining H(M)
Node = tuple[int, int, int]  # black cells still allowed, the start, the lowest bit a child may set


def table_black(name: str) -> int:
    """The largest M of `tables` for the statement `name`."""
    return TABLE_BLACK.get(name, 22)


def lean_black(name: str) -> int:
    """The M of the Lean module of the statement `name`."""
    return LEAN_BLACK.get(name, 16)


def phases(name: str) -> list[int]:
    """The start phases of a statement: Q001 is read from step 0 only."""
    return [0] if name == "Q001" else list(range(SPECS[name][0]))


def rotated(name: str, phi: int) -> tuple[int, list[int], list[int]]:
    """The period, the driver and the forbidden values of `name` read from the phase `phi`."""
    p, drv, forbidden = SPECS[name]
    return p, [drv[(phi + j) % p] for j in range(p)], [forbidden[(phi + j) % p] for j in range(p)]


def first_break(p: int, drv: list[int], forbidden: list[int], y: int, cap: int) -> int:
    """The first step t < cap at which bit 0 of the row of the start y has the value forbidden[t % p], or cap: the
    checker `ff3` or `ff4` of Rule30Open/Columns/FewBlackLeft.lean."""
    x = y
    for t in range(cap):
        j = t % p
        if (x & 1) == forbidden[j]:
            return t
        x = (x >> 1) ^ (x | (x << 1) | drv[j])
    return cap


def masks(name: str) -> tuple[int, int, int, int]:
    """The period and the masks of the driver, of the phases where column -1 must be 1 and where it must be 0."""
    p, drv, forbidden = SPECS[name]
    return (p, sum(1 << q for q in range(p) if drv[q]), sum(1 << q for q in range(p) if forbidden[q] == 0),
            sum(1 << q for q in range(p) if forbidden[q] == 1))


def depths(y: int) -> list[int]:
    """The black depths of the start y."""
    return [j + 1 for j in range(y.bit_length()) if (y >> j) & 1]


@cache
def _binary() -> Path:
    """computations/few_black_left.c, compiled once and kept for later processes (`c_programs.compiled`)."""
    from computations.c_programs import compiled
    return compiled("few_black_left", ("-O2", "-w"))


def run_tree(p: int, drv: int, ones: int, zeros: int, phi: int, black: int, cap: int = CAP,
             block: int | None = None) -> list[Row]:
    """The rows of the C program for M = 0 .. black: a statement, or LeftLatch of the block `block` (bit q phase q)."""
    command = [str(_binary()), str(p), str(drv), str(ones), str(zeros), str(phi), str(black), str(cap)]
    if block is not None:
        command.append(str(block))
    proc = subprocess.run(command, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(f"few_black_left {' '.join(command[1:])}: {proc.stderr.strip()}")

    rows = []
    for line in proc.stdout.splitlines():
        m, h, n, nodes, work, witness = line.split()
        rows.append((int(m), int(h), int(n), int(nodes), int(work), int(witness, 16)))
    return rows


def statement_rows(name: str, phi: int, black: int, cap: int = CAP) -> list[Row]:
    """The rows of the statement `name` from the phase `phi` for M = 0 .. black."""
    p, drv, ones, zeros = masks(name)
    return run_tree(p, drv, ones, zeros, phi, black, cap)


def growth(rows: list[Row]) -> float:
    """The geometric mean of N(M) / N(M - 1) over the last ten levels (fewer when there are fewer)."""
    last = rows[-11:]
    ratios = [last[i + 1][2] / last[i][2] for i in range(len(last) - 1)]
    return math.exp(sum(math.log(r) for r in ratios) / len(ratios))


def slope(rows: list[Row], start: int = 8) -> float:
    """The least-squares slope of H(M) over M >= start."""
    xs = [r[0] for r in rows if r[0] >= start]
    ys = [r[1] for r in rows if r[0] >= start]
    mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)


# ---------------------------------------------------------------------------------------------------------------------
# LeftLatch


def latch_break(block: int, period: int, phi: int, y: int, cap: int) -> int:
    """The first step t < cap at which the greedy checker `lf` of Rule30Open/Columns/FewBlackLatch.lean stops on the
    half y beside the block packed in `block` (bit q is phase q) from the phase `phi`, or cap."""
    x, forced = y, 0  # forced: 0 free, 1 white, 2 black, the cell right of the center as its latch forces it
    for t in range(cap):
        bt = (block >> ((t + phi) % period)) & 1
        bn = (block >> ((t + phi + 1) % period)) & 1
        u0 = x & 1
        if bt == 1:
            if u0 == bn:
                return t
            kick = bn
            forced = 1 if forced == 2 else 0
        else:
            shown = bn ^ u0
            if forced != 0 and shown != forced - 1:
                return t
            kick = 0
            forced = 2 if shown == 1 else 0
        x = ((x >> 1) ^ (x | (x << 1))) ^ kick
    return cap


def necklaces(period: int) -> list[tuple[int, ...]]:
    """The primitive blocks of the period with both colors, one per rotation class: the least rotation, b[0] first."""
    out = []
    for x in range(1, (1 << period) - 1):
        b = tuple((x >> (period - 1 - i)) & 1 for i in range(period))
        if b != min(b[i:] + b[:i] for i in range(period)):
            continue
        if any(period % e == 0 and b == b[e:] + b[:e] for e in range(1, period)):
            continue
        out.append(b)
    return out


def packed(b: tuple[int, ...]) -> int:
    """The block as an integer, bit q phase q."""
    return sum(bit << q for q, bit in enumerate(b))


def latch_rows(b: tuple[int, ...], phi: int, black: int, cap: int = CAP) -> list[Row]:
    """The rows of LeftLatch of the block `b` from the phase `phi` for M = 0 .. black."""
    return run_tree(len(b), 0, 0, 0, phi, black, cap, block=packed(b))


# ---------------------------------------------------------------------------------------------------------------------
# The trees of the Lean modules


class Tree:
    """The tree `FewBlackLeft.tree F H M 0 0` of the checker `first`: its nodes (black cells still allowed, start,
    lowest bit of a child) in depth-first preorder, the simulated steps of each subtree, and its horizon."""

    def __init__(self, first: Callable[[int], int], black: int) -> None:
        self.first, self.black = first, black
        self.memo: dict[int, int] = {}
        self.nodes: list[Node] = []
        self.size: dict[Node, int] = {}
        self.horizon, self.witness = 0, 0
        stack = [(black, 0, 0)]
        while stack:
            node = stack.pop()
            self.nodes.append(node)
            d = self.f(node[1])
            if d + 1 > self.horizon:
                self.horizon, self.witness = d + 1, node[1]
            stack.extend(reversed(self.children(node)))
        for node in reversed(self.nodes):
            self.size[node] = self.f(node[1]) + 1 + sum(self.size[c] for c in self.children(node))

    def f(self, y: int) -> int:
        """The checker on the start y, kept."""
        if y not in self.memo:
            d = self.first(y)
            if d >= CAP:
                raise ValueError(f"the start {y:#x} survives to step {CAP}")
            self.memo[y] = d
        return self.memo[y]

    def children(self, node: Node) -> list[Node]:
        """The children of a node in the order of `FewBlackLeft.tree`."""
        rem, y, nxt = node
        return [] if rem == 0 else [(rem - 1, y + (1 << b), b + 1) for b in range(nxt, self.f(y) + 1)]

    def work(self) -> int:
        """The simulated steps of the whole tree."""
        return self.size[(self.black, 0, 0)]

    def cut(self, limit: int) -> tuple[list[Node], int]:
        """The roots of the largest subtrees below the root of at most `limit` steps, and the nodes of the top part."""
        roots, top = [], 0
        stack = [(self.black, 0, 0)]
        while stack:
            node = stack.pop()
            if self.size[node] <= limit and node != (self.black, 0, 0):
                roots.append(node)
                continue
            top += 1
            stack.extend(reversed(self.children(node)))
        return roots, top

    def groups(self, roots: list[Node], budget: int) -> list[list[Node]]:
        """Consecutive roots in groups of at most `budget` steps (a larger root alone)."""
        out: list[list[Node]] = []
        cur: list[Node] = []
        weight = 0
        for r in roots:
            if cur and weight + self.size[r] > budget:
                out.append(cur)
                cur, weight = [], 0
            cur.append(r)
            weight += self.size[r]
        if cur:
            out.append(cur)
        return out


def statement_tree(name: str, phi: int, black: int) -> Tree:
    """The tree of the statement `name` from the phase `phi` for at most `black` black cells."""
    p, d, v = rotated(name, phi)
    return Tree(lambda y: first_break(p, d, v, y, CAP), black)


def args(xs: list[int]) -> str:
    """Numbers separated by spaces, as Lean arguments."""
    return " ".join(str(x) for x in xs)


def count(n: int, noun: str) -> str:
    """`n` and the noun, plural unless `n` is 1."""
    return f"{n} {noun}" if n == 1 else f"{n} {noun}s"


def triples(nodes: list[Node]) -> str:
    """A Lean list of triples."""
    return "[" + ", ".join(f"({r}, {y}, {nb})" for r, y, nb in nodes) + "]"


def certificate_text(name: str, phi: int, black: int, limit: int = LIMIT) -> str:
    """The namespace `P<phi>` of the module of `name`: the tree from the phase `phi` for at most `black` black cells,
    cut into a top part and groups of subtrees, and a start that attains the horizon."""
    t = statement_tree(name, phi, black)
    p, d, v = rotated(name, phi)
    h = t.horizon
    fuel = -(-h // p)
    checker = f"(ff{p} {args(d + v)} {fuel} 0)"
    roots, top = t.cut(limit)
    groups = t.groups(roots, limit)
    sharp = depths(t.witness)
    width = max(1, t.witness.bit_length())
    out = [f"/-! ### From phase {phi}\n\nThe tree of the checker `{checker}` with the horizon `{h}`: {len(t.nodes)} nodes "
           f"and {t.work()} simulated steps,\ncut into a top part of {count(top, 'node')} and "
           f"{count(len(roots), 'subtree')} checked in {count(len(groups), 'group')}. -/\n\nnamespace P{phi}\n"]
    for i, g in enumerate(groups):
        out.append(f"def grp{i} : List (Nat × Nat × Nat) := {triples(g)}\n\n"
                   f"theorem grp{i}_pass : (grp{i}.all fun p => tree {checker} {h} p.1 p.2.1 p.2.2) = true := by\n"
                   f"  decide +kernel\n")
    out.append(f"def groups : List (List (Nat × Nat × Nat)) := [{', '.join(f'grp{i}' for i in range(len(groups)))}]\n\n"
               f"def cutRoots : List (Nat × Nat × Nat) := {triples(roots)}\n\n"
               f"theorem cutRoots_eq : cutRoots = groups.flatten := by decide\n\n"
               f"theorem groups_pass : groupsPass {checker} {h} groups := by\n"
               f"  unfold groups; simp only [groupsPass]\n"
               f"  exact {''.join(f'⟨grp{i}_pass, ' for i in range(len(groups)))}trivial{'⟩' * len(groups)}\n\n"
               f"theorem cut_top : treeCut {checker} {h} cutRoots {black} 0 0 = true := by\n"
               f"  decide +kernel\n\n"
               f"/-- The whole tree passes: every start with at most {black} black cells breaks the pattern before step "
               f"{h}. -/\n"
               f"theorem tree_pass : tree {checker} {h} {black} 0 0 = true :=\n"
               f"  tree_of_treeCut _ _ cutRoots (fun p hp => groupsPass_mem _ _ groups groups_pass p (cutRoots_eq ▸ hp))"
               f" {black} 0 0\n    cut_top\n\n"
               f"theorem horizon_le : {h} ≤ {p} * {fuel} := by decide\n\n"
               f"/-- A start black at the depths `sharpDepths` breaks the pattern first at step {h - 1}. -/\n"
               f"def sharpStart : Nat := {t.witness}\n\n"
               f"def sharpDepths : List Nat := {sharp}\n\n"
               f"theorem sharp_fail : {checker} sharpStart = {h - 1} := by decide +kernel\n\n"
               f"theorem sharp_depths : ∀ k : Nat, 1 ≤ k → ofNat sharpStart (-(k : Int)) = true → k ∈ sharpDepths :=\n"
               f"  depths_of_ok (W := {width}) (by decide) (by decide +kernel)\n\n"
               f"theorem sharp_length : sharpDepths.length = {len(sharp)} := rfl\n\n"
               f"end P{phi}\n")
    return "\n".join(out)


KIT = {
    "C3s001": dict(
        imp="Ruliology.CellularAutomata.Rule30EtherThreeSkeleton",
        opens="open Ruliology.CellularAutomata FewBlackLeft Rule30EtherThree",
        kit="Rule30EtherThree.C3s001", fits="fits3 colPattern001s", fits_lemma="fits3_001s", drv=None,
        pattern="column `-1` equal to `(0, *, 1)` at the phases `(0, 1, 2)` beside the zero driver"),
    "C3w011": dict(
        imp="Ruliology.CellularAutomata.Rule30EtherThreeLeft",
        opens="open Ruliology.CellularAutomata FewBlackLeft Rule30EtherThree",
        kit="Rule30EtherThree.C3w w011", fits="fits3 (colPattern3 w011)", fits_lemma="fits3_011",
        drv="wordAt3 (effWord3 w011)", unfold="wordAt3", eff="effWord3_011",
        pattern="column `-1` equal to `(*, 0, 1)` at the phases `(0, 1, 2)` beside the driver `(0, 1, 0)`"),
    "0001": dict(
        imp="Ruliology.CellularAutomata.Rule30PeriodFourSkeleton",
        opens="open Ruliology.CellularAutomata FewBlackLeft Rule30PeriodFourSkeleton\n"
              "open Rule30Ether (wordAt w0001 w0011 w0111)",
        kit="Rule30PeriodFourSkeleton.C3 w0001", fits="fits (colPattern w0001)", fits_lemma="fits_0001",
        drv="wordAt (effWord w0001)", unfold="wordAt", eff="effWord_0001",
        pattern="column `-1` equal to `(0, *, 0, 1)` at the phases `(0, 1, 2, 3)` beside the zero driver"),
    "0011": dict(
        imp="Ruliology.CellularAutomata.Rule30PeriodFourSkeleton",
        opens="open Ruliology.CellularAutomata FewBlackLeft Rule30PeriodFourSkeleton\n"
              "open Rule30Ether (wordAt w0001 w0011 w0111)",
        kit="Rule30PeriodFourSkeleton.C3 w0011", fits="fits (colPattern w0011)",
        fits_lemma="fits_0011 w0011 (Or.inl rfl)", drv="wordAt (effWord w0011)", unfold="wordAt", eff="effWord_0011",
        pattern="column `-1` equal to `(*, 0, 0, 1)` at the phases `(0, 1, 2, 3)` beside the driver `(0, 0, 1, 0)`"),
    "0111": dict(
        imp="Ruliology.CellularAutomata.Rule30PeriodFourSkeleton",
        opens="open Ruliology.CellularAutomata FewBlackLeft Rule30PeriodFourSkeleton\n"
              "open Rule30Ether (wordAt w0001 w0011 w0111)",
        kit="Rule30PeriodFourSkeleton.C3 w0111", fits="fits (colPattern w0111)",
        fits_lemma="fits_0011 w0111 (Or.inr rfl)", drv="wordAt (effWord w0111)", unfold="wordAt", eff="effWord_0111",
        pattern="column `-1` equal to `(*, 0, 0, 1)` at the phases `(0, 1, 2, 3)` beside the driver `(0, 1, 1, 0)`"),
}

MODULE_HEAD = """module

public import Rule30Open.Columns.FewBlackLeft
public import {imp}

/-!
{doc}
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open
namespace FewBlack{name}

{opens}
"""


def frontend_text(name: str, hs: list[int], black: int) -> str:
    """The theorems of a C3-type module in the kit's terms, from the certificates `P0`, `P1`, ... of its phases."""
    k = KIT[name]
    p, drv, forbidden = SPECS[name]
    sched = f"sched{p}"
    fits = k["fits"]
    cases = " ∨ ".join(f"φ = {i}" for i in range(p))
    rcs = " | ".join("rfl" for _ in range(p))
    mcases = " ∨ ".join(f"ψ % {p} = {i}" for i in range(p))
    hcs = " | ".join("hψ" for _ in range(p))
    hph = " else ".join(f"if φ = {i} then {hs[i]}" for i in range(p - 1)) + f" else {hs[p - 1]}"
    rot_args = args([f"({sched} {args(list(drv))} (φ + {j}))" if j else f"({sched} {args(list(drv))} φ)"
                     for j in range(p)])
    if k["drv"] is None:
        kitdrv = "(fun _ => false)"
        def shifted(phi: str) -> str:
            return "(fun _ => false)"
    else:
        kitdrv = f"(fun k => {k['drv']} k)"
        def shifted(phi: str) -> str:
            return f"(fun k => {k['drv']} ({phi} + k))"
    out = [f"""/-! ### The kit's statement -/

/-- The number of black cells. -/
abbrev M : Nat := {black}

/-- The horizon of each start phase. -/
def Hph (φ : Nat) : Nat := {hph}

/-- The largest horizon. -/
abbrev H : Nat := {max(hs)}

theorem Hph_le (φ : Nat) : Hph φ ≤ H := by
  unfold Hph; split <;> (try split) <;> (try split) <;> decide
"""]
    if k["drv"] is None:
        out.append(f"""theorem sched_zero (t : Nat) : {sched} {args(list(drv))} t = 0 := by
  unfold {sched}; repeat (first | rfl | split)

/-- The kit's zero driver as a schedule. -/
theorem drv_shift (φ : Nat) : (fun t => decide ({sched} {rot_args} t = 1)) = fun _ => false := by
  funext t; simp [sched_zero]
""")
    else:
        mk = " ∨ ".join(f"k % {p} = {i}" for i in range(p))
        hks = " | ".join("h" for _ in range(p))
        out.append(f"""/-- The kit's driver as a schedule. -/
theorem drv (k : Nat) : {k['drv']} k = decide ({sched} {args(list(drv))} k = 1) := by
  rw [← {sched}_mod]; unfold {k['unfold']}; rw [{k['eff']}]
  rcases (show {mk} by omega) with {hks} <;> rw [h] <;> rfl

/-- The driver of the checker from phase `φ` is the kit's driver shifted by `φ`. -/
theorem drv_shift (φ : Nat) :
    (fun t => decide ({sched} {rot_args} t = 1)) = fun k => {k['drv']} (φ + k) := by
  funext k; rw [drv, rot{p} {args(list(drv))} φ k]

/-- The kit's driver depends on the step modulo {p}. -/
theorem drv_mod (K k : Nat) : {k['drv']} (K % {p} + k) = {k['drv']} (K + k) := by
  unfold {k['unfold']}; rw [show (K % {p} + k) % {p} = (K + k) % {p} by omega]
""")
    out.append(f"""/-- The kit's pattern: at the kit phase `ψ` column `-1` breaks it exactly when it has the value
`{sched} {args(list(forbidden))} ψ` (`2`: never). -/
theorem fits_false (ψ : Nat) (b : Bool) (h : b.toNat = {sched} {args(list(forbidden))} ψ) :
    {fits} (ψ % {p}) b = false := by
  rw [{k['fits_lemma']}, ← {sched}_mod] at *
  rcases (show {mcases} by omega) with {hcs} <;> rw [hψ] at h ⊢ <;> cases b <;>
    simp_all [{sched}]

theorem fits_true (ψ : Nat) (b : Bool) (h : b.toNat ≠ {sched} {args(list(forbidden))} ψ) :
    {fits} (ψ % {p}) b = true := by
  rw [{k['fits_lemma']}, ← {sched}_mod] at *
  rcases (show {mcases} by omega) with {hcs} <;> rw [hψ] at h ⊢ <;> cases b <;>
    simp_all [{sched}]

/-- **From step `0`, each phase.** Every start black at no more than `M` depths breaks the kit's pattern, read from
phase `φ` beside the kit's driver shifted by `φ`, at some step `< Hph φ`. -/
theorem from_phase (φ : Nat) (hφ : φ < {p}) (s : Int → Bool) (l : List Nat) (hl : l.length ≤ M)
    (hs : ∀ k : Nat, 1 ≤ k → s (-(k : Int)) = true → k ∈ l) :
    ∃ t, t < Hph φ ∧
      {fits} ((φ + t) % {p}) (Rule30DrivenLeft.L {shifted('φ')} s t (-1)) = false := by
  rcases (show {cases} by omega) with {rcs}""")
    for phi in range(p):
        _, d, v = rotated(name, phi)
        out.append(f"""  · obtain ⟨t, ht, h⟩ := few{p} {args(d)} {args(v)} _ _ _ (by decide) P{phi}.horizon_le
      P{phi}.tree_pass s l hl hs
    rw [show (fun t => decide ({sched} {args(d)} t = 1)) = {shifted(str(phi))} from
      drv_shift {phi}] at h
    exact ⟨t, Nat.lt_of_lt_of_le ht (by decide), fits_false _ _ (by rw [rot{p} {args(list(forbidden))} {phi} t]; exact h)⟩""")
    out.append(f"""
/-- **Sharpness, each phase.** From each start phase `φ` some start black at no more than `M` depths keeps the kit's
pattern at every step `< Hph φ - 1` and breaks it at step `Hph φ - 1`. -/
theorem sharp (φ : Nat) (hφ : φ < {p}) : ∃ (y : Nat) (l : List Nat), l.length = M ∧
    (∀ k : Nat, 1 ≤ k → ofNat y (-(k : Int)) = true → k ∈ l) ∧
    (∀ t, t < Hph φ - 1 →
      {fits} ((φ + t) % {p}) (Rule30DrivenLeft.L {shifted('φ')} (ofNat y) t (-1)) = true) ∧
    {fits} ((φ + (Hph φ - 1)) % {p})
      (Rule30DrivenLeft.L {shifted('φ')} (ofNat y) (Hph φ - 1) (-1)) = false := by
  rcases (show {cases} by omega) with {rcs}""")
    for phi in range(p):
        _, d, v = rotated(name, phi)
        out.append(f"""  · obtain ⟨hok, hbad⟩ := keeps{p} {args(d)} {args(v)} _ _ _ (by decide) P{phi}.sharp_fail (by decide)
    rw [show (fun t => decide ({sched} {args(d)} t = 1)) = {shifted(str(phi))} from
      drv_shift {phi}] at hok hbad
    exact ⟨P{phi}.sharpStart, P{phi}.sharpDepths, P{phi}.sharp_length, P{phi}.sharp_depths,
      fun t ht => fits_true _ _ (by rw [rot{p} {args(list(forbidden))} {phi} t]; exact hok t ht),
      fits_false _ _ (by rw [rot{p} {args(list(forbidden))} {phi} (Hph {phi} - 1)]; exact hbad)⟩""")
    out.append(f"""
/-- **The restart.** A start that keeps the kit's pattern from step `K` on has, at step `K`, a black cell at a depth
outside any list of `M` depths: its row at step `K` is a start read from phase `K % {p}`. -/
theorem restart (s : Int → Bool) (K : Nat)
    (hK : ∀ k, K ≤ k → {fits} (k % {p}) (Rule30DrivenLeft.L {kitdrv} s k (-1)) = true)
    (l : List Nat) (hl : l.length ≤ M) :
    ∃ k : Nat, 1 ≤ k ∧ Rule30DrivenLeft.L {kitdrv} s K (-(k : Int)) = true ∧ k ∉ l := by
  refine Classical.byContradiction fun hne => ?_
  have hs : ∀ k : Nat, 1 ≤ k →
      Rule30DrivenLeft.L {kitdrv} s K (-(k : Int)) = true → k ∈ l := by
    intro k hk hb
    exact Classical.byContradiction fun hk' => hne ⟨k, hk, hb, hk'⟩
  obtain ⟨t, -, ht⟩ := from_phase (K % {p}) (Nat.mod_lt _ (by decide))
    (fun q => Rule30DrivenLeft.L {kitdrv} s K q) l hl hs
  have e := L_add {kitdrv} s K t (-1) (by decide)""")
    if k["drv"] is not None:
        out.append(f"""  have drv_shift_K : {shifted(f'(K % {p})')} = fun k => {k['drv']} (K + k) := by
    funext k; exact drv_mod K k""")
    out.append(f"""  rw [{'' if k['drv'] is None else 'drv_shift_K, '}← e, show (K % {p} + t) % {p} = (K + t) % {p} by omega, hK (K + t) (by omega)] at ht
  exact Bool.noConfusion ht

/-- **Every step from the start of the pattern on.** A start that keeps the kit's pattern from step `K` on has more
than `M` black cells at every step `K' ≥ K`. -/
theorem many_black (s : Int → Bool) (K : Nat)
    (hK : ∀ k, K ≤ k → {fits} (k % {p}) (Rule30DrivenLeft.L {kitdrv} s k (-1)) = true)
    (K' : Nat) (hK' : K ≤ K') (l : List Nat) (hl : l.length ≤ M) :
    ∃ k : Nat, 1 ≤ k ∧ Rule30DrivenLeft.L {kitdrv} s K' (-(k : Int)) = true ∧ k ∉ l :=
  restart s K' (fun k hk => hK k (by omega)) l hl

/-- **The kit's form.** A start whose rows have at most `M` black cells at arbitrarily late steps does not keep the
kit's pattern for all large steps. -/
theorem kit_form (s : Int → Bool)
    (hfew : ∀ K, ∃ K', K ≤ K' ∧ ∃ l : List Nat, l.length ≤ M ∧
      ∀ k : Nat, 1 ≤ k → Rule30DrivenLeft.L {kitdrv} s K' (-(k : Int)) = true → k ∈ l) :
    ¬ ∃ K, ∀ k, K ≤ k →
      {fits} (k % {p}) (Rule30DrivenLeft.L {kitdrv} s k (-1)) = true := by
  rintro ⟨K, hK⟩
  obtain ⟨K', hKK', l, hl, hs⟩ := hfew K
  obtain ⟨k, hk, hb, hkl⟩ := many_black s K hK K' hKK' l hl
  exact hkl (hs k hk hb)

end FewBlack{name}
end Rule30Open
""")
    return "\n".join(out)


def statement_module(name: str) -> str:
    """The module `Rule30Open.Columns.FewBlack<name>` of a C3-type statement."""
    black = lean_black(name)
    p = SPECS[name][0]
    hs = [statement_tree(name, phi, black).horizon for phi in range(p)]
    k = KIT[name]
    doc = (f"# `{k['kit'].split('.')[-1]}` for every start with at most {black} black cells\n\n"
           f"The kit's `{k['kit']}` says that no finitely supported left half keeps {k['pattern']} for all large\n"
           f"steps. This module proves the statement for the starts black at no more than `M = {black}` depths, at any "
           f"depths:\n\n"
           f"* `from_phase`: from each start phase `φ < {p}` such a start breaks the pattern, read from phase `φ` "
           f"beside the\n  kit's driver shifted by `φ`, at some step `< Hph φ`; the horizons `Hph φ` are "
           f"{', '.join(map(str, hs[:-1]))} and {hs[-1]}.\n"
           f"* `sharp`: from each phase some start black at no more than `M` depths keeps the pattern at every step\n"
           f"  `< Hph φ - 1` and breaks it at step `Hph φ - 1`, so no horizon can be lowered.\n"
           f"* `restart`, `many_black`: a start that keeps the pattern from step `K` on has, at every step `K' ≥ K`, "
           f"a black\n  cell at a depth outside any list of `M` depths.\n"
           f"* `kit_form`: the kit's statement for the starts whose rows have at most `M` black cells at arbitrarily "
           f"late\n  steps.\n\n"
           f"The namespaces {', '.join(f'`P{phi}`' for phi in range(p))} check the tree of `FewBlackLeft.tree` from "
           f"each phase, cut into a top part and groups of\nsubtrees, one `decide +kernel` per group. Written by "
           f"`python -m computations.few_black_left lean {name}`.\n\n"
           f"The natural-language argument is `FewBlack{name}.md`, beside this file.")
    head = MODULE_HEAD.format(imp=k["imp"], doc=doc, name=name, opens=k["opens"])
    certs = [certificate_text(name, phi, black) for phi in range(p)]
    return "\n".join([head, *certs, frontend_text(name, hs, black)])


def q001_module() -> str:
    """The module `Rule30Open.Columns.FewBlackQ001`."""
    black = lean_black("Q001")
    t = statement_tree("Q001", 0, black)
    h = t.horizon
    assert (h - 1) % 3 == 0, "the last step of the sharp start is a step 3k"
    sharp = depths(t.witness)
    doc = (f"# `Q001` for every start with at most {black} black cells\n\n"
           f"The kit's `Rule30EtherThree.Q001` says that no start of the zero-driven left half with a leftmost black "
           f"cell keeps\ncolumn `-1` black at every step `3 k`. This module proves it for the starts black at no more "
           f"than `M = {black}` depths,\nat any depths:\n\n"
           f"* `few`: column `-1` is white at some step `3 k < {h}`;\n"
           f"* `kit_form`: the kit's statement with the extra hypothesis of at most `M` black cells;\n"
           f"* `sharp`: the start black exactly at the depths {', '.join(map(str, sharp))} keeps column `-1` black at "
           f"every\n  step `3 k < {h - 1}` and turns it white at step `{h - 1}`, so `{h}` cannot be lowered.\n\n"
           f"The namespace `P0` checks the tree of `FewBlackLeft.tree`, cut into a top part and groups of subtrees, one\n"
           f"`decide +kernel` per group. Written by `python -m computations.few_black_left lean Q001`.\n\n"
           f"The natural-language argument is `FewBlackQ001.md`, beside this file.")
    head = MODULE_HEAD.format(imp="Ruliology.CellularAutomata.Rule30EtherThreeLeft", doc=doc, name="Q001",
                              opens="open Ruliology.CellularAutomata FewBlackLeft Rule30EtherThree")
    front = f"""/-! ### The kit's statement -/

/-- The number of black cells. -/
abbrev M : Nat := {black}

/-- The horizon. -/
abbrev H : Nat := {h}

theorem sched_zero (t : Nat) : sched3 0 0 0 t = 0 := by
  unfold sched3; repeat (first | rfl | split)

theorem drv_zero : (fun t => decide (sched3 0 0 0 t = 1)) = fun _ => false := by
  funext t; simp [sched_zero]

/-- **Few black cells.** Every start black at no more than `M` depths has column `-1` white at some step `3 k < H`. -/
theorem few (s : Int → Bool) (l : List Nat) (hl : l.length ≤ M)
    (hs : ∀ k : Nat, 1 ≤ k → s (-(k : Int)) = true → k ∈ l) :
    ∃ k, 3 * k < H ∧ Rule30DrivenLeft.L (fun _ => false) s (3 * k) (-1) = false := by
  obtain ⟨t, ht, h⟩ := few3 0 0 0 0 2 2 _ _ _ (by decide) P0.horizon_le P0.tree_pass s l hl hs
  rw [drv_zero] at h
  have key : t % 3 = 0 ∧ Rule30DrivenLeft.L (fun _ => false) s t (-1) = false := by
    unfold sched3 at h
    split at h
    · refine ⟨by assumption, ?_⟩
      cases hb : Rule30DrivenLeft.L (fun _ => false) s t (-1) <;> simp_all
    · split at h <;> (cases hb : Rule30DrivenLeft.L (fun _ => false) s t (-1) <;> simp_all)
  refine ⟨t / 3, by show 3 * (t / 3) < {h}; omega, ?_⟩
  rw [show 3 * (t / 3) = t by omega]
  exact key.2

/-- **The kit's `Q001` for few black cells**: the kit's statement with the extra hypothesis that the start is black at
no more than `M` depths. -/
theorem kit_form : ∀ (m : Nat) (s : Int → Bool), 0 < m → (∀ p : Int, p < -(m : Int) → s p = false) →
    s (-(m : Int)) = true →
    (∃ l : List Nat, l.length ≤ M ∧ ∀ k : Nat, 1 ≤ k → s (-(k : Int)) = true → k ∈ l) →
    ¬ ∀ k, Rule30DrivenLeft.L (fun _ => false) s (3 * k) (-1) = true := by
  intro m s _ _ _ ⟨l, hl, hs⟩ hall
  obtain ⟨k, -, hk⟩ := few s l hl hs
  rw [hall k] at hk
  exact Bool.noConfusion hk

/-- **Sharpness.** The start `P0.sharpStart`, black exactly at the `M` depths of `P0.sharpDepths`, keeps column `-1`
black at every step `3 k < H - 1` and turns it white at step `H - 1 = {h - 1}`. -/
theorem sharp : P0.sharpDepths.length = M ∧
    (∀ k : Nat, 1 ≤ k → ofNat P0.sharpStart (-(k : Int)) = true → k ∈ P0.sharpDepths) ∧
    (∀ k, 3 * k < H - 1 →
      Rule30DrivenLeft.L (fun _ => false) (ofNat P0.sharpStart) (3 * k) (-1) = true) ∧
    Rule30DrivenLeft.L (fun _ => false) (ofNat P0.sharpStart) (3 * {(h - 1) // 3}) (-1) = false ∧
      3 * {(h - 1) // 3} = H - 1 := by
  obtain ⟨hok, hbad⟩ := keeps3 0 0 0 0 2 2 _ _ _ (by decide) P0.sharp_fail (by decide)
  rw [drv_zero] at hok hbad
  refine ⟨P0.sharp_length, P0.sharp_depths, fun k hk => ?_, ?_, rfl⟩
  · have h := hok (3 * k) hk
    have e : sched3 0 2 2 (3 * k) = 0 := by unfold sched3; simp
    rw [e] at h
    cases hb : Rule30DrivenLeft.L (fun _ => false) (ofNat P0.sharpStart) (3 * k) (-1) <;> simp_all
  · have e : sched3 0 2 2 {h - 1} = 0 := by decide
    rw [e] at hbad
    show Rule30DrivenLeft.L (fun _ => false) (ofNat P0.sharpStart) {h - 1} (-1) = false
    cases hb : Rule30DrivenLeft.L (fun _ => false) (ofNat P0.sharpStart) {h - 1} (-1) <;> simp_all

end FewBlackQ001
end Rule30Open
"""
    return "\n".join([head, certificate_text("Q001", 0, black), front])


def lean_list(b: tuple[int, ...]) -> str:
    """A block as a Lean list of booleans."""
    return "[" + ", ".join("true" if x else "false" for x in b) + "]"


def latch_block_text(b: tuple[int, ...], black: int) -> str:
    """The definitions and trees of one block in the module of the blocks."""
    nm, period, B = "".join(map(str, b)), len(b), packed(b)
    parts = [f"/-- The block `{nm}`, packed in `{B}` (bit `q` is phase `q`). -/\n"
             f"def b{nm} : List Bool := {lean_list(b)}\n\n"
             f"theorem packs{nm} : Packs b{nm} {B} {period} := ⟨rfl, by decide, by decide⟩\n"]
    cases = []
    for phi in range(period):
        t = Tree(lambda y, phi=phi: latch_break(B, period, phi, y, CAP), black)
        h = t.horizon
        parts.append(f"theorem tree{nm}p{phi} : tree (fun y => lf {B} {period} {phi} {h} 0 y 0) {h} {black} 0 0 = true "
                     f":= by\n  decide +kernel\n")
        cases.append(f"    · exact ⟨{h}, {h}, Nat.le_refl _, tree{nm}p{phi}⟩")
    parts.append(f"/-- **`LeftLatch {nm}` for the halves with at most {black} black cells.** -/\n"
                 f"theorem few{nm} : LeftLatchFew b{nm} {black} :=\n"
                 f"  leftLatchFew_of packs{nm} {black} fun φ hφ => by\n"
                 f"    rcases (show {' ∨ '.join(f'φ = {i}' for i in range(period))} by omega) with "
                 f"{' | '.join('rfl' for _ in range(period))}\n" + "\n".join(cases) + "\n")
    return "\n".join(parts)


def latch_module() -> str:
    """The module `Rule30Open.Columns.FewBlackLatchBlocks`: `LeftLatchFew b 6` for the 91 lock-free blocks."""
    black = LATCH_LEAN_BLACK
    blocks = [b for period in LATCH_PERIODS for b in necklaces(period)]
    names = ["".join(map(str, b)) for b in blocks]
    proof = "".join(f"List.forall_mem_cons.2 ⟨few{nm}, " for nm in names) + "by simp" + "⟩" * len(names)
    body = [latch_block_text(b, black) for b in tqdm(blocks, desc="blocks", leave=False)]
    return f"""module

public import Rule30Open.Columns.FewBlackLatch

/-!
# `LeftLatch` for few black cells at the periods 3, 5, 6, 7 and 9

`lockFree` lists the {len(blocks)} primitive blocks of the periods 3, 5, 6, 7 and 9 with both colors, one per rotation
class. For each block, every half black at no more than {black} depths, at any depths, fails the conditions of
`LeftLatch b` from every phase (`leftLatchFew_lockFree`): one `decide +kernel` per block and phase checks the tree of
`FewBlackLatch.lf`. Written by `python -m computations.few_black_left lean-latch`.

The natural-language argument is `FewBlackLatchBlocks.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open
namespace FewBlackLatch

open FewBlackLeft

{chr(10).join(body)}
/-- The primitive blocks of the periods 3, 5, 6, 7 and 9 with both colors, one per rotation class. -/
def lockFree : List (List Bool) := [{', '.join(f'b{nm}' for nm in names)}]

theorem lockFree_length : lockFree.length = {len(blocks)} := rfl

/-- **`LeftLatch` at the periods 3, 5, 6, 7 and 9 for the halves with at most {black} black cells.** -/
theorem leftLatchFew_lockFree : ∀ b ∈ lockFree, LeftLatchFew b {black} :=
  {proof}

end FewBlackLatch
end Rule30Open
"""


# ---------------------------------------------------------------------------------------------------------------------
# The counts of the remarks


def late_black(drv: list[int], start: int, steps: int) -> int:
    """The fewest black cells of the half of `start` beside the periodic driver `drv` over the steps steps // 2 ..
    steps - 1."""
    x, low = start, None
    for t in range(steps):
        if t >= steps // 2:
            c = x.bit_count()
            low = c if low is None else min(low, c)
        x = (x >> 1) ^ (x | (x << 1) | drv[t % len(drv)])
    assert low is not None
    return low


def random_starts(trials: int, seed: int) -> list[int]:
    """Nonzero starts: two of every three of random length 1 to 60 with a black last cell, one of every three with 1 to
    16 black cells among the depths 1 to 121."""
    rng = random.Random(seed)
    out = []
    for trial in range(trials):
        if trial % 3 == 0:
            y = 0
            for _ in range(rng.randint(1, 16)):
                y |= 1 << rng.randint(0, 120)
        else:
            m = rng.randint(1, 60)
            y = rng.getrandbits(m) | (1 << (m - 1))
        out.append(y)
    return out


def late_counts(trials: int = 300, steps: int = 3000, seed: int = 1) -> dict[str, int]:
    """For each driver of the C3-type statements, the fewest black cells over the steps steps // 2 .. steps - 1 of
    `trials` random nonzero starts, from every phase of the driver."""
    drivers = {"000": [0, 0, 0], "010": [0, 1, 0], "0010": [0, 0, 1, 0], "0110": [0, 1, 1, 0]}
    starts = random_starts(trials, seed)
    out = {}
    for name, drv in drivers.items():
        low = min(late_black(drv[ph:] + drv[:ph], y, steps)
                  for y in tqdm(starts, desc=f"driver {name}", leave=False) for ph in range(len(drv)))
        out[name] = low
    return out


def ether3_start(phi: int, width: int) -> int:
    """The kit's period-three ether left half at phase `phi` (`Rule30EtherThree.etherLeft` after `phi` steps: depth k
    holds `ether3 ((2 - k) mod 12) phi`), cut to the depths 1 .. width."""
    return sum(1 << (k - 1) for k in range(1, width + 1) if ETHER3[(2 - k) % 12][phi])


def ether3_breaks(phi: int, width: int) -> tuple[int, int]:
    """The black cells of the cut ether at phase `phi` and its first break of `C3w w011` read from phase `phi`."""
    y = ether3_start(phi, width)
    p, d, v = rotated("C3w011", phi)
    return y.bit_count(), first_break(p, d, v, y, 3 * width + 200)


# ---------------------------------------------------------------------------------------------------------------------
# The commands


def print_tables(names: list[str]) -> None:
    """The horizons, tree sizes, growth and slopes of `names`, every phase."""
    for name in names:
        rows = {phi: statement_rows(name, phi, table_black(name)) for phi in tqdm(phases(name), desc=name, leave=False)}
        print(f"{name}: H(M) by phase (columns), N(M) = nodes with exactly M black cells, nodes and steps of the tree "
              f"of M")
        for m in range(table_black(name) + 1):
            cells = "  ".join(f"H={rows[phi][m][1]:4d} N={rows[phi][m][2]:9d} nodes={rows[phi][m][3]:9d} "
                              f"steps={rows[phi][m][4]:11d}" for phi in rows)
            print(f"  M={m:2d}  {cells}")
        for phi, r in rows.items():
            lean = r[lean_black(name)]
            low = min(x[1] - 7 * x[0] for x in r)
            equal = sum(x[1] - 7 * x[0] == low for x in r)
            print(f"  phase {phi}: growth {growth(r):.3f} (geometric mean of N(M)/N(M-1), last ten levels), slope of "
                  f"H {slope(r):.2f} (least squares, M >= 8), H(M) - 7M >= {low}, with equality for {equal} of the "
                  f"{len(r)} values M <= {len(r) - 1}; M = {lean_black(name)}: H = {lean[1]}, nodes {lean[3]}, steps "
                  f"{lean[4]}, a start attaining it is black at {depths(lean[5])} ({lean[5].bit_count()} black cells)")


def print_latch(black: int) -> None:
    """The survey of LeftLatch over the 91 blocks at `black` black cells."""
    worst: dict[int, tuple[int, str]] = {}
    total_nodes = total_steps = 0
    least = CAP
    blocks = [b for period in LATCH_PERIODS for b in necklaces(period)]
    for b in tqdm(blocks, desc="blocks"):
        nm, period = "".join(map(str, b)), len(b)
        rows = [latch_rows(b, phi, black) for phi in range(period)]
        hs = [r[-1][1] for r in rows]
        nodes = sum(r[-1][3] for r in rows)
        total_nodes += nodes
        total_steps += sum(r[-1][4] for r in rows)
        least = min(least, *hs)
        g = max(growth(r) for r in rows)
        print(f"P={period} {nm}: H({black}) by phase {hs}, nodes {nodes}, growth at most {g:.3f}")
        if period not in worst or max(hs) > worst[period][0]:
            worst[period] = (max(hs), nm)
    print(f"{len(blocks)} blocks, {total_nodes} nodes, {total_steps} simulated steps; H({black}) from {least} to "
          f"{max(h for h, _ in worst.values())}; the largest H({black}) by period: "
          + ", ".join(f"{period}: {h} ({nm})" for period, (h, nm) in worst.items()))


def print_late() -> None:
    """The fewest black cells at late steps of random nonzero starts, and of the single black cell."""
    for name, low in late_counts().items():
        print(f"driver {name}: the fewest black cells over the steps 1500 .. 2999 of 300 random nonzero starts, every "
              f"phase: {low}")
    one = [0] * 4001
    x = 1
    for t in range(4001):
        one[t] = x.bit_count()
        x = (x >> 1) ^ (x | (x << 1))
    print(f"the single black cell at depth 1 beside the zero driver: {one[1000]}, {one[2000]}, {one[4000]} black "
          f"cells at the steps 1000, 2000, 4000")


def ring_starts(name: str, phi: int, width: int = 420) -> list[tuple[int, int, int]]:
    """The starts black at the depths a + 7j (1 <= a <= 7) of the window 1 .. width, alone or with one of the depths
    1 .. 7 flipped, that keep the statement `name` from the phase `phi` through step width - 1: (a, the flipped depth
    or 0, the first break)."""
    p, d, v = rotated(name, phi)
    out = []
    for a in range(1, 8):
        ring = sum(1 << (k - 1) for k in range(a, width + 1, 7))
        for flip in range(8):
            f = first_break(p, d, v, ring ^ (1 << (flip - 1)) if flip else ring, width + 100)
            if f >= width:
                out.append((a, flip, f))
    return out


def print_ether() -> None:
    """The first breaks of the cut ethers under `C3w w011`, against twice their black cells, and the starts of period 7
    with at most one defect that keep the period-four statements through their window."""
    for phi in range(3):
        rows = [(w, *ether3_breaks(phi, w)) for w in range(12, 1201, 12)]
        excess = {f - 2 * m for _, m, f in rows}
        print(f"C3w011 phase {phi}: the ether cut to 12j depths, j = 1 .. 100, has 6j black cells; first break minus "
              f"twice the black cells: {sorted(excess)}; for j = 1 .. 5: {[(w, m, f) for w, m, f in rows[:5]]}")
    for name in ("0001", "0011", "0111"):
        for phi in phases(name):
            print(f"{name} phase {phi}: (a, flipped depth, first break) of the starts a + 7j in the window 1 .. 420 "
                  f"that keep the pattern through step 419: {ring_starts(name, phi)}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    tables = sub.add_parser("tables")
    tables.add_argument("--only", choices=sorted(SPECS))
    latch = sub.add_parser("latch")
    latch.add_argument("--black", type=int, default=LATCH_BLACK)
    lean = sub.add_parser("lean")
    lean.add_argument("name", choices=sorted(SPECS))
    sub.add_parser("lean-latch")
    sub.add_parser("late")
    sub.add_parser("ether")
    a = parser.parse_args()
    if a.command == "tables":
        print_tables([a.only] if a.only else list(SPECS))
    elif a.command == "latch":
        print_latch(a.black)
    elif a.command == "lean":
        sys.stdout.write(q001_module() if a.name == "Q001" else statement_module(a.name))
    elif a.command == "lean-latch":
        sys.stdout.write(latch_module())
    elif a.command == "late":
        print_late()
    else:
        print_ether()


if __name__ == "__main__":
    main()
