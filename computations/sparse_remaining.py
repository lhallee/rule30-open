"""The blocks of `SparsePeriods` one by one: which exclusion rules each out for the center column, the module
`Rule30Open.Columns.SparseRemaining` that lists the rest in Lean, and the finite game on the rest.

`SparsePeriods.center_few_ones` and `center_few_zeros` reduce an eventually periodic center column with at most two 1s
(two 0s) in a period to one of the 195 blocks 1 0^a 1 0^b (143 blocks 0 1^a 0 1^b) that `sparse_gaps.candidate_blocks`
lists. `choose` gives each pair (v, a, b) an exclusion in Lean for the center column, in this order: `WallSets` on the
block itself (0s), `TailFamilies14` for 0^q u (1s), a block list or class theorem of this repository (`lean_entries`,
read from the Lean sources), the kit's two strip certificates outside its table, its certificate table, and its white
end 1 0^q for q >= 9. A pair with none is left in `remainingOnes` or `remainingZeros`. `lean_module` prints the module:
one lemma `ones_a_b` or `zeros_a_b` per excluded pair, the lists, and the corollaries `center_sparse_ones` and
`center_sparse_zeros`.

`status` sorts all 338 pairs: excluded in Lean by the pinned kit or by this repository without the modules
`SparseLocalA` to `SparseLocalI`, excluded by those modules (the 34 blocks of `local_phases.SPARSE`), excluded by a
computation (`COMPUTED`), or open. `kit_main` names the families of the kit's main branch at commit 55fc21d, read in its
source and not importable here, that reach a pair, each written as a condition on the pair: among them
`Rule30RequiredGapFactor.sparse_cyclic_factor` (isolated 1s whose gaps are all at least 9 must contain the gaps 12, 10,
9 in a row), `Rule30BlackRunsLe8.no_black_run_ge16_len_le8_seed` (1^r u with r >= 16, u of 1 to 8 cells starting with
0), `Rule30PaddedWords.no_padded_word` with the bounds of its `sharpenedCoreBound` (`PADDED_MAIN`) and
`Rule30RunTransitions.not_eventuallyWord_of_good` (`all_good`, a transcription of its `AllGood`) with its sharper
windows `Rule30RunTransitionWindows.not_eventually_combined` (`combined`). `reset_iterations` is the hypothesis of the
criterion `Rule30SevenNineReset.excludes_of_iterate` there, for isolated 1s whose gaps are all 7 or at least 9: some
number k of periods of the block carries the strip set `F` of `Rule30MixedGapClocks` into its set `E` (`RESET_F` and
`RESET_E`, copied from its source). The status prints the pairs it reaches beyond `kit_main`, for which that commit,
as far as read, states no such check.

`components` runs the finite game of `game.py` in C (`game_components.c`) at widths beyond what `game.py` holds: for
each component that can hold a play and shows both values of the left column at a phase, its size, its cyclic period,
its number of such phases (the pairs of `game.bad_pairs`), whether the left column takes both values in one cyclic class
(`game.component_periods`), and whether Jen's theorem on a farther column closes it (`game.jen_open`). The game, the
classes and Jen's theorem exclude a block for every column of every row with a leftmost 1, so in particular for the
center column. `wall_width` is the least width at which `wall_segments.in_set_family` holds. `long_run_tails` is the
hypothesis of `Rule30LongRunTails.not_eventually_longRunTails` on the kit's main branch, a strip set after a run of 1s
that knows column 1 at every 0 of the tail, and `tails_width` the least strip width at which it holds.

    python -m computations.sparse_remaining   # the 338 pairs, the exclusion of each, the kit's main branch, 3 s
    python -m computations.sparse_remaining --lean > Rule30Open/Columns/SparseRemaining.lean   # 3 s
    python -m computations.sparse_remaining --computed   # the four pairs a computation excludes, 20 to 40 s, 0.4 GB
    python -m computations.sparse_remaining --attack 17,18,19   # the game on every remaining pair, 5 minutes
    python -m computations.sparse_remaining --attack 20 --pairs "1,8,13 1,8,16 0,0,6 0,4,9 0,4,10 1,5,9"   # 20 s
    python -m computations.sparse_remaining --attack 17,18,19,20,21 --pairs "1,5,9"   # 11 s, 0.4 GB
    python -m computations.sparse_remaining --walls 9   # the wall-set test at widths 2 to 9 on the 0-blocks, 2 s
    python -m computations.sparse_remaining --tails 15   # the long-run tails criterion on the 0-blocks, 30 s
"""

from __future__ import annotations

import argparse
import functools
import itertools
import re
import subprocess
import sys

from collections import Counter
from pathlib import Path
import numpy as np
from tqdm.auto import tqdm

from computations import local_phases, sparse_gaps, wall_segments
from computations.c_programs import compiled
from computations.cyclic_words import least_rotation


ROOT = Path(__file__).resolve().parent.parent
COLUMNS = ROOT / "Rule30Open" / "Columns"
KIT = ROOT / ".lake" / "packages" / "rule30prize" / "lean" / "Ruliology" / "CellularAutomata"

# The block lists of this repository and the theorem that excludes their blocks for the center column, as
# `center_not_<list> e (he : e ∈ <list>) T shift h` with
# `h : ∀ t ≥ T, center t = (wordOf n bits).getD ((t + shift) % n) false`.
LIST_THEOREMS = {
    "gameBlocks": ("GameBlocks", "center_not_gameBlocks"),
    "gameBlocks16": ("GameBlocksLong", "center_not_gameBlocks16"),
    "restBlocks": ("BitGame", "center_not_restBlocks"),
    "blocks17": ("BitBlocks17", "center_not_blocks17"),
    "blocks18": ("BitBlocks18", "center_not_blocks18"),
    "blocks19": ("BitBlocks19", "center_not_blocks19"),
    "blocks19Wide": ("BitBlocks19Wide", "center_not_blocks19Wide"),
    "blocks20": ("BitBlocks20", "center_not_blocks20"),
    "blocks20Mid": ("BitBlocks20Mid", "center_not_blocks20Mid"),
    "blocks20Wide": ("BitBlocks20Wide", "center_not_blocks20Wide"),
    "blocks21": ("BitBlocks21", "center_not_blocks21"),
    "blocks21Mid": ("BitBlocks21Mid", "center_not_blocks21Mid"),
    "blocks21Wide": ("BitBlocks21Wide", "center_not_blocks21Wide"),
    "blocksPhases18": ("BitPhases", "center_not_blocksPhases18"),
    "blocksPhases19": ("BitPhases19", "center_not_blocksPhases19"),
    "blocksPhases20": ("BitPhases20", "center_not_blocksPhases20"),
    "blocksPhases21": ("BitPhases21", "center_not_blocksPhases21"),
    "blocksLocal": ("BitBlocksLocal", "center_not_blocksLocal"),
    **{local_phases.list_name(module): (module, f"center_not_{local_phases.list_name(module)}")
       for module in local_phases.SPARSE},
}
# The kit's strip certificates outside its table, `Rule30StripCertificates.not_eventually_<word>`.
KIT_WORDS = {"00000011": "Rule30StripCertificates.not_eventually_00000011",
             "01111111": "Rule30StripCertificates.not_eventually_01111111"}
# The pairs (v, a, b) that a computation excludes and no exclusion in Lean does: the test, the block (the least
# rotation of `pairBlock v a b`, or its cube) and the width at which the test closes it, as `components` finds.
COMPUTED = {
    (1, 8, 14): (("game", "000000000000001000000001", 19), ("classes", "000000000000001000000001", 18)),
    (1, 5, 9): (("classes", "0000000001000001", 21), ("jen", "0000000001000001", 21)),
    (1, 5, 12): (("classes", "0000000000001000001", 15), ("game", "0000000000001000001" * 3, 15)),
    (1, 8, 11): (("classes", "000000000001000000001", 16), ("game", "000000000001000000001" * 3, 16)),
}


TESTS = {"game": "the game", "classes": "the cyclic classes", "jen": "the classes with Jen's closure"}


def pairs(v: int) -> list[tuple[int, int]]:
    """The pairs (a, b) of `SparsePeriods` for 1s (v = 1, period at most 27) or 0s (v = 0, period at most 23)."""
    return sparse_gaps.candidate_blocks(27 if v else 23)


def necklace(word: str) -> str:
    """The least rotation of the primitive root of `word`: the necklace that the repeated word reads."""
    return least_rotation(sparse_gaps.primitive_root(word))


def list_body(text: str, name: str) -> str:
    """The text between the brackets of the list `def <name> : List ... := [ ... ]`."""
    match = re.search(rf"^def {name} : List[^\n]*:= \[", text, re.M)
    if not match:
        raise ValueError(f"no list {name}")
    depth, i = 1, match.end()
    while depth:
        depth += {"[": 1, "]": -1}.get(text[i], 0)
        i += 1
    return text[match.end():i - 1]


# An entry of a block list: the block `(n, 0b<bits>)` alone, with its parameters, or with its width.
ENTRY = re.compile(r"\(\((\d+), 0b([01]+)\), \([^()]*\)\)|\(\((\d+), 0b([01]+)\), \d+\)|\((\d+), 0b([01]+)\)")
# A class theorem of this repository, `center_not_<bits> T shift h`, in the UTF-8 bytes of its module.
CLASS_THEOREM = re.compile(r"theorem (center_not_([01]+)) \(T shift : Nat\)\n\s+\(h : ∀ t : Nat, T ≤ t → "
                           r"Rule30Prize\.center t = \(wordOf (\d+) 0b([01]+)\)".encode())


@functools.cache
def list_entries(module: str, name: str) -> list[tuple[str, str]]:
    """The blocks of the list `name` of the module `module`, each as written there (`wordOf n bits`, as n digits) with
    its entry as Lean text."""
    body = list_body((COLUMNS / f"{module}.lean").read_text(encoding="utf-8"), name)
    found = []
    for match in ENTRY.finditer(body):
        n, bits = next((n, bits) for n, bits in zip(match.groups()[::2], match.groups()[1::2]) if n)
        found.append((bits.zfill(int(n)), match.group(0)))
    return found


@functools.cache
def class_theorems() -> list[tuple[str, str, str]]:
    """The class theorems `center_not_<bits>` of the modules of Rule30Open/Columns, in the order of their files: the
    block, the module and the theorem."""
    found = []
    for path in sorted(COLUMNS.glob("*.lean")):
        raw = path.read_bytes()
        start = raw.find(b"\ntheorem center_not_")
        while start >= 0:
            match = CLASS_THEOREM.match(raw, start + 1)
            if match:
                theorem, name_bits, n, bits = (group.decode() for group in match.groups())
                assert name_bits == bits and len(bits) == int(n), (path.name, theorem)
                found.append((bits, path.stem, theorem))
            start = raw.find(b"\ntheorem center_not_", start + 1)
    return found


def lean_entries(local: bool = True) -> dict[str, tuple[str, str, str]]:
    """The blocks that the block lists and class theorems of this repository exclude for the center column, from their
    Lean source: each block, as written there (`wordOf n bits`), mapped to (module, theorem, the list entry as Lean
    text, empty for a class theorem). The first module to name a block keeps it. `local` False leaves out
    `SparseLocalA` to `SparseLocalI`."""
    out: dict[str, tuple[str, str, str]] = {}
    for name, (module, theorem) in LIST_THEOREMS.items():
        if local or module not in local_phases.SPARSE:
            for block, entry in list_entries(module, name):
                out.setdefault(block, (module, theorem, entry))
    for block, module, theorem in class_theorems():
        out.setdefault(block, (module, theorem, ""))
    return out


def tail_thresholds() -> list[tuple[str, int]]:
    """`TailFamilies14.thresholds14`, read from the module: each tail u, as 0s and 1s, with the least q for which no
    column repeats 0^q u."""
    text = (COLUMNS / "TailFamilies14.lean").read_text(encoding="utf-8")
    text = text.split("def thresholds14")[1].split("theorem")[0]
    return [(tail.replace("true", "1").replace("false", "0").replace(", ", "").strip("[]"), int(q))
            for tail, q in re.findall(r"\((\[[a-z, ]+\]), (\d+)\)", text)]


def cert_table() -> list[tuple[int, int, int, int]]:
    """The entries (n, bits, k1, k2) of the kit's `Rule30StripCertificateTable.certTable`, from the pinned kit."""
    text = (KIT / "Rule30StripCertificateTable.lean").read_text(encoding="utf-8")
    text = text.split("def certTable")[1].split("]")[0]
    return [tuple(map(int, entry)) for entry in re.findall(r"\((\d+), (\d+), (\d+), (\d+)\)", text)]


def rotation(word: str, target: str) -> int | None:
    """The least r with word[i] = target[(i + r) % m] for every i, where m = len(target) divides len(word), or None."""
    m = len(target)
    if len(word) % m or word != word[:m] * (len(word) // m):
        return None
    r = (target + target).find(word[:m])
    return r if r >= 0 else None


Choice = tuple[str, str, int, str]  # (kind, target word, rotation, data of the Lean call)


@functools.cache
def wall_set(word: str) -> bool:
    """`wall_segments.in_set_family` at its default width, the test of `WallSets.center_wall_set_block`."""
    return wall_segments.in_set_family(word)


def by_necklace(entries: dict[str, tuple[str, str, str]]) -> dict[str, list[tuple[str, tuple[str, str, str]]]]:
    """The entries of `lean_entries` grouped by the necklace of their block, each group in the order of `entries`: a
    block is a rotation of a power of another only if the two have one necklace."""
    out: dict[str, list[tuple[str, tuple[str, str, str]]]] = {}
    for target, entry in entries.items():
        out.setdefault(necklace(target), []).append((target, entry))
    return out


def choose(v: int, a: int, b: int, entries: dict[str, list[tuple[str, tuple[str, str, str]]]],
           tails: list[tuple[str, int]], certs: list[tuple[int, int, int, int]]) -> Choice | None:
    """The exclusion in Lean that `SparseRemaining` applies to `pairBlock v a b`: (kind, the word it is stated for,
    the rotation that takes the block to it, data for the Lean call), or None when there is none. `entries` are those of
    `lean_entries`, grouped by `by_necklace`, and the first that fits is taken."""
    word = sparse_gaps.block_word(v, a, b)
    if v == 0 and wall_set(word):
        return ("wall", word, 0, "")
    if v == 1:
        for tail, threshold in tails:
            for q in range(threshold, len(word) - len(tail) + 1):
                target = "0" * q + tail
                r = rotation(word, target)
                if r is not None:
                    return ("tail", target, r, f"{tail}|{threshold}|{q}")
    for target, (module, theorem, entry) in entries.get(necklace(word), []):
        if len(target) <= len(word):
            r = rotation(word, target)
            if r is not None:
                return ("list", target, r, f"{theorem}|{entry}|{module}")
    for target, theorem in KIT_WORDS.items():
        r = rotation(word, target)
        if r is not None:
            return ("kitword", target, r, theorem)
    for n, bits, k1, k2 in certs:
        target = format(bits, f"0{n}b")
        r = rotation(word, target)
        if r is not None:
            return ("cert", target, r, f"({n}, {bits}, {k1}, {k2})")
    if v == 1 and a == b and a >= 9:
        target = "1" + "0" * a
        return ("whiteEnd", target, rotation(word, target), str(a))
    return None


def choices(local: bool = True) -> dict[tuple[int, int, int], Choice | None]:
    """The exclusion of every pair (v, a, b) of `SparsePeriods`, with or without the modules `SparseLocalA` to
    `SparseLocalI` (`local`)."""
    entries, tails, certs = by_necklace(lean_entries(local)), tail_thresholds(), cert_table()
    return {(v, a, b): choose(v, a, b, entries, tails, certs) for v in (1, 0) for a, b in pairs(v)}


def bool_list(word: str) -> str:
    """A word of 0s and 1s as a Lean list of Booleans."""
    return "[" + ", ".join("true" if c == "1" else "false" for c in word) + "]"


SIDE = "(by decide) (by decide) (by decide) (by decide +kernel) h"  # the side conditions of `shift_form`


def lemma(v: int, a: int, b: int, choice: Choice) -> str:
    """The Lean lemma that excludes `pairBlock v a b` by the exclusion `choice`."""
    kind, target, r, data = choice
    vb, word = ("true" if v else "false"), sparse_gaps.block_word(v, a, b)
    k = len(word) // len(target)
    if kind == "wall":
        doc = "`WallSets.center_wall_set_block`"
        body = (f"  obtain ⟨T, hT⟩ := h\n"
                f"  exact center_wall_set_block T (pairBlock {vb} {a} {b}) (by decide +kernel) fun t ht => by\n"
                f"    rw [center_eq_cell, hT t ht]\n    rfl\n")
    elif kind == "tail":
        tail, threshold, q = data.split("|")
        doc = f"`tail_thresholds_column` of TailFamilies14, `0^{q} {tail}`"
        body = (f"  obtain ⟨T, shift, hT⟩ :=\n    shift_form (w' := List.replicate {q} false ++ {bool_list(tail)}) "
                f"{k} {r}\n      {SIDE}\n"
                f"  exact tail_thresholds_column single 0 rfl (fun x hx => decide_eq_false (by omega))\n"
                f"    ({bool_list(tail)}, {threshold}) (by decide +kernel) {q} (by decide) 0 T shift fun t ht => by\n"
                f"      rw [evolve_single_center]\n      exact hT t ht\n")
    elif kind == "list":
        theorem, entry, module = data.split("|")
        doc = f"`{theorem}` of {module}"
        call = f"{theorem} {entry} (by decide +kernel) T shift" if entry else f"{theorem} T shift"
        body = (f"  obtain ⟨T, shift, hT⟩ := shift_form (w' := wordOf {len(target)} 0b{target}) {k} {r}\n"
                f"    {SIDE}\n"
                f"  rw [Rule30StripCertificateTable.wordOf_length] at hT\n"
                f"  exact {call} hT\n")
    elif kind == "cert":
        doc = "the kit's `Rule30StripCertificateTable.not_eventually_certTable`"
        body = (f"  refine Rule30StripCertificateTable.not_eventually_certTable {data} (by decide +kernel)\n"
                f"    (ew_of_shift (by decide) ?_)\n"
                f"  exact shift_form (w' := wordOf {len(target)} {int(target, 2)}) {k} {r}\n    {SIDE}\n")
    elif kind == "kitword":
        doc = f"the kit's `{data}`"
        body = (f"  refine {data} (ew_of_shift (by decide) ?_)\n"
                f"  exact shift_form (w' := {bool_list(target)}) {k} {r}\n    {SIDE}\n")
    elif kind == "whiteEnd":
        doc = "the kit's `Rule30WhiteEndNine.not_eventually_white_end_ge9`"
        body = (f"  refine Rule30WhiteEndNine.not_eventually_white_end_ge9 {data} (by decide) "
                f"(ew_of_shift (by decide) ?_)\n"
                f"  exact shift_form (w' := true :: List.replicate {data} false) {k} {r}\n    {SIDE}\n")
    else:
        raise ValueError(kind)
    return (f"/-- `pairBlock {vb} {a} {b}`, by {doc}. -/\n"
            f"theorem {'ones' if v else 'zeros'}_{a}_{b} : ¬ Rule30StripCertificates.EventuallyWord "
            f"(pairBlock {vb} {a} {b}) := by\n  intro h\n{body}\n")


def wrap(items: list[str], first: str, indent: str, last: str = "") -> list[str]:
    """`items` joined by `first` and spaces into lines of at most 118 characters, each line after the first indented
    by `indent`, with `last` after the last item."""
    lines, line = [], first
    for i, item in enumerate(items):
        piece = item + (last if i + 1 == len(items) else "")
        if len(line) + len(piece) + 1 > 118 and line.strip():
            lines.append(line.rstrip())
            line = indent
        line += piece + " "
    lines.append(line.rstrip())
    return lines


def pairs_text(found: list[tuple[int, int]]) -> str:
    """A Lean list of pairs, wrapped."""
    if not found:
        return "[]"
    return "[\n" + "\n".join(wrap([f"({a}, {b})," for a, b in found[:-1]] + [f"({found[-1][0]}, {found[-1][1]})]"],
                                  "  ", "  "))


HEADER = """module

{imports}

/-!
# A center column with at most two 1s in a period repeats one of {n1} blocks, and one with at most two 0s one of {n0}

`SparsePeriods.center_few_ones` and `center_few_zeros` reduce an eventually periodic center column with at most two 1s
(two 0s) in a period to one of 195 blocks `pairBlock true a b` (143 blocks `pairBlock false a b`). The exclusions in
Lean of this repository and of the pinned kit rule out all but the pairs of `remainingOnes` and `remainingZeros`:

* `ones_a_b`, `zeros_a_b`: the exclusion of each other pair, by the theorem its docstring names, after `shift_form`
  turns the block into the form of that theorem, a rotation or, for a block with one 1 or one 0, a word of half its
  length, and `ew_of_shift` back into the kit's form for the kit's theorems.
* `coverOnes`, `coverZeros`: every pair of `SparsePeriods` is in `remainingOnes` or `excludedOnes` (`remainingZeros` or
  `excludedZeros`).
* `center_sparse_ones`: if the center column repeats with period `P > 0` from `T` on and reads 1 at most twice in a
  period, it is eventually `pairBlock true a b` for a pair `(a, b)` of `remainingOnes` ({n1} pairs), with
  `a + b + 2 = P`, or `a = b` and `a + 1 = P`.
* `center_sparse_zeros`: the same for at most two 0s, with `remainingZeros` ({n0} pairs).

The lemmas and the lists come from `computations/sparse_remaining.py`.

The natural-language argument is `SparseRemaining.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open

namespace SparseRemaining

open Ruliology.CellularAutomata SparsePeriods
open Rule30StripCertificateTable (wordOf)

/-- The center column is the kit's cell `0`. -/
theorem center_eq_cell (t : Nat) : Rule30Prize.center t = Rule30Jen.cell t 0 := by
  rw [← evolve_single_center, evolve_single_eq_cell]

/-- **From an eventual word to the shift form of a rotation.** If the center column repeats `w` and `w` read from `0`
is `w'` read from `r`, cyclically with the length `m` of `w'`, which divides that of `w`, then the center column reads
`w'` from some phase from some time on. -/
theorem shift_form {{w w' : List Bool}} (k r : Nat) (hk : 0 < k) (hpos : 0 < w'.length)
    (hlen : w.length = k * w'.length)
    (hrot : ∀ i, i < w.length → w.getD i false = w'.getD ((i + r) % w'.length) false)
    (h : Rule30StripCertificates.EventuallyWord w) :
    ∃ T shift, ∀ t, T ≤ t → Rule30Prize.center t = w'.getD ((t + shift) % w'.length) false := by
  obtain ⟨T, hT⟩ := h
  have hwpos : 0 < w.length := by rw [hlen]; exact Nat.mul_pos hk hpos
  have hdvd : w'.length ∣ w.length := ⟨k, by rw [hlen, Nat.mul_comm]⟩
  have hle : T ≤ w'.length * T := Nat.le_mul_of_pos_left T hpos
  refine ⟨T, w'.length * T - T + r, fun t ht => ?_⟩
  rw [center_eq_cell, hT t ht, hrot _ (Nat.mod_lt _ hwpos), Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd,
    ← Nat.add_mod, show t + (w'.length * T - T + r) = (t - T + r) + w'.length * T by omega,
    Nat.add_mul_mod_self_left]

/-- **From the shift form back to an eventual word**, for the kit's exclusions stated with `EventuallyWord`. -/
theorem ew_of_shift {{w : List Bool}} (hpos : 0 < w.length)
    (h : ∃ T shift, ∀ t, T ≤ t → Rule30Prize.center t = w.getD ((t + shift) % w.length) false) :
    Rule30StripCertificates.EventuallyWord w := by
  obtain ⟨T, shift, hT⟩ := h
  refine ⟨T + (w.length - (T + shift) % w.length), fun t ht => ?_⟩
  rw [← center_eq_cell, hT t (by omega)]
  have hlt := Nat.mod_lt (T + shift) hpos
  have hd := Nat.div_add_mod (T + shift) w.length
  rw [show t + shift = (t - (T + (w.length - (T + shift) % w.length))) +
      w.length * ((T + shift) / w.length + 1) by rw [Nat.mul_succ]; omega, Nat.add_mul_mod_self_left]

"""

FOOTER = """\
/-- **At most two 1s in a period.** If the center column repeats with period `P > 0` from `T` on and reads 1 at most
twice in a period, it is eventually `pairBlock true a b`, that is `1 0^a 1 0^b` repeated, for a pair `(a, b)` of
`remainingOnes`, with `a + b + 2 = P`, or `a = b` and `a + 1 = P`. -/
theorem center_sparse_ones (T P : Nat) (hP : 0 < P)
    (hper : ∀ t, T ≤ t → Rule30Prize.center (t + P) = Rule30Prize.center t)
    (hfew : (List.range P).countP (fun r => Rule30Prize.center (T + r)) ≤ 2) :
    ∃ a b, (a, b) ∈ remainingOnes ∧ (a + b + 2 = P ∨ a = b ∧ a + 1 = P) ∧
      Rule30StripCertificates.EventuallyWord (pairBlock true a b) := by
  obtain ⟨hle, a, b, hab, hb, hP', hw⟩ := center_few_ones T P hP hper hfew
  refine ⟨a, b, ?_, hP', hw⟩
  rcases coverOnes a (List.mem_range.mpr (by omega)) b (List.mem_range.mpr (by omega)) ⟨hab, hb, by omega⟩ with
    h | h
  · exact h
  · exact absurd hw (excludedOnes_not (a, b) h)

/-- **At most two 0s in a period.** The same with `pairBlock false a b`, `0 1^a 0 1^b` repeated, for a pair of
`remainingZeros`. -/
theorem center_sparse_zeros (T P : Nat) (hP : 0 < P)
    (hper : ∀ t, T ≤ t → Rule30Prize.center (t + P) = Rule30Prize.center t)
    (hfew : (List.range P).countP (fun r => !Rule30Prize.center (T + r)) ≤ 2) :
    ∃ a b, (a, b) ∈ remainingZeros ∧ (a + b + 2 = P ∨ a = b ∧ a + 1 = P) ∧
      Rule30StripCertificates.EventuallyWord (pairBlock false a b) := by
  obtain ⟨hle, a, b, hab, hb, hP', hw⟩ := center_few_zeros T P hP hper hfew
  refine ⟨a, b, ?_, hP', hw⟩
  rcases coverZeros a (List.mem_range.mpr (by omega)) b (List.mem_range.mpr (by omega)) ⟨hab, hb, by omega⟩ with
    h | h
  · exact h
  · exact absurd hw (excludedZeros_not (a, b) h)

end SparseRemaining

end Rule30Open"""

KIT_MODULE = {"whiteEnd": "Rule30WhiteEndNine", "cert": "Rule30StripCertificateTable",
              "kitword": "Rule30StripCertificates"}
REPO_MODULE = {"tail": "TailFamilies14", "wall": "WallSets"}


def lean_module(found: dict[tuple[int, int, int], Choice | None] | None = None) -> str:
    """The module `SparseRemaining`: the lemma of every excluded pair, the lists, and the two corollaries."""
    found = choices() if found is None else found
    used, kit = set(), set()
    for choice in found.values():
        if choice is None:
            continue
        if choice[0] == "list":
            used.add(choice[3].split("|")[2])
        elif choice[0] in REPO_MODULE:
            used.add(REPO_MODULE[choice[0]])
        else:
            kit.add(KIT_MODULE[choice[0]])
    imports = [f"public import Ruliology.CellularAutomata.{module}" for module in sorted(kit)]
    imports += ["public import Rule30Open.Columns.SparsePeriods"]
    imports += [f"public import Rule30Open.Columns.{module}" for module in sorted(used)]
    remaining = {v: [(a, b) for (u, a, b), choice in found.items() if u == v and choice is None] for v in (1, 0)}
    excluded = {v: [(a, b) for (u, a, b), choice in found.items() if u == v and choice is not None] for v in (1, 0)}
    text = HEADER.format(imports="\n".join(imports), n1=len(remaining[1]), n0=len(remaining[0]))
    for v in (1, 0):
        tag, vb, bound, name = ("Ones", "true", 27, "ones") if v else ("Zeros", "false", 23, "zeros")
        text += f"/-! ### {'1s' if v else '0s'} -/\n\n"
        text += "".join(lemma(v, a, b, found[(v, a, b)]) for a, b in excluded[v])  # type: ignore[arg-type]
        text += (f"/-- The pairs `(a, b)` of `pairBlock {vb} a b` that no exclusion in Lean rules out. -/\n"
                 f"def remaining{tag} : List (Nat × Nat) := {pairs_text(remaining[v])}\n\n"
                 f"/-- The pairs `(a, b)` excluded above. -/\n"
                 f"def excluded{tag} : List (Nat × Nat) := {pairs_text(excluded[v])}\n\n")
        alternatives = "\n".join(wrap(["rfl"] + ["| rfl"] * (len(excluded[v]) - 1), "    ", "    "))
        text += (f"theorem excluded{tag}_not : ∀ e ∈ excluded{tag},\n"
                 f"    ¬ Rule30StripCertificates.EventuallyWord (pairBlock {vb} e.1 e.2) := by\n"
                 f"  intro e he\n  simp only [excluded{tag}, List.mem_cons, List.not_mem_nil, or_false] at he\n"
                 f"  rcases he with\n{alternatives}\n"
                 + "".join(f"  · exact {name}_{a}_{b}\n" for a, b in excluded[v]) + "\n")
        text += (f"/-- Every pair of `SparsePeriods` is remaining or excluded. -/\n"
                 f"theorem cover{tag} : ∀ a ∈ List.range {bound}, ∀ b ∈ List.range {bound},\n"
                 f"    (a ≤ b ∧ 0 < b ∧ (a + b + 2 ≤ {bound} ∨ a = b ∧ a + 1 ≤ {bound})) →\n"
                 f"    (a, b) ∈ remaining{tag} ∨ (a, b) ∈ excluded{tag} := by\n  decide +kernel\n\n")
    return text + FOOTER


def source(choice: Choice | None) -> str:
    """The theorem behind an exclusion, as `module.theorem` (with `kit:` for the kit's)."""
    if choice is None:
        return ""
    kind, _, _, data = choice
    if kind == "list":
        theorem, _, module = data.split("|")
        return f"{module}.{theorem}"
    return {"wall": "WallSets.center_wall_set_block", "tail": "TailFamilies14.tail_thresholds_column",
            "kitword": f"kit: {data}", "cert": "kit: Rule30StripCertificateTable.not_eventually_certTable",
            "whiteEnd": "kit: Rule30WhiteEndNine.not_eventually_white_end_ge9"}[kind]


def status() -> dict[tuple[int, int, int], tuple[str, str]]:
    """The status of every pair (v, a, b) of `SparsePeriods` with the exclusion behind it: `lean` (the pinned kit or
    this repository without `SparseLocalA` to `SparseLocalI`), `local` (those modules), `computed` (`COMPUTED`) or
    `open`."""
    plain = choices(local=False)
    entries, tails, certs = by_necklace(lean_entries(local=True)), tail_thresholds(), cert_table()
    out = {}
    for key, choice in plain.items():
        if choice is not None:
            out[key] = ("lean", source(choice))
        elif (full := choose(*key, entries, tails, certs)) is not None:  # the blocks of SparseLocalA to SparseLocalI
            out[key] = ("local", source(full))
        elif key in COMPUTED:
            out[key] = ("computed", "; ".join(f"{TESTS[test]} at {width} cells" + (" on the cube" if len(block) > 27
                                                                                   else "")
                                              for test, block, width in COMPUTED[key]))
        else:
            out[key] = ("open", "")
    return out


# `Rule30PaddedWords.paddedBound` of the kit's main branch for the tail 1 0^a 1, a <= 4 (its `sharpenedCoreBound`).
# The tails 1 0^a 1 with a from 5 to 8 have 7 to 10 cells and take `Rule30ArbitraryWhitePadding.paddingThreshold`,
# more than 2^140.
PADDED_MAIN = {0: 8, 1: 9, 2: 17, 3: 13, 4: 17}


def required_gap_factor(v: int, a: int, b: int) -> bool:
    """`Rule30RequiredGapFactor.sparse_cyclic_factor` of the kit's main branch: a column of isolated 1s whose gaps are
    all at least 9 contains the gaps 12, 10, 9 in a row; two gaps a, b, read cyclically as a, b, a, b, cannot."""
    return v == 1 and a >= 9 and b >= 9


def black_runs_le8(v: int, a: int, b: int) -> bool:
    """`Rule30BlackRunsLe8.no_black_run_ge16_len_le8_seed` of the kit's main branch: no column repeats 1^r u with
    r >= 16 and u of 1 to 8 cells starting with 0. For 0 1^a 0 1^b, a <= b, that is 1^b 0 1^a 0 with b >= 16 and
    a + 2 <= 8, or the block with one 0, 1^a 0, with a >= 16."""
    return v == 0 and b >= 16 and (a + 2 <= 8 or a == b)


ONES = "1" * 9, "1" * 4 + "0" + "1" * 7, "1" * 8 + "0" + "11"  # `w9`, `w7`, `w2` of Rule30RunTransitions
TAILS_ODD = "1" * 8 + "0", "1111" + "0" + "11" + "0", "1111" + "0" + "1" * 6 + "0", "1" * 8 + "0" + "1111" + "0"
TAIL_EVEN = "1" * 8 + "010"  # `a8`, `b42`, `b46`, `b84` before an odd run of 1s, `b81` before an even one


def ends_with(word: str, j: int, v: str) -> bool:
    """`EndsWith w j v` of Rule30RunTransitions: the cyclic letters of `word` just before position `j` end with `v`."""
    n = len(word)
    return all(word[(j + len(v) * n - len(v) + k) % n] == v[k] for k in range(len(v)))


def good(word: str, j: int) -> bool:
    """`Good w j` of Rule30RunTransitions on the kit's main branch: the letters of the word before position `j`, read
    cyclically, end with 1^9, 1^4 0 1^7 or 1^8 0 1^2, with 1^8 0, 1^4 0 1^2 0, 1^4 0 1^6 0 or 1^8 0 1^4 0 followed by
    an odd number of 1s, or with 1^8 0 1 0 followed by an even number of 1s, below the length of the word."""
    n = len(word)
    return (any(ends_with(word, j, v) for v in ONES)
            or any(ends_with(word, j, p + "1" * (2 * m + 1)) for m in range(n) for p in TAILS_ODD)
            or any(ends_with(word, j, TAIL_EVEN + "1" * (2 * m)) for m in range(n)))


def all_good(word: str) -> bool:
    """`AllGood` of Rule30RunTransitions: `good` before every 0 of the word. Then `not_eventuallyWord_of_good`
    excludes the word for the center column."""
    return all(good(word, j) for j in range(len(word)) if word[j] == "0")


AGE = {1: 8, 2: 8, 3: 8, 4: 15, 5: 8, 6: 16, 7: 4, 8: 14}  # `age r` of Rule30RunTransitionWindows, r from 1 to 8


def combined(word: str) -> bool:
    """`Combined` of Rule30RunTransitionWindows on the kit's main branch: before every 0 of the word, read cyclically,
    `good` holds or the letters end with 1^(age r) 0 1^r for some r from 1 to 8 (`PairGood`). Then
    `not_eventually_combined` excludes the word for every column of every row with a leftmost 1."""
    return all(good(word, j) or any(ends_with(word, j, "1" * age + "0" + "1" * r) for r, age in AGE.items())
               for j in range(len(word)) if word[j] == "0")


def kit_main(v: int, a: int, b: int) -> list[str]:
    """The families of the kit's main branch at 55fc21d, read in its source, that exclude `pairBlock v a b` for the
    center column, each as its condition on the gaps a <= b between the two 1s (v = 1) or the runs of 1s between the
    two 0s (v = 0)."""
    gaps_7_9 = all(g == 7 or g >= 9 for g in (a, b))
    tests = {
        "Rule30RequiredGapFactor.sparse_cyclic_factor": required_gap_factor(v, a, b),
        # gaps of 7 or at least 9, one of at least 20
        "Rule30MixedGapClocks.excluded_from_twenty": v == 1 and gaps_7_9 and b >= 20,
        # gaps of at least 9, one of at least 17
        "Rule30ResetMixtures.not_eventually_reset_mixtures": v == 1 and a >= 9 and b >= 17,
        # every white run at least 17 (1 1 0^b is one block)
        "Rule30White17Runs.not_eventually_long_white_runs": v == 1 and (a == 0 or a >= 17) and b >= 17,
        # runs of 1s and 0s in (1, >= 10), (2, >= 8), (4, >= 7) or (>= 9, >= 9)
        "Rule30GrammarRuns.not_eventually_grammar": v == 1 and (a == 0 and b >= 8 or a >= 10 and b >= 10),
        # at least 17 white cells, then 1001
        "Rule30PulsePairs.no_tiled_period": v == 1 and a == 2 and b >= 17,
        "Rule30PaddedWords.no_padded_word": v == 1 and a in PADDED_MAIN and b >= PADDED_MAIN[a],
        "Rule30BlackRunsLe8.no_black_run_ge16_len_le8_seed": black_runs_le8(v, a, b),
        # 1^q 0 1 0 with q >= 8
        "Rule30ShieldDiodeMixtures.not_eventually_sub9_mixture_center": v == 0 and a == 1 and b >= 8,
        # 1^r u with r >= 9 and u = 0^q, or 0^c 1 1 0^d with c odd
        "Rule30LongRunTails.not_eventually_pairTails": v == 0 and a in (0, 2) and b >= 9,
        "Rule30RunTransitions.not_eventuallyWord_of_good": v == 0 and all_good(sparse_gaps.block_word(v, a, b)),
        "Rule30RunTransitionWindows.not_eventually_combined": v == 0 and combined(sparse_gaps.block_word(v, a, b)),
    }
    return [name for name, holds in tests.items() if holds]


def wall_width(word: str, max_width: int) -> int | None:
    """The least width from 2 to `max_width` at which `wall_segments.in_set_family` holds for `word`, or None."""
    return next((width for width in range(2, max_width + 1) if wall_segments.in_set_family(word, width)), None)


Strip = tuple[int, ...]  # the cells right of the center, column 1 first


def strip_image(letter: int, strips: frozenset[Strip]) -> frozenset[Strip]:
    """`image` of Rule30StripCertificates: the strips one step after the center reads `letter`, with the cell right of
    the strip free."""
    out = set()
    for strip in strips:
        for free in (0, 1):
            cells = (letter, *strip, free)
            out.add(tuple(cells[j - 1] ^ (cells[j] | cells[j + 1]) for j in range(1, len(strip) + 1)))
    return frozenset(out)


@functools.cache
def long_set(width: int, run: int) -> frozenset[Strip]:
    """`longSet width run` of Rule30LongRunTails on the kit's main branch: the strips of `width` cells reachable after
    `run` 1s at the center, from any strip."""
    strips = frozenset(tuple((n >> j) & 1 for j in range(width)) for n in range(2 ** width))
    for _ in range(run):
        strips = strip_image(1, strips)
    return strips


def tail_ok(strips: frozenset[Strip], tail: str) -> bool:
    """`tailOK` of Rule30LongRunTails: reading `tail` from `strips`, column 1 takes one value on the current set before
    every 0."""
    for letter in map(int, tail):
        if letter == 0 and len({strip[0] for strip in strips}) > 1:
            return False
        strips = strip_image(letter, strips)
    return True


def long_run_tails(word: str, width: int, run: int) -> bool:
    """The hypothesis of `Rule30LongRunTails.not_eventually_longRunTails` on the kit's main branch, with strips of
    `width` cells and the threshold `run`: `word`, read cyclically, cuts at the starts of some of its maximal runs of
    at least `run` 1s into blocks 1^r u whose tails u all pass `tail_ok` from `long_set(width, run)`."""
    n = len(word)
    starts = [i for i in range(n) if word[i] == "1" and word[i - 1] == "0"]
    runs = {i: len(word[i:] + word[:i]) - len((word[i:] + word[:i]).lstrip("1")) for i in starts}
    long = [i for i in starts if runs[i] >= run]
    for k in range(1, len(long) + 1):
        for cut in itertools.combinations(long, k):
            ends = cut[1:] + (cut[0] + n,)
            if all(tail_ok(long_set(width, run), (word + word)[i + runs[i]:end]) for i, end in zip(cut, ends)):
                return True
    return False


def tails_width(word: str, max_width: int) -> tuple[int, int] | None:
    """The least strip width from 1 to `max_width`, with the least threshold, at which `long_run_tails` holds, or
    None."""
    return next(((width, run) for width in range(1, max_width + 1) for run in range(1, len(word) + 1)
                 if long_run_tails(word, width, run)), None)


# `Strip.F` and `Strip.E` of `Rule30Certificates.MixedGapClocks` on the kit's main branch at 55fc21d, copied: sets of
# strips of 12 cells as bit masks, bit r for the strip r of `Rule30StripCertificates.stripStep`.
RESET_F = int(
    "2868302aa120222020290222a020202aa828202b28200222202880208820220a0860202a802022212008802220200022a828202228200022"
    "20288262a020222820281020a020202820280222a0202029802020200820002220288022282802228860202a802022292008802220200222"
    "a808a0022020102020280222a828222ba848200a2120022020280222a020222aa808a00a20200220202000228820202b2820002280202028"
    "20088002202000208020202008200022202880622028022228289022a020202820280202a020202980202028082002222029802228280222"
    "a860202a802022282008802221200222a828a0222820102220288262a828222b20603028802022082009002220200022a828202328200022"
    "202880208028220a806020288020222020080022202002222828a02228200022202882228020222928080002202000202020022280202009"
    "800020080020022020280022282002220820002280202029200880002020002080202020082010222028806028280222a848200a21200220"
    "20280222a020222aa808a00a2020022020200022882020232820002280202028200880022020002080202021082000222028806220280222"
    "28209022a020202820280202a020202880202028082002222029802028280222a860202a802022282008802221200222a828a02228201022"
    "20288262a8282229"
    , 16)
RESET_E = int(
    "2020000000202000002000000020202020200000002000000020000000202000002000000020200000000000002000202020200000200000"
    "0020000000202020202000000020200020200000002020200020200000200000000000000020000000202000002020002000000000200000"
    "2000200000200000002000000020202020002000002000000020000000202020200000000020000000200000002020000020000000002000"
    "2000000000200020002020000020000000000000002000202020000000202000202000000020002000202000002000000000000000200020"
    "0020200000202000200000000020002020202000002000000020000000202020002000000020200020000000002000202020000000200000"
    "0020000000202000002020000020200000000000002000202020000000200000002000000020200020000000002000000020000000202000"
    "0000200000200000000000000020000000200000002020002000000000200020002020000020000000000000002000202000200000200000"
    "0020000000202020000000000020000000200000002020000020000000002000200000000020002000202000002000000000000000200020"
    "2020000000202000202000000020002000202000002000000000000000200020002020000020200020000000002000202020200000200000"
    "0020000000202020"
    , 16)


@functools.cache
def strip_steps(width: int) -> np.ndarray:
    """`stripStep width letter free r` of Rule30StripCertificates for every letter, strip r and free cell: the strip one
    step after the center reads `letter`, the cell right of the strip being `free`. Shape (2, 2^width, 2)."""
    r = np.arange(2 ** width)  # (2^width,)
    return np.stack([np.stack([(((r << 1) | letter) ^ (r | (r >> 1) | (free << (width - 1)))) % 2 ** width
                               for free in (0, 1)], axis=1) for letter in (0, 1)])


@functools.cache
def mask_set(mask: int, width: int) -> np.ndarray:
    """The strips of a bit mask. Shape (2^width,), boolean."""
    return np.array([(mask >> r) & 1 for r in range(2 ** width)], dtype=bool)


def reset_iterations(gaps: tuple[int, ...], limit: int = 100) -> int | None:
    """The least k for which `iterW 12 (blocks gaps) k F` lies in `E`, with `F` and `E` of `RESET_F` and `RESET_E`:
    the hypothesis of `Rule30SevenNineReset.excludes_of_iterate` on the kit's main branch, which excludes the cyclic
    list of pulses, one 1 followed by each gap of 0s, when every gap is 7 or at least 9. None when the sets settle
    outside `E` (`F` holds the image of a safe pulse, `stableF`, so they shrink)."""
    steps, outside = strip_steps(12), ~mask_set(RESET_E, 12)
    word = [letter for gap in gaps for letter in [1] + [0] * gap]
    current, seen = mask_set(RESET_F, 12), set()
    for k in range(limit):
        if not (current & outside).any():
            return k
        if current.tobytes() in seen:
            return None
        seen.add(current.tobytes())
        for letter in word:
            following = np.zeros_like(current)
            following[steps[letter][current].ravel()] = True
            current = following
    return None


Component = tuple[int, int, int, bool, int]  # (size, cyclic period, phases, mixed by class, Jen closes: 1, 0 or -1)


def components(block: str, width: int, jen: bool = False) -> tuple[int, list[Component]]:
    """The game of `block` at `width`, by `game_components.c`: the pairs of `game.bad_pairs`, and for each component
    that can hold a play and shows both values of the left column at a phase, its size, cyclic period, number of such
    phases, whether the left column takes both values in one cyclic class, and whether Jen's theorem on a farther
    column closes it (1 or 0, or -1 when `jen` is False)."""
    binary = compiled("game_components", ("-O2", "-w"))
    out = subprocess.run([str(binary), block, str(width), str(int(jen))], capture_output=True, text=True, check=True)
    found, total = [], 0
    for line in out.stdout.splitlines():
        kind, *numbers = line.split()
        if kind == "c":
            size, cycle, phases, by_class, closed = map(int, numbers)
            found.append((size, cycle, phases, bool(by_class), closed))
        else:
            total = int(numbers[2])
    assert total == sum(phases for _, _, phases, _, _ in found)
    return total, found


def closes(test: str, block: str, width: int) -> bool:
    """Whether `test` excludes `block` at `width`: `game`, no component shows both values of the left column at a
    phase; `classes`, none shows both in one cyclic class; `jen`, every such component is closed by the classes or by
    Jen's theorem."""
    total, found = components(block, width, jen=test == "jen")
    if test == "game":
        return total == 0
    if test == "classes":
        return not any(by_class for _, _, _, by_class, _ in found)
    return not any(by_class and closed == 0 for _, _, _, by_class, closed in found)


def open_sizes(found: list[Component]) -> list[int]:
    """The sizes of the components that neither the classes nor Jen's theorem close."""
    return sorted((size for size, _, _, by_class, closed in found if by_class and closed == 0), reverse=True)


def remaining_pairs() -> list[tuple[int, int, int]]:
    """The pairs (v, a, b) that no exclusion in Lean rules out, the four of `COMPUTED` among them."""
    return [key for key, (state, _) in status().items() if state in ("computed", "open")]


def describe(v: int, a: int, b: int) -> str:
    """The pair as its block, as 1 0^5 1 0^9."""
    x, y = ("1", "0") if v else ("0", "1")
    run = lambda n: "" if n == 0 else f" {y}" if n == 1 else f" {y}^{n}"
    return f"{x}{run(a)} {x}{run(b)}"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--lean", action="store_true", help="print the module SparseRemaining")
    parser.add_argument("--computed", action="store_true", help="check the pairs that a computation excludes")
    parser.add_argument("--attack", type=str, default="", help="the game at these widths on the remaining pairs")
    parser.add_argument("--pairs", type=str, default="", help="only these pairs v,a,b, separated by spaces")
    parser.add_argument("--walls", type=int, default=0, help="the wall-set test up to this width")
    parser.add_argument("--tails", type=int, default=0, help="the long-run tails criterion up to this strip width")
    args = parser.parse_args()
    if args.lean:
        print(lean_module())
        return
    if args.computed:
        for (v, a, b), tests in COMPUTED.items():
            print(f"{describe(v, a, b)} ({v},{a},{b}), block {necklace(sparse_gaps.block_word(v, a, b))}:")
            for test, block, width in tests:
                assert closes(test, block, width) and not closes(test, block, width - 1)
                print(f"  {TESTS[test]}{' on the cube' if len(block) > 27 else ''} "
                      f"{'closes' if test == 'game' else 'close'} it at {width} cells and not at {width - 1}")
                for k in (width - 1, width):
                    total, found = components(block, k, jen=test == "jen")
                    print(f"    at {k} cells: {total} pairs; mixed components (size, cyclic period, phases, mixed by "
                          f"class{', closed by Jen' if test == 'jen' else ''}) "
                          f"{[c if test == 'jen' else c[:4] for c in found]}")
        return
    if args.walls:
        least = {}
        for (v, a, b), (state, _) in status().items():
            word = sparse_gaps.block_word(v, a, b)
            if v == 0 and state in ("open", "local") and "1" * 9 in word + word:
                least[(a, b, state)] = wall_width(word, args.walls)
                print(f"{describe(v, a, b)} {state}: least width of the wall-set test {least[(a, b, state)]}")
        for state, name in (("open", "remaining"), ("local", "SparseLocal")):
            found = [key for key in least if key[2] == state]
            print(f"{len(found)} {name} 0-blocks with nine 1s in a row; the wall-set test holds at a width from 2 to "
                  f"{args.walls} for {sum(least[key] is not None for key in found)} of them")
        return
    if args.tails:
        states = status()
        held = {}
        for (v, a, b), (state, _) in states.items():
            if v == 0 and state in ("open", "local"):
                held[(a, b, state)] = tails_width(sparse_gaps.block_word(v, a, b), args.tails)
                print(f"{describe(v, a, b)} {state}: least strip width and threshold of the long-run tails criterion "
                      f"{held[(a, b, state)]}", flush=True)
        for state, name in (("open", "remaining"), ("local", "SparseLocal")):
            found = [key for key, least in held.items() if key[2] == state]
            print(f"the long-run tails criterion holds at strips of 1 to {args.tails} cells for "
                  f"{sum(held[key] is not None for key in found)} of the {len(found)} {name} 0-blocks")
        return
    if args.attack:
        widths = [int(w) for w in args.attack.split(",")]
        chosen = remaining_pairs()
        if args.pairs:
            wanted = {tuple(map(int, p.split(","))) for p in args.pairs.split()}
            chosen = [key for key in chosen if key in wanted]
        last_row = {}  # the pairs outside `COMPUTED` that reach the last width: (bad pairs, classes close, open sizes)
        for v, a, b in tqdm(chosen, desc="pairs", file=sys.stderr):
            block, row = necklace(sparse_gaps.block_word(v, a, b)), []
            for width in widths:
                last = width == widths[-1]
                total, found = components(block, width, jen=last)
                row.append(f"{width}: {total}")
                if total == 0:
                    break
            classes = not any(by_class for _, _, _, by_class, _ in found)
            if width == widths[-1] and (v, a, b) not in COMPUTED:
                last_row[(v, a, b)] = (total, classes, open_sizes(found))
            print(f"{describe(v, a, b)} ({v},{a},{b}) P={len(block)} pairs " + ", ".join(row) +
                  (f"; at {width}: classes {'close' if classes else 'open'}, open after classes and Jen "
                   f"{open_sizes(found)}" if total else ""), flush=True)
        if last_row:
            totals = [total for total, _, _ in last_row.values()]
            closed = sum(classes for _, classes, _ in last_row.values())
            largest = [sizes[0] for _, _, sizes in last_row.values() if sizes]
            print(f"at {widths[-1]} cells, the {len(last_row)} pairs outside COMPUTED: bad pairs {min(totals)} to "
                  f"{max(totals)}; the classes close {closed}; the classes and Jen leave a component open in "
                  f"{len(largest)}" + (f", the largest of each pair having {min(largest):,} to {max(largest):,} nodes"
                                       if largest else ""))
            smallest = sorted((sizes[0], key) for key, (_, _, sizes) in last_row.items() if sizes)[:5]
            print("the pairs with the smallest largest open component: "
                  + ", ".join(f"({v},{a},{b}) {size:,}" for size, (v, a, b) in smallest))
        return
    states = status()
    for v in (1, 0):
        counts = Counter(state for (u, _, _), (state, _) in states.items() if u == v)
        print(f"{'1 0^a 1 0^b' if v else '0 1^a 0 1^b'}: {len(pairs(v))} pairs; Lean (kit or repository) "
              f"{counts['lean']}, SparseLocal {counts['local']}, computed {counts['computed']}, open {counts['open']}")
    sources = Counter(source_.split(".")[0] if not source_.startswith("kit") else "kit"
                      for state, source_ in states.values() if state == "lean")
    print("the exclusions in Lean by module:", dict(sources))
    for (v, a, b), (state, source_) in states.items():
        main_branch = kit_main(v, a, b)
        print(f"  {v} ({a:2d},{b:2d}) {describe(v, a, b):16s} {state:8s} {source_}"
              + (f" | the kit's main branch: {', '.join(main_branch)}" if main_branch else ""))
    reach = Counter((state, bool(kit_main(*key))) for key, (state, _) in states.items())
    print(f"reached by the kit's main branch: SparseLocal {reach[('local', True)]} of "
          f"{reach[('local', True)] + reach[('local', False)]}, "
          f"remaining {reach[('open', True)] + reach[('computed', True)]}")
    safe = {(a, b): reset_iterations((a, b)) for (v, a, b) in states
            if v == 1 and all(q == 7 or q >= 9 for q in (a, b))}
    beyond = [(a, b) for (a, b), k in safe.items() if k is not None and not kit_main(1, a, b)]
    print(f"Rule30SevenNineReset.excludes_of_iterate: F reaches E for {sum(k is not None for k in safe.values())} of "
          f"the {len(safe)} pairs of 1s whose gaps are all 7 or at least 9, "
          f"{sum(states[(1, a, b)][0] in ('open', 'computed') for a, b in safe)} of them remaining; outside the "
          "families above " + ", ".join(f"{describe(1, a, b)} ({states[(1, a, b)][0]}, k = {safe[(a, b)]})"
                                        for a, b in beyond))
    remaining = {v: [(a, b) for (u, a, b), (state, _) in states.items() if u == v and state in ("open", "computed")]
                 for v in (1, 0)}
    words = [sparse_gaps.block_word(0, a, b) for a, b in remaining[0]]
    print(f"AllGood of Rule30RunTransitions holds for {sum(map(all_good, words))} of the {len(words)} remaining "
          f"0-blocks, and Combined of Rule30RunTransitionWindows for {sum(map(combined, words))}")
    print(f"remaining pairs: {len(remaining[1])} for 1s, {len(remaining[0])} for 0s; distinct blocks up to rotation "
          f"{len({necklace(sparse_gaps.block_word(v, a, b)) for v in (1, 0) for a, b in remaining[v]})}")


if __name__ == "__main__":
    main()
