"""Tests of computations.sparse_remaining: the C game of `components` against `game.py`, the families of the kit's main
branch against their statements on the words, its long-run tails and its reset criterion against the facts it proves,
`rotation` against string rotations, and the status of the 338 pairs against the modules SparseLocalA to SparseLocalI
and the generator against SparseRemaining.lean."""

from __future__ import annotations

import re

from collections import Counter

from computations import game, local_phases, sparse_gaps
from references import ROOT


def test_components() -> None:
    """On small blocks, `components` finds the pairs of `game.bad_pairs`, the size, cyclic period and class mixing of
    each component that `game.component_periods` finds mixed by phase, and the open components of `game.jen_open`;
    and the cyclic classes exclude 1 0^5 1 0^12 at 15 cells and not at 14, as the entry states."""
    from computations import sparse_remaining
    for word, width in (("0001", 6), ("0000001", 7), ("001", 8), ("00101", 6), ("0010001", 5), ("01111111", 6)):
        total, found = sparse_remaining.components(word, width, jen=True)
        assert total == game.bad_pairs(word, width), word
        expected = sorted((size, cycle, by_class) for size, cycle, by_phase, by_class
                          in game.component_periods(word, width) if by_phase)
        assert sorted((size, cycle, by_class) for size, cycle, _, by_class, _ in found) == expected, word
        assert sorted((size for size, *_, closed in found if closed == 0), reverse=True) == game.jen_open(word, width)
    assert sparse_remaining.closes("game", "01111111", 6) and not sparse_remaining.closes("game", "0001", 6)
    block = "0000000000001000001"  # 1 0^5 1 0^12
    assert sparse_remaining.closes("classes", block, 15) and not sparse_remaining.closes("classes", block, 14)


def run_good(runs: list[int], i: int) -> bool:
    """The condition that Rule30RunTransitions states at the 0 after run r_i of the cyclic runs of 1s of a word whose
    0s are isolated: r_i >= 9; r_i = 7 and r_(i-1) >= 4; r_i in {1, 2, 3, 5} and r_(i-1) >= 8; r_i odd, r_(i-1) in
    {2, 6} and r_(i-2) >= 4; r_i odd, r_(i-1) = 4 and r_(i-2) >= 8; or r_i even, r_(i-1) = 1 and r_(i-2) >= 8."""
    n = len(runs)
    r, before, earlier = runs[i], runs[(i - 1) % n], runs[(i - 2) % n]
    return (r >= 9 or r == 7 and before >= 4 or r in (1, 2, 3, 5) and before >= 8
            or r % 2 == 1 and before in (2, 6) and earlier >= 4 or r % 2 == 1 and before == 4 and earlier >= 8
            or r % 2 == 0 and before == 1 and earlier >= 8)


def runs_good(runs: list[int]) -> bool:
    """`AllGood` of Rule30RunTransitions on the runs: `run_good` at every run."""
    return all(run_good(runs, i) for i in range(len(runs)))


AGE = {1: 8, 2: 8, 3: 8, 4: 15, 5: 8, 6: 16, 7: 4, 8: 14}  # the table `age` of Rule30RunTransitionWindows


def runs_combined(runs: list[int]) -> bool:
    """`Combined` of Rule30RunTransitionWindows on the runs: at every run `run_good`, or r_i from 1 to 8 after a run
    r_(i-1) >= age r_i."""
    return all(run_good(runs, i) or runs[i] in AGE and runs[(i - 1) % len(runs)] >= AGE[runs[i]]
               for i in range(len(runs)))


def test_kit_main() -> None:
    """`all_good` agrees with the condition on runs of Rule30RunTransitions on every word 1^a 0 1^b 0 with a, b up to
    12 and on the module's four examples, and `combined` with that of Rule30RunTransitionWindows up to 20 and on its
    `mixedExample`; `black_runs_le8` holds exactly when a rotation of the block or of its square
    is 1^r u with r >= 16 and u of 1 to 8 cells starting with 0; `required_gap_factor` exactly when the 1s are isolated
    with every gap from 9 to 16 and the gaps 12, 10, 9 do not follow one another cyclically."""
    from computations import sparse_remaining
    word = lambda runs: "".join("1" * r + "0" for r in runs)
    for runs in [[a, b] for a in range(1, 13) for b in range(1, 13)]:
        assert sparse_remaining.all_good(word(runs)) == runs_good(runs), runs
    for runs in ([9, 7, 7], [9, 5, 7], [9, 1, 8, 1, 8], [9, 2, 5, 7, 7]):
        assert sparse_remaining.all_good(word(runs)) and runs_good(runs)
    for runs in [[a, b] for a in range(1, 21) for b in range(1, 21)] + [[a] for a in range(1, 21)]:
        assert sparse_remaining.combined(word(runs)) == runs_combined(runs), runs
    mixed = word([16, 4, 9, 1, 4, 9])  # `mixedExample`: combined, and neither rule alone covers it
    assert sparse_remaining.combined(mixed) and not sparse_remaining.all_good(mixed)
    for a, b in sparse_remaining.pairs(0):
        root = sparse_gaps.primitive_root(sparse_gaps.block_word(0, a, b))
        rotations = {(root * k)[i:] + (root * k)[:i] for k in (1, 2) for i in range(len(root) * k)}
        assert any(re.fullmatch("1{16,}0[01]{0,7}", w) for w in rotations) == sparse_remaining.black_runs_le8(0, a, b)
    for a, b in sparse_remaining.pairs(1):
        gaps = [a, b] if a < b else [a]
        triple = any(gaps[i % len(gaps)] == 12 and gaps[(i + 1) % len(gaps)] == 10 and gaps[(i + 2) % len(gaps)] == 9
                     for i in range(len(gaps)))
        excluded = min(gaps) >= 9 and (max(gaps) > 16 or not triple)
        assert excluded == sparse_remaining.required_gap_factor(1, a, b), (a, b)


def test_long_run_tails() -> None:
    """The strip sets of Rule30LongRunTails on the kit's main branch against the facts it proves or checks: after nine
    1s the five-cell strip is 0 1 * * * (`longSet_five`); the tails 0^q, 0 1 1 0 0 0, 0 0 0 1 0 0 and 0^a 1 1 0^c with
    a odd pass (`tail_white`, `tail_011000`, `tail_000100`, `tail_odd_pair`), and 0 1 0 1^8 0^c for c < 60 (its
    docstring), while 0 0 1 1 0 does not; the word of `not_eventually_two_tails` passes; and after one 1 the strips of
    eight cells show both values of column 1."""
    from computations import sparse_remaining
    strips = sparse_remaining.long_set(5, 9)
    assert strips == {(0, 1, c, d, e) for c in (0, 1) for d in (0, 1) for e in (0, 1)}
    tails = ["0" * q for q in range(1, 20)] + ["011000", "000100"]
    tails += ["0" * a + "11" + "0" * c for a in range(1, 10, 2) for c in range(8)]
    tails += ["010" + "1" * 8 + "0" * c for c in range(60)]
    assert all(sparse_remaining.tail_ok(strips, tail) for tail in tails)
    assert not sparse_remaining.tail_ok(strips, "00110")  # an even white run before 1 1, then a 0
    assert sparse_remaining.long_run_tails("1" * 9 + "011000" + "1" * 10 + "000100", 5, 9)
    assert not sparse_remaining.long_run_tails("1" * 9 + "00110", 5, 9)
    assert not sparse_remaining.tail_ok(sparse_remaining.long_set(8, 1), "0")


def test_reset() -> None:
    """The reset criterion of Rule30SevenNineReset on the kit's main branch against the facts its modules prove: `F`
    holds the image of a pulse with a safe gap (`stableF`); a single gap q of 7 or at least 9 resets iff q >= 15
    (`single_gap_reset_iff_fifteen`); 9, 7, 9, 7, 19 never resets (`not_reset_iter_nineteen_witness`); the motif of
    ten gaps resets in one period (`reset_motif`); a list with a gap of at least 20 within two
    (`excluded_from_twenty`); and 1 0^7 1 0^b resets in two periods for b from 13 to 18."""
    import numpy as np
    from computations import sparse_remaining
    steps, inside = sparse_remaining.strip_steps(12), sparse_remaining.mask_set(sparse_remaining.RESET_F, 12)
    for gap in [7] + list(range(9, 21)):
        current = inside
        for letter in [1] + [0] * gap:
            following = np.zeros_like(current)
            following[steps[letter][current].ravel()] = True
            current = following
        assert not (current & ~inside).any(), gap
    for gap in [7] + list(range(9, 23)):
        assert (sparse_remaining.reset_iterations((gap,)) is not None) == (gap >= 15), gap
    assert sparse_remaining.reset_iterations((9, 7, 9, 7, 19)) is None
    assert sparse_remaining.reset_iterations((9, 9, 7, 9, 9, 7, 9, 9, 7, 9)) == 1
    assert all(sparse_remaining.reset_iterations(gaps) <= 2 for gaps in ((7, 20), (20, 7, 7), (9, 7, 21)))
    assert [sparse_remaining.reset_iterations((7, b)) for b in range(13, 19)] == [2] * 6


def test_rotation() -> None:
    """`rotation` finds the least shift that reads a word as a power of a rotation of the target, for every string
    rotation of four targets, and None when the word is no such power."""
    from computations import sparse_remaining
    for target in ("0010111", "0101", "1", "000100"):
        m = len(target)
        for r in range(m):
            for k in (1, 2, 3):
                word = (target[r:] + target[:r]) * k
                found = sparse_remaining.rotation(word, target)
                assert found is not None and found <= r
                assert all(word[i] == target[(i + found) % m] for i in range(len(word)))
                assert found == min(s for s in range(m) if all(word[i] == target[(i + s) % m] for i in range(m)))
    assert sparse_remaining.rotation("0011", "0101") is None and sparse_remaining.rotation("010", "01") is None


def test_status() -> None:
    """For 1s, 93 pairs are excluded in Lean without SparseLocalA to SparseLocalI, 31 by them, 4 by a computation and
    67 are open; for 0s 86, 3, 0 and 54. The pairs of those modules are the 34 blocks of `local_phases.SPARSE`, the
    lists of SparseRemaining.lean hold the pairs left, and `lemma` prints the lemmas of SparseRemaining.lean for one
    pair of each kind of exclusion: a strip word of the kit, a tail, a block list, the white end, the kit's table, a
    wall set and a class theorem."""
    from computations import sparse_remaining
    states = sparse_remaining.status()
    assert Counter((v, state) for (v, _, _), (state, _) in states.items()) == {
        (1, "lean"): 93, (1, "local"): 31, (1, "computed"): 4, (1, "open"): 67,
        (0, "lean"): 86, (0, "local"): 3, (0, "open"): 54}
    local = {sparse_remaining.necklace(sparse_gaps.block_word(*key)) for key, (state, _) in states.items()
             if state == "local"}
    assert local == {block for blocks in local_phases.SPARSE.values() for block in blocks}
    assert all(states[key][0] == "computed" for key in sparse_remaining.COMPUTED)
    text = (ROOT / "Rule30Open" / "Columns" / "SparseRemaining.lean").read_text(encoding="utf-8")
    for v, name in ((1, "remainingOnes"), (0, "remainingZeros")):
        listed = [(int(a), int(b)) for a, b in re.findall(r"\((\d+), (\d+)\)", sparse_remaining.list_body(text, name))]
        left = [(a, b) for (u, a, b), (state, _) in states.items() if u == v and state in ("computed", "open")]
        assert listed == left
    found = sparse_remaining.choices()
    for key in ((1, 0, 6), (1, 0, 8), (1, 5, 15), (1, 9, 9), (0, 0, 8), (0, 0, 9), (0, 4, 11)):
        assert sparse_remaining.lemma(*key, found[key]) in text, key
    assert text.rstrip().endswith(sparse_remaining.FOOTER)
