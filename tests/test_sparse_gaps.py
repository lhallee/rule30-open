"""Tests of computations.sparse_gaps: its step table against rows stepped with `step`, its two certificates and two
controls that fail, the first window cell it certifies against direct runs of a strip beside a column driven by chains
of gaps, a failure of the scan against direct runs, the blocks and their uniform exclusions against words and against
the thresholds of the theorems, and its parameters against the Lean modules."""

from __future__ import annotations

import functools

import numpy as np

from computations import sparse_gaps as module
from computations.rule30 import step
from references import ROOT


def test_step_table_against_step() -> None:
    """Each entry of the table against one step of a row holding the column, the window and the free cell."""
    K = 6
    table = module.step_table(K)
    for c in (0, 1):
        for u in (0, 1):
            for r in range(1 << K):
                row = c | (r << 1) | (u << (K + 1))
                assert table[c, u, r] == (step(row) >> 1) & ((1 << K) - 1)


def test_certificates_and_controls() -> None:
    """Both certificates pass; with the first 1 one step early, or with gaps of 21 steps between 0s, they fail."""
    zeros_need = functools.partial(module.compat, 22, 23)
    assert module.check(module.ONES, module.always, module.ones_want)
    assert module.check(module.ZEROS, zeros_need, module.zeros_want)
    assert not module.check(module.ONES, module.always, lambda h, i: int(min(h, 1) <= i))
    weak = module.Certificate(v=0, K=7, M=21, N=23, fuel=64, L=1)
    assert not module.determined(weak, functools.partial(module.compat, 21, 23))


def strip_run(column: list[int], width: int, rng: np.random.Generator) -> list[int]:
    """The cells `k + 1, ..., k + width` at each time, bit `x - 1` for cell `k + x`, of a strip right of column `k`,
    from random cells, with the column reading `column` and random cells entering at the right edge, stepped with
    `step`."""
    mask = (1 << (width + 1)) - 1
    row = int(rng.integers(0, 1 << width)) << 1
    strips = []
    for value in column:
        row = (row & ~1 & mask) | value | (int(rng.integers(0, 2)) << (width + 1))
        strips.append((row >> 1) & ((1 << width) - 1))
        row = step(row)
    return strips


def test_ones_against_direct_runs() -> None:
    """After four gaps between 1s, any two consecutive ones together at least 26 steps, the window at the last 1 lies in
    the set of the last gap's class, and the first cell `i` steps of 0 later is `ones_want`, on 150 random runs of a
    strip of 20 cells."""
    cert = module.ONES
    W, _ = module.levels(cert, cert.L)
    rng = np.random.default_rng(1)
    for _ in range(150):
        gaps = [int(rng.integers(0, 40))]
        for _ in range(3):
            gaps.append(int(rng.integers(max(0, 26 - gaps[-1]), 40)))
        column = [1]
        for g in gaps:
            column += [0] * g + [1]
        last = len(column) - 1
        column += [0] * 40
        strips = strip_run(column, 20, rng)
        assert W[min(gaps[-1], cert.N)][strips[last] & ((1 << cert.K) - 1)]
        for i in range(40):
            assert strips[last + 1 + i] & 1 == module.ones_want(min(gaps[-1], cert.N), min(i, cert.N))


def test_zeros_against_direct_runs() -> None:
    """After a 0, a gap of `a` steps of 1 and a 0, the window at the second 0 lies in the set of the class of `a`, and
    the cell beside the column `i` steps of 1 later, with `a + i >= 22`, is `zeros_want`, on 300 random runs of a strip
    of 20 cells."""
    cert = module.ZEROS
    W, _ = module.levels(cert, cert.L)
    rng = np.random.default_rng(2)
    for _ in range(300):
        a = int(rng.integers(0, 40))
        column = [0] + [1] * a + [0] + [1] * 40
        strips = strip_run(column, 20, rng)
        assert W[min(a, cert.N)][strips[a + 1] & ((1 << cert.K) - 1)]
        for i in range(max(0, cert.M - a), 40):
            assert strips[a + 2 + i] & 1 == module.zeros_want(min(a, cert.N), min(i, cert.N))


def test_zeros_failure_against_direct_runs() -> None:
    """With gaps of 21 steps between 0s, the cell beside the column takes both values 8 steps of 1 after a gap of 13,
    in the scan at the top classes 23 and 30 alike and in direct runs of a strip of 20 cells."""
    for N in (23, 30):
        cert = module.Certificate(v=0, K=9, M=21, N=N, fuel=64, L=1)
        pairs = module.undetermined(cert, functools.partial(module.compat, 21, N))
        assert (13, 8) in pairs and module.at_any_top_class(cert, pairs)
    rng = np.random.default_rng(3)
    column = [0] + [1] * 13 + [0] + [1] * 9
    assert {strip_run(column, 20, rng)[14 + 1 + 8] & 1 for _ in range(100)} == {0, 1}


def test_uniform_exclusions_against_thresholds() -> None:
    """The blocks that `excluded_by` marks, against the families the theorems state: for 1s, `1 0^q` from 9 and
    `0^q 1 0^a 1` from 8, 9, 16, 11 and 17 for `a = 0, ..., 4`; for 0s, `0 1^k` from 9, `0 1^a 0 1^b` with `a <= 3`
    from `b = 9`, and every run of 1s at least 9 long. The kit's bound for two 0s against Theorem B's threshold
    `9 * ((a + 12) // 2)` for `1 <= a <= 8`."""
    thresholds = {0: 8, 1: 9, 2: 16, 3: 11, 4: 17}
    ones = {(a, b) for a, b in module.candidate_blocks(27)
            if (a == b and a >= 9) or (a in thresholds and a < b and b >= thresholds[a])}
    zeros = {(a, b) for a, b in module.candidate_blocks(23) if a >= 9 or (a <= 3 and b >= 9)}
    for v, bound, expected, count in ((1, 27, ones, 77), (0, 23, zeros, 64)):
        marked = {(a, b) for a, b in module.candidate_blocks(bound)
                  if module.excluded_by(v, module.block_word(v, a, b))}
        assert marked == expected and len(marked) == count
    assert module.kit_two_zeros_bound(150) == 99 == max(a + 9 * ((a + 12) // 2) + 1 for a in range(1, 9))


def test_candidate_blocks_against_words() -> None:
    """The blocks left for 1s and for 0s against the periodic columns, up to a shift, of every word of length at most
    the bound with one or two `v`, without the constant one."""
    for v, bound in ((1, 27), (0, 23)):
        columns = set()
        for P in range(1, bound + 1):
            for places in [(i,) for i in range(P)] + [(i, j) for i in range(P) for j in range(i + 1, P)]:
                word = "".join(str(v) if r in places else str(1 - v) for r in range(P))
                root = next(word[:p] for p in range(1, P + 1) if P % p == 0 and word[:p] * (P // p) == word)
                if len(set(root)) > 1:
                    columns.add(min(root[r:] + root[:r] for r in range(len(root))))
        blocks = set()
        for a, b in module.candidate_blocks(bound):
            word = module.block_word(v, a, b)
            root = next(word[:p] for p in range(1, len(word) + 1)
                        if len(word) % p == 0 and word[:p] * (len(word) // p) == word)
            blocks.add(min(root[r:] + root[:r] for r in range(len(root))))
        assert blocks == columns
        assert len(blocks) == len(module.candidate_blocks(bound)) == {27: 195, 23: 143}[bound]


def test_parameters_of_the_lean_modules() -> None:
    """The certificates and first-cell functions the Lean modules check are the ones of this module."""
    ones = (ROOT / "Rule30Open/Columns/SparseOnes.lean").read_text(encoding="utf-8")
    zeros = (ROOT / "Rule30Open/Columns/SparseZeros.lean").read_text(encoding="utf-8")
    c, d = module.ONES, module.ZEROS
    assert f"check true {c.K} {c.M} {c.N} {c.fuel} {c.L} (fun _ _ => true) want = true := by decide +kernel" in ones
    assert "def want (h i : Nat) : Bool := decide (min h 2 ≤ i)" in ones
    assert (f"check false {d.K} {d.M} {d.N} {d.fuel} {d.L} (compat {d.M} {d.N}) want = true := by decide +kernel"
            in zeros)
    assert "def want (_ i : Nat) : Bool := decide (i % 2 = 0 ∧ i ≤ 6)" in zeros
