"""Tests of computations.western_phases: the C program against a direct Python version of the test on small strips,
depths and periods (rows stepped with `step`, every western word tried), and against the divisors of the kit's own
table, which its kernel checks."""

from __future__ import annotations

from computations import western_phases as wp
from computations.rule30 import step


def gates(block: list[int], u: int, n: int) -> list[int]:
    """c(t + 1) xor (cell -1 at time t) for t = 0 .. n - 1, the western word u having cell -j in bit j - 1, from a row
    of n + 1 cells (bit i = cell i - n) stepped with `step`; cell -1 at time t is exact while t < n. `block` holds the
    center's letters at times 0 .. n."""
    row = sum(((u >> (n - 1 - i)) & 1) << i for i in range(n)) | (block[0] << n)
    out = []
    for t in range(n):
        out.append(block[t + 1] ^ ((row >> (n - 1)) & 1))
        row = (step(row) & ((1 << n) - 1)) | (block[t + 1] << n)
    return out


def strip_passes(block: list[int], wanted: list[int], K: int) -> bool:
    """Whether K cells right of the center, from some state and with some cell K + 1 at every time, give c(t) or
    (cell 1 at time t) equal to the wanted gate at every time."""
    states = set(range(1 << K))  # bit i - 1 = cell i
    for t, g in enumerate(wanted):
        states = {s for s in states if block[t] | (s & 1) == g}
        # a row with bit 0 = cell 0, bits 1 .. K = cells 1 .. K and bit K + 1 = cell K + 1
        states = {(step(block[t] | s << 1 | x << (K + 1)) >> 1) & ((1 << K) - 1) for s in states for x in (0, 1)}
    return bool(states)


def reference_pairs(word: str, K: int, n: int) -> list[tuple[int, int]]:
    """The intersecting phase pairs of `word`, from the set of consistent western words of each phase."""
    P = len(word)
    sets = []
    for p in range(P):
        block = [int(word[(p + t) % P]) for t in range(n + 1)]
        sets.append({u for u in range(1 << n) if strip_passes(block, gates(block, u, n), K)})
    return [(p, q) for p in range(P) for q in range(p + 1, P) if sets[p] & sets[q]]


WORDS = ["10", "100", "110", "1000", "1100", "1110", "10100", "11010", "111000", "101100"]


def test_pairs_against_python() -> None:
    """Every intersecting pair, for strips of 1 to 3 cells and depths 6 and 7."""
    for K, n in ((1, 7), (2, 7), (3, 6)):
        found = wp.phase_pairs(K, n, WORDS)
        for word in WORDS:
            assert found[word] == reference_pairs(word, K, n), (word, K, n)


def test_divisors_against_python() -> None:
    """The divisor with early exits for every primitive necklace of periods 2 to 5, against all pairs in Python."""
    for K, n in ((1, 5), (2, 6)):
        found = wp.divisors(K, n, 2, 5)
        assert len(found) == 1 + 2 + 3 + 6
        for word, d in found.items():
            assert wp.canonical(word) == word
            assert d == wp.divisor(len(word), reference_pairs(word, K, n)), (word, K, n)


def test_kit_table() -> None:
    """The kit's divisors for periods 2 to 8 at K = 6, n = 19, and its sharp rows at K = 7, n = 16."""
    assert wp.decode(0x092202) == ("01", 2, 9)
    found = wp.divisors(6, 19, 2, 8)
    assert sorted(wp.canonical(wp.decode(row)[0]) for row in wp.KIT_TABLE) == sorted(found)
    for row in wp.KIT_TABLE:
        word, div, _ = wp.decode(row)
        assert found[wp.canonical(word)] == div, word
    sharp = [wp.decode(row) for row in wp.KIT_SHARP]
    pairs = wp.phase_pairs(7, 16, [word for word, _, _ in sharp])
    assert all(pairs[word] == [] and div == len(word) for word, div, _ in sharp)
