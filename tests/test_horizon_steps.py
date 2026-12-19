"""Tests of computations.horizon_steps: the C trees against the Python trees of `few_black` and `gap_mass` (horizons,
nodes, and the excess of every node); the statements of the negative result `horizon-steps.md` on small cases
(statements 1 and 2 against K-prefixes enumerated in Python, the excess bound of statement 3, and the first deviation
from the stripe of statement 4 against direct runs); the GE2 prefixes against a transcription of the kit's definitions;
and the fair-coin numbers."""

from __future__ import annotations

import math
import random

from collections import Counter

from computations import few_black, gap_mass, horizon_steps as hs


def held(y: int) -> int:
    """One step of the zero-boundary left half on a packed start."""
    return (y >> 1) ^ (y | (y << 1))


def trace(y: int, length: int) -> list[bool]:
    """The kit's `tr y t` for t < length: bit 0 of y, held(y), held(held(y)), ..."""
    out = []
    for _ in range(length):
        out.append(bool(y & 1))
        y = held(y)
    return out


def test_k_tree_against_few_black() -> None:
    """The horizons and nodes to twelve black cells as `few_black.horizons`, and the excess of every node to ten black
    cells as the nodes of `few_black.tree_nodes` give it."""
    rows, excess = hs.k_tree(12)
    assert [(m, h, nodes) for m, h, nodes, _ in rows] == [(m, h, n) for m, h, _, n in few_black.horizons(12)]
    counted: Counter[tuple[int, int]] = Counter()
    for rem, y, nxt in few_black.tree_nodes(65, 10):  # H(10) = 65, so the cap of `first_white` is never reached
        if rem < 10:
            counted[10 - rem, few_black.first_white(y, 65) - nxt] += 1
    assert {key: count for key, count in excess.items() if key[0] <= 10} == dict(counted)
    assert [e for *_, e in rows] == [-1, 1, 4, 5, 4, 9, 7, 19, 20, 20, 19, 26, 24]


def test_gap_tree_against_gap_mass() -> None:
    """The least horizons and the nodes to thirty black cells as `gap_mass.horizons`."""
    assert hs.gap_tree(30) == [(m, h, n) for m, h, _, n in gap_mass.horizons(30)]


def k_prefix_weights(length: int) -> Counter[tuple[int, int]]:
    """The number of K-prefixes of length n and weight w, keyed by (n, w), for n <= length, from prefixes extended one
    bit at a time, each trace bit read from a direct run of the prefix."""
    counts: Counter[tuple[int, int]] = Counter({(0, 0): 1})
    level = [0]
    for n in range(length):
        grown = []
        for y in level:
            for bit in (0, 1):
                z = y | (bit << n)
                if n % 2 == 1 or trace(z, n + 1)[n]:
                    grown.append(z)
        level = grown
        counts.update((n + 1, z.bit_count()) for z in level)
    return counts


def test_minimal_weight_form_and_tree_identity() -> None:
    """The K-prefixes of length n number 2^(n // 2), H(M) - 1 is the longest K-prefix of weight at most M, and the
    nodes with M + 1 black cells are as many as the K-prefixes of weight M of all lengths."""
    rows, _ = hs.k_tree(7)
    weights = k_prefix_weights(24)  # H(6) - 1 = 24: every K-prefix of weight at most 6 is counted
    for n in range(25):  # seed prefixes and trace prefixes correspond one to one
        assert sum(count for (k, _), count in weights.items() if k == n) == 2 ** (n // 2)
    for m in range(6):
        assert rows[m][1] - 1 == max(n for n, w in weights if w <= m)
    for m in range(7):
        assert rows[m + 1][2] == sum(count for (n, w), count in weights.items() if w == m)


def test_excess_bound() -> None:
    """H(M + 1) <= H(M) + 1 + E(M + 1) to fourteen black cells."""
    rows, _ = hs.k_tree(14)
    for m in range(14):
        assert rows[m + 1][1] <= rows[m][1] + 1 + rows[m + 1][3]


def test_stripe_deviation_counts_down_to_white() -> None:
    """The first deviation from the stripe drops by one per step while it is positive, and it is the number of steps
    to the next white trace bit, on random starts and on starts that follow the stripe for a while."""
    rng = random.Random(30)
    stripe = int("01" * 60, 2)
    for i in range(400):
        if i % 2:
            z = rng.getrandbits(rng.randint(1, 90))
        else:
            p = rng.randint(0, 80)  # follow the stripe below bit p and differ at bit p
            z = ((stripe & ((1 << p) - 1)) | ((stripe >> p & 1 ^ 1) << p)) | (rng.getrandbits(20) << (p + 1))
            assert hs.stripe_deviation(z) == p
        p = hs.stripe_deviation(z)
        if p >= 1:
            assert hs.stripe_deviation(held(z)) == p - 1
        assert trace(z, p + 1) == [True] * p + [False]


PAIRS = {(2, 2), (2, 4), (2, 5), (3, 3), (3, 5), (4, 5), (5, 2), (5, 3), (5, 5)}


def kit_delta(q: int, kick: bool) -> int | None:
    """The kit's `delta 1 q kick` (kit main, `Rule30Certificates.PeriodTwoWidth13`), clause by clause."""
    if q < 10:
        return 10 if kick else (q + 1 if q < 9 else None)
    if q < 60:
        s, before = (q - 10) % 10, (q - 10) // 10
        if not kick:
            return q + 1 if s < 9 else None
        if s % 2 == 1 and 3 <= s:
            g = (s + 1) // 2
            if 2 <= g <= 5 and (before == 0 or (before + 1, g) in PAIRS):
                return 10 + 10 * (g - 1)
        return None
    return None


def kit_ge2(b: list[bool], m: int) -> bool:
    """The kit's `GE2 b m = GValid b m ∧ E2Run b m` (kit main, `Rule30PeriodTwoWidth13`), clause by clause."""
    valid = ((m == 0 or not b[0]) and all(b[2 * j + 1] for j in range(m))
             and all(b[2 * j] or b[2 * j + 2] for j in range(m - 1)))

    def run(j: int) -> int | None:  # `run 1 (fun s => s % 2 == 0 && !b s) 10 j`
        q: int | None = 10
        for s in range(1, j + 1):
            q = None if q is None else kit_delta(q, s % 2 == 0 and not b[s])
        return q

    return valid and all(run(j) is not None for j in range(2 * m))


def ge2_reference(length: int) -> list[tuple[int, int, int]]:
    """For every even n <= length: the y < 2^n with `GE2 (tr y) (n / 2)` and their least weight, from the prefixes of
    length n - 2 extended by two bits (a GE2 prefix shortens to a GE2 prefix, the kit's `ge2_mono` and
    `prefixDet_GE2`)."""
    out, level = [], [0]
    for n in range(2, length + 1, 2):
        level = [z for y in level for z in (y | (bits << (n - 2)) for bits in range(4)) if kit_ge2(trace(z, n), n // 2)]
        out.append((n, len(level), min((z.bit_count() for z in level), default=-1)))
    return out


def test_ge2_against_kit_definitions() -> None:
    """The GE2 prefixes to length 40, their number and least weight, as the transcribed kit definitions give them;
    ConjS4GE2 holds there with equality at lengths 2, 14 and 34."""
    rows = hs.ge2_prefixes(40)
    assert rows == ge2_reference(40)
    margins = {n: 4 * least - n - 2 for n, _, least in rows}
    assert min(margins.values()) == 0 and [n for n, m in margins.items() if m == 0] == [2, 14, 34]


def test_coin_numbers() -> None:
    """The fair-coin predictions quoted by the negative result."""
    assert math.isclose(hs.coin_growth(math.sqrt(2)), 1 + math.sqrt(2))
    alpha = hs.coin_density(math.sqrt(2))
    assert round(alpha, 4) == 0.1100 and round(1 / alpha, 2) == 9.09
    theta = hs.gap_theta()
    assert math.isclose(theta ** 10, theta ** 4 + 1)
    assert round(theta ** 2, 5) == 1.19386 and round(hs.coin_growth(theta), 5) == 1.20419
    assert round(1 / hs.coin_density(theta), 3) == 3.416
    theta = hs.ge2_theta()
    assert round(theta, 6) == 1.141476 and round(hs.coin_density(theta), 4) == 0.2486
    assert [hs.coin_least(10, c) for c in (1, 4, 1024)] == [10, 4, 0]  # 1 + 10 + 45 + 120 = 176 < 256 <= 386


def test_ge2_growth_against_counts() -> None:
    """The GE2 prefixes grow by theta^2 per two steps: the counts of lengths 2k and 2k - 6 differ by theta^6 to within
    1% from length 44 on."""
    counts = {n: count for n, count, _ in hs.ge2_prefixes(60)}
    growth = hs.ge2_theta() ** 6
    for n in range(44, 61, 2):
        assert abs(counts[n] / counts[n - 6] / growth - 1) < 0.01
