"""Tests of computations.few_black_long: the C beam search against a Python beam that computes each trace bit by
stepping the start, on a run that crosses four 64-bit words; the exhaustive beam against the horizons of `few_black`
through statement 1 of `negative-results/period-two/horizon-steps.md`; the prefixes it prints against a direct run; and
the module `FewBlackLong.lean` against direct runs of its two starts and against the text the generator writes for
them."""

from __future__ import annotations

import re

from pathlib import Path

from computations import few_black, few_black_long as fbl


MODULE = Path(__file__).resolve().parent.parent / "Rule30Open" / "PeriodTwo" / "FewBlackLong.lean"
MASK = (1 << 64) - 1


def held(y: int) -> int:
    """One step of the zero-boundary left half on a packed start."""
    return (y >> 1) ^ (y | (y << 1))


def python_beam(width: int, length: int, seed: int, every: int) -> tuple[dict[int, int], dict[int, tuple[int, ...]]]:
    """The beam of `few_black_long.c` in Python: the next trace bit of a prefix y of length n is bit 0 of
    held^n(y) with bit n of y added, found by stepping y n times rather than by the antidiagonal; ties are broken by the
    same xorshift64 keys, then by the order in which the prefixes are made."""
    state = 88172645463325252 ^ ((seed * 0x9E3779B97F4A7C15) & MASK)

    def key() -> int:
        nonlocal state
        state ^= (state << 13) & MASK
        state ^= state >> 7
        state ^= (state << 17) & MASK
        return state & 0xFFFFFFFF

    kept = [(1, 1, key())]  # (prefix, weight, key) at length 1: the trace bit at step 0 is y_0, which must be black
    least: dict[int, int] = {}
    prefixes: dict[int, tuple[int, ...]] = {}
    for pos in range(1, length):
        made = []
        for y, w, _ in kept:
            z = y
            for _ in range(pos):
                z = held(z)
            for bit in (0, 1):
                if pos % 2 == 0 and (z & 1) ^ bit == 0:
                    continue  # a white even step
                made.append((y | (bit << pos), w + bit, key()))
        order = sorted(range(len(made)), key=lambda i: (made[i][1], made[i][2], i))
        kept = [made[i] for i in order[:width]]
        n = pos + 1
        if n % 2 == 0:
            least[n] = kept[0][1]
            if n % every == 0 or n == length:
                prefixes[n] = tuple(b for b in range(n) if kept[0][0] >> b & 1)
    return least, prefixes


def test_c_against_python() -> None:
    """The C search and the Python search print the same least weights and prefixes, for two seeds."""
    for width, length, seed in ((24, 270, 5), (9, 140, 2)):
        assert fbl.beam(width, length, seed, 30) == python_beam(width, length, seed, 30)


def test_exhaustive_beam_against_horizons() -> None:
    """At width 2^16 the beam keeps every K-prefix through length 32, so its least weight at length n is the least
    weight m(n) of a K-prefix, which statement 1 of horizon-steps.md reads from the horizons: m(n) = min {M : H(M) > n}.
    """
    least, _ = fbl.beam(1 << 16, 32, 1, 32)
    horizons = [h for _, h, _, _ in few_black.horizons(7)]
    assert horizons == [1, 3, 7, 13, 17, 19, 25, 33]
    for n in range(2, 33, 2):
        assert least[n] == min(m for m, h in enumerate(horizons) if h > n)


def test_prefixes_survive() -> None:
    """Every printed prefix, as a start, keeps depth 1 black at every even step below its length, by a direct run."""
    _, prefixes = fbl.beam(200, 400, 3, 50)
    assert sorted(prefixes) == [50, 100, 150, 200, 250, 300, 350, 400]
    for n, bits in prefixes.items():
        assert few_black.first_white(fbl.start_of(bits), n) == n


def test_module_starts() -> None:
    """The two starts of the module, read from its file, keep depth 1 black at every even step below 1000 and 2000 by a
    direct run, have 117 and 232 black cells at the listed depths, and are written as the generator writes them."""
    text = MODULE.read_text(encoding="utf-8")
    found = {}
    for n in fbl.LENGTHS:
        y = int(re.search(rf"^def start{n} : Nat := (\d+)$", text, re.M).group(1))
        bits = tuple(b for b in range(y.bit_length()) if y >> b & 1)
        depths = [int(k) for k in re.search(rf"^def depths{n} : List Nat := \[([\d, ]+)\]$", text, re.M)
                  .group(1).split(", ")]
        assert depths == [b + 1 for b in bits]
        assert few_black.first_white(y, n) == n
        assert fbl.lean_witness(n, bits) in text
        found[n] = len(bits)
    assert found == {1000: 117, 2000: 232}
    head = fbl.fill(fbl.HEAD, {"n0": 1000, "w0": 117, "t0": 977, "n1": 2000, "w1": 232, "t1": 1991})
    assert text.startswith(head)
    assert text.endswith(fbl.TAIL)
