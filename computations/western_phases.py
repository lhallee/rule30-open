"""The western phase classes of periodic center blocks, under the test of the kit's main branch, and the phase divisor
that `findings/columns/western-phase-classes.md` reads off them.

A block is a word of P letters that the center reads cyclically, letter t mod P at time t (the kit calls it a clock);
its phase p reads letter (p + t) mod P at time t. A western word of n cells (cells -1 .. -n at time 0) is consistent
with phase p when the cells left of the center follow Rule 30 with the block as the right neighbor of cell -1, and the
gate g(t) = c(t + 1) xor (cell -1 at time t), which is c(t) or (cell 1 at time t) by Rule 30 at cell 0, is produced at
times 0 .. n - 1 by an eastern strip of K cells (cells 1 .. K) from any state and with a free outer input. This is the
test `codes` and `check` of the kit's `Rule30WesternPhaseReturns` on its main branch (commit 55fc21d). Two phases
intersect when one western word is consistent with both, and the phase divisor d is gcd(P, q - p over the
intersecting pairs); the test separates the phases of the block when d > 1. The consistent words only shrink as K or
n grows, so d at (K, n) divides d at any larger K and n.

`computations/western_phases.c` builds the shared western word cell by cell and keeps, for each of the two phases, the
anti-diagonal of the western cells it fixes and the set of strip states that the gates allow; `divisors` and
`phase_pairs` run it. `KIT_TABLE` and `KIT_SHARP` are the rows of the kit's `table` and `sharpTable` at 55fc21d,
which its kernel checks with `check 6 19` and `check 7 16`; `decode` reads one.

    python -m computations.western_phases --table        # the kit's rows against d at K = 6 and 7: under a second
    python -m computations.western_phases --counts       # periods 2 to 16 at K = 6, n = 19, 24, 32, 40: 6 to 15 s
    python -m computations.western_phases --unseparated  # the necklaces with d = 1, to K = 12 at n = 63: 2.5 to 5 s
    python -m computations.western_phases --wide         # periods 2 to 16 at K = 10, n = 19: 40 to 90 s
"""

from __future__ import annotations

import argparse
import math
import subprocess
import sys

from collections.abc import Sequence
from functools import cache
from pathlib import Path

from tqdm.auto import tqdm


KIT_COMMIT = "55fc21d"
# `Rule30WesternPhaseReturns.table` (the batches batch0 .. batch21) at 55fc21d: from the low end, eight bits of block
# (letter 0 in bit 0), four of period, four of divisor, and the depth n above them.
KIT_TABLE = (0x092202, 0x053304, 0x063306, 0x084408, 0x07440c, 0x05440e, 0x065510, 0x095518, 0x135514, 0x05551c,
             0x09551a, 0x04551e, 0x076620, 0x0a6630, 0x076628, 0x052638, 0x0b6634, 0x09662c, 0x05663c, 0x06663a,
             0x04663e, 0x087740, 0x0d7760, 0x087750, 0x087770, 0x097748, 0x0a7768, 0x0b7758, 0x087778, 0x0c7764,
             0x127754, 0x0c7774, 0x0f776c, 0x09775c, 0x06777c, 0x13776a, 0x07777a, 0x0a7776, 0x05777e, 0x098880,
             0x0d88c0, 0x0948a0, 0x0988e0, 0x0b8890, 0x0c88d0, 0x0c88b0, 0x0e88f0, 0x0a88c8, 0x0b88a8, 0x0a88e8,
             0x0d8898, 0x0b88d8, 0x0748b8, 0x0b48f8, 0x0a48a4, 0x0a88e4, 0x0c88d4, 0x0e88b4, 0x0888f4, 0x0a88ac,
             0x1088ec, 0x0988dc, 0x0748bc, 0x0788fc, 0x0888ea, 0x1088da, 0x0588fa, 0x0788f6, 0x0688fe)
# `Rule30WesternPhaseReturns.sharpTable` at 55fc21d, checked with `check 7 16` and divisor equal to the period.
KIT_SHARP = (0x0b6634, 0x09662c, 0x0a88e8, 0x1088b8, 0x0a88e4, 0x0c88d4, 0x0e88b4, 0x0a88ac)
# The block of the kit's `Rule30WesternPhaseAmbiguity` (its `clock`, `pat 9 0x154`), letter 0 first, and the phases
# that its `western_phase_ambiguity` places above one western half.
AMBIGUOUS_BLOCK = "001010101"
AMBIGUOUS_PHASES = (0, 4)


@cache
def _binary() -> Path:
    """computations/western_phases.c, compiled once and kept for later processes (`c_programs.compiled`)."""
    from computations.c_programs import compiled
    return compiled("western_phases", ("-O2",))


def _run(arguments: Sequence[str]) -> list[str]:
    """The output lines of the C program."""
    run = subprocess.run([str(_binary()), *arguments], stdout=subprocess.PIPE, text=True, check=True)
    return [line for line in run.stdout.split("\n") if line]


def canonical(word: str) -> str:
    """The rotation of `word` that is least as the integer with bit t = letter t, letter 0 first: the name the C
    program gives a necklace."""
    return min((word[r:] + word[:r] for r in range(len(word))), key=lambda w: int(w[::-1], 2))


def divisors(K: int, n: int, pmin: int, pmax: int) -> dict[str, int]:
    """The phase divisor at strip width K and depth n of every primitive necklace of period pmin .. pmax, keyed by its
    canonical word."""
    found = {}
    for line in _run(["all", str(K), str(n), str(pmin), str(pmax)]):
        tag, P, word, d = line.split()
        assert tag == "N" and len(word) == int(P)
        found[word] = int(d)
    return found


def phase_pairs(K: int, n: int, words: Sequence[str]) -> dict[str, list[tuple[int, int]]]:
    """For each word, letter 0 first, the pairs of phases p < q, counted from that letter, that share a western word
    at strip width K and depth n."""
    found: dict[str, list[tuple[int, int]]] = {}
    current: list[tuple[int, int]] = []
    for line in _run(["pairs", str(K), str(n), *words]):
        fields = line.split()
        if fields[0] == "X":
            current.append((int(fields[1]), int(fields[2])))
            continue
        tag, P, word, d = fields
        assert tag == "N" and int(d) == divisor(len(word), current)
        found[word] = current
        current = []
    assert list(found) == list(words)
    return found


def divisor(P: int, pairs: Sequence[tuple[int, int]]) -> int:
    """gcd(P, q - p over the pairs)."""
    return math.gcd(P, *(q - p for p, q in pairs))


def decode(row: int) -> tuple[str, int, int]:
    """A row of the kit's tables as (block letter 0 first, divisor, depth)."""
    bits, period, div, depth = row % 256, (row >> 8) % 16, (row >> 12) % 16, row >> 16
    return "".join(str((bits >> t) & 1) for t in range(period)), div, depth


def kit_rows(K: int, rows: Sequence[int]) -> list[tuple[str, int, int, int]]:
    """For each row, (block, kit divisor, depth, d at strip width K and the row's depth), with phases of the row's own
    block."""
    out = []
    for row in rows:
        word, div, depth = decode(row)
        out.append((word, div, depth, divisor(len(word), phase_pairs(K, depth, [word])[word])))
    return out


def table_report() -> None:
    """The kit's rows against the phase divisors computed here."""
    rows = kit_rows(6, KIT_TABLE)
    agree = sum(d == div for _, div, _, d in rows)
    print(f"kit table at {KIT_COMMIT}: {len(rows)} rows, d at K=6 and the row's depth equal to the kit's divisor for "
          f"{agree}; depths {min(r[2] for r in rows)} to {max(r[2] for r in rows)}")
    at19 = divisors(6, 19, 2, 8)
    named = sorted(canonical(word) for word, *_ in rows)
    print(f"the rows name {len(set(named))} distinct necklaces; the primitive necklaces of periods 2 to 8 are "
          f"{len(at19)}, the same set: {named == sorted(at19)}")
    same19 = sum(at19[canonical(word)] == div for word, div, _, _ in rows)
    print(f"d at K=6, n=19 equal to the kit's divisor for {same19} of {len(rows)} rows")
    for word, div, depth, d in rows:
        if div < len(word):
            print(f"  divisor below the period: {word} (necklace {canonical(word)}), divisor {div}, depth {depth}, "
                  f"d here {d}, at n=19 {at19[canonical(word)]}")
    sharp = kit_rows(7, KIT_SHARP)
    print(f"kit sharpTable: {len(sharp)} rows, d at K=7 and the row's depth equal to the period for "
          f"{sum(d == len(word) for word, _, _, d in sharp)}, the kit's divisor equal to the period for "
          f"{sum(div == len(word) for word, div, _, _ in sharp)}; depths {sorted({r[2] for r in sharp})}")


def period_report(found: dict[str, int], label: str) -> None:
    """One line per period: necklaces, how many have d > 1 and d = P, and the histogram of d."""
    print(label)
    for P in sorted({len(word) for word in found}):
        ds = [d for word, d in found.items() if len(word) == P]
        histogram = " ".join(f"d{d}:{ds.count(d)}" for d in sorted(set(ds)))
        print(f"  P={P}: necklaces {len(ds)}, d>1 {sum(d > 1 for d in ds)}, d=P {ds.count(P)}; {histogram}")
    separated = [word for word, d in found.items() if d > 1]
    print(f"  all: {len(found)} necklaces, d>1 {len(separated)}, of which {sum(len(w) >= 9 for w in separated)} of "
          f"period 9 to 16")


def counts_report() -> None:
    """Periods 2 to 16 at K = 6, n = 19 period by period, and the number with d > 1 at n = 24, 32, 40."""
    period_report(divisors(6, 19, 2, 16), "K=6, n=19, periods 2 to 16:")
    for n in tqdm((24, 32, 40), desc="depths", file=sys.stderr):
        found = divisors(6, n, 2, 16)
        print(f"K=6, n={n}: {sum(d > 1 for d in found.values())} of {len(found)} necklaces have d>1")


def unseparated_report() -> None:
    """The necklaces of periods 2 to 16 with d = 1 at K = 6, n = 40, retested at n = 63 with K = 8, 10, 12. A necklace
    with d > 1 keeps d > 1 at larger K and n, so only the ones with d = 1 are retested."""
    found = divisors(6, 40, 2, 16)
    words = [word for word, d in found.items() if d == 1]
    print(f"K=6, n=40: {len(words)} of {len(found)} necklaces have d=1: {' '.join(words)}")
    for K in tqdm((8, 10, 12), desc="widths", file=sys.stderr):
        pairs = phase_pairs(K, 63, words)
        separated = {word: divisor(len(word), pairs[word]) for word in words if divisor(len(word), pairs[word]) > 1}
        words = [word for word in words if word not in separated]
        named = ", ".join(f"{w} (d={d})" for w, d in separated.items()) or "none"
        print(f"K={K}, n=63: d>1 for {named}; {len(words)} keep d=1")
        for word in words:
            gaps = sorted({min(q - p, len(word) - q + p) for p, q in pairs[word]})
            print(f"  {word}: {len(pairs[word])} intersecting pairs, cyclic distances {gaps}: " +
                  " ".join(f"{p},{q}" for p, q in pairs[word]))
    shift = next(r for r in range(9) if AMBIGUOUS_BLOCK[r:] + AMBIGUOUS_BLOCK[:r] == canonical(AMBIGUOUS_BLOCK))
    kit = phase_pairs(12, 63, [AMBIGUOUS_BLOCK])[AMBIGUOUS_BLOCK]
    print(f"the kit's block {AMBIGUOUS_BLOCK} at K=12, n=63, phases of the kit: " + " ".join(f"{p},{q}" for p, q in kit)
          + f"; the kit's pair {AMBIGUOUS_PHASES} among them: {AMBIGUOUS_PHASES in kit}")
    print(f"phase j of {canonical(AMBIGUOUS_BLOCK)} is phase j + {shift} of {AMBIGUOUS_BLOCK}, so the kit's pair "
          f"{AMBIGUOUS_PHASES} is the pair {sorted((p - shift) % 9 for p in AMBIGUOUS_PHASES)} of "
          f"{canonical(AMBIGUOUS_BLOCK)}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--table", action="store_true", help="the kit's rows against d at K = 6 and 7")
    parser.add_argument("--counts", action="store_true", help="periods 2 to 16 at K = 6 and n = 19, 24, 32, 40")
    parser.add_argument("--unseparated", action="store_true", help="the necklaces with d = 1, to K = 12 at n = 63")
    parser.add_argument("--wide", action="store_true", help="periods 2 to 16 at K = 10, n = 19")
    args = parser.parse_args()
    if args.table:
        table_report()
    if args.counts:
        counts_report()
    if args.unseparated:
        unseparated_report()
    if args.wide:
        period_report(divisors(10, 19, 2, 16), "K=10, n=19, periods 2 to 16:")


if __name__ == "__main__":
    main()
