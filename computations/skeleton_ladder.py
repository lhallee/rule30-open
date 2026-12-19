"""The window game beside 0001 with column 1 in the kit's skeleton: the channel ladder to 35 cells, the periodic free
bits it sustains, the core of one word, and the periodic chains of columns, quoted by
negative-results/columns/channel-ladder.md and findings/columns/periodic-free-bits.md.

Beside a center that repeats 0001, column 1 of a right half that shows one block 0011 stays in the skeleton: from then
on it reads 0 b 1 1 on every block, with one free bit b per block and no two black free bits in a row
([SkeletonLock](../Rule30Open/Columns/SkeletonLock.md)). The window of columns 1 .. W, with the phase t mod 4 and
column W + 1 free at every step, is the game of the channel ladder (`channel_ladder`). The C program
`skeleton_ladder.c` runs it with column 1 limited to the skeleton language (mode 1), to the kit's `skel0001` (mode 2),
or not limited (mode 0, the limit sets of `channel_ladder`), keeping the greatest set of windows in which each has a
predecessor and a successor (closure 0) or every successor (closure 1), widened one cell at a time by the prefix lemma.

1. **The ladder** (`ladder`): the size of the set at each phase, a checksum of it, and its strongly connected
   components with a move inside, each with its cyclic period and the class test of `channel_ladder` (column 1 at the
   white phases 0, 1 and 2 a function of the level modulo the period), and whether all its windows are in the skeleton
   language.
2. **Sustained words** (`ladder` with `period`): a word w of p blocks is sustained at width W when a cycle of the set,
   read at phase 1, gives b = w repeated. Every primitive word of period at most `period` with no two 1s in a row,
   cyclically, and not all 0, is tested from width `test_from` on, until it stops being sustained; by the prefix lemma a
   word that is not sustained at W is not sustained at any wider width. With column 1 in the skeleton language and
   closure 0, a word is sustained exactly when its core (below) is not empty, and `ladder` with `period` ends by
   comparing the two (`death_mismatches`). The ladder lists words of period at most 30 itself.
3. **The core of a word** (`core`, `core_deaths`): the greatest set of windows, labeled by the time modulo 4p, on
   which column 1 reads the skeleton with b = w repeated and in which every window has a predecessor and a successor.
   It is empty exactly when w is not sustained, and it is far smaller than the ladder's set, so it reaches wider
   windows, up to 119 cells. A word has 1 to 60 letters.
4. **Periodic chains** (`chains`): in a play periodic in time with period P = 4p every column is a word of P cells, and
   columns 1 to 3 are fixed by b (`skeleton_columns` of SkeletonLock); each further column is one that keeps the rule
   at the column before it. The longest chain gives the widest window with a play of period P, and a cycle of chains
   would give a right half periodic in time at every column.

    python -m computations.skeleton_ladder ladder --widths 5-35 --period 12   # in the skeleton: 5 to 11 min, 2 GB
    python -m computations.skeleton_ladder ladder --mode 0 --widths 10-35     # no limit on column 1: 4 to 7 min, 2.4 GB
    python -m computations.skeleton_ladder closures --widths 5-30             # modes 1 and 2, closures 0 and 1: 1 min
    python -m computations.skeleton_ladder core --words 1000,1010000000,101000000000   # under 1 s
    python -m computations.skeleton_ladder cores --period 18                  # every word of period at most 18: 6 s
    python -m computations.skeleton_ladder cores --period 19 --skip 1010000000000000000   # 10 s
    python -m computations.skeleton_ladder core --words 1010000000000000000 --widths 5-82   # 2 to 4 min, 0.34 GB
    python -m computations.skeleton_ladder chains --words 01,001,0001,00001,00101   # 3 s

The first command ends by comparing, for each of the 78 words, the width at which the ladder stops sustaining it with
the width at which its core becomes empty. `cores --list` prints every word, not only those that last beyond 30 cells.
The times are on four cores shared with other jobs, and the longer ones vary with the load.
"""

from __future__ import annotations

import argparse
import subprocess
import sys

from dataclasses import dataclass, field
from functools import cache
from pathlib import Path

from tqdm.auto import tqdm


WHITE_READS = (0, 1, 2)  # the white phases of 0001, where the class test of channel_ladder reads column 1
MAX_LETTERS = 60  # the longest word the C program takes
MAX_PERIOD = 30  # the longest words it lists itself


@cache
def _binary() -> Path:
    """computations/skeleton_ladder.c, compiled once and kept for later processes (`c_programs.compiled`)."""
    from computations.c_programs import compiled
    return compiled("skeleton_ladder", ("-O2", "-w"))


def _records(arguments: list[str], first: int, last: int, progress: bool) -> list[list[str]]:
    """The output records of the C program, split into fields; its progress lines, one per width, drive a bar."""
    command = [str(_binary()), *arguments]
    proc = subprocess.Popen(command, stdout=subprocess.PIPE, text=True)
    assert proc.stdout is not None
    bar = tqdm(total=last - first + 1, desc=arguments[0], file=sys.stderr, disable=not progress, unit=" widths")
    found = []
    for line in proc.stdout:
        fields = line.split()
        if fields[0] == "P":
            bar.update(1)
        else:
            found.append(fields)
    bar.close()
    if proc.wait() != 0:
        raise subprocess.CalledProcessError(proc.returncode, command)
    return found


def _check_word(word: str) -> None:
    """A word of 1 to MAX_LETTERS letters 0 and 1, as the C program reads it."""
    if not 1 <= len(word) <= MAX_LETTERS or set(word) - {"0", "1"}:
        raise ValueError(f"a word of 1 to {MAX_LETTERS} letters 0 and 1 is needed, not {word!r}")


@dataclass(frozen=True)
class Component:
    """A strongly connected component with a move inside it."""

    size: int
    cycle: int  # the gcd of its cycle lengths
    passes: bool  # the class test: column 1 at the read phases is a function of the level modulo `cycle`
    terminal: bool  # no move leaves it
    skeleton: bool  # every window is in the skeleton language
    phase1: int  # its windows at phase 1
    black1: int  # those with b = 1


@dataclass
class Rung:
    """One width of the ladder."""

    width: int
    sizes: tuple[int, int, int, int]  # the windows kept at phases 0 .. 3
    checksum: int  # a sum of 64-bit hashes of the kept windows, to compare sets
    components: list[Component] = field(default_factory=list)  # largest first
    sustained: dict[str, tuple[int, int]] = field(default_factory=dict)  # word: (product nodes left, shortest cycle)
    dead: list[str] = field(default_factory=list)  # the words first not sustained at this width


def _component(fields: list[str]) -> Component:
    size, cycle, passes, terminal, skeleton, phase1, black1 = (int(x) for x in fields[2:9])
    return Component(size, cycle, bool(passes), bool(terminal), bool(skeleton), phase1, black1)


def ladder(mode: int, closure: int, first: int, last: int, reads: tuple[int, ...] = WHITE_READS, period: int = 0,
           words: list[str] | None = None, test_from: int = 0, progress: bool = False) -> list[Rung]:
    """The ladder from all windows of `first` cells to `last` cells. With `period` > 0 or `words`, the sustained words
    from width `test_from` on: every word of period at most `period`, or only `words` (a word gives the free bit of its
    first block first)."""
    if period > MAX_PERIOD:
        raise ValueError(f"a period of at most {MAX_PERIOD} is needed")
    for word in words or []:
        _check_word(word)
    mask = sum(1 << k for k in reads)
    listed = ",".join(words) if words else "-"
    rungs: dict[int, Rung] = {}
    for fields in _records(["ladder", str(mode), str(closure), str(first), str(last), str(mask),
                            str(period), str(test_from), listed], first, last, progress):
        width = int(fields[1])
        if fields[0] == "W":
            rungs[width] = Rung(width, tuple(int(x) for x in fields[2:6]), int(fields[6]))
        elif fields[0] == "C":
            rungs[width].components.append(_component(fields))
        elif fields[0] == "S":
            rungs[width].sustained[fields[2]] = (int(fields[3]), int(fields[4]))
        else:
            rungs[width].dead.append(fields[2])
    return [rungs[w] for w in sorted(rungs)]


def dump(mode: int, closure: int, width: int,
         reads: tuple[int, ...] = WHITE_READS) -> tuple[dict[tuple[int, int], int], list[Component]]:
    """The kept set at `width` from all windows: each (phase, window) with its component (an index into the list, -1
    for a window in no component with a move inside), and the components."""
    nodes: dict[tuple[int, int], int] = {}
    comps: list[Component] = []
    mask = sum(1 << k for k in reads)
    for fields in _records(["dump", str(mode), str(closure), str(width), str(mask)], width, width, False):
        if fields[0] == "N":
            nodes[int(fields[1]), int(fields[2])] = int(fields[3])
        else:
            comps.append(_component(fields))
    return nodes, comps


def core(word: str, first: int, last: int, progress: bool = False) -> list[tuple[int, int]]:
    """The size of the core of `word` at each width from `first` cells on, until it is empty or the width is `last`."""
    _check_word(word)
    assert 3 <= first <= last <= 119, "the program keeps windows of 3 to 119 cells"
    return [(int(f[1]), int(f[2])) for f in _records(["core", word, str(first), str(last)], first, last, progress)]


def core_deaths(period: int, first: int = 5, last: int = 119, skip: tuple[str, ...] = (),
                progress: bool = False) -> dict[str, tuple[int | None, int]]:
    """For every word of period at most `period` (`words_up_to`) but those in `skip`: the first width at which its
    core is empty, None if it is not empty at `last` cells, and the largest core on the way."""
    found = {}
    for word in tqdm([w for w in words_up_to(period) if w not in skip], desc="cores", file=sys.stderr,
                     disable=not progress):
        sizes = core(word, first, last)
        empty = [w for w, n in sizes if n == 0]
        found[word] = (empty[0] if empty else None, max(n for _, n in sizes))
    return found


def ladder_deaths(rungs: list[Rung]) -> dict[str, int | None]:
    """The width at which the ladder first does not sustain each word it tests, None for a word it still sustains at
    its last width."""
    found: dict[str, int | None] = {word: rung.width for rung in rungs for word in rung.dead}
    found.update({word: None for word in rungs[-1].sustained})
    return found


def death_mismatches(rungs: list[Rung], cores: dict[str, tuple[int | None, int]], test_from: int = 0) -> list[str]:
    """The words on which a ladder with column 1 in the skeleton language (mode 1, closure 0) and `core_deaths` over
    the same widths disagree. The ladder sustains a word at a width it tests exactly when the word's core is not empty
    there, so it should first fail at the width where the core becomes empty, or at the first width it tests if that
    is later, and still sustain the words whose cores are not empty at its last width."""
    tested = max(rungs[0].width, test_from)
    last = rungs[-1].width
    expected = {word: max(death, tested) if death is not None and death <= last else None
                for word, (death, _) in cores.items()}
    found = ladder_deaths(rungs)
    return sorted(set(found) ^ set(expected)) + sorted(w for w in set(found) & set(expected) if found[w] != expected[w])


def words_up_to(period: int) -> list[str]:
    """Every primitive cyclic word of period at most `period` with no two 1s in a row, cyclically, not all 0, in its
    least rotation as an integer with the first letter as bit 0, the order the C program tests them in."""
    found = []
    for length in range(1, period + 1):
        for bits in range(1, 1 << length):
            letters = [(bits >> i) & 1 for i in range(length)]
            if any(letters[i] and letters[(i + 1) % length] for i in range(length)):
                continue
            if any(length % q == 0 and letters == letters[:q] * (length // q) for q in range(1, length)):
                continue
            rotations = [letters[r:] + letters[:r] for r in range(length)]
            if min(sum(x << i for i, x in enumerate(rot)) for rot in rotations) != bits:
                continue
            found.append("".join(map(str, letters)))
    return found


# ---- periodic chains of columns ----

def skeleton_columns(word: str) -> tuple[int, int, int, int]:
    """Columns 0 to 3 of a play of period P = 4p in the skeleton with b = `word` repeated, as P-bit integers (bit t =
    time t): the drive, column 1 reading 0 b 1 1, and columns 2 and 3 as SkeletonLock's `skeleton_columns` fixes
    them."""
    b = [int(ch) for ch in word]
    p = len(b)

    def pack(cells: list[int]) -> int:
        return sum(cell << t for t, cell in enumerate(cells))

    drive = pack([1 if t % 4 == 3 else 0 for t in range(4 * p)])
    one = pack(sum(([0, b[k], 1, 1] for k in range(p)), []))
    two = pack(sum(([b[k], 1, 1 - b[k], 0] for k in range(p)), []))
    three = pack(sum(([1, 1, 0, 1 - b[(k + 1) % p]] if b[k] == 0 else [1, 0, 1, 1] for k in range(p)), []))
    return drive, one, two, three


def next_columns(left: int, here: int, period: int) -> list[int] | None:
    """The P-periodic columns that keep the rule at the column `here`, with `left` on its left, at every time: the
    rule fixes the column on the right where `here` is white and leaves it free where `here` is black. None when the
    rule fails at a black cell of `here`, whatever is on its right."""
    fixed, free = 0, []
    for t in range(period):
        now, then, beside = (here >> t) & 1, (here >> ((t + 1) % period)) & 1, (left >> t) & 1
        if now:
            if then != 1 - beside:
                return None
            free.append(t)
        elif then ^ beside:
            fixed |= 1 << t
    return [fixed | sum(((m >> i) & 1) << t for i, t in enumerate(free)) for m in range(1 << len(free))]


@dataclass(frozen=True)
class Chains:
    """The periodic chains of columns of one word."""

    word: str
    pairs: int  # the pairs of columns met
    width: int | None  # the widest window with a play of period 4p, None when a chain never ends


def chains(word: str, cap: int = 10**7) -> Chains:
    """The longest chain of P-periodic columns from columns 2 and 3 of the skeleton with b = `word` repeated, P = 4p,
    by a depth-first search over pairs of adjacent columns. The value of a pair (u, v) is -1 when no column right of v
    keeps the rule at v, and otherwise the largest 1 + value(v, x) over the columns x that keep it; the widest window
    with a play of period P has 3 + value(column 2, column 3) cells. A pair met again before its value is known closes
    a cycle, a chain that never ends."""
    period = 4 * len(word)
    drive, one, two, three = skeleton_columns(word)
    assert next_columns(drive, one, period) is not None and two in next_columns(drive, one, period)
    assert next_columns(one, two, period) is not None and three in next_columns(one, two, period)
    value: dict[tuple[int, int], int] = {}
    open_ = -2  # a pair whose value is being found
    stack: list[tuple[tuple[int, int], list[int], int]] = []  # (pair, its successors, the best value so far)

    def enter(pair: tuple[int, int]) -> None:
        after = next_columns(pair[0], pair[1], period)
        if after is None:
            value[pair] = -1
            return
        value[pair] = open_
        stack.append((pair, after, 0))

    enter((two, three))
    while stack:
        pair, after, best = stack[-1]
        if not after:
            stack.pop()
            value[pair] = best
            if stack:
                up, rest, up_best = stack[-1]
                stack[-1] = (up, rest, max(up_best, 1 + best))
            continue
        nxt = (pair[1], after.pop())
        known = value.get(nxt)
        if known == open_:
            return Chains(word, len(value), None)
        if known is None:
            if len(value) >= cap:
                raise RuntimeError(f"more than {cap} pairs of columns for {word}")
            enter(nxt)
            if value[nxt] == -1:
                stack[-1] = (pair, after, max(best, 0))
            continue
        stack[-1] = (pair, after, max(best, 1 + known))
    depth = value[two, three]
    assert depth >= 0, "the skeleton's column 4 keeps the rule at column 3"
    return Chains(word, len(value), 3 + depth)


# ---- commands ----

def parse_widths(text: str) -> tuple[int, int]:
    """'5-35' to (5, 35)."""
    lo, _, hi = text.partition("-")
    return int(lo), int(hi or lo)


def run_ladder(mode: int, closure: int, first: int, last: int, period: int, test_from: int) -> None:
    """Print each width: the sizes, the components that fail the class test or are terminal, and the words. With a
    period, in mode 1 and closure 0, also compare the widths at which the words stop being sustained with the widths
    at which their cores become empty."""
    rungs = ladder(mode, closure, first, last, period=period, test_from=test_from, progress=True)
    for rung in rungs:
        failing = [c for c in rung.components if not c.passes]
        print(f"W {rung.width}: {sum(rung.sizes):,} windows {list(rung.sizes)}, {len(rung.components)} components "
              f"with a move, {len(failing)} failing the class test")
        for c in rung.components:
            if not c.passes or c.terminal:
                print(f"  {c.size:,} windows, cyclic period {c.cycle}, class test "
                      f"{'passes' if c.passes else 'fails'}, {'terminal' if c.terminal else 'not terminal'}, "
                      f"{'in' if c.skeleton else 'not in'} the skeleton, b = 1 at {c.black1:,} of {c.phase1:,} "
                      f"phase-1 windows")
        for word in rung.dead:
            print(f"  {word} not sustained (last sustained at {rung.width - 1})")
        if rung.sustained:
            print("  sustained: " + ", ".join(f"{w} ({live} product nodes, shortest cycle {cyc} blocks)"
                                             for w, (live, cyc) in rung.sustained.items()))
    if period and mode == 1 and closure == 0:
        cores = core_deaths(period, first, last, progress=True)
        wrong = death_mismatches(rungs, cores, test_from)
        print(f"the {len(cores)} words of period at most {period}, widths {max(first, test_from)} to {last}: "
              + (f"the ladder and the cores disagree on {', '.join(wrong)}" if wrong else
                 "each stops being sustained exactly at the width where its core becomes empty, and the words "
                 "still sustained at the last width have a core there"))


def run_closures(first: int, last: int) -> None:
    """Modes 1 and 2 with closures 0 and 1, width by width: the same sets if the sizes and checksums agree."""
    runs = {(mode, closure): ladder(mode, closure, first, last) for mode in (1, 2) for closure in (0, 1)}
    for i, width in enumerate(range(first, last + 1)):
        seen = {(r[i].sizes, r[i].checksum) for r in runs.values()}
        print(f"W {width}: {sum(runs[1, 0][i].sizes):,} windows; the four sets "
              f"{'agree' if len(seen) == 1 else 'DIFFER'}")


def run_core(words: list[str], first: int, last: int) -> None:
    """The size of each word's core, width by width, and the first width with an empty core."""
    for word in words:
        sizes = core(word, first, last, progress=True)
        empty = [w for w, n in sizes if n == 0]
        print(f"{word}: core sizes {', '.join(f'{w}:{n}' for w, n in sizes)}; "
              + (f"empty at width {empty[0]}" if empty else f"not empty up to width {sizes[-1][0]}"))


def run_cores(period: int, skip: tuple[str, ...], every: bool) -> None:
    """The number of words of period at most `period` whose cores become empty at each width, the largest core of any
    word on the way, and each word that lasts beyond 30 cells (with `every`, each word) with its width and its largest
    core."""
    found = core_deaths(period, skip=skip, progress=True)
    widths: dict[int | None, int] = {}
    for death, _ in found.values():
        widths[death] = widths.get(death, 0) + 1
    print(f"{len(found)} words of period at most {period}" + (f" (all but {', '.join(skip)})" if skip else "")
          + "; their cores become empty at widths (width: words) "
          + ", ".join(f"{w}: {n}" for w, n in sorted(widths.items(), key=lambda kv: kv[0] or 10**9)))
    peaks = sorted(found.items(), key=lambda kv: -kv[1][1])
    print("the largest cores on the way: "
          + ", ".join(f"{word} ({peak:,} nodes, empty at width {death})" for word, (death, peak) in peaks[:3]))
    for word, (death, peak) in found.items():
        if every or death is None or death > 30:
            print(f"  {word}: empty at width {death}, at most {peak:,} nodes on the way")


def run_chains(words: list[str]) -> None:
    """The widest window with a play of period 4p for each word."""
    for word in tqdm(words, desc="words", file=sys.stderr):
        found = chains(word)
        print(f"{word}: {found.pairs:,} pairs of columns; " + (
            f"the widest window with a play of period {4 * len(word)} has {found.width} cells"
            if found.width is not None else "a chain never ends: a right half periodic in time exists"))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = parser.add_subparsers(dest="command", required=True)
    one = sub.add_parser("ladder")
    one.add_argument("--mode", type=int, default=1, help="0 no limit, 1 the skeleton language, 2 the kit's skel0001")
    one.add_argument("--closure", type=int, default=0)
    one.add_argument("--widths", default="5-35")
    one.add_argument("--period", type=int, default=0, help="test the words of period at most this")
    one.add_argument("--test-from", type=int, default=0)
    two = sub.add_parser("closures")
    two.add_argument("--widths", default="6-26")
    three = sub.add_parser("core")
    three.add_argument("--words", default="1000,1010000000,101000000000")
    three.add_argument("--widths", default="5-119")
    five = sub.add_parser("cores")
    five.add_argument("--period", type=int, default=18)
    five.add_argument("--skip", default="", help="words left out, separated by commas")
    five.add_argument("--list", action="store_true", help="print every word, not only those that last beyond 30 cells")
    four = sub.add_parser("chains")
    four.add_argument("--words", default="01,001,0001,00001,00101")
    args = parser.parse_args()
    if args.command == "ladder":
        run_ladder(args.mode, args.closure, *parse_widths(args.widths), args.period, args.test_from)
    elif args.command == "closures":
        run_closures(*parse_widths(args.widths))
    elif args.command == "core":
        run_core(args.words.split(","), *parse_widths(args.widths))
    elif args.command == "cores":
        run_cores(args.period, tuple(w for w in args.skip.split(",") if w), args.list)
    else:
        run_chains(args.words.split(","))


if __name__ == "__main__":
    main()
