---
title: Starts with 117 and 232 black cells keep depth 1 black at every even step below 1000 and 2000, so the horizon of FewBlack exceeds 1000 at 117 black cells and 2000 at 232
category: period-two
problems: [1]
status: proved
lean: Rule30Open.PeriodTwo.FewBlackLong
headline: [FewBlackLong.black_117_to_1000, FewBlackLong.black_232_to_2000, FewBlackLong.not_diesBefore_117_1000, FewBlackLong.not_diesBefore_232_2000]
kit: refines
kit_modules: [Rule30ZeroBoundary, Rule30ZeroBoundarySmall, Rule30ZeroBoundaryBarriers]
evidence: [computations/few_black_long.py, computations/few_black_long.c]
---

# Starts with 117 and 232 black cells keep depth 1 black at every even step below 1000 and 2000, so the horizon of FewBlack exceeds 1000 at 117 black cells and 2000 at 232

[FewBlack](FewBlack.md) proves the kit's `Q01` for every start of the zero-boundary left half with at most twelve black
cells through a horizon $H(M)$: every start with at most $M$ black cells has a white cell at depth 1 at some even step
below $H(M)$, and $H(12) = 83$. This module bounds the horizon from below at two larger numbers of black cells: a start
with 117 black cells keeps depth 1 black at every even step below 1000, and a start with 232 black cells at every even
step below 2000. So $H(117) > 1000$ and $H(232) > 2000$, 8.5 and 8.6 steps per black cell, where $H(12) = 83$ gives
6.9.

## Statement

The zero-boundary left half is the kit's `zrow L t k`: Rule 30 on the depths $k \ge 1$ with depth 0 held white, from
the start $L$. Write $z_t(k)$ for it. `DiesBefore M H` says that every start black only at depths in a list of at most
$M$ entries has $z_{2j}(1) = 0$ for some $j$ with $2j < H$, that is $H(M) \le H$; FewBlack's `q01_twelve_black` is
`DiesBefore 12 83` (`diesBefore_twelve`).

- `FewBlackLong.black_117_to_1000`: the start black exactly at the 117 depths of `depths1000`, the deepest of them 977,
  has $z_{2j}(1) = 1$ for every $2j < 1000$.
- `FewBlackLong.black_232_to_2000`: the start black exactly at the 232 depths of `depths2000`, the deepest of them
  1991, has $z_{2j}(1) = 1$ for every $2j < 2000$.
- `FewBlackLong.not_diesBefore_117_1000` and `FewBlackLong.not_diesBefore_232_2000`: `DiesBefore 117 1000` and
  `DiesBefore 232 2000` are false, that is $H(117) > 1000$ and $H(232) > 2000$.

## Argument

Pack a start into the integer $y$ whose bit $k - 1$ is depth $k$; one step is
$y \mapsto (y \gg 1) \oplus (y \lor (y \ll 1))$, the kit's `pstep`, and $z_t(1)$ is bit 0 of $y$ after $t$ steps (the
kit's `run_toFun`).

1. **A full run.** FewBlack's `firstEven n 0 y` is the first even step below $n$ at which bit 0 of the run of $y$ is
   0, or $n$ if there is none. If it equals $n$, bit 0 is 1 at every even step below $n$, by induction along the run,
   so depth 1 of the start is black at every even step below $n$.
2. **The two runs.** For the two starts, `firstEven 1000 0 y` is 1000 and `firstEven 2000 0 y` is 2000.
3. **The depths.** Each start is black exactly at its listed depths up to its deepest one, and white beyond it.
4. **The refutation.** A start black only at the depths of a list $l$ that keeps depth 1 black at every even step
   below $H$ contradicts `DiesBefore` $|l|$ $H$; the lists have 117 and 232 entries.

The starts come from a beam search. Depth 1 at step $t$ reads only the bits $0, \dots, t$ of $y$ (the kit's
`zrow_light_cone`), so a seed prefix $y_0 \dots y_{n-1}$ fixes depth 1 at the steps below $n$. Call it a K-prefix when
depth 1 is black at every even step below $n$; taken as a start, with every deeper cell white, a K-prefix of length $n$
keeps depth 1 black at every even step below $n$. At each length the search keeps at most 100,000 K-prefixes, those
with the fewest black cells among the one-bit extensions of the K-prefixes kept at the previous length, with ties
broken in a fixed pseudorandom order. The two starts are K-prefixes with the fewest black cells it keeps at lengths
1000 and 2000. There are $2^{\lfloor n/2 \rfloor}$ K-prefixes of length $n$, so from length 34 on the search drops
some, and a start with fewer black cells may keep depth 1 black as long.

## In Lean

- `DiesBefore` and `diesBefore_twelve` state the horizon bound in FewBlack's form.
- `black_of_firstEven` is step 1, by induction on the length of the run, and `zrow_black_of_firstEven` carries it to
  `zrow` through the kit's `run_toFun`.
- `survives1000` and `survives2000` are step 2, evaluations of `firstEven` by `decide +kernel`.
- `depths1000_low`, `depths1000_le` and `start1000_lt` (and their counterparts for 2000) are step 3, kernel checks of
  the depths up to the deepest one, joined by `black_iff_of_le` with FewBlack's `toFun_high`.
- `not_diesBefore` is step 4. The module takes about a minute to check.

## Relation to the kit

The kit's `Rule30ZeroBoundaryBarriers.trunc_survives` shows that the stripe cut at an odd depth $n$, black at the
depths $1, 3, \dots, n$, keeps depth 1 black through step $n$ and turns it white at step $n + 1$. With $n = 2M - 1$
this is a start with $M$ black cells whose first white even step is $2M$, so $H(M) \ge 2M + 1$. The two starts here
keep depth 1 black about four times as long per black cell. This module uses the kit's `zrow`, `toFun`, `pstep`,
`prun` and `run_toFun`, and FewBlack's `firstEven`, `toFun_high` and `q01_twelve_black`.

## What it means

A proof of `Q01` that bounds $H(M)$ has to allow horizons of at least 8.5 steps per black cell at these counts, where
the kit's truncated stripes need only two. FewBlack's tree grows about 2.4-fold per black cell, so enumerating it does
not reach these counts; [the negative result on the increments of the
horizon](../../negative-results/period-two/horizon-steps.md) computes $H(M)$ exactly to $M = 20$ ($H(20) = 149$). If
every seed bit of a K-prefix were black with probability one half, independently (a heuristic), the least number of
black cells of a K-prefix of length $n$ would be about $0.110\,n$, and $H(M)$ would grow near $9.09\,M$; the two starts
give 8.5 and 8.6.

## Reproduce

```bash
python -m computations.few_black_long --lean > Rule30Open/PeriodTwo/FewBlackLong.lean
python -m computations.few_black_long --table
```

Each runs the beam search to length 2000 on one core in two to three minutes. The first prints the module; the second
prints the fewest black cells kept at every hundredth length, with the first white even step of the printed prefix
taken as a start.
