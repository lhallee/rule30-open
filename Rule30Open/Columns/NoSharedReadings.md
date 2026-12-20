---
title: For the four blocks of period 11 to 16 whose phases no strip of up to 12 cells separates at depth 63, and three more of period 17 and 19, two Rule 30 histories whose centers repeat the block from different phases never agree on the strict west at every date
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.NoSharedReadings
headline: [NoSharedReadings.no_shared_west, NoSharedReadings.phases_congruent, NoSharedReadings.readings_of_west, NoSharedReadings.clocks_separated, NoSharedReadings.not_sep_kit]
kit: new
kit_modules: [Rule30Jen, Rule30FiniteClockCertificate]
evidence: [computations/western_phases.py]
---

# For the four blocks of period 11 to 16 whose phases no strip of up to 12 cells separates at depth 63, and three more of period 17 and 19, two Rule 30 histories whose centers repeat the block from different phases never agree on the strict west at every date

The kit's western phase test asks whether two phases of a block that the center repeats can sit beside one western
word ([western phase classes](../../findings/columns/western-phase-classes.md)). For five necklaces of period 9 to 16,
strips of up to 12 cells do not separate the phases at depth 63. For one of them, $001010101$, no strip and no depth
does: the kit's main branch (`Rule30WesternPhaseAmbiguity`) gives two histories whose centers repeat the block from
phases 0 and 4 and whose rows at date 0 agree left of column 0. Its construction makes the readings at site $-1$
coincide at every date, so the two histories agree left of column 0 at every date. This module shows that two such
histories do not exist for the other four, nor for three blocks of period 17 and 19 that a strip of 10 cells leaves
unseparated at depth 63.

## Statement

A history is an array $u_t(p)$, $t \ge 0$, $p \in \mathbb{Z}$, that obeys Rule 30 everywhere. A block $w$ of period
$P$ is read as $w(t \bmod P)$. For each of the blocks

$$10110100000,\ 1111010111100,\ 1101111011100100,\ 1100111110110100,\ 11001010101000000,\ 11010101101001000,\ 1011000111111100000$$

(letter 0 first): if two histories $x$ and $y$ have centers $x_t(0) = w(p + t)$ and $y_t(0) = w(q + t)$ for every
$t$, and agree on every cell $i < 0$ at every date, then $p \equiv q \pmod P$. The conclusion holds already when only
the readings at site $-1$ agree at every date: the cell at $-1$, and the OR of the cells at $-1$ and $0$.

## Argument

Equal readings at site $-1$ and Rule 30 at site 0, $c(t + 1) = x_t(-1) \oplus (c(t) \lor x_t(1))$, force three
conditions on the two centers $c$ and $c'$ at every date $t$:

- if $c(t) = 1$ and $c'(t) = 0$, the equal ORs give $x_t(-1) = y_t(-1) = 1$, so $c(t + 1) = 0$;
- symmetrically, if $c(t) = 0$ and $c'(t) = 1$, then $c'(t + 1) = 0$;
- if $c(t) = c'(t) = 1$, then $c(t + 1) = x_t(-1) \oplus 1 = y_t(-1) \oplus 1 = c'(t + 1)$.

For each of the seven blocks and every two distinct phases, some date of the period breaks one of them, which a
finite check over the $P^2$ pairs of phases and the $P$ dates decides. Two histories that agree on the strict west
have equal readings at site $-1$: the cells at $-1$ agree, and Rule 30 at site $-1$ gives
$x_{t+1}(-1) = x_t(-2) \oplus (x_t(-1) \lor x_t(0))$, whose left side and first term agree, so the ORs agree.

The check fails for $001010101$, as it must. The western phase test compares western words at date 0 only, and two
histories whose rows at date 0 agree left of column 0 can have different readings at site $-1$ later. So this module
does not decide whether some strip separates the phases of the four blocks of period 11 to 16: it excludes only the
kind of witness that the kit's main branch builds for $001010101$. For the three of period 17 and 19 the test at depth
63 gives $d = 1$ with strips of 6, 8 and 10 cells, and with 12 cells it gives $d = 17$ for $11010101101001000$ and
$d = 1$ for the other two.

## In Lean

- `no_violation`: equal readings at site $-1$ at date $t$ rule out the three violations at $t$.
- `phases_congruent`: if `separated P w` holds, two histories with centers `pat P w (p + t)` and `pat P w (q + t)` and
  equal readings at site $-1$ at every date have `p % P = q % P`.
- `readings_of_west`: agreement on the strict west at every date gives equal readings at site $-1$.
- `clocks_separated`: `separated` holds for the seven blocks, by `decide +kernel`; `not_sep_kit`: it fails for
  $001010101$.
- `no_shared_west`: the statement above, for each block of the list `clocks`.

`IsR30` is the body of `Rule30CoincidentForks.IsR30` on the kit's main branch, with the kit's `Rule30Jen.rule`, and a
block is read with the kit's `Rule30FiniteClockCertificate.pat`, `pat P a t = a.testBit (t % P)`, letter 0 in the low
bit.

## Relation to the kit

The pinned kit has no western phase test; it supplies the rule and the reading `pat` of a block. On the kit's main
branch, `Rule30WesternPhaseReturns` defines the test and `Rule30WesternPhaseAmbiguity` builds, for $001010101$, two
histories of the kind that this module excludes for the seven blocks listed.

## Reproduce

```bash
lake build Rule30Open.Columns.NoSharedReadings    # a few seconds
python -c "from computations.western_phases import phase_pairs, divisor
ws = '10110100000 1111010111100 1101111011100100 1100111110110100 11001010101000000 11010101101001000 1011000111111100000'.split()
for K in (6, 8, 10, 12): print(K, [divisor(len(w), q) for w, q in phase_pairs(K, 63, ws).items()])"   # d at depth 63, about a second
```
