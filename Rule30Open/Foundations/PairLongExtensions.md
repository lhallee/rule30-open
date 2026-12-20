---
title: Time-periodic strips of 88 to 160 columns, of periods 36, 54, 63 and 72, start with the core pair x = 011111111, y = 110101010 and obey Rule 30 in all their inner columns, so the strip graphs of two columns keep a cycle of white mean 5/18 up to 159 cells
category: foundations
problems: [2]
status: proved
lean: Rule30Open.Foundations.PairLongExtensions
headline: [PairLongExtensions.ext63_rule, PairLongExtensions.ext63_left, PairLongExtensions.ext72_rule, PairLongExtensions.ext72_left, PairLongExtensions.ext54_rule, PairLongExtensions.ext54_left, PairLongExtensions.ext36_rule, PairLongExtensions.ext36_left]
kit: new
kit_modules: [Rule30Jen]
evidence: [computations/pair_extensions.py, tests/test_pair_extensions.py]
---

# Time-periodic strips of 88 to 160 columns, of periods 36, 54, 63 and 72, start with the core pair x = 011111111, y = 110101010 and obey Rule 30 in all their inner columns, so the strip graphs of two columns keep a cycle of white mean 5/18 up to 159 cells

Two adjacent columns of every orbit are at least $5/18$ white ([PairWhiteDensity](PairWhiteDensity.md)), and only the
core pair
$$x = 011111111, \qquad y = 110101010$$
(time 0 first, 1 black, indices modulo 9) can approach that density ([PairStability](PairStability.md)). A *periodic
extension* of period $P$ of the core pair is a strip of columns of period $P$ whose first two read $x, y$, whose inner
columns obey Rule 30 with their two neighbors and whose last column has a right neighbor at every time. Its first two
columns read 5 white cells in 18, so each one is a cycle of white mean $5/18$ per cell of the strip graphs of two
columns ([two-column white density](../../findings/foundations/two-column-white-density.md)), and the longer the
extension, the more cells a potential must see to prove more than $5/18$. This module checks four long ones in Lean.

## Statement

For each period $P = 36, 54, 63, 72$ there are columns $c_0, c_1, \dots, c_K$ of period $P$, with $K + 1 = 88$, 89, 160
and 120, such that $c_0(t) = x(t)$, $c_1(t) = y(t)$ and
$$c_j(t + 1) = c_{j - 1}(t) \oplus (c_j(t) \lor c_{j + 1}(t)) \qquad (1 \le j \le K - 1)$$
at every time $t \ge 0$. The columns $c_0, \dots, c_{K-1}$ are a periodic extension of period $P$ of $K = 87$, 88, 159
and 119 columns, whose last column has the right neighbor $c_K$.

## Argument

`computations/pair_extensions.py` finds a longest periodic extension of each period and appends a column to its right
whose cells are white wherever the extension leaves them free. Each strip is checked at the times $0, \dots, P - 1$:
its columns 0 and 1 read $x$ and $y$, and Rule 30 holds at the columns 1 to $K - 1$. Since the strip has period $P$,
a multiple of 9, the checks at these times give every time.

An extension of $K$ columns with $P$ times is a cycle of length $P$ of the strip graph $G(2, K - 2)$, whose states are
the cells of $K$ adjacent columns at one time, and its first $k + 2$ columns are one of $G(2, k)$ for every
$k \le K - 2$. With the extension of 159 columns of period 63, the least white mean over the cycles of $G(2, k)$ is at
most $5/18$ for every $k \le 157$; PairWhiteDensity shows that it is at least $5/18$ from $k = 4$ on, and it never
decreases with $k$. So it is exactly $5/18$ for $4 \le k \le 157$, and no potential of the kind in PairWhiteDensity on
at most 159 adjacent cells proves more than $5/18$.

That these extensions are the longest of their periods is a computation of `pair_extensions.py`, not part of the
module.

## In Lean

- `check P n ms`: at the times $0, \dots, P - 1$ the columns 0 and 1 of the strip with column masks `ms` read $x, y$
  and the columns $1, \dots, n$ obey Rule 30.
- `strip_left`, `strip_rule`: a checked strip whose period is a multiple of 9 reads $x, y$ and obeys Rule 30 in its
  columns $1, \dots, n$ at every time.
- `ext36_masks`, `ext54_masks`, `ext63_masks`, `ext72_masks`: the strips, one $P$-bit mask per column.
- `ext36_check` to `ext72_check`: the checks, by `decide +kernel`.
- `ext36_left` to `ext72_left` and `ext36_rule` to `ext72_rule`: the statement for each strip.

The module is printed by `python -m computations.pair_extensions --lean`, and `tests/test_pair_extensions.py` checks
that the file is the text printed from its own masks.

## Relation to the kit

The kit has no strip graphs or periodic extensions; it supplies Rule 30 (`Rule30Jen.rule`).

## Reproduce

```bash
lake build Rule30Open.Foundations.PairLongExtensions                                   # about 10 s
python -m computations.pair_extensions --lean > Rule30Open/Foundations/PairLongExtensions.lean   # about 15 s
```
