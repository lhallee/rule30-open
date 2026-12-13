---
title: Two adjacent columns have white density 3/10 on an orbit of spatial period 15
category: foundations
problems: [2]
status: proved
lean: Rule30Open.Foundations.PairWhiteOrbit
headline: [PairWhiteOrbit.shift, PairWhiteOrbit.orbit, PairWhiteOrbit.period, PairWhiteOrbit.pair_count, PairWhiteOrbit.pair_periods, PairWhiteOrbit.pair_ceiling]
kit: new
kit_modules: [Rule30Jen]
---

# Two adjacent columns have white density 3/10 on an orbit of spatial period 15

Repeat the word `110100111100010` in both directions, with its first bit at position zero.
Of the first $2n$ cells in columns zero and one, exactly $\lfloor 3n/5 \rfloor$ are white.
The sharp lower white density for a pair of columns over all Rule 30 orbits therefore lies in
$[5/18, 3/10]$. The lower bound is [PairWhiteDensity](PairWhiteDensity.md). The gap remains open.

## Statement

Let $u$ be the repeating row and let $F(t,x)$ be its evolution. For every $t \ge 0$ and every integer $x$,
$F(t,x) = u(x+3t)$. In particular $F(t+5,x) = F(t,x)$. If $W(n)$ counts white cells at positions
zero and one at times $0 \le t < n$, then $W(5k) = 3k$ for every $k \ge 0$.

More generally, suppose natural numbers $p,q,C$ satisfy
$2pn \le qW(n) + C$ for every initial row, every adjacent pair and every $n$.
Then $10p \le 3q$. For $q > 0$ this bounds the proposed density $p/q$ even when
the count is allowed a fixed additive error.

## Argument

Applying Rule 30 once to the cyclic word gives `100111100010110`, the same word starting three
places later. Rule 30 commutes with translation because every cell uses the same rule on its
three-cell neighborhood. Repeating the update therefore moves the word three places
to the left each time. After five steps it has moved a full word.

The pair at positions zero and one reads $11,10,11,10,01$ in the five phases. The numbers
of white cells are $0,1,0,1,1$. These are exactly the successive differences of
$\lfloor 3t/5 \rfloor$ over one period. Both sequences of differences repeat every five steps.
Summing from zero gives $W(n) = \lfloor 3n/5 \rfloor$. Dividing by $2n$ for $n > 0$ and
taking the limit gives $3/10$.

For the uniform inequality, take $n = 5(C+1)$ on this orbit. It gives
$10p(C+1) \le 3q(C+1)+C$. If $10p$ exceeded $3q$, the left side would exceed
$3q(C+1)$ by at least $C+1$, which is impossible.

## In Lean

`shift` checks the local update on the fifteen residues and transfers it to every integer position.
`orbit` iterates this identity and `period` gives the five-step return. The lemma `increment` checks
the five phase counts. Induction gives `pair_count` for the existing `PairWhiteDensity.pairW`
on `evolve row`. The specialization `pair_periods` counts complete periods.
The theorem `pair_ceiling` uses those counts to bound every uniform estimate with fixed slack.

## Relation to the kit

The kit's `Rule30Jen` studies eventual periodicity for the single black cell.
Here the starting row is periodic in space. This gives an upper bound on what can hold
uniformly over all starting rows. It leaves the density of the single cell's center column open.

## Reproduce

    lake build Rule30Open.Foundations.PairWhiteOrbit
