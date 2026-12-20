# Glossary

The terms this repository uses without defining them each time, in alphabetical order. Each definition is taken from
the entry or Lean argument linked beside it, which states it in full. Where the repository uses two words for one
thing, the entry names the one to use and notes the other. Names in code font are Lean or Python identifiers, most of
them the kit's.

**Absorption.** The kit's Lean name for entry (`Rule30Ether.Absorption`, `WTrap.Absorption`). In prose, say
entry. See [MissedTraps](Rule30Open/Columns/MissedTraps.md).

**Apart.** Two traps of one block are apart when no state of the one, cut to the narrower width, is a state of the other
whose label reads the same phase. A right half that starts in the one never enters the other, so entry into either alone
is false ([ApartTraps](Rule30Open/Columns/ApartTraps.md)).

**Background.** A configuration of Rule 30 on the whole line in which every column repeats with a period dividing $P$.
Every background is also periodic in space ([space-time backgrounds](findings/columns/space-time-backgrounds.md)).

**Binomial transform.** For $f : \mathbb{N} \to \{0, 1\}$, $\zeta f(n) = \sum_{t \subseteq n} f(t) \bmod 2$, the sum
over the $t$ with $t \mathbin{\&} n = t$, whose binary 1s are all 1s of $n$ (`BinomialDuality.zeta`). It is an
involution, and $\gamma = \zeta c$ is the transform of the center column
([BinomialDuality](Rule30Open/Complexity/BinomialDuality.md)). Applied in time to every column it gives `gammaCol`
([GammaDomain](Rule30Open/Complexity/GammaDomain.md)).

**Black-phase check.** At a time $t$ at which column 0 is black, Rule 30 at column 0 gives $c(t + 1) = \lnot x_{-1}(t)$,
whatever lies right of the column. A column and the left half beside it pass the check at $t$ when this holds; a
driver is admissible exactly when it passes every check. The term is the kit main branch's (`Rule30BlackPhaseEscape`,
whose open `UBE` asks that every finite nonzero left start fail a check against every periodic word with a black
letter); [LeftLatch](Rule30Open/Columns/LeftLatch.md) calls it the check ([white-start
checks](findings/columns/white-start-checks.md)).

**Block.** A finite word that a column repeats forever from some time on, with its length as its period. A block is
excluded when no column of a row with a leftmost 1 repeats it from any time and in any rotation
([FiniteGame](Rule30Open/Columns/FiniteGame.md)).

**BWH.** One of the wedge hypotheses on the kit's main branch. It says that for $n \ge 7$ and $c \in \{2, 3\}$ no binary
word $e_0 \dots e_{2n+1}$ over the symbols 1 and 2 has wedge $W_n e(t) = c$ for all $t < n + 2$
([wedge forced runs](findings/period-two/wedge-forced-runs.md)). Here BWH alone implies the kit's `Q01`, and so
excludes an eventual period two ([WedgeLadderQ01](Rule30Open/PeriodTwo/WedgeLadderQ01.md)). See also RW.

**C3.** The kit's `Rule30PeriodFourSkeleton.C3 w`, one statement for each word $w$ of $0001$, $0011$ and $0111$. It says
that no finitely supported left half, run as Rule 30 left of the center with the center replaced by the effective
boundary $c'_w(t) = w(t) \land w(t + 1)$, keeps cell $-1$ equal to a pattern $P_w$ at three of the four phases for all
large times. The three statements together give least period four for the center column
([the kit's C3](findings/columns/left-half-c3.md)).

**Carried trap.** If column $m$ repeats a block and column $m + 1$ reads a trap's values at its white phases, each
column to the left is a function of the two to its right. Putting the $d$ columns between $m - d + 1$ and $m$ in front
of every state of the trap gives a trap $d$ cells wider for the block of column $m - d$, which is the trap carried $d$
columns ([FarWalls](Rule30Open/Columns/FarWalls.md), [lock chains](findings/columns/lock-chains.md)).

**Chain.** For a lock of a block $s$ in column $m$, the blocks that columns $m - 1$, $m - 2$, and so on then repeat,
each determined by the one to its right and the lock's values. The block at distance $d$ has a locked window $d$ cells
wider ([lock chains](findings/columns/lock-chains.md)).

**Chain of rare times.** For a column and a value $v$, times $x_0 < \dots < x_L$ at which it reads $v$, with the other
value strictly between consecutive ones and any two consecutive gaps together at least $M$ steps (`SparseGaps.Chain`).
It is not the chain of a lock ([SparseGaps](Rule30Open/Columns/SparseGaps.md)).

**Column map.** $F(u, v) = (w, u)$ on pairs of words of period $P$, with $w(t) = u(t + 1) \oplus (u(t) \lor v(t))$: by
left permutivity it carries a pair of adjacent columns $(j, j + 1)$ of an orbit to the pair $(j - 1, j)$. Its cycles
are the backgrounds of period $P$ ([space-time backgrounds](findings/columns/space-time-backgrounds.md),
[two-column white density](findings/foundations/two-column-white-density.md)).

**Core pair.** The columns $x = 011111111$ and $y = 110101010$ of period 9 (time 0 first, 1 black), 5 white cells in
18, that two adjacent columns $a, a + 1$ read along every cycle of mean $5/18$ per cell of the strip graph $G(2, 4)$.
The core is the critical graph of $G(2, 4)$ at that mean, with 12 core states and 15 core edges. The least white
density of two adjacent columns over all orbits is $5/18$ exactly when some orbit reads the core pair in two adjacent
columns at all times ([PairStability](Rule30Open/Foundations/PairStability.md),
[two-column white density](findings/foundations/two-column-white-density.md)).

**Critical graph.** For a strip graph and its least cycle mean of white cells: the union of the cycles of that mean,
found as the edges that are tight for a converged Bellman-Ford potential and lie inside a strongly connected part with
a cycle ([two-column white density](findings/foundations/two-column-white-density.md)).

**Driven half.** A right half run under Rule 30 with the center replaced by a given periodic word from a given phase,
the kit's `drv` ([absorption census](findings/columns/absorption-census.md)). The driven left half is the left half as
a function of column 0 alone, from a white start (the kit's `Rule30DrivenLeft`;
[driven left runs](findings/diagonals/driven-left-runs.md)).

**Driver.** A sequence $c(0) = 1, c(1), c(2), \ldots$ put in column 0 to drive the left half. A driver is admissible
when the driven left half allows it, that is when $c(t + 1)$ is the complement of cell $-1$ at time $t$ whenever
$c(t) = 1$. The single cell's center column is admissible ([driver density](findings/diagonals/driver-density.md)).

**Entry.** For a trap of a block, the statement that every finitely supported right half driven by the block, from any
phase, eventually has its first cells in a state of the trap. A trap reduces its block to entry, and the kit and Lean
call it absorption ([MissedTraps](Rule30Open/Columns/MissedTraps.md), [WordTraps](Rule30Open/Columns/WordTraps.md)).

**Ether.** The kit's ether, a Rule 30 orbit with spatial period 7 and temporal period 4 (`Rule30Ether.ether_rule`),
whose columns repeat $B_1 B_2 B_3 B_4 B_5\,c\,c$. It is the background that the kit's wall ends in
([EtherDomain](Rule30Open/Columns/EtherDomain.md), [absorption census](findings/columns/absorption-census.md)).

**Ether-and-wall family.** The set of states of a right half driven by $0001$, $0011$ or $0111$ that the driven rule
never leaves and on which masked Jen gives a contradiction. A half is in it (`InFamily`) when, for one of the kit's
alignments, columns 1 to $k$ are ether columns ending in a $B_3$ and columns $k + 1$ to $k + 13$ are a wall state at the
same phase. The kit's `Absorption` is entry into it, and `least_period_four_of_absorption` turns that into least period
four ([absorption census](findings/columns/absorption-census.md)). The repository also calls it the kit's family and
the ether family, and ether-and-wall family is the term to use.

**Finite game.** If a column repeats a block, the cells right of it are driven by a known periodic input and learn of
the cells far to the right only through one unknown cell per step. Treating that cell as an adversary gives a finite
game, and a certificate that every play makes the column on the left eventually periodic excludes the block by Jen's
theorem ([FiniteGame](Rule30Open/Columns/FiniteGame.md)).

**Gap class.** The columns $y$ (the column $-1$ of a zero-boundary left half) that from some double step $s_1$ on are
black at the even times and white at $2s_1 + 1$, and whose complement of the free bits follows the gap law of the kit's
main branch, `GapOK` (each black cell followed by the next 3 or 5 steps later). It is the class of the open `Q01Gap` of
the kit's main branch ([GapSlope](Rule30Open/PeriodTwo/GapSlope.md)).

**Gap trap.** Beside an alternating center, a closed set of windows of columns 1 to 16 on which the black cells of
column 1, at the white steps of the center, come 3 or 5 white steps apart. It is the setting of the kit's open
`Q01Gap` ([gate census](findings/period-two/gate-census.md)).

**Headline theorem.** A theorem that a Lean module's argument lists under `headline` in its front matter, whose
axioms `python scripts/catalog.py audit` checks ([CONTRIBUTING.md](CONTRIBUTING.md)).

**Held column, `held`.** `held` is Rule 30 on the cells left of a column held at 0
([KickedForm](Rule30Open/Columns/KickedForm.md)). Whatever a column reads, the cells left of it follow `held` except for
a flip of the cell next to it when the column reads 1 at two consecutive steps. On integers, with bit $j$ the cell
$j + 1$ places left of the column, `held` is the held map $H(U) = (U \gg 1) \oplus (U \lor (U \ll 1))$, and a center
column that ends in period two gives some $U > 0$ with $H^{2s+1}(U)$ odd for every $s \ge 0$
([HeldColumn](Rule30Open/PeriodTwo/HeldColumn.md)).

**Jen's theorem.** No two adjacent columns of a row with a leftmost 1 are both eventually periodic. Most exclusions in
this repository end by reducing to it ([AdjacentColumns](Rule30Open/Columns/AdjacentColumns.md)).

**K.** The set of 2-adic integers $U$ with $H^t(U)$ odd at every odd $t$, for the held map $H$. The period-two question
is whether $K$ contains a positive integer ([the shift model](findings/period-two/shift-model.md)).

**Kit.** The Rule 30 Prize kit, [Rule30PrizeKit](https://github.com/WolframInstitute/Rule30PrizeKit), which fixes the
prize's formal statements in Lean 4 and collects partial results. This repository depends on it at a pinned commit
([README.md](README.md), [lakefile.toml](lakefile.toml)).

**Left diagonal.** $D_j(t) = a_t(j - t)$, diagonal $j$ of the pattern counted from the left edge $D_0$, the kit's
`Rule30Diagonals.D` ([LeftMemory](Rule30Open/Diagonals/LeftMemory.md)).

**Lock, locked window.** Let column $k$ repeat a block. A window of the cells right of column $k$, at a phase of the
block, is locked when along every continuation, whatever the cell beyond the window does, column $k - 1$ reads one value
at each phase. Jen's theorem forbids a locked window in the true row, so a locked window is a trap
([window locks](negative-results/columns/window-locks.md), [lock chains](findings/columns/lock-chains.md)). The two
words mean the same thing.

**Natural trap.** A trap found where a sampled driven right half settles, as the closure of its window under both values
of the cell beyond ([natural traps](findings/columns/natural-traps.md)).

**Necklace.** A primitive block up to rotation ([western phase classes](findings/columns/western-phase-classes.md)).

**Onset.** The onset of a left diagonal is the least time from which it repeats ([seed-uniform
onsets](findings/diagonals/seed-uniform-onsets.md)). The onset of a property of column 1 of the driven halves at the
steps of some phases, such as the kit's skeleton beside a block of period three, is the least such step from which every
half in question has the property at every such step: for the kit's `skeleton_001` and every right half, step 24, 23 or
25 from the start phases 0, 1 and 2 ([PhaseZero001](Rule30Open/Columns/PhaseZero001.md)).

**OR-convolution.** $(F \circledast G)(n) = \sum_{u \vee v = n} F(u)\,G(v) \bmod 2$, the sum over the pairs whose
bitwise OR is $n$ (`GammaDomain.orConv`). The binomial transform turns it into the pointwise product
([GammaDomain](Rule30Open/Complexity/GammaDomain.md)).

**Periodic extension.** Of the core pair, of period $P$: a strip of columns of period $P$ whose first two read the core
pair, whose inner columns obey Rule 30 with their two neighbors, and whose last column has a right neighbor at every
time. The longest have 35, 39, 40, 87, 49, 88, 159, 119, 89, 79, 141, 137 and 87 columns for $P = 9$, 18, 27, ...,
117 ([two-column white density](findings/foundations/two-column-white-density.md)), and the core pair has none of
every period at once ([PairNoPeriodicExtension](Rule30Open/Foundations/PairNoPeriodicExtension.md)).

**Phase divisor.** For a primitive block of period $P$, a strip of $K$ cells right of the column and a depth $n$: the
gcd of $P$ and of $q - p$ over the pairs of phases $p < q$ that share a western word of $n$ cells under the kit's
western phase test. The test separates the phases of the block when the divisor exceeds 1, and then every lag between
equal western words after the onset of the block is a multiple of it ([western phase
classes](findings/columns/western-phase-classes.md)).

**Q01.** The pinned kit's `Rule30PeriodTwo.Q01`. It says that no start of the zero-driven left half (Rule 30 on the
columns left of 0, with column 0 held white) whose leftmost black cell is at $-m$, $m \ge 1$, keeps column $-1$ black at
every even step. It excludes an eventual period two (`not_eventually_period_two_of_Q01`;
[WedgeLadderQ01](Rule30Open/PeriodTwo/WedgeLadderQ01.md)).

**Q01Right(W).** The statement that no finitely supported left half absorbs a word of the exact right channel of $W$
columns beside an alternating center. For every $W \ge 1$ it excludes an eventual period two of the center column with
no hypothesis on where the right half goes, and the kit's `Q01` implies it
([ChannelLanguage](Rule30Open/PeriodTwo/ChannelLanguage.md)).

**(R).** Every rational 2-adic number in $K$ has an eventually periodic itinerary
([the shift model](findings/period-two/shift-model.md)).

**Return segment.** When the western word of $n$ cells left of a column $k$ is the same at times $t$ and $t + l$, a
return after $l$ steps, its segment is the $n + 2l$ cells $k - n - l, \ldots, k + l - 1$ at time $t$: the western word
with $l$ cells on each side. The segments of returns after one step are four, white or striped, and those of returns
after $l$ steps are exactly $4^l$, one for each choice of the $2l$ cells nearest the column
([WesternReturns](Rule30Open/Columns/WesternReturns.md)).

**Rung.** The first rung of Problem 3 at level $k$: some $m \ge 2^{k-1}$ has $c(m) \ne c(m + 2^k)$. Then the center
column is not $2^k$-periodic from $2^{k-1}$, and every one-tape machine that computes it takes more than $k$ steps on
some input of every window of $2^k$ inputs above $2^{k-1}$. The second rung: every such machine takes at least
$\lfloor \log_2 n \rfloor + 2$ steps on every $n \ge 1$, so it reads every digit of $n$ and one more cell ([restricted
models](negative-results/complexity/restricted-models.md)).

**RW.** The rotated form of BWH on the kit's main branch, with a hard-core guard (no 1 after a 1 from position
$n$), lengths $2n + r + 2$ for $r \le 2$, and two fixed symbols. `BWH` with `SmallRW` excludes an eventual period two,
and [WedgeSmall](Rule30Open/PeriodTwo/WedgeSmall.md) proves `SmallRW`
([wedge forced runs](findings/period-two/wedge-forced-runs.md)).

**Seed.** The word has three uses, each fixed by its context. The category [seeds](CATALOG.md#seeds) is about initial
rows that give exactly the center column of the single black cell ([categories.yaml](categories.yaml)), and the seed's
past is the rows that lead to the single cell ([the seed's past](findings/frames/seed-past.md)). Among the left
diagonals, a seed is a row white left of a black cell, with any cells right of it
([seed-uniform onsets](findings/diagonals/seed-uniform-onsets.md)). Among locks, a seed is a block with a bottom
component of its game in which column 1 is not a function of the phase, the start of a chain
([lock chains](findings/columns/lock-chains.md)).

**Skeleton.** Beside $0001$, column 1 reading $0\,b\,1\,1$ on every block of four steps, with one free bit $b$ per block
(column 1 at phase 1), and no two free bits 1 in a row: the column-1 part of the kit's `skel0001` together with its
`no11_0001` (`Rule30PeriodFourSkeleton`); `skel0001` also fixes cells of columns 2 and 3. Once column 1 shows a block
$0011$ it stays in the skeleton ([SkeletonLock](Rule30Open/Columns/SkeletonLock.md)). The window games of [the channel
ladder](negative-results/columns/channel-ladder.md), [periodic free bits](findings/columns/periodic-free-bits.md) and
[crossing the ether](negative-results/columns/ether-crossing.md) hold column 1 to the skeleton language, the column-1
part of `skel0001` alone: white at phase 0 and black at phases 2 and 3. Beside $001$ the kit's skeleton is column 1
white at the first white step of every period, from some time on (`Rule30EtherThreeSkeleton.skeleton_001`,
[PhaseZero001](Rule30Open/Columns/PhaseZero001.md)). The term is unrelated to the settled skeletons of rows white left
of a black cell ([SkeletonTree](Rule30Open/Diagonals/SkeletonTree.md),
[DrivenSkeleton](Rule30Open/Diagonals/DrivenSkeleton.md)).

**Slope hypothesis.** `GapSlope.FirstSlope GapOK`: for every $C$ there is a depth $k$ at which the sideways column $k$
of every column of the gap class has a black cell among the first $k - C$ times from each block start. It implies
`Q01Gap`, and with the gap law of the kit's main branch for the white right half `CQ01Empty`. It is open; for the class
with no law of the free bits it is false ([GapSlope](Rule30Open/PeriodTwo/GapSlope.md)).

**Strip graph.** $G(J, k)$, whose states are the cells $a, \dots, a + J + k - 1$ at one time, with an edge for each
value of the cells $a - 1$ and $a + J + k$ beside them, so that every orbit follows a path of it. The least mean of the
white cells of the columns $a, \dots, a + J - 1$ over its cycles is a lower bound on their lower white density in every
orbit ([PairWhiteDensity](Rule30Open/Foundations/PairWhiteDensity.md),
[two-column white density](findings/foundations/two-column-white-density.md)).

**Stripe.** The alternating background. With white and the kit's ether it is one of the three kinds of background
under whose edge the column was eventually periodic, among the rows white on the right with a period word of up to 9
cells and a prefix of up to 2 ([periodic backgrounds](findings/frames/periodic-backgrounds.md)).

**Stripe relation.** The kit's `StripeRelated x y B` between rows, from its `Rule30StripeMeeting`. Related rows have the
same center column (`stripe_related_same_trace`), and the relation is entered at time 0 or 1 if at all
([center classes](findings/frames/center-classes.md), [StripeClassCount](Rule30Open/Frames/StripeClassCount.md)).

**Test of reach.** Entry into a trap fails when some node of a finite game cannot reach the trap, since the nodes that
cannot reach it form a set that no move leaves. The test checks this in games of a given width
([MissedTraps](Rule30Open/Columns/MissedTraps.md)).

**Trap.** For a block, a set of states of the cells next to a column that repeats it, each a window with a time label
modulo a multiple of the period, that the rule never leaves whatever the cell beyond does, and on which the cell beside
the column is a function of the label at the white phases. A trap reduces its block to entry
([WordTraps](Rule30Open/Columns/WordTraps.md)).

**Wall.** In the kit, the strongly connected component with no move out of the greatest closed set of 13-cell strips
right of a $B_3$ column of the ether, the kit's `wallStates`. A wall state follows the ether in the ether-and-wall
family ([absorption census](findings/columns/absorption-census.md)). The trap modules also call a trap found at the edge
of a background a wall ([FarWalls](Rule30Open/Columns/FarWalls.md),
[space-time backgrounds](findings/columns/space-time-backgrounds.md)).

**Western word.** The $n$ cells $k - 1, \ldots, k - n$ left of a column $k$ at one time; for the kit's
`CoprimeReturns`, the 19 cells $-1, \ldots, -19$ of the single seed ([WesternReturns](Rule30Open/Columns/WesternReturns.md),
[western phase classes](findings/columns/western-phase-classes.md)).

**White phase, white step.** A white phase of a block $b$ is a phase $q$ with $b_q = 0$
([ReadingWords](Rule30Open/Columns/ReadingWords.md)). Beside an alternating center that is black at the even steps, the
white steps are the odd times ([ChannelLanguage](Rule30Open/PeriodTwo/ChannelLanguage.md)). The first and second white
steps of a period are the steps at the first and second white phases of the block; beside $001$ they are the steps of
phases 0 and 1 ([ThreeRuns](Rule30Open/Columns/ThreeRuns.md), [PhaseZero001](Rule30Open/Columns/PhaseZero001.md)).

**Window.** The $W$ cells right of a column that repeats a block, taken at a phase of the block
([window locks](negative-results/columns/window-locks.md)).
