# Roadmap

Where each route toward the three problems stands, which routes look promising, and what to do next.
[CATALOG.md](CATALOG.md) lists every result by category; this page groups them by route. A status says what is
known: **closed** (a negative result records where the route stops and why), **open** (partial results and no known
obstruction), **lead** (open, with a concrete next step). The order of the leads, and every sentence marked
*assessment*, is a judgment rather than a result.

The kit's own status table, in its
[lean/README.md](https://github.com/WolframInstitute/Rule30PrizeKit/blob/932cf8dde039b89b1dcbe9636867bb1b2057fef0/lean/README.md#status-by-period),
summarizes the formal frontier of Problem 1, and agents add to the kit every day
([the literature](literature/rule-30.md#work-on-the-prize-problems-since-2019)). This repository is pinned at the
kit's commit 932cf8d; the kit's main branch has since gained 52 modules (27060a7, November 1), which exclude 133 blocks of
period at most 21 that this repository's Lean already excludes and no block that it does not; its new period-two theorems
each take an open hypothesis (mortality, an orbit separator, RW, or BWH with SmallRW; here BWH alone implies `Q01`)
([kit pull requests](literature/kit-pull-requests.md)). On November 14, 2026 the repository is still pinned at
932cf8d; the pin moves to a newer kit commit only after the build, the audit and the tests pass against it (item 4 of
[next steps](#next-steps)).

[GLOSSARY.md](GLOSSARY.md) defines the terms this page uses without explanation, such as trap, lock, wall, the ether,
`Q01` and BWH.

## Problems, categories and open work

Each prize problem is listed with the categories of [CATALOG.md](CATALOG.md) most of whose entries name it in their
front matter, on November 14, 2026; Seeds and Foundations serve all three. The open work is split between the
[open work](CATALOG.md#open-work) of the catalog, which lists the conjectures and the findings that want a Lean proof
from their front matter, and the numbered items of [next steps](#next-steps) below.

| Problem | Categories | Strongest results | Open work |
|---|---|---|---|
| 1: is the center column eventually periodic? | [Columns](CATALOG.md#columns), [Period two](CATALOG.md#period-two), [Frames and the seed's past](CATALOG.md#frames-and-the-seeds-past), [Sibling rules](CATALOG.md#sibling-rules), [Dynamics of the two halves](CATALOG.md#dynamics-of-the-two-halves), [Hidden structure](CATALOG.md#hidden-structure), [Seeds](CATALOG.md#seeds), [Foundations](CATALOG.md#foundations) | No two adjacent columns are eventually periodic and no column is eventually constant ([AdjacentColumns](Rule30Open/Columns/AdjacentColumns.md)); the finite game excludes 1,400 blocks of period at most 21, all in Lean ([period 21](findings/columns/game-blocks-21.md)); BWH alone implies the kit's `Q01` ([WedgeLadderQ01](Rule30Open/PeriodTwo/WedgeLadderQ01.md)), and `Q01Right(W)` excludes period two with no entry hypothesis ([ChannelLanguage](Rule30Open/PeriodTwo/ChannelLanguage.md)) | [Next steps](#next-steps) items 1 (period four), 2 (block exclusions), 3 (findings that want Lean), 5 (reading constraints and period two) and 6; the catalog's [open work](CATALOG.md#open-work) entries marked problem 1 |
| 2: does each color occur with density 1/2? | [Diagonals](CATALOG.md#diagonals), [Random rows](CATALOG.md#random-rows), [Statistics](CATALOG.md#statistics), [Seeds](CATALOG.md#seeds), [Foundations](CATALOG.md#foundations) | Runs of the center column are at most linear in their start time (the kit); an onset edge that gains 2/3 per step would give black runs of slope 3/13 ([OnsetEdge](Rule30Open/Diagonals/OnsetEdge.md)); invariant measures are exact for random rows only ([the route](#problem-2-does-each-color-occur-with-density-12)) | [Next steps](#next-steps) item 5 (Problem 2); the catalog's [open work](CATALOG.md#open-work) entries marked problem 2 |
| 3: does computing cell $n$ take effort of order $n$? | [Complexity](CATALOG.md#complexity), [Learned models](CATALOG.md#learned-models), [Hidden structure](CATALOG.md#hidden-structure), [Seeds](CATALOG.md#seeds), [Foundations](CATALOG.md#foundations) | A one-tape machine computes $c(n)$ within $6(n + 1)^2$ steps ([QuadraticTime](Rule30Open/Complexity/QuadraticTime.md)); space $O(\sqrt{n \log n})$ suffices ([space thresholds](findings/complexity/space-thresholds.md)); left-cut bounds for every $t$ ([LateSeedCut](Rule30Open/Complexity/LateSeedCut.md)); a lower bound amounts to an exponential lower bound for one explicit function ([the barrier](negative-results/complexity/problem-three-barrier.md)) | [Next steps](#next-steps) item 5 (Problem 3) and the independent checks of item 6; the catalog's [open work](CATALOG.md#open-work) entries marked problem 3 |

## At a glance

| Problem | Route | Status | Where it stands |
|---|---|---|---|
| 1 | Rigidity from the left edge | closed on its own | no two adjacent columns are eventually periodic; Rules 90, 150 and 210 share every fact it uses, and under 90 and 150 the eventually periodic columns of a finite row are exactly its mirror axes (Lean) |
| 1 | Excluding eventual periods block by block | open | the finite game at up to 14 cells excludes 1,400 blocks of period at most 21, all in Lean, and at 15 or 16 cells more, among them $1\,0^8\,1\,0^{10}$ and $1\,0^4\,1\,0^{15}$, which are in Lean; it reaches no block of period 2, 3, 5, 6, 7 or 9 |
| 1 | Single blocks through traps | open | 16 of the 56 blocks of period 9, 23 of the 99 of period 10, 53 of the 186 of period 11, 96 of the 335 of period 12, 176 of the 630 of period 13, 334 of the 1,161 of period 14 and 612 of the 2,182 of period 15 come down to entry into some trap of the block, with a trap that every window of 20 cells can reach, in Lean, from walls at the edges of backgrounds periodic in time and space, all of which are known to period 14 and six of period 15, from the closed sets that driven right halves settle into, every block of periods 10 to 14 that a sampled half settles into a trap for (at 13 and 14 with windows of 16 cells), and from every locked window of 16 cells at periods 10 to 15, carried by its chain; for one block each of period 10, 11 and 12 every right half white past its first eight cells, to a bound of 1,610 to 3,058, enters, in Lean, and for two blocks of period 9 every right half white on its first $10^5$ cells or so enters from most phases; one block each of period 5 and 7 has a trap that passes the tests but that small halves almost never enter, and the four traps of the one block of period 6, which share their first 22 cells, fail the test in the game of 22 cells, and none of its windows of up to 22 cells is locked; entry into 360 other traps alone, most of them carried along a background's columns, is false, 184 of them in Lean, among them 48 natural traps that pass the test of reach but that a wider trap of their block is apart from, and the only trap of period 5, and 90 blocks need entry into one of several traps |
| 1 | Least period four through the right half's lock | lead | every right half of up to 20 cells enters the kit's family by computation, up to 14 cells in Lean; open for the rest |
| 1 | Least period four through the left half | open | no left half of up to 80 cells meets the kit's `C3`; depth 88 in Lean, and at most 16 black cells at any depths in Lean |
| 1 | Every period through the left half | open | one statement per block (`LeftLatch`); no left half of up to 37 to 100 cells meets it at the lock-free periods, nor one with at most 16 black cells at any depths (6 in Lean); beside a white left half every word of primitive length up to 26 with a black letter fails a black-phase check within 63 steps of its first black letter (computed) |
| 1 | Every period through western returns | open | under the kit's open `CoprimeReturns` its argument would exclude 8,440 of the 8,798 primitive necklaces of period 2 to 16 (computed), and, under the same hypothesis for 63-cell western words, all but five with a strip of 10 or 12 cells at depth 63, one of which, 101010100, the kit's ambiguity theorem implies no strip separates; white or striped western segments at arbitrarily late times would give the hypothesis (Lean); on the first $2^{22}$ times every cutoff up to 4,060,841 has witnesses for every modulus from 2 to 16, at widths 19, 24 and 32 |
| 1 | Period two through the held column | open, hard | a map with the shape of a Collatz problem; every integer below $2^{63}$ fails; the condition is a full 2-shift (Lean), whose rational points are preperiodic when the tail is a stripe (the kit) and in every case tried; on the ether no window at the top of a defect bounds it, with or without the condition (Lean, in part); every right half of up to 20 cells enters the kit's gap trap, where the kit's open `Q01Gap` decides it, or the kit's ether family or a new lock of period seven, which exclude it outright (the lock in Lean); BWH alone implies the kit's `Q01`, and one left-only statement `Q01Right(W)` excludes period two with no entry hypothesis (Lean); the map's iterates are 2-adic similarities on residue classes but affine on none, so the affine tools of the 3x+1 problem do not apply (Lean, with the 2-adic step on paper); a slope bound on the white runs of the gap class, open and false without a law of the free bits, implies `Q01Gap`, and with the gap law of the kit's main branch `CQ01Empty` (Lean) |
| 1 | Least period three | open | $001$ through entry into one of four traps, into one of the four with `trap001b` replaced by `n111`, a trap of 111 cells that holds it, or into some trap, each implying the next, since entry into the kit's alone, false already at a right half of 25 cells, or into one of any three of either list, is false (Lean), $011$ through the left half |
| 1 | 2-adic frames and exact reformulations | closed as tried | every form stops at a statement about the chaotic region |
| 1 | Equal center columns and the left edge | open | the kit's open `EdgeObservable` (finite rows with equal center columns have equal left edges) gives Problem 1; the kit's stripe relation at time 0 or 1 has exactly $2^{A+B} + 3 \cdot 2^{A-1}$ classes on the box $[-A, B]$ and never mixes left parts, so a box has at most that many center columns (Lean); on every box of up to 21 cells it has exactly that many (computed), and that count on every box $[-A, A]$ would give Problem 1 |
| 1 | Random rows and probabilistic arguments | closed | true for almost every row, silent on the single cell |
| 1 | Counterexamples | no signal for the problem | no small row has a periodic column; no right half found escapes the period-four lock; but 360 trap reductions here had false hypotheses, a closed set of windows apart from each trap, from the finite game, from where sampled halves settle or from another trap of the block, and so does the kit's own reduction of $001$ to its trap `t001` |
| 2 | Invariant measures and random rows | closed | exact for random rows only |
| 2 | Conservation laws | closed | none over four steps |
| 2 | Bounds on runs | open | runs at most linear in their start time; slope 3/13 for black runs if the onset edge gains 2/3 per step (Lean) |
| 2 | Density in rows and strips | proved in Lean for white cells | white density at least 2/5 in the single cell's triangle and in every strip of at least five columns (sharp in Lean, [StripWhiteSharp](Rule30Open/Foundations/StripWhiteSharp.md)), 1/3 for three adjacent columns (sharp), 5/18 for two and 11/28 for four (the sharp constants for two and four columns open, in $[5/18, 3/10]$ and $[11/28, 2/5]$, every end in Lean), $(2J - 2)/5$ of the first $J$ right diagonals over a period; nothing for the center column alone or for black cells |
| 2 | Statistics | no signal | the column passes every test tried |
| 3 | An upper bound | proved in Lean | a one-tape machine of the kit's model computes $c(n)$ in $2n^2 + 2n \log_2 n + O(n)$ steps, so Problem 3 is the question whether the exponent 2 can fall to 1 |
| 3 | A lower bound | closed with present methods | it amounts to an exponential lower bound for one explicit function |
| 3 | A space lower bound | open, as hard | space $O(\sqrt{n \log n})$ suffices; needing more than order $\sqrt{n}$ would give the kit's Problem 3 |
| 3 | A shortcut | no signal | automata, recurrences and learned predictors find none |
| 3 | Restricted models | open | no automaton below 131,070 states on the range searched; in models fed an arbitrary row, linear bounds that separate Rule 30 from the linear rules (Lean); not 2-automatic in two indices if the right-edge cycles grow superlinearly (Lean); a row white right of a black cell that returns at the speed of light after $L$ steps, 256 not dividing $L$, is a rain row (Lean) |

## Problem 1: is the center column eventually periodic?

- **Rigidity from the left edge.** *Closed as a route on its own; every other route ends with it.* Two adjacent
  columns are never both eventually periodic, and no column is eventually constant
  ([AdjacentColumns](Rule30Open/Columns/AdjacentColumns.md)). More generally, an eventually periodic column and any
  sequence that, with the cells between, closes the strip to its right are never both eventually periodic: the center
  column and column 1 xor column 2, or the parity of columns 1 to $k$ for any $k$, in Lean
  ([ClosingObservable](Rule30Open/Columns/ClosingObservable.md)). The kit proves that Rules 90, 150 and 210 share every
  fact this argument uses and have eventually constant center columns, so it cannot imply Problem 1 alone. For Rules 90
  and 150 the cause is exactly the seed's symmetry: a column of a finite row is eventually periodic if and only if the
  row is mirror-symmetric about it, so from the single cell the center is the only eventually periodic column of Rules
  90, 150 and 210, in Lean ([SymmetricAxes](Rule30Open/Analogs/SymmetricAxes.md)). The proof runs on linearity and on
  two steps being one step on each sublattice, neither of which Rule 30 has. For every linear rule over a finite field a
  column is eventually periodic exactly when a sum over the small roots of its column curve is fixed by the curve's
  Galois group: at radius 1 that is a twisted mirror symmetry of the row, and the four radius-2 rules over GF(2) with both outer coefficients 1 and $a \ne c$, with group $S_4$, have no
  eventually periodic column but the all-white ones; Rule 30's center has no known algebraic curve (it has one exactly
  when it is 2-automatic, which is open), only the Duhamel series, so the argument stops there ([column curves](findings/analogs/column-curves.md)). A
  proof through the center cannot treat the
  two halves as black boxes either: either half can be replaced by a causal adversary that makes the center eventually
  periodic, the single cell's own left half admits the white tail $1, 1, 0, 0, \dots$, and beyond period one the route
  returns to the open left-half checks and right-half channel statements
  ([compositional halves](negative-results/dynamics/compositional-halves.md)).
- **Excluding eventual periods block by block.** *Open.* Each block needs its own certificate outside a few families,
  and the share of blocks covered falls with the period. [The coverage](findings/columns/coverage.md) counts, period by
  period up to 15, the blocks excluded, reduced to entry into a trap that passes the two tests entry needs, reduced by
  steering, or not reached: at periods 5 to 7 one block each is reached, and from period 9 about a quarter to three
  tenths have traps that pass.
  - *Excluded.* Finite games at up to 14 cells, strip certificates and padding families exclude 197 of the 8,800 blocks
    of period at most 16, all 136 beyond the kit in Lean ([game blocks](findings/columns/game-blocks.md),
    [BitGame](Rule30Open/Columns/BitGame.md)), 261 of the 22,242 of period 17 and 18, 508 of the 79,971 of period 19 and
    20 and 434 of the 99,858 of period 21, all in Lean, those that need 13 or 14 cells one phase at a time ([periods 17
    and 18](findings/columns/game-blocks-18.md), [periods 19 and 20](findings/columns/game-blocks-20.md), [period
    21](findings/columns/game-blocks-21.md), [BitPhases](Rule30Open/Columns/BitPhases.md)); the game with cyclic
    classes at 16 cells excludes $000000001011$, of period 12, in Lean through a certificate of local checks that
    holds for any block ([class game](findings/columns/class-game.md), [ClassGame](Rule30Open/Columns/ClassGame.md)), and ten blocks of
    period 13 to 16, eight of period 17 and fifteen of period 18 (at 16 cells) that nothing else excludes (for periods 17 and 18 the counts include the blocks that the plain game also closes), all in Lean, the ten largest certificates of period 18 each checked over two or three modules
    ([ClassBlocks18Split](Rule30Open/Columns/ClassBlocks18Split.md), [class
    blocks](findings/columns/class-blocks.md), [ClassBlocks](Rule30Open/Columns/ClassBlocks.md) and the modules it
    links); the plain game at 15 and 16 cells closes three more blocks of periods 14 to 16, in Lean
    ([GameBlocksWide](Rule30Open/Columns/GameBlocksWide.md)), and $1\,0^8\,1\,0^{10}$ of period 20 and
    $1\,0^4\,1\,0^{15}$ of period 21 at 16 cells and $1\,0^8\,1\,0^{15}$ of period 25 at 15, in Lean one phase at
    a time with the images of one block ([BitBlocksLocal](Rule30Open/Columns/BitBlocksLocal.md),
    [LocalPhases](Rule30Open/Columns/LocalPhases.md)); the kit excludes every
    $1\,0^q$ with $q \ge 9$ and every block followed by exponentially many white cells, and its mode certificates
    cannot reach $q = 8$ at strip widths up to 24, since there cell 1 takes both colors at seven white phases
    ([white end eight](negative-results/columns/white-end-eight.md)). After nine 1s, following the
    cells beside the column extends the kit's long black runs to every period whose runs of nine or more 1s are
    separated by segments that the possible windows of three cells follow: exactly the 77 blocks with nine 1s in a row
    of period at most 16 that the game excludes, 616 blocks up to period 22, and families such as $1^a 0^b 1 0$, $1^a 0
    1 1 0^c$ and $1^a 0^{2k+3} 1 0 0$ for every $a \ge 9$ ([WallSegments](Rule30Open/Columns/WallSegments.md),
    [WallSets](Rule30Open/Columns/WallSets.md)). A run of $r \ge 9$ 1s rules out every tail of at most $4 \lfloor r/9
    \rfloor$ steps, and nine 1s and then $b$ 0s every tail of at most $4 \lfloor (b - 1)/9 \rfloor + 2$ steps
    ([WideWall](Rule30Open/Columns/WideWall.md)). Any eventual period needs $T + P \ge 262{,}125$ ([a window of 262,144
    cells](Rule30Open/Columns/WideWindow.md); 65,518 from 65,536 cells in
    [LongWindow](Rule30Open/Columns/LongWindow.md), where the kit has 16,359). The period $2^k$ from time $2^{k-1}$ is
    excluded for every $1 \le k \le 18$, the last by a kernel run of the past light cone of $c(393{,}216)$
    ([CenterRung18](Rule30Open/Complexity/CenterRung18.md)), and for $k \le 23$ by computation ([restricted
    models](negative-results/complexity/restricted-models.md)). The kit's main branch, since October 30
    and after the commit this repository is pinned at, excludes every eventual period whose white runs are all at least
    17, and four more families with long white runs ([the kit's pull
    requests](literature/kit-pull-requests.md#excluding-eventual-periods-by-families-of-blocks)). Windows of 14 cells
    followed through the column's whole history, the limit of the windows that any history leaves, exclude 1,672 blocks
    of period at most 22 and infinite families with white runs: every tail of at most six cells but $10101$ after a white
    run of at least 22, against 74 in the kit's general family ([limit windows](findings/columns/limit-windows.md)); for
    the 31 tails of at most six cells that start and end with 1, each from its own threshold of 8 to 22, this is in Lean
    ([TailFamilies14](Rule30Open/Columns/TailFamilies14.md); the kit already has sharper thresholds for the tails 1, 11
    and 10111, and its main branch for 111 and 1111). With windows of 20 cells, $10101$ is excluded from 26 and every
    tail of up to eight cells but $1100001$ from 30, and $1100001$ from 37 at 22 cells, by computation ([tail
    families](findings/columns/tail-families.md)); up to period 21 they add no block to the game's list, and no white run
    is a wall, so the kit's threshold of 17 for mixed black runs drops only to 16 ([window
    thresholds](negative-results/columns/window-thresholds.md)).
  - *Few 1s or 0s in a period.* A period of 28 or more of any column of a row with a leftmost black cell holds at least
    three 1s, and one of 24 or more at least three 0s ([SparseOnes](Rule30Open/Columns/SparseOnes.md),
    [SparseZeros](Rule30Open/Columns/SparseZeros.md)), by sets of windows carried across the gaps between the rare
    values, the method of [skryl/rule30](https://github.com/skryl/rule30), here with classes of gaps
    ([SparseGaps](Rule30Open/Columns/SparseGaps.md)). A column with at most two 1s in a period therefore repeats one of
    195 blocks $1\,0^a\,1\,0^b$ of period at most 27, and one with at most two 0s one of 143 blocks $0\,1^a\,0\,1^b$ of
    period at most 23, in Lean ([SparsePeriods](Rule30Open/Columns/SparsePeriods.md)). For two 0s the pinned kit's
    long-runs criterion and Theorem B give the bound 99, and its main branch, after the pinned commit, has 23
    (`Rule30FivePairRelay.periodSpan`). Uniform exclusions in Lean rule out 77 of the 195 and 64 of the 143 for the
    center column, and the game modules rule out more. [SparseRemaining](Rule30Open/Columns/SparseRemaining.md)
    combines them in Lean with the lists and with the 34 blocks of [SparseLocalA](Rule30Open/Columns/SparseLocalA.md)
    to SparseLocalI, decided phase by phase, and leaves 71 blocks for 1s and 54 for 0s. The game with cyclic classes
    excludes four of the 71 by computation; at 19 cells the game, its classes and Jen's theorem leave the other 121
    open, and neither the wall-set test nor the run tests of the kit's main branch reaches the 54 ([the remaining
    sparse blocks](findings/columns/sparse-remaining.md)).
  - *Where it stops.* The share of blocks the game excludes falls from 2.7% at period 12 to 0.56% at period 20, and
    every exclusion rests on a run of five or more equal values; most blocks do not lock the right half
    ([locking](findings/columns/period-four-locking.md)); column words that fix the cell beside the column without a
    long run exclude no block the game misses up to period 20 ([forcing
    words](negative-results/columns/forcing-words.md)). No block of period 2, 3, 5, 6, 7 or 9 has a locked window of up
    to 20 cells ([window locks](negative-results/columns/window-locks.md)). The Conley index of the window graphs, taken as
    the class of the relation's matrix over GF(2), excludes no block ([Conley index](negative-results/columns/conley-index.md)).
    A certificate that is a closed set of rows excludes a block for the single cell only if the center column has
    bounded stretches of it, and none excludes a block for all rows with a leftmost black cell
    ([compact certificates](negative-results/columns/compact-certificates.md)). Wider ones exist for one block or more of
    each of these periods, the locks of seeds with long runs of 1s carried leftward through columns the rule determines
    ([lock chains](findings/columns/lock-chains.md)), and six are traps in Lean that reduce $01$, $001$, $01111$,
    $001011$, $0011101$ and $001011101$ to entry ([WordTraps](Rule30Open/Columns/WordTraps.md)). Period 9 has a wall of
    its own, a lock of 43 cells of $001011111$ that right halves it drives enter, and carried leftward it gives traps to
    21 of the 56 blocks of period 9, and a second wall, of 41 cells with the phase counted modulo 27, gives one to
    $001010011$ ([NineTraps](Rule30Open/Columns/NineTraps.md)). Period 10 has a background of spatial period 155 whose
    edge, a lock of 16 cells of $0000010001$, every right half of up to eight cells enters within 3,042 steps; its
    columns give traps to 25 blocks of period 10 that the kit does not exclude
    ([TenTraps](Rule30Open/Columns/TenTraps.md)), and at periods 10 to 12 about a quarter of the blocks have traps that
    random halves enter ([natural traps](findings/columns/natural-traps.md)); walls of periods 11 and 12 give traps to
    57 and 83 more blocks ([ElevenTraps](Rule30Open/Columns/ElevenTraps.md),
    [TwelveTraps](Rule30Open/Columns/TwelveTraps.md)), and the closed sets that sampled halves settle into give traps to
    the 35 other blocks of periods 10 to 12 that one settles into and that nothing excludes, 30 of them entered by every
    right half of up to four cells ([NaturalTraps](Rule30Open/Columns/NaturalTraps.md),
    [NaturalTrapsLarge](Rule30Open/Columns/NaturalTrapsLarge.md)), and walls of periods 13 and 14 give traps to the 53
    and 101 blocks of those periods among the columns of their backgrounds
    ([ThirteenTraps](Rule30Open/Columns/ThirteenTraps.md), [FourteenTraps](Rule30Open/Columns/FourteenTraps.md)), and
    the closed sets themselves to 74 more ([NaturalTrapsLong](Rule30Open/Columns/NaturalTrapsLong.md)); for
    $0000010001$, $00000011011$ and $001011100111$ no finite configuration white on cells 9 to 3,058, 1,610 or 2,357 has
    a center repeating the block ([TenGap](Rule30Open/Columns/TenGap.md), [WallGaps](Rule30Open/Columns/WallGaps.md));
    the left half reaches every block, as statements only (below).
  - *Conditional.* For 49 blocks of period 4 to 12 that nothing excludes, 16 of them without a run of more than four,
    one sequence of values in column 14 leads every window of 13 cells into a lock, so once the center repeats the
    block, column 14 never reads that sequence (in Lean, [LockBlocks](Rule30Open/Columns/LockBlocks.md) for any block
    and its instances) and, by computation, has entropy below one bit per step ([steerable
    locks](findings/columns/steerable-locks.md)); for 22 of them a white run in one column suffices, as short as 27
    cells in column 8 ([LockWhite](Rule30Open/Columns/LockWhite.md)).
- **Least period four through the right half's lock.** *Lead.* Masked Jen excludes the three words of period four once
  every finite right half enters the kit's ether-and-wall family, the kit's open `Absorption`. Known: every right half
  of up to 20 cells enters ([the census](findings/columns/absorption-census.md)); every half white on columns 1 to 30
  enters (the kit for $0001$, [WhiteGap](Rule30Open/Columns/WhiteGap.md) for all three words); in Lean, halves of up to
  fourteen cells enter ([EmptyRight](Rule30Open/Columns/EmptyRight.md) for six,
  [TenCells](Rule30Open/Columns/TenCells.md) for ten, [TwelveCells](Rule30Open/Columns/TwelveCells.md) for twelve,
  [FourteenCells](Rule30Open/Columns/FourteenCells.md) for fourteen), so does every half white on columns 7 to $B$,
  whatever lies beyond, with $B$ = 316, 535 and 310 ([WhiteGap](Rule30Open/Columns/WhiteGap.md)), every half white on
  columns 11 to $G'$, with $G'$ = 562, 654 and 371 ([TenCells](Rule30Open/Columns/TenCells.md)), and every half white on
  columns 13 to 750, 995 and 560 ([TwelveCells](Rule30Open/Columns/TwelveCells.md)) and every half white on columns 15
  to 750, 1,446 and 560 ([FourteenCells](Rule30Open/Columns/FourteenCells.md)), and so does every half with at most two
  black cells among columns 1 to $G$, whatever lies beyond, with $G$ = 778, 1,359 and 623, which includes one black cell
  anywhere ([SparseRight](Rule30Open/Columns/SparseRight.md); the kit has one cell for $0001$), and so does every
  truncation of the aligned ether, one of the two infinite halves known to stay out with the half beside a $0001$ column
  of the background of 80 cells, whose truncations enter after 2.5 steps per cell
  ([background halves](findings/columns/background-halves.md)), followed by at most six cells
  ([EtherPrefix](Rule30Open/Columns/EtherPrefix.md) for four, [EtherPrefixSix](Rule30Open/Columns/EtherPrefixSix.md) for
  six); a window of 16 columns has a certificate ([the certificate](findings/columns/period-four-certificate.md)), in
  Lean a trap ([PeriodFourCertificate](Rule30Open/Columns/PeriodFourCertificate.md)), every window can reach it, and one
  word of a few hundred values in column 17 forces entry ([the coin lock](findings/columns/coin-lock.md)); in Lean, one
  sequence of 1,193, 955 or 381 values in column 17, 15 or 14 brings every window into the family, so a center that
  repeats the word keeps that column off the sequence forever ([LockWord](Rule30Open/Columns/LockWord.md)). No set of
  windows of up to 26 cells that no move leaves misses the family, nor one of up to 26 cells the kit's `t001` for $001$
  ([reach of the kit's conjectures](findings/columns/kit-absorption-reach.md)): the test that refutes entry into seven
  traps of periods 13 to 15 ([MissedTraps](Rule30Open/Columns/MissedTraps.md)) finds nothing against either at those
  widths. A set of 52 cells misses `t001`: the second trap for $001$, so the kit's `AbsorptionT t001` is false
  ([Traps001](Rule30Open/Columns/Traps001.md)), already at a right half of 25 cells
  ([SmallHalf001](Rule30Open/Columns/SmallHalf001.md)). In Lean, every right half, finite or infinite, whose first $K$
  cells lie in the forced basin of the family enters it whatever lies beyond; that is a fixed share of the halves of
  every length, 2.5% to 33.6% of the windows by word and phase at $K$ = 14, 16 and 18, and by computation 21% to 56% at
  24 cells ([ForcedBasin](Rule30Open/Columns/ForcedBasin.md), [ForcedBasin18](Rule30Open/Columns/ForcedBasin18.md));
  halves slow to enter the family are as slow to reach the basin. Under $0001$ every right half reads column 1 as
  $0^a 1^{4-a}$ on each block of four steps, along a graph of 13 transitions, and a repeated value 2 or 3 forces the
  aligned ether up to its first $B_3$ column ([column-one blocks](findings/columns/column-one-blocks.md)); the block
  graph is in Lean for every driven half, with each of its 13 edges realized
  ([ColumnOneBlocks](Rule30Open/Columns/ColumnOneBlocks.md)). Once column 1 shows a block $0011$, every driven half
  stays in the kit's skeleton, blocks $0011$ and $0111$ with no two $0111$ in a row, and columns 2 to 4 follow the one
  free cell per block; so the kit's `Lock` for $0001$ weakens to `SkelLock`, that the free cell is eventually periodic
  for every finite half that reaches the skeleton, or some column is, which still excludes $0001$
  ([SkeletonLock](Rule30Open/Columns/SkeletonLock.md)). For a uniformly random infinite half the law at each time is
  exact, uniform on a set of measure $2^{-t}$; almost every infinite half enters exactly when entry has a uniform
  positive chance after every prefix, which is open, and for $0001$ a half stays out for $T$ steps with chance at least
  $2^{-(T + 20)}$ ([random halves](findings/columns/random-halves.md)). The exact channel from a free column into column
  1 keeps positive entropy at every width up to 30, 0.298, 0.296 and 0.242 bit per period for the three words, and the
  class test fails at every width; its growth levels off for $0011$ and $0111$ and is still falling for $0001$ ([the
  channel ladder](negative-results/columns/channel-ladder.md)), so no window of up to 30 cells bypasses `Absorption`
  through the class test. Holding column 1 to the skeleton does not change that outcome: beside $0001$ the one failing
  component lies in the skeleton language, and the class test still fails at every width up to 35 ([the channel
  ladder](negative-results/columns/channel-ladder.md)). The free bits can still be asked about word by word: in a half
  driven by $0001$, finite or not, whose column 1 reaches the skeleton, free bits that are eventually periodic with a
  period of at most 18 blocks are eventually 0 ([periodic free bits](findings/columns/periodic-free-bits.md)). A layer
  of up to 52 cells of the aligned ether does not keep them 0 in every half, since some finite halves send a front
  through it to column 1 ([crossing the ether](negative-results/columns/ether-crossing.md)). Open: attraction for halves
  with at least three black cells among the first $G$ columns, one of them among columns 1 to 30, one among columns 7 to
  $B$, one among columns 11 to $G'$ and one among columns 15 to 750, 1,446 and 560, beyond the census's 20 cells.
  *Assessment:* the most direct route to a full case of Problem 1, though attraction asks the chaotic part of the right
  half to deliver an entry pattern, a statement of the same kind as the problem.
- **Least period four through the left half.** *Open.* The kit's other reduction of period four asks that no finite left
  half keep column $-1$ on a pattern with one free reading in four (`C3`, one statement for each word). No left half of
  up to 80 cells does, for each word in each phase ([the left-half statements](findings/columns/left-half-c3.md)), and
  Lean checks, for each word, every half that lies within depth 88 at the time it starts to keep the pattern
  ([LeftHalf0001](Rule30Open/Columns/LeftHalf0001.md) with the kit's lane checker,
  [LeftHalfDriven](Rule30Open/Columns/LeftHalfDriven.md) with the checker extended to a boundary that is not white).
  With its free reading constrained by the right channel at 24 cells (0.354 of the bit per period `C3` leaves free), no
  left half of up to 180 cells meets the constrained statement for $0001$, in any phase; margins still grow at the coin
  rate ([the channel-constrained C3](negative-results/columns/channel-left-c3.md)). Counted by black cells instead,
  every left half with at most 16 black cells, at any depths, breaks the pattern within 116, 119 and 120 steps for
  $0001$, $0011$ and $0111$, read from any phase, so none keeps it from a step at which it has at most 16 black cells,
  in Lean ([FewBlack0001](Rule30Open/Columns/FewBlack0001.md), [FewBlack0011](Rule30Open/Columns/FewBlack0011.md),
  [FewBlack0111](Rule30Open/Columns/FewBlack0111.md)). In four phases the kit's ether keeps the pattern for ever, so
  there the horizon for $M$ black cells is at least $7M + 4$ ([FewBlackEther](Rule30Open/Columns/FewBlackEther.md)); the
  trees grow by a factor near 1.46 per black cell, and the eventual form that follows asks for few black cells at
  arbitrarily late steps, which no sampled half has ([the few-black left
  halves](findings/columns/few-black-left-halves.md)).
  *Assessment:* the latest failure outlasts the half's length by about a third of it, and the work of a check doubles
  with every four cells, so checks settle bounded cases only; a proof needs an argument that uses the finiteness of the
  half.
- **Every period through the left half.** *Open.* One statement for each block of each period, `LeftLatch b`, rules the
  block out in the orbit of every row with a leftmost 1: no finite left half, kicked where the block reads 1 twice in a
  row, meets the check at each 1 with a cell right of the column that latches
  ([LeftLatch](Rule30Open/Columns/LeftLatch.md)). It reaches the periods 3, 5, 6, 7 and 9 that no window lock of up to
  20 cells reaches, and for each of their 91 blocks no left half of at most 37 to 100 cells meets it ([every
  block](findings/columns/left-half-every-block.md)), nor any half with at most 16 black cells, at any depths, each
  failing by step 126 ([the few-black left halves](findings/columns/few-black-left-halves.md)); Lean checks it for at
  most 6 black cells, taking the cell right of the column white wherever the check leaves it free
  ([FewBlackLatch](Rule30Open/Columns/FewBlackLatch.md),
  [FewBlackLatchBlocks](Rule30Open/Columns/FewBlackLatchBlocks.md)). Down to depth 53,207, by
  [DrivenSkeleton](Rule30Open/Diagonals/DrivenSkeleton.md), the settled left region keeps of the center column only one
  time shift, fixed by a finite prefix, so an inequality between the onset $T$ and the period $P$, or a condition on
  $P$, cannot come from that region; constraints have to come from the transients next to the center, which
  `LeftLatch`'s check reads, or from the branch choices of [SkeletonTree](Rule30Open/Diagonals/SkeletonTree.md) past
  depth 53,207, which are not examined ([the settled region and the
  driver](negative-results/dynamics/settled-region-driver.md)). Beside a white left half, no column repeats from time 0
  a word of primitive length up to 26 with a black letter: a black-phase check, `LeftLatch`'s check, fails within 63
  steps of its first black letter, whatever lies right of the column. This settles the cases of the pinned kit's `CQ ω`
  with the white left half for every such $\omega$, and the instances of the main branch's open `UBE` that start from
  one black cell at $-1$ with a word black at times $-1$ and 0, read cyclically ([white-start
  checks](findings/columns/white-start-checks.md)). *Assessment:* each statement is of the kind of period
  two and of `C3`; past the half's length the readings fail at the rate of fair coins, so computation settles bounded cases only,
  and only the black block is proved.
- **Every period through western returns.** *Open.* The kit's main branch at commit 55fc21d asks, in
  `Rule30WesternPhaseReturns`, whether two phases of a block that the center repeats can sit beside one western word,
  the cells $-1, \ldots, -n$, and turns its Lean table of the 69 primitive necklaces of period 2 to 8 into a conditional
  exclusion: under the open hypothesis `CoprimeReturns`, that equal 19-cell western words of the single seed recur
  after every cutoff at lags with gcd 1, none of them is an eventual period (`no_short_period_of_returns`). The same
  test separates the phases of 8,440 of the 8,798 primitive necklaces of period 2 to 16 at the kit's sizes, so the
  kit's argument, run on these divisors, would exclude them under the same hypothesis, and under the hypothesis for
  63-cell western words, which is stronger, all but five, with a strip of 10 or 12 cells. For one of the five,
  101010100, the kit's `western_phase_ambiguity` implies that no strip separates its phases, and its
  `no_two_window_divisor` shows that no comparison of western words between times of different histories can exclude
  it. Strips of 13 to 31 cells separate the phases of the other four at depths 59 to 227, though at depth 19 no strip
  does ([western phase classes](findings/columns/western-phase-classes.md)), and for them the kit's kind of witness,
  two histories that agree left of column 0 at every date, does not exist
  ([NoSharedReadings](Rule30Open/Columns/NoSharedReadings.md)). A western word returns after one step
  exactly when it and the cell beyond each end are white or striped, and such segments of the single seed at
  arbitrarily late times would give `CoprimeReturns`, in Lean ([WesternReturns](Rule30Open/Columns/WesternReturns.md),
  local forms of the kit's `Rule30Equivalents.PeriodicPoints`). On the first $2^{22}$ times such segments occur at 22
  times, the last at 3,526,272, and every cutoff up to 4,060,841 has witnesses of the hypothesis for every modulus from
  2 to 16, at widths 19, 24 and 32, with waits 1.25 to 1.39 times those of uniform words ([western returns on the
  orbit](findings/columns/western-returns-orbit.md)). *Assessment:* `CoprimeReturns` is a statement about the single
  seed's western words after every cutoff, of the kind of the problem itself, and on the range computed its waits look
  like those of uniform words, lengthened by clustered coincidences; for 101010100 an exclusion through equal western
  words must use that both times lie in the single seed's one history.
- **Period two through the held column.** *Open, hard.* It reduces to an integer map with the shape of a Collatz problem
  ([HeldColumn](Rule30Open/PeriodTwo/HeldColumn.md)); every integer below $2^{52}$ fails ([left half
  alone](findings/period-two/left-half-alone.md)), the kit proves its Q01 for starts of width at most 52, here it holds
  in Lean for every start with at most twelve black cells, at any depths, though the starts that survive a given number
  of steps grow about 2.4-fold per black cell, so counting black cells alone cannot finish
  ([FewBlack](Rule30Open/PeriodTwo/FewBlack.md)), starts with 117 and 232 black cells keep depth 1 black at every
  even step below 1000 and 2000, in Lean ([FewBlackLong](Rule30Open/PeriodTwo/FewBlackLong.md)), and the horizon grows
  by up to 16 steps per black cell, with no smaller bound in sight to twenty black cells ([the increments of the
  horizon](negative-results/period-two/horizon-steps.md)), against the
  white right half no left half within depth 32,754 keeps the center alternating, in Lean
  ([WhiteRightHalf](Rule30Open/PeriodTwo/WhiteRightHalf.md), the kit's milestone `CQ01Empty` for those widths), by
  computation no left half of fewer than 16,777,214 cells keeps it alternating as $1, 0, 1, \dots$ ([the white right
  half](findings/period-two/white-right-half.md)), and no finite certificate exists in the forms tried ([no
  certificate](negative-results/period-two/no-finite-certificate.md)).
  The ether-and-wall family cannot give period two: the white right half never enters it, by computation here ([the
  absorption route](negative-results/period-two/absorption-route.md)) and by a Lean proof claimed in the kit's pull
  request #39, and about half the windows of 19 or 20 columns cannot enter it whatever the next column does. Other pull
  requests work on the gate, from which the kit reconstructs the one candidate left row ([the kit's pull
  requests](literature/kit-pull-requests.md#period-two)). The 2-adic integers that keep the center alternating form the
  one-sided full 2-shift under two steps of the map; its periodic points are domains periodic in space, so a positive
  integer in it would have an itinerary that is never periodic, so the conjecture (R) that every rational point is
  preperiodic would settle period two ([the shift model](findings/period-two/shift-model.md)). (R) holds for every
  rational whose tail falls onto a stripe, since a defect can climb past a stripe by at most one cell, which the kit
  proves in its own encoding (`Rule30ZeroBoundaryStripe.stripe_absorb`); every rational
  point with a head and period of at most 64 cells together, 2,592 of them, is preperiodic and falls onto a stripe or
  the ether, and no integer below $2^{63}$ is a point, by computation; what remains is to bound a defect in front of the
  ether. Beyond the stripes and the ether, every background that a periodic tail of up to 12 cells reaches
  carries fronts on which the tops of most defects run away, provably on 10 of the 12, so there (R) can hold only because
  $K$ misses those tails; no head of up to 16 cells on them is in $K$, each breaking it by step 47, in Lean on all twelve, through the tree of
  $K$, which runs $2^{h/2}$ of the $2^h$ heads of $h$ cells ([NoKTails16](Rule30Open/PeriodTwo/NoKTails16.md),
  [NoKTails](Rule30Open/PeriodTwo/NoKTails.md), [the tail census](findings/period-two/tail-census.md), [front backgrounds](negative-results/period-two/front-backgrounds.md)). Every head of up to 20 cells on the ether settles, entering a closed strip of 13 cells or repeating within 24
  cells of the wall, so (R) holds for those ether tails, in $K$ or not ([the ether
  census](findings/period-two/ether-defect-census.md)), in Lean for heads of up to 16 cells
  ([EtherCensus](Rule30Open/PeriodTwo/EtherCensus.md) for 12, [EtherCensus16](Rule30Open/PeriodTwo/EtherCensus16.md) for 16 with descent to smaller heads); with the condition of $K$, (R) holds in Lean for every point of $K$ whose
  tail from cell 28 on is the ether, whose defect then never leaves the head, and from cell 32 on with the bound 39
  ([EtherKTree](Rule30Open/PeriodTwo/EtherKTree.md), [EtherKTree32](Rule30Open/PeriodTwo/EtherKTree32.md)); by
  computation the points of $K$ with an ether tail from cell 56 on are exactly 203, on four periodic orbits (14 periodic
  points), and they are the points with $p \le 56$ of a finite backward tree of 303 points; conjecture (E), that these are
  all of them, gives (R) on the ether, and a counterexample keeps a defect of more than 57 cells ([the points of $K$ with an
  ether tail](findings/period-two/k-ether-points.md)), but neither the top of the defect nor its length decreases along $K$
  ([no monotone defect on K](negative-results/period-two/k-ether-monotone.md)); $K$ itself is a Cantor set of dimension
  1/2 whose points with a stripe tail are dense, so a census of heads decides nothing until a tail is fixed, and every point
  of $K$ with a tail period of at most 28 and $p + q \le 64$ has a stripe tail or lies in a finite backward closure of the 14
  ether points, so (E) for every tail period is (E) together with the absence of points of $K$ on other backgrounds ([the
  structure of K](findings/period-two/k-structure.md)); a descent of the top at a lag of about twice the top holds for
  heads of 25 to 40 cells, but each head length is its own census ([the descent at a lag](negative-results/period-two/k-descent-lag.md)); in general the bound is open, and the window automaton at the top of the defect does not do at 5, 8, 10 or 12 cells, where it has a cycle
  of positive gain, and real defects follow such cycles: one orbit returns to its own window of 24 cells 14 cells higher, so
  no potential on top windows of up to 28 cells holds even along single orbits ([the ether
  census](findings/period-two/ether-defect-census.md), item 3); no strip of 12 cells or fewer below the top is closed, and the condition of $K$ at
  a fixed lag removes none of its moves, since it does not restrict the cells above the lag (in Lean,
  [BoundedLag](Rule30Open/PeriodTwo/BoundedLag.md)), so
  bounding it is the mirror of the kit's `Absorption` for the ether
  ([ether fronts](negative-results/period-two/ether-front-windows.md)); the forced bits are dense polynomials of
  full degree, which rules out a sparse certificate ([forced bits](negative-results/period-two/forced-bits-dense.md)).
  The right half comes down to three closed sets: every right half of up to 20 cells, in both phases, enters within
  4,190 steps the gap trap of the kit's `Rule30GateTrap` (on its main branch, after the pinned commit), on which the
  black cells of column 1 come 3 or 5 white steps apart and the kit's open `Q01Gap` would exclude it, or the kit's
  ether-and-wall family, or a lock of period seven, 195 windows of 32 columns on which column 1 repeats $0101000$
  ([the census](findings/period-two/gate-census.md)). The last two exclude period two outright, and the lock does so in
  Lean for every half that enters it, whatever lies beyond column 32 ([SevenLock](Rule30Open/PeriodTwo/SevenLock.md)),
  so `Q01Gap` alone would exclude every configuration whose right half has at most 20 cells when its center starts to
  alternate. The kit's main branch makes `Q01Gap` a recursion on the number of black cells, `MassDiverges`, and proves
  its first case; here its case of forty black cells holds in Lean, with the least horizon 116, though the starts the
  recursion examines grow about 1.2-fold per black cell ([GapMass](Rule30Open/PeriodTwo/GapMass.md)); its horizon
  grows by at most 9 steps per black cell to 75 black cells ([the increments of the
  horizon](negative-results/period-two/horizon-steps.md)).
  `Q01Gap` also follows from a slope bound on the white runs of the sideways columns of the gap class, that for every
  $C$ there is a depth $k$ at which column $k$ of every column of the gap class has a black cell among the first $k - C$
  times from each block start, and with the gap law of the white right half from the kit's main branch the bound gives
  `CQ01Empty`, in Lean ([GapSlope](Rule30Open/PeriodTwo/GapSlope.md)). The bound is open, and a proof has to use the gap
  law, because without a law of the free bits the bound is false, in Lean. The runs are at most 30 for $k \le 201$ and
  grow about 0.12 per depth ([the white runs of the gap class](findings/period-two/gap-class-white-runs.md)), but each
  depth reaches only starts narrower than the depth, so no finite computation finishes the route ([the slope route by
  computation](negative-results/period-two/slope-by-computation.md)), and $\Psi(\emptyset)$ has white runs of 24 by
  depth $2^{24}$, so regeneration within a bounded distance fails for every distance up to 24 ([bounded
  regeneration](negative-results/period-two/bounded-regeneration.md)).
  The kit's main branch also excludes period two from its wedge hypotheses, BWH together with SmallRW. Here BWH alone
  suffices, and so does its weakening to infinitely many depths with any horizon: these imply BinaryCTS, the kit's
  constant-tail separator for binary rather than hard-core streams, and BinaryCTS is exactly the kit's `Q01`, which is
  also equivalent to some horizon working at every depth, all in Lean ([WedgeLadder](Rule30Open/PeriodTwo/WedgeLadder.md),
  [WedgeLadderQ01](Rule30Open/PeriodTwo/WedgeLadderQ01.md)). So BWH implies `Q01`, and `Q01` implies the kit's SEP; read
  through the chart, BWH at depth $n$ is `Q01` for starts of width about $2n$ with a time horizon about twice the width,
  as simulation confirms for $n \le 12$. SmallRW is proved here ([WedgeSmall](Rule30Open/PeriodTwo/WedgeSmall.md)).
  Period two for the single cell also follows from one statement about finite left halves, with no entry hypothesis on
  the right half: `Q01Right(W)`, that no finite constrained start has the complement of its free bits equal, from some
  step on, to column 1 along a path in the limit set $E_W$ of the double-step windows of $W$ columns, for any one
  $W \ge 1$. This is in Lean, with $E_{14}$ explicit: 2,436 windows, which every right half enters by white step 20
  ([ChannelLanguage](Rule30Open/PeriodTwo/ChannelLanguage.md)). The channel's entropy falls from 0.356 bits per white
  step at 8 columns to 0.122 at 28, against 1 for `Q01`, but components that a path can stay in forever, outside the gap
  trap and not locked, persist through 28 columns, so the channel does not yet reduce period two to `Q01Gap` and
  periodic columns ([the right channel language](findings/period-two/right-channel-language.md)). Past a free prefix of $n$
  symbols each binary symbol is forced, so BWH and RW are statements about $2^n$ forced runs; no witness of BWH exists
  for $7 \le n \le 31$ and none of RW for $n \le 26$, by search ([forced runs](findings/period-two/wedge-forced-runs.md)).
  A run dies exactly when the constant is off an edge of a square that the step's symmetries preserve, and the four
  edges occur about equally often, so BWH is a fair-coin statement like `Q01Gap`
  ([survivor mechanism](negative-results/period-two/wedge-survivor-mechanism.md)).
  Beside the alternating center, every slip of column 1 out of its lock is one front crossing a locked layer of about 7
  columns along a single depth trace, decided about 20 steps ahead from the chaotic region, which feeds it at about
  0.26 columns per step ([slip geometry](findings/period-two/slip-geometry.md)).
  The structure of this shift and the aperiodic itinerary of a positive integer in it are in Lean
  ([ShiftModel](Rule30Open/PeriodTwo/ShiftModel.md)). Condrey's proof for a constant center does not extend: only the
  uniqueness of the left half carries over, the forced left half is not a finite-state function of the right half, and
  a bound on how long a row of radius $A$ alternates would itself be the period-two theorem; the longest such run is 36
  steps for $A \le 26$, with no law like Condrey's $A + 2$ ([the carry-over](findings/period-two/condrey-carryover.md),
  [where it stops](negative-results/period-two/condrey-mechanism.md)).
  Read as a 3x+1 map, the $n$th iterate $H^n$ of the held map sends each class modulo $2^n$ onto every residue,
  multiplying 2-adic distances by exactly $2^n$ (Lean, with congruences in place of 2-adic distances,
  [HeldClasses](Rule30Open/PeriodTwo/HeldClasses.md)), and the column map is an isometric conjugacy to the shift (on
  paper, from triangularity), but no iterate of $H$ is affine on any residue class (Lean at three integer points of
  each class, [HeldSimilarity](Rule30Open/PeriodTwo/HeldSimilarity.md); the one-line step to the 2-adic classes is on
  paper). So the affine tools of the 3x+1 problem (the cycle equation, Bernstein's series, cycle bounds) have nothing
  to act on, and density arguments give only the exact count $2^{N - \lceil T/2 \rceil}$ of the integers below
  $2^N$ that pass the odd steps up to $T$ ([the 3x+1 technology](negative-results/period-two/collatz-technology.md),
  [held similarity](findings/period-two/held-similarity.md)).
- **Least period three.** *Open.* The kit reduces it to statements about the left half and closes the ether-and-wall
  route for period three. For $001$ its period-21 trap `t001` remains, beside a second: every right half white on its
  first 1,317 cells enters `t001`, whatever lies beyond ([HighThree](Rule30Open/Columns/HighThree.md)), and every half
  of up to 20 cells enters, from each phase, but a median of about 16,000 steps in and the latest at step 300,980, at a
  rate per step between $4.46 \cdot 10^{-5}$ and $4.68 \cdot 10^{-5}$ from step 4,000 to step 175,000, close to the pace
  that, by a heuristic, a fair coin beyond the trap's 47 cells gives ([the census](findings/columns/t001-census.md)), so
  a census in Lean is out of reach. Entry into `t001` alone, the kit's `AbsorptionT t001`, is false, already at a right
  half of 25 cells ([SmallHalf001](Rule30Open/Columns/SmallHalf001.md)), and so is entry into one of any three of four
  traps for $001$ pairwise apart, so $001$ comes down to entry into one of the four, or into some trap of $001$
  ([Traps001](Rule30Open/Columns/Traps001.md)). Between the two lies entry into one of the four with `trap001b` replaced
  by `n111`, the closure of its states cut to 111 cells, a trap of 2,258 states that holds every half in `trap001b`; it
  excludes $001$, and entry into one of any three of its four is false too
  ([NarrowTrap001](Rule30Open/Columns/NarrowTrap001.md)). The kit's main branch states two weaker hypotheses, both open:
  that cell 1 at the steps of phase 1, which it calls the gate, of every finitely supported right half eventually
  repeats $1100000$ or $11000$ (`GateEntry`), or is eventually periodic (`GatePeriodic`); entry into one of the four
  traps, with `trap001b` or with `n111`, gives the first, by a computation of the traps' tables
  ([NarrowTrap001](Rule30Open/Columns/NarrowTrap001.md)). The chains of the seeds with long runs of 1s tried, of periods
  up to 48, give no fifth trap. Cut from the states of the two wide traps, 2,363 halves of 88 to 302 cells enter none of
  the four by step 400,000, and every one enters `n111` by step 654,187. Run to step 3,000,000, 20 of the 22 with the
  fewest cells among those cut from each wide trap (the ten fewest from each, with ties) still enter none of the four,
  and for these 20 a heuristic with a fair coin beyond the window puts entry into `trap001b` millions of steps out ([the
  slow halves for 001](findings/columns/slow-halves-001.md)). `t001` is the lock of a block of period 21 with twelve 1s
  in a row carried 38 columns left, and a second trap of the same kind, 52 cells with labels modulo 15, is in Lean
  ([lock chains](findings/columns/lock-chains.md), [WordTraps](Rule30Open/Columns/WordTraps.md)). For $011$ the right
  half never settles next to the center, so no trap of that kind appears ([the word
  011](negative-results/columns/period-three-011.md)), no chain found holds it, and the route is the kit's left-only
  statement `C3w`; against the white right half no left half within depth 32,751 keeps the center on $011$, in Lean
  ([WhiteRightHalf011](Rule30Open/Columns/WhiteRightHalf011.md)). Under $001$ column 1 is white at the first white step
  of every period from step 23 on, for every right half, finite or not, and from every start phase, and the bound is
  sharp, so the kit's `skeleton_001` holds from 24 steps after the center starts repeating $001$, and column $-1$ of
  every such row keeps the pattern of `C3s001` from then on; since `C3s001` is equivalent to its form from time 0, the
  known time does not make it easier. D. Condrey's repository states this for the start phase 0 as a theorem, with a
  proof by an exhaustive cone and a shift in time, and gives the other start phases in its cone files and column $-1$ in
  its records; [PhaseZero001](Rule30Open/Columns/PhaseZero001.md) checks it in Lean. Under $011$ some right half breaks
  the kit's `skeleton_011` at every step up to 30 that it fixes, and no strip of up to 16 columns proves an onset ([the
  onset for 011](negative-results/columns/skeleton-onset-011.md)). Column 1 does settle into a set of words: under $001$
  every right half, finite or not, has readings at the second white phase with no run of 1s of length 1 and no run of 0s
  of length 1 or 2 from step 46 on, a finite computation, and under $011$ every half of up to 16 cells reads no two
  whites 1, 2, 4 or 5 apart from step 104 on, so `C3s001` and `C3w` need only exclude free bits in those sets ([reading
  constraints](findings/columns/reading-constraints.md)); the same holds from every state for 15 blocks of period 3 to
  7, and by census for 8 more. Counted by black cells, every left half with at most 16 black cells, at any depths,
  breaks `C3w w011` within 82 steps and `C3s001` within 92, read from any phase, so none keeps either from a step at
  which it has at most 16 black cells, and every start with at most 8 turns column $-1$ white at a step $3k$ below 94,
  as `Q001` asks, in Lean ([FewBlackC3w011](Rule30Open/Columns/FewBlackC3w011.md),
  [FewBlackC3s001](Rule30Open/Columns/FewBlackC3s001.md), [FewBlackQ001](Rule30Open/Columns/FewBlackQ001.md)); the trees
  grow by a factor near 1.7 per black cell ([the few-black left halves](findings/columns/few-black-left-halves.md)).
- **2-adic frames and exact reformulations.** *Closed as tried.* The 2-adic isometry, the seed's unique past and the
  strobed, group and stable-set forms all stop at a statement about the chaotic region
  ([reformulations](negative-results/dynamics/reformulations.md), [frames](CATALOG.md#frames-and-the-seeds-past)), and
  no argument from the cycle data of the right-edge map can decide Problem 2, nor Problem 1 if $L_t > t$ for every large
  $t$, since a map with the same cycle lengths, differing on a set of small measure, reads any prescribed center column
  except at the times $t$ with $L_t \mid t$ (powers of two; none with $5 \le t \le 84$) ([diagonal
  freedom](negative-results/frames/diagonal-freedom.md)).
- **Equal center columns and the left edge.** *Open.* The kit proves that its open statement `EdgeObservable`, that
  two finite rows with the same center column have the same leftmost black cell, implies Problem 1: rows $T$ and
  $T + P$ of an eventually periodic orbit share a center column and not a left edge. The kit's stripe relation, at
  time 0 or after one step with cell 0 shared, joins rows with equal center columns, and on the rows supported in
  $[-A, B]$ it has exactly $2^{A+B} + 3 \cdot 2^{A-1}$ classes, each inside one left part, with an explicit
  representative; so those rows have at most that many center columns, and the $B$ cells right of the center add at
  most $2^{B-1} + 1$ center columns to each left part, in Lean ([StripeClasses](Rule30Open/Frames/StripeClasses.md),
  [StripeClassCount](Rule30Open/Frames/StripeClassCount.md)). On every box of up to 21 cells the count of distinct
  center columns reaches that bound, so there equal center columns are exactly the stripe classes and rows with equal
  center columns have equal left parts; the last pair to separate waits 829 steps, on $[0, 20]$, and its left halves
  merge after one step, so the open step is a first-passage statement for differences confined to the right half
  ([center classes](findings/frames/center-classes.md)).
  Completeness, that rows in different classes always have different center columns, is open; on the boxes $[-A, A]$
  for every $A$ it would give `EdgeObservable` for the orbit's rows, hence Problem 1. *Assessment:* a counting
  statement with an exact target on every box, but a statement about all rows of a box at once, the single cell's
  among them.
- **Random rows and probabilistic arguments.** *Closed.* The problems hold for random rows, provably, and no amount of
  randomness reaches the single cell ([random rows](negative-results/random-rows/almost-every-row.md)).
- **Counterexamples.** *No signal for the problem; found for hypotheses.* No row of up to 24 cells has a column that
  repeats from time 0, at periods up to 32 over 256 steps ([periodic from time
  0](negative-results/columns/periodic-from-start.md)), and no right half that the searches reach escapes the
  period-four lock ([slow halves](negative-results/columns/slow-half-search.md)). The hypotheses of the trap route do
  have counterexamples: a right half of 52 cells inside a second trap for $001$ never enters the kit's `t001`, so the
  kit's `AbsorptionT t001` is false, and with two more traps entry into one of any three of four is false
  ([Traps001](Rule30Open/Columns/Traps001.md)); a right half of 25 cells, in none of the four traps at step 0, enters
  the second at step 31 and so never enters `t001` either ([SmallHalf001](Rule30Open/Columns/SmallHalf001.md)); entry
  into 360 single traps of the trap modules is false ([what
  failed](negative-results/columns/missed-traps.md), [ApartTraps](Rule30Open/Columns/ApartTraps.md)). No chain of a seed
  with a long run of 1s, of periods 16 to 40, reaches a word of period four, so no trap found misses the kit's family
  ([lock chains](findings/columns/lock-chains.md)). Finiteness on both sides adds no signal either: no row finite on both sides at the onset, with a right half of
  at most 11 to 14 cells and a left half of fewer than 1,000 cells, keeps its center on any of the 92 blocks of period 2,
  3, 5, 6, 7 or 9 ([finite onset census](findings/columns/finite-onset-census.md)), and from a late onset a small row
  follows a periodic word no longer than a random one ([late onsets](negative-results/columns/late-onset.md)).

## Problem 2: does each color occur with density 1/2?

- **Invariant measures and random rows.** *Closed.* Exact for random rows ([LeftWindow](Rule30Open/RandomRows/LeftWindow.md)),
  silent on the single cell ([random rows](negative-results/random-rows/almost-every-row.md)). At the speed of light to the right Rule 30
  has uncountably many rows that come back after 12, 15 or 17 steps moved as many cells, a set of positive entropy, in
  Lean (12 is the least such period, by the kit's main branch), so measures invariant under the shift and the rule with
  positive entropy need not be uniform and a rigidity theorem needs an ergodicity hypothesis along that direction
  ([LightLikeEntropy](Rule30Open/RandomRows/LightLikeEntropy.md)).
  With it the alternative holds: a measure invariant under the shift and the rule and ergodic for the light-like map
  is uniform or of zero entropy, and the entropy of a cell given the cells to its right can only grow rightward, so
  Problem 1 holds if one limit point of the single cell's averages keeps that entropy positive far left of the
  center, and Problem 2 follows from three structural properties of those limit points, all open ([light-like
  rigidity](findings/random-rows/lightlike-rigidity.md)). Whether the uniform measure itself is ergodic for the
  light-like map is open: the map is invertible almost everywhere and not exact, its light lines avoid $00100$ and
  $11011$ in every diagram (Lean, [LightLine](Rule30Open/RandomRows/LightLine.md)), and its correlations decay in every
  test to lag 1,024, while Rule 180's light-like map, of the same structure, is not ergodic (Lean core,
  [LightLike180](Rule30Open/Analogs/LightLike180.md)), so a proof has to use the OR ([light-like
  mixing](findings/random-rows/lightlike-mixing.md), [the soft
  routes](negative-results/random-rows/lightlike-soft-routes.md)). The rows that come back after 12, 15 or 17 steps
  all have black cells arbitrarily far right, except the white row and the rain rows: a row white right of some cell
  that comes back moved at the speed of light after $L$ steps, 32 not dividing $L$, is white or a rain row, in Lean
  with `evolve` ([LightReturnClassified](Rule30Open/Frames/LightReturnClassified.md)), a row white right of a black
  cell that does so with 256 not dividing $L$ is a rain row, in Lean
  ([EdgeTreeCheck](Rule30Open/Frames/EdgeTreeCheck.md), [EdgeTreeMask](Rule30Open/Frames/EdgeTreeMask.md),
  [EdgeTreeOrbit](Rule30Open/Frames/EdgeTreeOrbit.md)), and the right-edge map has no periodic point of period not
  divisible by 256 but 0 and the rain pair $\pm 1/3$ with its shifts, by exact computation ([edge periodic
  points](findings/frames/edge-periodic-points.md)) and in Lean for the odd points (`EdgeTreeOrbit.rain_of_period_256`). The cycle data of the right-edge map cannot decide Problem 2, nor Problem 1 if $L_t > t$ for every large $t$: a map
  with every cycle length of Rule 30's, differing from it on a set of small measure, reads any prescribed center column
  except at the times $t$ with $L_t \mid t$ ([diagonal freedom](negative-results/frames/diagonal-freedom.md)).
- **Conservation laws.** *Closed.* Rule 30 conserves no density over four steps, at any window width (the kit;
  [conservation laws](negative-results/structure/conservation-laws.md)).
- **Bounds on runs.** *Open.* Runs of the center column are at most linear in their start time, so each color occurs
  at least about $\log n$ times before $n$ (the kit); a black-run slope of $3/5$ and $\log\log$ margins are in the
  kit's main branch since October 30, after the commit this repository is pinned at ([the kit's pull
  requests](literature/kit-pull-requests.md#runs-of-the-center-column)). The kit main branch's hypothesis
  `SourceEnergySmallO` gives, on paper, density 1/2 on every residue class mod $2^k$ and mod $2^k p$ ($p$ an odd
  prime), and hence Problem 1 as well as Problem 2 ([source energy](findings/structure/source-energy-dyadic.md); in
  Lean for the moduli $2^k$ and $3 \cdot 2^k$ and for both problems, with the main branch's definitions restated,
  [SourceEnergyDyadic](Rule30Open/Structure/SourceEnergyDyadic.md)). So
  the source-energy route contains Problem 1: a proof of the hypothesis must exclude every eventual period. The
  hypothesis alone does not give density 1/2 mod 9. On paper, it controls the Fourier coefficient at $a/(2^k q)$
  exactly when the Gauss period of the subgroup generated by 2 mod $q$ is nonzero; for $q$ not divisible by the square
  of a Wieferich prime it gives density 1/2 on every class mod $2^k q$ exactly when $q$ is squarefree: never mod 9, 25
  or 49, always mod 15 or 105 (item 7 of [source energy](findings/structure/source-energy-dyadic.md)). Numerically the longest runs are logarithmic.
  Every configuration whose left half starts white has a left half that is a function of the center column alone, and
  over every possible center column the left half allows, from time $t \le 175$, a black run of at most 0.13t to 0.18t
  and a white run of at most 0.15t to 0.28t (exact maxima over all drivers); a proof of such slopes would cut the kit's
  slopes 3/5 and 1 and raise the count of black cells before $n$ to about $2.8 \log_2 n$
  ([driven left runs](findings/diagonals/driven-left-runs.md)). The constraint that a black center fixes the next one cuts the
  reachable left halves by a factor of about 1.6 and leaves those maxima almost unchanged, and no finite automaton over
  the center column certifies a slope unless the admissible black runs are bounded ([finite-state
  slopes](negative-results/diagonals/finite-state-slopes.md)). Over the same constrained drivers, the most black cells
  among $c(0..T)$ is 141 at $T = 190$ exactly and at least 2,254 at $T = 3{,}000$ (a beam that is exact to 190), a rate
  near 3/4, and chaining dense periodic words does not raise it, since a long stretch is mostly followed by a gap of
  comparable length; so the conjecture that the black count is at most $\rho T + C$ with $\rho < 1$ would give the single
  cell's white cells a positive lower density ([driver density](findings/diagonals/driver-density.md)). From a
  uniformly random left half, almost surely every driver it admits, so the center column beside every right half at
  once, has black cells of upper density at most $d^* = 0.77291$, the root of $h(d) = d$; this first-moment bound is just above
  the measured $3/4$, and the conjecture is equivalent to an upper large-deviation bound for the center column with
  column 1 replaced by fair coins, one that may lose an exponential factor against the first moment; from the white
  half the admissible words with $b$ black cells number at most 1.35 times their mean over random halves for $n$ from
  20 to 150 ([the first moment](findings/diagonals/driver-first-moment.md)). Every bound of this kind contains a density
  statement for one explicit orbit: in the relaxed game where the controller harvests black pairs (value about $0.63T$
  to $T = 180$, with exact lemmas reducing a bound to a charging property), the greedy play is Rule 30 on the half line
  beside a cell held black, so a bound below 1 gives its column $-1$ a positive density of black cells, and the same
  holds for the greedy driver of the game above ([the relaxed game](negative-results/diagonals/relaxed-density-game.md)).
  A potential over
  27 row features certifies only 12/13 ([driver-density potentials](negative-results/diagonals/driver-density-potential.md)).
  With right cells $1 .. k$ exact and cell $k + 1$ free, the most white cells among $c(0..150)$ is 117 at $k = 1$, where
  the left half alone allows 149; the best free words found gain about 0.80 white cells per step to $T = 3{,}000$, and
  both colors' rates fall with $k$, to 0.66 and 0.68 at $k = 16$ ([the right ladder](findings/diagonals/right-ladder.md)).
  A proof that the white rate stays below 1 at one exact right column would give the single cell a positive lower
  density of black cells; at the first rung it needs a linear cost bound for column $-1$ of the half line beside a cell held white, started from
  one black cell, which a positive density of black cells in its column $-2$ would give
  ([the white rate](negative-results/diagonals/white-rate-ladder.md)). Every configuration white left of a black cell settles to
  the single cell's pairs of left diagonals up to a time shift, by a step and base in Lean
  ([DrivenSkeleton](Rule30Open/Diagonals/DrivenSkeleton.md)) and an induction that holds while each white diagonal is
  followed by a doubling period, which the computation confirms below depth 53,207. Behind a white diagonal with no
  doubling, flipping one cell realizes the complemented class, so from depth 53,208 the settled pairs form a tree of
  classes, 8 branches to depth 250,000, each walking 1.99 to 2.02 cells per depth ([SkeletonTree](Rule30Open/Diagonals/SkeletonTree.md),
  [the skeleton tree](findings/diagonals/skeleton-tree.md)); so over all drivers the slope question is the single cell's
  question of when its left diagonals settle, taken over the branches of that tree, and the forced-word, diagonal and
  window-rank routes stop there ([driven run slopes](negative-results/diagonals/driven-run-slopes.md)).
  In the left-edge frame, Lean ([EternalSkeleton](Rule30Open/Diagonals/EternalSkeleton.md)) proves that every eternal
  Rule 30 history has purely periodic diagonals with period dividing $2^d$ and a past fixed by its present, that every
  row converges to exactly one eternal orbit (its shadow), and that the single cell lies on no eternal orbit. On paper
  ([eternal shadow](findings/diagonals/eternal-shadow.md)), the eternal rows with a black frame cell form a compact set
  on which the step is an isometry whose orbit closures are finite cycles or the 2-adic odometer. An exhaustive
  computation shows the first 22 diagonals form one cycle, the single cell's, and the skeleton-tree results suggest, as
  an inference only, that a second cycle appears at 53,209 diagonals. The center column lies in the transient, so this
  does not reach Problem 2 directly.
  In Lean, conditionally: if the left diagonals $8 \le j \le J$ repeat with period 16 from time $3j/2$, black runs
  starting at $a$ have length at most $3a/13 + 185$ and white blocks reach at most $a/3 + 34$ cells left, for $a$ up to
  about $3J/2$ ([settled runs](findings/diagonals/settled-runs.md), [SettledRuns](Rule30Open/Diagonals/SettledRuns.md)).
  The hypothesis holds for $j < 80{,}000$ up to time $2^{17}$ by computation, with onsets near $4j/3$, and fails past depth 87,866, where the period becomes 32, so as
  stated the theorem reaches only starts below about 143,000, where computation already bounds the runs; with a
  period that grows, [SettledSlope](Rule30Open/Diagonals/SettledSlope.md) proves in Lean that black runs from time
  $a$ have $13 L \le 3a + 130 A + 130 \delta + 260$ if every left diagonal $j \le J + 1$ repeats, with any period,
  from time $\lceil 3j/2 \rceil + \delta$, and adjacent settled diagonals alternate in antiphase at most $A$ times
  ($A$ equal to the period always suffices), for $\lfloor 8a/13 \rfloor \le J$; it also proves the reset bound, so a
  bound on the white runs of the settled diagonals gives slope $15/29$. Computation checks the hypotheses for every
  $j \le 200{,}000$ with $\delta = 0$ and $A = 9$. The slope $3/13$ for every $a$ needs $T_j \le 3j/2 + o(j)$ and
  $A_j = o(j)$ at every depth, which is linear settling with the period freed, and is open.
  The least front walk, which steps down on a black cell of $D_j$ and down-left on a white one (the kit main branch's
  `frontBound`), bounds every onset, and a walk of slope $41/20$ gives black runs of slope $63/185$, in Lean
  ([FrontWalker](Rule30Open/Diagonals/FrontWalker.md)); the walk advances about $2.01$ per depth to depth 200,000, with
  $\delta = 1$ at slope $41/20$, but it reads only the settled parts, and leads through the onset phase, the front
  at the white diagonals and a finite set of pair types stop at the transient or at a law of large numbers for the
  settled side ([linear-settling leads](negative-results/diagonals/linear-settling-leads.md)); a density budget on reset
  gaps, the decay of damage from one flipped cell and a doubling law for the onsets each reduce to the onsets again, and
  the onsets spread like a walk (variance about 2.2 per depth, a heuristic reading)
  ([onset heuristics](negative-results/diagonals/onset-heuristics.md)). The onsets are the left edge of the seed against
  its own translate by the period: the edge moves by a three-case law and passes diagonal $j$ exactly when every
  diagonal up to $j$ repeats, so a depth gain of $2/3$ per step gives slope $3/13$, in Lean
  ([OnsetEdge](Rule30Open/Diagonals/OnsetEdge.md)). To depth 200,000 the edge gains 0.752 per step and moves like the
  damage edge of one flipped cell in random rows (0.756); in a game where the settled cells are fair coins, no transient
  that keeps 4 or more cells right of the edge holds the gain at $2/3$, which is a model and not a bound, because the
  settled side is a fixed word ([onset edge](findings/diagonals/onset-edge.md)). Over every row white left
  of a black cell, a later row of which is again such a row, diagonal $j$ settles by $\lceil 3j/2 \rceil + 5$ for
  $j \le 76$, exactly, with 5 attained at $j = 48$; this seed-uniform bound is conjectured for every $j$ ([seed-uniform
  onsets](findings/diagonals/seed-uniform-onsets.md)), and a sound window abstraction proves it by computation for
  $j \le 1{,}252$ and proves $T_j \le \lceil 8j/5 \rceil$ for every seed and $j \le 87{,}866$ ([seed window
  bounds](findings/diagonals/seed-window-bounds.md)); no finite certificate gives it for every $j$, since a bounded
  potential would bound the one-step jump, which is one plus the longest white run of a settled diagonal and reaches 24
  by depth 200,000 ([finite certificates](negative-results/diagonals/seed-finite-certificate.md)). A potential that grows
  with the white runs does not help: the window bounds grow linearly faster than $3j/2$ while the largest white run
  stays at 15, a certificate that knows only the white runs needs slope $7/3$, and the step carries a white run to the
  diagonals before it without shortening it ([RunTransfer](Rule30Open/Diagonals/RunTransfer.md)), so it bounds the runs
  only by the period ([white-run potential](negative-results/diagonals/white-run-potential.md)). To depth 200,000 the
  settled words look like fair words of their period and the largest white run stays below $\log_2 j + 6$ ([settled
  words](findings/diagonals/settled-words.md)), so a logarithmic bound on it is a conjecture. The periods grow only at
  doublings, and the gap from a doubling to period $2p$ to the next white diagonal is at least $m(p)$, with
  $m(1), \dots, m(4) = 5, 21, 56, 88$ in Lean and $m(p)$ computed to $p = 16$ (414,989 there); diagonal $j + 4$ is
  eventually white exactly when diagonal $j$ is eventually the AND of the next two
  ([DoublingGaps](Rule30Open/Diagonals/DoublingGaps.md)). A shift of finite type that contains the start words gives
  $m(p) > 49$ for every $p$ but 1, 2 and 5; at odd gaps the sink condition is a shift register, which bounds the
  period, but at every even gap it has full degree and is permutive in no cell, so a bound that grows with $p$, which
  would give periods $O(\log j)$, is open ([doubling gaps](findings/diagonals/doubling-gaps.md)). Over every pair word of period $P \le 16$ the least front walk
  has largest cycle mean at most $5/2$ and an excess over slope $5/2$ between $4P$ and $5.6P$ for $P$ from 10 to 16
  ([walk eigenvalue](findings/diagonals/walk-eigenvalue.md)); no potential that reads the white run ahead and a window
  of at most three cells holding the phase or ending just before it proves this at the periods 5 to 10 ([local walk
  potentials](negative-results/diagonals/local-walk-potential.md)). And [PrefixWalk](Rule30Open/Diagonals/PrefixWalk.md) proves the
  rule that makes the search exact, but induction through later rows, subadditivity over seeds and a fixed delay behind
  the single cell all stop, the first at slope 2 ([seed-uniform induction](negative-results/diagonals/seed-uniform-induction.md)).
  A strip of fixed depth gains nothing on the slope $3/5$ ([fixed-depth
  strips](negative-results/diagonals/fixed-depth-strips.md)). *Assessment:* going below linear needs a statement about
  the chaotic left half near the center, here a linear bound on when the left diagonals settle, with a period that may
  grow; and even a logarithmic bound gives no positive density.
- **Density in rows and strips.** *Proved in Lean for white cells; open for black cells.*
  [RowWhiteDensity](Rule30Open/Foundations/RowWhiteDensity.md) proves in Lean that the single cell's triangle of rows
  0 to $n - 1$ has at least $2(n - 1)(n - 2)/5$ white cells, from $2B(s + 1) \le 3W(s) + 6$ for consecutive rows, and
  that every $J$-column strip of every orbit is at least $(2J - 2)/(5J)$ white; the orbit of $(11001)^\infty$ shows
  that no count valid for every row with bounded boundary terms gives more than 2/5 (a paper consequence; it says
  nothing about the single cell's own density). In every orbit, three adjacent columns have lower white density at
  least 1/3, attained by the fixed point $(10)^\infty$, and two adjacent columns at least 5/18 (Lean,
  [PairWhiteDensity](Rule30Open/Foundations/PairWhiteDensity.md)), so a pair or triple of columns containing the
  center column is at least 5/18 or 1/3 white for the single cell. In every orbit a strip of $J \ge 5$ adjacent
  columns has at least $2J(n - 1)/5$ white cells in its first $n$ rows (Lean,
  [StripWhiteDensity](Rule30Open/Foundations/StripWhiteDensity.md), from widths 5 to 9 by splitting a wider strip),
  and the orbit of $(11001)^\infty$ attains 2/5 for every $J$ (Lean,
  [StripWhiteSharp](Rule30Open/Foundations/StripWhiteSharp.md)). The sharp
  lower white densities of $J$ adjacent columns over all orbits are: $J = 1$: 0; $J = 2$: open, in $[5/18, 3/10]$;
  $J = 3$: 1/3; $J = 4$: open, in $[11/28, 2/5]$; $J \ge 5$: 2/5, every end in Lean
  ([PairThreeTenths](Rule30Open/Foundations/PairThreeTenths.md),
  [QuadWhiteDensity](Rule30Open/Foundations/QuadWhiteDensity.md)). So a block of at least five columns around the
  center column is at least 2/5 white for the single cell, and no argument valid for every orbit gives more. Two
  columns reach 5/18 exactly when some orbit reads the core pair $x = 011111111$, $y = 110101010$ in two adjacent
  columns at all times, and are otherwise at least $5/18 + 1/(72 L^*)$ white, with $L^*$ the longest run of times at
  which any orbit reads it (on paper, from [PairStability](Rule30Open/Foundations/PairStability.md) in Lean); the
  columns right of such a pair do not all repeat with one common period (in Lean,
  [PairNoPeriodicExtension](Rule30Open/Foundations/PairNoPeriodicExtension.md)), and the minimum cycle mean with free
  right inputs stays 5/18 for up to 157 remembered columns (computed, with the strips that give it checked in
  [PairLongExtensions](Rule30Open/Foundations/PairLongExtensions.md); [two-column white
  density](findings/foundations/two-column-white-density.md), [the strip density
  conjecture](findings/foundations/strip-density-conjecture.md)). The center column alone has no such bound from any
  argument valid
  for every orbit. On every eternal orbit of the left-edge frame, the single cell's shadow included, at least
  $(2J - 4)/5$ of the first $J$ left diagonals are white on average over a period, and along the single cell's own
  orbit the same holds over any time window up to a boundary term of $2J/5$ (Lean,
  [SkeletonWhiteDensity](Rule30Open/Diagonals/SkeletonWhiteDensity.md)); the settled words are about half white
  (computed: 0.5002 at period 16, depths 400 to 53,200). On the right edge, every code and its image satisfy
  $3W + 2W' \ge 2J - 2$ on their first $J$ bits, so at least $(2J - 2)/5$ of the single cell's first $J$ right
  diagonals are white on average over a period (Lean, [RightEdgeDensity](Rule30Open/Frames/RightEdgeDensity.md)); over one
  period of the first $N + 1$ right diagonals the doubling diagonals force black density at least
  $(2 + e_N)/(2(N + 1))$, with $e_N$ the period exponent (Lean, [RightEdgeBlack](Rule30Open/Frames/RightEdgeBlack.md)),
  so this route gives a positive black density on the right-edge strip exactly when the period exponents grow
  linearly, $e_N \ge cN$, which is open (the kit's bound gives only about $\log_2 N$). Black density stays open: a paper bound
  $A(n) \ge 2n^2/(M_n + 3)$ reduces it to bounding the longest black run $M_n$ of the rows, for which no bound is known
  ([black density from row runs](negative-results/structure/black-density-from-row-runs.md)). On the regular side the
  left step, read in depth, gives an exact weight identity for three consecutive settled words but no density bound
  uniform in the period: for every $K \le 8$ there are windows of $K$ consecutive words that obey the step with weight
  bounded at every period $P \ge 5$ (larger $K$ not checked), while the single cell's period-16 words at depths 400 to
  53,200 (computed) keep at least 9 of every 48 cells black on three consecutive diagonals ([depth
  register](negative-results/diagonals/depth-register-density.md)). For telescoping certificates of range $k \le 6$ on
  the left-edge frame, the best provable black count on diagonals $0..J-1$ levels off near 3.9 to 26.5 for $J$ up to
  48 to 160 (computed, floating point); for range 1 its supremum over $J$ is $(65 - \sqrt 5)/16$ exactly, and the
  values are not bounded uniformly in the range (on paper). So a black-density proof there likely needs nonlocal input
  or a range that grows with $J$ (a heuristic reading; [edge
  pseudo-measures](negative-results/diagonals/edge-pseudo-measures.md)).
- **Transfer between columns.** *Proved in Lean, weak.* Left permutivity bounds the black cells of column $i - 1$
  by those of columns $i$ (twice) and $i + 1$, and likewise by their white cells, so upper densities satisfy
  $\bar d_{i-1} \le 2 \bar d_i + \bar d_{i+1}$, and rightward $\bar d_{i+1} \le \bar d_{i-1} + \bar d_i$
  ([ColumnTransfer](Rule30Open/Columns/ColumnTransfer.md)). This gives no
  positive density for the center: it moves a density bound left, never onto the center from nothing.
- **Statistics.** *No signal.* The column passes every randomness and compression test tried
  ([randomness tests](negative-results/statistics/randomness-tests.md), [compression](negative-results/statistics/compression.md)).
  Space-time patches of the single cell's chaotic region match the invariant measure under exact tests, and no
  linear or learned projection (PCA, classifiers, an autoencoder, t-SNE) tells them from a random row
  ([patch projections](negative-results/statistics/patch-projections.md)), nor does persistent homology tell its
  windows from those of random rows ([persistent homology](negative-results/statistics/persistent-homology.md)). The
  single cell's pattern has no periodic domain of spatial period at most 16 to row 8,191, so a route through ether walls
  needs the walls to come from the hypothesis ([pattern domains](negative-results/structure/pattern-domains.md)).

## Problem 3: does computing the $n$th cell take effort of order $n$?

- **An upper bound.** *Proved in Lean.* A one-tape machine in the kit's exact model computes $c(n)$ from the binary
  digits of $n$ in exactly $2n^2 + 2n\ell + 7n + 3\ell + 6$ steps, $\ell$ the number of digits, hence within
  $6(n + 1)^2$ ([the quadratic-time machine](Rule30Open/Complexity/QuadraticTime.md)). So the formal Problem 3
  quantifies over a nonempty class of machines and asks whether the exponent 2 of one-tape time can fall to 1.
- **A lower bound.** *Closed with present methods.* It is an exponential lower bound for one explicit function in
  exponential time ([the barrier](negative-results/complexity/problem-three-barrier.md)). Hypotheses about
  satisfiability, settled or not, do not reach it ([the hardness hypotheses](negative-results/complexity/hardness-hypotheses.md)),
  nor does probabilistic checking, and a circuit form of it would give $\mathrm{P} = \mathrm{BPP}$
  ([probabilistic checking](negative-results/complexity/probabilistic-checking.md)). The route the barrier names, a
  reduction from a problem hard for exponential time, would itself make $c$ constant on infinite sets of times
  decidable in polynomial time, one for each color, which a fair-coin hypothesis that implies all three problems forbids
  ([the reduction route](negative-results/complexity/reduction-route.md)). Problem 3 implies Problem 1,
  proved in the kit's equivalent forms, so an affirmative answer to Problem 3 needs everything Problem 1 needs.
  On unary input the kit's Problem 3 lies between two statements about the one-tape time of $\{1^n : c(n) = 1\}$
  that differ only in $O$ against $o$ at $n \log n$: the upper one is, through exact converters, the binary statement
  for time $O(n \log n)$, and the lower one is Problem 1 ([the unary sandwich](findings/complexity/unary-sandwich.md)).
  Both converters, their exact step counts, $U_O \iff B_O$ and "no unary decider in time $O(n \log n)$ implies the
  kit's `Problem3`" are theorems in core Lean ([UnaryConverter](Rule30Open/Complexity/UnaryConverter.md)).
- **The cone as a Boolean function.** *Computed, with a proof.* An alternating left half fixes the center cell for
  every right half once $t \ge 8$ or 9, so the $2^t$ left halves give at most $2^t - 2$ functions of the right half;
  reading the row from the right gives far fewer subfunctions at $t \le 10$. No lower bound follows
  ([cone screening](findings/complexity/cone-screening.md)).
- **A space lower bound.** *Open, as hard.* By Paterson's theorem the kit's Problem 3 follows if the center column needs
  space larger than order $\sqrt{n}$, and by the kit Problem 1 follows if it needs any space that grows; tree evaluation
  on the kit's block tree computes it in space $O(\sqrt{n \log n})$, with the final bound of Cook and Mertz, as
  Sibgatullin and Williams (2026, unrefereed) do for any automaton of one dimension ([the space
  ladder](findings/complexity/space-ladder.md), [the thresholds](findings/complexity/space-thresholds.md)). So a lower
  bound through Paterson's theorem has room of a factor $\sqrt{\log n}$ only, and for multitape time $o(n)$ none.
  *Assessment:* a reformulation, and likely a closed one: if tree evaluation runs in space $O(h + b)$ on these trees,
  which Cook and Mertz miss by a factor $\log b$ on the height term, the center column takes space $O(\sqrt{n})$ and the
  threshold is out of reach. The claimed one-tape simulation in space $T^{2/5}$ (OpenAI's family 137, unrefereed) would
  lower the threshold to $n^{2/5}$ up to logarithms.
- **A shortcut.** *No signal.* Automata, linear recurrences, learned predictors and exact structure searches find none
  ([the complexity category](CATALOG.md#complexity), [learned models](CATALOG.md#learned-models)). Rule 30's
  $k$-block operation is never a quasigroup in the staggered block encoding, so Moore's quasigroup theorems do not apply
  there, and its multiplication monoid is solvable for every $k$ (proved on paper; its units are the level-$k$ image of
  the kit's automaton group 2369). The simple divisors of the monoid do not track prediction cost: Rule 30 shares $C_2$
  and $C_3$ with the linear Rule 150 and the P-complete Rule 110 on the computed range ($k \le 4$ for Rule 30, $k \le 5$ for the others), while
  Rule 90 has only $C_2$ for $k \le 5$ ([block algebra](negative-results/complexity/block-algebra-solvability.md)).
- **Restricted models.** *Open.* No automaton with fewer than 131,070 states computes the column from the digits of $t$
  on the range searched ([automaton bounds](negative-results/complexity/automaton-lower-bounds.md)), the column's series
  satisfies no Mahler equation over GF(2)(x) of small size, the column as a 2-adic or real number is a root of no integer
  polynomial of degree at most 8 with small coefficients, and the GF(2) cut ranks of the cone show nothing that rules of
  the same form lack ([hidden algebra](negative-results/structure/hidden-algebra.md)). In a model that reads the digits of
  both the diagonal $j$ and the time $t$, periodicity of the column does not help: a 2-automatic array of two indices
  with eventually periodic rows has row periods $O(j)$, so Rule 30's array of right diagonals is not 2-automatic if the
  right-edge cycle length $L_n$ grows faster than linearly, while Rule 90's is 2-automatic, in Lean
  ([TwoIndex](Rule30Open/Complexity/TwoIndex.md)). $L_n$ doubles at 36 of the levels $n \le 84$ and reaches $2^{36}$,
  and two exact parities decide whether a stall of the period lasts one diagonal or two, after which each doubling is
  the parity of a half-period difference ([right-edge cycles](findings/complexity/right-edge-cycles.md)); every route
  tried toward $L_n / n$ unbounded (bit filling, the two edges, counting on the restart, weight parities,
  renormalization) stops at a parity over the middle of a period, and the 2-adic seeds $\pm 1/3$ and Rule 150 bar any
  argument without both the light cone and the product term ([the routes](negative-results/complexity/right-edge-cycle-routes.md));
  the transducers of the powers of the right-edge step
  grow at every squaring for $k \le 4$ ([automaton-group sections](negative-results/complexity/automaton-group-sections.md)).
  Apart from 0 and the shifted rain pair $2^m(\pm 1/3)$, the right-edge map $\Phi(y) = y$ xor ($2y$ or $4y$) has no
  2-adic periodic point of period not divisible by 256: a column-graph reduction plus an exact computation for
  $L \le 128$, with period 4 in Lean ([EdgePeriodFour](Rule30Open/Frames/EdgePeriodFour.md), [edge periodic
  points](findings/frames/edge-periodic-points.md)). Every periodic point has a power-of-two least period, and an odd
  period forces the white row, in Lean on the kit's own map ([EdgeOddPeriods](Rule30Open/Frames/EdgeOddPeriods.md)).
  For every period $L$ not divisible by 32, the only edge codes with a black edge cell that return after $L$ steps are
  the two rain codes, and only for even $L$, in Lean on the kit's own map ([EdgePeriods](Rule30Open/Frames/EdgePeriods.md),
  from [EdgePeriodEight](Rule30Open/Frames/EdgePeriodEight.md) and
  [EdgePeriodSixteen](Rule30Open/Frames/EdgePeriodSixteen.md)); in row language, a row white right of some cell that
  comes back moved at the speed of light after $L$ steps, 32 not dividing $L$, is white or one of the two rain rows
  ending at its rightmost black cell, with `evolve` ([LightReturnRows](Rule30Open/Frames/LightReturnRows.md),
  [LightReturnClassified](Rule30Open/Frames/LightReturnClassified.md)). Every edge code with bit 0 black is a rain
  code or reaches a branch state, where an alternating column is followed by an equal one, in Lean with no
  periodicity assumed ([EdgeTree](Rule30Open/Frames/EdgeTree.md)); a checker for the branch tree is proved sound for
  every period, and its kernel evaluation at period 32 shows that the only codes of period 32 with a black edge cell
  are the rain codes, so a row white right of a black cell that comes back moved at the speed of light after $L$ steps,
  64 not dividing $L$, is a rain row, in Lean
  ([EdgeTreeCheck](Rule30Open/Frames/EdgeTreeCheck.md)). The same checker on 64-bit masks, proved sound for every
  power-of-two period, extends this to period 64 and to every $L$ not divisible by 128, in Lean
  ([EdgeTreeMask](Rule30Open/Frames/EdgeTreeMask.md)). Rotating a code in time maps the branch tree to itself, and a
  walk of one subtree per orbit, 1,121,550 nodes of the 71,690,879 at period 128, checked by the kernel in chunks,
  extends it to period 128 and to every $L$ not divisible by 256, in Lean
  ([EdgeTreeOrbit](Rule30Open/Frames/EdgeTreeOrbit.md)). On paper, for every even $L$, every periodic point other than 0
  and $2^m(\pm 1/3)$ passes through one branch state $(P, P)$, up to rotation, so the classification at period $L$ is
  equivalent to the finiteness of one tree $T_L$, and the tree for $L/2$ embeds in it with two antiperiodic children
  on each leaf; $T_L$ is finite for $L \le 128$ with depths 0, 1, 3, 4, 14, 103, 2032 (computed)
  ([light-return words](findings/frames/light-return-words.md)). Proving it for every $L = 2^k$ stays open: the full
  column graph has many live states (99 at $L = 4$, 13,875 at $L = 8$), so any proof must use the white right half
  ([edge periodic classification](negative-results/frames/edge-periodic-classification.md)).
  The escape depth from the rain pair is $T_k = 0, 1, 3, 4, 14, 103, 2032$ for $k \le 7$, so the seed-uniform bound
  $J_k \le T_k + 2$ is loose from $k = 5$ on and is a dead end for $L_n / n$ ([seed-uniform escape
  depth](negative-results/complexity/seed-uniform-escape-depth.md)). Whether the rain pair is the only periodic point
  at every period is open (conjecture).
  In parity models the center is separated from the linear rules for every $t$, in Lean: a function of odd weight has
  Walsh coefficients 2 mod 4 and an XOR lift that is its own inverse over GF(2), so with the kit's top monomial $c_t$ has
  at least $2^{2t-1}$ nonzero Walsh coefficients and its XOR lift has GF(2) rank $2^{2t-1}$, where Rules 90 and 150 have
  one; the bounds are linear in the cone, and Rule 120 behaves the same, so nothing follows for the single seed
  ([ParityLift](Rule30Open/Complexity/ParityLift.md)). Across a left cut the GF(2) rank of the cone after $a$ cells is
  $2 + \lfloor 2^a/3 \rfloor$ for every $a \le t - 3$ and $t \le 14$, as for Rule 45; windows of fixed width have rank 1
  at $t = 2^j$ (Lean), so an all-$t$ bound needs cells at distance $\log_2 t$ from the cut ([the left-cut
  rank](findings/complexity/left-cut-rank.md), [LeftCutRank](Rule30Open/Complexity/LeftCutRank.md)); that rank is not
  $2 + \lfloor 2^a/3 \rfloor$ for every $t$: the completion acts on the left cells only through a word of
  $T = t - \lceil a/2 \rceil + 1$ letters that avoids six two-letter patterns, at most $2P_{T+1}$ words (Pell numbers)
  and $O(1.83^T)$ by computation, so the rank is at most that number, and at $a = t - 3$ it falls below
  $2 + \lfloor 2^{t-3}/3 \rfloor$ from $t = 15$ on (computed) and for every $t \ge 24$ (Lean)
  ([LetterWords](Rule30Open/Complexity/LetterWords.md), [the rank
  ceiling](negative-results/complexity/left-cut-rank-ceiling.md)). *Assessment:* a
  lower bound in a restricted model is within reach only for finite ranges; an asymptotic one, even "the column is not
  automatic", needs structure of $c(n)$ as a function of the digits of $n$, which nothing here provides. Crossing
  sequences, the kit's method for one tape, give at most time of order $(\log n)^2$ for any function, and for $c$ only
  under a spectral hypothesis on its digit matrices that already implies Problem 1; every lower bound for finite
  automata with a bounded number of passes is a proof that $c$ is not 2-automatic ([crossing
  sequences](negative-results/complexity/one-tape-crossing.md)).
  In models that read the digits of $n$, a lower bound that exceeds the cost of reading them by an unbounded amount
  implies Problem 1; unbounded one-tape time is equivalent to excluding every eventual period $2^a$. What the kit's
  `Rule30Problem3Bounds` (main branch) excludes for $k \le 13$, the window bound of
  [WideWindow](Rule30Open/Columns/WideWindow.md) for $k \le 17$ (in Lean here, through
  [PairReading](Rule30Open/Complexity/PairReading.md)), a kernel run of the past light cone of $c(393{,}216)$ for
  $k = 18$ (in Lean here, [CenterRung18](Rule30Open/Complexity/CenterRung18.md), on the step laws of
  [PackedCone](Rule30Open/Complexity/PackedCone.md)), and a computation here for $k \le 23$, is the period $2^k$ from
  time $2^{k-1}$, the rung at level $k$ (time above $k$ on infinitely many inputs), not every eventual period $2^k$; and
  $T(n) \ge \lfloor \log_2 n \rfloor + 2$ holds for $n < 2^{19}$, by computation. For two columns read as one sequence,
  and for every single column but at most one, Jen's theorem gives that rung at every scale, in Lean (the same module).
  Over GF(2) the binomial transform $\gamma(n) = \sum_{t \subseteq n} c(t)$, the column's normal form in the digits of
  $n$, exchanges a period $2^a$ from $2^m$ with a period $2^m$ from $2^a$ at the same least witness and keeps eventual
  periodicity, so this rung and Problem 1 are the same statements for $\gamma$, in Lean
  ([BinomialDuality](Rule30Open/Complexity/BinomialDuality.md)); odd periods are not exchanged, and $\gamma$ passes
  the same statistical tests as $c$ (a heuristic: 524,041 of its first $2^{20}$ values are 1, by
  `computations/binomial_duality.py`), so the duality moves the question without easing it. Applied in time to every
  column of the space-time diagram, the transform turns Rule 30 into Rule 90 plus an OR-convolution, for every starting
  row, and swaps Rules 150 and 90. It keeps left permutivity, the light cone with its black edges for finite rows, and
  Jen's theorem for rows with a leftmost black cell. So the kit's barrier for left-permutive rules holds for $\gamma$
  too, and the eventual constancy of $\gamma$, the case the kit settles for $c$, is open
  ([GammaDomain](Rule30Open/Complexity/GammaDomain.md), [the transformed
  barrier](negative-results/complexity/gamma-domain-barrier.md)). Two bounds hold for every $n$, a strip of width at
  least $(n - 1)/2$ and certificates of at least about $n^2/8$ cells, but Rule 90, whose column is white, meets both, so
  they bound the model and not $c$ ([restricted models](negative-results/complexity/restricted-models.md)). For a row
  given as input, a decision tree for the center cell after $t$ steps reads at least $2t$ cells (a Lean reduction joined
  on paper to the kit's degree theorem) and all $2t + 1$ for $t \le 22$ by computation, where Rule 90 needs only
  $2^{\mathrm{popcount}(t)}$; this bound is linear and says nothing about the single seed
  ([QueryDepth](Rule30Open/Complexity/QueryDepth.md)); certificates, sensitivity and fixed answers cannot pass $2t$,
  since no row is sensitive to all three rightmost cells of the cone, in Lean ([RightCorner](Rule30Open/Complexity/RightCorner.md),
  [query-depth routes](negative-results/complexity/query-depth-routes.md)); the center sees the two rightmost cone cells
  only through their OR, in Lean, so an adversary must answer the first of them white, and $2t + 1$ for every $t$ is
  equivalent to one function $G_t$ of $2t - 1$ cells needing all its cells; self-similar restrictions, restricted top
  coefficients and congruences stop ([CornerOr](Rule30Open/Complexity/CornerOr.md), [adversary
  routes](negative-results/complexity/query-adversary-routes.md)); the derivative along $x_{-t+1}$ is $t$ plus the parity
  of a diagonal that ends in a copy of $c_{t-1}$, and the right corner repeats once as an AND after $x_{t-3}$ is black, in
  Lean, but the adversaries for trees that read $x_{-t+1}$ last and earlier do not combine ($t \le 9$), gates stop after
  one level ($t \le 12$), and every linear measure is a multiple of $\mu$ ([SecondCells](Rule30Open/Complexity/SecondCells.md),
  [evasiveness routes](negative-results/complexity/query-evasive-routes.md)). The fewest cells of a partial row that fix
  the center always include $x_{-t}$, and $t - 1$ suffice for every $t \ge 9$ (the alternating stripe on $-t..-2$ with
  $x_{-1}$ free), in Lean; $t - 1$ is the least for $9 \le t \le 15$ by an exhaustive search
  ([MinCertificate](Rule30Open/Complexity/MinCertificate.md), [routing lemma](negative-results/complexity/min-certificate-routing.md)),
  but not beyond: the stripe absorbs two cells beside its black end every nine steps, so
  $m(t) \le t - 2\lfloor t/9 \rfloor + 2$ for every $t \ge 9$ and $m(t) \le t - 2$ for $t \ge 18$, in Lean, and
  $m(16) = 13$ by computation ([StripeGrowth](Rule30Open/Complexity/StripeGrowth.md)). Every constant subcube meets each
  comb of cells $-t+1, -t+3, \dots, -t+2j+1, -t+2j+2$ for which $\binom{t}{j+1}$ is odd, in Lean
  ([CertificateLower](Rule30Open/Complexity/CertificateLower.md)); an all-$t$ lower bound stops at two cells from the
  algebra and at an unproved window lemma that would give about $t/6$
  ([certificate lower bounds](negative-results/complexity/certificate-lower-routes.md)). As a function of the digits of $n$, $c$
  has the algebraic normal form, the parity correlations and the mod-3 correlations of a random function for digit
  lengths up to 20 ([index spectrum](negative-results/complexity/index-function-spectrum.md)), and one step on a ring of
  $W$ cells loses fewer than $0.85^W$ bits, less than Rule 90's 1 or 2, so erased information gives no lower bound
  ([ring images](findings/structure/ring-images.md), [ring loss](negative-results/complexity/ring-information-loss.md));
  the count of rows one step misses, $(p_W + 1)/2 - [3 \mid W]$, is in Lean for every $W$, through the traces of
  transfer matrices of pairs and triples of preimages, and gives the kit's Garden-of-Eden count `numWithPreds 0` a closed
  form ([RingImages](Rule30Open/Complexity/RingImages.md)).

## Next steps

In order of the assessment above.

1. **Attraction for period four.** The Lean classes so far are halves of at most fourteen cells, a white gap after the
   sixth, the tenth, the twelfth or the fourteenth cell, at most two black cells among the first $G$, the aligned ether
   cut anywhere with at most six cells after it, and every half whose column 17, 15 or 14 reads one fixed sequence
   ([LockWord](Rule30Open/Columns/LockWord.md)). Next: the shift lemma of
   [EtherPrefix](Rule30Open/Columns/EtherPrefix.md) applies to any half whose column 1 stays the ether's until it
   enters, so ether prefixes in front of the census halves, or of longer tails, need only base checks; three black cells
   by [SparseRight](Rule30Open/Columns/SparseRight.md)'s route need 32,219 to 476,314 kernel checks per word and phase;
   halves of 16 cells by [FourteenCells](Rule30Open/Columns/FourteenCells.md)'s route would take about four times its
   twelve minutes of kernel time and a data file of about 4 MB; and the slowest halves, which are rare and which local
   and beam searches do not find ([the slow-half searches](negative-results/columns/slow-half-search.md)). For
   `SkelLock`, the cores of [periodic free bits](findings/columns/periodic-free-bits.md) rule out every nonzero word of
   period up to 18 as the eventual period of the free bits, and stop at $101\,0^{16}$, whose core still grows at 82
   cells; a bound on the cores of such sparse words would carry them further. [Crossing the
   ether](negative-results/columns/ether-crossing.md) shows that a layer of up to 52 cells of the aligned ether is not
   enough, so an argument for `SkelLock` or for attraction has to produce the wall or show that the fronts through the
   ether stop. *Assessment:* each class is thin; a proof for every finite half needs an argument that the chaotic part
   near the center delivers a wall, which none of these gives.
2. **Block exclusions.** Where the route stands is in [Problem 1](#problem-1-is-the-center-column-eventually-periodic)
   above, in [the coverage](findings/columns/coverage.md) and in [what
   failed](negative-results/columns/missed-traps.md): the game at up to 14 cells excludes 1,400 blocks of periods up to
   21 in Lean, and more at 15 or 16 cells ([BitBlocksLocal](Rule30Open/Columns/BitBlocksLocal.md)), blocks
   with nine 1s in a row have a uniform argument ([WallSets](Rule30Open/Columns/WallSets.md)), and a quarter to three
   tenths of each of periods 12 to 15 come down to entry into one of the block's traps. Next, in order:
   - *Hypotheses that no further trap refutes.* Two traps of one block apart from each other refute entry into each
     alone, and the chains of seeds keep giving traps: $001$ has four pairwise apart
     ([Traps001](Rule30Open/Columns/Traps001.md)), and 48 natural traps that pass the test of reach are missed by a
     wider carried trap of their block ([ApartTraps](Rule30Open/Columns/ApartTraps.md)), as are the only trap of
     $01111$ and two more, by locks of seeds with long runs of 1s carried hundreds of cells ([what
     failed](negative-results/columns/missed-traps.md)). The reduction of a block is entry into some trap of the block
     (`WTrap.AbsorptionAny`); search the chains of more seeds, of every multiple of the block's period, for traps apart
     from all known ones, which show how far a fixed list falls short.
   - *Wider tests of reach.* The test in games of 23 and 24 cells for every hypothesis that passes at 22, which only
     refutes more; the kit's family and `t001` pass at 26 ([reach of the kit's
     conjectures](findings/columns/kit-absorption-reach.md)).
   - *Lean refutations.* The refutations not yet checked, by `not_absorption` and `not_absorption_wide` of
     [MissedTraps](Rule30Open/Columns/MissedTraps.md), by `not_absorption_back` and `not_absorption_fwd` of
     [ReachRefuted](Rule30Open/Columns/ReachRefuted.md), or by `not_absorption_some_fwd` of
     [Traps001](Rule30Open/Columns/Traps001.md), as the size of each certificate allows the kernel.
   - *Hypotheses that can hold.* For the blocks whose traps all fail, traps built so that every window of the widest
     game tested can reach them: the natural traps of the scans
     ([NaturalTrapsWalls](Rule30Open/Columns/NaturalTrapsWalls.md)), the walls that the few windows missing a carried
     trap settle into ([WideWalls](Rule30Open/Columns/WideWalls.md)), sets of several traps
     ([TrapSets](Rule30Open/Columns/TrapSets.md)), narrower traps that hold a wider one, as `n111` holds `trap001b` for
     $001$ ([NarrowTrap001](Rule30Open/Columns/NarrowTrap001.md)), and the kit's `Lock`, the weakest hypothesis of the
     kind ([the kit's pull
     requests](literature/kit-pull-requests.md#least-periods-four-and-three-traps-for-the-right-half)). The
     block's own locked windows of 20 or 22 cells give traps that pass both tests to 14 blocks of periods 11 and 13
     ([own locks](findings/columns/own-locks.md)); next, the apartness check for the nine blocks not yet compared
     (`census_apart`), the module `Rule30Open.Columns.WideCensus` from `lean_wide_census`, counting the blocks in
     `coverage.py`, the 22-cell traps of $0010011110101$, and the census at periods 14 and 15, where it already finds
     blocks with locks every window can reach.
   - *Period 16.* Traps from the three backgrounds with walls at period 16, of 216, 325 and 2,032 cells, whose chains
     hold 1,365 of the 4,080 blocks, and wider windows for the backgrounds without walls of 16 cells.
   - *Classes of halves.* For the walls with Lean classes of entering halves ([TenGap](Rule30Open/Columns/TenGap.md),
     [WallGaps](Rule30Open/Columns/WallGaps.md), [NineWhite](Rule30Open/Columns/NineWhite.md)), wider classes, such as
     every half of twelve cells as [FourteenCells](Rule30Open/Columns/FourteenCells.md) does for period four, and a word
     of the column beyond that brings every window in, as [LockWord](Rule30Open/Columns/LockWord.md) does. Truncated
     backgrounds are not such a class. Beside the aligned columns of the walls $0000010001$, $000110110011$ and
     $00011100101011$ the background's own half is a state of the carried trap at every label, so every half that
     begins with it is excluded at step 0 ([BackgroundPrefix](Rule30Open/Columns/BackgroundPrefix.md)). For the walls
     whose chains reach their background after a transient, the wall carried farther along the background is a trap
     apart from the module's, which refutes 107 traps in Lean, 41 of them refuted nowhere else
     ([BackgroundSiblings](Rule30Open/Columns/BackgroundSiblings.md), [what failed](negative-results/columns/background-truncations.md)).
   - *Steering.* Steering at wider windows and longer periods ([steerable locks](findings/columns/steerable-locks.md)),
     the one tool here that reaches blocks without long runs, though only to a condition on a farther column.
   - *Periods 5, 6 and 7.* Traps that the coin of `coin_entry` enters readily ([trap
     entry](negative-results/columns/trap-entry.md)); for $001011$, whose four known traps share their first 22 cells
     and fail in the game of 22 cells, a trap that does not begin with those columns, which has to be wider than 22
     cells ([what failed](negative-results/columns/missed-traps.md)).
   - *The left half.* For the blocks no trap reaches, one statement per block
     ([LeftLatch](Rule30Open/Columns/LeftLatch.md)), which no small half meets
     ([every block](findings/columns/left-half-every-block.md)), nor, at the periods 3, 5, 6, 7 and 9, any half with at
     most 6 black cells in Lean ([FewBlackLatchBlocks](Rule30Open/Columns/FewBlackLatchBlocks.md)) or 16 by computation,
     the trees growing by a factor near 1.7 per black cell; beside the white half every word of primitive length up to
     26 with a black letter fails a black-phase check within 63 steps, a finite computation per length that wants a
     Lean proof ([white-start checks](findings/columns/white-start-checks.md)).
   - *Western phases.* Strips of 13 to 31 cells separate the phases of the four necklaces of period 11 to 16 that
     strips of 12 cells leave at depth 63, at depths 59 to 227, while at depth 19 no strip does
     ([western phase classes](findings/columns/western-phase-classes.md)), and
     [NoSharedReadings](Rule30Open/Columns/NoSharedReadings.md) excludes for them the kind of witness the kit builds
     for 101010100. Of periods 17 to 20 only 1011000111111100000 keeps $d = 1$ at the widths tried, 24 cells at depth
     600; a wider strip, or a witness whose rows agree left of column 0 at date 0 only, would settle it. A Lean form of
     the separations at 13 cells needs a checker that runs the test one pair of phases at a time, with sets of
     $2^{13}$ states and at most two western words per step, and soundness lemmas for two phases, since the kit's
     (`scan_ok`, `recover_ok`, `covers`, `separate`) are private; the ones at 28 and 31 cells, with sets of $2^{28}$
     and $2^{31}$ states, are beyond a kernel check. A Lean form of the divisors of periods 9 to 16 needs a wider row
     format than the kit's table and 8,371 more kernel checks. The separations use returns of western words of 53 to
     227 cells, a stronger hypothesis than the kit's 19-cell `CoprimeReturns`. Returns after $l \ge 2$ steps have
     exactly $4^l$ segments ([WesternReturns](Rule30Open/Columns/WesternReturns.md)); which of them occur on the
     single seed's orbit is not examined.
   - *The game at 16 cells for periods 19 to 21.* The surveys of these periods stop at 14 cells, and at 16 cells the
     game also excludes $1\,0^8\,1\,0^{10}$ and $1\,0^4\,1\,0^{15}$
     ([BitBlocksLocal](Rule30Open/Columns/BitBlocksLocal.md)). A survey at 16 cells, as [the class
     blocks](findings/columns/class-blocks.md) ran for periods 13 to 18, would list the rest, and `localCheck` of
     [LocalPhases](Rule30Open/Columns/LocalPhases.md) checks a block that needs many images one phase at a time, on
     tables of one block.
   - *Few 1s or 0s in a period.* [SparseRemaining](Rule30Open/Columns/SparseRemaining.md) leaves 71 blocks for 1s and
     54 for 0s. The game with cyclic classes excludes four of the 71 at 15 to 21 cells ([the remaining sparse
     blocks](findings/columns/sparse-remaining.md)), and they need a Lean certificate: `localCheck` of
     [LocalPhases](Rule30Open/Columns/LocalPhases.md) passes 3.5 GB at single phases of two of them, and the
     certificate of [ClassGame](Rule30Open/Columns/ClassGame.md), with labels modulo the cyclic period, is untried on
     them. A checker whose kernel cost is linear in its certificate is also untried: the C program would supply, for
     each phase, a set of nodes closed under that phase's move, in chunks small enough for the kernel, and one theorem
     per chunk would check closure, with soundness proved against the game semantics of `LocalPhases.play_reachAt`.
     The other 121 stay open at 19 cells, and the five tried at 20 cells stay open there, so they need an argument
     beyond the game, the wall sets and the run tests of the kit's main branch. The gap check gives no bound below 28
     for 1s at 12 cells and four or five levels, and none below 24 for 0s at 7 to 11 cells and one or two levels, at
     any top class.

   *Assessment:* every family of exclusions rests on long runs, and a typical block of large period has only short
   ones, so exclusions stay thin. The trap reductions reach a quarter to three tenths of each period, but each rests on
   entry, a statement about the chaotic part of the right half of the same kind as the problem. A fair coin in place of
   that part enters the kit's `t001` at about the rate Rule 30's own halves do ([the census for
   001](findings/columns/t001-census.md)), so for a trap that every window can reach entry is what a random model
   predicts; but no argument turns the coin into entry for every finite half, and since a block can have several traps
   apart from each other, the hypothesis has to be entry into one of all of them.
3. **Findings that want a Lean proof.** The census beyond what SparseRight covers, the entry statements of the
   period-four certificate, the periodic backgrounds and the period-two computations ([open
   work](CATALOG.md#open-work)); the seed's past is in Lean: its uniqueness in Rule 30, the ring death in exactly $k$
   steps and the table of periods and preperiods to $k = 3{,}000$ ([SeedPast](Rule30Open/Frames/SeedPast.md),
   [SeedPastPeriods](Rule30Open/Frames/SeedPastPeriods.md), [SeedPastRing](Rule30Open/Frames/SeedPastRing.md),
   [SeedPastTable](Rule30Open/Frames/SeedPastTable.md)). The 2-adic
   trace, the center degree and the Duhamel form are proved in the kit's equivalent forms, which a search should include
   before any formalization (`.lake/packages/rule30prize/equivalents/Rule30Equivalents/`).
4. **Track the kit and the literature.** Re-pin the kit when it gains modules, after the build, the audit and the tests
   pass, and move an entry's `kit:` relation when the kit gains its result; keep [the literature](literature/README.md)
   current, AI-proposed claims included ([ai-proposed.md](literature/ai-proposed.md)), and the kit's open pull
   requests ([kit-pull-requests.md](literature/kit-pull-requests.md)) until each is merged or closed.
5. **Period two, Problems 2 and 3: the open statements at their sharpest.**
   - *Reading constraints in Lean.* The forced sets of words of [reading
     constraints](findings/columns/reading-constraints.md), from every state for 15 blocks of period 3 to 7, are
     finite checks of a few million states. For $001$ the kernel checks the run constraint at the second white step
     ([ThreeRuns](Rule30Open/Columns/ThreeRuns.md)), which reduces $001$ in Lean to `C3r001`, the kit's `C3s001` with
     constrained free bits ([ConstrainedLeft001](Rule30Open/Columns/ConstrainedLeft001.md)). The constraint lowers
     the left statement's entropy from 1/3 to 0.2042 bits per step, but no finite left game closes it ([constrained left
     halves](negative-results/columns/constrained-left-halves.md)). The kernel also checks $00001$
     ([Runs00001](Rule30Open/Columns/Runs00001.md)) and, read at one white step, 15 blocks of period 5 to 7
     ([ReadingWords](Rule30Open/Columns/ReadingWords.md)). Every list kernel-checked so far keeps positive entropy;
     an exclusion would need a forced list of entropy 0 read at every white step.
   - *Period two, the right half.* Every finite right half entering the gap trap, the kit's ether family or the lock of
     period seven ([the census](findings/period-two/gate-census.md)) would leave the left statement `Q01Gap` alone; the
     census reaches 20 cells, every state of the double-step game of up to 26 cells can reach the three sets, and every
     play enters them from 61% of the states of 22 cells ([the three-set game](findings/period-two/three-set-game.md)),
     but no forced basin at a fixed width covers the deep members of the family, whose windows stay the aligned ether
     ([the residue](negative-results/period-two/game-residue.md)); an argument that uses the finiteness of the half, or
     wider locks, is next. The left statement gets no help from a uniform run bound: in its stream form over the gap
     shift the inverse diagonal has constant runs as a fair coin predicts, 15 at $s = 149$, so no run bound below 15
     holds, with counts within 0.3% of the coin's for run lengths up to 7 to $s = 180$
     ([gap inverse runs](negative-results/period-two/gap-inverse-runs.md)). What is left is the statement that every
     forced run dies, as for the kit's `BWH`.
   - *Period two.* (R) on ether tails is what the computations leave; it needs every defect on the ether to have a
     bounded top ([the shift model](findings/period-two/shift-model.md), items 5 and 8). Windows of 5, 8, 10 and 12 cells at the top
     cannot certify that, with or without $K$ ([ether fronts](negative-results/period-two/ether-front-windows.md),
     [BoundedLag](Rule30Open/PeriodTwo/BoundedLag.md)); entry into the 13-cell closed strips suffices and is the mirror
     of the kit's `Absorption` for the ether. Next: a statement about the region between the wall and the top that
     uses $K$ at a lag growing with the top, or a proof of entry for the ether that also serves the kit.
   - *Problem 2.* The transfer inequalities ([ColumnTransfer](Rule30Open/Columns/ColumnTransfer.md)) move density
     bounds left and give nothing on the center; a positive lower density needs an input that creates black cells,
     such as a linear bound on runs with slope below 1 ([bounds on runs](#problem-2-does-each-color-occur-with-density-12)).
   - *Problem 3.* The cone of the center is screened by alternating left halves
     ([ConeScreening](Rule30Open/Complexity/ConeScreening.md)), so its $2^t$ left halves are not pairwise distinguishable
     for $t \ge 9$; the counts for other variable orders are in [cone screening](findings/complexity/cone-screening.md)
     to $t = 10$. Two cells further left, the settings of $x_{-t}, \dots, x_{-3}$ are pairwise distinguishable for
     $3 \le t \le 17$, in Lean, so every left-to-right ordered decision diagram of $c_t$ has $2^{t-2}$ nodes at that
     level, where every linear rule has 2 ([LeftCut](Rule30Open/Complexity/LeftCut.md)); for $18 \le t \le 22$
     alternating stripes ending at $-3$ and $-4$ fix the center and the exact statement fails (Lean at 18, computed to
     22; [the left cut](negative-results/complexity/left-cut.md)). A lower bound for every $t$ that allows for stripe
     prefixes, such as $N_{\mathrm{L}}(t, t-2) \ge 2^{t-3}$, which every count to $t = 20$ satisfies, is open. With the
     number $a$ of cells fixed instead, the $2^a$ settings of the $a$ leftmost cells are pairwise distinguishable at
     every $t \ge a + 2$ for $a \le 10$, from $t = 19$, 21 and 24 for $a = 11$, 12 and 13, and from $t = 24$ for
     $a = 14$, by white and single black cell completions, in Lean: the first left-cut bounds for every $t$
     ([LateSeedCut](Rule30Open/Complexity/LateSeedCut.md), [LateSeedCutWide](Rule30Open/Complexity/LateSeedCutWide.md),
     [LateSeedCut14](Rule30Open/Complexity/LateSeedCut14.md)). Width growing with $t$ needs a uniform version, for
     instance late seeds with $R \le c\,a$ separating the $2^a$ settings for every $a$, a statement about the
     frozen-boundary automaton and the eventual blocks of the left edge. Computed exactly, the late seeds separate from
     $t_A(a) \le 2a$ on with seeds up to $R_a \le 1.55a$ for $a \le 22$, so $c = 1.6$ holds to $a = 22$, and the level
     they need at every large $t$ is $1.28a$ to $1.35a$ for $19 \le a \le 26$ ([the thresholds of late
     seeds](findings/complexity/late-seed-thresholds.md)). For every $a$, separation needs seeds up to at least
     $(a - 3)/2$ and, for $a \ge 3$, $t \ge a - 1$, in Lean ([LateSeedCount](Rule30Open/Complexity/LateSeedCount.md)),
     and each seed permutes the cells next to the cut by a map that does not depend on $a$ ([the action of a late
     seed](findings/complexity/late-seed-probes.md)). An induction on $a$ leaves the single-cell completions, and with
     the single cell's left edge made white beyond any depth up to 12, separation fails for some $a \le 11$ with every
     seed cap up to 60 ([the uniform late seeds](negative-results/complexity/late-seed-uniform.md)).
     Computed exactly to $t = 24$, the $2^a$ settings are pairwise distinguishable for $a \le t - 1$, $t - 2$, $t - 3$
     and $t - 4$ from $t = 9$, 13, 18 and 22 on, about $7t/9$, at most one level below what unrestricted letter words
     allow; late completions of any shape give the single cell's eventual left edge at a shifted phase, so they add
     nothing to the late seeds, and every linear-algebra bound is capped by the letter language ([the exponential
     width](negative-results/complexity/exponential-left-width.md)).
6. **Independent checks owed, and prepared attacks.**
   - *Independent checks still owed.* These entries build, pass their tests and have their headline axioms audited,
     but no second reader has yet re-derived their paper parts and numbers, as was done for
     [BinomialDuality](Rule30Open/Complexity/BinomialDuality.md): [light-like
     mixing](findings/random-rows/lightlike-mixing.md) with [LightLine](Rule30Open/RandomRows/LightLine.md),
     [LightLike180](Rule30Open/Analogs/LightLike180.md) and [the soft
     routes](negative-results/random-rows/lightlike-soft-routes.md); [the unary
     sandwich](findings/complexity/unary-sandwich.md) with [PairReading](Rule30Open/Complexity/PairReading.md); and
     [LetterWords](Rule30Open/Complexity/LetterWords.md) with [the exponential
     width](negative-results/complexity/exponential-left-width.md) and [the rank
     ceiling](negative-results/complexity/left-cut-rank-ceiling.md). The sources that [block
     algebra](negative-results/complexity/block-algebra-solvability.md) cites, Moore (1997, 1998) and Barrington (1989)
     and Barrington and Therien (1988), are not yet in the [literature](literature/complexity.md) and have not been
     checked against the papers.
     [SkeletonWhiteDensity](Rule30Open/Diagonals/SkeletonWhiteDensity.md),
     [PairWhiteDensity](Rule30Open/Foundations/PairWhiteDensity.md), the EdgePeriod modules
     ([EdgePeriods](Rule30Open/Frames/EdgePeriods.md) and those it imports) and the LightReturn modules
     ([LightReturnRows](Rule30Open/Frames/LightReturnRows.md),
     [LightReturnClassified](Rule30Open/Frames/LightReturnClassified.md)),
     [StripWhiteDensity](Rule30Open/Foundations/StripWhiteDensity.md),
     [StripWhiteSharp](Rule30Open/Foundations/StripWhiteSharp.md),
     [PairThreeTenths](Rule30Open/Foundations/PairThreeTenths.md),
     [QuadWhiteDensity](Rule30Open/Foundations/QuadWhiteDensity.md),
     [PairStability](Rule30Open/Foundations/PairStability.md), [EdgeTree](Rule30Open/Frames/EdgeTree.md),
     [EdgeTreeCheck](Rule30Open/Frames/EdgeTreeCheck.md), [RightEdgeDensity](Rule30Open/Frames/RightEdgeDensity.md)
     and [RightEdgeBlack](Rule30Open/Frames/RightEdgeBlack.md) are machine-checked, but their prose has had
     at most one review pass, and [edge pseudo-measures](negative-results/diagonals/edge-pseudo-measures.md) rests on
     floating-point LP values beyond range 1; its bounds on $\sup_J B_k(J)$ for $2 \le k \le 7$ come from exact
     certificates computed outside the repository. Bringing them in needs an exact solver for the large programs
     (an optimal basis from HiGHS with the diagonals scaled by the square root of a geometric fit of their nonwhite
     mass, then exact rational reconstruction of the vertex and its dual) and a way to store or regenerate heads of
     up to 2 MB. The proofs on paper of [two-column white
     density](findings/foundations/two-column-white-density.md) have had one review pass. The numbers of [the few-black
     left halves](findings/columns/few-black-left-halves.md), [the remaining sparse
     blocks](findings/columns/sparse-remaining.md) and the late-seed entries ([LateSeedCount](Rule30Open/Complexity/LateSeedCount.md),
     [LateSeedCut14](Rule30Open/Complexity/LateSeedCut14.md), [the action of a late
     seed](findings/complexity/late-seed-probes.md), [the thresholds of late
     seeds](findings/complexity/late-seed-thresholds.md), [the uniform late
     seeds](negative-results/complexity/late-seed-uniform.md)) were re-derived by an independent program, but their
     prose, and that of the FewBlack and SparseLocal modules, has had no review pass.
   - *Open questions on density, the right edge and source energy.* The sharp lower white densities of two and four
     adjacent columns, in $[5/18, 3/10]$ and $[11/28, 2/5]$ ([PairWhiteDensity](Rule30Open/Foundations/PairWhiteDensity.md),
     [PairThreeTenths](Rule30Open/Foundations/PairThreeTenths.md),
     [QuadWhiteDensity](Rule30Open/Foundations/QuadWhiteDensity.md),
     [StripWhiteSharp](Rule30Open/Foundations/StripWhiteSharp.md)), which [the strip density
     conjecture](findings/foundations/strip-density-conjecture.md) puts at $5/18$ and $11/28$; for two columns this is
     whether some orbit reads the core pair of [PairStability](Rule30Open/Foundations/PairStability.md) in two adjacent
     columns at all times ([two-column white density](findings/foundations/two-column-white-density.md)); the
     classification of the
     right-edge map's periodic points for periods divisible by 256, in Lean or by computation, and for every period
     at all, which is the finiteness of every tree $T_L$ ([light-return words](findings/frames/light-return-words.md):
     a walk of $T_{256}$ in four threads, `edge_tree --tasks`, was stopped after 7 h 45 min past $1.5 \times 10^{14}$
     nodes and depth 4,200,755, and the critical branching model gives it about even odds of finishing within four
     times as many nodes); a bound on the
     longest black run $M_n$ of the rows, which would give black cells positive density in the triangle ([black density
     from row runs](negative-results/structure/black-density-from-row-runs.md)); and the moduli $2^k p$ for odd primes
     $p > 3$ of [source energy](findings/structure/source-energy-dyadic.md) in Lean, which need the Gauss periods of
     item 2 ([SourceEnergyDyadic](Rule30Open/Structure/SourceEnergyDyadic.md) has $p = 3$ by an integer method).
   - *The kit's main branch.* Kit main (commit 2fdb1bb, November 9) is far past the pin, with modules that bear on
     entries here: `Rule30BlackTimeGrowth` (black center cells grow at least like $\log_{8/5}$, from a white-run
     erosion bound), `Rule30SourceEnergy` (Problem 2 from one autocorrelation estimate at power-of-two lags; its
     hypothesis also gives Problem 1, [SourceEnergyDyadic](Rule30Open/Structure/SourceEnergyDyadic.md), whose
     restated definitions should become the kit's own after the re-pin),
     `Rule30BlackPhaseEscape` (`UBE`, the left half alone against every periodic word), `Rule30PeriodTwoWidth13`,
     `Rule30PeriodTwoMass`, `Rule30PeriodTwoLadder`, `Rule30PeriodTwoNoFloor`, `Rule30ConeCube`,
     `Rule30RightProfiles` and `Rule30ClosingLaw`. Next: read every module past the pin, fix the credits of the
     entries they overlap, re-pin (item 4), and look for results that combine an entry here with one of them.
     At commit 55fc21d the main branch also has `Rule30WesternPhaseReturns` (`CoprimeReturns`) and
     `Rule30WesternPhaseAmbiguity`, read by [western phase classes](findings/columns/western-phase-classes.md) and
     [western returns on the orbit](findings/columns/western-returns-orbit.md); the return segments of
     [WesternReturns](Rule30Open/Columns/WesternReturns.md) overlap its `Rule30HorizontalVocabulary` (`ReturnWindows`,
     `EdgePeriod`), `Rule30WesternReferences` (`Stripe`), `Rule30StrobedBorders` and `Rule30CheckerboardLock`, and
     [white-start checks](findings/columns/white-start-checks.md) reads its `Rule30BlackPhaseEscape`. It also has
     `Rule30BulkStationaryDensity`, `Rule30SourceDensityRegion`, `Rule30DensityEscape`, `Rule30NineTenthsRing`,
     `Rule30ClockEntry`, `Rule30SuperluminalWaves`, `Rule30RingOrbits` and `Rule30MovingWaves`, which bear on the
     density entries. At the re-pin [PairWhiteDensity](Rule30Open/Foundations/PairWhiteDensity.md) (`two_bound`,
     `three_bound`), [QuadWhiteDensity](Rule30Open/Foundations/QuadWhiteDensity.md) (`four_bound`) and
     [PairThreeTenths](Rule30Open/Foundations/PairThreeTenths.md) (`Rule30NineTenthsRing.sharp_ring`, and the row
     `e15_1` of `Rule30ClockEntry`) become `independent`; [StripWhiteDensity](Rule30Open/Foundations/StripWhiteDensity.md)
     overlaps `Rule30FiveColumnBound.evol_five_column_bound` and `five_bound` at width 5 and improves
     `stationary_bulk_bound`; [PairStability](Rule30Open/Foundations/PairStability.md) has no counterpart there, its
     nearest relatives being `Rule30DensityEscape.tight_columns` and `Rule30NineTenthsRing.aligned_of_bounded` for
     another count.
   - *Period two, white right half.* Against a white right half the kit's `Rule30GateTrap` puts column 1 in its gap
     trap from step 293, so `CQ01Empty` follows from `Q01Gap` alone; the kit's newest gap-language modules above and
     [the shift model](findings/period-two/shift-model.md) are the materials for an attack on that case. Here `Q01Gap`
     follows from a slope bound on the white runs of the sideways columns of the gap class
     ([GapSlope](Rule30Open/PeriodTwo/GapSlope.md)). The bound is false without a law of the free bits, so a proof has
     to use the gap law. Computation supports it with a slope of about 0.12 to depth 201 but cannot finish it, and a
     proof for every depth at once is a statement about Rule 30 on a strip between two white walls ([the slope route by
     computation](negative-results/period-two/slope-by-computation.md)).
   - *Period two, a failure law.* A proof that every integer with $M$ bits fails the held-map condition by some step
     $cM$ gives `Q01`, and with it no eventual period two for the single cell (the kit's
     `Rule30ZeroBoundary.no_eventual_period_two`). The counts show that such a law is what independent checks give
     ([why 2M](findings/period-two/left-half-alone.md#why-2m)), so a proof needs structure the counting does not
     supply.
   - *Period two, ether tails.* (R) on ether tails, through a bound on the top of a defect in front of the ether
     (item 5).
   - *Lean.* The combinatorial core of [compact certificates](negative-results/columns/compact-certificates.md), a
     König argument on finite windows in core Lean; and items 4 to 6 of [the unary
     sandwich](findings/complexity/unary-sandwich.md), the crossing-sequence bounds of Hennie's method, beside its
     converters, which [UnaryConverter](Rule30Open/Complexity/UnaryConverter.md) proves.
