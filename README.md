# rule30-open

An open, checkable effort on the three [Rule 30 Prize](https://rule30prize.org) problems. Every theorem here is
proved in Lean against the prize's official statements and comes with its argument in plain mathematics. Every
computational finding comes with the code that reproduces it. And every approach that failed is written down with
the reason it failed, so the next person can start where it stopped instead of repeating it.

None of the three problems is solved here. [CATALOG.md](CATALOG.md) lists every result: 270 Lean modules with 1317
headline theorems, 90 findings and 101 negative results.

## The problems

Rule 30 updates each cell from itself and its two neighbors: the new cell is the left neighbor XOR (the cell OR the
right neighbor). Started from one black cell, its center column begins 1, 1, 0, 1, 1, 1, 0, 0, 1, 1
([OEIS A051023](https://oeis.org/A051023)) and looks random. The prize asks:

1. Does the center column always remain non-periodic?
2. Does each color of cell occur on average equally often in the center column?
3. Does computing the $n$th cell of the center column require at least $O(n)$ computational effort?

The [prize kit](https://github.com/WolframInstitute/Rule30PrizeKit) fixes the formal statements in Lean 4 and collects
partial results. This repository depends on the kit at a pinned commit, states its headline results with the kit's
`Rule30Prize.center`, and marks for each module whether it is new, an independent proof of a kit result, or an
extension of one.

## Where things stand

All three problems are open. Each route toward them ends at a statement that the chaotic part of a Rule 30 row behaves
fairly, and no method here proves such a statement. [ROADMAP.md](ROADMAP.md) gives every route, its status and its
next step; the summary below names the main results and links the entry for each.

### Problem 1: is the center column eventually periodic?

Proved in Lean:

- **Long runs of 1s.** No column of a row with a leftmost black cell is eventually constant, or eventually periodic
  with every run of 1s at least nine long. Several wider families of blocks with runs of nine or more 1s are excluded
  as well ([ROADMAP](ROADMAP.md#problem-1-is-the-center-column-eventually-periodic)).
- **Few 1s or 0s in a period.** A period of 28 or more of any column of a row with a leftmost black cell holds at least
  three 1s, and one of 24 or more at least three 0s, so a column with at most two 1s in a period repeats one of 195
  blocks and one with at most two 0s one of 143 ([SparsePeriods](Rule30Open/Columns/SparsePeriods.md)). The two bounds
  and their method are from [skryl/rule30](https://github.com/skryl/rule30), which states them in Lean for every column
  of every row with a leftmost black cell. For the center column, exclusions in Lean leave 71 of the blocks for 1s and
  54 for 0s ([SparseRemaining](Rule30Open/Columns/SparseRemaining.md)), and the game with cyclic classes excludes four
  of the 71 by computation ([the remaining sparse blocks](findings/columns/sparse-remaining.md)).
- **Blocks one at a time.** A finite game at up to 14 cells excludes 1,400 blocks of period at most 21, hundreds of
  them beyond the kit ([game blocks](findings/columns/game-blocks.md)), and more at 15 or 16 cells, among them
  $1\,0^8\,1\,0^{10}$ of period 20, $1\,0^4\,1\,0^{15}$ of period 21 and $1\,0^8\,1\,0^{15}$ of period 25
  ([BitBlocksLocal](Rule30Open/Columns/BitBlocksLocal.md)). An eventual period $P$ after a transient $T$ needs
  $T + P \ge 262{,}125$, and the period $2^k$ from time $2^{k-1}$ is excluded for every $1 \le k \le 18$, the last by
  a kernel run of the past light cone of $c(393{,}216)$ ([CenterRung18](Rule30Open/Complexity/CenterRung18.md)).
- **Period two.** The kit's hypothesis BWH implies its hypothesis `Q01`
  ([WedgeLadderQ01](Rule30Open/PeriodTwo/WedgeLadderQ01.md)), and one statement about finite left halves,
  `Q01Right(W)`, excludes period two whatever the right half does
  ([ChannelLanguage](Rule30Open/PeriodTwo/ChannelLanguage.md)). Period two also reduces to one integer map
  ([HeldColumn](Rule30Open/PeriodTwo/HeldColumn.md)), whose iterates are affine on no residue class, so the affine
  tools of the 3x+1 problem do not apply ([HeldSimilarity](Rule30Open/PeriodTwo/HeldSimilarity.md); Lean at integer
  points, with a one-line step on paper to the 2-adic classes). Counting black cells settles `Q01` for starts with at
  most twelve of them ([FewBlack](Rule30Open/PeriodTwo/FewBlack.md)), but starts with 117 and 232 black cells keep
  depth 1 black to steps 1000 and 2000 ([FewBlackLong](Rule30Open/PeriodTwo/FewBlackLong.md)). Against a white right
  half, the kit's `CQ01Empty` follows from the gap law of the kit's main branch and an open slope bound on the white
  runs of the sideways columns of the gap class: for every $C$ there is a depth $k$ at which column $k$ of every column
  of the class has a black cell among the first $k - C$ times from each block start. Without the gap law the bound is
  false ([GapSlope](Rule30Open/PeriodTwo/GapSlope.md)), and computation supports it to depth 201 but cannot finish it
  ([the white runs of the gap class](findings/period-two/gap-class-white-runs.md)).
- **Period three.** Under a center repeating $001$, column 1 is white at every first white step from step 23 on, for
  every right half, finite or not, and the bound is sharp. D. Condrey's repository states this for the start phase 0 as
  a theorem, with a proof by an exhaustive cone and a shift in time, and gives the other start phases in its cone files;
  [PhaseZero001](Rule30Open/Columns/PhaseZero001.md) checks it in Lean, so the kit's `skeleton_001` holds from a known
  time. $001$ still needs entry into a trap ([Traps001](Rule30Open/Columns/Traps001.md)) or, on the left, the kit's open
  `C3s001` or the weaker `C3r001` ([ConstrainedLeft001](Rule30Open/Columns/ConstrainedLeft001.md)).
- **Period four.** No finite row whose right half has at most 14 cells has a center repeating a word of period four, and
  no left half within depth 88, or with at most 16 black cells at any depths, keeps the kit's left-half pattern for one
  ([FewBlack0001](Rule30Open/Columns/FewBlack0001.md) and its siblings). For $0001$ the kit's open lock is needed only
  for one free cell per block of column 1, on the skeleton that absorbs every right half reaching it
  ([SkeletonLock](Rule30Open/Columns/SkeletonLock.md)).
- **Every period** comes down to one statement about the left half for each block
  ([LeftLatch](Rule30Open/Columns/LeftLatch.md)), which no half with at most 6 black cells meets for the 91 blocks of
  the periods 3, 5, 6, 7 and 9 ([FewBlackLatchBlocks](Rule30Open/Columns/FewBlackLatchBlocks.md)). Many blocks of period
  9 to 15 come down to entry into a trap, while entry into 360 other traps alone is false, and so is the kit's own
  statement of entry into its trap for $001$.
- **Western returns.** The $n$ cells left of a column return after one step exactly when they and the cell beyond each
  end are white or striped, and the segment of $n + 2l$ cells of a return after $l$ steps is fixed by its $2l$ cells
  nearest the column, every choice of which occurs: local forms of the kit's theorems on rows that return as a whole
  ([WesternReturns](Rule30Open/Columns/WesternReturns.md)). White or striped segments of the single seed at
  arbitrarily late times would give `CoprimeReturns`, the open hypothesis under which the kit's main branch excludes
  every eventual period from 2 to 8, since no $g > 1$ divides a lag of 1.
- **Equal center columns.** On the rows supported in $[-A, B]$ the kit's stripe relation, which joins rows with equal
  center columns, has exactly $2^{A+B} + 3 \cdot 2^{A-1}$ classes, none mixing left parts, so those rows have at most
  that many center columns ([StripeClassCount](Rule30Open/Frames/StripeClassCount.md),
  [StripeClasses](Rule30Open/Frames/StripeClasses.md)). If every box $[-A, A]$ reached that count, rows with equal
  center columns would have equal left edges, the kit's `EdgeObservable`, which implies Problem 1; every box of up to
  21 cells reaches it ([center classes](findings/frames/center-classes.md)).
- **The linear barrier, explained.** Under Rules 90 and 150 a column of a finite row is eventually periodic exactly
  when the row is mirror-symmetric about it, so their eventually periodic centers come from the seed's symmetry alone
  ([SymmetricAxes](Rule30Open/Analogs/SymmetricAxes.md)); for every linear rule the periodic columns come from a
  symmetry of an algebraic column curve, which the four radius-2 rules over GF(2) with both outer coefficients 1 and $a
  \ne c$ lack
  ([column curves](findings/analogs/column-curves.md)).

Computed: every integer below $2^{63}$ fails the period-two condition of the integer map
([the shift model](findings/period-two/shift-model.md)); every right half of up to 20 cells enters the kit's family
under each period-four word ([the absorption census](findings/columns/absorption-census.md)); no left half of up to 80
cells meets the kit's left-half statement for one ([the left-half statements](findings/columns/left-half-c3.md));
beside a white left half, no column repeats from time 0 a word of primitive length up to 26 with a black letter, since
a black-phase check fails within 63 steps of its first black letter, whatever lies right of the column ([white-start
checks](findings/columns/white-start-checks.md)). Under `CoprimeReturns` the kit's argument would exclude 8,440 of the
8,798 primitive necklaces of period 2 to 16, under the same hypothesis for 63-cell western words all but five, and for
227-cell western words all but 101010100, for which the kit's ambiguity theorem implies that no strip separates its
phases ([western phase classes](findings/columns/western-phase-classes.md)); for the other four, two histories that
agree left of column 0 at every date cannot carry two phases ([NoSharedReadings](Rule30Open/Columns/NoSharedReadings.md)). On the single seed's first $2^{22}$ times, every cutoff up to
4,060,841 has witnesses of `CoprimeReturns` for every modulus from 2 to 16, at western widths 19, 24 and 32 ([western
returns on the orbit](findings/columns/western-returns-orbit.md)).

Where it stops: `Q01` and `Q01Right`, entry into the traps, and attraction into the period-four family are each open,
and in every computation the cells they depend on behave like fair coins. The source-energy hypothesis of the kit's
main branch, which gives Problem 2, would also give Problem 1, in Lean with its definitions restated
([SourceEnergyDyadic](Rule30Open/Structure/SourceEnergyDyadic.md), [source
energy](findings/structure/source-energy-dyadic.md)).

### Problem 2: does each color occur equally often?

Proved in Lean: white cells have density at least 2/5 in the single cell's triangle, and every strip of $J$
columns of every orbit has lower white density at least $(2J - 2)/(5J)$ ([RowWhiteDensity](Rule30Open/Foundations/RowWhiteDensity.md)).
Three adjacent columns of every orbit are at least 1/3 white, sharp, and two at least 5/18
([PairWhiteDensity](Rule30Open/Foundations/PairWhiteDensity.md)), and every strip of at least five adjacent columns of
every orbit at least 2/5 white ([StripWhiteDensity](Rule30Open/Foundations/StripWhiteDensity.md); sharp in Lean,
[StripWhiteSharp](Rule30Open/Foundations/StripWhiteSharp.md)), while the sharp constants for two and four columns are open, in
$[5/18, 3/10]$ and $[11/28, 2/5]$, with every end in Lean ([PairThreeTenths](Rule30Open/Foundations/PairThreeTenths.md),
[QuadWhiteDensity](Rule30Open/Foundations/QuadWhiteDensity.md)). Two columns reach $5/18$ exactly when some orbit reads
the core pair of [PairStability](Rule30Open/Foundations/PairStability.md) in them at all times ([two-column white
density](findings/foundations/two-column-white-density.md)), and then the columns to its right do not all repeat in time
with one common period ([PairNoPeriodicExtension](Rule30Open/Foundations/PairNoPeriodicExtension.md)); [a
conjecture](findings/foundations/strip-density-conjecture.md) puts both constants at the lower end. Over a period at least $(2J - 2)/5$ of the single cell's first $J$ right diagonals
are white on average ([RightEdgeDensity](Rule30Open/Frames/RightEdgeDensity.md)), and the doubling diagonals force black density
at least $(2 + e_N)/(2(N + 1))$ on the first $N + 1$ over their period, with $e_N$ the period exponent
([RightEdgeBlack](Rule30Open/Frames/RightEdgeBlack.md)), which stays positive exactly when the period exponents grow
linearly, an open question. Apart from that black bound, which unconditionally tends to 0, all of this is for white cells, and
nothing follows for the center column alone or for black density. Conditional bounds on runs: if the left diagonals settle by time $3j/2$
and their settled pairs alternate in antiphase a bounded number of times, black runs of the center column have slope
at most 3/13 ([SettledSlope](Rule30Open/Diagonals/SettledSlope.md)), and the point where they start to repeat moves
by a three-case law, so a gain of 2/3 diagonal per step gives that slope
([OnsetEdge](Rule30Open/Diagonals/OnsetEdge.md)).

Computed: density 0.500169 over $2^{22}$ cells; that point gains about 0.75 diagonal per step to depth 200,000; over
every center column the left half allows, black cells grow at a rate near 3/4
([driver density](findings/diagonals/driver-density.md)). From a uniformly random left half, almost surely every center column
the half allows, whatever the right half, has black cells of upper density at most $d^* = 0.77291$, the root of $h(d) = d$
(proved on paper, [the first moment](findings/diagonals/driver-first-moment.md)); the white start is one half of
measure zero.

Where it stops: a proof that the gain is at least 2/3 per step, or that the black rate stays below 1, is open, and
every bound on the black rate contains a positive density for one explicit orbit, the greedy driver of the game, and
every bound on its relaxation one for Rule 30 beside a cell held black ([the relaxed
game](negative-results/diagonals/relaxed-density-game.md)). Random rows satisfy the problem but do not
reach the single cell ([almost every row](negative-results/random-rows/almost-every-row.md)), and invariant measures of
positive entropy need not be uniform: rows moving right at the speed of light form a set of positive entropy, in Lean
([LightLikeEntropy](Rule30Open/RandomRows/LightLikeEntropy.md)).

### Problem 3: does the $n$th cell need about $n$ steps?

Proved in Lean:

- **An upper bound.** A one-tape machine computes $c(n)$ in $2n^2 + 2n \log_2 n + O(n)$ steps
  ([QuadraticTime](Rule30Open/Complexity/QuadraticTime.md)).
- **Unary input.** Two one-tape converters between the input $1^n$ and the kit's binary input run in $O(n \log n)$
  steps, so no unary machine deciding $c(n)$ in time $O(n \log n)$ is the same statement as no binary one, and it
  implies the kit's `Problem3` ([UnaryConverter](Rule30Open/Complexity/UnaryConverter.md), [the unary
  sandwich](findings/complexity/unary-sandwich.md)).
- **Lower bounds for a row given as input.** Each is linear in the cone and separates Rule 30 from the linear rules
  such as Rule 90: a decision tree reads at least $2t$ cells ([QueryDepth](Rule30Open/Complexity/QueryDepth.md)); the
  center after $t$ steps has at least $2^{2t-1}$ nonzero Walsh coefficients
  ([ParityLift](Rule30Open/Complexity/ParityLift.md)); the fewest cells that fix it are at most
  $t - 2\lfloor t/9 \rfloor + 2$ ([StripeGrowth](Rule30Open/Complexity/StripeGrowth.md)).
- **Automaticity.** Rule 90's space-time diagram is 2-automatic in two indices, and Rule 30's is not if its right-edge
  cycles grow faster than linearly ([TwoIndex](Rule30Open/Complexity/TwoIndex.md)). Every periodic point of the
  right-edge map has a power-of-two least period, and by exact computation for periods not divisible by 256 the only
  ones are 0 and the rain pair $\pm 1/3$ with its shifts ([EdgeOddPeriods](Rule30Open/Frames/EdgeOddPeriods.md),
  [edge periodic points](findings/frames/edge-periodic-points.md)). In Lean, with `evolve`, a row white right of some
  cell that comes back moved at the speed of light after $L$ steps, 32 not dividing $L$, is white or one of the two
  rain rows ([LightReturnClassified](Rule30Open/Frames/LightReturnClassified.md)), and a row white right of a black
  cell that does so with 256 not dividing $L$ is a rain row ([EdgeTreeCheck](Rule30Open/Frames/EdgeTreeCheck.md),
  [EdgeTreeMask](Rule30Open/Frames/EdgeTreeMask.md) and [EdgeTreeOrbit](Rule30Open/Frames/EdgeTreeOrbit.md), whose
  branch-tree checkers on lists, on bit masks and on one subtree per orbit of the time rotations are proved sound for
  every period and evaluated by the kernel at periods 32, 64 and 128). Every edge code with bit 0 black is a rain code or reaches a branch
  state, in Lean with no periodicity assumed ([EdgeTree](Rule30Open/Frames/EdgeTree.md)).
- **A dual form.** The binomial transform over GF(2) exchanges a period $2^a$ from time $2^m$ of the center column
  with a period $2^m$ from $2^a$ of its transform, at the same least witness, and keeps eventual periodicity, so Problem
  1 and the first rung of Problem 3 are the same statements for the transform
  ([BinomialDuality](Rule30Open/Complexity/BinomialDuality.md)). Applied in time to every column, the transform turns
  Rule 30 into Rule 90 plus an OR-convolution, for every starting row. It keeps left permutivity, the light cone with
  its black edges for finite rows, and Jen's theorem for rows with a leftmost black cell, so the kit's barrier for
  left-permutive rules holds for the transform as well ([GammaDomain](Rule30Open/Complexity/GammaDomain.md), [the
  transformed barrier](negative-results/complexity/gamma-domain-barrier.md)).
- **The first rung to level 18.** For $1 \le k \le 18$, every machine of the kit's one-tape model that computes the
  center column takes more than $k$ steps on some input of every window of $2^k$ inputs above $2^{k-1}$. The window
  bound of WideWindow gives $k \le 17$ ([PairReading](Rule30Open/Complexity/PairReading.md)), and a kernel run of the
  past light cone of $c(393{,}216)$ on the step laws of [PackedCone](Rule30Open/Complexity/PackedCone.md) gives
  $k = 18$ ([CenterRung18](Rule30Open/Complexity/CenterRung18.md)).
- **Reading the row from the left, for every $t$.** For $a \le 14$ an ordered decision diagram that reads the row from
  the left needs $2^a$ nodes at level $a$ at every $t$ from a threshold on, since white and single black cell
  completions tell the $2^a$ settings of the $a$ leftmost cells apart
  ([LateSeedCut](Rule30Open/Complexity/LateSeedCut.md), [LateSeedCutWide](Rule30Open/Complexity/LateSeedCutWide.md),
  [LateSeedCut14](Rule30Open/Complexity/LateSeedCut14.md)). By computation they do so for $a \le 22$ from $t = 2a$ on,
  with seeds up to $1.55a$ ([the thresholds of late seeds](findings/complexity/late-seed-thresholds.md)), and for every
  $a$ they need seeds up to at least $(a - 3)/2$ ([LateSeedCount](Rule30Open/Complexity/LateSeedCount.md)); an argument
  for every $a$ is open ([the uniform late seeds](negative-results/complexity/late-seed-uniform.md)).

Computed: no automaton under 131,070 states computes the column; linear complexity $n/2$; no learned shortcut; the
first rung holds for $k \le 23$, and every one-tape machine reads every digit and one more cell on every $n < 2^{19}$
([restricted models](negative-results/complexity/restricted-models.md)).

Where it stops: a lower bound for the single starting cell amounts to an exponential lower bound for one explicit
function ([why it is hard](negative-results/complexity/problem-three-barrier.md)), and the route through a reduction
from a problem hard for exponential time would make the center column constant on infinite sets of times decidable in
polynomial time ([the reduction route](negative-results/complexity/reduction-route.md)); as a space lower bound it sits
between the order $\sqrt{n}$ that Paterson's theorem needs and the $\sqrt{n} \log n$ that tree evaluation uses
([the space ladder](findings/complexity/space-ladder.md)).

## Where to start

Each page has one job. This README orients: what the project is, what is proved, where things are, and how to build and
test. [ROADMAP.md](ROADMAP.md) groups every result by route, says which routes are closed and which are open, and lists
the next steps. [CATALOG.md](CATALOG.md) is generated from the entries and lists every result, with the open work:
conjectures to settle, and findings proved on paper or by computation that still want a Lean proof.
[CONTRIBUTING.md](CONTRIBUTING.md) holds every rule and every how-to, from installing the tools to opening a pull
request, and [AGENTS.md](AGENTS.md) adds what an AI agent needs beyond it. [GLOSSARY.md](GLOSSARY.md) defines the
project's terms. [The literature](literature/README.md) collects what is published around the problems, from Jen's theorem to
the claims made since 2019.

## Layout

| Path | What it holds |
|---|---|
| `Rule30Open/<Category>/<Name>.lean` | A Lean module, beside `<Name>.md`, its argument in plain mathematics |
| [`findings/<category>/`](findings/README.md) | Results proved on paper, computed, or conjectured, each with its evidence |
| [`negative-results/<category>/`](negative-results/README.md) | What was tried and did not work, and why |
| [`literature/`](literature/README.md) | The published work around the three problems, by theme, tied to the entries here |
| [`computations/`](computations/README.md) | Python, with a few C programs, that reproduces the numbers the entries quote |
| [`tests/`](tests/README.md) | Each computation and each computable Lean statement against an independent check |
| [`templates/`](templates/) | Starting files for each kind of entry, a computation, and its test |
| [`ROADMAP.md`](ROADMAP.md) | The routes toward each problem, their status, and the next steps |
| [`categories.yaml`](categories.yaml) | The categories, from foundations to complexity |
| [`scripts/catalog.py`](scripts/catalog.py) | Checks every entry and generates [CATALOG.md](CATALOG.md) |

## Check it yourself

You need Lean 4 through elan (the version in [`lean-toolchain`](lean-toolchain)), Python 3.12 or later, and a C
compiler, and [CONTRIBUTING.md](CONTRIBUTING.md#prerequisites) says how to get each. Then, from the repository root:

```bash
lake build
python scripts/catalog.py audit
pip install -e ".[test]"
python -m pytest
python scripts/catalog.py check
```

`lake build` fetches the prize kit and checks every proof. The first build checks about 98 MB of Lean source and takes
far longer than a rebuild, which takes under a minute. The audit prints the axioms of every headline theorem and fails
on anything beyond the three the prize allows, and `catalog.py check` refuses `sorry`, `native_decide`, and new axioms
in the source ([what is checked](CONTRIBUTING.md#what-is-checked)). Continuous integration runs the build, the audit, and
the catalog check on every push and pull request. The tests run on your machine, on a CPU, and the whole suite is held
to under a minute ([tests/README.md](tests/README.md)).

## Contributing

Proofs, findings, and negative results are all welcome, and a well-documented dead end saves the next person weeks.
[CONTRIBUTING.md](CONTRIBUTING.md#first-contribution) walks through a first contribution.

## Contributors

Each person below contributed a result through a pull request, whether that pull request merged or the same result
reached the repository another way. [CONTRIBUTING.md](CONTRIBUTING.md#credit) says when a contributor is added.

- [xgbtxy](https://github.com/xgbtxy), in [pull request 7](https://github.com/lhallee/rule30-open/pull/7): the row
  $(110100111100010)^\infty$, which Rule 30 moves three cells to the left at each step, and whose columns 0 and 1
  together are exactly 3/10 white. The pull request improved the upper bound on the sharp constant for two adjacent
  columns from 1/3 to 3/10, and [PairThreeTenths](Rule30Open/Foundations/PairThreeTenths.md) later added the same orbit.

## License and citation

Apache-2.0 ([LICENSE](LICENSE)). The prize kit is a separate repository with its own terms and is not copied here.
Cite with [CITATION.cff](CITATION.cff).
