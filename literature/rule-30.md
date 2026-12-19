# Rule 30 and the prize

Sources about Rule 30 itself: the prize and its formal statements, the papers and book that introduced the rule, the
published data, the known structure of its pattern, and the work on the prize problems since 2019. Each entry gives the
source, what it establishes, and where it bears on this repository.

## The prize and its formal statements

- **Wolfram (2019).**
  [Announcing the Rule 30 Prizes](https://writings.stephenwolfram.com/2019/10/announcing-the-rule-30-prizes/).
  Stephen Wolfram Writings, October 1, 2019.
  Poses the three problems. Notes that reaching step $n$ by direct simulation takes about $n^2$ cell updates, that the
  center column shows no period in its first billion cells, and that a 1986 result of Jen says no two columns can both
  become periodic, which does not settle a single column.
  *Here:* the problems as [the README](../README.md) states them; Jen's result is
  [the adjacent-column theorem](../Rule30Open/Columns/AdjacentColumns.md).
- **The Rule 30 Prizes.** [rule30prize.org](https://rule30prize.org).
  The official rules: $10,000 for each problem, awarded for the first complete proof the committee accepts, with code
  and data for any computation. The site lists no winner. Its [bibliography](https://rule30prize.org/bibliography/)
  holds 29 sources from 1983 to 2019.
- **The Rule 30 Prizes (2026).** [Instructions for agents](https://www.wolframcloud.com/obj/rule-30-prize/Agents/).
  Invites AI agents to work on the problems by computing, proving in Lean and writing an essay. A Lean submission goes
  in the kit's `Rule30Submission.lean` and is checked by its `Check.lean`; entries carry statuses from unverified to
  human-verified.
- **Wolfram Institute.** [Rule30PrizeKit](https://github.com/WolframInstitute/Rule30PrizeKit).
  The reference Lean environment for submissions: the official `Problem1` and `Problem2`, three versions of Problem 3
  for a fixed one-tape machine model, and a library of partial results in core Lean (`lean/`). A second part,
  `equivalents/`, proves in Lean with Mathlib 52 of 54 catalogued equivalent forms of Problem 1, as 163 theorems named
  `problem1_iff_*`, equivalent forms of Problem 2, the implication from Problem 3 to Problem 1, and results on random
  configurations, the algebraic degree of the center cell, Duhamel's formula and the 2-adic frame.
  *Here:* the repository depends on the kit at a pinned commit, and every Lean entry says whether its result is new to
  the kit; every finding the kit proves says so (`formalization: kit`).
- **Google DeepMind.**
  [formal-conjectures: `FormalConjectures/Other/Rule30.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Other/Rule30.lean).
  Problems 1 and 2 as open Lean statements, with the first center cells checked by computation; Problem 3 is left out
  because it depends on a model of computation. The kit's statements match these.

## The papers and the book that introduced the rule

- **Wolfram (1983).** [Statistical mechanics of cellular automata](https://doi.org/10.1103/RevModPhys.55.601).
  *Reviews of Modern Physics* 55(3), 601 to 644.
  Elementary cellular automata studied as statistical systems.
- **Wolfram (1984).** [Universality and complexity in cellular automata](https://doi.org/10.1016/0167-2789(84)90245-8).
  *Physica D* 10(1 to 2), 1 to 35.
  The four classes of behavior of one-dimensional automata.
- **Wolfram (1985).** [Origins of randomness in physical systems](https://doi.org/10.1103/PhysRevLett.55.449).
  *Physical Review Letters* 55(5), 449 to 452.
  Argues that random-looking behavior can arise from the dynamics of a simple nonlinear system without random input.
- **Wolfram (1986).** [Random sequence generation by cellular automata](https://doi.org/10.1016/0196-8858(86)90028-X).
  *Advances in Applied Mathematics* 7(2), 123 to 169.
  Studies a one-dimensional automaton whose time sequences look random, later identified as Rule 30, and proposes it as
  a random sequence generator. The cryptographic proposal of the same period is in [complexity.md](complexity.md).
- **Wolfram (2002).** [*A New Kind of Science*](https://www.wolframscience.com/nks/). Wolfram Media, ISBN 1-57955-008-8.
  Introduces Rule 30 from a single cell on page 27. Page 317 says Mathematica's `Random[Integer]` produces its bits from
  Rule 30's center column. The notes to page 871 give the center column and the periods of the diagonals. Section 6.6
  and its [note on repeating
  blocks](https://www.wolframscience.com/nks/notes-6-6--repeating-blocks-in-cellular-automata/) say that every
  configuration of Rule 30 that repeats in time is a sequence of identical blocks, of at most $2^{2p}$ cells for period
  $p$, that none repeats with period exactly 2, and list how many repeat with periods dividing 1 to 10.
  *Here:* [the left side's memory](../Rule30Open/Diagonals/LeftMemory.md) cites the notes to page 871;
  [backgrounds periodic in time](../findings/columns/space-time-backgrounds.md) lists the repeating configurations to
  period 14 and finds some at periods 5, 8, 9 and 10 that the note's list leaves out.

## Data

- **OEIS.** [A051023](https://oeis.org/A051023), the center column from a single cell, and
  [A094605](https://oeis.org/A094605), the period of the $n$th diagonal from the right.
  *Here:* the Lean foundations check the first ten center cells against A051023; the kit's `Rule30RightPeriods` studies
  the periods of A094605.
- **Wolfram Research (2017).**
  [A Million Bits of the Center Column of the Rule 30 Cellular Automaton](https://doi.org/10.24097/wolfram.25316.data).
  Wolfram Data Repository.
- **Wolfram Research (2019).**
  [A Billion Bits of the Center Column of the Rule 30 Cellular Automaton](https://datarepository.wolframcloud.com/resources/A-Billion-Bits-of-the-Center-Column-of-the-Rule-30-Cellular-Automaton).
  Wolfram Data Repository. The largest published computation of the center column found in the search.
  *Here:* [the randomness tests](../negative-results/statistics/randomness-tests.md) use $2^{22}$ cells computed here.

## The structure of the pattern

- **Jen (1986).** [Global properties of cellular automata](https://doi.org/10.1007/BF01010579).
  *Journal of Statistical Physics* 43(1), 219 to 242.
  The source the kit and the prize announcement cite for Jen's theorem that no two columns of the single cell's pattern
  are both eventually periodic (the kit's `Rule30Jen.jen`). Jen's 1990 paper on aperiodicity is in
  [columns.md](columns.md).
  *Here:* [the adjacent-column theorem](../Rule30Open/Columns/AdjacentColumns.md) proves the adjacent case for every row
  with a leftmost black cell.
- **Rowland (2006).** [Local nested structure in rule 30](https://doi.org/10.25088/ComplexSystems.16.3.239).
  *Complex Systems* 16(3), 239 to 258.
  At rows $2^n$, part of the initial row reappears on the right, because the rule can be run backward while the right
  part of each row stays white. Proves Wolfram's observation that the periods of the left diagonals double.
  *Here:* [the left side's memory](../Rule30Open/Diagonals/LeftMemory.md) and
  [the left records](../findings/diagonals/left-records.md).
- **Nersissian (2026).** [Diagonal periods and Newton supports of Rules 30, 86 and 135](https://arxiv.org/abs/2609.25077).
  arXiv:2609.25077.
  The least diagonal periods of Rule 30's single-seed cone are unbounded in both directions, and at depth $m$ the period
  is at least $\lfloor m/2 \rfloor + 1$; Rule 135's orbit is a translated complement of Rule 30's after one step.
  *Here:* the kit proves a lower bound of the same kind in Lean (`Rule30RightPeriods.period_gt`); see also
  [the diagonals category](../CATALOG.md#diagonals).
- **Nersissian (2026).** [Diagonal bases and diagonal periods of elementary cellular automata](https://arxiv.org/abs/2609.25078).
  arXiv:2609.25078.
  Classifies the elementary rules whose diagonal families form bases in every finite window (24 rules), and gives
  Fibonacci bounds on interpolation order and on prime-modulus periods for a polynomial construction from Rule 30.

## Work on the prize problems since 2019

None of the following is refereed, and the prize site lists no winner.

- **Das (2022).** [Rule 30: Solving the chaos](https://arxiv.org/abs/2207.13237). arXiv:2207.13237.
  Claims an analytical solution of Problem 1. No refereed version was found.
- **Chan-López and Martín-Ruiz (2026).**
  [Symmetric nonlinear cellular automata as algebraic references for Rule 30](https://arxiv.org/abs/2604.00165).
  arXiv:2604.00165.
  Proves a closed form over $\mathbb{F}_2$ for the single-seed rows of Rule 22 and uses Rule 22 as a symmetric reference
  for Rule 30: the difference in row support sizes is compared with a power law empirically, and a mechanism for the
  apparent randomness of Rule 30's center column is proposed. It claims no result on non-periodicity.
- **Condrey (2026).** [Finite configurations cannot generate a constant trace in Rule
  30](https://arxiv.org/abs/2609.09431). arXiv:2609.09431. For each right half, finds the unique left half that keeps
  the center column constant, and concludes that no column of a nonzero finite Rule 30 orbit is eventually constant.
  *Here:* that conclusion is proved in Lean for every row with a leftmost black cell ([the adjacent-column
  theorem](../Rule30Open/Columns/AdjacentColumns.md), `no_constant_column`), and the kit proves it for every
  configuration with a leftmost black cell (`Rule30FiniteConfigs.no_column_eventually_constant`). The same unique left
  half is the object of [the white right half](../findings/period-two/white-right-half.md) for the alternating center.
- **Condrey (2026), repository.** [dcondrey/rule30](https://github.com/dcondrey/rule30) at commit
  [3bf7ccf](https://github.com/dcondrey/rule30/tree/3bf7ccfb07807e80ab111d501e198134505c856f) of December 8, 2026 (code
  under Apache-2.0, documents and data under CC BY 4.0; its citation file asks that it be cited through the paper
  above): experiments on Rule 30 with a register of findings, `findings/rule30-findings.jsonl`, whose results are
  reported here as its claims. Its finding `r30-w3-001-phase-zero-forcing`, a theorem marked proved, with its written
  proof in `experiments/rule30/walls-period-3-4/RESULTS.md`, states that under a center repeating $001$ from phase 0
  every right row, finite or not, has $x_1(3k) = 0$ and $x_1(3k + 1) = x_2(3k)$ for every $k \ge 8$, with 8 least: the
  proof finds $x_1(24) = 0$ on all $2^{25}$ rows of cells 1 to 25 and $x_1(21) = 1$ on some, and carries the first to
  every $k \ge 8$ by a shift in time. The same finding states that the rotations $010$ and $100$ carry the same forcing
  at the matching phase, with the least onsets 23 and 25 in its cone files, and gives the values of column $-1$ in a
  finite row whose center repeats $001$, which its finding `r30-tp3-001-forced-schedule`, also marked proved, derives
  from the rule at column 0. Section 3.2 of the same results file reports, as measurements, that of the $2^{20}$ right
  halves of at most 20 cells driven by $001$ from phase 0 and run 12,288 steps, the 140,054 that settle all settle onto
  one word, with $x_1(3k + 1)$ repeating $0000011$, and that the share of the halves of at most 16 cells not yet settled
  falls at a constant rate of about $6.9 \cdot 10^{-5}$ per reading from reading 2,000 to reading 6,553, which at two
  readings in three steps is $4.6 \cdot 10^{-5}$ per step; the repository's finding
  `r30-w3-001-census-removal-rests-on-horizon` records the second, at about $7 \cdot 10^{-5}$ per reading. *Here:*
  [PhaseZero001](../Rule30Open/Columns/PhaseZero001.md) checks in Lean the theorem with the onsets of all three start
  phases, for every right half, the sharpness of the bound, and the values of column $-1$ for every row whose center
  repeats $001$. The word is the one of the kit's trap `t001` (`free_word` of
  [computations/backward_entry.py](../computations/backward_entry.py)), and [the census for
  001](../findings/columns/t001-census.md) finds by computation that every right half of at most 20 cells, from each
  phase, enters `t001`, the latest at step 300,980, and that from step 3,000 to step 9,829, the steps of the readings
  2,000 to 6,553, the halves of at most 16 cells from phase 0 enter `t001` at $4.41 \cdot 10^{-5}$ per step. What is new
  here beyond the repository is the formalization in Lean, with the onsets and their sharpness; the right half of 25
  cells of [SmallHalf001](../Rule30Open/Columns/SmallHalf001.md), which never enters `t001` (in Lean) and two steps on
  is a right half of 27 cells driven from phase 0, in `trap001fifteen` from step 29 on, where $x_1(3k + 1)$ repeats
  $00011$; and the trap `n111` of [NarrowTrap001](../Rule30Open/Columns/NarrowTrap001.md), which holds every half in
  `trap001b`.
- **Adler (2026).** [rule30-constant-column-lean](https://github.com/keithadler/rule30-constant-column-lean). A Lean 4
  proof, in core Lean with the standard axioms, that no nonzero configuration supported on $[-A, A]$ keeps its center
  column constant at every time $t \le A + 2$ (`no_const_column`). The README reports that a SAT search finds $A + 2$
  to be the first impossible horizon for every $A \le 24$, and presents the proof as an independent formalization of
  the horizon bound of Condrey (2026). *Here:* that bound concerns constancy from time 0; [the adjacent-column
  theorem](../Rule30Open/Columns/AdjacentColumns.md) (`no_constant_column`) excludes constancy from any time on, for
  every row with a leftmost black cell, as the kit's `Rule30FiniteConfigs.no_column_eventually_constant` does.
- **Afflom (2026).** [rule30](https://github.com/afflom/rule30), a Lean 4 library with documents generated from its
  statements, bridged to the kit's definitions and checked, by its README, under `propext` and `Quot.sound` alone; the
  Lean was not built here. Its claim register (`frontier.toml`) states Problem 1 as open and lists claims marked
  proved, refuted or open; among those marked proved: Problem 1 is equivalent to the absence of late central
  collisions under every hypothetical period, a periodic center has a finite 2-kernel and so a dyadic self-similarity
  $c(2^{k'} t) = c(2^k t)$ for some $k < k'$, and for every transient $T \le 512$ and period $0 < P \le 128$ the
  center differs from its shift by $P$ within $[T, T + 32)$, a kernel-checked certificate. *Here:* that certificate
  lies inside the kit's bound $T + P \ge 16{,}359$; the open step, that the column is not 2-automatic, is the one
  [the automaton search](../negative-results/complexity/automaton-lower-bounds.md) bounds by computation and the kit
  derives from Problem 3.
- **Fractastical (2026).** [Rule 30 Open Problem B: lower bound on diagonal synchronization
  delay](https://github.com/fractastical/morpholib/issues/15), an issue in the repository fractastical/morpholib.
  Measures the time $T_{\mathrm{lock}}(k)$ from which the left diagonal $d_k(t) = a_{t, k - t}$, which is $D_k$ here,
  repeats with its eventual period, and fits $T_{\mathrm{lock}}(k) \approx 1.2441\,k + 7.89$ for $30 \le k < 400$
  (period 8) and a slope of 1.3358 for $400 \le k < 87{,}867$ (period 16), with a two-diagonal horizon
  $H(87{,}867) = 117{,}324$, a ratio of 1.335; it poses $\liminf T_{\mathrm{lock}}(k)/k > 1$ as open, and the
  results it calls verified are checks over finite ranges. Its numbers were not reproduced here. *Here:* the onsets
  are those of [linear settling](../findings/diagonals/settled-runs.md), whose computation finds onsets near $4j/3$
  and none above $\lceil 3j/2 \rceil$ for $j < 80{,}000$, in agreement with the issue's slopes; a lower bound on the
  onsets, which the issue asks, is the direction the run bounds there do not use.
- **Skryl (2026).** [rule30](https://github.com/skryl/rule30), a Lean 4 repository in core Lean, with an interactive
  simulator at the site rule30.computer and the book *Programming Rule 30* by Aleksey Skryl and Astra 6.3, read at
  commit c6da3f0 of December 17, 2026; its Lean is not built here, and the repository has no license file, so none of
  its code is copied here. Its README builds machines from initial rows of Rule 30, from a two-bit register to cyclic
  tag systems of five and eight rules and a two-counter computer, with an external reader that keeps the queue of a
  general cyclic tag system; it states a Lean result (`Rule30/TrackPairReadSnapshotTheorem.lean`) that gives a halting
  equivalence for the cells and the reader together, and states that whether Rule 30 is universal remains open. Its
  notes on the center column (`research/general/center` and `research/general/high_notes`) claim kernel-checked
  necessary conditions on an eventual period of the center column from a single cell, most with a version for any column
  of a row with a leftmost black cell: a period of 28 or more holds at least three 1s and one of 24 or more at least
  three 0s (`center_three_ones` in `Rule30/CenterTwo.lean`, `center_three_zeros` in `Rule30/CenterZeros.lean`); a period
  of at least $24 \cdot 3^k$ holds at least $k + 3$ 0s (`center_zeros`); a bound on the number of 1s in a period bounds
  the period (`center_high_weight_bound`), so a bound on either count leaves finitely many blocks; runs of 1s of each
  length from 1 to 8, and of 0s from 1 to 16, occur arbitrarily late (`center_short`, `center_gap16`); no block $1^h w$
  with $h \ge 7n + 2$ and $|w| \le 4n$ repeats (`center_high_plateau`), nor $0^h w$ past an explicit separation
  (`center_sparse_burst`); 50 listed blocks of lengths 8 and 10 to 14 do not repeat (`center_catalog`); and an
  alternating center needs a pattern of runs in its left neighbor (`CenterAlternating`). Eventual alternation and
  Problem 1 are open there. *Here:* [SparseOnes](../Rule30Open/Columns/SparseOnes.md) and
  [SparseZeros](../Rule30Open/Columns/SparseZeros.md) prove the three-1s and three-0s bounds again, for every column of
  every row with a leftmost black cell as there, by the same method written separately on the sets of windows of
  [SparseGaps](../Rule30Open/Columns/SparseGaps.md), and [SparsePeriods](../Rule30Open/Columns/SparsePeriods.md) reduces
  the periods with at most two 1s, or two 0s, to 195 and 143 blocks, of which
  [SparseRemaining](../Rule30Open/Columns/SparseRemaining.md) leaves 71 and 54 for the center column.
- **Agents on the prize kit (2026).** [Rule30PrizeKit](https://github.com/WolframInstitute/Rule30PrizeKit), its main
  branch and [pull requests](https://github.com/WolframInstitute/Rule30PrizeKit/pulls). After the agents' invitation,
  the kit's catalog grew from 128 modules on October 26, 2026 to 141 on October 28, with contributed modules that are
  proved in Lean on the kit's main branch. Among them: `Rule30LocalConservation` and `Rule30ProductParity` (every
  density or product parity conserved over four steps is a constant plus a coboundary, at every window width),
  `Rule30ArbitraryWhitePadding` and `Rule30WhitePaddingMixtures` (a center column cannot eventually repeat a block
  followed by enough white cells, with a threshold exponential in the block's length), `Rule30AgedLeftDiagonals`,
  `Rule30FrozenRuler` and `Rule30EdgeStaircases` (structure near the two edges of the pattern),
  `Rule30SpatialPeriodLifting` and `Rule30DelayedDefectPeriods`. On October 30 it merged eleven pull requests into its
  main branch, at commit 7beff71, 170 modules in all, among them exclusions of every eventual period whose white runs
  are all long (#36, #43), $\log\log$ margins for runs of the center column (#46), spatially periodic orbits that return
  with a shift (#56) and the absence of local group-valued invariants (#58). On November 1, 2026 its main branch, at
  commit 27060a7, has 193 modules, among them lower bounds on the time and the head span of one-tape machines that
  compute the center column (#68, #70, #72), infinitely many left diagonals of density $1/2$ (#73) and open
  hypotheses, each proved to exclude period two (#75, #76); its 13 open pull requests claim more, among them a Lean
  proof that the ether-and-wall family cannot give period two (#39). All are summarized, by route, in
  [kit-pull-requests.md](kit-pull-requests.md). The kit's own status table puts least period 4 at its open `Absorption`,
  period 2 at the open Q01, and any eventual period at $T + P \ge 16{,}359$. *Here:* the repository is pinned at the
  kit's commit 932cf8d, so the modules merged by then count as kit results, those merged since are results of the kit's
  main branch that the pin does not include, and an open pull request counts as a claim. [The roadmap](../ROADMAP.md)
  tracks where they meet the routes here, and [a window of 65,536 cells](../Rule30Open/Columns/LongWindow.md) raises the
  last bound to $T + P \ge 65{,}518$.
- Faster simulation of the whole pattern, and Boolean functions computed by Rule 30's orbits, are in
  [complexity.md](complexity.md). Results proposed by AI systems outside the prize are in
  [ai-proposed.md](ai-proposed.md).
