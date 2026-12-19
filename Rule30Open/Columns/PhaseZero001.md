---
title: Under a center column repeating 001, column 1 is white at every first white step from step 23 on, for every right half, and the bound is sharp
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.PhaseZero001
headline: [PhaseZero001.phase_zero_white, PhaseZero001.free_bit, PhaseZero001.phase_zero_sharp, PhaseZero001.phase_zero_evolve, PhaseZero001.col_m1_evolve, PhaseZero001.skeleton_001_from, PhaseZero001.col_m1_001_from]
kit: refines
kit_modules: [Rule30EtherThreeSkeleton, Rule30EtherThreeLeft, Rule30Ether, Rule30EtherThree, Rule30StripCertificates]
evidence: [computations/skeleton_onset.py, computations/reading_certificates.py]
---

# Under a center column repeating 001, column 1 is white at every first white step from step 23 on, for every right half, and the bound is sharp

Let the center column repeat the block $001$ and let it drive the right half, from any right half, finite or not, and
from any start phase. Each period of three steps has two white steps and a black one. At the first white step of a
period, column 1 is white from step 23 on, and one step later column 1 equals column 2 of that step. The bound is sharp:
in each start phase a finite right half has column 1 black at the last first white step before step 23, which from the
start phase 2 is step 22. For a row whose center column repeats $001$ from a time $T$, column 1 is white at the times
$T + 3k$ for every $k \ge 8$, and column $-1$ keeps the pattern of the kit's open `C3s001` from $T + 24$ on. For the
single black cell this is the kit's `skeleton_001` with the time $T + 24$ in place of an unknown one. The proof is a
rank certificate on a strip of 13 columns, checked by the kernel, with no use of Jen's theorem. D. Condrey's repository
states this for the start phase 0 as a theorem, with a written proof by an exhaustive cone and a shift in time, gives
the onsets of the other start phases in its cone files and the values of column $-1$ in its records, and this module
checks them in Lean ([relation to other work](#relation-to-other-work)).

## Statement

The center is $c_{ph}(t) = 1$ exactly when $(t + ph) \bmod 3 = 2$ (`ThreeRuns.ctr ph`, the kit's
`wordAt3 w001 (t + ph)`), and $F = \mathrm{drv}(c_{ph}, R)$ is the kit's driven right half: column 0 is $c_{ph}$, and
column $p \ge 1$ starts as $R(p)$ and follows rule 30. The start phase is $ph$, and the phase of step $t$ is
$(t + ph) \bmod 3$. A step of phase 0 is a *first white step*, a step of phase 1 a second white step, and a step of
phase 2 a black step.

- `phase_zero_white`: for every $R : \mathbb{N} \to \mathrm{Bool}$, every $ph$ and every first white step $t \ge 23$,
  $F(t, 1) = 0$.
- `free_bit`: under the same hypotheses, $F(t + 1, 1) = F(t, 2)$.
- `phase_zero_sharp`: the finite right halves `wit0`, `wit1` and `wit2`, black exactly on the cells
  $\{5, 6, 7, 8, 9, 12\}$, $\{4, 6, 7, 8\}$ and $\{1, 2, 3, 5, 8, 13\}$ and driven from the start phases 0, 1 and
  2, have $F(21, 1) = 1$, $F(20, 1) = 1$ and $F(22, 1) = 1$, and the steps 21, 20 and 22 are first white steps. In each
  start phase this is the last first white step before 23, and from the start phase 2 it is step 22, so the bound 23
  cannot be lowered. In each start phase the onset, the least first white step from which every right half has column
  1 white at every first white step, is therefore the first one that `phase_zero_white` covers: 24, 23 and 25 from the
  start phases 0, 1 and 2.
- `phase_zero_evolve`: for every row `init` and time $T$ with `evolve init t 0 = wordAt3 w001 (t - T)` for every
  $t \ge T$, and every $k \ge 8$, `evolve init (T + 3k) 1` is white and `evolve init (T + 3k + 1) 1` equals
  `evolve init (T + 3k) 2`.
- `col_m1_evolve`: under the same hypothesis, for every $t \ge T + 24$, `evolve init t (-1)` is white when
  $(t - T) \bmod 3 = 0$, the complement of `evolve init t 1` when it is 1, and black when it is 2.
- `skeleton_001_from`: for the single black cell (the kit's `cell`), if `cell t 0 = wordAt3 w001 (t - T)` for every
  $t \ge T$, then `cell t 1` is white at every $t \ge T + 24$ with $(t - T) \bmod 3 = 0$.
- `col_m1_001_from`: under the same hypothesis, for every $t \ge T + 24$, column $-1$ is white when
  $(t - T) \bmod 3 = 0$, the complement of column 1 when it is 1, and black when it is 2.

## Argument

1. **The certificate.** Columns 1 to 13 at step $t + 1$ are a function of columns 1 to 13 at step $t$, the center at
   step $t$, known from the phase, and column 14 at step $t$, which is unknown. A state is a phase $p$ and a window
   $w < 2^{13}$ (bit $i$ is column $i + 1$). A step goes to the phase $(p + 1) \bmod 3$ and to the window
   `ThreeRuns.wNext p w z` for column 14 equal to $z$, as in [ThreeRuns](ThreeRuns.md). The states from which column 1
   is white at every first white step from then on, whatever column 14 does, form the greatest set $G$ that is closed
   under both successors and on which column 1 is white at phase 0: 3,584, 6,272 and 5,376 windows at the phases 0, 1
   and 2.
   Rank $G$ as 0, and give rank $k$ to a state outside the lower ranks whose two successors both have rank below $k$.
   Every one of the $3 \cdot 2^{13}$ states gets a rank, and the largest ranks at the phases 0, 1 and 2 are 22, 21 and
   23. The kernel checks, for every state, that its rank is at most 23, that at rank 0 both successors have rank 0 and
   column 1 is white at phase 0, and that at positive rank both successors have smaller rank. The check needs neither
   the construction nor its claim of a greatest set; any table that passes it proves the theorem.
2. **The onset.** Along a driven half the rank drops by at least 1 per step while it is positive and stays 0 once it
   is 0, so at step $t$ it is at most $23 - t$, and from step 23 on the state is in $G$. So column 1 is white at every
   first white step $t \ge 23$. At such a step the center and column 1 are white, so column 1 one step later is
   $0 \oplus (0 \lor F(t, 2)) = F(t, 2)$. The largest rank of each phase gives the same onsets as the bound 23: from
   start phase 0 the state is in $G$ from step 22 and the next first white step is 24, from start phase 1 from step 21
   with 23 next, and from start phase 2 from step 23 with 25 next.
3. **The closure, by hand.** Let $A$ be the set of rows at a first white step whose columns 1 to 4 read $x_1 = 0$ and
   $x_2 x_3 x_4 \ne 000$. If the row at a first white step is in $A$, the row at the next first white step is in $A$,
   whatever lies beyond column 4. Write $y$, $z$ and $w$ for the rows one, two and three steps later; the center reads
   $0, 0, 1$ at the three steps. From $x_1 = 0$: $y_1 = x_2$, $y_2 = x_2 \lor x_3$, $z_1 = x_2 \lor x_3$ and
   $w_1 = \lnot(z_1 \lor z_2)$. Since $x_2 x_3 x_4 \ne 000$, one of three cases holds.
   - (a) $x_2 = 1$. Then $z_1 = 1$, so $w_1 = 0$. Also $z_2 = y_1 \oplus (y_2 \lor y_3) = 0$, so $w_2 = \lnot z_3$,
     and if $z_3 = 1$ then $w_3 = z_2 \oplus (z_3 \lor z_4) = 1$.
   - (b) $x_2 = 0$ and $x_3 = 1$. Then $y$ starts $0, 1, 1$ and $z$ starts $1, 1, 0$, so $w_1 = 0$, $w_2 = 0$ and
     $w_3 = \lnot z_4$, and if $z_4 = 1$ then $w_4 = z_3 \oplus (z_4 \lor z_5) = 1$.
   - (c) $x_2 = x_3 = 0$ and $x_4 = 1$. Then $y$ starts $0, 0, 1, 1$ and $z$ starts $0, 1, 1$, so $w_1 = 0$ and
     $w_2 = 1$.

   In each case $w_1 = 0$ and $w_2 w_3 w_4 \ne 000$. So once the row at a first white step is in $A$, column 1 is
   white at every later first white step. At phase 0 the set $G$ of step 1 is exactly the windows whose columns 1 to 4
   are in $A$. The computation checks each equation of the three cases on the 56 rows of 7 cells in $A$.
4. **Outside $A$, and why the certificate is needed.** Columns 1 to 4 at a first white step, with columns 5 to 7
   unknown, give columns 1 to 4 at the next one. Written as $x_1 x_2 x_3 x_4$: from $1000$, $1100$, $1010$, $1001$,
   $1011$ and $1111$ the row is in $A$ one period later; $0000$ goes to $1000$, $1110$, $1001$ or $1011$; $1110$ goes to
   $0000$ or to $0001$, which is in $A$; $1101$ goes to $0000$; and no prefix goes to $1101$. So a row stays outside $A$
   only by alternating $0000$ and $1110$, with column 1 black at every other first white step, and on four columns
   nothing stops the alternation. Whether it goes on depends on the columns beyond, so the last step, the exit from the
   alternation, is a statement about wider windows, and it is a finite computation. With the three columns beyond a
   window of $W$ columns free in each period, some windows avoid $A$ forever for some values of the free columns when
   $W$ is 4 to 9; from $W = 10$ every window reaches $A$ whatever the free columns do, within 9 periods at $W = 10$
   and within 8 for $W$ from 11 to 16. A longest path at $W = 11$ alternates $0000$ and $1110$ for eight periods. With
   one free column per step, as in step 1, some states have no rank for $W$ from 4 to 10, and every state has one from
   $W = 11$ on, with largest ranks 25, 27 and 26 at $W = 11$ and 22, 21 and 23 for $W$ from 12 to 20. From each state
   without a rank the free column can make column 1 black at infinitely many first white steps, but never at two in a
   row: column 1 black at a first white step stays black for two steps, and then the black center turns it white. The
   certificate of step 1 covers the closure of step 3 and this exit at once.
5. **Sharpness.** Column 1 at step $T$ depends only on cells 1 to $T + 1$ at step 0, so the $2^{T + 1}$ rows of
   $T + 1$ cells decide column 1 at step $T$ for every right half, finite or not. From start phase 0, 1,424 of the
   $2^{22}$ rows have column 1 black at step 21 and none of the $2^{25}$ at step 24; from start phase 1, 3,072 of
   $2^{21}$ at step 20 and none of $2^{24}$ at step 23 or of $2^{27}$ at step 26; from start phase 2, 3,072 of
   $2^{23}$ at step 22 and none of $2^{26}$ at step 25. The row at step $3j$ of a driven half is again a right half
   driven from the same start phase, so if no right half has column 1 black at a first white step $T$, none has it at
   $T + 3$ either, and these cones give the theorem again, by computation. The witnesses of `phase_zero_sharp` are the
   least rows of the cones at the steps 21, 20 and 22.
6. **Rows, column $-1$ and the single cell.** From time $T$ on, the cells $p \ge 1$ of a row whose center repeats
   $001$ from $T$ are the right half driven from start phase 0 by the row at time $T$, so the first white steps are the
   times $T + 3k$, and $3k \ge 23$ exactly when $k \ge 8$. Write $c(t, x)$ for cell $x$ of the row at time $t$. The
   rule at column 0, $c(t + 1, 0) = c(t, -1) \oplus (c(t, 0) \lor c(t, 1))$, gives
   $c(t, -1) = c(t + 1, 0) \oplus (c(t, 0) \lor c(t, 1))$. At the phases 0, 1 and 2 of $001$ from $T$ the center reads
   $0, 0, 1$ at $t$ and $0, 1, 0$ at $t + 1$, so $c(t, -1)$ is $c(t, 1)$, $\lnot c(t, 1)$ and 1, and at phase 0 column 1
   is white from $T + 24$ on. With `phase_zero_evolve`, column $-1$ at $T + 3k + 1$ is then the complement of column 2
   at $T + 3k$ for $k \ge 8$. For the single cell the three values are the kit's `col_m1_001`.

## The left half

By `col_m1_evolve`, column $-1$ of every row whose center repeats $001$ from $T$ is white, the complement of column
1, and black at the phases 0, 1 and 2 from $T + 24$ on, and `col_m1_001_from` says the same for the single cell. This
is the pattern $(0, *, 1)$ of the kit's open `C3s001`: no finitely supported left half, run with column 0 held white,
keeps column $-1$ in that pattern from some time on. The explicit time does not make `C3s001` easier. The left half at
a time that is a multiple of 3 is again a finitely supported left half, and it keeps the pattern from time 0 if the
first one keeps it from that time, so `C3s001` is equivalent to its form from time 0, and a known time adds nothing to
it. What remains for $001$ on this route is `C3s001`, or the weaker `C3r001` of
[ConstrainedLeft001](ConstrainedLeft001.md), whose free bits [ThreeRuns](ThreeRuns.md) constrains;
[the constrained left halves](../../negative-results/columns/constrained-left-halves.md) shows why no finite left game
closes it. For $011$, in every start phase, some right half breaks the kit's `skeleton_011` at every step up to 30 at
which it fixes column 1, and no strip of up to 16 columns carries a certificate of this kind
([the onset for 011](../../negative-results/columns/skeleton-onset-011.md)). Least period three stays open in
[the roadmap](../../ROADMAP.md#problem-1-is-the-center-column-eventually-periodic): $001$ comes down to entry into a
trap or to the kit's `C3s001`, and $011$ to the left half.

## In Lean

`rankTabs` packs the ranks, 5 bits per window, into three numbers, one per phase, and `rk` reads them. `nodeOK` is the
check of step 1 at one state, and `partOK` runs it over the 8,192 windows of a phase (the kit's `allBelowT`); `ok_0`,
`ok_1` and `ok_2` evaluate it by `decide +kernel`, and `node_facts` unpacks it. `state_ok` applies it along the driven
half through `ThreeRuns.win`, `ThreeRuns.win_enc` and `ThreeRuns.win_succ`, `rank_bound` is step 2, and
`phase_zero_white` reads column 1 from the window with the kit's `encF_head`. `drv_white`, `wwin`, `wwin_enc` and
`drv_one_of_wwin` compute column 1 of a finite half from a window of 33, 28 or 35 columns with the cells beyond it held
white, which `sharp0`, `sharp1` and `sharp2` evaluate by `decide +kernel`. `phase_zero_evolve` uses
`ThreeRuns.evolve_eq_drv`. `col_m1_evolve` is step 6: the repository's `left_cell` solves the rule at column 0 for
column $-1$, and `phase_zero_evolve` gives column 1 at phase 0. `skeleton_001_from` and `col_m1_001_from` use the kit's
`Rule30Ether.cell_eq_drv` and `Rule30EtherThree.col_m1_001`. The hand proof of step 3 is not used in Lean; the
certificate covers it.

The module is generated: `python -m computations.skeleton_onset lean` prints it byte for byte, and it sets
`Elab.async false` so that the three kernel checks run one after another. On a machine with four cores shared with
other jobs, at load averages of 7 to 9, `lake env lean Rule30Open/Columns/PhaseZero001.lean` took 16 to 21 s with a
peak of 612 MB, and `lake build Rule30Open.Columns.PhaseZero001`, with its imports built, 15 s with a peak of 610 MB.
The headline theorems depend on `propext`, `Classical.choice` and `Quot.sound` only, and `phase_zero_sharp` on
`propext` and `Quot.sound`.

## Relation to the kit

The kit's
[`Rule30EtherThreeSkeleton.skeleton_001`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/932cf8dde039b89b1dcbe9636867bb1b2057fef0/lean/Ruliology/CellularAutomata/Rule30EtherThreeSkeleton.lean)
proves, for the single black cell with the center column repeating $001$ from $T$, that column 1 is white at the first
white steps from some unknown time $T' \ge T$ on. Its certificate, on a strip of 4 columns, exempts one class of states,
on which column 1 is white at phase 0, and masked Jen shows that the strip of the single cell eventually stays in that
class, since outside it column 1 at the white steps would be periodic; the kit reports that wider strips, up to 13
columns, force nothing more. Here, from 11 columns on, every state of the strip has a rank, so the certificate needs no
Jen, holds for every right half, finite or not, and every row whose center repeats $001$, and gives the time:
`skeleton_001_from` is `skeleton_001` with $T' = T + 24$, and `col_m1_001_from` is the kit's `col_m1_001_skeleton` with
the same time, which `col_m1_evolve` gives for every row. The values forced are the kit's; what the kit lacks is the
onset, its sharpness and the range of right halves and rows, and D. Condrey's repository states the onset and its
sharpness for the start phase 0 and every right half ([relation to other work](#relation-to-other-work)). The driven
half `drv`, `cell_eq_drv`, `wordAt3`, `col_m1_001`, `stripStep`, `EncF` and `allBelowT` are the kit's (`Rule30Ether`,
`Rule30EtherThree`, `Rule30EtherThreeLeft`, `Rule30StripCertificates`). The period-three modules of the kit's main
branch at commit
[55fc21d](https://github.com/WolframInstitute/Rule30PrizeKit/tree/55fc21dd667703ebe1ad6c7f1924696ea774bd68) that use
`skeleton_001` take it with an unknown time, and its `Rule30PhaseClock001`, at commit
[64ccace](https://github.com/WolframInstitute/Rule30PrizeKit/commit/64ccace0f4f712ff0426ecfe3475e824eb04352d) of
December 17, 2026, reduces `C3s001` to a deadline at offset zero for each width (`Deadline001`, `C3s001_of_deadline`),
restarting the left half at a time that is a multiple of 3, as [the left half](#the-left-half) does, bounds the length
$h$ of a prefix that keeps the pattern by $h + 1 \le m + 6p$ when its free readings have a period $p$ and the start has
its last black cell at depth $m$ (`free_clock_001`), and gives an infinite head that keeps the pattern and passes every
numerical window test of Jen's kind with width parameter at least 108, though no finitely supported start realizes it
(`window_barrier_001`). The main branch's `Rule30PeriodThreeEntry` gives explicit times for another statement, entry
into its trap `trap001`, a set of windows of 14 cells at the second white step, which the kit calls the gate: a right
half white beyond cell $D$ is in `trap001` at every second white step from $3D + 170$ on (`finite_enters_001`), the
single cell is in it at every second white step from $4T + 170$ on when its center follows $001$ from $T$
(`centre_001`), and from $2T + 65$ on by `Rule30PeriodThreeCoupled001.centre_001_coupled`, at commit
[bd052be](https://github.com/WolframInstitute/Rule30PrizeKit/commit/bd052bef86f8e47d895920f8c06dc333b1a21d6a) of
December 17, 2026, which bounds the entry at slope one for every row white beyond some cell on the left
(`coupled_enters_001`), and every right half enters `trap001` or has column 1 constant at the second white steps from
step 26 on (`enters_or_constant_001`). None of them states column 1 at the first white step with a time, and none gives
one time of entry for every right half.

## Relation to other work

D. Condrey's repository [dcondrey/rule30](https://github.com/dcondrey/rule30) (code under Apache-2.0, documents and data
under CC BY 4.0), at commit [3bf7ccf](https://github.com/dcondrey/rule30/tree/3bf7ccfb07807e80ab111d501e198134505c856f)
of December 8, 2026, whose citation file asks that it be cited through its paper, [Condrey
(2026)](../../literature/rule-30.md#work-on-the-prize-problems-since-2019), states as a theorem in its findings register
(`findings/rule30-findings.jsonl`, entry `r30-w3-001-phase-zero-forcing`, marked proved, with its written proof in
`experiments/rule30/walls-period-3-4/RESULTS.md`) that under the drive $001$ every right row, finite or not, has
$x_1(3k) = 0$ and $x_1(3k + 1) = x_2(3k)$ for every $k \ge 8$, with 8 least, proved there by the cone of $2^{25}$ rows
and the shift of step 5, and that the rotations $010$ and $100$ carry the same forcing at the matching phase, with the
least onsets 23 and 25 in its cone files. It also gives the set $A$ and its closure; a graph of the windows outside $A$,
acyclic on 10 cells, whose longest paths, of 9 windows on 10 cells and 8 on 12, 14 and 16, match the largest ranks of
the per-period relaxation of step 4; and the consequence for column $-1$ in a nonzero finite row whose center repeats
$001$: white at phase 0, the complement of column 2 one step earlier at phase 1, and black at phase 2. Its theorem is
the statement here for the start phase 0, `phase_zero_white` and `free_bit` with $ph = 0$, and the onsets here from the
start phases 1 and 2 are those of its cone files, 23 and 25. The record `r30-tp3-001-forced-schedule` of the same
register (from `experiments/rule30/tp3-001-forced-phase/RESULTS.md`, marked proved) derives these values of column $-1$
from the rule at column 0, as step 6 does, and `col_m1_evolve` proves them here for every row; that record shows that 8
is least for them by the right half black on the cells 5 to 9 and 12, which is `wit0` here, and uses the values in an
analysis of the left half that this module does not address. The repository is not refereed, so these results are
reported here as its claims, with the proofs it gives, and this module checks the forcing and the values of column $-1$
in Lean, with one bound for all start phases. What is new here is that formalization, with the onsets of the three start
phases as theorems and their sharpness (`phase_zero_sharp`); for $001$, [SmallHalf001](SmallHalf001.md) adds a right
half of 25 cells that never enters the kit's `t001`, and [NarrowTrap001](NarrowTrap001.md) the trap `n111`. Within this
repository, [ThreeRuns](ThreeRuns.md) constrains column 1 at the second white step, where it is not eventually constant,
from step 46 on, and [the reading constraints](../../findings/columns/reading-constraints.md) list it with the kit's
`skeleton_001` among the constraints on column 1 beside $001$. Entry into a trap of $001$ ([Traps001](Traps001.md)), in
which column 1 at both white steps is a function of a label that repeats, is a different statement, and this module does
not address it.

## Reproduce

```bash
python -m computations.skeleton_onset lean > Rule30Open/Columns/PhaseZero001.lean   # the module, byte for byte
python -m computations.skeleton_onset check        # the module is what the computation prints
python -m computations.skeleton_onset cones 001 26  # step 5: the cones to step 26 (about 7 s)
python -m computations.skeleton_onset strip 001 4 20  # step 4: the strips of 4 to 20 columns (about 5 s)
python -m computations.skeleton_onset periods 4 16  # step 4: one period at a time, three free columns
python -m computations.skeleton_onset prefixes      # steps 3 and 4: the closure of A and the moves of the prefixes
```

`tests/test_skeleton_onset.py` checks the cones to step 13 against every row run cell by cell, the strip and period
relaxations against naive greatest fixed points and backward layers, what the free column can do forever in the strip
against a search of the graph of states, the tables of the module against the conditions of `nodeOK` with the windows
stepped cell by cell, the text of the module against its template, and the witnesses and 2,000 random halves against
direct runs.
