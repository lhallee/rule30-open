---
title: The window beside a column with a rare value is carried in sets of windows across classes of gaps
category: columns
problems: [1]
status: proved
lean: Rule30Open.Columns.SparseGaps
headline: [SparseGaps.gap_sound, SparseGaps.chain_sound, SparseGaps.final_sound, SparseGaps.chain_exists, SparseGaps.first_repeats, SparseGaps.first_repeats_rare]
kit: new
kit_modules: [Rule30WhiteEndNine, Rule30StripCertificates]
evidence: [computations/sparse_gaps.py]
---

# The window beside a column with a rare value is carried in sets of windows across classes of gaps

Let column $k$ read a value $v$, the rare value, at times $x_0 < x_1 < \dots$ and $\lnot v$ strictly between them. The
window of $K$ cells right of the column, $k + 1, \dots, k + K$, with the cell beyond them free, is carried from one rare
time to the next as a set of windows. Gaps of $N$ steps or more share one class, whose set is closed under the steps of
$\lnot v$, so finitely many sets cover gaps of every length. A recursion over consecutive gaps whose sum is at least
$M$ gives, after such a chain of $L$ gaps between rare times, a set of windows for each class of the last gap, and a
check in the kernel then fixes the first window cell after the chain as a function of the class of the last gap and of
the steps since. A column that repeats with period $P \ge M + 2$ and reads $v$ once or twice in a period has such
chains before every late time, so the check makes column $k + 1$ repeat with it. [SparseOnes](SparseOnes.md) and
[SparseZeros](SparseZeros.md) apply this to the rare values 1 and 0.

Carrying sets of windows across a chain of gaps whose consecutive pairs are bounded below is the method of
[skryl/rule30](https://github.com/skryl/rule30) (`Rule30/CenterTwo.lean`) for four gaps between 1s. Here it is written
on the bit-game image `post`, for either rare value, with the gaps in classes and a closed top class.

## Statement

Fix a row `init`, a column $k$, a width $K \ge 1$, a rare value $v$, a bound $M$, a top class $N$, a fuel for the
closures and a number $L$ of levels. A gap of $g$ steps has class $\min(g, N)$.

1. `gap_sound`: if column $k$ reads $v$ at $x$ with its window in the set $Z$, and $\lnot v$ at $x + 1, \dots, x + g$,
   then the window at $x + 1 + g$ lies in `gapSet v K N fuel Z (min g N)`, provided the set of class $N$ is closed
   under steps of $\lnot v$ when $g \ge N$.
2. `chain_sound`: a chain of rare times (`Chain`) is a sequence $x_0 < \dots < x_L$ at which column $k$ reads $v$, with
   $\lnot v$ strictly between consecutive ones and $x_{i+2} - x_i \ge M + 2$, that is, any two consecutive gaps
   together at least $M$ steps. If the sets of class $N$ of the levels $1, \dots, L$ are closed (`levelsClosed`), the
   window at $x_j$ lies in the set of level $j$ at the class of the gap $x_j - x_{j-1} - 1$, for $1 \le j \le L$.
3. `final_sound`: if `check v K M N fuel L need want` holds, $L \ge 1$, $x$ is a chain and column $k$ reads $\lnot v$
   strictly between $x_L$ and $t > x_L$, then cell $k + 1$ at $t$ is $\mathrm{want}(h, i)$ wherever
   $\mathrm{need}(h, i)$ holds, with $h = \min(x_L - x_{L-1} - 1, N)$ and $i = \min(t - x_L - 1, N)$.
4. `chain_exists`: if column $k$ repeats with period $P \ge M + 2$ from $T$ on, reads $v$ in every window of $P$ steps
   from $T$ on and never three times within $P$ steps, then for every $L$ and every $t \ge T + (L + 1) P$ there is a
   chain $x_0 < \dots < x_L$ with $T \le x_0$, $x_L < t \le x_L + P$ and $\lnot v$ strictly between $x_L$ and $t$.
5. `first_repeats`: under the hypotheses of 4, if the check passes with `need` always true and $L \ge 1$, column $k + 1$
   repeats with period $P$ from $T + (L + 1) P$ on.
6. `first_repeats_rare`: under the hypotheses of 4, if the check passes with `need` the fit `compat M N` of the two
   classes and $L \ge 1$, then $a_{t+P}(k + 1) = a_t(k + 1)$ at every $t \ge T + (L + 1) P$ at which column $k$ reads
   $v$.

## Argument

1. **One step.** A set of windows is one number with a bit for each window. Its image beside a column reading $c$ holds
   the windows one step after its own, for both values of the free cell: this is the bit-game image `post` of
   [BitGame](BitGame.md) on the block $[c]$ of one phase, and its soundness `post_sound` gives `img_sound`. So $n$
   images of a set that holds the window hold the window $n$ steps later, while the column reads $c$ (`run_sound`).
2. **Gaps.** A set that holds its own image keeps the window for as long as the column reads $c$ (`closed_stays`). For a
   gap of $g < N$ steps the set is the $g$-th image of $\lnot v$ after the image of $v$; for $g \ge N$ it is a set that
   holds the $N$-th image and its own image, which then holds every later one (`gap_sound`). `close` adds images until
   the set holds its own image, within the fuel, and `closed` checks that it does.
3. **Levels.** The classes $h$ and $g$ of two consecutive gaps of a chain fit: $h + g \ge M$, or one of them is $N$
   (`compat_of_sum`). Level 0 is every window, and level $j + 1$ at class $g$ is the set of a gap of class $g$ from the
   union of the sets of level $j$ at the classes that fit $g$ (`union`, `nextLevel`). Induction along the chain gives
   `chain_sound`; the first gap uses the set of class $N$ of level 0, which holds every window.
4. **The first cell.** `firstIs` asks that every window of a set have first cell $b$, by a mask of the bit of cell
   $k + 1$. `check` asks that the sets of class $N$ be closed, and that for every class $h$ of the last gap and every
   class $i \le N$ of the steps since, with $\mathrm{need}(h, i)$, the windows reached have first cell
   $\mathrm{want}(h, i)$. Statements 2 and 1 then give `final_sound`.
5. **Chains in a repeating column.** If every window of $P$ steps from $T$ holds a $v$, there is a last $v$ before every
   time (`last_rare`). Taking the last one before $t$, then the last one before it, and so on, gives a chain
   (`chain_exists`): three consecutive rare times $x_i < x_{i+1} < x_{i+2}$ have $x_{i+2} \ge x_i + P$, since otherwise
   they would be three $v$ within $P$ steps. A chain moved by $P$ is a chain (`Chain.shift`).
6. **Repeating.** For $t \ge T + (L + 1) P$, take the chain before $t$ and its move by $P$, which ends before $t + P$.
   Both have the same last gap and the same number of steps since, so `final_sound` gives the same cell at $t$ and at
   $t + P$ (`first_repeats`). When $t$ is itself a rare time, the previous two rare times $x_{L-1} < x_L$ have
   $x_{L-1} + P \le t$, so the last gap and the steps since $x_L$ fit, which is the `need` of `first_repeats_rare`.

The counting lemmas turn one or two $v$ in a period into the hypotheses of 4: `count` counts the $v$ in a range,
`countP_true` and `countP_false` match it with the counts of the headline theorems, `count_window` moves the count along
a repeating column, and `rare_everywhere`, `rare_sparse` and `never_of_zero` give the three cases.

## Top classes

The sets of windows over-approximate in three places: every window at the first rare time, the free cell beyond the
window, and the classes. With a top class $N \ge M$ the classes lose nothing. Images, runs and closures commute with
unions; the set of class $N$ is the union of the sets after every gap of $N$ steps or more; and two classes fit exactly
when gaps of those classes sum to at least $M$, since a gap of class $N$ alone holds $M$ steps. So each set of a level
is the union, over the chains of gaps that its class stands for, of the windows those chains reach from every window.
If the first window cell takes both values at classes $h, i < N$, it does so after chains with a last gap of exactly $h$
steps and $i$ steps since. The sets of any other top class $N'$ hold the windows of those chains at the classes
$\min(h, N')$ and $\min(i, N')$, and when `need` is the fit `compat M N`, that pair fits under $N'$ too, since
$h + i \ge M$. So the check fails at every top class with the same $K$, $M$ and $L$. The command
`python -m computations.sparse_gaps --scan` marks such failures, and [SparseOnes](SparseOnes.md) and
[SparseZeros](SparseZeros.md) use them to say which parameters their certificates need.

## In Lean

`Rule30Open.Columns.SparseGaps`, in the namespace `Rule30Open.SparseGaps`: `img`, `img_sound`, `run`, `run_sound` for
the steps; `closed`, `closed_spec`, `closed_stays`, `close`, `close_mem` for the closures; `gapSet`, `gap_sound` for the
gaps; `compat`, `compat_of_sum`, `compat_top`, `union`, `union_mem`, `nextLevel`, `level`, `level_succ_getD`,
`level_zero_mem` for the levels; `Chain`, `levelsClosed`, `levelsClosed_spec`, `mid_run`, `chain_sound`; `firstIs`,
`firstIs_spec`, `check`, `final_sound`; `count` and its lemmas; `per_iter`, `count_window`, `rare_everywhere`,
`rare_sparse`, `never_of_zero`; `last_rare`, `Chain.mono`, `chain_exists`, `Chain.shift`; `first_repeats` and
`first_repeats_rare`. The module has no kernel computation of its own; its checks are in SparseOnes and SparseZeros.
It builds in 2.2 to 2.3 seconds with a peak of 375 MB (`lean` on the module, on a shared machine of 4 cores).

## Relation to the kit

The kit's `Rule30WhiteEndNine` excludes $1\,0^q$ for every $q \ge 9$ by pumping over the white run: sets of strips that
hold the image after $M$ white steps and are closed under white steps cover every $q \ge M$ with one check (`pumpSet`,
`pumpCheck`). The class $N$ here is the same device, applied to every gap of a chain. The kit has no recursion over
several gaps of different lengths with a bound on consecutive pairs, which a column with two rare values in a period
needs; that recursion is the method of skryl/rule30 above. The windows and their steps are those of
`Rule30StripCertificates`, through `codeFrom` of [GameBlocks](GameBlocks.md) and `post` of [BitGame](BitGame.md).
