---
title: On the single seed's first 2^22 times, every cutoff up to 4,060,841 has witnesses of the kit's return hypothesis for every modulus from 2 to 16, at western widths 19, 24 and 32, with waits 1.25 to 1.39 times those of uniform words, at width 19 near what clustered coincidences predict
category: columns
problems: [1]
status: computed
formalization: not-applicable
evidence: [computations/western_returns.py]
---

# On the single seed's first 2^22 times, every cutoff up to 4,060,841 has witnesses of the kit's return hypothesis for every modulus from 2 to 16, at western widths 19, 24 and 32, with waits 1.25 to 1.39 times those of uniform words, at width 19 near what clustered coincidences predict

The kit's main branch at commit
[55fc21d](https://github.com/WolframInstitute/Rule30PrizeKit/tree/55fc21dd667703ebe1ad6c7f1924696ea774bd68) proves in
[`Rule30WesternPhaseReturns`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/55fc21dd667703ebe1ad6c7f1924696ea774bd68/lean/Ruliology/CellularAutomata/Rule30WesternPhaseReturns.lean)
that its open hypothesis `CoprimeReturns` excludes every eventual period of the center column from 2 to 8
(`no_short_period_of_returns`), and the [western phase classes](western-phase-classes.md) extend that to most
necklaces of period up to 16. The hypothesis says that after every cutoff $T$ and for every $g > 1$ there are times
$T \le s < t$ at which the single seed's western words, the cells $-1, \ldots, -19$, are equal and $g \nmid t - s$.
Write $W_g(T)$ for the wait: the least such $t$, minus $T$. On the first $2^{22} = 4{,}194{,}304$ times, for western
words of $n = 19$, 24 and 32 cells and every $g$ from 2 to 16:

- **Witnesses.** Every cutoff up to 4,191,264 at width 19, 4,187,730 at width 24 and 4,060,841 at width 32 has a pair
  $s < t$ below $2^{22}$, for every $g$.
- **Waits.** Over the cutoffs $T \le 4{,}000{,}000$ at widths 19 and 24 and $T \le 3{,}500{,}000$ at width 32, the
  longest wait is 6,716 at width 19 (for $g = 2$, at $T = 3{,}675{,}418$), 32,247 at width 24 ($g = 2$,
  $T = 394{,}162$) and 406,683 at width 32 ($g = 7$, $T = 2{,}516{,}115$). The mean wait for $g = 2$ is 1,647.2,
  9,682.0 and 145,061.9.
- **Against uniform words.** For words drawn independently and uniformly from $2^n$ values, the mean wait is about
  $\sqrt{\pi 2^n / (2 (1 - 1/g))}$, 1,283.4 for $n = 19$, $g = 2$. The orbit's mean wait is 1.274 to 1.298 times this
  at width 19, 1.315 to 1.340 times at width 24 and 1.249 to 1.389 times at width 32, over the 15 moduli. Three draws
  of uniform 19-bit words, as many as the times, give 0.985 to 1.012.
- **Clustered coincidences.** Of the 16,775,523 pairs of times with equal 19-cell words (uniform words would give
  16,777,204 on average), 6,293,149, a fraction 0.3751, also have equal words one step later; at width 24 the pairs are
  525,258 (against 524,288) and the fraction is 0.3754. Runs of coincidences of mean length $1/(1 - 0.375) = 1.6$ keep
  their lag, so they serve a modulus once; counting each run as one coincidence, a heuristic, lengthens the waits by
  about $\sqrt{1.6} = 1.265$.
- **Returns after one step.** The 19-cell word returns after one step at 22 times, in 9 runs of consecutive times, the
  last at 3,526,272: at 5 the 21 cells $-20, \ldots, 0$ are white, at 9 striped with the black cells at the odd
  distances, and at 8 at the even distances, the segments of
  [WesternReturns](../../Rule30Open/Columns/WesternReturns.md) (`western_lag_one`). Uniform 21-cell words at each time
  would give 8.0 such times.

## Method

[computations/western_cells.c](../../computations/western_cells.c) runs the single seed bit-sliced on the past
light cone of the cells $-63, \ldots, 0$ and writes them at every time, so every width up to 62 is read from one run;
the tests check all 64 cells of the first 400 times against rows stepped with `step`. For a modulus $g$,
[computations/western_returns.py](../../computations/western_returns.py) finds for every $t$ the latest $s < t$ with
the same word and $g \nmid t - s$: it sorts the times by word, and within a word the latest earlier time of another
residue mod $g$ is the one just before the run of times that share the residue of $t$. With $M(t)$ the largest such
$s$ over the times up to $t$, the least $t$ that serves the cutoff $T$ is the least $t$ with $M(t) \ge T$. The tests
check both against searches over all pairs of times on random words of three bits, and the counts of equal and
continuing pairs against a count over all pairs.

**The uniform model.** Among $m$ new uniform words, a pair that is equal and has a lag that $g$ misses turns up with
probability about $1 - \exp(-m^2 (1 - 1/g) / 2^{n+1})$, which gives the mean wait above; the three uniform draws
check the formula.

**Why 3/8.** If the words at $s$ and $t$ are equal, the words at $s + 1$ and $t + 1$ are equal exactly when cell
$-(n + 1)$ agrees at $s$ and $t$ and, if cell $-1$ is white, the center agrees too, since Rule 30 is
$x' = x_{-1} \oplus (x \lor x_{+1})$. If those cells behave like fair coins this happens with probability
$\frac{1}{2} \cdot \frac{3}{4} = \frac{3}{8}$. This is a heuristic; the measured fractions are 0.3751 and 0.3754.

## What it means

The hypothesis holds over this range, as it would for uniform words, so these numbers neither support an eventual
period nor bring a proof closer: `CoprimeReturns` is a statement about every cutoff. The orbit's waits run 25 to 39
percent longer than a uniform model's, and clustering accounts for most of it at width 19, where it predicts 1.265
against 1.27 to 1.30; at width 24 the waits run a little longer still, and at width 32, where the waits are about
$10^5$ and the range holds few independent ones, the ratio spreads over the moduli. Returns after one step, which by
[WesternReturns](../../Rule30Open/Columns/WesternReturns.md) would give the hypothesis if they kept occurring, occur
here, but only at 22 times in 9 runs.

## Reproduce

```bash
python -m computations.western_returns                   # simulates 2^22 times, then all of the above
python -m computations.western_returns --keep w.bin      # the same, keeping the cells in w.bin (32 MB)
python -m computations.western_returns --load w.bin      # from kept cells
```

The first command takes 3 to 6 minutes and 0.8 GB on one core of a shared machine of 4 cores, about half of it in the
simulation; from kept cells the rest takes 2 to 3.5 minutes. The file of cells is not kept in the repository.
