---
title: The center column is not 2^18-periodic from 2^17, by a kernel run of the past light cone of c(393,216), so the first rung of Problem 3 holds in Lean at every level up to 18
category: complexity
problems: [3, 1]
status: proved
lean: Rule30Open.Complexity.CenterRung18
headline: [rung_eighteen, center_rung_le_eighteen, center_window_time_le_eighteen, gamma_rung_le_eighteen, CenterRung18.center_131072, CenterRung18.center_393216]
kit: refines
kit_modules: [Rule30Problem3, Rule30Window, Rule30FactorWindow, Rule30Prize]
evidence: [computations/center_rung.py, tests/test_center_rung.py]
---

# The center column is not 2^18-periodic from 2^17, by a kernel run of the past light cone of c(393,216), so the first rung of Problem 3 holds in Lean at every level up to 18

The first rung of Problem 3 at level $k$ asks for a time $m \ge 2^{k-1}$ with $c(m) \ne c(m + 2^k)$, where $c$ is the
center column ([restricted models](../../negative-results/complexity/restricted-models.md)). For $k \le 17$ it holds in
Lean through the window bound of [WideWindow](../Columns/WideWindow.md) (`center_rung_le_seventeen` of
[BinomialDuality](BinomialDuality.md)). At level 18 the least witness is $m = 2^{17} = 131{,}072$, with
$c(131{,}072) = 0$ and $c(393{,}216) = 1$. This module has the Lean kernel compute both cells: it runs the past light
cone of cell 0 at time 393,216 from the single black cell in 22 parts with the step laws of
[PackedCone](PackedCone.md). So the rung holds at every level up to 18, and with it the window time bound of
[PairReading](PairReading.md) for $1 \le a \le 18$ and the dual statement for the binomial transform $\gamma$.

## Statement

- `CenterRung18.center_131072`, `CenterRung18.center_393216`, `rung_eighteen`: $c(131{,}072) = 0$,
  $c(393{,}216) = 1$, so $c(131{,}072 + 2^{18}) \ne c(131{,}072)$.
- `center_rung_le_eighteen`: for every $k \le 17$ there is $t \ge 2^k$ with $c(t + 2^{k+1}) \ne c(t)$, that is, the
  rung at every level $k + 1 \le 18$.
- `center_window_time_le_eighteen`: for every machine of the kit's model (`Rule30Problem3.Machine`) that computes $c$
  with time $T$, every $1 \le a \le 18$ and every $A \ge 2^{a-1}$, some $n$ with $A \le n < A + 2^a$ has
  $T(n) \ge a + 1$.
- `gamma_rung_le_eighteen`: for every $k \le 17$ there is $n \ge 2^{k+1}$ with $\gamma(n + 2^k) \ne \gamma(n)$.

All are about the single black cell, through the official `Rule30Prize.center`.

## Argument

For $k \le 16$, `center_rung_le_seventeen` gives the witness. For $k = 17$ the witness is $t = 131{,}072$, and the two
cells are computed. The cell $c(393{,}216)$ depends only on the cells $[-(393{,}216 - s), 393{,}216 - s]$ of row $s$,
and the row of the single black cell has the cells $[-s, s]$, so the run has two halves. Up to time
$196{,}608 = 393{,}216 / 2$ the kernel steps whole rows, which grow by one cell a side per step; from there it steps
the window of the past light cone, which loses one cell a side per step, down to the single cell at time 393,216. The
row at time 131,072 is one of the checkpoints, and $c(131{,}072)$ is its middle bit.

The run is cut at 21 checkpoints so that no single kernel computation holds all of it. Whole-row parts end at times
63,240, 89,432, 109,528, 126,472, 131,072, 145,528, 158,672, 170,808, 182,136, 192,800 and 196,608, and window parts at
206,776, 217,496, 228,872, 241,040, 254,176, 268,560, 284,600, 303,008, 325,176, 354,568 and 393,216; each part costs
at most $4 \cdot 10^9$ bit-steps (one cell of the packed number for one step), about $8.2 \cdot 10^{10}$ in all. Each
part is one equality between concrete numbers, a loop of eight-step rounds applied to the literal at one checkpoint
equal to the literal at the next. The checkpoint lemmas of PackedCone (`single_row_next`, `cone_win_next`) chain these
into `singleRow 131072 = R131072` and `coneWin 393216 0 = V393216`, and `center_of_row` and `center_of_cone_win` read
the two cells off them.

`center_window_time_le_eighteen` follows as in PairReading: if every input of a window $[A, A + 2^a)$ above
$2^{a-1}$ took at most $a$ steps, $c$ would be $2^a$-periodic from $2^{a-1}$ (`window_period`), against the rung at
level $a$. `gamma_rung_le_eighteen` is `center_binomial_rung_iff` of BinomialDuality applied to the rung.

## In Lean

`computations/center_rung.py` prints the module. It holds the 12 packed rows `R<s>` (`R0` and the 11 checkpoints of
the whole rows) and the 11 windows `V<s>`, 5,628,380 bits of literals written as hexadecimal pieces of 16,384 bits
joined by `|||` and `<<<`, because the time Lean takes to read one literal grows faster than linearly in its length;
the file has 1,424,866 bytes. Each part is a theorem `part<s>` (`expLoop m R = R'`) or `wpart<s>`
(`shrLoop m R % 2 ^ W' = R'`) proved by `decide +kernel`, and `row<s>` and `win<s>` chain them. The module sets
`set_option Elab.async false`, so that the kernel checks run one after another. `lake env lean
Rule30Open/Complexity/CenterRung18.lean` checks it in 76 s with a peak of 2,529 MB, and `lake build
Rule30Open.Complexity.CenterRung18` builds it in 120 s with a peak of 2,526 MB, both with a load average between 7.6
and 10 on 4 cores. `rung_eighteen`, `center_131072` and `center_393216` use only `propext` and `Quot.sound`; the
other three headline theorems use `propext`, `Classical.choice` and `Quot.sound`.

The same generator prints the certificates of levels 19 and 20, with the witnesses $2^{18} = 262{,}144$
($c(262{,}144) = 1$, $c(786{,}432) = 0$) and $2^{19} + 128 = 524{,}416$ ($c(524{,}416) = 1$, $c(1{,}572{,}992) = 0$),
the least witness at level 20 divisible by 16 (the least is $2^{19} + 1$; the schedule reads the center at multiples of
8 and needs an apex divisible by 16). `python -m computations.center_rung --cells 19` and `--cells 20` print these
cells, and the printed modules state them as `center_<m>`. Those two modules are not part of the repository. The three
levels, with the times taken at a load average between 6.5 and 13.5 on 4 cores:

| level | apex | parts | bit-steps | file | printed in | kernel check (`lake env lean`) |
|---|---|---|---|---|---|---|
| 18 | 393,216 | 11 + 11 | $8.2 \cdot 10^{10}$ | 1.4 MB | 7.5 s | 76 s, 2,529 MB |
| 19 | 786,432 | 33 + 33 | $3.2 \cdot 10^{11}$ | 8.5 MB | 33 s | 184 s, 3,095 MB |
| 20 | 1,572,992 | 128 + 126 | $1.2 \cdot 10^{12}$ | 67 MB | 165 s | 821 s, 3,779 MB |

As a computed fact, the kernel accepts the printed level-19 and level-20 modules, whose `center_rung_le_nineteen`,
`center_window_time_le_nineteen` and `gamma_rung_le_nineteen`, and `center_rung_le_twenty`,
`center_window_time_le_twenty` and `gamma_rung_le_twenty`, use only `propext`, `Classical.choice` and `Quot.sound`. The
Lean claim of the repository stays at level 18. The rung itself is computed up to level 23 in [restricted
models](../../negative-results/complexity/restricted-models.md).

`tests/test_center_rung.py` checks the literals of a small certificate (apex 2,048), and the center cells that
`--cells` prints for a small level, against rows stepped one at a time by `computations/rule30.py`, parses the
generated text back, and checks that the generator prints exactly the module in the repository from the literals in its
file, without recomputing the level-18 cone.

## Relation to the kit

The kit's `Rule30Problem3` has the machine model and `Computes`, and its `Rule30Window` the packed rows that
[LongWindow](../Columns/LongWindow.md) and [WideWindow](../Columns/WideWindow.md) extend. The pinned kit's window bound
$T + P \ge 16{,}359$ (`Rule30FactorWindow`) excludes the period $2^k$ from $2^{k-1}$ for $k \le 13$ without stating the
rung, and the kit's main branch states it for $k \le 13$ (`Rule30Problem3Bounds.time_unbounded_le_thirteen`).
WideWindow gives the rung for $k \le 17$ (`center_rung_le_seventeen` of [BinomialDuality](BinomialDuality.md)). This
module extends it to $k = 18$, five levels beyond the kit's $k \le 13$, with a different certificate: the past light
cone of one late cell instead of a window of consecutive cells.

## Reproduce

```bash
python -m computations.center_rung --lean 18 > Rule30Open/Complexity/CenterRung18.lean    # about 10 s
lake build Rule30Open.Complexity.CenterRung18                                                # 1 to 2 minutes, 2.5 GB
python -m computations.center_rung --cells 19                                                # about 1 minute
python -m computations.center_rung --lean 19 > /tmp/CenterRung19.lean                       # about 1 minute, 8.5 MB
lake env lean /tmp/CenterRung19.lean                                                         # about 3 minutes, 3.1 GB
python -m computations.center_rung --cells 20                                                # about 4 minutes
python -m computations.center_rung --lean 20 > /tmp/CenterRung20.lean                       # about 3 minutes, 67 MB
lake env lean /tmp/CenterRung20.lean                                                         # about 14 minutes, 3.8 GB
python -m pytest tests/test_center_rung.py
```
