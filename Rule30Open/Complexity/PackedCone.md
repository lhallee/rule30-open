---
title: Rows of Rule 30 packed into natural numbers step by three bitwise operations, whole rows for every finite starting row and windows of the past light cone of one cell for every starting row, so the kernel can run a light cone between checkpoint literals
category: complexity
problems: [1, 3]
status: proved
lean: Rule30Open.Complexity.PackedCone
headline: [PackedCone.evolve_white_outside, PackedCone.exp_iter, PackedCone.shr_iter_mod, PackedCone.expLoop_eq, PackedCone.shrLoop_eq, PackedCone.row_next, PackedCone.win_next, PackedCone.single_row_next, PackedCone.cone_win_next, PackedCone.center_of_row, PackedCone.center_of_cone_win]
kit: refines
kit_modules: [Rule30Window, Rule30LightCone, Rule30Prize]
---

# Rows of Rule 30 packed into natural numbers step by three bitwise operations, whole rows for every finite starting row and windows of the past light cone of one cell for every starting row, so the kernel can run a light cone between checkpoint literals

To read one center cell $c(n)$ the kernel does not need whole rows. Up to time $n/2$ the row of the single black cell
has $2s + 1$ cells and grows by one cell a side per step; from then on only the cells that can still reach cell 0 at
time $n$ matter, the window $[-(n - s), n - s]$ of row $s$, which loses one cell a side per step. This module packs both
kinds of row into natural numbers and proves that three bitwise operations make one step of each: of the whole row for
every finite starting row, and of a window of the past light cone for every starting row. A certificate built on it,
such as [CenterRung18](CenterRung18.md), states only equalities between a loop of steps applied to one literal and the
next literal, each checked by `decide +kernel`.

## Statement

For $f : \mathbb{Z} \to \{0, 1\}$ let $\mathrm{enc}(f, \ell, W) = \sum_{b < W} f(\ell + b)\, 2^b$, the cells
$f(\ell), \dots, f(\ell + W - 1)$ in bits $0, \dots, W - 1$ (`enc f lo W`, read back by `testBit_enc`). Write $x_t$
for the row at time $t$ from the starting row $x$ (`evolve x t`), and
$$E(X) = (X \ll 2) \oplus ((X \ll 1) \vee X), \qquad S(X) = X \oplus ((X \gg 1) \vee (X \gg 2))$$
(`expStep`, `shrStep`), with $\oplus$, $\vee$ and the shifts acting on binary digits.

- `evolve_white_outside`: if $x$ is white outside $[\ell, \ell + w]$, then $x_t$ is white outside
  $[\ell - t, \ell + w + t]$.
- `exp_iter`: for such $x$, $E^j\,\mathrm{enc}(x_s, \ell - s, w + 2s + 1) = \mathrm{enc}(x_{s+j}, \ell - s - j,
  w + 2(s + j) + 1)$: the whole row, with its left end at bit 0.
- `shr_iter_mod`: for every $x$ and $2j \le W$, $S^j\,\mathrm{enc}(x_s, \ell, W) \bmod 2^{W - 2j} =
  \mathrm{enc}(x_{s+j}, \ell + j, W - 2j)$: a window, cut to the cells it still determines.
- `expLoop_eq`, `shrLoop_eq`: `expLoop m` and `shrLoop m` are $E^{8m}$ and $S^{8m}$, computed in rounds of eight steps
  whose values are forced one round at a time.
- `row_next`, `win_next`: the checkpoint forms for every starting row. If $R = \mathrm{enc}(x_s, \ell - s,
  w + 2s + 1)$ and `expLoop m R` $= R'$, then $R'$ is the packed row at time $s + 8m$; if $R = \mathrm{enc}(x_s, \ell,
  W)$, $16m \le W$ and `shrLoop m R` $\bmod 2^{W - 16m} = R'$, then $R' = \mathrm{enc}(x_{s+8m}, \ell + 8m, W - 16m)$.
- For the single black cell, `singleRow s` is $\mathrm{enc}(x_s, -s, 2s + 1)$ and `coneWin s d` is
  $\mathrm{enc}(x_s, -d, 2d + 1)$, the window $[-d, d]$ of row $s$. `single_row_next`: if `singleRow s` $= R$ and
  `expLoop m R` $= R'$, then `singleRow (s + 8m)` $= R'$. `cone_win_next`: if `coneWin s (d' + 8m)` $= R$ and
  `shrLoop m R` $\bmod 2^{2d' + 1} = R'$, then `coneWin (s + 8m) d'` $= R'$. `center_of_row` and
  `center_of_cone_win`: bit $s$ of `singleRow s` and bit $d$ of `coneWin s d` are the official `Rule30Prize.center s`.

## Argument

Rule 30 sets cell $p$ to $x(p - 1) \oplus (x(p) \vee x(p + 1))$. In a window packed from $\ell$, cell $\ell + b$ sits at
bit $b$, so its neighbors are at bits $b - 1$ and $b + 1$. Shifting the whole number right by one and two places puts
the cells $\ell + b + 1$ and $\ell + b + 2$ at bit $b$, so bit $b$ of $S(X)$ is the new cell $\ell + b + 1$, computed
from cells $\ell + b$, $\ell + b + 1$ and $\ell + b + 2$. The new window starts one cell further right, and its top two
bits read cells outside the old window, so they are cut; after $j$ steps the bits below $W - 2j$ are right
(`shr_iter`, by induction on $j$), which is `shr_iter_mod`. This holds for every starting row, because it never reads
outside the window.

For the whole row, a row white outside $[\ell, \ell + w]$ stays white outside the interval widened by one cell a side
per step (`evolve_white_outside`, by induction on $t$, since three white cells give a white cell). Packed from
$\ell - s$, bit $b$ of $E(X)$ reads bits $b - 2$, $b - 1$ and $b$ of $X$, that is the cells $\ell - s - 1 + b - 1$,
$\ell - s - 1 + b$ and $\ell - s - 1 + b + 1$, the neighbors of the new cell at bit $b$ of the row packed from
$\ell - s - 1$; the cells shifted in at the ends are white, which is why the encoding stays exact without any cut
(`exp_step`, then `exp_iter` by induction).

The loops run eight steps per round and test `Nat.ble 0` on each round's value before going on, as the kit's
`Rule30Window.centerLoop` does; the test is always true, so the loop is $E^{8m}$ or $S^{8m}$ (`expLoop_eq`,
`shrLoop_eq`), and it makes the kernel evaluate each round on a literal instead of building a term of $8m$ nested steps.
The checkpoint lemmas compose these facts, and the reading lemmas take bit $s$ of the row packed from $-s$, or bit $d$
of the window packed from $-d$, which is cell 0, and use `evolve_single_center`.

## In Lean

`enc` is defined by recursion on the width and read back by `testBit_enc`; `iterN` iterates a function, with
`iterN_add` and `iterN_succ'`. `exp_step` is the one place where the argument about the ends of the row is made, by
`Nat.eq_of_testBit_eq` and a case split on the bit position. The single black cell enters through
`single_white_outside` and `single_row_zero` (`singleRow 0 = 1`). `cone_win_next` takes the cut width as a separate
argument `W'` with `2 * d' + 1 = W'`, so that a certificate passes the literal width and the elaborator never unfolds
$2^{2d' + 1}$.

`lake env lean Rule30Open/Complexity/PackedCone.lean` checks the module in 3.4 s with a peak of 321 MB, and
`lake build Rule30Open.Complexity.PackedCone` builds it in 3.7 s with a peak of 332 MB, both with a load average of
about 7 on 4 cores. Every headline theorem uses only `propext` and `Quot.sound`.

## Relation to the kit

The kit's `Rule30Window` packs a row into a natural number with a fixed offset, bit $k$ holding cell $k - K$, steps it
by $(r \ll 1) \oplus (r \vee (r \gg 1))$ (`stepRow`), and proves that, from the single black cell, the packed rows give
`cell` up to time $K$ (`row_testBit`); `centerLoop` collects the center bits. [LongWindow](../Columns/LongWindow.md) and
[WideWindow](../Columns/WideWindow.md) use it from given checkpoint rows. The kit's `Rule30LightCone` has the light cone
unpacked: the cell $(t, p)$ depends only on the initial cells in $[p - t, p + t]$, for every starting row
(`evol_window`), and in block form, block $j$ at time $(k + 1)b$ is a fixed function of the blocks $j - 1$, $j$ and
$j + 1$ at time $kb$ (`block_step`). The window law here is that fact packed into one natural number and stepped by
bitwise operations. This module refines `Rule30Window`: the encoding moves with the light cone, the window form cuts the
row to the past light cone of one cell, the whole-row law holds for every finite starting row and the window law for
every starting row, so a certificate for one cell at time $n$ costs about half of the $n^2$ bit-steps of whole rows
([CenterRung18](CenterRung18.md) gives the counts).
