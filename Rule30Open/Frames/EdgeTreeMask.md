---
title: The branch-tree checker on bit masks is sound for every power-of-two period, and its kernel evaluation at period 64 classifies the codes of period 64 with a black edge cell and the rows that return at the speed of light after a time not divisible by 128
category: frames
problems: [3]
status: proved
lean: Rule30Open.Frames.EdgeTreeMask
headline: [Frames.EdgeTreeMask.deadM_sound, Frames.EdgeTreeMask.period_64, Frames.EdgeTreeMask.rain_of_return_128]
kit: refines
kit_modules: [Rule30FrozenRuler, Rule30EdgeStaircases]
---

# The branch-tree checker on bit masks is sound for every power-of-two period, and its kernel evaluation at period 64 classifies the codes of period 64 with a black edge cell and the rows that return at the speed of light after a time not divisible by 128

For an edge code $c$ (the kit's `Rule30FrozenRuler.T`, the 2-adic map $\Phi(y) = y \oplus (2y \lor 4y)$), column $e$
is $\mathrm{col}\ c\ e\ i$, bit $e$ of $\mathrm{iter}\ i\ c$ ([EdgeTree](EdgeTree.md)). [EdgeTreeCheck](EdgeTreeCheck.md)
reads the first $L$ values of a column as a list and explores the branch tree at period 32. Here, for $L = 2^k$, they
are the bits of one number, $\mathrm{mask}\ f\ L = \sum_{i < L} f(i)\, 2^i$, so that the kernel's accelerated arithmetic
on numbers does the work, and period 64 comes within reach.

## Statement

- `parM k x`: bit 0 of `foldR k x`, which XORs $x$ with itself shifted right by $2^{k-1}, \dots, 2, 1$ in turn. It is
  the parity of bits $0, \dots, 2^k - 1$ of $x$ (`parM_eq`).
- `integM k b g`: the $2^k$ bits that start at $b$ and flip after each set bit of $g$ (`integM_testBit`). Bit $j$ of
  `foldL k g`, which XORs $g$ with itself shifted left by $1, 2, \dots, 2^{k-1}$ in turn, is the parity of bits
  $0, \dots, j$ of $g$ for $j < 2^k$; `integM` moves it up one bit, complements it when $b$ is black, and keeps $2^k$
  bits.
- `deadM k n v w`: the checker `dead` of EdgeTreeCheck on masks. It returns true when $w \lor v$ has odd parity or both
  candidates for the next column are dead with one less unit of fuel, and false when the fuel is 0.
- `deadM_sound`: for every $k$ and every code with $\mathrm{iter}\ 2^k\ c = c$, no pair of consecutive columns
  $(\mathrm{mask}(\mathrm{col}\ c\ e), \mathrm{mask}(\mathrm{col}\ c\ (e+1)))$ is dead, for any fuel.
- `period_64`: if $c(0) = 1$ and $\mathrm{iter}\ 64\ c = c$, then $c$ is `rainA` or `rainB`.
- `rain_of_return_128`: a row white right of a black cell $r$ that returns after $L$ steps moved $L$ cells right, with
  $L \bmod 128 \ne 0$, has the edge code `rainA` or `rainB` at $r$: it is a rain row. This extends EdgeTreeCheck's
  `rain_of_return_64` from $L \bmod 64 \ne 0$.

## Argument

1. **Windows.** `xr f i n` is the parity of $f(i), \dots, f(i + n - 1)$, and `pw f j n` is the parity of the first $n$
   of $f(j), f(j - 1), \dots, f(0)$. Both split at any length (`xr_add`, `pw_add`), and once $n > j$ the second is the
   parity of $f(0), \dots, f(j)$ (`pw_big`).
2. **Folds.** Shifting right by $s$ and XORing makes bit $j$ the parity of bits $j$ and $j + s$ (`xs_testBit`), so by
   `xr_add` the $k$ right folds make bit $i$ the parity of the $2^k$ bits from $i$ on (`foldR_testBit`). Shifting left
   by $s$ and XORing makes bit $j$ the parity of bit $j$ and, when $j \ge s$, bit $j - s$ (`xl_testBit`), so by
   `pw_add` the $k$ left folds make bit $j$ the parity of the first $2^k$ of bits $j, j - 1, \dots, 0$
   (`foldL_testBit`), which for $j < 2^k$ is all of them.
3. **Masks.** Bit $i$ of $\mathrm{mask}\ f\ n$ is $f(i)$ for $i < n$ and 0 beyond (`mask_testBit`). So the OR of two
   masks is the mask of the OR (`mask_or`), and `parM` of a mask is the parity of its $2^k$ values (`parM_mask`). If
   $x(i + 1) = x(i) \oplus g(i)$, then $x(i)$ is $x(0)$ XOR the parity of $g(0), \dots, g(i - 1)$ (`integ_xr`), so
   `integM k (x 0) (mask g)` is the mask of $x$ (`integM_mask`).
4. **Soundness**, by induction on the fuel, as in EdgeTreeCheck. Periodicity makes column $e + 2$ close up, so the
   parity of its input is even, and its mask is the candidate that `integM` builds from its own first value. That
   candidate is dead with less fuel only if the induction hypothesis fails at column $e + 1$.
5. **Period 64.** By `EdgeTree.rain_or_branch` a code with bit 0 black is rain or has a branch state at some column
   $j$: column $j$ alternates and column $j + 1$ equals it. Their masks are then the alternating mask from white or
   from black (`mask_alt`). The kernel evaluates `deadM 6 104` at both to true (`decide +kernel`, `deadM_false` and
   `deadM_true`, about 45 seconds each); the tree has 85,887 nodes and depth 103, per [the light-return
   words](../../findings/frames/light-return-words.md). That contradicts `deadM_sound`.
6. **Rows.** $L \bmod 128 \ne 0$ means $L = 2^a q$ with $q$ odd and $a \le 6$ (`LightReturnClassified.factor_of_mod`
   for $a \le 4$, and $a = 5, 6$ directly). The row returns after $2^a$ steps ([LightReturnRows](LightReturnRows.md)),
   so its code has period dividing 64, and `period_64` applies.

## Limits

Period 128 needs fuel above the depth 2,032 of a tree of 71,690,879 nodes ([edge periodic
points](../../findings/frames/edge-periodic-points.md)), about 835 times the nodes of period 64: at the speed of the
period-64 evaluation, about ten hours of kernel time per branch state, by estimate (not measured), and more memory
than one kernel check can hold. [EdgeTreeOrbit](EdgeTreeOrbit.md) walks one subtree per orbit of the time rotations,
1,121,550 nodes, in chunks, and gives period 128 and every return time not divisible by 256.
