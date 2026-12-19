---
title: The branch tree walked by orbits of time rotations classifies the codes with a black edge cell of every period not divisible by 256, and the rows that return at the speed of light after such a time
category: frames
problems: [3]
status: proved
lean: Rule30Open.Frames.EdgeTreeOrbit
headline: [Frames.EdgeTreeOrbit.deadO_sound, Frames.EdgeTreeOrbit.deadOT_sound, Frames.EdgeTreeOrbit.period_128, Frames.EdgeTreeOrbit.rain_of_period_256, Frames.EdgeTreeOrbit.rain_of_return_256]
kit: refines
kit_modules: [Rule30FrozenRuler, Rule30EdgeStaircases]
evidence: [computations/edge_tree_orbit.py, tests/test_edge_tree_orbit.py]
---

# The branch tree walked by orbits of time rotations classifies the codes with a black edge cell of every period not divisible by 256, and the rows that return at the speed of light after such a time

[EdgeTreeMask](EdgeTreeMask.md) checks the branch tree of the right-edge map on bit masks and classifies the codes of
period 64. At period 128 the tree has 71,690,879 nodes ([the light-return
words](../../findings/frames/light-return-words.md)), too many for the kernel. Rotating a code in time maps the tree to
itself, so a walk needs only one walk of each orbit of the rotations: 1,121,550 nodes at period 128. This module proves
that walk sound and runs it, cut into chunks that the kernel checks one at a time. So every code with bit 0 black of
a period not divisible by 256 is rain: the right-edge map $\Phi(y) = y \oplus (2y \lor 4y)$ has no odd periodic point
of such a period other than $\pm 1/3$.

## Statement

Notation as in [EdgeTreeMask](EdgeTreeMask.md): $\mathrm{col}\ c\ e\ i$ is bit $e$ of $\mathrm{iter}\ i\ c$, and
$\mathrm{mask}\ f\ n = \sum_{i < n} f(i)\, 2^i$.

- `rotM k s x`: the $2^k$ low bits of $x$ rotated by $s$; bit $i < 2^k$ of the result is bit $(i + s) \bmod 2^k$ of
  $x$.
- `deadO k n s v w`: the walk by orbits. It returns true when $w \lor v$ has odd parity. Otherwise, with $w_0$ and $w_1$
  the next columns from bit 0 white and black (`integM`), it requires either that the rotation by $s$ fix both, and
  then both walks with fuel $n - 1$ and the same $s$, or that it swap them, and then the walk through $w_0$ with
  $2s$. It returns false when neither holds or the fuel is 0.
- `deadO_sound`: for every $k$, $s$, $n$, every code with $\mathrm{iter}\ 2^k\ c = c$ and every $e$ such that the
  rotation by $s$ fixes $\mathrm{mask}(\mathrm{col}\ c\ e)$ and $\mathrm{mask}(\mathrm{col}\ c\ (e + 1))$, the walk
  `deadO k n s` is false at those two masks.
- `deadOT_sound`: `deadOT k n t s v w` walks as `deadO` but returns true at the end of each path of the cut tree `t`,
  whose paths `t.paths` are pairs (length, bits), bit $i$ the choice at level $i$ (`follow` gives the state at the end
  of a path). If it is true and `deadO` is true at the end of every path of `t`, then `deadO k n s v w` is true.
- `period_128`: if $c(0) = 1$ and $\mathrm{iter}\ 128\ c = c$, then $c$ is `rainA` or `rainB`.
- `rain_of_period_256`: if $c(0) = 1$ and $\mathrm{iter}\ L\ c = c$ with $L \bmod 256 \ne 0$, then $c$ is `rainA` or
  `rainB`.
- `rain_of_return_256`: a row white right of a black cell $r$ that returns after $L$ steps moved $L$ cells right, with
  $L \bmod 256 \ne 0$, has the edge code `rainA` or `rainB` at $r$: it is a rain row. This extends EdgeTreeMask's
  `rain_of_return_128` from $L \bmod 128 \ne 0$.

## Argument

1. **Rotations.** The code $\mathrm{iter}\ s\ c$ is $c$ moved $s$ steps on, so its column $j$ is column $j$ of $c$
   read from time $s$ on: for a code of period $2^k$, its mask is the rotation by $s$ of the mask of $c$ (`rot_col`),
   it has period $2^k$ too (`iter_shift_periodic`), and rotating twice by $s$ is rotating by $2s$ (`rot_twice`).
2. **One walk per orbit.** Suppose the rotation by $s$ fixes columns $e$ and $e + 1$ of a code of period $2^k$. The
   input $w \lor v$ of the next column is then fixed too, so the rotation maps the two solutions $w_0, w_1$ to
   solutions, and the checker requires that it fix both or swap them. If it fixes both, the true column $e + 2$ is one
   of them, fixed by the rotation by $s$, and the induction hypothesis applies with $s$. If it swaps them and the true
   column is $w_0$, then the rotation by $2s$ fixes $w_0$ and $w$, and the hypothesis applies with $2s$. If it swaps
   them and the true column is $w_1$, the code $\mathrm{iter}\ s\ c$ has the same columns $e$ and $e + 1$ and takes
   $w_0$ there, so the hypothesis applies to it. Periodicity makes the parity of $w \lor v$ even, as in EdgeTreeMask,
   and fuel 0 is never true. This is `deadO_sound`, by induction on the fuel for all codes at once.
3. **Cuts.** The cut paths form a tree (`CutTree`): a cut ends at `cut`, no path goes below `none`, a segment
   `seg l b t` follows the bits of $b$ for $l + 1$ levels, and `fork` has paths below both children. At a node of
   the walk with a segment or a fork, `deadOT` passes each child the paths below it (`down`), and a path below a
   child, with the child's bit put in front, is a path of the tree (`CutTree.mem_down`); `follow` takes the same
   step, reading no bit where the walk has one child. By induction on the fuel, `deadOT` and `deadO` at the end of
   each path give `deadO` (`deadOT_sound`).
4. **Period 128.** By `EdgeTree.rain_or_branch` a code with bit 0 black is rain or has a branch state at some column
   $j$, whose two masks are the alternating mask from white or from black. A branch state from black becomes one from
   white one step later, for the code $\mathrm{iter}\ 1\ c$, so only the state from white is walked. The rotation by
   2 fixes it (`rot_root`). The kernel evaluates the walk with fuel 2,033, one more than the depth 2,032 of the tree:
   52 chunks (`chunk_0` to `chunk_51`), each the walks from the ends of some of the 286 cut paths, and the rest of the
   tree with the cuts skipped along the cut tree (`rest_dead`), each of at most 30,000 nodes; `cutTree_paths` checks
   that the paths of the cut tree are the cut list. Then `deadOT_sound` gives `root_dead`, which contradicts
   `deadO_sound`.
5. **Other periods, and rows.** $L \bmod 256 \ne 0$ means $L = 2^a q$ with $q$ odd and $a \le 7$. A code of period
   $L$ has period $2^a$ (`EdgeOddPeriods.pow_two_period`), so period dividing 128, and `period_128` applies
   (`rain_of_period_256`). A row that returns after $L$ steps returns after $2^a$ steps
   ([LightReturnRows](LightReturnRows.md)), so its code has period dividing 128 too (`rain_of_return_256`).

## In Lean

The definitions are `rotM`, `deadO`, `follow`, `deadOF`, `CutTree` with `down` and `paths`, and `deadOT`; the lemmas
`iter_period`, `iter_shift_periodic`, `rot_col`, `rot_twice`, `next_col`, `deadO_sound`, `CutTree.mem_down`,
`deadOT_sound` and `all_of_runs`. The cut list `cuts`, the cut tree `cutTree` (one definition per fork) and the chunks
are printed by `computations/edge_tree_orbit.py`, which repeats the walk of `deadO` in Python with the same masks,
records the size of every subtree, cuts the largest subtrees of at most 30,000 nodes whose parent has more until the
rest has at most 30,000 nodes, orders the cuts as the tree's paths, and groups them into runs of at most 30,000 nodes,
counting the steps of `follow` from the root. The kernel keeps every reduction of one theorem in memory, about 90 kB
per node here, so each chunk is its own theorem and the module sets `Elab.async false` to check them one after
another. The 286 cut paths have 166,379 levels in all but share most of them: the cut tree has 3,524 levels, 285 of
them forks, and the walk of the rest pays one step for each, where skipping the cuts along a list of paths would pay
one for every path at every level it passes. `cuts_dead` joins the chunks with `all_of_runs`. The module builds in
about 14 minutes on one core, with a peak of 3.0 GB of memory.

## Relation to the kit

The kit's `Rule30FrozenRuler` defines the edge code and `iter`, and `Rule30EdgeStaircases` the right-edge map; the kit
has no classification of its periodic points. This module extends [EdgeTreeMask](EdgeTreeMask.md) from period 64 to
period 128, and its rows from $L \bmod 128 \ne 0$ to $L \bmod 256 \ne 0$; [EdgePeriods](EdgePeriods.md) classifies the
codes of every period not divisible by 32, and `rain_of_period_256` every period not divisible by 256.

## Limits

Period 256 is not attempted. Whether its tree is finite is open ([the light-return
words](../../findings/frames/light-return-words.md)), and periods divisible by 256 rest on nothing here.

## Reproduce

```bash
python -m computations.edge_tree_orbit                 # the walk at period 128 and its cuts: a few seconds
python -m computations.edge_tree_orbit --lean > Rule30Open/Frames/EdgeTreeOrbit.lean   # the module: a few seconds
python -m pytest tests/test_edge_tree_orbit.py
```
