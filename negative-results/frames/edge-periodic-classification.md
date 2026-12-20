---
title: The classification of the right-edge map's periodic points for every period stops at reachability; the one-step death of the branch state holds only for period 4, a column of least period 2^j is not always complemented by half its period, and no potential independent of the right edge can work since the full column graph has 99 and 13,875 live states at periods 4 and 8 against the 5 reachable from the edge, and a list of the light-speed cycles of Rule 30 cannot work either, since at period 16 they include a traveling wave of 128 cells that the edge does not reach
category: frames
problems: [3]
status: negative
kind: dead-end
evidence: [computations/edge_periodic_full.py, tests/test_edge_periodic_full.py, computations/edge_periodic_points.py, tests/test_edge_periodic_points.py, computations/ring_cycles.py, tests/test_ring_cycles.py]
---

# The classification of the right-edge map's periodic points for every period stops at reachability; the one-step death of the branch state holds only for period 4, a column of least period 2^j is not always complemented by half its period, and no potential independent of the right edge can work since the full column graph has 99 and 13,875 live states at periods 4 and 8 against the 5 reachable from the edge, and a list of the light-speed cycles of Rule 30 cannot work either, since at period 16 they include a traveling wave of 128 cells that the edge does not reach

**Question.** [Edge periodic points](../../findings/frames/edge-periodic-points.md) shows that, apart from 0, the only
2-adic integers $y$ with $\Phi^L(y) = y$, $\Phi(y) = y \oplus (2y \lor 4y)$, are $2^m(\pm 1/3)$ when $256 \nmid L$
(exact computation of the column graph $G_L$, and at period 128 of the tree of the branch state; period 4 in Lean, [EdgePeriodFour](../../Rule30Open/Frames/EdgePeriodFour.md), and the odd points of every such period in Lean, [EdgeTreeOrbit](../../Rule30Open/Frames/EdgeTreeOrbit.md)),
and conjectures it for every $L$. A proof for every $L = 2^k$ would say that no row white to the right of some cell,
other than the white row and the rain rows, ever comes back moved at the speed of light. Three routes to that proof
stop at the steps below, and a fourth stops at the same place.

Notation: for $L = 2^k$, $W_e$ is the cyclic time word of diagonal $e$ (bit $e$ of $\Phi^t(y)$, $t \in \mathbb{Z}/L$);
the walk continues from $(W_{e-2}, W_{e-1})$ exactly when $|W_{e-1} \lor W_{e-2}|$ is even, with two complementary
choices of $W_e$ solving $\Delta W_e = W_{e-1} \lor W_{e-2}$. The start is $W_{-1} = 0$, $W_0 = 1^L$.

## What holds (paper)

1. **The problem is a reachability problem.** In the *full* graph on all pairs of $L$-bit words, call a state live when
   it has an infinite forward walk. The classification at $L$ is equivalent to: the only live states reachable from the
   start are the start and the four rain states, the two level-1 states $(1^L, A)$ and the two states $(A, \lnot A)$
   with $A$ alternating, as in the finding. (An infinite walk from the start exists exactly when a reachable state
   is live, by König's lemma in a finite graph; two walks that differ give two periodic points.) A live state is a pair
   of $L$-periodic adjacent diagonals from which a light-like periodic half-row continues to the left without end.
2. **The first doubling column is antiperiodic.** If $W_0, \dots, W_{j-1}$ have period $H = L/2$ and $W_j$ does not,
   then $D(t) = W_j(t + H) \oplus W_j(t)$ has $\Delta D = g(t + H) \oplus g(t) = 0$, $g = W_{j-1} \lor W_{j-2}$, so $D$ is
   constant and equal to 1: $W_j(t + H) = \overline{W_j(t)}$, and $|W_j| = H$ exactly. This is the T-function form of
   the kit's `Rule30RightPeriods.antiperiod`, valid for every seed.
3. **The branch state.** For every even $L$ every non-rain walk passes through a *branch state* $(u, u)$ with $u$
   alternating, and the two branch states are rotations of each other
   ([light-return words](../../findings/frames/light-return-words.md), Lemma 2, which reduces the classification at
   $L$ to the finiteness of the tree from it). In $G_4$ it dies at the next step because the input after it has
   weight 3 ([EdgePeriodFour](../../Rule30Open/Frames/EdgePeriodFour.md)). For general $L$ the same state gives the successor word $w$ with $w(t + 1) = w(t) \oplus u(t)$, which has period 4
   ($w = a, \bar a, \bar a, a$ on each block of four steps when $u = 1010\dots$), and the next input $w \lor u$ has
   exactly 3 black cells in each block of four: weight $3L/4$.

## Where each route stops

**Route 1: induct on the period through the half-period structure.** The hoped-for lemma was: a column of least period
exactly $2^j$ has its two half periods complementary, so its weight is $2^{j-1}$, and the parities of the inputs are
then computable by induction on $k$. Item 2 proves this for the column where the cycle first doubles. It fails for later
columns: the reachable column $W = 10101000$ of $G_8$ has least period 8, weight 3, and $W(4) = W(0) = 1$ (reading the word from
$t = 0$), so $W(t + 4) \ne \overline{W(t)}$. $G_8$ and $G_{16}$ each have 16 reachable columns of least period above 1 that are not antiperiodic, and $G_{32}$
has 2,000 (`non_antiperiodic_columns`; $G_4$ has none, which is why the period-4 proof closes). The step where it stops:
above the first doubling column, $D_e = W_e(\cdot + H) \oplus W_e$ obeys $\Delta D_e = g_e(\cdot + H) \oplus g_e$, and
because $g_e$ is an or, $g_e(\cdot + H) \oplus g_e$ is not a function of $D_{e-1}, D_{e-2}$ alone; the differences do
not form a closed system. This is also why the route through $z = y \oplus \Phi^{H}(y)$, has no
equation in $z$ alone: the bits of $z$ are the $D_e(0)$, the lowest one is the first doubling level (item 2), and
nothing above it is forced.

**Route 2: copy the period-4 death.** The branch state $(u, u)$ dies at the next step only when $3L/4$ is odd, that
is only for $L = 4$ (`dead_square_weight`: weights 3, 6, 12, 24 for $L = 4, 8, 16, 32$). For $L \ge 8$ the branch lives
on, which is where the escape depths $T_3 = 3$, $T_4 = 4$, $T_5 = 14$, $T_6 = 103$, $T_7 = 2{,}032$ of the finding come
from. Every
non-rain walk still passes through $(u, u)$ for every even $L$ (item 3); what fails for $L \ge 8$ is that its subtree
dies after one step. A proof for every $k$ needs the finiteness of the whole tree from $(u, u)$, whose depths grow
(1, 3, 4, 14, 103, 2032 for $k = 2, \dots, 7$, and for $k = 8$ a walk of 80,191 edges, found within $10^9$
paths, and one of 4,200,755 edges, found by a walk in threads within $1.23 \times 10^{12}$ paths, without the tree
finishing, by [light-return words](../../findings/frames/light-return-words.md)), not the death of one state.

**Route 3: a potential.** A quantity that strictly decreases, or decreases in a well-founded order, along every walk of
$G_L$ would kill every infinite walk, including those from states that the start never reaches. But the full graph has
many: 9, 99 and 13,875 live states for $L = 2, 4, 8$, against 5 live states reachable from the start in each
(`full_live_count`). So a potential, if one exists, must be defined only on the reachable states, that is it must
carry the information of the right edge (the white half to the right). No such quantity is known. The least period of
the pair $(W_{e-1}, W_e)$ does not decrease along any edge between states reachable from the start (computed for
$L \le 32$; not proved), and it is bounded by $L$, so it cannot separate rain from the other walks. On the full graph it can decrease (32 edges of $G_4$ and 1,312 of $G_8$ lower it).

**Route 4: list the cycles of Rule 30 at the speed of light.** An infinite walk from the start can be taken eventually
periodic (König's lemma and the pigeonhole principle on the finitely many states), so it ends on a cycle of $G_L$. A
closed walk of $P$ states of $G_L$ is a ring word $u$ of $P$ cells, $u_e = W_e(0)$ for $e \in \mathbb{Z}/P$, with
$H^L(u) = u$ for $H(u)_e = u_e \oplus (u_{e-1} \lor u_{e-2})$, and every such word gives one; $H$ is Rule 30 seen from
the frame that moves one cell per step. So one could hope to list the cycles of $H$ whose length is a power of two and
check that the start reaches only rain. On every ring of up to 29 cells those cycles are only the white word, the
alternating word ($P$ even) and the orbit $1000 \to 1110 \to 0001 \to 0111 \to 0010 \to 1011 \to 0100 \to 1101$ of
length 8 ($4 \mid P$, the four-cell block repeated), by a walk over every word (`ring_cycles`). The column graph shows
more. Its states on walks infinite in both directions, which are the states on cycles and on paths between cycles,
number 6, 6, 46 and 318 for $L = 2, 4, 8, 16$ (`column_cycles`, against the 9, 99 and 13,875 live states for
$L = 2, 4, 8$), and their strongly connected components with a cycle are the white state, the two rain states, for
$L \ge 8$ two components of 4 states (the orbit of length 8 at its even and its odd times, since $H^2$ moves it by one
cell), and for $L = 16$ one cycle of 128 states. That cycle is a word $u$ of 128 cells, 65 of them black, of least
period 128, with $H(u)$ equal to $u$ moved by 72 cells, so $H^{16}(u) = u$; under Rule 30 itself its mirror image moves
57 cells per step, a traveling wave. The start reaches only the two rain states among all these for $L \le 16$. So the
cycles of power-of-two length are not few: they include traveling waves on rings far longer than $L$, a list of them
for one $L$ says nothing about the next, and the route stops where the others do, at which cycles the start reaches.

## What it means

Every argument that would classify the periodic points for all periods has to use the start of the walk, the white
half to the right of the edge, and not only the local rule, because the local rule alone admits many light-like
periodic half-rows: 9, 99 and 13,875 live states for $L = 2, 4, 8$ (computed), and so at least 99 for every multiple of
4 by periodic extension of the words. Within that, the period-4 proof uses the one-step death of the branch state, and the weight
$3L/4$ shows why that does not generalize. The half-period structure holds at the first doubling
column and fails above it. That leaves a precise target: describe the reachable set of $G_{2^k}$ well enough to show
it meets the live set of the full graph only in rain, that is, that it avoids every path into a cycle other than rain,
and those cycles include the white word, the orbit of length 8 and, for $L = 16$, a traveling wave of 128 cells. Its size grows fast (7, 11, 35, 67, 2,115, 171,779 for $k = 1,
\dots, 6$), so the description has to be structural. The classification for every $k$ stays a conjecture, proved for
$k \le 6$ by exact computation.

## Reproduce

```
python -m computations.edge_periodic_full       # full live counts for L <= 8, the weights 3L/4, the columns: under a second
python -m computations.ring_cycles --max 29     # the cycles of H on rings of up to 29 cells: about half a minute, 2 GB
python -m computations.ring_cycles --columns 16 # the cycles of G_2 to G_16: about 10 s, 0.8 GB
python -m pytest tests/test_edge_periodic_full.py tests/test_ring_cycles.py
```
