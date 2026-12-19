---
title: Both converters of the unary sandwich run in O(n log n) steps, so in core Lean no unary decider in time O(n log n) is the same as no binary one and implies the kit's Problem 3
category: complexity
problems: [3]
status: proved
lean: Rule30Open.Complexity.UnaryConverter
headline: [UnaryConverter.problem3_of_uO, UnaryConverter.uO_iff_bO, UnaryConverter.decidesInTime_unaryTM, UnaryConverter.computes_binaryOfUnary, UnaryConverter.u2b_phase, UnaryConverter.b2u_phase, UnaryConverter.u2bTime_eq, UnaryConverter.b2uTime_eq]
kit: bridge
kit_modules: [Rule30Problem3, Rule30Equivalents.OneTapeGap]
evidence: [computations/unary_sandwich.py, tests/test_unary_sandwich.py]
---

# Both converters of the unary sandwich run in O(n log n) steps, so in core Lean no unary decider in time O(n log n) is the same as no binary one and implies the kit's Problem 3

The kit states Problem 3 for one-tape machines that read the binary digits of $n$, and its Mathlib form `OneTapeGap`
works with machines that read $1^n$. [The unary sandwich](../../findings/complexity/unary-sandwich.md) joins the two with two
converters, each a one-tape machine that rewrites one input into the other in $O(n \log n)$ steps. This module builds
both converters as concrete tables in core Lean, proves their exact step counts, and proves that

$$U_O \iff B_O \implies \text{Problem 3},$$

where $U_O$ says that no one-tape machine on $1^n$ decides $c(n)$ within $A (n + 1)(\log_2 (n + 1) + 1)$ steps for any
$A$, and $B_O$ says the same for the kit's binary machines. So "no unary decider in time $O(n \log n)$" is a theorem-level
strengthening of the kit's `Problem3`, and it loses nothing against the binary form with the same bound.

## Statement

With $\ell$ the number of binary digits of $n$ ($\ell = 0$ for $n = 0$) and $s(n)$ the number of ones among them:

- `UnaryConverter.u2b_phase` and `UnaryConverter.u2bTime_eq`: for every machine $M$ of the kit, the unary machine
  `unaryOfKit M` started on $1^n$ is, after exactly $u(n) = (\ell + 1)(2 n + \ell + 2)$ steps, in $M$'s start state on
  cell $0$ with exactly the kit's input $n$ on the tape (`u2b_conv_state`: at every earlier step it is in a converter
  state).
- `UnaryConverter.decidesInTime_unaryTM`: if $M$ computes $f$ within $T$ (`Computes M f T`), the finite unary machine
  `unaryTM M` ($q + 13$ states, $s + 9$ symbols) decides $f$ within $u(n) + T(n)$ steps.
- `UnaryConverter.b2u_phase` and `UnaryConverter.b2uTime_eq`: for every finite unary machine $U$, the machine of the kit
  `binaryOfUnary U` started on the kit's input $n$ is, after exactly $b(n) = 2 (n + 1)(\ell + 3) - 2 s(n) - 4$ steps,
  in $U$'s start state on cell $0$ with $1^n$ on the tape.
- `UnaryConverter.computes_binaryOfUnary`: if $U$ decides $f$ within $T$, then `binaryOfUnary U` ($U$'s $q + 8$ states,
  $s + 4$ symbols) computes $f$ within $b(n) + T(n) + 1$ steps.
- `u2bTime_le`, `b2uTime_le`: $u(n) \le 6 (n + 1)(\log_2 (n + 1) + 1)$ and $b(n) + 1 \le 7 (n + 1)(\log_2 (n + 1) + 1)$;
  `u2bTime_le_nlog`: $u(n) \le 10\, n (\log_2 n + 1) + 2$.
- `UnaryConverter.uO_iff_bO`: $U_O \iff B_O$; `UnaryConverter.problem3_of_uO`: $U_O \implies$ `Problem3`.

## Argument

**From unary to binary** (`u2b`). Cells $0, \dots, n - 1$ start as live ones. Pass $k$ walks right over the region,
crossing out the first, third, fifth, ... live cell and keeping the parity of the live cells it meets; after $k$ passes
cell $j$ is live iff $2^k \mid j + 1$, so $\lfloor n / 2^k \rfloor$ cells are live at pass $k$ and their parity is digit
$k$ of $n$. The pass then walks back to cell $-1$, right over the cells that already carry digits, writes digit $k$ on
cell $k$, and walks back to cell $0$: $2 n + 2 k + 4$ steps. Pass $\ell$ finds no live cell; it walks back turning the
digit cells into the kit's digits and the rest into blanks, $2 n + 2$ steps, and enters $M$'s start state. The sum is
$\sum_{k < \ell} (2 n + 2 k + 4) + 2 n + 2 = (\ell + 1)(2 n + \ell + 2)$. After that the composite runs $M$ step for
step, and where $M$ halts with $b$ it enters a halting state that accepts iff $b$.

**From binary to unary** (`b2u`). The $\ell$ digits of $n$ form a counter that moves right. In round $r$ the counter
holds $v = n - r \ge 1$ on cells $r, \dots, r + \ell - 1$, with ones on cells $0, \dots, r - 1$. The machine subtracts
one, turning the $\mathrm{tz}(v)$ trailing zeros into ones and the lowest one into a zero ($\mathrm{tz}(v) + 1$ steps),
walks back to cell $r - 1$ ($\mathrm{tz}(v) + 1$), writes a one on cell $r$ and picks up the digit there (1), carries
every digit one cell right ($\ell$), and walks back to the one on cell $r$ ($\ell$): $2\,\mathrm{tz}(v) + 2 \ell + 3$
steps, after which the counter holds $v - 1$ on cells $r + 1, \dots, r + \ell$. When the counter is zero the subtraction
runs off its end, the counter is wiped and the head walks back over the $n$ ones: $n + 2 \ell + 2$ steps. Since
$\sum_{v = 1}^{n} \mathrm{tz}(v) = n - s(n)$ (Legendre's formula, from $\mathrm{tz}(n + 1) + s(n + 1) = s(n) + 1$), the
total is $2 (n - s(n)) + n (2 \ell + 3) + n + 2 \ell + 2 = 2 (n + 1)(\ell + 3) - 2 s(n) - 4$. Then the machine runs $U$,
reading a one as $U$'s input symbol and a blank as $U$'s blank, and halts with $U$'s answer one step after $U$ enters a
halting state.

**The bounds and the sandwich.** With $\ell \le \log_2 (n + 1) + 1$ and $\mathrm{tz}(v) < \ell$ for $1 \le v \le n$, both
converter times are at most $7 (n + 1)(\log_2 (n + 1) + 1)$. A binary machine within $C (n + 1)(\log_2 (n + 1) + 1)$
steps gives a unary one within $(C + 6)(n + 1)(\log_2 (n + 1) + 1)$, and a unary one within $A (\dots)$ gives a binary
one within $(A + 7)(\dots)$; so $U_O \iff B_O$. A binary machine within $C (n + 1)$ steps is within
$C (n + 1)(\log_2 (n + 1) + 1)$, so $B_O$ implies `Problem3`.

## In Lean

The unary model `UMachine`/`UCfg`/`UMachine.DecidesInTime` follows `OneTapeGap` (blank and input symbol, $1^n$ on cells
$0, \dots, n - 1$, halting states that are never left, the state at step $T(n)$ halting and accepting iff $f(n)$), and
`TM` is its form with the states `Fin q` and the symbols `Fin s`. `relabel` and `run_relabel` rename a machine through
codes; `uOInj_iff_uO` shows that $U_O$ is unchanged when the states and symbols are arbitrary types with injections
into some `Fin k`, which covers `OneTapeGap.TM` (a `Fintype` is in bijection with `Fin (card _)`; that last step needs
Mathlib and is not formalized here). `uO_iff_uODigits` shows that $U_O$ is unchanged with the bound
$A (n + 1)(\ell + 1)$.

For `u2b`: the table `cδ`, the tapes `regTape`/`liveAfter`/`outAfter`, the walks `scan_walk`, `scan_to_back`,
`return_walk`, `slot_walk`, one pass `pass`, the last pass `final_pass`, all passes `passes`, then `u2b_phase`,
`u2b_conv_state`, `kit_phase` and `decidesInTime_unaryOfKit`, renamed by `unaryTM` and `decidesInTime_unaryTM`.

For `b2u`: the table `btrans` with the codes `BState.code`, `BSym.code` and the machine `binaryOfUnary`; `kiter` runs a
machine of the kit from any configuration (`run_eq_kiter`); `segTape` is the tape of ones followed by a segment, with the
write, extend, pick and shrink lemmas; `dec_walk`, `shift_walk`, `erase_walk`, `bwalk_left`; one round `b2u_round`
(through `tz_spec`, `tz_lt` and `testBit_pred`), the last round `b2u_final`, all rounds `b2u_rounds`, then `b2u_kiter`
and `b2u_phase`; the simulation `BSim`, `bsim_step`, `bsim_run` and `computes_binaryOfUnary`. The exact time:
`tz_add_popcount`, `sumTz_add_popcount`, `roundsTime_add`, `b2uTime_eq`.

The module is core Lean (no Mathlib) and has no kernel certificates: the proofs are rewriting, `omega`, induction and
small definitional checks (`rfl`, and four `decide` calls on comparisons of natural numbers and on `Bool`).
The axioms of every theorem are among `propext`, `Classical.choice`, `Quot.sound`.

## Relation to the kit

The kit's `Rule30Problem3` states Problem 3 for binary input and proves `Problem3 → Problem3Verbal → Problem3Robust`;
its `OneTapeGap` (Mathlib) proves that Problem 1 holds iff no one-tape machine on $1^n$ decides $c(n)$ in time
$o(n \log n)$. Neither relates the two inputs. This module is the bridge: it restates the unary model in core Lean,
equivalent to `OneTapeGap.TM` up to renaming, and proves `U_O → Problem3` and `U_O ↔ B_O` against the kit's own
`Machine`, `Computes` and `Problem3`.

## Reproduce

```bash
lake build Rule30Open.Complexity.UnaryConverter                     # about 5 s
python -m computations.unary_sandwich --max-n 120 --sample 65536    # the same converters as tables, 7 s
```
