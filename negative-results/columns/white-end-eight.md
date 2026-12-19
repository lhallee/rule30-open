---
title: The kit's mode certificates cannot exclude the block 1 0^8 of period 9 at strip widths up to 24, or at any width with a warm-up of up to 111,093 periods
category: columns
problems: [1]
status: negative
kind: barrier
evidence: [computations/mode_certificates.py]
---

# The kit's mode certificates cannot exclude the block 1 0^8 of period 9 at strip widths up to 24, or at any width with a warm-up of up to 111,093 periods

The kit excludes the center column ending in the repeated block $1\,0^q$ for every $q \ge 9$ by mode certificates
(`Rule30WhiteEndNine.modeCert_white_end`), and the game of [GameBlocks](../../Rule30Open/Columns/GameBlocks.md) excludes
$q = 7$, so $q = 8$, the block $1\,0^8$ of period 9 (in any rotation), is the gap in this family; the game excludes no
block of period 9 at any width up to 14. A mode certificate follows the strip of the $K$ cells right of the center
through the periods of the block, with cell $K + 1$ free, from every strip after a warm-up of $k$ periods, and needs
cell 1 to be the same in all of them at every white phase of the block but one, its label phase. For $q = 8$ that
fails at seven white phases.

## What was done

`computations/mode_certificates.py` follows the kit's own strip step (`stripStep`, `fimage`, `fiter`) on all $2^K$
strips at once.

1. **Limit sets.** For each width $K$ from 12 to 24 it applies the block period by period to the set of all strips
   until the set stops shrinking. The result is the smallest set $S_0$ that any warm-up allows, and at each white phase
   it checks whether the strips reached from it agree at cell 1. As a control, the same computation for $q = 9$
   reproduces the shape of the kit's certificate `modeCert_nine` (width 12, label phase 2).
2. **The white right half.** It runs the right half that is white at step 0 beside a center that reads $1\,0^q$ from
   step 0, for $10^6$ steps, and records cell 1. Every strip of this run at a step $9m + \varphi$ lies in the set that
   `fiter` reaches after $m$ periods, followed by $\varphi$ steps, at every width $K$, since `fiter` lets cell $K + 1$
   take either color.

## Outcome

| $q$ | $K$ | periods to the limit | strips in the limit | white phases where cell 1 takes both colors |
|---|---|---:|---:|---|
| 9 | 12 | 7 | 224 | 2 |
| 9 | 16 | 8 | 1,278 | 2 |
| 9 | 20 | 10 | 7,523 | 2 |
| 8 | 12 | 4 | 393 | 2, 3, 4, 5, 6, 7, 8 |
| 8 | 16 | 7 | 2,401 | 2, 3, 4, 5, 6, 7, 8 |
| 8 | 20 | 10 | 13,925 | 2, 3, 4, 5, 6, 7, 8 |
| 8 | 24 | 13 | 82,080 | 2, 3, 4, 5, 6, 7, 8 |

The widths 14, 18 and 22 give the same phases. A certificate tolerates one white phase where cell 1 takes both colors,
its label phase, so for $q = 8$ none exists at a width up to 24, with any warm-up and any labels.

Beside $1\,0^8$ the white right half never settles. Over $10^6$ steps its cell 1 is white at phase 1 from step 10 on,
and at the other white phases it is black at 4,902 (phase 2), 99,113 (phase 3), 99,430 (phases 4 and 5), 109,136
(phases 6 and 7) and 109,143 (phase 8) of the 111,111 steps of the phase. Both colors occur at phases 2 and 3 from step
999,839 on, at step $9m + \varphi$ with $m \ge 111{,}093$. So for every width $K$ and every warm-up of at most 111,093
periods, phases 2 and 3 are both unforced, and no certificate exists. Beside $1\,0^9$, by contrast, cell 1 of the white
right half is black at phases 3 to 9 and white at phases 1 and 2 at every step from its second period to step
100,000: there it settles, and the certificate reads that.

## What it means

The mode certificate works for $q \ge 9$ because cell 1 settles there, and its strips only have to see that. For
$q = 8$ the white right half is a real run in which cell 1 keeps both colors at two white phases, so no width can
rule it out: a certificate would need a warm-up of more than 111,093 periods, and if cell 1 of the white half keeps
both colors at two white phases forever, which is what the counts suggest, no mode certificate exists at all.
Excluding $1\,0^8$ needs a method that uses more than the right half, such as the left half, which beside
$1\,0^{P-1}$ is the zero-boundary half of the kit's `Q01` family.

## Reproduce

```bash
python -m computations.mode_certificates --limit 8 --widths 12,14,16,18,20,22,24
python -m computations.mode_certificates --limit 9 --widths 12,14,16,18,20
python -m computations.mode_certificates --white 8 --steps 1000000
```

The first two take a few seconds, the third about 50 seconds.
