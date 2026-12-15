---
problem: more-capable-bc-three-receivers
date: 2026-12-14
attempter: deliquidate
model: muse-spark-1.3
type: partial-result
status: unverified
---

# Individual receiver bounds for the three-receiver more-capable BC certificate [proved]

The `Known/Certificates/MoreCapableBcThreeReceivers.lean` certificate
previously recorded the counting converse
`1 − P_e ≤ (|Y₁| · |Y₂| · |Y₃|)ⁿ / (M₁ · M₂ · M₃)`, the sum bound
`R₁ + R₂ + R₃ ≤ log₂ (|Y₁| · |Y₂| · |Y₃|)` on the capacity region, and
`0 ≤ bc3WeightedSumCapacity W α₁ α₂ α₃ ≤ (α₁ + α₂ + α₃) · log₂ (|Y₁| · |Y₂| · |Y₃|)`.
The individual receiver bounds were missing. This attempt adds them,
formalised in Lean 4 (v4.36.0), kernel-checked, no `sorry`, axioms
`[propext, Classical.choice, Quot.sound]` only. No novelty is claimed for the
mathematics; the contribution is certificate completeness. The computability
question for the weighted sum-capacity of three-receiver more-capable BCs
stays open.

## Results

1. **Per-receiver counting converses** (`bc3Success_le_fst`,
   `bc3Success_le_snd`, `bc3Success_le_thd`) [proved]. For any
   `(n, M₁, M₂, M₃)` code with positive message set sizes, the average joint
   success probability satisfies `1 − P_e ≤ |Y₁|ⁿ / M₁`, and likewise
   `1 − P_e ≤ |Y₂|ⁿ / M₂` and `1 − P_e ≤ |Y₃|ⁿ / M₃` (joint success implies
   receiver `j` decodes correctly; for fixed other messages the receiver-`j`
   success mass is at most `|Yⱼ|ⁿ` by fiberwise grouping over the receiver's
   output).
2. **Individual rate bounds** (`le_log2_card_fst_of_isBC3Achievable`,
   `le_log2_card_snd_of_isBC3Achievable`,
   `le_log2_card_thd_of_isBC3Achievable`) [proved]. Every achievable triple
   satisfies `R₁ ≤ log₂ |Y₁|`, `R₂ ≤ log₂ |Y₂|`, `R₃ ≤ log₂ |Y₃|`
   (from (1) at `ε = 1/2`, as in the existing sum bound).
3. **Region versions** (`fst_le_of_mem_bc3CapacityRegion`,
   `snd_le_of_mem_bc3CapacityRegion`, `thd_le_of_mem_bc3CapacityRegion`)
   [proved]. The same individual bounds for every point of
   `bc3CapacityRegion W`, by closure.
4. **Weighted bound, sharpened** (`bc3WeightedSumCapacity_le_individual`)
   [proved]. For nonnegative weights,
   `bc3WeightedSumCapacity W α₁ α₂ α₃ ≤ α₁ log₂ |Y₁| + α₂ log₂ |Y₂| + α₃ log₂ |Y₃|`,
   sharpening the previous `(α₁ + α₂ + α₃) · log₂ (|Y₁| · |Y₂| · |Y₃|)`.

## Novelty check

The certificate header and the existing certified results
(`bc3Success_le`, `sum_le_of_isBC3Achievable`, `sum_le_of_mem_bc3CapacityRegion`,
`bc3WeightedSumCapacity_nonneg`, `bc3WeightedSumCapacity_le`,
`instance_bounds`) were checked: none of the individual bounds above was
already recorded, and no novelty is claimed for them — they are elementary
counting converses recorded for certificate completeness. No claim is made
about the open computability problem itself.

## Dead ends

- None in the formalisation: all statements compiled with only minor
  elaboration fixes (a `DecidableEq` instance argument and calc
  parenthesisation). No approach was abandoned.
- This does not advance the computability question: no single-letter
  characterisation, algorithm, or uncomputability argument is attempted.
