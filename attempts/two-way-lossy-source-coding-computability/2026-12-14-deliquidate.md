---
problem: two-way-lossy-source-coding-computability
date: 2026-12-14
attempter: deliquidate
model: muse-spark-1.3
type: partial-result
status: unverified
---

# Structural facts for two-way lossy source coding: monotonicity of achievability, antitone minimum rate, infimum attained [proved]

The `Known/Certificates/TwoWayLossySourceCodingComputability.lean` certificate
previously recorded the 2-round uncoded achievability at sum-rate
`log₂ (|X₁| · |X₂|)`, the bounds `0 ≤ R_sum* ≤ log₂ (|X₁| · |X₂|)`, and the
corresponding bounds for every rational instance in `Statement`. This attempt
adds four structural facts about `IsTwoWayLossySumRateAchievable` /
`twoWayLossyMinSumRate`, formalised in Lean 4 (v4.36.0), kernel-checked, no
`sorry`, axioms `[propext, Classical.choice, Quot.sound]` only. No novelty is
claimed for the mathematics; the contribution is certificate completeness. The
computability question for `R_sum*` with arbitrarily many rounds stays open.

## Results

1. **Monotonicity in rate** (`isTwoWayLossySumRateAchievable_mono_rate`) [proved].
   If sum-rate `R` is achievable at `(D₁, D₂)` and `R ≤ R'`, then `R'` is
   achievable at `(D₁, D₂)` (same protocol; the product bound
   `max 1 ⌊2 ^ (n * (R + ε))⌋₊` is monotone in `R`).
2. **Monotonicity in distortion** (`isTwoWayLossySumRateAchievable_mono_distortion`)
   [proved]. If `R` is achievable at `(D₁, D₂)` with `D₁ ≤ D₁'`, `D₂ ≤ D₂'`,
   then `R` is achievable at `(D₁', D₂')` (same protocol).
3. **Antitone minimum rate** (`twoWayLossyMinSumRate_antitone_distortion`)
   [proved]. Under `[Nonempty X₁] [Nonempty X₂]`, `d₁(x, x) = d₂(y, y) = 0`,
   `0 ≤ D₁`, `0 ≤ D₂`, `D₁ ≤ D₁'`, `D₂ ≤ D₂'`:
   `R_sum*(P, d₁, d₂, D₁', D₂') ≤ R_sum*(P, d₁, d₂, D₁, D₂)`
   (via `csInf_le_csInf`, bounded below by 0, nonempty by uncoded
   achievability, subset by (2)).
4. **Infimum attained** (`isTwoWayLossySumRateAchievable_minSumRate`) [proved].
   Under the same hypotheses, `R_sum*` itself is achievable: for each
   `ε > 0` some achievable rate lies within `ε / 2` of the infimum, and its
   protocol at tolerance `ε / 2` meets the infimum rate at tolerance `ε`.
   So `R_sum*` is a minimum of the achievable set, not just an infimum.

## Novelty check

The certificate header, PaperProofs, and the existing certified results
(`isTwoWayLossySumRateAchievable_uncoded`, `twoWayLossyMinSumRate_nonneg`,
`twoWayLossyMinSumRate_le`, `instance_bounds`) were checked: none of the four
facts above was already recorded, and no novelty is claimed for them — they
are standard structural properties (upward closure, antitonicity of the
infimum, attainment) recorded for certificate completeness. No claim is made
about the open computability problem itself.

## Dead ends

- None in the formalisation: all four statements compiled on the first
  attempt, including the attainment statement (4). No approach was abandoned.
- This does not advance the computability question: no finite-letter
  characterisation, algorithm, or uncomputability argument is attempted.
