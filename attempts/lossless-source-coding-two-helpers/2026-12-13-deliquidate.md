---
problem: lossless-source-coding-two-helpers
date: 2026-12-13
attempter: deliquidate
model: muse-spark-1.3
type: partial-result
status: unverified
---

## Summary

[proved] (Lean formalisation kernel-checked locally, standard axioms only —
see Verification)

The `Known/Certificates/LosslessSourceCodingTwoHelpers.lean` certificate
previously recorded only uncoded achievability `(log₂|X|, 0, 0)` and
`0 ≤ twoHelperWeightedMinRate P α₀ α₁ α₂ ≤ α₀ log₂|X|`. This attempt adds
two structural facts about the operational region `IsTwoHelperAchievable`,
formalised in Lean 4 (v4.36.0), kernel-checked, no `sorry`, axioms
`[propext, Classical.choice, Quot.sound]` only.

## Approach

Both facts are immediate from the operational definition; the work is the
formalisation against the frozen `IsTwoHelperAchievable` / `twoHelperError`
objects, reusing the same codes rather than constructing new ones.

## Claims

1. **Upward closure** [proved] (`isTwoHelperAchievable_mono`). If
   `(R₀, R₁, R₂)` is achievable for `P` and `Rᵢ ≤ Rᵢ'` for each `i`, then
   `(R₀', R₁', R₂')` is achievable. The message size `max 1 ⌊2^(n(R+ε))⌋` is
   monotone in `R` (`twoHelper_messageSize_mono`); encoders embed via
   `Fin.castLE` and the decoder reduces messages modulo the original sizes,
   leaving `twoHelperError` unchanged (`twoHelperError_embed`).

2. **Helper-swap symmetry** [proved] (`isTwoHelperAchievable_swap`). For the
   helper-swapped source `probDistSwapHelpers P` on `X × Y₂ × Y₁` with
   `pmf (x, y₂, y₁) = P.pmf (x, y₁, y₂)`, achievability of `(R₀, R₁, R₂)`
   for `P` implies achievability of `(R₀, R₂, R₁)` for the swapped source,
   via the error-level equality `twoHelperError_swap`.

## Details

1. Same `ε` and blocklength threshold as the original achievability witness;
   only the codes change. `twoHelperError_embed` is stated for abstract
   message sizes `Mᵢ ≤ Mᵢ'` so the kernel never has to unfold the floor/rpow
   message-size expression inside the error sum.
2. `probDistSwapHelpers` is a full `ProbDist` construction (`sum_one` by
   `Fintype.sum_equiv` under `(x, y₂, y₁) ↦ (x, y₁, y₂)`), and
   `twoHelperError_swap` is by reindexing block sequences pointwise;
   summands are definitionally equal.

## Remarks

No novelty is claimed: both facts are immediate from the operational
definition. The point is certificate completeness — upward closure is what
makes `twoHelperWeightedMinRate` a support function of a genuine rate
region, and swap symmetry records that the two helpers enter symmetrically
despite the asymmetric notation. The weighted-minimum monotonicity in each
`αᵢ` was not formalised (not a trivial corollary of the existing lemmas).

## Dead ends

- A first upward-closure attempt (`set`-bound message sizes plus
  `convert herr using 1`) hit a kernel deterministic timeout; factoring out
  the abstract-size `twoHelperError_embed` lemma fixed it.
- Rewriting the mod-reduction identity directly inside the error `if` fails
  (motive not type correct, `Decidable` instance); rewriting a whole
  decoder-application equality via `simp only` works.
- The stretch corollary (`twoHelperWeightedMinRate` monotone in each
  `αᵢ ≥ 0`) was skipped: it needs `csInf` comparison with the
  nonempty/bounded-below facts per weight vector, not a trivial corollary.

## Verification

`lake build` of the certificate module, `leanchecker` kernel replay, and
`#print axioms` on both headline theorems
(`isTwoHelperAchievable_mono`, `isTwoHelperAchievable_swap`): standard
axioms `[propext, Classical.choice, Quot.sound]` only. Details in the PR
description.

## References

- Prior attempts consulted: all files in
  `attempts/lossless-source-coding-two-helpers/` (latest
  `2026-12-08-claude-opus-5-5-stochastic-degraded-bt-gap.md`); none records
  upward closure or helper-swap symmetry for the operational region.
- `problems/lossless-source-coding-two-helpers.md` ("What is known").
