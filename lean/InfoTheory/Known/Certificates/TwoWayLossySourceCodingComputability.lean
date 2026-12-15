import InfoTheory.Problems.TwoWayLossySourceCodingComputability
import InfoTheory.Known

/-!
# Certificate for `InfoTheory.Problems.TwoWayLossySourceCodingComputability`

The frozen statement asks whether the minimum interactive two-way lossy source coding sum-rate
`R_sum*(P, d₁, d₂, D₁, D₂) = twoWayLossyMinSumRate P d₁ d₂ D₁ D₂` (over arbitrarily many
alternating rounds `q ≥ 1`) is algorithmically computable from rational source weights `w`,
integer distortion tables `d₁, d₂` with `d₁(x, x) = d₂(y, y) = 0`, and rational distortion
thresholds `D₁ = a₁/b₁, D₂ = a₂/b₂`.

## Certified (about exactly these objects)
* `isTwoWayLossySumRateAchievable_uncoded` — a 2-round uncoded protocol (`q = 2`,
  `M 0 = |X₁|ⁿ`, `M 1 = |X₂|ⁿ`) where terminal 1 sends `X₁ⁿ` and terminal 2 sends `X₂ⁿ` achieves
  zero distortion at both terminals (`≤ D_j + ε`) and sum-rate `log₂ (|X₁| · |X₂|)`.
* `twoWayLossyMinSumRate_nonneg`, `twoWayLossyMinSumRate_le` — hence
  `0 ≤ R_sum*(P, d₁, d₂, D₁, D₂) ≤ log₂ (|X₁| · |X₂|)`, certifying that the `sInf` defining
  `twoWayLossyMinSumRate` is a genuine infimum on a nonempty, bounded-below set.
* `instance_bounds` — `0 ≤ R_sum* ≤ log₂ (k₁ · k₂)` for every rational instance quantified in
  `Statement`.
* `isTwoWayLossySumRateAchievable_mono_rate`,
  `isTwoWayLossySumRateAchievable_mono_distortion` — achievability is monotone in the
  sum-rate and in each distortion threshold (same protocol).
* `twoWayLossyMinSumRate_antitone_distortion` — hence `R_sum*` is antitone in each
  distortion threshold.
* `isTwoWayLossySumRateAchievable_minSumRate` — the infimum rate `R_sum*` itself is
  achievable (take an achievable rate within `ε / 2` of the infimum).
-/

open scoped BigOperators

namespace InfoTheory.Known.Certificates.TwoWayLossySourceCodingComputability

open InfoTheory InfoTheory.Problems.TwoWayLossySourceCodingComputability

variable {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]

/-- Two-round uncoded transmission (`q = 2`) achieves sum-rate `log₂ (|X₁| · |X₂|)` with zero
    average distortion at both terminals whenever `d₁(x, x) = 0`, `d₂(y, y) = 0`, and
    `D₁, D₂ ≥ 0`. -/
theorem isTwoWayLossySumRateAchievable_uncoded [Nonempty X₁] [Nonempty X₂]
    (P : ProbDist (X₁ × X₂)) (d₁ : Distortion X₁ X₁) (d₂ : Distortion X₂ X₂)
    (hd₁ : ∀ x, d₁.dist x x = 0) (hd₂ : ∀ y, d₂.dist y y = 0)
    {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) :
    IsTwoWayLossySumRateAchievable P d₁ d₂ D₁ D₂
      (log2 ((Fintype.card X₁ * Fintype.card X₂ : ℕ) : ℝ)) := by
  have hcard1 : 0 < Fintype.card X₁ := Fintype.card_pos
  have hcard2 : 0 < Fintype.card X₂ := Fintype.card_pos
  have hcard12_nat : 1 ≤ Fintype.card X₁ * Fintype.card X₂ := Nat.mul_pos hcard1 hcard2
  have hcard12_ge1 : (1 : ℝ) ≤ ((Fintype.card X₁ * Fintype.card X₂ : ℕ) : ℝ) := by
    exact_mod_cast hcard12_nat
  have hcard12_pos : (0 : ℝ) < ((Fintype.card X₁ * Fintype.card X₂ : ℕ) : ℝ) := by linarith
  have hlog_nonneg : 0 ≤ log2 ((Fintype.card X₁ * Fintype.card X₂ : ℕ) : ℝ) := by
    unfold log2
    exact div_nonneg (Real.log_nonneg hcard12_ge1) (Real.log_pos one_lt_two).le
  refine ⟨hlog_nonneg, fun ε hε => ⟨2, by omega, 1, le_rfl, fun n _ => ?_⟩⟩
  let M : Fin 2 → ℕ := fun r =>
    if r.1 = 0 then Fintype.card X₁ ^ n else Fintype.card X₂ ^ n
  have hM : ∀ r : Fin 2, 1 ≤ M r := by
    intro r
    dsimp [M]
    split_ifs
    · exact Nat.one_le_pow _ _ hcard1
    · exact Nat.one_le_pow _ _ hcard2
  let e₁ : (Fin n → X₁) ≃ Fin (Fintype.card X₁ ^ n) :=
    Fintype.equivFinOfCardEq (by simp)
  let e₂ : (Fin n → X₂) ≃ Fin (Fintype.card X₂ ^ n) :=
    Fintype.equivFinOfCardEq (by simp)
  let stepA : ∀ r : Fin 2, (Fin n → X₁) →
      PrefixTranscript 2 M r.1 (Nat.le_of_lt r.2) → Fin (M r) :=
    fun r x₁ _ =>
      if hr : r.1 = 0 then
        ⟨(e₁ x₁).1, by dsimp [M]; simp only [hr, ↓reduceIte]; exact (e₁ x₁).2⟩
      else
        ⟨0, hM r⟩
  let stepB : ∀ r : Fin 2, (Fin n → X₂) →
      PrefixTranscript 2 M r.1 (Nat.le_of_lt r.2) → Fin (M r) :=
    fun r x₂ _ =>
      if hr : r.1 = 0 then
        ⟨0, hM r⟩
      else
        ⟨(e₂ x₂).1, by dsimp [M]; simp only [hr, ↓reduceIte]; exact (e₂ x₂).2⟩
  let dec₁ : (Fin n → X₂) → ProtocolTranscript 2 M → (Fin n → X₁) :=
    fun _ t => e₁.symm (t 0)
  let dec₂ : (Fin n → X₁) → ProtocolTranscript 2 M → (Fin n → X₂) :=
    fun _ t => e₂.symm (t 1)
  refine ⟨M, stepA, stepB, dec₁, dec₂, hM, ?_, ?_, ?_⟩
  · have hprod : (∏ r : Fin 2, M r) = (Fintype.card X₁ * Fintype.card X₂) ^ n := by
      rw [Fin.prod_univ_two]
      simp [M, mul_pow]
    rw [hprod]
    have h2log : (2 : ℝ) ^ log2 ((Fintype.card X₁ * Fintype.card X₂ : ℕ) : ℝ) =
        ((Fintype.card X₁ * Fintype.card X₂ : ℕ) : ℝ) := by
      unfold log2
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log hcard12_pos]
    have hpow_le : (((Fintype.card X₁ * Fintype.card X₂) ^ n : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) * (log2 ((Fintype.card X₁ * Fintype.card X₂ : ℕ) : ℝ) + ε)) := by
      calc (((Fintype.card X₁ * Fintype.card X₂) ^ n : ℕ) : ℝ)
          = (((Fintype.card X₁ * Fintype.card X₂ : ℕ) : ℝ)) ^ n := by push_cast; rfl
        _ = ((2 : ℝ) ^ log2 ((Fintype.card X₁ * Fintype.card X₂ : ℕ) : ℝ)) ^ n := by
            rw [h2log]
        _ = (2 : ℝ) ^ ((n : ℝ) * log2 ((Fintype.card X₁ * Fintype.card X₂ : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * (log2 ((Fintype.card X₁ * Fintype.card X₂ : ℕ) : ℝ) + ε)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            nlinarith
    exact le_trans (Nat.le_floor hpow_le) (le_max_right _ _)
  · have hdec₁ : ∀ (x₁ : Fin n → X₁) (x₂ : Fin n → X₂),
        dec₁ x₂ (runTranscript stepA stepB x₁ x₂) = x₁ := by
      intro x₁ x₂
      have ht0 : runTranscript stepA stepB x₁ x₂ 0 = e₁ x₁ :=
        Fin.ext (by simp [runTranscript, runPrefix, stepA])
      dsimp [dec₁]
      rw [ht0, Equiv.symm_apply_apply]
    have havg1 : twoWayAvgDist₁ P d₁ stepA stepB dec₁ = 0 := by
      unfold twoWayAvgDist₁
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hdec₁]
      simp [hd₁]
    rw [havg1]
    linarith
  · have hdec₂ : ∀ (x₁ : Fin n → X₁) (x₂ : Fin n → X₂),
        dec₂ x₁ (runTranscript stepA stepB x₁ x₂) = x₂ := by
      intro x₁ x₂
      have ht1 : runTranscript stepA stepB x₁ x₂ 1 = e₂ x₂ :=
        Fin.ext (by simp [runTranscript, runPrefix, stepB])
      dsimp [dec₂]
      rw [ht1, Equiv.symm_apply_apply]
    have havg2 : twoWayAvgDist₂ P d₂ stepA stepB dec₂ = 0 := by
      unfold twoWayAvgDist₂
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hdec₂]
      simp [hd₂]
    rw [havg2]
    linarith

theorem twoWayLossyMinSumRate_nonneg [Nonempty X₁] [Nonempty X₂]
    (P : ProbDist (X₁ × X₂)) (d₁ : Distortion X₁ X₁) (d₂ : Distortion X₂ X₂)
    (hd₁ : ∀ x, d₁.dist x x = 0) (hd₂ : ∀ y, d₂.dist y y = 0)
    {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) :
    0 ≤ twoWayLossyMinSumRate P d₁ d₂ D₁ D₂ := by
  have hne : ({ R : ℝ | IsTwoWayLossySumRateAchievable P d₁ d₂ D₁ D₂ R }).Nonempty :=
    ⟨_, isTwoWayLossySumRateAchievable_uncoded P d₁ d₂ hd₁ hd₂ hD₁ hD₂⟩
  exact le_csInf hne fun _ hR => hR.1

theorem twoWayLossyMinSumRate_le [Nonempty X₁] [Nonempty X₂]
    (P : ProbDist (X₁ × X₂)) (d₁ : Distortion X₁ X₁) (d₂ : Distortion X₂ X₂)
    (hd₁ : ∀ x, d₁.dist x x = 0) (hd₂ : ∀ y, d₂.dist y y = 0)
    {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) :
    twoWayLossyMinSumRate P d₁ d₂ D₁ D₂ ≤
      log2 ((Fintype.card X₁ * Fintype.card X₂ : ℕ) : ℝ) := by
  have hbdd : BddBelow { R : ℝ | IsTwoWayLossySumRateAchievable P d₁ d₂ D₁ D₂ R } :=
    ⟨0, fun _ hR => hR.1⟩
  exact csInf_le hbdd (isTwoWayLossySumRateAchievable_uncoded P d₁ d₂ hd₁ hd₂ hD₁ hD₂)

/-- Bounds for every rational two-way lossy source coding instance quantified in `Statement`. -/
theorem instance_bounds {k₁ k₂ : ℕ} (w : Fin k₁ → Fin k₂ → ℕ)
    (d₁ : Fin k₁ → Fin k₁ → ℕ) (d₂ : Fin k₂ → Fin k₂ → ℕ)
    (a₁ b₁ a₂ b₂ : ℕ) (hw : 0 < ∑ x₁, ∑ x₂, w x₁ x₂)
    (hd₁ : ∀ x, d₁ x x = 0) (hd₂ : ∀ y, d₂ y y = 0) :
    0 ≤ twoWayLossyMinSumRate (sourceOfWeights w hw) (distOfTable d₁) (distOfTable d₂)
          ((a₁ : ℝ) / (b₁ : ℝ)) ((a₂ : ℝ) / (b₂ : ℝ)) ∧
    twoWayLossyMinSumRate (sourceOfWeights w hw) (distOfTable d₁) (distOfTable d₂)
          ((a₁ : ℝ) / (b₁ : ℝ)) ((a₂ : ℝ) / (b₂ : ℝ)) ≤
      log2 ((k₁ * k₂ : ℕ) : ℝ) := by
  have hk₁ : 0 < k₁ := by
    rcases Nat.eq_zero_or_pos k₁ with h | h
    · subst h; simp at hw
    · exact h
  have hk₂ : 0 < k₂ := by
    rcases Nat.eq_zero_or_pos k₂ with h | h
    · subst h; simp at hw
    · exact h
  have : Nonempty (Fin k₁) := ⟨⟨0, hk₁⟩⟩
  have : Nonempty (Fin k₂) := ⟨⟨0, hk₂⟩⟩
  have hd₁' : ∀ x : Fin k₁, (distOfTable d₁).dist x x = 0 := fun x => by
    simp [distOfTable, hd₁ x]
  have hd₂' : ∀ y : Fin k₂, (distOfTable d₂).dist y y = 0 := fun y => by
    simp [distOfTable, hd₂ y]
  have hD₁ : 0 ≤ (a₁ : ℝ) / (b₁ : ℝ) := by positivity
  have hD₂ : 0 ≤ (a₂ : ℝ) / (b₂ : ℝ) := by positivity
  refine ⟨twoWayLossyMinSumRate_nonneg _ _ _ hd₁' hd₂' hD₁ hD₂, ?_⟩
  simpa using twoWayLossyMinSumRate_le (sourceOfWeights w hw)
    (distOfTable d₁) (distOfTable d₂) hd₁' hd₂' hD₁ hD₂

/-- Achievability is monotone in the sum-rate: the same protocol meets a larger
    rate budget, since `max 1 ⌊2 ^ (n * (R + ε))⌋₊` is monotone in `R`. -/
theorem isTwoWayLossySumRateAchievable_mono_rate
    (P : ProbDist (X₁ × X₂)) (d₁ : Distortion X₁ X₁) (d₂ : Distortion X₂ X₂)
    {D₁ D₂ R R' : ℝ} (hR : R ≤ R')
    (h : IsTwoWayLossySumRateAchievable P d₁ d₂ D₁ D₂ R) :
    IsTwoWayLossySumRateAchievable P d₁ d₂ D₁ D₂ R' := by
  refine ⟨le_trans h.1 hR, fun ε hε => ?_⟩
  obtain ⟨q, hq, N, hN, hn⟩ := h.2 ε hε
  refine ⟨q, hq, N, hN, fun n hnN => ?_⟩
  obtain ⟨M, stepA, stepB, dec₁, dec₂, hM, hprod, hdist₁, hdist₂⟩ := hn n hnN
  refine ⟨M, stepA, stepB, dec₁, dec₂, hM, le_trans hprod ?_, hdist₁, hdist₂⟩
  have hfloor : Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R + ε))) ≤
      Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R' + ε))) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)))
  exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, le_trans hfloor (Nat.le_max_right _ _)⟩

/-- Achievability is monotone in each distortion threshold: the same protocol
    meets looser distortion budgets. -/
theorem isTwoWayLossySumRateAchievable_mono_distortion
    (P : ProbDist (X₁ × X₂)) (d₁ : Distortion X₁ X₁) (d₂ : Distortion X₂ X₂)
    {D₁ D₂ D₁' D₂' R : ℝ} (hD₁ : D₁ ≤ D₁') (hD₂ : D₂ ≤ D₂')
    (h : IsTwoWayLossySumRateAchievable P d₁ d₂ D₁ D₂ R) :
    IsTwoWayLossySumRateAchievable P d₁ d₂ D₁' D₂' R := by
  refine ⟨h.1, fun ε hε => ?_⟩
  obtain ⟨q, hq, N, hN, hn⟩ := h.2 ε hε
  refine ⟨q, hq, N, hN, fun n hnN => ?_⟩
  obtain ⟨M, stepA, stepB, dec₁, dec₂, hM, hprod, hdist₁, hdist₂⟩ := hn n hnN
  exact ⟨M, stepA, stepB, dec₁, dec₂, hM, hprod, by linarith, by linarith⟩

/-- The minimum sum-rate is antitone in each distortion threshold: looser
    distortion budgets cannot require a larger sum-rate. -/
theorem twoWayLossyMinSumRate_antitone_distortion [Nonempty X₁] [Nonempty X₂]
    (P : ProbDist (X₁ × X₂)) (d₁ : Distortion X₁ X₁) (d₂ : Distortion X₂ X₂)
    (hd₁ : ∀ x, d₁.dist x x = 0) (hd₂ : ∀ y, d₂.dist y y = 0)
    {D₁ D₂ D₁' D₂' : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (h₁ : D₁ ≤ D₁') (h₂ : D₂ ≤ D₂') :
    twoWayLossyMinSumRate P d₁ d₂ D₁' D₂' ≤ twoWayLossyMinSumRate P d₁ d₂ D₁ D₂ := by
  unfold twoWayLossyMinSumRate
  apply csInf_le_csInf
  · exact ⟨0, fun _ hR => hR.1⟩
  · exact ⟨_, isTwoWayLossySumRateAchievable_uncoded P d₁ d₂ hd₁ hd₂ hD₁ hD₂⟩
  · intro R hR
    exact isTwoWayLossySumRateAchievable_mono_distortion P d₁ d₂ h₁ h₂ hR

/-- The infimum rate itself is achievable: for each `ε > 0`, some achievable
    rate lies within `ε / 2` of the infimum, and its protocol at tolerance
    `ε / 2` meets the infimum rate at tolerance `ε`. -/
theorem isTwoWayLossySumRateAchievable_minSumRate [Nonempty X₁] [Nonempty X₂]
    (P : ProbDist (X₁ × X₂)) (d₁ : Distortion X₁ X₁) (d₂ : Distortion X₂ X₂)
    (hd₁ : ∀ x, d₁.dist x x = 0) (hd₂ : ∀ y, d₂.dist y y = 0)
    {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) :
    IsTwoWayLossySumRateAchievable P d₁ d₂ D₁ D₂
      (twoWayLossyMinSumRate P d₁ d₂ D₁ D₂) := by
  refine ⟨twoWayLossyMinSumRate_nonneg P d₁ d₂ hd₁ hd₂ hD₁ hD₂, fun ε hε => ?_⟩
  have hne : ({ R : ℝ | IsTwoWayLossySumRateAchievable P d₁ d₂ D₁ D₂ R }).Nonempty :=
    ⟨_, isTwoWayLossySumRateAchievable_uncoded P d₁ d₂ hd₁ hd₂ hD₁ hD₂⟩
  have hlt : twoWayLossyMinSumRate P d₁ d₂ D₁ D₂ <
      twoWayLossyMinSumRate P d₁ d₂ D₁ D₂ + ε / 2 := by linarith
  obtain ⟨R, hRach, hRlt⟩ := exists_lt_of_csInf_lt hne hlt
  obtain ⟨q, hq, N, hN, hn⟩ := hRach.2 (ε / 2) (by linarith)
  refine ⟨q, hq, N, hN, fun n hnN => ?_⟩
  obtain ⟨M, stepA, stepB, dec₁, dec₂, hM, hprod, hdist₁, hdist₂⟩ := hn n hnN
  refine ⟨M, stepA, stepB, dec₁, dec₂, hM, le_trans hprod ?_, by linarith, by linarith⟩
  have hfloor : Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R + ε / 2))) ≤
      Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (twoWayLossyMinSumRate P d₁ d₂ D₁ D₂ + ε))) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)))
  exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, le_trans hfloor (Nat.le_max_right _ _)⟩

end InfoTheory.Known.Certificates.TwoWayLossySourceCodingComputability
