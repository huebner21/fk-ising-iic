import Visit

/-! Truncated version of the separated-radii criterion.
    The available radii and diagonal bound may depend on the allowed loss.
    μ, f and M denote E[V], E[V F] and E[V_i V_j] respectively. -/
namespace Trim
open Filter Finset
open scoped Topology

theorem no_excess {upper : ℝ}
    (available : ∀ ε : ℝ, 0 < ε → ∃ (μ : ℕ → ℝ) (M : ℕ → ℕ → ℝ) (C : ℝ),
      (∀ i, 1 - ε ≤ μ i) ∧ (∀ i j, M i j = M j i) ∧ (∀ i, M i i ≤ C) ∧
      (∀ i, ∀ q > upper, ∀ᶠ j in atTop, M i j ≤ q) ∧
      Visit.BlockNonneg fun i j => M i j - μ i - μ j + 1) : 1 ≤ upper := by
  by_contra! h
  let ε := (1 - upper) / 4
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨μ,M,C,hm,hs,hd,hc,pos⟩ := available ε he
  have hh : 0 ≤ upper + 3*ε - 1 := by
    refine Visit.separated pos (fun i j => by rw [hs i j]; ring)
      (C := C + 2*ε - 1) (fun i => by linarith [hd i, hm i]) ?_
    exact Eventually.of_forall fun i => (hc i (upper+ε) (by linarith)).mono
      fun j hj => by linarith [hm i, hm j]
  unfold ε at hh
  linarith

/-- An untrimmed test converging to v permits the hypothesis |f-v|≤2ε
    after discarding a finite initial segment. Center at one, even if μ<1. -/
theorem identify {m v : ℝ}
    (available : ∀ ε : ℝ, 0 < ε → ∃ (μ f : ℕ → ℝ) (M : ℕ → ℕ → ℝ) (C : ℝ),
      (∀ i, 1 - ε ≤ μ i) ∧ (∀ i, |f i - v| ≤ 2*ε) ∧
      (∀ i j, M i j = M j i) ∧ (∀ i, M i i ≤ C) ∧
      (∀ i, ∀ q > (1:ℝ), ∀ᶠ j in atTop, M i j ≤ q) ∧
      Visit.BlockNonneg fun i j => M i j - μ i - μ j + 1 - (f i-m)*(f j-m)) :
    v = m := by
  by_contra h
  have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  obtain ⟨ε,he,hsmall⟩ := exists_between (lt_min
    (div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (show (0:ℝ)<4 by norm_num))
    (div_pos hp (show (0:ℝ)<16 by norm_num)))
  obtain ⟨μ,f,M,C,hm,hf,hs,hd,hc,pos⟩ := available ε he
  obtain ⟨hε,hq⟩ := lt_min_iff.mp hsmall
  have prod (i j : ℕ) : (v-m)^2 / 4 ≤ (f i-m)*(f j-m) := by
    obtain ⟨ai,bi⟩ := abs_le.mp (hf i)
    obtain ⟨aj,bj⟩ := abs_le.mp (hf j)
    rcases lt_or_gt_of_ne h with neg|pos'
    · rw [abs_of_neg (sub_neg.mpr neg)] at hε
      have hh := mul_le_mul (show (m-v)/2 ≤ m - f i by linarith)
        (show (m-v)/2 ≤ m - f j by linarith) (by linarith) (by linarith)
      nlinarith
    · rw [abs_of_pos (sub_pos.mpr pos')] at hε
      have hh := mul_le_mul (show (v-m)/2 ≤ f i - m by linarith)
        (show (v-m)/2 ≤ f j - m by linarith) (by linarith) (by linarith)
      nlinarith
  have hh : 0 ≤ 3*ε - (v-m)^2/4 := by
    refine Visit.separated pos (fun i j => by rw [hs i j]; ring)
      (C := C + 2*ε - 1) (fun i => by nlinarith [hd i, hm i, sq_nonneg (f i-m)]) ?_
    exact Eventually.of_forall fun i => (hc i (1+ε) (by linarith)).mono
      fun j hj => by linarith [hm i, hm j, prod i j]
  linarith

end Trim
