import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Estimates for moving endpoints. J stores limiting joint visit moments. -/
namespace Window
open Finset Filter Topology

theorem single_bound {g h k a b j : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hj : j ≤ k * (g*b + h*a + k)) :
    g/a * (h/b) * j ≤ g^2*h^2 + g^2*k^2 + h^2*k^2 := by
  have ap : 0 < a := by linarith
  have bp : 0 < b := by linarith
  calc
    _ ≤ g/a * (h/b) * (k * (g*b + h*a + k)) :=
      mul_le_mul_of_nonneg_left hj (by positivity)
    _ = (g^2*h*k)/a + (h^2*g*k)/b + (g*h*k^2)/(a*b) := by
      field_simp
    _ ≤ g^2*h*k + h^2*g*k + g*h*k^2 := by
      have hab : 1 ≤ a*b := one_le_mul_of_one_le_of_one_le ha hb
      exact add_le_add (add_le_add (div_le_self (by positivity) ha)
        (div_le_self (by positivity) hb)) (div_le_self (by positivity) hab)
    _ ≤ _ := by
      nlinarith only [sq_nonneg (g*h-g*k), sq_nonneg (g*h-h*k), sq_nonneg (g*k-h*k)]

theorem translated_sum {X : Type*} [AddCommGroup X] (g : X → ℝ)
    {s t : Finset X} (hd : ∀ u ∈ s, ∀ v ∈ s, u-v ∈ t) {u : X} (hu : u ∈ s) :
    ∑ v ∈ s, g (u-v)^2 ≤ ∑ v ∈ t, g v^2 := by
  classical
  have hsub : s.image (fun v => u-v) ⊆ t := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact hd u hu v hv
  calc
    _ = ∑ v ∈ s.image (fun v => u-v), g v^2 := by
      rw [sum_image (by intro i _ j _ h; exact sub_right_inj.mp h)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)

theorem weighted_second {X : Type*} [AddCommGroup X] (g a : X → ℝ) (J : X → X → ℝ)
    {s t : Finset X} (hn : ∀ u, 0 ≤ g u) (hs : ∀ u, g (-u) = g u)
    (ha : ∀ u ∈ s, 1 ≤ a u) (hd : ∀ u ∈ s, ∀ v ∈ s, u-v ∈ t)
    (hj : ∀ u ∈ s, ∀ v ∈ s, J u v ≤ g (u-v) * (g u * a v + g v * a u + g (u-v))) :
    (∑ u ∈ s, ∑ v ∈ s, g u / a u * (g v / a v) * J u v) ≤
    (∑ u ∈ s, g u^2)^2 + 2 * (∑ u ∈ s, g u^2) * (∑ v ∈ t, g v^2) := by
  have oneSide : (∑ u ∈ s, ∑ v ∈ s, g u^2 * g (u-v)^2) ≤
      (∑ u ∈ s, g u^2) * (∑ v ∈ t, g v^2) := by
    rw [sum_mul]
    refine sum_le_sum fun u hu => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (translated_sum g hd hu) (sq_nonneg _)
  have other : (∑ u ∈ s, ∑ v ∈ s, g v^2 * g (u-v)^2) ≤
      (∑ u ∈ s, g u^2) * (∑ v ∈ t, g v^2) := by
    rw [sum_comm]
    have flip : ∀ u v, g (v-u) = g (u-v) := fun u v => by
      rw [← neg_sub u v, hs]
    convert oneSide using 1
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [flip u v]
  calc
    _ ≤ ∑ u ∈ s, ∑ v ∈ s,
        (g u^2 * g v^2 + g u^2 * g (u-v)^2 + g v^2 * g (u-v)^2) :=
      sum_le_sum fun u hu => sum_le_sum fun v hv =>
        single_bound (hn _) (hn _) (hn _) (ha u hu) (ha v hv) (hj u hu v hv)
    _ ≤ _ := by
      simp only [sum_add_distrib]
      have h : (∑ u ∈ s, ∑ v ∈ s, g u^2 * g v^2) = (∑ u ∈ s, g u^2)^2 := by
        rw [sq, sum_mul]
        simp only [mul_sum]
      rw [h]
      linarith


theorem shifts (p : ℕ → ℝ) (hp : ∀ n, 0 < p n)
    (step : Tendsto (fun n => p n / p (n+1)) atTop (𝓝 1)) (j : ℕ) :
    Tendsto (fun n => p n / p (n+j)) atTop (𝓝 1) := by
  induction j with
  | zero => simp [div_self, (hp _).ne']
  | succ k ih =>
    have H := ih.mul (step.comp (tendsto_add_atTop_nat k))
    rw [one_mul] at H
    apply H.congr'
    exact Eventually.of_forall fun n => by
      change p n / p (n+k) * (p (n+k) / p (n+k+1)) = p n / p (n+k+1)
      have := hp (n+k)
      field_simp

theorem plane_cube (p r q : ℕ → ℝ) (C : ℝ) (j : ℕ) (hp : ∀ n, 0 < p n)
    (hpr : ∀ n, p n ≤ r n)
    (step : Tendsto (fun n => p n / p (n+1)) atTop (𝓝 1))
    (loss : ∀ᶠ n in atTop, |q n-r n| ≤ C * (p (n-j) - p (n+j))) :
    Tendsto (fun n => q n / r n) atTop (𝓝 1) := by
  have hj := shifts p hp step j
  have hm : Tendsto (fun n => p (n-j) / p n) atTop (𝓝 1) := by
    apply (hj.comp (tendsto_sub_atTop_nat j)).congr'
    filter_upwards [eventually_ge_atTop j] with n hn
    simp [Nat.sub_add_cancel hn]
  have hi : Tendsto (fun n => p (n+j) / p n) atTop (𝓝 1) := by
    simpa [inv_div] using hj.inv₀ (by norm_num)
  have H := (hm.sub hi).const_mul C
  rw [sub_self, mul_zero] at H
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_const_nhds.squeeze' H (Eventually.of_forall fun n => dist_nonneg) ?_
  filter_upwards [loss] with n hn
  have hr := lt_of_lt_of_le (hp n) (hpr n)
  rw [Real.dist_eq, div_sub_one hr.ne', abs_div, abs_of_pos hr]
  calc
    _ ≤ |q n-r n| / p n :=
      div_le_div_of_nonneg_left (abs_nonneg _) (hp n) (hpr n)
    _ ≤ C * (p (n-j) - p (n+j)) / p n :=
      div_le_div_of_nonneg_right hn (hp n).le
    _ = _ := by simp [mul_div_assoc, sub_div]
end Window
