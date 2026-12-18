import Assembly

open Filter Topology
noncomputable section
namespace IIC

/-- All information required of a subsequence on which the one-step
    ratio is at least c. This is obtained on paper using FK exploration,
    the joint switch and translation of the half-space condition. -/
def Sector (X : Type*) (c : ℝ) : Prop :=
  ∃ d : Assembly.Data X, (∀ u, c ≤ d.a u) ∧ (∀ i j, d.M i j = d.M j i) ∧
    Visit.BlockNonneg (fun i j => d.M i j - 1)

/-- From the subsequence input up to fixed starting-point shifts for the cube. -/
theorem one_step {X : Type*} (p : ℕ → ℝ)
    (hp : ∀ n, 0 < p n) (mono : Antitone p)
    (extract : ∀ c : ℝ, 1 < c → (∃ᶠ n in atTop, c ≤ p n / p (n+1)) → Sector X c) :
    Tendsto (fun n => p n / p (n+1)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    exact Eventually.of_forall fun n => hl.trans_le
      ((le_div_iff₀ (hp (n+1))).mpr (by simpa using mono (Nat.le_succ n)))
  · intro c hc
    by_contra hb
    have hh : ∃ᶠ n in atTop, c ≤ p n / p (n+1) := by
      intro no
      exact hb (no.mono fun _ hi => lt_of_not_ge hi)
    obtain ⟨d,h,s,b⟩ := extract c hc hh
    exact hc.ne (d.no_excess hc.le h s b).symm

theorem cube_ratio {X : Type*} (p r q : ℕ → ℝ) (C : ℝ) (j : ℕ)
    (hp : ∀ n, 0 < p n) (mono : Antitone p)
    (extract : ∀ c : ℝ, 1 < c → (∃ᶠ n in atTop, c ≤ p n / p (n+1)) → Sector X c)
    (hpr : ∀ n, p n ≤ r n)
    (loss : ∀ᶠ n in atTop, |q n-r n| ≤ C * (p (n-j) - p (n+j))) :
    Tendsto (fun n => q n / r n) atTop (𝓝 1) :=
  Window.plane_cube p r q C j hp hpr (one_step p hp mono extract) loss

/-- For each temperature choose a shell whose excess probability over
    percolation is at most eps times the percolation probability.
    x and y include the same cylinder event. -/
theorem ordered_diagonal (p b x y eps : ℕ → ℝ) (L : ℝ)
    (hp : ∀ i, 0 < p i) (hpb : ∀ i, p i ≤ b i)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, y i ≤ p i)
    (gap : ∀ i, 0 ≤ x i - y i ∧ x i - y i ≤ b i - p i)
    (small : ∀ i, b i - p i ≤ eps i * p i)
    (he : Tendsto eps atTop (𝓝 0))
    (shell : Tendsto (fun i => x i / b i) atTop (𝓝 L)) :
    Tendsto (fun i => y i / p i) atTop (𝓝 L) := by
  have H : Tendsto (fun i => dist (y i / p i) (x i / b i)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze he (fun i => dist_nonneg) (fun i => ?_)
    rw [Real.dist_eq, abs_le]
    have pp := hp i
    have pb := hpb i
    have bb := pp.trans_le pb
    have g := gap i
    have h := small i
    have t : x i ≤ b i := by linarith [hy i]
    have v := div_le_div_of_nonneg_left (hx i) pp pb
    have a : x i / p i - y i / p i ≤ eps i := by
      rw [← sub_div, div_le_iff₀ pp]
      exact g.2.trans h
    have c : x i / p i - x i / b i ≤ eps i := by
      rw [div_sub_div _ _ pp.ne' bb.ne', div_le_iff₀ (mul_pos pp bb)]
      nlinarith [mul_le_mul_of_nonneg_right t (sub_nonneg.mpr pb),
        mul_le_mul_of_nonneg_right h bb.le]
    have d := div_le_div_of_nonneg_right (sub_nonneg.mp g.1) pp.le
    constructor <;> linarith
  have hh : Tendsto (fun i => y i / p i - x i / b i) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq, sub_zero] using H
  simpa only [zero_add, sub_add_cancel] using hh.add shell

end IIC
