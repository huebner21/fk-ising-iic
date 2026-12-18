import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
The separated-scales argument of Visits §2. Work with limiting second
moments, without identifying a nonlocal event under weak convergence.
The indices enumerate the radii, starting beyond any finite exceptions.
-/
noncomputable section
namespace Visit
open Filter Finset
open scoped Topology

/-- For every finite list of distinct radii, the sum of all entries of
the corresponding principal block is nonnegative. For covariance matrices
this is the variance of a sum. -/
def BlockNonneg (G : ℕ → ℕ → ℝ) : Prop :=
  ∀ s : Finset ℕ, 0 ≤ ∑ i ∈ s, ∑ j ∈ s, G i j

/-- A symmetric block-nonnegative matrix with bounded diagonal cannot be
uniformly negative at successively separated radii. -/
theorem separated {G : ℕ → ℕ → ℝ} {C q : ℝ} (pos : BlockNonneg G)
    (symm : ∀ i j, G i j = G j i) (diag : ∀ i, G i i ≤ C)
    (cross : ∀ᶠ i in atTop, ∀ᶠ j in atTop, G i j ≤ q) : 0 ≤ q := by
  by_contra! hq
  let P (i : ℕ) := ∀ᶠ j in atTop, G i j ≤ q
  have choose (k : ℕ) : ∃ s : Finset ℕ, s.card = k ∧ (∀ i ∈ s, P i) ∧
      ∑ i ∈ s, ∑ j ∈ s, G i j ≤ (k : ℝ) * (C + (k - (1:ℝ)) * q) := by
    induction k with
    | zero => exact ⟨∅, by simp⟩
    | succ k ih =>
      obtain ⟨s,hs,hP,hB⟩ := ih
      have hnext : ∀ᶠ j in atTop, ∀ i ∈ s, G i j ≤ q := s.eventually_all.mpr hP
      obtain ⟨n,hn,hnP,hnG⟩ :=
        ((eventually_gt_atTop (s.sup id)).and (cross.and hnext)).exists
      have hn' : n ∉ s := fun h => (not_le_of_gt hn) (le_sup (f := id) h)
      refine ⟨insert n s, by rw [card_insert_of_notMem hn', hs], ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hm
        · exact hnP
        · exact hP i hm
      · have row : ∑ i ∈ s, G n i ≤ (k:ℝ) * q := by
          simpa only [hs,nsmul_eq_mul] using
            s.sum_le_card_nsmul (G n) q (fun i hi => (symm n i).trans_le (hnG i hi))
        have col : ∑ i ∈ s, G i n ≤ (k:ℝ) * q := by
          simpa only [hs,nsmul_eq_mul] using s.sum_le_card_nsmul (fun i => G i n) q hnG
        simp only [sum_insert hn', sum_add_distrib, Nat.cast_succ]
        linarith [diag n]
  obtain ⟨k,hk⟩ := exists_nat_gt (max (0:ℝ) (C / (-q) + 1))
  obtain ⟨s,_,_,hB⟩ := choose k
  have hk0 := lt_of_le_of_lt (le_max_left _ _) hk
  have hk1 := lt_of_le_of_lt (le_max_right _ _) hk
  have hC : C / (-q) < (k:ℝ) - 1 := by linarith
  have hD := (div_lt_iff₀ (neg_pos.mpr hq)).mp hC
  exact (not_lt_of_ge ((pos s).trans hB))
    (mul_neg_of_pos_of_neg hk0 (by linarith))

/-- The directional contradiction. M i j is the limiting raw second
moment of two unit-mean visits. -/
theorem directional {M : ℕ → ℕ → ℝ} {C upper : ℝ}
    (pos : BlockNonneg fun i j => M i j - 1)
    (symm : ∀ i j, M i j = M j i) (diag : ∀ i, M i i ≤ C)
    (cross : ∀ i, ∀ q > upper, ∀ᶠ j in atTop, M i j ≤ q) : 1 ≤ upper := by
  by_contra! h
  obtain ⟨q,hq,hq'⟩ := exists_between h
  have hh : 0 ≤ q - 1 := by
    apply separated pos (fun i j => by rw [symm i j])
      (C := C - 1) (fun i => sub_le_sub (diag i) le_rfl)
    exact Eventually.of_forall (fun i => (cross i q hq).mono
      (fun j hj => sub_le_sub hj le_rfl))
  linarith

/-- Identification. f i is the test moment E[U_i F] and m is E[F].
The last hypothesis is the centered Cauchy-Schwarz inequality for |F| ≤ 1,
taken on sums over finite radii. -/
theorem identify {M : ℕ → ℕ → ℝ} {C m v : ℝ} {f : ℕ → ℝ}
    (symm : ∀ i j, M i j = M j i) (diag : ∀ i, M i i ≤ C)
    (cross : ∀ i, ∀ q > (1:ℝ), ∀ᶠ j in atTop, M i j ≤ q)
    (hf : Tendsto f atTop (𝓝 v))
    (pos : BlockNonneg fun i j => M i j - 1 - (f i - m) * (f j - m)) : v = m := by
  by_contra h
  have hp : 0 < (v-m)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  have hc : ∀ᶠ i in atTop, ∀ᶠ j in atTop,
      M i j - 1 - (f i - m) * (f j - m) ≤ -((v-m)^2 / 4) := by
    have hlim := (hf.sub_const m).mul_const (v-m)
    have htail : 3 * (v-m)^2 / 4 < (v-m)*(v-m) := by nlinarith
    filter_upwards [hlim.eventually_const_lt htail] with i hi
    have hi' : (v-m)^2 / 2 < (f i - m) * (v-m) := by
      change 3 * (v-m)^2 / 4 < (f i - m) * (v-m) at hi
      linarith
    filter_upwards [(hf.sub_const m).const_mul (f i - m) |>.eventually_const_lt hi',
      cross i (1 + (v-m)^2 / 4) (by linarith)] with j hj hm
    change (v-m)^2 / 2 < (f i - m) * (f j - m) at hj
    linarith
  have hh := separated pos (fun i j => by rw [symm i j, mul_comm (f i - m)])
    (C := C - 1) (fun i => by nlinarith [diag i, sq_nonneg (f i - m)]) hc
  linarith


/-! Bridge from finite probability spaces. The underlying configuration set
may vary with the experiment index, and the visits may use the full space. -/

private theorem test_square {Ω : Type*} [Fintype Ω] (p X F : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hF : ∑ x, p x * (F x)^2 ≤ 1) :
    (∑ x, p x * (X x * F x))^2 ≤ ∑ x, p x * (X x)^2 := by
  let d := ∑ x, p x * (X x * F x)
  have he : 0 ≤ ∑ x, (p x * (X x)^2 - (2*d) * (p x * (X x * F x)) +
      d^2 * (p x * (F x)^2)) := by
    refine sum_nonneg fun x _ => ?_
    convert mul_nonneg (hp x) (sq_nonneg (X x - d * F x)) using 1
    ring
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at he
  change 0 ≤ (∑ x, p x * (X x)^2) - 2*d*d + d^2 * (∑ x, p x * (F x)^2) at he
  change d^2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hF (sq_nonneg d)]

/-- The block hypothesis of identification for any finite model, using
centered visits X and a test F whose second moment is at most one. -/
theorem finite_block {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (X : ℕ → Ω → ℝ) (F : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hF : ∑ x, p x * (F x)^2 ≤ 1) :
    BlockNonneg fun i j =>
      (∑ x, p x * (X i x * X j x)) -
      (∑ x, p x * (X i x * F x)) * (∑ x, p x * (X j x * F x)) := by
  intro s
  have a : ∑ i ∈ s, ∑ j ∈ s, ∑ x, p x * (X i x * X j x) =
      ∑ x, p x * (∑ i ∈ s, X i x)^2 := by
    conv_lhs =>
      arg 2
      ext i
      rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp only [sq, mul_sum, sum_mul]
    rw [sum_comm]
  have b : ∑ i ∈ s, ∑ j ∈ s,
      (∑ x, p x * (X i x * F x)) * (∑ x, p x * (X j x * F x)) =
      (∑ x, p x * ((∑ i ∈ s, X i x) * F x))^2 := by
    simp_rw [← mul_sum, ← sum_mul]
    rw [sq]
    congr 1 <;> rw [sum_comm] <;> simp only [← mul_sum, ← sum_mul]
  simp only [sum_sub_distrib]
  rw [a,b]
  exact sub_nonneg.mpr (test_square p (fun x => ∑ i ∈ s, X i x) F hp hF)

/-- Checking finitely many limiting entries at a time suffices. -/
theorem limit_block {A : ℕ → ℕ → ℕ → ℝ} {M : ℕ → ℕ → ℝ}
    (hA : ∀ n, BlockNonneg (A n))
    (lim : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (M i j))) :
    BlockNonneg M := by
  intro s
  have h : Tendsto (fun n => ∑ i ∈ s, ∑ j ∈ s, A n i j) atTop
      (𝓝 (∑ i ∈ s, ∑ j ∈ s, M i j)) :=
    tendsto_finset_sum s fun i _ => tendsto_finset_sum s fun j _ => lim i j
  exact ge_of_tendsto h (Eventually.of_forall fun n => hA n s)


/-- The passage from the pointwise visit bound (5) to a cross moment
bound on a normalized sector. The index type is the sector itself. -/
theorem row_upper {ι : Type*} (S : ℕ → Finset ι) (G a : ι → ℝ)
    (I : ι → ℕ → ℝ) (M : ℕ → ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (ha : ∀ u, c ≤ a u) (hG : ∀ u, 0 < G u)
    (hD : ∀ i, 0 < ∑ u ∈ S i, G u ^ 2)
    (defM : ∀ i j, M i j =
      (∑ u ∈ S i, G u / a u * I u j) / ∑ u ∈ S i, G u ^ 2)
    (visit : ∀ u, ∀ b > G u, ∀ᶠ j in atTop, I u j ≤ b) :
    ∀ i, ∀ q > 1 / c, ∀ᶠ j in atTop, M i j ≤ q := by
  intro i q hq
  have hq0 : 0 < q := lt_trans (by positivity) hq
  have hterm (u : ι) : ∀ᶠ j in atTop, I u j ≤ G u * (q * a u) := by
    have h : 1 < q * a u := lt_of_lt_of_le ((div_lt_iff₀ hc).mp hq)
      (mul_le_mul_of_nonneg_left (ha u) hq0.le)
    exact visit u _ (lt_mul_of_one_lt_right (hG u) h)
  filter_upwards [(S i).eventually_all.mpr (fun u _ => hterm u)] with j hj
  rw [defM, div_le_iff₀ (hD i), Finset.mul_sum]
  refine sum_le_sum fun u hu => ?_
  have hpos := hc.trans_le (ha u)
  have hg := hG u
  calc G u / a u * I u j
    _ ≤ G u / a u * (G u * (q * a u)) :=
      mul_le_mul_of_nonneg_left (hj u hu) (by positivity)
    _ = q * G u ^ 2 := by
      rw [div_mul_eq_mul_div, div_eq_iff hpos.ne']
      ring

/-- Block nonnegativity in the limit of finite experiments. X denotes the
centered visit variable (U−1), f the limiting test covariances. -/
theorem covariance_block {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (p : (n : ℕ) → Ω n → ℝ) (X : (n : ℕ) → ℕ → Ω n → ℝ)
    (F : (n : ℕ) → Ω n → ℝ) (M : ℕ → ℕ → ℝ) (f : ℕ → ℝ)
    (hp : ∀ n x, 0 ≤ p n x) (hF : ∀ n, ∑ x, p n x * (F n x)^2 ≤ 1)
    (lim : ∀ i j, Tendsto (fun n => ∑ x, p n x * (X n i x * X n j x))
      atTop (𝓝 (M i j)))
    (test : ∀ i, Tendsto (fun n => ∑ x, p n x * (X n i x * F n x))
      atTop (𝓝 (f i))) :
    BlockNonneg fun i j => M i j - f i * f j :=
  limit_block (fun n => finite_block (p n) (X n) (F n) (hp n) (hF n))
    fun i j => (lim i j).sub ((test i).mul (test j))


/-- Removing finitely many exceptional sites from a weighted upper bound.
Only divergence of the denominator is required, not nested sets. -/
theorem weighted_upper {ι : Type*} (S : ℕ → Finset ι) (D H : ι → ℝ)
    (divg : Tendsto (fun n => ∑ i ∈ S n, D i) atTop atTop)
    {k b : ℝ} (hkb : k < b)
    (outside : ∀ᶠ i in cofinite, H i ≤ k * D i) :
    ∀ᶠ n in atTop, (∑ i ∈ S n, H i) / (∑ i ∈ S n, D i) ≤ b := by
  classical
  let E := (eventually_cofinite.mp outside).toFinset
  let f (i : ι) := |H i - k * D i|
  have point (i : ι) : H i ≤ k * D i + if i ∈ E then f i else 0 := by
    by_cases h : i ∈ E
    · rw [if_pos h]
      dsimp [f]
      linarith [le_abs_self (H i - k * D i)]
    · rw [if_neg h, add_zero]
      by_contra hn
      exact h (by simp [E]; exact lt_of_not_ge hn)
  have tail := divg.atTop_mul_const (sub_pos.mpr hkb)
  filter_upwards [divg.eventually (eventually_gt_atTop 0),
    tail.eventually (eventually_ge_atTop (∑ i ∈ E, f i))] with n hn hn'
  change (∑ i ∈ E, f i) ≤ (∑ i ∈ S n, D i) * (b-k) at hn'
  rw [div_le_iff₀ hn]
  have hs := sum_le_sum (s := S n) (fun i _ => point i)
  rw [sum_add_distrib, ← mul_sum, ← sum_filter] at hs
  have he : ∑ i ∈ (S n).filter (· ∈ E), f i ≤ ∑ i ∈ E, f i :=
    sum_le_sum_of_subset_of_nonneg (fun _ hi => (mem_filter.mp hi).2)
      (fun i _ _ => abs_nonneg _)
  linarith

/-- Pointwise upper bound (5) from (4). Here g v stands for G(u−v),
r for G(u), A for the fixed ratio a(u), and P v for the limiting
two-visit probability. -/
theorem pointwise {ι : Type*} (S : ℕ → Finset ι) (G g a P : ι → ℝ)
    (r A : ℝ) (hG : ∀ u, 0 < G u) (hg : ∀ u, 0 ≤ g u)
    (ha : ∀ u, 1 ≤ a u) (hA : 0 ≤ A)
    (zero : Tendsto G cofinite (𝓝 0))
    (ratio : Tendsto (fun v => g v / G v) cofinite (𝓝 1))
    (divg : Tendsto (fun n => ∑ v ∈ S n, G v ^ 2) atTop atTop)
    (pair : ∀ v, P v ≤ g v * (r * a v + G v * A + g v)) :
    ∀ b > r, ∀ᶠ n in atTop,
      (∑ v ∈ S n, G v / a v * P v) / (∑ v ∈ S n, G v ^ 2) ≤ b := by
  intro b hb
  obtain ⟨k,hrk,hkb⟩ := exists_between hb
  refine weighted_upper S (fun v => G v ^ 2) (fun v => G v / a v * P v) divg hkb ?_
  have gz : Tendsto g cofinite (𝓝 0) := by
    simpa only [div_mul_cancel₀ _ (hG _).ne', mul_zero] using ratio.mul zero
  have hlim : Tendsto (fun v => (g v / G v) * (r + G v * A + g v))
      cofinite (𝓝 r) := by
    simpa only [zero_mul, add_zero, one_mul] using
      ratio.mul (((tendsto_const_nhds (x := r)).add (zero.mul_const A)).add gz)
  filter_upwards [hlim.eventually_lt_const hrk] with v hv
  have hvG := hG v
  have hva : 0 < a v := lt_of_lt_of_le zero_lt_one (ha v)
  have hvg := hg v
  have hh : r * a v + G v * A + g v ≤ a v * (r + G v * A + g v) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (ha v)) (show 0 ≤ G v * A + g v by positivity)]
  have hbound : g v * (r + G v * A + g v) ≤ k * G v := by
    change g v / G v * (r + G v * A + g v) < k at hv
    rw [div_mul_eq_mul_div, div_lt_iff₀ hvG] at hv
    exact hv.le
  rw [div_mul_eq_mul_div, div_le_iff₀ hva]
  calc G v * P v
    _ ≤ G v * (g v * (a v * (r + G v * A + g v))) :=
      mul_le_mul_of_nonneg_left ((pair v).trans (mul_le_mul_of_nonneg_left hh hvg)) hvG.le
    _ = (G v * a v) * (g v * (r + G v * A + g v)) := by ring
    _ ≤ (G v * a v) * (k * G v) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = k * G v ^ 2 * a v := by ring



/-- Local arithmetic version of the three diagram estimates. -/
theorem diagram_term {x y z a b p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : p ≤ z * (x * b + y * a + z)) :
    x / a * (y / b) * p ≤ x^2 * y^2 + x^2 * z^2 + y^2 * z^2 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hh : x*b + y*a + z ≤ a*b * (x+y+z) := by
    have hab := one_le_mul_of_one_le_of_one_le ha hb
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg hx hb0.le),
      mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg hy ha0.le),
      mul_nonneg (sub_nonneg.mpr hab) hz]
  have hxy : x*y*(z*(x+y+z)) ≤ x^2*y^2 + x^2*z^2 + y^2*z^2 := by
    nlinarith [sq_nonneg (x*y-x*z), sq_nonneg (x*y-y*z), sq_nonneg (x*z-y*z)]
  rw [div_mul_div_comm, div_mul_eq_mul_div, div_le_iff₀ (mul_pos ha0 hb0)]
  calc x*y*p
    _ ≤ x*y * (z * (a*b * (x+y+z))) := mul_le_mul_of_nonneg_left
      (hp.trans (mul_le_mul_of_nonneg_left hh hz)) (mul_nonneg hx hy)
    _ = x*y*(z*(x+y+z)) * (a*b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hxy (mul_pos ha0 hb0).le

/-- Bounded second moment from (4) and a squared-correlation row bound.
For g u v = G(u−v), the row bound follows by inclusion in the doubled box. -/
theorem diagonal {ι : Type*} (S : Finset ι) (G a : ι → ℝ) (g P : ι → ι → ℝ)
    {C : ℝ} (hG : ∀ u, 0 ≤ G u) (ha : ∀ u, 1 ≤ a u)
    (hg : ∀ u v, 0 ≤ g u v) (symm : ∀ u v, g u v = g v u)
    (pair : ∀ u v, P u v ≤ g u v * (G u * a v + G v * a u + g u v))
    (rows : ∀ u ∈ S, ∑ v ∈ S, g u v ^ 2 ≤ C * ∑ v ∈ S, G v ^ 2)
    (hD : 0 < ∑ v ∈ S, G v ^ 2) :
    (∑ u ∈ S, ∑ v ∈ S, G u / a u * (G v / a v) * P u v) /
      (∑ v ∈ S, G v ^ 2)^2 ≤ 1 + 2*C := by
  let D := ∑ v ∈ S, G v ^ 2
  have bound : ∑ u ∈ S, ∑ v ∈ S, G u ^ 2 * g u v ^ 2 ≤ D * (C*D) := by
    change _ ≤ (∑ u ∈ S, G u ^ 2) * (C*D)
    rw [sum_mul]
    refine sum_le_sum fun u hu => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (rows u hu) (sq_nonneg _)
  have bound' : ∑ u ∈ S, ∑ v ∈ S, G v ^ 2 * g u v ^ 2 ≤ D * (C*D) := by
    rw [sum_comm]
    apply le_trans _ bound
    exact sum_le_sum fun v _ => sum_le_sum fun u _ => by rw [symm u v]
  have diag0 : ∑ u ∈ S, ∑ v ∈ S, G u ^ 2 * G v ^ 2 = D ^ 2 := by
    simp_rw [← mul_sum, ← sum_mul]
    exact (sq D).symm
  rw [div_le_iff₀ (sq_pos_of_pos hD)]
  apply le_trans (sum_le_sum fun u (_ : u ∈ S) => sum_le_sum fun v (_ : v ∈ S) =>
    diagram_term (hG u) (hG v) (hg u v) (ha u) (ha v) (pair u v))
  simp only [sum_add_distrib]
  rw [diag0]
  change D^2 + _ + _ ≤ (1 + 2*C) * D^2
  linarith


end Visit
