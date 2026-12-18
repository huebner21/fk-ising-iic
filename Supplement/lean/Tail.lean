import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Quantitative part of §4.2, after the current and lattice estimates.
A is the directional envelope. The near, intermediate, and distant
bounds on the unnormalised sum are supplied by the lattice argument.
The radii, dyadic summation, slab normalisation, and order of choices
are proved below. The dimension is treated as a real number.
-/

noncomputable section
namespace Tail
open Finset Filter Topology

theorem exponent {d : ℝ} (hd : 4 < d) :
    ∃ p : ℝ, d - 2 < p ∧ p < 2*d - 6 :=
  exists_between (by linarith)

/-- A positive sequence vanishing at infinity attains a maximum on every tail. -/
theorem maximum (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) {m : ℕ}
    (hm : 0 < b m) :
    ∃ R ≥ m, ∀ t ≥ m, b t ≤ b R := by
  obtain ⟨N,hn⟩ := eventually_atTop.mp (hb.eventually_lt_const hm)
  have he : m ∈ Icc m (max m N) := mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩
  obtain ⟨R,hR,hr⟩ := exists_max_image _ b ⟨m,he⟩
  refine ⟨R,(mem_Icc.mp hR).1,fun t ht => ?_⟩
  by_cases h : t ≤ max m N
  · exact hr t (mem_Icc.mpr ⟨ht,h⟩)
  · exact (hn t ((le_max_right m N).trans (not_le.mp h).le)).le.trans (hr m he)

def Record (A : ℕ → ℝ) (p : ℝ) (R : ℕ) : Prop :=
  ∀ t ≥ R, A t ≤ A R * ((t : ℝ) / R)^p

/-- The factor 2^(d-2) for t ≥ 1 can be absorbed in C. -/
theorem records (A : ℕ → ℝ) {C d p : ℝ} (hp : d - 2 < p)
    (pos : ∀ t ≥ 1, 0 < A t)
    (growth : ∀ t ≥ 1, A t ≤ C * (t : ℝ) ^ (d - 2))
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ R ≥ m, Record A p R := by
  let b := fun t : ℕ => A t / (t : ℝ)^p
  have decay : Tendsto b atTop (𝓝 0) := by
    have H := ((tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
    rw [mul_zero] at H
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
    · filter_upwards [eventually_ge_atTop 1] with t ht
      exact div_nonneg (pos t ht).le (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have ht' : 0 < (t : ℝ) := by positivity
      change A t / (t : ℝ)^p ≤ C * (t : ℝ)^(-(p - (d - 2)))
      rw [neg_sub, Real.rpow_sub ht', ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (growth t ht) (by positivity)
  have bm : 0 < b m := div_pos (pos m hm) (by positivity)
  obtain ⟨R,hR,hr⟩ := maximum b decay bm
  refine ⟨R,hR,fun t ht => ?_⟩
  have posR : 0 < (R : ℝ) := by
    exact_mod_cast (show 0 < R from lt_of_lt_of_le hm hR)
  have post : 0 < (t : ℝ) := posR.trans_le (by exact_mod_cast ht)
  have h := (div_le_div_iff₀ (Real.rpow_pos_of_pos post p)
    (Real.rpow_pos_of_pos posR p)).mp (hr t (hR.trans ht))
  rw [Real.div_rpow post.le posR.le, ← mul_div_assoc]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos posR p)).mpr h

/-- The geometric factor is finite precisely in the range needed here. -/
def ratio (d p : ℝ) := (2 : ℝ) ^ (p + (6 - 2*d))

theorem ratio_lt {d p : ℝ} (hp : p < 2*d - 6) : ratio d p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

/-- Each summand is the directional amplification times the spatial bound
    on a shell. Starting at shell zero is an upper bound for a start at three. -/
theorem dyadic {R d p : ℝ} (hR : 0 < R) (hp : p < 2*d - 6) (n : ℕ) :
    ∑ j ∈ range n, ((2:ℝ)^j)^p * ((2:ℝ)^j * R)^(6 - 2*d) ≤
      R^(6 - 2*d) / (1 - ratio d p) := by
  have eq (j : ℕ) : ((2:ℝ)^j)^p * ((2:ℝ)^j * R)^(6 - 2*d) =
      R^(6 - 2*d) * (ratio d p)^j := by
    unfold ratio
    rw [Real.mul_rpow (by positivity) hR.le, Real.rpow_add (by norm_num : (0:ℝ) < 2) p,
        mul_pow, Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2) p,
        Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2) (6 - 2*d)]
    ring
  simp_rw [eq]
  rw [← mul_sum, le_div_iff₀ (sub_pos.mpr (ratio_lt hp)), mul_assoc]
  apply mul_le_of_le_one_right (by positivity)
  have hq : 0 ≤ ratio d p := by unfold ratio; positivity
  linarith only [geom_sum_mul (ratio d p) n, pow_nonneg hq n]


def budget (d p L R : ℝ) (n : ℕ) :=
  R^(2-d) * L^(4-d) + R^(6-2*d) +
  ∑ j ∈ range n, ((2:ℝ)^j)^p * ((2:ℝ)^j * R)^(6 - 2*d)

def constant (d p : ℝ) := 1 + (1 - ratio d p)⁻¹

/-- Cancel the slab-volume factor against each of the three contributions. -/
theorem scaled {R L d p : ℝ} (hR : 0 < R) (hL : 0 < L)
    (hp : p < 2*d - 6) (n : ℕ) :
    R^(d-2) * budget d p L R n ≤ constant d p * (L^(4-d) + R^(4-d)) := by
  unfold budget constant
  have h : 0 < 1 - ratio d p := sub_pos.mpr (ratio_lt hp)
  have he : R^(d-2) * R^(2-d) = 1 := by
    rw [← Real.rpow_add hR, show d-2 + (2-d) = 0 by ring, Real.rpow_zero]
  have hf : R^(d-2) * R^(6-2*d) = R^(4-d) := by
    rw [← Real.rpow_add hR, show d-2 + (6-2*d) = 4-d by ring]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (dyadic hR hp n))
    (Real.rpow_nonneg hR.le _)).trans ?_
  rw [div_eq_mul_inv, mul_add, mul_add, ← mul_assoc, he, hf, ← mul_assoc, hf]
  have hi : 0 ≤ (1 - ratio d p)⁻¹ * L^(4-d) := by positivity
  linarith only [hi]

/-- At fixed cutoff n and slab S, take C to dominate the constants both in
    the per-site budget and in the bound on card(S) / D. -/
theorem normalized {X : Type*} (S : Finset X) (loss : X → ℝ)
    {R L d p C D : ℝ} (hR : 0 < R) (hL : 0 < L) (hp : p < 2*d - 6)
    (hC : 0 ≤ C) (hD : 0 < D) (n : ℕ)
    (size : (S.card : ℝ) / D ≤ C * R^(d-2))
    (bound : ∀ u ∈ S, loss u ≤ C * budget d p L R n) :
    (∑ u ∈ S, loss u) / D ≤ C^2 * constant d p * (L^(4-d) + R^(4-d)) := by
  have f : 0 ≤ budget d p L R n := by unfold budget; positivity
  have h := Finset.sum_le_card_nsmul S loss _ bound
  rw [nsmul_eq_mul] at h
  calc
    _ ≤ (S.card : ℝ) * (C * budget d p L R n) / D :=
      div_le_div_of_nonneg_right h hD.le
    _ = (S.card : ℝ) / D * (C * budget d p L R n) := by ring
    _ ≤ C * R^(d-2) * (C * budget d p L R n) :=
      mul_le_mul_of_nonneg_right size (mul_nonneg hC f)
    _ = C^2 * (R^(d-2) * budget d p L R n) := by ring
    _ ≤ _ := by
      rw [mul_assoc (C^2) (constant d p)]
      exact mul_le_mul_of_nonneg_left (scaled hR hL hp n) (sq_nonneg _)


/-- Pass to a limiting loss using finite truncations, with no bound uniform
    in the site on the rate of convergence of those truncations. -/
theorem limit_normalized {X : Type*} (S : Finset X) (loss : ℕ → X → ℝ)
    {R L d p C D μ : ℝ} (hR : 0 < R) (hL : 0 < L) (hp : p < 2*d - 6)
    (hC : 0 ≤ C) (hD : 0 < D)
    (size : (S.card : ℝ) / D ≤ C * R^(d-2))
    (bound : ∀ n, ∀ u ∈ S, loss n u ≤ C * budget d p L R n)
    (total : Tendsto (fun n => (∑ u ∈ S, loss n u) / D) atTop (𝓝 μ)) :
    μ ≤ C^2 * constant d p * (L^(4-d) + R^(4-d)) :=
  le_of_tendsto total (Eventually.of_forall fun n =>
    normalized S (loss n) hR hL hp hC hD n size (bound n))

/-- The order of quantifiers for the cutoff and selection of radii. -/
theorem select (A : ℕ → ℝ) {C d p : ℝ} (hd : 4 < d) (hp : d - 2 < p)
    (pos : ∀ t ≥ 1, 0 < A t)
    (growth : ∀ t ≥ 1, A t ≤ C * (t : ℝ) ^ (d - 2))
    (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ m : ℕ, ∃ R : ℕ, m ≤ R ∧ 2*L ≤ R ∧ Record A p R ∧
      B*((L : ℝ)^(4-d) + (R : ℝ)^(4-d)) < ε := by
  have H := ((tendsto_rpow_neg_atTop (sub_pos.mpr hd)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul B
  rw [mul_zero] at H
  obtain ⟨N,hN⟩ := eventually_atTop.mp (H.eventually_lt_const (half_pos he))
  let L := max N 1
  have hL : N ≤ L := le_max_left _ _
  refine ⟨L,le_max_right _ _,fun m => ?_⟩
  have ha : 1 ≤ L := le_max_right _ _
  obtain ⟨R,hR,hr⟩ := records A hp pos growth (max m (2*L)) (by omega)
  refine ⟨R,by omega,by omega,hr,?_⟩
  have hl := hN L hL
  have hx := hN R (by omega)
  change B * (L:ℝ)^(-(d-4)) < ε/2 at hl
  change B * (R:ℝ)^(-(d-4)) < ε/2 at hx
  rw [mul_add, ← neg_sub d 4]
  linarith only [hl,hx]

/-- End-to-end numerical estimate for the discarded part in (15).
    Inputs are the polynomial growth hypothesis, the normalizing slab estimate,
    and the bound by the near, intermediate, and dyadic terms of the paper. -/
theorem discarded {X : Type*} (S : ℕ → Finset X) (D A : ℕ → ℝ)
    (loss : ℕ → ℕ → ℕ → X → ℝ) (μ : ℕ → ℕ → ℝ)
    {d p C K : ℝ} (hd : 4 < d) (hpl : d-2 < p) (hpu : p < 2*d-6) (hC : 0 ≤ C)
    (pos : ∀ t ≥ 1, 0 < A t)
    (growth : ∀ t ≥ 1, A t ≤ K * (t : ℝ) ^ (d - 2))
    (denom : ∀ R ≥ 1, 0 < D R)
    (size : ∀ R ≥ 1, ((S R).card : ℝ) / D R ≤ C * (R:ℝ)^(d-2))
    (bound : ∀ L ≥ 1, ∀ R ≥ 2*L, Record A p R → ∀ n, ∀ u ∈ S R,
       loss L R n u ≤ C * budget d p L R n)
    (total : ∀ L ≥ 1, ∀ R ≥ 2*L,
       Tendsto (fun n => (∑ u ∈ S R, loss L R n u) / D R) atTop (𝓝 (μ L R)))
    {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ m : ℕ, ∃ R : ℕ, m ≤ R ∧ 2*L ≤ R ∧
      Record A p R ∧ μ L R < ε := by
  obtain ⟨L,hL,h⟩ := select A hd hpl pos growth (C^2 * constant d p) he
  refine ⟨L,hL,fun m => ?_⟩
  obtain ⟨R,hm,hR,hr,hε⟩ := h m
  have hi : 1 ≤ R := by omega
  refine ⟨R,hm,hR,hr,lt_of_le_of_lt ?_ hε⟩
  exact limit_normalized (S R) (loss L R) (by positivity) (by positivity) hpu hC
    (denom R hi) (size R hi) (bound L hL R hR hr) (total L hL R hR)
/-- For y with projection at most M * (2^j R), the record inequality and
    a_u ≥ A(R) yield uniform amplification control on the shell. -/
theorem amplify {A : ℕ → ℝ} {p a b : ℝ} {R M : ℕ} (j : ℕ)
    (hR : 0 < R) (hM : 1 ≤ M) (recR : Record A p R)
    (ha : A R ≤ a) (ha' : 0 < a) (hb : b ≤ A (M * (2^j * R))) :
    b/a ≤ (M:ℝ)^p * ((2:ℝ)^j)^p := by
  have h : R ≤ M * (2^j * R) := by
    have hh : 1 ≤ 2^j := Nat.succ_le_of_lt (by positivity)
    exact (Nat.le_mul_of_pos_left R hh).trans (Nat.le_mul_of_pos_left _ hM)
  have f := hb.trans (recR _ h)
  have r : 0 < (R:ℝ) := by positivity
  push_cast at f
  rw [show (M:ℝ)*(2^j*R)/R = (M:ℝ)*2^j by field_simp,
    Real.mul_rpow (by positivity) (by positivity)] at f
  rw [div_le_iff₀ ha', mul_comm _ a]
  exact f.trans (mul_le_mul_of_nonneg_right ha (by positivity))

/-- The factor indexed by y is G(y) * (a_y/a_u) * G(y-u)^2.
    For the near part use the pointwise estimate on G(y) and the tail
    of the bubble for the shifted square. -/
theorem near {X : Type*} (S : Finset X) (G r H : X → ℝ)
    {C R L d : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hG : ∀ y ∈ S, 0 ≤ G y)
    (spatial : ∀ y ∈ S, G y ≤ C * R^(2-d))
    (amp : ∀ y ∈ S, r y ≤ C)
    (bubble : ∑ y ∈ S, H y ^ 2 ≤ C * L^(4-d)) :
    ∑ y ∈ S, G y * r y * H y ^ 2 ≤ C^3 * (R^(2-d) * L^(4-d)) := by
  have k : 0 ≤ C * R^(2-d) * C := by positivity
  calc
    _ ≤ ∑ y ∈ S, C * R^(2-d) * C * H y ^ 2 := by
      refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left (amp y hy) (hG y hy)).trans
        (mul_le_mul_of_nonneg_right (spatial y hy) hC)
    _ = C * R^(2-d) * C * (∑ y ∈ S, H y ^ 2) := by rw [mul_sum]
    _ ≤ C * R^(2-d) * C * (C * L^(4-d)) := mul_le_mul_of_nonneg_left bubble k
    _ = _ := by ring

/-- At scale W = 2^j R, T = (2^j)^p. The middle part has W = R, T = 1.
    This uses the mass bound on G and the pointwise bound on G(y-u). -/
theorem shell {X : Type*} (S : Finset X) (G r H : X → ℝ)
    {C W T d : ℝ} (hC : 0 ≤ C) (hW : 0 < W) (hT : 0 ≤ T)
    (hG : ∀ y ∈ S, 0 ≤ G y) (mass : ∑ y ∈ S, G y ≤ C * W^2)
    (amp : ∀ y ∈ S, r y ≤ C * T)
    (bound : ∀ y ∈ S, 0 ≤ H y ∧ H y ≤ C * W^(2-d)) :
    ∑ y ∈ S, G y * r y * H y ^ 2 ≤ C^4 * (T * W^(6-2*d)) := by
  have e : W^2 * (W^(2-d))^2 = W^(6-2*d) := by
    rw [sq (W^(2-d)), ← Real.rpow_add hW,
        show W^2 = W^(2:ℝ) by norm_num, ← Real.rpow_add hW]
    congr 1
    ring
  calc
    _ ≤ ∑ y ∈ S, G y * (C * T) * (C * W^(2-d)) ^ 2 := by
      apply sum_le_sum
      intro y hy
      obtain ⟨hl,hu⟩ := bound y hy
      exact mul_le_mul (mul_le_mul_of_nonneg_left (amp y hy) (hG y hy))
        (pow_le_pow_left₀ hl hu 2) (sq_nonneg _)
        (mul_nonneg (hG y hy) (mul_nonneg hC hT))
    _ = (∑ y ∈ S, G y) * (C * T) * (C * W^(2-d)) ^ 2 := by rw [sum_mul, sum_mul]
    _ ≤ C * W^2 * (C * T) * (C * W^(2-d)) ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right mass (mul_nonneg hC hT)) (sq_nonneg _)
    _ = _ := by rw [← e]; ring

/-- From the two-visit bound (20), mass sums on the box, and the
    directional maximum on the box to the second moment of the trail size. -/
theorem trail_mass {X : Type*} (S : Finset X) (G a : X → ℝ) (g J : X → X → ℝ)
    {C A R : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hG : ∀ y ∈ S, 0 ≤ G y) (mass : ∑ y ∈ S, G y ≤ C * R^2)
    (hg : ∀ y ∈ S, ∀ w ∈ S, 0 ≤ g y w)
    (rows : ∀ y ∈ S, ∑ w ∈ S, g y w ≤ C * R^2)
    (sym : ∀ y w, g y w = g w y)
    (amp : ∀ w ∈ S, a w ≤ C * A)
    (pair : ∀ y ∈ S, ∀ w ∈ S,
      J y w ≤ g y w * (G y * a w + G w * a y)) :
    ∑ y ∈ S, ∑ w ∈ S, J y w ≤ 2 * C^3 * A * R^4 := by
  let f := fun y w => g y w * (G y * a w)
  have terms : ∀ y ∈ S, ∀ w ∈ S, J y w ≤ f y w + f w y := by
    intro y hy w hw
    refine (pair y hy w hw).trans_eq ?_
    unfold f
    rw [mul_add, sym w y]
  have bd : (∑ y ∈ S, ∑ w ∈ S, f y w) ≤ C^3 * A * R^4 := by
    calc
      _ ≤ ∑ y ∈ S, C * R^2 * (G y * (C * A)) := by
        apply sum_le_sum
        intro y hy
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (rows y hy)
          (mul_nonneg (hG y hy) (mul_nonneg hC hA)))
        rw [sum_mul]
        exact sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (amp w hw) (hG y hy)) (hg y hy w hw)
      _ = C * R^2 * ((∑ y ∈ S, G y) * (C * A)) := by rw [sum_mul, mul_sum]
      _ ≤ C * R^2 * (C * R^2 * (C * A)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right mass (mul_nonneg hC hA)) (by positivity)
      _ = _ := by ring
  refine le_trans (sum_le_sum fun y hy => sum_le_sum (terms y hy)) ?_
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun y w => f w y)]
  linarith only [bd]

/-- The factor 1/A gained on squaring the normalisation is harmless. -/
theorem trail_diagonal {D R B C A total moment : ℝ}
    (hC : 0 ≤ C) (hD : 0 < D) (hA : 1 ≤ A)
    (mass : R^2 ≤ C * D) (trail : total ≤ 2 * C^3 * A * R^4)
    (count : moment ≤ (B / (D*A))^2 * total) :
    moment ≤ 2 * B^2 * C^5 := by
  have ha : 0 < A := zero_lt_one.trans_le hA
  have hr : R^4 ≤ (C*D)^2 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg R) mass 2
  calc
    _ ≤ _ := count
    _ ≤ (B/(D*A))^2 * (2 * C^3 * A * (C*D)^2) := by
      exact mul_le_mul_of_nonneg_left
        (trail.trans (mul_le_mul_of_nonneg_left hr (by positivity))) (sq_nonneg _)
    _ = (2 * B^2 * C^5)/A := by field_simp
    _ ≤ _ := div_le_self (by positivity) hA

/-- Supremum defining the directional envelope. -/
def envelope {X : Type*} (a θ : X → ℝ) (t : ℕ) :=
  sSup (a '' {u | θ u ≤ (t:ℝ)})

/-- The hypothesis "axis" is the lower bound on G at a chosen point on a
    signed coordinate axis beyond level t. No strictness is assumed at ties. -/
theorem envelope_bounds {X : Type*} (a θ G : X → ℝ) (o : X) {c d : ℝ} (hc : 0 < c)
    (orig : θ o = 0) (unit : a o = 1)
    (sector : ∀ u v, θ u < θ v → a u ≤ a v)
    (visit : ∀ u, G u * a u ≤ 1)
    (axis : ∀ t : ℕ, 1 ≤ t → ∃ z, (t:ℝ) < θ z ∧ c * (t:ℝ)^(2-d) ≤ G z)
    (t : ℕ) (ht : 1 ≤ t) :
    1 ≤ envelope a θ t ∧ envelope a θ t ≤ c⁻¹ * (t:ℝ)^(d-2) ∧
    (∀ y, θ y ≤ (t:ℝ) → a y ≤ envelope a θ t) ∧
    (∀ u, (t:ℝ) < θ u → envelope a θ t ≤ a u) := by
  let S := a '' {u | θ u ≤ (t:ℝ)}
  have ho : a o ∈ S := ⟨o, by simp [orig], rfl⟩
  have hn : S.Nonempty := ⟨a o,ho⟩
  have upper (u : X) (hu : (t:ℝ) < θ u) : a u ∈ upperBounds S := by
    rintro _ ⟨v,hv,rfl⟩
    exact sector v u (lt_of_le_of_lt hv hu)
  obtain ⟨z,hz,hg⟩ := axis t ht
  have hb : BddAbove S := ⟨a z,upper z hz⟩
  have low := le_csSup hb ho
  rw [unit] at low
  have hu := csSup_le hn (upper z hz)
  refine ⟨low,hu.trans ?_,fun y hy => le_csSup hb ⟨y,hy,rfl⟩,
    fun u hu' => csSup_le hn (upper u hu')⟩
  have ha : 0 ≤ a z := zero_le_one.trans (low.trans hu)
  have he := (mul_le_mul_of_nonneg_right hg ha).trans (visit z)
  have hx : 0 < (t:ℝ) := by positivity
  rw [show (2:ℝ) - d = -(d-2) by ring, Real.rpow_neg hx.le] at he
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  apply (div_le_one (Real.rpow_pos_of_pos hx (d-2))).mp
  rw [div_eq_mul_inv, mul_comm (a z), mul_right_comm]
  exact he

/-- Add the near, intermediate, and dyadic pieces, allowing the same
    larger constant C for all bounds. -/
theorem regions {d p L R C nearLoss middleLoss loss : ℝ} {farLoss : ℕ → ℝ}
    (n : ℕ)
    (cover : loss ≤ nearLoss + middleLoss + ∑ j ∈ range n, farLoss j)
    (hnear : nearLoss ≤ C * (R^(2-d) * L^(4-d)))
    (hmiddle : middleLoss ≤ C * R^(6-2*d))
    (hfar : ∀ j ∈ range n, farLoss j ≤ C * (((2:ℝ)^j)^p * ((2:ℝ)^j * R)^(6-2*d))) :
    loss ≤ C * budget d p L R n := by
  unfold budget
  rw [mul_add, mul_add, mul_sum]
  exact cover.trans (add_le_add (add_le_add hnear hmiddle) (sum_le_sum hfar))

end Tail

