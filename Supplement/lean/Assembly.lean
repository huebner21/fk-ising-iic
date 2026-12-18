import Visit
import Explore
import Window

noncomputable section
namespace Assembly
open Finset Filter Topology
variable {X : Type*}

/-- X can be the subtype of a sector. P is the array of limiting joint visits.
    The row estimate follows on the lattice from doubling and positive bubble share.
    The last limit is the fixed-translate ratio, used only in the main route. -/
structure Data (X : Type*) where
  S : ℕ → Finset X
  G : X → ℝ
  g : X → X → ℝ
  P : X → X → ℝ
  a : X → ℝ
  C : ℝ
  hG : ∀ u, 0 < G u
  hg : ∀ u v, 0 ≤ g u v
  sym : ∀ u v, g u v = g v u
  joint : ∀ u v, P u v ≤ g u v * (G u * a v + G v * a u + g u v)
  rows : ∀ n, ∀ u ∈ S n, ∑ v ∈ S n, g u v ^ 2 ≤ C * ∑ v ∈ S n, G v ^ 2
  hD : ∀ n, 0 < ∑ v ∈ S n, G v ^ 2
  divg : Tendsto (fun n => ∑ v ∈ S n, G v ^ 2) atTop atTop
  zero : Tendsto G cofinite (𝓝 0)
  ratio : ∀ u, Tendsto (fun v => g u v / G v) cofinite (𝓝 1)

namespace Data
variable (d : Data X)
def vol (n : ℕ) := ∑ u ∈ d.S n, d.G u ^ 2
def row (u : X) (j : ℕ) := (∑ v ∈ d.S j, d.G v / d.a v * d.P u v) / d.vol j
def M (i j : ℕ) := (∑ u ∈ d.S i, d.G u / d.a u * d.row u j) / d.vol i

theorem diag (ha : ∀ u, 1 ≤ d.a u) (i : ℕ) : d.M i i ≤ 1 + 2*d.C := by
  have h := Visit.diagonal (d.S i) d.G d.a d.g d.P (fun u => (d.hG u).le)
    ha d.hg d.sym d.joint (d.rows i) (d.hD i)
  unfold M row vol
  simp only [div_eq_mul_inv, mul_sum, sum_mul] at h ⊢
  convert h using 1
  refine sum_congr rfl fun u _ => ?_
  refine sum_congr rfl fun v _ => ?_
  ring

theorem cross {c : ℝ} (hc : 1 ≤ c) (ha : ∀ u, c ≤ d.a u) :
    ∀ i, ∀ q > 1 / c, ∀ᶠ j in atTop, d.M i j ≤ q := by
  refine Visit.row_upper d.S d.G d.a d.row d.M (lt_of_lt_of_le zero_lt_one hc)
    ha d.hG d.hD (fun _ _ => rfl) (fun u => ?_)
  exact Visit.pointwise d.S d.G (d.g u) d.a (d.P u) (d.G u) (d.a u)
    d.hG (d.hg u) (fun v => hc.trans (ha v))
    (zero_le_one.trans (hc.trans (ha u))) d.zero (d.ratio u) d.divg (d.joint u)

/-- A positive-density sector with uniformly amplified limiting ratios
    would violate the covariance inequality. -/
theorem no_excess {c : ℝ} (hc : 1 ≤ c) (ha : ∀ u, c ≤ d.a u)
    (symm : ∀ i j, d.M i j = d.M j i)
    (cov : Visit.BlockNonneg fun i j => d.M i j - 1) : c = 1 := by
  have h := Visit.directional cov symm (d.diag (fun u => hc.trans (ha u))) (d.cross hc ha)
  have he := (le_div_iff₀ (lt_of_lt_of_le zero_lt_one hc)).mp h
  linarith

theorem remove_bias {f : ℕ → ℝ} {m v : ℝ} (ha : ∀ u, d.a u = 1)
    (symm : ∀ i j, d.M i j = d.M j i) (hf : Tendsto f atTop (𝓝 v))
    (cov : Visit.BlockNonneg fun i j =>
      d.M i j - 1 - (f i - m) * (f j - m)) : v = m := by
  have h : ∀ u, 1 ≤ d.a u := fun u => (ha u).ge
  exact Visit.identify symm (d.diag h) (by simpa using d.cross le_rfl h) hf cov

end Data

/-- p A B denotes a law's probability of zeros on A and ones on B.
    The hypothesis encodes splitting on i, including overlapping A and B. -/
def Splits (p : Finset X → Finset X → ℝ) [DecidableEq X] :=
  ∀ (A B : Finset X) (i : X), i ∉ B →
    p A (insert i B) = p A B - p (insert i A) B

theorem cancel_void [DecidableEq X] (p q : Finset X → Finset X → ℝ)
    (factor : Finset X → ℝ) (positive : ∀ A, 0 < factor A)
    (hp : Splits p) (hq : Splits q)
    (h : ∀ A, p A ∅ * factor A = q A ∅ * factor A) :
    ∀ A B, p A B = q A B := by
  intro A B
  induction B using Finset.induction_on generalizing A with
  | empty => exact mul_right_cancel₀ (positive A).ne' (h A)
  | @insert i B hi ih =>
    rw [hp A B i hi, hq A B i hi, ih, ih]

end Assembly

