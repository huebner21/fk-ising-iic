import Visit
import Mathlib.Data.ZMod.Basic

/-! Common-edge switching for a fixed labelled total, and the geometric
    reduction to a common path up to (but excluding) the last edge.
    The second colour may use every copy. The first is zero on forbidden copies.
    Source subtraction and addition agree over ZMod 2. -/
namespace Common
open Finset
noncomputable section
abbrev Bit := ZMod 2
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

def basis {X : Type*} [DecidableEq X] (x : X) : X → Bit := Pi.single x 1

structure Network (V E : Type*) [DecidableEq V] [DecidableEq E] where
  edge : E → V → V → Prop
  good : E → Prop
  boundary : (E → Bit) →+ (V → Bit)
  column : ∀ {i a b}, edge i a b → boundary (basis i) = basis a - basis b

namespace Network
variable (D : Network V E)
def All (a b : V) := ∃ i, D.edge i a b
def Shared (a b : V) := ∃ i, D.edge i a b ∧ D.good i
def Allowed (f : E → Bit) := ∀ i, ¬ D.good i → f i = 0

/-- On the fixed total, follow a path to the first vertex in the trail.
    Every edge strictly before the entering edge is common. -/
theorem first_contact (T : V → Prop)
    (unexamined : ∀ i a b, D.edge i a b → ¬T a → ¬T b → D.good i)
    {u z : V} (p : Relation.ReflTransGen D.All u z) (hu : ¬T u) (hz : T z) :
    ∃ x y, Relation.ReflTransGen D.Shared u x ∧ D.All x y ∧ T y ∧ ¬T x := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact (hu hz).elim
  | @head a b step _ ih =>
    by_cases h : T b
    · exact ⟨a,b,.refl,step,h,hu⟩
    · obtain ⟨x,y,path,edge,ty,tx⟩ := ih h
      obtain ⟨i,hi⟩ := step
      exact ⟨x,y,.head ⟨i,hi,unexamined i a b hi hu h⟩ path,edge,ty,tx⟩

theorem path_mask {u x : V} (p : Relation.ReflTransGen D.Shared u x) :
    ∃ g, D.Allowed g ∧ D.boundary g = basis u - basis x := by
  induction p with
  | refl => exact ⟨0,fun _ _ => rfl, by simp⟩
  | @tail b c _ h ih =>
    obtain ⟨g,good,bound⟩ := ih
    obtain ⟨i,hi,hg⟩ := h
    refine ⟨g + basis i, ?_, ?_⟩
    · intro j hj
      have ne : j ≠ i := fun e => hj (e.symm ▸ hg)
      simp [basis,good j hj,Pi.single_eq_of_ne ne]
    · rw [map_add, bound, D.column hi, sub_add_sub_cancel]

variable [Fintype V] [Fintype E]
open scoped Classical in
def colours (a b : V → Bit) : Finset (E → Bit) :=
  univ.filter fun f => D.Allowed f ∧ D.boundary f = a ∧ D.boundary (1-f) = b

theorem mem_colours {a b : V → Bit} {f : E → Bit} :
    f ∈ D.colours a b ↔ D.Allowed f ∧ D.boundary f = a ∧ D.boundary (1-f) = b := by
  classical
  simp [colours]

/-- At fixed labelled total every permitted colouring has equal weight. -/
theorem switch_count {u x : V} (p : Relation.ReflTransGen D.Shared u x)
    (a b : V → Bit) :
    (D.colours a b).card ≤
      (D.colours (a + (basis u - basis x)) (b - (basis u - basis x))).card := by
  obtain ⟨g,hg,bg⟩ := D.path_mask p
  refine card_le_card_of_injOn (fun f => f + g) ?_ (fun _ _ _ _ e => add_right_cancel e)
  intro f hf
  obtain ⟨h,ha,hb⟩ := D.mem_colours.mp hf
  apply D.mem_colours.mpr
  refine ⟨fun i hi => by simp [h i hi, hg i hi], ?_, ?_⟩
  · rw [map_add, ha, bg]
  · rw [← sub_sub, map_sub, hb, bg]

open scoped Classical in
theorem vacuum_bound (u x : V) :
    (if Relation.ReflTransGen D.Shared u x then (D.colours 0 0).card else 0)
     ≤ (D.colours (basis u - basis x) (-(basis u - basis x))).card := by
  split
  · rename_i h
    simpa using D.switch_count h 0 0
  · exact Nat.zero_le _

end Network
end
end Common

namespace Common
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

/- Sum over totals with varying numbers of copies, allowing arbitrary
    nonnegative weight per colouring at fixed total. -/
open scoped Classical in
theorem totals {T : Type*} (s : Finset T) (k : T → ℕ)
    (D : ∀ i, Network V (Fin (k i))) (w : T → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (u x : V) :
    (∑ i ∈ s, w i * ((if Relation.ReflTransGen (D i).Shared u x then
      ((D i).colours 0 0).card else 0 : ℕ) : ℝ)) ≤
    ∑ i ∈ s, w i * (((D i).colours (basis u - basis x) (-(basis u - basis x))).card : ℝ) := by
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
  exact Nat.cast_le.mpr ((D i).vacuum_bound u x)

/-- A finite mixture of trails. p is the weight of the trail, q its conditional
    miss probability. B includes the neighbour sum on the full graph. -/
theorem mixture {T Y : Type*} (s : Finset T) (ys : Finset Y)
    (p q : T → ℝ) (J : T → Y → ℝ) (B : Y → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (h : ∀ i ∈ s, q i ≤ ∑ y ∈ ys, J i y * B y) :
    ∑ i ∈ s, p i * q i ≤ ∑ y ∈ ys, (∑ i ∈ s, p i * J i y) * B y := by
  calc
    _ ≤ ∑ i ∈ s, p i * ∑ y ∈ ys, J i y * B y :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hp i hi)
    _ = _ := by simp only [mul_sum, sum_mul, mul_assoc]; rw [sum_comm]

/-- Aggregate a disintegration at two successive first arrivals.
    r and t are the two prefix weights. l bounds each final continuation. -/
theorem prefixes {T S : Type*} (s : Finset T) (b : T → Finset S)
    (r : T → ℝ) (t a : T → S → ℝ) {g k l : ℝ}
    (hr : ∀ i ∈ s, 0 ≤ r i) (ht : ∀ i ∈ s, ∀ j ∈ b i, 0 ≤ t i j)
    (hk : 0 ≤ k) (hl : 0 ≤ l) (h1 : ∑ i ∈ s, r i ≤ g)
    (h2 : ∀ i ∈ s, ∑ j ∈ b i, t i j ≤ k)
    (h3 : ∀ i ∈ s, ∀ j ∈ b i, a i j ≤ l) :
    (∑ i ∈ s, r i * ∑ j ∈ b i, t i j * a i j) ≤ g*k*l := by
  calc
    _ ≤ ∑ i ∈ s, r i * (k*l) := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hr i hi)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (h2 i hi) hl)
      rw [sum_mul]
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h3 i hi j hj) (ht i hi j hj)
    _ ≤ _ := by
      rw [← sum_mul, mul_assoc g]
      exact mul_le_mul_of_nonneg_right h1 (mul_nonneg hk hl)
end
end Common
