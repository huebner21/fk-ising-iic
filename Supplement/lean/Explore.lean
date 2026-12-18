import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Ordered exploration in finite sample spaces. The probabilistic inputs
(cluster comparison and resampling) are stated separately from the partition
identities. No independence of hit indicators is required. -/

namespace Explore
open Finset Filter Topology
noncomputable section

variable {V Ω : Type*}

def hit (C : V → V → Prop) (a : V) (targets : List V) : Prop :=
  ∃ z ∈ targets, C a z

open scoped Classical in
def first (C : V → V → Prop) (a : V) : List V → Option V
  | [] => none
  | z :: zs => if C a z then some z else first C a zs

theorem first_iff (C : V → V → Prop) (a : V) (L : List V) :
    (first C a L).isSome = true ↔ hit C a L := by
  classical
  induction L with
  | nil => simp [first, hit]
  | cons z zs ih =>
    rw [first]
    by_cases hz : C a z
    · simp [hz, hit]
    · rw [if_neg hz, ih]
      simp [hit,hz]

def deleted (C : V → V → Prop) (a x : V) : List V → Prop
  | [] => False
  | z :: zs => ¬C a z ∧ (C x z ∨ deleted C a x zs)

theorem deletion_event {C : V → V → Prop}
    (tr : ∀ a x z, C a x → C x z → C a z) {a x : V} (L : List V)
    (bad : deleted C a x L) : hit C x L ∧ ¬ C a x := by
  induction L with
  | nil => simp [deleted] at bad
  | cons z zs ih =>
    rw [deleted] at bad
    rcases bad with ⟨h, hx | hb⟩
    · exact ⟨⟨z,List.mem_cons_self,hx⟩,fun hax => h (tr a x z hax hx)⟩
    · obtain ⟨⟨u,hu,cu⟩,n⟩ := ih hb
      exact ⟨⟨u,List.mem_cons_of_mem _ hu,cu⟩,n⟩

open scoped Classical in
def paid (p : Prop) (x : ℝ) : ℝ := if p then x else 0

@[simp] theorem paid_true {p : Prop} (hp : p) (x : ℝ) : paid p x = x := by simp [paid,hp]
@[simp] theorem paid_false {p : Prop} (hp : ¬p) (x : ℝ) : paid p x = 0 := by simp [paid,hp]

def mass [Fintype Ω] (w : Ω → ℝ) (P : Ω → Prop) : ℝ :=
  ∑ o, paid (P o) (w o)

/-- (8) before conditioning on the successive free complements. -/
theorem partition [Fintype Ω] [Fintype V] (w : Ω → ℝ)
    (C : Ω → V → V → Prop) (a : V) (L : List V) :
    mass w (fun o => hit (C o) a L) =
    ∑ z : V, mass w (fun o => first (C o) a L = some z) := by
  classical
  unfold mass
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  simp only [← first_iff]
  cases first (C o) a L with
  | none => simp [paid]
  | some z =>
    rw [sum_eq_single z]
    · simp [paid]
    · intro u _ hu
      simp [paid, Ne.symm hu]
    · simp

/-- (9), assuming the two different cluster bound for each fixed site.
The size of the list of targets does not multiply the error. -/
theorem survival [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o)
    (C : Ω → V → V → Prop)
    (tr : ∀ o i j k, C o i j → C o j k → C o i k)
    (a : V) (L : List V) (W : Finset V)
    (sep : ∀ x ∈ W, mass w (fun o => hit (C o) a L ∧ hit (C o) x L ∧ ¬ C o a x)
       ≤ mass w (fun o => hit (C o) a L) * mass w (fun o => hit (C o) x L)) :
    mass w (fun o => hit (C o) a L ∧ ∃ x ∈ W, deleted (C o) a x L)
       ≤ mass w (fun o => hit (C o) a L) * ∑ x ∈ W, mass w (fun o => hit (C o) x L) := by
  classical
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum sep)
  unfold mass
  rw [sum_comm]
  refine sum_le_sum fun o _ => ?_
  have hnn : ∀ x ∈ W, (0:ℝ) ≤
      paid (hit (C o) a L ∧ hit (C o) x L ∧ ¬ C o a x) (w o) :=
    fun x _ => by unfold paid; split <;> simp [hw]
  by_cases h : hit (C o) a L ∧ ∃ x ∈ W, deleted (C o) a x L
  ·   rw [paid_true h]
      obtain ⟨ha,x,hx,hd⟩ := h
      have hh := And.intro ha (deletion_event (tr o) L hd)
      simpa only [paid_true hh] using single_le_sum hnn hx
  · rw [paid_false h]
    exact sum_nonneg hnn

/-- The order of limits for conditioning on a wired connection. -/
theorem wire_limit {q r : ℕ → ℝ} {a b : ℝ} {f g : ℕ → ℝ}
    (hb : 0 < b) (hr : Tendsto r atTop (𝓝 b))
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    (localBound : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      f i - (g i - r n) - ε ≤ q n ∧ q n ≤ f i + ε) :
    Tendsto (fun n => q n / r n) atTop (𝓝 (a/b)) := by
  have H : Tendsto q atTop (𝓝 a) := by
    apply tendsto_order.mpr
    constructor
    · intro l hl
      obtain ⟨i,hi,hj⟩ := ((hf.eventually_const_lt (show a - (a-l)/5 < a by linarith)).and
        (hg.eventually_lt_const (show b < b+(a-l)/5 by linarith))).exists
      filter_upwards [localBound i ((a-l)/5) (by linarith),
        hr.eventually_const_lt (show b-(a-l)/5 < b by linarith)] with n hn hm
      linarith [hn.1]
    · intro l hl
      obtain ⟨i,hi⟩ := (hf.eventually_lt_const (show a < a+(l-a)/3 by linarith)).exists
      filter_upwards [localBound i ((l-a)/3) (by linarith)] with n hn
      linarith [hn.2]
  exact H.div hr hb.ne'

end
end Explore
