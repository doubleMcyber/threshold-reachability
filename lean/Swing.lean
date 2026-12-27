import Variation

/-! Reduction of arbitrary selector variation to the fixed interval in
section 9. A raw support may include zero merged coefficients. -/
namespace BoolLift
open Finset Real
open scoped Classical
noncomputable section

theorem two_scores_window {b z L v w : ℝ} (hv : |v| ≤ L) (hw : |w| ≤ L)
    (h : accept (b+z+v) ≠ accept (b+z+w)) : Window (-b-L) (2*L) z := by
  obtain ⟨v1,v2⟩ := abs_le.mp hv
  obtain ⟨w1,w2⟩ := abs_le.mp hw
  have e : (0 ≤ b+z+v ∧ b+z+w < 0) ∨ (b+z+v < 0 ∧ 0 ≤ b+z+w) := by
    by_cases t : 0 ≤ b+z+v
    · left
      exact ⟨t,lt_of_not_ge fun f => h ((accept_true.mpr t).trans (accept_true.mpr f).symm)⟩
    · right
      exact ⟨lt_of_not_ge t,le_of_not_gt fun f =>
        h ((accept_false.mpr (lt_of_not_ge t)).trans (accept_false.mpr f).symm)⟩
  unfold Window
  rcases e with e|e <;> constructor <;> linarith

namespace Layout
variable {r : ℕ} {T : Type} [Fintype T] (ht : Fintype.card T ≤ 8*r)
    {B : Finset (Pos r)}

def distinctLive (s : Finset (Pos r)) (x : Placed B) : Prop :=
  ∃ p ∈ s, ∃ q ∈ s, rowTag p ≠ rowTag q ∧ (sites ht x).Live p ∧ (sites ht x).Live q

def liveSpan (x : Placed B) (a : Pos r → ℝ) :=
  ∑ p, flag ((sites ht x).Live p) * |a p|

def contribution (x : Placed B) (a : Pos r → ℝ) (u : Bits (Pos r)) :=
  ∑ p, flag ((sites ht x).Live p) * a p * bit (u p)

theorem contribution_bound (x : Placed B) (a : Pos r → ℝ) (u : Bits (Pos r)) :
    |contribution ht x a u| ≤ liveSpan ht x a := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro p _
  rw [abs_mul,abs_mul,abs_of_nonneg (flag_nn _)]
  apply mul_le_of_le_one_right (mul_nonneg (flag_nn _) (abs_nonneg _))
  cases u p <;> simp

theorem width_eq (x : Placed B) (a : Pos r → ℝ) (s : Finset (Pos r)) (hs : nz a ⊆ s)
    (hm : distinctLive ht s x) :
    (∑ p ∈ s, extent ht s a p x) = 2 * liveSpan ht x a := by
  obtain ⟨i,hi,j,hj,he,li,lj⟩ := hm
  unfold liveSpan
  rw [mul_sum,← sum_subset (subset_univ s) (f := fun p => 2 * (flag ((sites ht x).Live p)*|a p|))
    (fun p _ h => by
      have e : a p = 0 := by by_contra ne; exact h (hs (mem_nz.mpr ne))
      simp [e])]
  apply sum_congr rfl
  intro p _
  have ho : other ht s p x ↔ (sites ht x).Live p := by
    refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
    by_cases hpi : rowTag p = rowTag i
    · exact ⟨j,hj,hpi ▸ he,lj⟩
    · exact ⟨i,hi,hpi,li⟩
  rw [extent,ho]; ring

/-- This event dominates variation over any set of chosen options,
including ones chosen using the data and decoys. -/
def variableEvent (s : Finset (Pos r)) (x : Placed B) (a : Pos r → ℝ) (b z : ℝ) : Prop :=
  distinctLive ht s x ∧ ∃ u v : Bits (Pos r),
    accept (b+z+contribution ht x a u) ≠ accept (b+z+contribution ht x a v)

theorem variable_window (s : Finset (Pos r)) (x : Placed B) (a : Pos r → ℝ) (hs : nz a ⊆ s)
    {b z : ℝ} (h : variableEvent ht s x a b z) :
    Window (-b-liveSpan ht x a) (∑ p ∈ s, extent ht s a p x) z := by
  obtain ⟨h,u,v,e⟩ := h
  rw [width_eq ht x a s hs h]
  exact two_scores_window (contribution_bound ht x a u) (contribution_bound ht x a v) e

theorem record_probability [NeZero r] {l : ℕ} (hl : 64 ≤ l) (hr : r = radius l)
    (hb : (B.card : ℝ) ≤ 2*(r:ℝ)^2/25) {G : Type} [Fintype G] [DecidableEq G]
    (a d : G → Pos r → ℝ) (g : G) (s : Finset (Pos r)) (hs : nz (a g) ⊆ s)
    {Ω : Type} (ν : Placed B → Law Ω) (b : Placed B → Ω → ℝ) :
    (layoutLaw B hb).E (fun x => (ν x).E fun z =>
      (decoyLaw a d x).prob (fun y =>
        variableEvent ht s x (a g) (b x z) (linear (decoyCoeff x a g) y))) ≤
      131 * s.card / ((r:ℝ) * √(r:ℝ)) := by
  refine le_trans ?_ (variation_bound ht hl hr hb a d g s ν
    (fun x z => -b x z-liveSpan ht x (a g)))
  exact Law.mono _ fun x => Law.mono _ fun _ =>
    Law.prob_mono _ fun _ h => variable_window ht s x (a g) hs h

end Layout
end
end BoolLift
#print axioms BoolLift.Layout.variable_window
#print axioms BoolLift.Layout.record_probability
