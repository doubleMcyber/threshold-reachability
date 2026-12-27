import Sampling

/-! Selector estimates in the same physical experiment. -/
namespace BoolLift.Net.Design
open Finset Real BoolLift.Tree
open scoped Classical
noncomputable section
variable {n l : ℕ} {E : Frame n l} {C : Circuit (Arc n)} (P : Design E C) (hl : Big l)

theorem variable_local (i : P.Index) (g : Gate C) :
    (P.pre hl i).prob (fun w => possible E C hl (P.initial hl i w).1 (P.initial hl i w).2 g) ≤
      131 * (selSet E C g).card / ((radius l:ℝ) * √(radius l)) := by
  exact Layout.record_probability (test_card hl) hl.large rfl (P.count hl i)
    (sCoeff E C) (P.V i) g (selSet E C g) (selector_subset E C g) (P.extra i)
      (fun x u => baseScore E C hl i (board hl x) u.1 u.2 g false)

theorem variable_gate (g : Gate C) :
    (opening (P.experiment hl)).prob (fun u => possible E C hl u.1 u.2 g) ≤
      (C.rawFan g).card * (6400 / ((radius l:ℝ)*√(radius l))) := by
  rw [Law.prob,P.pre_E]
  apply Law.le
  intro i
  refine (P.variable_local hl i g).trans ?_
  rw [← mul_div_assoc,mul_comm _ (6400:ℝ)]
  have h : ((selSet E C g).card:ℝ) ≤ (C.rawFan g).card := by
    exact_mod_cast taps_card E C Byte.selectorAt g
  exact div_le_div_of_nonneg_right (mul_le_mul (by norm_num) h (by positivity) (by norm_num))
    (by positivity)

def centers (hl : Big l) (i : P.Index) (x : P.Locations i) (u : Extra l) :=
  markBase E C hl i.val (board hl x) u.1 u.2

def marked (hl : Big l) (i : P.Index) (w : P.Sample i) :=
  Layout.markedRows (test_card hl) l (sCoeff E C) (P.readers i) (P.centers hl i) w

theorem fits (i : P.Index) (w : P.Sample i) (hf : Fits l (P.marked hl i w)) :
    shortList E C hl (P.initial hl i w).1 (P.initial hl i w).2 := by
  refine ⟨(P.cap i).trans P.upper,?_⟩
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) hf
  intro g hg
  obtain ⟨h1,h2⟩ := mem_filter.mp hg
  apply mem_filter.mpr
  refine ⟨h1,?_⟩
  unfold needs at h2
  simp only [initial,rowWeights,Board.norm_eq] at h2
  exact h2

theorem large_local (i : P.Index) :
    (P.pre hl i).prob (fun w =>
      ¬shortList E C hl (P.initial hl i w).1 (P.initial hl i w).2) ≤ 1/1024 := by
  refine le_trans ((P.pre hl i).prob_mono (fun w => mt (P.fits hl i w)))
    (Layout.list_failure hl P.pos P.upper (P.pre hl i) (P.marked hl i) ?_)
  have h := Layout.marked_mean (test_card hl) (P.count hl i) (sCoeff E C)
    (P.V i) (P.extra i) hl.large rfl (P.valid i) (P.readers i) P.scale_pos (P.order hl i)
    (P.centers hl i)
  exact h.trans (mul_le_mul_of_nonneg_right (P.cap i) (by unfold nearRate; positivity))

theorem large :
    (opening (P.experiment hl)).prob (fun u => ¬shortList E C hl u.1 u.2) ≤ 1/1024 := by
  rw [Law.prob,P.pre_E]
  exact Law.le _ (P.large_local hl)

theorem stats : Stats E C hl (P.experiment hl) where
  large := P.large hl
  cap := P.expected_cap hl
  variableGate := P.variable_gate hl
  single := P.single hl
  reference := P.reference hl

end
end BoolLift.Net.Design
#print axioms BoolLift.Net.Design.variable_gate
#print axioms BoolLift.Net.Design.large
#print axioms BoolLift.Net.Design.stats
