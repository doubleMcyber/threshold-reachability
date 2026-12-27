import Integrated

/-! Simultaneous allocation of pivot and selector decoy amplitudes
for the actual bottom gates. -/
namespace BoolLift.Net
open Finset Real BoolLift.Tree
open scoped Classical
noncomputable section
variable {n l : ℕ} (E : Frame n l) (C : Circuit (Arc n))

structure Design where
  Y : PivotSetup (rawY E C) (yCoeff E C) (limit C l)
  V : Y.Index → Gate C → Matrix l → ℝ
  valid : ∀ i, Allocation (V i)
  program : ∀ i, Programmed (sCoeff E C) (V i) (readSet (rawY E C) i)
    l ((radius l:ℝ)^2 / limit C l)
  upper : limit C l ≤ 64 * (radius l:ℝ) * √(radius l)
  pos : 0 < limit C l
  root : (l:ℝ) ≤ √(limit C l)

theorem design_exists (hl : Big l) (hp : C.Pruned) (hs : Small C l (radius l) 1) :
    Nonempty (Design E C) := by
  have hr : (0:ℝ) < radius l := by exact_mod_cast radius_pos l
  have hl' : (0:ℝ) < l := zero_lt_one.trans_le hl.l_one
  have hd : 0 < limit C l := by unfold limit delta; positivity
  have hu : (l:ℝ) ≤ √(limit C l) := by
    apply le_sqrt_of_sq_le
    unfold limit delta
    linarith [sq_nonneg (l:ℝ),show 0 ≤ C.B / (radius l:ℝ)^2 by positivity]
  have hi : 0 < Fintype.card (Cell l) := by
    rw [cell_card,cells]; exact pow_pos (radius_pos _) _
  have he : 10 * readTotal (rawY E C) ≤ (Fintype.card (Cell l):ℝ) * limit C l := by
    rw [cell_card,cells,Nat.cast_pow,limit,delta]
    have hh : (radius l:ℝ)^2 * (C.B / (radius l:ℝ)^2) = C.B := by field_simp
    linarith [total_Y E C hp,Nat.cast_nonneg (α := ℝ) C.B,
      mul_nonneg (sq_nonneg (radius l:ℝ)) (sq_nonneg (l:ℝ))]
  obtain ⟨Y⟩ := setup_exists (contains E C) hi hd he
  choose V hv hv' using fun i : Y.Index => program_exists (sCoeff E C)
    (readSet (rawY E C) i) l ((radius l:ℝ)^2 / limit C l)
  exact ⟨Y,V,hv,hv',hl.delta_bound hs.bottom (by positivity),hd,hu⟩

namespace Design
variable {E C} (P : Design E C)

abbrev Index := P.Y.Index
abbrev readers (i : P.Index) := readSet (rawY E C) i.val
abbrev blocked (i : P.Index) := closedCols (P.V i)
abbrev Locations (i : P.Index) := Layout.Placed (P.blocked i)

theorem cap (i : P.Index) : ((P.readers i).card:ℝ) ≤ limit C l := P.Y.cap i

theorem count (hl : Big l) (i : P.Index) :
    ((P.blocked i).card:ℝ) ≤ 2 * (radius l:ℝ)^2 / 25 := by
  have h1 := hl.large
  have hs : Fintype.card (Matrix l) ≤ 2^(33+2*l) := by
    rw [← card_univ]
    exact Layout.selector_count rfl univ
  have hr : (0:ℝ) < radius l := by exact_mod_cast radius_pos l
  exact program_closed (by omega : 17 ≤ l) (by positivity) P.pos hs (P.cap i) (P.program i)

include P in
theorem scale_pos : 0 < (radius l:ℝ)^2 / limit C l := by
  have hr : (0:ℝ) < radius l := by exact_mod_cast radius_pos l
  exact div_pos (by positivity) P.pos

theorem order (hl : Big l) (i : P.Index) (g : Gate C) (hg : g ∈ P.readers i) :
    ∃ s f, Layout.OrderedRow (P.blocked i) (sCoeff E C g) (P.V i g)
      l ((radius l:ℝ)^2 / limit C l) s f :=
  Layout.ordered_of_program (zero_lt_one.trans_le hl.l_one) P.scale_pos (P.program i) g hg

def pivotLaw (i : P.Index) := yLaw (yCoeff E C) P.Y.amp i.val
def locations (hl : Big l) (i : P.Index) := Layout.layoutLaw (P.blocked i) (P.count hl i)
def selectorLaw (i : P.Index) (x : P.Locations i) := Layout.decoyLaw (sCoeff E C) (P.V i) x

def conditional (hl : Big l) (i : P.Index) : Law (Scene l) :=
  (P.locations hl i).bind fun x => (P.pivotLaw i).bind fun y =>
    (P.selectorLaw i x).map fun z => ⟨i,board hl x,y,z⟩

def experiment (hl : Big l) : Law (Scene l) :=
  (Law.uniform P.Index).bind (P.conditional hl)

end Design
end
end BoolLift.Net
#print axioms BoolLift.Net.design_exists
#print axioms BoolLift.Net.Design.count
#print axioms BoolLift.Net.Design.order
