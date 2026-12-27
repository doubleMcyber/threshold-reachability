import Decompose

/-! Reductions of the grid events to events of the pre-word draws.
For the swing, only the publicly sampled reference is used. -/
namespace BoolLift.Net
open Finset Real BoolLift.Tree
open scoped Classical
noncomputable section
variable {n l : ℕ} (E : Frame n l) (C : Circuit (Arc n)) (hl : Big l)
    (e : Scene l) (X : Bits (Cell l)) (g : Gate C)

def possible (hl : Big l) (e : Scene l) (X : Bits (Cell l)) (g : Gate C) :=
  (∃ p ∈ selSet E C g, ∃ q ∈ selSet E C g, Layout.rowTag p ≠ Layout.rowTag q ∧
      e.L.S.Live p ∧ e.L.S.Live q) ∧
  ∃ u v : Bits (Matrix l),
    let b := baseScore E C hl e.d e.L e.Y X g false
    let t := linear (e.L.free (sCoeff E C g)) e.Z
    accept (b + t + e.L.liveSum (sCoeff E C g) u) ≠
      accept (b + t + e.L.liveSum (sCoeff E C g) v)

theorem multi_event (z : Duplex l)
    (h : (e.grid E hl z).Multi C g ∧ (e.grid E hl z).Moves C X g) :
    possible E C hl e X g := by
  obtain ⟨hm,p,q,he⟩ := h
  rw [grid_live E C hl e X z g,grid_live E C hl e X z g] at he
  exact ⟨diff_group E C hl e z g hm,e.L.fill e.Z (select z p),e.L.fill e.Z (select z q),he⟩

def swingOffset (hl : Big l) (d : Cell l) (L : Board l) (Z : Bits (Matrix l))
    (X : Bits (Cell l)) (w : Book l) (g : Gate C) :=
  offset E C hl d L.S X g + linear (sCoeff E C g) (L.fill Z w)

def switches (hl : Big l) (e : Scene l) (X : Bits (Cell l)) (w : Book l) (g : Gate C) :=
  flipAt (yCoeff E C) g e.d (swingOffset E C hl e.d e.L e.Z X w g) e.Y

theorem swing_event (z : Duplex l) :
    (e.grid E hl z).swing C X g ↔ switches E C hl e X (start z) g := by
  rw [Grid.swing,Grid.sigB_eq,Grid.sigB_eq,grid_score E C hl e X z g,grid_score E C hl e X z g,
    select_ref,switches,flipAt,swingOffset,baseScore,baseScore,bit_true,bit_false]
  ring_nf

def shortList (hl : Big l) (e : Scene l) (X : Bits (Cell l)) :=
  let U := readSet (rawY E C) e.d
  (U.card:ℝ) ≤ 64 * (radius l:ℝ) * √(radius l) ∧
    Fits l (BoolLift.Tree.list U (rowWeights E C e.L) (central E C hl e X))

theorem choice_exists : ∃ D : Suite l, shortList E C hl e X →
    (joint D).prob (fun z => ¬(e.grid E hl z).Stable C X) ≤ 1/1024 ∧
    (joint D).E loss ≤ (radius l:ℝ)^2 / 1024 := by
  by_cases h : shortList E C hl e X
  · obtain ⟨D,hd⟩ := suite_exists hl (readSet (rawY E C) e.d)
      (rowWeights E C e.L) (central E C hl e X) h.1
    obtain ⟨hs,hq⟩ := hd h.2
    exact ⟨D,fun _ => ⟨((joint D).prob_mono (fun z => mt (grid_stable E C hl e X z))).trans hs,hq⟩⟩
  · exact ⟨fun _ => Coupling.diag _,fun e => (h e).elim⟩

def chooseSuite (hl : Big l) (e : Scene l) (X : Bits (Cell l)) : Suite l :=
  (choice_exists E C hl e X).choose

theorem chosen (h : shortList E C hl e X) :
    (joint (chooseSuite E C hl e X)).prob (fun z => ¬(e.grid E hl z).Stable C X) ≤ 1/1024 ∧
    (joint (chooseSuite E C hl e X)).E loss ≤ (radius l:ℝ)^2 / 1024 :=
  (choice_exists E C hl e X).choose_spec h

end
end BoolLift.Net
#print axioms BoolLift.Net.multi_event
#print axioms BoolLift.Net.swing_event
#print axioms BoolLift.Net.chosen
