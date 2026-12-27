import Project
import PivotCap
import Swing

/-! Charge support before coefficient cancellation. One gate index
per actual bottom gate; the counting only sees the original fan. -/
namespace BoolLift.Net
open Finset BoolLift.Tree
open scoped Classical
noncomputable section
variable {n l : ℕ}

abbrev Gate (C : Circuit (Arc n)) := ↥C.bottom

def Frame.kind (E : Frame n l) : Src (Arc n) → Byte l
  | .inl i => E.byte i
  | .inr _ => .blank

variable (E : Frame n l) (C : Circuit (Arc n))

def taps {I : Type} [Fintype I] (u : Byte l → Option I) (g : Gate C) : Finset I :=
  univ.filter (fun i => ∃ s ∈ C.rawFan g, u (E.kind s) = some i)

theorem tap_iff {I : Type} [Fintype I] {u : Byte l → Option I} {g : Gate C} {i : I} :
    i ∈ taps E C u g ↔ ∃ s ∈ C.rawFan g, u (E.kind s) = some i := by simp [taps]

theorem taps_card {I : Type} [Fintype I] (u : Byte l → Option I) (g : Gate C) :
    (taps E C u g).card ≤ (C.rawFan g).card := by
  let B := (C.rawFan g).image (fun s => u (E.kind s))
  have h : (taps E C u g).card ≤ B.card := by
    apply card_le_card_of_injOn some
    · intro i hi
      exact mem_image.mpr ((tap_iff E C).mp hi)
    · exact Option.some_injective _ |>.injOn
  exact h.trans card_image_le

def rawY (g : Gate C) (i : Cell l) := flag (i ∈ taps E C Byte.pivotAt g)
def selSet (g : Gate C) := taps E C Byte.selectorAt g

theorem rawY_nz (g : Gate C) : nz (rawY E C g) = taps E C Byte.pivotAt g := by
  ext i
  rw [mem_nz,rawY]
  by_cases hi : i ∈ taps E C Byte.pivotAt g <;> simp [hi]

theorem total_Y (hp : C.Pruned) : readTotal (rawY E C) ≤ C.B := by
  rw [readTotal,C.B_plain hp,Nat.cast_sum]
  calc
    _ ≤ ∑ g : Gate C, ((C.rawFan g.val).card : ℝ) := by
      apply sum_le_sum
      intro g _
      rw [rawY_nz]
      exact_mod_cast taps_card E C Byte.pivotAt g
    _ = _ := by rw [univ_eq_attach,sum_attach C.bottom (fun g => ((C.rawFan g).card:ℝ))]

variable (hl : Big l) (e : Scene l) (z : Duplex l)

theorem pivot_tap (g : Gate C) (h : (e.grid E hl z).Pivot C g) :
    g ∈ readSet (rawY E C) e.d := by
  obtain ⟨i,hi,b,hb⟩ := h
  have he : e.d ∈ taps E C Byte.pivotAt g := (tap_iff E C).mpr
    ⟨_,C.raw_in.mpr hi,e.atom_pivot z _ _ _ hb⟩
  exact mem_filter.mpr ⟨mem_univ _,by rw [rawY,flag_yes he]; norm_num⟩

theorem pivot_count :
    ((e.grid E hl z).PivotSet C).card ≤ (readSet (rawY E C) e.d).card := by
  rw [Grid.PivotSet]
  have hm : C.bottom.filter ((e.grid E hl z).Pivot C) ⊆
      (readSet (rawY E C) e.d).image Subtype.val := by
    intro j hj
    obtain ⟨hg,hp⟩ := mem_filter.mp hj
    exact mem_image.mpr ⟨⟨j,hg⟩,pivot_tap E C hl e z _ hp,rfl⟩
  exact (card_le_card hm).trans card_image_le

theorem group_tap (g : Gate C) (d : Dim l) (h : (e.grid E hl z).Reads C g d) :
    ∃ v : Slot l, e.L.pos v ∈ selSet E C g ∧ dim v.1 v.2.1 = d := by
  obtain ⟨i,hi,f,hf⟩ := h
  obtain ⟨v,hv,hd⟩ := e.atom_sel z _ (E.byte i) hf
  exact ⟨v,(tap_iff E C).mpr ⟨_,C.raw_in.mpr hi,hv⟩,hd⟩

theorem diff_group (g : Gate C) (h : (e.grid E hl z).Multi C g) :
    ∃ p ∈ selSet E C g, ∃ q ∈ selSet E C g, Layout.rowTag p ≠ Layout.rowTag q ∧
      e.L.S.Live p ∧ e.L.S.Live q := by
  obtain ⟨d,d',hne,h1,h2⟩ := h
  obtain ⟨v,hv,rfl⟩ := group_tap E C hl e z g d h1
  obtain ⟨u,hu,rfl⟩ := group_tap E C hl e z g d' h2
  refine ⟨_,hv,_,hu,fun he => ?_,e.L.live v,e.L.live u⟩
  have hh := e.L.S.row_eq (s := v.1) (t := v.2.1) (b := v.2.2)
    (s' := u.1) (t' := u.2.1) (b' := u.2.2) he
  exact hne (congrArg₂ dim hh.1 hh.2)

end
end BoolLift.Net
#print axioms BoolLift.Net.total_Y
#print axioms BoolLift.Net.pivot_count
#print axioms BoolLift.Net.diff_group
