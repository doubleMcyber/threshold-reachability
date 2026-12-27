import Program

/-! Every forward-closed predicate containing the root also contains
the prescribed leaf. Used with a reachable set on the left and a
backwards reachable set on the right. -/
namespace BoolLift.Tree
open Finset
open scoped Classical
noncomputable section
variable {l : ℕ} {i : Level l}

def Closed (w : Book l) (s : Bool) (F : Dest l → Prop) :=
  ∀ t v, F (.inl t) → step t (read w s t) v → F v

namespace Closed
variable {w : Book l} {s : Bool} {F : Dest l → Prop} (hf : Closed w s F)
include hf

theorem stage (p : Parent i) (j : Fin (width i)) {v : Dest l}
    (hj : F (.inl ⟨i,(p,j),false,phase i (w (s,i)) p j.val⟩))
    (hv : advance i p j (phase i (w (s,i)) p (j.val+1)) v) : F v := by
  rw [phase_step,toggle] at hv
  by_cases he : active i ((w (s,i)).1 p j) = true
  · have h2 : F (.inl ⟨i,(p,j),true,phase i (w (s,i)) p j.val⟩) := by
      apply hf _ _ hj
      simp [step,read,dim,readAt,he]
    apply hf _ _ h2
    simpa [step,read,dim,readAt,he] using hv
  · apply hf _ _ hj
    simpa [step,read,dim,readAt,he,Bool.eq_false_iff.mpr he] using hv

theorem reach_stage (p : Parent i) (hp : F (.inl (entry i p))) (n : ℕ) (hn : n < width i) :
    F (.inl ⟨i,(p,⟨n,hn⟩),false,phase i (w (s,i)) p n⟩) := by
  induction n with
  | zero => rw [phase_zero]; exact hp
  | succ n ih =>
    exact hf.stage p ⟨n,by omega⟩ (ih (by omega)) (.inl ⟨⟨n+1,hn⟩,rfl,rfl⟩)

theorem through (i : Level l) {v : Dest l}
    (hp : F (.inl (entry i (pref (routed w s) i))))
    (hv : (∃ j : Level l, j.val = i.val + 1 ∧ v = .inl (entry j (pref (routed w s) j))) ∨
      i.val + 1 = l ∧ v = .inr (routed w s)) : F v := by
  have hw := width_pos i
  let j : Fin (width i) := ⟨width i - 1,by omega⟩
  have hj : j.val + 1 = width i := Nat.sub_add_cancel hw
  apply hf.stage _ j (hf.reach_stage _ hp j.val j.isLt)
  exact .inr ⟨hj,routed w s,rfl,by rw [hj,phase_end,← follows w s i],hv⟩

theorem arrive (hl : Big l) (h : F (.inl (root hl))) (n : ℕ) (hn : n < l) :
    F (.inl (entry ⟨n,hn⟩ (pref (routed w s) ⟨n,hn⟩))) := by
  induction n with
  | zero =>
    have he : pref (routed w s) (⟨0,hn⟩ : Level l) = (fun _ => false) :=
      funext fun j => Fin.elim0 j
    rw [he]
    exact h
  | succ n ih =>
    exact hf.through ⟨n,by omega⟩ (ih (by omega)) (.inl ⟨⟨n+1,hn⟩,rfl,rfl⟩)

theorem complete (hl : Big l) (h : F (.inl (root hl))) : F (.inr (routed w s)) := by
  have h1 := hl.one
  let i : Level l := ⟨l-1,by omega⟩
  exact hf.through i (hf.arrive hl h i.val i.isLt) (.inr ⟨Nat.sub_add_cancel h1,rfl⟩)

end Closed
end
end BoolLift.Tree
#print axioms BoolLift.Tree.Closed.complete
