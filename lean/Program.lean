import Parity

/-! Logical transitions. A witness leaf at the end of a parent
specifies its extended prefix. All such witnesses give the same next
parent or the same final leaf. -/
namespace BoolLift.Tree
open Finset
open scoped Classical
noncomputable section

variable {l : ℕ} {i : Level l}
abbrev Dest (l : ℕ) := Test l ⊕ Leaf l

def entry (i : Level l) (p : Parent i) : Test l := ⟨i,(p,first i),false,false⟩
def root (hl : Big l) : Test l := entry ⟨0,hl.one⟩ (fun _ => false)

def advance (i : Level l) (p : Parent i) (j : Fin (width i)) (c : Bool)
    (v : Dest l) : Prop :=
  (∃ k : Fin (width i), k.val = j.val + 1 ∧ v = .inl ⟨i,(p,k),false,c⟩) ∨
  (j.val + 1 = width i ∧ ∃ x : Leaf l, pref x i = p ∧ x i = c ∧
    ((∃ k : Level l, k.val = i.val + 1 ∧ v = .inl (entry k (pref x k))) ∨
      i.val + 1 = l ∧ v = .inr x))

def step (t : Test l) (b : Bool) (v : Dest l) : Prop :=
  let i := t.1
  let p := t.2.1.1
  let j := t.2.1.2
  let c := t.2.2.1
  let a := t.2.2.2
  if c = false ∧ active i b = true then v = .inl ⟨i,(p,j),true,a⟩
  else advance i p j (a ^^ (c && b)) v

def used (w : Book l) (s : Bool) (t : Test l) : Prop :=
  let i := t.1
  let p := t.2.1.1
  let j := t.2.1.2
  p = pref (routed w s) i ∧ t.2.2.2 = phase i (w (s,i)) p j.val ∧
    (t.2.2.1 = true → active i ((w (s,i)).1 p j) = true)

def onPath (w : Book l) (s : Bool) : Dest l → Prop
  | .inl t => used w s t
  | .inr x => x = routed w s

theorem used_entry (w : Book l) (s : Bool) (i : Level l) :
    used w s (entry i (pref (routed w s) i)) :=
  ⟨rfl,(phase_zero ..).symm,by simp [entry]⟩

theorem used_root (hl : Big l) (w : Book l) (s : Bool) : used w s (root hl) := by
  let i : Level l := ⟨0,hl.one⟩
  have h : (fun _ => false : Parent i) = pref (routed w s) i := by
    ext j; exact Fin.elim0 j
  unfold root
  rw [h]
  exact used_entry .. 

theorem prefix_more {x y : Leaf l} (hx : pref x i = pref y i) (he : x i = y i)
    (j : Level l) (hj : j.val < i.val+1) : x j = y j := by
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with h|h
  · rw [Fin.ext h,he]
  · exact pref_eq hx _ h

theorem used_advance (w : Book l) (s : Bool) (j : Fin (width i)) {v : Dest l}
    (h : advance i (pref (routed w s) i) j
      (phase i (w (s,i)) (pref (routed w s) i) (j.val+1)) v) :
    onPath w s v := by
  rcases h with ⟨k,hk,rfl⟩|⟨he,x,hx,hi,hv⟩
  · exact ⟨rfl,congrArg (phase i (w (s,i)) (pref (routed w s) i)) hk.symm,
      by simp⟩
  · rw [he,phase_end,← hx] at hi
    have hxi : x i = routed w s i := by rw [hi,hx,← follows w s i]
    rcases hv with ⟨k,hk,rfl⟩|⟨hk,rfl⟩
    · have hp : pref x k = pref (routed w s) k := pref_ext (fun j hj =>
        prefix_more hx hxi j (hk ▸ hj))
      rw [hp]
      exact used_entry .. 
    · exact funext fun j => prefix_more hx hxi j (by rw [hk]; exact j.isLt)

theorem used_step (w : Book l) (s : Bool) (t : Test l) (ht : used w s t)
    {v : Dest l} (h : step t (read w s t) v) : onPath w s v := by
  rcases t with ⟨i,⟨p,j⟩,c,a⟩
  simp only [used] at ht
  obtain ⟨rfl,rfl,hc⟩ := ht
  simp only [step,read,readAt,dim] at h
  cases c
  · simp only [pick_false,true_and,Bool.false_and,Bool.xor_false] at h
    split at h
    · rename_i he
      rw [h]
      exact ⟨rfl,rfl,fun _ => he⟩
    · rename_i he
      apply used_advance w s j
      rw [phase_step,toggle,Bool.eq_false_iff.mpr he,Bool.false_and,Bool.xor_false]
      exact h
  · simp only [pick_true,Bool.true_eq_false,false_and,↓reduceIte,Bool.true_and] at h
    apply used_advance w s j
    rw [phase_step,toggle,hc rfl,Bool.true_and]
    exact h

end
end BoolLift.Tree
#print axioms BoolLift.Tree.used_step
