import Realize

/-! Complementary literal slots inside the rectangle. The inverse of
the slot map is used for the actual syntactic substitution. -/
namespace BoolLift.Net
open Finset BoolLift.Tree
open scoped Classical
noncomputable section
variable {l : ℕ}

structure Board (l : ℕ) where
  S : Places l
  region : Matrix l → Prop
  cover : ∀ s t t' b, region (s,S.row s t,S.col s t' b)

namespace Board
variable (L : Board l)

def pos (v : Slot l) := L.S.position v.1 v.2.1 v.2.2

theorem inj : Function.Injective L.pos := by
  rintro ⟨s,t,b⟩ ⟨s',t',b'⟩ he
  obtain ⟨rfl,rfl,rfl⟩ := L.S.position_inj s s' t t' b b' he
  rfl

theorem live (v : Slot l) : L.S.Live (L.pos v) := ⟨v.2.1,v.2.2,rfl⟩

theorem pos_region (v : Slot l) : L.region (L.pos v) := L.cover _ _ _ _

theorem range (p : Matrix l) : L.S.Live p ↔ ∃ v, L.pos v = p := by
  constructor
  · rintro ⟨t,b,h⟩; exact ⟨(p.1,t,b),h⟩
  · rintro ⟨v,rfl⟩; exact L.live v

def slot (p : Matrix l) : Option (Slot l) :=
  if h : ∃ v, L.pos v = p then some h.choose else none

theorem slot_at (v : Slot l) : L.slot (L.pos v) = some v := by
  have h : ∃ u, L.pos u = L.pos v := ⟨v,rfl⟩
  rw [slot,dite_eq_left h,L.inj h.choose_spec]

theorem pos_of_slot {p : Matrix l} {v : Slot l} (h : L.slot p = some v) : L.pos v = p := by
  unfold slot at h
  split at h
  · rename_i he
    rw [← Option.some.inj h]
    exact he.choose_spec
  · contradiction

theorem dead {p : Matrix l} (h : L.slot p = none) : ¬ L.S.Live p := by
  rw [L.range]
  rintro ⟨v,rfl⟩
  rw [L.slot_at] at h
  contradiction

def off (z : Bits (Matrix l)) (p : Matrix l) : Bool := if L.region p then false else z p

def fill (z : Bits (Matrix l)) (w : Book l) (p : Matrix l) : Bool :=
  match L.slot p with
  | none => L.off z p
  | some v => lit w v

theorem fill_pos (z : Bits (Matrix l)) (w : Book l) (v : Slot l) :
    L.fill z w (L.pos v) = lit w v := by rw [fill,L.slot_at]

theorem wired (z : Bits (Matrix l)) (w : Book l) : Wired L.S w (L.fill z w) := by
  intro s t t' b
  by_cases e : t = t'
  · subst t'
    change L.fill z w (L.pos (s,t,b)) = true ↔ _
    rw [fill_pos,lit,decide_eq_true_eq]
    simp
  have he : L.slot (s,L.S.row s t,L.S.col s t' b) = none := by
    by_contra h
    cases hs : L.slot (s,L.S.row s t,L.S.col s t' b) with
    | none => exact h hs
    | some v =>
      obtain ⟨u,t₁,c⟩ := v
      have hv := L.pos_of_slot hs
      have hu : u = s := congrArg Prod.fst hv
      subst u
      have ht : t₁ = t := L.S.rows s (congrArg (fun p : Matrix l => p.2.1) hv)
      have ht' : (t₁,c) = (t',b) := L.S.cols s (congrArg (fun p : Matrix l => p.2.2) hv)
      exact e (ht.symm.trans (congrArg Prod.fst ht'))
  simp [fill,he,off,L.cover,e]

theorem sum_live (f : Matrix l → ℝ) :
    ∑ p, flag (L.S.Live p) * f p = ∑ v, f (L.pos v) := by
  have he : univ.filter L.S.Live = univ.image L.pos := by
    ext p; simp [L.range]
  calc
    _ = ∑ p ∈ univ.filter L.S.Live, f p := by
      rw [sum_filter]
      refine sum_congr rfl fun p _ => ?_
      by_cases h : L.S.Live p <;> simp [h]
    _ = _ := by rw [he,sum_image L.inj.injOn]

end Board

def board (hl : Big l) {B : Finset (Matrix l)} (x : Layout.Placed B) : Board l where
  S := Layout.sites (test_card hl) x
  region := Layout.region x.val
  cover s t t' b := by
    have h1 := Layout.live_region (test_card hl) x (p :=
      (Layout.sites (test_card hl) x).position s t b) ⟨t,b,rfl⟩
    have h2 := Layout.live_region (test_card hl) x (p :=
      (Layout.sites (test_card hl) x).position s t' b) ⟨t',b,rfl⟩
    exact ⟨h1.1,h2.2⟩

end
end BoolLift.Net
#print axioms BoolLift.Net.Board.wired
#print axioms BoolLift.Net.Board.sum_live
