import Discard
import Mathlib.Data.Fintype.EquivFin

/-! Embed at most 8r binary tests on each side. Literal positions avoid
closed columns. The other entries of the full marked product are zero.
All entries outside it remain available as decoys. -/
namespace BoolLift.Layout
open Finset Real
open scoped Classical
noncomputable section

variable {r : ℕ} {T : Type}

def available (B : Finset (Pos r)) (x : Placed B) (s : Bool) :=
  univ.filter fun u : Row r => (s,u) ∉ discarded B x.val

theorem available_count (B : Finset (Pos r)) (x : Placed B) (s : Bool) :
    8*r ≤ (available B x s).card := by
  let t := univ.filter fun u : Row r => (s,u) ∈ discarded B x.val
  have h : t.card ≤ (discarded B x.val).card := by
    exact card_le_card_of_injOn (fun u => (s,u))
      (fun _ hu => (mem_filter.mp hu).2) (fun _ _ _ _ e => (congrArg Prod.snd e))
  have ha : available B x s = univ \ t := by ext; simp [available,t]
  rw [ha,card_sdiff_of_subset (subset_univ _),card_univ,show Fintype.card (Row r) = 16*r from Fintype.card_fin _]
  have hu : (discarded B x.val).card ≤ 8*r := x.property
  omega

structure Sites (T : Type) (r : ℕ) where
  row : Bool → T → RLabel r
  col : Bool → T → Bool → CLabel r
  rows : ∀ s, Function.Injective (row s)
  cols : ∀ s, Function.Injective (fun p : T × Bool => col s p.1 p.2)

namespace Sites
variable (S : Sites T r)

def position (s : Bool) (t : T) (b : Bool) : Pos r := (s,S.row s t,S.col s t b)
def Live (p : Pos r) := ∃ t b, S.position p.1 t b = p

theorem position_inj (s s' : Bool) (t t' : T) (b b' : Bool)
    (h : S.position s t b = S.position s' t' b') :
    s = s' ∧ t = t' ∧ b = b' := by
  have e : s = s' := congrArg Prod.fst h
  subst s'
  have he := S.cols s (a₁ := (t,b)) (a₂ := (t',b'))
    (congrArg (fun p : Pos r => p.2.2) h)
  exact ⟨rfl,Prod.mk.inj he⟩

theorem row_eq {s s' : Bool} {t t' : T} {b b' : Bool}
    (h : rowTag (S.position s t b) = rowTag (S.position s' t' b')) :
    s = s' ∧ t = t' := by
  have e := Sum.inl.inj (congrArg Prod.fst h)
  have hs : s = s' := congrArg Prod.fst e
  subst s'
  have e₁ := congrArg Prod.snd e
  have e₂ := congrArg Prod.snd h
  exact ⟨rfl,S.rows s (Prod.ext e₁ e₂)⟩

end Sites

section Embed
variable [Fintype T] {B : Finset (Pos r)}
  (ht : Fintype.card T ≤ 8*r) (x : Placed B)

def chosen (s : Bool) : T ↪ available B x s :=
  Classical.choice (Function.Embedding.nonempty_of_card_le
    (show Fintype.card T ≤ Fintype.card (available B x s) by
      rw [Fintype.card_coe]; exact ht.trans (available_count _ _ _)))

def block (s : Bool) (t : T) : RowID r := (s, (chosen ht x s t).val)

theorem clean (s : Bool) (t : T) : ¬unusable B x.val (block ht x s t) := by
  have e := (mem_filter.mp (chosen ht x s t).property).2
  exact fun h => e (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem assigned_inj (s : Bool) : Function.Injective (block ht x s) := by
  intro t t' h
  exact (chosen ht x s).injective (Subtype.ext (congrArg Prod.snd h))

def sites : Sites T r where
  row s t := drawRow x.val (block ht x s t)
  col s t b := drawCol x.val (block ht x s t) b
  rows s := by
    intro t t' e
    apply assigned_inj ht x s
    exact Prod.ext rfl (congrArg Prod.fst e)
  cols s := by
    rintro ⟨t,b⟩ ⟨t',b'⟩ e
    have he : (block ht x s t,b) = (block ht x s t',b') := by
      by_contra h
      exact clean ht x s t (.inl ⟨b,(block ht x s t',b'),
        mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩,congrArg Prod.fst e⟩)
    have e₁ := congrArg Prod.fst he
    have e₂ := congrArg Prod.snd he
    exact Prod.ext (assigned_inj ht x s e₁) e₂

theorem live_open {p : Pos r} (h : (sites ht x).Live p) : p ∉ B := by
  obtain ⟨t,b,e⟩ := h
  intro hp
  exact clean ht x p.1 t (.inr ⟨b,e.symm ▸ hp⟩)

theorem live_candidate {p : Pos r} (h : (sites ht x).Live p) : candidate x.val p := by
  obtain ⟨t,b,e⟩ := h
  rw [← e]
  exact ⟨b,rfl⟩

theorem live_region {p : Pos r} (h : (sites ht x).Live p) : region x.val p :=
  candidate_region (live_candidate _ _ h)

end Embed

section Probability
variable [NeZero r] {B : Finset (Pos r)} (hb : (B.card : ℝ) ≤ 2*(r:ℝ)^2/25)

theorem live_chance [Fintype T] (ht : Fintype.card T ≤ 8*r) (p : Pos r) :
    (layoutLaw B hb).prob (fun x => (sites ht x).Live p) ≤ 1 / (r:ℝ) := by
  refine le_trans (Law.prob_mono (layoutLaw B hb) (p := fun x => (sites ht x).Live p)
    (q := fun x => candidate x.val p) (fun x h => live_candidate ht x h)) ?_
  refine (layout_dom B hb (fun x => candidate x p)).trans ?_
  refine (mul_le_mul_of_nonneg_left (candidate_bound p) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hr : 0 < (r:ℝ) := by exact_mod_cast NeZero.pos r
  rw [show Fintype.card (Column r) = 2048*r from Fintype.card_fin _]
  push_cast; field_simp; norm_num

theorem live_joint [Fintype T] (ht : Fintype.card T ≤ 8*r) (p q : Pos r) (h : rowTag p ≠ rowTag q) :
    (layoutLaw B hb).prob (fun x => (sites ht x).Live p ∧ (sites ht x).Live q) ≤ 1 / (r:ℝ)^2 := by
  refine le_trans (Law.prob_mono (layoutLaw B hb)
    (p := fun x => (sites ht x).Live p ∧ (sites ht x).Live q)
    (q := fun x => candidate x.val p ∧ candidate x.val q)
    (fun x he => ⟨live_candidate ht x he.1,live_candidate ht x he.2⟩)) ?_
  refine (layout_dom B hb (fun x => candidate x p ∧ candidate x q)).trans ?_
  refine (mul_le_mul_of_nonneg_left (candidates_joint p q h) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have hr : 0 < (r:ℝ) := by exact_mod_cast NeZero.pos r
  rw [show Fintype.card (Column r) = 2048*r from Fintype.card_fin _]
  push_cast; field_simp; norm_num

theorem rectangle_chance (s : Finset (Pos r)) (hs : s.Nonempty) :
    (layoutLaw B hb).prob (fun x => (s.card : ℝ)/2 ≤ ((s.filter (region x.val)).card : ℝ)) ≤
      2 * exp (-(√(s.card : ℝ)/4)) :=
  (layout_dom B hb (fun x => (s.card : ℝ)/2 ≤ ((s.filter (region x)).card : ℝ))).trans
    (mul_le_mul_of_nonneg_left (loss_tail s hs) (by norm_num))

end Probability
end
end BoolLift.Layout
#print axioms BoolLift.Layout.available_count
#print axioms BoolLift.Layout.sites
#print axioms BoolLift.Layout.live_open
#print axioms BoolLift.Layout.live_chance
#print axioms BoolLift.Layout.live_joint
#print axioms BoolLift.Layout.rectangle_chance
