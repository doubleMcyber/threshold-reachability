import Orientation

/-! A layout with extra candidate rows. Each block contributes one
marked label. Each candidate row makes two independent column draws.
Rows with collisions or closed literal positions will be discarded. -/
namespace BoolLift
open Finset Real
open scoped Classical
noncomputable section

section Uniform
variable {K V : Type} [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]

def draws (K V : Type) [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] :=
  Law.pi (fun _ : K => Law.uniform V)

theorem draw_one (i : K) (v : V) :
    (draws K V).prob (fun x => x i = v) = (Fintype.card V : ℝ)⁻¹ :=
  (Law.pi_coord (fun _ : K => Law.uniform V) i (fun y => flag (y = v))).trans
    (Law.uniform_mass _)

theorem draw_two {i j : K} (h : i ≠ j) (v w : V) :
    (draws K V).prob (fun x => x i = v ∧ x j = w) =
      (Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ)⁻¹ := by
  simp only [Law.prob,flag_and]
  exact (Law.pi_cross (fun _ : K => Law.uniform V) h (fun a => flag (a = v))
    (fun b => flag (b = w))).trans (congrArg₂ (· * ·) (Law.uniform_mass v) (Law.uniform_mass w))

theorem draw_collision {i j : K} (h : i ≠ j) :
    (draws K V).prob (fun x => x i = x j) = (Fintype.card V : ℝ)⁻¹ := by
  rw [Law.prob,draws,Law.resample _ i]
  simp only [Function.update_self,Function.update_of_ne (Ne.symm h)]
  trans (draws K V).E (fun _ => (Fintype.card V : ℝ)⁻¹)
  · exact Law.congr _ (fun x => Law.uniform_mass (x j))
  · exact Law.const _ _

end Uniform

namespace Layout
abbrev Row (r : ℕ) := Fin (16*r)
abbrev Column (r : ℕ) := Fin (2048*r)
abbrev RowID (r : ℕ) := Bool × Row r
abbrev Slot (r : ℕ) := RowID r × Bool
abbrev Key (r : ℕ) := RowID r ⊕ (Bool × Column r)
abbrev RLabel (r : ℕ) := Row r × Color
abbrev CLabel (r : ℕ) := Column r × Color
abbrev Pos (r : ℕ) := Bool × RLabel r × CLabel r
abbrev Sample (r : ℕ) := (Key r → Color) × (Slot r → Column r)

variable {r : ℕ}

theorem num_slots (r : ℕ) : Fintype.card (Slot r) = 64*r := by
  simp only [Slot,RowID,Row,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]; ring

theorem num_pos (r : ℕ) : Fintype.card (Pos r) = 2^26*r^2 := by
  simp only [Pos,RLabel,CLabel,Row,Column,Color,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin]; ring

def rowID (p : Pos r) : RowID r := (p.1,p.2.1.1)
def rowTag (p : Pos r) : Key r × Color := (.inl (rowID p),p.2.1.2)
def colTag (p : Pos r) : Key r × Color := (.inr (p.1,p.2.2.1),p.2.2.2)

def region (x : Sample r) (p : Pos r) :=
  marked x.1 (rowTag p) ∧ marked x.1 (colTag p)

def drawRow (x : Sample r) (i : RowID r) : RLabel r := (i.2,x.1 (.inl i))

def drawCol (x : Sample r) (i : RowID r) (b : Bool) : CLabel r :=
  (x.2 (i,b),x.1 (.inr (i.1,x.2 (i,b))))

def atSlot (x : Sample r) (i : RowID r) (b : Bool) : Pos r :=
  (i.1, drawRow x i, drawCol x i b)

def candidate (x : Sample r) (p : Pos r) := ∃ b, atSlot x (rowID p) b = p

theorem candidate_region {x : Sample r} {p : Pos r} (h : candidate x p) :
    region x p := by
  obtain ⟨b,hb⟩ := h
  rw [← hb]
  exact ⟨rfl,rfl⟩

theorem same_row {x : Sample r} {p q : Pos r} (hp : candidate x p) (hq : candidate x q)
    (h : rowID p = rowID q) : rowTag p = rowTag q := by
  obtain ⟨b,hb⟩ := hp
  obtain ⟨c,hc⟩ := hq
  rw [← hb,← hc,h]
  rfl

theorem tags_distinct (p q : Pos r) : rowTag p ≠ colTag q := by simp [rowTag,colTag]

theorem tags_injective (p q : Pos r) (hr : rowTag p = rowTag q)
    (hc : colTag p = colTag q) : p = q := by
  rcases p with ⟨u,⟨a,b⟩,c,d⟩
  rcases q with ⟨v,⟨e,f⟩,g,h⟩
  simp [rowTag,colTag,rowID] at hr hc
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hr
  simp_all

variable [NeZero r]

def random (r : ℕ) [NeZero r] : Law (Sample r) :=
  (marks (Key r)).pair (draws (Slot r) (Column r))

theorem loss_tail (s : Finset (Pos r)) (hs : s.Nonempty) :
    (random r).prob (fun x => (s.card : ℝ)/2 ≤ ((s.filter (region x)).card : ℝ)) ≤
      exp (-(√(s.card : ℝ)/4)) := by
  let ev (u : Key r → Color) := (s.card : ℝ) / 2 ≤
    ((s.filter fun i => marked u (rowTag i) ∧ marked u (colTag i)).card : ℝ)
  refine le_trans ?_ (rectangle_tail s hs rowTag colTag tags_distinct tags_injective)
  rw [← Law.pair_first (marks (Key r)) (draws (Slot r) (Column r)) ev]
  exact (Law.prob_congr (random r) (fun x => by simp only [ev,region,← sum_flag])).le

theorem candidate_bound (p : Pos r) :
    (random r).prob (fun x => candidate x p) ≤ 2 * (Fintype.card (Column r) : ℝ)⁻¹ := by
  have h (b : Bool) : (random r).prob (fun x => x.2 (rowID p,b) = p.2.2.1) =
      (Fintype.card (Column r) : ℝ)⁻¹ :=
    (Law.pair_second (marks (Key r)) (draws (Slot r) (Column r))
      (fun f => f (rowID p,b) = p.2.2.1)).trans (draw_one (rowID p,b) p.2.2.1)
  have aux (x : Sample r) (hx : candidate x p) :
      ∃ b ∈ (univ : Finset Bool), x.2 (rowID p,b) = p.2.2.1 := by
    obtain ⟨b,e⟩ := hx
    exact ⟨b,mem_univ _,congrArg (fun t : Pos r => t.2.2.1) e⟩
  have hh := Law.prob_exists_le (random r) (univ : Finset Bool) (p := fun x => candidate x p)
    (fun b x => x.2 (rowID p,b) = p.2.2.1) (c := (Fintype.card (Column r) : ℝ)⁻¹) aux
    (fun b _ => (h b).le)
  simpa only [card_univ,Fintype.card_bool,Nat.cast_ofNat] using hh

theorem candidates_joint (p q : Pos r) (h : rowTag p ≠ rowTag q) :
    (random r).prob (fun x => candidate x p ∧ candidate x q) ≤
      4 * ((Fintype.card (Column r) : ℝ)⁻¹ * (Fintype.card (Column r) : ℝ)⁻¹) := by
  by_cases e : rowID p = rowID q
  · apply Law.le
    intro x
    rw [flag_no (fun hp => h (same_row hp.1 hp.2 e))]
    positivity
  have hw (b : Bool × Bool) : (rowID p,b.1) ≠ (rowID q,b.2) :=
    fun t => e (congrArg Prod.fst t)
  let ev (b : Bool × Bool) (x : Sample r) :=
    x.2 (rowID p,b.1) = p.2.2.1 ∧ x.2 (rowID q,b.2) = q.2.2.1
  rw [← show ((univ : Finset (Bool × Bool)).card : ℝ) = 4 by simp]
  refine Law.prob_exists_le _ univ ev ?_ ?_
  · rintro x ⟨⟨b,hb⟩,c,hc⟩
    exact ⟨(b,c),mem_univ _,congrArg (fun t : Pos r => t.2.2.1) hb,
      congrArg (fun t : Pos r => t.2.2.1) hc⟩
  · intro b _
    exact (Law.pair_second (marks (Key r)) (draws (Slot r) (Column r)) (fun f =>
      f (rowID p,b.1) = p.2.2.1 ∧ f (rowID q,b.2) = q.2.2.1)).trans_le
      (draw_two (hw b) p.2.2.1 q.2.2.1).le

end Layout
end
end BoolLift
#print axioms BoolLift.Layout.loss_tail
#print axioms BoolLift.Layout.candidate_bound
#print axioms BoolLift.Layout.candidates_joint
