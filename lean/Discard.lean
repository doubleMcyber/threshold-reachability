import Draws

/-! Delete candidate rows incident to a column collision or to a closed
literal position. Conditioning on at most 8r deletions has cost ≤2. -/
namespace BoolLift.Layout
open Finset Real
open scoped Classical
noncomputable section

variable {r : ℕ}

def collision (x : Sample r) (s : Slot r) :=
  ∃ t ∈ (univ : Finset (Slot r)).erase s, x.2 s = x.2 t

def unusable (B : Finset (Pos r)) (x : Sample r) (i : RowID r) :=
  (∃ b, collision x (i,b)) ∨ (∃ b, atSlot x i b ∈ B)

def discarded (B : Finset (Pos r)) (x : Sample r) := univ.filter (unusable B x)

def retained (B : Finset (Pos r)) (x : Sample r) := (discarded B x).card ≤ 8*r

theorem discard_charge (B : Finset (Pos r)) (x : Sample r) :
    (discarded B x).card ≤ (univ.filter (collision x)).card + (B.filter (candidate x)).card := by
  let a := (univ.filter (collision x)).image Prod.fst
  let b := (B.filter (candidate x)).image rowID
  have hs : discarded B x ⊆ a ∪ b := by
    intro i hi
    rcases (mem_filter.mp hi).2 with ⟨t,ht⟩ | ⟨t,ht⟩
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨(i,t),mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩))
    · have hc : candidate x (atSlot x i t) := ⟨t,rfl⟩
      exact mem_union.mpr (.inr (mem_image.mpr ⟨_,mem_filter.mpr ⟨ht,hc⟩,rfl⟩))
  exact (card_le_card hs).trans ((card_union_le a b).trans
    (Nat.add_le_add card_image_le card_image_le))

variable [NeZero r]

theorem collision_prob (s : Slot r) :
    (random r).prob (fun x => collision x s) ≤
      (64 * (r:ℝ)) * (Fintype.card (Column r) : ℝ)⁻¹ := by
  let t := (univ : Finset (Slot r)).erase s
  have h (j : Slot r) (hj : j ∈ t) :
      (random r).prob (fun x => x.2 s = x.2 j) = (Fintype.card (Column r) : ℝ)⁻¹ :=
    (Law.pair_second (marks (Key r)) (draws (Slot r) (Column r))
      (fun f => f s = f j)).trans (draw_collision (Ne.symm (mem_erase.mp hj).1))
  have hb : (t.card : ℝ) ≤ 64 * r := by
    have hw := (card_le_univ t).trans_eq (num_slots r)
    exact_mod_cast hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by positivity))
  exact Law.prob_exists_le (random r) t (fun j x => x.2 s = x.2 j)
    (fun _ hx => hx) (fun j hj => (h j hj).le)

theorem discard_mean (B : Finset (Pos r)) (hb : (B.card : ℝ) ≤ 2*(r:ℝ)^2/25) :
    (random r).E (fun x => ((discarded B x).card : ℝ)) ≤ 3 * r := by
  let μ := random r
  let N : ℝ := Fintype.card (Column r)
  have hr : 0 < (r : ℝ) := by exact_mod_cast NeZero.pos r
  have hn : N = 2048 * r := by simp [N,Column]
  have h1 : μ.E (fun x => ((univ.filter (collision x)).card : ℝ)) ≤ 2 * r := by
    rw [μ.card_filter (univ : Finset (Slot r)) (fun s x => collision x s)]
    calc
      _ ≤ ∑ _s : Slot r, (64 * (r:ℝ)) * N⁻¹ := sum_le_sum fun s _ => collision_prob s
      _ = _ := by
        rw [sum_const,card_univ,num_slots,nsmul_eq_mul,hn]
        push_cast; field_simp; ring
  have h2 : μ.E (fun x => ((B.filter (candidate x)).card : ℝ)) ≤ (r:ℝ) := by
    rw [μ.card_filter B (fun p x => candidate x p)]
    calc
      _ ≤ ∑ _p ∈ B, 2 * N⁻¹ := sum_le_sum fun p _ => candidate_bound p
      _ ≤ 2*(r:ℝ)^2/25 * (2 * N⁻¹) := by
        rw [sum_const,nsmul_eq_mul,hn]
        exact mul_le_mul_of_nonneg_right hb (by positivity)
      _ ≤ _ := by rw [hn]; field_simp; linarith
  refine le_trans (μ.mono (g := fun x =>
    ((univ.filter (collision x)).card : ℝ) + (B.filter (candidate x)).card)
    (fun x => by exact_mod_cast discard_charge B x)) ?_
  rw [μ.add]; linarith

theorem retained_half (B : Finset (Pos r)) (hb : (B.card : ℝ) ≤ 2*(r:ℝ)^2/25) :
    1/2 ≤ (random r).prob (retained B) := by
  have h := (random r).markov (p := fun x => ¬retained B x)
    (f := fun x => ((discarded B x).card : ℝ)) (fun _ => Nat.cast_nonneg _)
    (c := 8 * (r : ℝ)) (fun x hx => by
      exact_mod_cast (lt_of_not_ge (show ¬(discarded B x).card ≤ 8*r from hx)).le)
  rw [Law.prob_not] at h
  have hr : 0 < (r:ℝ) := by exact_mod_cast NeZero.pos r
  apply le_of_mul_le_mul_left _ hr
  linarith [discard_mean B hb]

abbrev Placed (B : Finset (Pos r)) := {x // retained B x}

def layoutLaw (B : Finset (Pos r)) (hb : (B.card : ℝ) ≤ 2*(r:ℝ)^2/25) : Law (Placed B) :=
  (random r).given (retained B) ((by norm_num : (0:ℝ) < 1/2).trans_le (retained_half B hb))

theorem layout_dom (B : Finset (Pos r)) (hb : (B.card : ℝ) ≤ 2*(r:ℝ)^2/25)
    (p : Sample r → Prop) :
    (layoutLaw B hb).prob (fun x => p x.val) ≤ 2 * (random r).prob p :=
  Law.given_le _ _ (retained_half B hb) _

end
end BoolLift.Layout
#print axioms BoolLift.Layout.discard_mean
#print axioms BoolLift.Layout.retained_half
#print axioms BoolLift.Layout.layout_dom
