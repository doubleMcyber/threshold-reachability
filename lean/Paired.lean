import PairPrice

/-! Matching group words while keeping the first half and the record
of the second half unchanged. -/
namespace BoolLift.Tree
open Finset Real
open scoped Classical
noncomputable section
variable {l : ℕ} {G R : Type} {H : Finset G} {i : Level l}

def decideAt (i : Level l) (u : Half i) (p : Parent i) (v : Chunk i) :=
  if Late i then v (first i) else Dot.child (u p) v

theorem read_decide (w : Word i) (p : Parent i) : decideAt i w.1 p (w.2 p) = child i w p := rfl

abbrev Matching (i : Level l) := Coupling (Law.uniform (Word i)) (Law.uniform (Word i))

def protect (tag : Half i → R) (z : Word i × Word i) : Prop :=
  z.1.1 = z.2.1 ∧ tag z.1.2 = tag z.2.2

def agree (i : Level l) (z : Word i × Word i) : ℝ :=
  ∑ p : Parent i, flag (child i z.1 p = child i z.2 p)

def shared (D : Half i → Chain.Duo (Parent i) (Chunk i)) : Matching i where
  joint := (Law.uniform (Half i)).bind fun u =>
    (D u).joint.map fun z => ((u,z.1),(u,z.2))
  left f := by
    rw [Law.uniform_pair (Half i) (Half i),Law.pair_E]
    exact (Law.uniform (Half i)).congr (fun u => (D u).left (fun v => f (u,v)))
  right f := by
    rw [Law.uniform_pair (Half i) (Half i),Law.pair_E]
    exact (Law.uniform (Half i)).congr (fun u => (D u).right (fun v => f (u,v)))

theorem shared_safe (tag : Half i → R) (D : Half i → Chain.Duo (Parent i) (Chunk i))
    (hd : ∀ u, Chain.Same tag (D u)) :
    ∀ z, 0 < (shared D).joint.mass z → protect tag z := by
  have he : (shared D).joint.prob (fun z => ¬ protect tag z) = 0 := by
    change (Law.uniform (Half i)).E (fun u => (D u).joint.E
      (fun z => flag (¬(u = u ∧ tag z.1 = tag z.2)))) = 0
    rw [← (Law.uniform (Half i)).const 0]
    apply Law.congr
    intro u
    simp only [true_and]
    exact hd u
  intro z hz
  by_contra h
  exact (hz.trans_le ((shared D).joint.mass_le_prob (p := fun w => ¬ protect tag w) h)).ne' he

def quota (i : Level l) : ℝ := 2 * toll l * radius i.val

theorem paired [Fintype R] (hl : Big l) (hf : Fits l H)
    (tag : Half i → R) (hr : log (Fintype.card R) ≤ 12 * (l:ℝ) * H.card) :
    ∃ D : Matching i, (∀ z, 0 < D.joint.mass z → protect tag z) ∧
      D.joint.E (agree i) ≤ quota i := by
  suffices he : ∃ D : Half i → Chain.Duo (Parent i) (Chunk i), (∀ u, Chain.Same tag (D u)) ∧
      (Law.uniform (Half i)).E (fun u =>
        (D u).joint.E (Chain.cost univ (decideAt i u))) ≤ quota i by
    obtain ⟨D,hd,hc⟩ := he
    exact ⟨shared D,shared_safe tag D hd,hc⟩
  have hp := toll_pos hl
  by_cases hi : Late i
  · have hb (p : Parent i) (ν : Law (Chunk i)) :
        (Law.uniform (Half i)).E (fun u => |ν.E (fun v => pm (decideAt i u p v))|) ≤
          4/toll l * ν.deficit + toll l := by
      simp only [decideAt,ite_eq_left hi,Law.const]
      rw [add_comm]
      exact direct_bias hi ν hp
    obtain ⟨D,hD,he⟩ := Chain.bounded tag (Law.uniform (Half i)) (decideAt i) (by positivity) hb
    refine ⟨D,hD,he.trans ?_⟩
    rw [parent_card,quota]
    linarith [fee hl (late_cap hf hi) hr]
  · have hk := width_large hl hi
    have hw : 0 < (width i:ℝ) := by exact_mod_cast width_pos i
    have hb (p : Parent i) (ν : Law (Chunk i)) :
        (Law.uniform (Half i)).E (fun u => |ν.E (fun v => pm (decideAt i u p v))|) ≤
          4/width i * ν.deficit + 1/(radius l:ℝ)^4 := by
      simp only [decideAt,ite_eq_right hi]
      rw [Law.uniform_coord p (fun w => |ν.E (fun v => pm (Dot.child w v))|)]
      have hd := Dot.bias hl.one (I := Fin (width i)) (by simpa) ν
      rw [Fintype.card_fin] at hd
      exact hd
    obtain ⟨D,hD,he⟩ := Chain.bounded tag (Law.uniform (Half i)) (decideAt i) (by positivity) hb
    refine ⟨D,hD,he.trans ?_⟩
    rw [parent_card,quota]
    linarith [early_fee hl hf hi hr,
      mul_le_mul_of_nonneg_right (tiny_fee hl) (Nat.cast_nonneg (α := ℝ) (radius i.val))]

end
end BoolLift.Tree
#print axioms BoolLift.Tree.paired
