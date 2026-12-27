import Slots

/-! Change a grid query one group at a time. The rest of the word
contributes a fixed offset in the resampled group. -/
namespace BoolLift.Tree
open Finset Real
open scoped Classical
noncomputable section
variable {l : ℕ}

def response (a : Slot l → ℝ) (b : ℝ) (q : Bits (Dim l)) (z : Duplex l) :=
  accept (b + shift a (select z q))

def change (a : Slot l → ℝ) (b : ℝ) (p q : Bits (Dim l)) (z : Duplex l) :=
  response a b p z ≠ response a b q z

def base (a : Slot l → ℝ) (b : ℝ) (d : Dim l) (q : Bits (Dim l)) (z : Duplex l) :=
  b + ∑ j ∈ univ.erase d, term a j (select z q j)

theorem isolate (a : Slot l → ℝ) (b : ℝ) (d : Dim l)
    (p q : Bits (Dim l)) (hp : ∀ j, j ≠ d → p j = q j)
    (z : Duplex l) (e : Word d.2 × Word d.2) :
    response a b p (Function.update z d e) =
      accept (base a b d q z + part a d false (pick e (p d)).1 +
        part a d true (pick e (p d)).2) := by
  rw [response,shift_eq,← sum_erase_add _ _ (mem_univ d)]
  have he : ∑ j ∈ univ.erase d, term a j (select (Function.update z d e) p j) =
      ∑ j ∈ univ.erase d, term a j (select z q j) := by
    apply sum_congr rfl
    intro j hj
    have h := (mem_erase.mp hj).1
    simp only [select,Function.update_of_ne h,hp j h]
  rw [he]
  simp only [select,Function.update_self,base,term,add_assoc]

def Robust (D : Suite l) (a : Slot l → ℝ) : Prop :=
  ∀ d : Dim l, ∀ b : Half d.2 → ℝ,
    (D d).joint.prob (fun e => accept (b e.1.1 + part a d true e.1.2) ≠
      accept (b e.2.1 + part a d true e.2.2)) ≤ 2/(radius l:ℝ)^12

theorem single_change {D : Suite l} {a : Slot l → ℝ} (h : Robust D a)
    (b : ℝ) (d : Dim l) (p q : Bits (Dim l)) (hp : ∀ j, j ≠ d → p j = q j) :
    (joint D).prob (change a b p q) ≤ 2/(radius l:ℝ)^12 := by
  rw [Law.prob,joint,Law.resample _ d]
  apply Law.le
  intro z
  let B (u : Half d.2) := base a b d q z + part a d false u
  refine le_trans (b := (D d).joint.prob (fun e =>
      accept (B e.1.1 + part a d true e.1.2) ≠ accept (B e.2.1 + part a d true e.2.2))) ?_ (h d B)
  apply Law.prob_mono
  intro e
  rw [change,isolate a b d p q hp,isolate a b d q q (fun _ _ => rfl)]
  cases p d <;> cases q d <;> simp only [pick_false,pick_true,B]
  · exact fun h => (h rfl).elim
  · exact id
  · exact Ne.symm
  · exact fun h => (h rfl).elim

theorem hybrid {D : Suite l} {a : Slot l → ℝ} (h : Robust D a)
    (b : ℝ) (s : Finset (Dim l)) (p q : Bits (Dim l)) (hp : ∀ j, j ∉ s → p j = q j) :
    (joint D).prob (change a b p q) ≤ s.card * (2/(radius l:ℝ)^12) := by
  induction s using Finset.induction_on generalizing p with
  | empty =>
    have he : p = q := funext fun j => hp j (by simp)
    subst p
    simp [change,Law.prob,Law.const]
  | insert d s hd ih =>
    let t := Function.update p d (q d)
    have ht (j) (hj : j ≠ d) : p j = t j := (Function.update_of_ne hj _ _).symm
    have ht' (j) (hj : j ∉ s) : t j = q j := by
      by_cases he : j = d
      · subst j; exact Function.update_self ..
      · rw [← ht j he]; exact hp j (by simp [he,hj])
    have hu := (joint D).prob_or (change a b p t) (change a b t q)
    refine le_trans ((joint D).prob_mono (q := fun z => change a b p t z ∨ change a b t q z)
      (fun z hz => ?_)) (hu.trans ((add_le_add (single_change h b d p t ht) (ih t ht')).trans ?_))
    · exact or_iff_not_imp_left.mpr fun h₁ h₂ => hz ((not_not.mp h₁).trans h₂)
    · rw [card_insert_of_notMem hd,Nat.cast_add,Nat.cast_one]
      exact le_of_eq (by ring)

theorem marked_change {D : Suite l} {a : Slot l → ℝ} (h : Robust D a)
    (b : ℝ) (p q : Bits (Dim l)) :
    (joint D).prob (change a b p q) ≤ (2*l:ℝ) * (2/(radius l:ℝ)^12) := by
  have he := hybrid h b univ p q (fun j hj => (hj (mem_univ _)).elim)
  rw [card_univ,dim_card,Nat.cast_mul,Nat.cast_ofNat] at he
  exact he

end
end BoolLift.Tree
#print axioms BoolLift.Tree.marked_change
