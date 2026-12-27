import Groups

/-! Heterogeneous group products and conditioning on an already public
reference. The joint sampling rule can depend on the payload. -/
namespace BoolLift
open Finset
open scoped Classical
noncomputable section

namespace Law
variable {I : Type} [Fintype I] [DecidableEq I]
    {A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

theorem uniform_pi (A : I → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] :
    uniform (∀ i, A i) = pi (fun i => uniform (A i)) := by
  apply ext_mass
  intro x
  simp only [uniform_mass,pi_mass,Fintype.card_pi,Nat.cast_prod,prod_inv_distrib]

theorem pi_map (μ : ∀ i, Law (A i)) (f : ∀ i, A i → B i) :
    (pi μ).map (fun x i => f i (x i)) = pi (fun i => (μ i).map (f i)) := by
  apply ext_mass
  intro y
  rw [pi_mass,map_mass,prob]
  simp only [flag_fun]
  exact pi_prod μ (fun i a => flag (f i a = y i))

end Law

namespace Tree
variable {l : ℕ}

abbrev Duplex (l : ℕ) := (d : Dim l) → Word d.2 × Word d.2
abbrev Suite (l : ℕ) := (d : Dim l) → Matching d.2

def joint (D : Suite l) : Law (Duplex l) := Law.pi fun d => (D d).joint
def pick {X : Type} (z : X × X) (b : Bool) : X := if b then z.2 else z.1
def select (z : Duplex l) (q : Bits (Dim l)) : Book l := fun d => pick (z d) (q d)
def start (z : Duplex l) : Book l := fun d => (z d).1
def finish (z : Duplex l) : Book l := fun d => (z d).2
def zip (x y : Book l) : Duplex l := fun d => (x d, y d)

@[simp] theorem pick_false {X : Type} (z : X × X) : pick z false = z.1 := rfl
@[simp] theorem pick_true {X : Type} (z : X × X) : pick z true = z.2 := rfl
@[simp] theorem select_ref (z : Duplex l) : select z (Grid.ref _) = start z := rfl
@[simp] theorem zip_start (x y : Book l) : start (zip x y) = x := rfl
@[simp] theorem zip_finish (x y : Book l) : finish (zip x y) = y := rfl
@[simp] theorem zip_both (z : Duplex l) : zip (start z) (finish z) = z := rfl

theorem select_map (D : Suite l) (q : Bits (Dim l)) :
    (joint D).map (fun z => select z q) = Law.uniform (Book l) := by
  let f (d : Dim l) (z : Word d.2 × Word d.2) := pick z (q d)
  have h (d : Dim l) : (D d).joint.map (f d) = Law.uniform (Word d.2) := by
    apply Law.ext
    intro g
    rw [Law.map_E]
    unfold f
    cases q d
    · exact (D d).left g
    · exact (D d).right g
  unfold joint select
  rw [Law.pi_map (fun d => (D d).joint) f,Law.uniform_pi]
  exact congrArg Law.pi (funext h)

theorem start_map (D : Suite l) : (joint D).map start = Law.uniform (Book l) :=
  select_map D (Grid.ref _)

def partner (D : Suite l) (x : Book l) : Law (Book l) :=
  ((joint D).fiber start x).map finish

theorem partner_E (D : Suite l) (f : Duplex l → ℝ) :
    (Law.uniform (Book l)).E (fun x => (partner D x).E (fun y => f (zip x y))) =
      (joint D).E f := by
  rw [← start_map D]
  exact (joint D).disintegrate start (fun x z => f (zip x (finish z)))

theorem group_E (D : Suite l) (d : Dim l) (f : Word d.2 × Word d.2 → ℝ) :
    (joint D).E (fun z => f (z d)) = (D d).joint.E f :=
  Law.pi_coord (fun d => (D d).joint) d f

theorem options_card (hl : Big l) : (univ : Finset (Book l)).card ≤ 2^(cells l / 8) := by
  rw [card_univ]
  apply (book_card hl).trans
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 8),cells,sq]
  have hr : 64 ≤ radius l := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by have := hl.large; omega : 6 ≤ l)
  nlinarith

end Tree
end
end BoolLift
#print axioms BoolLift.Tree.select_map
#print axioms BoolLift.Tree.partner_E
#print axioms BoolLift.Tree.options_card
