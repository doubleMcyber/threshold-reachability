import Subgauss

/-! Each test reads a single bit. Two parity states and complementary
outcomes give at most four physical occurrences per independent bit.
Keep the unmerged energy as a valid proxy for its exponential moment. -/
namespace BoolLift.Tree
open Finset Real
open scoped Classical
noncomputable section
variable {l : ℕ}

abbrev Slot (l : ℕ) := Bool × Test l × Bool

def dim (s : Bool) (t : Test l) : Dim l := (s,t.1)
def readAt (t : Test l) (w : Word t.1) : Bool :=
  pick w t.2.2.1 t.2.1.1 t.2.1.2
def read (w : Book l) (s : Bool) (t : Test l) := readAt t (w (dim s t))
def lit (w : Book l) (v : Slot l) := decide (read w v.1 v.2.1 = v.2.2)
def energy (a : Slot l → ℝ) := ∑ v, a v ^ 2
def center (a : Slot l → ℝ) := ∑ v, a v / 2
def signal (a : Slot l → ℝ) (w : Book l) := ∑ v, a v * bit (lit w v)
def shift (a : Slot l → ℝ) (w : Book l) := signal a w - center a

def piece (a : Bool → Bool → ℝ) (b : Bool) :=
  ∑ h : Bool, ∑ o : Bool, (a h o * bit (decide (b = o)) - a h o / 2)
def pieceSq (a : Bool → Bool → ℝ) := ∑ h : Bool, ∑ o : Bool, a h o ^ 2

theorem piece_tame (a : Bool → Bool → ℝ) : Tame (piece a) (pieceSq a) := by
  let c := (a true true - a true false + a false true - a false false)/2
  have he : piece a = fun b => c * pm b := by
    ext b
    cases b <;> simp [piece,c] <;> ring
  rw [he]
  apply Tame.signs
  simp only [pieceSq,Fintype.sum_bool,c]
  let x := a true true
  let y := a true false
  let z := a false true
  let u := a false false
  change ((x-y+z-u)/2)^2 ≤ x^2 + y^2 + (z^2+u^2)
  linarith [sq_nonneg (x+y),sq_nonneg (x-z),sq_nonneg (x+u),
    sq_nonneg (y+z),sq_nonneg (y-u),sq_nonneg (z+u)]

def weights (a : Slot l → ℝ) (d : Dim l) (c : Bool)
    (p : Parent d.2) (j : Fin (width d.2)) (h o : Bool) :=
  a (d.1,⟨d.2,(p,j),c,h⟩,o)

def part (a : Slot l → ℝ) (d : Dim l) (c : Bool) (v : Half d.2) :=
  ∑ p, ∑ j, piece (weights a d c p j) (v p j)

def partSq (a : Slot l → ℝ) (d : Dim l) (c : Bool) :=
  ∑ p, ∑ j, pieceSq (weights a d c p j)

def term (a : Slot l → ℝ) (d : Dim l) (v : Word d.2) :=
  part a d false v.1 + part a d true v.2

theorem slot_sum (f : Slot l → ℝ) :
    ∑ v, f v = ∑ d : Dim l, ((∑ p, ∑ j, ∑ h, ∑ o, weights f d false p j h o) +
      ∑ p, ∑ j, ∑ h, ∑ o, weights f d true p j h o) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_sigma]
  refine sum_congr rfl fun s _ => sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool,add_comm]
  rfl

theorem shift_eq (a : Slot l → ℝ) (w : Book l) :
    shift a w = ∑ d, term a d (w d) := by
  unfold shift signal center
  rw [← sum_sub_distrib,slot_sum]
  rfl

theorem energy_eq (a : Slot l → ℝ) :
    energy a = ∑ d, (partSq a d false + partSq a d true) :=
  slot_sum (fun v => a v ^ 2)

theorem part_tame (a : Slot l → ℝ) (d : Dim l) (c : Bool) :
    Tame (part a d c) (partSq a d c) :=
  Tame.pi (A := fun _ : Parent d.2 => Chunk d.2)
    (f := fun p v => ∑ j, piece (weights a d c p j) (v j))
    (L := fun p => ∑ j, pieceSq (weights a d c p j))
    fun p => Tame.pi (A := fun _ : Fin (width d.2) => Bool)
      (f := fun j => piece (weights a d c p j))
      (L := fun j => pieceSq (weights a d c p j)) (fun _ => piece_tame _)

theorem shift_tame (a : Slot l → ℝ) : Tame (shift a) (energy a) := by
  rw [show shift a = fun w => ∑ d, term a d (w d) from funext (shift_eq a),energy_eq]
  exact Tame.pi (A := fun d : Dim l => Word d.2) (f := term a)
    (fun d => (part_tame a d false).pair (part_tame a d true))

end
end BoolLift.Tree
#print axioms BoolLift.Tree.shift_eq
#print axioms BoolLift.Tree.shift_tame
