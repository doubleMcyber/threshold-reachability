import Coefficients
import Stability

/-! Exact decomposition into the pivot bit, independent decoy parts
and the live selector signal. -/
namespace BoolLift.Net
open Finset Real BoolLift.Tree
open scoped Classical
noncomputable section
variable {l n : ℕ}

namespace Board
variable (L : Board l)

def free (a : Matrix l → ℝ) (p : Matrix l) := if L.region p then 0 else a p
def pull (a : Matrix l → ℝ) (v : Slot l) := a (L.pos v)
def liveSum (a : Matrix l → ℝ) (u : Bits (Matrix l)) :=
  ∑ p, flag (L.S.Live p) * a p * bit (u p)

theorem live_eq (a : Matrix l → ℝ) (Z : Bits (Matrix l)) (w : Book l) :
    L.liveSum a (L.fill Z w) = signal (L.pull a) w := by
  unfold liveSum
  simp only [mul_assoc]
  rw [L.sum_live (fun p => a p * bit (L.fill Z w p))]
  simp only [fill_pos,signal,pull]

theorem split (a : Matrix l → ℝ) (Z : Bits (Matrix l)) (w : Book l) :
    linear a (L.fill Z w) = linear (L.free a) Z + L.liveSum a (L.fill Z w) := by
  unfold linear liveSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  cases h : L.slot p with
  | some v =>
    have he := L.pos_of_slot h
    subst p
    rw [flag_yes (L.live v),free,ite_eq_left (L.pos_region v),zero_mul,zero_add,one_mul]
  | none =>
    rw [flag_no (L.dead h),zero_mul,zero_mul,add_zero]
    by_cases he : L.region p <;> simp [free,fill,h,off,he]

theorem norm_eq (hl : Big l) {B : Finset (Matrix l)} (x : Layout.Placed B)
    (a : Matrix l → ℝ) :
    √(BoolLift.Tree.energy ((board hl x).pull a)) = Layout.liveNorm (test_card hl) x a := by
  have he := (board hl x).sum_live (fun p => a p ^ 2)
  exact congrArg Real.sqrt he.symm

end Board

variable (E : Frame n l) (C : Circuit (Arc n)) (hl : Big l)

def rowWeights (L : Board l) (g : Gate C) := L.pull (sCoeff E C g)

def baseScore (hl : Big l) (d : Cell l) (L : Board l)
    (Y X : Bits (Cell l)) (g : Gate C) (b : Bool) :=
  offset E C hl d L.S X g + linear (masked (yCoeff E C) d g) Y + yCoeff E C g d * bit b

def markBase (hl : Big l) (d : Cell l) (L : Board l)
    (Y X : Bits (Cell l)) (g : Gate C) (b : Bool) :=
  baseScore E C hl d L Y X g b + center (rowWeights E C L g)

def central (hl : Big l) (e : Scene l) (X : Bits (Cell l)) (g : Gate C) (b : Bool) :=
  markBase E C hl e.d e.L e.Y X g b + linear (e.L.free (sCoeff E C g)) e.Z

variable (e : Scene l) (X : Bits (Cell l)) (z : Duplex l) (g : Gate C)

theorem pivot_sum (b : Bool) :
    linear (yCoeff E C g) (e.y b) = linear (masked (yCoeff E C) e.d g) e.Y +
      yCoeff E C g e.d * bit b := by
  unfold linear
  rw [← sum_erase_add _ _ (mem_univ e.d),← sum_erase_add _ (fun i =>
    masked (yCoeff E C) e.d g i * bit (e.Y i)) (mem_univ e.d),e.y_at]
  simp only [masked,↓reduceIte,zero_mul,add_zero]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp [Scene.y,(mem_erase.mp hi).1]

theorem grid_score (q : Bits (Dim l)) (b : Bool) :
    (e.grid E hl z).valR C X q b g =
      baseScore E C hl e.d e.L e.Y X g b +
        linear (sCoeff E C g) (e.L.fill e.Z (select z q)) := by
  rw [Grid.valR,Scene.grid_input,graph_score,pivot_sum,baseScore,add_assoc
    (offset E C hl e.d e.L.S X g)]
  ring

theorem grid_live (q : Bits (Dim l)) (b : Bool) :
    (e.grid E hl z).sigB C X q b g =
      accept (baseScore E C hl e.d e.L e.Y X g b + linear (e.L.free (sCoeff E C g)) e.Z +
        e.L.liveSum (sCoeff E C g) (e.L.fill e.Z (select z q))) := by
  rw [Grid.sigB_eq,grid_score,e.L.split,add_assoc]

theorem grid_response (q : Bits (Dim l)) (b : Bool) :
    (e.grid E hl z).sigB C X q b g =
      response (rowWeights E C e.L g) (central E C hl e X g b) q z := by
  rw [grid_live,e.L.live_eq,response,shift,central,markBase,rowWeights]
  congr 1; ring

theorem grid_stable (h : steady (readSet (rawY E C) e.d) (rowWeights E C e.L)
    (central E C hl e X) z) : (e.grid E hl z).Stable C X := by
  intro j hj hp q b
  let k : Gate C := ⟨j,hj⟩
  change (e.grid E hl z).sigB C X q b k = (e.grid E hl z).sigB C X (Grid.ref _) b k
  rw [grid_response E C hl e X z k,grid_response E C hl e X z k]
  exact h k (pivot_tap E C hl e z k hp) q b

end
end BoolLift.Net
#print axioms BoolLift.Net.grid_score
#print axioms BoolLift.Net.grid_stable
