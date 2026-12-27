import Address
import Slots

/-! The parity state of the serial branching program before stage n. -/
namespace BoolLift.Tree
open Finset Real
open scoped Classical
noncomputable section

variable {l : ℕ} {i : Level l}

def active (i : Level l) (u : Bool) := decide (Late i ∨ u = true)
def toggle (i : Level l) (w : Word i) (p : Parent i) (j : Fin (width i)) :=
  active i (w.1 p j) && w.2 p j

def before (i : Level l) (n : ℕ) := univ.filter (fun j : Fin (width i) => j.val < n)
def phase (i : Level l) (w : Word i) (p : Parent i) (n : ℕ) : Bool :=
  decide ((∏ j ∈ before i n, sgn (toggle i w p j)) = -1)

theorem phase_sgn (w : Word i) (p : Parent i) (n : ℕ) :
    sgn (phase i w p n) = ∏ j ∈ before i n, sgn (toggle i w p j) := by
  apply decode_sgn
  simp only [← prod_pow,sgn_sq,prod_const_one]

theorem phase_zero (w : Word i) (p : Parent i) : phase i w p 0 = false := by
  apply sgn_inj
  rw [phase_sgn,sgn_false]
  simp [before]

theorem phase_step (w : Word i) (p : Parent i) (j : Fin (width i)) :
    phase i w p (j.val+1) = (phase i w p j.val ^^ toggle i w p j) := by
  have he : before i (j.val+1) = insert j (before i j.val) := by
    ext k
    simp [before,Fin.ext_iff]
    omega
  have hn : j ∉ before i j.val := by simp [before]
  apply sgn_inj
  rw [phase_sgn,sgn_xor,phase_sgn,he,prod_insert hn,mul_comm]

theorem phase_end (w : Word i) (p : Parent i) : phase i w p (width i) = child i w p := by
  by_cases hi : Late i
  · have he : width i = 1 := by simp [width,hi]
    have hj : (first i).val + 1 = width i := he.symm
    have h := phase_step w p (first i)
    rw [hj,show (first i).val = 0 from rfl,phase_zero] at h
    simpa [toggle,active,child,hi] using h
  · have he : before i (width i) = univ := filter_true_of_mem (fun j _ => j.isLt)
    apply sgn_inj
    rw [phase_sgn,he,child_early hi,Dot.child_sign]
    simp [Dot.χ,toggle,active,hi]

end
end BoolLift.Tree
#print axioms BoolLift.Tree.phase_step
#print axioms BoolLift.Tree.phase_end
