import Information

/-! Signed Boolean inner products and their exact finite second moment. -/
namespace BoolLift
open Finset Real
open scoped Classical
noncomputable section
namespace Law
variable {P V : Type} [Fintype P] [DecidableEq P] [Fintype V] [Nonempty V]

theorem uniform_fun (P V : Type) [Fintype P] [DecidableEq P] [Fintype V] [Nonempty V] :
    uniform (P → V) = pi (fun _ : P => uniform V) := by
  apply ext_mass
  intro x
  simp only [uniform_mass,pi_mass,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow,inv_pow]

theorem uniform_coord (i : P) (f : V → ℝ) :
    (uniform (P → V)).E (fun u => f (u i)) = (uniform V).E f := by
  rw [uniform_fun]
  exact pi_coord (fun _ : P => uniform V) i f

theorem uniform_pair (P V : Type) [Fintype P] [Nonempty P] [Fintype V] [Nonempty V] :
    uniform (P × V) = (uniform P).pair (uniform V) := by
  apply ext
  intro f
  rw [pair_E,uniform_E,Fintype.sum_prod_type,uniform_E,Fintype.card_prod,Nat.cast_mul]
  simp only [uniform_E,div_eq_mul_inv,← sum_mul]
  field_simp

end Law

def sgn (x : Bool) := -pm x
@[simp] theorem sgn_true : sgn true = -1 := rfl
@[simp] theorem sgn_false : sgn false = 1 := by simp [sgn]
@[simp] theorem sgn_sq (x : Bool) : sgn x ^ 2 = 1 := by simp [sgn]
@[simp] theorem sgn_abs (x : Bool) : |sgn x| = 1 := by simp [sgn]
theorem sgn_xor (x y : Bool) : sgn (x ^^ y) = sgn x * sgn y := by
  cases x <;> cases y <;> simp

theorem sgn_inj : Function.Injective sgn := by
  rintro (_|_) (_|_) <;> norm_num

theorem decode_sgn {x : ℝ} (h : x ^ 2 = 1) : sgn (decide (x = -1)) = x := by
  rcases sq_eq_one_iff.mp h with h | h <;> norm_num [h]

namespace Dot
variable {I : Type} [Fintype I] [DecidableEq I]

def χ (u v : Bits I) : ℝ := ∏ i, sgn (u i && v i)
def child (u v : Bits I) : Bool := decide (χ u v = -1)

omit [DecidableEq I] in
theorem chi_sq (u v : Bits I) : χ u v ^ 2 = 1 := by
  simp only [χ,← prod_pow,sgn_sq,prod_const_one]

omit [DecidableEq I] in
theorem child_sign (u v : Bits I) : sgn (child u v) = χ u v :=
  decode_sgn (chi_sq u v)

omit [DecidableEq I] in
theorem minus (u v : Bits I) : pm (child u v) = -χ u v := by
  rw [← child_sign,sgn,neg_neg]

theorem orthogonal (v w : Bits I) :
    (Law.uniform (Bits I)).E (fun u => χ u v * χ u w) = flag (v = w) := by
  by_cases h : v = w
  · subst w
    simp only [← sq,chi_sq,Law.const,flag,↓reduceIte]
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ w i := by
    by_contra! he
    exact h (funext he)
  let f (j : I) (b : Bool) := sgn (b && v j) * sgn (b && w j)
  have hz : (Law.uniform Bool).E (f i) = 0 := by
    rw [Law.uniform_E,Fintype.sum_bool]
    unfold f
    revert hi
    cases v i <;> cases w i <;> simp
  unfold χ
  simp only [← prod_mul_distrib]
  rw [Law.uniform_fun,Law.pi_prod (fun _ => Law.uniform Bool) f,flag_no h]
  exact prod_eq_zero (mem_univ i) hz

theorem square (p : Bits I → ℝ) :
    (Law.uniform (Bits I)).E (fun u => (∑ v, p v * χ u v)^2) = ∑ v, p v ^ 2 := by
  let μ := Law.uniform (Bits I)
  simp only [sq,sum_mul]
  simp only [mul_sum]
  rw [μ.sum univ (fun v u => ∑ w, p v * χ u v * (p w * χ u w))]
  refine sum_congr rfl fun v _ => ?_
  rw [μ.sum univ (fun w u => p v * χ u v * (p w * χ u w))]
  have he (w : Bits I) :
      μ.E (fun u => p v * χ u v * (p w * χ u w)) = p v * p w * flag (v = w) := by
    simp only [mul_mul_mul_comm (p v) _ (p w),μ.mul]
    rw [orthogonal]
  simp only [he]
  rw [sum_eq_single_of_mem v (mem_univ _)]
  · simp
  · exact fun _ _ h => by simp [h.symm]

end Dot
end
end BoolLift
#print axioms BoolLift.Dot.child_sign
#print axioms BoolLift.Dot.square
