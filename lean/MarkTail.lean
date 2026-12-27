import Condition
import Perturb
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A tail estimate for independent choices of one color per block.
Multiple incidences on the same vertex are permitted with a bounded load. -/
namespace BoolLift
open Finset Real
open scoped Classical
noncomputable section

theorem exp_small {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) : exp x ≤ 3*x+1 := by
  have he : exp x ≤ 3 := (exp_le_exp.mpr hy).trans (by linarith [exp_one_lt_d9])
  have a := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_nonneg x)
  rw [← exp_add, add_neg_cancel, exp_zero] at a
  linarith [mul_le_mul_of_nonneg_right he hx]

theorem small_mgf {α : Type} (μ : Law α) (f : α → ℝ)
    (h : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    μ.E (fun a => exp (f a)) ≤ exp (3 * μ.E f) := by
  refine le_trans ?_ (add_one_le_exp _)
  calc
    _ ≤ μ.E (fun a => 3*f a + 1) := μ.mono fun a => exp_small (h a).1 (h a).2
    _ = _ := by rw [μ.add,μ.mul,μ.const]

theorem independent_tail {K α : Type} [Fintype K] [DecidableEq K] [Fintype α]
    (ν : K → Law α) (f : K → α → ℝ) (h : ∀ i a, 0 ≤ f i a ∧ f i a ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hh : (∑ i, (ν i).E (f i)) ≤ t/32) :
    (Law.pi ν).prob (fun x => t/2 ≤ ∑ i, f i (x i)) ≤ exp (-(t/4)) := by
  let μ := Law.pi ν
  have he : μ.E (fun x => exp (∑ i, f i (x i))) ≤ exp (t/4) := by
    simp only [Real.exp_sum]
    rw [Law.pi_prod ν (fun i a => exp (f i a))]
    calc
      _ ≤ ∏ i, exp (3*(ν i).E (f i)) :=
        prod_compare (fun i => (ν i).nn fun _ => exp_nonneg _) (fun i => small_mgf _ _ (h i))
      _ = exp (3 * ∑ i, (ν i).E (f i)) := by rw [← Real.exp_sum, ← mul_sum]
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have hb := μ.markov (f := fun x => exp (∑ i, f i (x i))) (fun _ => exp_nonneg _)
    (p := fun x => t/2 ≤ ∑ i, f i (x i)) (c := exp (t/2))
    (fun _ h' => exp_le_exp.mpr h')
  apply le_of_mul_le_mul_left _ (exp_pos (t/2))
  rw [← exp_add,show t/2 + -(t/4) = t/4 by ring]
  exact hb.trans he

abbrev Color := Fin 32

variable {I K : Type} [Fintype K] [DecidableEq K]

def marks (K : Type) [Fintype K] [DecidableEq K] := Law.pi (fun _ : K => Law.uniform Color)

def colorWeight (s : Finset I) (f : I → K × Color) (k : K) (c : Color) :=
  ∑ i ∈ s, flag (f i = (k,c))

omit [DecidableEq K] in
theorem weight_sum (s : Finset I) (f : I → K × Color) :
    (∑ k, ∑ c, colorWeight s f k c) = (s.card : ℝ) := by
  unfold colorWeight
  rw [← Fintype.sum_prod_type (fun p => ∑ i ∈ s, flag (f i = p)), sum_comm]
  calc
    _ = ∑ _i ∈ s, (1:ℝ) := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single_of_mem (f i) (mem_univ _)]
      · simp [flag]
      · intro j _ h; exact flag_no (Ne.symm h)
    _ = _ := by simp

omit [DecidableEq K] in
theorem weight_marked (s : Finset I) (f : I → K × Color) (x : K → Color) :
    (∑ k, colorWeight s f k (x k)) =
      ((s.filter fun i => x (f i).1 = (f i).2).card : ℝ) := by
  unfold colorWeight
  rw [sum_comm,← sum_flag]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (f i).1 (mem_univ _)]
  · simp only [Prod.ext_iff,true_and,eq_comm]
  · intro j _ h; exact flag_no (fun e => h (congrArg Prod.fst e).symm)

theorem marks_tail (s : Finset I) (hs : s.Nonempty) (f : I → K × Color)
    (h : ∀ p, ((s.filter (fun i => f i = p)).card : ℝ) ≤ √(s.card : ℝ)) :
    (marks K).prob (fun x => (s.card : ℝ)/2 ≤
      ((s.filter fun i => x (f i).1 = (f i).2).card : ℝ)) ≤ exp (-(√(s.card : ℝ)/4)) := by
  let T := √(s.card : ℝ)
  have ht : 0 < T := sqrt_pos.mpr (by exact_mod_cast card_pos.mpr hs)
  have he : (s.card : ℝ) = T^2 := (sq_sqrt (by positivity)).symm
  let Z k c := colorWeight s f k c / T
  have hz (k c) : 0 ≤ Z k c ∧ Z k c ≤ 1 := by
    unfold Z colorWeight
    rw [sum_flag]
    exact ⟨by positivity, (div_le_iff₀ ht).mpr (by rw [one_mul]; exact h (k,c))⟩
  have hm : (∑ k, (Law.uniform Color).E (Z k)) ≤ T/32 := by
    simp only [Z,Law.uniform_E,Color,Fintype.card_fin,Nat.cast_ofNat,
      div_eq_mul_inv, ← sum_mul]
    rw [weight_sum,he]
    field_simp; exact le_rfl
  apply le_trans _ (independent_tail (fun _ : K => Law.uniform Color) Z hz ht.le hm)
  apply Law.prob_mono
  intro x hx
  unfold Z
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,weight_marked,← div_eq_mul_inv,le_div_iff₀ ht]
  linarith [he]

end
end BoolLift
#print axioms BoolLift.independent_tail
#print axioms BoolLift.marks_tail
