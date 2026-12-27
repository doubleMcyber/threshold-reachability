import Law
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt

/-! Finite products, resampling an individual coordinate, and moments. -/
namespace BoolLift
open Finset Real
open scoped Classical
noncomputable section

theorem weighted_cauchy {α : Type} (s : Finset α) (w f g : α → ℝ)
    (h : ∀ i, 0 ≤ w i) :
    (∑ i ∈ s, w i * (f i * g i)) ^ 2 ≤
      (∑ i ∈ s, w i * (f i)^2) * (∑ i ∈ s, w i * (g i)^2) := by
  have t := sum_mul_sq_le_sq_mul_sq s (fun i => √(w i) * f i) (fun i => √(w i) * g i)
  have he (i) : √(w i) * f i * (√(w i) * g i) = w i * (f i * g i) := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (h i)]
  simpa only [he, mul_pow, Real.sq_sqrt (h _)] using t

namespace Law
variable {α : Type}
theorem cauchy (μ : Law α) (f g : α → ℝ) :
    (μ.E (fun x => f x * g x))^2 ≤ μ.E (fun x => (f x)^2) * μ.E (fun x => (g x)^2) := by
  obtain ⟨s,hs⟩ := μ.expand
  simp only [hs]
  exact weighted_cauchy s _ f g μ.mass_nn

theorem sq_le (μ : Law α) (f : α → ℝ) : (μ.E f)^2 ≤ μ.E (fun x => (f x)^2) := by
  simpa only [mul_one,one_pow,μ.const] using μ.cauchy f (fun _ => 1)

theorem abs_le (μ : Law α) (f : α → ℝ) : |μ.E f| ≤ μ.E (fun x => |f x|) := by
  apply _root_.abs_le.mpr
  constructor
  · rw [← μ.neg]; exact μ.mono (fun _ => neg_abs_le _)
  · exact μ.mono (fun _ => le_abs_self _)

variable {I : Type} [Fintype I] [DecidableEq I] {B : I → Type} [∀ i, Fintype (B i)]

def pi (ν : ∀ i, Law (B i)) : Law (∀ i, B i) :=
  ofWeights univ (fun x => ∏ i, (ν i).mass (x i))
    (fun _ _ => prod_nonneg fun _ _ => mass_nn _ _)
    (by rw [← Fintype.prod_sum (fun i => (ν i).mass)]; simp [mass_sum])

theorem pi_E (ν : ∀ i, Law (B i)) (f : (∀ i, B i) → ℝ) :
    (pi ν).E f = ∑ x, (∏ i, (ν i).mass (x i)) * f x := rfl

theorem pi_mass (ν : ∀ i, Law (B i)) (x : ∀ i, B i) :
    (pi ν).mass x = ∏ i, (ν i).mass (x i) := by
  rw [mass,prob,pi_E,sum_eq_single_of_mem x (mem_univ _)]
  · simp [flag]
  · exact fun _ _ h => by simp [h]

theorem pi_prod (ν : ∀ i, Law (B i)) (f : ∀ i, B i → ℝ) :
    (pi ν).E (fun x => ∏ i, f i (x i)) = ∏ i, (ν i).E (f i) := by
  simp only [pi_E, ← prod_mul_distrib]
  conv_rhs =>
    arg 2; ext i; rw [(ν i).expand_univ]
  rw [Fintype.prod_sum]

theorem pi_prod_on (ν : ∀ i, Law (B i)) (s : Finset I) (f : ∀ i, B i → ℝ) :
    (pi ν).E (fun x => ∏ i ∈ s, f i (x i)) = ∏ i ∈ s, (ν i).E (f i) := by
  let g (i) (b : B i) := if i ∈ s then f i b else 1
  have h (i) : (ν i).E (g i) = if i ∈ s then (ν i).E (f i) else 1 := by
    by_cases hi : i ∈ s <;> simp [g,hi,const]
  have t := pi_prod ν g
  simpa only [h,g,← prod_filter, filter_mem_eq_inter,univ_inter] using t

theorem pi_coord (ν : ∀ i, Law (B i)) (i : I) (f : B i → ℝ) :
    (pi ν).E (fun x => f (x i)) = (ν i).E f := by
  let g : ∀ j, B j → ℝ := Function.update (fun j (_ : B j) => (1:ℝ)) i f
  have hg : g i = f := Function.update_self .. 
  simpa only [prod_singleton,hg] using pi_prod_on ν {i} g

omit [DecidableEq I] [∀ i, Fintype (B i)] in
theorem flag_fun (x y : ∀ i, B i) : flag (x = y) = ∏ i, flag (x i = y i) := by
  by_cases h : x = y
  · subst y; simp [flag]
  · rw [flag_no h]
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! he
      exact h (funext he)
    exact (prod_eq_zero (mem_univ i) (flag_no hi)).symm

/-- Sample all coordinates from μ. Resampling coordinate i from ν i
gives the ν product when the remaining marginals agree. -/
theorem replace (μ ν : ∀ i, Law (B i)) (i : I) (h : ∀ j, j ≠ i → μ j = ν j) :
    ((pi μ).bind fun x => (ν i).map (fun b => Function.update x i b)) = pi ν := by
  apply ext_mass
  intro y
  have e (x : ∀ j, B j) (b : B i) :
      flag (Function.update x i b = y) =
      flag (b = y i) * ∏ j ∈ univ.erase i, flag (x j = y j) := by
    rw [flag_fun, ← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    refine congrArg (flag (b = y i) * ·) (prod_congr rfl fun j hj => ?_)
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [pi_mass, ← mul_prod_erase _ _ (mem_univ i)]
  change (pi μ).E (fun x => (ν i).E fun b => flag (Function.update x i b = y)) = _
  simp only [e, mul_right, mul]
  rw [pi_prod_on μ (univ.erase i) (fun j b => flag (b = y j))]
  refine congrArg ((ν i).mass (y i) * ·) (prod_congr rfl fun j hj => ?_)
  rw [h j (mem_erase.mp hj).1]
  rfl

theorem replace_E (μ ν : ∀ i, Law (B i)) (i : I) (h : ∀ j, j ≠ i → μ j = ν j)
    (f : (∀ j, B j) → ℝ) :
    (pi ν).E f = (pi μ).E (fun x => (ν i).E fun b => f (Function.update x i b)) := by
  exact congrArg (fun a : Law (∀ j, B j) => a.E f) (replace μ ν i h).symm

theorem resample (μ : ∀ i, Law (B i)) (i : I) (f : (∀ j, B j) → ℝ) :
    (pi μ).E f = (pi μ).E (fun x => (μ i).E fun b => f (Function.update x i b)) :=
  replace_E μ μ i (fun _ _ => rfl) f

theorem pi_cross (ν : ∀ i, Law (B i)) {i j : I} (h : i ≠ j)
    (f : B i → ℝ) (g : B j → ℝ) :
    (pi ν).E (fun x => f (x i) * g (x j)) = (ν i).E f * (ν j).E g := by
  rw [resample ν i]
  simp only [Function.update_self,Function.update_of_ne h.symm,mul_right,mul,pi_coord]

theorem pi_second (ν : ∀ i, Law (B i)) (s : Finset I) (f : ∀ i, B i → ℝ)
    (hf : ∀ i ∈ s, (ν i).E (f i) = 0) :
    (pi ν).E (fun x => (∑ i ∈ s, f i (x i))^2) = ∑ i ∈ s, (ν i).E (fun b => (f i b)^2) := by
  simp only [sq, sum_mul]
  simp only [mul_sum]
  rw [(pi ν).sum s (fun i x => ∑ j ∈ s, f i (x i) * f j (x j))]
  refine sum_congr rfl fun i hi => ?_
  rw [(pi ν).sum s (fun j x => f i (x i) * f j (x j)), sum_eq_single_of_mem i hi]
  · exact pi_coord ν i (fun b => f i b * f i b)
  · intro j _ hj
    rw [pi_cross ν (Ne.symm hj) (f i) (f j), hf i hi, zero_mul]

end Law
end
end BoolLift
#print axioms BoolLift.Law.cauchy
#print axioms BoolLift.Law.replace_E
#print axioms BoolLift.Law.pi_second
