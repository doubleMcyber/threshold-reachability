import Chain
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Natural-log entropy. A termwise lower bound by square-root
distance supplies both the cardinality and binary bias bounds. -/
namespace BoolLift.Law
open Real Finset
open scoped Classical
noncomputable section

def surplus (q p : ℝ) := p * log (p/q) - p + q

theorem surplus_root {q p : ℝ} (hq : 0 < q) (hp : 0 ≤ p) :
    (√p - √q)^2 ≤ surplus q p := by
  rw [surplus,sub_sq,sq_sqrt hp,sq_sqrt hq.le]
  rcases hp.eq_or_lt with h|h
  · simp [← h]
  have hr := Real.log_le_sub_one_of_pos (show 0 < √q / √p by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_sqrt hq.le,Real.log_sqrt hp] at hr
  rw [Real.log_div h.ne' hq.ne']
  have he : p * (√q / √p) = √p * √q := by
    field_simp
    rw [sq_sqrt hp]
  linarith [mul_le_mul_of_nonneg_left hr hp]

theorem surplus_nn {q p : ℝ} (hq : 0 < q) (hp : 0 ≤ p) : 0 ≤ surplus q p :=
  (sq_nonneg _).trans (surplus_root hq hp)

theorem surplus_sq {q p : ℝ} (hq : 0 < q) (hp : 0 ≤ p)
    (hq1 : q ≤ 1) (hp1 : p ≤ 1) : (p-q)^2 ≤ 4 * surplus q p := by
  have he : p - q = (√p + √q) * (√p - √q) := by
    rw [← sq_sub_sq,sq_sqrt hp,sq_sqrt hq.le]
  have hr : √p + √q ≤ 2 := by linarith [sqrt_le_one.mpr hp1,sqrt_le_one.mpr hq1]
  rw [he,mul_pow]
  exact mul_le_mul (by nlinarith [sqrt_nonneg p,sqrt_nonneg q])
    (surplus_root hq hp) (sq_nonneg _) (by norm_num)

variable {α : Type} [Fintype α] (μ : Law α)

def entropy := μ.E (fun x => - log (μ.mass x))
def deficit := log (Fintype.card α) - μ.entropy

omit [Fintype α] in
theorem mass_le_one (x : α) : μ.mass x ≤ 1 := μ.prob_le_one _
theorem surplus_sum [Nonempty α] :
    ∑ x, surplus ((Fintype.card α:ℝ)⁻¹) (μ.mass x) = μ.deficit := by
  let n : ℝ := Fintype.card α
  have hn : 0 < n := by unfold n; positivity
  have he (x : α) : surplus n⁻¹ (μ.mass x) =
      μ.mass x * log n - μ.mass x * (-log (μ.mass x)) - μ.mass x + n⁻¹ := by
    rcases (μ.mass_nn x).eq_or_lt with h|h
    · simp [surplus,← h]
    rw [surplus,Real.log_div h.ne' (by positivity),Real.log_inv]
    ring
  change (∑ x, surplus n⁻¹ (μ.mass x)) = log n - μ.E (fun x => -log (μ.mass x))
  simp only [he,sum_add_distrib,sum_sub_distrib,← sum_mul,μ.mass_sum, sum_const,
    nsmul_eq_mul,card_univ,one_mul]
  rw [μ.expand_univ]
  change log n - _ - 1 + n * n⁻¹ = _
  rw [mul_inv_cancel₀ hn.ne',sub_add_cancel]

theorem deficit_nn [Nonempty α] : 0 ≤ μ.deficit := by
  rw [← μ.surplus_sum]
  exact sum_nonneg fun x _ => surplus_nn (by positivity) (μ.mass_nn _)

theorem entropy_le [Nonempty α] : μ.entropy ≤ log (Fintype.card α) :=
  sub_nonneg.mp μ.deficit_nn

theorem bias_bool (ν : Law Bool) {ε : ℝ} (he : 0 < ε) :
    |ν.E pm| ≤ ε + (4/ε) * ν.deficit := by
  let p := ν.mass true
  have h : surplus (1/2) p ≤ ν.deficit := by
    rw [← ν.surplus_sum,Fintype.card_bool,Nat.cast_ofNat,← one_div]
    exact single_le_sum (f := fun x => surplus (1/2) (ν.mass x))
      (fun _ _ => surplus_nn (by norm_num) (ν.mass_nn _)) (mem_univ true)
  have hs := surplus_sq (show (0:ℝ) < 1/2 by norm_num) (ν.mass_nn true)
    (by norm_num) (ν.mass_le_one true)
  have hb : (ν.E pm)^2 ≤ 16*ν.deficit := by
    rw [Coupling.bool_exp,pm_true,pm_false]
    unfold p at h
    linarith
  rw [← mul_div_right_comm, ← sub_le_iff_le_add', le_div_iff₀ he]
  nlinarith [sq_nonneg (|ν.E pm| - 2*ε),sq_abs (ν.E pm)]

end
end BoolLift.Law
#print axioms BoolLift.Law.entropy_le
#print axioms BoolLift.Law.bias_bool
