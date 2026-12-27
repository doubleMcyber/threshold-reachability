import Walsh
import Coarse

/-! For the conditional distribution of a k-bit string, charge heavy
atoms to their own nonnegative entropy surplus. -/
namespace BoolLift
open Finset Real
open scoped Classical
noncomputable section

theorem half_log : (1:ℝ)/2 ≤ log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

theorem log_two_le : log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem log_radius (l : ℕ) : log (radius l) = l * log 2 := by
  simp only [radius,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]

namespace Dot
variable {I : Type} [Fintype I] [DecidableEq I]

theorem heavy_atom {l k : ℕ} (hl : 1 ≤ l) (hk : 32*l ≤ k) {p : ℝ}
    (hp : 1 / (radius l:ℝ)^8 ≤ p) :
    p ≤ (4/k) * Law.surplus ((radius k:ℝ)⁻¹) p := by
  have hr : 0 < (radius l:ℝ) := by exact_mod_cast radius_pos l
  have hq : 0 < (radius k:ℝ) := by exact_mod_cast radius_pos k
  have h1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have h2 : 32 * (l:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have h : (k:ℝ)/4 + 1 ≤ log (p / (radius k:ℝ)⁻¹) := by
    have h3 := Real.log_le_log (by positivity) hp
    rw [one_div,Real.log_inv,Real.log_pow,log_radius] at h3
    rw [Real.log_div hp0.ne' (by positivity),Real.log_inv,log_radius]
    push_cast at h3
    linarith [mul_le_mul_of_nonneg_left half_log (show 0 ≤ (k:ℝ) - 8*l by linarith)]
  rw [Law.surplus,div_mul_eq_mul_div,le_div_iff₀ hk0]
  linarith [mul_le_mul_of_nonneg_left h hp0.le, inv_pos.mpr hq]

def light (l : ℕ) (ν : Law (Bits I)) (v : Bits I) : ℝ :=
  if ν.mass v < 1 / (radius l:ℝ)^8 then ν.mass v else 0

theorem light_moment (l : ℕ) (ν : Law (Bits I)) :
    (Law.uniform (Bits I)).E (fun u => |∑ v, light l ν v * χ u v|) ≤
      1 / (radius l:ℝ)^4 := by
  let μ := Law.uniform (Bits I)
  have h := μ.sq_le (fun u => |∑ v, light l ν v * χ u v|)
  simp only [sq_abs] at h
  rw [square] at h
  have h1 : (∑ v, (light l ν v)^2) ≤ 1/(radius l:ℝ)^8 := by
    calc
      _ ≤ ∑ v, (1/(radius l:ℝ)^8) * ν.mass v := by
        apply sum_le_sum
        intro v _
        have hn := ν.mass_nn v
        unfold light; split
        · rw [sq]; gcongr
        · simp only [zero_pow (by decide : 2 ≠ 0)]; positivity
      _ = _ := by rw [← mul_sum,ν.mass_sum,mul_one]
  have h2 : (1/(radius l:ℝ)^4)^2 = 1/(radius l:ℝ)^8 := by
    rw [div_pow,one_pow,← pow_mul]
  exact le_of_sq_le_sq (h.trans (h1.trans_eq h2.symm)) (by positivity)

theorem bias {l : ℕ} (hl : 1 ≤ l) (hk : 32*l ≤ Fintype.card I) (ν : Law (Bits I)) :
    (Law.uniform (Bits I)).E (fun u => |ν.E (fun v => pm (child u v))|) ≤
      (4/Fintype.card I) * ν.deficit + 1/(radius l:ℝ)^4 := by
  let k := Fintype.card I
  let q := (radius k:ℝ)⁻¹
  have hq : 0 < q := inv_pos.mpr (by exact_mod_cast radius_pos k)
  have hc : Fintype.card (Bits I) = radius k := by simp [Bits,k,radius]
  let μ := Law.uniform (Bits I)
  have ht (u : Bits I) : |ν.E (fun v => pm (child u v))| ≤
      (4/k) * ν.deficit + |∑ v, light l ν v * χ u v| := by
    simp only [minus,ν.neg,abs_neg]
    rw [ν.expand_univ]
    have h : |∑ v, (ν.mass v - light l ν v) * χ u v| ≤ 4/k * ν.deficit := by
      rw [← ν.surplus_sum,hc,mul_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      refine sum_le_sum fun v _ => ?_
      have he : |χ u v| = 1 := by simp only [χ,Finset.abs_prod,sgn_abs,prod_const_one]
      rw [abs_mul,he,mul_one,light]
      split
      · rw [sub_self,abs_zero]
        exact mul_nonneg (by positivity) (Law.surplus_nn hq (ν.mass_nn v))
      · rename_i h
        rw [sub_zero,abs_of_nonneg (ν.mass_nn v)]
        exact heavy_atom hl hk (le_of_not_gt h)
    simp only [sub_mul,sum_sub_distrib] at h
    exact (abs_sub_le _ _ (0:ℝ) |>.trans (by
      simpa only [sub_zero] using add_le_add h (le_refl |∑ v, light l ν v * χ u v|))) |>.trans'
      (by simp)
  refine (μ.mono ht).trans ?_
  rw [μ.add,μ.const]
  exact add_le_add le_rfl (light_moment l ν)

end Dot
end
end BoolLift
#print axioms BoolLift.Dot.bias
