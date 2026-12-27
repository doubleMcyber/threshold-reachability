import Perturb

/-! Elementary bounds on the rational bias function and a symmetric
finite mesh. No limit or exchange of derivatives is required. -/
namespace BoolLift
open Finset
open scoped Classical
noncomputable section

def curve (x : ℝ) := 1/2 + x / (4*(1+|x|))

theorem curve_range (x : ℝ) : Central (curve x) := by
  have h : 0 < 4 * (1 + |x|) := by positivity
  have a : -(1/4) ≤ x / (4*(1+|x|)) :=
    (le_div_iff₀ h).mpr (by linarith [neg_abs_le x])
  have b : x / (4*(1+|x|)) ≤ 1/4 :=
    (div_le_iff₀ h).mpr (by linarith [le_abs_self x])
  unfold Central curve
  constructor <;> linarith

theorem curve_neg (x : ℝ) : curve (-x) = 1 - curve x := by
  unfold curve; rw [abs_neg]; ring

theorem curve_diff {x y : ℝ} (h : x ≤ y) :
    (y-x)/(4*(1+|x|)*(1+|y|)) ≤ curve y - curve x ∧
    curve y - curve x ≤ (y-x)/4 := by
  have ha : 0 ≤ y*|x| - x*|y| ∧ y*|x| - x*|y| ≤ (y-x)*(|x|+|y|) := by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx,abs_of_nonneg (hx.trans h)]
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x + y by linarith)]
    by_cases hy : y ≤ 0
    · rw [abs_of_nonpos (h.trans hy), abs_of_nonpos hy]
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ -x + -y by linarith)]
    have hx' := le_of_not_ge hx
    have hy' := le_of_not_ge hy
    rw [abs_of_nonpos hx',abs_of_nonneg hy']
    constructor <;> nlinarith [mul_nonpos_of_nonpos_of_nonneg hx' hy']
  have e : curve y - curve x =
      (y-x+(y*|x|-x*|y|))/(4*(1+|x|)*(1+|y|)) := by
    unfold curve; field_simp; ring
  rw [e]
  constructor
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right ha.1) (by positivity)
  · rw [div_le_iff₀ (by positivity : 0 < 4*(1+|x|)*(1+|y|))]
    linarith [mul_nonneg (sub_nonneg.mpr h) (mul_nonneg (abs_nonneg x) (abs_nonneg y))]

def shifted (c a : ℝ) (u : Bool) (z : ℝ) := curve (c + pm u * a * z)

theorem shifted_dir (c a x y : ℝ) (u : Bool) :
    pm u * (shifted c a u y - shifted c a u x) =
      curve (pm u*c + a*y) - curve (pm u*c + a*x) := by
  unfold shifted
  cases u
  · simp only [pm_false,neg_one_mul]
    rw [show -c + a*y = -(c + -a*y) by ring,show -c + a*x = -(c + -a*x) by ring,
      curve_neg,curve_neg]; ring
  · simp

theorem shifted_change {k a x y : ℝ} (hk : 0 < k) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (he : y - x = 1/k) (c : ℝ) (u : Bool) :
    a/(2+|c|)^2 / (4*k) ≤ pm u * (shifted c a u y - shifted c a u x) ∧
    |shifted c a u y - shifted c a u x| ≤ 1/(4*k) := by
  have hxy : x ≤ y := sub_nonneg.mp (he.symm ▸ (by positivity : 0 ≤ 1/k))
  have ht (z : ℝ) (h : |z| ≤ 1) : 1 + |pm u*c + a*z| ≤ 2 + |c| := by
    have h1 := abs_add_le (pm u*c) (a*z)
    rw [abs_mul,pm_abs,abs_mul,abs_of_nonneg ha] at h1
    linarith [mul_le_mul ha' h (abs_nonneg _) zero_le_one]
  obtain ⟨lo,hi⟩ := curve_diff
    (add_le_add_right (mul_le_mul_of_nonneg_left hxy ha) (pm u*c))
  have g : pm u*c + a*y - (pm u*c + a*x) = a/k := by
    rw [add_sub_add_left_eq_sub,← mul_sub,he]; ring
  rw [g] at lo hi
  have hu := shifted_dir c a x y u
  rw [← hu] at lo hi
  constructor
  · refine le_trans ?_ lo
    calc
      _ = (a/k)/(4*(2+|c|)*(2+|c|)) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left (ht x hx) (by norm_num)) (ht y hy)
          (by positivity) (by positivity))
  · rw [← one_mul |shifted c a u y - shifted c a u x|, ← pm_abs u, ← abs_mul,
      abs_of_nonneg (le_trans (by positivity) lo)]
    rw [pm_abs]; apply hi.trans
    calc
      _ ≤ 1/k/4 := by gcongr
      _ = _ := by ring

end
end BoolLift
#print axioms BoolLift.curve_diff
#print axioms BoolLift.shifted_change
