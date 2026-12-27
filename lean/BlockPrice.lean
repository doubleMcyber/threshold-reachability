import Blocks
import Selectors

namespace BoolLift
open Finset Real
open scoped Classical
noncomputable section

def reciprocal (h l A : ℝ) := 4/h + 20*√l/(√h*√A)

def blockPrice (h l A N : ℝ) := 800*l^2 * (reciprocal h l A * √N)

theorem reciprocal_nn {h l A : ℝ} (hh : 0 < h) : 0 ≤ reciprocal h l A := by
  unfold reciprocal; positivity

theorem reciprocal_bound {h l A L : ℝ} (hh : 0 < h) (hl : 0 < l) (ha : 0 < A)
    (hc : h/2 * min (1/2) (√(A/(100*l*h))) ≤ L) :
    0 < L ∧ 1/L ≤ reciprocal h l A := by
  have h0 : 0 < h/2 * min (1/2) (√(A/(100*l*h))) := by positivity
  refine ⟨h0.trans_le hc, (div_le_div_of_nonneg_left (by norm_num) h0 hc).trans ?_⟩
  unfold reciprocal
  rcases le_total (1/2:ℝ) (√(A/(100*l*h))) with e|e
  · rw [min_eq_left e]
    exact le_add_of_le_of_nonneg (by field_simp; norm_num) (by positivity)
  · rw [min_eq_right e]
    apply le_add_of_nonneg_of_le (by positivity)
    rw [sqrt_div ha.le, sqrt_mul (by positivity : 0 ≤ 100*l),
      sqrt_mul (by norm_num : (0:ℝ) ≤ 100),show √(100:ℝ) = 10 by rw [show (100:ℝ) = 10^2 by norm_num,sqrt_sq (by norm_num)]]
    apply le_of_eq
    field_simp
    rw [sq_sqrt hh.le]
    ring

theorem block_cover {Ω : Type} (μ : Law Ω) (f : Ω → ℝ)
    {h l A L v x : ℝ} {N : ℕ}
    (hh : 0 < h) (hl : 1 ≤ l) (ha : 0 < A) (hv : 0 ≤ v)
    (hc : h/2 * min (1/2) (√(A/(100*l*h))) ≤ L)
    (hi : ∀ t, μ.prob (fun z => Window t v (f z)) ≤ 160/L)
    (hx : x ≤ 4*l^2*(v*√(N:ℝ))) (t : ℝ) :
    μ.prob (fun z => Window t x (f z)) ≤ blockPrice h l A N := by
  have hl' : 0 < l := by linarith
  obtain ⟨hp,he⟩ := reciprocal_bound hh hl' ha hc
  by_cases hn : N = 0
  · subst N
    simp only [Nat.cast_zero,sqrt_zero,mul_zero] at hx
    apply Law.le
    intro z
    rw [flag_no (p := Window t x (f z)) (by unfold Window; intro hz; linarith)]
    unfold blockPrice; simp
  have nn : 1 ≤ √(N:ℝ) := by
    have h1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact (show (1:ℝ) = √1 by simp).trans_le (sqrt_le_sqrt h1)
  let k := ⌊4*l^2*√(N:ℝ)⌋₊ + 1
  have hk1 : 4*l^2*√(N:ℝ) ≤ (k:ℝ) := by
    unfold k; push_cast; exact (Nat.lt_floor_add_one _).le
  have hk2 : (k:ℝ) ≤ 5*l^2*√(N:ℝ) := by
    have le : 1 ≤ l^2 * √(N:ℝ) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl) nn
    unfold k; push_cast
    linarith [Nat.floor_le (show 0 ≤ 4*l^2*√(N:ℝ) by positivity)]
  have hk : x ≤ (k : ℝ)*v :=
    hx.trans (by linarith [mul_le_mul_of_nonneg_right hk1 hv])
  refine (cover_equal μ f hi t x k hk).trans ?_
  calc
    _ = (k:ℝ) * (160*(1/L)) := by ring
    _ ≤ 5*l^2*√(N:ℝ) * (160*reciprocal h l A) :=
      mul_le_mul hk2 (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity)
        (by positivity)
    _ = _ := by unfold blockPrice; ring

theorem price_mean_scalar {h l A r X : ℝ} (hh : 0 < h) (hl : 1 ≤ l)
    (ha : 0 < A) (hr : 0 < r) (h1 : X ≤ 2*h/r) (h2 : X ≤ 2*√h/√r) :
    800*l^2 * (reciprocal h l A * X) ≤
      32000*l^3 * (1/r + 1/(√r*√A)) := by
  have h0 : 0 < l := by linarith
  have he : √l ≤ l := sqrt_le_iff.mpr ⟨h0.le,by nlinarith⟩
  have b1 : (4/h) * X ≤ 40*l*(1/r) := by
    calc
      _ ≤ 4/h * (2*h/r) := by gcongr
      _ = 8 * (1/r) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have b2 : (20*√l/(√h*√A)) * X ≤ 40*l*(1/(√r*√A)) := by
    calc
      _ ≤ (20*√l/(√h*√A)) * (2*√h/√r) := by gcongr
      _ = 40*√l*(1/(√r*√A)) := by field_simp; ring
      _ ≤ _ := by gcongr
  unfold reciprocal
  rw [add_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add b1 b2)
    (by positivity : 0 ≤ 800*l^2)).trans_eq (by ring)

theorem price_mean {Ω : Type} (μ : Law Ω) (N : Ω → ℕ)
    {h l A r : ℝ} (hh : 0 < h) (hl : 1 ≤ l) (ha : 0 < A) (hr : 0 < r)
    (hn : μ.E (fun x => (N x : ℝ)) ≤ 2*h/r) :
    μ.E (fun x => blockPrice h l A (N x)) ≤
      32000*l^3 * (1/r + 1/(√r*√A)) := by
  unfold blockPrice
  rw [μ.mul,μ.mul]
  apply price_mean_scalar hh hl ha hr
  · refine (μ.mono (f := fun x => √(N x : ℝ)) (g := fun x => (N x:ℝ)) ?_).trans hn
    intro x
    by_cases e : N x = 0
    · simp [e]
    have hx : (1:ℝ) ≤ N x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e
    exact sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (by positivity)
    refine (μ.sq_le (fun x => √(N x : ℝ))).trans ?_
    simp only [sq_sqrt (Nat.cast_nonneg _),div_pow,mul_pow,sq_sqrt hh.le,sq_sqrt hr.le]
    exact hn.trans (div_le_div_of_nonneg_right (by linarith) hr.le)

end
end BoolLift
#print axioms BoolLift.block_cover
#print axioms BoolLift.price_mean
