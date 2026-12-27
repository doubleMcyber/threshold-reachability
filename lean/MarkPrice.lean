import Coarse
import Marked

/-! Price and failure probability of the full pivot-sensitive list. -/
namespace BoolLift
noncomputable section
open Finset Real
open scoped Classical

def Fits {G : Type} (l : ℕ) (H : Finset G) : Prop := H.card * grain l ^ 6 ≤ radius l

theorem Fits.real {l : ℕ} {G : Type} {H : Finset G} (h : Fits l H) :
    (H.card : ℝ) * (grain l : ℝ)^6 ≤ radius l := by exact_mod_cast (show _ ≤ _ from h)

namespace Layout

theorem mark_price {r l Δ : ℝ} (hr : 1 ≤ r) (hd : 0 < Δ)
    (hs : Δ ≤ 64 * r * √r) :
    Δ * (4 * nearRate l r (r^2/Δ)) ≤ 230400000 * l^4 * r / fourth r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp := fourth_pos hr0
  have hsr : 0 < √r := by positivity
  have hfr : 1 ≤ fourth r := one_le_sqrt.mpr (one_le_sqrt.mpr hr)
  have h : √Δ ≤ 8 * √r * fourth r := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,mul_pow,fourth_sq,sq_sqrt hr0.le]
    norm_num
    exact hs
  have h1 : 1/r + 1/(√r*√(r^2/Δ)) ≤ 9*fourth r/r := by
    rw [sqrt_div (by positivity),sqrt_sq hr0.le]
    calc
      _ ≤ fourth r/r + 8 * fourth r/r := by
        apply add_le_add (by gcongr)
        calc
          _ = √Δ / (√r*r) := by field_simp
          _ ≤ (8 * √r * fourth r) / (√r*r) := by gcongr
          _ = _ := by field_simp
      _ = _ := by ring
  unfold nearRate
  calc
    _ ≤ (64 * r * √r) * (4 * (100000 * l^4 * (9 * fourth r / r))) := by gcongr
    _ = 230400000 * l^4 * (√r * fourth r) := by field_simp; ring
    _ = _ := by rw [eq_div_iff hp.ne']; rw [mul_assoc, mul_comm (√r * fourth r), fourth_mul hr0.le]

theorem mark_rate {l : ℕ} (hl : Big l) {Δ : ℝ} (hd : 0 < Δ)
    (hs : Δ ≤ 64 * (radius l : ℝ) * √(radius l)) :
    Δ * (4 * nearRate l (radius l) ((radius l:ℝ)^2/Δ)) ≤
      (radius l : ℝ) / (grain l : ℝ)^6 * (1/1024) := by
  have g : (1:ℝ) ≤ grain l := by exact_mod_cast (show 1 ≤ grain l from grain_pos l)
  have g0 : (0:ℝ) < grain l := zero_lt_one.trans_le g
  have h : 235929600000 * (l:ℝ)^4 * (grain l : ℝ)^6 ≤ fourth (radius l) := by
    calc
      _ ≤ (grain l:ℝ) * (grain l:ℝ)^6 := by
        exact mul_le_mul_of_nonneg_right (hl.cover (by norm_num) (by decide)) (by positivity)
      _ = (grain l:ℝ)^7 := by ring
      _ ≤ (grain l:ℝ)^8 := pow_le_pow_right₀ g (by decide)
      _ ≤ _ := grain_fourth l
  have hr : (0:ℝ) < radius l := by exact_mod_cast radius_pos l
  refine (mark_price hl.r_one hd hs).trans ?_
  have := fourth_pos hr
  field_simp
  linarith

theorem list_failure {l : ℕ} (hl : Big l) {Δ : ℝ} (hd : 0 < Δ)
    (hs : Δ ≤ 64 * (radius l : ℝ) * √(radius l))
    {G Ω : Type} (μ : Law Ω) (H : Ω → Finset G)
    (he : μ.E (fun w => ((H w).card : ℝ)) ≤
      Δ * (4 * nearRate l (radius l) ((radius l:ℝ)^2/Δ))) :
    μ.prob (fun w => ¬ Fits l (H w)) ≤ 1/1024 := by
  have hg : (0:ℝ) < grain l := by exact_mod_cast grain_pos l
  have hr : (0:ℝ) < radius l := by exact_mod_cast radius_pos l
  apply le_of_mul_le_mul_left _ (show 0 < (radius l : ℝ) / (grain l:ℝ)^6 by positivity)
  refine le_trans (μ.markov (fun w => Nat.cast_nonneg (H w).card) ?_) (he.trans (mark_rate hl hd hs))
  intro w hw
  apply (div_le_iff₀ (by positivity)).mpr
  have h : radius l ≤ (H w).card * grain l ^ 6 := le_of_not_ge hw
  exact_mod_cast h

end Layout
end
end BoolLift
#print axioms BoolLift.Layout.list_failure
