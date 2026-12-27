import Scale
import RankSums

/-! An integral comparison scale for early and late levels. -/
namespace BoolLift
open Real
noncomputable section

def grain (l : ℕ) := radius (l / 32)
def Big (l : ℕ) : Prop := 32768 ≤ l

theorem radius_pos (l : ℕ) : 0 < radius l := by unfold radius; positivity
theorem grain_pos (l : ℕ) : 0 < grain l := radius_pos _
theorem grain_pow (l a : ℕ) : grain l ^ a = 2^((l/32)*a) := (pow_mul ..).symm

theorem grain_radius (l : ℕ) : grain l ^ 32 ≤ radius l := by
  rw [grain_pow]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

theorem grain_fourth (l : ℕ) : (grain l : ℝ)^8 ≤ fourth (radius l) := by
  have h : (grain l : ℝ)^32 ≤ radius l := by exact_mod_cast grain_radius l
  unfold fourth
  apply le_sqrt_of_sq_le
  apply le_sqrt_of_sq_le
  rw [← pow_mul, ← pow_mul]
  exact h

private theorem poly_le {j : ℕ} (hj : 1024 ≤ j) :
    (2:ℝ)^100 * (64*(j:ℝ))^16 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [show 64 * ((1024:ℕ) : ℝ) = 2^16 by norm_num, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  | succ j hj ih =>
    have h : (1024:ℝ) ≤ j := by exact_mod_cast hj
    push_cast
    rw [pow_succ (2:ℝ) j]
    calc
      _ ≤ (2:ℝ)^100 * (64*j*(33/32:ℝ))^16 := by gcongr (2:ℝ)^100 * (?_)^16; linarith
      _ ≤ (2:ℝ)^100 * (64*(j:ℝ))^16 * 2 := by
        rw [mul_pow,← mul_assoc]
        gcongr
        norm_num
      _ ≤ _ := by gcongr

theorem Big.large {l : ℕ} (hl : Big l) : 64 ≤ l := by unfold Big at hl; omega
theorem Big.one {l : ℕ} (hl : Big l) : 1 ≤ l := by have := hl.large; omega
theorem Big.l_one {l : ℕ} (hl : Big l) : (1:ℝ) ≤ l := by exact_mod_cast hl.one
theorem Big.r_one {l : ℕ} (hl : Big l) : (1:ℝ) ≤ radius l := by
  exact_mod_cast (show 1 ≤ radius l from (radius_two hl.one).trans' (by decide))

theorem Big.grain_budget {l : ℕ} (hl : Big l) :
    (2:ℝ)^100 * (l:ℝ)^16 ≤ grain l := by
  unfold Big at hl
  have h : l ≤ 64 * (l / 32) := by omega
  have h' : (l:ℝ) ≤ 64 * ((l/32 : ℕ) : ℝ) := by exact_mod_cast h
  rw [grain,radius,Nat.cast_pow,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h' 16)
    (by positivity)).trans (poly_le (by omega))

theorem Big.cover {l p : ℕ} (hl : Big l) {c : ℝ} (hc : c ≤ 2^100) (hp : p ≤ 16) :
    c * (l:ℝ)^p ≤ grain l :=
  le_trans (b := (2:ℝ)^100 * (l:ℝ)^16)
    (mul_le_mul hc (pow_le_pow_right₀ hl.l_one hp) (by positivity) (by positivity))
    hl.grain_budget

theorem grain_le (l : ℕ) : grain l ≤ radius l :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self _ _)

theorem Big.sq_le {l : ℕ} (hl : Big l) : (l:ℝ)^2 ≤ radius l := by
  have := hl.cover (show (1:ℝ) ≤ 2^100 by norm_num) (by decide : 2 ≤ 16)
  rw [one_mul] at this
  exact this.trans (by exact_mod_cast grain_le l)

theorem Big.delta_bound {l : ℕ} (hl : Big l) {B : ℝ}
    (hb : B * l ≤ 1 * (radius l : ℝ)^3 * √(radius l)) (hb0 : 0 ≤ B) :
    delta B l (radius l) ≤ 64 * (radius l : ℝ) * √(radius l) := by
  let r : ℝ := radius l
  have hr : 1 ≤ r := hl.r_one
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have h1 : B/r^2 ≤ r*√r := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ B*l := le_mul_of_one_le_right hb0 hl.l_one
      _ ≤ 1*r^3*√r := hb
      _ = _ := by ring
  have h2 : (l:ℝ)^2 ≤ r*√r :=
    hl.sq_le.trans (le_mul_of_one_le_right hr'.le (one_le_sqrt.mpr hr))
  change 32 * ((l:ℝ)^2 + B/r^2) ≤ 64 * r * √r
  linarith

end
end BoolLift
#print axioms BoolLift.Big.grain_budget
#print axioms BoolLift.Big.delta_bound
