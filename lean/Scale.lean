import Estimates
import Optimize
import Mathlib.Data.Nat.Log

/-! Dyadic scale and quantitative hypotheses of (3). -/
namespace BoolLift
noncomputable section
variable {ι : Type}

def radius (l : ℕ) : ℕ := 2^l
def cells (l : ℕ) : ℕ := (radius l)^2
def blockSize : ℕ := 2^21

def InScale (n l : ℕ) : Prop :=
  radius l * blockSize ≤ n ∧ n < radius l * (2 * blockSize)

theorem scale_exists {n L : ℕ} (hn : radius L * blockSize ≤ n) :
    ∃ l ≥ L, InScale n l := by
  have hb : 0 < blockSize := by unfold blockSize; positivity
  have h := (Nat.le_div_iff_mul_le hb).mpr hn
  have ha : 0 < radius L := by unfold radius; positivity
  refine ⟨Nat.log 2 (n/blockSize), Nat.le_log_of_pow_le (by decide) h,
    (Nat.le_div_iff_mul_le hb).mp (Nat.pow_log_le_self _ (ha.trans_le h).ne'),?_⟩
  have u := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2)
    (n/blockSize))
  rw [pow_succ, mul_assoc] at u
  exact u

theorem radius_two {l : ℕ} (hl : 1 ≤ l) : 2 ≤ radius l :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hl

theorem cells_four {l : ℕ} (hl : 1 ≤ l) : 4 ≤ cells l :=
  Nat.pow_le_pow_left (radius_two hl) 2

theorem lg_radius (l : ℕ) : lg (radius l) = (l : ℝ) := by
  simp only [radius, Nat.cast_pow, Nat.cast_ofNat, lg, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2), mul_one]

theorem InScale.radius_le {n l : ℕ} (h : InScale n l) : radius l ≤ n :=
  (Nat.le_mul_of_pos_right _ (by unfold blockSize; positivity)).trans h.1

theorem InScale.le_lg {n l : ℕ} (h : InScale n l) : (l : ℝ) ≤ lg n := by
  rw [← lg_radius]
  exact Real.logb_le_logb_of_le (by norm_num) (by unfold radius; positivity)
    (by exact_mod_cast h.radius_le)

theorem cube_overhead {l : ℕ} (hl : 32 ≤ l) :
    65536 * (l : ℝ)^3 ≤ (radius l : ℝ)^2 := by
  induction l, hl using Nat.le_induction with
  | base => norm_num [radius]
  | succ k hk ih =>
    have h : (32:ℝ) ≤ k := by exact_mod_cast hk
    have a : ((k:ℝ)+1)^3 ≤ 4*(k:ℝ)^3 := by
      calc
        _ ≤ (3/2 * (k:ℝ))^3 := by gcongr; linarith
        _ ≤ _ := by rw [mul_pow]; gcongr; norm_num
    have r : radius (k+1) = radius k * 2 := pow_succ _ _
    rw [r]
    push_cast
    linarith

def delta (B l r : ℝ) := 32 * (l^2 + B/r^2)
def density (K : ℝ) := 1 / (131072*K)

/-- Both smallness assumptions, multiplied by the positive powers of l. -/
structure Small (C : Circuit ι) (l r c : ℝ) : Prop where
  bottom : C.B * l ≤ c * r^3 * Real.sqrt r
  middle : (C.M + C.F * (l + Real.sqrt C.B / r)) * l^2 ≤ c * r^4

theorem density_range {K : ℝ} (hk : 1 ≤ K) :
    0 < density K ∧ density K ≤ 1 ∧ 131072*K*density K = 1 := by
  have k : 0 < K := by linarith
  unfold density
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith), by field_simp⟩

theorem Small.mono {C : Circuit ι} {l r c c' : ℝ} (hr : 0 < r)
    (h : Small C l r c) (hc : c ≤ c') : Small C l r c' where
  bottom := h.bottom.trans (by gcongr)
  middle := h.middle.trans (by gcongr)

theorem Small.names {C : Circuit ι} {l : ℕ} (hl : 1 ≤ l)
    (h : Small C l (radius l) 1) : NameBudget C l := by
  let r : ℝ := radius l
  have le : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hr : 1 < r := by unfold r; exact_mod_cast (show 1 < radius l from radius_two hl)
  have hr0 : 0 < r := by linarith
  have hw : r^4 < r^5 := pow_lt_pow_right₀ hr (by decide)
  have hs : Real.sqrt r ≤ r := Real.sqrt_le_iff.mpr ⟨hr0.le,by nlinarith⟩
  have bn : (C.B : ℝ) < r^5 := by
    apply lt_of_le_of_lt _ hw
    calc
      _ ≤ C.B * (l : ℝ) := le_mul_of_one_le_right (by positivity) le
      _ ≤ 1 * r^3 * Real.sqrt r := h.bottom
      _ ≤ 1 * r^3 * r := by gcongr
      _ = _ := by ring
  have fn : (C.F : ℝ) < r^5 := by
    apply lt_of_le_of_lt _ hw
    have hsum : 1 ≤ (l : ℝ) + Real.sqrt C.B / r :=
      le.trans (le_add_of_nonneg_right (by positivity))
    calc
      _ ≤ C.F * ((l : ℝ) + Real.sqrt C.B / r) :=
        le_mul_of_one_le_right (by positivity) hsum
      _ ≤ C.M + C.F * ((l : ℝ) + Real.sqrt C.B / r) := by simp
      _ ≤ (C.M + C.F * ((l : ℝ) + Real.sqrt C.B / r)) * (l : ℝ)^2 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ le)
      _ ≤ 1 * r^4 := h.middle
      _ = _ := one_mul _
  have he : (2:ℕ)^(5*l) = radius l ^ 5 := by rw [mul_comm 5 l,pow_mul]; rfl
  unfold r at bn fn
  constructor <;> rw [he]
  · exact Nat.succ_le_of_lt (by exact_mod_cast bn : C.B < (radius l)^5)
  · exact Nat.succ_le_of_lt (by exact_mod_cast fn : C.F < (radius l)^5)

end
end BoolLift
#print axioms BoolLift.scale_exists
#print axioms BoolLift.cube_overhead
#print axioms BoolLift.Small.names
