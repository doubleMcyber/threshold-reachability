import RankSums

/-! Rank j in Lean is rank h=j+1 in section 3. The profile is an
amplitude. Its square is min(1/4, √(u/h)/Δ). -/
namespace BoolLift
open Finset Real
noncomputable section

def pivotAmp (Δ : ℝ) (u j : ℕ) :=
  min (1/2) (fourth u / (√Δ * fourth ((j:ℝ)+1)))

def pivotPrice (Δ : ℝ) (u j : ℕ) :=
  640 * harmonic j + (320 * √Δ / fourth u) * quarterTerm j

theorem pivot_range (Δ : ℝ) (u j : ℕ) :
    0 ≤ pivotAmp Δ u j ∧ pivotAmp Δ u j ≤ 1/2 := by
  unfold pivotAmp fourth
  exact ⟨by positivity,min_le_left ..⟩

theorem pivot_pos {Δ : ℝ} {u : ℕ} (hd : 0 < Δ) (hu : 0 < u) (j : ℕ) :
    0 < pivotAmp Δ u j := by unfold pivotAmp fourth; positivity

theorem pivot_anti {Δ : ℝ} (hd : 0 < Δ) (u : ℕ) : Antitone (pivotAmp Δ u) := by
  intro i j h
  unfold pivotAmp
  apply min_le_min le_rfl
  apply div_le_div_of_nonneg_left (by unfold fourth; positivity) (by unfold fourth; positivity)
  exact mul_le_mul_of_nonneg_left (fourth_mono (by gcongr)) (sqrt_nonneg Δ)

theorem pivot_sq {Δ : ℝ} (hd : 0 < Δ) (u j : ℕ) :
    (pivotAmp Δ u j)^2 ≤ (√(u:ℝ)/Δ) * halfTerm j := by
  calc
    _ ≤ (fourth u / (√Δ * fourth ((j:ℝ)+1)))^2 :=
      pow_le_pow_left₀ (pivot_range Δ u j).1 (min_le_right ..) _
    _ = _ := by
      rw [div_pow,mul_pow,fourth_sq,fourth_sq,sq_sqrt hd.le,halfTerm]
      ring

theorem pivot_load {Δ : ℝ} (hd : 0 < Δ) (u : ℕ) :
    (∑ j ∈ range u, pivotAmp Δ u j ^ 2) ≤ 2 * u / Δ := by
  calc
    _ ≤ ∑ j ∈ range u, (√(u:ℝ)/Δ) * halfTerm j := sum_le_sum fun j _ => pivot_sq hd u j
    _ ≤ (√(u:ℝ)/Δ) * (2 * √(u:ℝ)) := by rw [← mul_sum]; gcongr; exact half_sum _
    _ = 2 * u / Δ := by
      rw [div_mul_eq_mul_div,← mul_assoc,mul_right_comm,Real.mul_self_sqrt (by positivity)]
      ring

theorem pivot_price_nn (Δ : ℝ) (u j : ℕ) : 0 ≤ pivotPrice Δ u j := by
  unfold pivotPrice harmonic quarterTerm fourth
  positivity

theorem pivot_price_first (Δ : ℝ) (u : ℕ) : 1 ≤ pivotPrice Δ u 0 := by
  unfold pivotPrice
  exact le_add_of_le_of_nonneg (by norm_num [harmonic])
    (by unfold quarterTerm fourth; positivity)

theorem pivot_price_bound {Δ : ℝ} {u j : ℕ} (hd : 0 < Δ)
    (hu : 0 < u) (hj : 0 < j) :
    160 / (j * pivotAmp Δ u j) ≤ pivotPrice Δ u j := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hq : 0 < fourth ((j:ℝ)+1) := fourth_pos (by positivity)
  have hqu : 0 < fourth u := fourth_pos (by positivity)
  have hd' : 0 < √Δ := sqrt_pos.mpr hd
  have h0 : 0 ≤ (320 * √Δ / fourth u) * quarterTerm j := by
    unfold quarterTerm; positivity
  unfold pivotPrice pivotAmp
  rcases le_total (1/2 : ℝ) (fourth u / (√Δ * fourth ((j:ℝ)+1))) with h|h
  · rw [min_eq_left h]
    refine le_add_of_le_of_nonneg ?_ h0
    unfold harmonic
    field_simp
    linarith
  · rw [min_eq_right h]
    refine le_add_of_nonneg_of_le (by unfold harmonic; positivity) ?_
    calc
      _ = (160 * √Δ / fourth u) * (fourth ((j:ℝ)+1) / j) := by field_simp
      _ ≤ (160 * √Δ / fourth u) * (2 * quarterTerm j) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold quarterTerm
        rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),
          fourth_mul (by positivity)]
        linarith
      _ = _ := by ring

theorem pivot_sum {Δ : ℝ} {l u : ℕ}
    (hl : 1 ≤ l) (hd : (l : ℝ) ≤ √Δ) (hu : u ≤ 2^(2*l)) :
    (∑ j ∈ range u, pivotPrice Δ u j) ≤ 3200 * √Δ := by
  by_cases h : u = 0
  · subst u; simp
  have hq : 0 < fourth u := fourth_pos (by positivity)
  have hc : 1 + ((2*l : ℕ):ℝ) ≤ 3 * √Δ := by
    push_cast
    linarith [show (1:ℝ) ≤ l by exact_mod_cast hl]
  unfold pivotPrice
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  calc
    _ ≤ 640 * (3 * √Δ) + (320 * √Δ / fourth u) * (4 * fourth u) :=
      add_le_add (mul_le_mul_of_nonneg_left ((harmonic_le hu).trans hc) (by norm_num))
        (mul_le_mul_of_nonneg_left (quarter_sum u) (by positivity))
    _ = _ := by field_simp; ring

end
end BoolLift

#print axioms BoolLift.pivot_load
#print axioms BoolLift.pivot_price_bound
#print axioms BoolLift.pivot_sum
