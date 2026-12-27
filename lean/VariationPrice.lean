import Prefix
import RankSums

namespace BoolLift
open Finset Real
noncomputable section

def tailPrice (l j : ℕ) := flag (j < headSize l) + 64 * halfTerm j

theorem tailPrice_nn (l j : ℕ) : 0 ≤ tailPrice l j :=
  add_nonneg (flag_nn _) (by unfold halfTerm; positivity)

theorem tailPrice_sum (l u : ℕ) :
    ∑ j ∈ range u, tailPrice l j ≤ (headSize l : ℝ) + 128 * √(u:ℝ) := by
  unfold tailPrice
  rw [sum_add_distrib,sum_flag,← mul_sum]
  apply add_le_add
  · apply Nat.cast_le.mpr
    exact (card_le_card (show (range u).filter (fun i => i < headSize l) ⊆ range (headSize l)
      from fun i hi => mem_range.mpr (mem_filter.mp hi).2)).trans_eq (card_range _)
  · linarith [half_sum u]

theorem price_vs_reads {u r h : ℝ} (hu : 0 ≤ u) (hr : 1 ≤ r) (hh : h ≤ √r) :
    min (1/r) (u/r^2) * (h + 128 * √u) + u*(2/r^8) ≤ 131 * u / (r * √r) := by
  have hr0 : 0 < r := by linarith
  have hsr : 0 < √r := sqrt_pos.mpr hr0
  have hsr' : √r ≤ r := sqrt_le_iff.mpr ⟨hr0.le,by nlinarith⟩
  let p := min (1/r) (u/r^2)
  have hp : 0 ≤ p := by unfold p; positivity
  have h1 : p * h ≤ u / (r * √r) := by
    calc
      _ ≤ p * √r := by gcongr
      _ ≤ (u / r^2) * √r := mul_le_mul_of_nonneg_right (min_le_right ..) hsr.le
      _ = _ := by field_simp; rw [sq_sqrt hr0.le]
  have h2 : p * √u ≤ u / (r * √r) := by
    rcases le_total u r with h|h
    · calc
        _ ≤ u/r^2 * √r :=
          mul_le_mul (min_le_right ..) (sqrt_le_sqrt h) (sqrt_nonneg _) (by positivity)
        _ = _ := by field_simp; rw [sq_sqrt hr0.le]
    · calc
        _ ≤ 1/r * √u := mul_le_mul_of_nonneg_right (min_le_left ..) (sqrt_nonneg _)
        _ ≤ _ := by
          have h' := mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg u)
          rw [mul_self_sqrt hu] at h'
          field_simp
          exact h'
  have h3 : u*(2/r^8) ≤ 2*(u/(r*√r)) := by
    have ht : r*√r ≤ r^8 := by
      calc
        _ ≤ r*r := by gcongr
        _ = r^2 := by ring
        _ ≤ _ := pow_le_pow_right₀ hr (by decide)
    rw [show u*(2/r^8) = 2*(u/r^8) by ring]
    gcongr
  change p * _ + _ ≤ _
  rw [show 131*u/(r*√r) = 131*(u/(r*√r)) by ring]
  linarith

end
end BoolLift
#print axioms BoolLift.tailPrice_sum
#print axioms BoolLift.price_vs_reads
