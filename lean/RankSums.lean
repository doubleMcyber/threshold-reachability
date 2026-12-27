import Product

/-! Elementary estimates for zero-based ranks j. Telescoping differences
of square and fourth roots give the two fractional-power sums. -/
namespace BoolLift
open Finset Real
noncomputable section

def fourth (x : ℝ) := √(√x)
theorem fourth_pos {x : ℝ} (h : 0 < x) : 0 < fourth x := by unfold fourth; positivity
theorem fourth_mono : Monotone fourth := fun _ _ h => sqrt_le_sqrt (sqrt_le_sqrt h)
theorem fourth_sq (x : ℝ) : (fourth x)^2 = √x := sq_sqrt (sqrt_nonneg _)
theorem fourth_mul {x : ℝ} (h : 0 ≤ x) : fourth x * (√x * fourth x) = x := by
  rw [← mul_assoc, mul_right_comm, ← sq, fourth_sq, ← sq, sq_sqrt h]

def harmonic (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)
def halfTerm (j : ℕ) : ℝ := 1 / √((j:ℝ)+1)
def quarterTerm (j : ℕ) : ℝ := 1 / (√((j:ℝ)+1) * fourth ((j:ℝ)+1))

theorem harmonic_pow (d : ℕ) :
    (∑ j ∈ range (2^d), harmonic j) ≤ 1 + (d : ℝ) := by
  induction d with
  | zero => simp [harmonic]
  | succ d ih =>
    have aux (n : ℕ) (hn : 0 < n) :
        (∑ j ∈ range n, harmonic (n+j)) ≤ 1 := by
      calc
        _ ≤ ∑ _j ∈ range n, (1:ℝ)/n := by
          apply sum_le_sum
          intro j _
          simp only [harmonic,Nat.cast_add]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (by linarith [Nat.cast_nonneg (α := ℝ) j])
        _ = _ := by
          have h : (n:ℝ) ≠ 0 := by positivity
          rw [sum_const,card_range,nsmul_eq_mul]
          field_simp
    rw [pow_succ,mul_two,sum_range_add,Nat.cast_succ]
    linarith [aux (2^d) (by positivity)]

theorem harmonic_le {d n : ℕ} (h : n ≤ 2^d) :
    (∑ j ∈ range n, harmonic j) ≤ 1 + (d : ℝ) :=
  (sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun _ _ _ => by unfold harmonic; positivity)).trans (harmonic_pow d)

theorem root_step {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y-x ≤ 2*√y*(√y-√x) := by
  nlinarith [sq_nonneg (√y-√x),sq_sqrt hx,sq_sqrt hy]

theorem half_step (j : ℕ) : halfTerm j ≤ 2*(√((j:ℝ)+1)-√(j:ℝ)) := by
  rw [halfTerm,div_le_iff₀ (by positivity)]
  linarith [root_step (Nat.cast_nonneg (α := ℝ) j) (by positivity : 0 ≤ (j:ℝ)+1)]

theorem quarter_step (j : ℕ) :
    quarterTerm j ≤ 4*(fourth ((j:ℝ)+1)-fourth (j:ℝ)) := by
  unfold quarterTerm fourth
  rw [div_le_iff₀ (by positivity)]
  have e := root_step (Nat.cast_nonneg (α := ℝ) j) (by positivity : 0 ≤ (j:ℝ)+1)
  have h := root_step (sqrt_nonneg (j:ℝ)) (sqrt_nonneg ((j:ℝ)+1))
  linarith only [e, mul_le_mul_of_nonneg_left h (sqrt_nonneg ((j:ℝ)+1))]

theorem half_sum (n : ℕ) : (∑ j ∈ range n, halfTerm j) ≤ 2 * √(n:ℝ) := by
  let f (j : ℕ) := √(j:ℝ)
  calc
    _ ≤ ∑ j ∈ range n, 2 * (f (j+1) - f j) :=
      sum_le_sum fun j _ => by simpa only [f,Nat.cast_add,Nat.cast_one] using half_step j
    _ = _ := by rw [← mul_sum,sum_range_sub]; simp [f]

theorem quarter_sum (n : ℕ) : (∑ j ∈ range n, quarterTerm j) ≤ 4 * fourth (n:ℝ) := by
  let f (j : ℕ) := fourth (j:ℝ)
  calc
    _ ≤ ∑ j ∈ range n, 4 * (f (j+1) - f j) :=
      sum_le_sum fun j _ => by simpa only [f,Nat.cast_add,Nat.cast_one] using quarter_step j
    _ = _ := by rw [← mul_sum,sum_range_sub]; simp [f,fourth]

end
end BoolLift
#print axioms BoolLift.harmonic_le
#print axioms BoolLift.half_sum
#print axioms BoolLift.quarter_sum
