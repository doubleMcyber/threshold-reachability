import ShiftCurve

namespace BoolLift
open Finset Real
open scoped Classical
noncomputable section

def mesh (k j : ℕ) : ℝ := ((j : ℝ) - ((k : ℝ)-1)/2) / k

theorem mesh_step (k j : ℕ) : mesh k (j+1) - mesh k j = 1/(k:ℝ) := by
  unfold mesh; push_cast; ring

theorem mesh_le {k j : ℕ} (hk : 0 < k) (hj : j ≤ k) : |mesh k j| ≤ 1 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hj' : (j:ℝ) ≤ k := by exact_mod_cast hj
  have hp : 0 < (k:ℝ) := by positivity
  unfold mesh
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]

theorem mesh_rev {k : ℕ} (j : Fin k) : mesh k j.rev.val = -mesh k j.val := by
  rw [mesh,Fin.val_rev, Nat.cast_sub (by omega),mesh]
  push_cast; ring

theorem mesh_center (k : ℕ) [NeZero k] :
    (Law.uniform (Fin k)).E (fun j => mesh k j.val) = 0 := by
  have e := Fintype.sum_equiv (Fin.revPerm (n := k))
    (fun j => -mesh k j.val) (fun j => mesh k j.val)
    (fun j => (mesh_rev j).symm)
  rw [sum_neg_distrib] at e
  have h : (∑ j : Fin k, mesh k j.val) = 0 := by linarith
  rw [Law.uniform_E,h,zero_div]

variable {I : Type} [Fintype I] [DecidableEq I]

def pathBias (a c d : I → ℝ) (k j : ℕ) (i : I) :=
  shifted (c i) (d i) (upBit a i) (mesh k j)

def slope (s : Finset I) (c d : I → ℝ) := ∑ i ∈ s, d i / (2+|c i|)^2
def energy (s : Finset I) (c d : I → ℝ) := ∑ i ∈ s, d i * (2+|c i|)^2

omit [Fintype I] [DecidableEq I] in
theorem energy_bound (s : Finset I) (c d : I → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (∑ i ∈ s, d i)^2 ≤ slope s c d * energy s c d := by
  have h := weighted_cauchy s d (fun i => (2 + |c i|)⁻¹) (fun i => 2 + |c i|) hd
  have hne (i) : 2+|c i| ≠ 0 := by positivity
  simpa only [inv_mul_cancel₀ (hne _), mul_one,inv_pow,← div_eq_mul_inv,slope,energy] using h

theorem mesh_increment {k j : ℕ} (hk : 0 < k) (hn : 2 * Fintype.card I ≤ k) (hj : j < k)
    (a c d : I → ℝ) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) (t v : ℝ)
    (s : Finset I) (ha : ∀ i ∈ s, v ≤ |a i|) :
    slope s c d * (coins (pathBias a c d k j)).prob (band a t v) ≤
    8*k*((coins (pathBias a c d k (j+1))).E (test a t v) -
      (coins (pathBias a c d k j)).E (test a t v)) := by
  let p := pathBias a c d k j
  let q := pathBias a c d k (j+1)
  have hk' : (0:ℝ) < k := by positivity
  have e (i) : d i/(2+|c i|)^2 / (4*k) ≤ pm (upBit a i)*(q i-p i) ∧
      |q i-p i| ≤ 1/(4*k) :=
    shifted_change hk' (hd i).1 (hd i).2 (mesh_le hk hj.le) (mesh_le hk hj)
      (mesh_step k j) (c i) (upBit a i)
  have hstep := coins_step (by exact_mod_cast hk : (1:ℝ) ≤ k) (I := I)
    (by exact_mod_cast hn) (p := p) (q := q) (fun _ => curve_range _) (fun _ => curve_range _)
    (fun i => (e i).2) a t v (fun i =>
      le_trans (by have := (hd i).1; positivity) (e i).1) s ha
  have hl : slope s c d / (4*k) ≤ ∑ i ∈ s, pm (upBit a i)*(q i-p i) := by
    rw [slope,div_eq_mul_inv,sum_mul]
    exact sum_le_sum fun i _ => by rw [← div_eq_mul_inv]; exact (e i).1
  calc
    _ = 8*k*((slope s c d / (4*k))*((1/2)*(coins p).prob (band a t v))) := by
      change slope s c d * (coins p).prob (band a t v) = _
      field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hl (mul_nonneg (by norm_num) (Law.prob_nn _ _))).trans hstep)
      (by positivity)

/-- Sum consecutive increments. The two tails together range from 0 to 2. -/
theorem mesh_telescope (k : ℕ) [NeZero k] (hn : 2 * Fintype.card I ≤ k)
    (a c d : I → ℝ) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) (t v : ℝ)
    (s : Finset I) (ha : ∀ i ∈ s, v ≤ |a i|) :
    slope s c d * (Law.uniform (Fin k)).E
      (fun j => (coins (pathBias a c d k j.val)).prob (band a t v)) ≤ 16 := by
  let F j := (coins (pathBias a c d k j)).E (test a t v)
  let P j := (coins (pathBias a c d k j)).prob (band a t v)
  have hk : 0 < k := NeZero.pos k
  have h1 : F k ≤ 2 := Law.le _ fun _ => (tails_bounds ..).2
  have h2 : 0 ≤ F 0 := Law.nn _ fun _ => (tails_bounds ..).1
  have he : (∑ j ∈ range k, slope s c d * P j) ≤
      ∑ j ∈ range k, 8*(k:ℝ)*(F (j+1) - F j) :=
    sum_le_sum fun j hj => mesh_increment hk hn (mem_range.mp hj) a c d hd t v s ha
  rw [← mul_sum,← mul_sum,sum_range_sub] at he
  rw [Law.uniform_E,Fin.sum_univ_eq_sum_range P, Fintype.card_fin,← mul_div_assoc,
    div_le_iff₀ (by positivity : 0 < (k:ℝ))]
  exact he.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) k])

theorem mesh_interval (k : ℕ) [NeZero k] (hn : 2 * Fintype.card I ≤ k)
    (a c d : I → ℝ) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) (t v : ℝ)
    (s : Finset I) (ha : ∀ i ∈ s, v ≤ |a i|) :
    (∑ i ∈ s, d i)^2 * (Law.uniform (Fin k)).E
      (fun j => (coins (pathBias a c d k j.val)).prob (band a t v)) ≤ 16 * energy s c d := by
  have h : 0 ≤ energy s c d := sum_nonneg fun i _ =>
    mul_nonneg (hd i).1 (sq_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_right (energy_bound s c d fun i => (hd i).1)
    (Law.nn _ fun _ => Law.prob_nn _ _)) ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mesh_telescope k hn a c d hd t v s ha) h

end
end BoolLift
#print axioms BoolLift.mesh_center
#print axioms BoolLift.mesh_telescope
#print axioms BoolLift.mesh_interval
