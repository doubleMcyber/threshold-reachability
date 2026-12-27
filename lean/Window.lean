import Coins

/-! A two-tail test controls the probability of a half-open interval of
length v. Endpoint conventions agree with accepting score zero. -/
namespace BoolLift
open Finset Real
open scoped Classical
noncomputable section

def Window (t v z : ℝ) := t ≤ z ∧ z < t + v
def tails (t v z : ℝ) := flag (t ≤ z) + flag (t + v ≤ z)
theorem tails_bounds (t v z : ℝ) : 0 ≤ tails t v z ∧ tails t v z ≤ 2 :=
  ⟨add_nonneg (flag_nn _) (flag_nn _),by
    unfold tails; linarith [flag_le (t ≤ z), flag_le (t+v ≤ z)]⟩

theorem tails_mono (t v : ℝ) : Monotone (tails t v) :=
  fun _ _ h => add_le_add (flag_imp fun h' => h'.trans h) (flag_imp fun h' => h'.trans h)

theorem tails_jump {t v lo hi z : ℝ} (hlo : lo ≤ z) (hhi : z ≤ hi)
    (he : z = lo ∨ z = hi) (h : v ≤ hi - lo) :
    flag (Window t v z) ≤ tails t v hi - tails t v lo := by
  by_cases hw : Window t v z
  · rw [flag_yes hw]
    obtain ⟨h1,h2⟩ := hw
    have a : t ≤ hi := h1.trans hhi
    have b : ¬t+v ≤ lo := by linarith
    unfold tails
    rw [flag_yes a, flag_no b]
    rcases he with e | e
    · rw [flag_yes (show t+v ≤ hi by linarith)]
      linarith [flag_le (t ≤ lo)]
    · rw [flag_no (show ¬t ≤ lo by linarith)]
      linarith [flag_nn (t+v ≤ hi)]
  · rw [flag_no hw]
    exact sub_nonneg.mpr (tails_mono _ _ (hlo.trans hhi))

variable {I : Type}
def upBit (a : I → ℝ) (i : I) := decide (0 ≤ a i)

variable [Fintype I]
def linear (a : I → ℝ) (x : Bits I) : ℝ := ∑ i, a i * bit (x i)
def test (a : I → ℝ) (t v : ℝ) (x : Bits I) := tails t v (linear a x)
def band (a : I → ℝ) (t v : ℝ) (x : Bits I) := Window t v (linear a x)

variable [DecidableEq I]
theorem linear_update (a : I → ℝ) (x : Bits I) (i : I) (b : Bool) :
    linear a (Function.update x i b) = a i * bit b +
      ∑ j ∈ univ.erase i, a j * bit (x j) := by
  rw [linear, ← add_sum_erase _ _ (mem_univ i), Function.update_self]
  exact congrArg (a i * bit b + ·) (sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (mem_erase.mp hj).1])

theorem linear_gap (a : I → ℝ) (x : Bits I) (i : I) :
    linear a (Function.update x i (upBit a i)) -
      linear a (Function.update x i (!upBit a i)) = |a i| := by
  rw [linear_update,linear_update]
  by_cases h : 0 ≤ a i
  · simp [upBit,h,abs_of_nonneg h]
  · simp [upBit,h,abs_of_neg (lt_of_not_ge h)]

theorem test_mono (a : I → ℝ) (t v : ℝ) (i : I) (x : Bits I) :
    0 ≤ changeAt (upBit a) (test a t v) i x := by
  apply sub_nonneg.mpr
  apply tails_mono
  apply sub_nonneg.mp
  rw [linear_gap]
  exact abs_nonneg _

theorem band_le_gap (a : I → ℝ) (t v : ℝ) (i : I) (h : v ≤ |a i|) (x : Bits I) :
    flag (band a t v x) ≤ changeAt (upBit a) (test a t v) i x := by
  have e : linear a x = linear a (Function.update x i (!upBit a i)) ∨
      linear a x = linear a (Function.update x i (upBit a i)) := by
    have hb : x i = !upBit a i ∨ x i = upBit a i := by
      cases x i <;> cases upBit a i <;> decide
    rcases hb with hb | hb
    · left; rw [← hb,Function.update_eq_self]
    · right; rw [← hb,Function.update_eq_self]
  have hl := sub_nonneg.mp ((abs_nonneg (a i)).trans_eq (linear_gap a x i).symm)
  exact tails_jump (e.elim (fun eq => le_of_eq eq.symm) (fun eq => hl.trans_eq eq.symm))
    (e.elim (fun eq => eq.trans_le hl) le_of_eq) e (h.trans_eq (linear_gap a x i).symm)

/-- A conditional anti-concentration bound for arbitrary independent
biases in [1/4,3/4]. This proof uses covariance, not an antichain estimate. -/
theorem band_coins {p : I → ℝ} (hp : ∀ i, Central (p i)) (a : I → ℝ) (t v : ℝ)
    (s : Finset I) (hs : s.Nonempty) (ha : ∀ i ∈ s, v ≤ |a i|) :
    (coins p).prob (band a t v) ≤ 16 / √(s.card : ℝ) := by
  let μ := coins p
  let T := test a t v
  let u := upBit a
  let Z (x : Bits I) := ∑ i ∈ s, fluct (u i) (p i) (x i)
  have hT : μ.E (fun x => (T x)^2) ≤ 4 := by
    apply μ.le
    intro x
    have e : 0 ≤ T x ∧ T x ≤ 2 := tails_bounds .. 
    nlinarith
  have hZ : μ.E (fun x => (Z x)^2) ≤ (s.card : ℝ) :=
    coins_fluct_variance u (fun i => (hp i).valid) s
  have hC : μ.E (fun x => T x * Z x) ≤ 2 * √(s.card : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (s.card : ℝ))]
    exact (μ.cauchy T Z).trans (mul_le_mul (by norm_num; exact hT) hZ (μ.nn fun _ => sq_nonneg _) (by norm_num))
  have hP (i : I) (hi : i ∈ s) :
      μ.prob (band a t v) / 8 ≤ μ.E (fun x => T x * fluct (u i) (p i) (x i)) := by
    have hv : 1/8 ≤ p i * (1-p i) := by
      obtain ⟨h1,h2⟩ := hp i
      nlinarith
    rw [show μ = coins p from rfl, coins_cov u i (hp i).valid T, div_eq_inv_mul]
    exact mul_le_mul (by norm_num at hv ⊢; exact hv)
      (μ.mono (band_le_gap a t v i (ha i hi))) (μ.prob_nn _) (by linarith)
  have hb : s.card * (μ.prob (band a t v)/8) ≤ 2 * √(s.card : ℝ) := by
    refine le_trans ?_ hC
    unfold Z
    simp only [mul_sum]
    rw [μ.sum s (fun i x => T x * fluct (u i) (p i) (x i)), ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hP
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  apply (le_div_iff₀ (sqrt_pos.mpr hn)).mpr
  apply le_of_mul_le_mul_right _ (sqrt_pos.mpr hn)
  rw [mul_assoc,Real.mul_self_sqrt hn.le]
  change μ.prob (band a t v) * s.card ≤ _
  linarith

end
end BoolLift
#print axioms BoolLift.tails_jump
#print axioms BoolLift.band_le_gap
#print axioms BoolLift.band_coins
