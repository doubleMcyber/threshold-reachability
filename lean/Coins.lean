import Product

/-! Independent biased Boolean coordinates. Probabilities are clipped only
to make the law total. Every use of its explicit formula proves the range. -/
namespace BoolLift
open Finset
open scoped Classical
noncomputable section

def pm (b : Bool) : ℝ := if b then 1 else -1
@[simp] theorem pm_true : pm true = 1 := rfl
@[simp] theorem pm_false : pm false = -1 := rfl
@[simp] theorem pm_sq (b : Bool) : pm b ^ 2 = 1 := by cases b <;> norm_num
@[simp] theorem pm_abs (b : Bool) : |pm b| = 1 := by cases b <;> norm_num

def clip (p : ℝ) := max 0 (min p 1)

def coin (p : ℝ) : Law Bool :=
  Law.ofWeights univ (fun b => if b then clip p else 1-clip p)
    (by intro b _; cases b <;> simp [clip]) (by simp)

def Valid (p : ℝ) := 0 ≤ p ∧ p ≤ 1
def Central (p : ℝ) := 1/4 ≤ p ∧ p ≤ 3/4

theorem Central.valid {p : ℝ} (h : Central p) : Valid p := by
  unfold Central at h
  constructor <;> linarith

theorem coin_E {p : ℝ} (hp : Valid p) (f : Bool → ℝ) :
    (coin p).E f = p * f true + (1-p) * f false := by
  have e : clip p = p := by simp [clip,hp.1,hp.2]
  change (∑ b : Bool, (if b then clip p else 1-clip p) * f b) = _
  simp [e]

theorem coin_mass {p : ℝ} (hp : Valid p) (b : Bool) :
    (coin p).mass b = if b then p else 1-p := by
  cases b <;> simp [Law.mass,Law.prob,coin_E hp,flag]

theorem coin_bit {p : ℝ} (hp : Valid p) : (coin p).E bit = p := by
  simp [coin_E hp]

theorem coin_fair : coin (1/2) = Law.uniform Bool := by
  apply Law.ext
  intro f
  rw [coin_E (by norm_num [Valid]),Law.uniform_E,Fintype.sum_bool,Fintype.card_bool]
  push_cast
  ring

variable {I : Type} [DecidableEq I]

def changeAt (up : I → Bool) (f : Bits I → ℝ) (i : I) (x : Bits I) :=
  f (Function.update x i (up i)) - f (Function.update x i (!up i))

def fluct (up : Bool) (p : ℝ) (b : Bool) := pm up * (bit b - p)

theorem fluct_mean (up : Bool) {p : ℝ} (hp : Valid p) :
    (coin p).E (fluct up p) = 0 := by
  simp [coin_E hp,fluct]; ring

theorem fluct_second (up : Bool) {p : ℝ} (hp : Valid p) :
    (coin p).E (fun b => (fluct up p b)^2) ≤ 1 := by
  apply Law.le
  intro b
  rw [fluct, mul_pow, pm_sq, one_mul]
  obtain ⟨h1,h2⟩ := hp
  cases b <;> simp only [bit_true,bit_false] <;> nlinarith

variable [Fintype I]
def coins (p : I → ℝ) : Law (Bits I) := Law.pi fun i => coin (p i)

theorem coins_E_update {p q : I → ℝ} (i : I) (h : ∀ j, j ≠ i → p j = q j)
    (hq : Valid (q i)) (f : Bits I → ℝ) :
    (coins q).E f = (coins p).E (fun x =>
      q i * f (Function.update x i true) + (1-q i) * f (Function.update x i false)) := by
  rw [coins,Law.replace_E (fun j => coin (p j)) _ i
    (fun j hj => congrArg coin (h j hj)) f]
  simp only [coin_E hq,coins]

theorem coins_diff {p q : I → ℝ} (up : I → Bool) (i : I)
    (h : ∀ j, j ≠ i → p j = q j) (hp : Valid (p i)) (hq : Valid (q i))
    (f : Bits I → ℝ) :
    (coins q).E f - (coins p).E f =
      (pm (up i) * (q i - p i)) * (coins p).E (changeAt up f i) := by
  have he := coins_E_update (p := p) i (fun _ _ => rfl) hp f
  conv_lhs =>
    lhs; rw [coins_E_update i h hq f]
  conv_lhs => rhs; rw [he]
  rw [← Law.sub, ← Law.mul]
  apply Law.congr
  intro x
  unfold changeAt
  cases up i <;> simp only [pm_true,pm_false,Bool.not_true,Bool.not_false] <;> ring

/-- The covariance with an oriented bit equals its variance times the
mean increase upon forcing it upwards. -/
theorem coins_cov {p : I → ℝ} (up : I → Bool) (i : I)
    (hp : Valid (p i)) (f : Bits I → ℝ) :
    (coins p).E (fun x => f x * fluct (up i) (p i) (x i)) =
    (p i * (1-p i)) * (coins p).E (changeAt up f i) := by
  rw [coins_E_update (p := p) i (fun _ _ => rfl) hp, ← Law.mul]
  apply Law.congr
  intro x
  unfold changeAt fluct
  cases up i <;> simp only [pm_true,pm_false,Bool.not_true,Bool.not_false,
    Function.update_self,bit_true,bit_false] <;> ring

theorem coins_fluct_variance {p : I → ℝ} (up : I → Bool)
    (hp : ∀ i, Valid (p i)) (s : Finset I) :
    (coins p).E (fun x => (∑ i ∈ s, fluct (up i) (p i) (x i))^2) ≤ (s.card : ℝ) := by
  rw [coins, Law.pi_second _ s (fun i => fluct (up i) (p i))
    (fun i _ => fluct_mean _ (hp i))]
  exact (sum_le_sum (fun i _ => fluct_second (up i) (hp i))).trans_eq (by simp)

end
end BoolLift
#print axioms BoolLift.coins_diff
#print axioms BoolLift.coins_cov
#print axioms BoolLift.coins_fluct_variance
