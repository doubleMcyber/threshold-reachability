import Window

/-! Finite differences in place of differentiation of a product law.
Choose a mesh with at least twice as many steps as coordinates. Every
hybrid law at one step dominates half the starting law. -/
namespace BoolLift
open Finset Real
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem coin_close {k p q : ℝ} (hk : 1 ≤ k) (hp : Central p) (hq : Central q)
    (hd : |q-p| ≤ 1/(4*k)) (b : Bool) :
    (1-1/k) * (coin p).mass b ≤ (coin q).mass b := by
  rw [coin_mass hp.valid, coin_mass hq.valid]
  have hk0 : 0 < k := by linarith
  obtain ⟨h1,h2⟩ := abs_le.mp hd
  have t : 1/(4*k) = 1/k * (1/4) := by ring
  have p1 := mul_le_mul_of_nonneg_left hp.1 (by positivity : 0 ≤ 1/k)
  have p2 := mul_le_mul_of_nonneg_left hp.2 (by positivity : 0 ≤ 1/k)
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith

omit [Fintype I] in
theorem prod_compare {s : Finset I} {f g : I → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact mul_le_mul (h i) ih (prod_nonneg fun j _ => hf j) ((hf i).trans (h i))

theorem coins_dominate {k : ℝ} (hk : 1 ≤ k) (hn : 2 * (Fintype.card I : ℝ) ≤ k)
    {p q : I → ℝ} (hp : ∀ i, Central (p i)) (hq : ∀ i, Central (q i))
    (hd : ∀ i, |q i-p i| ≤ 1/(4*k)) (x : Bits I) :
    (1/2) * (coins p).mass x ≤ (coins q).mass x := by
  have hk0 : 0 < k := by linarith
  have h1 : 1/k ≤ 1 := (div_le_iff₀ hk0).mpr (by linarith)
  have h2 : (Fintype.card I : ℝ)/k ≤ 1/2 := (div_le_iff₀ hk0).mpr (by linarith)
  have h3 : (1:ℝ)/2 ≤ (1-1/k)^(Fintype.card I) := by
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith) _)
    rw [mul_neg, ← mul_div_assoc, mul_one]; linarith
  rw [coins, coins, Law.pi_mass, Law.pi_mass]
  calc
    _ ≤ (1-1/k)^(Fintype.card I) * ∏ i, (coin (p i)).mass (x i) :=
      mul_le_mul_of_nonneg_right h3 (prod_nonneg fun i _ => Law.mass_nn _ _)
    _ = ∏ i, (1-1/k) * (coin (p i)).mass (x i) := by rw [prod_mul_distrib,prod_const,card_univ]
    _ ≤ _ := prod_compare (fun i => mul_nonneg (by linarith) (Law.mass_nn _ _))
      (fun i => coin_close hk (hp i) (hq i) (hd i) _)

theorem coins_dominate_E {k : ℝ} (hk : 1 ≤ k) (hn : 2 * (Fintype.card I : ℝ) ≤ k)
    {p q : I → ℝ} (hp : ∀ i, Central (p i)) (hq : ∀ i, Central (q i))
    (hd : ∀ i, |q i-p i| ≤ 1/(4*k)) {f : Bits I → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (1/2) * (coins p).E f ≤ (coins q).E f := by
  rw [Law.expand_univ,Law.expand_univ (coins q),mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (coins_dominate hk hn hp hq hd x) (hf x)

/-- If p moves to q respecting the signs of a, the gain in the sum
of the two tails controls the band probability at p. -/
theorem coins_step {k : ℝ} (hk : 1 ≤ k) (hn : 2 * (Fintype.card I : ℝ) ≤ k)
    {p q : I → ℝ} (hp : ∀ i, Central (p i)) (hq : ∀ i, Central (q i))
    (hd : ∀ i, |q i-p i| ≤ 1/(4*k)) (a : I → ℝ) (t v : ℝ)
    (hu : ∀ i, 0 ≤ pm (upBit a i) * (q i-p i))
    (s : Finset I) (ha : ∀ i ∈ s, v ≤ |a i|) :
    (∑ i ∈ s, pm (upBit a i) * (q i-p i)) * ((1/2) * (coins p).prob (band a t v)) ≤
      (coins q).E (test a t v) - (coins p).E (test a t v) := by
  let w i := pm (upBit a i) * (q i-p i)
  let mix (T : Finset I) (i : I) := if i ∈ T then q i else p i
  let P := (1/2) * (coins p).prob (band a t v)
  have hc (T : Finset I) (i : I) : Central (mix T i) := by
    unfold mix; split
    · exact hq i
    · exact hp i
  have he (T : Finset I) (i : I) : |mix T i - p i| ≤ 1/(4*k) := by
    unfold mix; split
    · exact hd i
    · rw [sub_self,abs_zero]; positivity
  have step (T : Finset I) (i : I) (hi : i ∉ T) :
      (if i ∈ s then w i else 0) * P ≤
      (coins (mix (insert i T))).E (test a t v) - (coins (mix T)).E (test a t v) := by
    have hj : ∀ j, j ≠ i → mix T j = mix (insert i T) j := by
      intro j h; simp [mix,h]
    rw [coins_diff (upBit a) i hj (hc _ i).valid (hc _ i).valid]
    have eq : mix (insert i T) i - mix T i = q i - p i := by simp [mix,hi]
    rw [eq]
    by_cases h : i ∈ s
    · rw [ite_eq_left h]
      refine mul_le_mul_of_nonneg_left ?_ (hu i)
      exact (coins_dominate_E hk hn hp (hc T) (he T) (fun x => flag_nn (band a t v x))).trans
        ((coins (mix T)).mono (band_le_gap a t v i (ha i h)))
    · rw [ite_eq_right h,zero_mul]
      exact mul_nonneg (hu i) ((coins (mix T)).nn (test_mono a t v i))
  have accum (T : Finset I) :
      (∑ i ∈ T, if i ∈ s then w i else 0) * P ≤
        (coins (mix T)).E (test a t v) - (coins p).E (test a t v) := by
    induction T using Finset.induction_on with
    | empty =>
      have : mix ∅ = p := by ext; simp [mix]
      simp [this]
    | insert i T hi ih =>
      rw [sum_insert hi,add_mul]
      linarith only [ih, step T i hi]
  have hq' : mix univ = q := by ext; simp [mix]
  simpa only [← sum_filter,filter_mem_eq_inter,univ_inter,hq',w,P] using accum univ

end
end BoolLift
#print axioms BoolLift.coins_dominate
#print axioms BoolLift.coins_step
