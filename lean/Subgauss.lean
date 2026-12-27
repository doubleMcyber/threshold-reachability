import Books

/-! Exponential moments under exactly uniform finite words. -/
namespace BoolLift
open Finset Real
open scoped Classical
noncomputable section

theorem exp_quad {x : ℝ} (h : |x| ≤ 1) : exp x ≤ 1 + x + x^2 := by
  have he := (abs_le.mp (Real.exp_bound h (by decide : 0 < 2))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  nlinarith [sq_nonneg x]

theorem sym_exp (x : ℝ) : (exp x + exp (-x))/2 ≤ exp (x^2) := by
  rcases le_total |x| 1 with h|h
  · have hn := exp_quad (show |-x| ≤ 1 by simpa)
    linarith [exp_quad h,Real.add_one_le_exp (x^2)]
  · have he : |x| ≤ x^2 := by nlinarith [sq_abs x]
    linarith [exp_le_exp.mpr ((le_abs_self x).trans he),
      exp_le_exp.mpr ((neg_le_abs x).trans he)]

variable {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]

structure Tame (f : α → ℝ) (L : ℝ) : Prop where
  nn : 0 ≤ L
  zero : L = 0 → ∀ x, f x = 0
  mgf : ∀ t, (Law.uniform α).E (fun x => exp (t * f x)) ≤ exp (t^2 * L)

namespace Tame

theorem signs {a L : ℝ} (h : a^2 ≤ L) : Tame (fun b => a * pm b) L where
  nn := (sq_nonneg _).trans h
  zero he b := by
    have : a = 0 := by nlinarith
    simp [this]
  mgf t := by
    rw [Law.uniform_E,Fintype.sum_bool,Fintype.card_bool]
    simp only [pm_true,pm_false,mul_one,mul_neg,Nat.cast_ofNat]
    apply (sym_exp _).trans
    rw [mul_pow]
    exact exp_le_exp.mpr (by gcongr)

theorem pair {f : α → ℝ} {g : β → ℝ} {L M : ℝ} (hf : Tame f L) (hg : Tame g M) :
    Tame (fun z : α × β => f z.1 + g z.2) (L+M) where
  nn := add_nonneg hf.nn hg.nn
  zero h z := by
    rw [hf.zero (by linarith [hf.nn,hg.nn]), hg.zero (by linarith [hf.nn,hg.nn]), add_zero]
  mgf t := by
    rw [Law.uniform_pair,Law.pair_E]
    simp only [mul_add,Real.exp_add,Law.mul,Law.mul_right]
    exact mul_le_mul (hf.mgf t) (hg.mgf t) (Law.nn _ (fun _ => exp_nonneg _)) (exp_nonneg _)

private theorem prodBound {I : Type} {s : Finset I} {f g : I → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    have h₁ := hf i (mem_insert_self ..)
    have h₂ := h i (mem_insert_self ..)
    have hn (j) (hj : j ∈ s) := hf j (mem_insert_of_mem hj)
    exact mul_le_mul h₂ (ih hn (fun j hj => h j (mem_insert_of_mem hj))) (prod_nonneg hn) (h₁.trans h₂)

theorem pi {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {f : ∀ i, A i → ℝ} {L : I → ℝ}
    (h : ∀ i, Tame (f i) (L i)) :
    Tame (fun x : ∀ i, A i => ∑ i, f i (x i)) (∑ i, L i) where
  nn := sum_nonneg (fun i _ => (h i).nn)
  zero he x := by
    apply sum_eq_zero
    intro i hi
    have hm := single_le_sum (f := L) (fun j _ => (h j).nn) hi
    exact (h i).zero (le_antisymm (hm.trans_eq he) (h i).nn) _
  mgf t := by
    simp only [mul_sum,Real.exp_sum]
    rw [Law.uniform_pi,Law.pi_prod (fun i => Law.uniform (A i)) (fun i a => exp (t*f i a))]
    exact prodBound (fun _ _ => Law.nn _ fun _ => exp_nonneg _) (fun i _ => (h i).mgf t)

theorem opposite {f : α → ℝ} {L : ℝ} (h : Tame f L) : Tame (fun x => -f x) L where
  nn := h.nn
  zero e x := by simp [h.zero e x]
  mgf t := by simpa only [neg_mul,mul_neg,neg_sq] using h.mgf (-t)

theorem tail {f : α → ℝ} {L : ℝ} (h : Tame f L) {l : ℕ} (hl : Big l) :
    (Law.uniform α).prob (fun x => 2 * (l:ℝ)^2 * √L < f x) ≤ 1 / (radius l:ℝ)^12 := by
  rcases h.nn.eq_or_lt with he|he
  · have hz (x) : ¬ 2 * (l:ℝ)^2 * √L < f x := by
      rw [h.zero he.symm]
      exact not_lt_of_ge (by positivity)
    simp only [Law.prob,flag_no (hz _),Law.const]; positivity
  let t := (l:ℝ)^2 / √L
  have ht : 0 ≤ t := by unfold t; positivity
  have h₁ : t * (2 * (l:ℝ)^2 * √L) = 2 * (l:ℝ)^4 := by unfold t; field_simp
  have h₂ : t^2 * L = (l:ℝ)^4 := by
    unfold t
    rw [div_pow,sq_sqrt he.le]
    field_simp
  have hc : exp (2*(l:ℝ)^4) ≤ exp (t * (2 * (l:ℝ)^2 * √L)) := by rw [h₁]
  have hm := (Law.uniform α).markov (p := fun x => 2*(l:ℝ)^2 * √L < f x)
    (f := fun x => exp (t*f x)) (fun _ => exp_nonneg _) (fun x hx =>
      hc.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.le ht)))
  apply le_of_mul_le_mul_left _ (exp_pos (2*(l:ℝ)^4))
  refine (hm.trans (h.mgf t)).trans ?_
  have hr : 0 < (radius l:ℝ) := by exact_mod_cast radius_pos l
  rw [h₂,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),← exp_log (pow_pos hr 12),
    ← Real.exp_add,exp_le_exp,Real.log_pow,log_radius]
  have h64 : (64:ℝ) ≤ l := by exact_mod_cast hl.large
  have hx : (l:ℝ)^2 ≤ (l:ℝ)^4 := pow_le_pow_right₀ hl.l_one (by decide)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left log_two_le (show (0:ℝ) ≤ l by positivity)]

theorem abs_tail {f : α → ℝ} {L : ℝ} (h : Tame f L) {l : ℕ} (hl : Big l) :
    (Law.uniform α).prob (fun x => 2 * (l:ℝ)^2 * √L < |f x|) ≤ 2 / (radius l:ℝ)^12 := by
  let μ := Law.uniform α
  let a := 2 * (l:ℝ)^2 * √L
  have hm := μ.prob_or (fun x => a < f x) (fun x => a < -f x)
  refine le_trans (μ.prob_mono (q := fun x => a < f x ∨ a < -f x) (fun _ hx => lt_abs.mp hx)) ?_
  exact hm.trans ((add_le_add (h.tail hl) (h.opposite.tail hl)).trans_eq (by ring))

end Tame
end
end BoolLift
#print axioms BoolLift.Tame.pi
#print axioms BoolLift.Tame.abs_tail
