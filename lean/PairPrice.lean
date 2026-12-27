import Shape

/-! Uniform per-level costs for the two routing regimes. -/
namespace BoolLift.Tree
open Finset Real
open scoped Classical
noncomputable section
variable {l : ℕ} {G : Type} {H : Finset G} {i : Level l}

def toll (l : ℕ) := 1 / (4096 * (l:ℝ))

theorem toll_pos (hl : Big l) : 0 < toll l := by
  have : 0 < (l:ℝ) := zero_lt_one.trans_le hl.l_one
  unfold toll; positivity

theorem late_cap (hf : Fits l H) (hi : Late i) :
    H.card * grain l ^ 2 ≤ radius i.val := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (grain_pos l) 4)
  rw [mul_assoc,← pow_add]
  exact le_trans hf (late_budget hi)

theorem early_cap (hf : Fits l H) (hi : ¬ Late i) :
    H.card * grain l ^ 2 ≤ radius i.val * width i := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (grain_pos l) 2)
  rw [early_budget hi,mul_assoc,← pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (grain_pos l)
    (by decide : 2+2 ≤ 6))).trans hf

theorem fee (hl : Big l) {u : ℝ} {n : ℕ} (he : H.card * grain l ^ 2 ≤ n)
    (hr : u ≤ 12 * (l:ℝ) * H.card) :
    (4 / toll l) * u ≤ toll l * n := by
  have hg : 805306368 * (l:ℝ)^3 ≤ (grain l:ℝ)^2 := by
    have h : (1:ℝ) ≤ grain l := by exact_mod_cast (show 1 ≤ grain l from grain_pos l)
    exact (hl.cover (by norm_num) (by decide)).trans (by nlinarith)
  have hl' : 0 < (l:ℝ) := zero_lt_one.trans_le hl.l_one
  have h : (H.card:ℝ) * (grain l:ℝ)^2 ≤ n := by exact_mod_cast he
  refine (mul_le_mul_of_nonneg_left hr (by have := toll_pos hl; positivity : 0 ≤ 4/toll l)).trans ?_
  unfold toll
  field_simp
  linarith [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) H.card)]

theorem tiny_fee (hl : Big l) : 1/(radius l : ℝ)^4 ≤ toll l := by
  have h := hl.cover (show (4096:ℝ) ≤ 2^100 by norm_num) (by decide : 1 ≤ 16)
  rw [pow_one] at h
  have h' : (grain l:ℝ) ≤ radius l := by exact_mod_cast grain_le l
  have ht := (toll_pos hl)
  have hl' : 0 < (l:ℝ) := zero_lt_one.trans_le hl.l_one
  exact one_div_le_one_div_of_le (by positivity : (0:ℝ) < 4096*l) ((h.trans h').trans
    ((pow_one (radius l:ℝ)).symm.le.trans (pow_le_pow_right₀ hl.r_one (by decide))))

theorem early_fee (hl : Big l) (hf : Fits l H) (hi : ¬ Late i) {u : ℝ}
    (hr : u ≤ 12 * (l:ℝ) * H.card) :
    (4 / width i) * u ≤ toll l * radius i.val := by
  have hu := fee hl (early_cap hf hi) hr
  rw [Nat.cast_mul,← mul_assoc] at hu
  have hw : 0 < (width i:ℝ) := by exact_mod_cast width_pos i
  have ht := toll_pos hl
  have hl' : 1 ≤ (l:ℝ) := hl.l_one
  have ht1 : toll l ≤ 1 := by
    unfold toll
    exact div_le_self (by norm_num) (by linarith)
  rw [div_mul_eq_mul_div,div_le_iff₀ hw]
  have hu' := mul_le_mul_of_nonneg_left hu ht.le
  rw [← mul_assoc (toll l) (4/toll l),mul_div_cancel₀ _ ht.ne'] at hu'
  exact hu'.trans (mul_le_of_le_one_left (by positivity) ht1)

theorem direct_bias {i : Level l} (hi : Late i) (ν : Law (Chunk i))
    {ε : ℝ} (hε : 0 < ε) :
    |ν.E (fun v => pm (v (first i)))| ≤ ε + (4/ε) * ν.deficit := by
  let f (v : Chunk i) := v (first i)
  have hf : Function.Injective f := by
    intro u v h
    ext j
    have hj : j = first i := by
      have h1 : width i = 1 := by simp [width,hi]
      exact Fin.ext (by have := (first i).isLt; omega)
    subst j
    exact h
  have hc : Fintype.card (Chunk i) = Fintype.card Bool := by
    simp [Chunk,Bits,width,hi]
  have h := Law.bias_bool (ν.map f) hε
  rw [Law.deficit,Law.entropy_injective _ hf,← hc] at h
  exact h

end
end BoolLift.Tree
#print axioms BoolLift.Tree.fee
#print axioms BoolLift.Tree.early_fee
#print axioms BoolLift.Tree.direct_bias
