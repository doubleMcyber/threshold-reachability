import Rate

/-! Transfer the finite contradiction from r to the statement at n.
The only input of the final implications is existence of trials satisfying
the explicit estimates, not an axiom of this development. -/
namespace BoolLift
open Real
noncomputable section
variable {ι : Type}

def ratio : ℝ := ((2 * blockSize : ℕ) : ℝ)
theorem ratio_one : 1 ≤ ratio := by norm_num [ratio,blockSize]
theorem ratio_pos : 0 < ratio := lt_of_lt_of_le zero_lt_one ratio_one

theorem pow_seven_halves {x : ℝ} (hx : 0 < x) :
    x ^ (7/2 : ℝ) = x^3 * √x := by
  rw [sqrt_eq_rpow, show (7/2 : ℝ) = ↑(3 : ℕ) + 1/2 by norm_num,
    Real.rpow_add hx,Real.rpow_natCast]

theorem scale_transfer (C : Circuit ι) {n r l L c T : ℝ}
    (hn : 0 < n) (hr : 0 < r) (hl : 1 ≤ l) (hL : l ≤ L)
    (hc : 0 < c) (ht : 1 ≤ T) (hnt : n ≤ T*r)
    (hB : C.B * L ≤ c/T^5 * n^3 * √n)
    (hF : (C.M + C.F * (L + √C.B / n)) * L^2 ≤ c/T^5 * n^4) :
    Small C l r c := by
  have ht0 : 0 < T := by linarith
  have hl0 : 0 < l := by linarith
  have hL0 : 0 < L := hl0.trans_le hL
  have hsr : √n ≤ T * √r := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow, sq_sqrt hr.le]
    exact hnt.trans (mul_le_mul_of_nonneg_right (by nlinarith) hr.le)
  have hq : √C.B / r ≤ T * (√C.B / n) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hr hn]
    exact (mul_le_mul_of_nonneg_left hnt (by positivity : 0 ≤ √C.B)).trans_eq (by ring)
  constructor
  · calc
      _ ≤ C.B * L := by gcongr
      _ ≤ c/T^5 * n^3 * √n := hB
      _ ≤ c/T^5 * (T*r)^3 * (T*√r) := by gcongr
      _ = c * r^3 * √r / T := by field_simp
      _ ≤ _ := div_le_self (by positivity) ht
  · have hk : C.M + C.F * (l + √C.B/r) ≤ T * (C.M + C.F * (L + √C.B/n)) := by
      have h1 : (C.M : ℝ) ≤ T * C.M := le_mul_of_one_le_left (by positivity) ht
      have h2 : l ≤ T*L := hL.trans (le_mul_of_one_le_left (by linarith) ht)
      linarith [mul_le_mul_of_nonneg_left (add_le_add h2 hq) (Nat.cast_nonneg (α := ℝ) C.F)]
    calc
      _ ≤ (T * (C.M + C.F * (L + √C.B/n))) * L^2 := by gcongr
      _ = T * ((C.M + C.F * (L + √C.B/n)) * L^2) := mul_assoc .. 
      _ ≤ T * (c/T^5 * n^4) := by gcongr
      _ ≤ T * (c/T^5 * (T*r)^4) := by gcongr
      _ = _ := by field_simp

theorem small_of_not_layer {C : Circuit ι} {n l : ℕ} {c : ℝ}
    (hl : 1 ≤ l) (hs : InScale n l) (hc : 0 < c)
    (h : ¬ LayerBound n (c/ratio^5) (c/ratio^5) C) :
    Small C l (radius l) c := by
  have hr : 0 < (radius l : ℝ) := by unfold radius; positivity
  have hn : 0 < (n : ℝ) := hr.trans_le (by exact_mod_cast hs.radius_le)
  have hnt : (n : ℝ) ≤ ratio * radius l := by
    rw [mul_comm,ratio]
    exact_mod_cast hs.2.le
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hL : 0 < lg n := (lt_of_lt_of_le zero_lt_one hl').trans_le hs.le_lg
  apply scale_transfer C hn hr hl' hs.le_lg hc ratio_one hnt
  · have b := lt_of_not_ge (fun e => h (.inl e))
    rw [lt_div_iff₀ hL, pow_seven_halves hn, ← mul_assoc] at b
    exact b.le
  · have f := lt_of_not_ge (fun e => h (.inr e))
    exact ((lt_div_iff₀ (sq_pos_of_pos hL)).mp f).le

/-- The remaining finite construction problem. Constants K,L are
independent of l, n, the circuit, its weights and its wiring. -/
def TrialsExist : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∃ L : ℕ, ∀ l ≥ L, ∀ n, InScale n l →
    ∀ C : Circuit (Arc n), C.depth ≤ 3 → Exact C → C.Pruned →
      Small C l (radius l) 1 → HasTrial C l K

theorem layer_at_scale {n l : ℕ} {K : ℝ} (hk : 1 ≤ K) (hl : 32 ≤ l)
    (hscale : InScale n l) (C : Circuit (Arc n))
    (hd : C.depth ≤ 3) (he : Exact C) (hp : C.Pruned)
    (h : Small C l (radius l) 1 → HasTrial C l K) :
    LayerBound n (density K / ratio^5) (density K / ratio^5) C := by
  have h1 : 1 ≤ l := by omega
  have h3 : 3 ≤ n := by
    have : (2:ℕ)^2 ≤ radius l := Nat.pow_le_pow_right (by decide) (by omega)
    exact le_trans (by decide : 3 ≤ 2^2) (this.trans hscale.radius_le)
  by_contra hx
  have hs := small_of_not_layer h1 hscale (density_range hk).1 hx
  have hr : (0:ℝ) < radius l := by unfold radius; positivity
  obtain ⟨o,_,ho⟩ := output_gate h3 he
  exact small_impossible hl hk hp hd ho hs (h (hs.mono hr (density_range hk).2.1))

theorem layer_of_trials : TrialsExist → LayerStatement := by
  rintro ⟨K,hk,L,h⟩
  let c := density K
  have hc : 0 < c := (density_range hk).1
  have hc' : 0 < c / ratio^5 := div_pos hc (pow_pos ratio_pos _)
  refine ⟨c/ratio^5,c/ratio^5,hc',hc',radius (max 32 L)*blockSize,?_⟩
  intro n hn C hd he hp
  obtain ⟨l,hl,hscale⟩ := scale_exists hn
  exact layer_at_scale hk (max_le_iff.mp hl).1 hscale C hd he hp
    (h l (max_le_iff.mp hl).2 n hscale C hd he hp)

theorem depthThree_of_trials : TrialsExist → DepthThreeStatement :=
  fun h => depthThree_of_layer (layer_of_trials h)

end
end BoolLift
#print axioms BoolLift.scale_transfer
#print axioms BoolLift.layer_of_trials
#print axioms BoolLift.depthThree_of_trials
