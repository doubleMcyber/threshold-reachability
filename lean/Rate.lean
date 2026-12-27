import Scale

/-! Explicit constants for the contradiction in section 11. -/
namespace BoolLift
noncomputable section
open Real
variable {ι : Type}

theorem sqrt_delta {l r B : ℝ} (hl : 0 ≤ l) (hr : 0 < r) (hb : 0 ≤ B) :
    √(delta B l r) ≤ 6 * (l + √B / r) := by
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have h : B / r^2 = (√B / r)^2 := by rw [div_pow,sq_sqrt hb]
  unfold delta
  rw [h]
  have hf : 0 ≤ √B / r := by positivity
  nlinarith [sq_nonneg l, sq_nonneg (√B / r), mul_nonneg hl hf]

theorem small_bottom_cost {l r K c B : ℝ} (hr : 1 < r)
    (hk : 1 ≤ K) (hc : 0 < c)
    (h0 : 65536 * l^3 ≤ r^2) (hb : B*l ≤ c*r^3*√r) :
    256*l * (delta B l r + B * (K/(r*√r))) ≤ r^2/8 + 8448*(K*c*r^2) := by
  have hr0 : 0 < r := by linarith
  have hk0 : 0 < K := by linarith
  have hsr : 0 < √r := sqrt_pos.mpr hr0
  have h1 : l * (B / r^2) ≤ K*c*r^2 := by
    calc
      _ = (B*l) / r^2 := by ring
      _ ≤ (c*r^3*√r)/r^2 := by gcongr
      _ ≤ (c*r^3*r)/r^2 := by
        have : √r ≤ r := sqrt_le_iff.mpr ⟨hr0.le,by nlinarith⟩
        gcongr
      _ = c*r^2 := by field_simp
      _ ≤ K*c*r^2 := by
        rw [mul_assoc K]
        exact le_mul_of_one_le_left (by positivity) hk
  have h2 : l * (B * (K/(r*√r))) ≤ K*c*r^2 := by
    calc
      _ = B*l * (K/(r*√r)) := by ring
      _ ≤ c*r^3*√r * (K/(r*√r)) := by gcongr
      _ = _ := by field_simp
  unfold delta
  linarith

theorem small_middle_cost {l r K c B M F : ℝ}
    (hl : 0 ≤ l) (hr : 0 < r) (hk : 1 ≤ K)
    (hb : 0 ≤ B) (hm : 0 ≤ M) (hf : 0 ≤ F)
    (hi : (M + F*(l+√B/r))*l^2 ≤ c*r^4) :
    256*l^2 * (M*(2/r^2) + F*(K*√(delta B l r)/r^2)) ≤ 1536*(K*c*r^2) := by
  have hk0 : 0 < K := by linarith
  have h : M*2 + F*(K*√(delta B l r)) ≤ 6*K*(M + F*(l+√B/r)) := by
    have t := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sqrt_delta hl hr hb) hk0.le) hf
    linarith [mul_le_mul_of_nonneg_right hk hm]
  calc
    _ = 256*l^2 * ((M*2 + F*(K*√(delta B l r)))/r^2) := by ring
    _ ≤ 256*l^2 * ((6*K*(M + F*(l+√B/r)))/r^2) := by gcongr
    _ = 1536*K*((M+F*(l+√B/r))*l^2)/r^2 := by ring
    _ ≤ 1536*K*(c*r^4)/r^2 := by gcongr
    _ = _ := by field_simp

/-- Pick the absolute small constant after the estimates' constant K. -/
theorem cost_lt_half {C : Circuit ι} {l r K : ℝ} (hl : 0 ≤ l) (hr : 1 < r)
    (hk : 1 ≤ K) (h0 : 65536*l^3 ≤ r^2) (hs : Small C l r (density K)) :
    Protocol.estimateCost C l (r^2) (1/16) (r^2/128)
      (delta C.B l r) (K/(r*√r)) (2/r^2) (K*√(delta C.B l r)/r^2) < r^2/2 := by
  obtain ⟨hc,_,he⟩ := density_range hk
  have hr0 : 0 < r := by linarith
  have hb := small_bottom_cost hr hk hc h0 hs.bottom
  have hm := small_middle_cost hl hr0 hk (Nat.cast_nonneg C.B)
    (Nat.cast_nonneg C.M) (Nat.cast_nonneg C.F) hs.middle
  have h := congrArg (fun x => x * r^2) he
  unfold Protocol.estimateCost
  linarith [sq_pos_of_pos hr0]

/-- K bounds the absolute constants in (6) and (9). This records the
precise finite estimates sufficient on a dyadic scale, separately from
the proof that a trial exists. -/
def HasTrial (C : Circuit ι) (l : ℕ) (K : ℝ) : Prop :=
  ∃ (A D Ω J : Type) (_ : Fintype A) (_ : Fintype D) (P : Protocol ι A D Ω J),
    Fintype.card D = 2*l ∧ Fintype.card A = cells l ∧
    (∀ z, (P.options z).card ≤ 2^(cells l/8)) ∧
    let r : ℝ := radius l
    let Δ := delta C.B l r
    P.Estimates C (1/16) (r^2/128) Δ (K/(r*√r)) (2/r^2) (K*√Δ/r^2)

theorem small_impossible {C : Circuit ι} {l : ℕ} {K : ℝ} (hl : 32 ≤ l)
    (hk : 1 ≤ K) (hp : C.Pruned) (hd : C.depth ≤ 3)
    {o : ℕ} (ho : C.output = .inr o) (hs : Small C l (radius l) (density K))
    (ht : HasTrial C l K) : False := by
  obtain ⟨A,D,Ω,J,ia,id',P,hdim,hdata,hopt,he⟩ := ht
  have hl' : 1 ≤ l := by omega
  have hr : (1:ℝ) < radius l := by
    exact_mod_cast (show 1 < radius l from radius_two hl')
  have hn := (hs.mono (by linarith) (density_range hk).2.1).names hl'
  have h := P.necessary C hp hd ho hl' (cells_four hl') hn hdim hdata hopt he
  rw [cells, Nat.cast_pow] at h
  exact (cost_lt_half (by positivity) hr hk (cube_overhead hl) hs).not_ge h

end
end BoolLift

#print axioms BoolLift.sqrt_delta
#print axioms BoolLift.cost_lt_half
#print axioms BoolLift.small_impossible
