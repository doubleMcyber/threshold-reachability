import Prune
import Statements
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! From the layer disjunction to the wire bound, without hidden
asymptotic comparisons. Only the eventual inequality L^5 ≤ n² is needed. -/
namespace BoolLift
open Filter
noncomputable section

theorem lg_ge_one {x : ℝ} (hx : 2 ≤ x) : 1 ≤ lg x := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (le_div_iff₀ h).mpr (by rw [one_mul]; exact Real.log_le_log (by norm_num) hx)

theorem lg_square (x : ℝ) : lg (x^2) = 2 * lg x := by
  unfold lg
  rw [Real.logb_pow]
  norm_num

theorem eventually_lg_fifth : ∀ᶠ n : ℕ in atTop, (lg n)^5 ≤ (n : ℝ)^2 := by
  suffices h : ∀ᶠ x : ℝ in atTop, (lg x)^5 ≤ x^2 from tendsto_natCast_atTop_atTop.eventually h
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (isLittleO_log_rpow_atTop (r := 2/5) (by norm_num)).bound h2] with x hx h
  have hx0 : 0 ≤ x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hle : lg x ≤ x ^ (2/5 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_pos hlog, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hx0 _), mul_comm] at h
    exact (div_le_iff₀ h2).mpr h
  calc
    _ ≤ (x ^ (2/5 : ℝ)) ^ 5 := pow_le_pow_left₀ (by linarith [lg_ge_one hx]) hle _
    _ = x^2 := by
      rw [← Real.rpow_mul_natCast hx0, show (2/5 : ℝ) * (↑(5 : ℕ)) = ↑(2 : ℕ) by
        norm_num, Real.rpow_natCast]

theorem rate3_cube {x : ℝ} (hx : 2 ≤ x) :
    (rate3 (x^2))^3 = x^10 / (2 * lg x)^4 := by
  have hl : 0 ≤ 2 * lg x := by linarith [lg_ge_one hx]
  unfold rate3
  rw [lg_square, div_pow, ← Real.rpow_mul_natCast (sq_nonneg x),
    ← Real.rpow_mul_natCast hl, show (5/3 : ℝ) * ↑(3 : ℕ) = ↑(5 : ℕ) by norm_num,
    show (4/3 : ℝ) * ↑(3 : ℕ) = ↑(4 : ℕ) by norm_num, Real.rpow_natCast,
    Real.rpow_natCast, ← pow_mul]

/-- Algebraic heart of the optimization. The first two cases use
different powers of L. The last one is quadratic in W√W. -/
theorem cube_charge {n L w c : ℝ} (hn : 2 ≤ n) (hL : 1 ≤ L) (h5 : L^5 ≤ n^2)
    (hw : 0 ≤ w) (hc : 0 < c) (hc1 : c ≤ 1)
    (h : c * n ^ (7/2 : ℝ) ≤ w * L ∨
         4 * c * n^4 ≤ (w + w * (L + Real.sqrt w / n)) * L^2) :
    c^3 * n^10 ≤ w^3 * L^4 := by
  have hn0 : 0 < n := by linarith
  have hl0 : 0 < L := by linarith
  rcases h with h | h
  · calc
      c^3 * n^10 = (c * n ^ (10/3 : ℝ))^3 := by
        rw [mul_pow, ← Real.rpow_mul_natCast hn0.le,
          show (10/3 : ℝ) * ↑(3 : ℕ) = ↑(10 : ℕ) by norm_num, Real.rpow_natCast]
      _ ≤ (w * L)^3 := by
        apply pow_le_pow_left₀ (by positivity) _ 3
        exact le_trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ n)
            (by norm_num : (10/3 : ℝ) ≤ 7/2)) hc.le) h
      _ ≤ w^3 * L^4 := by
        rw [mul_pow]
        gcongr
        norm_num
  · by_cases a : c * n^4 ≤ w * L^3
    · apply le_of_mul_le_mul_right _ (by positivity : 0 < L^5)
      calc
        c^3 * n^10 * L^5 ≤ c^3 * n^10 * n^2 := by gcongr
        _ = (c * n^4)^3 := by ring
        _ ≤ (w * L^3)^3 := pow_le_pow_left₀ (by positivity) a _
        _ = w^3 * L^4 * L^5 := by ring
    · have t : c * n^4 ≤ w * (Real.sqrt w / n) * L^2 := by
        have wl : w * L^2 ≤ w * L^3 := by gcongr; norm_num
        linarith [show 0 < c*n^4 by positivity]
      have b : c * n^5 ≤ w * Real.sqrt w * L^2 := by
        convert mul_le_mul_of_nonneg_right t hn0.le using 1
        · ring
        · field_simp
      calc
        c^3 * n^10 ≤ c^2 * n^10 := by
          rw [pow_succ c 2]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (sq_nonneg _) hc1) (by positivity)
        _ = (c * n^5)^2 := by ring
        _ ≤ (w * Real.sqrt w * L^2)^2 := pow_le_pow_left₀ (by positivity) b _
        _ = w^3 * L^4 := by rw [mul_pow, mul_pow, Real.sq_sqrt hw]; ring

theorem wire_of_layer {ι : Type} {n c₁ c₂ c : ℝ} (C : Circuit ι)
    (hn : 2 ≤ n) (h5 : (lg n)^5 ≤ n^2)
    (hc : 0 < c) (hc1 : c ≤ 1) (hcB : c ≤ c₁) (hcMF : 4*c ≤ c₂)
    (h : LayerBound n c₁ c₂ C) : c * rate3 (n^2) ≤ (C.W : ℝ) := by
  have hn0 : 0 < n := by linarith
  have hl := lg_ge_one hn
  have hl0 : 0 < lg n := by linarith
  have hw : 0 ≤ (C.W : ℝ) := by positivity
  have hb : (C.B : ℝ) ≤ C.W := by exact_mod_cast C.B_le
  have hm : (C.M : ℝ) ≤ C.W := by exact_mod_cast C.M_le
  have hf : (C.F : ℝ) ≤ C.W := by exact_mod_cast C.F_le
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ (0 : ℕ)) hw
  rw [mul_pow, rate3_cube hn, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  refine le_trans (cube_charge hn hl h5 hw hc hc1 ?_) ?_
  · rcases h with h | h
    · left
      exact (mul_le_mul_of_nonneg_right hcB (by positivity)).trans
        ((div_le_iff₀ hl0).mp (h.trans hb))
    · right
      refine (mul_le_mul_of_nonneg_right hcMF (by positivity : 0 ≤ n^4)).trans ?_
      apply (div_le_iff₀ (by positivity : 0 < (lg n)^2)).mp
      refine h.trans ?_
      gcongr
  · gcongr; linarith

/-- The layer bound for pruned circuits suffices for the claimed theorem
over all DAGs. The constants remain uniform under pruning. -/
theorem depthThree_of_layer : LayerStatement → DepthThreeStatement := by
  rintro ⟨c₁,c₂,h1,h2,N,H⟩
  let c := min 1 (min c₁ (c₂/4))
  have hc : 0 < c := by unfold c; positivity
  have hle : c ≤ 1 := min_le_left ..
  have hB : c ≤ c₁ := (min_le_right ..).trans (min_le_left ..)
  have hF : 4*c ≤ c₂ := by
    have h : c ≤ c₂/4 := (min_le_right ..).trans (min_le_right ..)
    linarith
  obtain ⟨N',hN⟩ := eventually_atTop.mp eventually_lg_fifth
  refine ⟨c,hc,max 2 (max N N'),?_⟩
  intro n hn C hd he
  obtain ⟨hn,hnN,hnN'⟩ := (max_le_iff.mp hn).imp_right max_le_iff.mp
  have h := H n hnN C.prune (C.prune_depth.trans hd)
    (fun x => (C.prune_run x).trans (he x)) (C.prune_pruned (reach_varies hn he))
  exact (wire_of_layer C.prune (by exact_mod_cast hn : (2:ℝ) ≤ n)
    (hN n hnN') hc hle hB hF h).trans (by exact_mod_cast C.prune_W)

end
end BoolLift
#print axioms BoolLift.eventually_lg_fifth
#print axioms BoolLift.cube_charge
#print axioms BoolLift.wire_of_layer
#print axioms BoolLift.depthThree_of_layer
