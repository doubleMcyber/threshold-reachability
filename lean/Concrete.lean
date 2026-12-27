import BoolLift

/-! Explicit witnesses for the uniform lower bounds. These choices are
conservative. The proof uses the finite trial at the specified scale. -/
namespace BoolLift
open Real
noncomputable section

def cutoff : ℕ := radius 32768 * blockSize

theorem scaled_layer {n : ℕ} (hn : cutoff ≤ n)
    (C : Circuit (Arc n)) (hd : C.depth ≤ 3) (he : Exact C) (hp : C.Pruned) :
    LayerBound n (density 6400 / ratio^5) (density 6400 / ratio^5) C := by
  obtain ⟨l,hl,hs⟩ := scale_exists hn
  have hbig : Big l := hl
  have h32 : 32 ≤ l := by have := hbig.large; omega
  exact layer_at_scale (by norm_num : (1:ℝ) ≤ 6400) h32 hs C hd he hp
    (fixed_trial hbig hs C he hp)

theorem layer_at {n : ℕ} (hn : cutoff ≤ n) (C : Circuit (Arc n))
    (hd : C.depth ≤ 3) (he : Exact C) (hp : C.Pruned) :
    LayerBound n (1/2^140) (1/2^140) C := by
  have h : (1:ℝ)/2^140 ≤ density 6400 / ratio^5 := by norm_num [density,ratio,blockSize]
  have h2 : 2 ≤ n := by
    exact le_trans (radius_two (by decide : 1 ≤ 32768))
      ((Nat.le_mul_of_pos_right _ (by unfold blockSize; positivity : 0 < blockSize)).trans hn)
  have hl : 0 < lg n := zero_lt_one.trans_le (lg_ge_one (by exact_mod_cast h2 : (2:ℝ) ≤ n))
  rcases scaled_layer hn C hd he hp with hb|hf
  · left; refine le_trans ?_ hb; gcongr
  · right; refine le_trans ?_ hf; gcongr

theorem log_at {n : ℕ} (hn : cutoff ≤ n) : 2 ≤ (n:ℝ) ∧ (lg n)^5 ≤ (n:ℝ)^2 := by
  obtain ⟨l,hl,hs⟩ := scale_exists hn
  have hbig : Big l := hl
  have h2 : 2 ≤ (n:ℝ) := by exact_mod_cast ((radius_two hbig.one).trans hs.radius_le)
  have hu : (n:ℝ) ≤ radius (l+22) := by
    have h : radius (l+22) = radius l * (2*blockSize) := by
      rw [radius,pow_add,blockSize,radius]; norm_num
    rw [h]
    exact_mod_cast hs.2.le
  have hu' : lg n ≤ 2*l := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by linarith) hu
    change lg n ≤ lg (radius (l+22)) at h
    rw [lg_radius,Nat.cast_add] at h
    have h64 : (64:ℝ) ≤ l := by exact_mod_cast hbig.large
    push_cast at h
    linarith
  refine ⟨h2,?_⟩
  calc
    _ ≤ (2*(l:ℝ))^5 := pow_le_pow_left₀ (zero_le_one.trans (lg_ge_one h2)) hu' _
    _ ≤ (grain l : ℝ) := by rw [mul_pow]; exact hbig.cover (by norm_num) (by decide)
    _ ≤ (n:ℝ) := by exact_mod_cast ((grain_le l).trans hs.radius_le)
    _ ≤ _ := by nlinarith only [h2]

theorem depth_three_at {n : ℕ} (hn : cutoff ≤ n) (C : Circuit (Arc n))
    (hd : C.depth ≤ 3) (he : Exact C) :
    (1/2^142) * rate3 (inputSize n) ≤ (C.W:ℝ) := by
  obtain ⟨h2,h5⟩ := log_at hn
  have hp := C.prune_pruned (reach_varies (by exact_mod_cast h2) he)
  have hb := layer_at hn C.prune (C.prune_depth.trans hd)
    (fun x => (C.prune_run x).trans (he x)) hp
  exact (wire_of_layer C.prune h2 h5 (by positivity : (0:ℝ) < 1/2^142)
    (by norm_num) (by norm_num) (by norm_num) hb).trans (by exact_mod_cast C.prune_W)

theorem depth_three_n {n : ℕ} (hn : cutoff ≤ n) (C : Circuit (Arc n))
    (hd : C.depth ≤ 3) (he : Exact C) :
    (1/2^144) * (n:ℝ) ^ (10/3 : ℝ) / lg n ^ (4/3 : ℝ) ≤ (C.W:ℝ) := by
  have h2 := (log_at hn).1
  have hl : 0 < lg n := zero_lt_one.trans_le (lg_ge_one h2)
  have hp : 0 < (n:ℝ) := by linarith
  refine le_trans ?_ (depth_three_at hn C hd he)
  rw [rate3,inputSize,lg_square,Real.mul_rpow (by norm_num) hl.le,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg n),
    show ((2:ℕ):ℝ) * (5/3:ℝ) = 10/3 by norm_num,← mul_div_assoc]
  have hs : (2:ℝ) ^ (4/3:ℝ) ≤ 4 := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show (4/3:ℝ) ≤ ↑(2:ℕ) by norm_num)) ?_
    rw [Real.rpow_natCast]; norm_num
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (1/2^144) * (n:ℝ) ^ (10/3:ℝ) * (4 * lg n ^ (4/3:ℝ)) := by gcongr
    _ = _ := by ring

end
end BoolLift
#print axioms BoolLift.layer_at
#print axioms BoolLift.depth_three_at
#print axioms BoolLift.depth_three_n
