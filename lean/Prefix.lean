import Placement
import Ranking
import Scale

namespace BoolLift
open Finset Real
open scoped Classical
noncomputable section

def headSize (l : ℕ) := 1024 * l^2

theorem head_small {l : ℕ} (h : 64 ≤ l) :
    (headSize l : ℝ) ≤ √(radius l : ℝ) := by
  suffices hh : (headSize l : ℝ)^2 ≤ (radius l : ℝ) by
    rw [← sqrt_sq (Nat.cast_nonneg (headSize l : ℕ))]
    exact sqrt_le_sqrt hh
  unfold headSize radius
  push_cast
  induction l, h using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (64:ℝ) ≤ k := by exact_mod_cast hk
    rw [Nat.cast_succ,pow_succ (2:ℝ) k]
    calc
      _ ≤ (1024 * (9/8 * (k:ℝ))^2)^2 := by gcongr; linarith
      _ ≤ (1024 * (k:ℝ)^2)^2 * 2 := by
        linarith [show (0:ℝ) ≤ (k:ℝ)^4 by positivity]
      _ ≤ _ := by gcongr

theorem tail_power {l h : ℕ} (hh : headSize l ≤ h) :
    exp (-(√(h:ℝ)/4)) ≤ 1 / (radius l : ℝ)^8 := by
  have e : 32 * (l:ℝ) ≤ √(h:ℝ) := by
    have he : (headSize l : ℝ) ≤ h := by exact_mod_cast hh
    rw [← sqrt_sq (show (0:ℝ) ≤ 32*l by positivity)]
    apply sqrt_le_sqrt
    unfold headSize at he
    push_cast at he
    linarith
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by unfold radius; positivity)
  calc
    _ ≤ (exp 1 ^ l)^8 := by
      unfold radius
      push_cast
      gcongr
      linarith [exp_one_gt_d9]
    _ = exp ((8:ℝ) * l) := by
      rw [← exp_natCast_mul,← exp_natCast_mul]; norm_num
    _ ≤ _ := exp_le_exp.mpr (by linarith)

instance radius_nz (l : ℕ) : NeZero (radius l) :=
  ⟨(show 0 < radius l by unfold radius; positivity).ne'⟩

namespace Layout
variable {r : ℕ} {T : Type} {B : Finset (Pos r)}

def lost (x : Placed B) (s : Finset (Pos r)) : Prop :=
  (s.card : ℝ)/2 ≤ ((s.filter (region x.val)).card : ℝ)

def spare (x : Placed B) (s : Finset (Pos r)) := s \ (s.filter (region x.val))

theorem spare_size {x : Placed B} {s : Finset (Pos r)} (h : ¬ lost x s) :
    (s.card : ℝ)/2 ≤ (spare x s).card := by
  rw [spare,card_sdiff_of_subset (filter_subset ..),Nat.cast_sub (card_filter_le ..)]
  unfold lost at h; linarith

@[simp] theorem mem_spare {x : Placed B} {s : Finset (Pos r)} {p : Pos r} :
    p ∈ spare x s ↔ p ∈ s ∧ ¬ region x.val p := by
  simp [spare]; tauto

variable [NeZero r] (hb : (B.card : ℝ) ≤ 2*(r:ℝ)^2/25)

theorem lost_prob {l : ℕ} (hr : r = radius l) {s : Finset (Pos r)}
    (hs : s.Nonempty) (hh : headSize l ≤ s.card) :
    (layoutLaw B hb).prob (fun x => lost x s) ≤ 2 / (r:ℝ)^8 := by
  have h : exp (-(√(s.card:ℝ)/4)) ≤ 1 / (r:ℝ)^8 := by rw [show (r:ℝ) = ↑(radius l) by rw [hr]]; exact tail_power hh
  exact (rectangle_chance hb s hs).trans
    ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

variable [Fintype T] (ht : Fintype.card T ≤ 8*r)

def other (ht : Fintype.card T ≤ 8*r) (s : Finset (Pos r)) (p : Pos r) (x : Placed B) :=
  (sites ht x).Live p ∧ ∃ q ∈ s, rowTag p ≠ rowTag q ∧ (sites ht x).Live q

theorem other_prob (s : Finset (Pos r)) (p : Pos r) :
    (layoutLaw B hb).prob (other ht s p) ≤ min (1 / (r:ℝ)) (s.card / (r:ℝ)^2) := by
  let μ := layoutLaw B hb
  apply le_min
  · exact (μ.prob_mono (p := other ht s p) (q := fun x => (sites ht x).Live p)
      fun _ h => h.1).trans (live_chance hb ht p)
  let q (t : Pos r) (x : Placed B) := rowTag p ≠ rowTag t ∧
    (sites ht x).Live p ∧ (sites ht x).Live t
  rw [show (s.card : ℝ)/(r:ℝ)^2 = (s.card:ℝ)*(1/(r:ℝ)^2) by ring]
  refine μ.prob_exists_le s q ?_ ?_
  · rintro x ⟨h1,t,ht',hne,h2⟩
    exact ⟨t,ht',hne,h1,h2⟩
  · intro t _
    by_cases h : rowTag p = rowTag t
    · apply μ.le
      intro x
      rw [flag_no (fun he => he.1 h)]
      positivity
    · exact (μ.prob_mono (p := q t) (q := fun x => (sites ht x).Live p ∧ (sites ht x).Live t)
        fun _ he => he.2).trans (live_joint hb ht p t h)

end Layout
end
end BoolLift
#print axioms BoolLift.head_small
#print axioms BoolLift.tail_power
#print axioms BoolLift.Layout.lost_prob
#print axioms BoolLift.Layout.other_prob
