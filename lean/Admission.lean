import Greedy
import PivotProfile

namespace BoolLift
open Finset Real
open scoped Classical
noncomputable section
variable {G I : Type} [Fintype G] [Fintype I]

def nz (a : I → ℝ) : Finset I := univ.filter (fun i => a i ≠ 0)
@[simp] theorem mem_nz {a : I → ℝ} {i : I} : i ∈ nz a ↔ a i ≠ 0 := by simp [nz]

def readSet (a : G → I → ℝ) (i : I) := univ.filter fun g => a g i ≠ 0

def readTotal (a : G → I → ℝ) : ℝ := ∑ g, ((nz (a g)).card : ℝ)
def heavyCols (a : G → I → ℝ) (Δ : ℝ) :=
  univ.filter fun i => Δ < ((readSet a i).card : ℝ)

theorem read_total_eq (a : G → I → ℝ) :
    (∑ i, ((readSet a i).card : ℝ)) = readTotal a := by
  simp only [readSet, readTotal, nz, ← sum_flag]; rw [sum_comm]

theorem heavy_count (a : G → I → ℝ) {Δ : ℝ} (hd : 0 < Δ) :
    ((heavyCols a Δ).card : ℝ) ≤ readTotal a / Δ := by
  rw [le_div_iff₀ hd, ← read_total_eq, ← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum (fun i hi => le_of_lt ((mem_filter.mp hi).2 : Δ < (readSet a i).card))).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _))

def allowed (a d : G → I → ℝ) (Δ : ℝ) : Finset I :=
  univ \ (closedCols d ∪ heavyCols a Δ)

theorem allowed_iff {a d : G → I → ℝ} {Δ : ℝ} {i : I} :
    i ∈ allowed a d Δ ↔ load d i < 1/2 ∧ ((readSet a i).card : ℝ) ≤ Δ := by
  simp [allowed,closedCols,heavyCols,not_or]

def Profiled (a d : G → I → ℝ) (Δ : ℝ) : Prop :=
  ∀ g, Assigned (fun g => nz (a g)) (fun g i => |a g i|)
    (fun g => pivotAmp Δ (nz (a g)).card) d g

theorem profiled_exists (a : G → I → ℝ) (Δ : ℝ) :
    ∃ d, Allocation d ∧ Profiled a d Δ :=
  greedy _ _ _ (fun _ _ => pivot_range ..)

theorem profile_closed {a d : G → I → ℝ} {Δ : ℝ}
    (hd : 0 < Δ) (h : Profiled a d Δ) : ((closedCols d).card : ℝ) ≤ 4 * readTotal a / Δ := by
  refine (closed_count d).trans ?_
  calc
    _ ≤ 2 * ∑ g, (2 * ((nz (a g)).card : ℝ) / Δ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum fun g _ => (row_load (h g)).trans (pivot_load hd _)
    _ = _ := by
      unfold readTotal
      simp only [div_eq_mul_inv,← sum_mul,← mul_sum]
      ring

theorem allowed_many {a d : G → I → ℝ} {Δ : ℝ} (hd : 0 < Δ) (h : Profiled a d Δ)
    (ht : 10 * readTotal a ≤ (Fintype.card I : ℝ) * Δ) :
    (Fintype.card I : ℝ) / 2 ≤ ((allowed a d Δ).card : ℝ) := by
  let s := closedCols d ∪ heavyCols a Δ
  have hc : (s.card : ℝ) ≤ (closedCols d).card + ((heavyCols a Δ).card : ℝ) := by
    exact_mod_cast card_union_le (closedCols d) (heavyCols a Δ)
  have hs : (s.card : ℝ) ≤ (Fintype.card I : ℝ) / 2 := by
    have hx : 4 * readTotal a / Δ + readTotal a / Δ ≤ (Fintype.card I : ℝ) / 2 := by
      rw [← add_div,div_le_iff₀ hd]; linarith
    exact hc.trans ((add_le_add (profile_closed hd h) (heavy_count a hd)).trans hx)
  change _ ≤ ((univ \ s).card : ℝ)
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ _)]
  linarith

end
end BoolLift
#print axioms BoolLift.profiled_exists
#print axioms BoolLift.profile_closed
#print axioms BoolLift.allowed_many
