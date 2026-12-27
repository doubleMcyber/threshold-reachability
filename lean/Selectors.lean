import Admission
import Scale

/-! Second allocation, independent of the Y draw once d is fixed.
A row is active exactly when it is among the selected pivot readers. -/
namespace BoolLift
open Finset Real
open scoped Classical
noncomputable section

def selectorAmp (l A : ℝ) (j : ℕ) := min (1/2) (√(A / (100*l*((j:ℝ)+1))))

theorem selector_range (l A : ℝ) (j : ℕ) :
    0 ≤ selectorAmp l A j ∧ selectorAmp l A j ≤ 1/2 :=
  ⟨le_min (by norm_num) (sqrt_nonneg _),min_le_left ..⟩

theorem selector_sq {l A : ℝ} (hl : 0 < l) (ha : 0 < A) (j : ℕ) :
    selectorAmp l A j ^ 2 = min (1/4) (A/(100*l*((j:ℝ)+1))) := by
  have h : 0 ≤ A/(100*l*((j:ℝ)+1)) := by positivity
  rw [selectorAmp]
  have hu := sqrt_nonneg (A/(100*l*((j:ℝ)+1)))
  have he := sq_sqrt h
  rcases le_total (1/2:ℝ) (√(A/(100*l*((j:ℝ)+1)))) with e|e
  · rw [min_eq_left e, min_eq_left (by nlinarith : 1/4 ≤ A/(100*l*((j:ℝ)+1)))]
    norm_num
  · rw [min_eq_right e, min_eq_right (by nlinarith : A/(100*l*((j:ℝ)+1)) ≤ 1/4), he]

theorem selector_load {l n : ℕ} {A : ℝ} (hl : 17 ≤ l) (ha : 0 < A)
    (hn : n ≤ 2^(33+2*l)) : (∑ j ∈ range n, selectorAmp l A j ^ 2) ≤ A/25 := by
  have hl' : (17:ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : 0 < (l:ℝ) := by linarith
  have hh : 1 + ((33+2*l : ℕ) : ℝ) ≤ 4*l := by push_cast; linarith
  calc
    _ ≤ ∑ j ∈ range n, A/(100*l) * harmonic j := by
      refine sum_le_sum fun j _ => ?_
      rw [selector_sq hl0 ha]
      exact (min_le_right ..).trans_eq (by unfold harmonic; field_simp)
    _ ≤ A/(100*l) * (4*l) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((harmonic_le hn).trans hh) (by positivity)
    _ = _ := by field_simp; ring

variable {G I : Type} [Fintype G] [Fintype I]

def selectorRows (a : G → I → ℝ) (T : Finset G) (g : G) : Finset I :=
  if g ∈ T then nz (a g) else ∅

def Programmed (a d : G → I → ℝ) (T : Finset G) (l A : ℝ) : Prop :=
  ∀ g, Assigned (selectorRows a T) (fun g i => |a g i|) (fun _ => selectorAmp l A) d g

theorem program_exists (a : G → I → ℝ) (T : Finset G) (l A : ℝ) :
    ∃ d, Allocation d ∧ Programmed a d T l A :=
  greedy _ _ _ (fun _ _ => selector_range ..)

theorem program_closed {a d : G → I → ℝ} {T : Finset G} {l : ℕ} {m Δ : ℝ}
    (hl : 17 ≤ l) (hm : 0 < m) (hd : 0 < Δ) (hi : Fintype.card I ≤ 2^(33+2*l))
    (ht : (T.card : ℝ) ≤ Δ) (h : Programmed a d T l (m/Δ)) :
    ((closedCols d).card : ℝ) ≤ 2*m/25 := by
  have hg (g) : (∑ i, d g i ^ 2) ≤ if g ∈ T then m/Δ/25 else 0 := by
    refine (row_load (h g)).trans ?_
    by_cases e : g ∈ T
    · rw [ite_eq_left e]
      exact selector_load hl (div_pos hm hd) ((card_le_univ _).trans hi)
    · simp [selectorRows,e]
  refine (closed_count d).trans ?_
  calc
    _ ≤ 2 * ∑ g, if g ∈ T then m/Δ/25 else 0 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun g _ => hg g) (by norm_num)
    _ = 2 * (T.card * (m/Δ/25)) := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    _ ≤ 2 * (Δ * (m/Δ/25)) := by gcongr
    _ = _ := by field_simp

/-- The first h positions from the original available list. If at least
half are still decoys, they carry this much amplitude. -/
theorem program_prefix {a d : G → I → ℝ} {T : Finset G} {l A : ℝ}
    (hl : 0 < l) (ha : 0 < A) (h : Programmed a d T l A) (g : G) (hg : g ∈ T) :
    ∃ s : Finset I, ∃ r : I → ℕ, s ⊆ nz (a g) ∧ Ranking s (fun i => |a g i|) r ∧
    (∀ i ∈ nz (a g), i ∉ s → i ∈ closedCols d) ∧
    ∀ k : ℕ, 0 < k → ∀ u : Finset I, u ⊆ s.filter (fun i => r i < k) →
      (k : ℝ)/2 ≤ u.card →
      k/2 * min (1/2 : ℝ) (√(A / (100*l*k))) ≤ ∑ i ∈ u, d g i := by
  obtain ⟨s,r,hs,hr,hc,hd⟩ := h g
  have he : selectorRows a T g = nz (a g) := by simp [selectorRows,hg]
  rw [he] at hs hc
  refine ⟨s,r,hs,hr,fun i hi hn => mem_filter.mpr ⟨mem_univ _,hc i hi hn⟩,?_⟩
  intro k hk u hu hku
  calc
    _ ≤ u.card * min (1/2 : ℝ) (√(A / (100*l*k))) :=
      mul_le_mul_of_nonneg_right hku (by positivity)
    _ = ∑ _i ∈ u, min (1/2 : ℝ) (√(A / (100*l*k))) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hsi,hri⟩ := mem_filter.mp (hu hi)
      have hx : (r i : ℝ)+1 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hri)
      simp only [hd,hsi,↓reduceIte,selectorAmp]
      apply min_le_min le_rfl
      exact sqrt_le_sqrt (div_le_div_of_nonneg_left ha.le (by positivity)
        (mul_le_mul_of_nonneg_left hx (by positivity)))

end
end BoolLift

#print axioms BoolLift.selector_sq
#print axioms BoolLift.program_exists
#print axioms BoolLift.program_closed
#print axioms BoolLift.program_prefix
