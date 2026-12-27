import Ranking
import Decoys

/-! Shared allocation argument for both arrays. A rank is assigned in
the list of positions available when a row was processed. Subsequent
closures do not delete earlier amplitudes. -/
namespace BoolLift
open Finset
open scoped Classical
noncomputable section

variable {G I : Type} [Fintype G]

def load (d : G → I → ℝ) (i : I) := ∑ g, (d g i)^2

def Assigned (s : G → Finset I) (w : G → I → ℝ) (p : G → ℕ → ℝ)
    (d : G → I → ℝ) (g : G) : Prop :=
  ∃ (t : Finset I) (r : I → ℕ), t ⊆ s g ∧ Ranking t (w g) r ∧
    (∀ i ∈ s g, i ∉ t → 1/2 ≤ load d i) ∧
    (∀ i, d g i = if i ∈ t then p g (r i) else 0)

theorem greedy_partial (s : G → Finset I) (w : G → I → ℝ) (p : G → ℕ → ℝ)
    (h : ∀ g j, 0 ≤ p g j ∧ p g j ≤ 1/2) (u : Finset G) :
    ∃ d : G → I → ℝ, Allocation d ∧ (∀ g ∉ u, ∀ i, d g i = 0) ∧
      ∀ g ∈ u, Assigned s w p d g := by
  induction u using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 0,?_,by simp,by simp⟩
    constructor <;> simp
  | @insert g u hg ih =>
    obtain ⟨d,hd,hzero,hh⟩ := ih
    let t := (s g).filter fun i => load d i < 1/2
    obtain ⟨r,hr⟩ := exists_ranking t (w g)
    let b i := if i ∈ t then p g (r i) else 0
    let d' j i := if j = g then b i else d j i
    have a (i) : d' g i = b i := by simp [d']
    have e (j) (hj : j ≠ g) (i) : d' j i = d j i := by simp [d',hj]
    have hb (i) : 0 ≤ b i ∧ b i ≤ 1/2 := by
      unfold b; split
      · exact h g _
      · norm_num
    have hstep (i) : load d' i = load d i + (b i)^2 := by
      have aux : ∀ j, (d' j i)^2 = (d j i)^2 + if j = g then (b i)^2 else 0 := by
        intro j
        by_cases ej : j = g
        · subst j; simp [a,hzero g hg]
        · simp [e j ej,ej]
      simp only [load,aux,sum_add_distrib]
      simp
    have hmono (i) : load d i ≤ load d' i := by
      rw [hstep]; exact le_add_of_nonneg_right (sq_nonneg _)
    refine ⟨d',⟨?_,?_⟩,?_,?_⟩
    · intro j i
      by_cases ej : j = g
      · rw [ej,a]; exact (hb i).1
      · rw [e _ ej]; exact hd.nn _ _
    · intro i
      change load d' i ≤ 1
      rw [hstep]
      by_cases hi : i ∈ t
      · have hu := (mem_filter.mp hi).2
        nlinarith [hb i]
      · simpa [b,hi] using (show load d i ≤ 1 from hd.load i)
    · intro j hj i
      have hne := not_or.mp (mt mem_insert.mpr hj)
      rw [e _ hne.1,hzero _ hne.2]
    · intro j hj
      rcases mem_insert.mp hj with ej | hj
      · subst j
        refine ⟨t,r,filter_subset ..,hr,?_,a⟩
        intro i hsi ht
        exact le_trans (le_of_not_gt (fun hi => ht (mem_filter.mpr ⟨hsi,hi⟩))) (hmono i)
      · have hjg : j ≠ g := by intro ej; subst j; contradiction
        obtain ⟨v,q,hv,hq,ho,hb'⟩ := hh j hj
        exact ⟨v,q,hv,hq,fun i hi hn => (ho i hi hn).trans (hmono i),
          fun i => (e _ hjg i).trans (hb' i)⟩

theorem greedy (s : G → Finset I) (w : G → I → ℝ) (p : G → ℕ → ℝ)
    (h : ∀ g j, 0 ≤ p g j ∧ p g j ≤ 1/2) :
    ∃ d : G → I → ℝ, Allocation d ∧ ∀ g, Assigned s w p d g := by
  obtain ⟨d,hd,_,hh⟩ := greedy_partial s w p h univ
  exact ⟨d,hd,fun g => hh _ (mem_univ g)⟩

variable [Fintype I]

def closedCols (d : G → I → ℝ) := univ.filter fun i => 1/2 ≤ load d i

theorem row_load {s : G → Finset I} {w : G → I → ℝ} {p : G → ℕ → ℝ}
    {d : G → I → ℝ} {g : G} (h : Assigned s w p d g) :
    ∑ i, (d g i)^2 ≤ ∑ j ∈ range (s g).card, p g j ^ 2 := by
  obtain ⟨t,r,ht,hr,_,hb⟩ := h
  calc
    _ = ∑ i ∈ t, (p g (r i))^2 := by
      rw [← sum_subset (subset_univ t) (f := fun i => (d g i)^2)
        (fun i _ hi => by simp [hb,hi])]
      exact sum_congr rfl fun i hi => by rw [hb,ite_eq_left hi]
    _ = ∑ j ∈ range t.card, p g j ^ 2 := hr.sum_rank (fun j => p g j ^ 2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (card_le_card ht))
      (fun _ _ _ => sq_nonneg _)

theorem closed_count (d : G → I → ℝ) :
    ((closedCols d).card : ℝ) ≤ 2 * ∑ g, ∑ i, (d g i)^2 := by
  calc
    _ = ∑ _i ∈ closedCols d, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ closedCols d, 2 * load d i := by
      refine sum_le_sum fun i hi => ?_
      linarith [(mem_filter.mp hi).2]
    _ ≤ ∑ i, 2 * load d i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))
    _ = _ := by rw [← mul_sum]; unfold load; rw [sum_comm]

end
end BoolLift
#print axioms BoolLift.greedy
#print axioms BoolLift.row_load
#print axioms BoolLift.closed_count
