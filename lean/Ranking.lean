import Model
import Mathlib.Data.Finset.Max

/-! Zero-based decreasing ranks, with arbitrary but fixed tie breaks. -/
namespace BoolLift
open Finset
open scoped Classical
noncomputable section
variable {I R : Type} [LinearOrder R]

structure Ranking (s : Finset I) (w : I → R) (r : I → ℕ) : Prop where
  lt : ∀ i ∈ s, r i < s.card
  inj : Set.InjOn r (s : Set I)
  antitone : ∀ i ∈ s, ∀ j ∈ s, r i < r j → w j ≤ w i

theorem exists_ranking (s : Finset I) (w : I → R) : ∃ r, Ranking s w r := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨fun _ => 0,by constructor <;> simp⟩
    obtain ⟨a,ha,hm⟩ := exists_min_image s w h
    obtain ⟨r,hr⟩ := ih _ (erase_ssubset ha)
    let t := s.erase a
    have he : s.card = t.card + 1 := (card_erase_add_one ha).symm
    let f i := if i = a then t.card else r i
    have hk (i) (hi : i ∈ s) (hne : i ≠ a) : f i < t.card := by
      rw [show f i = r i by simp [f,hne]]
      exact hr.lt _ (mem_erase.mpr ⟨hne,hi⟩)
    have hfa : f a = t.card := by simp [f]
    refine ⟨f,?_,?_,?_⟩
    · intro i hi
      rw [he]
      by_cases e : i = a
      · rw [e,hfa]; omega
      · exact Nat.lt_succ_of_lt (hk i hi e)
    · intro i hi j hj e
      by_cases ei : i = a
      · by_contra ne
        have ej : j ≠ a := by exact fun hj' => ne (ei.trans hj'.symm)
        have hlt := hk j hj ej
        rw [← e,ei,hfa] at hlt
        exact lt_irrefl _ hlt
      by_cases ej : j = a
      · have hlt := hk i hi ei
        rw [e,ej,hfa] at hlt
        exact (lt_irrefl _ hlt).elim
      exact hr.inj (mem_erase.mpr ⟨ei,hi⟩) (mem_erase.mpr ⟨ej,hj⟩) (by simpa [f,ei,ej] using e)
    · intro i hi j hj e
      by_cases ej : j = a
      · rw [ej]; exact hm i hi
      have ei : i ≠ a := by
        intro h'
        rw [h',hfa] at e
        exact (hk _ hj ej).not_ge e.le
      exact hr.antitone _ (mem_erase.mpr ⟨ei,hi⟩) _ (mem_erase.mpr ⟨ej,hj⟩)
        (by simpa [f,ei,ej] using e)

namespace Ranking
variable {s : Finset I} {w : I → R} {r : I → ℕ} (h : Ranking s w r)
include h

theorem image : s.image r = range s.card := by
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (h.lt _ hi)
  · rw [card_range,card_image_of_injOn h.inj]

theorem sum_rank {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    (∑ i ∈ s, f (r i)) = ∑ k ∈ range s.card, f k := by
  rw [← h.image, sum_image h.inj]

theorem pre_card {k : ℕ} (hk : k ≤ s.card) :
    (s.filter fun i => r i < k).card = k := by
  have hi : Set.InjOn r (↑(s.filter fun i => r i < k) : Set I) :=
    h.inj.mono (show (↑(s.filter fun i => r i < k) : Set I) ⊆ s from filter_subset ..)
  have e : (s.filter fun i => r i < k).image r = range k := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (mem_filter.mp hi).2
    · intro hj
      have hj' : j ∈ s.image r := by rw [h.image]; exact range_mono hk hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj'
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,mem_range.mp hj⟩,rfl⟩
  rw [← card_image_of_injOn hi,e,card_range]

theorem before {i : I} (hi : i ∈ s) :
    (s.filter fun j => r j < r i).card = r i := h.pre_card (h.lt i hi).le

end Ranking
end
end BoolLift
#print axioms BoolLift.exists_ranking
#print axioms BoolLift.Ranking.sum_rank
#print axioms BoolLift.Ranking.before
