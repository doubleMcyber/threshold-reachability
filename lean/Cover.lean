import Decoys

namespace BoolLift
open Finset
open scoped Classical
noncomputable section

theorem swing_window {b u z : ℝ}
    (h : accept (b + z + u) ≠ accept (b + z)) :
    u ≠ 0 ∧ Window (-b - max u 0) |u| z := by
  have hu : u ≠ 0 := by intro e; simp [e] at h
  refine ⟨hu,?_⟩
  have he : (0 ≤ b + z + u ∧ b + z < 0) ∨ (b + z + u < 0 ∧ 0 ≤ b + z) := by
    cases e : accept (b+z) with
    | true =>
      right; rw [← accept_true, ← accept_false]
      exact ⟨by simp [e] at h ⊢; exact h,e⟩
    | false =>
      left; rw [← accept_true, ← accept_false]
      exact ⟨by simp [e] at h ⊢; exact h,e⟩
  unfold Window
  rcases lt_or_gt_of_ne hu with hn|hp
  · rw [max_eq_right hn.le,abs_of_neg hn]
    rcases he with he | he <;> constructor <;> linarith
  · rw [max_eq_left hp.le,abs_of_pos hp]
    rcases he with he | he <;> constructor <;> linarith

/-- Cover by successive half-open intervals, in any fixed order. The
centers are allowed to depend on the lengths but not the random outcome. -/
theorem cover {Ω J : Type} (μ : Law Ω) (f : Ω → ℝ)
    (s : Finset J) (w c : J → ℝ)
    (h : ∀ j ∈ s, ∀ t, μ.prob (fun x => Window t (w j) (f x)) ≤ c j)
    (t v : ℝ) (hv : v ≤ ∑ j ∈ s, w j) :
    μ.prob (fun x => Window t v (f x)) ≤ ∑ j ∈ s, c j := by
  induction s using Finset.induction_on generalizing t v with
  | empty =>
    simp only [sum_empty] at hv ⊢
    apply μ.le
    intro x
    have : ¬Window t v (f x) := by unfold Window; intro p; linarith
    exact (flag_no this).le
  | @insert j s hj ih =>
    rw [sum_insert hj] at hv ⊢
    have h1 := h j (mem_insert_self ..) t
    have h2 := ih (fun i hi => h i (mem_insert_of_mem hi)) (t+w j) (v-w j) (by linarith)
    refine le_trans (μ.prob_mono ?_) ((μ.prob_or _ _).trans (add_le_add h1 h2))
    intro x hx
    unfold Window at *
    by_cases e : f x < t+w j
    · exact .inl ⟨hx.1,e⟩
    · exact .inr ⟨le_of_not_gt e,by linarith⟩

theorem cover_equal {Ω : Type} (μ : Law Ω) (f : Ω → ℝ) {c d : ℝ}
    (h : ∀ t, μ.prob (fun x => Window t d (f x)) ≤ c)
    (t v : ℝ) (k : ℕ) (hv : v ≤ k*d) :
    μ.prob (fun x => Window t v (f x)) ≤ k*c := by
  simpa using cover μ f (range k) (fun _ => d) (fun _ => c) (fun _ _ => h) t v (by simpa using hv)

end
end BoolLift
#print axioms BoolLift.swing_window
#print axioms BoolLift.cover
