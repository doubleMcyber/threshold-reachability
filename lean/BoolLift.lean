import SelectorStats

/-! Depth-three lower bounds. The constants precede the input size and
the circuit. No stochastic or combinatorial hypothesis is left over. -/
namespace BoolLift

theorem fixed_trial {n l : ℕ} (hl : Big l) (hs : InScale n l)
    (C : Circuit (Arc n)) (he : Exact C) (hp : C.Pruned)
    (hb : Small C l (radius l) 1) : HasTrial C l 6400 := by
  obtain ⟨E⟩ := Net.frame_exists hs
  obtain ⟨P⟩ := Net.design_exists E C hl hp hb
  exact Net.trial_of_stats E C hl (P.experiment hl) (P.stats hl) he

theorem trials : TrialsExist :=
  ⟨6400,by norm_num,32768,fun _ hl _ hs C _ he hp => fixed_trial hl hs C he hp⟩

/-- Display (2) for every pruned exact circuit of depth at most three. -/
theorem layer_bound : LayerStatement := layer_of_trials trials

/-- Display (1) for every exact circuit of depth at most three. -/
theorem depth_three : DepthThreeStatement := depthThree_of_layer layer_bound

/-- The bound with the rate, logarithm, input count and exactness
unfolded, so the order of quantifiers is visible at the endpoint. -/
theorem depth_three_explicit :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ C : Circuit (Fin n × Fin n), C.depth ≤ 3 →
        (∀ x, C.run x = reach x) →
        c * (((n:ℝ)^2) ^ (5/3 : ℝ) / (Real.logb 2 ((n:ℝ)^2)) ^ (4/3 : ℝ))
          ≤ (C.W : ℝ) :=
  depth_three

theorem layer_bound_explicit :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ C : Circuit (Fin n × Fin n), C.depth ≤ 3 →
        (∀ x, C.run x = reach x) → C.Pruned →
        c₁ * (n:ℝ) ^ (7/2 : ℝ) / Real.logb 2 n ≤ (C.B : ℝ) ∨
        c₂ * (n:ℝ)^4 / (Real.logb 2 n)^2 ≤
          (C.M : ℝ) + (C.F : ℝ) * (Real.logb 2 n + Real.sqrt C.B / n) :=
  layer_bound

end BoolLift
#print axioms BoolLift.fixed_trial
#print axioms BoolLift.trials
#print axioms BoolLift.layer_bound
#print axioms BoolLift.depth_three
#print axioms BoolLift.depth_three_explicit
#print axioms BoolLift.layer_bound_explicit
