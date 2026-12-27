import Model

namespace BoolLift
open Finset
open scoped Classical
noncomputable section

/-- A cut invariant eliminates all loops and back edges. -/
theorem reach_three (x : Bits (Arc 3)) :
    reach x = (x (0,2) || (x (0,1) && x (1,2))) := by
  rw [Bool.eq_iff_iff, reach_iff x 0 2 rfl rfl, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · intro q
    have cut : ∀ {v : Fin 3}, Walk x 0 v →
        v = 0 ∨ (v = 1 ∧ x (0,1) = true) ∨
        (x (0,2) = true ∨ (x (0,1) = true ∧ x (1,2) = true)) := by
      intro v p
      induction p with
      | refl => exact .inl rfl
      | @tail i j _ h ih =>
        change x (i,j) = true at h
        have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases ih with rfl | ⟨rfl,h1⟩ | h2
        · rcases hj with rfl | rfl | rfl
          · exact .inl rfl
          · exact .inr (.inl ⟨rfl,h⟩)
          · exact .inr (.inr (.inl h))
        · rcases hj with rfl | rfl | rfl
          · exact .inl rfl
          · exact .inr (.inl ⟨rfl,h1⟩)
          · exact .inr (.inr (.inr ⟨h1,h⟩))
        · exact .inr (.inr h2)
    simpa using cut q
  · rintro (e | ⟨a,b⟩)
    · exact .single e
    · exact .tail (.single (b := (1 : Fin 3)) a) b

namespace Example
def fan : ℕ → Finset (Src (Arc 3))
  | 0 => {.inl (0,1), .inl (1,2)}
  | 1 => {.inr 0, .inl (0,2)}
  | 2 => {.inr 1, .inr 0}
  | _ => ∅

/-- Gate 0 computes the two-edge path. Gate 1 adds the direct arc.
Gate 2 accepts either, with a second use of gate 0 at this recipient. -/
def three : Circuit (Arc 3) where
  gates := {0,1,2}
  output := .inr 2
  fan := fan
  bias g := if g = 0 then -2 else -1
  first _ _ := 1
  more g s := if g = 2 ∧ s = .inr 0 then [1] else []
  earlier := by
    rintro (_|_|_|k) h p <;> simp [fan] at p <;> omega
  closed := by
    intro g hg h p
    simp at hg
    rcases hg with rfl|rfl|rfl <;> simp [fan] at p ⊢ <;> omega
  outValid := by simp_all

theorem three_depth : three.depth = 3 := by
  unfold Circuit.depth
  have a : three.depthAt (.inr 0) = 1 := by
    rw [Circuit.depth_gate]; simp [three, fan]
  have b : three.depthAt (.inr 1) = 2 := by
    rw [Circuit.depth_gate]
    change (fan 1).sup three.depthAt + 1 = 2
    simp [fan, a]
  have c : three.depthAt (.inr 2) = 3 := by
    rw [Circuit.depth_gate]
    change (fan 2).sup three.depthAt + 1 = 3
    simp [fan, a, b]
  change ({0,1,2} : Finset ℕ).sup (fun g => three.depthAt (.inr g)) = _
  simp [a,b,c]

theorem three_W : three.W = 7 := by
  norm_num [Circuit.W, Circuit.incoming, Circuit.cost, three, fan, Finset.sum_insert]

theorem three_run (x : Bits (Arc 3)) : three.run x = reach x := by
  have a : three.eval x (.inr 0) = (x (0,1) && x (1,2)) := by
    rw [Circuit.eval_gate]
    simp [Circuit.score, Circuit.weighted, Circuit.wt, three, fan, Finset.sum_insert]
    cases x (0,1) <;> cases x (1,2) <;> norm_num [accept]
  have b : three.eval x (.inr 1) = (x (0,2) || (x (0,1) && x (1,2))) := by
    rw [Circuit.eval_gate]
    change accept (-1 + ∑ s ∈ fan 1, three.wt 1 s * bit (three.eval x s)) = _
    have w (s) : three.wt 1 s = 1 := by simp [Circuit.wt, three]
    simp [fan, Finset.sum_insert, w, a]
    cases x (0,2) <;> cases (x (0,1) && x (1,2)) <;> norm_num [accept]
  change three.eval x (.inr 2) = _
  rw [Circuit.eval_gate, reach_three]
  change accept (-1 + ∑ s ∈ fan 2, three.wt 2 s * bit (three.eval x s)) = _
  have w : three.wt 2 (.inr 0) = 2 := by norm_num [Circuit.wt, three]
  have v : three.wt 2 (.inr 1) = 1 := by norm_num [Circuit.wt, three]
  simp [fan, Finset.sum_insert, w, v, a, b]
  cases x (0,2) <;> cases (x (0,1) && x (1,2)) <;> norm_num [accept]

theorem witness : ∃ C : Circuit (Arc 3), C.depth = 3 ∧ C.W = 7 ∧ ∀ x, C.run x = reach x :=
  ⟨three, three_depth, three_W, three_run⟩

end Example
end
end BoolLift

#print axioms BoolLift.reach_three
#print axioms BoolLift.Example.three_depth
#print axioms BoolLift.Example.three_W
#print axioms BoolLift.Example.three_run
#print axioms BoolLift.Example.witness
