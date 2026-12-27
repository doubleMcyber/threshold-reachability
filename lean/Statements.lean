import Layers
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace BoolLift
noncomputable section

/-- Logarithms in both manuscripts have base two. -/
def lg (x : ℝ) := Real.logb 2 x

/-- Number of adjacency entries, including the diagonal. -/
def inputSize (n : ℕ) : ℝ := (n : ℝ)^2

def Exact {n : ℕ} (C : Circuit (Arc n)) : Prop := ∀ x, C.run x = reach x

def rate3 (N : ℝ) : ℝ := N ^ (5/3 : ℝ) / (lg N) ^ (4/3 : ℝ)

/-- Depth-three manuscript, display (1). -/
def DepthThreeStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ C : Circuit (Arc n), C.depth ≤ 3 → Exact C →
      c * rate3 (inputSize n) ≤ (C.W : ℝ)

def LayerBound {ι : Type} (n c₁ c₂ : ℝ) (C : Circuit ι) : Prop :=
  c₁ * n ^ (7/2 : ℝ) / lg n ≤ (C.B : ℝ) ∨
  c₂ * n^4 / (lg n)^2 ≤ (C.M : ℝ) + (C.F : ℝ) * (lg n + Real.sqrt C.B / n)

/-- Depth-three manuscript, display (2). All constants precede n and C.
Quantifying over pruned circuits includes every possible pruned result. -/
def LayerStatement : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ C : Circuit (Arc n), C.depth ≤ 3 → Exact C → C.Pruned →
      LayerBound n c₁ c₂ C

end
end BoolLift
#print axioms BoolLift.DepthThreeStatement
#print axioms BoolLift.LayerStatement
