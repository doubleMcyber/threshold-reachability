import Protocol

/-! All remaining probabilistic estimates used by the finite contradiction.
They are unconditional over the stated trial, including failures. -/
namespace BoolLift.Protocol
open Finset
open scoped Classical
noncomputable section
variable {ι A D Ω J : Type} [Fintype A] (P : Protocol ι A D Ω J) (C : Circuit ι)

structure Estimates (fail miss delta gamma a b : ℝ) : Prop where
  failure : P.trial.prob (P.bad C) ≤ fail
  lost : P.trial.E (fun w => ((P.layout w).missed.card : ℝ)) ≤ miss
  pivots : P.trial.E (fun w => (((P.layout w).PivotSet C).card : ℝ)) ≤ delta
  multiple : ∀ g ∈ C.bottom, P.trial.prob (fun w =>
    (P.layout w).Multi C g ∧ (P.layout w).Moves C (data w) g) ≤ (C.rawFan g).card * gamma
  direct : ∀ i, P.trial.prob (fun w => ∃ t, (P.layout w).wire i = .pivot t) ≤ a
  swing : ∀ j ∈ C.bottom, P.trial.prob (fun w => (P.layout w).swing C (data w) j) ≤ b

def estimateCost {ι : Type} (C : Circuit ι) (l m fail miss delta gamma a b : ℝ) :=
  m * fail + (256*l) * (delta + C.B * gamma) +
    (256*l^2) * (C.M * a + C.F * b) + 8 * miss

theorem upper (hp : C.Pruned) (l m : ℕ) {fail miss delta gamma a b : ℝ}
    (h : P.Estimates C fail miss delta gamma a b) :
    P.trial.E (P.loss C l m) ≤ estimateCost C l m fail miss delta gamma a b := by
  have hr := Charge.records P.trial C P.layout data hp h.pivots h.multiple
  have hi := Charge.reference P.trial C P.layout data hp h.direct h.swing
  unfold loss estimateCost
  rw [P.trial.add, P.trial.add, P.trial.add, P.trial.mul, P.trial.mul, P.trial.mul, P.trial.mul]
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h.failure (by positivity))
    (mul_le_mul_of_nonneg_left hr (by positivity)))
    (mul_le_mul_of_nonneg_left hi (by positivity)))
    (mul_le_mul_of_nonneg_left h.lost (by positivity))

/-- Main finite estimate. No requirement that adaptive choices are
independent of the payload, or that different gate events are independent. -/
theorem necessary [Fintype D] (hp : C.Pruned) (hd : C.depth ≤ 3)
    {o : ℕ} (ho : C.output = .inr o)
    {l m : ℕ} (hl : 1 ≤ l) (hm : 4 ≤ m) (hn : NameBudget C l)
    (hdim : Fintype.card D = 2*l) (hdata : Fintype.card A = m)
    (hopt : ∀ z, (P.options z).card ≤ 2^(m/8))
    {fail miss delta gamma a b : ℝ} (h : P.Estimates C fail miss delta gamma a b) :
    (m : ℝ)/2 ≤ estimateCost C l m fail miss delta gamma a b :=
  (P.lower C hp hd ho hl hm hn hdim hdata hopt).trans (P.upper C hp l m h)

end
end BoolLift.Protocol
#print axioms BoolLift.Protocol.upper
#print axioms BoolLift.Protocol.necessary
