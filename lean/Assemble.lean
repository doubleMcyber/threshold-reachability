import Events
import Reduction

/-! Public randomness consists of the physical setup and an independent
uniform reference. All partner information is paid for. -/
namespace BoolLift.Net
open Finset Real BoolLift.Tree
open scoped Classical
noncomputable section
variable {n l : ℕ}
abbrev Payload (l : ℕ) := Bits (Cell l)
abbrev Public (l : ℕ) := Scene l × Book l
abbrev Round (l : ℕ) := Trial (Public l) (Cell l) (Book l)
abbrev Opening (l : ℕ) := Scene l × Payload l

def limit (C : Circuit (Arc n)) (l : ℕ) := delta C.B l (radius l)

def opening (μ : Law (Scene l)) := μ.pair (Law.uniform (Payload l))
def roundOf (u : Opening l) (z : Duplex l) : Round l := ((u.1,start z),u.2,finish z)

variable (E : Frame n l) (C : Circuit (Arc n)) (hl : Big l) (μ : Law (Scene l))

def scheme (hl : Big l) (μ : Law (Scene l)) :
    Protocol (Arc n) (Cell l) (Dim l) (Public l) (Book l) where
  publicLaw := μ.pair (Law.uniform (Book l))
  options _ := univ
  grid a y := a.1.grid E hl (zip a.2 y)
  choose a X := partner (chooseSuite E C hl a.1 X) a.2

private theorem uniform_congr {α : Type} [Nonempty α] {a b : Fintype α}
    {f g : α → ℝ} (h : ∀ x, f x = g x) :
    (@Law.uniform α a _).E f = (@Law.uniform α b _).E g := by
  rw [Subsingleton.elim a b,funext h]

theorem run_E (f : Round l → ℝ) :
    (scheme E C hl μ).trial.E f =
      (opening μ).E (fun u => (joint (chooseSuite E C hl u.1 u.2)).E (fun z => f (roundOf u z))) := by
  rw [Protocol.trial_E]
  simp only [scheme,opening,Law.pair_E]
  apply μ.congr
  intro e
  rw [Law.swap]
  apply uniform_congr
  intro X
  exact partner_E (chooseSuite E C hl e X) (fun z => f (roundOf (e,X) z))

theorem round_grid (u : Opening l) (z : Duplex l) :
    (scheme E C hl μ).layout (roundOf u z) = u.1.grid E hl z := rfl

theorem bad_iff (hc : Exact C) (u : Opening l) (z : Duplex l) :
    (scheme E C hl μ).bad C (roundOf u z) ↔ ¬(u.1.grid E hl z).Stable C u.2 := by
  rw [Protocol.bad,round_grid]
  change (¬(finish z ∈ (univ : Finset (Book l)) ∧ (u.1.grid E hl z).Answers C u.2 ∧ _)) ↔ _
  simp only [mem_univ,true_and,Scene.answers _ E hl _ hc]
  rfl

structure Stats (E : Frame n l) (C : Circuit (Arc n)) (hl : Big l) (μ : Law (Scene l)) : Prop where
  large : (opening μ).prob (fun u => ¬shortList E C hl u.1 u.2) ≤ 1/1024
  cap : μ.E (fun e => ((readSet (rawY E C) e.d).card : ℝ)) ≤ limit C l
  variableGate : ∀ g : Gate C, (opening μ).prob (fun u => possible E C hl u.1 u.2 g) ≤
    (C.rawFan g).card * (6400 / ((radius l:ℝ)*√(radius l)))
  single : ∀ d, μ.prob (fun e => e.d = d) ≤ 2/(radius l:ℝ)^2
  reference : ∀ g : Gate C, (opening μ).E (fun u =>
    (Law.uniform (Book l)).prob (fun w => switches E C hl u.1 u.2 w g)) ≤
      6400 * √(limit C l) / (radius l:ℝ)^2

theorem failure (hc : Exact C) (hs : Stats E C hl μ) :
    (scheme E C hl μ).trial.prob ((scheme E C hl μ).bad C) ≤ 1/16 := by
  rw [Law.prob,run_E]
  refine le_trans ((opening μ).mono (g := fun u =>
    1/1024 + flag (¬shortList E C hl u.1 u.2)) ?_) ?_
  · intro u
    simp only [bad_iff E C hl μ hc]
    by_cases h : shortList E C hl u.1 u.2
    · rw [flag_no (not_not.mpr h),add_zero]
      exact (chosen E C hl u.1 u.2 h).1
    · rw [flag_yes h]
      exact Law.le _ (fun _ => (flag_le _).trans (by norm_num))
  · rw [Law.add,Law.const]
    have ht := hs.large
    unfold Law.prob at ht
    linarith

theorem missed_estimate (hs : Stats E C hl μ) :
    (scheme E C hl μ).trial.E (fun w => (((scheme E C hl μ).layout w).missed.card : ℝ)) ≤
      (radius l:ℝ)^2 / 128 := by
  rw [run_E]
  let m := (radius l:ℝ)^2
  refine le_trans ((opening μ).mono (g := fun u =>
    m/1024 + m * flag (¬shortList E C hl u.1 u.2)) ?_) ?_
  · intro u
    simp only [round_grid,Scene.missed_count]
    by_cases h : shortList E C hl u.1 u.2
    · rw [flag_no (not_not.mpr h),mul_zero,add_zero]
      exact (chosen E C hl u.1 u.2 h).2
    · rw [flag_yes h,mul_one]
      have : 0 ≤ m := sq_nonneg _
      exact (Law.le _ loss_le).trans (le_add_of_nonneg_left (by positivity))
  · rw [Law.add,Law.const,Law.mul]
    have ht := mul_le_mul_of_nonneg_left hs.large (show 0 ≤ m by exact sq_nonneg _)
    unfold Law.prob at ht
    change _ ≤ m / 128
    linarith [show 0 ≤ m from sq_nonneg _]

end
end BoolLift.Net
#print axioms BoolLift.Net.run_E
#print axioms BoolLift.Net.failure
#print axioms BoolLift.Net.missed_estimate
