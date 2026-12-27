import Assemble

/-! The remaining four estimates follow from the experiment before
partner choice. Together these yield the precise HasTrial interface. -/
namespace BoolLift.Net
open Finset Real BoolLift.Tree
open scoped Classical
noncomputable section
variable {n l : ℕ} (E : Frame n l) (C : Circuit (Arc n)) (hl : Big l)
    (μ : Law (Scene l)) (hs : Stats E C hl μ)

theorem open_upper (f : Round l → ℝ) (g : Opening l → ℝ)
    (h : ∀ u z, f (roundOf u z) ≤ g u) : (scheme E C hl μ).trial.E f ≤ (opening μ).E g := by
  rw [run_E]
  exact Law.mono _ (fun u => Law.le _ (h u))

theorem scene_upper (f : Round l → ℝ) (g : Scene l → ℝ)
    (h : ∀ u z, f (roundOf u z) ≤ g u.1) : (scheme E C hl μ).trial.E f ≤ μ.E g := by
  refine (open_upper E C hl μ f (fun u => g u.1) h).trans_eq ?_
  simp only [opening,Law.pair_E,Law.const]

include hs

theorem pivot_estimate :
    (scheme E C hl μ).trial.E (fun w => ((((scheme E C hl μ).layout w).PivotSet C).card:ℝ))
      ≤ limit C l := by
  refine (scene_upper E C hl μ _ _ ?_).trans hs.cap
  intro u z
  rw [round_grid]
  exact Nat.cast_le.mpr (pivot_count E C hl u.1 z)

theorem multi_estimate (g : Gate C) :
    (scheme E C hl μ).trial.prob (fun w =>
      ((scheme E C hl μ).layout w).Multi C g ∧
      ((scheme E C hl μ).layout w).Moves C (Protocol.data w) g) ≤
      (C.rawFan g).card * (6400 / ((radius l:ℝ)*√(radius l))) := by
  refine (open_upper E C hl μ _ _ ?_).trans (hs.variableGate g)
  intro u z
  exact flag_imp (multi_event E C hl u.1 u.2 g z)

theorem direct_estimate (i : Arc n) :
    (scheme E C hl μ).trial.prob (fun w =>
      ∃ b, ((scheme E C hl μ).layout w).wire i = .pivot b) ≤ 2/(radius l:ℝ)^2 := by
  let P (e : Scene l) := (E.byte i).pivotAt = some e.d
  refine (scene_upper E C hl μ _ (fun e => flag (P e)) ?_).trans ?_
  · intro u z
    apply flag_imp
    rintro ⟨b,hb⟩
    exact u.1.atom_pivot z _ _ _ hb
  · cases h : (E.byte i).pivotAt with
    | none =>
      have he (e : Scene l) : ¬P e := by simp [P,h]
      simp only [flag_no (he _),Law.const]
      positivity
    | some d =>
      refine le_trans ?_ (hs.single d)
      apply Law.prob_mono
      intro e h'
      exact Option.some.inj (h'.symm.trans h)

theorem swing_estimate (g : Gate C) :
    (scheme E C hl μ).trial.prob (fun w =>
      ((scheme E C hl μ).layout w).swing C (Protocol.data w) g) ≤
      6400 * √(limit C l) / (radius l:ℝ)^2 := by
  rw [Law.prob,run_E]
  refine le_trans (le_of_eq ?_) (hs.reference g)
  apply Law.congr
  intro u
  let D := chooseSuite E C hl u.1 u.2
  rw [← start_map D]
  apply Law.prob_congr (joint D)
  intro z
  exact swing_event E C hl u.1 u.2 g z

theorem estimates (hc : Exact C) :
    (scheme E C hl μ).Estimates C (1/16) ((radius l:ℝ)^2/128) (limit C l)
      (6400 / ((radius l:ℝ)*√(radius l))) (2/(radius l:ℝ)^2)
      (6400 * √(limit C l) / (radius l:ℝ)^2) where
  failure := failure E C hl μ hc hs
  lost := missed_estimate E C hl μ hs
  pivots := pivot_estimate E C hl μ hs
  multiple g hg := multi_estimate E C hl μ hs ⟨g,hg⟩
  direct := direct_estimate E C hl μ hs
  swing g hg := swing_estimate E C hl μ hs ⟨g,hg⟩

theorem trial_of_stats (hc : Exact C) : HasTrial C l 6400 :=
  ⟨Cell l,Dim l,Public l,Book l,inferInstance,inferInstance,scheme E C hl μ,
    dim_card l,cell_card l,fun _ => options_card hl,estimates E C hl μ hs hc⟩

end
end BoolLift.Net
#print axioms BoolLift.Net.estimates
#print axioms BoolLift.Net.trial_of_stats
