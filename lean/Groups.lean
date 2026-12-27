import Paired
import Bins

/-! Uniform reference and partner words, with rank stability for every
marked gate at every real cutoff depending on the first half only. -/
namespace BoolLift.Tree
open Finset Real
open scoped Classical
noncomputable section
variable {l : ℕ} {G : Type} {i : Level l}

def bins (l : ℕ) := radius l ^ 12
theorem bins_pos (l : ℕ) : 0 < bins l := pow_pos (radius_pos _) 12

def record (H : Finset G) (a : G → Half i → ℝ) (v : Half i) (g : H) : Fin (bins l) :=
  Bins.bin (bins_pos l) (a g.val) v

theorem record_bits (l : ℕ) (H : Finset G) :
    log (Fintype.card (H → Fin (bins l))) ≤ 12 * (l:ℝ) * H.card := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow,Real.log_pow,
    bins,Nat.cast_pow,Real.log_pow,log_radius]
  push_cast
  linarith [mul_le_mul_of_nonneg_left log_two_le
    (by positivity : 0 ≤ (l:ℝ) * H.card)]

structure Ready (H : Finset G) (a : G → Half i → ℝ) (D : Matching i) : Prop where
  reach : D.joint.E (agree i) ≤ quota i
  switch : ∀ g ∈ H, ∀ b : Half i → ℝ, D.joint.prob (fun z =>
      accept (b z.1.1 + a g z.1.2) ≠ accept (b z.2.1 + a g z.2.2)) ≤ 2/(radius l:ℝ)^12

theorem ready (hl : Big l) (H : Finset G) (a : G → Half i → ℝ) :
    ∃ D : Matching i, Fits l H → Ready H a D := by
  by_cases hf : Fits l H
  case neg => exact ⟨Coupling.diag _,fun e => (hf e).elim⟩
  obtain ⟨D,hD,hq⟩ := paired hl hf (record H a) (record_bits l H)
  refine ⟨D,fun _ => ⟨hq,?_⟩⟩
  intro g hg b
  let P (w : Word i) := Bins.splitAt (bins_pos l) (a g) (b w.1) w.2
  have he : D.joint.prob (fun z => P z.1) ≤ 2/(radius l:ℝ)^12 := by
    rw [Law.prob,D.left (fun w => flag (P w)),Law.uniform_pair (Half i) (Half i),Law.pair_E]
    apply Law.le
    intro u
    have h := Bins.split_rate (bins_pos l) (a g) (b u)
    rw [show (bins l:ℝ) = (radius l:ℝ)^12 by simp [bins]] at h
    exact h
  refine le_trans (D.joint.on_mass_le ?_) he
  intro z hz
  apply flag_imp
  intro h
  obtain ⟨hu,ht⟩ := hD z hz
  refine ⟨z.2.2,congrFun ht ⟨g,hg⟩,?_⟩
  dsimp only at h
  rw [← hu] at h
  exact h

end
end BoolLift.Tree
#print axioms BoolLift.Tree.ready
