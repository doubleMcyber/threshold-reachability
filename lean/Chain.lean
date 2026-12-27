import Match

/-! Successive anticouplings. Preserve the whole earlier input history,
not just the earlier observations. A public random parameter may be
averaged in the one-coordinate hypothesis. -/
namespace BoolLift
open Finset
open scoped Classical
noncomputable section

namespace Coupling
variable {α R : Type} [Fintype α] [Fintype R] {μ : Law α}

def bias (μ : Law α) (f : α → R) (g : α → Bool) (x : α) :=
  |(μ.fiber f (f x)).E (fun y => pm (g y))|

theorem update (D : Coupling μ μ) (f : α → R) (g : α → Bool) :
    ∃ C : Coupling μ μ,
      (∀ F : α × α → ℝ, (∀ z w, f w.1 = f z.1 → f w.2 = f z.2 → F w = F z) →
        C.joint.E F = D.joint.E F) ∧
      C.joint.prob (fun z => g z.1 = g z.2) ≤ μ.E (bias μ f g) := by
  let a (x : α) := μ.fiber f (f x)
  choose m hm using fun z : α × α => anti (a z.1) (a z.2) g g
  let C := D.step a a (μ.resample_fiber f) (μ.resample_fiber f) m
  refine ⟨C,?_,?_⟩
  · intro F hF
    apply D.joint.on_mass
    intro z hz
    change (m z).joint.E F = F z
    rw [← (m z).joint.const (F z)]
    apply Law.on_mass
    intro w hw
    exact hF z w (μ.fiber_support f (μ.label_pos f (D.left_pos hz)) ((m z).left_pos hw))
      (μ.fiber_support f (μ.label_pos f (D.right_pos hz)) ((m z).right_pos hw))
  · let b := bias μ f g
    refine (D.joint.mono (g := fun z => (b z.1 + b z.2) / 2) hm).trans ?_
    rw [Law.div,Law.add,D.left b,D.right b]
    unfold b
    exact le_of_eq (by ring)

end Coupling

namespace Chain
variable {P V R U : Type} [Fintype P] [DecidableEq P] [Fintype V] [Nonempty V]
    [Fintype R]
abbrev Words (P V : Type) := P → V

def past (tag : Words P V → R) (s : Finset P) (x : Words P V) :
    R × (s → V) := (tag x, fun j => x j.val)

omit [Fintype P] [DecidableEq P] [Fintype V] [Nonempty V] [Fintype R] in
theorem past_eq (tag : Words P V → R) (s : Finset P) (x y : Words P V) :
    past tag s x = past tag s y ↔ tag x = tag y ∧ ∀ i ∈ s, x i = y i := by
  simp [past, funext_iff]

def cost (s : Finset P) (f : P → V → Bool) (z : Words P V × Words P V) :=
  ∑ i ∈ s, flag (f i (z.1 i) = f i (z.2 i))

def corr (tag : Words P V → R) (s : Finset P) (i : P) (f : P → V → Bool) :=
  (Law.uniform (Words P V)).E
    (Coupling.bias (Law.uniform (Words P V)) (past tag s) (fun x => f i (x i)))

abbrev Duo (P V : Type) [Fintype P] [DecidableEq P] [Fintype V] [Nonempty V] :=
  Coupling (Law.uniform (Words P V)) (Law.uniform (Words P V))

def Same (tag : Words P V → R) (D : Duo P V) :=
  D.joint.prob (fun z => tag z.1 ≠ tag z.2) = 0

theorem advance (tag : Words P V → R) (D : Duo P V) (he : Same tag D)
    (s : Finset P) (i : P) (hi : i ∉ s) (f : P → V → Bool) :
    ∃ C : Duo P V, Same tag C ∧
      C.joint.E (cost (insert i s) f) ≤ D.joint.E (cost s f) + corr tag s i f := by
  obtain ⟨C,hc,hg⟩ := D.update (past tag s) (fun x => f i (x i))
  refine ⟨C,?_,?_⟩
  · refine (hc (fun z => flag (tag z.1 ≠ tag z.2)) ?_).trans he
    intro z w h1 h2
    rw [((past_eq tag s ..).mp h1).1,((past_eq tag s ..).mp h2).1]
  · have hcost : C.joint.E (cost s f) = D.joint.E (cost s f) := by
      apply hc
      intro z w h1 h2
      apply sum_congr rfl
      intro j hj
      rw [((past_eq tag s ..).mp h1).2 j hj,((past_eq tag s ..).mp h2).2 j hj]
    have heq : cost (insert i s) f = fun z => cost s f z +
        flag (f i (z.1 i) = f i (z.2 i)) := by
      ext z; rw [cost,sum_insert hi,add_comm]; rfl
    rw [heq,Law.add,hcost]
    exact add_le_add le_rfl hg

theorem chain (ρ : Law U) (tag : Words P V → R) (f : U → P → V → Bool)
    (ψ : Finset P → ℝ)
    (h : ∀ s i, i ∉ s → ρ.E (fun u => corr tag s i (f u)) ≤ ψ (insert i s) - ψ s)
    (s : Finset P) :
    ∃ D : U → Duo P V, (∀ u, Same tag (D u)) ∧
      ρ.E (fun u => (D u).joint.E (cost s (f u))) ≤ ψ s - ψ ∅ := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => Coupling.diag _, ?_,?_⟩
    · intro u; simp only [Same,Coupling.diag,Law.prob,Law.map_E,ne_eq,not_true_eq_false,
        flag_no (not_false),Law.const]
    · apply ρ.le; intro u; apply Law.le; intro z; simp [cost]
  | insert i s hi ih =>
    obtain ⟨D,he,hD⟩ := ih
    choose C hC hc using fun u => advance tag (D u) (he u) s i hi (f u)
    refine ⟨C,hC,(ρ.mono hc).trans ?_⟩
    rw [ρ.add]
    linarith [h s i hi]

end Chain
end
end BoolLift
#print axioms BoolLift.Coupling.update
#print axioms BoolLift.Chain.chain
