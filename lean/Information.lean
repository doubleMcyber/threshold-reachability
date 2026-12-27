import Entropy

/-! Exact entropy accounting for finite observations. -/
namespace BoolLift
open Finset Real
open scoped Classical
noncomputable section
namespace Law
variable {α β γ δ : Type} [Fintype α] [Fintype β] (μ : Law α)

omit [Fintype α] [Fintype β] in
theorem entropy_injective {f : α → β} (h : Function.Injective f) :
    (μ.map f).entropy = μ.entropy := by
  unfold entropy
  rw [map_E]
  apply μ.congr
  intro x
  rw [map_mass,μ.prob_congr (q := fun z => z = x) (fun _ => h.eq_iff)]
  rfl

theorem entropy_unif (α : Type) [Fintype α] [Nonempty α] :
    (uniform α).entropy = log (Fintype.card α) := by
  simp only [entropy,uniform_mass,Real.log_inv,neg_neg,const]

omit [Fintype β] in
theorem label_chain (f : α → β) (g : α → γ) (h : α → δ)
    (e : ∀ x y, h x = h y ↔ f x = f y ∧ g x = g y)
    {x : α} (hx : 0 < μ.mass x) :
    ((μ.fiber f (f x)).map g).mass (g x) =
      (μ.map h).mass (h x) / (μ.map f).mass (f x) := by
  rw [map_mass,prob,fiber_E μ f (μ.label_pos f hx)]
  refine congrArg (· / (μ.map f).mass (f x)) (μ.congr ?_)
  intro y
  rw [← flag_and,← e]; rfl

theorem entropy_chain (f : α → β) (g : α → γ) (h : α → δ)
    (e : ∀ x y, h x = h y ↔ f x = f y ∧ g x = g y) :
    μ.E (fun x => ((μ.fiber f (f x)).map g).entropy) =
      (μ.map h).entropy - (μ.map f).entropy := by
  let F (b : β) (x : α) := -log (((μ.fiber f b).map g).mass (g x))
  change (μ.map f).E (fun b => (μ.fiber f b).E (F b)) = _
  rw [μ.disintegrate f F,entropy,entropy,map_E,map_E,← μ.sub]
  apply μ.on_mass
  intro x hx
  unfold F
  rw [μ.label_chain f g h e hx,
    Real.log_div (μ.label_pos h hx).ne' (μ.label_pos f hx).ne']
  ring
end Law

namespace Chain
variable {P V R U : Type} [Fintype P] [DecidableEq P] [Fintype V] [Nonempty V]
    [Fintype R] (tag : Words P V → R)

def inspectAt (s : Finset P) (i : P) (x : Words P V) : Law V :=
  ((Law.uniform (Words P V)).fiber (past tag s) (past tag s x)).map (fun y => y i)

def used (s : Finset P) : ℝ :=
  s.card * log (Fintype.card V) - ((Law.uniform (Words P V)).map (past tag s)).entropy

theorem extra (s : Finset P) (i : P) (hi : i ∉ s) :
    (Law.uniform (Words P V)).E (fun x => (inspectAt tag s i x).deficit) =
      used tag (insert i s) - used tag s := by
  have h (x y : Words P V) : past tag (insert i s) x = past tag (insert i s) y ↔
      past tag s x = past tag s y ∧ x i = y i := by
    rw [past_eq,past_eq]
    simp only [mem_insert]
    constructor
    · exact fun ⟨h,k⟩ => ⟨⟨h,fun j hj => k j (.inr hj)⟩,k i (.inl rfl)⟩
    · rintro ⟨⟨h,k⟩,e⟩
      exact ⟨h,fun j hj => hj.elim (fun u => u.symm ▸ e) (k j)⟩
  unfold inspectAt Law.deficit used
  rw [Law.sub,Law.const,Law.entropy_chain _ (past tag s) (fun y => y i) _ h,card_insert_of_notMem hi]
  push_cast
  ring

theorem total :
    used tag univ - used tag ∅ ≤ log (Fintype.card R) := by
  have hin : Function.Injective (past tag univ) := by
    intro x y h
    exact funext fun i => ((past_eq ..).mp h).2 i (mem_univ _)
  let : Nonempty R := ⟨tag (Classical.arbitrary _)⟩
  have he := ((Law.uniform (Words P V)).map (past tag ∅)).entropy_le
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,card_empty,pow_zero,mul_one] at he
  rw [used,used,Law.entropy_injective _ hin,Law.entropy_unif,card_univ,card_empty,
    Fintype.card_fun,Nat.cast_pow,Real.log_pow,Nat.cast_zero]
  linarith

/-- A uniform one-parent correlation estimate with a linear deficit
term integrates to a coupling whose total cost pays for the record once. -/
theorem bounded (ρ : Law U) (f : U → P → V → Bool)
    {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ i (ν : Law V),
      ρ.E (fun u => |ν.E (fun v => pm (f u i v))|) ≤ a * ν.deficit + b) :
    ∃ D : U → Duo P V, (∀ u, Same tag (D u)) ∧
      ρ.E (fun u => (D u).joint.E (cost univ (f u))) ≤
        a * log (Fintype.card R) + b * Fintype.card P := by
  let ψ (s : Finset P) := a * used tag s + b * s.card
  have hs (s : Finset P) (i : P) (hi : i ∉ s) :
      ρ.E (fun u => corr tag s i (f u)) ≤ ψ (insert i s) - ψ s := by
    let μ := Law.uniform (Words P V)
    change ρ.E (fun u => μ.E (fun x => |(inspectAt tag s i x).E
      (fun v => pm (f u i v))|)) ≤ _
    rw [ρ.swap μ]
    refine (μ.mono fun x => h i (inspectAt tag s i x)).trans ?_
    unfold ψ μ
    rw [Law.add,Law.mul,Law.const,extra tag s i hi,card_insert_of_notMem hi]
    push_cast
    exact le_of_eq (by ring)
  obtain ⟨D,hD,hc⟩ := chain ρ tag f ψ hs univ
  refine ⟨D,hD,hc.trans ?_⟩
  unfold ψ
  rw [card_empty,card_univ,Nat.cast_zero]
  linarith [mul_le_mul_of_nonneg_left (total tag) ha]

end Chain
end
end BoolLift
#print axioms BoolLift.Law.entropy_chain
#print axioms BoolLift.Chain.bounded
