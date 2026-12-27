import Product

/-! Finite conditioning with the event in the outcome type. -/
namespace BoolLift.Law
open Finset
open scoped Classical
noncomputable section
variable {α β : Type}

def liftEvent (p : α → Prop) (f : {x // p x} → ℝ) (x : α) :=
  if h : p x then f ⟨x,h⟩ else 0

def given [Fintype α] (μ : Law α) (p : α → Prop) (hp : 0 < μ.prob p) :
    Law {x // p x} where
  E f := μ.E (liftEvent p f) / μ.prob p
  const c := by
    have he : liftEvent p (fun _ => c) = fun x => c * flag (p x) := by
      ext x; by_cases hx : p x <;> simp [liftEvent,hx]
    rw [he, μ.mul]
    exact mul_div_cancel_right₀ c hp.ne'
  add f g := by
    have he : liftEvent p (fun x => f x + g x) =
        fun x => liftEvent p f x + liftEvent p g x := by
      ext x; by_cases hx : p x <;> simp [liftEvent,hx]
    rw [he,μ.add,add_div]
  mul c f := by
    have he : liftEvent p (fun x => c * f x) = fun x => c * liftEvent p f x := by
      ext x; by_cases hx : p x <;> simp [liftEvent,hx]
    rw [he,μ.mul,mul_div_assoc]
  mono h := by
    apply div_le_div_of_nonneg_right _ hp.le
    apply μ.mono
    intro x
    unfold liftEvent; split
    · exact h _
    · exact le_rfl
  fin := ⟨univ,fun _ _ h => congrArg (fun f => μ.E (liftEvent p f) / μ.prob p)
    (funext fun x => h _ (mem_univ x))⟩

theorem given_prob [Fintype α] (μ : Law α) {p : α → Prop} (hp : 0 < μ.prob p)
    (q : α → Prop) :
    (μ.given p hp).prob (fun x => q x.val) =
    μ.prob (fun x => p x ∧ q x) / μ.prob p := by
  refine congrArg (· / μ.prob p) (μ.congr (f := liftEvent p (fun x => flag (q x.val)))
    (g := fun x => flag (p x ∧ q x)) ?_)
  intro x
  by_cases h : p x <;> simp [liftEvent,h,flag]

theorem given_le [Fintype α] (μ : Law α) {p : α → Prop} (hp : 0 < μ.prob p)
    (h : 1/2 ≤ μ.prob p) (q : α → Prop) :
    (μ.given p hp).prob (fun x => q x.val) ≤ 2 * μ.prob q := by
  rw [given_prob, div_le_iff₀ hp]
  refine (μ.prob_mono (q := q) (fun _ e => e.2)).trans ?_
  nlinarith [μ.prob_nn q]

theorem prob_congr (μ : Law α) {p q : α → Prop} (h : ∀ x, p x ↔ q x) :
    μ.prob p = μ.prob q := congrArg μ.prob (funext fun x => propext (h x))

theorem prob_exists_le (μ : Law α) (s : Finset β) {p : α → Prop} (q : β → α → Prop)
    {c : ℝ} (hp : ∀ x, p x → ∃ i ∈ s, q i x)
    (hq : ∀ i ∈ s, μ.prob (q i) ≤ c) : μ.prob p ≤ s.card * c := by
  refine (μ.prob_mono hp).trans ((μ.union s q).trans ?_)
  simpa using sum_le_sum hq

theorem restricted_eq (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    letI : Nonempty s := hs.to_subtype
    (uniform s).E (fun x => f x.val) = (uniformOn s hs).E f := by
  let : Nonempty s := hs.to_subtype
  rw [uniform_E,uniformOn_E,univ_eq_attach,sum_attach,Fintype.card_coe]

def pair (μ : Law α) (ν : Law β) : Law (α × β) :=
  μ.bind fun a => ν.map (fun b => (a,b))

theorem pair_E (μ : Law α) (ν : Law β) (f : α × β → ℝ) :
    (μ.pair ν).E f = μ.E (fun a => ν.E fun b => f (a,b)) := rfl

theorem pair_first (μ : Law α) (ν : Law β) (p : α → Prop) :
    (μ.pair ν).prob (fun z => p z.1) = μ.prob p := by
  simp only [prob,pair_E,ν.const]

theorem pair_second (μ : Law α) (ν : Law β) (p : β → Prop) :
    (μ.pair ν).prob (fun z => p z.2) = ν.prob p := by
  simp only [prob,pair_E,μ.const]

end
end BoolLift.Law
#print axioms BoolLift.Law.given_le
#print axioms BoolLift.Law.prob_exists_le
