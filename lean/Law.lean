import Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Elementary finite probability. A law is a positive normalized linear
expectation determined by finitely many arguments. The outcome type need
not be finite (for instance a grid has real weights in its environment).
No measure-theoretic or independence assumptions are implicit. -/
namespace BoolLift
open Finset
open scoped Classical
noncomputable section

def flag (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem flag_yes {p : Prop} (h : p) : flag p = 1 := by simp [flag,h]
@[simp] theorem flag_no {p : Prop} (h : ¬p) : flag p = 0 := by simp [flag,h]
theorem flag_nn (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> norm_num
theorem flag_le (p : Prop) : flag p ≤ 1 := by unfold flag; split <;> norm_num
theorem flag_imp {p q : Prop} (h : p → q) : flag p ≤ flag q := by
  by_cases hp : p
  · rw [flag_yes hp,flag_yes (h hp)]
  · rw [flag_no hp]; exact flag_nn q

theorem flag_or (p q : Prop) : flag (p ∨ q) ≤ flag p + flag q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [flag,hp,hq]

theorem flag_not (p : Prop) : flag (¬p) = 1 - flag p := by
  by_cases hp : p <;> simp [flag,hp]

theorem flag_and (p q : Prop) : flag (p ∧ q) = flag p * flag q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [flag,hp,hq]

theorem sum_flag {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ a ∈ s, flag (p a)) = ((s.filter p).card : ℝ) := by
  calc
    _ = ∑ _a ∈ s.filter p, (1 : ℝ) := by
      rw [sum_filter]
      refine sum_congr rfl fun a _ => ?_
      by_cases h : p a <;> simp [h]
    _ = _ := by simp

theorem flag_exists {α : Type} (s : Finset α) (p : α → Prop) :
    flag (∃ a ∈ s, p a) ≤ ∑ a ∈ s, flag (p a) := by
  by_cases h : ∃ a ∈ s, p a
  · rw [flag_yes h]
    obtain ⟨a,ha,hp⟩ := h
    simpa only [flag_yes hp] using
      (single_le_sum (f := fun a => flag (p a)) (fun _ _ => flag_nn _) ha)
  · rw [flag_no h]; exact sum_nonneg fun _ _ => flag_nn _

structure Law (α : Type) where
  E : (α → ℝ) → ℝ
  const : ∀ c, E (fun _ => c) = c
  add : ∀ f g, E (fun x => f x + g x) = E f + E g
  mul : ∀ c f, E (fun x => c * f x) = c * E f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → E f ≤ E g
  fin : ∃ s : Finset α, ∀ f g : α → ℝ, (∀ a ∈ s, f a = g a) → E f = E g

namespace Law
variable {α β γ : Type} (μ : Law α)

@[ext] theorem ext {μ ν : Law α} (h : ∀ f, μ.E f = ν.E f) : μ = ν := by
  cases μ; cases ν
  congr 1
  exact funext h

theorem congr {f g : α → ℝ} (h : ∀ x, f x = g x) : μ.E f = μ.E g :=
  congrArg μ.E (funext h)

theorem nn {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ μ.E f :=
  (μ.const 0).symm.trans_le (μ.mono h)

theorem le {f : α → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : μ.E f ≤ c :=
  (μ.mono h).trans_eq (μ.const c)

theorem ge {f : α → ℝ} {c : ℝ} (h : ∀ x, c ≤ f x) : c ≤ μ.E f :=
  (μ.const c).symm.trans_le (μ.mono h)

theorem mul_right (f : α → ℝ) (c : ℝ) : μ.E (fun x => f x * c) = μ.E f * c := by
  simp only [mul_comm _ c, μ.mul]

theorem div (f : α → ℝ) (c : ℝ) : μ.E (fun x => f x / c) = μ.E f / c := by
  simp only [div_eq_mul_inv, μ.mul_right]

theorem neg (f : α → ℝ) : μ.E (fun x => -f x) = -μ.E f := by
  simpa only [neg_one_mul] using μ.mul (-1) f

theorem sub (f g : α → ℝ) : μ.E (fun x => f x - g x) = μ.E f - μ.E g := by
  simp only [sub_eq_add_neg, μ.add, μ.neg]

theorem sum (s : Finset β) (f : β → α → ℝ) :
    μ.E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.E (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [μ.const]
  | insert i s hi ih => simp only [sum_insert hi, μ.add, ih]

def prob (p : α → Prop) := μ.E (fun x => flag (p x))

theorem prob_nn (p : α → Prop) : 0 ≤ μ.prob p := μ.nn fun _ => flag_nn _
theorem prob_le_one (p : α → Prop) : μ.prob p ≤ 1 := μ.le fun _ => flag_le _
theorem prob_mono {p q : α → Prop} (h : ∀ x, p x → q x) : μ.prob p ≤ μ.prob q :=
  μ.mono fun x => flag_imp (h x)

theorem prob_or (p q : α → Prop) :
    μ.prob (fun x => p x ∨ q x) ≤ μ.prob p + μ.prob q := by
  unfold prob
  rw [← μ.add]
  exact μ.mono fun _ => flag_or _ _

theorem prob_not (p : α → Prop) : μ.prob (fun x => ¬p x) = 1 - μ.prob p := by
  simp only [prob, flag_not, μ.sub, μ.const]

theorem union (s : Finset β) (p : β → α → Prop) :
    μ.prob (fun x => ∃ i ∈ s, p i x) ≤ ∑ i ∈ s, μ.prob (p i) := by
  refine le_trans (μ.mono (fun x => flag_exists s (fun i => p i x))) ?_
  exact le_of_eq (μ.sum s (fun i x => flag (p i x)))

theorem card_filter (s : Finset β) (p : β → α → Prop)
    [∀ x, DecidablePred (fun i => p i x)] :
    μ.E (fun x => ((s.filter fun i => p i x).card : ℝ)) = ∑ i ∈ s, μ.prob (p i) := by
  unfold prob
  rw [← μ.sum s (fun i x => flag (p i x))]
  exact μ.congr fun x => (sum_flag _ _).symm

theorem markov {p : α → Prop} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    {c : ℝ} (h : ∀ x, p x → c ≤ f x) : c * μ.prob p ≤ μ.E f := by
  unfold prob
  rw [← μ.mul]
  apply μ.mono
  intro x
  by_cases hp : p x
  · simpa [hp] using h x hp
  · simpa [hp] using hf x

def point (x : α) : Law α where
  E f := f x
  const _ := rfl
  add _ _ := rfl
  mul _ _ := rfl
  mono h := h x
  fin := ⟨{x},fun _ _ h => h x (mem_singleton_self _)⟩

def bind (ν : α → Law β) : Law β where
  E f := μ.E fun x => (ν x).E f
  const c := by simp only [const]
  add f g := by simp only [add]
  mul c f := by simp only [mul]
  mono h := μ.mono fun x => (ν x).mono h
  fin := by
    obtain ⟨s,hs⟩ := μ.fin
    choose t ht using fun x => (ν x).fin
    refine ⟨s.biUnion t,fun f g h => hs _ _ ?_⟩
    exact fun a ha => ht _ f g (fun b hb => h b (mem_biUnion.mpr ⟨a,ha,hb⟩))

def map (f : α → β) : Law β := μ.bind fun x => point (f x)

@[simp] theorem point_E (x : α) (f : α → ℝ) : (point x).E f = f x := rfl
@[simp] theorem bind_E (ν : α → Law β) (f : β → ℝ) :
    (μ.bind ν).E f = μ.E (fun x => (ν x).E f) := rfl
@[simp] theorem map_E (f : α → β) (g : β → ℝ) :
    (μ.map f).E g = μ.E (fun x => g (f x)) := rfl

def mass (a : α) := μ.prob (· = a)
theorem mass_nn (a : α) : 0 ≤ μ.mass a := μ.prob_nn _

theorem expand : ∃ s : Finset α, ∀ f : α → ℝ, μ.E f = ∑ a ∈ s, μ.mass a * f a := by
  obtain ⟨s,hs⟩ := μ.fin
  refine ⟨s,fun f => ?_⟩
  calc
    _ = μ.E (fun x => ∑ a ∈ s, flag (x = a) * f a) := by
      refine hs _ _ fun x hx => ?_
      rw [sum_eq_single_of_mem x hx]
      · simp [flag]
      · exact fun a _ h => by simp [flag,Ne.symm h]
    _ = _ := by
      rw [μ.sum s (fun a x => flag (x = a) * f a)]
      exact sum_congr rfl fun a _ => μ.mul_right _ _

theorem swap (ν : Law β) (f : α → β → ℝ) :
    μ.E (fun x => ν.E (f x)) = ν.E (fun y => μ.E (fun x => f x y)) := by
  obtain ⟨s,h⟩ := μ.expand
  simp only [h]
  rw [ν.sum s (fun i y => μ.mass i * f i y)]
  simp only [ν.mul]

theorem expand_univ [Fintype α] (f : α → ℝ) : μ.E f = ∑ a, μ.mass a * f a := by
  calc
    _ = μ.E (fun x => ∑ a, flag (x = a) * f a) := by
      apply μ.congr
      intro x
      rw [sum_eq_single_of_mem x (mem_univ _)]
      · simp [flag]
      · exact fun a _ h => by simp [flag,Ne.symm h]
    _ = _ := by
      rw [μ.sum univ (fun a x => flag (x = a) * f a)]
      exact sum_congr rfl fun a _ => μ.mul_right _ _

theorem mass_sum [Fintype α] : ∑ x, μ.mass x = 1 := by
  simpa only [mul_one,μ.const] using (μ.expand_univ (fun _ => 1)).symm

theorem ext_mass [Fintype α] {μ ν : Law α} (h : ∀ a, μ.mass a = ν.mass a) : μ = ν := by
  apply ext
  intro f
  rw [μ.expand_univ,ν.expand_univ]
  simp only [h]

def ofWeights (s : Finset α) (w : α → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a)
    (hs : ∑ a ∈ s, w a = 1) : Law α where
  E f := ∑ a ∈ s, w a * f a
  const c := by rw [← sum_mul,hs,one_mul]
  add f g := by simp only [mul_add,sum_add_distrib]
  mul c f := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm .. 
  mono h := sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a) (hw a ha)
  fin := ⟨s,fun _ _ h => sum_congr rfl fun a ha => by rw [h a ha]⟩

def uniformOn (s : Finset α) (hs : s.Nonempty) : Law α :=
  ofWeights s (fun _ => (s.card : ℝ)⁻¹) (fun _ _ => by positivity) (by
    have h : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
    simp [h])

theorem uniformOn_E (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    (uniformOn s hs).E f = (∑ a ∈ s, f a) / s.card := by
  change (∑ a ∈ s, (s.card : ℝ)⁻¹ * f a) = _
  rw [← mul_sum,div_eq_inv_mul]

theorem uniformOn_prob (s : Finset α) (hs : s.Nonempty) (p : α → Prop) [DecidablePred p] :
    (uniformOn s hs).prob p = ((s.filter p).card : ℝ) / s.card := by
  rw [prob, uniformOn_E, sum_flag]

def uniform (α : Type) [Fintype α] [Nonempty α] := uniformOn (α := α) univ univ_nonempty

theorem uniform_E [Fintype α] [Nonempty α] (f : α → ℝ) :
    (uniform α).E f = (∑ a, f a) / Fintype.card α := by rw [uniform,uniformOn_E,card_univ]

theorem uniform_mass [Fintype α] [Nonempty α] (a : α) :
    (uniform α).mass a = (Fintype.card α : ℝ)⁻¹ := by
  have h : univ.filter (fun x => x = a) = {a} := by ext; simp
  rw [mass,uniform,uniformOn_prob,h,card_univ,card_singleton,Nat.cast_one,one_div]

end Law
end
end BoolLift
#print axioms BoolLift.Law.swap
#print axioms BoolLift.Law.uniformOn_prob
#print axioms BoolLift.Law.markov
#print axioms BoolLift.Law.union
