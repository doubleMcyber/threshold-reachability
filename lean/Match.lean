import Fibers
import Coins

/-! Finite couplings of arbitrary laws. Minimize the probability of
agreement on one specified binary observation. -/
namespace BoolLift
open Finset
open scoped Classical
noncomputable section
variable {α β : Type}

structure Coupling (μ : Law α) (ν : Law β) where
  joint : Law (α × β)
  left : ∀ f, joint.E (fun z => f z.1) = μ.E f
  right : ∀ g, joint.E (fun z => g z.2) = ν.E g

namespace Coupling
variable {μ : Law α} {ν : Law β}

def diag (μ : Law α) : Coupling μ μ where
  joint := μ.map fun x => (x,x)
  left _ := rfl
  right _ := rfl

theorem left_pos (D : Coupling μ ν) {z : α × β} (h : 0 < D.joint.mass z) :
    0 < μ.mass z.1 := by
  rw [Law.mass,Law.prob,← D.left]
  apply h.trans_le
  exact D.joint.prob_mono (q := fun w => w.1 = z.1) fun _ e => congrArg Prod.fst e

theorem right_pos (D : Coupling μ ν) {z : α × β} (h : 0 < D.joint.mass z) :
    0 < ν.mass z.2 := by
  rw [Law.mass,Law.prob,← D.right]
  apply h.trans_le
  exact D.joint.prob_mono (q := fun w => w.2 = z.2) fun _ e => congrArg Prod.snd e

/-- Markovian update with a dependent coupling at each pair. -/
def step (D : Coupling μ ν)
    (a : α → Law α) (b : β → Law β)
    (ha : ∀ f, μ.E (fun x => (a x).E f) = μ.E f)
    (hb : ∀ f, ν.E (fun y => (b y).E f) = ν.E f)
    (m : ∀ z : α × β, Coupling (a z.1) (b z.2)) : Coupling μ ν where
  joint := D.joint.bind (fun z => (m z).joint)
  left f := by simp only [Law.bind_E,left]; exact (D.left (fun x => (a x).E f)).trans (ha f)
  right f := by simp only [Law.bind_E,right]; exact (D.right (fun y => (b y).E f)).trans (hb f)

theorem bool_exp (μ : Law Bool) (f : Bool → ℝ) :
    μ.E f = μ.mass true * f true + (1 - μ.mass true) * f false := by
  have h := μ.mass_sum
  rw [Fintype.sum_bool] at h
  rw [μ.expand_univ,Fintype.sum_bool,show μ.mass false = 1 - μ.mass true by linarith]

theorem opposite (μ ν : Law Bool) :
    ∃ D : Coupling μ ν, D.joint.prob (fun z => z.1 = z.2) ≤
      (|μ.E pm| + |ν.E pm|) / 2 := by
  let p := μ.mass true
  let q := ν.mass true
  let t := max 0 (p+q-1)
  let w (z : Bool × Bool) :=
    match z with
    | (true,true) => t
    | (true,false) => p-t
    | (false,true) => q-t
    | (false,false) => 1-p-q+t
  have hp : 0 ≤ p := μ.mass_nn _
  have hq : 0 ≤ q := ν.mass_nn _
  have hp' : p ≤ 1 := μ.prob_le_one _
  have hq' : q ≤ 1 := ν.prob_le_one _
  have hn (z : Bool × Bool) (_ : z ∈ (univ : Finset _)) : 0 ≤ w z := by
    have h : t ≤ p := max_le hp (by linarith)
    have h' : t ≤ q := max_le hq (by linarith)
    have h1 : p+q-1 ≤ t := le_max_right .. 
    rcases z with ⟨_|_,_|_⟩ <;> simp only [w] <;> linarith [show 0 ≤ t from le_max_left ..]
  have hw : ∑ z, w z = 1 := by simp only [Fintype.sum_prod_type,Fintype.sum_bool,w]; ring
  let L := Law.ofWeights univ w hn hw
  have e (f : Bool × Bool → ℝ) :
      L.E f = t * f (true,true) + (p-t) * f (true,false) +
        ((q-t) * f (false,true) + (1-p-q+t) * f (false,false)) := by
    change (∑ z, w z * f z) = _
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,w]
  have h1 (f : Bool → ℝ) : L.E (fun z => f z.1) = μ.E f := by
    rw [e,bool_exp]; unfold p; ring
  have h2 (f : Bool → ℝ) : L.E (fun z => f z.2) = ν.E f := by
    rw [e,bool_exp]; unfold q; ring
  refine ⟨⟨L,h1,h2⟩,?_⟩
  change L.E (fun z => flag (z.1 = z.2)) ≤ _
  rw [e,bool_exp μ pm,bool_exp ν pm]
  simp only [flag,↓reduceIte,Bool.false_eq_true,Bool.true_eq_false,pm_true,pm_false]
  change _ ≤ (|p * 1 + (1 - p) * -1| + |q * 1 + (1 - q) * -1|) / 2
  unfold t
  rcases le_total 0 (p+q-1) with h|h
  · rw [max_eq_right h]
    linarith [le_abs_self (p * 1 + (1 - p) * -1),le_abs_self (q * 1 + (1 - q) * -1)]
  · rw [max_eq_left h]
    linarith [neg_le_abs (p * 1 + (1 - p) * -1),neg_le_abs (q * 1 + (1 - q) * -1)]

variable [Fintype α] [Fintype β]

def lift (f : α → Bool) (g : β → Bool)
    (D : Coupling (μ.map f) (ν.map g)) : Coupling μ ν where
  joint := D.joint.bind fun z => (μ.fiber f z.1).pair (ν.fiber g z.2)
  left F := by
    simp only [Law.bind_E,Law.pair_E,Law.const]
    rw [D.left (fun b => (μ.fiber f b).E F)]
    exact μ.disintegrate f (fun _ => F)
  right F := by
    simp only [Law.bind_E,Law.pair_E,Law.const]
    rw [D.right (fun b => (ν.fiber g b).E F)]
    exact ν.disintegrate g (fun _ => F)

theorem lift_obs (f : α → Bool) (g : β → Bool)
    (D : Coupling (μ.map f) (ν.map g)) (F : Bool × Bool → ℝ) :
    (lift f g D).joint.E (fun z => F (f z.1,g z.2)) = D.joint.E F := by
  apply D.joint.on_mass
  intro z hz
  change (μ.fiber f z.1).E (fun x => (ν.fiber g z.2).E (fun y => F (f x,g y))) = F z
  rw [← (μ.fiber f z.1).const (F z)]
  apply Law.on_mass
  intro x hx
  rw [← (ν.fiber g z.2).const (F z)]
  apply Law.on_mass
  intro y hy
  rw [μ.fiber_support f (D.left_pos hz) hx,ν.fiber_support g (D.right_pos hz) hy]

theorem anti (μ : Law α) (ν : Law β) (f : α → Bool) (g : β → Bool) :
    ∃ D : Coupling μ ν, D.joint.prob (fun z => f z.1 = g z.2) ≤
      (|μ.E (fun x => pm (f x))| + |ν.E (fun y => pm (g y))|) / 2 := by
  obtain ⟨D,h⟩ := opposite (μ.map f) (ν.map g)
  exact ⟨lift f g D, (lift_obs f g D (fun z => flag (z.1 = z.2))).trans_le h⟩

end Coupling
end
end BoolLift
#print axioms BoolLift.Coupling.anti
