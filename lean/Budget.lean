import Compression
import Mathlib.Tactic.GCongr

/-! A fixed-width version of the final compression argument. Bounding
lengths separately avoids real-valued code lengths and prefix conventions. -/
namespace BoolLift
open Finset
open scoped Classical
noncomputable section

def lengthBound (b d k i u : ℕ) :=
  b*k + (b*i + ((d+2)*k + ((d+1)^2*(i*2) + u)))

theorem descriptions_le {B F b : ℕ} (hB : B+1 ≤ 2^b) (hF : F+1 ≤ 2^b)
    (d k i u : ℕ) :
    descriptions B F d k i u ≤ 2 ^ lengthBound b d k i u := by
  have h : 2^d + 1 ≤ (2:ℕ)^(d+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^d := by positivity
    omega
  have hb : botRange d ≤ 2^(d+2) := by
    unfold botRange
    rw [pow_succ, pow_succ]
    have : 0 < (2:ℕ)^d := by positivity
    omega
  have hm : midRange d ≤ 2^((d+1)^2) := by
    rw [sq,pow_mul]
    exact Nat.pow_le_pow_left h _
  unfold descriptions lengthBound
  rw [mul_one, pow_add, pow_add _ (b*i), pow_add _ ((d+2)*k), pow_add _ ((d+1)^2*(i*2)),
    pow_mul _ b k, pow_mul _ b i, pow_mul _ (d+2) k, pow_mul _ ((d+1)^2) (i*2)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hB _)
    (Nat.mul_le_mul (Nat.pow_le_pow_left hF _)
      (Nat.mul_le_mul (Nat.pow_le_pow_left hb _)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _))))

def maxBottom (m l : ℕ) := m / (256*l)
def maxMiddle (m l : ℕ) := m / (256*l^2)
def maxMiss (m : ℕ) := m/8

theorem length_budget {m l : ℕ} (hm : 4 ≤ m) (hl : 1 ≤ l) :
    m/8 + lengthBound (5*l) (2*l) (maxBottom m l) (maxMiddle m l) (maxMiss m) + 2 ≤ m := by
  let k := maxBottom m l
  let i := maxMiddle m l
  have a : 256*l*k ≤ m := Nat.mul_div_le m _
  have b : 256*l^2*i ≤ m := Nat.mul_div_le m _
  have e : l*i ≤ l^2*i := Nat.mul_le_mul_right i (by nlinarith)
  have f : i ≤ l*i := Nat.le_mul_of_pos_left _ hl
  have g : k ≤ l*k := Nat.le_mul_of_pos_left _ hl
  have hu : 8 * (m/8) ≤ m := Nat.mul_div_le m 8
  change m/8 + lengthBound _ _ k i (m/8) + 2 ≤ m
  unfold lengthBound
  linarith

structure NameBudget {ι : Type} (C : Circuit ι) (l : ℕ) : Prop where
  bottom : C.B+1 ≤ 2^(5*l)
  middle : C.F+1 ≤ 2^(5*l)

/-- Any fixed realization of the public choices is good for strictly
less than half the data arrays, regardless of how options were selected. -/
theorem few_short {ι A D J : Type} [Fintype A] [Fintype D] {C : Circuit ι}
    (hp : C.Pruned) (hd : C.depth ≤ 3) {o : ℕ} (ho : C.output = .inr o)
    {l m : ℕ} (hl : 1 ≤ l) (hm : 4 ≤ m) (hn : NameBudget C l)
    (hdim : Fintype.card D = 2*l) (options : Finset J) (grid : J → Grid ι A D)
    (ho' : options.card ≤ 2^(m/8)) (S : Finset (Bits A))
    (h : ∀ X ∈ S, ∃ j ∈ options, (grid j).Short C X
      (maxBottom m l) (maxMiddle m l) (maxMiss m)) :
    2 * S.card < 2^m := by
  have b := Grid.adaptive_count C options grid hp hd ho S h
  rw [hdim] at b
  have a := b.trans (Nat.mul_le_mul ho' (descriptions_le hn.bottom hn.middle _ _ _ _))
  rw [← pow_add] at a
  have hu := length_budget hm hl
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 a) ?_
  rw [← pow_succ']
  exact pow_lt_pow_right₀ (by decide) (by omega)

end
end BoolLift

#print axioms BoolLift.descriptions_le
#print axioms BoolLift.length_budget
#print axioms BoolLift.few_short
