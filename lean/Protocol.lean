import Budget
import Charge

/-! A finite trial has public randomness independent of uniformly sampled
payload X. The encoder may then randomize as a function of both. On every
trial it pays for failures, both list sizes and all missed positions. -/
namespace BoolLift
open Finset
open scoped Classical
noncomputable section

structure Protocol (ι A D Ω J : Type) where
  publicLaw : Law Ω
  options : Ω → Finset J
  grid : Ω → J → Grid ι A D
  choose : Ω → Bits A → Law J

abbrev Trial (Ω A J : Type) := Ω × Bits A × J

theorem charge_floor {m k a : ℕ} (hk : 0 < k) (h : m/k < a) :
    (m : ℝ) ≤ k * (a : ℝ) := by
  exact_mod_cast ((Nat.div_lt_iff_lt_mul hk).mp h).le.trans
    (Nat.mul_comm a k).le

namespace Protocol
variable {ι A D Ω J : Type} (P : Protocol ι A D Ω J) (C : Circuit ι)

def layout (w : Trial Ω A J) := P.grid w.1 w.2.2
def data (w : Trial Ω A J) := w.2.1

def bad (w : Trial Ω A J) : Prop :=
  ¬(w.2.2 ∈ P.options w.1 ∧
    (P.layout w).Answers C (data w) ∧ (P.layout w).Stable C (data w))

variable [Fintype A]

def trial : Law (Trial Ω A J) :=
  P.publicLaw.bind fun z => (Law.uniform (Bits A)).bind fun x =>
    (P.choose z x).map (fun j => (z,x,j))

theorem trial_E (f : Trial Ω A J → ℝ) :
    P.trial.E f = P.publicLaw.E (fun z => (Law.uniform (Bits A)).E
      fun x => (P.choose z x).E fun j => f (z,x,j)) := rfl

/-- If a cost ignores the choice of option, marginalize that option even
though the choice kernel can use the payload. -/
theorem forget {f : Trial Ω A J → ℝ} {g : Ω → Bits A → ℝ}
    (h : ∀ z x j, f (z,x,j) = g z x) :
    P.trial.E f = P.publicLaw.E (fun z => (Law.uniform (Bits A)).E (g z)) := by
  rw [trial_E]
  exact P.publicLaw.congr fun z => (Law.uniform (Bits A)).congr fun x =>
    ((P.choose z x).congr (h z x)).trans ((P.choose z x).const _)

def loss (l m : ℕ) (w : Trial Ω A J) : ℝ :=
  (m : ℝ) * flag (P.bad C w) +
  (256 * (l : ℝ)) * ((P.layout w).record C (data w)).card +
  (256 * (l : ℝ)^2) * ((P.layout w).affected C (data w)).card +
  8 * ((P.layout w).missed.card : ℝ)

def good (l m : ℕ) (z : Ω) (x : Bits A) : Prop :=
  ∃ j ∈ P.options z, (P.grid z j).Short C x (maxBottom m l) (maxMiddle m l) (maxMiss m)

theorem cost_of_missing {l : ℕ} (hl : 1 ≤ l) (m : ℕ) (z : Ω) (x : Bits A) (j : J) :
    (m : ℝ) * flag (¬P.good C l m z x) ≤ P.loss C l m (z,x,j) := by
  let w : Trial Ω A J := (z,x,j)
  let L := P.grid z j
  have fb : 0 ≤ (m : ℝ) * flag (P.bad C w) := mul_nonneg (by positivity) (flag_nn _)
  have fr : 0 ≤ (256 * (l : ℝ)) * (L.record C x).card := by positivity
  have fi : 0 ≤ (256 * (l : ℝ)^2) * (L.affected C x).card := by positivity
  have fu : 0 ≤ 8 * (L.missed.card : ℝ) := by positivity
  change _ ≤ (m : ℝ) * flag (P.bad C w) + 256 * (l : ℝ) * (L.record C x).card +
    (256 * (l : ℝ)^2) * (L.affected C x).card + 8 * (L.missed.card : ℝ)
  by_cases h : P.good C l m z x
  · rw [flag_no (not_not.mpr h),mul_zero]; linarith
  rw [flag_yes h,mul_one]
  by_cases hb : P.bad C w
  · rw [flag_yes hb,mul_one]; linarith
  obtain ⟨hj,ha,hs⟩ := not_not.mp hb
  by_cases r : (L.record C x).card ≤ maxBottom m l
  · by_cases i : (L.affected C x).card ≤ maxMiddle m l
    · by_cases u : L.missed.card ≤ maxMiss m
      · exact (h ⟨j,hj,ha,hs,r,i,u⟩).elim
      have hu := charge_floor (k := 8) (by decide) (lt_of_not_ge u)
      norm_num at hu
      linarith
    have hi := charge_floor (k := 256*l^2) (by positivity) (lt_of_not_ge i)
    push_cast at hi
    linarith
  have hr := charge_floor (k := 256*l) (by positivity) (lt_of_not_ge r)
  push_cast at hr
  linarith

variable [Fintype D]

/-- Deterministic counting plus averaging. For each shared seed at least
half the uniform payloads fail every short description. -/
theorem lower (hp : C.Pruned) (hd : C.depth ≤ 3)
    {o : ℕ} (ho : C.output = .inr o)
    {l m : ℕ} (hl : 1 ≤ l) (hm : 4 ≤ m) (hn : NameBudget C l)
    (hdim : Fintype.card D = 2*l) (hdata : Fintype.card A = m)
    (hopt : ∀ z, (P.options z).card ≤ 2^(m/8)) :
    (m : ℝ)/2 ≤ P.trial.E (P.loss C l m) := by
  rw [trial_E]
  apply P.publicLaw.ge
  intro z
  let ν := Law.uniform (Bits A)
  have hc : ν.prob (P.good C l m z) ≤ 1/2 := by
    let S := univ.filter (P.good C l m z)
    have hf := few_short hp hd ho hl hm hn hdim (P.options z) (P.grid z)
      (hopt z) S (fun _ hx => (mem_filter.mp hx).2)
    have hN : Fintype.card (Bits A) = 2^m := by
      simp [Bits,hdata]
    rw [show ν = Law.uniformOn univ univ_nonempty from rfl, Law.uniformOn_prob, card_univ, hN]
    change (S.card : ℝ) / ↑((2:ℕ)^m) ≤ _
    rw [div_le_iff₀ (by positivity)]
    have h' : (2:ℝ) * S.card < ↑((2:ℕ)^m) := by exact_mod_cast hf
    linarith
  calc
    (m : ℝ)/2 ≤ m * ν.prob (fun x => ¬ P.good C l m z x) := by
      rw [ν.prob_not]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    _ ≤ _ := by
      unfold Law.prob
      rw [← ν.mul]
      exact ν.mono fun x => (P.choose z x).ge (P.cost_of_missing C hl m z x)

end Protocol
end
end BoolLift
#print axioms BoolLift.Protocol.forget
#print axioms BoolLift.Protocol.cost_of_missing
#print axioms BoolLift.Protocol.lower
