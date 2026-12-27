import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
A finite DAG with topological names. An incoming bundle is one real weight
and a list of further real weights, one per additional occurrence of the
same predecessor. Only entries of `fan` at actual gates are used. The output
can also name an input directly. No effectiveness assumptions are made.
-/
namespace BoolLift
open Finset
open scoped Classical
noncomputable section

abbrev Src (ι : Type) := ι ⊕ ℕ
abbrev Bits (ι : Type) := ι → Bool
abbrev Arc (n : ℕ) := Fin n × Fin n

def bit (b : Bool) : ℝ := if b then 1 else 0

@[simp] theorem bit_false : bit false = 0 := rfl
@[simp] theorem bit_true : bit true = 1 := rfl

def accept (t : ℝ) : Bool := decide (0 ≤ t)
@[simp] theorem accept_true {t : ℝ} : accept t = true ↔ 0 ≤ t := by simp [accept]
@[simp] theorem accept_false {t : ℝ} : accept t = false ↔ t < 0 := by simp [accept]
@[simp] theorem accept_zero : accept 0 = true := by simp

/-- Equality with a known bit is affine even before applying a threshold. -/
theorem literal (b h : Bool) :
    bit (decide (b = h)) = (1 - bit h) + (2 * bit h - 1) * bit b := by
  cases b <;> cases h <;> norm_num

theorem literal_threshold (b h : Bool) :
    accept (-bit h + (2 * bit h - 1) * bit b) = decide (b = h) := by
  cases b <;> cases h <;> norm_num [accept]

def Walk {n : ℕ} (x : Bits (Arc n)) :=
  Relation.ReflTransGen (fun i j : Fin n => x (i,j) = true)

/-- Vertices 0 and n-1 in Lean correspond to 1 and n. The empty graph
with no vertices is given answer false. A length-zero walk is allowed. -/
def reach {n : ℕ} (x : Bits (Arc n)) : Bool :=
  decide (∃ s t : Fin n, s.val = 0 ∧ t.val + 1 = n ∧ Walk x s t)

theorem reach_iff {n : ℕ} (x : Bits (Arc n)) (s t : Fin n)
    (hs : s.val = 0) (ht : t.val + 1 = n) : reach x = true ↔ Walk x s t := by
  simp only [reach, decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,ha,hb,p⟩
    have : a = s := Fin.ext (ha.trans hs.symm)
    have : b = t := Fin.ext (by omega)
    subst a; subst b; exact p
  · exact fun p => ⟨s,t,hs,ht,p⟩

structure Circuit (ι : Type) where
  gates : Finset ℕ
  output : Src ι
  fan : ℕ → Finset (Src ι)
  bias : ℕ → ℝ
  first : ℕ → Src ι → ℝ
  more : ℕ → Src ι → List ℝ
  earlier : ∀ g h, Sum.inr h ∈ fan g → h < g
  closed : ∀ g ∈ gates, ∀ h, Sum.inr h ∈ fan g → h ∈ gates
  outValid : ∀ h, output = Sum.inr h → h ∈ gates

namespace Circuit
variable {ι : Type} (C : Circuit ι)

def wt (g : ℕ) (s : Src ι) := C.first g s + (C.more g s).sum
def cost (g : ℕ) (s : Src ι) := (C.more g s).length + 1
def incoming (g : ℕ) := ∑ s ∈ C.fan g, C.cost g s
def W := ∑ g ∈ C.gates, C.incoming g

def weighted (g : ℕ) (v : Src ι → Bool) :=
  C.bias g + ∑ s ∈ C.fan g, C.wt g s * bit (v s)

/-- The grouping of parallel wires does not change the affine score. -/
theorem bundle_score (g : ℕ) (s : Src ι) (b : Bool) :
    C.wt g s * bit b =
      C.first g s * bit b + ((C.more g s).map (fun a => a * bit b)).sum := by
  unfold wt
  rw [add_mul]
  congr 1
  induction C.more g s with
  | nil => simp
  | cons a l ih => simp [add_mul, ih]

private def evalGate (x : Bits ι) (g : ℕ) : Bool :=
  accept (C.weighted g (Sum.elim x fun h =>
    if h < g then evalGate x h else false))
termination_by g

def eval (x : Bits ι) : Src ι → Bool := Sum.elim x (C.evalGate x)
def score (x : Bits ι) (g : ℕ) := C.weighted g (C.eval x)
def run (x : Bits ι) := C.eval x C.output

@[simp] theorem eval_raw (x : Bits ι) (i : ι) : C.eval x (.inl i) = x i := rfl

theorem eval_gate (x : Bits ι) (g : ℕ) :
    C.eval x (.inr g) = accept (C.score x g) := by
  change C.evalGate x g = _
  rw [evalGate]
  unfold score weighted
  refine congrArg accept (congrArg (C.bias g + ·) (sum_congr rfl ?_))
  intro s hs
  cases s with
  | inl i => rfl
  | inr h => simp [C.earlier g h hs, eval]

private def height (g : ℕ) : ℕ :=
  (C.fan g).sup (Sum.elim (fun _ => 0) fun h =>
    if h < g then height h else 0) + 1
termination_by g

def depthAt : Src ι → ℕ := Sum.elim (fun _ => 0) C.height
def depth := C.gates.sup (fun g => C.depthAt (.inr g))

@[simp] theorem depth_raw (i : ι) : C.depthAt (.inl i) = 0 := rfl
theorem depth_gate (g : ℕ) : C.depthAt (.inr g) = (C.fan g).sup C.depthAt + 1 := by
  change C.height g = _
  rw [height]
  refine congrArg (· + 1) (sup_congr rfl ?_)
  intro s hs
  cases s with
  | inl => rfl
  | inr h => simp [C.earlier g h hs, depthAt]

theorem depth_pos (g : ℕ) : 0 < C.depthAt (.inr g) := by rw [depth_gate]; omega

theorem depth_step {g : ℕ} {s : Src ι} (hs : s ∈ C.fan g) :
    C.depthAt s < C.depthAt (.inr g) := by
  rw [depth_gate]
  exact Nat.lt_succ_of_le (le_sup hs)

theorem depth_le {g : ℕ} (hg : g ∈ C.gates) : C.depthAt (.inr g) ≤ C.depth :=
  le_sup (f := fun h => C.depthAt (.inr h)) hg

/-- Gate count on a path, including paths starting at a nullary gate. -/
inductive Path : Src ι → ℕ → Prop
  | raw (i : ι) : Path (.inl i) 0
  | gate (g : ℕ) (hg : g ∈ C.gates) : Path (.inr g) 1
  | step {s : Src ι} {g k : ℕ} (hg : g ∈ C.gates) (hs : s ∈ C.fan g)
      (p : Path s k) : Path (.inr g) (k + 1)

theorem path_le {s : Src ι} {k : ℕ} (p : C.Path s k) : k ≤ C.depthAt s := by
  induction p with
  | raw => exact le_rfl
  | gate g _ => exact C.depth_pos g
  | step _ hs _ ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (C.depth_step hs))

theorem height_attained (g : ℕ) (hg : g ∈ C.gates) :
    C.Path (.inr g) (C.depthAt (.inr g)) := by
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    rw [depth_gate]
    by_cases q : (C.fan g).Nonempty
    · obtain ⟨s,hs,e⟩ := exists_mem_eq_sup _ q C.depthAt
      rw [e]
      apply Path.step hg hs
      cases s with
      | inl i => exact Path.raw i
      | inr j => exact ih j (C.earlier _ _ hs) (C.closed _ hg _ hs)
    · rw [not_nonempty_iff_eq_empty.mp q, sup_empty]
      exact Path.gate g hg

theorem depth_longest (hn : C.gates.Nonempty) :
    IsGreatest {k : ℕ | ∃ s, C.Path s k} C.depth := by
  constructor
  · obtain ⟨g,hg,e⟩ := exists_mem_eq_sup _ hn (fun g => C.depthAt (.inr g))
    exact ⟨.inr g, by unfold depth; rw [e]; exact C.height_attained g hg⟩
  · rintro k ⟨s,p⟩
    have h := C.path_le p
    cases p with
    | raw => exact Nat.zero_le _
    | gate _ hg => exact h.trans (C.depth_le hg)
    | step hg _ _ => exact h.trans (C.depth_le hg)

theorem fan_le_incoming (g : ℕ) : (C.fan g).card ≤ C.incoming g := by
  calc
    _ = ∑ _s ∈ C.fan g, 1 := by simp
    _ ≤ _ := sum_le_sum fun _ _ => Nat.succ_pos _

/-- Delete gates, delete predecessors and/or shorten bundles. -/
theorem W_mono (D : Circuit ι) (hg : D.gates ⊆ C.gates)
    (hf : ∀ g ∈ D.gates, D.fan g ⊆ C.fan g)
    (hm : ∀ g ∈ D.gates, ∀ s ∈ D.fan g, D.cost g s ≤ C.cost g s) :
    D.W ≤ C.W := by
  refine le_trans (b := ∑ g ∈ D.gates, C.incoming g) (sum_le_sum ?_)
    (sum_le_sum_of_subset_of_nonneg hg (fun _ _ _ => Nat.zero_le _))
  intro g h
  exact (sum_le_sum (hm g h)).trans
    (sum_le_sum_of_subset_of_nonneg (hf g h) (fun _ _ _ => Nat.zero_le _))

theorem depth_mono (D : Circuit ι) (hg : D.gates ⊆ C.gates)
    (hf : ∀ g ∈ D.gates, D.fan g ⊆ C.fan g) : D.depth ≤ C.depth := by
  suffices H : ∀ g ∈ D.gates, D.depthAt (.inr g) ≤ C.depthAt (.inr g) from
    Finset.sup_le fun g h => (H g h).trans (C.depth_le (hg h))
  intro g h
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    rw [depth_gate, depth_gate]
    apply Nat.add_le_add_right
    refine Finset.sup_le fun s hs => le_trans ?_ (le_sup (hf g h hs))
    cases s with
    | inl => exact le_rfl
    | inr j => exact ih j (D.earlier g j hs) (D.closed _ h _ hs)

end Circuit
end
end BoolLift

#print axioms BoolLift.literal
#print axioms BoolLift.literal_threshold
#print axioms BoolLift.reach_iff
#print axioms BoolLift.Circuit.bundle_score
#print axioms BoolLift.Circuit.eval_gate
#print axioms BoolLift.Circuit.depth_longest
#print axioms BoolLift.Circuit.W_mono
#print axioms BoolLift.Circuit.depth_mono
