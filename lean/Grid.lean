import Prune

/-! A fixed choice of both words at every group induces one grid.
Variables A name payload cells. D names groups. The two grid options for
a group can give the same outcome at a given switch. -/
namespace BoolLift
open Finset
open scoped Classical
noncomputable section

inductive Atom (A D : Type)
  | fixed (b : Bool)
  | data (a : A) (pol : Bool)
  | pivot (pol : Bool)
  | sel (d : D) (f : Bool → Bool)

abbrev Query (D : Type) := Bits D × Bool

variable {ι A D : Type}

def Atom.read (X : Bits A) (q : Bits D) (y : Bool) : Atom A D → Bool
  | .fixed b => b
  | .data a h => decide (X a = h)
  | .pivot h => decide (y = h)
  | .sel d f => f (q d)

theorem Atom.scalar (a : Atom A D) (X Y : Bits A) :
    ∀ q y, bit (a.read X q y) - bit (a.read Y q y) =
      bit (a.read X (fun _ => false) false) - bit (a.read Y (fun _ => false) false) := by
  cases a <;> simp [read]

structure Grid (ι A D : Type) where
  wire : ι → Atom A D
  address : Bits D → A

namespace Grid
variable (L : Grid ι A D) (C : Circuit ι)

def input (X : Bits A) (q : Bits D) (y : Bool) : Bits ι := fun i => (L.wire i).read X q y

def sigB (X : Bits A) (q : Bits D) (y : Bool) (g : ℕ) :=
  C.eval (L.input X q y) (.inr g)

def valR (X : Bits A) (q : Bits D) (y : Bool) (g : ℕ) :=
  C.score (L.input X q y) g

theorem sigB_eq (X : Bits A) (q : Bits D) (y : Bool) (g : ℕ) :
    L.sigB C X q y g = accept (L.valR C X q y g) := C.eval_gate _ _

def Answers (X : Bits A) : Prop :=
  ∀ q y, C.run (L.input X q y) = decide (X (L.address q) = y)

def Pivot (g : ℕ) : Prop :=
  ∃ i, Sum.inl i ∈ C.fan g ∧ ∃ h, L.wire i = .pivot h

def Reads (g : ℕ) (d : D) : Prop :=
  ∃ i, Sum.inl i ∈ C.fan g ∧ ∃ f, L.wire i = .sel d f

def Multi (g : ℕ) : Prop := ∃ d d', d ≠ d' ∧ L.Reads C g d ∧ L.Reads C g d'

def Moves (X : Bits A) (g : ℕ) : Prop :=
  ∃ q q', L.sigB C X q false g ≠ L.sigB C X q' false g

/-- In the second arm it suffices to record variation on this grid.
Section 9 bounds the larger event allowing arbitrary switch words. -/
def record (X : Bits A) : Finset ℕ :=
  C.bottom.filter fun g => L.Pivot C g ∨ L.Multi C g ∧ L.Moves C X g

def ref (D : Type) : Bits D := fun _ => false

def swing (X : Bits A) (g : ℕ) : Prop :=
  L.sigB C X (ref D) true g ≠ L.sigB C X (ref D) false g

def affected (X : Bits A) : Finset ℕ :=
  C.middle.filter fun g => L.Pivot C g ∨
    ∃ h ∈ C.bottom, Sum.inr h ∈ C.fan g ∧ L.swing C X h

/-- This is a simultaneous requirement for all option choices, at
each pivot value separately. -/
def Stable (X : Bits A) : Prop :=
  ∀ g ∈ C.bottom, L.Pivot C g → ∀ q y, L.sigB C X q y g = L.sigB C X (ref D) y g

theorem score_sub (x z : Bits ι) (g : ℕ) :
    C.score x g - C.score z g =
    ∑ s ∈ C.fan g, C.wt g s * (bit (C.eval x s) - bit (C.eval z s)) := by
  simp only [Circuit.score, Circuit.weighted, add_sub_add_left_eq_sub,
    ← sum_sub_distrib, mul_sub]

theorem same_gate {x z : Bits ι} {g : ℕ}
    (h : ∀ s ∈ C.fan g, C.eval x s = C.eval z s) :
    C.eval x (.inr g) = C.eval z (.inr g) := by
  rw [Circuit.eval_gate, Circuit.eval_gate]
  exact congrArg accept (congrArg (C.bias g + ·)
    (sum_congr rfl (fun s hs => by rw [h s hs])))

theorem raw_pivot_free {g : ℕ} (h : ¬ L.Pivot C g) (X : Bits A) (q : Bits D)
    (y y' : Bool) {i : ι} (hi : .inl i ∈ C.fan g) :
    L.input X q y i = L.input X q y' i := by
  unfold input
  cases e : L.wire i with
  | pivot b => exact (h ⟨i,hi,b,e⟩).elim
  | _ => rfl

theorem bottom_pivot_free {g : ℕ} (hg : g ∈ C.bottom) (h : ¬ L.Pivot C g)
    (X : Bits A) (q : Bits D) (y y' : Bool) :
    L.sigB C X q y g = L.sigB C X q y' g := by
  apply same_gate
  intro s hs
  cases s with
  | inl i => exact L.raw_pivot_free C h X q y y' hs
  | inr j => exact ((C.mem_bottom.mp hg).2.2 j hs).elim

theorem swing_pivot {X : Bits A} {g : ℕ} (hg : g ∈ C.bottom) (h : L.swing C X g) :
    L.Pivot C g := by
  by_contra hp
  exact h (L.bottom_pivot_free C hg hp X _ _ _)

theorem bottom_depends {g : ℕ} (hg : g ∈ C.bottom)
    (X : Bits A) (q q' : Bits D) (y : Bool)
    (h : ∀ d, L.Reads C g d → q d = q' d) :
    L.sigB C X q y g = L.sigB C X q' y g := by
  apply same_gate
  intro s hs
  cases s with
  | inr j => exact ((C.mem_bottom.mp hg).2.2 j hs).elim
  | inl i =>
    simp only [Circuit.eval_raw,input]
    cases e : L.wire i with
    | sel d f => exact congrArg f (h d ⟨i,hs,f,e⟩)
    | _ => rfl

theorem bottom_scalar (X Y : Bits A) {g : ℕ} (hg : g ∈ C.bottom) (q : Bits D) (y : Bool) :
    L.valR C X q y g - L.valR C Y q y g =
    L.valR C X (ref D) false g - L.valR C Y (ref D) false g := by
  unfold valR
  rw [score_sub, score_sub]
  refine sum_congr rfl fun s hs => ?_
  cases s with
  | inl i => exact congrArg (C.wt g (.inl i) * ·) ((L.wire i).scalar X Y q y)
  | inr j => exact ((C.mem_bottom.mp hg).2.2 j hs).elim

theorem swing_everywhere {X : Bits A} (hst : L.Stable C X)
    {g : ℕ} (hg : g ∈ C.bottom) (q : Bits D) :
    (L.sigB C X q true g ≠ L.sigB C X q false g) ↔ L.swing C X g := by
  by_cases h : L.Pivot C g
  · rw [hst g hg h q true, hst g hg h q false]; rfl
  · exact iff_of_false (fun hn => hn (L.bottom_pivot_free C hg h X q _ _))
      (fun hs => h (L.swing_pivot C hg hs))

/-- Section 10. A middle gate missed by the single-reference list has
zero pivot difference everywhere, under the simultaneous condition. -/
theorem outside_affected (hp : C.Pruned) (hd : C.depth ≤ 3)
    {X : Bits A} (hst : L.Stable C X) {g : ℕ} (hg : g ∈ C.middle)
    (hn : g ∉ L.affected C X) (q : Bits D) :
    L.sigB C X q true g = L.sigB C X q false g := by
  apply same_gate
  intro s hs
  cases s with
  | inl i =>
    exact L.raw_pivot_free C (fun h => hn (mem_filter.mpr ⟨hg,.inl h⟩)) X q _ _ hs
  | inr j =>
    have hj := C.middle_input hp hd hg hs
    by_contra h
    exact hn (mem_filter.mpr ⟨hg,.inr ⟨j,hj,hs,(L.swing_everywhere C hst hj q).mp h⟩⟩)

theorem outside_record {X : Bits A} {g : ℕ} (hg : g ∈ C.bottom)
    (hn : g ∉ L.record C X) (q : Bits D) (y : Bool) :
    L.sigB C X q y g = L.sigB C X q false g :=
  L.bottom_pivot_free C hg (fun h => hn (mem_filter.mpr ⟨hg,.inl h⟩)) X q _ _

/-- Display (4), keeping the comparison strict, even on accepting ties. -/
theorem score_recovers {X : Bits A} (ha : L.Answers C X)
    {o : ℕ} (ho : C.output = .inr o) (q : Bits D) :
    X (L.address q) = true ↔ 0 < L.valR C X q true o - L.valR C X q false o := by
  have h (y : Bool) : accept (L.valR C X q y o) = decide (X (L.address q) = y) := by
    rw [← L.sigB_eq, ← ha q]
    simp [sigB,Circuit.run,ho]
  have ht := h true
  have hf := h false
  cases e : X (L.address q) <;> simp [e] at ht hf ⊢ <;> linarith

end Grid
end
end BoolLift
#print axioms BoolLift.Grid.bottom_scalar
#print axioms BoolLift.Grid.bottom_depends
#print axioms BoolLift.Grid.swing_everywhere
#print axioms BoolLift.Grid.outside_affected
#print axioms BoolLift.Grid.score_recovers
