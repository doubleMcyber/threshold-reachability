import Model

/-! Layer accounting for the pruned DAG. Counts charge each occurrence at
its receiver. The output has no layer count even if it is a raw threshold. -/
namespace BoolLift.Circuit
open Finset
open scoped Classical
noncomputable section
variable {ι : Type} (C : Circuit ι)

def Const (s : Src ι) : Prop := ∀ x, C.eval x s = C.eval (fun _ => false) s

structure Pruned : Prop where
  used : ∀ g ∈ C.gates, C.output ≠ .inr g → ∃ h ∈ C.gates, Sum.inr g ∈ C.fan h
  varies : ∀ g ∈ C.gates, ¬ C.Const (.inr g)
  merged : ∀ g ∈ C.gates, ∀ s ∈ C.fan g, C.more g s = []

def rawOnly (g : ℕ) : Prop := ∀ h, Sum.inr h ∉ C.fan g

def bottom := C.gates.filter fun g => C.output ≠ .inr g ∧ C.rawOnly g
def middle := C.gates.filter fun g => C.output ≠ .inr g ∧ ¬ C.rawOnly g
def rawFan (g : ℕ) := (C.fan g).filter (fun s => s.isLeft)
def botFan (g : ℕ) := (C.fan g).filter (fun s => ∃ h ∈ C.bottom, s = .inr h)

def B := ∑ g ∈ C.bottom, ∑ s ∈ C.rawFan g, C.cost g s
def M := ∑ g ∈ C.middle, ∑ s ∈ C.rawFan g, C.cost g s
def F := ∑ g ∈ C.middle, ∑ s ∈ C.botFan g, C.cost g s

theorem charge_le (G : Finset ℕ) (f : ℕ → Finset (Src ι))
    (hg : G ⊆ C.gates) (hs : ∀ g ∈ G, f g ⊆ C.fan g) :
    (∑ g ∈ G, ∑ s ∈ f g, C.cost g s) ≤ C.W := by
  refine le_trans (b := ∑ g ∈ G, C.incoming g) (sum_le_sum ?_)
    (sum_le_sum_of_subset_of_nonneg hg (fun _ _ _ => Nat.zero_le _))
  exact fun g h => sum_le_sum_of_subset_of_nonneg (hs g h) (fun _ _ _ => Nat.zero_le _)

theorem B_le : C.B ≤ C.W :=
  C.charge_le _ _ (filter_subset ..) (fun _ _ => filter_subset ..)
theorem M_le : C.M ≤ C.W :=
  C.charge_le _ _ (filter_subset ..) (fun _ _ => filter_subset ..)
theorem F_le : C.F ≤ C.W :=
  C.charge_le _ _ (filter_subset ..) (fun _ _ => filter_subset ..)

@[simp] theorem mem_bottom {g : ℕ} :
    g ∈ C.bottom ↔ g ∈ C.gates ∧ C.output ≠ .inr g ∧ C.rawOnly g := by simp [bottom]
@[simp] theorem mem_middle {g : ℕ} :
    g ∈ C.middle ↔ g ∈ C.gates ∧ C.output ≠ .inr g ∧ ¬ C.rawOnly g := by simp [middle]

theorem gate_index_bound (hp : C.Pruned) : C.gates.card ≤ C.W := by
  calc
    _ = ∑ _g ∈ C.gates, 1 := by simp
    _ ≤ C.W := by
      refine sum_le_sum fun g hg => le_trans ?_ (C.fan_le_incoming g)
      apply Finset.card_pos.mpr
      by_contra h
      have he := not_nonempty_iff_eq_empty.mp h
      exact hp.varies g hg fun x => by
        rw [eval_gate, eval_gate]
        simp [score, weighted, he]

theorem rawOnly_iff (g : ℕ) : C.rawOnly g ↔ C.depthAt (.inr g) = 1 := by
  constructor
  · intro hr
    rw [depth_gate]
    have h : (C.fan g).sup C.depthAt ≤ 0 := by
      refine Finset.sup_le fun s hs => ?_
      cases s with
      | inl => exact le_rfl
      | inr j => exact (hr j hs).elim
    omega
  · intro h j hj
    have := C.depth_step hj
    have := C.depth_pos j
    omega

theorem nonout_lt (hp : C.Pruned) {g : ℕ} (hg : g ∈ C.gates)
    (hne : C.output ≠ .inr g) : C.depthAt (.inr g) < C.depth := by
  obtain ⟨h,hh,hw⟩ := hp.used g hg hne
  exact (C.depth_step hw).trans_le (C.depth_le hh)

theorem middle_depth (hp : C.Pruned) (hd : C.depth ≤ 3)
    {g : ℕ} (hg : g ∈ C.middle) : C.depthAt (.inr g) = 2 := by
  obtain ⟨a,b,c⟩ := C.mem_middle.mp hg
  have := C.nonout_lt hp a b
  have := C.depth_pos g
  rw [rawOnly_iff] at c
  omega

theorem middle_to_output (hp : C.Pruned) (hd : C.depth ≤ 3)
    {g h : ℕ} (hg : g ∈ C.middle) (hh : h ∈ C.gates) (hw : .inr g ∈ C.fan h) :
    C.output = .inr h := by
  by_contra ne
  have := C.nonout_lt hp hh ne
  have := C.middle_depth hp hd hg
  have := C.depth_step hw
  omega

theorem middle_input (hp : C.Pruned) (hd : C.depth ≤ 3)
    {g h : ℕ} (hg : g ∈ C.middle) (hw : .inr h ∈ C.fan g) : h ∈ C.bottom := by
  have hdg := C.middle_depth hp hd hg
  obtain ⟨a,b,c⟩ := C.mem_middle.mp hg
  have hh := C.closed g a h hw
  have hh1 := C.depth_step hw
  have hh2 := C.depth_pos h
  refine C.mem_bottom.mpr ⟨hh, ?_, (C.rawOnly_iff _).mpr (by omega)⟩
  intro e
  obtain ⟨j,hj,hgj⟩ := hp.used g a b
  have ej := C.middle_to_output hp hd hg hj hgj
  have : h = j := Sum.inr.inj (e.symm.trans ej)
  have := C.earlier g h hw
  have := C.earlier j g hgj
  omega

end
end BoolLift.Circuit
#print axioms BoolLift.Circuit.B_le
#print axioms BoolLift.Circuit.M_le
#print axioms BoolLift.Circuit.F_le
#print axioms BoolLift.Circuit.gate_index_bound
#print axioms BoolLift.Circuit.middle_to_output
#print axioms BoolLift.Circuit.middle_input
