import Grid
import WireCounts
import Law

/-! Charges before conditioning on success. An outcome can include all
the random choices, including the payload and later adaptive options. -/
namespace BoolLift
open Finset
open scoped Classical
noncomputable section

variable {ι A D Ω : Type}

def Grid.PivotWire (L : Grid ι A D) (s : Src ι) : Prop :=
  ∃ i, s = .inl i ∧ ∃ h, L.wire i = .pivot h

def Grid.SwingWire (L : Grid ι A D) (C : Circuit ι) (X : Bits A) (s : Src ι) : Prop :=
  ∃ g, s = .inr g ∧ L.swing C X g

def Grid.PivotSet (L : Grid ι A D) (C : Circuit ι) :=
  C.bottom.filter (L.Pivot C)

theorem Grid.pivot_iff (L : Grid ι A D) (C : Circuit ι) (g : ℕ) :
    L.Pivot C g ↔ ∃ s ∈ C.rawFan g, L.PivotWire s := by
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨_,C.raw_in.mpr hi,i,rfl,h⟩
  · rintro ⟨_,hs,i,rfl,h⟩
    exact ⟨i,C.raw_in.mp hs,h⟩

namespace Charge
variable (μ : Law Ω) (C : Circuit ι) (L : Ω → Grid ι A D) (X : Ω → Bits A)

theorem gate_charge {a b : ℝ}
    (hr : ∀ i, μ.prob (fun w => ∃ t, (L w).wire i = .pivot t) ≤ a)
    (hs : ∀ j ∈ C.bottom, μ.prob (fun w => (L w).swing C (X w) j) ≤ b)
    (g : ℕ) :
    μ.prob (fun w => (L w).Pivot C g ∨
      ∃ h ∈ C.bottom, Sum.inr h ∈ C.fan g ∧ (L w).swing C (X w) h) ≤
      (C.rawFan g).card * a + (C.botFan g).card * b := by
  refine (μ.prob_or _ _).trans (add_le_add ?_ ?_)
  · refine le_trans (μ.prob_mono (fun w => ((L w).pivot_iff C g).mp)) ?_
    refine (μ.union (C.rawFan g) (fun s w => (L w).PivotWire s)).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun s h => ?_
    cases s with
    | inl i => simpa [Grid.PivotWire] using hr i
    | inr j => simp [Circuit.rawFan] at h
  · refine le_trans (μ.prob_mono (q := fun w =>
      ∃ s ∈ C.botFan g, (L w).SwingWire C (X w) s) ?_) ?_
    · rintro w ⟨j,hj,hw,hc⟩
      exact ⟨_, C.bot_in.mpr ⟨hw,hj⟩,j,rfl,hc⟩
    refine (μ.union (C.botFan g) (fun s w => (L w).SwingWire C (X w) s)).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun s h => ?_
    cases s with
    | inl i => simp [Circuit.botFan] at h
    | inr j => simpa [Grid.SwingWire] using hs j (C.bot_in.mp h).2

/-- Display (10) when a = 2/m and b = C√Δ/m. No independence among
swings is used, and the swing of a shared gate is charged at each use. -/
theorem reference (hp : C.Pruned) {a b : ℝ}
    (hr : ∀ i, μ.prob (fun w => ∃ t, (L w).wire i = .pivot t) ≤ a)
    (hs : ∀ j ∈ C.bottom, μ.prob (fun w => (L w).swing C (X w) j) ≤ b) :
    μ.E (fun w => (((L w).affected C (X w)).card : ℝ)) ≤ (C.M : ℝ)*a + (C.F : ℝ)*b := by
  unfold Grid.affected
  rw [μ.card_filter C.middle (fun g w => (L w).Pivot C g ∨
      ∃ h ∈ C.bottom, Sum.inr h ∈ C.fan g ∧ (L w).swing C (X w) h),
    C.M_plain hp, C.F_plain hp, Nat.cast_sum, Nat.cast_sum, sum_mul, sum_mul,
    ← sum_add_distrib]
  exact sum_le_sum (fun g _ => gate_charge μ C L X hr hs g)

/-- Expected extra records from a per-gate bound of the form (9). -/
theorem records (hp : C.Pruned) {delta gamma : ℝ}
    (hd : μ.E (fun w => (((L w).PivotSet C).card : ℝ)) ≤ delta)
    (hv : ∀ g ∈ C.bottom, μ.prob (fun w =>
      (L w).Multi C g ∧ (L w).Moves C (X w) g) ≤ (C.rawFan g).card * gamma) :
    μ.E (fun w => (((L w).record C (X w)).card : ℝ)) ≤ delta + C.B * gamma := by
  unfold Grid.PivotSet at hd
  rw [μ.card_filter C.bottom (fun g w => (L w).Pivot C g)] at hd
  unfold Grid.record
  rw [μ.card_filter C.bottom (fun g w => (L w).Pivot C g ∨
    (L w).Multi C g ∧ (L w).Moves C (X w) g)]
  refine le_trans ?_ (add_le_add_left hd (C.B * gamma))
  rw [C.B_plain hp, Nat.cast_sum, sum_mul, ← sum_add_distrib]
  exact sum_le_sum fun g hg =>
    (μ.prob_or _ _).trans (add_le_add le_rfl (hv g hg))

end Charge
end
end BoolLift
#print axioms BoolLift.Charge.reference
#print axioms BoolLift.Charge.records
