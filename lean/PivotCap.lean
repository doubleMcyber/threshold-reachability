import Pivot
import Condition
import Scale

/-! Raw supports can strictly contain supports of merged coefficients.
Charge the read cap before cancellation, and assign amplitudes after
cancellation. The pivot law is uniform on the smaller admissible set. -/
namespace BoolLift
open Finset Real
open scoped Classical
noncomputable section
variable {G I : Type} [Fintype G] [Fintype I]

def Contains (raw a : G → I → ℝ) : Prop := ∀ g i, a g i ≠ 0 → raw g i ≠ 0

theorem Contains.total {raw a : G → I → ℝ} (h : Contains raw a) :
    readTotal a ≤ readTotal raw := by
  exact sum_le_sum fun g _ => Nat.cast_le.mpr (card_le_card
    (fun i hi => mem_nz.mpr (h g i (mem_nz.mp hi))))

theorem Contains.cols {raw a d : G → I → ℝ} {Δ : ℝ} (h : Contains raw a) :
    allowed raw d Δ ⊆ allowed a d Δ := by
  intro i hi
  have hs : readSet a i ⊆ readSet raw i :=
    fun g hg => mem_filter.mpr ⟨mem_univ _,h g i (mem_filter.mp hg).2⟩
  obtain ⟨hu,hc⟩ := allowed_iff.mp hi
  exact allowed_iff.mpr ⟨hu,(Nat.cast_le.mpr (card_le_card hs)).trans hc⟩

structure PivotSetup (raw a : G → I → ℝ) (Δ : ℝ) where
  amp : G → I → ℝ
  valid : Allocation amp
  profile : Profiled a amp Δ
  contains : Contains raw a
  size : (Fintype.card I : ℝ)/2 ≤ (allowed raw amp Δ).card
  existsPos : (allowed raw amp Δ).Nonempty

theorem setup_exists {raw a : G → I → ℝ} {Δ : ℝ} (h : Contains raw a)
    (hi : 0 < Fintype.card I) (hd : 0 < Δ) (ht : 10*readTotal raw ≤ (Fintype.card I:ℝ)*Δ) :
    Nonempty (PivotSetup raw a Δ) := by
  obtain ⟨d,hv,hp⟩ := profiled_exists a Δ
  let s := closedCols d ∪ heavyCols raw Δ
  have hc : (s.card : ℝ) ≤ (closedCols d).card + ((heavyCols raw Δ).card : ℝ) := by
    exact_mod_cast card_union_le (closedCols d) (heavyCols raw Δ)
  have hs : (s.card : ℝ) ≤ (Fintype.card I : ℝ) / 2 := by
    have hx : 4 * readTotal a / Δ + readTotal raw / Δ ≤ (Fintype.card I : ℝ) / 2 := by
      rw [← add_div,div_le_iff₀ hd]; linarith [h.total]
    exact hc.trans ((add_le_add (profile_closed hd hp) (heavy_count raw hd)).trans hx)
  have hm : (Fintype.card I : ℝ)/2 ≤ (allowed raw d Δ).card := by
    change _ ≤ ((univ \ s).card : ℝ)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ _)]
    linarith
  have hpos : 0 < ((allowed raw d Δ).card:ℝ) := lt_of_lt_of_le (by positivity) hm
  exact ⟨d,hv,hp,h,hm,card_pos.mp (by exact_mod_cast hpos)⟩

namespace PivotSetup
variable {raw a : G → I → ℝ} {Δ : ℝ} (Y : PivotSetup raw a Δ)

abbrev choices := allowed raw Y.amp Δ
abbrev Index := ↥Y.choices

instance indexNonempty : Nonempty Y.Index := Y.existsPos.to_subtype

theorem cap (i : Y.Index) : ((readSet raw i).card : ℝ) ≤ Δ :=
  (allowed_iff.mp i.property).2

theorem single (i : I) : (Law.uniform Y.Index).prob (fun j => j.val = i) ≤
    2 / (Fintype.card I:ℝ) :=
  (Law.restricted_eq Y.choices Y.existsPos (fun j => flag (j = i))).trans_le
    (pivot_raw Y.existsPos Y.size i)

variable [DecidableEq G] [DecidableEq I]

/-- A conditional family of bounds is enough. Its outcome type can
depend on the pivot (for example, the set of admissible layouts). -/
theorem average {l : ℕ} (hl : 1 ≤ l) (hl' : (l:ℝ) ≤ √Δ)
    (hn : Fintype.card I ≤ 2^(2*l)) (g : G) (f : Y.Index → ℝ)
    (hf : ∀ (i : Y.Index) c, (∀ b, (yLaw a Y.amp i).prob (flipAt a g i b) ≤ c) → f i ≤ c) :
    (Law.uniform Y.Index).E f ≤ 6400 * √Δ / (Fintype.card I:ℝ) := by
  obtain ⟨c,hc,hb⟩ := pivot_charges Y.valid Y.profile hl hl' hn g
  have hw : (∑ i ∈ Y.choices, c i) ≤ 3200 * √Δ := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg Y.contains.cols ?_) hc
    exact fun i hi _ => (Law.prob_nn _ _).trans (hb i hi 0)
  have hm : 0 < (Fintype.card I:ℝ) := by
    exact_mod_cast (card_pos.mpr Y.existsPos).trans_le (card_le_univ _)
  calc
    _ ≤ (Law.uniform Y.Index).E (fun i => c i.val) :=
      Law.mono _ fun i => hf i _ (hb i (Y.contains.cols i.property))
    _ = (∑ i ∈ Y.choices, c i) / Y.choices.card :=
      (Law.restricted_eq _ Y.existsPos c).trans (Law.uniformOn_E ..)
    _ ≤ (3200 * √Δ) / ((Fintype.card I : ℝ)/2) :=
      (div_le_div_of_nonneg_right hw (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) Y.size)
    _ = _ := by ring

end PivotSetup
end
end BoolLift
#print axioms BoolLift.setup_exists
#print axioms BoolLift.PivotSetup.cap
#print axioms BoolLift.PivotSetup.single
#print axioms BoolLift.PivotSetup.average
