import Decode
import Counting
import WireCounts

/-! Counting form of sections 9–11. The families need not be computably
enumerable. Adaptive options are charged by a union bound over grids. -/
namespace BoolLift
open Finset
open scoped Classical
noncomputable section

def botRange (d : ℕ) := 2^d * 2 + 1
def midRange (d : ℕ) := (2^d + 1)^(d+1)
def descriptions (B F d k i u : ℕ) :=
  (B+1)^k * ((F+1)^i * (botRange d ^ k * (midRange d ^ (i*2) * (2^u * 1))))

namespace Grid
variable {ι A D : Type} [Fintype D] (L : Grid ι A D) (C : Circuit ι)

theorem bot_range (S : Finset (Bits A)) {g : ℕ} (hg : g ∈ C.bottom) :
    (S.image (L.botTable C g)).card ≤ botRange (Fintype.card D) := by
  let b (z : Query D) := L.valR C (fun _ => false) z.1 z.2 g
  let v (_ : Query D) (_ : Unit) : ℝ := 1
  refine le_trans (card_le_card (t := tables b v) ?_) ?_
  · intro t ht
    obtain ⟨X,_,rfl⟩ := mem_image.mp ht
    exact L.botTable_mem C X _ hg
  · simpa [Query,Bits,Fintype.card_fun,botRange] using tables_card b v

theorem mid_range (hp : C.Pruned) (hd : C.depth ≤ 3) (S : Finset (Bits A))
    (hr : ∀ X ∈ S, ∀ Y ∈ S, L.record C X = L.record C Y)
    (hb : ∀ X ∈ S, ∀ Y ∈ S, ∀ g ∈ L.record C X, L.botTable C g X = L.botTable C g Y)
    {gy : ℕ × Bool} (hg : gy.1 ∈ C.middle) :
    (S.image (L.midTable C gy)).card ≤ midRange (Fintype.card D) := by
  by_cases h : S.Nonempty
  · obtain ⟨Y,hY⟩ := h
    let b (q : Bits D) := L.valR C Y q gy.2 gy.1
    refine le_trans (card_le_card (t := tables b feature) ?_) ?_
    · intro t ht
      obtain ⟨X,hX,rfl⟩ := mem_image.mp ht
      exact L.midTable_mem C hp hd (hr X hX Y hY) (hb X hX Y hY) hg _
    · simpa [Bits,Fintype.card_fun,midRange] using tables_card b feature
  · simp [not_nonempty_iff_eq_empty.mp h]

variable [Fintype A]

/-- Fix both lists of gate names. First count the possible bottom
tables, then the affected middle tables conditional on those bottom
tables. The missed positions are fixed by the grid. -/
theorem class_count (hp : C.Pruned) (hd : C.depth ≤ 3)
    {o : ℕ} (ho : C.output = .inr o) (S : Finset (Bits A)) (R I : Finset ℕ)
    (ha : ∀ X ∈ S, L.Answers C X) (hs : ∀ X ∈ S, L.Stable C X)
    (hr : ∀ X ∈ S, L.record C X = R) (hi : ∀ X ∈ S, L.affected C X = I) :
    S.card ≤ botRange (Fintype.card D) ^ R.card *
      (midRange (Fintype.card D) ^ (I.card*2) * (2^L.missed.card * 1)) := by
  by_cases h : S.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨Z,hZ⟩ := h
  have hR : R ⊆ C.bottom := by rw [← hr Z hZ]; exact filter_subset ..
  have hI : I ⊆ C.middle := by rw [← hi Z hZ]; exact filter_subset ..
  refine many_count S R (L.botTable C) (fun _ hg => L.bot_range C S (hR hg)) ?_
  intro T hT hb
  have hpair : ∀ X ∈ T, ∀ Y ∈ T, L.record C X = L.record C Y :=
    fun X hX Y hY => (hr X (hT hX)).trans (hr Y (hT hY)).symm
  have htab : ∀ X ∈ T, ∀ Y ∈ T, ∀ g ∈ L.record C X, L.botTable C g X = L.botTable C g Y :=
    fun X hX Y hY => by rw [hr X (hT hX)]; exact hb X hX Y hY
  have hprod : I.card * 2 = (I ×ˢ (univ : Finset Bool)).card := by simp
  rw [hprod]
  refine many_count T _ (L.midTable C) (fun j hj =>
    L.mid_range C hp hd T hpair htab (hI (mem_product.mp hj).1)) ?_
  intro U hU hm
  refine many_count U L.missed (fun a X => X a) (fun a _ => ?_) ?_
  · simpa using (card_le_univ (U.image fun X => X a))
  intro V hV hv
  apply card_le_one.mpr
  intro X hX Y hY
  have tx := hU (hV hX)
  have ty := hU (hV hY)
  have sx := hT tx
  have sy := hT ty
  refine L.unique_payload C hp hd ho (ha X sx) (ha Y sy) (hs X sx) (hs Y sy)
    (hpair X tx Y ty) ((hi X sx).trans (hi Y sy).symm) (htab X tx Y ty) ?_ (hv X hX Y hY)
  intro g hg y
  rw [hi X sx] at hg
  exact hm X (hV hX) Y (hV hY) (g,y) (mem_product.mpr ⟨hg,mem_univ _⟩)

structure Short (X : Bits A) (k i u : ℕ) : Prop where
  answers : L.Answers C X
  stable : L.Stable C X
  records : (L.record C X).card ≤ k
  affectedSize : (L.affected C X).card ≤ i
  unknown : L.missed.card ≤ u

theorem short_count (hp : C.Pruned) (hd : C.depth ≤ 3)
    {o : ℕ} (ho : C.output = .inr o) (S : Finset (Bits A)) {k i u : ℕ}
    (h : ∀ X ∈ S, L.Short C X k i u) :
    S.card ≤ descriptions C.B C.F (Fintype.card D) k i u := by
  have hr : (S.image (L.record C)).card ≤ (C.B+1)^k := by
    refine le_trans (names_bound C.bottom _ (k := k) ?_)
      (Nat.pow_le_pow_left (Nat.add_le_add_right (C.bottom_size hp) _) _)
    intro s hs
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hs
    exact ⟨filter_subset ..,(h X hX).records⟩
  unfold descriptions
  refine split_count S (L.record C) hr ?_
  intro T hT R hR
  have hi : (T.image (L.affected C)).card ≤ (C.F+1)^i := by
    refine le_trans (names_bound C.middle _ (k := i) ?_)
      (Nat.pow_le_pow_left (Nat.add_le_add_right (C.middle_size hp hd) _) _)
    intro s hs
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hs
    exact ⟨filter_subset ..,(h X (hT hX)).affectedSize⟩
  refine split_count T (L.affected C) hi ?_
  intro U hU I hI
  by_cases hu : U.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hu]
  obtain ⟨Z,hZ⟩ := hu
  have hz := h Z (hT (hU hZ))
  have r : R.card ≤ k := by rw [← hR Z (hU hZ)]; exact hz.records
  have j : I.card ≤ i := by rw [← hI Z hZ]; exact hz.affectedSize
  refine (L.class_count C hp hd ho U R I
    (fun x hx => (h x (hT (hU hx))).answers) (fun x hx => (h x (hT (hU hx))).stable)
    (fun x hx => hR x (hU hx)) hI).trans ?_
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos _) r)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by unfold midRange; positivity)
      (Nat.mul_le_mul_right _ j)) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hz.unknown)))

/-- The options may be chosen after seeing X. They are charged explicitly
using all possible second words in the fixed shared environment. -/
theorem adaptive_count {J : Type} (options : Finset J) (grid : J → Grid ι A D)
    (hp : C.Pruned) (hd : C.depth ≤ 3) {o : ℕ} (ho : C.output = .inr o)
    (S : Finset (Bits A)) {k i u : ℕ}
    (h : ∀ X ∈ S, ∃ j ∈ options, (grid j).Short C X k i u) :
    S.card ≤ options.card * descriptions C.B C.F (Fintype.card D) k i u := by
  refine family_count S options (fun j X => (grid j).Short C X k i u) h ?_
  exact fun j _ => (grid j).short_count C hp hd ho _ (fun _ hx => (mem_filter.mp hx).2)

end Grid
end
end BoolLift
#print axioms BoolLift.Grid.class_count
#print axioms BoolLift.Grid.short_count
#print axioms BoolLift.Grid.adaptive_count
