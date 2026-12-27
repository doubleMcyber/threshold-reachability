import Model
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! A sign-table bound for arbitrary known offsets. Two opposite patterns
eliminate the offsets, so neither general position nor moving ties is needed. -/
namespace BoolLift
open Finset
open scoped Classical
noncomputable section
variable {Q P : Type} [Fintype Q] [Fintype P]

def supportBits (x : Bits Q) := univ.filter (fun q => x q = true)

@[simp] theorem mem_supportBits {x : Bits Q} {i : Q} :
    i ∈ supportBits x ↔ x i = true := by simp [supportBits]

theorem supportBits_injective : Function.Injective (supportBits (Q := Q)) := by
  intro x y h
  funext q
  rw [Bool.eq_iff_iff, ← mem_supportBits, h, mem_supportBits]

/-- Every subset of size at most |P| can be described by |P| symbols
from Q with a padding symbol. -/
def unpack (f : P → Option Q) : Finset Q := univ.filter fun q => ∃ p, f p = some q

theorem pack_exists (s : Finset Q) (h : s.card ≤ Fintype.card P) :
    ∃ f : P → Option Q, unpack f = s := by
  have hh : Fintype.card s ≤ Fintype.card P := by simpa using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hh
  let g : s → Option Q := fun q => some q.val
  let f := Function.extend e g (fun _ => none)
  refine ⟨f,?_⟩
  ext q
  simp only [unpack, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨p,hp⟩
    by_cases he : ∃ i, e i = p
    · obtain ⟨i,rfl⟩ := he
      rw [show f (e i) = g i from e.injective.extend_apply ..] at hp
      have hi : i.val = q := Option.some.inj hp
      exact hi ▸ i.property
    · rw [show f p = none from Function.extend_apply' _ _ _ he] at hp
      contradiction
  · intro hq
    exact ⟨e ⟨q,hq⟩, e.injective.extend_apply g (fun _ => none) ⟨q,hq⟩⟩

theorem small_sets_bound (A : Finset (Finset Q))
    (h : ∀ s ∈ A, s.card ≤ Fintype.card P) :
    A.card ≤ (Fintype.card Q + 1) ^ Fintype.card P := by
  calc
    _ ≤ (univ.image (unpack (P := P) (Q := Q))).card := by
      apply card_le_card
      intro s hs
      obtain ⟨f,hf⟩ := pack_exists s (h s hs)
      exact mem_image.mpr ⟨f,mem_univ _,hf⟩
    _ ≤ (univ : Finset (P → Option Q)).card := card_image_le
    _ = _ := by rw [card_univ, Fintype.card_fun, Fintype.card_option]

def offsetScore (b : Q → ℝ) (v : Q → P → ℝ) (a : P → ℝ) (q : Q) :=
  b q + ∑ p, a p * v q p

def tables (b : Q → ℝ) (v : Q → P → ℝ) : Finset (Bits Q) :=
  univ.filter fun t => ∃ a : P → ℝ, ∀ q, t q = accept (offsetScore b v a q)

theorem shatter_signs {b : Q → ℝ} {v : Q → P → ℝ} {s : Finset Q}
    (hs : ((tables b v).image supportBits).Shatters s) (p : s → Prop) :
    ∃ a : P → ℝ, ∀ i : s, 0 ≤ offsetScore b v a i ↔ p i := by
  let t := s.filter fun q => ∃ h : q ∈ s, p ⟨q,h⟩
  obtain ⟨u,hu,eu⟩ := hs (show t ⊆ s from filter_subset ..)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
  obtain ⟨a,ha⟩ := (mem_filter.mp hy).2
  refine ⟨a,fun i => ?_⟩
  have e : (i.val ∈ s ∩ supportBits y) ↔ (i.val ∈ t) := by rw [eu]
  simpa [t,i.property,ha] using e

/-- A shattered family of tests has linearly independent feature vectors.
On a putative nonzero dependence choose the positive and negative sign
patterns. Their score difference has strictly positive pairing with the
dependence, but that pairing is zero by linearity. -/
theorem shattered_independent {b : Q → ℝ} {v : Q → P → ℝ} {s : Finset Q}
    (hs : ((tables b v).image supportBits).Shatters s) :
    LinearIndependent ℝ (fun i : s => v i) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  by_contra hj
  obtain ⟨a,ha⟩ := shatter_signs hs fun i => 0 < c i
  obtain ⟨d,hd⟩ := shatter_signs hs fun i => c i < 0
  let z (i : s) := offsetScore b v a i - offsetScore b v d i
  have hpos : ∀ i : s, c i ≠ 0 → 0 < c i * z i := by
    intro i hi
    rcases lt_or_gt_of_ne hi with h | h
    · have hl := (hd i).mpr h
      have hr := lt_of_not_ge (mt (ha i).mp (not_lt_of_ge h.le))
      exact mul_pos_of_neg_of_neg h (sub_neg.mpr (hr.trans_le hl))
    · have hl := (ha i).mpr h
      have hr := lt_of_not_ge (mt (hd i).mp (not_lt_of_ge h.le))
      exact mul_pos h (sub_pos.mpr (hr.trans_le hl))
  have hsum : 0 < ∑ i : s, c i * z i := by
    refine sum_pos' (fun i _ => ?_) ⟨j,mem_univ _,hpos j hj⟩
    by_cases h : c i = 0
    · simp [h]
    · exact (hpos i h).le
  have he : ∀ p, (∑ i : s, c i * v i p) = 0 := fun p => by
    simpa [sum_apply] using congrFun hc p
  have hz : (∑ i : s, c i * z i) = 0 := by
    calc
      _ = ∑ i : s, ∑ p, (a p - d p) * (c i * v i p) := by
        refine sum_congr rfl fun i _ => ?_
        simp only [z, offsetScore, add_sub_add_left_eq_sub, ← sum_sub_distrib, mul_sum]
        exact sum_congr rfl fun p _ => by ring
      _ = 0 := by rw [sum_comm]; simp only [← mul_sum, he, mul_zero, sum_const_zero]
  exact (ne_of_gt hsum) hz

/-- Section 10. Counts Boolean functions, including all degeneracies. -/
theorem tables_card (b : Q → ℝ) (v : Q → P → ℝ) :
    (tables b v).card ≤ (Fintype.card Q + 1) ^ Fintype.card P := by
  rw [← card_image_of_injective _ supportBits_injective]
  refine (card_le_card_shatterer _).trans (small_sets_bound _ fun s hs => ?_)
  have h := (shattered_independent (mem_shatterer.mp hs)).fintype_card_le_finrank
  simpa [Module.finrank_pi] using h

end
end BoolLift
#print axioms BoolLift.pack_exists
#print axioms BoolLift.shattered_independent
#print axioms BoolLift.tables_card
