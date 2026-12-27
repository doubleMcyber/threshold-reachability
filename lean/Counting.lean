import Tables

/-! Elementary cardinality rules. The decoder is represented by uniqueness
within a transcript class, so there is no computability requirement on
weights or on enumeration of possible tables. -/
namespace BoolLift
open Finset
open scoped Classical
noncomputable section
variable {α β J : Type}

/-- Count by the range of one component, then bound each fiber. -/
theorem split_count [DecidableEq β] (S : Finset α) (f : α → β) {r t : ℕ}
    (hr : (S.image f).card ≤ r)
    (ht : ∀ T ⊆ S, ∀ b, (∀ x ∈ T, f x = b) → T.card ≤ t) : S.card ≤ r * t := by
  have h : Set.MapsTo f (S : Set α) (↑(S.image f) : Set β) :=
    fun x hx => mem_image_of_mem f hx
  calc
    _ = ∑ b ∈ S.image f, (S.filter fun x => f x = b).card := card_eq_sum_card_fiberwise h
    _ ≤ ∑ _b ∈ S.image f, t := by
      exact sum_le_sum fun b _ => ht _ (filter_subset ..) b (fun _ hx => (mem_filter.mp hx).2)
    _ = (S.image f).card * t := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hr

/-- One component per selected index. Within each final fiber all
the specified components agree pairwise. -/
theorem many_count [DecidableEq β] (S : Finset α) (s : Finset J) (f : J → α → β)
    {r t : ℕ} (hr : ∀ j ∈ s, (S.image (f j)).card ≤ r)
    (ht : ∀ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, ∀ j ∈ s, f j x = f j y) → T.card ≤ t) :
    S.card ≤ r ^ s.card * t := by
  induction s using Finset.induction_on generalizing S with
  | empty =>
    simpa using ht S (Subset.refl _) (fun _ _ _ _ _ hj => by simp at hj)
  | @insert j s hj ih =>
    rw [card_insert_of_notMem hj, pow_succ', mul_assoc]
    refine split_count S (f j) (hr j (mem_insert_self ..)) fun T hT b hb => ?_
    refine ih T (fun i hi => (card_le_card (image_mono _ hT)).trans
      (hr i (mem_insert_of_mem hi))) ?_
    intro U hU hf
    apply ht U (hU.trans hT)
    intro x hx y hy i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact (hb x (hU hx)).trans (hb y (hU hy)).symm
    · exact hf x hx y hy i hi

/-- Enumerate subsets of an arbitrary finite name pool. Gate names
themselves can be unbounded naturals. -/
theorem names_bound {G : Type} (pool : Finset G) (S : Finset (Finset G))
    {k : ℕ} (h : ∀ s ∈ S, s ⊆ pool ∧ s.card ≤ k) :
    S.card ≤ (pool.card + 1)^k := by
  let pack (s : Finset G) : Finset pool := univ.filter fun g => g.val ∈ s
  have hmap (s : Finset G) (hs : s ∈ S) : (pack s).image Subtype.val = s := by
    ext g
    simp only [mem_image,pack,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact hi
    · intro hg; exact ⟨⟨g,(h s hs).1 hg⟩,hg,rfl⟩
  have hi : Set.InjOn pack (↑S : Set (Finset G)) := by
    intro s hs t ht e
    calc
      s = (pack s).image Subtype.val := (hmap s hs).symm
      _ = (pack t).image Subtype.val := by rw [e]
      _ = t := hmap t ht
  rw [← card_image_of_injOn hi]
  have hsmall : ∀ s ∈ S.image pack, s.card ≤ Fintype.card (Fin k) := by
    intro s hs
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    rw [← card_image_of_injective _ Subtype.val_injective, hmap _ ha, Fintype.card_fin]
    exact (h a ha).2
  simpa using small_sets_bound (S.image pack) hsmall

theorem family_count [DecidableEq α] (S : Finset α) (options : Finset J)
    (p : J → α → Prop) {t : ℕ}
    (h : ∀ a ∈ S, ∃ i ∈ options, p i a)
    (hc : ∀ i ∈ options, (S.filter (p i)).card ≤ t) : S.card ≤ options.card * t := by
  calc
    _ ≤ (options.biUnion (fun i => S.filter (p i))).card := by
      apply card_le_card
      intro a ha
      obtain ⟨i,hi,hp⟩ := h a ha
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨ha,hp⟩⟩
    _ ≤ ∑ i ∈ options, (S.filter (p i)).card := card_biUnion_le
    _ ≤ ∑ _i ∈ options, t := sum_le_sum hc
    _ = _ := by simp

end
end BoolLift
#print axioms BoolLift.many_count
#print axioms BoolLift.names_bound
#print axioms BoolLift.family_count
