import MarkTail

/-! An incidence is charged to one endpoint. Charge light rows to the row
and heavy rows to the column. Even if all heavy rows meet the same column,
there are at most √H of them. Distinct positions are essential here. -/
namespace BoolLift
open Finset Real
open scoped Classical
noncomputable section

variable {I V : Type}

def incidenceCount (s : Finset I) (r : I → V) (v : V) : ℝ :=
  ((s.filter fun i => r i = v).card : ℝ)

theorem heavy_vertices (s : Finset I) (hs : s.Nonempty) (r : I → V) :
    (((s.image r).filter fun v => √(s.card:ℝ) < incidenceCount s r v).card : ℝ) ≤
      √(s.card:ℝ) := by
  let H := √(s.card:ℝ)
  have hp : 0 < H := sqrt_pos.mpr (by exact_mod_cast card_pos.mpr hs)
  let t := (s.image r).filter fun v => H < incidenceCount s r v
  have a : Set.MapsTo r (s : Set I) (s.image r : Set V) :=
    fun _ hi => mem_image_of_mem r hi
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = ∑ _v ∈ t, H := by simp [t,H]
    _ ≤ ∑ v ∈ t, incidenceCount s r v := sum_le_sum fun v hv => (mem_filter.mp hv).2.le
    _ ≤ ∑ v ∈ s.image r, incidenceCount s r v :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => Nat.cast_nonneg _
    _ = (s.card : ℝ) := by
      unfold incidenceCount
      rw [← Nat.cast_sum]
      exact congrArg Nat.cast (card_eq_sum_card_fiberwise a).symm
    _ = _ := (mul_self_sqrt (by positivity)).symm

theorem orient (s : Finset I) (hs : s.Nonempty) (r c : I → V)
    (hd : ∀ i j, r i ≠ c j)
    (hi : ∀ i j, r i = r j → c i = c j → i = j) :
    ∃ f : I → V, (∀ i, f i = r i ∨ f i = c i) ∧
      ∀ v, incidenceCount s f v ≤ √(s.card:ℝ) := by
  let H := √(s.card : ℝ)
  let f i := if incidenceCount s r (r i) ≤ H then r i else c i
  let t := (s.image r).filter fun v => H < incidenceCount s r v
  refine ⟨f,fun i => by unfold f; split <;> simp,?_⟩
  intro v
  by_cases hv : ∃ i, r i = v
  · obtain ⟨i,rfl⟩ := hv
    have hrow (j) (he : f j = r i) :
        r j = r i ∧ incidenceCount s r (r i) ≤ H := by
      unfold f at he
      split at he
      · exact ⟨he,by rwa [← he]⟩
      · exact (hd i j he.symm).elim
    by_cases hm : (s.filter fun j => f j = r i).Nonempty
    · obtain ⟨j,hj⟩ := hm
      refine le_trans ?_ (hrow j (mem_filter.mp hj).2).2
      unfold incidenceCount
      apply Nat.cast_le.mpr
      apply card_le_card
      intro k hk
      obtain ⟨h1,h2⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨h1,(hrow k h2).1⟩
    · rw [incidenceCount, not_nonempty_iff_eq_empty.mp hm,card_empty,Nat.cast_zero]
      exact sqrt_nonneg _
  · have hc (j) (he : f j = v) : c j = v ∧ H < incidenceCount s r (r j) := by
      unfold f at he
      split at he
      · exact (hv ⟨j,he⟩).elim
      · exact ⟨he,lt_of_not_ge (by assumption)⟩
    have hb : (s.filter fun i => f i = v).card ≤ t.card := by
      apply card_le_card_of_injOn r
      · intro j hj
        obtain ⟨h1,h2⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨mem_image_of_mem _ h1,(hc j h2).2⟩
      · intro i hai j haj e
        exact hi i j e ((hc i (mem_filter.mp hai).2).1.trans (hc j (mem_filter.mp haj).2).1.symm)
    exact (Nat.cast_le.mpr hb).trans (heavy_vertices s hs r)

variable {K : Type} [Fintype K] [DecidableEq K]

def marked (x : K → Color) (p : K × Color) := x p.1 = p.2

theorem rectangle_tail (s : Finset I) (hs : s.Nonempty) (r c : I → K × Color)
    (hd : ∀ i j, r i ≠ c j) (hi : ∀ i j, r i = r j → c i = c j → i = j) :
    (marks K).prob (fun x => (s.card : ℝ)/2 ≤
      ((s.filter fun i => marked x (r i) ∧ marked x (c i)).card : ℝ)) ≤
        exp (-(√(s.card : ℝ)/4)) := by
  obtain ⟨f,hf,hb⟩ := orient s hs r c hd hi
  refine (Law.prob_mono _ ?_).trans (marks_tail s hs f (by simpa only [incidenceCount, ← sum_flag] using hb))
  intro x hx
  refine hx.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro i h
  obtain ⟨hi,hr,hc⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨hi,?_⟩
  rcases hf i with e|e
  · rw [e]; exact hr
  · rw [e]; exact hc

end
end BoolLift
#print axioms BoolLift.orient
#print axioms BoolLift.rectangle_tail
