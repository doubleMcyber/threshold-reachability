import Variation

/-! Dyadic decomposition of a ranked finite list. The head is charged by
a single event. Blocks that overlap the head cause no undercount. -/
namespace BoolLift
open Finset Real
open scoped Classical
noncomputable section

def levelCount (l : ℕ) := 33 + 2*l

def scales (l n : ℕ) :=
  (range (levelCount l)).filter fun j => headSize l ≤ 2^j ∧ 2^j < n

theorem scale_count {l : ℕ} (n : ℕ) (hl : 33 ≤ l) : (scales l n).card ≤ 3*l := by
  refine (card_filter_le ..).trans ?_
  rw [card_range,levelCount]
  omega

theorem scale_cover {l n k : ℕ} (hn : n ≤ 2^(levelCount l))
    (hh : 2*headSize l ≤ k) (hk : k < n) (hl : 1 ≤ l) :
    ∃ j ∈ scales l n, 2^j ≤ k ∧ k < 2*(2^j) := by
  have hk0 : 0 < k := lt_of_lt_of_le (by unfold headSize; positivity) hh
  let j := Nat.log 2 k
  have a : 2^j ≤ k := Nat.pow_log_le_self _ hk0.ne'
  have b : k < 2*2^j := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) k
  have h : j < levelCount l := by
    by_contra! e
    have := Nat.pow_le_pow_right (by decide : 0 < 2) e
    omega
  exact ⟨j,mem_filter.mpr ⟨mem_range.mpr h,by omega,by omega⟩,a,b⟩

variable {I : Type}

def blockOf (s : Finset I) (f : I → ℕ) (h : ℕ) :=
  s.filter fun i => h ≤ f i ∧ f i < 2*h

def normOn (s : Finset I) (w : I → ℝ) := √(∑ i ∈ s, w i)

theorem rank_filter_le {R : Type} [LinearOrder R] {s : Finset I} {w : I → R}
    {f : I → ℕ} (hr : Ranking s w f) (h : ℕ) :
    (s.filter (fun i => f i < h)).card ≤ h := by
  by_cases e : h ≤ s.card
  · exact (hr.pre_card e).le
  · exact (card_filter_le ..).trans (le_of_not_ge e)

theorem block_size {R : Type} [LinearOrder R] {s : Finset I} {w : I → R}
    {f : I → ℕ} (hr : Ranking s w f) (h : ℕ) :
    (blockOf s f h).card ≤ 2*h := by
  refine le_trans (card_le_card ?_) (rank_filter_le hr _)
  intro i hi
  obtain ⟨hi,_,hhi⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,hhi⟩

theorem block_norm_sum {J : Type} (s : Finset J) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    √(∑ j ∈ s, w j) ≤ ∑ j ∈ s, √(w j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj]
    have hu : 0 ≤ ∑ k ∈ s, w k := sum_nonneg (fun _ _ => hw _)
    refine le_trans ?_ (add_le_add le_rfl ih)
    apply sqrt_le_iff.mpr
    exact ⟨by positivity, by
      nlinarith [sq_sqrt (hw j),sq_sqrt hu,
        mul_nonneg (sqrt_nonneg (w j)) (sqrt_nonneg (∑ k ∈ s, w k))]⟩

theorem dyadic_norm [Fintype I] {R : Type} [LinearOrder R] {s : Finset I} {v : I → R}
    {f : I → ℕ} (hr : Ranking s v f) {l : ℕ} (hl : 1 ≤ l)
    (hn : s.card ≤ 2^(levelCount l)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, w i ≠ 0 → i ∈ s ∧ 2*headSize l ≤ f i) :
    normOn univ w ≤ ∑ j ∈ scales l s.card, normOn (blockOf s f (2^j)) w := by
  let u j i := if i ∈ blockOf s f (2^j) then w i else 0
  have hu (j i) : 0 ≤ u j i := by unfold u; split <;> simp [hw]
  have he (j) : (∑ i, u j i) = ∑ i ∈ blockOf s f (2^j), w i := by
    unfold u; rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  have hs : (∑ i, w i) ≤ ∑ j ∈ scales l s.card, ∑ i ∈ blockOf s f (2^j), w i := by
    simp only [← he]
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    by_cases h : w i = 0
    · rw [h]; exact sum_nonneg (fun j _ => hu j i)
    obtain ⟨hi,hh⟩ := ha i h
    obtain ⟨j,hj,low,high⟩ := scale_cover hn hh (hr.lt i hi) hl
    have hb : i ∈ blockOf s f (2^j) := mem_filter.mpr ⟨hi,low,high⟩
    simpa only [u,hb,↓reduceIte] using
      (single_le_sum (f := fun j => u j i) (fun j _ => hu j i) hj)
  exact (sqrt_le_sqrt hs).trans (block_norm_sum _ _ fun j => sum_nonneg fun _ _ => hw _)

/-- The h-th largest magnitude dominates the following block and
is no larger than any of the first h magnitudes. -/
theorem rank_scale {s : Finset I} {w : I → ℝ} {f : I → ℕ} (hr : Ranking s w f)
    {h : ℕ} (hh : 0 < h) (hn : h ≤ s.card) :
    ∃ i ∈ s, (∀ k ∈ s, f k < h → w i ≤ w k) ∧
      ∀ k ∈ blockOf s f h, w k ≤ w i := by
  have he : h-1 ∈ s.image f := by rw [hr.image]; exact mem_range.mpr (by omega)
  obtain ⟨i,hi,e⟩ := mem_image.mp he
  refine ⟨i,hi,?_,?_⟩
  · intro k hk h'
    by_cases hki : k = i
    · rw [hki]
    · exact hr.antitone _ hk _ hi (lt_of_le_of_ne (by omega) (fun h => hki (hr.inj hk hi h)))
  · intro k hk
    obtain ⟨hk,lo,_⟩ := mem_filter.mp hk
    exact hr.antitone _ hi _ hk (by omega)

end
end BoolLift
#print axioms BoolLift.scale_cover
#print axioms BoolLift.dyadic_norm
#print axioms BoolLift.rank_scale
