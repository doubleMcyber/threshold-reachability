import VariationPrice
import Pivot

/-! Cost of a variable bottom gate meeting at least two groups.
For every rank charge an interval only if the position and another row
are live. Charge a failed prefix separately, without any conditioning
on the live event. -/
namespace BoolLift.Layout
open Finset Real
open scoped Classical
noncomputable section

variable {G T : Type} {r : ℕ} {B : Finset (Pos r)}

def decoyCoeff (x : Placed B) (a : G → Pos r → ℝ) (g : G) (p : Pos r) :=
  if region x.val p then 0 else a g p

def decoyLaw [Fintype G] [DecidableEq G] (a d : G → Pos r → ℝ) (x : Placed B) :=
  Decoy.law (decoyCoeff x a) d (meshSize (Pos r))

def firstRanks (s : Finset (Pos r)) (rank : Pos r → ℕ) (k : ℕ) :=
  s.filter fun p => rank p < k

def lossFee (l : ℕ) (s : Finset (Pos r)) (rank : Pos r → ℕ) (p : Pos r) (x : Placed B) :=
  if rank p < headSize l then (0 : ℝ) else flag (lost x (firstRanks s rank (rank p + 1)))

theorem fee_nn (l : ℕ) (s : Finset (Pos r)) (rank : Pos r → ℕ) (p : Pos r) (x : Placed B) :
    0 ≤ lossFee l s rank p x := by
  unfold lossFee; split
  · exact le_rfl
  · exact flag_nn _

theorem fee_mean [NeZero r] {l : ℕ} (hr : r = radius l)
    (hb : (B.card : ℝ) ≤ 2*(r:ℝ)^2/25) {s : Finset (Pos r)} {rank : Pos r → ℕ}
    {w : Pos r → ℝ} (hk : Ranking s w rank) {p : Pos r} (hp : p ∈ s) :
    (layoutLaw B hb).E (lossFee l s rank p) ≤ 2 / (r:ℝ)^8 := by
  by_cases e : rank p < headSize l
  · apply Law.le; intro x; simp [lossFee,e]; positivity
  · have he : (firstRanks s rank (rank p+1)).card = rank p + 1 := hk.pre_card (hk.lt _ hp)
    unfold lossFee
    simp only [e,↓reduceIte]
    exact lost_prob hb hr (s := firstRanks s rank (rank p+1))
      (card_pos.mp (by rw [he]; omega)) (by omega)

variable [Fintype T] (ht : Fintype.card T ≤ 8*r)

def priceAt (l : ℕ) (s : Finset (Pos r)) (rank : Pos r → ℕ) (p : Pos r) (x : Placed B) :=
  flag (other ht s p x) * tailPrice l (rank p) + lossFee l s rank p x

theorem priceAt_mean [NeZero r] {l : ℕ} (hr : r = radius l)
    (hb : (B.card : ℝ) ≤ 2*(r:ℝ)^2/25) {s : Finset (Pos r)} {rank : Pos r → ℕ}
    {w : Pos r → ℝ} (hk : Ranking s w rank) {p : Pos r} (hp : p ∈ s) :
    (layoutLaw B hb).E (priceAt ht l s rank p) ≤
      min (1 / (r:ℝ)) (s.card / (r:ℝ)^2) * tailPrice l (rank p) + 2 / (r:ℝ)^8 := by
  unfold priceAt
  rw [Law.add,Law.mul_right]
  exact add_le_add (mul_le_mul_of_nonneg_right (other_prob hb ht s p) (tailPrice_nn ..))
    (fee_mean hr hb hk hp)

theorem price_sum_mean [NeZero r] {l : ℕ} (hl : 64 ≤ l) (hr : r = radius l)
    (hb : (B.card : ℝ) ≤ 2*(r:ℝ)^2/25) {s : Finset (Pos r)} {rank : Pos r → ℕ}
    {w : Pos r → ℝ} (hk : Ranking s w rank) :
    (layoutLaw B hb).E (fun x => ∑ p ∈ s, priceAt ht l s rank p x) ≤
      131 * s.card / ((r:ℝ) * √(r:ℝ)) := by
  let c := min (1 / (r:ℝ)) (s.card / (r:ℝ)^2)
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast NeZero.pos r
  have hh : (headSize l : ℝ) ≤ √(r:ℝ) := by rw [hr]; exact head_small hl
  rw [Law.sum _ s (priceAt ht l s rank)]
  refine le_trans (sum_le_sum (fun p hp => priceAt_mean ht hr hb hk hp)) ?_
  rw [sum_add_distrib,← mul_sum,hk.sum_rank (tailPrice l),sum_const,nsmul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (tailPrice_sum l s.card)
    (show 0 ≤ c by unfold c; positivity)) le_rfl).trans
    (price_vs_reads (Nat.cast_nonneg _) hr' hh)

def extent (s : Finset (Pos r)) (a : Pos r → ℝ) (p : Pos r) (x : Placed B) :=
  flag (other ht s p x) * (2 * |a p|)

variable [Fintype G] [DecidableEq G]

theorem extent_bound (l : ℕ) (a d : G → Pos r → ℝ) (g : G) (x : Placed B)
    {s : Finset (Pos r)} {rank : Pos r → ℕ}
    (hk : Ranking s (fun i => |a g i|) rank) {p : Pos r} (hp : p ∈ s) (t : ℝ) :
    (decoyLaw a d x).prob (band (decoyCoeff x a g) t (extent ht s (a g) p x)) ≤
      priceAt ht l s rank p x := by
  let μ := decoyLaw a d x
  by_cases hm : other ht s p x
  case neg =>
    unfold extent priceAt
    rw [flag_no hm, zero_mul,zero_mul,zero_add]
    refine le_trans (b := (0:ℝ)) ?_ (fee_nn ..)
    apply Law.le; intro z
    rw [flag_no]
    unfold band Window
    intro h; linarith
  unfold priceAt extent
  rw [flag_yes hm,one_mul,one_mul]
  by_cases e : rank p < headSize l
  · refine (Law.prob_le_one ..).trans (le_add_of_le_of_nonneg ?_ (fee_nn ..))
    rw [tailPrice,flag_yes e]
    exact le_add_of_nonneg_right (by unfold halfTerm; positivity)
  let s' := firstRanks s rank (rank p+1)
  have he : s'.card = rank p + 1 := hk.pre_card (hk.lt _ hp)
  by_cases h : lost x s'
  · have hh : lossFee l s rank p x = 1 := by
      unfold lossFee; rw [ite_eq_right e]; exact flag_yes h
    rw [hh]
    exact (Law.prob_le_one ..).trans (le_add_of_nonneg_left (tailPrice_nn ..))
  let u := spare x s'
  have hc : ((rank p:ℝ)+1)/2 ≤ (u.card:ℝ) := by
    have hx := spare_size h
    rw [he,Nat.cast_add,Nat.cast_one] at hx; exact hx
  have hu : 0 < (u.card : ℝ) := lt_of_lt_of_le (by positivity) hc
  have ha (i : Pos r) (hi : i ∈ u) : |a g p| ≤ |decoyCoeff x a g i| := by
    obtain ⟨hf,hreg⟩ := mem_spare.mp hi
    obtain ⟨hsi,k⟩ := mem_filter.mp hf
    rw [decoyCoeff,ite_eq_right hreg]
    by_cases eq : i = p
    · exact eq.symm ▸ le_rfl
    · exact hk.antitone i hsi p hp (lt_of_le_of_ne (Nat.le_of_lt_succ k)
        (fun h' => eq (hk.inj hsi hp h')))
  have ht' (t' : ℝ) : μ.prob (fun z => Window t' |a g p| (linear (decoyCoeff x a g) z)) ≤
      16 / √(u.card : ℝ) :=
    Decoy.interval_sqrt (decoyCoeff x a) d g t' _ u
      (card_pos.mp (by exact_mod_cast hu)) ha
  refine le_trans (cover_equal μ _ ht' t _ 2 (by norm_num)) ?_
  apply le_add_of_le_of_nonneg _ (fee_nn ..)
  apply le_add_of_nonneg_of_le (flag_nn _)
  have hs : √((rank p:ℝ)+1) ≤ 2 * √(u.card:ℝ) :=
    sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow,sq_sqrt hu.le]; linarith⟩
  unfold halfTerm
  push_cast
  field_simp
  linarith

/-- Display (9), interval form. For each layout a random background may
be chosen before the selector decoys. Any event contained in the stated
window is covered. Neither the layout nor the center sees these decoys. -/
theorem variation_bound [NeZero r] {l : ℕ} (hl : 64 ≤ l) (hr : r = radius l)
    (hb : (B.card : ℝ) ≤ 2*(r:ℝ)^2/25) (a d : G → Pos r → ℝ) (g : G) (s : Finset (Pos r))
    {Ω : Type} (ν : Placed B → Law Ω) (center : Placed B → Ω → ℝ) :
    (layoutLaw B hb).E (fun x => (ν x).E fun z =>
      (decoyLaw a d x).prob (band (decoyCoeff x a g) (center x z)
        (∑ p ∈ s, extent ht s (a g) p x))) ≤
      131 * s.card / ((r:ℝ) * √(r:ℝ)) := by
  obtain ⟨rank,hk⟩ := exists_ranking s (fun i => |a g i|)
  refine le_trans ?_ (price_sum_mean ht hl hr hb hk)
  apply Law.mono
  intro x
  apply Law.le
  intro z
  exact cover (decoyLaw a d x) (linear (decoyCoeff x a g)) s
    (fun p => extent ht s (a g) p x) (fun p => priceAt ht l s rank p x)
    (fun p hp => extent_bound ht l a d g x hk hp) (center x z) _ le_rfl

end
end BoolLift.Layout
#print axioms BoolLift.Layout.price_sum_mean
#print axioms BoolLift.Layout.extent_bound
#print axioms BoolLift.Layout.variation_bound
