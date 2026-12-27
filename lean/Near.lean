import BlockLaw

/-! Section 5. The radius uses the norm of physical live coefficients.
When each switch occurs at most four times, the merged switch norm is
at most twice that norm. A factor two in the marking radius is harmless. -/
namespace BoolLift
open Finset Real
open scoped Classical
noncomputable section

def nearRate (l r A : ℝ) := 100000*l^4 * (1/r + 1/(√r*√A))

theorem block_total_price {l r A : ℝ} (hl : 1 ≤ l) (hr : 1 ≤ r) (ha : 0 < A) :
    2048*l^2/r + 3*l*(32000*l^3*(1/r+1/(√r*√A)) + 2/r^8) ≤ nearRate l r A := by
  have hr0 : 0 < r := by linarith
  let Z := 1/r+1/(√r*√A)
  have hz : 1/r ≤ Z := le_add_of_nonneg_right (by positivity)
  have hz0 : 0 ≤ Z := (by positivity : 0 ≤ 1/r).trans hz
  have a : 2048*l^2/r ≤ 2048*l^4 * Z := by
    rw [show 2048*l^2/r = 2048*l^2*(1/r) by ring]
    gcongr ; norm_num
  have b : 2/r^8 ≤ 2*l^3*Z := by
    calc
      _ ≤ 2/r := by
        refine div_le_div_of_nonneg_left (by norm_num) hr0 ?_
        exact le_self_pow₀ hr (by decide)
      _ = 2*(1/r) := by ring
      _ ≤ 2*l^3*Z :=
        mul_le_mul (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hl)) hz
          (by positivity) (by positivity)
  change 2048*l^2/r + 3*l*(32000*l^3*Z + 2/r^8) ≤ 100000*l^4 * Z
  linarith [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 3*l),
    show 0 ≤ l^4 * Z by positivity]

namespace Layout
variable {r : ℕ} {T : Type} [Fintype T] (ht : Fintype.card T ≤ 8*r)
    {B : Finset (Pos r)}

def early (l : ℕ) (s : Finset (Pos r)) (f : Pos r → ℕ) (x : Placed B) : Prop :=
  ∃ p ∈ firstRanks s f (2 * headSize l), (sites ht x).Live p

def nearFee (l : ℕ) (A : ℝ) (s : Finset (Pos r)) (f : Pos r → ℕ) (x : Placed B) :=
  flag (early ht l s f x) + ∑ j ∈ scales l s.card, blockFee ht l A s f (2^j) x

theorem nearFee_mean [NeZero r] {l : ℕ} (hl : 64 ≤ l) (hr : r = radius l)
    (hb : (B.card : ℝ) ≤ 2*(r:ℝ)^2/25) {A : ℝ} (ha : 0 < A)
    {s : Finset (Pos r)} {f : Pos r → ℕ} {w : Pos r → ℝ} (hf : Ranking s w f) :
    (layoutLaw B hb).E (nearFee ht l A s f) ≤ nearRate l r A := by
  let μ := layoutLaw B hb
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from NeZero.pos r)
  have hl1 : 1 ≤ l := by omega
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl1
  have hr0 : (0:ℝ) < r := by linarith
  have h1 : μ.prob (early ht l s f) ≤ 2048*(l:ℝ)^2/r := by
    have h := μ.prob_exists_le (firstRanks s f (2 * headSize l))
      (fun p x => (sites ht x).Live p) (p := early ht l s f) (fun _ hx => hx)
      (fun p _ => live_chance hb ht p)
    refine h.trans ?_
    have hs : ((firstRanks s f (2 * headSize l)).card:ℝ) ≤ 2048*(l:ℝ)^2 := by
      have hi : (firstRanks s f (2 * headSize l)).card ≤ 2 * headSize l := rank_filter_le hf _
      have he : 2 * headSize l = 2048*l^2 := by unfold headSize; ring
      exact_mod_cast hi.trans_eq he
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 1/(r:ℝ))
  unfold nearFee
  rw [μ.add,μ.sum _ (fun j => blockFee ht l A s f (2^j))]
  refine le_trans (add_le_add h1 ?_) (block_total_price hl' hr1 ha)
  let k : ℝ := 32000*(l:ℝ)^3 * (1/(r:ℝ)+1/(√(r:ℝ)*√A)) + 2/(r:ℝ)^8
  have he : ((scales l s.card).card:ℝ) ≤ 3*l := by
    exact_mod_cast scale_count s.card (by omega : 33 ≤ l)
  refine le_trans (b := ∑ _j ∈ scales l s.card, k) (sum_le_sum ?_) ?_
  · intro j hj
    obtain ⟨_,hlo,hhi⟩ := mem_filter.mp hj
    exact block_mean ht hl1 hr hb ha hf _ (by positivity) hlo hhi.le
  · rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right he (by unfold k; positivity)

theorem selector_count {l : ℕ} (hr : r = radius l) (s : Finset (Pos r)) :
    s.card ≤ 2^(levelCount l) := by
  apply (card_le_univ _).trans
  rw [num_pos,hr,radius,levelCount,← pow_mul,pow_add,mul_comm l 2]
  gcongr
  norm_num

theorem widths_sum {l : ℕ} (hl : 1 ≤ l) (hr : r = radius l)
    {a d : Pos r → ℝ} {A : ℝ} {s : Finset (Pos r)} {f : Pos r → ℕ}
    (ho : OrderedRow B a d l A s f) (x : Placed B) (hx : ¬early ht l s f x) :
    4 * (l:ℝ)^2 * liveNorm ht x a ≤
      ∑ j ∈ scales l s.card, blockWidth ht l a s f (2^j) x := by
  unfold blockWidth liveNorm
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine dyadic_norm ho.ranked hl (selector_count hr s) _
    (fun i => mul_nonneg (flag_nn _) (sq_nonneg _)) ?_
  intro i hi
  have ha : a i ≠ 0 := by intro e; simp [weightSq,e] at hi
  have hv : (sites ht x).Live i := by by_contra e; simp [weightSq,e] at hi
  have hs : i ∈ s := by
    by_contra ne
    exact live_open ht x hv (ho.skipped i (mem_nz.mpr ha) ne)
  exact ⟨hs,le_of_not_gt (fun h => hx ⟨i,mem_filter.mpr ⟨hs,h⟩,hv⟩)⟩

def near (l : ℕ) (a : Pos r → ℝ) (x : Placed B) (score : ℝ) : Prop :=
  0 < liveNorm ht x a ∧ |score| ≤ (l:ℝ)^2 * liveNorm ht x a

theorem near_local {G : Type} [Fintype G] [DecidableEq G] {l : ℕ}
    (hl : 1 ≤ l) (hr : r = radius l)
    (a d : G → Pos r → ℝ) (hd : Allocation d) (g : G)
    {A : ℝ} (ha : 0 < A) {s : Finset (Pos r)} {f : Pos r → ℕ}
    (ho : OrderedRow B (a g) (d g) l A s f)
    (x : Placed B) (b : ℝ) :
    (decoyLaw a d x).prob (fun z =>
      near ht l (a g) x (b + linear (decoyCoeff x a g) z)) ≤ nearFee ht l A s f x := by
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have h0 : 0 < (l:ℝ) := by linarith
  unfold nearFee
  by_cases hx : early ht l s f x
  · rw [flag_yes hx]
    refine (Law.prob_le_one ..).trans (le_add_of_nonneg_right (sum_nonneg ?_))
    intro i _
    unfold blockFee
    exact add_nonneg (by unfold blockPrice reciprocal; positivity) (flag_nn _)
  apply le_add_of_nonneg_of_le (flag_nn _)
  let t := -b - 2 * (l:ℝ)^2 * liveNorm ht x (a g)
  refine le_trans (b := (decoyLaw a d x).prob
      (band (decoyCoeff x a g) t (4 * (l:ℝ)^2 * liveNorm ht x (a g)))) ?_ ?_
  · apply Law.prob_mono
    intro z h
    obtain ⟨hv,hz⟩ := h
    obtain ⟨h1,h2⟩ := abs_le.mp hz
    have hp : 0 < (l:ℝ)^2 * liveNorm ht x (a g) := by positivity
    unfold band Window t
    constructor <;> linarith
  · refine cover (decoyLaw a d x) (linear (decoyCoeff x a g)) (scales l s.card)
      (fun j => blockWidth ht l (a g) s f (2^j) x) (fun j => blockFee ht l A s f (2^j) x)
      ?_ t _ (widths_sum ht hl hr ho x hx)
    intro j hj t'
    exact block_window ht a d hd g hl' ha ho x _ (by positivity) (mem_filter.mp hj).2.2.le t'

/-- Display (8) for a single fixed pivot value. Apply twice for the
two-value list. The center may depend on the layout and background. -/
theorem near_probability [NeZero r] {G : Type} [Fintype G] [DecidableEq G]
    {l : ℕ} (hl : 64 ≤ l) (hr : r = radius l) (hb : (B.card : ℝ) ≤ 2*(r:ℝ)^2/25)
    (a d : G → Pos r → ℝ) (hd : Allocation d) (g : G)
    {A : ℝ} (ha : 0 < A) {s : Finset (Pos r)} {f : Pos r → ℕ}
    (ho : OrderedRow B (a g) (d g) l A s f)
    {Ω : Type} (ν : Placed B → Law Ω) (b : Placed B → Ω → ℝ) :
    (layoutLaw B hb).E (fun x => (ν x).E fun u =>
      (decoyLaw a d x).prob (fun z =>
        near ht l (a g) x (b x u + linear (decoyCoeff x a g) z))) ≤ nearRate l r A := by
  refine le_trans ?_ (nearFee_mean ht hl hr hb ha ho.ranked)
  exact Law.mono _ fun x => Law.le _ fun u =>
    near_local ht (by omega) hr a d hd g ha ho x (b x u)

end Layout
end
end BoolLift
#print axioms BoolLift.Layout.nearFee_mean
#print axioms BoolLift.Layout.widths_sum
#print axioms BoolLift.Layout.near_probability
