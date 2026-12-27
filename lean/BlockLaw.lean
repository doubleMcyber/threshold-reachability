import BlockPrice

/-! Conditional interval cost of a dyadic block for a gate touching
the pivot. The order is fixed before the layout is sampled. -/
namespace BoolLift.Layout
open Finset Real
open scoped Classical
noncomputable section

variable {r : ℕ} {B : Finset (Pos r)}

structure OrderedRow (B : Finset (Pos r)) (a d : Pos r → ℝ)
    (l A : ℝ) (s : Finset (Pos r)) (f : Pos r → ℕ) : Prop where
  support : s ⊆ nz a
  ranked : Ranking s (fun i => |a i|) f
  skipped : ∀ i ∈ nz a, i ∉ s → i ∈ B
  amplitude : ∀ k : ℕ, 0 < k → ∀ u : Finset (Pos r), u ⊆ firstRanks s f k →
    (k:ℝ)/2 ≤ u.card → k/2 * min (1/2:ℝ) (√(A / (100*l*k))) ≤ ∑ i ∈ u, d i

theorem ordered_of_program {G : Type} [Fintype G] {a d : G → Pos r → ℝ}
    {T : Finset G} {l A : ℝ} (hl : 0 < l) (ha : 0 < A) (h : Programmed a d T l A)
    (g : G) (hg : g ∈ T) :
    ∃ s f, OrderedRow (closedCols d) (a g) (d g) l A s f := by
  obtain ⟨s,f,hs,hf,hc,hu⟩ := program_prefix hl ha h g hg
  exact ⟨s,f,hs,hf,hc,hu⟩

variable {T : Type} [Fintype T] (ht : Fintype.card T ≤ 8*r)

def weightSq (x : Placed B) (a : Pos r → ℝ) (p : Pos r) :=
  flag ((sites ht x).Live p) * (a p)^2

def liveNorm (x : Placed B) (a : Pos r → ℝ) := normOn univ (weightSq ht x a)

def liveCount (s : Finset (Pos r)) (x : Placed B) := (s.filter (sites ht x).Live).card

def blockWidth (l : ℝ) (a : Pos r → ℝ) (s : Finset (Pos r)) (f : Pos r → ℕ)
    (h : ℕ) (x : Placed B) := 4*l^2 * normOn (blockOf s f h) (weightSq ht x a)

def blockFee (l A : ℝ) (s : Finset (Pos r)) (f : Pos r → ℕ) (h : ℕ) (x : Placed B) :=
  blockPrice h l A (liveCount ht (blockOf s f h) x) + flag (lost x (firstRanks s f h))

theorem norm_block_le (x : Placed B) (a : Pos r → ℝ) (u : Finset (Pos r))
    {v : ℝ} (hv : 0 ≤ v) (hw : ∀ i ∈ u, |a i| ≤ v) :
    normOn u (weightSq ht x a) ≤ v * √(liveCount ht u x:ℝ) := by
  have h : (∑ i ∈ u, weightSq ht x a i) ≤ ∑ i ∈ u, flag ((sites ht x).Live i) * v^2 := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (flag_nn _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hw i hi) 2
  unfold normOn
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, h.trans_eq ?_⟩
  rw [← sum_mul,sum_flag,mul_pow,sq_sqrt (by positivity),mul_comm]
  rfl

theorem block_window {G : Type} [Fintype G] [DecidableEq G] (a d : G → Pos r → ℝ)
    (hd : Allocation d) (g : G) {l A : ℝ} (hl : 1 ≤ l) (ha : 0 < A)
    {s : Finset (Pos r)} {f : Pos r → ℕ} (ho : OrderedRow B (a g) (d g) l A s f)
    (x : Placed B) (h : ℕ) (hh : 0 < h) (hn : h ≤ s.card) (t : ℝ) :
    (decoyLaw a d x).prob (band (decoyCoeff x a g) t (blockWidth ht l (a g) s f h x)) ≤
      blockFee ht l A s f h x := by
  have hh' : 0 < (h:ℝ) := by positivity
  by_cases hx : lost x (firstRanks s f h)
  · unfold blockFee
    rw [flag_yes hx]
    have hc : 0 ≤ reciprocal (h:ℝ) l A := reciprocal_nn hh'
    exact (Law.prob_le_one ..).trans (le_add_of_nonneg_left (by unfold blockPrice; positivity))
  refine le_add_of_le_of_nonneg ?_ (flag_nn _)
  let u := spare x (firstRanks s f h)
  have hu : (h:ℝ)/2 ≤ u.card := by
    have he : (firstRanks s f h).card = h := ho.ranked.pre_card hn
    simpa only [he] using spare_size hx
  have hlower := ho.amplitude h hh u (sdiff_subset) hu
  obtain ⟨i,_,hi,hb⟩ := rank_scale ho.ranked hh hn
  have hs (j) (hj : j ∈ u) : |a g i| ≤ |decoyCoeff x a g j| := by
    obtain ⟨hj',hj''⟩ := mem_spare.mp hj
    rw [decoyCoeff,ite_eq_right hj'']
    exact hi j (mem_filter.mp hj').1 (mem_filter.mp hj').2
  have hl0 : 0 < l := by linarith
  have hp : 0 < ∑ j ∈ u, d g j := lt_of_lt_of_le (by positivity) hlower
  exact block_cover (decoyLaw a d x) (linear (decoyCoeff x a g)) hh' hl ha (abs_nonneg _)
    hlower (fun t' => Decoy.interval (decoyCoeff x a) d (k := meshSize (Pos r))
      (Nat.le_succ _) hd g t' _ u hs hp)
    (mul_le_mul_of_nonneg_left (norm_block_le ht x (a g) _ (abs_nonneg _) hb)
      (by positivity)) t

theorem live_mean [NeZero r] (hb : (B.card : ℝ) ≤ 2*(r:ℝ)^2/25) (s : Finset (Pos r)) :
    (layoutLaw B hb).E (fun x => (liveCount ht s x : ℝ)) ≤ s.card / (r:ℝ) := by
  unfold liveCount
  rw [Law.card_filter _ s (fun p x => (sites ht x).Live p)]
  refine (sum_le_sum (fun i _ => live_chance hb ht i)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]; ring

theorem block_mean [NeZero r] {l : ℕ} (hl : 1 ≤ l) (hr : r = radius l)
    (hb : (B.card : ℝ) ≤ 2*(r:ℝ)^2/25) {A : ℝ} (ha : 0 < A)
    {s : Finset (Pos r)} {f : Pos r → ℕ} {w : Pos r → ℝ} (hf : Ranking s w f)
    (h : ℕ) (hh : 0 < h) (hh' : headSize l ≤ h) (hn : h ≤ s.card) :
    (layoutLaw B hb).E (blockFee ht l A s f h) ≤
      32000*(l:ℝ)^3 * (1/r + 1/(√(r:ℝ)*√A)) + 2/(r:ℝ)^8 := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast NeZero.pos _
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hk : (firstRanks s f h).card = h := hf.pre_card hn
  unfold blockFee
  rw [Law.add]
  refine add_le_add (price_mean _ (liveCount ht _) (by positivity : 0 < (h:ℝ)) hl' ha hr' ?_) ?_
  · exact (live_mean ht hb _).trans (div_le_div_of_nonneg_right
      (by exact_mod_cast block_size hf h) hr'.le)
  · exact lost_prob hb hr (s := firstRanks s f h) (card_pos.mp (hk.symm ▸ hh))
      (hh'.trans_eq hk.symm)

end
end BoolLift.Layout
#print axioms BoolLift.Layout.block_window
#print axioms BoolLift.Layout.block_mean
