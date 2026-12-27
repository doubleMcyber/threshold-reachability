import Admission
import Cover

/-! Display (6) with explicit constants. Background randomness can depend
on the pivot and is drawn independently of the decoy vector given that
pivot. No restriction is placed on a gate's other coefficients. -/
namespace BoolLift
open Finset Real
open scoped Classical
noncomputable section
variable {G I : Type} [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]

def meshSize (I : Type) [Fintype I] := 2 * Fintype.card I + 1
instance meshSize_nz : NeZero (meshSize I) := ⟨Nat.succ_ne_zero _⟩

def masked (a : G → I → ℝ) (i : I) (g : G) (j : I) := if j = i then 0 else a g j

def yLaw (a d : G → I → ℝ) (i : I) := Decoy.law (masked a i) d (meshSize I)

def flipAt (a : G → I → ℝ) (g : G) (i : I) (b : ℝ) (x : Bits I) :=
  accept (b + linear (masked a i g) x + a g i) ≠ accept (b + linear (masked a i g) x)

theorem pivot_local {a d : G → I → ℝ} {Δ : ℝ} (hd : Allocation d) (hΔ : 0 < Δ)
    {g : G} {s : Finset I} {r : I → ℕ}
    (hsub : s ⊆ nz (a g)) (hr : Ranking s (fun i => |a g i|) r)
    (ha : ∀ i ∈ s, d g i = pivotAmp Δ (nz (a g)).card (r i))
    {i : I} (hi : i ∈ s) (b : ℝ) :
    (yLaw a d i).prob (flipAt a g i b) ≤ pivotPrice Δ (nz (a g)).card (r i) := by
  let u := (nz (a g)).card
  have hu : 0 < u := card_pos.mpr ⟨i,hsub hi⟩
  by_cases he : r i = 0
  · rw [he]; exact (Law.prob_le_one ..).trans (pivot_price_first ..)
  have hj : 0 < r i := Nat.pos_of_ne_zero he
  let t := s.filter (fun j => r j < r i)
  have hL : (r i : ℝ) * pivotAmp Δ u (r i) ≤ ∑ j ∈ t, d g j := by
    calc
      _ = ∑ _j ∈ t, pivotAmp Δ u (r i) := by simp [t,hr.before hi]
      _ ≤ _ := by
        refine sum_le_sum fun j h => ?_
        obtain ⟨hj',lt⟩ := mem_filter.mp h
        rw [ha j hj']
        exact pivot_anti hΔ _ lt.le
  have hpos : 0 < (r i : ℝ) * pivotAmp Δ u (r i) :=
    mul_pos (by positivity) (pivot_pos hΔ hu _)
  have ht (j : I) (hj' : j ∈ t) : |a g i| ≤ |masked a i g j| := by
    obtain ⟨hj',lt⟩ := mem_filter.mp hj'
    have hne : j ≠ i := by intro eq; subst j; exact lt_irrefl _ lt
    rw [masked,ite_eq_right hne]
    exact hr.antitone j hj' i hi lt
  refine le_trans (Law.prob_mono _ (q := band (masked a i g) (-b-max (a g i) 0) |a g i|)
    fun _ h => (swing_window h).2) ?_
  exact (Decoy.interval (masked a i) d (k := meshSize I) (Nat.le_succ _) hd g _ _ t ht
    (hpos.trans_le hL)).trans
      ((div_le_div_of_nonneg_left (by norm_num) hpos hL).trans (pivot_price_bound hΔ hu hj))

/-- Assign the rank charges before any background is exposed. A closed
position cannot itself be the chosen pivot but remains usable in the
prefix argument at every earlier row. -/
theorem pivot_charges {a d : G → I → ℝ} {Δ : ℝ} {l : ℕ}
    (hd : Allocation d) (hp : Profiled a d Δ)
    (hl : 1 ≤ l) (hl' : (l:ℝ) ≤ √Δ) (hn : Fintype.card I ≤ 2^(2*l)) (g : G) :
    ∃ c : I → ℝ, (∑ i ∈ allowed a d Δ, c i) ≤ 3200 * √Δ ∧
      ∀ i ∈ allowed a d Δ, ∀ b : ℝ, (yLaw a d i).prob (flipAt a g i b) ≤ c i := by
  obtain ⟨s,r,hsub,hr,hclose,ha⟩ := hp g
  let u := (nz (a g)).card
  have hΔ : 0 < Δ := Real.sqrt_pos.mp ((show (0:ℝ) < l by positivity).trans_le hl')
  refine ⟨fun i => if i ∈ s then pivotPrice Δ u (r i) else 0,?_,?_⟩
  · rw [← sum_filter]
    have hs : (allowed a d Δ).filter (fun i => i ∈ s) ⊆ s :=
      fun _ h => (mem_filter.mp h).2
    calc
      _ ≤ ∑ i ∈ s, pivotPrice Δ u (r i) := sum_le_sum_of_subset_of_nonneg hs
        (fun _ _ _ => pivot_price_nn ..)
      _ = ∑ j ∈ range s.card, pivotPrice Δ u j := hr.sum_rank _
      _ ≤ ∑ j ∈ range u, pivotPrice Δ u j :=
        sum_le_sum_of_subset_of_nonneg (range_mono (card_le_card hsub))
          (fun _ _ _ => pivot_price_nn ..)
      _ ≤ _ := pivot_sum hl hl' ((card_le_univ _).trans hn)
  · intro i hi b
    by_cases h : i ∈ s
    · simp only [h, ↓reduceIte]
      exact pivot_local hd hΔ hsub hr (fun j hj => by simp [ha,hj]) h b
    · simp only [h, ↓reduceIte]
      have hz : a g i = 0 := by
        by_contra ne
        exact (allowed_iff.mp hi).1.not_ge (hclose i (mem_nz.mpr ne) h)
      apply Law.le
      intro x
      simp [flipAt,hz,flag]

theorem pivot_bound {a d : G → I → ℝ} {Δ : ℝ} {l : ℕ} {Ω : Type}
    (hd : Allocation d) (hp : Profiled a d Δ)
    (hl : 1 ≤ l) (hl' : (l:ℝ) ≤ √Δ) (hn : Fintype.card I ≤ 2^(2*l))
    (hm : (Fintype.card I : ℝ)/2 ≤ (allowed a d Δ).card) (hs : (allowed a d Δ).Nonempty)
    (g : G) (ν : I → Law Ω) (b : I → Ω → ℝ) :
    (Law.uniformOn (allowed a d Δ) hs).E (fun i =>
      (ν i).E (fun z => (yLaw a d i).prob (flipAt a g i (b i z)))) ≤
        6400 * √Δ / (Fintype.card I : ℝ) := by
  obtain ⟨c,hc,hb⟩ := pivot_charges hd hp hl hl' hn g
  have hm' : 0 < (Fintype.card I : ℝ) := by
    exact_mod_cast (card_pos.mpr hs).trans_le (card_le_univ _)
  rw [Law.uniformOn_E]
  calc
    _ ≤ (3200 * √Δ) / ((Fintype.card I : ℝ)/2) := by
      exact (div_le_div_of_nonneg_right ((sum_le_sum (fun i hi =>
        (ν i).le (fun z => hb i hi (b i z)))).trans hc) (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hm)
    _ = _ := by ring

/- One specified raw position has chance at most 2/m. -/
theorem pivot_raw {s : Finset I} (hs : s.Nonempty)
    (hm : (Fintype.card I : ℝ)/2 ≤ s.card) (i : I) :
    (Law.uniformOn s hs).prob (· = i) ≤ 2 / (Fintype.card I : ℝ) := by
  have hm' : 0 < (Fintype.card I : ℝ) := by
    exact_mod_cast (card_pos.mpr hs).trans_le (card_le_univ _)
  have hcard : (s.filter (· = i)).card ≤ 1 :=
    card_le_one.mpr fun _ h _ h' => (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
  rw [Law.uniformOn_prob]
  calc
    _ ≤ 1 / ((Fintype.card I : ℝ)/2) :=
      div_le_div₀ (by norm_num) (by exact_mod_cast hcard) (by positivity) hm
    _ = _ := by ring

end
end BoolLift

#print axioms BoolLift.pivot_local
#print axioms BoolLift.pivot_charges
#print axioms BoolLift.pivot_bound
#print axioms BoolLift.pivot_raw
