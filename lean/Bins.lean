import Ranking
import Fibers

/-! Fixed-length consecutive bins for a real-valued score. Only the
reference marginal needs to be uniform. -/
namespace BoolLift.Bins
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] [Nonempty X] {K : ℕ}

def span (N K : ℕ) := N/K + 1

theorem span_pos (N K : ℕ) : 0 < span N K := Nat.succ_pos _

theorem label_lt (hk : 0 < K) {j N : ℕ} (h : j < N) : j / span N K < K := by
  apply (Nat.div_lt_iff_lt_mul (span_pos ..)).mpr
  rw [mul_comm]
  exact h.trans ((Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _))

def rank (w : X → ℝ) := (exists_ranking univ w).choose

omit [Nonempty X] in
theorem ordered (w : X → ℝ) : Ranking univ w (rank w) :=
  (exists_ranking univ w).choose_spec

def bin (hk : 0 < K) (w : X → ℝ) (x : X) : Fin K :=
  ⟨rank w x / span (Fintype.card X) K,
    label_lt hk (by simpa using (ordered w).lt x (mem_univ _))⟩

def splitAt (hk : 0 < K) (w : X → ℝ) (b : ℝ) (x : X) : Prop :=
  ∃ y, bin hk w x = bin hk w y ∧ accept (b + w x) ≠ accept (b + w y)

omit [Nonempty X] in
theorem bin_order (hk : 0 < K) (w : X → ℝ) {b : ℝ} {x y : X}
    (h : accept (b + w x) = true) (h' : accept (b + w y) = false) :
    bin hk w x ≤ bin hk w y := by
  apply Nat.div_le_div_right
  by_contra! hlt
  have he := (ordered w).antitone _ (mem_univ y) _ (mem_univ x) hlt
  linarith [accept_true.mp h,accept_false.mp h']

omit [Nonempty X] in
theorem both (hk : 0 < K) (w : X → ℝ) (b : ℝ) {x : X} (h : splitAt hk w b x) :
    ∀ t : Bool, ∃ y, bin hk w y = bin hk w x ∧ accept (b + w y) = t := by
  obtain ⟨y,hy,hne⟩ := h
  intro t
  by_cases h : accept (b + w x) = t
  · exact ⟨x,rfl,h⟩
  · have hb (a b c : Bool) : a ≠ b → a ≠ c → b = c := by cases a <;> cases b <;> cases c <;> simp
    exact ⟨y,hy.symm,hb _ _ _ hne h⟩

omit [Nonempty X] in
theorem split_le (hk : 0 < K) (w : X → ℝ) (b : ℝ) {x y : X}
    (hx : splitAt hk w b x) (hy : splitAt hk w b y) : bin hk w x ≤ bin hk w y := by
  obtain ⟨s,hs,ht⟩ := both hk w b hx true
  obtain ⟨t,hs',ht'⟩ := both hk w b hy false
  rw [← hs,← hs']
  exact bin_order hk w ht ht'

omit [Nonempty X] in
theorem split_count (hk : 0 < K) (w : X → ℝ) (b : ℝ) :
    (univ.filter (splitAt hk w b)).card ≤ span (Fintype.card X) K := by
  let m := span (Fintype.card X) K
  change _ ≤ m
  rw [← card_range m]
  apply card_le_card_of_injOn (fun x => rank w x % m)
  · intro x _
    exact mem_range.mpr (Nat.mod_lt _ (span_pos ..))
  · intro x hx y hy e
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    have hb := le_antisymm (split_le hk w b hx' hy') (split_le hk w b hy' hx')
    have hd : rank w x / m = rank w y / m := congrArg Fin.val hb
    apply (ordered w).inj (mem_univ _) (mem_univ _)
    have he := Nat.div_add_mod (rank w x) m
    dsimp only at e
    rw [hd,e] at he
    exact he.symm.trans (Nat.div_add_mod (rank w y) m)

theorem split_rate (hk : 0 < K) (w : X → ℝ) (b : ℝ) :
    (Law.uniform X).prob (splitAt hk w b) ≤ 2 / K := by
  have hk' : (0:ℝ) < K := by exact_mod_cast hk
  have hn : (0:ℝ) < Fintype.card X := by positivity
  by_cases h : Fintype.card X < K
  · have he (x : X) : ¬splitAt hk w b x := by
      rintro ⟨y,e,hne⟩
      have eq := congrArg Fin.val e
      simp only [bin,span,Nat.div_eq_of_lt h,zero_add,Nat.div_one] at eq
      exact hne (congrArg (fun t => accept (b+w t))
        ((ordered w).inj (mem_univ _) (mem_univ _) eq))
    simp only [Law.prob,flag_no (he _),Law.const]
    positivity
  rw [Law.uniform,Law.uniformOn_prob,card_univ,div_le_div_iff₀ hn hk']
  have ht := Nat.div_mul_le_self (Fintype.card X) K
  have hc := Nat.mul_le_mul_right K (split_count hk w b)
  unfold span at hc
  rw [add_mul,one_mul] at hc
  exact_mod_cast (show (univ.filter (splitAt hk w b)).card * K ≤ 2 * Fintype.card X by omega)

end
end BoolLift.Bins
#print axioms BoolLift.Bins.split_rate
