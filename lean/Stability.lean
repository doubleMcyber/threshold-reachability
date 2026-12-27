import Hybrid
import Lost

/-! Stability at both settings and all queries for a fixed pre-word
environment. The marked and unmarked rates are unconditional in the
reference, even when a partner is drawn conditionally afterwards. -/
namespace BoolLift.Tree
open Finset Real
open scoped Classical
noncomputable section
variable {l : ℕ} {G : Type}

def needs (a : Slot l → ℝ) (b : Bool → ℝ) : Prop :=
  0 < √(energy a) ∧ ∃ y, |b y| ≤ 2 * (l:ℝ)^2 * √(energy a)

theorem central_decision (a : Slot l → ℝ) (b : Bool → ℝ) (h : ¬needs a b)
    (w : Book l) (y : Bool) (he : |shift a w| ≤ 2 * (l:ℝ)^2 * √(energy a)) :
    accept (b y + shift a w) = accept (b y) := by
  rcases (shift_tame a).nn.eq_or_lt with hz|hz
  · rw [(shift_tame a).zero hz.symm,add_zero]
  have hx : |shift a w| < |b y| :=
    he.trans_lt (lt_of_not_ge fun he => h ⟨sqrt_pos.mpr hz,y,he⟩)
  obtain ⟨h1,h2⟩ := abs_lt.mp hx
  by_cases hb : 0 ≤ b y
  · rw [abs_of_nonneg hb] at h1
    rw [accept_true.mpr hb,accept_true.mpr (by linarith : 0 ≤ b y + shift a w)]
  · rw [abs_of_neg (lt_of_not_ge hb)] at h2
    rw [accept_false.mpr (lt_of_not_ge hb),accept_false.mpr (by linarith : b y + shift a w < 0)]

theorem unmarked_change (hl : Big l) (D : Suite l) (a : Slot l → ℝ) (b : Bool → ℝ)
    (h : ¬needs a b) (p q : Bits (Dim l)) (y : Bool) :
    (joint D).prob (change a (b y) p q) ≤ (2*l:ℝ) * (2/(radius l:ℝ)^12) := by
  let large (q : Bits (Dim l)) (z : Duplex l) :=
    2 * (l:ℝ)^2 * √(energy a) < |shift a (select z q)|
  have ht (p) : (joint D).prob (large p) ≤ 2/(radius l:ℝ)^12 := by
    have hq := (shift_tame a).abs_tail hl
    rw [← select_map D p] at hq
    exact hq
  refine le_trans ((joint D).prob_mono (q := fun z => large p z ∨ large q z) ?_)
    (((joint D).prob_or _ _).trans ((add_le_add (ht p) (ht q)).trans ?_))
  · intro z hz
    by_contra! he
    apply hz
    exact (central_decision a b h _ y (le_of_not_gt he.1)).trans
      (central_decision a b h _ y (le_of_not_gt he.2)).symm
  · linarith [mul_le_mul_of_nonneg_right hl.l_one
      (by positivity : (0:ℝ) ≤ 2/(radius l:ℝ)^12)]

def steady (U : Finset G) (a : G → Slot l → ℝ) (b : G → Bool → ℝ) (z : Duplex l) :=
  ∀ g ∈ U, ∀ q y, response (a g) (b g y) q z = response (a g) (b g y) (Grid.ref _) z

def list (U : Finset G) (a : G → Slot l → ℝ) (b : G → Bool → ℝ) :=
  U.filter (fun g => needs (a g) (b g))

theorem query_card (l : ℕ) : Fintype.card (Query (Dim l)) = 2 * cells l := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,dim_card,mul_comm 2 l,
    pow_mul,mul_comm]
  rfl

theorem stability_price (hl : Big l) {u : ℝ} (hu : u ≤ 64 * (radius l:ℝ) * √(radius l)) :
    u * (((2 * cells l:ℕ):ℝ) * ((2*l:ℝ) * (2/(radius l:ℝ)^12))) ≤ 1/1024 := by
  let r : ℝ := radius l
  have hr : 1 ≤ r := hl.r_one
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have he : (l:ℝ) ≤ r := (by nlinarith [hl.l_one] : (l:ℝ) ≤ (l:ℝ)^2).trans hl.sq_le
  have h64 : 64 ≤ r := le_trans (by exact_mod_cast hl.large : (64:ℝ) ≤ l) he
  have hq : √r ≤ r := sqrt_le_iff.mpr ⟨hr0.le,by nlinarith⟩
  have h7 : 524288 ≤ r^7 := by
    calc
      _ ≤ (64:ℝ)^7 := by norm_num
      _ ≤ _ := by gcongr
  rw [cells,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ 64*r*r * (2*r^2 * (2*r * (2/r^12))) := by
      have hu' : u ≤ 64*r*r := hu.trans (by gcongr)
      gcongr
    _ = 512 / r^7 := by field_simp; norm_num
    _ ≤ _ := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

theorem stability (hl : Big l) (U : Finset G) (a : G → Slot l → ℝ) (b : G → Bool → ℝ)
    (hu : (U.card : ℝ) ≤ 64 * (radius l:ℝ) * √(radius l))
    (D : Suite l) (hd : ∀ g ∈ list U a b, Robust D (a g)) :
    (joint D).prob (fun z => ¬steady U a b z) ≤ 1/1024 := by
  let bad (g : G) (q : Query (Dim l)) := change (a g) (b g q.2) q.1 (Grid.ref _)
  refine le_trans ((joint D).prob_exists_le U (fun g z => ∃ q ∈ univ, bad g q z)
    (c := (((2*cells l:ℕ):ℝ) * ((2*l:ℝ) * (2/(radius l:ℝ)^12)))) ?_ ?_) (stability_price hl hu)
  · intro z hz
    unfold steady at hz
    push Not at hz
    obtain ⟨g,hg,q,y,e⟩ := hz
    exact ⟨g,hg,(q,y),mem_univ _,e⟩
  · intro g hg
    rw [← query_card,← card_univ]
    refine (joint D).prob_exists_le univ (bad g) (fun _ h => h) ?_
    intro q _
    by_cases hx : needs (a g) (b g)
    · exact marked_change (hd g (mem_filter.mpr ⟨hg,hx⟩)) _ _ _
    · exact unmarked_change hl D (a g) (b g) hx _ _ _

theorem suite_exists (hl : Big l) (U : Finset G) (a : G → Slot l → ℝ) (b : G → Bool → ℝ)
    (hu : (U.card : ℝ) ≤ 64 * (radius l:ℝ) * √(radius l)) :
    ∃ D : Suite l, Fits l (list U a b) →
      (joint D).prob (fun z => ¬steady U a b z) ≤ 1/1024 ∧
      (joint D).E loss ≤ (radius l:ℝ)^2 / 1024 := by
  choose D hD using fun d : Dim l => ready hl (list U a b) (fun g => part (a g) d true)
  refine ⟨D,fun hf => ⟨stability hl U a b hu D ?_,expected_loss hl D ?_⟩⟩
  · exact fun g hg d => (hD d hf).switch g hg
  · exact fun d => (hD d hf).reach

end
end BoolLift.Tree
#print axioms BoolLift.Tree.stability
#print axioms BoolLift.Tree.suite_exists
