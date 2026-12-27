import Near

/-! The full pre-word marked list. Mark with twice the unmerged norm
so a four-occurrence switch representation is covered. -/
namespace BoolLift.Layout
open Finset Real
open scoped Classical
noncomputable section

variable {r : ℕ} {T : Type} [Fintype T] (ht : Fintype.card T ≤ 8*r)
    {B : Finset (Pos r)}

def Mark (l : ℕ) (a : Pos r → ℝ) (x : Placed B) (b : Bool → ℝ) (z : ℝ) :=
  0 < liveNorm ht x a ∧ ∃ y, |b y + z| ≤ 2 * (l:ℝ)^2 * liveNorm ht x a

theorem mark_covered (l : ℕ) (a : Pos r → ℝ) (x : Placed B) (b : Bool → ℝ)
    (z : ℝ) (h : Mark ht l a x b z) :
    ∃ j ∈ (univ : Finset (Bool × Bool)), near ht l a x
      (b j.1 + pm j.2 * ((l:ℝ)^2 * liveNorm ht x a) + z) := by
  obtain ⟨hv,y,hy⟩ := h
  obtain ⟨h1,h2⟩ := abs_le.mp hy
  by_cases he : 0 ≤ b y + z
  · exact ⟨(y,false),mem_univ _,hv,by
      simp only [pm_false,abs_le]; constructor <;> linarith⟩
  · exact ⟨(y,true),mem_univ _,hv,by
      simp only [pm_true,abs_le]; constructor <;> linarith⟩

variable {G Ω : Type} [Fintype G] [DecidableEq G]
abbrev Pre (B : Finset (Pos r)) (Ω : Type) := Placed B × Ω × Bits (Pos r)

def markedRows (l : ℕ) (a : G → Pos r → ℝ) (U : Finset G)
    (b : Placed B → Ω → G → Bool → ℝ) (w : Pre B Ω) :=
  U.filter fun g => Mark ht l (a g) w.1 (b w.1 w.2.1 g)
    (linear (decoyCoeff w.1 a g) w.2.2)

variable [NeZero r] (hb : (B.card : ℝ) ≤ 2*(r:ℝ)^2/25)
    (a d : G → Pos r → ℝ) (ν : Placed B → Law Ω)

def beforeWords : Law (Pre B Ω) :=
  (layoutLaw B hb).bind fun x => (ν x).bind fun u =>
    (decoyLaw a d x).map fun z => (x,u,z)

theorem mark_probability {l : ℕ} (hl : 64 ≤ l) (hr : r = radius l)
    (hd : Allocation d) (g : G) {A : ℝ} (ha : 0 < A)
    {s : Finset (Pos r)} {f : Pos r → ℕ} (ho : OrderedRow B (a g) (d g) l A s f)
    (b : Placed B → Ω → Bool → ℝ) :
    (beforeWords hb a d ν).prob (fun w => Mark ht l (a g) w.1 (b w.1 w.2.1)
      (linear (decoyCoeff w.1 a g) w.2.2)) ≤ 4 * nearRate l r A := by
  let c (j : Bool × Bool) (x : Placed B) u :=
    b x u j.1 + pm j.2 * ((l:ℝ)^2 * liveNorm ht x (a g))
  let E (j : Bool × Bool) (w : Pre B Ω) := near ht l (a g) w.1
    (c j w.1 w.2.1 + linear (decoyCoeff w.1 a g) w.2.2)
  rw [← show ((univ : Finset (Bool × Bool)).card : ℝ) = 4 by simp]
  refine Law.prob_exists_le (beforeWords hb a d ν) univ E ?_ ?_
  · exact fun w h => mark_covered ht l (a g) w.1 (b w.1 w.2.1) _ h
  · exact fun j _ => near_probability ht hl hr hb a d hd g ha ho ν (c j)

theorem marked_mean {l : ℕ} (hl : 64 ≤ l) (hr : r = radius l)
    (hd : Allocation d) (U : Finset G) {A : ℝ} (ha : 0 < A)
    (ho : ∀ g ∈ U, ∃ s f, OrderedRow B (a g) (d g) l A s f)
    (b : Placed B → Ω → G → Bool → ℝ) :
    (beforeWords hb a d ν).E (fun w => ((markedRows ht l a U b w).card : ℝ)) ≤
      U.card * (4 * nearRate l r A) := by
  unfold markedRows
  rw [Law.card_filter (beforeWords hb a d ν) U (fun g (w : Pre B Ω) => Mark ht l (a g) w.1 (b w.1 w.2.1 g)
    (linear (decoyCoeff w.1 a g) w.2.2)), ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun g hg => ?_
  obtain ⟨s,f,he⟩ := ho g hg
  exact mark_probability ht hb a d ν hl hr hd g ha he (fun x u => b x u g)

end
end BoolLift.Layout
#print axioms BoolLift.Layout.mark_probability
#print axioms BoolLift.Layout.marked_mean
