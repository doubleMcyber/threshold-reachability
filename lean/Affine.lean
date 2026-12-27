import Tables

/-! Restrictions to a binary option at each of a finite set D of groups.
The constant coordinate is none. All coefficients are arbitrary reals. -/
namespace BoolLift
open Finset
open scoped Classical
noncomputable section

variable {D : Type} [Fintype D]

def feature (q : Bits D) : Option D → ℝ
  | none => 1
  | some i => bit (q i)

def Affine (f : Bits D → ℝ) : Prop :=
  ∃ a : Option D → ℝ, ∀ q, f q = ∑ p, a p * feature q p

theorem affine_coord (i : Option D) : Affine (fun q => feature q i) := by
  refine ⟨fun j => if j = i then 1 else 0, fun q => ?_⟩
  simp [ite_mul]

theorem Affine.smul {f : Bits D → ℝ} (hf : Affine f) (r : ℝ) :
    Affine (fun q => r * f q) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨fun i => r * a i, fun q => by simp only [ha, mul_sum, mul_assoc]⟩

theorem affine_const (c : ℝ) : Affine (D := D) (fun _ => c) := by
  simpa [feature] using (affine_coord (D := D) none).smul c

theorem Affine.add {f g : Bits D → ℝ} (hf : Affine f) (hg : Affine g) :
    Affine (fun q => f q + g q) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨fun i => a i + b i, fun q => by simp only [ha,hb,add_mul,sum_add_distrib]⟩

theorem Affine.sub {f g : Bits D → ℝ} (hf : Affine f) (hg : Affine g) :
    Affine (fun q => f q - g q) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

theorem affine_sum {J : Type} {s : Finset J} {f : J → Bits D → ℝ}
    (h : ∀ j ∈ s, Affine (f j)) : Affine (fun q => ∑ j ∈ s, f j q) := by
  induction s using Finset.induction_on with
  | empty => simpa using (affine_const (D := D) 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- Every function of one Boolean option is the affine interpolation
between its two values. -/
theorem affine_one (i : D) (f : Bool → ℝ) : Affine (fun q => f (q i)) := by
  have h := (affine_const (D := D) (f false)).add
    ((affine_coord (some i)).smul (f true - f false))
  convert h using 1
  funext q
  simp only [feature]
  cases q i <;> simp

theorem affine_of_one {f : Bits D → ℝ} (i : D)
    (h : ∀ q q', q i = q' i → f q = f q') : Affine f := by
  have e : f = fun q => f (fun _ => q i) := funext fun q => h q _ rfl
  rw [e]
  exact affine_one i (fun b => f (fun _ => b))

/-- A known offset and an unknown affine form have at most
(2^|D| + 1)^(|D|+1) threshold tables, per pivot value. -/
theorem affine_table {b f : Bits D → ℝ} (h : Affine (fun q => f q - b q)) :
    (fun q => accept (f q)) ∈ tables b feature := by
  obtain ⟨a,ha⟩ := h
  simp only [tables, mem_filter, mem_univ, true_and]
  refine ⟨a,fun q => congrArg accept ?_⟩
  unfold offsetScore
  linarith [ha q]

/-- If adding only a scalar is possible, use a single feature. -/
theorem scalar_table {Q : Type} [Fintype Q] {b f : Q → ℝ}
    (h : ∃ a : ℝ, ∀ q, f q - b q = a) :
    (fun q => accept (f q)) ∈ tables b (fun _ (_ : Unit) => 1) := by
  obtain ⟨a,ha⟩ := h
  refine mem_filter.mpr ⟨mem_univ _,(fun _ => a),fun q => congrArg accept ?_⟩
  simp [offsetScore]
  linarith [ha q]

end
end BoolLift

#print axioms BoolLift.affine_of_one
#print axioms BoolLift.affine_table
#print axioms BoolLift.scalar_table
