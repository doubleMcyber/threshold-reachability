import Mesh

/-! One law for a whole finite matrix of gates and decoy positions.
Each row has its own shift, while the total squared load is bounded
column by column. Both anti-concentration estimates hold for that law. -/
namespace BoolLift
open Finset Real
open scoped Classical
noncomputable section

variable {G I : Type} [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]

structure Allocation (d : G → I → ℝ) : Prop where
  nn : ∀ g i, 0 ≤ d g i
  load : ∀ i, (∑ g, d g i ^ 2) ≤ 1

omit [Fintype I] [DecidableEq G] [DecidableEq I] in
theorem Allocation.range {d : G → I → ℝ} (h : Allocation d) (g : G) (i : I) :
    0 ≤ d g i ∧ d g i ≤ 1 := by
  have hh : d g i ^ 2 ≤ 1 :=
    (single_le_sum (f := fun j => d j i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ g)).trans (h.load i)
  exact ⟨h.nn _ _,by nlinarith⟩

namespace Decoy
variable (a d : G → I → ℝ) {k : ℕ}

def shifts (G : Type) [Fintype G] [DecidableEq G] (k : ℕ) [NeZero k] :=
  Law.pi (fun _ : G => Law.uniform (Fin k))

def offset (g : G) (z : G → Fin k) (i : I) :=
  ∑ j ∈ univ.erase g, pm (upBit (a j) i) * d j i * mesh k (z j).val

def bias (z : G → Fin k) (i : I) :=
  curve (∑ j, pm (upBit (a j) i) * d j i * mesh k (z j).val)

def law (k : ℕ) [NeZero k] : Law (Bits I) :=
  (shifts G k).bind fun z => coins (bias a d z)

omit [Fintype I] [DecidableEq I] in
theorem bias_eq (g : G) (z : G → Fin k) (b : Fin k) :
    bias a d (Function.update z g b) = pathBias (a g) (offset a d g z) (d g) k b.val := by
  funext i
  unfold bias pathBias shifted offset
  rw [← sum_erase_add _ _ (mem_univ g), Function.update_self]
  refine congrArg curve (congrArg (· + _) (sum_congr rfl fun j hj => ?_))
  rw [Function.update_of_ne (mem_erase.mp hj).1]

variable [NeZero k]

omit [Fintype I] [DecidableEq I] in
theorem offset_second (hd : Allocation d) (g : G) (i : I) :
    (shifts G k).E (fun z => (offset a d g z i)^2) ≤ 1 := by
  let f (j : G) (b : Fin k) := pm (upBit (a j) i) * d j i * mesh k b.val
  have hf (j : G) : (Law.uniform (Fin k)).E (f j) = 0 := by
    unfold f
    rw [Law.mul,mesh_center,mul_zero]
  have h2 (j : G) : (Law.uniform (Fin k)).E (fun b => (f j b)^2) ≤ d j i ^ 2 := by
    apply Law.le
    intro b
    simp only [f,mul_pow,pm_sq,one_mul]
    have h := mesh_le (NeZero.pos k) b.isLt.le
    exact mul_le_of_le_one_right (sq_nonneg _) (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h)
  change (Law.pi (fun _ : G => Law.uniform (Fin k))).E
    (fun z => (∑ j ∈ univ.erase g, f j (z j))^2) ≤ _
  rw [Law.pi_second _ _ f (fun j _ => hf j)]
  exact (sum_le_sum fun j _ => h2 j).trans
    ((sum_le_sum_of_subset_of_nonneg (erase_subset g univ)
      (fun _ _ _ => sq_nonneg _)).trans (hd.load i))

omit [Fintype I] [DecidableEq I] in
theorem offset_energy (hd : Allocation d) (g : G) (s : Finset I) :
    (shifts G k).E (fun z => energy s (offset a d g z) (d g)) ≤ 10 * ∑ i ∈ s, d g i := by
  let μ := shifts G k
  have eq (i : I) :
      μ.E (fun z => (2 + |offset a d g z i|)^2) ≤ 10 := by
    calc
      _ ≤ μ.E (fun z => 8 + 2 * (offset a d g z i)^2) := by
        refine μ.mono fun z => ?_
        nlinarith [sq_abs (offset a d g z i), sq_nonneg (2 - |offset a d g z i|)]
      _ = 8 + 2 * μ.E (fun z => (offset a d g z i)^2) := by rw [μ.add,μ.mul,μ.const]
      _ ≤ _ := by
        have h : μ.E (fun z => (offset a d g z i)^2) ≤ 1 := offset_second a d hd g i
        linarith
  unfold energy
  rw [μ.sum s (fun i z => d g i * (2 + |offset a d g z i|)^2),mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [μ.mul,mul_comm 10]
  exact mul_le_mul_of_nonneg_left (eq i) (hd.nn g i)

/-- Display (5), for a half-open interval, with the explicit constant 160.
Other rows and coefficients are arbitrary and all rows use the same law. -/
theorem interval (hn : 2 * Fintype.card I ≤ k) (hd : Allocation d) (g : G)
    (t v : ℝ) (s : Finset I) (ha : ∀ i ∈ s, v ≤ |a g i|)
    (hl : 0 < ∑ i ∈ s, d g i) :
    (law a d k).prob (band (a g) t v) ≤ 160 / (∑ i ∈ s, d g i) := by
  let L := ∑ i ∈ s, d g i
  let μ := shifts G k
  let P (z : G → Fin k) := (coins (bias a d z)).prob (band (a g) t v)
  have pe : (law a d k).prob (band (a g) t v) =
      μ.E (fun z => (Law.uniform (Fin k)).E fun b => P (Function.update z g b)) :=
    Law.resample (fun _ : G => Law.uniform (Fin k)) g P
  have h : L^2 * (law a d k).prob (band (a g) t v) ≤ 16 * (10 * L) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (offset_energy (k := k) a d hd g s)
      (by norm_num : (0:ℝ) ≤ 16))
    rw [pe, ← μ.mul, ← μ.mul]
    apply μ.mono
    intro z
    simp only [P,bias_eq]
    exact mesh_interval k hn (a g) (offset a d g z) (d g) (hd.range g) t v s ha
  apply (le_div_iff₀ hl).mpr
  apply le_of_mul_le_mul_right _ hl
  unfold L at h
  linarith

/-- The less concentrated conditional estimate survives mixing shifts. -/
theorem interval_sqrt (g : G) (t v : ℝ) (s : Finset I) (hs : s.Nonempty)
    (ha : ∀ i ∈ s, v ≤ |a g i|) :
    (law a d k).prob (band (a g) t v) ≤ 16 / √(s.card : ℝ) :=
  (shifts G k).le (f := fun z => (coins (bias a d z)).prob (band (a g) t v))
    fun _ => band_coins (fun _ => curve_range _) (a g) t v s hs ha

end Decoy
end
end BoolLift

#print axioms BoolLift.Decoy.offset_second
#print axioms BoolLift.Decoy.offset_energy
#print axioms BoolLift.Decoy.interval
#print axioms BoolLift.Decoy.interval_sqrt
