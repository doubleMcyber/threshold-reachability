import Incidence

/-! Merge the two branches before allocation or layout. Complementing
a raw bit adds its constant term and negates its coefficient. -/
namespace BoolLift.Net
open Finset BoolLift.Tree
open scoped Classical
noncomputable section
variable {n l : ℕ}

def Byte.yWeight : Byte l → Cell l → ℝ
  | .pivot i h, j => if i = j then 2*bit h-1 else 0
  | _,_ => 0

def Byte.sWeight : Byte l → Matrix l → ℝ
  | .sel p,q => if p = q then 1 else 0
  | _,_ => 0

theorem Byte.y_support (u : Byte l) (i : Cell l) (h : u.yWeight i ≠ 0) :
    u.pivotAt = some i := by
  cases u with
  | pivot j b =>
    by_cases he : j = i
    · simp [pivotAt,he]
    · simp [yWeight,he] at h
  | _ => contradiction

theorem Byte.s_support (u : Byte l) (i : Matrix l) (h : u.sWeight i ≠ 0) :
    u.selectorAt = some i := by
  cases u with
  | sel j =>
    by_cases he : j = i
    · simp [selectorAt,he]
    · simp [sWeight,he] at h
  | _ => contradiction

theorem Byte.affine (u : Byte l) (k : Bool) (X Y : Bits (Cell l)) (A : Bits (Matrix l)) :
    bit (u.eval X Y A k) =
      bit (u.eval X (fun _ => false) (fun _ => false) k) +
      linear u.yWeight Y + linear u.sWeight A := by
  cases u with
  | blank | data => simp [eval,linear,yWeight,sWeight]
  | sel p => simp [eval,linear,yWeight,sWeight,ite_mul]
  | pivot i h =>
    simp only [eval,linear,yWeight,sWeight,ite_mul,zero_mul,sum_const_zero,add_zero]
    rw [literal,literal]
    simp

variable (E : Frame n l) (C : Circuit (Arc n))

def merged {I : Type} (f : Byte l → I → ℝ) (g : Gate C) (i : I) :=
  ∑ s ∈ C.rawFan g, C.wt g s * f (E.kind s) i

def yCoeff := merged E C Byte.yWeight
def sCoeff := merged E C Byte.sWeight

theorem merged_support {I : Type} [Fintype I] {f : Byte l → I → ℝ} {u : Byte l → Option I}
    (h : ∀ v i, f v i ≠ 0 → u v = some i)
    (g : Gate C) (i : I) (hne : merged E C f g i ≠ 0) : i ∈ taps E C u g := by
  by_contra hh
  apply hne
  refine sum_eq_zero fun s hs => ?_
  have hz : f (E.kind s) i = 0 :=
    by_contra fun e => hh ((tap_iff E C).mpr ⟨s,hs,h _ _ e⟩)
  rw [hz,mul_zero]

theorem contains : Contains (rawY E C) (yCoeff E C) := by
  intro g i hi
  rw [rawY,flag_yes (merged_support E C Byte.y_support g i hi)]
  exact one_ne_zero

theorem selector_subset (g : Gate C) : nz (sCoeff E C g) ⊆ selSet E C g :=
  fun i hi => merged_support E C Byte.s_support g i (mem_nz.mp hi)

theorem merged_sum {I : Type} [Fintype I] (f : Byte l → I → ℝ) (g : Gate C) (x : Bits I) :
    linear (merged E C f g) x =
      ∑ s ∈ C.rawFan g, C.wt g s * linear (f (E.kind s)) x := by
  simp only [linear,merged,sum_mul,mul_assoc,mul_sum]
  rw [sum_comm]

def offset (hl : Big l) (d : Cell l) (S : Places l) (X : Bits (Cell l)) (g : Gate C) :=
  C.bias g + ∑ s ∈ C.rawFan g, C.wt g s *
    bit (C.eval (E.graph hl d S X (fun _ => false) (fun _ => false)) s)

theorem raw_fan (g : Gate C) : C.fan g = C.rawFan g := by
  ext s
  cases s with
  | inl => simp
  | inr j => simp [Circuit.rawFan,(C.mem_bottom.mp g.property).2.2 j]

theorem graph_score (hl : Big l) (d : Cell l) (S : Places l)
    (X Y : Bits (Cell l)) (A : Bits (Matrix l)) (g : Gate C) :
    C.score (E.graph hl d S X Y A) g =
      offset E C hl d S X g + linear (yCoeff E C g) Y + linear (sCoeff E C g) A := by
  rw [Circuit.score,Circuit.weighted,raw_fan C g,offset,yCoeff,sCoeff,
    merged_sum,merged_sum,add_assoc (C.bias _),add_assoc (C.bias _),
    ← sum_add_distrib,← sum_add_distrib]
  apply congrArg (C.bias g + ·)
  refine sum_congr rfl fun s hs => ?_
  cases s with
  | inr j => simp [Circuit.rawFan] at hs
  | inl i =>
    simp only [Circuit.eval_raw,Frame.graph,Frame.kind]
    rw [Byte.affine _ _ X Y A,mul_add,mul_add]

end
end BoolLift.Net
#print axioms BoolLift.Net.graph_score
#print axioms BoolLift.Net.contains
#print axioms BoolLift.Net.selector_subset
