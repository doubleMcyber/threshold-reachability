import Design

/-! Change the order of finite expectations only between independent
draws. Never swap the partner across its conditioning variables. -/
namespace BoolLift.Net.Design
open Finset Real BoolLift.Tree
open scoped Classical
noncomputable section
variable {n l : ℕ} {E : Frame n l} {C : Circuit (Arc n)} (P : Design E C) (hl : Big l)

theorem pivot_E (f : Cell l → ℝ) :
    (P.experiment hl).E (fun e => f e.d) = (Law.uniform P.Index).E (fun i => f i.val) := by
  simp only [experiment,conditional,Law.bind_E,Law.map_E,Law.const]

theorem expected_cap :
    (P.experiment hl).E (fun e => ((readSet (rawY E C) e.d).card : ℝ)) ≤ limit C l := by
  rw [P.pivot_E hl (fun i => ((readSet (rawY E C) i).card:ℝ))]
  exact Law.le _ P.cap

theorem single (d : Cell l) :
    (P.experiment hl).prob (fun e => e.d = d) ≤ 2/(radius l:ℝ)^2 := by
  rw [Law.prob,P.pivot_E hl (fun i => flag (i = d))]
  have h := P.Y.single d
  rw [cell_card,cells,Nat.cast_pow] at h
  exact h

abbrev Extra (l : ℕ) := Bits (Cell l) × Payload l
abbrev Sample (i : P.Index) := Layout.Pre (P.blocked i) (Extra l)
def extra (i : P.Index) (_ : P.Locations i) : Law (Extra l) :=
  (P.pivotLaw i).pair (Law.uniform (Payload l))
def pre (hl : Big l) (i : P.Index) : Law (P.Sample i) :=
  Layout.beforeWords (P.count hl i) (sCoeff E C) (P.V i) (P.extra i)

def initial (hl : Big l) (i : P.Index) (w : P.Sample i) : Opening l :=
  (⟨i,board hl w.1,w.2.1.1,w.2.2⟩,w.2.1.2)

theorem pre_E (f : Opening l → ℝ) :
    (opening (P.experiment hl)).E f =
      (Law.uniform P.Index).E (fun i => (P.pre hl i).E (fun w => f (P.initial hl i w))) := by
  simp only [opening,Law.pair_E,experiment,conditional,Law.bind_E,Law.map_E]
  apply Law.congr
  intro i
  apply (P.locations hl i).congr
  intro x
  apply (P.pivotLaw i).congr
  intro y
  exact (P.selectorLaw i x).swap (Law.uniform (Payload l))
    (fun z X => f (⟨i,board hl x,y,z⟩,X))

theorem reference (g : Gate C) :
    (opening (P.experiment hl)).E (fun u =>
      (Law.uniform (Book l)).prob (fun w => switches E C hl u.1 u.2 w g)) ≤
        6400 * √(limit C l) / (radius l:ℝ)^2 := by
  have hn : Fintype.card (Cell l) ≤ 2^(2*l) := by
    rw [cell_card,cells,radius,← pow_mul,mul_comm l 2]
  have hm : (Fintype.card (Cell l) : ℝ) = (radius l:ℝ)^2 := by
    rw [cell_card,cells,Nat.cast_pow]
  rw [← hm]
  simp only [opening,Law.pair_E,experiment,Law.bind_E]
  apply P.Y.average hl.one P.root hn g
  intro i c hc
  unfold conditional
  rw [Law.bind_E]
  apply Law.le
  intro x
  let ν := (P.selectorLaw i x).pair ((Law.uniform (Payload l)).pair (Law.uniform (Book l)))
  let b (t : Bits (Matrix l) × Payload l × Book l) :=
    swingOffset E C hl i (board hl x) t.1 t.2.1 t.2.2 g
  let F (y : Bits (Cell l)) (t : Bits (Matrix l) × Payload l × Book l) :=
    flag (flipAt (yCoeff E C) g i (b t) y)
  exact ((P.pivotLaw i).swap ν F).trans_le (ν.le (fun t => hc (b t)))

end
end BoolLift.Net.Design
#print axioms BoolLift.Net.Design.single
#print axioms BoolLift.Net.Design.pre_E
#print axioms BoolLift.Net.Design.reference
