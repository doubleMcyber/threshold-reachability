import Run
import Mathlib.Data.Fintype.Sum

/-! A typed graph before numbering vertices. Raw array arcs have a
permanent type independent of the pivot position, fixed links, layout
and words. -/
namespace BoolLift.Net
open Finset BoolLift.Tree
open scoped Classical
noncomputable section

abbrev R (l : ℕ) := Layout.RLabel (radius l)
abbrev C (l : ℕ) := Layout.CLabel (radius l)
abbrev Matrix (l : ℕ) := Layout.Pos (radius l)
abbrev Places (l : ℕ) := Layout.Sites (Test l) (radius l)
variable {l : ℕ}

inductive Vertex (l : ℕ)
  | source
  | sink
  | yin (h : Bool) (i : Leaf l)
  | yout (h : Bool) (j : Leaf l)
  | datum (h s : Bool) (i : Leaf l)
  | row (h s : Bool) (i : R l)
  | col (h s : Bool) (j : C l)

inductive Byte (l : ℕ)
  | blank
  | data (a : Cell l) (h : Bool)
  | pivot (a : Cell l) (h : Bool)
  | sel (p : Matrix l)

def label : Vertex l → Vertex l → Byte l
  | .yin h i, .yout k j => if h = k then .pivot (i,j) h else .blank
  | .datum h false i, .datum k true j => if h = k then .data (i,j) h else .blank
  | .row h false i, .col k false j => if h = k then .sel (false,i,j) else .blank
  | .col h true j, .row k true i => if h = k then .sel (true,i,j) else .blank
  | _,_ => .blank

def Wired (S : Places l) (w : Book l) (A : Bits (Matrix l)) :=
  ∀ s t t' b, A (s,S.row s t,S.col s t' b) = true ↔ t = t' ∧ read w s t = b

def endAt (S : Places l) (h s : Bool) : Dest l → Vertex l
  | .inl t => .row h s (S.row s t)
  | .inr x => .datum h s x

inductive Link (hl : Big l) (d : Cell l) (S : Places l) : Vertex l → Vertex l → Prop
  | enter (h) : Link hl d S .source (.yin h d.1)
  | beginL (h) : Link hl d S (.yout h d.2) (.row h false (S.row false (root hl)))
  | endR (h) : Link hl d S (.row h true (S.row true (root hl))) .sink
  | left (h t b v) (e : step t b v) :
      Link hl d S (.col h false (S.col false t b)) (endAt S h false v)
  | right (h t b v) (e : step t b v) :
      Link hl d S (endAt S h true v) (.col h true (S.col true t b))

variable {hl : Big l} {d : Cell l} {S : Places l} {X Y : Bits (Cell l)} {A : Bits (Matrix l)}

theorem Link.blank {u v : Vertex l} (h : Link hl d S u v) : label u v = .blank := by
  cases h with
  | left _ _ _ v _ | right _ _ _ v _ => cases v <;> rfl
  | _ => rfl

inductive Edge (hl : Big l) (d : Cell l) (S : Places l)
    (X Y : Bits (Cell l)) (A : Bits (Matrix l)) : Vertex l → Vertex l → Prop
  | link {u v} (e : Link hl d S u v) : Edge hl d S X Y A u v
  | pivot (h i j) (e : Y (i,j) = h) :
      Edge hl d S X Y A (.yin h i) (.yout h j)
  | data (h i j) (e : X (i,j) = h) :
      Edge hl d S X Y A (.datum h false i) (.datum h true j)
  | left (h i j) (e : A (false,i,j) = true) :
      Edge hl d S X Y A (.row h false i) (.col h false j)
  | right (h i j) (e : A (true,i,j) = true) :
      Edge hl d S X Y A (.col h true j) (.row h true i)

def Byte.eval (X Y : Bits (Cell l)) (A : Bits (Matrix l)) (k : Bool) : Byte l → Bool
  | .blank => k
  | .data a h => decide (X a = h)
  | .pivot a h => decide (Y a = h)
  | .sel p => A p

theorem eval_link {u v : Vertex l} (e : Link hl d S u v) :
    (label u v).eval X Y A (decide (Link hl d S u v)) = true := by
  rw [e.blank,Byte.eval,decide_eq_true e]

theorem eval_of_edge {u v : Vertex l} (e : Edge hl d S X Y A u v) :
    (label u v).eval X Y A (decide (Link hl d S u v)) = true := by
  cases e with
  | link e => exact eval_link e
  | pivot _ _ _ e | data _ _ _ e | left _ _ _ e | right _ _ _ e =>
    simp [label,Byte.eval,e]

theorem edge_of_eval {u v : Vertex l}
    (e : (label u v).eval X Y A (decide (Link hl d S u v)) = true) :
    Edge hl d S X Y A u v := by
  by_cases h : Link hl d S u v
  · exact .link h
  rw [decide_eq_false h] at e
  unfold label at e
  split at e
  · split at e
    · subst_vars; exact .pivot _ _ _ (of_decide_eq_true e)
    · contradiction
  · split at e
    · subst_vars; exact .data _ _ _ (of_decide_eq_true e)
    · contradiction
  · split at e
    · subst_vars; exact .left _ _ _ e
    · contradiction
  · split at e
    · subst_vars; exact .right _ _ _ e
    · contradiction
  · contradiction

end
end BoolLift.Net
#print axioms BoolLift.Net.eval_of_edge
#print axioms BoolLift.Net.edge_of_eval
