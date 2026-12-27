import Board
import Lost

/-! The grid is a genuine restriction by constants, literals and unary
switch options. Its reference input is independent of the chosen partner. -/
namespace BoolLift.Net
open BoolLift.Tree
open scoped Classical
noncomputable section
variable {l n : ℕ}

def Byte.pivotAt : Byte l → Option (Cell l)
  | .pivot a _ => some a
  | _ => none

def Byte.selectorAt : Byte l → Option (Matrix l)
  | .sel p => some p
  | _ => none

structure Scene (l : ℕ) where
  d : Cell l
  L : Board l
  Y : Bits (Cell l)
  Z : Bits (Matrix l)

namespace Scene
variable (e : Scene l)

def y (b : Bool) : Bits (Cell l) := fun i => if i = e.d then b else e.Y i

theorem y_at (b : Bool) : e.y b e.d = b := by simp [y]

def atom (z : Duplex l) (k : Bool) : Byte l → Atom (Cell l) (Dim l)
  | .blank => .fixed k
  | .data a h => .data a h
  | .pivot a h => if a = e.d then .pivot h else .fixed (decide (e.Y a = h))
  | .sel p =>
    match e.L.slot p with
    | none => .fixed (e.L.off e.Z p)
    | some v => .sel (dim v.1 v.2.1) (fun t =>
        decide (readAt v.2.1 (pick (z (dim v.1 v.2.1)) t) = v.2.2))

theorem atom_read (z : Duplex l) (k : Bool) (u : Byte l)
    (X : Bits (Cell l)) (q : Bits (Dim l)) (b : Bool) :
    (e.atom z k u).read X q b =
      u.eval X (e.y b) (e.L.fill e.Z (select z q)) k := by
  cases u with
  | blank | data => rfl
  | pivot a h =>
    by_cases ha : a = e.d <;> simp [atom,ha,Atom.read,Byte.eval,y]
  | sel p =>
    cases h : e.L.slot p <;> simp only [atom,h,Board.fill,Byte.eval] <;> rfl

theorem atom_pivot (z : Duplex l) (k h : Bool) (u : Byte l)
    (he : e.atom z k u = .pivot h) : u.pivotAt = some e.d := by
  cases u with
  | blank | data => contradiction
  | pivot a c =>
    by_cases ha : a = e.d
    · simp [Byte.pivotAt,ha]
    · simp [atom,ha] at he
  | sel p => cases hs : e.L.slot p <;> simp [atom,hs] at he

theorem atom_sel (z : Duplex l) (k : Bool) (u : Byte l)
    {d : Dim l} {f : Bool → Bool} (he : e.atom z k u = .sel d f) :
    ∃ v, u.selectorAt = some (e.L.pos v) ∧ dim v.1 v.2.1 = d := by
  cases u with
  | blank | data => contradiction
  | pivot a c =>
    by_cases ha : a = e.d <;> simp [atom,ha] at he
  | sel p =>
    cases hs : e.L.slot p with
    | none => simp [atom,hs] at he
    | some v =>
      simp only [atom,hs,Atom.sel.injEq] at he
      exact ⟨v,congrArg some (e.L.pos_of_slot hs).symm,he.1⟩

def grid (E : Frame n l) (hl : Big l) (z : Duplex l) : Grid (Arc n) (Cell l) (Dim l) where
  wire a := e.atom z (E.links hl e.d e.L.S a) (E.byte a)
  address q := address (select z q)

theorem grid_input (E : Frame n l) (hl : Big l) (z : Duplex l)
    (X : Bits (Cell l)) (q : Bits (Dim l)) (b : Bool) :
    (e.grid E hl z).input X q b =
      E.graph hl e.d e.L.S X (e.y b) (e.L.fill e.Z (select z q)) := by
  exact funext fun _ => e.atom_read .. 

theorem answers (E : Frame n l) (hl : Big l) (z : Duplex l)
    {C : Circuit (Arc n)} (hc : Exact C) (X : Bits (Cell l)) :
    (e.grid E hl z).Answers C X := by
  intro q b
  rw [hc,grid_input,E.graph_exact hl e.d X (e.y b) (e.L.wired _ _),y_at]
  rfl

theorem missed_count (E : Frame n l) (hl : Big l) (z : Duplex l) :
    ((e.grid E hl z).missed.card : ℝ) = loss z := by
  simp only [Grid.missed,loss,← sum_flag]
  rfl

end Scene
end
end BoolLift.Net
#print axioms BoolLift.Net.Scene.answers
#print axioms BoolLift.Net.Scene.atom_pivot
#print axioms BoolLift.Net.Scene.atom_sel
