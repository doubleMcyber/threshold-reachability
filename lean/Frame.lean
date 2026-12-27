import Traverse

/-! Fit the disjoint typed graph into n physical vertices with fixed
endpoints. The numbering and byte classification precede all random
choices. -/
namespace BoolLift.Net
open BoolLift.Tree
open scoped Classical
noncomputable section
variable {l n : ℕ}

abbrev Code (l : ℕ) := Bool × Bool × (Leaf l ⊕ Leaf l ⊕ R l ⊕ C l)

def encode : Vertex l → Option (Option (Code l))
  | .source => none
  | .sink => some none
  | .yin h i => some (some (h,false,.inl i))
  | .yout h i => some (some (h,true,.inl i))
  | .datum h s i => some (some (h,s,.inr (.inl i)))
  | .row h s i => some (some (h,s,.inr (.inr (.inl i))))
  | .col h s j => some (some (h,s,.inr (.inr (.inr j))))

theorem encode_injective : Function.Injective (encode (l := l)) := by
  intro u v he
  cases u <;> cases v <;> simp_all [encode]

theorem code_card (l : ℕ) : Fintype.card (Code l) = 264200 * radius l := by
  simp only [Code,R,C,Layout.RLabel,Layout.CLabel,Layout.Row,Layout.Column,Color,
    Fintype.card_prod,Fintype.card_bool,Fintype.card_sum,Fintype.card_fin,leaf_card]
  ring

structure Frame (n l : ℕ) where
  num : Vertex l ↪ Fin n
  start : (num .source).val = 0
  finish : (num .sink).val + 1 = n

private def number (h : 2 ≤ n) (e : Code l ↪ Fin (n-2)) :
    Option (Option (Code l)) → Fin n
  | none => ⟨0,by omega⟩
  | some none => ⟨n-1,by omega⟩
  | some (some a) => ⟨(e a).val + 1,by have := (e a).isLt; omega⟩

private theorem number_inj (h : 2 ≤ n) (e : Code l ↪ Fin (n-2)) :
    Function.Injective (number h e) := by
  have hi (a : Code l) : (e a).val + 1 < n-1 := by have := (e a).isLt; omega
  rintro (_|_|x) (_|_|y) he
  all_goals try rfl
  all_goals replace he := congrArg Fin.val he
  all_goals simp only [number] at he
  · omega
  · omega
  · omega
  · have := hi y; omega
  · omega
  · have := hi x; omega
  · have he' : x = y := e.injective (Fin.ext (Nat.succ.inj he)); rw [he']

theorem frame_exists (hn : InScale n l) : Nonempty (Frame n l) := by
  have hb := hn.1
  norm_num [blockSize] at hb
  have hp := radius_pos l
  have h : 2 ≤ n := by omega
  have hc : Fintype.card (Code l) ≤ Fintype.card (Fin (n-2)) := by
    rw [code_card,Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let f : Vertex l ↪ Fin n := ⟨number h e ∘ encode, (number_inj h e).comp encode_injective⟩
  exact ⟨f,rfl,show n-1+1 = n by omega⟩

namespace Frame
variable (E : Frame n l)

def atVertex (i : Fin n) : Option (Vertex l) :=
  if h : ∃ u, E.num u = i then some h.choose else none

theorem at_num (u : Vertex l) : E.atVertex (E.num u) = some u := by
  have h : ∃ v, E.num v = E.num u := ⟨u,rfl⟩
  rw [atVertex,dite_eq_left h,E.num.injective h.choose_spec]

theorem of_at {i : Fin n} {u : Vertex l} (h : E.atVertex i = some u) : E.num u = i := by
  unfold atVertex at h
  split at h
  · rename_i he
    rw [← Option.some.inj h]
    exact he.choose_spec
  · contradiction

def byte (a : Arc n) : Byte l :=
  match E.atVertex a.1, E.atVertex a.2 with
  | some u,some v => label u v
  | _,_ => .blank

def links (hl : Big l) (d : Cell l) (S : Places l) (a : Arc n) : Bool :=
  match E.atVertex a.1, E.atVertex a.2 with
  | some u,some v => decide (Link hl d S u v)
  | _,_ => false

def graph (hl : Big l) (d : Cell l) (S : Places l) (X Y : Bits (Cell l))
    (A : Bits (Matrix l)) : Bits (Arc n) :=
  fun a => (E.byte a).eval X Y A (E.links hl d S a)

end Frame
end
end BoolLift.Net
#print axioms BoolLift.Net.frame_exists
