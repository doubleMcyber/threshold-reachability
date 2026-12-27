import Network

/-! A directed cut certifies soundness, allowing arbitrary decoys
touching unused rows or columns. On the right use the reverse cut. -/
namespace BoolLift.Net
open BoolLift.Tree
open scoped Classical
noncomputable section
variable {l : ℕ} {hl : Big l} {d : Cell l} {S : Places l} {w : Book l}
    {X Y : Bits (Cell l)} {A : Bits (Matrix l)}

def rowPath (S : Places l) (w : Book l) (s : Bool) (i : R l) : Prop :=
  ∃ t, S.row s t = i ∧ used w s t

def colPath (S : Places l) (w : Book l) (s : Bool) (j : C l) : Prop :=
  ∀ t b, S.col s t b = j → used w s t ∧ read w s t = b

theorem Wired.row_col (ha : Wired S w A) {s : Bool} {i : R l} {j : C l}
    (h : A (s,i,j) = true) (hr : rowPath S w s i) : colPath S w s j := by
  obtain ⟨t,rfl,ht⟩ := hr
  rintro t' b rfl
  obtain ⟨rfl,he⟩ := (ha s t t' b).mp h
  exact ⟨ht,he⟩

theorem col_follow {s : Bool} {t : Test l} {b : Bool} {v : Dest l}
    (e : step t b v) (hc : colPath S w s (S.col s t b)) : onPath w s v := by
  obtain ⟨ht,rfl⟩ := hc t b rfl
  exact used_step _ _ _ ht e

def cut (d : Cell l) (S : Places l) (w : Book l) (X Y : Bits (Cell l)) : Vertex l → Prop
  | .source => True
  | .sink => X (address w) = Y d
  | .yin _ i => i = d.1
  | .yout h j => Y (d.1,j) = h
  | .datum h false x => Y d = h ∧ x = routed w false
  | .row h false i => Y d = h ∧ rowPath S w false i
  | .col h false j => Y d = h ∧ colPath S w false j
  | .datum _ true x => x = routed w true → X (address w) = Y d
  | .row _ true i => rowPath S w true i → X (address w) = Y d
  | .col _ true j => colPath S w true j → X (address w) = Y d

theorem cut_left {h : Bool} {v : Dest l} (hy : Y d = h) (hp : onPath w false v) :
    cut d S w X Y (endAt S h false v) := by
  cases v with
  | inl t => exact ⟨hy,t,rfl,hp⟩
  | inr x => exact ⟨hy,hp⟩

theorem cut_right {h : Bool} {v : Dest l} (he : cut d S w X Y (endAt S h true v))
    (hp : onPath w true v) : X (address w) = Y d := by
  cases v with
  | inl t => exact he ⟨t,rfl,hp⟩
  | inr x => exact he hp

theorem link_cut {u v : Vertex l} (e : Link hl d S u v)
    (hu : cut d S w X Y u) : cut d S w X Y v := by
  cases e with
  | enter => exact rfl
  | beginL => exact ⟨hu,root hl,rfl,used_root hl w false⟩
  | endR => exact hu ⟨root hl,rfl,used_root hl w true⟩
  | left _ _ _ _ he => exact cut_left hu.1 (col_follow he hu.2)
  | right _ _ _ _ he => exact fun hc => cut_right hu (col_follow he hc)

theorem edge_cut (ha : Wired S w A) {u v : Vertex l} (e : Edge hl d S X Y A u v)
    (hu : cut d S w X Y u) : cut d S w X Y v := by
  cases e with
  | link e => exact link_cut e hu
  | pivot h i j e =>
    change i = d.1 at hu
    subst i; exact e
  | data h i j e =>
    obtain ⟨hy,hi⟩ := hu
    intro hj
    rw [address,← hi,← hj,e,hy]
  | left _ _ _ e => exact ⟨hu.1,ha.row_col e hu.2⟩
  | right _ _ _ e => exact fun hr => hu (ha.row_col e hr)

theorem sound (ha : Wired S w A)
    (p : Relation.ReflTransGen (Edge hl d S X Y A) .source .sink) :
    X (address w) = Y d := by
  suffices h : ∀ {v : Vertex l}, Relation.ReflTransGen (Edge hl d S X Y A) .source v →
      cut d S w X Y v from h p
  intro v q
  induction q with
  | refl => trivial
  | tail _ e ih => exact edge_cut ha e ih

end
end BoolLift.Net
#print axioms BoolLift.Net.sound
