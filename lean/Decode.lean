import Grid
import Affine

/-! Exact semantic decoding on a fixed grid, followed by the affine
difference lemma for varying payloads inside a bottom transcript class. -/
namespace BoolLift.Grid
open Finset
open scoped Classical
noncomputable section
variable {ι A D : Type} (L : Grid ι A D) (C : Circuit ι)

def botTable (g : ℕ) (X : Bits A) : Bits (Query D) :=
  fun z => L.sigB C X z.1 z.2 g

def midTable (gy : ℕ × Bool) (X : Bits A) : Bits (Bits D) :=
  fun q => L.sigB C X q gy.2 gy.1

def missed [Fintype A] := univ.filter fun a => ¬ ∃ q, L.address q = a

/-- Two payloads with the same recorded tables give exactly the same
output score difference. No magnitude or margin assumption is used. -/
theorem difference_eq (hp : C.Pruned) (hd : C.depth ≤ 3)
    {o : ℕ} (ho : C.output = .inr o) {X Y : Bits A}
    (hx : L.Stable C X) (hy : L.Stable C Y)
    (hr : L.record C X = L.record C Y) (hi : L.affected C X = L.affected C Y)
    (hb : ∀ g ∈ L.record C X, L.botTable C g X = L.botTable C g Y)
    (hm : ∀ g ∈ L.affected C X, ∀ y, L.midTable C (g,y) X = L.midTable C (g,y) Y)
    (q : Bits D) :
    L.valR C X q true o - L.valR C X q false o =
    L.valR C Y q true o - L.valR C Y q false o := by
  unfold valR
  rw [score_sub, score_sub]
  refine sum_congr rfl fun s hs => congrArg (C.wt o s * ·) ?_
  cases s with
  | inl i =>
    have h := ((L.wire i).scalar X Y q true).trans ((L.wire i).scalar X Y q false).symm
    simp only [Circuit.eval_raw, input]
    linarith
  | inr g =>
    change bit (L.sigB C X q true g) - bit (L.sigB C X q false g) =
      bit (L.sigB C Y q true g) - bit (L.sigB C Y q false g)
    have hg := C.closed o (C.outValid _ ho) g hs
    have hne : C.output ≠ .inr g := by
      rw [ho]
      exact fun h => (C.earlier _ _ hs).ne (Sum.inr.inj h).symm
    by_cases h : C.rawOnly g
    · have hbot := C.mem_bottom.mpr ⟨hg,hne,h⟩
      by_cases hrx : g ∈ L.record C X
      · have he (y) : L.sigB C X q y g = L.sigB C Y q y g := congrFun (hb g hrx) (q,y)
        rw [he, he]
      · have hry : g ∉ L.record C Y := by rw [← hr]; exact hrx
        rw [L.outside_record C hbot hrx q true, L.outside_record C hbot hry q true,
          sub_self, sub_self]
    · have hmid := C.mem_middle.mpr ⟨hg,hne,h⟩
      by_cases hix : g ∈ L.affected C X
      · have he (y) : L.sigB C X q y g = L.sigB C Y q y g := congrFun (hm g hix y) q
        rw [he, he]
      · have hiy : g ∉ L.affected C Y := by rw [← hi]; exact hix
        rw [L.outside_affected C hp hd hx hmid hix q, L.outside_affected C hp hd hy hmid hiy q,
          sub_self, sub_self]

theorem unique_payload [Fintype A] (hp : C.Pruned) (hd : C.depth ≤ 3)
    {o : ℕ} (ho : C.output = .inr o) {X Y : Bits A}
    (hax : L.Answers C X) (hay : L.Answers C Y)
    (hx : L.Stable C X) (hy : L.Stable C Y)
    (hr : L.record C X = L.record C Y) (hi : L.affected C X = L.affected C Y)
    (hb : ∀ g ∈ L.record C X, L.botTable C g X = L.botTable C g Y)
    (hm : ∀ g ∈ L.affected C X, ∀ y, L.midTable C (g,y) X = L.midTable C (g,y) Y)
    (hu : ∀ a ∈ L.missed, X a = Y a) : X = Y := by
  funext a
  by_cases h : ∃ q, L.address q = a
  · obtain ⟨q,rfl⟩ := h
    rw [Bool.eq_iff_iff, L.score_recovers C hax ho q, L.score_recovers C hay ho q,
      L.difference_eq C hp hd ho hx hy hr hi hb hm q]
  · exact hu a (mem_filter.mpr ⟨mem_univ _,h⟩)

variable [Fintype D]

theorem unrecorded_affine {g : ℕ} (hg : g ∈ C.bottom)
    {X : Bits A} (hn : g ∉ L.record C X) (y : Bool) :
    Affine (fun q => bit (L.sigB C X q y g)) := by
  have e : (fun q => bit (L.sigB C X q y g)) =
      (fun q => bit (L.sigB C X q false g)) :=
    funext fun q => congrArg bit (L.outside_record C hg hn q y)
  rw [e]
  by_cases h : L.Moves C X g
  · obtain ⟨q,q',hne⟩ := h
    have ex : ∃ d, L.Reads C g d := by
      by_contra n
      exact hne (L.bottom_depends C hg X q q' false fun d hd => (n ⟨d,hd⟩).elim)
    obtain ⟨d,hd⟩ := ex
    apply affine_of_one d
    intro r r' hr
    refine congrArg bit (L.bottom_depends C hg X r r' false fun i hi => ?_)
    have hid : i = d := by
      by_contra he
      exact hn (mem_filter.mpr ⟨hg,.inr ⟨⟨i,d,he,hi,hd⟩,q,q',hne⟩⟩)
    exact hid ▸ hr
  · convert affine_const (D := D) (bit (L.sigB C X (ref D) false g)) using 1
    funext q
    exact congrArg bit (by by_contra ne; exact h ⟨q,ref D,ne⟩)

theorem middle_affine (hp : C.Pruned) (hd : C.depth ≤ 3)
    {X Y : Bits A} (hr : L.record C X = L.record C Y)
    (hb : ∀ g ∈ L.record C X, L.botTable C g X = L.botTable C g Y)
    {g : ℕ} (hg : g ∈ C.middle) (y : Bool) :
    Affine (fun q => L.valR C X q y g - L.valR C Y q y g) := by
  simp only [valR,score_sub]
  refine affine_sum (f := fun s q => C.wt g s *
    (bit (C.eval (L.input X q y) s) - bit (C.eval (L.input Y q y) s))) ?_
  intro s hs
  apply Affine.smul
  cases s with
  | inl i =>
    convert affine_const (D := D)
      (bit (L.input X (ref D) false i) - bit (L.input Y (ref D) false i)) using 1
    exact funext fun q => (L.wire i).scalar X Y q y
  | inr j =>
    have hj := C.middle_input hp hd hg hs
    by_cases h : j ∈ L.record C X
    · convert affine_const (D := D) 0 using 1
      funext q
      exact sub_eq_zero.mpr (congrArg bit (congrFun (hb j h) (q,y)))
    · have h' : j ∉ L.record C Y := by rw [← hr]; exact h
      exact (L.unrecorded_affine C hj h y).sub (L.unrecorded_affine C hj h' y)

/-- The bounds apply to whole transcript classes. The offset here may
be chosen from any one member of that class. -/
theorem botTable_mem (X Y : Bits A) {g : ℕ} (hg : g ∈ C.bottom) :
    L.botTable C g X ∈ tables (fun z : Query D => L.valR C Y z.1 z.2 g)
      (fun _ (_ : Unit) => 1) := by
  unfold botTable; simp only [sigB_eq]
  exact scalar_table ⟨_,fun z => L.bottom_scalar C X Y hg z.1 z.2⟩

theorem midTable_mem (hp : C.Pruned) (hd : C.depth ≤ 3)
    {X Y : Bits A} (hr : L.record C X = L.record C Y)
    (hb : ∀ g ∈ L.record C X, L.botTable C g X = L.botTable C g Y)
    {g : ℕ} (hg : g ∈ C.middle) (y : Bool) :
    L.midTable C (g,y) X ∈ tables (fun q => L.valR C Y q y g) feature := by
  unfold midTable; simp only [sigB_eq]
  exact affine_table (L.middle_affine C hp hd hr hb hg y)

end
end BoolLift.Grid
#print axioms BoolLift.Grid.difference_eq
#print axioms BoolLift.Grid.unique_payload
#print axioms BoolLift.Grid.unrecorded_affine
#print axioms BoolLift.Grid.middle_affine
#print axioms BoolLift.Grid.botTable_mem
#print axioms BoolLift.Grid.midTable_mem
