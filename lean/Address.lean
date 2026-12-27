import Books

/-! Address paths as recursive Boolean choices on a binary tree.
A target leaf needs just one prescribed outcome per level. -/
namespace BoolLift.Tree
open Finset
open scoped Classical
noncomputable section
variable {l : ℕ}

def pref (x : Leaf l) (i : Level l) : Parent i :=
  fun j => x ⟨j.val,j.isLt.trans i.isLt⟩

theorem pref_ext {x y : Leaf l} {i : Level l} (h : ∀ j, j < i → x j = y j) :
    pref x i = pref y i :=
  funext fun j => h _ j.isLt

theorem pref_eq {x y : Leaf l} {i : Level l} (h : pref x i = pref y i)
    (j : Level l) (hj : j < i) : x j = y j :=
  congrFun h ⟨j.val,hj⟩

def path (w : Book l) (s : Bool) (x : Leaf l) : Prop :=
  ∀ i, x i = child i (w (s,i)) (pref x i)

theorem partial_path (w : Book l) (s : Bool) (n : ℕ) (hn : n ≤ l) :
    ∃ x : Leaf l, ∀ i : Level l, i.val < n → x i = child i (w (s,i)) (pref x i) := by
  induction n with
  | zero => exact ⟨fun _ => false,fun i h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih (by omega)
    let j : Level l := ⟨n,hn⟩
    let y := Function.update x j (child j (w (s,j)) (pref x j))
    have h (k : Level l) (hk : k < j) : y k = x k := Function.update_of_ne hk.ne _ _
    refine ⟨y,?_⟩
    intro i hi
    have hij : i ≤ j := Nat.le_of_lt_succ hi
    rw [pref_ext (i := i) (x := y) (y := x) (fun k hk => h k (hk.trans_le hij))]
    rcases hij.eq_or_lt with e|e
    · subst i; exact Function.update_self .. 
    · rw [h _ e]; exact hx i e

theorem path_exists (w : Book l) (s : Bool) : ∃ x, path w s x := by
  obtain ⟨x,hx⟩ := partial_path w s l le_rfl
  exact ⟨x,fun i => hx i i.isLt⟩

theorem path_unique {w : Book l} {s : Bool} {x y : Leaf l}
    (h : path w s x) (k : path w s y) : x = y := by
  by_contra he
  let t := univ.filter (fun i => x i ≠ y i)
  have ht : t.Nonempty := by
    by_contra hn
    apply he
    ext i
    exact by_contra fun hi => hn ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image t Fin.val ht
  have e : pref x i = pref y i := by
    refine pref_ext fun j hj => ?_
    by_contra hne
    exact hj.not_ge (hmin _ (mem_filter.mpr ⟨mem_univ _,hne⟩))
  apply (mem_filter.mp hi).2
  rw [h i,k i,e]

def routed (w : Book l) (s : Bool) : Leaf l := (path_exists w s).choose
def address (w : Book l) : Cell l := (routed w false, routed w true)

theorem follows (w : Book l) (s : Bool) : path w s (routed w s) :=
  (path_exists w s).choose_spec

def side (a : Cell l) (s : Bool) := pick a s

def missed (z : Duplex l) (a : Cell l) := ¬ ∃ q, address (select z q) = a

def stalled (z : Duplex l) (a : Cell l) (d : Dim l) : Prop :=
  let p := pref (side a d.1) d.2
  child d.2 (z d).1 p = child d.2 (z d).2 p

theorem blocked (z : Duplex l) (a : Cell l) (h : missed z a) :
    ∃ d ∈ (univ : Finset (Dim l)), stalled z a d := by
  by_contra! none
  have hstep (d : Dim l) :
      ∃ b, side a d.1 d.2 = child d.2 (pick (z d) b) (pref (side a d.1) d.2) := by
    have ha := none d (mem_univ _)
    unfold stalled at ha
    dsimp only at ha
    let p := pref (side a d.1) d.2
    by_cases he : side a d.1 d.2 = child d.2 (z d).1 p
    · exact ⟨false,he⟩
    · have hb (x y z : Bool) : y ≠ z → x ≠ y → x = z := by
        cases x <;> cases y <;> cases z <;> simp
      exact ⟨true,hb _ _ _ ha he⟩
  choose q hq using hstep
  have he (s) : routed (select z q) s = side a s :=
    path_unique (follows _ _) (fun i => hq (s,i))
  exact h ⟨q,Prod.ext (he false) (he true)⟩

end
end BoolLift.Tree
#print axioms BoolLift.Tree.path_unique
#print axioms BoolLift.Tree.blocked
