import Layers

/-! Simultaneously absorb constant signals, remove zero totals, merge
parallel bundles and restrict to the backward closure of the output. -/
namespace BoolLift
open Finset
open scoped Classical
noncomputable section
namespace Circuit
variable {ι : Type} (C : Circuit ι)

def live (g : ℕ) : Finset (Src ι) :=
  (C.fan g).filter fun s => C.wt g s ≠ 0 ∧ ¬ C.Const s

def edgeBack (s t : Src ι) : Prop := ∃ g, s = .inr g ∧ t ∈ C.live g
def used (s : Src ι) := Relation.ReflTransGen C.edgeBack C.output s

@[simp] theorem mem_live {g : ℕ} {s : Src ι} :
    s ∈ C.live g ↔ s ∈ C.fan g ∧ C.wt g s ≠ 0 ∧ ¬ C.Const s := by
  simp [live]

theorem used_valid {s : Src ι} (h : C.used s) :
    ∀ g, s = .inr g → g ∈ C.gates := by
  induction h with
  | refl => exact C.outValid
  | tail _ h ih =>
    obtain ⟨j,rfl,hj⟩ := h
    rintro g rfl
    exact C.closed _ (ih j rfl) _ (C.mem_live.mp hj).1

theorem used_varies (hne : ¬ C.Const C.output) {s : Src ι} (h : C.used s) :
    ¬ C.Const s := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨_,_,g,_,hs⟩
  · exact hne
  · exact (C.mem_live.mp hs).2.2

def prune : Circuit ι where
  gates := C.gates.filter fun g => C.used (.inr g)
  output := C.output
  fan := C.live
  bias g := C.bias g + ∑ s ∈ C.fan g \ C.live g,
    C.wt g s * bit (C.eval (fun _ => false) s)
  first := C.wt
  more _ _ := []
  earlier := fun g h p => C.earlier g h (C.mem_live.mp p).1
  closed := by
    intro g hg h hh
    obtain ⟨hg,u⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨C.closed _ hg _ (C.mem_live.mp hh).1,
      Relation.ReflTransGen.tail u ⟨g,rfl,hh⟩⟩
  outValid := by
    intro h e
    exact mem_filter.mpr ⟨C.outValid _ e, e ▸ (show C.used C.output from .refl)⟩

@[simp] theorem prune_wt (g : ℕ) (s : Src ι) : C.prune.wt g s = C.wt g s := by
  simp [prune, wt]

theorem prune_eval (x : Bits ι) (s : Src ι) : C.prune.eval x s = C.eval x s := by
  cases s with
  | inl => rfl
  | inr g =>
    induction g using Nat.strong_induction_on with
    | ind g ih =>
      rw [eval_gate, eval_gate]
      apply congrArg accept
      unfold score weighted
      change C.bias g + (∑ s ∈ C.fan g \ C.live g, _) +
        (∑ s ∈ C.live g, C.prune.wt g s * bit (C.prune.eval x s)) = _
      rw [add_assoc]
      apply congrArg (C.bias g + ·)
      have sub : C.live g ⊆ C.fan g := filter_subset ..
      conv_rhs => rw [← sum_sdiff sub]
      congr 1
      · refine sum_congr rfl fun t ht => ?_
        obtain ⟨hf,hn⟩ := mem_sdiff.mp ht
        by_cases h0 : C.wt g t = 0
        · simp [h0]
        · have hc : C.Const t := by
            by_contra h
            exact hn (C.mem_live.mpr ⟨hf,h0,h⟩)
          rw [hc x]
      · refine sum_congr rfl fun t ht => ?_
        rw [prune_wt]
        cases t with
        | inl => rfl
        | inr j => rw [ih j (C.earlier _ _ (sub ht))]

@[simp] theorem prune_run (x : Bits ι) : C.prune.run x = C.run x := C.prune_eval x C.output

theorem prune_pruned (hne : ¬ C.Const C.output) : C.prune.Pruned := by
  constructor
  · intro g hg ne
    have hu : C.used (.inr g) := (mem_filter.mp hg).2
    rcases Relation.ReflTransGen.cases_tail hu with h | ⟨s,hs,j,rfl,hj⟩
    · exact (ne h.symm).elim
    · exact ⟨j, mem_filter.mpr ⟨C.used_valid hs j rfl,hs⟩, hj⟩
  · intro g hg hc
    apply C.used_varies hne (mem_filter.mp hg).2
    intro x
    rw [← C.prune_eval x, ← C.prune_eval (fun _ => false)]
    exact hc x
  · exact fun _ _ _ _ => rfl

theorem prune_nonzero {g : ℕ} {s : Src ι} (hs : s ∈ C.prune.fan g) :
    C.prune.wt g s ≠ 0 := by
  rw [prune_wt]
  exact (C.mem_live.mp hs).2.1

theorem prune_W : C.prune.W ≤ C.W :=
  C.W_mono _ (filter_subset ..) (fun _ _ => filter_subset ..)
    (fun _ _ _ _ => Nat.succ_pos _)

theorem prune_depth : C.prune.depth ≤ C.depth :=
  C.depth_mono _ (filter_subset ..) (fun _ _ => filter_subset ..)

end Circuit

theorem reach_varies {n : ℕ} (hn : 2 ≤ n) {C : Circuit (Arc n)}
    (hc : ∀ x, C.run x = reach x) : ¬ C.Const C.output := by
  intro h
  let s : Fin n := ⟨0, by omega⟩
  let t : Fin n := ⟨n-1, by omega⟩
  have hm : t.val + 1 = n := Nat.sub_add_cancel (by omega)
  have he : C.run (fun _ => true) = C.run (fun _ => false) := h _
  rw [hc, hc] at he
  have hp : reach (n := n) (fun _ => true) = true :=
    (reach_iff _ s t rfl hm).mpr (.single rfl)
  have hq := (reach_iff _ s t rfl hm).mp (he.symm.trans hp)
  rcases Relation.ReflTransGen.cases_tail hq with q | ⟨_,_,q⟩
  · have : s.val = 0 := rfl
    omega
  · contradiction

theorem output_gate {n : ℕ} (hn : 3 ≤ n) {C : Circuit (Arc n)}
    (hc : ∀ x, C.run x = reach x) :
    ∃ g ∈ C.gates, C.output = .inr g := by
  cases h : C.output with
  | inr g => exact ⟨g,C.outValid g h,rfl⟩
  | inl a =>
    let s : Fin n := ⟨0, by omega⟩
    let v : Fin n := ⟨1, by omega⟩
    let t : Fin n := ⟨n-1, by omega⟩
    have hm : t.val + 1 = n := Nat.sub_add_cancel (by omega)
    have hs : s.val = 0 := rfl
    have hv : v.val = 1 := rfl
    let x : Bits (Arc n) := fun i => decide (i ≠ a)
    have q : reach x = true := by
      apply (reach_iff _ s t hs hm).mpr
      by_cases e : (s,t) = a
      · have h1 : x (s,v) = true := by simp [x, ← e]; omega
        have h2 : x (v,t) = true := by simp [x, ← e]; omega
        exact .tail (.single (b := v) h1) h2
      · exact .single (by simp [x,e])
    have := (hc x).trans q
    simp [Circuit.run, h, x] at this

end
end BoolLift

#print axioms BoolLift.Circuit.prune_pruned
#print axioms BoolLift.Circuit.prune_nonzero
#print axioms BoolLift.Circuit.prune_run
#print axioms BoolLift.Circuit.prune_W
#print axioms BoolLift.Circuit.prune_depth
#print axioms BoolLift.reach_varies
#print axioms BoolLift.output_gate
