import Layers

namespace BoolLift.Circuit
open Finset
open scoped Classical
noncomputable section
variable {ι : Type} (C : Circuit ι)

@[simp] theorem raw_in {g : ℕ} {i : ι} :
    .inl i ∈ C.rawFan g ↔ Sum.inl i ∈ C.fan g := by simp [rawFan]

@[simp] theorem bot_in {g h : ℕ} :
    .inr h ∈ C.botFan g ↔ Sum.inr h ∈ C.fan g ∧ h ∈ C.bottom := by
  simp only [botFan, mem_filter, Sum.inr.injEq]
  exact and_congr_right fun _ =>
    ⟨fun ⟨_,ha,e⟩ => e.symm ▸ ha,fun ha => ⟨_,ha,rfl⟩⟩

theorem plain_count (hp : C.Pruned) {G : Finset ℕ} (hg : G ⊆ C.gates)
    (f : ℕ → Finset (Src ι)) (hs : ∀ g ∈ G, f g ⊆ C.fan g) :
    (∑ g ∈ G, ∑ s ∈ f g, C.cost g s) = ∑ g ∈ G, (f g).card := by
  refine sum_congr rfl fun g h => ?_
  calc
    _ = ∑ _s ∈ f g, 1 := sum_congr rfl fun s h' => by
      simp [cost, hp.merged g (hg h) s (hs g h h')]
    _ = _ := by simp

theorem B_plain (hp : C.Pruned) : C.B = ∑ g ∈ C.bottom, (C.rawFan g).card :=
  C.plain_count hp (filter_subset ..) _ (fun _ _ => filter_subset ..)

theorem M_plain (hp : C.Pruned) : C.M = ∑ g ∈ C.middle, (C.rawFan g).card :=
  C.plain_count hp (filter_subset ..) _ (fun _ _ => filter_subset ..)

theorem F_plain (hp : C.Pruned) : C.F = ∑ g ∈ C.middle, (C.botFan g).card :=
  C.plain_count hp (filter_subset ..) _ (fun _ _ => filter_subset ..)

theorem bottom_size (hp : C.Pruned) : C.bottom.card ≤ C.B := by
  rw [B_plain _ hp]
  calc
    _ = ∑ _g ∈ C.bottom, 1 := by simp
    _ ≤ _ := by
      refine sum_le_sum fun g hg => card_pos.mpr ?_
      obtain ⟨h,_,r⟩ := C.mem_bottom.mp hg
      by_contra hc
      have he : C.fan g = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        rintro ⟨i,hi⟩
        cases i with
        | inl j => exact hc ⟨_,C.raw_in.mpr hi⟩
        | inr j => exact r _ hi
      exact hp.varies g h fun x => by
        rw [eval_gate,eval_gate]
        simp [score,weighted,he]

theorem middle_size (hp : C.Pruned) (hd : C.depth ≤ 3) : C.middle.card ≤ C.F := by
  rw [F_plain _ hp]
  calc
    _ = ∑ _g ∈ C.middle, 1 := by simp
    _ ≤ _ := by
      refine sum_le_sum fun g hg => card_pos.mpr ?_
      have h := (C.mem_middle.mp hg).2.2
      unfold rawOnly at h
      push Not at h
      obtain ⟨j,hj⟩ := h
      exact ⟨_,C.bot_in.mpr ⟨hj,C.middle_input hp hd hg hj⟩⟩

end
end BoolLift.Circuit
#print axioms BoolLift.Circuit.B_plain
#print axioms BoolLift.Circuit.M_plain
#print axioms BoolLift.Circuit.F_plain
#print axioms BoolLift.Circuit.bottom_size
#print axioms BoolLift.Circuit.middle_size
