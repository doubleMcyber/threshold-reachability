import Frame

/-! Transport walks through the numbering. Every actual adjacency edge
has a typed preimage, even though not all vertices need be used. -/
namespace BoolLift.Net.Frame
open BoolLift.Tree
open scoped Classical
noncomputable section
variable {l n : ℕ} (E : Frame n l) {hl : Big l} {d : Cell l} {S : Places l}
    {w : Book l} {X Y : Bits (Cell l)} {A : Bits (Matrix l)}

theorem arc_of_edge {u v : Vertex l} (h : Edge hl d S X Y A u v) :
    E.graph hl d S X Y A (E.num u,E.num v) = true := by
  simp only [graph,byte,links,E.at_num]
  exact eval_of_edge h

theorem edge_of_arc {u : Vertex l} {j : Fin n} (h : E.graph hl d S X Y A (E.num u,j) = true) :
    ∃ v, E.num v = j ∧ Edge hl d S X Y A u v := by
  cases he : E.atVertex j with
  | none => simp [graph,byte,links,E.at_num,he,Byte.eval] at h
  | some v =>
    refine ⟨v,E.of_at he,edge_of_eval ?_⟩
    simpa only [graph,byte,links,E.at_num,he] using h

theorem walk_of_path {u v : Vertex l} (p : Relation.ReflTransGen (Edge hl d S X Y A) u v) :
    Walk (E.graph hl d S X Y A) (E.num u) (E.num v) := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih (E.arc_of_edge h)

theorem path_of_walk {u v : Vertex l} (p : Walk (E.graph hl d S X Y A) (E.num u) (E.num v)) :
    Relation.ReflTransGen (Edge hl d S X Y A) u v := by
  suffices h : ∀ {j}, Walk (E.graph hl d S X Y A) (E.num u) j →
      ∃ z, E.num z = j ∧ Relation.ReflTransGen (Edge hl d S X Y A) u z by
    obtain ⟨z,hz,hp⟩ := h p
    rwa [E.num.injective hz] at hp
  intro j h
  induction h with
  | refl => exact ⟨u,rfl,.refl⟩
  | tail _ h ih =>
    obtain ⟨z,rfl,hp⟩ := ih
    obtain ⟨v,hv,he⟩ := E.edge_of_arc h
    exact ⟨v,hv,.tail hp he⟩

theorem graph_exact (hl : Big l) (d : Cell l) (X Y : Bits (Cell l)) (ha : Wired S w A) :
    reach (E.graph hl d S X Y A) = decide (X (address w) = Y d) := by
  rw [Bool.eq_iff_iff,reach_iff _ _ _ E.start E.finish,decide_eq_true_eq,
    ← network hl d X Y ha]
  exact ⟨E.path_of_walk,E.walk_of_path⟩

end
end BoolLift.Net.Frame
#print axioms BoolLift.Net.Frame.graph_exact
