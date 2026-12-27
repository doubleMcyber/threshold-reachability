import Cut

/-! Explicit paths through both copies of the branching program. -/
namespace BoolLift.Net
open BoolLift.Tree
open scoped Classical
noncomputable section
variable {l : ℕ} {hl : Big l} {d : Cell l} {S : Places l} {w : Book l}
    {X Y : Bits (Cell l)} {A : Bits (Matrix l)}

theorem left_path (ha : Wired S w A) :
    Relation.ReflTransGen (Edge hl d S X Y A) .source (.datum (Y d) false (routed w false)) := by
  let h := Y d
  let E := Edge hl d S X Y A
  let F (v : Dest l) := Relation.ReflTransGen E .source (endAt S h false v)
  have hc : Closed w false F := by
    intro t v ht he
    have ha' := (ha false t t (read w false t)).mpr ⟨rfl,rfl⟩
    exact .tail (.tail ht (Edge.left h _ _ ha')) (Edge.link (.left h _ _ _ he))
  have h0 : Relation.ReflTransGen E .source (.yin h d.1) := .single (.link (.enter h))
  have h1 : Relation.ReflTransGen E .source (.yout h d.2) := .tail h0 (.pivot h _ _ rfl)
  exact hc.complete hl (.tail h1 (.link (.beginL h)))

theorem right_path (ha : Wired S w A) (h : Bool) :
    Relation.ReflTransGen (Edge hl d S X Y A) (.datum h true (routed w true)) .sink := by
  let E := Edge hl d S X Y A
  let F (v : Dest l) := Relation.ReflTransGen E (endAt S h true v) .sink
  have hc : Closed w true F := by
    intro t v ht he
    have ha' := (ha true t t (read w true t)).mpr ⟨rfl,rfl⟩
    exact .head (Edge.link (.right h _ _ _ he)) (.head (Edge.right h _ _ ha') ht)
  exact hc.complete hl (.single (.link (.endR h)))

theorem network (hl : Big l) (d : Cell l) (X Y : Bits (Cell l)) (ha : Wired S w A) :
    Relation.ReflTransGen (Edge hl d S X Y A) .source .sink ↔ X (address w) = Y d := by
  refine ⟨sound ha,fun he => ?_⟩
  exact Relation.ReflTransGen.trans ((left_path ha).tail (.data (Y d) _ _ he)) (right_path ha _)

end
end BoolLift.Net
#print axioms BoolLift.Net.network
