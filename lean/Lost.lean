import Address

/-! Uniform prefixes and the expected size of the missed payload. -/
namespace BoolLift.Tree
open Finset
open scoped Classical
noncomputable section
variable {l : ℕ}

theorem uniform_pref (i : Level l) :
    (Law.uniform (Leaf l)).map (fun x => pref x i) = Law.uniform (Parent i) := by
  apply Law.ext_mass
  intro p
  let j : Fin i.val → Fin l := fun u => ⟨u.val,u.isLt.trans i.isLt⟩
  have hj : Function.Injective j := fun _ _ e => Fin.ext (congrArg (fun a : Fin l => a.val) e)
  let f (k : Fin l) (b : Bool) :=
    if h : k.val < i.val then flag (b = p ⟨k.val,h⟩) else 1
  have he (u : Fin i.val) (b : Bool) : f (j u) b = flag (b = p u) := by
    simp only [f,j,dite_eq_left u.isLt]
  have he' (x : Leaf l) : flag (pref x i = p) =
      ∏ k ∈ univ.image j, f k (x k) := by
    rw [Law.flag_fun,prod_image hj.injOn]; simp only [he,pref,j]
  rw [Law.map_mass,Law.prob,Law.uniform_fun,Law.uniform_fun (Fin i.val) Bool,
    Law.pi_mass]
  simp only [he']
  rw [Law.pi_prod_on (fun _ : Fin l => Law.uniform Bool) _ f,prod_image hj.injOn]
  refine prod_congr rfl fun u _ => ?_
  exact Law.congr _ (he u)

theorem uniform_side (l : ℕ) (s : Bool) :
    (Law.uniform (Cell l)).map (fun a => side a s) = Law.uniform (Leaf l) := by
  apply Law.ext
  intro f
  rw [Law.map_E,Law.uniform_pair (Leaf l) (Leaf l),Law.pair_E]
  cases s <;> simp only [side,pick_false,pick_true,Law.const]

theorem stalled_mean (z : Duplex l) (d : Dim l) :
    (Law.uniform (Cell l)).prob (fun a => stalled z a d) =
      agree d.2 (z d) / radius d.2.val := by
  let f (p : Parent d.2) := flag (child d.2 (z d).1 p = child d.2 (z d).2 p)
  calc
    _ = ((Law.uniform (Cell l)).map (fun a => side a d.1)).E
        (fun x => f (pref x d.2)) := rfl
    _ = ((Law.uniform (Leaf l)).map (fun x => pref x d.2)).E f := by
      rw [uniform_side]; rfl
    _ = _ := by rw [uniform_pref,Law.uniform_E,parent_card]; rfl

def loss (z : Duplex l) := ((univ.filter (missed z)).card : ℝ)

theorem loss_frac (z : Duplex l) :
    loss z / cells l ≤ ∑ d : Dim l, agree d.2 (z d) / radius d.2.val := by
  let μ := Law.uniform (Cell l)
  calc
    _ = μ.prob (missed z) := by unfold μ; rw [Law.uniform,Law.uniformOn_prob,card_univ,cell_card]; rfl
    _ ≤ μ.prob (fun a => ∃ d ∈ univ, stalled z a d) := μ.prob_mono (blocked z)
    _ ≤ ∑ d, μ.prob (fun a => stalled z a d) := μ.union univ (fun d a => stalled z a d)
    _ = _ := sum_congr rfl fun d _ => stalled_mean z d

theorem loss_le (z : Duplex l) : loss z ≤ (radius l:ℝ)^2 := by
  have h := card_le_univ (univ.filter (missed z))
  rw [cell_card,cells] at h
  unfold loss
  exact_mod_cast h

theorem expected_loss (hl : Big l) (D : Suite l)
    (he : ∀ d, (D d).joint.E (agree d.2) ≤ quota d.2) :
    (joint D).E loss ≤ (radius l:ℝ)^2 / 1024 := by
  have hr : (0:ℝ) < radius l := by exact_mod_cast radius_pos l
  have hm : (0:ℝ) < cells l := by rw [cells,Nat.cast_pow]; positivity
  have hx : 0 < (l:ℝ) := zero_lt_one.trans_le hl.l_one
  have h : (joint D).E loss / cells l ≤ 1/1024 := by
    rw [← Law.div]
    refine ((joint D).mono loss_frac).trans ?_
    rw [(joint D).sum univ (fun (d : Dim l) z => agree d.2 (z d) / radius d.2.val)]
    calc
      _ ≤ ∑ _d : Dim l, 2 * toll l := by
        refine sum_le_sum fun d _ => ?_
        rw [Law.div,group_E D d (agree d.2),div_le_iff₀ (by exact_mod_cast radius_pos _)]
        exact he d
      _ = _ := by
        rw [sum_const,card_univ,dim_card,nsmul_eq_mul,toll]
        push_cast
        field_simp; ring
  have hh := (div_le_iff₀ hm).mp h
  rw [cells,Nat.cast_pow] at hh
  linarith

end
end BoolLift.Tree
#print axioms BoolLift.Tree.uniform_pref
#print axioms BoolLift.Tree.expected_loss
