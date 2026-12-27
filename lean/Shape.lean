import MarkPrice
import WalshBound

/-! Two-sided address levels and their exact dyadic budgets. In a late
level the first half of the word is dummy. Even the unused program
states are paid for in the test count. -/
namespace BoolLift.Tree
open Finset Real
open scoped Classical
noncomputable section

abbrev Leaf (l : ℕ) := Bits (Fin l)
abbrev Cell (l : ℕ) := Leaf l × Leaf l
abbrev Level (l : ℕ) := Fin l
abbrev Dim (l : ℕ) := Bool × Level l
variable {l : ℕ}
abbrev Parent (i : Level l) := Bits (Fin i.val)

def Late (i : Level l) := l ≤ i.val + 4 * (l/32)
def width (i : Level l) := if Late i then 1 else radius (l-2*(l/32)-i.val)
abbrev Chunk (i : Level l) := Bits (Fin (width i))
abbrev Half (i : Level l) := Parent i → Chunk i
abbrev Word (i : Level l) := Half i × Half i
abbrev Book (l : ℕ) := (d : Dim l) → Word d.2
abbrev Key (i : Level l) := Parent i × Fin (width i)
abbrev Test (l : ℕ) := Σ i : Level l, Key i × Bool × Bool

theorem width_pos (i : Level l) : 0 < width i := by
  unfold width
  split
  · decide
  · exact radius_pos _

def first (i : Level l) : Fin (width i) := ⟨0,width_pos i⟩

def child (i : Level l) (w : Word i) (p : Parent i) : Bool :=
  if Late i then w.2 p (first i) else Dot.child (w.1 p) (w.2 p)

theorem child_early {i : Level l} (hi : ¬Late i) (w : Word i) (p : Parent i) :
    child i w p = Dot.child (w.1 p) (w.2 p) := by simp [child,hi]

theorem child_late {i : Level l} (hi : Late i) (w : Word i) (p : Parent i) :
    child i w p = w.2 p (first i) := by simp [child,hi]

theorem leaf_card (l : ℕ) : Fintype.card (Leaf l) = radius l := by
  simp [Leaf,Bits,radius]
theorem cell_card (l : ℕ) : Fintype.card (Cell l) = cells l := by
  rw [Fintype.card_prod,leaf_card,cells,sq]
theorem dim_card (l : ℕ) : Fintype.card (Dim l) = 2*l := by simp [Dim,Level]
theorem parent_card (i : Level l) : Fintype.card (Parent i) = radius i.val := leaf_card _

theorem late_budget {i : Level l} (hi : Late i) :
    radius l ≤ radius i.val * grain l ^ 4 := by
  rw [grain_pow,radius,radius,← pow_add]
  unfold Late at hi
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem early_width {i : Level l} (hi : ¬Late i) :
    grain l ^ 2 ≤ width i := by
  rw [grain_pow,width,ite_eq_right hi]
  unfold Late at hi
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

theorem early_budget {i : Level l} (hi : ¬Late i) :
    radius i.val * width i * grain l ^ 2 = radius l := by
  rw [grain_pow,width,ite_eq_right hi,radius,radius,radius,← pow_add,← pow_add]
  unfold Late at hi
  congr 1
  omega

theorem width_large (hl : Big l) {i : Level l} (hi : ¬Late i) :
    32*l ≤ width i := by
  have h : 32*l ≤ grain l := by
    have hh := hl.cover (show (32:ℝ) ≤ 2^100 by norm_num) (by decide : 1 ≤ 16)
    rw [pow_one] at hh
    exact_mod_cast hh
  exact h.trans ((Nat.pow_le_pow_right (grain_pos l) (by decide : 1 ≤ 2)
    |>.trans' (pow_one (grain l)).symm.le).trans (early_width hi))

theorem radius_sum (l : ℕ) : ∑ i : Fin l, radius i.val = radius l - 1 := by
  induction l with
  | zero => simp [radius]
  | succ l ih =>
    rw [Fin.sum_univ_castSucc,Fin.val_last]
    simp only [Fin.val_castSucc,ih]
    have h : radius (l+1) = radius l * 2 := pow_succ _ _
    have := radius_pos l
    omega

theorem sum_length (hl : Big l) :
    ∑ i : Level l, radius i.val * width i ≤ 2*radius l := by
  let n := radius (l - 2*(l/32))
  have hn : n * grain l ^ 2 = radius l := by
    rw [grain_pow]
    unfold n radius
    rw [← pow_add]; congr 1; omega
  have h : l ≤ grain l ^ 2 := by
    have he := hl.cover (show (1:ℝ) ≤ 2^100 by norm_num) (by decide : 1 ≤ 16)
    rw [one_mul,pow_one] at he
    have h1 : l ≤ grain l := by exact_mod_cast he
    exact h1.trans (by nlinarith [grain_pos l])
  calc
    _ ≤ ∑ i : Level l, (radius i.val + n) := by
      apply sum_le_sum
      intro i _
      by_cases hi : Late i
      · simp [width,hi]
      have he : radius i.val * width i = n := by
        apply Nat.eq_of_mul_eq_mul_right (pow_pos (grain_pos l) 2)
        rw [early_budget hi,hn]
      rw [he]; omega
    _ = radius l - 1 + l*n := by
      rw [sum_add_distrib,radius_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    _ ≤ _ := by
      have h' : l*n ≤ radius l := by rw [mul_comm,← hn]; gcongr
      omega

theorem test_card (hl : Big l) : Fintype.card (Test l) ≤ 8 * radius l := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,parent_card,← sum_mul]
  have := sum_length hl
  omega

theorem word_card (i : Level l) : Fintype.card (Word i) = 2^(2 * (radius i.val * width i)) := by
  change Fintype.card (Half i × Half i) = _
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,parent_card,Fintype.card_bool,
    Fintype.card_fin,← pow_mul,← pow_add]
  congr 1
  ring

theorem book_card (hl : Big l) : Fintype.card (Book l) ≤ 2^(8 * radius l) := by
  rw [Fintype.card_pi]
  simp only [word_card,prod_pow_eq_pow_sum]
  apply Nat.pow_le_pow_right (by decide)
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,← mul_sum]
  have := sum_length hl
  omega

end
end BoolLift.Tree
#print axioms BoolLift.Tree.test_card
#print axioms BoolLift.Tree.book_card
