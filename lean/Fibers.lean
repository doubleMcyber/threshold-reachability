import Condition

/-! Conditioning on a finite-valued observation, with arbitrary default
on labels of zero mass. -/
namespace BoolLift.Law
open Finset
open scoped Classical
noncomputable section
variable {α β γ : Type} (μ : Law α)

theorem map_mass (f : α → β) (b : β) : (μ.map f).mass b = μ.prob (fun x => f x = b) := rfl

theorem mass_le_prob [Fintype α] {p : α → Prop} {x : α} (h : p x) : μ.mass x ≤ μ.prob p :=
  μ.prob_mono fun _ e => e.symm ▸ h

theorem on_mass [Fintype α] {f g : α → ℝ} (h : ∀ x, 0 < μ.mass x → f x = g x) :
    μ.E f = μ.E g := by
  rw [μ.expand_univ,μ.expand_univ g]
  refine sum_congr rfl fun x _ => ?_
  rcases (μ.mass_nn x).eq_or_lt with hx|hx
  · simp [← hx]
  · rw [h x hx]

theorem on_mass_le [Fintype α] {f g : α → ℝ} (h : ∀ x, 0 < μ.mass x → f x ≤ g x) :
    μ.E f ≤ μ.E g := by
  rw [μ.expand_univ,μ.expand_univ g]
  refine sum_le_sum fun x _ => ?_
  rcases (μ.mass_nn x).eq_or_lt with hx|hx
  · simp [← hx]
  · exact mul_le_mul_of_nonneg_left (h x hx) hx.le

variable [Fintype α]

def fiber (f : α → β) (b : β) : Law α :=
  if h : 0 < μ.prob (fun x => f x = b) then
    (μ.given _ h).map Subtype.val
  else μ

theorem fiber_E (f : α → β) {b : β} (hb : 0 < (μ.map f).mass b) (g : α → ℝ) :
    (μ.fiber f b).E g = μ.E (fun x => flag (f x = b) * g x) / (μ.map f).mass b := by
  rw [map_mass] at hb
  rw [fiber,dite_eq_left hb]
  refine congrArg (· / (μ.map f).mass b) (μ.congr
    (f := liftEvent (fun x => f x = b) (fun x => g x.val)) ?_)
  intro x
  by_cases hx : f x = b <;> simp [liftEvent,hx]

theorem fiber_support (f : α → β) {b : β} (hb : 0 < (μ.map f).mass b)
    {x : α} (h : 0 < (μ.fiber f b).mass x) : f x = b := by
  by_contra he
  rw [mass,prob,μ.fiber_E f hb] at h
  have h0 : ∀ y, flag (f y = b) * flag (y = x) = 0 := by
    intro y
    by_cases e : y = x
    · subst y; simp [he]
    · simp [e]
  simp only [h0,μ.const,zero_div,lt_self_iff_false] at h

theorem label_pos (f : α → β) {x : α} (h : 0 < μ.mass x) : 0 < (μ.map f).mass (f x) :=
  h.trans_le (μ.mass_le_prob (p := fun y => f y = f x) rfl)

theorem disintegrate [Fintype β] (f : α → β) (g : β → α → ℝ) :
    (μ.map f).E (fun b => (μ.fiber f b).E (g b)) = μ.E (fun x => g (f x) x) := by
  rw [(μ.map f).expand_univ]
  have he (b : β) : (μ.map f).mass b * (μ.fiber f b).E (g b) =
      μ.E (fun x => flag (f x = b) * g b x) := by
    rcases ((μ.map f).mass_nn b).eq_or_lt with h|h
    · rw [← h,zero_mul,← μ.const 0]
      apply μ.on_mass
      intro x hx
      have hne : f x ≠ b := fun e => (μ.label_pos f hx).ne (e.symm ▸ h)
      rw [flag_no hne, zero_mul]
    · rw [μ.fiber_E f h, mul_div_cancel₀ _ h.ne']
  simp only [he]
  rw [← μ.sum univ (fun b x => flag (f x = b) * g b x)]
  apply μ.congr
  intro x
  rw [sum_eq_single_of_mem (f x) (mem_univ _)]
  · simp [flag]
  · exact fun _ _ h => by simp [h.symm]

theorem resample_fiber [Fintype β] (f : α → β) (g : α → ℝ) :
    μ.E (fun x => (μ.fiber f (f x)).E g) = μ.E g :=
  μ.disintegrate f (fun _ => g)

theorem fiber_uniform [Nonempty α] (f : α → β) (x : α) :
    let s := univ.filter fun y => f y = f x
    (uniform α).fiber f (f x) = uniformOn s (by exact ⟨x,by simp [s]⟩) := by
  intro s
  have hs : s.Nonempty := ⟨x,by simp [s]⟩
  change _ = uniformOn s hs
  have hx : 0 < (uniform α).mass x := by rw [uniform_mass]; positivity
  have h := (uniform α).label_pos f hx
  apply ext
  intro g
  rw [fiber_E _ f h,uniform_E,uniformOn_E s hs,map_mass,uniform,uniformOn_prob,card_univ]
  have he : (∑ y, flag (f y = f x) * g y) = ∑ y ∈ s, g y := by
    unfold s
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases e : f y = f x <;> simp [e]
  rw [he,div_div_div_cancel_right₀ (by positivity : (Fintype.card α:ℝ) ≠ 0)]

end
end BoolLift.Law
#print axioms BoolLift.Law.disintegrate
#print axioms BoolLift.Law.fiber_uniform
