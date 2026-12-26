import Results

/-! A quantitative lower bound for the limiting proportion of adjacent pairs. -/
set_option autoImplicit false
noncomputable section
namespace Ordinary
open Filter Function
open scoped Topology Classical
local notation "Q" => ordQ

theorem four_steps (n : ℕ) (z : ℤ) (h : ball n (3*z+2)) :
    adj (n+4) (8*z+4) := by
  have h1 : ball (n+1) (6*z+4) := (ball_step _ _).mpr (.inr (by
    rw [show C (6*z+4) = 3*z+2 by unfold C; split <;> omega]; exact h))
  constructor
  · apply (ball_step _ _).mpr; right
    rw [show C (8*z+4) = 4*z+2 by unfold C; split <;> omega]
    apply (ball_step _ _).mpr; right
    rw [show C (4*z+2) = 2*z+1 by unfold C; split <;> omega]
    apply (ball_step _ _).mpr; right
    rw [show C (2*z+1) = 6*z+4 by unfold C; split <;> omega]; exact h1
  · apply (ball_step _ _).mpr; right
    rw [show C (8*z+4+1) = 24*z+16 by unfold C; split <;> omega]
    apply (ball_step _ _).mpr; right
    rw [show C (24*z+16) = 12*z+8 by unfold C; split <;> omega]
    apply (ball_step _ _).mpr; right
    rw [show C (12*z+8) = 6*z+4 by unfold C; split <;> omega]; exact h1

theorem adj_injection (n : ℕ) :
    Q^4 * balls n (res 1 2) ≤ Q^(n+4) * cnt (adj (n+4)) := by
  let f := fun y : ℤ => 8*((y-2)/3)+4
  let S := {y : ℤ | ball n y ∧ res 1 2 y}
  have he (y : ℤ) (hy : y ∈ S) : y = 3*((y-2)/3)+2 := by
    have hh := hy.2
    unfold res at hh
    rw [pow_one] at hh
    omega
  have hi : Set.InjOn f S := by
    intro x hx y hy h
    unfold f at h
    have := he x hx
    have := he y hy
    omega
  have sub : f '' S ⊆ {x | adj (n+4) x} := by
    rintro _ ⟨y,hy,rfl⟩
    apply four_steps
    rw [← he y hy]; exact hy.1
  have hf : {x | adj (n+4) x}.Finite := (ball_fin _).subset fun _ h => h.1
  have h := Set.ncard_le_ncard sub hf
  rw [hi.ncard_image] at h
  unfold balls cnt
  rw [pow_add, mul_comm (Q^n) (Q^4), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (mul_nonneg (pow_nonneg ordQ_pos.le _) (pow_nonneg ordQ_pos.le _))

theorem adj_lower {m : ℝ}
    (hm : Tendsto (fun n => cnt (adj n) / cnt (ball n)) atTop (𝓝 m)) :
    Q^4/3 ≤ m := by
  obtain ⟨v,hv,_,_,hs,hc⟩ := ordinary_limits
  have hb : 0 < v/ordP := div_pos hv ordP_pos
  have ht := (hm.mul hs).comp (tendsto_add_atTop_nat 4)
  have he : Q^4 * (v/ordP/3^1) ≤ m*(v/ordP) := by
    apply le_of_tendsto_of_tendsto ((hc 1 2).const_mul (Q^4)) ht
    filter_upwards with n
    have hx : 0 < cnt (ball (n+4)) := by
      unfold cnt
      exact Nat.cast_pos.mpr (Set.ncard_pos (ball_fin _ ) |>.mpr ⟨_,top_mem _⟩)
    change Q^4 * balls n (res 1 2) ≤ cnt (adj (n+4)) / cnt (ball (n+4)) * balls (n+4) allZ
    simp only [balls, allZ, and_true]
    rw [mul_left_comm _ (Q^(n+4)), div_mul_cancel₀ _ hx.ne']
    exact adj_injection n
  apply le_of_mul_le_mul_right _ hb
  convert he using 1
  ring

#print axioms Ordinary.adj_lower
end Ordinary
