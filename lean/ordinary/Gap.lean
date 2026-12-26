import OEIS
import Oscillation

/-! Gap counts, including removal of the final run, for OEIS A391769. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Ordinary
open ApplegateLagarias Filter Function Finset
open scoped Topology Classical

local notation "Q" => ordQ
local notation "P" => ordP

open OMA.S_oeis_a391769

theorem top_mem (n : ℕ) : ball n (2^n) := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ n ih =>
    rw [pow_succ',ball_step]
    exact .inr (by simpa [C] using ih)

theorem top_le (n : ℕ) (x : ℤ) (h : ball n x) : x ≤ 2^n := by
  induction n generalizing x with
  | zero => simp [ball] at h; simp [h]
  | succ n ih =>
    rw [pow_succ']
    rcases (ball_step n x).mp h with h1|h1
    · have := ball_pos (top_mem n)
      omega
    have hu := ih _ h1
    unfold C at hu
    have := ball_pos (top_mem n)
    split at hu <;> omega

def gap (n : ℕ) (x : ℤ) := ball n x ∧ ¬ball n (x+1) ∧ x < 2^n

theorem gap_cnt (n : ℕ) : cnt (gap n) = (gapCount n:ℝ) := by
  unfold gapCount
  apply cnt_nat (fun _ h => ball_pos h.1)
  intro x
  have e : (x:ℤ) < 2^n ↔ ∃ y : ℕ, x<y ∧ reachesOne n y := by
    constructor
    · intro hx
      refine ⟨2^n,by exact_mod_cast hx,(ball_nat _ _).mp ?_⟩
      simpa using top_mem n
    · rintro ⟨y,hy,hb⟩
      exact lt_of_lt_of_le (by exact_mod_cast hy : (x:ℤ)<y)
        (top_le _ _ ((ball_nat _ _).mpr hb))
  simp only [gap,ball_nat,← Nat.cast_one (R:=ℤ),← Nat.cast_add,e]

def adj (n : ℕ) (y : ℤ) := ball n y ∧ ball n (y+1)

theorem split_ball (n : ℕ) :
    cnt (ball n) = cnt (adj n) + (gapCount n:ℝ) + 1 := by
  let top : ℤ → Prop := fun y => y=2^n
  have ht : {y | top y}.Finite := Set.finite_singleton _
  have ht' : cnt top = 1 := by simp [cnt,top]
  have he : ball n = fun y => (adj n y ∨ gap n y) ∨ top y := by
    funext y; apply propext
    constructor
    · intro h
      have hu := top_le n y h
      rcases hu.eq_or_lt with h'|h'
      · exact .inr h'
      by_cases hc : ball n (y+1)
      · exact .inl (.inl ⟨h,hc⟩)
      exact .inl (.inr ⟨h,hc,h'⟩)
    · rintro ((h|h)|h)
      · exact h.1
      · exact h.1
      · change y=2^n at h; rw [h]; exact top_mem n
  have ha : {y | adj n y}.Finite := (ball_fin _).subset fun _ h => h.1
  have hg : {y | gap n y}.Finite := (ball_fin _).subset fun _ h => h.1
  have hd : ∀ y, (adj n y ∨ gap n y) → top y → False := by
    intro y h ht
    change y=2^n at ht
    rcases h with h|h
    · have := top_le _ _ h.2; omega
    · exact h.2.2.ne ht
  have hu : {y | adj n y ∨ gap n y}.Finite := ha.union hg
  rw [he,cnt_sum hu ht hd,cnt_sum ha hg (fun _ a g => g.2.1 a.2),ht',gap_cnt]

def leftRay : Ray := ⟨0,0⟩
def rightRay : Ray := ⟨0,1⟩

theorem left_eq (n : ℕ) : leftRay.size n = Q^n * cnt (ball n) := by
  unfold Ray.size
  congr 1
  apply cnt_congr
  intro y
  simp [Ray.live,leftRay,Ray.val,Ray.slope]

theorem adj_eq (n : ℕ) : Ray.joint leftRay rightRay n = Q^n * cnt (adj n) := by
  unfold Ray.joint
  congr 1
  apply cnt_congr
  intro y
  simp [Ray.live,leftRay,rightRay,Ray.val,Ray.slope,adj,add_comm (1:ℤ)]

theorem adj_bound {B a : ℝ} (h : Ray.Single B)
    (ha : Tendsto (Ray.joint leftRay rightRay) atTop (𝓝 a)) : a ≤ 2*P*B := by
  have ht := ((h (rightRay.child 0)).add (h (leftRay.child 1))).const_mul Q
  have hz : a ≤ Q * (B*(rightRay.child 0).w^2 + B*(leftRay.child 1).w^2) := by
    apply le_of_tendsto_of_tendsto (ha.comp (tendsto_add_atTop_nat 1)) ht
    filter_upwards [eventually_ge_atTop 2] with n hn
    change Ray.joint leftRay rightRay (n+1) ≤ _
    rw [Ray.joint_step _ _ n hn hn]
    exact mul_le_mul_of_nonneg_left (add_le_add (Ray.pair_le _ _ _).2
      (Ray.pair_le _ _ _).1) ordQ_pos.le
  have h1 : (rightRay.child 0).w=Ray.r := by
    change Ray.r^(0+(if Even (1:ℤ) then 0 else 1 : ℕ))=_
    norm_num
  have h2 : (leftRay.child 1).w=Ray.r := by
    change Ray.r^(0+(if Even (1:ℤ) then 0 else 1 : ℕ))=_
    norm_num
  rw [h1,h2] at hz
  linarith only [hz,congrArg (fun u => 2*B*u) Ray.qr]

theorem gap_limit : ∃ g : ℝ, 0<g ∧
    Tendsto (fun n => Q^n * (gapCount n:ℝ)) atTop (𝓝 g) := by
  obtain ⟨B,hB,h⟩ := Ray.singles
  obtain ⟨a,ha⟩ := Ray.joint_limit leftRay rightRay
  have hab := adj_bound h ha
  have hpos : 0<B-a := by nlinarith [ordP_le]
  have ht := h leftRay
  rw [show leftRay.w=1 by simp [Ray.w,leftRay],one_pow,mul_one] at ht
  have hh := (ht.sub ha).sub (tendsto_pow_atTop_nhds_zero_of_lt_one ordQ_pos.le qlt)
  rw [sub_zero] at hh
  refine ⟨B-a,hpos,hh.congr' ?_⟩
  filter_upwards with n
  rw [left_eq,adj_eq,split_ball]
  ring

end Ordinary

namespace OMA.S_oeis_a391769

theorem main :
    Filter.Tendsto (fun n : ℕ => (gapCount (n + 1) : ℝ) / gapCount n)
      Filter.atTop (nhds ((3 + Real.sqrt 21) / 6)) := by
  obtain ⟨_,hp,h⟩ := Ordinary.gap_limit
  exact Ordinary.ratio hp h

end OMA.S_oeis_a391769

#print axioms Ordinary.root_limit
#print axioms Ordinary.ordinary_limits
#print axioms Ordinary.both_limits
#print axioms Ordinary.Ray.joint_limit
#print axioms Ordinary.gap_limit
#print axioms OMA.S_oeis_a391769.main
