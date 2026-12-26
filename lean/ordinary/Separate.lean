import Rays
/-! Between parity disagreements the difference is multiplied by an odd
number, then divided by two. No measure on infinite words is required. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Ordinary
open ApplegateLagarias Filter Function Finset
open scoped Topology Classical

local notation "Q" => ordQ
local notation "P" => ordP

namespace Ray

def Separated (s t : Ray) (d : ℕ) : Prop :=
  ∀ z : ℤ, ¬ (2:ℤ)^d ∣ s.val z - t.val z

theorem shrink {s t : Ray} {d : ℕ} {i : ℤ} (he : s.bit i=t.bit i)
    (h : ∀ z : ℤ, ¬ (2:ℤ)^(d+1) ∣ s.val (2*z+i)-t.val (2*z+i)) :
    Separated (s.child i) (t.child i) d := by
  intro z hz
  have hh : (2:ℤ)^(d+1) ∣ (3:ℤ)^(s.bit i)*(s.val (2*z+i)-t.val (2*z+i)) := by
    rw [← child_diff _ _ _ _ he,pow_succ']
    exact mul_dvd_mul_left _ hz
  have hg : IsCoprime ((2:ℤ)^(d+1)) (3^(s.bit i)) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    rw [Int.gcd,Int.natAbs_pow,Int.natAbs_pow]
    exact Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
  exact h z (hg.dvd_of_dvd_mul_left hh)

theorem distinguish {s t : Ray} (h : s≠t) :
    ∃ i : ℤ, (i=0 ∨ i=1) ∧ s.val i≠t.val i := by
  by_contra! hn
  have h0 := hn 0 (.inl rfl)
  have h1 := hn 1 (.inr rfl)
  simp only [val,mul_one,mul_zero,add_zero,slope] at h0 h1
  have hj : s.j=t.j := (pow_right_strictMono₀ (by decide : (1:ℤ)<3)).injective (by omega)
  exact h (by cases s; cases t; congr)

theorem nonzero_pow {x : ℤ} (h : x≠0) :
    ¬ (2:ℤ)^(x.natAbs+1) ∣ x := by
  intro hd
  have ht := Nat.le_of_dvd (Int.natAbs_pos.mpr h) (Int.natAbs_dvd_natAbs.mpr hd)
  rw [Int.natAbs_pow] at ht
  change (2:ℕ)^(x.natAbs+1) ≤ x.natAbs at ht
  exact (Nat.lt_two_pow_self (n:=x.natAbs+1)).not_ge (by omega)

theorem escaping_child {s t : Ray} (hne : s≠t)
    (he : ∀ i : ℤ, i=0 ∨ i=1 → s.bit i=t.bit i) :
    ∃ d, Separated (s.child 0) (t.child 0) d ∨ Separated (s.child 1) (t.child 1) d := by
  let F (d : ℕ) := ∃ i : ℤ, (i=0 ∨ i=1) ∧ ¬(2:ℤ)^(d+1) ∣ s.val i-t.val i
  have hf : ∃ d, F d := by
    obtain ⟨i,hi,hu⟩ := distinguish hne
    exact ⟨_,i,hi,nonzero_pow (sub_ne_zero.mpr hu)⟩
  let d := Nat.find hf
  have hd (i : ℤ) (hi : i=0 ∨ i=1) : (2:ℤ)^d ∣ s.val i-t.val i := by
    by_cases hz : d=0
    · simp [hz]
    have hs : ¬F (d-1) := Nat.find_min hf (by change d-1 < d;omega)
    by_contra h
    exact hs ⟨i,hi,by rwa [Nat.sub_add_cancel (by omega : 1≤d)]⟩
  have hm : (2:ℤ)^d ∣ s.slope-t.slope := by
    have hh := dvd_sub (hd 1 (.inr rfl)) (hd 0 (.inl rfl))
    simp only [val,mul_one,mul_zero,add_zero] at hh
    rw [show s.slope-t.slope=(s.u+s.slope-(t.u+t.slope))-(s.u-t.u) by ring]
    exact hh
  obtain ⟨i,hi,hu⟩ := (show F d from Nat.find_spec hf)
  have hc : Separated (s.child i) (t.child i) d := by
    apply shrink (he i hi)
    intro z hz
    apply hu
    have h2 : (2:ℤ)^(d+1) ∣ 2*(s.slope-t.slope)*z := by
      rw [pow_succ']
      exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ hm) _
    convert dvd_sub hz h2 using 1
    unfold val;ring
  refine ⟨d,?_⟩
  rcases hi with rfl|rfl
  · exact Or.inl hc
  · exact Or.inr hc

