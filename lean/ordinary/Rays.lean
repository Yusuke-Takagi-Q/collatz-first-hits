import Visits
/-! A cylinder as an affine map of the remaining integer.
Each odd input increases both the exponent of three and the extra time by one. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Ordinary
open ApplegateLagarias Filter Function Finset
open scoped Topology Classical

local notation "Q" => ordQ
local notation "P" => ordP


structure Ray where
  j : ℕ
  u : ℤ

namespace Ray
def slope (s : Ray) : ℤ := 3^s.j
def val (s : Ray) (z : ℤ) := s.u + s.slope*z
def bit (s : Ray) (i : ℤ) : ℕ := if Even (s.val i) then 0 else 1
def child (s : Ray) (i : ℤ) : Ray := ⟨s.j+s.bit i,T (s.val i)⟩
def live (s : Ray) (n : ℕ) (z : ℤ) := ball (n-s.j) (s.val z)
def size (s : Ray) (n : ℕ) := Q^n * cnt (s.live n)
def joint (s t : Ray) (n : ℕ) := Q^n * cnt (fun z => s.live n z ∧ t.live n z)

theorem slopos (s : Ray) : 0<s.slope := by unfold slope; positivity
theorem inj (s : Ray) : Injective s.val := by
  intro a b h
  simp only [val,add_right_inj] at h
  exact mul_left_cancel₀ s.slopos.ne' h

theorem fin (s : Ray) (n : ℕ) : {z | s.live n z}.Finite :=
  (ball_fin _).preimage s.inj.injOn

theorem size_eq (s : Ray) (n : ℕ) : size s (n+s.j) = Q^s.j * balls n (res s.j s.u) := by
  unfold size balls
  rw [pow_add,mul_comm (Q^n),mul_assoc]
  congr 2
  apply cnt_map s.val s.inj
  · intro z
    simp [live,res,val,slope]
  · rintro y ⟨_,z,hz⟩
    exact ⟨z,by unfold val slope;omega⟩

def r := Real.sqrt (Q/3)
def w (s : Ray) := r^s.j

theorem rp : 0<r := by have := ordQ_pos; unfold r; positivity
theorem rsq : r^2=Q/3 := Real.sq_sqrt (by have := ordQ_pos; positivity)
theorem rlt : r<53/100 := by nlinarith [rsq,ordQ_range.2]
theorem wp (s : Ray) : 0<s.w := pow_pos rp _
theorem qr : Q*r^2=P := by rw [rsq];rfl
theorem pair_cost : Q*(r+r) ≤ 9/10 := by
  nlinarith [rlt,ordQ_range.2,rp]
theorem wstep (s : Ray) (i : ℤ) : (s.child i).w = s.w*r^(s.bit i) := by simp [w,child,pow_add]

def Single (B : ℝ) := ∀ s : Ray, Tendsto s.size atTop (𝓝 (B*s.w^2))

theorem singles : ∃ B : ℝ, 0<B ∧ Single B := by
  obtain ⟨v,hv,_,_,_,hl⟩ := ordinary_limits
  have hp := ordP_pos
  refine ⟨v/P,by positivity,fun s => ?_⟩
  rw [← tendsto_add_atTop_iff_nat s.j]
  have ht := (hl s.j s.u).const_mul (Q^s.j)
  rw [show Q^s.j*(v/P/3^s.j)=v/P*s.w^2 by
    unfold w;rw [← pow_mul,mul_comm s.j,pow_mul,rsq,div_pow];ring] at ht
  simpa only [size_eq] using ht

theorem pair_nonneg (s t : Ray) (n : ℕ) : 0≤joint s t n :=
  mul_nonneg (pow_nonneg ordQ_pos.le _) (cnt_nonneg _)

theorem pair_le (s t : Ray) (n : ℕ) : joint s t n ≤ s.size n ∧ joint s t n ≤ t.size n := by
  unfold joint size cnt
  constructor
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (Set.ncard_le_ncard (fun _ h => h.1) (s.fin n))) (pow_nonneg ordQ_pos.le _)
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (Set.ncard_le_ncard (fun _ h => h.2) (t.fin n))) (pow_nonneg ordQ_pos.le _)

theorem pair_bound {B : ℝ} (hb : 0<B) (h : Single B) (s t : Ray) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ n in atTop, joint s t n < B*s.w*t.w + ε := by
  filter_upwards [(h s).eventually (gt_mem_nhds (lt_add_of_pos_right (B*s.w^2) he)),
    (h t).eventually (gt_mem_nhds (lt_add_of_pos_right (B*t.w^2) he))] with n hs ht
  rcases le_total s.w t.w with hst|hst
  · linarith only [hs,(pair_le s t n).1,mul_le_mul_of_nonneg_left hst (mul_pos hb s.wp).le]
  · linarith only [ht,(pair_le s t n).2,mul_le_mul_of_nonneg_left hst (mul_pos hb t.wp).le]

theorem branch (s : Ray) (i z : ℤ) :
    T (s.val (2*z+i)) = (s.child i).val z := by
  have hh : s.val (2*z+i) = s.val i + 2*(s.slope*z) := by unfold val; ring
  rw [hh]
  have ht : Even (s.val i + 2*(s.slope*z)) ↔ Even (s.val i) := by simp [Int.even_iff]
  change T _ = T (s.val i) + (3:ℤ)^(s.j+s.bit i)*z
  unfold bit T
  simp only [ht,pow_add]
  by_cases he : Even (s.val i)
  · simp only [he,ite_true,pow_zero,mul_one]
    unfold slope;omega
  · simp only [he,ite_false,pow_one]
    rw [mul_right_comm ((3:ℤ)^s.j) 3]
    unfold slope;omega

theorem live_step (s : Ray) (n : ℕ) (i z : ℤ) (hn : s.j+2≤n) :
    s.live (n+1) (2*z+i) ↔ (s.child i).live n z := by
  unfold live
  rw [← branch]
  have hh : Even (s.val (2*z+i)) ↔ Even (s.val i) := by
    rw [show s.val (2*z+i)=s.val i +2*(s.slope*z) by unfold val;ring]
    simp [Int.even_iff]
  have he : n+1-s.j = n-(s.child i).j+(if Even (s.val (2*z+i)) then 1 else 2) := by
    simp only [child,bit,hh]
    split <;> omega
  rw [he,ball_clock]
  simp only [child,bit]
  split <;> omega

theorem joint_step (s t : Ray) (n : ℕ) (hs : s.j+2≤n) (ht : t.j+2≤n) :
    joint s t (n+1) = Q*(joint (s.child 0) (t.child 0) n + joint (s.child 1) (t.child 1) n) := by
  have h0 (u : Ray) (z : ℤ) (h : u.j+2≤n) :
      u.live (n+1) (2*z) ↔ (u.child 0).live n z := by simpa using live_step u n 0 z h
  unfold joint
  rw [cnt_evenOdd ((s.fin _).subset (fun _ h => h.1))]
  simp only [h0 s _ hs,h0 t _ ht, live_step s n 1 _ hs, live_step t n 1 _ ht,pow_succ]
  ring

theorem bits (s : Ray) :
    (s.bit 0=0 ∧ s.bit 1=1) ∨ (s.bit 0=1 ∧ s.bit 1=0) := by
  have h : Odd s.slope := (show Odd (3:ℤ) from ⟨1,by decide⟩).pow
  rw [Int.odd_iff] at h
  simp only [bit,val,mul_zero,mul_one,add_zero,Int.even_iff]
  split_ifs <;> omega

theorem keep (s : Ray) (i : ℤ) :
    2*(s.child i).u = (3:ℤ)^(s.bit i)*s.val i + s.bit i := by
  simp only [child,bit,T,Int.even_iff]
  split <;> norm_num <;> omega

theorem child_diff (s t : Ray) (i z : ℤ) (he : s.bit i=t.bit i) :
    2*((s.child i).val z - (t.child i).val z) =
      (3:ℤ)^(s.bit i)*(s.val (2*z+i)-t.val (2*z+i)) := by
  have hu (u : Ray) : 2*(u.child i).val z =
      (3:ℤ)^(u.bit i)*u.val (2*z+i) + u.bit i := by
    rw [val,mul_add,keep]
    simp only [val,slope,child,pow_add]
    ring
  rw [mul_sub,hu,hu,he]; ring
