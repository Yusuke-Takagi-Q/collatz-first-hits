import Slices
/-! Lift the comparison one trit at a time, before summing over the clock. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Ordinary
open ApplegateLagarias Filter Function Finset
open scoped Topology Classical

local notation "Q" => ordQ
local notation "P" => ordP

open Collatz.Profile

theorem Te (z : ℤ) : T (2*z) = z := by simp [T]
theorem To (z : ℤ) : T (2*z+1) = 3*z+2 := by
  simp only [T,Int.even_iff]
  split <;> omega

theorem ce (h k : ℕ) (x z : ℤ) : cell (h+1) (k+1) x (2*z) ↔ cell h k x z := by
  simp [cell,iterate_succ_apply,cost_first,Te]

theorem co (h k : ℕ) (x z : ℤ) : cell (h+1) (k+2) x (2*z+1) ↔ cell h k x (3*z+2) := by
  have he : ¬ Even (2*z+1) := by rw [Int.even_iff]; omega
  simp only [cell,iterate_succ_apply,cost_first,To,he,ite_false,Nat.add_right_cancel_iff]

theorem splitA (h k : ℕ) (x : ℤ) (S U V : ℤ → Prop)
    (e : ∀ z, S (2*z) ↔ U z) (o : ∀ z, S (2*z+1) ↔ V (3*z+2))
    (v : ∀ y, V y → y%3=2) :
    A (h+1) (k+2) x S = Q*A h (k+1) x U + Q^2*A h k x V := by
  have hf : {y | cell (h+1) (k+2) x y ∧ S y}.Finite :=
    (cell_fin _ _ _).subset (fun _ h => h.1)
  have ho : cnt (fun z => cell (h+1) (k+2) x (2*z+1) ∧ S (2*z+1)) =
      cnt (fun y => cell h k x y ∧ V y) := by
    apply cnt_map (fun z => 3*z+2) (by intro a b he; dsimp at he; omega)
    · intro z; simp only [co,o]
    · intro y hy; have := v y hy.2; exact ⟨y/3,by omega⟩
  unfold A
  rw [cnt_evenOdd hf,ho,pow_succ Q (k+1),pow_succ]
  simp only [ce h (k+1), e]
  ring

theorem stepA (h k : ℕ) (x : ℤ) :
    A (h+1) (k+2) x allZ = Q*A h (k+1) x allZ + Q^2*A h k x (res 1 2) :=
  splitA _ _ _ _ _ _ (fun _ => Iff.rfl)
    (fun z => by simp [allZ,res])
    (fun y hy => by simp only [res,pow_one] at hy; omega)

theorem cut_two (d : ℕ) (z : ℤ) : (3:ℤ)^d ∣ 2*z ↔ (3:ℤ)^d ∣ z := by
  obtain ⟨b,hb⟩ := (show Odd (3:ℤ) from ⟨1,by decide⟩).pow (n:=d)
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨z-b*t,?_⟩
    linear_combination -b*ht - z*hb
  · exact fun h => dvd_mul_of_dvd_right h _

theorem liftA (h k d : ℕ) (x : ℤ) :
    ∃ a, A (h+1) (k+2) x (res d 1) =
      Q*A h (k+1) x (res d a) + Q^2*A h k x (res (d+1) 2) := by
  obtain ⟨b,hb⟩ := (show Odd (3:ℤ) from ⟨1,by decide⟩).pow (n:=d)
  refine ⟨b+1,splitA _ _ _ _ _ _ ?_ ?_ ?_⟩
  · intro z
    unfold res
    rw [show 2*z-1=2*(z-(b+1))+3^d by omega,dvd_add_self_right,cut_two]
  · intro z
    unfold res
    rw [add_sub_cancel_right,add_sub_cancel_right,pow_succ',cut_two,
      mul_dvd_mul_iff_left (by decide : (3:ℤ)≠0)]
  · intro y hy
    have ht : (3:ℤ) ∣ y-2 := dvd_trans (dvd_pow_self _ (by omega : d+1≠0)) hy
    omega

def Bias (d : ℕ) (K c : ℝ) : Prop :=
  ∀ h k x a, |(3:ℝ)^d * A h k x (res d a) - A h k x allZ| ≤ K * rate c h

theorem first_bias : ∃ K c : ℝ, 0<K ∧ 0<c ∧ Bias 1 K c := by
  obtain ⟨K,c,hK,hc,H⟩ := comparison
  refine ⟨3*K,c,by positivity,hc,?_⟩
  intro h k x a
  obtain ⟨z,e,f⟩ := error_shift h k 1 x a 0
  rw [e,f,pow_one]
  by_cases hh : k<h
  · rw [empty_A (.inl hh), empty_A (.inl hh),mul_zero,sub_self,abs_zero]
    exact mul_nonneg (by positivity) (rate_pos _ _).le
  have eq (S : ℤ → Prop) : A h k z S = Q^k * (tally S h (k-h) z:ℝ) := by
    unfold A cnt tally
    congr 3
    ext y
    simp only [Set.mem_ofPred_eq,cell,cost,and_assoc]
    rw [show h + oddCount h y = k ↔ oddCount h y = k - h by omega]
  rw [eq,eq,show res 1 0 = (fun y => 3 ∣ y) by funext y; simp [res]]
  have ht := H h (k-h) z
  rw [Nat.add_sub_of_le (by omega : h ≤ k)] at ht
  change |Q^k * ((tally _ h _ z:ℝ) - (tally allZ h _ z:ℝ)/3)| ≤ K * rate c h at ht
  rw [abs_le] at ht ⊢
  constructor <;> linarith

theorem bias_next {L K c : ℝ} (l : Bias 1 L c) (hK : 0<K) (hc : 0<c)
    (d : ℕ) (b : Bias d K c) : Bias (d+1) (L+12*K) c := by
  intro h k x a
  obtain ⟨z,e,f⟩ := error_shift h k (d+1) x a 2
  obtain ⟨r,hr⟩ := liftA h k d z
  rw [e,f,pow_succ]
  have h1 := l h k z 2
  rw [pow_one] at h1
  have h2 := b (h+1) (k+2) z 1
  rw [hr,stepA] at h2
  have h3 := b h (k+1) z r
  have est : |(3:ℝ)^d*(Q*A h (k+1) z (res d r)+Q^2*A h k z (res (d+1) 2))-
      (Q*A h (k+1) z allZ+Q^2*A h k z (res 1 2))| ≤ K*rate c h :=
    h2.trans (mul_le_mul_of_nonneg_left (rate_mono hc (by omega)) hK.le)
  have hh := abs_le.mp est
  have hf := abs_le.mp h3
  have hg := abs_le.mp h1
  have hq := ordQ_pos
  have hsum : 3*(1+Q) ≤ 12*Q^2 := by nlinarith [ordQ_range.1]
  have ht := mul_le_mul_of_nonneg_right hsum (mul_nonneg hK.le (rate_pos c h).le)
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hq)
    linarith only [ht,hh.1,mul_le_mul_of_nonneg_left hf.2 hq.le,
      mul_le_mul_of_nonneg_left hg.1 (sq_nonneg Q)]
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hq)
    linarith only [ht,hh.2,mul_le_mul_of_nonneg_left hf.1 hq.le,
      mul_le_mul_of_nonneg_left hg.2 (sq_nonneg Q)]

theorem bias (d : ℕ) : ∃ K c : ℝ, 0<K ∧ 0<c ∧ Bias d K c := by
  obtain ⟨L,c,hL,hc,hl⟩ := first_bias
  suffices hh : ∀ i, ∃ K : ℝ, 0<K ∧ Bias i K c by
    obtain ⟨K,hK,h⟩ := hh d
    exact ⟨K,c,hK,hc,h⟩
  intro i
  induction i with
  | zero =>
    refine ⟨L,hL,?_⟩
    intro h k x a
    rw [show res 0 a = allZ by funext y; simp [res,allZ],pow_zero,one_mul,sub_self,abs_zero]
    exact mul_nonneg hL.le (rate_pos _ _).le
  | succ i hi =>
    obtain ⟨K,hK,b⟩ := hi
    exact ⟨L+12*K,by positivity,bias_next hl hK hc i b⟩
