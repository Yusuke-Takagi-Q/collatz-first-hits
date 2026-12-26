import Positive

/-! A first-order contraction and the limit at the prescribed root. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Ordinary
open ApplegateLagarias Filter Function Finset
open scoped Topology Classical

local notation "Q" => ordQ
local notation "P" => ordP

open Collatz.Profile

theorem contract {u : ℕ → ℝ} {r a : ℝ} (hr : |r|<1)
    (h : Tendsto (fun n => u (n+1)-r*u n) atTop (𝓝 (a-r*a))) :
    Tendsto u atTop (𝓝 a) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h ((1-|r|)*(ε/2)) (by
    exact mul_pos (sub_pos.mpr hr) (half_pos he))
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg r) hr
  have hs := ht.mul_const |u N-a|
  rw [zero_mul] at hs
  have hb (i : ℕ) : |u (N+i)-a| ≤ ε/2+|r|^i*|u N-a| := by
    induction i with
    | zero => simp; positivity
    | succ i ih =>
      have hv := hN (N+i) (by omega)
      rw [Real.dist_eq] at hv
      have hu := mul_le_mul_of_nonneg_left ih (abs_nonneg r)
      rw [← abs_mul] at hu
      rw [Nat.add_succ,pow_succ]
      have hh := abs_le.mp hu
      have hh' := abs_lt.mp hv
      apply abs_le.mpr
      constructor <;> linarith
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hs.eventually (gt_mem_nhds (half_pos he)))
  refine ⟨N+M,fun n hn => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show N≤n by omega)
  rw [Real.dist_eq]
  linarith [hb i, hM i (by omega)]

theorem root_limit : ∃ v : ℝ, 0<v ∧ Tendsto (fun k => Z k 4) atTop (𝓝 v) := by
  obtain ⟨s,hs,h⟩ := at_four
  have := ordP_pos
  refine ⟨s/(1+P),by positivity,contract (r:= -P) ?_ ?_⟩
  · rw [abs_neg,abs_of_pos ordP_pos]; exact plt
  · rw [show s/(1+P)- -P*(s/(1+P))=s by field_simp; ring]
    simpa only [W, neg_mul,sub_neg_eq_add] using h

theorem class_limit {v : ℝ} (h : Tendsto (fun k => Z k 4) atTop (𝓝 v)) (d : ℕ) (a : ℤ) :
    Tendsto (fun k => mass k 4 (res d a)) atTop (𝓝 (v/3^d)) := by
  obtain ⟨B,c,_,hc,hh⟩ := diag_bias d
  have ht := (rate_zero hc).const_mul B
  rw [mul_zero] at ht
  have hz : Tendsto (fun k => (3:ℝ)^d * mass k 4 (res d a)) atTop (𝓝 v) := by
    have hl := h.sub ht
    have hu := h.add ht
    rw [sub_zero] at hl
    rw [add_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    · intro k; dsimp; linarith [(abs_le.mp (hh k 4 a)).1]
    · intro k; dsimp; linarith [(abs_le.mp (hh k 4 a)).2]
  simpa using hz.div_const ((3:ℝ)^d)

theorem ratio {u : ℕ → ℝ} {a : ℝ} (ha : 0<a)
    (h : Tendsto (fun n => Q^n * u n) atTop (𝓝 a)) :
    Tendsto (fun n => u (n+1) / u n) atTop (𝓝 ((3+Real.sqrt 21)/6)) := by
  have hq := ordQ_pos
  have he : (3+Real.sqrt 21)/6 * Q = 1 := by
    unfold ordQ
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)]
  have ht := ((h.comp (tendsto_add_atTop_nat 1)).div h ha.ne').const_mul ((3+Real.sqrt 21)/6)
  rw [div_self ha.ne',mul_one] at ht
  apply ht.congr'
  filter_upwards with n
  change (3+Real.sqrt 21)/6 * ((Q^(n+1) * u (n+1)) / (Q^n * u n)) = _
  rw [pow_succ,mul_assoc,mul_div_mul_left _ _ (show Q^n ≠ 0 by positivity),
      ← mul_div_assoc,← mul_assoc,he,one_mul]

