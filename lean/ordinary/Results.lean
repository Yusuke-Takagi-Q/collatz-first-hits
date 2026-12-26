import Gap

/-!
# Ordinary Collatz time

See OEIS.lean for the definitions of step, firstVisit, A005186,
A176866, reachesOne and gapCount. A single normalization works for
the three sequences. The conclusions have no hypotheses.
-/
set_option autoImplicit false
noncomputable section
namespace OEIS
open OMA.S_oeis_a391769 Filter
open scoped Topology

theorem normalized :
    ∃ c g : ℝ, 0 < c ∧ 0 < g ∧
      Tendsto (fun n : ℕ => ((Real.sqrt 21 - 3)/2)^n * A005186 n) atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ => ((Real.sqrt 21 - 3)/2)^n * A176866 n) atTop
        (𝓝 ((5 - Real.sqrt 21)/2 * c)) ∧
      Tendsto (fun n : ℕ => ((Real.sqrt 21 - 3)/2)^n * gapCount n) atTop (𝓝 g) := by
  obtain ⟨c,hc,hf,ho⟩ := Ordinary.both_limits
  obtain ⟨g,hg,hl⟩ := Ordinary.gap_limit
  have he : (5 - Real.sqrt 21)/2 = ordP := by
    have h := ord_add
    unfold ordQ at h
    linarith
  rw [he]
  exact ⟨c,g,hc,hg,hf,ho,hl⟩

theorem ratios :
    Tendsto (fun n : ℕ => (A005186 (n+1) : ℝ) / A005186 n) atTop (𝓝 ((3 + Real.sqrt 21)/6)) ∧
    Tendsto (fun n : ℕ => (A176866 (n+1) : ℝ) / A176866 n) atTop (𝓝 ((3 + Real.sqrt 21)/6)) ∧
    Tendsto (fun n : ℕ => (gapCount (n+1) : ℝ) / gapCount n) atTop (𝓝 ((3 + Real.sqrt 21)/6)) :=
  ⟨A005186_ratio, A176866_ratio, OMA.S_oeis_a391769.main⟩

open Ordinary
local notation "Q" => ordQ
local notation "P" => ordP

/-- Identification of the three constants in terms of the root mass and
the limiting proportion of consecutive pairs in the ordinary ball. -/
theorem constants :
    ∃ V m : ℝ, 0<V ∧ 0≤m ∧ m≤2*P ∧ 2*P<1 ∧
      Tendsto (fun k => Z k 4) atTop (𝓝 V) ∧
      Tendsto (fun n => cnt (adj n) / cnt (ball n)) atTop (𝓝 m) ∧
      Tendsto (fun n => Q^n * (A005186 n:ℝ)) atTop (𝓝 (Q^2*V)) ∧
      Tendsto (fun n => Q^n * (A176866 n:ℝ)) atTop (𝓝 (P*(Q^2*V))) ∧
      Tendsto (fun n => Q^n * (gapCount n:ℝ)) atTop (𝓝 ((1-m)*(Q^2*V)/P)) := by
  obtain ⟨V,hV,hz⟩ := root_limit
  obtain ⟨v,_,hf,ho,hs,_⟩ := ordinary_limits
  have ev : v=Q^2*V := tendsto_nhds_unique (hf.comp (tendsto_add_atTop_nat 2))
    (by simpa only [Function.comp_def,rows_eq,Z] using hz.const_mul (Q^2))
  subst v
  obtain ⟨B,hB,h⟩ := Ray.singles
  obtain ⟨a,ha⟩ := Ray.joint_limit leftRay rightRay
  have hab := adj_bound h ha
  have ht := h leftRay
  rw [show leftRay.w=1 by simp [Ray.w,leftRay],one_pow,mul_one] at ht
  have he : B=Q^2*V/P := tendsto_nhds_unique ht (by
    apply hs.congr'
    filter_upwards with n
    simp [left_eq,balls,allZ])
  have h0 := ge_of_tendsto ha (Eventually.of_forall (Ray.pair_nonneg leftRay rightRay))
  refine ⟨V,a/B,hV,div_nonneg h0 hB.le,(div_le_iff₀ hB).mpr hab,by linarith [ordP_le],
    hz,?_,by simpa only [row_full] using hf,by simpa only [row_odd] using ho,?_⟩
  · apply (ha.div ht hB.ne').congr'
    filter_upwards with n
    rw [Pi.div_apply,adj_eq,left_eq,mul_div_mul_left _ _ (pow_ne_zero _ ordQ_pos.ne')]
  · have hh := (ht.sub ha).sub (tendsto_pow_atTop_nhds_zero_of_lt_one ordQ_pos.le qlt)
    rw [sub_zero] at hh
    rw [mul_div_assoc,← he,show (1-a/B)*B=B-a by field_simp]
    apply hh.congr'
    filter_upwards with n
    rw [left_eq,adj_eq,split_ball]
    ring

#print axioms OEIS.constants
#print axioms OEIS.normalized
#print axioms OEIS.ratios
end OEIS
