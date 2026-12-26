import OddLayers
import A060322

/-! The exact exponent set of OEIS A131450, using the first-difference
theorem of @ilpoli and the full-tree limit in A060322.lean. -/
namespace OMA.S_oeis_a131450
open Filter Function
open scoped Topology

private theorem map_cast (x : ℕ) : ApplegateLagarias.T (x:ℤ) = (OddLayers.T x : ℤ) := by
  simp only [ApplegateLagarias.T, Int.even_iff, OddLayers.T]
  split_ifs <;> omega

private theorem it_cast (k x : ℕ) :
    ApplegateLagarias.T^[k] (x:ℤ) = (OddLayers.T^[k] x : ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih, map_cast, iterate_succ_apply']

theorem total_eq (n : ℕ) : OddLayers.total n = A060322.a n := by
  let s := (Finset.Icc 1 (2^(n-1) : ℕ)).filter fun x =>
    OddLayers.T^[n-1] x=1 ∧ ∀ k<n-1, OddLayers.T^[k] x≠1
  have e : {z : ℤ | 1 ≤ z ∧ z ≤ 2^(n-1) ∧ ApplegateLagarias.T^[n-1] z = 1 ∧
      ∀ j < n-1, ApplegateLagarias.T^[j] z ≠ 1} = (fun u : ℕ => (u:ℤ)) '' (s : Set ℕ) := by
    ext z
    by_cases h : 0 ≤ z
    · lift z to ℕ using h
      simp [s, it_cast, and_assoc]
      intro _ _ _
      exact_mod_cast (Iff.rfl : z ≤ (2:ℕ)^(n-1) ↔ z ≤ (2:ℕ)^(n-1))
    · simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hz,_⟩
        omega
      · rintro ⟨u,_,rfl⟩
        omega
  rw [A060322.a, e, Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset]
  rfl

theorem difference (n : ℕ) (hn : 3 ≤ n) :
    A060322.a (n+1) = A060322.a n + a n := by
  simpa only [total_eq] using OddLayers.first_difference n hn

theorem normalized :
    Tendsto (fun n => (3/4:ℝ)^n * a n) atTop (𝓝 (27/128 * Collatz.Profile.profile 4)) := by
  have h := A060322.normalized
  have ht := ((h.comp (tendsto_add_atTop_nat 1)).const_mul (4/3)).sub h
  rw [show 4/3 * (81/128 * Collatz.Profile.profile 4) - 81/128 * Collatz.Profile.profile 4 =
    27/128 * Collatz.Profile.profile 4 by ring] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  change 4/3 * ((3/4:ℝ)^(n+1) * A060322.a (n+1)) - (3/4:ℝ)^n * A060322.a n = _
  rw [difference n hn, Nat.cast_add, pow_succ]
  ring

theorem main :
    Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / a n) Filter.atTop (nhds (4 / 3)) := by
  have hp := A060322.profile_pos 4 (by decide)
  have he : 27/128 * Collatz.Profile.profile 4 ≠ 0 := by positivity
  have h := ((normalized.comp (tendsto_add_atTop_nat 1)).div normalized he).const_mul (4/3)
  rw [div_self he, mul_one] at h
  apply h.congr'
  filter_upwards with n
  change 4/3 * (((3/4:ℝ)^(n+1) * a (n+1)) / ((3/4:ℝ)^n * a n)) = _
  rw [pow_succ, mul_assoc, mul_div_mul_left _ _ (show (3/4:ℝ)^n ≠ 0 by positivity)]
  ring

#print axioms OMA.S_oeis_a131450.difference
#print axioms OMA.S_oeis_a131450.normalized
#print axioms OMA.S_oeis_a131450.main
end OMA.S_oeis_a131450
