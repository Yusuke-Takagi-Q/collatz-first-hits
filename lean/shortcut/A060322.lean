import Profile.Limit

/-!
# OEIS A060322, full first-hit counts

Use the marked package of B. Bobčík at db25ce5e602e91eae0480e6595f6dee304c51d9a.
The analytic inputs are its uniform profile and its one-success comparison.
See Bobčík, Theorem 1.1, the pruning estimate in endpoints.tex and
'Removing returns to 1' in limits.tex for the pruned first-hit shift and ratio.
The underlying inverse-tree estimates are due to singletaps.
-/
set_option autoImplicit false
noncomputable section
namespace A060322
open ApplegateLagarias Collatz.Profile Filter Function
open scoped Topology Classical

/-- The OEIS offset counts 1 at index 1. The argument 0 is unused. -/
def a (m : ℕ) : ℕ :=
  {z : ℤ | 1 ≤ z ∧ z ≤ 2^(m-1) ∧ T^[m-1] z = 1 ∧
    ∀ j < m-1, T^[j] z ≠ 1}.ncard

private lemma stays (n : ℕ) : T^[n] 1 = 1 ∨ T^[n] 1 = 2 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    rcases ih with h | h
    · rw [h]; exact Or.inr (by decide)
    · rw [h]; exact Or.inl (by decide)

private lemma positive_start (n : ℕ) (z : ℤ) (h : 0 < T^[n] z) : 0 < z := by
  induction n generalizing z with
  | zero => exact h
  | succ n ih =>
    rw [iterate_succ_apply] at h
    have hh := ih (T z) h
    unfold T at hh
    split at hh <;> omega

/-- Earlier visits remove exactly the alternative predecessor 1 of 2. -/
theorem shift (n : ℕ) : a (n+3) = count n 4 := by
  unfold a count
  rw [show n+3-1 = n+2 by omega]
  apply congrArg Set.ncard
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, _, h, hf⟩
    have hne := hf n (by omega)
    rw [iterate_succ_apply', iterate_succ_apply'] at h
    have pre1 (y : ℤ) (hy : T y = 1) : y = 2 := by
      simp only [T, Int.even_iff] at hy
      split at hy <;> omega
    have ht := pre1 _ h
    simp only [T, Int.even_iff] at ht
    split at ht <;> omega
  · intro h
    have he : T^[n+2] z = 1 := by
      rw [Nat.add_comm, iterate_add_apply, h]
      decide
    have hp := positive_start (n+2) z (by rw [he]; decide)
    have hb := Ternary.IntegerTree.bound (n+2) z
    rw [← step_eq, he, abs_one, mul_one, abs_of_pos hp] at hb
    refine ⟨hp, hb, he, ?_⟩
    intro j hj hj1
    by_cases hle : j ≤ n
    · have hs := stays (n-j)
      rw [← hj1, ← iterate_add_apply, Nat.sub_add_cancel hle, h] at hs
      omega
    · rw [show j = n+1 by omega, iterate_succ_apply', h] at hj1
      exact (by decide : T 4 ≠ 1) hj1

/-- Count actual integer starts satisfying a test on the leaf. -/
def tally (S : ℤ → Prop) (n : ℕ) (x : ℤ) :=
  {y : ℤ | T^[n] y = x ∧ S y}.ncard

private lemma step_tally (S : ℤ → Prop) (n : ℕ) (x : ℤ) :
    tally S (n+1) x = tally S n (2*x) +
      if 3 ∣ 2*x-1 then tally S n ((2*x-1)/3) else 0 := by
  have inv (y : ℤ) : T y = x ↔ y = 2*x ∨ (3 ∣ 2*x-1 ∧ y = (2*x-1)/3) := by
    simp only [T, Int.even_iff]
    split <;> omega
  have hf (t : ℤ) : {y : ℤ | T^[n] y = t ∧ S y}.Finite :=
    (ApplegateLagarias.finite n t).1.subset (fun _ hy => hy.1)
  unfold tally
  split
  next hx =>
    have hd : Disjoint {y : ℤ | T^[n] y = 2*x ∧ S y}
        {y : ℤ | T^[n] y = (2*x-1)/3 ∧ S y} := by
      apply Set.disjoint_left.mpr
      rintro y ⟨h, _⟩ ⟨h', _⟩
      omega
    rw [← Set.ncard_union_eq hd (hf _) (hf _)]
    apply congrArg Set.ncard
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union, iterate_succ_apply', inv, hx, true_and,
      or_and_right]
  next hx =>
    simp only [iterate_succ_apply', inv, hx, false_and, or_false, add_zero]

/-- Every successful inverse word has weight q^n, and there is only
one such word for each starting label at this depth. -/
theorem paths_tally (S : ℤ → Prop) (n : ℕ) (x : ℤ) :
    paths n x (fun _ y => if S y then 1 else 0) = q^n * (tally S n x : ℝ) := by
  induction n generalizing x with
  | zero =>
    by_cases hs : S x
    · have e : {y : ℤ | T^[0] y = x ∧ S y} = {x} := by
        ext y
        simp only [Set.mem_ofPred_eq, iterate_zero_apply, Set.mem_singleton_iff]
        exact and_iff_left_of_imp (fun h => h.symm ▸ hs)
      unfold tally
      rw [e]
      simp [paths, hs]
    · have e : {y : ℤ | T^[0] y = x ∧ S y} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, iterate_zero_apply, Set.mem_empty_iff_false]
        exact iff_false_intro (fun h => hs (h.1 ▸ h.2))
      unfold tally
      rw [e]
      simp [paths, hs]
  | succ n ih =>
    rw [paths, ih, ih, step_tally, pow_succ]
    split <;> push_cast <;> ring

def mass (n : ℕ) (x : ℤ) : ℝ := q^n * (count n x : ℝ)

theorem mass_paths (n : ℕ) (x : ℤ) : mass n x = paths n x (fun _ _ => 1) := by
  simpa [mass, tally, count] using (paths_tally (fun _ => True) n x).symm

/-- Uniform comparison between the two level masses at every depth. -/
theorem comparison :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ n x,
      |total n x - 2/3 * mass n x| ≤ K * rate c n := by
  obtain ⟨B,c,hB,hc,hb⟩ := blocks Collatz.Marked.block_settings
  have hd : 0 < (2:ℕ)^60 := by positivity
  have he : Even ((2:ℕ)^60) := even_iff_two_dvd.mpr (dvd_pow_self _ (by decide))
  obtain ⟨K,hK,h⟩ := (prune_small hd he hB hc hb).all_depths hd hc
  refine ⟨K, c/2, hK, by positivity, ?_⟩
  intro n x
  have ht := h n x (fun _ => 1) (by intro i; norm_num)
  rw [← prune_identity n x (fun _ => 1)] at ht
  rw [mass_paths]
  unfold allHist at ht
  rw [full_paths] at ht
  exact ht

private lemma rate_le {c d : ℝ} (h : c ≤ d) (n : ℕ) : rate d n ≤ rate c n := by
  unfold rate
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _))

/-- Uniform asymptotic for the full tree, in additive Haar normalization. -/
theorem full_bound :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ n x,
      |mass n x - 3/2 * profile x| ≤ K * rate c n := by
  obtain ⟨A,d,hA,hd,h⟩ := comparison
  obtain ⟨B,e,hB,he,_,g⟩ := uniform_total
  refine ⟨3/2*(A+B), min d e, by positivity, lt_min hd he, ?_⟩
  intro n x
  have ha := abs_le.mp ((h n x).trans
    (mul_le_mul_of_nonneg_left (rate_le (min_le_left d e) n) hA.le))
  have hb := abs_le.mp ((g n x).trans
    (mul_le_mul_of_nonneg_left (rate_le (min_le_right d e) n) hB.le))
  exact abs_le.mpr (by constructor <;> linarith)

theorem full_limit (x : ℤ) :
    Tendsto (fun n => mass n x) atTop (𝓝 (3/2 * profile x)) := by
  obtain ⟨K,c,_,hc,h⟩ := full_bound
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := (rate_zero hc).const_mul K
  rw [mul_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => norm_nonneg _) (fun n => by simpa only [Real.norm_eq_abs] using h n x)

theorem profile_pos (x : ℤ) (hx : ¬3 ∣ x) : 0 < profile x := by
  obtain ⟨_,_,ha,_,h⟩ := profile_bounds
  exact ha.trans_le (h x hx).1

theorem full_ratio (x : ℤ) (hx : ¬3 ∣ x) :
    Tendsto (fun n => (count (n+1) x : ℝ) / count n x) atTop (𝓝 (4/3:ℝ)) := by
  have hp : 3/2 * profile x ≠ 0 := by have := profile_pos x hx; positivity
  have h := full_limit x
  have ht := ((h.comp (tendsto_add_atTop_nat 1)).div h hp).const_mul (4/3)
  rw [div_self hp, mul_one] at ht
  apply ht.congr'
  filter_upwards with n
  change 4/3 * (mass (n+1) x / mass n x) = _
  unfold mass
  rw [pow_succ, mul_assoc, mul_div_mul_left _ _ (show q^n ≠ 0 by unfold q; positivity)]
  unfold q
  ring

theorem normalized :
    Tendsto (fun m => (3/4:ℝ)^m * a m) atTop (𝓝 (81/128 * profile 4)) := by
  apply (tendsto_add_atTop_iff_nat 3).mp
  have h := (full_limit 4).const_mul (q^3)
  rw [show q^3 * (3/2 * profile 4) = 81/128 * profile 4 by unfold q; ring] at h
  apply h.congr'
  filter_upwards with n
  rw [shift, pow_add]
  unfold mass q
  ring

theorem ratio :
    Tendsto (fun m => (a (m+1) : ℝ) / a m) atTop (𝓝 (4/3:ℝ)) := by
  apply (tendsto_add_atTop_iff_nat 3).mp
  apply (full_ratio 4 (by decide)).congr'
  filter_upwards with n
  rw [show n+3+1 = n+1+3 by omega, shift, shift]

/-- Error in the adjacent ratio at every depth. The denominator has a
uniform positive lower bound after scaling, even at changing roots. -/
theorem ratio_bound :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ n : ℕ, ∀ x : ℤ, ¬3 ∣ x →
      |(count (n+1) x : ℝ) / count n x - 4/3| ≤ K * rate c n := by
  obtain ⟨B,c,hB,hc,h⟩ := full_bound
  obtain ⟨b,_,hb,_,g⟩ := profile_bounds
  refine ⟨(8/3*B)/b, c, by positivity, hc, ?_⟩
  intro n x hx
  have hl : b ≤ mass n x := by
    have hs : countStar n x ≤ count n x :=
      Set.ncard_le_ncard (fun _ hy => hy.1) (ApplegateLagarias.finite n x).1
    have ht := ((g x hx).2.2 n).1
    rw [total_eq _ _ hx] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (by positivity))
  have hd := hb.trans_le hl
  have he : (count (n+1) x : ℝ) / count n x - 4/3 =
      (4/3 * (mass (n+1) x - mass n x)) / mass n x := by
    rw [mul_sub, sub_div, mul_div_cancel_right₀ _ hd.ne']
    unfold mass
    rw [pow_succ, mul_comm (q^n) q, ← mul_assoc, ← mul_assoc]
    norm_num [q, mul_div_mul_left _ _ (show (3/4:ℝ)^n ≠ 0 by positivity)]
  rw [he, abs_div, abs_of_pos hd, div_mul_eq_mul_div (8/3*B) b]
  apply div_le_div₀ (by have := rate_pos c n; positivity) _ hb hl
  have h₁ := abs_le.mp (h n x)
  have h₂ := abs_le.mp ((h (n+1) x).trans
    (mul_le_mul_of_nonneg_left (rate_mono hc n.le_succ) hB.le))
  exact abs_le.mpr (by constructor <;> linarith)

theorem oeis_bound :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ n : ℕ,
      |(a (n+4) : ℝ) / a (n+3) - 4/3| ≤ K * rate c n := by
  obtain ⟨K,c,hK,hc,h⟩ := ratio_bound
  refine ⟨K,c,hK,hc,fun n => ?_⟩
  rw [show n+4 = n+1+3 by omega, shift, shift]
  exact h n 4 (by decide)


#print axioms A060322.normalized
#print axioms A060322.ratio
#print axioms A060322.oeis_bound
end A060322
