import Level
/-! A finite ternary average, and transport to root four. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Ordinary
open ApplegateLagarias Filter Function Finset
open scoped Topology Classical

local notation "Q" => ordQ
local notation "P" => ordP

open Collatz.Profile

def sample : ℕ → (ℤ → ℝ) → ℝ
  | 0,f => f 0
  | n+1,f => sample n (fun t => (f (3*t)+f (3*t+1)+f (3*t+2))/3)

theorem sample_lin (n : ℕ) (f g : ℤ → ℝ) (a b : ℝ) :
    sample n (fun t => a*f t + b*g t) = a*sample n f + b*sample n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [sample]
    rw [← ih]
    congr 1; funext t; ring

theorem sample_lower (n : ℕ) (f : ℤ → ℝ) (a : ℝ) (h : ∀ t, f t < a) : sample n f < a := by
  induction n generalizing f with
  | zero => exact h 0
  | succ n ih =>
    rw [sample]
    apply ih
    exact fun t => by linarith [h (3*t),h (3*t+1),h (3*t+2)]

theorem sample_ge (k n : ℕ) (x a : ℤ) (ha : ¬ 3 ∣ a) (hn : k ≤ n) :
    Q ≤ sample n (fun t => Z k (a*t+x)) := by
  induction k using Nat.twoStepInduction generalizing n x a with
  | zero =>
    induction n with
    | zero => rw [sample,Zzero]; exact qlt.le
    | succ n ih =>
      rw [sample]
      simpa [Zzero,show ((1:ℝ)+1+1)/3=1 by norm_num] using (ih (by omega))
  | one =>
    induction n with
    | zero => omega
    | succ n ih =>
      rw [sample]
      have aux (m : ℕ) : sample m (fun _ => Q) = Q := by
        induction m with
        | zero => rfl
        | succ m im => rw [sample,show (Q+Q+Q)/3=Q by ring,im]
      simp only [Zfirst,show (Q+Q+Q)/3=Q by ring,aux,le_refl]
  | more k ih ih' =>
    cases n with
    | zero => omega
    | succ n =>
      let f : ℤ → ℝ := fun t => Z (k+1) (2*a*t+2*x)
      let g : ℤ → ℝ := fun t => if 3∣2*(a*t+x)-1 then Z k ((2*(a*t+x)-1)/3) else 0
      have eq : (fun t => Z (k+2) (a*t+x)) = fun t => Q*f t + Q^2*g t := by
        funext t; rw [Zroot]; unfold f g
        rw [show 2*(a*t+x)=2*a*t+2*x by ring]
        split <;> ring
      rw [eq,sample_lin]
      have ha' : ¬ 3 ∣ 2*a := by omega
      have hf : Q ≤ sample (n+1) f := ih' _ _ _ ha' (by omega)
      have hg : (1/3:ℝ)*Q ≤ sample (n+1) g := by
        rw [sample]
        have hh : ∃ r : ℤ, ∀ t, g (3*t)+g (3*t+1)+g (3*t+2)=Z k (2*a*t+r) := by
          have hu (t i : ℤ) : g (3*t+i)=
              if 3∣2*(a*i+x)-1 then Z k (2*a*t+(2*(a*i+x)-1)/3) else 0 := by
            unfold g
            rw [show 2*(a*(3*t+i)+x)-1 = 2*(a*i+x)-1+3*(2*a*t) by ring]
            have e : 3∣2*(a*i+x)-1+3*(2*a*t) ↔ 3∣2*(a*i+x)-1 := by omega
            simp only [e,show (2*(a*i+x)-1+3*(2*a*t))/3=2*a*t+(2*(a*i+x)-1)/3 by omega]
          by_cases h : 3∣2*x-1
          · refine ⟨(2*x-1)/3,fun t => ?_⟩
            have h0 := hu t 0
            simp only [add_zero,mul_zero,zero_add] at h0
            rw [h0,hu,hu,mul_one,mul_two]
            split_ifs <;> first | omega | simp
          · by_cases h1 : 3∣2*(a+x)-1
            · refine ⟨(2*(a+x)-1)/3,fun t => ?_⟩
              have h0 := hu t 0
              simp only [add_zero,mul_zero,zero_add] at h0
              rw [h0,hu,hu,mul_one,mul_two]
              split_ifs <;> first | omega | simp
            · refine ⟨(2*(a*2+x)-1)/3,fun t => ?_⟩
              have h0 := hu t 0
              simp only [add_zero,mul_zero,zero_add] at h0
              rw [h0,hu,hu,mul_one,mul_two]
              have hh : 3 ∣ 2*(a+a+x)-1 := by
                have h3 : a%3=1 ∨ a%3=2 := by omega
                have h4 : x%3=0 ∨ x%3=1 := by omega
                rcases h3 with e|e <;> rcases h4 with f|f <;> omega
              simp [h,h1,hh]
        obtain ⟨r,hr⟩ := hh
        simp only [hr]
        have ht := sample_lin n (fun t => Z k (2*a*t+r)) (fun _ => 0) (1/3) 0
        simp only [zero_mul,add_zero,one_div,inv_mul_eq_div] at ht
        rw [ht]
        linarith [ih n r _ ha' (by omega)]
      have hu : Q*Q+Q^2*(1/3*Q)=Q := by
        have he := ord_add
        unfold ordP at he
        linear_combination Q*he
      calc
        Q = _ := hu.symm
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hf ordQ_pos.le)
          (mul_le_mul_of_nonneg_left hg (sq_nonneg Q))

theorem Zperiod (k : ℕ) (x z : ℤ) (he : x ≡ z [ZMOD (3:ℤ)^k]) : Z k x = Z k z := by
  unfold Z
  rw [mass_sum _ (k+1) _ _ (by omega),mass_sum _ (k+1) _ _ (by omega)]
  refine sum_congr rfl (fun h _ => ?_)
  obtain ⟨t,ht⟩ := (he.of_dvd (pow_dvd_pow _ (Nat.sub_le k h))).dvd
  have H := A_shift h k x t allZ allZ (fun _ => Iff.rfl)
  rwa [show x+3^(k-h)*t=z by omega] at H

def W (k : ℕ) (x : ℤ) := Z (k+1) x + P*Z k x

theorem uniformW :
    ∃ f : ℤ → ℝ, ∃ B c : ℝ, 0<B ∧ 0<c ∧ (∀ x, Tendsto (fun k => W k x) atTop (𝓝 (f x))) ∧
      ∀ k x, |W k x - f x| ≤ B*rate c k := by
  obtain ⟨K,c,hK,hc,H⟩ := diag_bias 1
  have ht : ∀ k x, |W (k+1) x - W k x| ≤ P*K*rate c k := by
    intro k x
    have he : W (k+1) x - W k x = P*(3*mass k x (res 1 2)-Z k x) := by
      unfold W
      rw [recur,pq]
      linear_combination Z (k+1) x * ord_add
    rw [he,abs_mul,abs_of_pos ordP_pos,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using H k x 2) ordP_pos.le
  obtain ⟨f,B,hB,hf,h⟩ := limit_of_steps W (mul_pos ordP_pos hK) hc ht
  exact ⟨f,B,c/2,hB,by positivity,hf,h⟩

theorem factor4 (k : ℕ) (x : ℤ) : Q*Z k (2*x) ≤ Z (k+1) x := by
  cases k with
  | zero => simp [Zzero,Zfirst]
  | succ k =>
    rw [Zroot]
    apply le_add_of_nonneg_right
    split
    · exact mul_nonneg (sq_nonneg _) (Zpos _ _)
    · exact le_rfl

theorem at_four : ∃ s : ℝ, 0<s ∧ Tendsto (fun k => W k 4) atTop (𝓝 s) := by
  obtain ⟨f,B,c,_,hc,hf,H⟩ := uniformW
  have hstep (x : ℤ) : Q*f (2*x) ≤ f x := by
    refine le_of_tendsto_of_tendsto' ((hf (2*x)).const_mul Q)
      ((hf x).comp (tendsto_add_atTop_nat 1)) ?_
    intro k
    change Q*W k (2*x) ≤ W (k+1) x
    unfold W
    linarith only [factor4 (k+1) x,mul_le_mul_of_nonneg_left (factor4 k x) ordP_pos.le]
  have hu (x : ℤ) (hx : 3 ∣ x) : f x = 0 := by
    have he (k : ℕ) (y : ℤ) (hy : 3 ∣ y) : Z k y = Q^k := by
      induction k using Nat.twoStepInduction generalizing y with
      | zero => simp [Zzero]
      | one => simp [Zfirst]
      | more k _ ih => rw [Zroot,ih _ (by omega),pow_succ' Q (k+1)]; simp [show ¬3∣2*y-1 by omega]
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one ordQ_pos.le qlt
    have hl := (ht.comp (tendsto_add_atTop_nat 1)).add (ht.const_mul P)
    simp only [Function.comp_def,mul_zero,add_zero] at hl
    exact tendsto_nhds_unique (hf x) (by simpa only [W,he _ x hx] using hl)
  have hr := (rate_zero hc).const_mul B
  rw [mul_zero] at hr
  obtain ⟨k,hk⟩ := (hr.eventually (gt_mem_nhds (half_pos ordQ_pos))).exists
  have hm : ∃ x : ℤ, Q ≤ Z (k+1) x := by
    by_contra! h
    exact (sample_ge (k+1) (k+1) 0 1 (by decide) le_rfl).not_gt
      (sample_lower _ _ _ (fun t => h _))
  obtain ⟨x,hx⟩ := hm
  have hp : Q ≤ W k x := hx.trans (le_add_of_nonneg_right (mul_nonneg ordP_pos.le (Zpos _ _)))
  have hunit : ¬ 3 ∣ x := by
    intro h
    have h1 := (abs_le.mp (H k x)).2
    rw [hu x h] at h1
    linarith [ordQ_pos]
  obtain ⟨e,eb,he⟩ := Ternary.Critical.bounded_doubling (k+1) ⟨4,by decide⟩ ⟨x,hunit⟩
  rw [Ternary.Critical.double_iterate] at he
  change 2^e*4 ≡ x [ZMOD (3:ℤ)^(k+1)] at he
  have heq : W k (2^e*4) = W k x := by
    unfold W
    rw [Zperiod _ _ _ he,Zperiod k _ x (he.of_dvd (pow_dvd_pow _ (by omega)))]
  have hv : 0 < f (2^e*4) := by
    have h1 := (abs_le.mp (H k (2^e*4))).2
    rw [heq] at h1
    linarith [ordQ_pos]
  refine ⟨f 4,?_,hf 4⟩
  clear he heq eb
  induction e with
  | zero => simpa using hv
  | succ e ih =>
    rw [pow_succ',mul_assoc] at hv
    exact ih ((mul_pos ordQ_pos hv).trans_le (hstep _))
