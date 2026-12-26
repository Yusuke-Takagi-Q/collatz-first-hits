import Classes

/-! One ordinary-time layer of the shortcut tree. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Ordinary
open ApplegateLagarias Filter Function Finset
open scoped Topology Classical

local notation "Q" => ordQ
local notation "P" => ordP

open Collatz.Profile

def layer (k : ℕ) (x y : ℤ) : Prop := ∃ h, cell h k x y
def mass (k : ℕ) (x : ℤ) (S : ℤ → Prop) : ℝ :=
  Q^k * cnt (fun y => layer k x y ∧ S y)
def Z (k : ℕ) (x : ℤ) := mass k x allZ

theorem layer_fin (k : ℕ) (x : ℤ) : {y | layer k x y}.Finite := by
  apply ((range (k+1)).finite_toSet.biUnion (t:=fun h => {y | cell h k x y})
    (fun i _ => cell_fin i k x)).subset
  rintro y ⟨h,he⟩
  have hc := he.2
  have := cost_bounds h y
  exact Set.mem_biUnion (mem_range.mpr (by omega : h < k+1)) he

theorem mass_sum (k n : ℕ) (x : ℤ) (S : ℤ → Prop) (hn : k<n) :
    mass k x S = ∑ h ∈ range n, A h k x S := by
  let F (i : ℕ) (y : ℤ) := (∃ h < i, cell h k x y) ∧ S y
  have aux (i : ℕ) : Q^k * cnt (F i) = ∑ h ∈ range i, A h k x S := by
    induction i with
    | zero => simp [F,cnt]
    | succ i ih =>
      have he : F (i+1) = fun y => F i y ∨ (cell i k x y ∧ S y) := by
        funext y
        apply propext
        change ((∃ h < i+1, cell h k x y) ∧ S y) ↔ _
        rw [Nat.exists_lt_succ_right]
        exact or_and_right
      have hf : {y | F i y}.Finite := (layer_fin k x).subset (by
        rintro y ⟨⟨j,_,e⟩,_⟩; exact ⟨j,e⟩)
      have hd : ∀ y, F i y → (cell i k x y ∧ S y) → False := by
        rintro y ⟨⟨j,hj,e⟩,_⟩ ⟨f,_⟩
        exact (cost_strict y hj).ne (e.2.trans f.2.symm)
      rw [sum_range_succ,he,cnt_sum hf ((cell_fin _ _ _).subset fun _ h => h.1) hd,mul_add,ih]
      rfl
  rw [← aux]
  unfold mass
  congr 1
  apply cnt_congr
  intro y
  constructor
  · rintro ⟨⟨j,hj⟩,hy⟩
    have he := hj.2
    have := cost_bounds j y
    exact ⟨⟨j,by omega,hj⟩,hy⟩
  · rintro ⟨⟨j,_,hj⟩,hy⟩; exact ⟨⟨j,hj⟩,hy⟩

theorem diag_bias (d : ℕ) : ∃ K c : ℝ, 0<K ∧ 0<c ∧ ∀ k x a,
    |(3:ℝ)^d * mass k x (res d a) - Z k x| ≤ K * rate c k := by
  obtain ⟨K,c,hK,hc,b⟩ := bias d
  let D := Real.exp (c * Real.log 2 ^ 2)
  have hd : 0<D := Real.exp_pos _
  refine ⟨K*D*Real.exp ((1:ℝ)^2/(2*(c/2))),c/2/2,by positivity,by positivity,?_⟩
  intro k x a
  unfold Z
  rw [mass_sum k (k+1) _ _ (by omega),mass_sum k (k+1) _ _ (by omega),mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ _i ∈ range (k+1), K * (D * rate (c/2) k))
  · refine sum_le_sum (fun h _ => ?_)
    by_cases e : 2*h<k
    · rw [empty_A (.inr e),empty_A (.inr e),mul_zero,sub_self,abs_zero]
      have := rate_pos (c/2) k
      positivity
    apply (b h k x a).trans
    apply mul_le_mul_of_nonneg_left _ hK.le
    have hl := Real.log_le_log (by positivity : 0 < 2+(k:ℝ))
      (show 2+(k:ℝ) ≤ 2*(2+h) by have := (Nat.cast_le (α:=ℝ)).mpr (le_of_not_gt e); push_cast at this; linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at hl
    have hp := Real.log_nonneg (show 1 ≤ 2+(k:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) k])
    have hs : Real.log (2+(k:ℝ))^2 ≤ 2*(Real.log 2^2 + Real.log (2+(h:ℝ))^2) := by
      nlinarith [sq_nonneg (Real.log 2-Real.log (2+(h:ℝ)))]
    unfold D rate
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hs hc.le]
  · simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    have ht := rate_weight (show 0<c/2 by positivity) 1 k
    rw [pow_one,Nat.cast_one] at ht
    have hu := mul_le_mul_of_nonneg_left ht (mul_nonneg hK.le hd.le)
    have hv := rate_pos (c/2) k
    linarith only [hu,show 0<K*D*rate (c/2) k by positivity]

theorem recur (k : ℕ) (x : ℤ) :
    Z (k+2) x = Q*Z (k+1) x + Q^2 * mass k x (res 1 2) := by
  unfold Z
  rw [mass_sum _ (k+2+1) _ _ (by omega),sum_range_succ',empty_A (.inr (by omega)),
    add_zero,mass_sum (k+1) (k+2) _ _ (by omega),mass_sum k (k+2) _ _ (by omega),
    mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun h _ => stepA h k x

theorem Zpos (k : ℕ) (x : ℤ) : 0 ≤ Z k x :=
  mul_nonneg (pow_nonneg ordQ_pos.le _) (cnt_nonneg _)

theorem zero_layer (x y : ℤ) : layer 0 x y ↔ y=x := by
  constructor
  · rintro ⟨h,e⟩
    have hc := e.2
    have := cost_bounds h y
    obtain rfl : h=0 := by omega
    exact e.1
  · intro hy; exact ⟨0,hy,by simp [cost,oddCount]⟩

theorem Zzero (x : ℤ) : Z 0 x = 1 := by simp [Z,mass,cnt,zero_layer,allZ]

theorem by_root (k : ℕ) (x y : ℤ) : layer (k+1) x y ↔
    layer k (2*x) y ∨ (3 ∣ 2*x-1 ∧ ∃ i, k=i+1 ∧ layer i ((2*x-1)/3) y) := by
  have iv (z : ℤ) : T z=x ↔ (Even z ∧ z=2*x) ∨ (¬Even z ∧ 3∣2*x-1 ∧ z=(2*x-1)/3) := by
    simp only [T,Int.even_iff]; split <;> omega
  constructor
  · rintro ⟨_|h,he,hc⟩
    · simp [cost,oddCount] at hc
    rw [iterate_succ_apply',iv] at he
    rw [cost_inc] at hc
    rcases he with ⟨he,hz⟩|⟨he,hd,hz⟩
    · simp only [he,ite_true] at hc
      exact .inl ⟨h,hz,by omega⟩
    · simp only [he,ite_false] at hc
      exact .inr ⟨hd,cost h y,by omega,h,hz,rfl⟩
  · rintro (⟨h,he,hc⟩|⟨hd,i,hi,h,he,hc⟩)
    · exact ⟨h+1,by rw [iterate_succ_apply',he,Te],by simp [cost_inc,he,hc]⟩
    · have hn : ¬Even ((2*x-1)/3) := by rw [Int.even_iff]; omega
      exact ⟨h+1,by rw [iterate_succ_apply',iv]; exact .inr ⟨he.symm ▸ hn,hd,he⟩,
        by simp [cost_inc,he,hn,hc,hi]⟩

theorem Zfirst (x : ℤ) : Z 1 x = Q := by
  have e (y : ℤ) : layer 1 x y ↔ y=2*x := by rw [by_root 0]; simp [zero_layer]
  simp [Z,mass,cnt,e,allZ]

theorem Zroot (k : ℕ) (x : ℤ) :
    Z (k+2) x = Q*Z (k+1) (2*x) + if 3∣2*x-1 then Q^2*Z k ((2*x-1)/3) else 0 := by
  have eq (n : ℕ) (z : ℤ) : Z n z = Q^n * cnt (layer n z) := by simp [Z,mass,allZ]
  have he : layer (k+2) x = fun y => layer (k+1) (2*x) y ∨ (3∣2*x-1 ∧ layer k ((2*x-1)/3) y) := by
    funext y; apply propext; rw [by_root]; simp
  rw [eq,eq,eq,he,pow_succ Q (k+1)]
  by_cases ht : 3∣2*x-1
  · have hd : ∀ y, layer (k+1) (2*x) y → layer k ((2*x-1)/3) y → False := by
      rintro y ⟨h,he,hc⟩ ⟨i,hi,hk⟩
      have h1 : cost (h+1) y = k+2 := by simp [cost_inc,he,hc]
      have h2 : cost (i+1) y = k+2 := by
        have hn : ¬Even ((2*x-1)/3) := by rw [Int.even_iff]; omega
        simp [cost_inc,hi,hn,hk]
      have heq : h=i := Nat.succ.inj ((cost_strict y).injective (h1.trans h2.symm))
      subst i; omega
    simp only [ht,true_and,ite_true]
    rw [cnt_sum (layer_fin _ _) (layer_fin _ _) hd,pow_succ]
    ring
  · simp [ht]; ring
