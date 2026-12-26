import Ord.OrdinaryBias

/-! Separate shortcut depth from elapsed ordinary time. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Ordinary
open ApplegateLagarias Filter Function Finset
open scoped Topology Classical

local notation "Q" => ordQ
local notation "P" => ordP

theorem qlt : Q < 1 := by linarith [ordQ_range.2]
theorem plt : P < 1 := by linarith [ordP_le]
theorem pq : Q^2 = 3*P := by unfold ordP; ring

def cnt (S : ℤ → Prop) : ℝ := ({y : ℤ | S y}.ncard : ℝ)
def allZ (_ : ℤ) : Prop := True
def res (d : ℕ) (a y : ℤ) : Prop := (3:ℤ)^d ∣ y-a

theorem cnt_nonneg (S : ℤ → Prop) : 0 ≤ cnt S := by unfold cnt; positivity

theorem cnt_congr {S R : ℤ → Prop} (e : ∀ y, S y ↔ R y) : cnt S = cnt R :=
  congrArg cnt (funext fun y => propext (e y))

theorem cnt_map {S R : ℤ → Prop} (f : ℤ → ℤ)
    (hi : Injective f) (he : ∀ y, R (f y) ↔ S y)
    (hs : ∀ z, R z → ∃ y, f y = z) : cnt S = cnt R := by
  have e : {z | R z} = f '' {y | S y} := by
    ext z
    constructor
    · intro h
      obtain ⟨y,rfl⟩ := hs z h
      exact ⟨y,(he y).mp h,rfl⟩
    · rintro ⟨y,h,rfl⟩
      exact (he y).mpr h
  unfold cnt
  rw [e,Set.ncard_image_of_injective _ hi]

theorem cnt_sum {S R : ℤ → Prop} (hs : {y | S y}.Finite) (hr : {y | R y}.Finite)
    (hd : ∀ y, S y → R y → False) :
    cnt (fun y => S y ∨ R y) = cnt S + cnt R := by
  have h : Disjoint {y | S y} {y | R y} := Set.disjoint_left.mpr (fun {y} => hd y)
  unfold cnt
  rw [← Nat.cast_add, ← Set.ncard_union_eq h hs hr]
  rfl

theorem cnt_evenOdd {S : ℤ → Prop} (hs : {y | S y}.Finite) :
    cnt S = cnt (fun z => S (2*z)) + cnt (fun z => S (2*z+1)) := by
  have he : cnt (fun z => S (2*z)) = cnt (fun y => S y ∧ y%2=0) :=
    cnt_map (fun z => 2*z) (by intro a b e; dsimp at e; omega) (fun z => by simp)
      (fun y h => ⟨y/2,by omega⟩)
  have ho : cnt (fun z => S (2*z+1)) = cnt (fun y => S y ∧ y%2=1) :=
    cnt_map (fun z => 2*z+1) (by intro a b e; dsimp at e; omega)
      (fun z => and_iff_left (by omega)) (fun y h => ⟨y/2,by omega⟩)
  rw [he,ho,← cnt_sum (hs.subset fun _ h => h.1) (hs.subset fun _ h => h.1)
    (fun _ h e => by omega)]
  exact cnt_congr fun y => by by_cases h : S y <;> simp [h]; omega

def cost (h : ℕ) (y : ℤ) := h + oddCount h y

theorem cost_bounds (h : ℕ) (y : ℤ) : h ≤ cost h y ∧ cost h y ≤ 2*h := by
  induction h with
  | zero => simp [cost,oddCount]
  | succ h ih => unfold cost at *; rw [oddCount]; split <;> omega

theorem cost_inc (h : ℕ) (y : ℤ) :
    cost (h+1) y = cost h y + if Even (T^[h] y) then 1 else 2 := by
  unfold cost
  rw [oddCount]
  split <;> omega

theorem cost_strict (y : ℤ) : StrictMono (fun h => cost h y) := by
  apply strictMono_nat_of_lt_succ
  intro h
  simp only [cost_inc]
  split <;> omega

theorem cost_first (h : ℕ) (y : ℤ) :
    cost (h+1) y = cost h (T y) + if Even y then 1 else 2 := by
  induction h with
  | zero => by_cases e : Even y <;> simp [cost,oddCount,e]
  | succ h ih =>
    rw [cost_inc,iterate_succ_apply,ih,cost_inc h (T y)]
    omega

theorem translate (h : ℕ) (y t : ℤ) :
    cost h (y+2^h*t) = cost h y ∧
    T^[h] (y+2^h*t) = T^[h] y + 3^(oddCount h y)*t := by
  induction h generalizing t with
  | zero => simp [cost,oddCount]
  | succ h ih =>
    obtain ⟨ha,hb⟩ := ih (2*t)
    rw [pow_succ, mul_assoc, cost_inc, cost_inc h y, ha,
      iterate_succ_apply',iterate_succ_apply',hb,oddCount]
    rw [← mul_assoc, mul_right_comm, mul_comm _ (2:ℤ)]
    have he : Even (T^[h] y + 2*(3^oddCount h y*t)) ↔ Even (T^[h] y) := by
      simp [Int.even_iff]
    generalize T^[h] y = z at he ⊢
    unfold T
    simp only [he]
    by_cases hy : Even z
    · simp only [hy, ite_true, add_zero, true_and]; omega
    · simp only [hy, ite_false, pow_succ,true_and]
      rw [mul_right_comm ((3:ℤ)^_) 3]
      omega

def cell (h k : ℕ) (x y : ℤ) := T^[h] y=x ∧ cost h y=k
def A (h k : ℕ) (x : ℤ) (S : ℤ → Prop) : ℝ :=
  Q^k * cnt (fun y => cell h k x y ∧ S y)

theorem cell_fin (h k : ℕ) (x : ℤ) : {y | cell h k x y}.Finite :=
  (ApplegateLagarias.finite h x).1.subset (fun _ h => h.1)

theorem empty_A {h k : ℕ} (he : k<h ∨ 2*h<k) (x : ℤ) (S : ℤ → Prop) :
    A h k x S = 0 := by
  have e : {y | cell h k x y ∧ S y} = ∅ := by
    ext y
    simp only [Set.mem_ofPred_eq,cell,Set.notMem_empty,iff_false]
    have := cost_bounds h y
    omega
  simp [A,cnt,e]

theorem A_shift (h k : ℕ) (x t : ℤ) (S R : ℤ → Prop)
    (he : ∀ y, R (y+2^h*t) ↔ S y) :
    A h k x S = A h k (x+3^(k-h)*t) R := by
  unfold A
  congr 1
  apply cnt_map (fun y => y+2^h*t) (by intro a b e; dsimp at e; omega) _ (fun z _ => ⟨z-2^h*t,by ring⟩)
  intro y
  obtain ⟨ha,hb⟩ := translate h y t
  simp only [cell,ha,hb,he]
  by_cases hc : cost h y = k
  · rw [show k-h=oddCount h y by unfold cost at hc; omega]
    simp
  · simp [hc]

theorem res_translate (h d : ℕ) (a b : ℤ) :
    ∃ t : ℤ, ∀ y : ℤ, res d b (y+2^h*t) ↔ res d a y := by
  have hg : Int.gcd ((2:ℤ)^h) (3^d) = 1 := by
    rw [Int.gcd,Int.natAbs_pow,Int.natAbs_pow]
    exact Nat.Coprime.pow h d (by decide : Nat.Coprime 2 3)
  obtain ⟨u,v,e⟩ : IsCoprime ((2:ℤ)^h) (3^d) := by
    exact Int.isCoprime_iff_gcd_eq_one.mpr hg
  refine ⟨u*(b-a),fun y => ?_⟩
  have he : y+2^h*(u*(b-a))-b = (y-a)+3^d*(-v*(b-a)) := by
    linear_combination (b-a)*e
  unfold res
  rw [he,dvd_add_left (dvd_mul_right _ _)]

theorem error_shift (h k d : ℕ) (x a b : ℤ) :
    ∃ z, A h k x (res d a) = A h k z (res d b) ∧
      A h k x allZ = A h k z allZ := by
  obtain ⟨t,ht⟩ := res_translate h d a b
  exact ⟨_, A_shift h k x t _ _ ht, A_shift h k x t _ _ (fun _ => Iff.rfl)⟩
