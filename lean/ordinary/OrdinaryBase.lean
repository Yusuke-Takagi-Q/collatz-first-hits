import BridgeKraft
noncomputable section
open Real
def ordQ : ℝ := (Real.sqrt 21 - 3)/2
def ordP : ℝ := ordQ * (ordQ/3)
theorem ordQ_range : 791/1000 < ordQ ∧ ordQ < 792/1000 := by
  unfold ordQ
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)
  constructor <;> nlinarith [Real.sqrt_nonneg 21]
theorem ordQ_pos : 0 < ordQ := by linarith [ordQ_range.1]
theorem ordP_pos : 0 < ordP := by unfold ordP; have := ordQ_pos; positivity
theorem ord_add : ordQ + ordP = 1 := by
  unfold ordP ordQ
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)]
theorem ordQ_le : ordQ ≤ 1 := by linarith [ord_add,ordP_pos]
theorem ordP_le : ordP ≤ 1/4 := by linarith [ord_add,ordQ_range.1]

namespace MathFind.Bridge
def trial : ℕ → (Word → ℝ) → ℝ
  | 0, f => f []
  | k+1, f => ordQ * trial k (fun w => f (false :: w)) +
              ordP * trial k (fun w => f (true :: w))

theorem trial_const (k : ℕ) (a : ℝ) : trial k (fun _ => a) = a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [trial,ih,← add_mul,ord_add,one_mul]

theorem trial_mul (k : ℕ) (a : ℝ) (f : Word → ℝ) :
    trial k (fun w => a*f w) = a * trial k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [trial,ih,ih,trial]; ring

theorem trial_sub (k : ℕ) (f g : Word → ℝ) :
    trial k (fun w => f w-g w) = trial k f-trial k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => rw [trial,ih,ih,trial,trial]; ring

theorem trial_take {m k : ℕ} (h : m ≤ k) (f : Word → ℝ) :
    trial k (fun w => f (w.take m)) = trial m f := by
  induction m generalizing f k with
  | zero => simp only [List.take_zero, trial_const, trial]
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hm : m ≤ k := by omega
      simp only [trial,List.take_succ_cons]
      rw [ih hm (fun w => f (false :: w)), ih hm (fun w => f (true :: w))]
end MathFind.Bridge
