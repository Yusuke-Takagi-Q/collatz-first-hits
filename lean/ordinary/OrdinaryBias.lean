import Profile.Step
import Ternary.Statement

/-!
Ordinary time in a shortcut preimage set. A word with j odd inputs in h
shortcut steps represents h+j ordinary steps, even if it began at a
negative integer. The result below is for all roots and each exact j.
-/
set_option autoImplicit false
noncomputable section
namespace Ordinary
open Collatz.Profile ApplegateLagarias Function MathFind.Bridge
open scoped Classical

/-- Count odd inputs in h shortcut steps in forward order. -/
def oddCount : ℕ → ℤ → ℕ
  | 0, _ => 0
  | h+1, y => oddCount h y + if Even (T^[h] y) then 0 else 1

def tally (S : ℤ → Prop) (h j : ℕ) (x : ℤ) : ℕ :=
  {y : ℤ | T^[h] y = x ∧ oddCount h y = j ∧ S y}.ncard

private def starts (S : ℤ → Prop) (n j b : ℕ) (x : ℤ) :=
  {y : ℤ | T^[n] y = x ∧ oddCount n y + b = j ∧ S y}

private theorem split_start (S : ℤ → Prop) (n j b : ℕ) (x : ℤ) :
    (starts S (n+1) j b x).ncard = (starts S n j b (2*x)).ncard +
      if 3 ∣ 2*x-1 then (starts S n j (b+1) ((2*x-1)/3)).ncard else 0 := by
  have inv (y : ℤ) : T y = x ↔ y = 2*x ∨ (3 ∣ 2*x-1 ∧ y = (2*x-1)/3) := by
    simp only [T, Int.even_iff]
    split <;> omega
  have hf (t : ℤ) (k : ℕ) : (starts S n j k t).Finite :=
    (ApplegateLagarias.finite n t).1.subset (fun _ hy => hy.1)
  split
  next hx =>
    have hd : Disjoint (starts S n j b (2*x)) (starts S n j (b+1) ((2*x-1)/3)) := by
      apply Set.disjoint_left.mpr
      rintro y ⟨h, _⟩ ⟨h', _⟩
      omega
    rw [← Set.ncard_union_eq hd (hf _ _) (hf _ _)]
    apply congrArg Set.ncard
    ext y
    simp only [starts,Set.mem_ofPred_eq,Set.mem_union,iterate_succ_apply', inv, hx,
      true_and,oddCount,Int.even_iff]
    by_cases hy : S y <;> simp [hy]; split <;> omega
  next hx =>
    rw [add_zero]
    apply congrArg Set.ncard
    ext y
    simp only [starts,Set.mem_ofPred_eq,iterate_succ_apply',inv,hx, false_and,or_false,
      oddCount,Int.even_iff]
    by_cases hy : S y <;> simp [hy]; split <;> omega

private theorem weighted (S : ℤ → Prop) (n j b : ℕ) (x : ℤ) :
    q^b * paths n x (fun w y => if ones w + b = j ∧ S y then 1 else 0) =
      q^(n+j) * ((starts S n j b x).ncard:ℝ) := by
  induction n generalizing x b with
  | zero =>
    by_cases hs : b = j ∧ S x
    · have e : starts S 0 j b x = {x} := by
        ext y
        simp only [starts,Set.mem_ofPred_eq,iterate_zero_apply,oddCount,zero_add,
          Set.mem_singleton_iff]
        exact and_iff_left_of_imp (fun h => h.symm ▸ hs)
      rw [e]
      simp [paths,ones,hs.1,hs.2]
    · have e : starts S 0 j b x = ∅ := by
        ext y
        simp only [starts,Set.mem_ofPred_eq,iterate_zero_apply,oddCount,zero_add,
          Set.mem_empty_iff_false]
        exact iff_false_intro (fun h => hs (h.1 ▸ h.2))
      rw [e]
      simp [paths,ones,hs]
  | succ n ih =>
    rw [split_start,paths]
    simp only [ones,show ∀ m : ℕ, m+1+b=m+(b+1) by intro;omega]
    have h₀ := ih b (2*x)
    have h₁ := ih (b+1) ((2*x-1)/3)
    rw [pow_succ] at h₁
    rw [show n+1+j=n+j+1 by omega,pow_succ]
    split
    · push_cast
      linear_combination (norm := ring!) q*h₀ + q*h₁
    · push_cast
      linear_combination (norm := ring!) q*h₀

theorem paths_card (S : ℤ → Prop) (n j : ℕ) (x : ℤ) :
    paths n x (fun w y => if ones w = j ∧ S y then 1 else 0) =
      q^(n+j) * (tally S n j x : ℝ) := by
  simpa [tally,starts] using weighted S n j 0 x

/-- The signed residue estimate required for the ordinary clock. -/
theorem comparison :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (n j : ℕ) (x : ℤ),
      |((Real.sqrt 21 - 3)/2)^(n+j) *
        ((tally (fun y => 3 ∣ y) n j x:ℝ) - (tally (fun _ => True) n j x:ℝ)/3)| ≤
          K * Real.exp (-c * (Real.log (2+n))^2) := by
  obtain ⟨B,c,hB,hc,hb⟩ := blocks Collatz.Marked.block_settings
  have hd : 0 < (2:ℕ)^60 := by positivity
  have he : Even ((2:ℕ)^60) := even_iff_two_dvd.mpr (dvd_pow_self _ (by decide))
  obtain ⟨K,hK,h⟩ := (prune_small hd he hB hc hb).all_depths hd hc
  refine ⟨K,c/2,hK,by positivity,?_⟩
  intro n j x
  let Z : ℕ → ℝ := fun i => if i=j then 1 else 0
  have ht := h n x Z (by intro i; unfold Z; split <;> norm_num)
  let D : Word → ℤ → ℝ := fun w y => if ones w = j ∧ 3 ∣ y then 1 else 0
  let A : Word → ℤ → ℝ := fun w _ => if ones w = j ∧ True then 1 else 0
  have h₁ : paths n x D = q^(n+j)*(tally (fun y => 3 ∣ y) n j x:ℝ) := by
    rw [← paths_card]
    apply paths_congr
    intro w _ y
    unfold D
    split_ifs <;> rfl
  have h₂ : paths n x A = q^(n+j)*(tally (fun _ => True) n j x:ℝ) := by
    rw [← paths_card]
    apply paths_congr
    intro w _ y
    unfold A
    split_ifs <;> rfl
  have e : observe n x (fun w => Z (ones w)) pruneError =
      1/3 * paths n x A - paths n x D := by
    rw [observe,← paths_mul,← paths_sub]
    apply paths_congr
    intro w _ y
    unfold Z A D pruneError live
    by_cases h₃ : ones w = j <;> by_cases h₄ : 3 ∣ y <;> simp [h₃,h₄] <;> ring
  rw [e,h₁,h₂,show ∀ a b c : ℝ, 1/3*(a*b)-a*c= -(a*(c-b/3)) by intros;ring,abs_neg] at ht
  exact ht

end Ordinary
#print axioms Ordinary.comparison

