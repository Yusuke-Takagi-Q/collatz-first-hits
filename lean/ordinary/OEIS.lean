import Visits

-- step, reachesOne and gapCount from lefttosolve2/open-math-agents
-- 4a6bcf0899da36fe50b4706c9b16cd7e6123cdb8, statements/oeis-a391769.lean
-- Apache-2.0. Import changed, theorem proved separately in Gap.lean.
namespace OMA.S_oeis_a391769

/-- The ordinary Collatz map, with an odd step counted separately from halving. -/
def step (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else 3 * x + 1

def reachesOne (n x : ℕ) : Prop :=
  0 < x ∧ ∃ j ≤ n, (step^[j]) x = 1

/-- A gap starts at a valid value with a missing successor and a later valid value. -/
noncomputable def gapCount (n : ℕ) : ℕ :=
  Set.ncard {x : ℕ | reachesOne n x ∧ ¬ reachesOne n (x + 1) ∧
    ∃ y : ℕ, x < y ∧ reachesOne n y}

end OMA.S_oeis_a391769

namespace OEIS
open OMA.S_oeis_a391769 Function

def firstVisit (n x : ℕ) : Prop :=
  0 < x ∧ step^[n] x = 1 ∧ ∀ i<n, step^[i] x ≠ 1

noncomputable def A005186 (n : ℕ) : ℕ := Set.ncard {x : ℕ | firstVisit n x}
noncomputable def A176866 (n : ℕ) : ℕ := Set.ncard {x : ℕ | firstVisit n x ∧ Odd x}
end OEIS

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Ordinary
open ApplegateLagarias Filter Function Finset
open scoped Topology Classical

local notation "Q" => ordQ
local notation "P" => ordP

open OMA.S_oeis_a391769 OEIS

theorem C_nat (x : ℕ) : C x = (step x : ℤ) := by
  simp only [C,step]
  split_ifs <;> omega

theorem iter_nat (n x : ℕ) : C^[n] x = (step^[n] x : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,C_nat,iterate_succ_apply']

theorem ball_nat (n x : ℕ) : ball n x ↔ reachesOne n x := by
  have e : ball n x ↔ ∃ i≤n, step^[i] x=1 := by simp [ball,iter_nat]
  rw [reachesOne,← e]
  exact (and_iff_right_of_imp fun h => by have := ball_pos h; omega).symm

theorem first_pos {n : ℕ} {x : ℤ} (h : first n x) : 0<x :=
  ball_pos (n:=n) ⟨n,le_rfl,h.1⟩

theorem first_nat (n x : ℕ) : first n x ↔ firstVisit n x := by
  have e : first n x ↔ step^[n] x=1 ∧ ∀ i<n, step^[i] x≠1 := by simp [first,iter_nat]
  rw [firstVisit,← e]
  exact (and_iff_right_of_imp fun h => by have := first_pos h; omega).symm

theorem cnt_nat {S : ℤ → Prop} {R : ℕ → Prop} (hp : ∀ y, S y → 0<y)
    (he : ∀ x : ℕ, S x ↔ R x) : cnt S = ({x | R x}.ncard:ℝ) := by
  have e : {y | S y} = (fun x : ℕ => (x:ℤ)) '' {x | R x} := by
    ext y
    constructor
    · intro h
      have h0 := (hp y h).le
      lift y to ℕ using h0
      exact ⟨y,(he y).mp h,rfl⟩
    · rintro ⟨x,h,rfl⟩; exact (he x).mpr h
  rw [cnt,e,Set.ncard_image_of_injective _ Nat.cast_injective]

theorem row_full (n : ℕ) : rows n allZ = Q^n*(A005186 n:ℝ) := by
  unfold rows A005186
  rw [cnt_nat (R:=firstVisit n) (fun _ h => first_pos h.1)
    (fun x => by simp [allZ,first_nat])]

theorem row_odd (n : ℕ) : rows n (fun y => Odd y) = Q^n*(A176866 n:ℝ) := by
  unfold rows A176866
  congr 1
  apply cnt_nat (fun _ h => first_pos h.1)
  intro x
  simp only [first_nat,Int.odd_iff,Nat.odd_iff]
  exact and_congr_right fun _ => by omega

theorem both_limits : ∃ v : ℝ, 0<v ∧
    Tendsto (fun n => Q^n * (A005186 n:ℝ)) atTop (𝓝 v) ∧
    Tendsto (fun n => Q^n * (A176866 n:ℝ)) atTop (𝓝 (P*v)) := by
  obtain ⟨v,hv,f,g,_⟩ := ordinary_limits
  exact ⟨v,hv,by simpa only [row_full] using f,by simpa only [row_odd] using g⟩

end Ordinary

namespace OEIS
open Filter
open scoped Topology

theorem A005186_ratio :
    Tendsto (fun n : ℕ => (A005186 (n+1):ℝ) / A005186 n)
      atTop (𝓝 ((3+Real.sqrt 21)/6)) := by
  obtain ⟨_,hv,h,_⟩ := Ordinary.both_limits
  exact Ordinary.ratio hv h

theorem A176866_ratio :
    Tendsto (fun n : ℕ => (A176866 (n+1):ℝ) / A176866 n)
      atTop (𝓝 ((3+Real.sqrt 21)/6)) := by
  obtain ⟨_,hv,_,h⟩ := Ordinary.both_limits
  exact Ordinary.ratio (mul_pos ordP_pos hv) h

#print axioms OEIS.A005186_ratio
#print axioms OEIS.A176866_ratio
end OEIS
