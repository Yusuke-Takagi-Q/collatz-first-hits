import OEIS

-- Definitions and theorem statement from lefttosolve2/open-math-agents,
-- statements/oeis-a176014.lean, credit @Jakeybakeypants, Apache-2.0.
-- Changes: narrow import, add definitional equality, prove main and check axioms.
namespace OMA.S_oeis_a176014

open Filter

/-- One step of the 3x+1 map. -/
def collatz (m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else 3 * m + 1

/-- A005186(n): the number of positive integers reaching 1 for the first time
after exactly `n` steps. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {m : ℕ | 0 < m ∧ collatz^[n] m = 1 ∧ ∀ k : ℕ, k < n → collatz^[k] m ≠ 1}

theorem eq_A005186 (k : ℕ) : a k = OEIS.A005186 k := rfl

theorem main :
    Tendsto (fun k : ℕ => (a (k + 1) : ℝ) / (a k : ℝ)) atTop
      (nhds ((3 + Real.sqrt 21) / 6)) := by
  exact OEIS.A005186_ratio

end OMA.S_oeis_a176014

#print axioms OMA.S_oeis_a176014.eq_A005186
#print axioms OMA.S_oeis_a176014.main
