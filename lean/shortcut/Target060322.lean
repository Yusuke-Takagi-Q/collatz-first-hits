import A131450

-- Adapted from lefttosolve2/open-math-agents, 0d3dd1e191a97f7d67a7321ec026809af1a93558
-- statements/oeis-a060322.lean, credit @max-otc, Apache-2.0.
-- Imports and documentation changed. The finite-set definition is
-- identified with the integer count via total_eq, and main is proved.
namespace OMA.S_oeis_a060322

/-- One step of the Collatz map: x/2 if x is even, (3x+1)/2 if x is odd. -/
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- a(n) for n ≥ 1: number of x ≥ 1 reaching 1 for the first time after exactly n-1 steps
(stopping time n with the stopping time of 1 equal to 1). -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (2 ^ (n - 1))).filter
    (fun x => T^[n - 1] x = 1 ∧ ∀ k < n - 1, T^[k] x ≠ 1)).card

theorem eq_integer_count (n : ℕ) : a n = A060322.a n := by
  exact OMA.S_oeis_a131450.total_eq n

theorem main : Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop (nhds (4 / 3)) := by
  simp only [eq_integer_count]
  exact A060322.ratio

end OMA.S_oeis_a060322

#print axioms OMA.S_oeis_a060322.main
