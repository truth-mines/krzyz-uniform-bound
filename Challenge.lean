module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace KrzyzUniformBound

/-- Uniform all-index upper bound for the Taylor coefficients of a bounded nonvanishing
holomorphic function on the unit disk. -/
theorem krzyz_uniform_bound_exact
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_nz : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤
      (10 / 13 : ℝ) * (1 - Real.arccos (10 / 13) / Real.pi) +
        Real.sqrt 69 / (13 * Real.pi) + 18 / (91 * Real.pi) := by
  sorry

end KrzyzUniformBound
