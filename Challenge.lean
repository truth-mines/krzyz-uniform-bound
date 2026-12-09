module

public import Mathlib

set_option autoImplicit false

@[expose] public section

namespace KrzyzUniformBound

/-- Uniform all-index upper bound (`< 85084 / 100000`) for the Taylor coefficients of a
nonvanishing holomorphic function `f` on the open unit disk satisfying `|f(z)| ≤ 1` throughout
the open unit disk. -/
theorem krzyz_uniform_bound_multiband_lt
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_nz : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ < (85084 : ℝ) / 100000 := by
  sorry

end KrzyzUniformBound
