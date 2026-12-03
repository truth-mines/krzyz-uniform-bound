module

public import Mathlib
public import KrzyzUniformBound.AtomicBoundaryIntegral
public import KrzyzUniformBound.NumericBound
public import KrzyzUniformBound.OscillatoryBounds

/-!
# Uniform All-n Coefficient Upper Bound for Krzyż's Conjecture

This module combines the complex-analytic reduction (`AtomicBoundaryIntegral`) with the
real-analytic oscillation bounds (`OscillatoryBounds`) and rational enclosure (`NumericBound`)
to establish the uniform all-`n` coefficient upper bound for bounded nonvanishing holomorphic
functions on the open unit disk:

* `krzyz_uniform_bound_exact`: for every `n ≥ 1` and every holomorphic `f : 𝔻 → ℂ` with
  `f z ≠ 0` and `‖f z‖ ≤ 1` on `Metric.ball 0 1`,
  `‖iteratedDeriv n f 0 / n!‖ ≤ (10/13)(1 - arccos(10/13)/π) + √69/(13π) + 18/(91π)`.
* `krzyz_uniform_bound_lt` and `krzyz_uniform_bound`: the explicit rational corollaries
  `‖iteratedDeriv n f 0 / n!‖ < 86587 / 100000` and `≤ 86587 / 100000`.
-/

set_option autoImplicit false

@[expose] public section

namespace KrzyzUniformBound

/-- **Closed-form uniform all-`n` Krzyż coefficient bound**: for every `n ≥ 1` and every
holomorphic `f : 𝔻 → ℂ` satisfying `f z ≠ 0` and `‖f z‖ ≤ 1` on `Metric.ball 0 1`,
the `n`-th Taylor coefficient `a_n = iteratedDeriv n f 0 / n!` satisfies
`‖a_n‖ ≤ (10/13)(1 - arccos(10/13)/π) + √69/(13π) + 18/(91π) ≈ 0.8658611630`. -/
theorem krzyz_uniform_bound_exact
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_nz : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤
      (10 / 13 : ℝ) * (1 - Real.arccos (10 / 13) / Real.pi) +
        Real.sqrt 69 / (13 * Real.pi) + 18 / (91 * Real.pi) := by
  simpa only [krzyzBoundExact] using
    krzyz_reduction_to_atomic_cos_integral f hf_diff hf_nz hf_le n hn
      krzyzBoundExact krzyzBoundExact_nonneg
      (fun cfg hN θ₀ => atomic_cos_integral_le_exact cfg n hn hN θ₀)

/-- **Strict explicit rational uniform all-`n` Krzyż coefficient bound (`< 86587 / 100000`)**:
for every `n ≥ 1` and every holomorphic `f : 𝔻 → ℂ` satisfying `f z ≠ 0` and `‖f z‖ ≤ 1`
on `Metric.ball 0 1`, `‖iteratedDeriv n f 0 / n!‖ < 86587 / 100000`. -/
theorem krzyz_uniform_bound_lt
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_nz : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ < (86587 : ℝ) / 100000 := by
  have hexact := krzyz_uniform_bound_exact f hf_diff hf_nz hf_le n hn
  have hlt : krzyzBoundExact < (86587 : ℝ) / 100000 := by
    simpa [krzyzBoundRat] using krzyzBoundExact_lt_rat
  exact lt_of_le_of_lt hexact hlt

/-- **Explicit rational uniform all-`n` Krzyż coefficient bound (`≤ 86587 / 100000`)**:
for every `n ≥ 1` and every holomorphic `f : 𝔻 → ℂ` satisfying `f z ≠ 0` and `‖f z‖ ≤ 1`
on `Metric.ball 0 1`, `‖iteratedDeriv n f 0 / n!‖ ≤ 86587 / 100000`. -/
theorem krzyz_uniform_bound
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_nz : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ (86587 : ℝ) / 100000 :=
  le_of_lt (krzyz_uniform_bound_lt f hf_diff hf_nz hf_le n hn)

end KrzyzUniformBound
