# Proof account

## Statement

Let `f : ℂ → ℂ` be differentiable on the open unit disk, nowhere zero there, and satisfy `‖f z‖ ≤ 1`. For each positive natural number `n`, the modulus of the Taylor coefficient `iteratedDeriv n f 0 / n!` is at most

`(10 / 13) * (1 - arccos (10 / 13) / π) + √69 / (13π) + 18 / (91π)`.

The closed-form constant is strictly below `86587/100000`. The theorem is a uniform non-sharp upper bound. No sharpness claim and no resolution of the full Krzyż conjecture are made.

## Lean proof architecture

1. `LogRepresentation.lean` obtains a holomorphic negative logarithm for an admissible function, with the constant case handled separately.
2. `CaratheodoryToeplitz.lean` uses finite positive-real-part data and a Toeplitz matrix representation to produce an atomic dominating coefficient model.
3. `Defs.lean` defines the positive atomic configuration, its Herglotz transform, its singular-inner function, and its boundary phase and slope.
4. `AtomicBoundaryIntegral.lean` identifies the coefficient modulus of the atomic model with a boundary cosine integral and reduces the original coefficient estimate to a bound for these integrals.
5. `SlopeDistribution.lean` develops periodicity, atom-free intervals, slope distribution estimates, and the associated integral inequalities.
6. `OscillatoryBounds.lean` bounds oscillation loss interval by interval, handles low- and high-mass ranges, and optimizes the resulting expression to the exact closed form.
7. `NumericBound.lean` proves nonnegativity and the strict rational comparison by elementary polynomial estimates for sine and cosine, avoiding numerical axioms or native computation.
8. `KrzyzUniformBound.lean` assembles the exact theorem and derives the strict and weak rational corollaries.

The argument is checked by Lean's kernel. The standalone package imports Mathlib for the statement and proof development; the Challenge imports Mathlib alone. The compared Challenge theorem deliberately contains a `sorry`, as Comparator's statement module, while the solution declaration is fully proved.

## Limitations

The assumptions are phrased using `DifferentiableOn` over `Metric.ball 0 1`; they encode holomorphy on the open unit disk. The result is weaker than the conjectured coefficient bound `2/e`. It is an upper bound only and includes no equality classification.
