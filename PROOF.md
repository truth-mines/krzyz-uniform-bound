# Proof account

## Statement

Let `f : ℂ → ℂ` be differentiable on the open unit disk `Metric.ball 0 1`, nowhere zero there, and satisfy `‖f z‖ ≤ 1`. For every positive natural number `n ≥ 1`, the modulus of the `n`-th Taylor coefficient `iteratedDeriv n f 0 / n!` satisfies

`‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ < 85084 / 100000`.

This strict rational inequality is the compared declaration `KrzyzUniformBound.krzyz_uniform_bound_multiband_lt` in `Challenge.lean`. In the solution modules, it is obtained from the tighter closed-form tangent-line profile bound `‖iteratedDeriv n f 0 / n!‖ ≤ krzyzMultiBandExact ≈ 0.8508332193` together with the verified enclosure `krzyzMultiBandExact < 85084 / 100000`. The theorem is a uniform non-sharp upper bound: no sharpness claim and no resolution of Krzyż's conjecture (`2 / e`) are made.

## Lean proof architecture

1. `LogRepresentation.lean` obtains a holomorphic negative logarithm `f = ζ exp(-p)` with `‖ζ‖ = 1` and `Re p > 0` for any nonconstant admissible function, with the constant case handled separately.
2. `CaratheodoryToeplitz.lean` applies a finite Carathéodory–Toeplitz reduction to radially rescaled `exp(-p(ρ z))` to produce a dominating `N`-atomic singular inner configuration (`1 ≤ N ≤ n`).
3. `Defs.lean` defines `AtomicConfig`, its Herglotz transform, its singular inner function, its boundary phase and slope (`atomicPhase`, `atomicSlope`), and the v1 single-cutoff constants (`krzyzBoundExact`, `krzyzBoundRat`).
4. `AtomicBoundaryIntegral.lean` identifies the coefficient modulus of the atomic model with a boundary cosine integral via radial `L¹` convergence (`r → 1⁻`) and reduces the coefficient bound to a uniform bound on those integrals.
5. `SlopeDistribution.lean` establishes strict convexity of `atomicSlope` on each inter-atom interval, level crossings, a cotangent Cauchy–Schwarz inequality, and the superlevel law `I(γ) ≥ √γ · I(1)`.
6. `CoupledMultiBandOscillation.lean` proves the coupled inner-crossing phase cancellation on the base band `(0, M₀)` (halving the base-band boundary penalty from `4 M₀` to `2 M₀` per atom interval), telescopes `min(1, M_K g')` across `K` higher slope bands via Fubini's theorem, applies integral and finite `oscH`-Jensen inequalities, and uses Abel summation with concavity subgradients to bound every atomic cosine integral by the tangent line of `coupledMultiBandProfile` on `[1 / 2, 1]`.
7. `CoupledNumericBound.lean` validates the 11-cutoff (`K = 10`) rational schedule `s = (7/2, 13/4, 3, 14/5, 13/5, 12/5, 11/5, 2, 9/5, 31/20, 27/20)` at tangent basepoint `x₀ = 29753 / 40000`, defines `krzyzMultiBandExact`, and proves `0 ≤ krzyzMultiBandExact`, `krzyzMultiBandExact < 85084 / 100000`, `krzyzMultiBandExact < 851 / 1000`, and `krzyzMultiBandExact < krzyzBoundExact` using alternating degree-6/8/9 Taylor polynomial bounds for sine and cosine (with no external numerical axioms or native computation).
8. `OscillatoryBounds.lean` and `NumericBound.lean` retain the v1 single-cutoff (`γ = 100 / 9`) proof of `krzyzBoundExact < 86587 / 100000` (whose shared helpers such as `oscH`, `oscPsi`, and `atomic_cos_integral_le_exact` are also used or compared against in v2).
9. `KrzyzUniformBound.lean` assembles `krzyz_uniform_bound_multiband_exact`, `krzyz_uniform_bound_multiband_lt` (the compared theorem), the corollaries `krzyz_uniform_bound_multiband`, `krzyz_uniform_bound_lt_three_digit`, and `krzyz_eighth_coefficient_bound_lt`, and the backward-compatible v1 theorems.

The argument is checked by Lean's kernel using only `propext`, `Classical.choice`, and `Quot.sound`. The Challenge module imports `Mathlib` alone and uses no custom definitions; its single theorem body deliberately contains a `sorry` as Comparator's statement module, while the Solution declaration is completely proved.

## Limitations

The assumptions are phrased using `DifferentiableOn` over `Metric.ball 0 1`, encoding holomorphy on the open unit disk. The bound `85084 / 100000` is strictly weaker than the conjectured sharp value `2 / e ≈ 0.7357588823`. The development provides an upper bound only and includes no equality or extremal classification.
