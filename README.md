# Uniform all-`n` coefficient bound for Krzyż's conjecture

This standalone Lean 4.35.0 repository proves a closed-form uniform upper bound on the Taylor coefficients of every bounded nonvanishing holomorphic function on the open unit disk `Metric.ball (0 : ℂ) 1`:

$$|a_n| \le \frac{10}{13}\left(1 - \frac{1}{\pi}\arccos\frac{10}{13}\right) + \frac{\sqrt{69}}{13\pi} + \frac{18}{91\pi} < \frac{86587}{100000}$$

for every `n ≥ 1` and every `f : ℂ → ℂ` that is holomorphic on `Metric.ball 0 1` and satisfies `f z ≠ 0` and `‖f z‖ ≤ 1` for all `z ∈ Metric.ball 0 1`.

## Main theorems

`Challenge.lean` states eleven theorems that Palomar Comparator verifies against `Solution.lean`. The three headline coefficient bounds are:

- `KrzyzUniformBound.krzyz_uniform_bound_exact`: proves `‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ krzyzBoundExact`, where `krzyzBoundExact = (10/13) * (1 - Real.arccos (10/13) / Real.pi) + Real.sqrt 69 / (13 * Real.pi) + 18 / (91 * Real.pi) ≈ 0.8658611630`.
- `KrzyzUniformBound.krzyz_uniform_bound_lt`: proves `‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ < (86587 : ℝ) / 100000`.
- `KrzyzUniformBound.krzyz_uniform_bound`: proves `‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ (86587 : ℝ) / 100000`.

The remaining eight compared theorems record each structural stage of the proof:

1. `KrzyzUniformBound.exists_holomorphic_neg_log`: factors any nonconstant bounded nonvanishing holomorphic function on the unit disk as `ζ * exp (-p z)` with `‖ζ‖ = 1`, `(p 0).im = 0`, and `(p z).re > 0`.
2. `KrzyzUniformBound.exists_atomic_dominating_coeff`: dominates the `n`-th Taylor coefficient of `z ↦ exp (-p (ρ * z))` by an `N`-atomic singular inner function (`N ≤ n`) via Carathéodory-Toeplitz spectral decomposition.
3. `KrzyzUniformBound.atomicInner_coeff_eq_cos_integral`: expresses `‖a_n(atomicInner cfg)‖` as a `2π`-periodic boundary cosine integral.
4. `KrzyzUniformBound.krzyz_reduction_to_atomic_cos_integral`: reduces any uniform bound `C ≥ 0` on all bounded nonvanishing holomorphic functions to the same bound on `N`-atomic boundary cosine integrals with `N ≤ n`.
5. `KrzyzUniformBound.cotangent_cauchy_schwarz`: bounds the integral of `atomicSlope cfg` over its `lam`-sublevel set by `lam` times the measure of its `lam`-superlevel set for all `lam > 0`.
6. `KrzyzUniformBound.slopeCumul_ge_sqrt`: proves the layer-cake inequality `slopeCumul cfg n 1 * Real.sqrt γ ≤ slopeCumul cfg n γ` for `n ≥ 1` and `γ ≥ 1`.
7. `KrzyzUniformBound.atomic_cos_integral_le_exact`: proves the uniform bound `≤ krzyzBoundExact` for every `N`-atomic boundary cosine integral with `1 ≤ n` and `N ≤ n`.
8. `KrzyzUniformBound.krzyzBoundExact_lt_rat`: proves `krzyzBoundExact < (krzyzBoundRat : ℝ)`.

All 110 proved statements (14 theorems and 96 lemmas) use only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` outside `Challenge.lean` and zero `native_decide`.

## Background and comparison with prior uniform bounds

Jan G. Krzyż (1968, Problem 1, *Ann. Polon. Math.* 20, p. 314) conjectured that `|a_n| ≤ 2 / e ≈ 0.7357588823` for every `n ≥ 1`, with equality at rotations of `exp(-(1 + z^n)/(1 - z^n))`. Individual indices were proved for `n ≤ 5` classically (`n = 3` by Hummel, Scheinberg, and Zalcman, 1977; `n = 4` by Tan, 1983, and Brown, 1987; `n = 5` by Samaris, 2003) and recently for `n = 6` (Wikström, `arXiv:2610.15206`) and `n = 7` (Xie, `arXiv:2611.00397`, independently verified in Wikström `arXiv:2610.15206v2`).

For uniform upper bounds valid simultaneously for all `n ≥ 1`:

| Bound | Formula | Numerical value | Margin `1 - C` | Share of gap `1 - 2/e` |
| --- | --- | ---: | ---: | ---: |
| Horowitz (1978) | `1 - 1/(3π) + (4/π) sin(1/12)` | `0.9998772379` | `0.0001227621` | `0.05%` |
| Ermers (1990) | `4/5 + (4/π) sin(π/20)` | `0.9991785470` | `0.0008214530` | `0.31%` |
| This formalization | `(10/13)(1 - arccos(10/13)/π) + √69/(13π) + 18/(91π)` | `0.8658611630` | `0.1341388370` | `50.76%` |
| Krzyż conjecture (open) | `2 / e` | `0.7357588823` | `0.2642411177` | `100.00%` |

The proved constant `krzyzBoundExact ≈ 0.8658611630` improves the margin `1 - C` over Ermers (1990) by a factor of `163.29` and over Horowitz (1978) by a factor of `1092.67`. Claimed full proofs of Krzyż's conjecture by S. L. Krushkal (*J. Math. Sci.*, 2022, 2023) are noted as not generally accepted by Wikström (`arXiv:2610.15206v2`), and Instanes, Llinares, and Vukotić (`arXiv:2610.23817`) treat the conjecture as open and cite Horowitz (1978) and Ermers (1990) as the standing uniform all-`n` bounds.

## Repository layout

- `Challenge.lean`: self-contained challenge statements and minimal definitions for Palomar Comparator.
- `Solution.lean`: root solution entry point importing `KrzyzUniformBound`.
- `KrzyzUniformBound.lean`: library barrel file re-exporting all submodules.
- `KrzyzUniformBound/ChallengeDefs.lean`: shared definitions kept byte-identical to the definition prefix of `Challenge.lean`.
- `KrzyzUniformBound/Defs.lean`: re-exports `ChallengeDefs` and proves `2π`-periodicity of `atomicPhase`.
- `KrzyzUniformBound/LogRepresentation.lean`: holomorphic negative-logarithm representation on `Metric.ball 0 1`.
- `KrzyzUniformBound/CaratheodoryToeplitz.lean`: Toeplitz spectral decomposition and atomic domination.
- `KrzyzUniformBound/AtomicBoundaryIntegral.lean`: boundary cosine integral identity and `ρ → 1⁻` reduction.
- `KrzyzUniformBound/SlopeDistribution.lean`: strict convexity of `atomicSlope`, `cotangent_cauchy_schwarz`, continuity of `slopeTail`, and `slopeCumul_ge_sqrt`.
- `KrzyzUniformBound/OscillatoryBounds.lean`: convex oscillation-loss bounds on `{φ' < n}` and `{φ' > n}` and exact maximization at `γ = 100 / 9`.
- `KrzyzUniformBound/NumericBound.lean`: rational enclosure `krzyzBoundExact < 86587 / 100000` and auxiliary inequalities.
- `KrzyzUniformBound/UniformBound.lean`: assembles `krzyz_uniform_bound_exact`, `krzyz_uniform_bound_lt`, and `krzyz_uniform_bound`.
- `PROOF.md`: mathematical exposition of the proof with Lean theorem cross-references.
- `comparator.json`, `formalization.yaml`, `.zenodo.json`: Palomar Comparator and archival metadata.

## Verification

Build the challenge and solution targets with Lean 4.35.0 and run Palomar Comparator:

```bash
lake exe cache get
lake build Challenge Solution
lake comparator --paranoid --inadvisably-no-sandbox --config comparator.json
```

See `PROOF.md` for the full mathematical argument behind each module.
