# Uniform coefficient bound (`< 85084/100000`) for Krzyż's conjecture

This repository formalizes an explicit uniform upper bound for every positive-order Taylor coefficient of a holomorphic function on the open unit disk that is nonvanishing and bounded in modulus by one.

For `f : ℂ → ℂ` holomorphic on `Metric.ball 0 1`, with `f z ≠ 0` and `‖f z‖ ≤ 1` there, the coefficient `a_n = iteratedDeriv n f 0 / n!` satisfies, for every `n ≥ 1`,

```text
‖iteratedDeriv n f 0 / n!‖ < 85084 / 100000.
```

The proof establishes the tighter explicit closed-form constant `krzyzMultiBandExact ≈ 0.8508332193 < 85084 / 100000` (improving on version 1 of `PALOMAR-2026-12-03-000074`, whose single-cutoff constant was `krzyzBoundExact ≈ 0.8658611630 < 86587 / 100000`). This is a non-sharp uniform estimate: it improves the margin `1 - C` over Ermers's classical bound by a factor of `181.59` and closes `56.45%` of the gap between `1` and `2 / e`, but it does not prove Krzyż's conjectured sharp bound `2 / e ≈ 0.7357588823`, nor does it settle the conjecture for any new index.

## Historical context

The conjecture was posed by Jan G. Krzyż in 1968. Classical uniform all-`n` estimates stood at Horowitz (1978, `1 - 1/(3π) + (4/π) sin(1/12) ≈ 0.9998772379`) and Ermers (1990, `4/5 + (4/π) sin(π/20) ≈ 0.9991785470`). Fixed indices have been settled in the published literature through `n = 5` and in recent computer-assisted preprints for `n = 6` (Wikström, `arXiv:2610.15206v2`, which also independently verifies `n = 7`) and `n = 7` (Xie, `arXiv:2611.00397v1`). Every individual index `n ≥ 8` and the all-index conjecture remain open (published claims by Krushkal are not generally accepted in the recent literature).

## Proof outline

1. **Complex-analytic reduction** (`LogRepresentation.lean`, `CaratheodoryToeplitz.lean`, `AtomicBoundaryIntegral.lean`): for nonconstant admissible `f`, `-log f` has positive real part, and a finite Carathéodory–Toeplitz reduction dominates `|a_n|` by the boundary cosine integral of an `N`-atomic singular inner function (`1 ≤ N ≤ n`), whose phase derivative `atomicSlope` is a positive sum of cotangent-kernel terms.
2. **Slope distribution** (`SlopeDistribution.lean`): strict convexity of `atomicSlope` on each inter-atom interval and a cotangent Cauchy–Schwarz inequality yield the extremal square-root law `I(γ) ≥ √γ · I(1)` for the superlevel distribution.
3. **Coupled inner-crossing cancellation and ten-band Fubini decomposition** (`CoupledMultiBandOscillation.lean`): on each inter-atom interval, keeping the inner level-crossing endpoint sines `sin g(c_L)` and `-sin g(c_R)` explicit on the base band `(0, M₀)` cancels them against the sublevel phase change, halving the base-band boundary penalty from `4 M₀` to `2 M₀`. Telescoping `min(1, M_K g')` across `K = 10` higher slope layers and applying an `oscH`-convexity subgradient inequality with Abel summation reduces the `(K + 1)`-variable layer program to a concave one-variable profile `coupledMultiBandProfile`.
4. **Rational tangent-line enclosure** (`CoupledNumericBound.lean`): instantiating the 11-cutoff rational schedule `s = (7/2, 13/4, 3, 14/5, 13/5, 12/5, 11/5, 2, 9/5, 31/20, 27/20)` at tangent basepoint `x₀ = 29753 / 40000` and bounding the trigonometric terms by elementary alternating Taylor polynomials proves `0 ≤ krzyzMultiBandExact < 85084 / 100000` and `krzyzMultiBandExact < krzyzBoundExact`, using only Lean's standard kernel without external numerical axioms or native computation.

## Compared statement and additional theorems

The compared Comparator statement in `Challenge.lean` (listed in `comparator.json`) is `KrzyzUniformBound.krzyz_uniform_bound_multiband_lt` (`‖iteratedDeriv n f 0 / n!‖ < 85084 / 100000`).

The solution modules (`KrzyzUniformBound/KrzyzUniformBound.lean` and `KrzyzUniformBound/CoupledNumericBound.lean`) also prove the tighter intermediate closed-form bound `KrzyzUniformBound.krzyz_uniform_bound_multiband_exact` (`≤ krzyzMultiBandExact`), the rational corollaries `krzyz_uniform_bound_multiband` (`≤ 85084 / 100000`), `krzyz_uniform_bound_lt_three_digit` (`< 851 / 1000`), and `krzyz_eighth_coefficient_bound_lt` (`n = 8`), the strict comparison `krzyzMultiBandExact_lt_krzyzBoundExact`, and the retained v1 single-cutoff bounds (`krzyz_uniform_bound_exact`, `krzyz_uniform_bound_lt`, `krzyz_uniform_bound`). These additional declarations are not separate Comparator headline statements.

## Build

```sh
lake build Challenge Solution
```

`comparator.json` compares `Challenge` with `Solution` using only `propext`, `Classical.choice`, and `Quot.sound`.

## Sources and related formalization

- Companion manuscript: T. Tanaka, *A Kernel-Verified Uniform Bound of 0.85084 for the Krzyż Coefficient Problem*, Hexagon deposit `hexagon:2612.00913v1` (December 2026), <https://hexagonmath.org/2612.00913v1> (newly deposited companion write-up; may not be independently fetchable prior to Hexagon public release).
- Prior formalization (version 1 of this entry): Palomar Registry `PALOMAR-2026-12-03-000074` v1 (`truth-mines/krzyz-uniform-bound` commit `5226a3e129c790977812b437ae7e06d0161bdffa`, single-cutoff bound `< 86587 / 100000`).
- J. Krzyż, “Coefficient problem for bounded non-vanishing functions,” *Annales Polonici Mathematici* 20(3) (1968), 314 (Problem 1).
- C. Horowitz, “Coefficients of nonvanishing functions in H∞,” *Israel Journal of Mathematics* 30(3) (1978), 285–291. [doi:10.1007/BF02761076](https://doi.org/10.1007/BF02761076).
- R. Ermers, *Coefficient Estimates for Bounded Nonvanishing Functions*, Ph.D. thesis, Katholieke Universiteit Nijmegen, 1990, 88 pp.
- M. J. Martín, E. T. Sawyer, I. Uriarte-Tuero, and D. Vukotić, “The Krzyż conjecture revisited,” *Advances in Mathematics* 273 (2015), 716–745. [doi:10.1016/j.aim.2014.12.031](https://doi.org/10.1016/j.aim.2014.12.031).
- F. Wikström, “A computer-assisted proof of Krzyż's conjecture for the sixth coefficient,” `arXiv:2610.15206v2` (2026). <https://arxiv.org/abs/2610.15206v2>.
- X. Xie, “Krzyż's conjecture for the seventh coefficient,” `arXiv:2611.00397v1` (2026). <https://arxiv.org/abs/2611.00397v1>.

## Authorship and review

Toru Tanaka is the human author and responsible maintainer. AI assistance was used in Lean formalization work and automated audits. The recorded pre-submission review is agent-assisted and mechanical; no independent human mathematical peer review is claimed. Released under the MIT license (`LICENSE`).
