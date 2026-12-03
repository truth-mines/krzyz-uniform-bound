# Uniform coefficient bound for Krzyż's conjecture

This repository formalizes an explicit uniform upper bound for every positive-order Taylor coefficient of a holomorphic function on the unit disk that is nonvanishing and bounded in modulus by one.

For `f : ℂ → ℂ` holomorphic on `Metric.ball 0 1`, with `f z ≠ 0` and `‖f z‖ ≤ 1` there, the coefficient `iteratedDeriv n f 0 / n!` satisfies, for every `n ≥ 1`,

```text
‖iteratedDeriv n f 0 / n!‖ ≤
  (10/13) (1 - arccos(10/13)/π) + √69/(13π) + 18/(91π).
```

The bound is strictly less than `86587/100000`. This is a non-sharp uniform estimate; it does not prove Krzyż's conjectured sharp bound `2/e`, nor does it settle the conjecture. The conjecture was introduced by Jan G. Krzyż in 1968. The classical uniform estimates of Horowitz and Ermers were below `1` but above this explicit constant. Recent work establishes the conjectured sharp value for particular coefficient indices, including the sixth and seventh, while the all-index conjecture remains open.

## Proof outline

The formal proof represents the negative logarithm of a bounded nonvanishing holomorphic function by a function with positive real part. A finite Carathéodory–Toeplitz reduction then bounds its coefficient by an atomic singular-inner model. For an atomic model, the boundary coefficient is expressed as a cosine integral whose phase derivative is a positive sum of cotangent-kernel terms. The development bounds the oscillation loss across the atom-free intervals and optimizes the resulting one-variable expression. Elementary Taylor inequalities for sine and cosine establish the final comparison of the closed form with `86587/100000`.

The main compared statement is `KrzyzUniformBound.krzyz_uniform_bound_exact` in `Challenge.lean`. The strict rational corollary `KrzyzUniformBound.krzyz_uniform_bound_lt` and the weak rational corollary `KrzyzUniformBound.krzyz_uniform_bound` are proved in the solution modules but are not separate Comparator headline statements.

## Build

```sh
lake build Challenge Solution
```

`comparator.json` compares the Challenge statement with the solution using only `propext`, `Classical.choice`, and `Quot.sound`.

## Sources

- J. Krzyż, “Coefficient problem for non-vanishing functions,” *Annales Polonici Mathematici* 20 (1968), 314–316. This is the original problem statement.
- C. Horowitz, “Coefficients of nonvanishing functions in H∞,” *Israel Journal of Mathematics* 30(3) (1978), 285–291. [doi:10.1007/BF02761076](https://doi.org/10.1007/BF02761076).
- R. Ermers, *Coefficient Estimates for Bounded Nonvanishing Functions*, Ph.D. thesis, Katholieke Universiteit Nijmegen, 1990, 88 pp.
- M. J. Martín, E. T. Sawyer, I. Uriarte-Tuero, and D. Vukotić, “The Krzyż conjecture revisited,” *Advances in Mathematics* 273 (2015), 716–745. [doi:10.1016/j.aim.2014.12.031](https://doi.org/10.1016/j.aim.2014.12.031).
- F. Wikström, “A computer-assisted proof of Krzyż's conjecture for the sixth coefficient,” arXiv:2610.15206 (2026). <https://arxiv.org/abs/2610.15206>.
- X. Xie, “Krzyż's conjecture for the seventh coefficient,” arXiv:2611.00397 (2026). <https://arxiv.org/abs/2611.00397>.

## Authorship and review

Toru Tanaka is the human author and responsible maintainer. AI assistance was used in Lean formalization work and automated audits. The recorded review is agent-assisted and mechanical; no independent human mathematical peer review is claimed.
