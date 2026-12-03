module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Shared Definitions for the Uniform All-n Krzyż Coefficient Bound

This module defines the minimal shared objects used across the complex-analytic reduction
and real-analytic oscillation bounds for Krzyż's conjecture:

* `AtomicConfig`: an `N`-atomic singular inner configuration (`N ≥ 1`) with positive weights
  `mass j > 0` and strictly increasing boundary angles `t₀ < t₁ < ... < t_{N-1} < t₀ + 2π`.
* `atomicHerglotz`, `atomicInner`: the Herglotz function and atomic singular inner function
  `f*(z) = exp(-∑ m_j (e^{i t_j} + z) / (e^{i t_j} - z))`.
* `atomicPhase`, `atomicSlope`: the boundary phase `φ(θ) = -∑ m_j cot((θ - t_j)/2)` and its
  positive derivative `φ'(θ) = ∑ m_j / (2 sin²((θ - t_j)/2))`, away from the atom angles
  (`θ` not congruent to `cfg.angle j` modulo `2π`).
* `krzyzBoundExact` and `krzyzBoundRat`: the closed-form uniform upper bound
  `(10/13)(1 - arccos(10/13)/π) + √69/(13π) + 18/(91π) < 86587/100000`.
-/

set_option autoImplicit false

@[expose] public section

namespace KrzyzUniformBound

/-- An `N`-atomic singular inner function configuration (`N ≥ 1`) with positive weights and
strictly increasing boundary angles lying in an interval of length strictly less than `2π`. -/
structure AtomicConfig where
  N : ℕ
  hN : 1 ≤ N
  mass : Fin N → ℝ
  hmass : ∀ j, 0 < mass j
  angle : Fin N → ℝ
  hangle_strict : StrictMono angle
  hangle_span : angle ⟨N - 1, by omega⟩ < angle ⟨0, by omega⟩ + 2 * Real.pi

/-- The smallest atom angle in `cfg`. -/
def AtomicConfig.firstAngle (cfg : AtomicConfig) : ℝ :=
  cfg.angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one cfg.hN⟩

/-- The Herglotz transform of an `N`-atomic positive measure on the unit circle. -/
noncomputable def atomicHerglotz (cfg : AtomicConfig) (z : ℂ) : ℂ :=
  ∑ j : Fin cfg.N,
    (cfg.mass j : ℂ) *
      ((Complex.exp (Complex.I * (cfg.angle j : ℂ)) + z) /
        (Complex.exp (Complex.I * (cfg.angle j : ℂ)) - z))

/-- The `N`-atomic singular inner function `f*(z) = exp(-atomicHerglotz cfg z)`. -/
noncomputable def atomicInner (cfg : AtomicConfig) (z : ℂ) : ℂ :=
  Complex.exp (-atomicHerglotz cfg z)

/-- The boundary phase `φ(θ) = -∑ m_j cot((θ - t_j)/2)` of `atomicInner cfg` on `∂𝔻`,
away from the atom angles (`θ` not congruent to `cfg.angle j` modulo `2π`). -/
noncomputable def atomicPhase (cfg : AtomicConfig) (θ : ℝ) : ℝ :=
  -∑ j : Fin cfg.N,
    cfg.mass j * (Real.cos ((θ - cfg.angle j) / 2) / Real.sin ((θ - cfg.angle j) / 2))

/-- `atomicPhase cfg` is `2π`-periodic. -/
lemma atomicPhase_periodic (cfg : AtomicConfig) :
    Function.Periodic (atomicPhase cfg) (2 * Real.pi) := by
  intro θ
  unfold atomicPhase
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have harg : (θ + 2 * Real.pi - cfg.angle j) / 2 = (θ - cfg.angle j) / 2 + Real.pi := by ring
  rw [harg, Real.cos_add_pi, Real.sin_add_pi, neg_div_neg_eq]

/-- The positive boundary phase derivative `φ'(θ) = ∑ m_j / (2 sin²((θ - t_j)/2))`,
away from the atom angles (`θ` not congruent to `cfg.angle j` modulo `2π`). -/
noncomputable def atomicSlope (cfg : AtomicConfig) (θ : ℝ) : ℝ :=
  ∑ j : Fin cfg.N, cfg.mass j / (2 * (Real.sin ((θ - cfg.angle j) / 2)) ^ 2)

/-- The exact closed-form uniform upper bound (`≈ 0.8658611630`) obtained at truncation
parameter `γ = 100/9`. -/
noncomputable def krzyzBoundExact : ℝ :=
  (10 / 13 : ℝ) * (1 - Real.arccos (10 / 13) / Real.pi) +
    Real.sqrt 69 / (13 * Real.pi) + 18 / (91 * Real.pi)

/-- Explicit rational upper bound (`86587 / 100000 = 0.86587`) exceeding `krzyzBoundExact`. -/
def krzyzBoundRat : ℚ := 86587 / 100000

end KrzyzUniformBound
