module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Shared Core Definitions for the Uniform All-n Krzyż Coefficient Bound

Minimal Mathlib-only definitions referenced by the headline theorems in `Challenge.lean`.
Keep imports and declarations byte-identical with `Challenge.lean`.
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
  hangle_span :
    angle ⟨N - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) Nat.zero_lt_one⟩ <
      angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩ + 2 * Real.pi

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

/-- The positive boundary phase derivative `φ'(θ) = ∑ m_j / (2 sin²((θ - t_j)/2))`,
away from the atom angles (`θ` not congruent to `cfg.angle j` modulo `2π`). -/
noncomputable def atomicSlope (cfg : AtomicConfig) (θ : ℝ) : ℝ :=
  ∑ j : Fin cfg.N, cfg.mass j / (2 * (Real.sin ((θ - cfg.angle j) / 2)) ^ 2)

/-- Normalized tail distribution `S(t) = (1/(2π)) · |{θ ∈ (t₀, t₀ + 2π) : φ'(θ) > t n}|`. -/
noncomputable def slopeTail (cfg : AtomicConfig) (n : ℕ) (t : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    (MeasureTheory.volume {θ ∈ Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) |
      t * (n : ℝ) < atomicSlope cfg θ}).toReal

/-- Cumulative integral `I(t) = ∫_0^t S(u) du`. -/
noncomputable def slopeCumul (cfg : AtomicConfig) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, slopeTail cfg n u

/-- The exact closed-form uniform upper bound (`≈ 0.8658611630`) obtained at truncation
parameter `γ = 100/9`. -/
noncomputable def krzyzBoundExact : ℝ :=
  (10 / 13 : ℝ) * (1 - Real.arccos (10 / 13) / Real.pi) +
    Real.sqrt 69 / (13 * Real.pi) + 18 / (91 * Real.pi)

/-- Explicit rational upper bound (`86587 / 100000 = 0.86587`) exceeding `krzyzBoundExact`. -/
def krzyzBoundRat : ℚ := 86587 / 100000

end KrzyzUniformBound
