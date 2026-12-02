module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Uniform All-n Coefficient Bound for Krzyż's Conjecture

Standalone Lean 4.35.0 challenge statements for Palomar Comparator verification.

Jan Krzyż (1968) conjectured that if `f(z) = ∑_{n=0}^∞ a_n z^n` is holomorphic on the open unit
disk `𝔻 = Metric.ball 0 1` with `f z ≠ 0` and `‖f z‖ ≤ 1`, then `‖a_n‖ ≤ 2 / e ≈ 0.7357588823`
for every `n ≥ 1`. This challenge states eleven theorems establishing the closed-form uniform
all-`n` bound
`‖a_n‖ ≤ (10/13)(1 - arccos(10/13)/π) + √69/(13π) + 18/(91π) ≈ 0.8658611630 < 86587 / 100000`,
together with the complex-analytic Carathéodory-Toeplitz reduction and real-analytic oscillation
inequalities underlying its proof:

1. `KrzyzUniformBound.exists_holomorphic_neg_log`
2. `KrzyzUniformBound.exists_atomic_dominating_coeff`
3. `KrzyzUniformBound.atomicInner_coeff_eq_cos_integral`
4. `KrzyzUniformBound.krzyz_reduction_to_atomic_cos_integral`
5. `KrzyzUniformBound.cotangent_cauchy_schwarz`
6. `KrzyzUniformBound.slopeCumul_ge_sqrt`
7. `KrzyzUniformBound.atomic_cos_integral_le_exact`
8. `KrzyzUniformBound.krzyzBoundExact_lt_rat`
9. `KrzyzUniformBound.krzyz_uniform_bound_exact`
10. `KrzyzUniformBound.krzyz_uniform_bound_lt`
11. `KrzyzUniformBound.krzyz_uniform_bound`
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

section HeadlineTheorems

/-- Every bounded nonvanishing holomorphic function on the open unit disk is either constant
(hence has vanishing `n`-th derivative at `0` for all `n ≥ 1`) or factors as `ζ * exp (-p z)`
with `‖ζ‖ = 1`, `p` holomorphic on the unit disk, `(p 0).im = 0`, and strictly positive real
part on the unit disk. -/
theorem exists_holomorphic_neg_log
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_nz : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) :
    (∀ n : ℕ, 1 ≤ n → iteratedDeriv n f 0 = 0) ∨
      ∃ (ζ : ℂ) (p : ℂ → ℂ),
        ‖ζ‖ = 1 ∧
        DifferentiableOn ℂ p (Metric.ball 0 1) ∧
        (p 0).im = 0 ∧
        (∀ z ∈ Metric.ball 0 1, 0 < (p z).re) ∧
        (∀ z ∈ Metric.ball 0 1, f z = ζ * Complex.exp (-p z)) := by
  sorry

/-- For a holomorphic function `p` on the unit disk with `(p 0).im = 0` and `(p z).re > 0`, and
any radius `0 < ρ < 1`, the `n`-th Taylor coefficient of `z ↦ exp (-p (ρ * z))` either vanishes
or is dominated in modulus by the `n`-th Taylor coefficient of an `N`-atomic singular inner
function with `N ≤ n`. -/
theorem exists_atomic_dominating_coeff
    (p : ℂ → ℂ)
    (hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hp_im0 : (p 0).im = 0)
    (hp_re : ∀ z ∈ Metric.ball 0 1, 0 < (p z).re)
    (n : ℕ) (hn : 1 ≤ n) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    iteratedDeriv n (fun z => Complex.exp (-p ((ρ : ℂ) * z))) 0 = 0 ∨
      ∃ cfg : AtomicConfig, cfg.N ≤ n ∧
        ‖iteratedDeriv n (fun z => Complex.exp (-p ((ρ : ℂ) * z))) 0 / (n.factorial : ℂ)‖ ≤
          ‖iteratedDeriv n (atomicInner cfg) 0 / (n.factorial : ℂ)‖ := by
  sorry

/-- The modulus of the `n`-th Taylor coefficient of an `N`-atomic singular inner function
equals the boundary cosine integral `(1 / (2π)) * ∫ cos (atomicPhase cfg θ - n * θ - θ₀) dθ`
for a suitable phase rotation `θ₀`. -/
theorem atomicInner_coeff_eq_cos_integral
    (cfg : AtomicConfig) (n : ℕ) :
    ∃ θ₀ : ℝ,
      ‖iteratedDeriv n (atomicInner cfg) 0 / (n.factorial : ℂ)‖ =
        (1 / (2 * Real.pi)) *
          ∫ θ in cfg.firstAngle..(cfg.firstAngle + 2 * Real.pi),
            Real.cos (atomicPhase cfg θ - (n : ℝ) * θ - θ₀) := by
  sorry

/-- Any uniform upper bound `C ≥ 0` on the boundary cosine integrals of `N`-atomic singular
inner functions (`N ≤ n`) automatically yields the same upper bound `C` on
`‖iteratedDeriv n f 0 / n!‖` for every bounded nonvanishing holomorphic function `f : 𝔻 → ℂ`
with `‖f z‖ ≤ 1`. -/
theorem krzyz_reduction_to_atomic_cos_integral
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_nz : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) (C : ℝ) (hC0 : 0 ≤ C)
    (hatom : ∀ (cfg : AtomicConfig), cfg.N ≤ n → ∀ θ₀ : ℝ,
      (1 / (2 * Real.pi)) *
        ∫ θ in cfg.firstAngle..(cfg.firstAngle + 2 * Real.pi),
          Real.cos (atomicPhase cfg θ - (n : ℝ) * θ - θ₀) ≤ C) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ C := by
  sorry

/-- Cotangent-Cauchy-Schwarz inequality: for every `lam > 0`, the integral of `atomicSlope cfg`
over its `lam`-sublevel set is bounded by `lam` times the measure of its `lam`-superlevel set. -/
theorem cotangent_cauchy_schwarz (cfg : AtomicConfig) (lam : ℝ) (hlam : 0 < lam) :
    ∫ θ in {θ ∈ Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) |
        atomicSlope cfg θ ≤ lam}, atomicSlope cfg θ ≤
      lam * (MeasureTheory.volume {θ ∈ Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) |
        lam < atomicSlope cfg θ}).toReal := by
  sorry

/-- Layer-cake differential inequality: `I(1) √γ ≤ I(γ)` for `n ≥ 1` and `γ ≥ 1`. -/
theorem slopeCumul_ge_sqrt (cfg : AtomicConfig) (n : ℕ) (hn : 1 ≤ n)
    (γ : ℝ) (hγ : 1 ≤ γ) :
    slopeCumul cfg n 1 * Real.sqrt γ ≤ slopeCumul cfg n γ := by
  sorry

/-- Uniform all-`n` oscillatory cosine-integral upper bound for any `N`-atomic singular inner
configuration (`1 ≤ n`, `N ≤ n`). -/
theorem atomic_cos_integral_le_exact
    (cfg : AtomicConfig) (n : ℕ) (hn : 1 ≤ n) (hN : cfg.N ≤ n) (θ₀ : ℝ) :
    (1 / (2 * Real.pi)) *
      ∫ θ in cfg.firstAngle..(cfg.firstAngle + 2 * Real.pi),
        Real.cos (atomicPhase cfg θ - (n : ℝ) * θ - θ₀) ≤ krzyzBoundExact := by
  sorry

/-- The exact closed-form constant `krzyzBoundExact` is strictly less than `86587 / 100000`. -/
theorem krzyzBoundExact_lt_rat : krzyzBoundExact < (krzyzBoundRat : ℝ) := by
  sorry

/-- Closed-form uniform all-`n` Krzyż coefficient bound: for every `n ≥ 1` and every
holomorphic `f : 𝔻 → ℂ` satisfying `f z ≠ 0` and `‖f z‖ ≤ 1` on `Metric.ball 0 1`,
the `n`-th Taylor coefficient `a_n = iteratedDeriv n f 0 / n!` satisfies
`‖a_n‖ ≤ (10/13)(1 - arccos(10/13)/π) + √69/(13π) + 18/(91π) ≈ 0.8658611630`. -/
theorem krzyz_uniform_bound_exact
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_nz : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ krzyzBoundExact := by
  sorry

/-- Strict explicit rational uniform all-`n` Krzyż coefficient bound (`< 86587 / 100000`):
for every `n ≥ 1` and every holomorphic `f : 𝔻 → ℂ` satisfying `f z ≠ 0` and `‖f z‖ ≤ 1`
on `Metric.ball 0 1`, `‖iteratedDeriv n f 0 / n!‖ < 86587 / 100000`. -/
theorem krzyz_uniform_bound_lt
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_nz : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ < (86587 : ℝ) / 100000 := by
  sorry

/-- Explicit rational uniform all-`n` Krzyż coefficient bound (`≤ 86587 / 100000`):
for every `n ≥ 1` and every holomorphic `f : 𝔻 → ℂ` satisfying `f z ≠ 0` and `‖f z‖ ≤ 1`
on `Metric.ball 0 1`, `‖iteratedDeriv n f 0 / n!‖ ≤ 86587 / 100000`. -/
theorem krzyz_uniform_bound
    (f : ℂ → ℂ)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_nz : ∀ z ∈ Metric.ball 0 1, f z ≠ 0)
    (hf_le : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ (86587 : ℝ) / 100000 := by
  sorry

end HeadlineTheorems

end KrzyzUniformBound
