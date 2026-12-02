module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import KrzyzUniformBound.Defs

/-!
# Carathéodory–Toeplitz Reduction to Atomic Singular Inner Functions

Given a holomorphic function `p` on the open unit disk with `(p 0).im = 0` and `(p z).re > 0`,
and a radius `0 < ρ < 1`, the `n + 1` Taylor coefficients of orders `0` through `n` of
`p_ρ(z) = p (ρ * z)` determine a strictly positive-definite `(n + 1) × (n + 1)` Hermitian
Toeplitz matrix `T`. Subtracting its smallest eigenvalue `lamMin > 0` yields a singular
positive-semidefinite Toeplitz matrix `T'` of rank `N ≤ n`:

* If `N = 0` (`T' = 0`), then all positive-order Taylor coefficients of `p_ρ` up to order `n`
  vanish, giving `iteratedDeriv n (exp (-p_ρ)) 0 = 0`.
* If `1 ≤ N ≤ n`, then `T'` admits an `N`-atomic spectral representation on the unit circle,
  yielding an `N`-atomic configuration `cfg` (`N ≤ n`) such that matching derivatives at `0` up
  to order `n` gives
  `‖iteratedDeriv n (exp (-p_ρ)) 0 / n!‖ ≤ ‖iteratedDeriv n (atomicInner cfg) 0 / n!‖`.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators Matrix ComplexOrder InnerProductSpace

namespace KrzyzUniformBound

private noncomputable def circleFourier (u : ℝ → ℝ) (k : ℤ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (u θ : ℂ) * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)

private lemma star_circleFourier (u : ℝ → ℝ) (k : ℤ) :
    star (circleFourier u k) = circleFourier u (-k) := by
  simp only [circleFourier, Complex.star_def, map_mul, map_div₀, map_one, map_ofNat,
    Complex.conj_ofReal]
  rw [← intervalIntegral.intervalIntegral_conj]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp [mul_assoc]

private lemma integral_exp_int_mul_I (m : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hmC : (m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ =>
      Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) / ((m : ℂ) * Complex.I)
    have hderiv :
        ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt F (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      intro θ _
      have hlin :
          HasDerivAt (fun t : ℝ => (m : ℂ) * (t : ℂ) * Complex.I) ((m : ℂ) * Complex.I) θ := by
        have hcast_deriv : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
        have hmul_deriv := (hcast_deriv.const_mul (m : ℂ)).mul_const Complex.I
        simpa [mul_assoc] using hmul_deriv
      have hexp := hlin.cexp
      have hdiv := hexp.div_const ((m : ℂ) * Complex.I)
      have hval :
          Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) * ((m : ℂ) * Complex.I) /
              ((m : ℂ) * Complex.I) =
            Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) :=
        mul_div_cancel_right₀ _ hmC
      simpa [F, hval] using hdiv
    have hcont :
        Continuous (fun θ : ℝ => Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hper :
        Complex.exp ((m : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I) = 1 := by
      have harg :
          (m : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    dsimp only [F]
    push_cast
    rw [hper]
    simp

private lemma fourier_taylor_coeff_of_herglotz
    (q : ℂ → ℂ) (hq : DifferentiableOn ℂ q (Metric.closedBall 0 1)) (hq_im : (q 0).im = 0) :
    let u : ℝ → ℝ := fun θ => (q (Complex.exp ((θ : ℂ) * Complex.I))).re
    q 0 = circleFourier u 0 ∧
      ∀ k : ℕ, 1 ≤ k → iteratedDeriv k q 0 / (k.factorial : ℂ) = 2 * circleFourier u (k : ℤ) := by
  intro u
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hcircle_mem : ∀ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro θ
    simp [Metric.mem_closedBall, Complex.norm_exp_ofReal_mul_I]
  have hq_cont_circle : Continuous (fun θ : ℝ => q (Complex.exp ((θ : ℂ) * Complex.I))) := by
    have hmap : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
    exact hq.continuousOn.comp_continuous hmap hcircle_mem
  have hcauchy :
      ∀ k : ℕ,
        iteratedDeriv k q 0 / (k.factorial : ℂ) =
          (1 / (2 * Real.pi : ℂ)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              q (Complex.exp ((θ : ℂ) * Complex.I)) *
                Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) := by
    intro k
    have hci := hq.circleIntegral_one_div_sub_center_pow_smul zero_lt_one k
    have hrew :
        (∮ z in C(0, 1), (1 / (z - 0) ^ (k + 1)) • q z) =
          Complex.I *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              q (Complex.exp ((θ : ℂ) * Complex.I)) *
                Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [circleIntegral, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hcm : circleMap 0 1 θ = Complex.exp ((θ : ℂ) * Complex.I) := by
        simp [circleMap]
      have hdcm : deriv (circleMap 0 1) θ = Complex.exp ((θ : ℂ) * Complex.I) * Complex.I := by
        simp [deriv_circleMap, circleMap]
      rw [hcm, hdcm]
      have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      have hpow :
          Complex.exp ((θ : ℂ) * Complex.I) *
              (Complex.exp ((θ : ℂ) * Complex.I) ^ (k + 1))⁻¹ =
            Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hexp_ne, one_mul]
        rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
        congr 1
        ring
      simp only [sub_zero, smul_eq_mul, one_div]
      calc
        Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
            ((Complex.exp ((θ : ℂ) * Complex.I) ^ (k + 1))⁻¹ *
              q (Complex.exp ((θ : ℂ) * Complex.I)))
            = Complex.I *
                (q (Complex.exp ((θ : ℂ) * Complex.I)) *
                  (Complex.exp ((θ : ℂ) * Complex.I) *
                    (Complex.exp ((θ : ℂ) * Complex.I) ^ (k + 1))⁻¹)) := by ring
        _ = Complex.I *
              (q (Complex.exp ((θ : ℂ) * Complex.I)) *
                Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)) := by rw [hpow]
    rw [hrew] at hci
    simp only [smul_eq_mul] at hci
    have hmul :
        (2 * Real.pi * Complex.I : ℂ) * (iteratedDeriv k q 0 / (k.factorial : ℂ)) =
          Complex.I *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              q (Complex.exp ((θ : ℂ) * Complex.I)) *
                Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) := by
      calc
        (2 * Real.pi * Complex.I : ℂ) * (iteratedDeriv k q 0 / (k.factorial : ℂ))
            = (2 * Real.pi * Complex.I / (k.factorial : ℂ)) * iteratedDeriv k q 0 := by ring
        _ = Complex.I *
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                q (Complex.exp ((θ : ℂ) * Complex.I)) *
                  Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) := hci.symm
    have hcancel :
        (2 * Real.pi : ℂ) * (iteratedDeriv k q 0 / (k.factorial : ℂ)) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            q (Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      calc
        Complex.I * ((2 * Real.pi : ℂ) * (iteratedDeriv k q 0 / (k.factorial : ℂ)))
            = (2 * Real.pi * Complex.I : ℂ) * (iteratedDeriv k q 0 / (k.factorial : ℂ)) := by ring
        _ = Complex.I *
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                q (Complex.exp ((θ : ℂ) * Complex.I)) *
                  Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) := hmul
    rw [← hcancel]
    field_simp [h2pi_ne]
  constructor
  · have hcauchy_zero := hcauchy 0
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, Nat.cast_zero,
      neg_zero, zero_mul, Complex.exp_zero, mul_one] at hcauchy_zero
    have hre :
        (q 0).re =
          (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ := by
      have hre_eq :
          (q 0).re =
            ((1 / (2 * Real.pi : ℂ)) *
              ∫ θ in (0 : ℝ)..(2 * Real.pi), q (Complex.exp ((θ : ℂ) * Complex.I))).re :=
        congrArg Complex.re hcauchy_zero
      have hreal : (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
      rw [hreal, Complex.re_ofReal_mul] at hre_eq
      have hre_int :=
        intervalIntegral.intervalIntegral_re (f := fun θ : ℝ => q (Complex.exp ((θ : ℂ) * Complex.I)))
          (a := 0) (b := 2 * Real.pi) (μ := MeasureTheory.volume)
          (hq_cont_circle.intervalIntegrable _ _)
      simpa [u] using hre_eq.trans (congrArg (fun x => (1 / (2 * Real.pi)) * x) hre_int.symm)
    apply Complex.ext
    · simp only [circleFourier, Int.cast_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]
      have hreal : (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
      rw [hreal, Complex.re_ofReal_mul, intervalIntegral.integral_ofReal, Complex.ofReal_re]
      exact hre
    · simp only [circleFourier, Int.cast_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]
      have hreal : (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
      rw [hreal, Complex.im_ofReal_mul, intervalIntegral.integral_ofReal, Complex.ofReal_im,
        mul_zero]
      exact hq_im
  · intro k hk
    have hpos_int :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
            q (Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) = 0 := by
      have hg_diff :
          DifferentiableOn ℂ (fun z => z ^ (k - 1) * q z) (Metric.closedBall 0 1) :=
        ((differentiableOn_id.pow (k - 1)).mul hq)
      have hzero :=
        (hg_diff.mono Metric.closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero
          zero_le_one
      have hrew :
          (∮ z in C(0, 1), z ^ (k - 1) * q z) =
            Complex.I *
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                q (Complex.exp ((θ : ℂ) * Complex.I)) *
                  Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [circleIntegral, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have hcm : circleMap 0 1 θ = Complex.exp ((θ : ℂ) * Complex.I) := by
          simp [circleMap]
        have hdcm : deriv (circleMap 0 1) θ = Complex.exp ((θ : ℂ) * Complex.I) * Complex.I := by
          simp [deriv_circleMap, circleMap]
        rw [hcm, hdcm]
        have hpow :
            Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) ^ (k - 1) =
              Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) := by
          rw [← pow_succ', Nat.sub_add_cancel hk, ← Complex.exp_nat_mul]
          congr 1
          ring
        simp only [smul_eq_mul]
        calc
          Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
              (Complex.exp ((θ : ℂ) * Complex.I) ^ (k - 1) *
                q (Complex.exp ((θ : ℂ) * Complex.I)))
              = Complex.I *
                  (q (Complex.exp ((θ : ℂ) * Complex.I)) *
                    (Complex.exp ((θ : ℂ) * Complex.I) *
                      Complex.exp ((θ : ℂ) * Complex.I) ^ (k - 1))) := by ring
          _ = Complex.I *
                (q (Complex.exp ((θ : ℂ) * Complex.I)) *
                  Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) := by rw [hpow]
      rw [hrew] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero
    have hconj_int :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
            starRingEnd ℂ (q (Complex.exp ((θ : ℂ) * Complex.I))) *
              Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)) = 0 := by
      have hstar := congrArg (starRingEnd ℂ) hpos_int
      rw [map_zero, ← intervalIntegral.intervalIntegral_conj] at hstar
      convert hstar using 1
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [map_mul, ← Complex.exp_conj]
      congr 2
      simp [mul_assoc]
    have hint_pos :
        IntervalIntegrable
          (fun θ : ℝ =>
            q (Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I))
          MeasureTheory.volume 0 (2 * Real.pi) :=
      (hq_cont_circle.mul
        (by fun_prop : Continuous fun θ : ℝ => Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I))).intervalIntegrable
        0 (2 * Real.pi)
    have hint_conj :
        IntervalIntegrable
          (fun θ : ℝ =>
            starRingEnd ℂ (q (Complex.exp ((θ : ℂ) * Complex.I))) *
              Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I))
          MeasureTheory.volume 0 (2 * Real.pi) :=
      ((Complex.continuous_conj.comp hq_cont_circle).mul
        (by fun_prop : Continuous fun θ : ℝ => Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I))).intervalIntegrable
        0 (2 * Real.pi)
    have hsum :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
            q (Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)) =
          2 *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (u θ : ℂ) * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) := by
      calc
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
            q (Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I))
            = (∫ θ in (0 : ℝ)..(2 * Real.pi),
                q (Complex.exp ((θ : ℂ) * Complex.I)) *
                  Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)) +
              (∫ θ in (0 : ℝ)..(2 * Real.pi),
                starRingEnd ℂ (q (Complex.exp ((θ : ℂ) * Complex.I))) *
                  Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)) := by
              rw [hconj_int, add_zero]
        _ = ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (q (Complex.exp ((θ : ℂ) * Complex.I)) *
                Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) +
              starRingEnd ℂ (q (Complex.exp ((θ : ℂ) * Complex.I))) *
                Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)) :=
              (intervalIntegral.integral_add hint_pos hint_conj).symm
        _ = ∫ θ in (0 : ℝ)..(2 * Real.pi),
              2 * ((u θ : ℂ) * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)) := by
              refine intervalIntegral.integral_congr fun θ _ => ?_
              have hre2 :
                  q (Complex.exp ((θ : ℂ) * Complex.I)) +
                      starRingEnd ℂ (q (Complex.exp ((θ : ℂ) * Complex.I))) =
                    2 * (u θ : ℂ) := by
                simpa [u, mul_comm] using Complex.add_conj (q (Complex.exp ((θ : ℂ) * Complex.I)))
              calc
                q (Complex.exp ((θ : ℂ) * Complex.I)) *
                    Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) +
                  starRingEnd ℂ (q (Complex.exp ((θ : ℂ) * Complex.I))) *
                    Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)
                    = (q (Complex.exp ((θ : ℂ) * Complex.I)) +
                        starRingEnd ℂ (q (Complex.exp ((θ : ℂ) * Complex.I)))) *
                      Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) := by ring
                _ = 2 * ((u θ : ℂ) * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I)) := by
                    rw [hre2]; ring
        _ = 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (u θ : ℂ) * Complex.exp (-(k : ℂ) * (θ : ℂ) * Complex.I) :=
              intervalIntegral.integral_const_mul _ _
    rw [hcauchy k, hsum]
    simp only [circleFourier, Int.cast_natCast]
    ring

private lemma toeplitz_hermitian_and_pos
    (n : ℕ) (u : ℝ → ℝ) (hu_cont : Continuous u) (hu_pos : ∀ θ, 0 < u θ) :
    let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun j k => circleFourier u ((k : ℤ) - (j : ℤ))
    T.IsHermitian ∧
      ∀ x : Fin (n + 1) → ℂ, x ≠ 0 → 0 < (dotProduct (star x) (T *ᵥ x)).re := by
  intro T
  have hHerm : T.IsHermitian := by
    ext j k
    simp only [Matrix.conjTranspose_apply, T, Matrix.of_apply, star_circleFourier, neg_sub]
  refine ⟨hHerm, ?_⟩
  intro x hx_ne
  let P : ℝ → ℂ := fun θ =>
    ∑ j : Fin (n + 1), x j * Complex.exp (-(j.1 : ℂ) * (θ : ℂ) * Complex.I)
  have hquad :
      dotProduct (star x) (T *ᵥ x) =
        (1 / (2 * Real.pi : ℂ)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ((u θ * ‖P θ‖ ^ 2 : ℝ) : ℂ) := by
    have hsum_int :
        dotProduct (star x) (T *ᵥ x) =
          (1 / (2 * Real.pi : ℂ)) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (u θ : ℂ) *
                (∑ j : Fin (n + 1),
                  ∑ k : Fin (n + 1),
                    star (x j) * x k *
                      Complex.exp (-(((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
      simp only [dotProduct, Matrix.mulVec, T, Matrix.of_apply, circleFourier, Pi.star_apply]
      have hterm :
          ∀ j : Fin (n + 1),
            star (x j) *
                ∑ k : Fin (n + 1),
                  (1 / (2 * Real.pi : ℂ)) *
                    (∫ θ in (0 : ℝ)..(2 * Real.pi),
                      (u θ : ℂ) *
                        Complex.exp (-(((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
                    x k =
              (1 / (2 * Real.pi : ℂ)) *
                ∑ k : Fin (n + 1),
                  ∫ θ in (0 : ℝ)..(2 * Real.pi),
                    (u θ : ℂ) *
                      (star (x j) * x k *
                        Complex.exp (-(((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
        intro j
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show (∫ θ in (0 : ℝ)..(2 * Real.pi),
              (u θ : ℂ) *
                (star (x j) * x k *
                  Complex.exp (-(((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I))) =
            (star (x j) * x k) *
              (∫ θ in (0 : ℝ)..(2 * Real.pi),
                (u θ : ℂ) *
                  Complex.exp (-(((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun θ _ => by ring]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      have h_int_jk :
          ∀ j k : Fin (n + 1),
            IntervalIntegrable
              (fun θ : ℝ =>
                (u θ : ℂ) *
                  (star (x j) * x k *
                    Complex.exp (-(((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)))
              MeasureTheory.volume 0 (2 * Real.pi) := by
        intro j k
        have hc :
            Continuous fun θ : ℝ =>
              (u θ : ℂ) *
                (star (x j) * x k *
                  Complex.exp (-(((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
          fun_prop
        exact hc.intervalIntegrable 0 (2 * Real.pi)
      have h_int_j :
          ∀ j : Fin (n + 1),
            IntervalIntegrable
              (fun θ : ℝ =>
                ∑ k : Fin (n + 1),
                  (u θ : ℂ) *
                    (star (x j) * x k *
                      Complex.exp (-(((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)))
              MeasureTheory.volume 0 (2 * Real.pi) := by
        intro j
        have hc :
            Continuous fun θ : ℝ =>
              ∑ k : Fin (n + 1),
                (u θ : ℂ) *
                  (star (x j) * x k *
                    Complex.exp (-(((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
          fun_prop
        exact hc.intervalIntegrable 0 (2 * Real.pi)
      rw [show (∑ j : Fin (n + 1),
            ∑ k : Fin (n + 1),
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                (u θ : ℂ) *
                  (star (x j) * x k *
                    Complex.exp (-(((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I))) =
          ∑ j : Fin (n + 1),
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ∑ k : Fin (n + 1),
                (u θ : ℂ) *
                  (star (x j) * x k *
                    Complex.exp (-(((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (intervalIntegral.integral_finsetSum fun k _ => h_int_jk j k).symm]
      rw [← intervalIntegral.integral_finsetSum fun j _ => h_int_j j]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp_rw [Finset.mul_sum]
    rw [hsum_int]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hnormsq : ((‖P θ‖ ^ 2 : ℝ) : ℂ) = star (P θ) * P θ := by
      simpa [Complex.star_def, mul_comm] using (Complex.mul_conj' (P θ)).symm
    have hexpand :
        star (P θ) * P θ =
          ∑ j : Fin (n + 1),
            ∑ k : Fin (n + 1),
              star (x j) * x k *
                Complex.exp (-(((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      have hstarP :
          star (P θ) =
            ∑ j : Fin (n + 1),
              star (x j) * Complex.exp ((j.1 : ℂ) * (θ : ℂ) * Complex.I) := by
        simp only [P, Complex.star_def, map_sum, map_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Complex.exp_conj]
        congr 2
        simp [mul_assoc]
      rw [hstarP, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hexp_mul :
          Complex.exp ((j.1 : ℂ) * (θ : ℂ) * Complex.I) *
              Complex.exp (-(k.1 : ℂ) * (θ : ℂ) * Complex.I) =
            Complex.exp (-(((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        star (x j) * Complex.exp ((j.1 : ℂ) * (θ : ℂ) * Complex.I) *
            (x k * Complex.exp (-(k.1 : ℂ) * (θ : ℂ) * Complex.I))
            = star (x j) * x k *
                (Complex.exp ((j.1 : ℂ) * (θ : ℂ) * Complex.I) *
                  Complex.exp (-(k.1 : ℂ) * (θ : ℂ) * Complex.I)) := by ring
        _ = star (x j) * x k *
              Complex.exp (-(((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
            rw [hexp_mul]
    rw [Complex.ofReal_mul, hnormsq, hexpand]
  have hre_quad :
      (dotProduct (star x) (T *ᵥ x)).re =
        (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ * ‖P θ‖ ^ 2 := by
    rw [hquad]
    have hreal : (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
    rw [hreal, Complex.re_ofReal_mul, intervalIntegral.integral_ofReal, Complex.ofReal_re]
  have hparseval :
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖P θ‖ ^ 2 =
        ∑ j : Fin (n + 1), ‖x j‖ ^ 2 := by
    have hC :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ((‖P θ‖ ^ 2 : ℝ) : ℂ)) =
          (2 * Real.pi : ℂ) * ∑ j : Fin (n + 1), ((‖x j‖ ^ 2 : ℝ) : ℂ) := by
      have hstarP :
          ∀ θ : ℝ,
            ((‖P θ‖ ^ 2 : ℝ) : ℂ) =
              ∑ j : Fin (n + 1),
                ∑ k : Fin (n + 1),
                  star (x j) * x k *
                    Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        intro θ
        have hnorm_sq : ((‖P θ‖ ^ 2 : ℝ) : ℂ) = star (P θ) * P θ := by
          simpa [Complex.star_def, mul_comm] using (Complex.mul_conj' (P θ)).symm
        rw [hnorm_sq]
        have hstar_P :
            star (P θ) =
              ∑ j : Fin (n + 1),
                star (x j) * Complex.exp ((j.1 : ℂ) * (θ : ℂ) * Complex.I) := by
          simp only [P, Complex.star_def, map_sum, map_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Complex.exp_conj]
          congr 2
          simp [mul_assoc]
        rw [hstar_P, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hexp_mul :
            Complex.exp ((j.1 : ℂ) * (θ : ℂ) * Complex.I) *
                Complex.exp (-(k.1 : ℂ) * (θ : ℂ) * Complex.I) =
              Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        calc
          star (x j) * Complex.exp ((j.1 : ℂ) * (θ : ℂ) * Complex.I) *
              (x k * Complex.exp (-(k.1 : ℂ) * (θ : ℂ) * Complex.I))
              = star (x j) * x k *
                  (Complex.exp ((j.1 : ℂ) * (θ : ℂ) * Complex.I) *
                    Complex.exp (-(k.1 : ℂ) * (θ : ℂ) * Complex.I)) := by ring
          _ = star (x j) * x k *
                Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
              rw [hexp_mul]
      calc
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ((‖P θ‖ ^ 2 : ℝ) : ℂ))
            = ∫ θ in (0 : ℝ)..(2 * Real.pi),
                ∑ j : Fin (n + 1),
                  ∑ k : Fin (n + 1),
                    star (x j) * x k *
                      Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) :=
              intervalIntegral.integral_congr fun θ _ => hstarP θ
        _ = ∑ j : Fin (n + 1),
              ∑ k : Fin (n + 1),
                star (x j) * x k *
                  ∫ θ in (0 : ℝ)..(2 * Real.pi),
                    Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
              rw [intervalIntegral.integral_finsetSum]
              · refine Finset.sum_congr rfl fun j _ => ?_
                rw [intervalIntegral.integral_finsetSum]
                · refine Finset.sum_congr rfl fun k _ => ?_
                  exact intervalIntegral.integral_const_mul _ _
                · intro k _
                  have hc :
                      Continuous fun θ : ℝ =>
                        star (x j) * x k *
                          Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
                    fun_prop
                  exact hc.intervalIntegrable 0 (2 * Real.pi)
              · intro j _
                have hc :
                    Continuous fun θ : ℝ =>
                      ∑ k : Fin (n + 1),
                        star (x j) * x k *
                          Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
                  fun_prop
                exact hc.intervalIntegrable 0 (2 * Real.pi)
        _ = ∑ j : Fin (n + 1),
              ∑ k : Fin (n + 1),
                star (x j) * x k * (if (j : ℤ) - (k : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
              rw [integral_exp_int_mul_I]
        _ = (2 * Real.pi : ℂ) * ∑ j : Fin (n + 1), ((‖x j‖ ^ 2 : ℝ) : ℂ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hinner :
                  (∑ k : Fin (n + 1),
                    star (x j) * x k *
                      (if (j : ℤ) - (k : ℤ) = 0 then (2 * Real.pi : ℂ) else 0)) =
                    star (x j) * x j * (2 * Real.pi : ℂ) := by
                rw [Finset.sum_eq_single j]
                · simp
                · intro k _ hkj
                  have hne : (j : ℤ) - (k : ℤ) ≠ 0 := by
                    intro hsub
                    apply hkj
                    exact Fin.ext (by omega)
                  simp [hne]
                · intro hmem
                  exact absurd (Finset.mem_univ j) hmem
              rw [hinner]
              have hns : star (x j) * x j = ((‖x j‖ ^ 2 : ℝ) : ℂ) := by
                simpa [Complex.star_def, mul_comm] using Complex.mul_conj' (x j)
              rw [hns]
              ring
    have hreC := congrArg Complex.re hC
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re] at hreC
    have hsum_cast :
        (∑ j : Fin (n + 1), ((‖x j‖ ^ 2 : ℝ) : ℂ)) = ((∑ j : Fin (n + 1), ‖x j‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsum_cast] at hreC
    have h2pi_cast : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [h2pi_cast, ← Complex.ofReal_mul, Complex.ofReal_re] at hreC
    rw [hreC]
    have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
    field_simp [h2pi_pos.ne']
  obtain ⟨θ₀, _, hθ₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr Real.two_pi_pos.le) hu_cont.continuousOn
  have humin_pos : 0 < u θ₀ := hu_pos θ₀
  have hP_cont : Continuous P := by
    unfold P
    fun_prop
  have hmono :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), u θ₀ * ‖P θ‖ ^ 2) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ * ‖P θ‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((continuous_const.mul (hP_cont.norm.pow 2)).intervalIntegrable 0 (2 * Real.pi))
      ((hu_cont.mul (hP_cont.norm.pow 2)).intervalIntegrable 0 (2 * Real.pi)) ?_
    intro θ hθ
    exact mul_le_mul_of_nonneg_right (hθ₀_min hθ) (sq_nonneg _)
  have hsum_pos : 0 < ∑ j : Fin (n + 1), ‖x j‖ ^ 2 := by
    have hex : ∃ j : Fin (n + 1), x j ≠ 0 := by
      by_contra h
      push Not at h
      exact hx_ne (funext h)
    rcases hex with ⟨j₀, hj₀⟩
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, by positivity⟩
  rw [hre_quad]
  have hlow :
      u θ₀ * ∑ j : Fin (n + 1), ‖x j‖ ^ 2 ≤
        (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ * ‖P θ‖ ^ 2 := by
    rw [← hparseval, ← mul_assoc, mul_comm (u θ₀) (1 / (2 * Real.pi)), mul_assoc,
      ← intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hmono (by positivity)
  exact lt_of_lt_of_le (mul_pos humin_pos hsum_pos) hlow

private lemma sum_pad_fin {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {m n : ℕ} (hmn : m ≤ n) (a : Fin m → ℂ) (f : Fin n → M) :
    (∑ j : Fin n, (if hj : j.1 < m then a ⟨j.1, hj⟩ else 0) • f j) =
      ∑ i : Fin m, a i • f ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.1 < m)]
  have hrest :
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬j.1 < m),
        (if hj : j.1 < m then a ⟨j.1, hj⟩ else 0) • f j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hnot : ¬j.1 < m := (Finset.mem_filter.mp hj).2
    simp [hnot]
  rw [hrest, add_zero]
  refine Finset.sum_bij (fun (j : Fin n) hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin m))
    ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by simpa [Fin.ext_iff] using h)
  · intro i _
    exact ⟨⟨i.1, lt_of_lt_of_le i.2 hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩,
      Fin.ext rfl⟩
  · intro j hj
    have hlt : j.1 < m := (Finset.mem_filter.mp hj).2
    simp [hlt]

private lemma unitary_orthonormal_eigenvectors
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (U : E →ₗ[ℂ] E) (hU : ∀ x y : E, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ) :
    ∀ (k : ℕ) (W : Submodule ℂ E),
      Module.finrank ℂ W = k →
      (∀ x ∈ W, U x ∈ W) →
      ∃ (w : Fin k → E) (ζ : Fin k → ℂ),
        (∀ r, w r ∈ W) ∧ Orthonormal ℂ w ∧ (∀ r, U (w r) = ζ r • w r) ∧ (∀ r, ‖ζ r‖ = 1) := by
  intro k
  induction k with
  | zero =>
    intro W _ _
    exact ⟨Fin.elim0, Fin.elim0, fun r => r.elim0,
      orthonormal_iff_ite.mpr fun r => r.elim0, fun r => r.elim0, fun r => r.elim0⟩
  | succ m ih =>
    intro W hdim hW
    have hW_nontriv : Nontrivial W := by
      rw [← Module.finrank_pos_iff (R := ℂ)]
      omega
    let UW : Module.End ℂ W := U.restrict (fun x hx => hW x hx)
    obtain ⟨μ, hμ⟩ := UW.exists_eigenvalue
    obtain ⟨v₀, hv₀⟩ := hμ.exists_hasEigenvector
    have hv₀_eq : U (v₀ : E) = μ • (v₀ : E) := by
      have hUW_eig : UW v₀ = μ • v₀ := hv₀.apply_eq_smul
      exact congrArg Subtype.val hUW_eig
    have hv₀_ne : (v₀ : E) ≠ 0 := by
      intro hv₀_zero
      exact hv₀.2 (Subtype.ext hv₀_zero)
    have hnorm_pos : 0 < ‖(v₀ : E)‖ := norm_pos_iff.mpr hv₀_ne
    let e₀ : E := ((‖(v₀ : E)‖⁻¹ : ℝ) : ℂ) • (v₀ : E)
    have he₀_mem : e₀ ∈ W := W.smul_mem _ v₀.2
    have he₀_norm : ‖e₀‖ = 1 := by
      simp [e₀, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have he₀_ne : e₀ ≠ 0 := by
      intro he₀_zero
      rw [he₀_zero, norm_zero] at he₀_norm
      norm_num at he₀_norm
    have he₀_eig : U e₀ = μ • e₀ := by
      dsimp only [e₀]
      rw [map_smul, hv₀_eq, smul_comm]
    have hμ_norm : ‖μ‖ = 1 := by
      have hnorm_Ue₀ : ‖U e₀‖ = ‖e₀‖ := by
        have hsq : ‖U e₀‖ ^ 2 = ‖e₀‖ ^ 2 := by
          have hre := congrArg Complex.re (hU e₀ e₀)
          rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hre
          norm_cast at hre
        nlinarith [norm_nonneg (U e₀), norm_nonneg e₀]
      rw [he₀_eig, norm_smul, he₀_norm, mul_one] at hnorm_Ue₀
      exact hnorm_Ue₀
    have hμ_ne : μ ≠ 0 := by
      intro hμ_zero
      rw [hμ_zero, norm_zero] at hμ_norm
      norm_num at hμ_norm
    let L : Submodule ℂ E := Submodule.span ℂ ({e₀} : Set E)
    let W' : Submodule ℂ E := W ⊓ Lᗮ
    have hW'_inv : ∀ x ∈ W', U x ∈ W' := by
      intro x hx
      refine ⟨hW x hx.1, ?_⟩
      show U x ∈ Lᗮ
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [Submodule.mem_span_singleton] at hy
      rcases hy with ⟨a, rfl⟩
      have hx0 : ⟪e₀, x⟫_ℂ = 0 := hx.2 e₀ (Submodule.subset_span (Set.mem_singleton e₀))
      have hmul : star μ * ⟪e₀, U x⟫_ℂ = 0 := by
        calc
          star μ * ⟪e₀, U x⟫_ℂ = ⟪μ • e₀, U x⟫_ℂ := (inner_smul_left e₀ (U x) μ).symm
          _ = ⟪U e₀, U x⟫_ℂ := by rw [he₀_eig]
          _ = ⟪e₀, x⟫_ℂ := hU e₀ x
          _ = 0 := hx0
      have hinner : ⟪e₀, U x⟫_ℂ = 0 :=
        (mul_eq_zero.mp hmul).resolve_left (star_ne_zero.mpr hμ_ne)
      rw [inner_smul_left, hinner, mul_zero]
    have hsup : W' ⊔ L = W := by
      apply le_antisymm
      · exact sup_le inf_le_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he₀_mem))
      · intro x hx
        let y : E := x - ⟪e₀, x⟫_ℂ • e₀
        have hyW : y ∈ W := W.sub_mem hx (W.smul_mem _ he₀_mem)
        have hyL : y ∈ Lᗮ := by
          rw [Submodule.mem_orthogonal]
          intro z hz
          rw [Submodule.mem_span_singleton] at hz
          rcases hz with ⟨a, rfl⟩
          have he₀_inner : ⟪e₀, e₀⟫_ℂ = 1 := by
            rw [inner_self_eq_norm_sq_to_K, he₀_norm]
            norm_num
          simp only [y, inner_smul_left, inner_sub_right, inner_smul_right, he₀_inner, mul_one]
          ring
        have hx_eq : x = y + ⟪e₀, x⟫_ℂ • e₀ := by simp [y]
        rw [hx_eq]
        exact Submodule.add_mem_sup ⟨hyW, hyL⟩
          (Submodule.smul_mem L _ (Submodule.subset_span (Set.mem_singleton e₀)))
    have hinf : W' ⊓ L = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hinner_zero : ⟪x, x⟫_ℂ = 0 := hx.1.2 x hx.2
      exact inner_self_eq_zero.mp hinner_zero
    have hW'_dim : Module.finrank ℂ W' = m := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq W' L
      rw [hsup, hinf, hdim, finrank_bot, add_zero, finrank_span_singleton he₀_ne] at hsum
      omega
    obtain ⟨w', ζ', hw'_mem, hw'_orth, hw'_eig, hζ'_norm⟩ := ih W' hW'_dim hW'_inv
    refine ⟨Fin.cons e₀ w', Fin.cons μ ζ', ?_, ?_, ?_, ?_⟩
    · intro r
      refine Fin.cases he₀_mem (fun j => (hw'_mem j).1) r
    · rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [Fin.cons_zero, ↓reduceIte, inner_self_eq_norm_sq_to_K, he₀_norm]
          norm_num
        · simp only [Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
          exact (hw'_mem j').2 e₀ (Submodule.subset_span (Set.mem_singleton e₀))
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, ↓reduceIte]
          rw [← inner_conj_symm,
            (hw'_mem i').2 e₀ (Submodule.subset_span (Set.mem_singleton e₀)), map_zero]
        · simp only [Fin.cons_succ, Fin.succ_inj]
          exact (orthonormal_iff_ite.mp hw'_orth) i' j'
    · intro r
      refine Fin.cases he₀_eig (fun j => hw'_eig j) r
    · intro r
      refine Fin.cases hμ_norm (fun j => hζ'_norm j) r

private lemma toeplitz_shift_spectral_atoms
    {n N : ℕ} (hN_pos : 1 ≤ N) (hN_le : N ≤ n)
    (v : Fin (n + 1) → EuclideanSpace ℂ (Fin N))
    (hv_span : Submodule.span ℂ (Set.range v) = ⊤)
    (hv_toeplitz : ∀ j k : Fin n, ⟪v j.succ, v k.succ⟫_ℂ = ⟪v j.castSucc, v k.castSucc⟫_ℂ) :
    ∃ (ζ β : Fin N → ℂ),
      Function.Injective ζ ∧
      (∀ r, ‖ζ r‖ = 1) ∧
      (∀ r, β r ≠ 0) ∧
      ∀ k : ℕ, (hk : k < n + 1) →
        ⟪v 0, v ⟨k, hk⟩⟫_ℂ = ∑ r : Fin N, ((‖β r‖ ^ 2 : ℝ) : ℂ) * (ζ r) ^ k := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hshift_inner :
      ∀ α β : Fin n → ℂ,
        ⟪∑ j : Fin n, α j • v j.succ, ∑ k : Fin n, β k • v k.succ⟫_ℂ =
          ⟪∑ j : Fin n, α j • v j.castSucc, ∑ k : Fin n, β k • v k.castSucc⟫_ℂ := by
    intro α β
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hv_toeplitz]
  have hshift_zero :
      ∀ α : Fin n → ℂ,
        (∑ j : Fin n, α j • v j.castSucc) = 0 →
          (∑ j : Fin n, α j • v j.succ) = 0 := by
    intro α hcast_zero
    have hinner_zero :
        ⟪∑ j : Fin n, α j • v j.succ, ∑ j : Fin n, α j • v j.succ⟫_ℂ = 0 := by
      rw [hshift_inner α α, hcast_zero, inner_zero_left]
    exact inner_self_eq_zero.mp hinner_zero
  have hlin_ind : LinearIndependent ℂ (fun i : Fin N => v ⟨i.1, by omega⟩) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hnot
    push Not at hnot
    let nz : Finset (Fin N) := Finset.univ.filter (fun i => g i ≠ 0)
    have hnz : nz.Nonempty := by
      rcases hnot with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let d : Fin N := nz.max' hnz
    have hd_ne : g d ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem nz hnz)).2
    have hg_gt : ∀ i : Fin N, d < i → g i = 0 := by
      intro i hi
      by_contra hgi
      exact not_le_of_gt hi (Finset.le_max' nz i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgi⟩))
    let W : Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
      Submodule.span ℂ (Set.range (fun i : Fin d.1 => v ⟨i.1, by omega⟩))
    have hvd_mem : v ⟨d.1, by omega⟩ ∈ W := by
      have hsum_d :
          g d • v ⟨d.1, by omega⟩ +
            ∑ i : Fin d.1, g ⟨i.1, by omega⟩ • v ⟨i.1, by omega⟩ = 0 := by
        rw [← hg]
        have hsplit :
            (∑ i : Fin N, g i • v ⟨i.1, by omega⟩) =
              g d • v ⟨d.1, by omega⟩ +
                ∑ i ∈ Finset.univ.erase d, g i • v ⟨i.1, by omega⟩ :=
          (Finset.add_sum_erase Finset.univ (fun i : Fin N => g i • v ⟨i.1, by omega⟩)
            (Finset.mem_univ d)).symm
        rw [hsplit]
        congr 1
        have hlt_eq :
            (∑ i ∈ Finset.univ.erase d, g i • v ⟨i.1, by omega⟩) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < d.1),
                g i • v ⟨i.1, by omega⟩ := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro i hi
            have hlt : i.1 < d.1 := (Finset.mem_filter.mp hi).2
            exact Finset.mem_erase.mpr ⟨fun h => by subst h; exact lt_irrefl _ hlt, Finset.mem_univ i⟩
          · intro i hi hnotlt
            have hne : i ≠ d := (Finset.mem_erase.mp hi).1
            have hge : d.1 ≤ i.1 := not_lt.mp (by simpa using hnotlt)
            have hgt : d < i :=
              Fin.lt_def.mpr (lt_of_le_of_ne hge (fun h => hne (Fin.ext h.symm)))
            simp [hg_gt i hgt]
        rw [hlt_eq]
        symm
        refine Finset.sum_bij (fun (i : Fin N) hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin d.1))
          ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h
          exact Fin.ext (by simpa [Fin.ext_iff] using h)
        · intro j _
          exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩
        · intro _ _
          rfl
      have hvd_eq :
          v ⟨d.1, by omega⟩ =
            ∑ i : Fin d.1, (-(g ⟨i.1, by omega⟩ / g d)) • v ⟨i.1, by omega⟩ := by
        have hsmul_eq :
            g d • v ⟨d.1, by omega⟩ =
              -∑ i : Fin d.1, g ⟨i.1, by omega⟩ • v ⟨i.1, by omega⟩ :=
          eq_neg_of_add_eq_zero_left hsum_d
        have hinv_eq := congrArg (fun z => (g d)⁻¹ • z) hsmul_eq
        simp only [inv_smul_smul₀ hd_ne, smul_neg, Finset.smul_sum, smul_smul] at hinv_eq
        rw [hinv_eq, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← neg_smul]
        congr 1
        ring
      rw [hvd_eq]
      exact Submodule.sum_mem W fun i _ =>
        Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩)
    have hall_W : ∀ k : ℕ, (hk : k < n + 1) → v ⟨k, hk⟩ ∈ W := by
      intro k
      induction k with
      | zero =>
        intro hk
        by_cases h0d : 0 < d.1
        · exact Submodule.subset_span ⟨⟨0, h0d⟩, rfl⟩
        · have hd0 : d.1 = 0 := by omega
          have heq : (⟨0, hk⟩ : Fin (n + 1)) = ⟨d.1, by omega⟩ := Fin.ext hd0.symm
          rw [heq]
          exact hvd_mem
      | succ m ihm =>
        intro hkm
        by_cases hlt : m + 1 < d.1
        · exact Submodule.subset_span ⟨⟨m + 1, hlt⟩, rfl⟩
        · by_cases heq : m + 1 = d.1
          · have : (⟨m + 1, hkm⟩ : Fin (n + 1)) = ⟨d.1, by omega⟩ := Fin.ext heq
            rw [this]
            exact hvd_mem
          · have hm_mem : v ⟨m, by omega⟩ ∈ W := ihm (by omega)
            rw [Submodule.mem_span_range_iff_exists_fun] at hm_mem
            rcases hm_mem with ⟨a, ha⟩
            let α : Fin n → ℂ := fun j =>
              (if j.1 = m then (1 : ℂ) else 0) -
                (if hj : j.1 < d.1 then a ⟨j.1, hj⟩ else 0)
            have hsum_cast : (∑ j : Fin n, α j • v j.castSucc) = 0 := by
              have hsingle_cast :
                  (∑ j : Fin n, (if j.1 = m then (1 : ℂ) else 0) • v j.castSucc) =
                    v ⟨m, by omega⟩ := by
                rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin n)]
                · simp
                · intro j _ hjm
                  have hne : j.1 ≠ m := fun h => hjm (Fin.ext h)
                  simp [hne]
                · intro hmem
                  exact absurd (Finset.mem_univ _) hmem
              have hpad_cast := sum_pad_fin (by omega : d.1 ≤ n) a (fun j : Fin n => v j.castSucc)
              simp only [α, sub_smul, Finset.sum_sub_distrib, hsingle_cast, hpad_cast]
              simpa [Fin.castSucc] using sub_eq_zero.mpr ha.symm
            have hsum_succ := hshift_zero α hsum_cast
            have hsingle_succ :
                (∑ j : Fin n, (if j.1 = m then (1 : ℂ) else 0) • v j.succ) =
                  v ⟨m + 1, hkm⟩ := by
              rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin n)]
              · simp
              · intro j _ hjm
                have hne : j.1 ≠ m := fun h => hjm (Fin.ext h)
                simp [hne]
              · intro hmem
                exact absurd (Finset.mem_univ _) hmem
            have hpad_succ := sum_pad_fin (by omega : d.1 ≤ n) a (fun j : Fin n => v j.succ)
            simp only [α, sub_smul, Finset.sum_sub_distrib, hsingle_succ, hpad_succ] at hsum_succ
            have hvm1 :
                v ⟨m + 1, hkm⟩ = ∑ i : Fin d.1, a i • v ⟨i.1 + 1, by omega⟩ := by
              simpa [Fin.succ] using sub_eq_zero.mp hsum_succ
            rw [hvm1]
            refine Submodule.sum_mem W fun i _ => Submodule.smul_mem W _ ?_
            by_cases hi1 : i.1 + 1 < d.1
            · exact Submodule.subset_span ⟨⟨i.1 + 1, hi1⟩, rfl⟩
            · have heqd : i.1 + 1 = d.1 := by omega
              have : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) = ⟨d.1, by omega⟩ := Fin.ext heqd
              rw [this]
              exact hvd_mem
    have hW_top : W = ⊤ := by
      rw [eq_top_iff, ← hv_span, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hall_W k.1 k.2
    have hdim_le : Module.finrank ℂ W ≤ d.1 := by
      have hcard := finrank_range_le_card (R := ℂ) (fun i : Fin d.1 => v ⟨i.1, by omega⟩)
      simpa [W, Set.finrank] using hcard
    have hdim_W : Module.finrank ℂ W = N := by
      rw [hW_top, finrank_top, finrank_euclideanSpace_fin]
    omega
  let B : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)) :=
    basisOfLinearIndependentOfCardEqFinrank hlin_ind (by simp)
  have hB_apply : ∀ i : Fin N, B i = v ⟨i.1, by omega⟩ := fun i => by
    simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  let U : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) :=
    B.constr ℂ (fun i : Fin N => v ⟨i.1 + 1, by omega⟩)
  have hU_basis : ∀ i : Fin N, U (v ⟨i.1, by omega⟩) = v ⟨i.1 + 1, by omega⟩ := by
    intro i
    rw [← hB_apply i, Module.Basis.constr_basis]
  have hU_unitary : ∀ x y : EuclideanSpace ℂ (Fin N), ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro x y
    let α : Fin n → ℂ := fun j => if hj : j.1 < N then B.repr x ⟨j.1, hj⟩ else 0
    let β : Fin n → ℂ := fun j => if hj : j.1 < N then B.repr y ⟨j.1, hj⟩ else 0
    have hx_cast : (∑ j : Fin n, α j • v j.castSucc) = x := by
      rw [show (∑ j : Fin n, α j • v j.castSucc) =
          ∑ i : Fin N, B.repr x i • v ⟨i.1, by omega⟩ from
        sum_pad_fin hN_le (fun i => B.repr x i) (fun j : Fin n => v j.castSucc)]
      simp_rw [← hB_apply]
      exact B.sum_repr x
    have hy_cast : (∑ j : Fin n, β j • v j.castSucc) = y := by
      rw [show (∑ j : Fin n, β j • v j.castSucc) =
          ∑ i : Fin N, B.repr y i • v ⟨i.1, by omega⟩ from
        sum_pad_fin hN_le (fun i => B.repr y i) (fun j : Fin n => v j.castSucc)]
      simp_rw [← hB_apply]
      exact B.sum_repr y
    have hUx : (∑ j : Fin n, α j • v j.succ) = U x := by
      rw [show (∑ j : Fin n, α j • v j.succ) =
          ∑ i : Fin N, B.repr x i • v ⟨i.1 + 1, by omega⟩ from
        sum_pad_fin hN_le (fun i => B.repr x i) (fun j : Fin n => v j.succ)]
      calc
        (∑ i : Fin N, B.repr x i • v ⟨i.1 + 1, by omega⟩)
            = ∑ i : Fin N, B.repr x i • U (B i) := by
              refine Finset.sum_congr rfl fun i _ => by rw [hB_apply, hU_basis]
        _ = U (∑ i : Fin N, B.repr x i • B i) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => (map_smul U _ _).symm
        _ = U x := by rw [B.sum_repr x]
    have hUy : (∑ j : Fin n, β j • v j.succ) = U y := by
      rw [show (∑ j : Fin n, β j • v j.succ) =
          ∑ i : Fin N, B.repr y i • v ⟨i.1 + 1, by omega⟩ from
        sum_pad_fin hN_le (fun i => B.repr y i) (fun j : Fin n => v j.succ)]
      calc
        (∑ i : Fin N, B.repr y i • v ⟨i.1 + 1, by omega⟩)
            = ∑ i : Fin N, B.repr y i • U (B i) := by
              refine Finset.sum_congr rfl fun i _ => by rw [hB_apply, hU_basis]
        _ = U (∑ i : Fin N, B.repr y i • B i) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => (map_smul U _ _).symm
        _ = U y := by rw [B.sum_repr y]
    rw [← hUx, ← hUy, hshift_inner α β, hx_cast, hy_cast]
  have hU_shift_all : ∀ j : Fin n, U (v j.castSucc) = v j.succ := by
    intro j
    let α : Fin n → ℂ := fun t =>
      (if t = j then (1 : ℂ) else 0) -
        (if ht : t.1 < N then B.repr (v j.castSucc) ⟨t.1, ht⟩ else 0)
    have hcast : (∑ t : Fin n, α t • v t.castSucc) = 0 := by
      have hsingle_cast : (∑ t : Fin n, (if t = j then (1 : ℂ) else 0) • v t.castSucc) = v j.castSucc := by
        simp
      have hpad_cast :
          (∑ t : Fin n, (if ht : t.1 < N then B.repr (v j.castSucc) ⟨t.1, ht⟩ else 0) •
              v t.castSucc) = v j.castSucc := by
        rw [sum_pad_fin hN_le (fun i => B.repr (v j.castSucc) i) (fun t : Fin n => v t.castSucc)]
        simpa [hB_apply] using B.sum_repr (v j.castSucc)
      simp only [α, sub_smul, Finset.sum_sub_distrib, hsingle_cast, hpad_cast, sub_self]
    have hsucc := hshift_zero α hcast
    have hsingle_succ : (∑ t : Fin n, (if t = j then (1 : ℂ) else 0) • v t.succ) = v j.succ := by
      simp
    have hpad_succ :
        (∑ t : Fin n, (if ht : t.1 < N then B.repr (v j.castSucc) ⟨t.1, ht⟩ else 0) •
            v t.succ) = U (v j.castSucc) := by
      rw [sum_pad_fin hN_le (fun i => B.repr (v j.castSucc) i) (fun t : Fin n => v t.succ)]
      calc
        (∑ i : Fin N, B.repr (v j.castSucc) i • v ⟨i.1 + 1, by omega⟩)
            = ∑ i : Fin N, B.repr (v j.castSucc) i • U (B i) := by
              refine Finset.sum_congr rfl fun i _ => by rw [hB_apply, hU_basis]
        _ = U (∑ i : Fin N, B.repr (v j.castSucc) i • B i) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => (map_smul U _ _).symm
        _ = U (v j.castSucc) := by rw [B.sum_repr]
    simp only [α, sub_smul, Finset.sum_sub_distrib, hsingle_succ, hpad_succ] at hsucc
    exact (sub_eq_zero.mp hsucc).symm
  have hdim_top :
      Module.finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin N))) = N := by
    rw [finrank_top, finrank_euclideanSpace_fin]
  obtain ⟨w, ζ, _, hw_orth, hw_eig, hζ_norm⟩ :=
    unitary_orthonormal_eigenvectors U hU_unitary N ⊤ hdim_top (fun _ _ => trivial)
  let Bw : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)) :=
    basisOfOrthonormalOfCardEqFinrank hw_orth (by simp)
  have hBw_apply : ∀ r : Fin N, Bw r = w r := fun r => by
    simp [Bw, coe_basisOfOrthonormalOfCardEqFinrank]
  let β : Fin N → ℂ := fun r => Bw.repr (v 0) r
  have hv0_exp : v 0 = ∑ r : Fin N, β r • w r := by
    calc
      v 0 = ∑ r : Fin N, Bw.repr (v 0) r • Bw r := (Bw.sum_repr (v 0)).symm
      _ = ∑ r : Fin N, β r • w r := by simp [β, hBw_apply]
  have hvk_exp :
      ∀ k : ℕ, (hk : k < n + 1) →
        v ⟨k, hk⟩ = ∑ r : Fin N, (β r * (ζ r) ^ k) • w r := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using hv0_exp
    | succ m ihm =>
      intro hkm
      have hstep : v ⟨m + 1, hkm⟩ = U (v ⟨m, by omega⟩) :=
        (hU_shift_all ⟨m, by omega⟩).symm
      rw [hstep, ihm (by omega), map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul, hw_eig r, smul_smul, pow_succ]
      congr 1
      ring
  have hwk_inner :
      ∀ (r₀ : Fin N) (k : Fin (n + 1)), ⟪w r₀, v k⟫_ℂ = β r₀ * (ζ r₀) ^ k.1 := by
    intro r₀ k
    rw [hvk_exp k.1 k.2, inner_sum, Finset.sum_eq_single r₀]
    · rw [inner_smul_right, (orthonormal_iff_ite.mp hw_orth) r₀ r₀]
      simp
    · intro r _ hne'
      rw [inner_smul_right, (orthonormal_iff_ite.mp hw_orth) r₀ r]
      simp [Ne.symm hne']
    · intro hmem
      exact absurd (Finset.mem_univ r₀) hmem
  have hβ_ne : ∀ r : Fin N, β r ≠ 0 := by
    intro r₀ hβ_zero
    have horth_all : ∀ k : Fin (n + 1), ⟪w r₀, v k⟫_ℂ = 0 := fun k => by
      rw [hwk_inner, hβ_zero, zero_mul]
    have hw_mem : w r₀ ∈ Submodule.span ℂ (Set.range v) := by
      rw [hv_span]
      trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hw_mem
    rcases hw_mem with ⟨a, ha⟩
    have hself : ⟪w r₀, w r₀⟫_ℂ = 0 := by
      calc
        ⟪w r₀, w r₀⟫_ℂ = ⟪w r₀, ∑ k : Fin (n + 1), a k • v k⟫_ℂ := by rw [ha]
        _ = ∑ k : Fin (n + 1), a k * ⟪w r₀, v k⟫_ℂ := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun k _ => inner_smul_right _ _ _
        _ = 0 := by
          refine Finset.sum_eq_zero fun k _ => by rw [horth_all k, mul_zero]
    have hnorm1 : ‖w r₀‖ = 1 := hw_orth.1 r₀
    have hzero : w r₀ = 0 := inner_self_eq_zero.mp hself
    rw [hzero, norm_zero] at hnorm1
    norm_num at hnorm1
  have hζ_inj : Function.Injective ζ := by
    intro r₁ r₂ hζeq
    by_contra hne
    let y : EuclideanSpace ℂ (Fin N) := star (β r₂) • w r₁ - star (β r₁) • w r₂
    have hy_ne : y ≠ 0 := by
      intro hy0
      have hinner := congrArg (fun z => ⟪w r₁, z⟫_ℂ) hy0
      simp only [y, inner_zero_right, inner_sub_right, inner_smul_right,
        (orthonormal_iff_ite.mp hw_orth), ↓reduceIte, hne, mul_one, mul_zero, sub_zero] at hinner
      exact hβ_ne r₂ (star_eq_zero.mp hinner)
    have hy_orth : ∀ k : Fin (n + 1), ⟪y, v k⟫_ℂ = 0 := by
      intro k
      simp only [y, inner_sub_left, inner_smul_left, hwk_inner, hζeq, Complex.star_def,
        Complex.conj_conj]
      ring
    have hy_mem : y ∈ Submodule.span ℂ (Set.range v) := by
      rw [hv_span]
      trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hy_mem
    rcases hy_mem with ⟨a, ha⟩
    have hself : ⟪y, y⟫_ℂ = 0 := by
      calc
        ⟪y, y⟫_ℂ = ⟪y, ∑ k : Fin (n + 1), a k • v k⟫_ℂ := by rw [ha]
        _ = ∑ k : Fin (n + 1), a k * ⟪y, v k⟫_ℂ := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun k _ => inner_smul_right _ _ _
        _ = 0 := by
          refine Finset.sum_eq_zero fun k _ => by rw [hy_orth k, mul_zero]
    exact hy_ne (inner_self_eq_zero.mp hself)
  refine ⟨ζ, β, hζ_inj, hζ_norm, hβ_ne, ?_⟩
  intro k hk
  rw [hv0_exp, hvk_exp k hk, sum_inner]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [inner_sum, Finset.sum_eq_single r]
  · rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp hw_orth) r r]
    simp only [↓reduceIte, mul_one]
    have hns : starRingEnd ℂ (β r) * β r = ((‖β r‖ ^ 2 : ℝ) : ℂ) := by
      simpa [mul_comm] using Complex.mul_conj' (β r)
    calc
      starRingEnd ℂ (β r) * (β r * (ζ r) ^ k)
          = (starRingEnd ℂ (β r) * β r) * (ζ r) ^ k := by ring
      _ = ((‖β r‖ ^ 2 : ℝ) : ℂ) * (ζ r) ^ k := by rw [hns]
  · intro r' _ hr'
    rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp hw_orth) r r']
    simp [Ne.symm hr']
  · intro hmem
    exact absurd (Finset.mem_univ r) hmem

private lemma caratheodory_toeplitz_representation
    (n : ℕ) (c : ℤ → ℂ)
    (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hT_def : ∀ j k : Fin (n + 1), T j k = c ((k : ℤ) - (j : ℤ)))
    (hT : T.IsHermitian)
    (hpos : ∀ x : Fin (n + 1) → ℂ, x ≠ 0 → 0 < (dotProduct (star x) (T *ᵥ x)).re) :
    (∀ k : ℕ, 1 ≤ k → k ≤ n → c (k : ℤ) = 0) ∨
      ∃ (lamMin : ℝ) (cfg : AtomicConfig),
        0 < lamMin ∧
        cfg.N ≤ n ∧
        ∀ k : ℕ, k ≤ n →
          (if k = 0 then c 0 - (lamMin : ℂ) else c (k : ℤ)) =
            ∑ j : Fin cfg.N,
              (cfg.mass j : ℂ) * Complex.exp (-(k : ℂ) * Complex.I * (cfg.angle j : ℂ)) := by
  classical
  obtain ⟨r₀, _, hr₀_min⟩ :=
    Finset.univ.exists_min_image hT.eigenvalues Finset.univ_nonempty
  let lamMin : ℝ := hT.eigenvalues r₀
  have hlamMin_pos : 0 < lamMin := by
    have heq := hT.eigenvalues_eq r₀
    have hv_ne : (⇑(hT.eigenvectorBasis r₀) : Fin (n + 1) → ℂ) ≠ 0 := by
      intro hfun_zero
      have hnorm_one : ‖hT.eigenvectorBasis r₀‖ = 1 := hT.eigenvectorBasis.orthonormal.1 r₀
      have hvec_zero : hT.eigenvectorBasis r₀ = 0 := by
        ext i
        exact congrFun hfun_zero i
      rw [hvec_zero, norm_zero] at hnorm_one
      norm_num at hnorm_one
    have hre := hpos (⇑(hT.eigenvectorBasis r₀)) hv_ne
    simpa [lamMin, heq] using hre
  let μ : Fin (n + 1) → ℝ := fun r => hT.eigenvalues r - lamMin
  have hμ_nonneg : ∀ r, 0 ≤ μ r := fun r => sub_nonneg.mpr (hr₀_min r (Finset.mem_univ r))
  have hμ_r₀ : μ r₀ = 0 := sub_self lamMin
  let T' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := T - (lamMin : ℂ) • (1 : Matrix _ _ ℂ)
  let Umat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (hT.eigenvectorUnitary : Matrix _ _ ℂ)
  have hUmat_pair : star Umat * Umat = 1 ∧ Umat * star Umat = 1 :=
    Unitary.mem_iff.mp hT.eigenvectorUnitary.2
  have hUmat_unitary : Umat * star Umat = 1 := hUmat_pair.2
  have hUmat_unitary_left : star Umat * Umat = 1 := hUmat_pair.1
  have hT'_spectral :
      ∀ j k : Fin (n + 1),
        T' j k = ∑ r : Fin (n + 1), (μ r : ℂ) * Umat j r * star (Umat k r) := by
    have hT_spec :
        T = Umat * Matrix.diagonal (fun r => (hT.eigenvalues r : ℂ)) * star Umat := by
      have hspec := hT.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      have hdiag :
          Matrix.diagonal (RCLike.ofReal ∘ hT.eigenvalues) =
            Matrix.diagonal (fun r : Fin (n + 1) => (hT.eigenvalues r : ℂ)) := by
        ext a b
        by_cases hab : a = b <;> simp [hab]
      rw [hdiag] at hspec
      exact hspec
    have hdiag_lam :
        Matrix.diagonal (fun _ : Fin (n + 1) => (lamMin : ℂ)) =
          (lamMin : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
      ext a b
      by_cases hab : a = b <;> simp [hab]
    have hlam_spec :
        (lamMin : ℂ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
          Umat * Matrix.diagonal (fun _ => (lamMin : ℂ)) * star Umat := by
      rw [hdiag_lam, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUmat_unitary]
    have hT'_mat :
        T' = Umat * Matrix.diagonal (fun r => (μ r : ℂ)) * star Umat := by
      calc
        T' = Umat * Matrix.diagonal (fun r => (hT.eigenvalues r : ℂ)) * star Umat -
              Umat * Matrix.diagonal (fun _ => (lamMin : ℂ)) * star Umat :=
            congrArg₂ (· - ·) hT_spec hlam_spec
        _ = Umat *
              (Matrix.diagonal (fun r => (hT.eigenvalues r : ℂ)) -
                Matrix.diagonal (fun _ => (lamMin : ℂ))) * star Umat := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = Umat * Matrix.diagonal (fun r => (μ r : ℂ)) * star Umat := by
            congr 2
            ext a b
            by_cases hab : a = b <;> simp [hab, μ]
    intro j k
    rw [hT'_mat, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply]
    ring
  let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun r => 0 < μ r)
  let N : ℕ := S.card
  have hN_le : N ≤ n := by
    have hr₀_not : r₀ ∉ S := by simp [S, hμ_r₀]
    have hss : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (by
      intro hEq
      exact hr₀_not (hEq.symm ▸ Finset.mem_univ r₀))
    have hlt : S.card < n + 1 := by
      simpa [Fintype.card_fin] using Finset.card_lt_card hss
    exact Nat.lt_succ_iff.mp hlt
  by_cases hN0 : N = 0
  · left
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp hN0
    have hμ_zero : ∀ r : Fin (n + 1), μ r = 0 := by
      intro r
      have hnot : ¬(0 < μ r) := by
        intro hlt
        have : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩
        rw [hS_empty] at this
        exact Finset.notMem_empty r this
      exact le_antisymm (not_lt.mp hnot) (hμ_nonneg r)
    intro k hk1 hkn
    have hT'_zero : T' 0 ⟨k, by omega⟩ = 0 := by
      rw [hT'_spectral]
      simp [hμ_zero]
    have hne : (0 : Fin (n + 1)) ≠ ⟨k, by omega⟩ := by
      intro heq
      have := congrArg Fin.val heq
      simp at this
      omega
    simp only [T', Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hne, ↓reduceIte,
      smul_zero, sub_zero, hT_def] at hT'_zero
    simpa using hT'_zero
  · right
    have hN_pos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
    let eS : Fin N ≃ S := (Fintype.equivFinOfCardEq (by simp [N])).symm
    let idx : Fin N → Fin (n + 1) := fun s => (eS s).1
    have hidx_inj : Function.Injective idx := fun s t hst =>
      eS.injective (Subtype.ext hst)
    have hidx_pos : ∀ s : Fin N, 0 < μ (idx s) := fun s =>
      (Finset.mem_filter.mp (eS s).2).2
    let v : Fin (n + 1) → EuclideanSpace ℂ (Fin N) := fun j =>
      WithLp.toLp 2 (fun s => (Real.sqrt (μ (idx s)) : ℂ) * star (Umat j (idx s)))
    have hv_inner : ∀ j k : Fin (n + 1), ⟪v j, v k⟫_ℂ = T' j k := by
      intro j k
      rw [EuclideanSpace.inner_toLp_toLp, dotProduct, hT'_spectral]
      have hsum_S :
          (∑ r : Fin (n + 1), (μ r : ℂ) * Umat j r * star (Umat k r)) =
            ∑ r ∈ S, (μ r : ℂ) * Umat j r * star (Umat k r) := by
        rw [Finset.sum_subset (Finset.subset_univ S)]
        intro r _ hr
        have hnot : ¬(0 < μ r) := by
          intro hlt
          exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩)
        have hμ_zero : μ r = 0 := le_antisymm (not_lt.mp hnot) (hμ_nonneg r)
        simp [hμ_zero]
      rw [hsum_S]
      have hsum_e :
          (∑ r ∈ S, (μ r : ℂ) * Umat j r * star (Umat k r)) =
            ∑ s : Fin N, (μ (idx s) : ℂ) * Umat j (idx s) * star (Umat k (idx s)) := by
        rw [← Finset.sum_attach S]
        exact (Equiv.sum_comp eS (fun r : S => (μ r.1 : ℂ) * Umat j r.1 * star (Umat k r.1))).symm
      rw [hsum_e]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hsq :
          (Real.sqrt (μ (idx s)) : ℂ) * (Real.sqrt (μ (idx s)) : ℂ) = (μ (idx s) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hidx_pos s).le]
      simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
        Complex.conj_conj]
      calc
        (Real.sqrt (μ (idx s)) : ℂ) * starRingEnd ℂ (Umat k (idx s)) *
            ((Real.sqrt (μ (idx s)) : ℂ) * Umat j (idx s))
            = ((Real.sqrt (μ (idx s)) : ℂ) * (Real.sqrt (μ (idx s)) : ℂ)) *
                Umat j (idx s) * starRingEnd ℂ (Umat k (idx s)) := by ring
        _ = (μ (idx s) : ℂ) * Umat j (idx s) * starRingEnd ℂ (Umat k (idx s)) := by rw [hsq]
    have hv_span : Submodule.span ℂ (Set.range v) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      let α : Fin (n + 1) → ℂ := fun j =>
        ∑ t : Fin N, (x t / (Real.sqrt (μ (idx t)) : ℂ)) * Umat j (idx t)
      have hx_eq : ∑ j : Fin (n + 1), α j • v j = x := by
        ext s
        have hcoord :
            (∑ j : Fin (n + 1), α j • v j) s =
              ∑ j : Fin (n + 1),
                α j * ((Real.sqrt (μ (idx s)) : ℂ) * star (Umat j (idx s))) := by
          simp [v]
        rw [hcoord]
        have hswap :
            (∑ j : Fin (n + 1),
              α j * ((Real.sqrt (μ (idx s)) : ℂ) * star (Umat j (idx s)))) =
            ∑ t : Fin N,
              (x t / (Real.sqrt (μ (idx t)) : ℂ)) * (Real.sqrt (μ (idx s)) : ℂ) *
                (∑ j : Fin (n + 1), star (Umat j (idx s)) * Umat j (idx t)) := by
          dsimp only [α]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hswap]
        have horth :
            ∀ t : Fin N,
              (∑ j : Fin (n + 1), star (Umat j (idx s)) * Umat j (idx t)) =
                if s = t then 1 else 0 := by
          intro t
          have huni_entry := congrFun (congrFun hUmat_unitary_left (idx s)) (idx t)
          simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at huni_entry
          have hiff : idx s = idx t ↔ s = t := hidx_inj.eq_iff
          simpa [hiff] using huni_entry
        simp_rw [horth]
        rw [Finset.sum_eq_single s]
        · have hsq_ne : (Real.sqrt (μ (idx s)) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hidx_pos s)).ne'
          simp [div_mul_cancel₀ _ hsq_ne]
        · intro t _ hts
          simp [Ne.symm hts]
        · intro hmem
          exact absurd (Finset.mem_univ s) hmem
      rw [← hx_eq]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hv_toeplitz : ∀ j k : Fin n, ⟪v j.succ, v k.succ⟫_ℂ = ⟪v j.castSucc, v k.castSucc⟫_ℂ := by
      intro j k
      rw [hv_inner, hv_inner]
      have hdiff : ((k.succ : ℤ) - (j.succ : ℤ)) = ((k.castSucc : ℤ) - (j.castSucc : ℤ)) := by
        simp
      have heq_iff : j.succ = k.succ ↔ j.castSucc = k.castSucc := by
        simp [Fin.ext_iff]
      simp only [T', Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hT_def, hdiff, heq_iff]
    obtain ⟨ζ, β, hζ_inj, hζ_norm, hβ_ne, hinner_0k⟩ :=
      toeplitz_shift_spectral_atoms hN_pos hN_le v hv_span hv_toeplitz
    let φ : Fin N → ℝ := fun r =>
      let a := Complex.arg (star (ζ r))
      if a < 0 then a + 2 * Real.pi else a
    have hφ_range : ∀ r : Fin N, 0 ≤ φ r ∧ φ r < 2 * Real.pi := by
      intro r
      have hmem := Complex.arg_mem_Ioc (star (ζ r))
      have hpi : 0 < Real.pi := Real.pi_pos
      dsimp only [φ]
      split_ifs with hlt
      · constructor <;> linarith [hmem.1, hmem.2]
      · push Not at hlt
        constructor <;> linarith [hmem.1, hmem.2]
    have hφ_exp : ∀ r : Fin N, Complex.exp (Complex.I * (φ r : ℂ)) = star (ζ r) := by
      intro r
      have harg_eq : Complex.exp ((Complex.arg (star (ζ r)) : ℂ) * Complex.I) = star (ζ r) := by
        simpa [hζ_norm r] using Complex.norm_mul_exp_arg_mul_I (star (ζ r))
      dsimp only [φ]
      split_ifs with hlt
      · have harg_shift :
            Complex.I * (((Complex.arg (star (ζ r)) + 2 * Real.pi : ℝ) : ℂ)) =
              (Complex.arg (star (ζ r)) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
          push_cast
          ring
        rw [harg_shift, Complex.exp_periodic, harg_eq]
      · rw [mul_comm, harg_eq]
    have hφ_neg_exp : ∀ r : Fin N, Complex.exp (-(Complex.I * (φ r : ℂ))) = ζ r := by
      intro r
      rw [Complex.exp_neg, hφ_exp r]
      have hprod : star (ζ r) * ζ r = 1 := by
        have hnorm_sq : ((‖ζ r‖ ^ 2 : ℝ) : ℂ) = star (ζ r) * ζ r := by
          simpa [Complex.star_def, mul_comm] using (Complex.mul_conj' (ζ r)).symm
        rw [hζ_norm r] at hnorm_sq
        simpa using hnorm_sq.symm
      exact inv_eq_of_mul_eq_one_right hprod
    have hφ_inj : Function.Injective φ := by
      intro r₁ r₂ hφeq
      apply hζ_inj
      rw [← hφ_neg_exp r₁, ← hφ_neg_exp r₂, hφeq]
    let angleSet : Finset ℝ := Finset.univ.image φ
    have hcard : angleSet.card = N := by
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_fin]
    let emb : Fin N ↪o ℝ := angleSet.orderEmbOfFin hcard
    have hmem_image : ∀ j : Fin N, ∃ r : Fin N, φ r = emb j := by
      intro j
      have hmem : emb j ∈ angleSet := Finset.orderEmbOfFin_mem angleSet hcard j
      rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
      exact ⟨r, hr⟩
    let permFun : Fin N → Fin N := fun j => Classical.choose (hmem_image j)
    have hperm_spec : ∀ j : Fin N, φ (permFun j) = emb j := fun j =>
      Classical.choose_spec (hmem_image j)
    have hperm_inj : Function.Injective permFun := by
      intro j₁ j₂ hEq
      apply emb.injective
      rw [← hperm_spec j₁, ← hperm_spec j₂, hEq]
    let perm : Fin N ≃ Fin N :=
      Equiv.ofBijective permFun (Finite.injective_iff_bijective.mp hperm_inj)
    have hangle_span : emb ⟨N - 1, by omega⟩ < emb ⟨0, by omega⟩ + 2 * Real.pi := by
      have hlast : emb ⟨N - 1, by omega⟩ < 2 * Real.pi := by
        rw [← hperm_spec ⟨N - 1, by omega⟩]
        exact (hφ_range _).2
      have hfirst : 0 ≤ emb ⟨0, by omega⟩ := by
        rw [← hperm_spec ⟨0, by omega⟩]
        exact (hφ_range _).1
      linarith
    let cfg : AtomicConfig :=
      { N := N
        hN := hN_pos
        mass := fun j => ‖β (perm j)‖ ^ 2
        hmass := fun j => by
          have hne : β (perm j) ≠ 0 := hβ_ne (perm j)
          positivity
        angle := fun j => emb j
        hangle_strict := emb.strictMono
        hangle_span := hangle_span }
    refine ⟨lamMin, cfg, hlamMin_pos, hN_le, ?_⟩
    intro k hkn
    have hk_lt : k < n + 1 := by omega
    have hT'_val :
        T' 0 ⟨k, hk_lt⟩ = if k = 0 then c 0 - (lamMin : ℂ) else c (k : ℤ) := by
      by_cases hk0 : k = 0
      · subst hk0
        simp [T', hT_def]
      · have hne : (0 : Fin (n + 1)) ≠ ⟨k, hk_lt⟩ := by
          intro h
          exact hk0 (by simpa [Fin.ext_iff] using h.symm)
        simp [T', hT_def, hk0, hne]
    rw [← hT'_val, ← hv_inner 0 ⟨k, hk_lt⟩, hinner_0k k hk_lt]
    rw [← Equiv.sum_comp perm (fun r : Fin N => ((‖β r‖ ^ 2 : ℝ) : ℂ) * (ζ r) ^ k)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hexp_k :
        (ζ (perm j)) ^ k =
          Complex.exp (-(k : ℂ) * Complex.I * (cfg.angle j : ℂ)) := by
      have hζ_exp : ζ (perm j) = Complex.exp (-(Complex.I * (cfg.angle j : ℂ))) := by
        have hspec : φ (perm j) = cfg.angle j := hperm_spec j
        rw [← hspec]
        exact (hφ_neg_exp (perm j)).symm
      rw [hζ_exp, ← Complex.exp_nat_mul]
      congr 1
      ring
    simp only [cfg, hexp_k]

private lemma iteratedDeriv_inv_sub_on_ball (w : ℂ) (hw : ‖w‖ = 1) :
    ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      iteratedDeriv k (fun x : ℂ => (w - x)⁻¹) z = (k.factorial : ℂ) * (w - z)⁻¹ ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro z _
    simp
  | succ m ihm =>
    intro z hz
    have hne : w - z ≠ 0 := by
      intro hsub_zero
      have hwz : w = z := sub_eq_zero.mp hsub_zero
      have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      rw [← hwz, hw] at hz_lt
      exact lt_irrefl 1 hz_lt
    have heq :
        iteratedDeriv m (fun x : ℂ => (w - x)⁻¹) =ᶠ[nhds z]
          fun x : ℂ => (m.factorial : ℂ) * (w - x)⁻¹ ^ (m + 1) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) ihm
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hsub : HasDerivAt (fun x : ℂ => w - x) (-1) z := (hasDerivAt_id z).const_sub w
    have hinv : HasDerivAt (fun x : ℂ => (w - x)⁻¹) ((w - z)⁻¹ ^ 2) z := by
      have h := hsub.fun_inv hne
      have hsimp : -(-1) / (w - z) ^ 2 = (w - z)⁻¹ ^ 2 := by
        field_simp [hne]
      rw [hsimp] at h
      exact h
    have hpow := hinv.fun_pow (m + 1)
    have hmul := hpow.const_mul (m.factorial : ℂ)
    rw [hmul.deriv]
    rw [Nat.factorial_succ]
    push_cast
    ring

private lemma differentiableOn_atomicHerglotz (cfg : AtomicConfig) :
    DifferentiableOn ℂ (atomicHerglotz cfg) (Metric.ball 0 1) := by
  unfold atomicHerglotz
  refine DifferentiableOn.fun_sum fun j _ => ?_
  refine (differentiableOn_const _).mul ?_
  refine ((differentiableOn_const _).add differentiableOn_id).div
    ((differentiableOn_const _).sub differentiableOn_id) ?_
  intro z hz hsub_zero
  have heq : Complex.exp (Complex.I * (cfg.angle j : ℂ)) = z := sub_eq_zero.mp hsub_zero
  have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hnorm : ‖Complex.exp (Complex.I * (cfg.angle j : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [← heq, hnorm] at hz_lt
  exact lt_irrefl 1 hz_lt

private lemma iteratedDeriv_atomicHerglotz_zero (cfg : AtomicConfig) :
    atomicHerglotz cfg 0 = (∑ j : Fin cfg.N, (cfg.mass j : ℂ)) ∧
      ∀ k : ℕ, 1 ≤ k →
        iteratedDeriv k (atomicHerglotz cfg) 0 =
          2 * (k.factorial : ℂ) *
            ∑ j : Fin cfg.N,
              (cfg.mass j : ℂ) * Complex.exp (-(k : ℂ) * Complex.I * (cfg.angle j : ℂ)) := by
  constructor
  · unfold atomicHerglotz
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  · intro k hk
    have hterm_diff :
        ∀ j : Fin cfg.N,
          DifferentiableOn ℂ
            (fun z =>
              (cfg.mass j : ℂ) *
                ((Complex.exp (Complex.I * (cfg.angle j : ℂ)) + z) /
                  (Complex.exp (Complex.I * (cfg.angle j : ℂ)) - z)))
            (Metric.ball 0 1) := by
      intro j
      refine (differentiableOn_const _).mul ?_
      refine ((differentiableOn_const _).add differentiableOn_id).div
        ((differentiableOn_const _).sub differentiableOn_id) ?_
      intro z hz hsub_zero
      have heq : Complex.exp (Complex.I * (cfg.angle j : ℂ)) = z := sub_eq_zero.mp hsub_zero
      have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hnorm : ‖Complex.exp (Complex.I * (cfg.angle j : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      rw [← heq, hnorm] at hz_lt
      exact lt_irrefl 1 hz_lt
    have hterm_cd :
        ∀ j ∈ (Finset.univ : Finset (Fin cfg.N)),
          ContDiffAt ℂ k
            (fun z =>
              (cfg.mass j : ℂ) *
                ((Complex.exp (Complex.I * (cfg.angle j : ℂ)) + z) /
                  (Complex.exp (Complex.I * (cfg.angle j : ℂ)) - z)))
            0 := by
      intro j _
      exact ((hterm_diff j).analyticAt (Metric.ball_mem_nhds 0 zero_lt_one)).contDiffAt
    unfold atomicHerglotz
    rw [iteratedDeriv_fun_sum hterm_cd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    let w : ℂ := Complex.exp (Complex.I * (cfg.angle j : ℂ))
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hsplit :
        (fun z : ℂ => (w + z) / (w - z)) =ᶠ[nhds (0 : ℂ)]
          fun z : ℂ => (-1 : ℂ) + (2 * w) * (w - z)⁻¹ := by
      refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) ?_
      intro z hz
      have hne : w - z ≠ 0 := by
        intro hsub_zero
        have heq : w = z := sub_eq_zero.mp hsub_zero
        have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
        rw [← heq, hw_norm] at hz_lt
        exact lt_irrefl 1 hz_lt
      field_simp [hne]
      ring
    rw [iteratedDeriv_const_mul_field, hsplit.iteratedDeriv_eq k,
      iteratedDeriv_const_add (Nat.pos_of_ne_zero (by omega)) (-1 : ℂ),
      iteratedDeriv_const_mul_field,
      iteratedDeriv_inv_sub_on_ball w hw_norm k 0 (Metric.mem_ball_self zero_lt_one)]
    have hpow : w * (w - 0)⁻¹ ^ (k + 1) = Complex.exp (-(k : ℂ) * Complex.I * (cfg.angle j : ℂ)) := by
      rw [sub_zero, pow_succ', ← mul_assoc, mul_inv_cancel₀ hw_ne, one_mul]
      dsimp [w]
      rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
      congr 1
      ring
    calc
      (cfg.mass j : ℂ) * (2 * w * ((k.factorial : ℂ) * (w - 0)⁻¹ ^ (k + 1)))
          = 2 * (k.factorial : ℂ) * ((cfg.mass j : ℂ) * (w * (w - 0)⁻¹ ^ (k + 1))) := by ring
      _ = 2 * (k.factorial : ℂ) *
            ((cfg.mass j : ℂ) * Complex.exp (-(k : ℂ) * Complex.I * (cfg.angle j : ℂ))) := by
          rw [hpow]

private lemma iteratedDeriv_exp_neg_eq_of_iteratedDeriv_eq
    (u v : ℂ → ℂ)
    (hu : DifferentiableOn ℂ u (Metric.ball 0 1))
    (hv : DifferentiableOn ℂ v (Metric.ball 0 1))
    (n : ℕ)
    (hderiv : ∀ k : ℕ, k ≤ n → iteratedDeriv k u 0 = iteratedDeriv k v 0) :
    ∀ m : ℕ, m ≤ n →
      iteratedDeriv m (fun z => Complex.exp (-u z)) 0 =
        iteratedDeriv m (fun z => Complex.exp (-v z)) 0 := by
  have hu_exp : DifferentiableOn ℂ (fun z => Complex.exp (-u z)) (Metric.ball 0 1) :=
    hu.neg.cexp
  have hv_exp : DifferentiableOn ℂ (fun z => Complex.exp (-v z)) (Metric.ball 0 1) :=
    hv.neg.cexp
  have hu_dneg : DifferentiableOn ℂ (fun z => -deriv u z) (Metric.ball 0 1) :=
    (hu.deriv Metric.isOpen_ball).neg
  have hv_dneg : DifferentiableOn ℂ (fun z => -deriv v z) (Metric.ball 0 1) :=
    (hv.deriv Metric.isOpen_ball).neg
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    cases m with
    | zero =>
      simp only [iteratedDeriv_zero]
      have hzero_eq := hderiv 0 (Nat.zero_le n)
      simp only [iteratedDeriv_zero] at hzero_eq
      rw [hzero_eq]
    | succ k =>
      have hdu :
          deriv (fun z => Complex.exp (-u z)) =ᶠ[nhds (0 : ℂ)]
            fun z => Complex.exp (-u z) * (-deriv u z) := by
        refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) ?_
        intro z hz
        have hu_at : HasDerivAt u (deriv u z) z :=
          (hu.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
        exact (hu_at.neg.cexp).deriv
      have hdv :
          deriv (fun z => Complex.exp (-v z)) =ᶠ[nhds (0 : ℂ)]
            fun z => Complex.exp (-v z) * (-deriv v z) := by
        refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) ?_
        intro z hz
        have hv_at : HasDerivAt v (deriv v z) z :=
          (hv.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
        exact (hv_at.neg.cexp).deriv
      have hcu : ContDiffAt ℂ k (fun z => Complex.exp (-u z)) 0 :=
        (hu_exp.analyticAt (Metric.ball_mem_nhds 0 zero_lt_one)).contDiffAt
      have hcv : ContDiffAt ℂ k (fun z => Complex.exp (-v z)) 0 :=
        (hv_exp.analyticAt (Metric.ball_mem_nhds 0 zero_lt_one)).contDiffAt
      have hcdu : ContDiffAt ℂ k (fun z => -deriv u z) 0 :=
        (hu_dneg.analyticAt (Metric.ball_mem_nhds 0 zero_lt_one)).contDiffAt
      have hcdv : ContDiffAt ℂ k (fun z => -deriv v z) 0 :=
        (hv_dneg.analyticAt (Metric.ball_mem_nhds 0 zero_lt_one)).contDiffAt
      rw [iteratedDeriv_succ', hdu.iteratedDeriv_eq k, iteratedDeriv_fun_mul hcu hcdu,
        iteratedDeriv_succ', hdv.iteratedDeriv_eq k, iteratedDeriv_fun_mul hcv hcdv]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < k + 1 := Finset.mem_range.mp hi
      have hleft :
          iteratedDeriv i (fun z => Complex.exp (-u z)) 0 =
            iteratedDeriv i (fun z => Complex.exp (-v z)) 0 :=
        ih i hik (by omega)
      have hright :
          iteratedDeriv (k - i) (fun z => -deriv u z) 0 =
            iteratedDeriv (k - i) (fun z => -deriv v z) 0 := by
        rw [iteratedDeriv_fun_neg, iteratedDeriv_fun_neg, ← iteratedDeriv_succ',
          ← iteratedDeriv_succ', hderiv (k - i + 1) (by omega)]
      rw [hleft, hright]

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
  let q : ℂ → ℂ := fun z => p ((ρ : ℂ) * z)
  have hmaps_closed :
      Set.MapsTo (fun z : ℂ => (ρ : ℂ) * z) (Metric.closedBall 0 1) (Metric.ball 0 1) := by
    intro z hz
    have hz_le : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hnorm : ‖(ρ : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
      nlinarith
    simpa [Metric.mem_ball, dist_zero_right] using hnorm
  have hq_closed : DifferentiableOn ℂ q (Metric.closedBall 0 1) :=
    hp_diff.comp ((differentiableOn_const _).mul differentiableOn_id) hmaps_closed
  have hq_ball : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    hq_closed.mono Metric.ball_subset_closedBall
  have hq_im0 : (q 0).im = 0 := by simpa [q] using hp_im0
  let u : ℝ → ℝ := fun θ => (q (Complex.exp ((θ : ℂ) * Complex.I))).re
  have hu_cont : Continuous u := by
    have hcircle : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
    have hmem : ∀ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
      intro θ
      simp [Metric.mem_closedBall, Complex.norm_exp_ofReal_mul_I]
    exact Complex.continuous_re.comp (hq_closed.continuousOn.comp_continuous hcircle hmem)
  have hu_pos : ∀ θ : ℝ, 0 < u θ := by
    intro θ
    have hmem : Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 := by
      simp [Metric.mem_closedBall, Complex.norm_exp_ofReal_mul_I]
    exact hp_re _ (hmaps_closed hmem)
  obtain ⟨hc0, hck⟩ := fourier_taylor_coeff_of_herglotz q hq_closed hq_im0
  let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun j k => circleFourier u ((k : ℤ) - (j : ℤ))
  obtain ⟨hT_herm, hT_pos⟩ := toeplitz_hermitian_and_pos n u hu_cont hu_pos
  rcases caratheodory_toeplitz_representation n (circleFourier u) T (fun j k => rfl) hT_herm hT_pos
    with hflat | ⟨lamMin, cfg, hlamMin_pos, hN_le, hcfg_match⟩
  · left
    have hderiv_const :
        ∀ k : ℕ, k ≤ n → iteratedDeriv k q 0 = iteratedDeriv k (fun _ : ℂ => q 0) 0 := by
      intro k hk
      cases k with
      | zero => simp
      | succ m =>
        have hck_m :
            iteratedDeriv (m + 1) q 0 / ((m + 1).factorial : ℂ) =
              2 * circleFourier u ((m + 1 : ℕ) : ℤ) :=
          hck (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
        rw [hflat (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hk, mul_zero] at hck_m
        have hfac_ne : ((m + 1).factorial : ℂ) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero (m + 1)
        have hderiv_zero : iteratedDeriv (m + 1) q 0 = 0 := (div_eq_zero_iff.mp hck_m).resolve_right hfac_ne
        rw [hderiv_zero, iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero m)]
    have heq :=
      iteratedDeriv_exp_neg_eq_of_iteratedDeriv_eq q (fun _ => q 0)
        hq_ball (differentiableOn_const _) n hderiv_const n le_rfl
    rw [heq, iteratedDeriv_const, ite_eq_right (by omega)]
  · right
    refine ⟨cfg, hN_le, ?_⟩
    let q' : ℂ → ℂ := fun z => q z - (lamMin : ℂ)
    have hq'_ball : DifferentiableOn ℂ q' (Metric.ball 0 1) :=
      hq_ball.sub (differentiableOn_const _)
    obtain ⟨hH0, hHk⟩ := iteratedDeriv_atomicHerglotz_zero cfg
    have hderiv_match :
        ∀ k : ℕ, k ≤ n → iteratedDeriv k q' 0 = iteratedDeriv k (atomicHerglotz cfg) 0 := by
      intro k hk
      cases k with
      | zero =>
        simp only [iteratedDeriv_zero, q']
        have hm0 := hcfg_match 0 (Nat.zero_le n)
        simp only [↓reduceIte, Nat.cast_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one] at hm0
        rw [show q 0 = circleFourier u 0 from hc0, hm0, hH0]
      | succ m =>
        have hm_pos : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
        have hq'_k : iteratedDeriv (m + 1) q' 0 = iteratedDeriv (m + 1) q 0 := by
          have hsub :=
            iteratedDeriv_sub (n := m + 1) (x := (0 : ℂ))
              ((hq_ball.analyticAt (Metric.ball_mem_nhds 0 zero_lt_one)).contDiffAt)
              (contDiffAt_const (c := (lamMin : ℂ)))
          have hpi : q' = q - fun _ : ℂ => (lamMin : ℂ) := rfl
          rw [hpi, hsub, iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero m), sub_zero]
        have hck_m :
            iteratedDeriv (m + 1) q 0 / ((m + 1).factorial : ℂ) =
              2 * circleFourier u ((m + 1 : ℕ) : ℤ) :=
          hck (m + 1) hm_pos
        have hfac_ne : ((m + 1).factorial : ℂ) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero (m + 1)
        have hq_k :
            iteratedDeriv (m + 1) q 0 =
              2 * ((m + 1).factorial : ℂ) * circleFourier u ((m + 1 : ℕ) : ℤ) := by
          have hmul_fac := congrArg (fun z => z * ((m + 1).factorial : ℂ)) hck_m
          rw [div_mul_cancel₀ _ hfac_ne] at hmul_fac
          rw [hmul_fac]
          ring
        have hmatch := hcfg_match (m + 1) hk
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hmatch
        rw [hq'_k, hq_k, hHk (m + 1) hm_pos, hmatch]
    have hexp_eq :
        iteratedDeriv n (fun z => Complex.exp (-q' z)) 0 =
          iteratedDeriv n (atomicInner cfg) 0 :=
      iteratedDeriv_exp_neg_eq_of_iteratedDeriv_eq q' (atomicHerglotz cfg)
        hq'_ball (differentiableOn_atomicHerglotz cfg) n hderiv_match n le_rfl
    have hfactor :
        (fun z : ℂ => Complex.exp (-q z)) =
          fun z : ℂ => Complex.exp (-(lamMin : ℂ)) * Complex.exp (-q' z) := by
      ext z
      rw [← Complex.exp_add]
      congr 1
      dsimp [q']
      ring
    have hderiv_factor :
        iteratedDeriv n (fun z => Complex.exp (-q z)) 0 =
          Complex.exp (-(lamMin : ℂ)) * iteratedDeriv n (atomicInner cfg) 0 := by
      rw [hfactor, iteratedDeriv_const_mul_field, hexp_eq]
    have hnorm_factor :
        ‖iteratedDeriv n (fun z => Complex.exp (-q z)) 0 / (n.factorial : ℂ)‖ =
          Real.exp (-lamMin) * ‖iteratedDeriv n (atomicInner cfg) 0 / (n.factorial : ℂ)‖ := by
      rw [hderiv_factor, mul_div_assoc, norm_mul, Complex.norm_exp, Complex.neg_re,
        Complex.ofReal_re]
    have hexp_le : Real.exp (-lamMin) ≤ 1 := by
      have : -lamMin ≤ 0 := by linarith
      exact Real.exp_le_one_iff.mpr this
    calc
      ‖iteratedDeriv n (fun z => Complex.exp (-p ((ρ : ℂ) * z))) 0 / (n.factorial : ℂ)‖
          = Real.exp (-lamMin) * ‖iteratedDeriv n (atomicInner cfg) 0 / (n.factorial : ℂ)‖ :=
          hnorm_factor
      _ ≤ 1 * ‖iteratedDeriv n (atomicInner cfg) 0 / (n.factorial : ℂ)‖ :=
          mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
      _ = ‖iteratedDeriv n (atomicInner cfg) 0 / (n.factorial : ℂ)‖ := one_mul _

end KrzyzUniformBound
