module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import KrzyzUniformBound.CaratheodoryToeplitz
public import KrzyzUniformBound.Defs
public import KrzyzUniformBound.LogRepresentation

/-!
# Boundary Cosine Integral for Atomic Singular Inner Functions and Full Reduction

This module completes the complex-analytic reduction for Krzyż's conjecture:

* `atomicInner_coeff_eq_cos_integral`: For any `N`-atomic configuration `cfg` and `n : ℕ`,
  applying Cauchy's integral formula on circles `|z| = r < 1` and passing to the boundary
  `r → 1⁻` via dominated convergence expresses the modulus of the `n`-th Taylor coefficient
  `‖iteratedDeriv n (atomicInner cfg) 0 / n!‖` as a `2π`-periodic boundary cosine integral
  `(1 / (2π)) * ∫ θ in cfg.firstAngle..(cfg.firstAngle + 2π), cos (atomicPhase cfg θ - n * θ - θ₀)`.
* `krzyz_reduction_to_atomic_cos_integral`: Combines `exists_holomorphic_neg_log`,
  `exists_atomic_dominating_coeff`, and `atomicInner_coeff_eq_cos_integral`, letting `ρ → 1⁻`,
  to reduce any uniform bound `C ≥ 0` on all bounded nonvanishing holomorphic functions
  `f : 𝔻 → ℂ` with `‖f z‖ ≤ 1` to the same bound on `N`-atomic boundary cosine integrals
  with `N ≤ n`.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace KrzyzUniformBound

private lemma herglotz_kernel_re_pos (t : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    0 < ((Complex.exp (Complex.I * (t : ℂ)) + z) /
      (Complex.exp (Complex.I * (t : ℂ)) - z)).re := by
  let w : ℂ := Complex.exp (Complex.I * (t : ℂ))
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hden_ne : w - z ≠ 0 := by
    intro hsub_zero
    have heq : w = z := sub_eq_zero.mp hsub_zero
    rw [← heq, hw_norm] at hz
    exact lt_irrefl 1 hz
  have hnorm_pos : 0 < ‖w - z‖ ^ 2 := by
    have : 0 < ‖w - z‖ := norm_pos_iff.mpr hden_ne
    positivity
  have hmul_conj :
      (w - z) * starRingEnd ℂ (w - z) = ((‖w - z‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (w - z)
  have hdiv_eq :
      (w + z) / (w - z) =
        ((w + z) * starRingEnd ℂ (w - z)) / ((‖w - z‖ ^ 2 : ℝ) : ℂ) := by
    have hconj_ne : starRingEnd ℂ (w - z) ≠ 0 := by
      rwa [ne_eq, map_eq_zero]
    rw [← hmul_conj, mul_div_mul_right _ _ hconj_ne]
  have hre_num : ((w + z) * starRingEnd ℂ (w - z)).re = 1 - ‖z‖ ^ 2 := by
    have hexpand :
        (w + z) * starRingEnd ℂ (w - z) =
          w * starRingEnd ℂ w - z * starRingEnd ℂ z +
            (z * starRingEnd ℂ w - starRingEnd ℂ (z * starRingEnd ℂ w)) := by
      simp only [map_sub, map_mul, Complex.conj_conj]
      ring
    have hwsq : (w * starRingEnd ℂ w).re = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm]
      norm_num
    have hzsq : (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hcross : (z * starRingEnd ℂ w - starRingEnd ℂ (z * starRingEnd ℂ w)).re = 0 := by
      simp
    rw [hexpand, Complex.add_re, Complex.sub_re, hwsq, hzsq, hcross, add_zero]
  change 0 < ((w + z) / (w - z)).re
  rw [hdiv_eq, Complex.div_ofReal_re, hre_num]
  have hnum_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  exact div_pos hnum_pos hnorm_pos

private lemma norm_atomicInner_le_one (cfg : AtomicConfig) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖atomicInner cfg z‖ ≤ 1 := by
  unfold atomicInner
  rw [Complex.norm_exp, Complex.neg_re]
  have hre_nonneg : 0 ≤ (atomicHerglotz cfg z).re := by
    unfold atomicHerglotz
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg (cfg.hmass j).le (herglotz_kernel_re_pos (cfg.angle j) hz).le
  exact Real.exp_le_one_iff.mpr (by linarith)

private lemma differentiableOn_atomicInner_ball (cfg : AtomicConfig) :
    DifferentiableOn ℂ (atomicInner cfg) (Metric.ball 0 1) := by
  unfold atomicInner
  refine DifferentiableOn.cexp (DifferentiableOn.neg ?_)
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

private lemma herglotz_kernel_boundary_eq (t θ : ℝ)
    (hsin : Real.sin ((θ - t) / 2) ≠ 0) :
    Complex.exp (Complex.I * (t : ℂ)) - Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 ∧
      (Complex.exp (Complex.I * (t : ℂ)) + Complex.exp ((θ : ℂ) * Complex.I)) /
        (Complex.exp (Complex.I * (t : ℂ)) - Complex.exp ((θ : ℂ) * Complex.I)) =
          Complex.I * ((Real.cos ((θ - t) / 2) / Real.sin ((θ - t) / 2) : ℝ) : ℂ) := by
  let s : ℝ := (θ - t) / 2
  let m : ℝ := (θ + t) / 2
  have ht : (Complex.I * (t : ℂ)) = Complex.I * (m : ℂ) - Complex.I * (s : ℂ) := by
    dsimp [s, m]
    push_cast
    ring
  have hθ : ((θ : ℂ) * Complex.I) = Complex.I * (m : ℂ) + Complex.I * (s : ℂ) := by
    dsimp [s, m]
    push_cast
    ring
  have hsum :
      Complex.exp (Complex.I * (t : ℂ)) + Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp (Complex.I * (m : ℂ)) * (2 * (Real.cos s : ℂ)) := by
    rw [ht, hθ, Complex.exp_sub, Complex.exp_add]
    have hfactor :
        Complex.exp (Complex.I * (m : ℂ)) / Complex.exp (Complex.I * (s : ℂ)) +
            Complex.exp (Complex.I * (m : ℂ)) * Complex.exp (Complex.I * (s : ℂ)) =
          Complex.exp (Complex.I * (m : ℂ)) *
            (Complex.exp (-(Complex.I * (s : ℂ))) + Complex.exp (Complex.I * (s : ℂ))) := by
      rw [Complex.exp_neg, div_eq_mul_inv]
      ring
    rw [hfactor]
    congr 1
    have hcos :
        Complex.exp (-(Complex.I * (s : ℂ))) + Complex.exp (Complex.I * (s : ℂ)) =
          2 * (Real.cos s : ℂ) := by
      have ha : Complex.exp (Complex.I * (s : ℂ)) = (Real.cos s : ℂ) + (Real.sin s : ℂ) * Complex.I := by
        rw [mul_comm, Complex.exp_mul_I]
        simp [Complex.ofReal_cos, Complex.ofReal_sin]
      have hb :
          Complex.exp (-(Complex.I * (s : ℂ))) = (Real.cos s : ℂ) - (Real.sin s : ℂ) * Complex.I := by
        have : -(Complex.I * (s : ℂ)) = ((-s : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.exp_mul_I]
        simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
      rw [ha, hb]
      ring
    exact hcos
  have hdiff :
      Complex.exp (Complex.I * (t : ℂ)) - Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp (Complex.I * (m : ℂ)) * (-2 * Complex.I * (Real.sin s : ℂ)) := by
    rw [ht, hθ, Complex.exp_sub, Complex.exp_add]
    have hfactor :
        Complex.exp (Complex.I * (m : ℂ)) / Complex.exp (Complex.I * (s : ℂ)) -
            Complex.exp (Complex.I * (m : ℂ)) * Complex.exp (Complex.I * (s : ℂ)) =
          Complex.exp (Complex.I * (m : ℂ)) *
            (Complex.exp (-(Complex.I * (s : ℂ))) - Complex.exp (Complex.I * (s : ℂ))) := by
      rw [Complex.exp_neg, div_eq_mul_inv]
      ring
    rw [hfactor]
    congr 1
    have hsin_eq :
        Complex.exp (-(Complex.I * (s : ℂ))) - Complex.exp (Complex.I * (s : ℂ)) =
          -2 * Complex.I * (Real.sin s : ℂ) := by
      have ha : Complex.exp (Complex.I * (s : ℂ)) = (Real.cos s : ℂ) + (Real.sin s : ℂ) * Complex.I := by
        rw [mul_comm, Complex.exp_mul_I]
        simp [Complex.ofReal_cos, Complex.ofReal_sin]
      have hb :
          Complex.exp (-(Complex.I * (s : ℂ))) = (Real.cos s : ℂ) - (Real.sin s : ℂ) * Complex.I := by
        have : -(Complex.I * (s : ℂ)) = ((-s : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.exp_mul_I]
        simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
      rw [ha, hb]
      ring
    exact hsin_eq
  have hsinC : (Real.sin s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hexp_ne : Complex.exp (Complex.I * (m : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hden_ne :
      Complex.exp (Complex.I * (t : ℂ)) - Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
    rw [hdiff]
    exact mul_ne_zero hexp_ne (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hsinC)
  refine ⟨hden_ne, ?_⟩
  rw [hsum, hdiff, mul_div_mul_left _ _ hexp_ne, Complex.ofReal_div]
  have hden : -2 * Complex.I * (Real.sin s : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hsinC
  rw [div_eq_iff hden]
  calc
    2 * (Real.cos s : ℂ)
        = (-2 * (Complex.I * Complex.I)) * ((Real.cos s : ℂ) / (Real.sin s : ℂ) * (Real.sin s : ℂ)) := by
          rw [Complex.I_mul_I, div_mul_cancel₀ _ hsinC]
          ring
    _ = Complex.I * ((Real.cos s : ℂ) / (Real.sin s : ℂ)) * (-2 * Complex.I * (Real.sin s : ℂ)) := by
          ring

private lemma ae_sin_half_sub_ne_zero (cfg : AtomicConfig) :
    ∀ᵐ θ : ℝ ∂MeasureTheory.volume, ∀ j : Fin cfg.N, Real.sin ((θ - cfg.angle j) / 2) ≠ 0 := by
  let bad : Set ℝ := ⋃ j : Fin cfg.N, ⋃ k : ℤ, {cfg.angle j + 2 * (k : ℝ) * Real.pi}
  have hbad_count : bad.Countable :=
    Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Set.countable_singleton _
  have hbad_zero : MeasureTheory.volume bad = 0 := hbad_count.measure_zero _
  have hcompl : ∀ᵐ θ : ℝ ∂MeasureTheory.volume, θ ∉ bad :=
    MeasureTheory.ae_iff.mpr (by simpa using hbad_zero)
  filter_upwards [hcompl] with θ hθ j hsin
  apply hθ
  rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
  refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, ?_⟩⟩
  simp only [Set.mem_singleton_iff]
  linarith

private lemma cos_atomicPhase_periodic (cfg : AtomicConfig) (n : ℕ) (θ₀ : ℝ) :
    Function.Periodic (fun θ : ℝ => Real.cos (atomicPhase cfg θ - (n : ℝ) * θ - θ₀))
      (2 * Real.pi) := by
  intro θ
  have harg :
      atomicPhase cfg (θ + 2 * Real.pi) - (n : ℝ) * (θ + 2 * Real.pi) - θ₀ =
        (atomicPhase cfg θ - (n : ℝ) * θ - θ₀) + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [atomicPhase_periodic cfg θ]
    simp only [Int.cast_neg, Int.cast_natCast]
    ring
  dsimp only
  rw [harg]
  exact Real.cos_periodic.int_mul (-(n : ℤ)) _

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
  let w : ℂ := iteratedDeriv n (atomicInner cfg) 0 / (n.factorial : ℂ)
  let r : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hr_half : ∀ k : ℕ, (1 / 2 : ℝ) ≤ r k := by
    intro k
    dsimp [r]
    have hden_ge : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hden_ge
    linarith
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k => lt_of_lt_of_le (by norm_num) (hr_half k)
  have hr_lt : ∀ k : ℕ, r k < 1 := by
    intro k
    dsimp [r]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hr_tendsto : Filter.Tendsto r Filter.atTop (nhds (1 : ℝ)) := by
    have hinv : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) Filter.atTop (nhds (0 : ℝ)) := by
      have h :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      refine h.congr fun k => ?_
      dsimp only [Function.comp_def]
      push_cast
      ring
    simpa [r] using tendsto_const_nhds.sub hinv
  let F : ℕ → ℝ → ℂ := fun k θ =>
    atomicInner cfg ((r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      (((r k : ℂ) ^ n)⁻¹ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I))
  let F_lim : ℝ → ℂ := fun θ =>
    Complex.exp (Complex.I * ((atomicPhase cfg θ - (n : ℝ) * θ : ℝ) : ℂ))
  have hcauchy_r :
      ∀ k : ℕ,
        (2 * Real.pi : ℂ) * w = ∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ := by
    intro k
    have hsub : Metric.closedBall (0 : ℂ) (r k) ⊆ Metric.ball (0 : ℂ) 1 :=
      Metric.closedBall_subset_ball (hr_lt k)
    have hdiff_k : DifferentiableOn ℂ (atomicInner cfg) (Metric.closedBall 0 (r k)) :=
      (differentiableOn_atomicInner_ball cfg).mono hsub
    have hci := hdiff_k.circleIntegral_one_div_sub_center_pow_smul (hr_pos k) n
    have hrew :
        (∮ z in C(0, r k), (1 / (z - 0) ^ (n + 1)) • atomicInner cfg z) =
          Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ := by
      rw [circleIntegral, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hcm : circleMap 0 (r k) θ = (r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        simp [circleMap]
      have hdcm :
          deriv (circleMap 0 (r k)) θ =
            (r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I := by
        simp [deriv_circleMap, circleMap]
      rw [hcm, hdcm]
      have hcm_ne : (r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (hr_pos k).ne') (Complex.exp_ne_zero _)
      have hpow :
          ((r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              (((r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1))⁻¹ =
            ((r k : ℂ) ^ n)⁻¹ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hcm_ne, one_mul, mul_pow, mul_inv,
          ← Complex.exp_nat_mul, ← Complex.exp_neg]
        congr 2
        ring
      simp only [sub_zero, smul_eq_mul, one_div, F]
      calc
        (r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
            ((((r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1))⁻¹ *
              atomicInner cfg ((r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            = Complex.I *
                (atomicInner cfg ((r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                  (((r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                    (((r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1))⁻¹)) := by ring
        _ = Complex.I *
              (atomicInner cfg ((r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                (((r k : ℂ) ^ n)⁻¹ * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I))) := by
              rw [hpow]
    rw [hrew] at hci
    simp only [smul_eq_mul] at hci
    apply mul_left_cancel₀ Complex.I_ne_zero
    calc
      Complex.I * ((2 * Real.pi : ℂ) * w)
          = (2 * Real.pi * Complex.I / (n.factorial : ℂ)) * iteratedDeriv n (atomicInner cfg) 0 := by
            dsimp [w]
            ring
      _ = Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ := hci.symm
  have hF_cont : ∀ k : ℕ, Continuous (F k) := by
    intro k
    have hmap : Continuous fun θ : ℝ => (r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      fun_prop
    have hmem : ∀ θ : ℝ, (r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := by
      intro θ
      simp [Metric.mem_ball, dist_zero_right, Complex.norm_exp_ofReal_mul_I,
        abs_of_pos (hr_pos k), hr_lt k]
    have hinner_cont : Continuous fun θ : ℝ =>
        atomicInner cfg ((r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
      (differentiableOn_atomicInner_ball cfg).continuousOn.comp_continuous hmap hmem
    exact hinner_cont.mul (by fun_prop)
  have hF_meas :
      ∀ᶠ k in Filter.atTop,
        MeasureTheory.AEStronglyMeasurable (F k)
          (MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi))) :=
    Filter.Eventually.of_forall fun k => (hF_cont k).aestronglyMeasurable
  have hF_bound :
      ∀ᶠ k in Filter.atTop,
        ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ Set.uIoc 0 (2 * Real.pi) → ‖F k θ‖ ≤ (2 : ℝ) ^ n := by
    refine Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun θ _ => ?_
    have hz_norm : ‖(r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_pos k).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr_lt k
    have hinner_le : ‖atomicInner cfg ((r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ 1 :=
      norm_atomicInner_le_one cfg hz_norm
    have hexp_norm : ‖Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
      have harg : -(n : ℂ) * (θ : ℂ) * Complex.I = (((-(n : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hpow_le : (r k ^ n)⁻¹ ≤ (2 : ℝ) ^ n := by
      have hpow_ge : ((1 / 2 : ℝ) ^ n) ≤ r k ^ n := pow_le_pow_left₀ (by norm_num) (hr_half k) n
      have hinv_le : (r k ^ n)⁻¹ ≤ ((1 / 2 : ℝ) ^ n)⁻¹ :=
        inv_anti₀ (by positivity) hpow_ge
      simpa [one_div, inv_pow] using hinv_le
    dsimp [F]
    rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (hr_pos k).le, hexp_norm, mul_one]
    calc
      ‖atomicInner cfg ((r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ * (r k ^ n)⁻¹
          ≤ 1 * (2 : ℝ) ^ n :=
        mul_le_mul hinner_le hpow_le (inv_nonneg.mpr (pow_pos (hr_pos k) n).le) zero_le_one
      _ = (2 : ℝ) ^ n := one_mul _
  have hF_lim :
      ∀ᵐ θ ∂MeasureTheory.volume,
        θ ∈ Set.uIoc 0 (2 * Real.pi) →
          Filter.Tendsto (fun k => F k θ) Filter.atTop (nhds (F_lim θ)) := by
    filter_upwards [ae_sin_half_sub_ne_zero cfg] with θ hsin _
    have hrC : Filter.Tendsto (fun k : ℕ => (r k : ℂ)) Filter.atTop (nhds (1 : ℂ)) := by
      simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tendsto
    have hz_lim :
        Filter.Tendsto (fun k : ℕ => (r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          Filter.atTop (nhds (Complex.exp ((θ : ℂ) * Complex.I))) := by
      simpa using hrC.mul tendsto_const_nhds
    have hH_lim :
        Filter.Tendsto
          (fun k : ℕ => atomicHerglotz cfg ((r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          Filter.atTop (nhds (Complex.I * ((-atomicPhase cfg θ : ℝ) : ℂ))) := by
      have hterm :
          ∀ j : Fin cfg.N,
            Filter.Tendsto
              (fun k : ℕ =>
                (cfg.mass j : ℂ) *
                  ((Complex.exp (Complex.I * (cfg.angle j : ℂ)) +
                      (r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
                    (Complex.exp (Complex.I * (cfg.angle j : ℂ)) -
                      (r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))
              Filter.atTop
              (nhds ((cfg.mass j : ℂ) *
                (Complex.I *
                  ((Real.cos ((θ - cfg.angle j) / 2) / Real.sin ((θ - cfg.angle j) / 2) : ℝ) : ℂ)))) := by
        intro j
        obtain ⟨hden_ne, hval⟩ := herglotz_kernel_boundary_eq (cfg.angle j) θ (hsin j)
        rw [← hval]
        refine tendsto_const_nhds.mul ?_
        exact (tendsto_const_nhds.add hz_lim).div (tendsto_const_nhds.sub hz_lim) hden_ne
      have hsum := tendsto_finsetSum Finset.univ fun j _ => hterm j
      have htarget :
          (∑ j : Fin cfg.N,
            (cfg.mass j : ℂ) *
              (Complex.I *
                ((Real.cos ((θ - cfg.angle j) / 2) / Real.sin ((θ - cfg.angle j) / 2) : ℝ) : ℂ))) =
            Complex.I * ((-atomicPhase cfg θ : ℝ) : ℂ) := by
        unfold atomicPhase
        simp only [neg_neg, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [htarget] at hsum
      exact hsum
    have hinner_lim :
        Filter.Tendsto
          (fun k : ℕ => atomicInner cfg ((r k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          Filter.atTop (nhds (Complex.exp (Complex.I * (atomicPhase cfg θ : ℂ)))) := by
      have hexp_lim := (hH_lim.neg).cexp
      have hneg : -(Complex.I * ((-atomicPhase cfg θ : ℝ) : ℂ)) =
          Complex.I * (atomicPhase cfg θ : ℂ) := by
        push_cast
        ring
      simpa [atomicInner, hneg] using hexp_lim
    have hpow_lim :
        Filter.Tendsto (fun k : ℕ => ((r k : ℂ) ^ n)⁻¹) Filter.atTop (nhds (1 : ℂ)) := by
      have hr_pow_lim : Filter.Tendsto (fun k : ℕ => (r k : ℂ) ^ n) Filter.atTop (nhds ((1 : ℂ) ^ n)) :=
        hrC.pow n
      have hinv_lim := hr_pow_lim.inv₀ (by simp)
      simpa using hinv_lim
    have hprod :=
      hinner_lim.mul
        (hpow_lim.mul (tendsto_const_nhds (x := Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I))))
    have hlim_eq :
        Complex.exp (Complex.I * (atomicPhase cfg θ : ℂ)) *
            (1 * Complex.exp (-(n : ℂ) * (θ : ℂ) * Complex.I)) = F_lim θ := by
      dsimp [F_lim]
      rw [one_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hlim_eq] at hprod
    exact hprod
  have hdom :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ : ℝ => (2 : ℝ) ^ n)
      hF_meas hF_bound intervalIntegrable_const hF_lim
  have hconst_lim :
      Filter.Tendsto (fun k : ℕ => ∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ)
        Filter.atTop (nhds ((2 * Real.pi : ℂ) * w)) := by
    simp_rw [← hcauchy_r]
    exact tendsto_const_nhds
  have hw_int :
      (2 * Real.pi : ℂ) * w = ∫ θ in (0 : ℝ)..(2 * Real.pi), F_lim θ :=
    tendsto_nhds_unique hconst_lim hdom
  let θ₀ : ℝ := Complex.arg w
  refine ⟨θ₀, ?_⟩
  have hrot :
      (‖w‖ : ℂ) = w * Complex.exp (-(θ₀ : ℂ) * Complex.I) := by
    have harg := Complex.norm_mul_exp_arg_mul_I w
    calc
      (‖w‖ : ℂ) = ((‖w‖ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) *
            Complex.exp (-(θ₀ : ℂ) * Complex.I) := by
          rw [mul_assoc, ← Complex.exp_add, show (θ₀ : ℂ) * Complex.I + -(θ₀ : ℂ) * Complex.I = 0 by ring,
            Complex.exp_zero, mul_one]
      _ = w * Complex.exp (-(θ₀ : ℂ) * Complex.I) := by rw [harg]
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hw_eq :
      w = (1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), F_lim θ := by
    rw [← hw_int]
    field_simp [h2pi_ne]
  have hrot_int :
      (‖w‖ : ℂ) =
        (1 / (2 * Real.pi : ℂ)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * ((atomicPhase cfg θ - (n : ℝ) * θ - θ₀ : ℝ) : ℂ)) := by
    rw [hrot, hw_eq, mul_assoc, ← intervalIntegral.integral_mul_const]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp [F_lim]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hFrot_int :
      IntervalIntegrable
        (fun θ : ℝ =>
          Complex.exp (Complex.I * ((atomicPhase cfg θ - (n : ℝ) * θ - θ₀ : ℝ) : ℂ)))
        MeasureTheory.volume 0 (2 * Real.pi) := by
    have hmeas :
        Measurable fun θ : ℝ =>
          Complex.exp (Complex.I * ((atomicPhase cfg θ - (n : ℝ) * θ - θ₀ : ℝ) : ℂ)) := by
      unfold atomicPhase
      fun_prop
    exact (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => by
        dsimp only
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  have hre := congrArg Complex.re hrot_int
  have hreal : (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
  have hre_int := intervalIntegral.intervalIntegral_re hFrot_int
  simp only [RCLike.re_to_complex] at hre_int
  rw [Complex.ofReal_re, hreal, Complex.re_ofReal_mul, ← hre_int] at hre
  have hre_cos :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Complex.exp (Complex.I * ((atomicPhase cfg θ - (n : ℝ) * θ - θ₀ : ℝ) : ℂ))).re) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.cos (atomicPhase cfg θ - (n : ℝ) * θ - θ₀) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  rw [hre_cos] at hre
  have hshift := (cos_atomicPhase_periodic cfg n θ₀).intervalIntegral_add_eq cfg.firstAngle 0
  rw [zero_add] at hshift
  rw [hre, hshift]

private lemma iteratedDeriv_comp_mul_on_ball
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (c : ℂ) (hc : ‖c‖ < 1) :
    ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      iteratedDeriv k (fun w : ℂ => f (c * w)) z = c ^ k * iteratedDeriv k f (c * z) := by
  have hiter_diff : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k f) (Metric.ball 0 1) := by
    intro k
    induction k with
    | zero => simpa using hf
    | succ m ihm =>
      simpa [iteratedDeriv_succ] using ihm.deriv Metric.isOpen_ball
  intro k
  induction k with
  | zero =>
    intro z _
    simp
  | succ m ihm =>
    intro z hz
    have hcz : c * z ∈ Metric.ball (0 : ℂ) 1 := by
      have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hnorm : ‖c * z‖ < 1 := by
        rw [norm_mul]
        nlinarith [norm_nonneg c, norm_nonneg z]
      simpa [Metric.mem_ball, dist_zero_right] using hnorm
    have heq :
        iteratedDeriv m (fun w : ℂ => f (c * w)) =ᶠ[nhds z]
          fun w : ℂ => c ^ m * iteratedDeriv m f (c * w) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) ihm
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have houter :
        HasDerivAt (iteratedDeriv m f) (deriv (iteratedDeriv m f) (c * z)) (c * z) :=
      ((hiter_diff m).differentiableAt (Metric.isOpen_ball.mem_nhds hcz)).hasDerivAt
    have hinner : HasDerivAt (fun w : ℂ => c * w) c z := by
      simpa using (hasDerivAt_id z).const_mul c
    have hcomp :
        HasDerivAt (fun w : ℂ => c ^ m * iteratedDeriv m f (c * w))
          (c ^ m * (deriv (iteratedDeriv m f) (c * z) * c)) z :=
      (houter.comp z hinner).const_mul (c ^ m)
    rw [hcomp.deriv, iteratedDeriv_succ, pow_succ]
    ring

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
  rcases exists_holomorphic_neg_log f hf_diff hf_nz hf_le with
      hconst | ⟨ζ, p, hζ_norm, hp_diff, hp_im0, hp_re, hrep⟩
  · rw [hconst n hn, zero_div, norm_zero]
    exact hC0
  · let r : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
    have hr_pos : ∀ k : ℕ, 0 < r k := by
      intro k
      dsimp [r]
      have hden_ge : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hden_ge
      linarith
    have hr_lt : ∀ k : ℕ, r k < 1 := by
      intro k
      dsimp [r]
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith
    have hr_tendsto : Filter.Tendsto r Filter.atTop (nhds (1 : ℝ)) := by
      have hinv : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) Filter.atTop (nhds (0 : ℝ)) := by
        have h :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
        refine h.congr fun k => ?_
        dsimp only [Function.comp_def]
        push_cast
        ring
      simpa [r] using tendsto_const_nhds.sub hinv
    have hbound_k :
        ∀ k : ℕ, (r k) ^ n * ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ C := by
      intro k
      have hrc_norm : ‖(r k : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (hr_pos k).le]
        exact hr_lt k
      have hscale :
          iteratedDeriv n (fun z : ℂ => f ((r k : ℂ) * z)) 0 =
            (r k : ℂ) ^ n * iteratedDeriv n f 0 := by
        simpa using iteratedDeriv_comp_mul_on_ball f hf_diff (r k : ℂ) hrc_norm n 0
          (Metric.mem_ball_self zero_lt_one)
      have hev :
          (fun z : ℂ => f ((r k : ℂ) * z)) =ᶠ[nhds (0 : ℂ)]
            fun z : ℂ => ζ * Complex.exp (-p ((r k : ℂ) * z)) := by
        refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) ?_
        intro z hz
        have hrz : (r k : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
          have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
          have hnorm : ‖(r k : ℂ) * z‖ < 1 := by
            rw [norm_mul]
            nlinarith [norm_nonneg (r k : ℂ), norm_nonneg z]
          simpa [Metric.mem_ball, dist_zero_right] using hnorm
        exact hrep ((r k : ℂ) * z) hrz
      have hnorm_eq :
          (r k) ^ n * ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ =
            ‖iteratedDeriv n (fun z : ℂ => Complex.exp (-p ((r k : ℂ) * z))) 0 /
              (n.factorial : ℂ)‖ := by
        have hderiv_eq :
            (r k : ℂ) ^ n * iteratedDeriv n f 0 =
              ζ * iteratedDeriv n (fun z : ℂ => Complex.exp (-p ((r k : ℂ) * z))) 0 := by
          rw [← hscale, hev.iteratedDeriv_eq n, iteratedDeriv_const_mul_field]
        have hdiv := congrArg (fun z : ℂ => ‖z / (n.factorial : ℂ)‖) hderiv_eq
        simp only [mul_div_assoc, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (hr_pos k).le, hζ_norm, one_mul] at hdiv
        exact hdiv
      rw [hnorm_eq]
      rcases exists_atomic_dominating_coeff p hp_diff hp_im0 hp_re n hn (r k) (hr_pos k) (hr_lt k)
        with hzero | ⟨cfg, hN_le, hdom⟩
      · rw [hzero, zero_div, norm_zero]
        exact hC0
      · obtain ⟨θ₀, hcos⟩ := atomicInner_coeff_eq_cos_integral cfg n
        exact hdom.trans (hcos ▸ hatom cfg hN_le θ₀)
    have hlim :
        Filter.Tendsto
          (fun k : ℕ => (r k) ^ n * ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖)
          Filter.atTop (nhds ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖) := by
      simpa using (hr_tendsto.pow n).mul tendsto_const_nhds
    exact le_of_tendsto hlim (Filter.Eventually.of_forall hbound_k)

end KrzyzUniformBound
