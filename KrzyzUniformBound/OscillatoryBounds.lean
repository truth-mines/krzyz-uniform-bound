module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import KrzyzUniformBound.Defs
public import KrzyzUniformBound.NumericBound
public import KrzyzUniformBound.SlopeDistribution

/-!
# Oscillatory Loss Bounds and Exact Maximization

This module proves the uniform all-`n` atomic cosine-integral bound
`atomic_cos_integral_le_exact` for `N`-atomic singular inner configurations (`1 ≤ n`, `N ≤ n`) via:

* The oscillation-loss kernel `oscH Δ = Δ - 2 sin(min(π/2, Δ/2))`, which is convex on `[0, ∞)`
  (`Set.Ici 0`).
* `sublevelLoss_bound`: a direct fundamental-theorem-of-calculus lower bound on `{φ' < n}`.
* `superlevelLoss_bound`: a direct-in-`θ` compact-rectangle Fubini + FTC + integral-Jensen lower
  bound on `{φ' > n}` at truncation parameter `γ = 100/9`, passed to open intervals by dominated
  convergence.
* Exact closed-form maximization of `F(x) = (10/13)x + sin(πx)/π + 18/(91π)` on `[1/2, 1]` at
  `x* = 1 - arccos(10/13)/π`, yielding `krzyzBoundExact`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace KrzyzUniformBound

/-! ### The oscillation-loss kernel `oscH` (convex on `[0, ∞)`) -/

/-- The sine-increment envelope `ψ(Δ) = 2 sin(min(π/2, Δ/2))`. -/
noncomputable def oscPsi (Δ : ℝ) : ℝ :=
  2 * Real.sin (min (Real.pi / 2) (Δ / 2))

/-- The oscillation-loss function `H(Δ) = Δ - 2 sin(min(π/2, Δ/2))`, convex on `[0, ∞)`
(`Set.Ici 0`). -/
noncomputable def oscH (Δ : ℝ) : ℝ :=
  Δ - oscPsi Δ

private noncomputable def oscHDeriv (Δ : ℝ) : ℝ :=
  if Δ ≤ Real.pi then 1 - Real.cos (Δ / 2) else 1

lemma oscH_zero : oscH 0 = 0 := by
  unfold oscH oscPsi
  have hmin : min (Real.pi / 2) ((0 : ℝ) / 2) = 0 := by
    rw [zero_div, min_eq_right (by positivity)]
  rw [hmin, Real.sin_zero]
  ring

lemma oscH_continuous : Continuous oscH := by
  unfold oscH oscPsi
  fun_prop

lemma oscH_eq_sub_two_sin {Δ : ℝ} (hΔ : Δ ≤ Real.pi) :
    oscH Δ = Δ - 2 * Real.sin (Δ / 2) := by
  unfold oscH oscPsi
  rw [min_eq_right (by linarith)]

lemma oscH_eq_sub_two {Δ : ℝ} (hΔ : Real.pi ≤ Δ) :
    oscH Δ = Δ - 2 := by
  unfold oscH oscPsi
  rw [min_eq_left (by linarith), Real.sin_pi_div_two]
  ring

private lemma hasDerivAt_oscH (Δ : ℝ) : HasDerivAt oscH (oscHDeriv Δ) Δ := by
  rcases lt_trichotomy Δ Real.pi with hlt | rfl | hgt
  · have hev : oscH =ᶠ[𝓝 Δ] fun x => x - 2 * Real.sin (x / 2) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      exact oscH_eq_sub_two_sin (le_of_lt hx)
    have hsin : HasDerivAt (fun x : ℝ => Real.sin (x / 2)) (Real.cos (Δ / 2) * (1 / 2)) Δ := by
      have hu : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) Δ := by
        simpa using (hasDerivAt_id Δ).div_const 2
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (Δ / 2)).comp Δ hu
    have hd : HasDerivAt (fun x : ℝ => x - 2 * Real.sin (x / 2)) (1 - Real.cos (Δ / 2)) Δ := by
      have hsub := (hasDerivAt_id Δ).sub (hsin.const_mul 2)
      have heq : 1 - 2 * (Real.cos (Δ / 2) * (1 / 2)) = 1 - Real.cos (Δ / 2) := by ring
      exact heq ▸ hsub
    have hD : oscHDeriv Δ = 1 - Real.cos (Δ / 2) := by simp [oscHDeriv, hlt.le]
    rw [hD]
    exact hd.congr_of_eventuallyEq hev
  · have hD : oscHDeriv Real.pi = 1 := by simp [oscHDeriv, Real.cos_pi_div_two]
    rw [hD]
    have hsin : HasDerivAt (fun x : ℝ => Real.sin (x / 2))
        (Real.cos (Real.pi / 2) * (1 / 2)) Real.pi := by
      have hu : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) Real.pi := by
        simpa using (hasDerivAt_id Real.pi).div_const 2
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (Real.pi / 2)).comp Real.pi hu
    have hdL_full : HasDerivAt (fun x : ℝ => x - 2 * Real.sin (x / 2)) 1 Real.pi := by
      have hsub := (hasDerivAt_id Real.pi).sub (hsin.const_mul 2)
      have heq : 1 - 2 * (Real.cos (Real.pi / 2) * (1 / 2)) = 1 := by
        rw [Real.cos_pi_div_two]; ring
      exact heq ▸ hsub
    have hdL : HasDerivWithinAt oscH 1 (Set.Iic Real.pi) Real.pi :=
      hdL_full.hasDerivWithinAt.congr (fun x hx => oscH_eq_sub_two_sin hx)
        (oscH_eq_sub_two_sin le_rfl)
    have hdR_full : HasDerivAt (fun x : ℝ => x - 2) 1 Real.pi := by
      simpa using (hasDerivAt_id Real.pi).sub_const 2
    have hdR : HasDerivWithinAt oscH 1 (Set.Ici Real.pi) Real.pi :=
      hdR_full.hasDerivWithinAt.congr (fun x hx => oscH_eq_sub_two hx)
        (oscH_eq_sub_two le_rfl)
    have hunion := hdL.union hdR
    rw [Set.Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion
  · have hev : oscH =ᶠ[𝓝 Δ] fun x => x - 2 := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      exact oscH_eq_sub_two (le_of_lt hx)
    have hd : HasDerivAt (fun x : ℝ => x - 2) 1 Δ := by
      simpa using (hasDerivAt_id Δ).sub_const 2
    have hD : oscHDeriv Δ = 1 := by simp [oscHDeriv, not_le.mpr hgt]
    rw [hD]
    exact hd.congr_of_eventuallyEq hev

lemma oscH_monotoneOn : MonotoneOn oscH (Set.Ici (0 : ℝ)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    oscH_continuous.continuousOn
    (fun x _ => (hasDerivAt_oscH x).hasDerivWithinAt) ?_
  intro x _
  unfold oscHDeriv
  split_ifs
  · linarith [Real.cos_le_one (x / 2)]
  · norm_num

lemma oscH_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) : 0 ≤ oscH Δ := by
  rw [← oscH_zero]
  exact oscH_monotoneOn Set.self_mem_Ici hΔ hΔ

lemma oscH_le_self {Δ : ℝ} (hΔ : 0 ≤ Δ) : oscH Δ ≤ Δ := by
  unfold oscH oscPsi
  have harg_nonneg : 0 ≤ min (Real.pi / 2) (Δ / 2) := le_min (by positivity) (by linarith)
  have harg_le_pi : min (Real.pi / 2) (Δ / 2) ≤ Real.pi :=
    (min_le_left _ _).trans (by linarith [Real.pi_pos])
  have hsin_nn : 0 ≤ Real.sin (min (Real.pi / 2) (Δ / 2)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi harg_nonneg harg_le_pi
  linarith

lemma oscH_convexOn : ConvexOn ℝ (Set.Ici (0 : ℝ)) oscH := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) oscH_continuous.continuousOn
    (fun x _ => (hasDerivAt_oscH x).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
  have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
  rw [(hasDerivAt_oscH x).deriv, (hasDerivAt_oscH y).deriv]
  unfold oscHDeriv
  by_cases hy_pi : y ≤ Real.pi
  · have hx_pi : x ≤ Real.pi := hxy.trans hy_pi
    simp only [hx_pi, hy_pi, ↓reduceIte]
    have hcos : Real.cos (y / 2) ≤ Real.cos (x / 2) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨by linarith, by linarith [Real.pi_pos]⟩
        (by linarith)
    linarith
  · by_cases hx_pi : x ≤ Real.pi
    · simp only [hx_pi, hy_pi, ↓reduceIte]
      have hcos_nn : 0 ≤ Real.cos (x / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
      linarith
    · simp only [hx_pi, hy_pi, ↓reduceIte, le_refl]

lemma sin_sub_sin_le_oscPsi {u₁ u₂ : ℝ} (h : u₁ ≤ u₂) :
    Real.sin u₂ - Real.sin u₁ ≤ oscPsi (u₂ - u₁) := by
  unfold oscPsi
  by_cases hpi : u₂ - u₁ ≤ Real.pi
  · rw [min_eq_right (by linarith)]
    have hident :
        Real.sin u₂ - Real.sin u₁ =
          2 * Real.sin ((u₂ - u₁) / 2) * Real.cos ((u₁ + u₂) / 2) := by
      have hsin_hi : Real.sin u₂ = Real.sin ((u₁ + u₂) / 2 + (u₂ - u₁) / 2) := by congr 1; ring
      have hsin_lo : Real.sin u₁ = Real.sin ((u₁ + u₂) / 2 - (u₂ - u₁) / 2) := by congr 1; ring
      rw [hsin_hi, hsin_lo, Real.sin_add, Real.sin_sub]
      ring
    rw [hident]
    have hsin_nn : 0 ≤ Real.sin ((u₂ - u₁) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    have hcos_le : Real.cos ((u₁ + u₂) / 2) ≤ 1 := Real.cos_le_one _
    nlinarith
  · have hge : Real.pi ≤ u₂ - u₁ := le_of_not_ge hpi
    rw [min_eq_left (by linarith), Real.sin_pi_div_two]
    linarith [Real.sin_le_one u₂, Real.neg_one_le_sin u₁]

/-! ### Sublevel oscillatory loss (`sublevelLoss`): direct FTC + finite Jensen bound on `{φ' < n}` -/

private lemma sublevelLoss_single_interval (cfg : AtomicConfig) (n : ℕ) (hn : 1 ≤ n)
    (j : Fin cfg.N) (θ₀ : ℝ) :
    (1 / (n : ℝ)) *
        oscH (∫ θ in {θ ∈ atomOpen cfg j | atomicSlope cfg θ < (n : ℝ)},
          ((n : ℝ) - atomicSlope cfg θ)) ≤
      ∫ θ in {θ ∈ atomOpen cfg j | atomicSlope cfg θ < (n : ℝ)},
        (1 - Real.cos (atomicPhase cfg θ - (n : ℝ) * θ - θ₀)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let g : ℝ → ℝ := fun θ => atomicPhase cfg θ - (n : ℝ) * θ - θ₀
  obtain ⟨θs, cL, cR, hcL_gt, hcL_le, hcR_ge, hcR_lt, _, _, _, _,
      hsub_eq, hlt_eq, _, _⟩ := exists_levelCrossings_atomOpen cfg j (n : ℝ)
  rw [hsub_eq]
  rcases eq_or_lt_of_le (hcL_le.trans hcR_ge) with heq | hlt
  · rw [heq, Set.Ioo_self]
    simp [oscH_zero]
  · obtain ⟨hcL_val, hcR_val⟩ := hlt_eq hlt
    have hIcc_sub : Set.Icc cL cR ⊆ atomOpen cfg j := fun θ hθ =>
      ⟨lt_of_lt_of_le hcL_gt hθ.1, lt_of_le_of_lt hθ.2 hcR_lt⟩
    have hdg : ∀ θ ∈ Set.Icc cL cR, HasDerivAt g (atomicSlope cfg θ - (n : ℝ)) θ := by
      intro θ hθ
      have hphase_deriv := hasDerivAt_atomicPhase_of_mem_atomOpen cfg j (hIcc_sub hθ)
      have hlin_deriv : HasDerivAt (fun x : ℝ => (n : ℝ) * x) (n : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
      exact (hphase_deriv.sub hlin_deriv).sub_const θ₀
    have hcont_slope : ContinuousOn (atomicSlope cfg) (Set.Icc cL cR) :=
      (continuousOn_atomicSlope_atomOpen cfg j).mono hIcc_sub
    have hcont_g : ContinuousOn g (Set.Icc cL cR) := fun θ hθ =>
      (hdg θ hθ).continuousAt.continuousWithinAt
    have hslope_le : ∀ θ ∈ Set.Icc cL cR, atomicSlope cfg θ ≤ (n : ℝ) := by
      intro θ hθ
      rcases eq_or_lt_of_le hθ.1 with rfl | hgt_L
      · exact hcL_val.le
      · rcases eq_or_lt_of_le hθ.2 with rfl | hlt_R
        · exact hcR_val.le
        · have hmem : θ ∈ {θ ∈ atomOpen cfg j | atomicSlope cfg θ < (n : ℝ)} := by
            rw [hsub_eq]
            exact ⟨hgt_L, hlt_R⟩
          exact hmem.2.le
    have hΔ_eq :
        (∫ θ in Set.Ioo cL cR, ((n : ℝ) - atomicSlope cfg θ)) = g cL - g cR := by
      rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hlt.le]
      have hd_neg : ∀ θ ∈ Set.uIcc cL cR, HasDerivAt (fun x => -g x) ((n : ℝ) - atomicSlope cfg θ) θ := by
        intro θ hθ
        rw [Set.uIcc_of_le hlt.le] at hθ
        have h := (hdg θ hθ).neg
        have heq : -(atomicSlope cfg θ - (n : ℝ)) = (n : ℝ) - atomicSlope cfg θ := by ring
        exact heq ▸ h
      have hint : IntervalIntegrable (fun θ => (n : ℝ) - atomicSlope cfg θ) volume cL cR :=
        (continuousOn_const.sub hcont_slope).intervalIntegrable_of_Icc hlt.le
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_neg hint]
      ring
    have hg_le : g cR ≤ g cL := by
      have hΔ_nn : 0 ≤ ∫ θ in Set.Ioo cL cR, ((n : ℝ) - atomicSlope cfg θ) :=
        MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun θ hθ =>
          sub_nonneg.mpr (hslope_le θ (Set.Ioo_subset_Icc_self hθ))
      linarith [hΔ_eq]
    rw [hΔ_eq, MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hlt.le]
    let F : ℝ → ℝ := fun θ => (Real.sin (g θ) - g θ) / (n : ℝ)
    have hdF : ∀ θ ∈ Set.uIcc cL cR,
        HasDerivAt F (((n : ℝ) - atomicSlope cfg θ) / (n : ℝ) * (1 - Real.cos (g θ))) θ := by
      intro θ hθ
      rw [Set.uIcc_of_le hlt.le] at hθ
      have hg' := hdg θ hθ
      have hsin : HasDerivAt (fun x => Real.sin (g x)) (Real.cos (g θ) * (atomicSlope cfg θ - (n : ℝ))) θ := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sin (g θ)).comp θ hg'
      have hdiv := (hsin.sub hg').div_const (n : ℝ)
      have heq :
          (Real.cos (g θ) * (atomicSlope cfg θ - (n : ℝ)) - (atomicSlope cfg θ - (n : ℝ))) / (n : ℝ) =
            ((n : ℝ) - atomicSlope cfg θ) / (n : ℝ) * (1 - Real.cos (g θ)) := by
        field_simp [hn_pos.ne']
        ring
      exact heq ▸ hdiv
    have hint_weighted :
        IntervalIntegrable (fun θ => ((n : ℝ) - atomicSlope cfg θ) / (n : ℝ) * (1 - Real.cos (g θ)))
          volume cL cR := by
      refine ContinuousOn.intervalIntegrable_of_Icc hlt.le ?_
      exact ((continuousOn_const.sub hcont_slope).div_const (n : ℝ)).mul
        (continuousOn_const.sub (Real.continuous_cos.comp_continuousOn hcont_g))
    have hint_cos : IntervalIntegrable (fun θ => 1 - Real.cos (g θ)) volume cL cR :=
      (continuousOn_const.sub (Real.continuous_cos.comp_continuousOn hcont_g)).intervalIntegrable_of_Icc
        hlt.le
    have hpt : ∀ θ ∈ Set.Icc cL cR,
        ((n : ℝ) - atomicSlope cfg θ) / (n : ℝ) * (1 - Real.cos (g θ)) ≤ 1 - Real.cos (g θ) := by
      intro θ hθ
      have hfrac_le : ((n : ℝ) - atomicSlope cfg θ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]
        linarith [atomicSlope_nonneg cfg θ]
      have hcos_nn : 0 ≤ 1 - Real.cos (g θ) := sub_nonneg.mpr (Real.cos_le_one _)
      nlinarith
    have hmono := intervalIntegral.integral_mono_on hlt.le hint_weighted hint_cos hpt
    have hftc :
        (∫ θ in cL..cR, ((n : ℝ) - atomicSlope cfg θ) / (n : ℝ) * (1 - Real.cos (g θ))) =
          F cR - F cL :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hdF hint_weighted
    have hsin_bound : Real.sin (g cL) - Real.sin (g cR) ≤ oscPsi (g cL - g cR) :=
      sin_sub_sin_le_oscPsi hg_le
    have hF_ge : (1 / (n : ℝ)) * oscH (g cL - g cR) ≤ F cR - F cL := by
      unfold F oscH
      have heq :
          ((Real.sin (g cR) - g cR) / (n : ℝ) - (Real.sin (g cL) - g cL) / (n : ℝ)) =
            (1 / (n : ℝ)) * ((g cL - g cR) - (Real.sin (g cL) - Real.sin (g cR))) := by
        field_simp [hn_pos.ne']
        ring
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    exact hF_ge.trans (hftc ▸ hmono)

private lemma sublevelLoss_bound (cfg : AtomicConfig) (n : ℕ) (hn : 1 ≤ n) (hN : cfg.N ≤ n) (θ₀ : ℝ) :
    oscH (2 * Real.pi * (1 - slopeCumul cfg n 1)) / (2 * Real.pi) ≤
      (1 / (2 * Real.pi)) *
        ∫ θ in {θ ∈ Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) |
            atomicSlope cfg θ < (n : ℝ)},
          (1 - Real.cos (atomicPhase cfg θ - (n : ℝ) * θ - θ₀)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  set J := Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi)
  let g : ℝ → ℝ := fun θ => atomicPhase cfg θ - (n : ℝ) * θ - θ₀
  let sublevelSet : Set ℝ := {θ ∈ J | atomicSlope cfg θ < (n : ℝ)}
  let sublevelArc : Fin cfg.N → Set ℝ := fun j => {θ ∈ atomOpen cfg j | atomicSlope cfg θ < (n : ℝ)}
  have hsubArc_meas : ∀ j : Fin cfg.N, MeasurableSet (sublevelArc j) := fun j =>
    measurableSet_Ioo.inter (measurableSet_lt (atomicSlope_measurable cfg) measurable_const)
  have hsubArc_disj : Pairwise (fun i j : Fin cfg.N => Disjoint (sublevelArc i) (sublevelArc j)) := by
    intro i j hij
    exact (atomOpen_pairwiseDisjoint cfg hij).mono (fun _ h => h.1) (fun _ h => h.1)
  have hsub_ae : (⋃ j : Fin cfg.N, sublevelArc j) =ᵐ[volume] sublevelSet := by
    have hunion : (⋃ j : Fin cfg.N, sublevelArc j) =
        (⋃ j : Fin cfg.N, atomOpen cfg j) ∩ {θ : ℝ | atomicSlope cfg θ < (n : ℝ)} := by
      ext θ
      simp [sublevelArc]
    have hsub_eq : sublevelSet = J ∩ {θ : ℝ | atomicSlope cfg θ < (n : ℝ)} := rfl
    rw [hunion, hsub_eq]
    exact (iUnion_atomOpen_ae_eq cfg).inter Filter.EventuallyEq.rfl
  have hcos_meas : Measurable (fun θ => 1 - Real.cos (g θ)) :=
    measurable_const.sub
      (Real.continuous_cos.measurable.comp
        (((atomicPhase_measurable cfg).sub (measurable_const.mul measurable_id)).sub measurable_const))
  have hcos_int_J : IntegrableOn (fun θ => 1 - Real.cos (g θ)) J volume := by
    refine (integrableOn_const measure_Ioo_lt_top.ne (C := (2 : ℝ))).mono'
      hcos_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun θ => ?_
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith [Real.neg_one_le_sin (g θ), Real.neg_one_le_cos (g θ)]
  have hcos_int_subArc : ∀ j : Fin cfg.N, IntegrableOn (fun θ => 1 - Real.cos (g θ)) (sublevelArc j) volume :=
    fun j => hcos_int_J.mono_set fun _ h => atomOpen_subset cfg j h.1
  have hcos_sum :
      (∫ θ in sublevelSet, (1 - Real.cos (g θ))) =
        ∑ j : Fin cfg.N, ∫ θ in sublevelArc j, (1 - Real.cos (g θ)) := by
    rw [← MeasureTheory.setIntegral_congr_set hsub_ae,
      MeasureTheory.integral_iUnion_fintype hsubArc_meas hsubArc_disj hcos_int_subArc]
  let Δ : Fin cfg.N → ℝ := fun j => ∫ θ in sublevelArc j, ((n : ℝ) - atomicSlope cfg θ)
  have hΔ_nonneg : ∀ j : Fin cfg.N, 0 ≤ Δ j := fun j =>
    MeasureTheory.setIntegral_nonneg (hsubArc_meas j) fun θ hθ => sub_nonneg.mpr hθ.2.le
  have hdiff_int_subArc : ∀ j : Fin cfg.N,
      IntegrableOn (fun θ => (n : ℝ) - atomicSlope cfg θ) (sublevelArc j) volume := by
    intro j
    have hfin : volume (sublevelArc j) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono fun _ h => atomOpen_subset cfg j h.1)
    refine (integrableOn_const hfin (C := (n : ℝ))).mono'
      (measurable_const.sub (atomicSlope_measurable cfg)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (hsubArc_meas j)] with θ hθ
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hθ.2.le)]
    linarith [atomicSlope_nonneg cfg θ]
  have hΔ_sum : ∑ j : Fin cfg.N, Δ j = 2 * Real.pi * (n : ℝ) * (1 - slopeCumul cfg n 1) := by
    have hsum_sub : ∑ j : Fin cfg.N, Δ j = ∫ θ in sublevelSet, ((n : ℝ) - atomicSlope cfg θ) := by
      rw [← MeasureTheory.setIntegral_congr_set hsub_ae,
        MeasureTheory.integral_iUnion_fintype hsubArc_meas hsubArc_disj hdiff_int_subArc]
    rw [hsum_sub]
    have hcum := slopeCumul_eq_integral_min cfg n hn (by norm_num : (0 : ℝ) ≤ 1)
    have hmin_int : IntegrableOn (fun θ => min (1 : ℝ) (atomicSlope cfg θ / (n : ℝ))) J volume := by
      refine (integrableOn_const measure_Ioo_lt_top.ne (C := (1 : ℝ))).mono'
        (measurable_const.min ((atomicSlope_measurable cfg).div_const _)).aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun θ => ?_
      rw [Real.norm_of_nonneg (le_min zero_le_one (div_nonneg (atomicSlope_nonneg cfg θ) hn_pos.le))]
      exact min_le_left _ _
    have hvolJ : ∫ _ in J, (1 : ℝ) = 2 * Real.pi := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def,
        Real.volume_Ioo, add_sub_cancel_left, ENNReal.toReal_ofReal (by linarith)]
    have hsub_int :
        (∫ θ in J, (1 - min (1 : ℝ) (atomicSlope cfg θ / (n : ℝ)))) =
          2 * Real.pi * (1 - slopeCumul cfg n 1) := by
      rw [MeasureTheory.integral_sub (integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne) hmin_int,
        hvolJ, hcum]
      field_simp [hpi.ne']
    have hind :
        (∫ θ in J, (1 - min (1 : ℝ) (atomicSlope cfg θ / (n : ℝ)))) =
          (1 / (n : ℝ)) * ∫ θ in sublevelSet, ((n : ℝ) - atomicSlope cfg θ) := by
      have hset : MeasurableSet {θ : ℝ | atomicSlope cfg θ < (n : ℝ)} :=
        measurableSet_lt (atomicSlope_measurable cfg) measurable_const
      have hfn :
          (fun θ => 1 - min (1 : ℝ) (atomicSlope cfg θ / (n : ℝ))) =
            Set.indicator {θ : ℝ | atomicSlope cfg θ < (n : ℝ)}
              (fun θ => (1 / (n : ℝ)) * ((n : ℝ) - atomicSlope cfg θ)) := by
        ext θ
        by_cases hlt : atomicSlope cfg θ < (n : ℝ)
        · have hdiv : atomicSlope cfg θ / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hlt.le
          simp only [Set.indicator, Set.mem_ofPred_eq, hlt, ↓reduceIte, min_eq_right hdiv]
          field_simp [hn_pos.ne']
        · have hge : (1 : ℝ) ≤ atomicSlope cfg θ / (n : ℝ) :=
            (one_le_div hn_pos).mpr (not_lt.mp hlt)
          simp only [Set.indicator, Set.mem_ofPred_eq, hlt, ↓reduceIte, min_eq_left hge, sub_self]
      rw [hfn, MeasureTheory.setIntegral_indicator hset]
      change (∫ θ in sublevelSet, (1 / (n : ℝ)) * ((n : ℝ) - atomicSlope cfg θ)) = _
      rw [MeasureTheory.integral_const_mul]
    rw [hind] at hsub_int
    have hmul := congrArg (fun u => (n : ℝ) * u) hsub_int
    field_simp [hn_pos.ne'] at hmul
    linarith
  let v : Fin n → ℝ := fun k => if h : k.1 < cfg.N then Δ ⟨k.1, h⟩ else 0
  have hv_nn : ∀ k : Fin n, v k ∈ Set.Ici (0 : ℝ) := by
    intro k
    dsimp only [v]
    split_ifs with h
    · exact hΔ_nonneg ⟨k.1, h⟩
    · exact Set.self_mem_Ici
  have hv_sum : ∑ k : Fin n, v k = ∑ j : Fin cfg.N, Δ j := by
    let f : ℕ → ℝ := fun k => if h : k < cfg.N then Δ ⟨k, h⟩ else 0
    have hL : ∑ k : Fin n, v k = ∑ k ∈ Finset.range n, f k := by
      change ∑ k : Fin n, f k.1 = ∑ k ∈ Finset.range n, f k
      exact Fin.sum_univ_eq_sum_range f n
    have hR : ∑ j : Fin cfg.N, Δ j = ∑ k ∈ Finset.range cfg.N, f k := by
      rw [← Fin.sum_univ_eq_sum_range f cfg.N]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [f, j.2]
    rw [hL, hR]
    refine (Finset.sum_subset (Finset.range_mono hN) ?_).symm
    intro k _ hnot
    have hge : ¬ k < cfg.N := fun h => hnot (Finset.mem_range.mpr h)
    simp [f, hge]
  have hosc_sum : ∑ k : Fin n, oscH (v k) = ∑ j : Fin cfg.N, oscH (Δ j) := by
    let f : ℕ → ℝ := fun k => if h : k < cfg.N then oscH (Δ ⟨k, h⟩) else 0
    have hL : ∑ k : Fin n, oscH (v k) = ∑ k ∈ Finset.range n, f k := by
      rw [← Fin.sum_univ_eq_sum_range f n]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [v, f]
      split_ifs <;> simp [oscH_zero]
    have hR : ∑ j : Fin cfg.N, oscH (Δ j) = ∑ k ∈ Finset.range cfg.N, f k := by
      rw [← Fin.sum_univ_eq_sum_range f cfg.N]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [f, j.2]
    rw [hL, hR]
    refine (Finset.sum_subset (Finset.range_mono hN) ?_).symm
    intro k _ hnot
    have hge : ¬ k < cfg.N := fun h => hnot (Finset.mem_range.mpr h)
    simp [f, hge]
  have hw_sum : ∑ _k : Fin n, ((n : ℝ)⁻¹ : ℝ) = 1 := by
    simp [hn_pos.ne']
  have hjensen := oscH_convexOn.map_sum_le (t := (Finset.univ : Finset (Fin n)))
    (w := fun _ => (n : ℝ)⁻¹) (p := v)
    (fun _ _ => by positivity) hw_sum (fun k _ => hv_nn k)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  rw [hv_sum, hosc_sum, hΔ_sum] at hjensen
  have harg : (n : ℝ)⁻¹ * (2 * Real.pi * (n : ℝ) * (1 - slopeCumul cfg n 1)) =
      2 * Real.pi * (1 - slopeCumul cfg n 1) := by
    field_simp [hn_pos.ne']
  rw [harg] at hjensen
  have hsingle_sum :
      (1 / (n : ℝ)) * ∑ j : Fin cfg.N, oscH (Δ j) ≤ ∑ j : Fin cfg.N, ∫ θ in sublevelArc j, (1 - Real.cos (g θ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => sublevelLoss_single_interval cfg n hn j θ₀
  rw [← hcos_sum] at hsingle_sum
  have hjensen' : oscH (2 * Real.pi * (1 - slopeCumul cfg n 1)) ≤
      (1 / (n : ℝ)) * ∑ j : Fin cfg.N, oscH (Δ j) := by
    simpa [one_div] using hjensen
  have hcomb := hjensen'.trans hsingle_sum
  calc oscH (2 * Real.pi * (1 - slopeCumul cfg n 1)) / (2 * Real.pi)
      = (1 / (2 * Real.pi)) * oscH (2 * Real.pi * (1 - slopeCumul cfg n 1)) := by ring
    _ ≤ (1 / (2 * Real.pi)) * ∫ θ in sublevelSet, (1 - Real.cos (g θ)) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)

/-! ### Superlevel oscillatory loss (`superlevelLoss`): compact-rectangle FTC + Fubini + integral Jensen, passed to open intervals -/

/-- Compact-interval layer-cake + FTC + integral-Jensen oscillation bound for decreasing `g' > 0`. -/
private lemma osc_compact_antitone {α β M₀ : ℝ} {g g' : ℝ → ℝ}
    (hαβ : α < β) (hM₀ : 0 < M₀)
    (hdg : ∀ θ ∈ Set.Icc α β, HasDerivAt g (g' θ) θ)
    (hg'_cont : ContinuousOn g' (Set.Icc α β))
    (hg'_anti : AntitoneOn g' (Set.Icc α β))
    (hg'_pos : ∀ θ ∈ Set.Icc α β, 0 < g' θ) :
    M₀ * oscH ((∫ θ in Set.Icc α β, min 1 (M₀ * g' θ)) / M₀) ≤
      ∫ θ in Set.Icc α β, (1 - Real.cos (g θ)) := by
  have hg_cont : ContinuousOn g (Set.Icc α β) := fun θ hθ =>
    (hdg θ hθ).continuousAt.continuousWithinAt
  have hg_mono : MonotoneOn g (Set.Icc α β) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc α β) hg_cont
      (fun θ hθ => (hdg θ (interior_subset hθ)).hasDerivWithinAt)
      (fun θ hθ => (hg'_pos θ (interior_subset hθ)).le)
  let clamp : ℝ → ℝ := fun x => max α (min β x)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ x, clamp x ∈ Set.Icc α β := fun x =>
    ⟨le_max_left _ _, max_le hαβ.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ {x}, x ∈ Set.Icc α β → clamp x = x := fun hx => by
    dsimp only [clamp]
    rw [min_eq_right hx.2, max_eq_right hx.1]
  let G : ℝ → ℝ := fun x => g (clamp x)
  let G' : ℝ → ℝ := fun x => g' (clamp x)
  have hG_cont : Continuous G := hg_cont.comp_continuous hclamp_cont hclamp_mem
  have hG'_cont : Continuous G' := hg'_cont.comp_continuous hclamp_cont hclamp_mem
  have hG'_pos : ∀ x, 0 < G' x := fun x => hg'_pos _ (hclamp_mem x)
  let η : ℝ → ℝ := fun x => min (1 / G' x) M₀
  have hη_cont : Continuous η :=
    (continuous_const.div hG'_cont (fun x => (hG'_pos x).ne')).min continuous_const
  have hη_pos : ∀ x, 0 < η x := fun x => lt_min (div_pos zero_lt_one (hG'_pos x)) hM₀
  have hη_le : ∀ x, η x ≤ M₀ := fun x => min_le_right _ _
  have hη_mono : MonotoneOn η (Set.Icc α β) := by
    intro x hx y hy hxy
    have hle : g' y ≤ g' x := hg'_anti hx hy hxy
    have hdiv : 1 / g' x ≤ 1 / g' y :=
      one_div_le_one_div_of_le (hg'_pos y hy) hle
    dsimp only [η, G']
    rw [hclamp_eq hx, hclamp_eq hy]
    exact min_le_min hdiv le_rfl
  have hη_mul : ∀ x, η x * G' x = min 1 (M₀ * G' x) := by
    intro x
    have hpos := hG'_pos x
    dsimp only [η]
    rw [min_mul_of_nonneg _ _ hpos.le, one_div_mul_cancel hpos.ne']
  have hG'_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Icc α β, G' x ≤ C := by
    obtain ⟨x_max, hx_max, hmax⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨α, le_rfl, hαβ.le⟩ hG'_cont.continuousOn
    exact ⟨G' x_max, (hG'_pos x_max).le, fun x hx => hmax hx⟩
  rcases hG'_bdd with ⟨C, hC_nn, hC_bound⟩
  let μ : Measure ℝ := volume.restrict (Set.Icc α β)
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) M₀)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  let hset_lt : MeasurableSet {p : ℝ × ℝ | p.2 < η p.1} :=
    measurableSet_lt measurable_snd (hη_cont.measurable.comp measurable_fst)
  let slopeKernel : ℝ → ℝ → ℝ := fun θ t => if t < η θ then G' θ else 0
  let lossKernel : ℝ → ℝ → ℝ := fun θ t => if t < η θ then G' θ * (1 - Real.cos (G θ)) else 0
  have hslopeK_meas : Measurable (Function.uncurry slopeKernel) :=
    (hG'_cont.measurable.comp measurable_fst).ite hset_lt measurable_const
  have hlossK_meas : Measurable (Function.uncurry lossKernel) :=
    ((hG'_cont.measurable.comp measurable_fst).mul
      (measurable_const.sub (Real.continuous_cos.measurable.comp
        (hG_cont.measurable.comp measurable_fst)))).ite hset_lt measurable_const
  have hslopeK_int : Integrable (Function.uncurry slopeKernel) (μ.prod ν) := by
    refine Integrable.mono' (integrable_const C) hslopeK_meas.aestronglyMeasurable ?_
    have hmem : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p.1 ∈ Set.Icc α β := by
      have hIcc_ae : ∀ᵐ θ ∂μ, θ ∈ Set.Icc α β := ae_restrict_mem measurableSet_Icc
      exact Measure.quasiMeasurePreserving_fst.ae hIcc_ae
    filter_upwards [hmem] with p hp
    dsimp only [Function.uncurry, slopeKernel]
    split_ifs
    · rw [Real.norm_of_nonneg (hG'_pos p.1).le]
      exact hC_bound p.1 hp
    · simpa using hC_nn
  have hlossK_int : Integrable (Function.uncurry lossKernel) (μ.prod ν) := by
    refine Integrable.mono' (integrable_const (2 * C)) hlossK_meas.aestronglyMeasurable ?_
    have hmem : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p.1 ∈ Set.Icc α β := by
      have hIcc_ae : ∀ᵐ θ ∂μ, θ ∈ Set.Icc α β := ae_restrict_mem measurableSet_Icc
      exact Measure.quasiMeasurePreserving_fst.ae hIcc_ae
    filter_upwards [hmem] with p hp
    dsimp only [Function.uncurry, lossKernel]
    split_ifs
    · have hcos_nn : 0 ≤ 1 - Real.cos (G p.1) := sub_nonneg.mpr (Real.cos_le_one _)
      have hcos_le : 1 - Real.cos (G p.1) ≤ 2 := by linarith [Real.neg_one_le_cos (G p.1)]
      rw [Real.norm_of_nonneg (mul_nonneg (hG'_pos p.1).le hcos_nn)]
      have hGp := hC_bound p.1 hp
      nlinarith
    · simp only [norm_zero]
      linarith
  let cut : ℝ → ℝ := fun t => sInf ({β} ∪ {θ ∈ Set.Icc α β | t < η θ})
  have hcut_mem : ∀ t : ℝ, cut t ∈ Set.Icc α β := by
    intro t
    let St : Set ℝ := {β} ∪ {θ ∈ Set.Icc α β | t < η θ}
    have hne : St.Nonempty := ⟨β, Or.inl rfl⟩
    have hbdd : BddBelow St := ⟨α, by
      rintro θ (rfl | ⟨hθ, _⟩)
      · exact hαβ.le
      · exact hθ.1⟩
    exact ⟨le_csInf hne (by rintro θ (rfl | ⟨hθ, _⟩); exacts [hαβ.le, hθ.1]),
      csInf_le hbdd (Or.inl rfl)⟩
  have hcut_ae : ∀ t : ℝ,
      {θ ∈ Set.Icc α β | t < η θ} =ᵐ[volume] Set.Ioc (cut t) β := by
    intro t
    let St : Set ℝ := {β} ∪ {θ ∈ Set.Icc α β | t < η θ}
    have hbdd : BddBelow St := ⟨α, by
      rintro θ (rfl | ⟨hθ, _⟩)
      · exact hαβ.le
      · exact hθ.1⟩
    have hne : St.Nonempty := ⟨β, Or.inl rfl⟩
    have hdiff_left : {θ ∈ Set.Icc α β | t < η θ} \ Set.Ioc (cut t) β ⊆ {cut t} := by
      intro θ ⟨⟨hθIcc, hθlt⟩, hnot⟩
      have hge : cut t ≤ θ := csInf_le hbdd (Or.inr ⟨hθIcc, hθlt⟩)
      rcases eq_or_lt_of_le hge with heq | hgt
      · exact heq.symm
      · exact absurd ⟨hgt, hθIcc.2⟩ hnot
    have hdiff_right : Set.Ioc (cut t) β \ {θ ∈ Set.Icc α β | t < η θ} ⊆ {β} := by
      intro θ ⟨hθIoc, hnot⟩
      rcases eq_or_lt_of_le hθIoc.2 with heq | hlt_β
      · exact heq
      · exfalso
        have hθIcc : θ ∈ Set.Icc α β := ⟨(hcut_mem t).1.trans hθIoc.1.le, hlt_β.le⟩
        obtain ⟨θ₁, hθ₁_mem, hθ₁_lt⟩ := exists_lt_of_csInf_lt hne hθIoc.1
        rcases hθ₁_mem with rfl | ⟨hθ₁_Icc, hθ₁_gt⟩
        · linarith
        · have hle : η θ₁ ≤ η θ := hη_mono hθ₁_Icc hθIcc hθ₁_lt.le
          exact hnot ⟨hθIcc, lt_of_lt_of_le hθ₁_gt hle⟩
    exact ae_eq_set.mpr
      ⟨measure_mono_null hdiff_left ((Set.finite_singleton _).measure_zero volume),
       measure_mono_null hdiff_right ((Set.finite_singleton _).measure_zero volume)⟩
  let Δ : ℝ → ℝ := fun t => g β - g (cut t)
  have hΔ_nn : ∀ t : ℝ, 0 ≤ Δ t := fun t =>
    sub_nonneg.mpr (hg_mono (hcut_mem t) ⟨hαβ.le, le_rfl⟩ (hcut_mem t).2)
  have hslopeK_col : ∀ t : ℝ, (∫ θ in Set.Icc α β, slopeKernel θ t) = Δ t := by
    intro t
    have hset : MeasurableSet {θ : ℝ | t < η θ} :=
      measurableSet_lt measurable_const hη_cont.measurable
    have hfeq : (fun θ => slopeKernel θ t) = Set.indicator {θ : ℝ | t < η θ} G' := by
      ext θ; simp [slopeKernel, Set.indicator]
    rw [hfeq, MeasureTheory.setIntegral_indicator hset]
    change (∫ θ in {θ ∈ Set.Icc α β | t < η θ}, G' θ) = Δ t
    rw [MeasureTheory.setIntegral_congr_set (hcut_ae t),
      ← intervalIntegral.integral_of_le (hcut_mem t).2]
    have hd_sub : ∀ θ ∈ Set.uIcc (cut t) β, HasDerivAt g (G' θ) θ := by
      intro θ hθ
      rw [Set.uIcc_of_le (hcut_mem t).2] at hθ
      have hθIcc : θ ∈ Set.Icc α β := ⟨(hcut_mem t).1.trans hθ.1, hθ.2⟩
      simpa [G', hclamp_eq hθIcc] using hdg θ hθIcc
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd_sub
      (hG'_cont.intervalIntegrable _ _)
  have hlossK_col : ∀ t : ℝ, oscH (Δ t) ≤ ∫ θ in Set.Icc α β, lossKernel θ t := by
    intro t
    have hset : MeasurableSet {θ : ℝ | t < η θ} :=
      measurableSet_lt measurable_const hη_cont.measurable
    have hfeq : (fun θ => lossKernel θ t) =
        Set.indicator {θ : ℝ | t < η θ} (fun θ => G' θ * (1 - Real.cos (G θ))) := by
      ext θ; simp [lossKernel, Set.indicator]
    rw [hfeq, MeasureTheory.setIntegral_indicator hset]
    change oscH (Δ t) ≤ ∫ θ in {θ ∈ Set.Icc α β | t < η θ}, G' θ * (1 - Real.cos (G θ))
    rw [MeasureTheory.setIntegral_congr_set (hcut_ae t),
      ← intervalIntegral.integral_of_le (hcut_mem t).2]
    have hd_sub : ∀ θ ∈ Set.uIcc (cut t) β,
        HasDerivAt (fun x => g x - Real.sin (g x)) (G' θ * (1 - Real.cos (G θ))) θ := by
      intro θ hθ
      rw [Set.uIcc_of_le (hcut_mem t).2] at hθ
      have hθIcc : θ ∈ Set.Icc α β := ⟨(hcut_mem t).1.trans hθ.1, hθ.2⟩
      have hg' := hdg θ hθIcc
      have hsin : HasDerivAt (fun x => Real.sin (g x)) (Real.cos (g θ) * g' θ) θ := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sin (g θ)).comp θ hg'
      have hsub := hg'.sub hsin
      have heq : g' θ - Real.cos (g θ) * g' θ = G' θ * (1 - Real.cos (G θ)) := by
        simp only [G, G', hclamp_eq hθIcc]
        ring
      exact heq ▸ hsub
    have hint : IntervalIntegrable (fun θ => G' θ * (1 - Real.cos (G θ))) volume (cut t) β :=
      (hG'_cont.mul (continuous_const.sub (Real.continuous_cos.comp hG_cont))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_sub hint]
    have hg_le : g (cut t) ≤ g β := hg_mono (hcut_mem t) ⟨hαβ.le, le_rfl⟩ (hcut_mem t).2
    have hsin_le := sin_sub_sin_le_oscPsi hg_le
    unfold oscH Δ
    linarith
  have hslopeK_row : ∀ θ ∈ Set.Icc α β,
      (∫ t in Set.Ioo (0 : ℝ) M₀, slopeKernel θ t) = min 1 (M₀ * g' θ) := by
    intro θ hθ
    have hfeq : (fun t => slopeKernel θ t) = Set.indicator (Set.Iio (η θ)) (fun _ => G' θ) := by
      ext t; simp [slopeKernel, Set.indicator]
    rw [hfeq, MeasureTheory.setIntegral_indicator measurableSet_Iio,
      MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def]
    have hinter : Set.Ioo (0 : ℝ) M₀ ∩ Set.Iio (η θ) = Set.Ioo (0 : ℝ) (η θ) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
      constructor
      · rintro ⟨⟨ht_pos, _⟩, ht⟩; exact ⟨ht_pos, ht⟩
      · rintro ⟨ht_pos, ht⟩; exact ⟨⟨ht_pos, lt_of_lt_of_le ht (hη_le θ)⟩, ht⟩
    rw [hinter, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (hη_pos θ).le, hη_mul θ]
    simp [G', hclamp_eq hθ]
  have hlossK_row : ∀ θ ∈ Set.Icc α β,
      (∫ t in Set.Ioo (0 : ℝ) M₀, lossKernel θ t) ≤ 1 - Real.cos (g θ) := by
    intro θ hθ
    have hfeq : (fun t => lossKernel θ t) =
        Set.indicator (Set.Iio (η θ)) (fun _ => G' θ * (1 - Real.cos (G θ))) := by
      ext t; simp [lossKernel, Set.indicator]
    rw [hfeq, MeasureTheory.setIntegral_indicator measurableSet_Iio,
      MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def]
    have hinter : Set.Ioo (0 : ℝ) M₀ ∩ Set.Iio (η θ) = Set.Ioo (0 : ℝ) (η θ) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
      constructor
      · rintro ⟨⟨ht_pos, _⟩, ht⟩; exact ⟨ht_pos, ht⟩
      · rintro ⟨ht_pos, ht⟩; exact ⟨⟨ht_pos, lt_of_lt_of_le ht (hη_le θ)⟩, ht⟩
    rw [hinter, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (hη_pos θ).le,
      ← mul_assoc, hη_mul θ]
    simp only [G, G', hclamp_eq hθ]
    have hcos_nn : 0 ≤ 1 - Real.cos (g θ) := sub_nonneg.mpr (Real.cos_le_one _)
    have hmin_le : min (1 : ℝ) (M₀ * g' θ) ≤ 1 := min_le_left _ _
    nlinarith
  have hswap_slope := MeasureTheory.integral_integral_swap hslopeK_int
  have hswap_loss := MeasureTheory.integral_integral_swap hlossK_int
  have hΔ_int : IntegrableOn Δ (Set.Ioo (0 : ℝ) M₀) volume := by
    have h := hslopeK_int.integral_prod_right
    have heq : (fun y => ∫ x, Function.uncurry slopeKernel (x, y) ∂μ) = Δ := funext hslopeK_col
    rwa [heq] at h
  have hoscΔ_int : IntegrableOn (oscH ∘ Δ) (Set.Ioo (0 : ℝ) M₀) volume := by
    refine hΔ_int.mono' (oscH_continuous.comp_aestronglyMeasurable hΔ_int.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun t => ?_
    simp only [Function.comp_apply]
    rw [Real.norm_of_nonneg (oscH_nonneg (hΔ_nn t))]
    exact oscH_le_self (hΔ_nn t)
  have hL_eq :
      (∫ t in Set.Ioo (0 : ℝ) M₀, Δ t) = ∫ θ in Set.Icc α β, min 1 (M₀ * g' θ) := by
    have hL_col : (∫ t in Set.Ioo (0 : ℝ) M₀, Δ t) = ∫ t in Set.Ioo (0 : ℝ) M₀, ∫ θ in Set.Icc α β, slopeKernel θ t := by
      simp_rw [hslopeK_col]
    rw [hL_col, ← hswap_slope]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc hslopeK_row
  have hR_le :
      (∫ t in Set.Ioo (0 : ℝ) M₀, oscH (Δ t)) ≤ ∫ θ in Set.Icc α β, (1 - Real.cos (g θ)) := by
    have hcol_le : (∫ t in Set.Ioo (0 : ℝ) M₀, oscH (Δ t)) ≤
        ∫ t in Set.Ioo (0 : ℝ) M₀, ∫ θ in Set.Icc α β, lossKernel θ t := by
      refine MeasureTheory.setIntegral_mono_on hoscΔ_int hlossK_int.integral_prod_right
        measurableSet_Ioo fun t _ => hlossK_col t
    have hrow_le : (∫ θ in Set.Icc α β, ∫ t in Set.Ioo (0 : ℝ) M₀, lossKernel θ t) ≤
        ∫ θ in Set.Icc α β, (1 - Real.cos (g θ)) := by
      have hint_cos : IntegrableOn (fun θ => 1 - Real.cos (g θ)) (Set.Icc α β) volume :=
        (continuousOn_const.sub (Real.continuous_cos.comp_continuousOn hg_cont)).integrableOn_Icc
      exact MeasureTheory.setIntegral_mono_on hlossK_int.integral_prod_left hint_cos
        measurableSet_Icc hlossK_row
    exact hcol_le.trans (hswap_loss ▸ hrow_le)
  have hvol_ne0 : volume (Set.Ioo (0 : ℝ) M₀) ≠ 0 := by
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hM₀).ne'
  have hjensen := oscH_convexOn.map_set_average_le (μ := volume) (t := Set.Ioo (0 : ℝ) M₀)
    oscH_continuous.continuousOn isClosed_Ici hvol_ne0 measure_Ioo_lt_top.ne
    (Filter.Eventually.of_forall hΔ_nn) hΔ_int hoscΔ_int
  rw [MeasureTheory.setAverage_eq, MeasureTheory.setAverage_eq, MeasureTheory.measureReal_def,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hM₀.le] at hjensen
  simp only [smul_eq_mul] at hjensen
  rw [hL_eq, ← div_eq_inv_mul] at hjensen
  have hmul :
      M₀ * oscH ((∫ θ in Set.Icc α β, min 1 (M₀ * g' θ)) / M₀) ≤
        ∫ t in Set.Ioo (0 : ℝ) M₀, oscH (Δ t) := by
    have h := mul_le_mul_of_nonneg_left hjensen hM₀.le
    field_simp [hM₀.ne'] at h
    exact h
  exact hmul.trans hR_le

/-- Compact-interval oscillation bound for increasing `g' > 0`, by reflection `u ↦ -u`. -/
private lemma osc_compact_monotone {α β M₀ : ℝ} {g g' : ℝ → ℝ}
    (hαβ : α < β) (hM₀ : 0 < M₀)
    (hdg : ∀ θ ∈ Set.Icc α β, HasDerivAt g (g' θ) θ)
    (hg'_cont : ContinuousOn g' (Set.Icc α β))
    (hg'_mono : MonotoneOn g' (Set.Icc α β))
    (hg'_pos : ∀ θ ∈ Set.Icc α β, 0 < g' θ) :
    M₀ * oscH ((∫ θ in Set.Icc α β, min 1 (M₀ * g' θ)) / M₀) ≤
      ∫ θ in Set.Icc α β, (1 - Real.cos (g θ)) := by
  let gr : ℝ → ℝ := fun u => -g (-u)
  let gr' : ℝ → ℝ := fun u => g' (-u)
  have hneg_mem : ∀ {u}, u ∈ Set.Icc (-β) (-α) → -u ∈ Set.Icc α β := fun hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hdgr : ∀ u ∈ Set.Icc (-β) (-α), HasDerivAt gr (gr' u) u := by
    intro u hu
    have hg_at := hdg (-u) (hneg_mem hu)
    have hneg_at : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id u).neg
    have hcomp_at : HasDerivAt (fun x : ℝ => g (-x)) (g' (-u) * (-1)) u := by
      simpa [Function.comp_def] using hg_at.comp u hneg_at
    have hneg_comp := hcomp_at.neg
    have heq : -(g' (-u) * -1) = gr' u := by dsimp [gr']; ring
    exact heq ▸ hneg_comp
  have hgr'_cont : ContinuousOn gr' (Set.Icc (-β) (-α)) :=
    hg'_cont.comp continuous_neg.continuousOn fun _ hu => hneg_mem hu
  have hgr'_anti : AntitoneOn gr' (Set.Icc (-β) (-α)) := fun u₁ hu₁ u₂ hu₂ hle =>
    hg'_mono (hneg_mem hu₂) (hneg_mem hu₁) (neg_le_neg hle)
  have hgr'_pos : ∀ u ∈ Set.Icc (-β) (-α), 0 < gr' u := fun u hu => hg'_pos (-u) (hneg_mem hu)
  have hbase := osc_compact_antitone (α := -β) (β := -α) (g := gr) (g' := gr')
    (neg_lt_neg hαβ) hM₀ hdgr hgr'_cont hgr'_anti hgr'_pos
  have hIcc_neg : ∀ f : ℝ → ℝ, (∫ u in Set.Icc (-β) (-α), f (-u)) = ∫ θ in Set.Icc α β, f θ := by
    intro f
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (neg_le_neg hαβ.le),
      ← intervalIntegral.integral_of_le hαβ.le,
      intervalIntegral.integral_comp_neg, neg_neg, neg_neg]
  have hL : (∫ u in Set.Icc (-β) (-α), min 1 (M₀ * gr' u)) =
      ∫ θ in Set.Icc α β, min 1 (M₀ * g' θ) := hIcc_neg (fun θ => min 1 (M₀ * g' θ))
  have hR : (∫ u in Set.Icc (-β) (-α), (1 - Real.cos (gr u))) =
      ∫ θ in Set.Icc α β, (1 - Real.cos (g θ)) := by
    have hcos_eq : (fun u => 1 - Real.cos (gr u)) = fun u => 1 - Real.cos (g (-u)) := by
      ext u; simp [gr, Real.cos_neg]
    rw [hcos_eq]
    exact hIcc_neg (fun θ => 1 - Real.cos (g θ))
  rwa [hL, hR] at hbase

/-- Pass a compact-subinterval oscillation bound to an open interval via dominated convergence. -/
private lemma osc_open_of_compact {a b M₀ : ℝ} {g g' : ℝ → ℝ}
    (hab : a < b) (hM₀ : 0 < M₀)
    (hg_cont : ContinuousOn g (Set.Ioo a b))
    (hg'_cont : ContinuousOn g' (Set.Ioo a b))
    (hg'_pos : ∀ θ ∈ Set.Ioo a b, 0 < g' θ)
    (hcompact : ∀ α β, a < α → α < β → β < b →
      M₀ * oscH ((∫ θ in Set.Icc α β, min 1 (M₀ * g' θ)) / M₀) ≤
        ∫ θ in Set.Icc α β, (1 - Real.cos (g θ))) :
    M₀ * oscH ((∫ θ in Set.Ioo a b, min 1 (M₀ * g' θ)) / M₀) ≤
      ∫ θ in Set.Ioo a b, (1 - Real.cos (g θ)) := by
  let α : ℕ → ℝ := fun k => a + (b - a) / ((k : ℝ) + 3)
  let β : ℕ → ℝ := fun k => b - (b - a) / ((k : ℝ) + 3)
  have hstep : ∀ k : ℕ, a < α k ∧ α k < β k ∧ β k < b := by
    intro k
    have hk : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv_pos : 0 < (b - a) / ((k : ℝ) + 3) := div_pos (sub_pos.mpr hab) (by linarith)
    have hdiv_le : (b - a) / ((k : ℝ) + 3) ≤ (b - a) / 3 :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (by norm_num) hk
    exact ⟨by dsimp [α]; linarith, by dsimp [α, β]; linarith, by dsimp [β]; linarith⟩
  have hsub : ∀ k : ℕ, Set.Icc (α k) (β k) ⊆ Set.Ioo a b := fun k θ hθ =>
    ⟨lt_of_lt_of_le (hstep k).1 hθ.1, lt_of_le_of_lt hθ.2 (hstep k).2.2⟩
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hg_aem : AEMeasurable g μ := hg_cont.aemeasurable measurableSet_Ioo
  have hg'_aem : AEMeasurable g' μ := hg'_cont.aemeasurable measurableSet_Ioo
  have hmem_ev : ∀ θ ∈ Set.Ioo a b, ∀ᶠ k : ℕ in atTop, θ ∈ Set.Icc (α k) (β k) := by
    intro θ hθ
    have hd : 0 < min (θ - a) (b - θ) := lt_min (sub_pos.mpr hθ.1) (sub_pos.mpr hθ.2)
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (div_pos hd (sub_pos.mpr hab))
    rw [Filter.eventually_atTop]
    refine ⟨K, fun k hk => ?_⟩
    have hdiv : (b - a) / ((k : ℝ) + 3) < min (θ - a) (b - θ) := by
      have hinv_le : 1 / ((k : ℝ) + 3) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by have : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; linarith)
      have hinv_lt : 1 / ((k : ℝ) + 3) < min (θ - a) (b - θ) / (b - a) := lt_of_le_of_lt hinv_le hK
      rw [lt_div_iff₀ (sub_pos.mpr hab)] at hinv_lt
      have heq : 1 / ((k : ℝ) + 3) * (b - a) = (b - a) / ((k : ℝ) + 3) := by ring
      linarith
    have hleft_gap : (b - a) / ((k : ℝ) + 3) < θ - a := lt_of_lt_of_le hdiv (min_le_left _ _)
    have hright_gap : (b - a) / ((k : ℝ) + 3) < b - θ := lt_of_lt_of_le hdiv (min_le_right _ _)
    exact ⟨by dsimp [α]; linarith, by dsimp [β]; linarith⟩
  have hmin_tend :
      Tendsto (fun k : ℕ => ∫ θ in Set.Icc (α k) (β k), min 1 (M₀ * g' θ)) atTop
        (𝓝 (∫ θ in Set.Ioo a b, min 1 (M₀ * g' θ))) := by
    have heq : ∀ k : ℕ,
        (∫ θ in Set.Icc (α k) (β k), min 1 (M₀ * g' θ)) =
          ∫ θ, Set.indicator (Set.Icc (α k) (β k)) (fun θ => min 1 (M₀ * g' θ)) θ ∂μ := by
      intro k
      rw [MeasureTheory.integral_indicator measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr (hsub k)]
    simp_rw [heq]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun k => (aemeasurable_const.min (aemeasurable_const.mul hg'_aem)).aestronglyMeasurable.indicator
        measurableSet_Icc)
      (integrable_const (1 : ℝ)) ?_ ?_
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      by_cases hk : θ ∈ Set.Icc (α k) (β k)
      · simp only [Set.indicator, hk, ↓reduceIte]
        rw [Real.norm_of_nonneg (le_min zero_le_one (mul_nonneg hM₀.le (hg'_pos θ hθ).le))]
        exact min_le_left _ _
      · simp [Set.indicator, hk]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hmem_ev θ hθ] with k hk
      simp [Set.indicator, hk]
  have hcos_tend :
      Tendsto (fun k : ℕ => ∫ θ in Set.Icc (α k) (β k), (1 - Real.cos (g θ))) atTop
        (𝓝 (∫ θ in Set.Ioo a b, (1 - Real.cos (g θ)))) := by
    have heq : ∀ k : ℕ,
        (∫ θ in Set.Icc (α k) (β k), (1 - Real.cos (g θ))) =
          ∫ θ, Set.indicator (Set.Icc (α k) (β k)) (fun θ => 1 - Real.cos (g θ)) θ ∂μ := by
      intro k
      rw [MeasureTheory.integral_indicator measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr (hsub k)]
    simp_rw [heq]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
      (fun k => (aemeasurable_const.sub (Real.continuous_cos.measurable.comp_aemeasurable
        hg_aem)).aestronglyMeasurable.indicator measurableSet_Icc)
      (integrable_const (2 : ℝ)) ?_ ?_
    · intro k
      refine Filter.Eventually.of_forall fun θ => ?_
      by_cases hk : θ ∈ Set.Icc (α k) (β k)
      · simp only [Set.indicator, hk, ↓reduceIte]
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
        linarith [Real.neg_one_le_cos (g θ)]
      · simp [Set.indicator, hk]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hmem_ev θ hθ] with k hk
      simp [Set.indicator, hk]
  have hLHS_tend :
      Tendsto (fun k : ℕ => M₀ * oscH ((∫ θ in Set.Icc (α k) (β k), min 1 (M₀ * g' θ)) / M₀))
        atTop (𝓝 (M₀ * oscH ((∫ θ in Set.Ioo a b, min 1 (M₀ * g' θ)) / M₀))) := by
    have hcont : Continuous (fun L : ℝ => M₀ * oscH (L / M₀)) :=
      continuous_const.mul (oscH_continuous.comp (continuous_id.div_const M₀))
    exact hcont.continuousAt.tendsto.comp hmin_tend
  exact le_of_tendsto_of_tendsto hLHS_tend hcos_tend
    (Filter.Eventually.of_forall fun k =>
      hcompact (α k) (β k) (hstep k).1 (hstep k).2.1 (hstep k).2.2)

private lemma superlevelLoss_bound (cfg : AtomicConfig) (n : ℕ) (hn : 1 ≤ n) (hN : cfg.N ≤ n)
    (θ₀ : ℝ) (hx : (1 / 2 : ℝ) ≤ slopeCumul cfg n 1) :
    (3 / 13 : ℝ) * slopeCumul cfg n 1 - 18 / (91 * Real.pi) ≤
      (1 / (2 * Real.pi)) *
        ∫ θ in {θ ∈ Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) |
            (n : ℝ) < atomicSlope cfg θ},
          (1 - Real.cos (atomicPhase cfg θ - (n : ℝ) * θ - θ₀)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  let γ : ℝ := 100 / 9
  have hγ_gt : (1 : ℝ) < γ := by norm_num [γ]
  let M₀ : ℝ := 9 / (91 * (n : ℝ))
  have hM₀_pos : 0 < M₀ := by positivity
  set J := Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi)
  let g : ℝ → ℝ := fun θ => atomicPhase cfg θ - (n : ℝ) * θ - θ₀
  let g' : ℝ → ℝ := fun θ => atomicSlope cfg θ - (n : ℝ)
  let superlevelSet : Set ℝ := {θ ∈ J | (n : ℝ) < atomicSlope cfg θ}
  have hpiece : ∀ j : Fin cfg.N,
      ∃ KL KR : Set ℝ,
        MeasurableSet KL ∧ MeasurableSet KR ∧
        KL ⊆ {θ ∈ atomOpen cfg j | (n : ℝ) < atomicSlope cfg θ} ∧
        KR ⊆ {θ ∈ atomOpen cfg j | (n : ℝ) < atomicSlope cfg θ} ∧
        Disjoint KL KR ∧
        ((KL ∪ KR : Set ℝ)) =ᵐ[volume] {θ ∈ atomOpen cfg j | (n : ℝ) < atomicSlope cfg θ} ∧
        M₀ * oscH ((∫ θ in KL, min 1 (M₀ * g' θ)) / M₀) ≤ ∫ θ in KL, (1 - Real.cos (g θ)) ∧
        M₀ * oscH ((∫ θ in KR, min 1 (M₀ * g' θ)) / M₀) ≤ ∫ θ in KR, (1 - Real.cos (g θ)) ∧
        0 ≤ ∫ θ in KL, min 1 (M₀ * g' θ) ∧
        0 ≤ ∫ θ in KR, min 1 (M₀ * g' θ) := by
    intro j
    set a := atomPoint cfg j.castSucc
    set b := atomPoint cfg j.succ
    obtain ⟨θs, cL, cR, hcL_gt, hcL_le, hcR_ge, hcR_lt, hanti, hmono,
        hL_gt, hR_gt, hsub_eq, hlt_eq, _, _⟩ := exists_levelCrossings_atomOpen cfg j (n : ℝ)
    let KL : Set ℝ := Set.Ioo a cL
    let KR : Set ℝ := Set.Ioo cR b
    have hKL_sub : KL ⊆ atomOpen cfg j := fun θ hθ =>
      ⟨hθ.1, lt_trans hθ.2 (lt_of_le_of_lt (hcL_le.trans hcR_ge) hcR_lt)⟩
    have hKR_sub : KR ⊆ atomOpen cfg j := fun θ hθ =>
      ⟨lt_trans (lt_of_lt_of_le hcL_gt (hcL_le.trans hcR_ge)) hθ.1, hθ.2⟩
    have hKL_sup : KL ⊆ {θ ∈ atomOpen cfg j | (n : ℝ) < atomicSlope cfg θ} := fun θ hθ =>
      ⟨hKL_sub hθ, hL_gt θ hθ⟩
    have hKR_sup : KR ⊆ {θ ∈ atomOpen cfg j | (n : ℝ) < atomicSlope cfg θ} := fun θ hθ =>
      ⟨hKR_sub hθ, hR_gt θ hθ⟩
    have hdisj : Disjoint KL KR := by
      rw [Set.disjoint_left]
      intro θ hL hR
      linarith [hL.2, hR.1]
    have hae : ((KL ∪ KR : Set ℝ)) =ᵐ[volume] {θ ∈ atomOpen cfg j | (n : ℝ) < atomicSlope cfg θ} := by
      have hsub_sup : KL ∪ KR ⊆ {θ ∈ atomOpen cfg j | (n : ℝ) < atomicSlope cfg θ} :=
        Set.union_subset hKL_sup hKR_sup
      have hdiff_sing : {θ ∈ atomOpen cfg j | (n : ℝ) < atomicSlope cfg θ} \ (KL ∪ KR) ⊆ {θs} := by
        intro θ ⟨⟨hθ_open, hθ_gt⟩, hnot⟩
        simp only [Set.mem_union, KL, KR, Set.mem_Ioo, not_or] at hnot
        have hgeL : cL ≤ θ := by
          by_contra hlt
          exact hnot.1 ⟨hθ_open.1, not_le.mp hlt⟩
        have hleR : θ ≤ cR := by
          by_contra hgt
          exact hnot.2 ⟨not_le.mp hgt, hθ_open.2⟩
        have hnot_lt : ¬ (cL < θ ∧ θ < cR) := by
          intro hIoo
          have hmem : θ ∈ {θ ∈ atomOpen cfg j | atomicSlope cfg θ < (n : ℝ)} := by
            rw [hsub_eq]; exact hIoo
          linarith [hmem.2]
        rcases eq_or_lt_of_le hgeL with rfl | hgtL
        · rcases eq_or_lt_of_le (hcL_le.trans hcR_ge) with heq | hltLR
          · exact le_antisymm hcL_le (heq ▸ hcR_ge)
          · linarith [(hlt_eq hltLR).1]
        · have heqR : θ = cR := by
            rcases eq_or_lt_of_le hleR with h | h
            · exact h
            · exact absurd ⟨hgtL, h⟩ hnot_lt
          subst heqR
          linarith [(hlt_eq hgtL).2]
      exact ae_eq_set.mpr
        ⟨by rw [Set.sdiff_eq_empty.mpr hsub_sup, measure_empty],
         measure_mono_null hdiff_sing ((Set.finite_singleton _).measure_zero volume)⟩
    have hdg_open : ∀ θ ∈ atomOpen cfg j, HasDerivAt g (g' θ) θ := by
      intro θ hθ
      have hphase_deriv := hasDerivAt_atomicPhase_of_mem_atomOpen cfg j hθ
      have hlin_deriv : HasDerivAt (fun x : ℝ => (n : ℝ) * x) (n : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
      exact (hphase_deriv.sub hlin_deriv).sub_const θ₀
    have hg_cont_open : ContinuousOn g (atomOpen cfg j) := fun θ hθ =>
      (hdg_open θ hθ).continuousAt.continuousWithinAt
    have hg'_cont_open : ContinuousOn g' (atomOpen cfg j) :=
      (continuousOn_atomicSlope_atomOpen cfg j).sub continuousOn_const
    have hoscL : M₀ * oscH ((∫ θ in KL, min 1 (M₀ * g' θ)) / M₀) ≤
        ∫ θ in KL, (1 - Real.cos (g θ)) := by
      refine osc_open_of_compact hcL_gt hM₀_pos (hg_cont_open.mono hKL_sub)
        (hg'_cont_open.mono hKL_sub) (fun θ hθ => sub_pos.mpr (hL_gt θ hθ)) ?_
      intro α β hα hαβ hβ
      have hIcc : Set.Icc α β ⊆ KL := fun θ hθ => ⟨lt_of_lt_of_le hα hθ.1, lt_of_le_of_lt hθ.2 hβ⟩
      refine osc_compact_antitone hαβ hM₀_pos
        (fun θ hθ => hdg_open θ (hKL_sub (hIcc hθ)))
        (hg'_cont_open.mono (hIcc.trans hKL_sub))
        (fun x hx y hy hxy => sub_le_sub_right
          (hanti.antitoneOn ⟨(hIcc hx).1, (hIcc hx).2.le.trans hcL_le⟩
            ⟨(hIcc hy).1, (hIcc hy).2.le.trans hcL_le⟩ hxy) (n : ℝ))
        (fun θ hθ => sub_pos.mpr (hL_gt θ (hIcc hθ)))
    have hoscR : M₀ * oscH ((∫ θ in KR, min 1 (M₀ * g' θ)) / M₀) ≤
        ∫ θ in KR, (1 - Real.cos (g θ)) := by
      refine osc_open_of_compact hcR_lt hM₀_pos (hg_cont_open.mono hKR_sub)
        (hg'_cont_open.mono hKR_sub) (fun θ hθ => sub_pos.mpr (hR_gt θ hθ)) ?_
      intro α β hα hαβ hβ
      have hIcc : Set.Icc α β ⊆ KR := fun θ hθ => ⟨lt_of_lt_of_le hα hθ.1, lt_of_le_of_lt hθ.2 hβ⟩
      refine osc_compact_monotone hαβ hM₀_pos
        (fun θ hθ => hdg_open θ (hKR_sub (hIcc hθ)))
        (hg'_cont_open.mono (hIcc.trans hKR_sub))
        (fun x hx y hy hxy => sub_le_sub_right
          (hmono.monotoneOn ⟨hcR_ge.trans (hIcc hx).1.le, (hIcc hx).2⟩
            ⟨hcR_ge.trans (hIcc hy).1.le, (hIcc hy).2⟩ hxy) (n : ℝ))
        (fun θ hθ => sub_pos.mpr (hR_gt θ (hIcc hθ)))
    have hLL_nn : 0 ≤ ∫ θ in KL, min 1 (M₀ * g' θ) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun θ hθ =>
        le_min zero_le_one (mul_nonneg hM₀_pos.le (sub_pos.mpr (hL_gt θ hθ)).le)
    have hLR_nn : 0 ≤ ∫ θ in KR, min 1 (M₀ * g' θ) :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun θ hθ =>
        le_min zero_le_one (mul_nonneg hM₀_pos.le (sub_pos.mpr (hR_gt θ hθ)).le)
    exact ⟨KL, KR, measurableSet_Ioo, measurableSet_Ioo, hKL_sup, hKR_sup, hdisj, hae,
      hoscL, hoscR, hLL_nn, hLR_nn⟩
  choose KL KR hKL_m hKR_m hKL_sup hKR_sup hKL_KR_disj hpiece_ae hoscL hoscR hLL_nn hLR_nn
    using hpiece
  let superlevelArc : Fin cfg.N → Set ℝ := fun j => {θ ∈ atomOpen cfg j | (n : ℝ) < atomicSlope cfg θ}
  have hsupArc_m : ∀ j, MeasurableSet (superlevelArc j) := fun j =>
    measurableSet_Ioo.inter (measurableSet_lt measurable_const (atomicSlope_measurable cfg))
  have hsupArc_disj : Pairwise (fun i j : Fin cfg.N => Disjoint (superlevelArc i) (superlevelArc j)) := fun i j hij =>
    (atomOpen_pairwiseDisjoint cfg hij).mono (fun _ h => h.1) (fun _ h => h.1)
  have hsup_ae : (⋃ j : Fin cfg.N, superlevelArc j) =ᵐ[volume] superlevelSet := by
    have hunion : (⋃ j : Fin cfg.N, superlevelArc j) =
        (⋃ j : Fin cfg.N, atomOpen cfg j) ∩ {θ : ℝ | (n : ℝ) < atomicSlope cfg θ} := by
      ext θ; simp [superlevelArc]
    have hsup_eq : superlevelSet = J ∩ {θ : ℝ | (n : ℝ) < atomicSlope cfg θ} := rfl
    rw [hunion, hsup_eq]
    exact (iUnion_atomOpen_ae_eq cfg).inter Filter.EventuallyEq.rfl
  have hcos_meas : Measurable (fun θ => 1 - Real.cos (g θ)) :=
    measurable_const.sub
      (Real.continuous_cos.measurable.comp
        (((atomicPhase_measurable cfg).sub (measurable_const.mul measurable_id)).sub measurable_const))
  have hcos_int_J : IntegrableOn (fun θ => 1 - Real.cos (g θ)) J volume := by
    refine (integrableOn_const measure_Ioo_lt_top.ne (C := (2 : ℝ))).mono'
      hcos_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun θ => ?_
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith [Real.neg_one_le_cos (g θ)]
  have hcos_split :
      (∫ θ in superlevelSet, (1 - Real.cos (g θ))) =
        ∑ j : Fin cfg.N, ((∫ θ in KL j, (1 - Real.cos (g θ))) +
          ∫ θ in KR j, (1 - Real.cos (g θ))) := by
    rw [← MeasureTheory.setIntegral_congr_set hsup_ae,
      MeasureTheory.integral_iUnion_fintype hsupArc_m hsupArc_disj
        (fun j => hcos_int_J.mono_set fun _ h => atomOpen_subset cfg j h.1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← MeasureTheory.setIntegral_congr_set (hpiece_ae j),
      MeasureTheory.setIntegral_union (hKL_KR_disj j) (hKR_m j)
        (hcos_int_J.mono_set fun _ h => atomOpen_subset cfg j (hKL_sup j h).1)
        (hcos_int_J.mono_set fun _ h => atomOpen_subset cfg j (hKR_sup j h).1)]
  have hL_int_sup : IntegrableOn (fun θ => min 1 (M₀ * g' θ)) superlevelSet volume := by
    have hfin : volume superlevelSet ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono fun _ h => h.1)
    refine (integrableOn_const hfin (C := (1 : ℝ))).mono'
      (measurable_const.min (measurable_const.mul
        ((atomicSlope_measurable cfg).sub measurable_const))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.inter
      (measurableSet_lt measurable_const (atomicSlope_measurable cfg)))] with θ hθ
    rw [Real.norm_of_nonneg (le_min zero_le_one (mul_nonneg hM₀_pos.le (sub_pos.mpr hθ.2).le))]
    exact min_le_left _ _
  have hL_split :
      (∫ θ in superlevelSet, min 1 (M₀ * g' θ)) =
        ∑ j : Fin cfg.N, ((∫ θ in KL j, min 1 (M₀ * g' θ)) +
          ∫ θ in KR j, min 1 (M₀ * g' θ)) := by
    rw [← MeasureTheory.setIntegral_congr_set hsup_ae,
      MeasureTheory.integral_iUnion_fintype hsupArc_m hsupArc_disj
        (fun j => hL_int_sup.mono_set fun _ h => ⟨atomOpen_subset cfg j h.1, h.2⟩)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← MeasureTheory.setIntegral_congr_set (hpiece_ae j),
      MeasureTheory.setIntegral_union (hKL_KR_disj j) (hKR_m j)
        (hL_int_sup.mono_set fun _ h => ⟨atomOpen_subset cfg j (hKL_sup j h).1, (hKL_sup j h).2⟩)
        (hL_int_sup.mono_set fun _ h => ⟨atomOpen_subset cfg j (hKR_sup j h).1, (hKR_sup j h).2⟩)]
  -- Connect ∫_{superlevelSet} min 1 (M₀ * g') to I(γ) - I(1)
  have hL_ge : 2 * Real.pi * ((3 / 13 : ℝ) * slopeCumul cfg n 1) ≤
      ∫ θ in superlevelSet, min 1 (M₀ * g' θ) := by
    have hIγ := slopeCumul_eq_integral_min cfg n hn (by norm_num : (0 : ℝ) ≤ γ)
    have hI_one := slopeCumul_eq_integral_min cfg n hn (by norm_num : (0 : ℝ) ≤ 1)
    have hint_γ : IntegrableOn (fun θ => min γ (atomicSlope cfg θ / (n : ℝ))) J volume := by
      refine (integrableOn_const measure_Ioo_lt_top.ne (C := γ)).mono'
        (measurable_const.min ((atomicSlope_measurable cfg).div_const _)).aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun θ => ?_
      rw [Real.norm_of_nonneg (le_min (by norm_num [γ])
        (div_nonneg (atomicSlope_nonneg cfg θ) hn_pos.le))]
      exact min_le_left _ _
    have hint_one : IntegrableOn (fun θ => min (1 : ℝ) (atomicSlope cfg θ / (n : ℝ))) J volume := by
      refine (integrableOn_const measure_Ioo_lt_top.ne (C := (1 : ℝ))).mono'
        (measurable_const.min ((atomicSlope_measurable cfg).div_const _)).aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun θ => ?_
      rw [Real.norm_of_nonneg (le_min zero_le_one
        (div_nonneg (atomicSlope_nonneg cfg θ) hn_pos.le))]
      exact min_le_left _ _
    have hdiff_eq :
        (∫ θ in J, (min γ (atomicSlope cfg θ / (n : ℝ)) -
            min (1 : ℝ) (atomicSlope cfg θ / (n : ℝ)))) =
          2 * Real.pi * (slopeCumul cfg n γ - slopeCumul cfg n 1) := by
      rw [MeasureTheory.integral_sub hint_γ hint_one, hIγ, hI_one]
      field_simp [hpi.ne']
      rfl
    have hset : MeasurableSet {θ : ℝ | (n : ℝ) < atomicSlope cfg θ} :=
      measurableSet_lt measurable_const (atomicSlope_measurable cfg)
    have hfn :
        (fun θ => min γ (atomicSlope cfg θ / (n : ℝ)) -
            min (1 : ℝ) (atomicSlope cfg θ / (n : ℝ))) =
          Set.indicator {θ : ℝ | (n : ℝ) < atomicSlope cfg θ}
            (fun θ => (γ - 1) * min 1 (M₀ * g' θ)) := by
      ext θ
      by_cases hgt : (n : ℝ) < atomicSlope cfg θ
      · have hratio_gt : (1 : ℝ) < atomicSlope cfg θ / (n : ℝ) := (one_lt_div hn_pos).mpr hgt
        simp only [Set.indicator, Set.mem_ofPred_eq, hgt, ↓reduceIte, min_eq_left hratio_gt.le]
        have harg : (γ - 1) * (M₀ * g' θ) = atomicSlope cfg θ / (n : ℝ) - 1 := by
          dsimp only [γ, M₀, g']
          field_simp [hn_pos.ne']
          ring
        rw [mul_min_of_nonneg _ _ (by norm_num [γ] : (0 : ℝ) ≤ γ - 1), mul_one, harg]
        rw [min_sub_sub_right]
      · have hle : atomicSlope cfg θ / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (not_lt.mp hgt)
        have hleγ : atomicSlope cfg θ / (n : ℝ) ≤ γ := hle.trans hγ_gt.le
        simp only [Set.indicator, Set.mem_ofPred_eq, hgt, ↓reduceIte,
          min_eq_right hle, min_eq_right hleγ, sub_self]
    rw [hfn, MeasureTheory.setIntegral_indicator hset] at hdiff_eq
    change (∫ θ in superlevelSet, (γ - 1) * min 1 (M₀ * g' θ)) =
        2 * Real.pi * (slopeCumul cfg n γ - slopeCumul cfg n 1) at hdiff_eq
    rw [MeasureTheory.integral_const_mul] at hdiff_eq
    have hsqrt_γ : Real.sqrt γ = 10 / 3 := by
      dsimp only [γ]
      rw [show (100 / 9 : ℝ) = (10 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hode := slopeCumul_ge_sqrt cfg n hn γ hγ_gt.le
    rw [hsqrt_γ] at hode
    have hdiff_ge : (7 / 3 : ℝ) * slopeCumul cfg n 1 ≤ slopeCumul cfg n γ - slopeCumul cfg n 1 := by
      linarith
    have hγ_sub : γ - 1 = 91 / 9 := by norm_num [γ]
    rw [hγ_sub] at hdiff_eq
    nlinarith [hdiff_eq, hdiff_ge, Real.pi_pos]
  -- Pad the 2*cfg.N pieces to 2*n terms and apply finite Jensen
  let LL : Fin cfg.N → ℝ := fun j => (∫ θ in KL j, min 1 (M₀ * g' θ)) / M₀
  let LR : Fin cfg.N → ℝ := fun j => (∫ θ in KR j, min 1 (M₀ * g' θ)) / M₀
  let v : Fin (2 * n) → ℝ := fun k =>
    if hlt_N : k.1 < cfg.N then LL ⟨k.1, hlt_N⟩
    else if hlt_twoN : k.1 < 2 * cfg.N then LR ⟨k.1 - cfg.N, by omega⟩
    else 0
  have hv_nn : ∀ k : Fin (2 * n), v k ∈ Set.Ici (0 : ℝ) := by
    intro k
    dsimp only [v]
    split_ifs with hlt_N hlt_twoN
    · exact div_nonneg (hLL_nn _) hM₀_pos.le
    · exact div_nonneg (hLR_nn _) hM₀_pos.le
    · exact Set.self_mem_Ici
  have hv_sum : ∑ k : Fin (2 * n), v k =
      ∑ j : Fin cfg.N, (LL j + LR j) := by
    let f : ℕ → ℝ := fun k =>
      if hlt_N : k < cfg.N then LL ⟨k, hlt_N⟩
      else if hlt_twoN : k < 2 * cfg.N then LR ⟨k - cfg.N, by omega⟩
      else 0
    have hL : ∑ k : Fin (2 * n), v k = ∑ k ∈ Finset.range (2 * n), f k := by
      change ∑ k : Fin (2 * n), f k.1 = ∑ k ∈ Finset.range (2 * n), f k
      exact Fin.sum_univ_eq_sum_range f (2 * n)
    have hcut : ∑ k ∈ Finset.range (2 * n), f k = ∑ k ∈ Finset.range (2 * cfg.N), f k := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
      intro k _ hnot
      have hge : ¬ k < 2 * cfg.N := fun h => hnot (Finset.mem_range.mpr h)
      have hge_N : ¬ k < cfg.N := by omega
      simp [f, hge_N, hge]
    rw [hL, hcut, two_mul, Finset.sum_range_add]
    have hsum_left : ∑ k ∈ Finset.range cfg.N, f k = ∑ j : Fin cfg.N, LL j := by
      rw [← Fin.sum_univ_eq_sum_range f cfg.N]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [f, j.2]
    have hsum_right : ∑ k ∈ Finset.range cfg.N, f (cfg.N + k) = ∑ j : Fin cfg.N, LR j := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => f (cfg.N + k)) cfg.N]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hnot_lt_N : ¬ cfg.N + j.1 < cfg.N := by omega
      have hlt_twoN : cfg.N + j.1 < 2 * cfg.N := by omega
      simp only [f, hnot_lt_N, hlt_twoN, ↓reduceDIte]
      congr 1
      exact Fin.ext (by dsimp; omega)
    rw [hsum_left, hsum_right, Finset.sum_add_distrib]
  have hosc_sum : ∑ k : Fin (2 * n), oscH (v k) =
      ∑ j : Fin cfg.N, (oscH (LL j) + oscH (LR j)) := by
    let f : ℕ → ℝ := fun k =>
      if hlt_N : k < cfg.N then oscH (LL ⟨k, hlt_N⟩)
      else if hlt_twoN : k < 2 * cfg.N then oscH (LR ⟨k - cfg.N, by omega⟩)
      else 0
    have hL : ∑ k : Fin (2 * n), oscH (v k) = ∑ k ∈ Finset.range (2 * n), f k := by
      rw [← Fin.sum_univ_eq_sum_range f (2 * n)]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [v, f]
      split_ifs <;> simp [oscH_zero]
    have hcut : ∑ k ∈ Finset.range (2 * n), f k = ∑ k ∈ Finset.range (2 * cfg.N), f k := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
      intro k _ hnot
      have hge : ¬ k < 2 * cfg.N := fun h => hnot (Finset.mem_range.mpr h)
      have hge_N : ¬ k < cfg.N := by omega
      simp [f, hge_N, hge]
    rw [hL, hcut, two_mul, Finset.sum_range_add]
    have hsum_left : ∑ k ∈ Finset.range cfg.N, f k = ∑ j : Fin cfg.N, oscH (LL j) := by
      rw [← Fin.sum_univ_eq_sum_range f cfg.N]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [f, j.2]
    have hsum_right : ∑ k ∈ Finset.range cfg.N, f (cfg.N + k) = ∑ j : Fin cfg.N, oscH (LR j) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => f (cfg.N + k)) cfg.N]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hnot_lt_N : ¬ cfg.N + j.1 < cfg.N := by omega
      have hlt_twoN : cfg.N + j.1 < 2 * cfg.N := by omega
      simp only [f, hnot_lt_N, hlt_twoN, ↓reduceDIte]
      have hidx : (⟨cfg.N + j.1 - cfg.N, by omega⟩ : Fin cfg.N) = j := Fin.ext (by simp)
      rw [hidx]
    rw [hsum_left, hsum_right, Finset.sum_add_distrib]
  have hw_sum : ∑ _k : Fin (2 * n), ((2 * (n : ℝ))⁻¹ : ℝ) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_ofNat]
    field_simp [hn_pos.ne']
  have hjensen := oscH_convexOn.map_sum_le (t := (Finset.univ : Finset (Fin (2 * n))))
    (w := fun _ => (2 * (n : ℝ))⁻¹) (p := v)
    (fun _ _ => by positivity) hw_sum (fun k _ => hv_nn k)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  rw [hv_sum, hosc_sum] at hjensen
  have hsum_LL_LR :
      ∑ j : Fin cfg.N, (LL j + LR j) = (∫ θ in superlevelSet, min 1 (M₀ * g' θ)) / M₀ := by
    rw [hL_split, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [LL, LR]
    ring
  rw [hsum_LL_LR] at hjensen
  have havg_ge : (7 / 3 : ℝ) * Real.pi * slopeCumul cfg n 1 ≤
      (2 * (n : ℝ))⁻¹ * ((∫ θ in superlevelSet, min 1 (M₀ * g' θ)) / M₀) := by
    have hscaled_le :
        (2 * (n : ℝ))⁻¹ * ((2 * Real.pi * ((3 / 13 : ℝ) * slopeCumul cfg n 1)) / M₀) ≤
          (2 * (n : ℝ))⁻¹ * ((∫ θ in superlevelSet, min 1 (M₀ * g' θ)) / M₀) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL_ge hM₀_pos.le) (by positivity)
    have heq :
        (2 * (n : ℝ))⁻¹ * ((2 * Real.pi * ((3 / 13 : ℝ) * slopeCumul cfg n 1)) / M₀) =
          (7 / 3 : ℝ) * Real.pi * slopeCumul cfg n 1 := by
      dsimp only [M₀]
      field_simp [hn_pos.ne']
      ring
    linarith
  have havg_pi : Real.pi ≤ (7 / 3 : ℝ) * Real.pi * slopeCumul cfg n 1 := by
    nlinarith [Real.pi_pos, hx]
  have hosc_ge : (7 / 3 : ℝ) * Real.pi * slopeCumul cfg n 1 - 2 ≤
      oscH ((2 * (n : ℝ))⁻¹ * ((∫ θ in superlevelSet, min 1 (M₀ * g' θ)) / M₀)) := by
    rw [← oscH_eq_sub_two havg_pi]
    have havg_nn : (0 : ℝ) ≤ (7 / 3 : ℝ) * Real.pi * slopeCumul cfg n 1 := by
      linarith [Real.pi_pos, havg_pi]
    exact oscH_monotoneOn havg_nn (havg_nn.trans havg_ge) havg_ge
  have hsum_pieces_le :
      M₀ * ∑ j : Fin cfg.N, (oscH (LL j) + oscH (LR j)) ≤
        ∫ θ in superlevelSet, (1 - Real.cos (g θ)) := by
    rw [hcos_split, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_add]
    exact add_le_add (hoscL j) (hoscR j)
  have hchain :
      M₀ * (2 * (n : ℝ)) * ((7 / 3 : ℝ) * Real.pi * slopeCumul cfg n 1 - 2) ≤
        ∫ θ in superlevelSet, (1 - Real.cos (g θ)) := by
    have hosc_le := hosc_ge.trans hjensen
    have hsum_ge : (2 * (n : ℝ)) * ((7 / 3 : ℝ) * Real.pi * slopeCumul cfg n 1 - 2) ≤
        ∑ j : Fin cfg.N, (oscH (LL j) + oscH (LR j)) := by
      have hm := mul_le_mul_of_nonneg_left hosc_le (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
      rwa [mul_inv_cancel_left₀ (by positivity : (2 * (n : ℝ)) ≠ 0)] at hm
    have hmul_ge := mul_le_mul_of_nonneg_left hsum_ge hM₀_pos.le
    rw [← mul_assoc] at hmul_ge
    exact hmul_ge.trans hsum_pieces_le
  have hcoeff :
      (1 / (2 * Real.pi)) * (M₀ * (2 * (n : ℝ)) * ((7 / 3 : ℝ) * Real.pi * slopeCumul cfg n 1 - 2)) =
        (3 / 13 : ℝ) * slopeCumul cfg n 1 - 18 / (91 * Real.pi) := by
    dsimp only [M₀]
    field_simp [hn_pos.ne', hpi.ne']
    ring
  rw [← hcoeff]
  exact mul_le_mul_of_nonneg_left hchain (by positivity)

/-! ### Exact maximization on `[1/2, 1]` and main atomic bound -/

private lemma exact_max_bound {x : ℝ} (hx_lo : (1 / 2 : ℝ) ≤ x) (hx_hi : x ≤ 1) :
    (10 / 13 : ℝ) * x + Real.sin (Real.pi * x) / Real.pi + 18 / (91 * Real.pi) ≤
      krzyzBoundExact := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let F : ℝ → ℝ := fun u =>
    (10 / 13 : ℝ) * u + Real.sin (Real.pi * u) / Real.pi + 18 / (91 * Real.pi)
  let xstar : ℝ := 1 - Real.arccos (10 / 13) / Real.pi
  have hdF : ∀ u : ℝ, HasDerivAt F (10 / 13 + Real.cos (Real.pi * u)) u := by
    intro u
    have hd_lin : HasDerivAt (fun t : ℝ => (10 / 13 : ℝ) * t) (10 / 13) u := by
      simpa using (hasDerivAt_id u).const_mul (10 / 13 : ℝ)
    have hlin : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi u := by
      simpa using (hasDerivAt_id u).const_mul Real.pi
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t))
        (Real.cos (Real.pi * u) * Real.pi) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (Real.pi * u)).comp u hlin
    have hd_sin_div : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t) / Real.pi)
        (Real.cos (Real.pi * u)) u := by
      have hd := hsin.div_const Real.pi
      have heq : Real.cos (Real.pi * u) * Real.pi / Real.pi = Real.cos (Real.pi * u) := by
        field_simp [hpi.ne']
      exact heq ▸ hd
    exact (hd_lin.add hd_sin_div).add_const (18 / (91 * Real.pi))
  have harc_nn : 0 ≤ Real.arccos (10 / 13) := Real.arccos_nonneg _
  have harc_le_half : Real.arccos (10 / 13) ≤ Real.pi / 2 := by
    by_contra hgt
    have hlt : Real.pi / 2 < Real.arccos (10 / 13) := not_le.mp hgt
    have hmono := Real.strictAntiOn_cos
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨harc_nn, Real.arccos_le_pi _⟩ hlt
    rw [Real.cos_pi_div_two, Real.cos_arccos (by norm_num) (by norm_num)] at hmono
    linarith
  have hxstar_lo : (1 / 2 : ℝ) ≤ xstar := by
    dsimp only [xstar]
    have hdiv : Real.arccos (10 / 13) / Real.pi ≤ 1 / 2 := by
      rw [div_le_iff₀ hpi]
      linarith
    linarith
  have hxstar_hi : xstar ≤ 1 := by
    dsimp only [xstar]
    have hdiv : 0 ≤ Real.arccos (10 / 13) / Real.pi := div_nonneg harc_nn hpi.le
    linarith
  have hpi_xstar : Real.pi * xstar = Real.pi - Real.arccos (10 / 13) := by
    dsimp only [xstar]
    field_simp [hpi.ne']
  have hcos_xstar : Real.cos (Real.pi * xstar) = -(10 / 13 : ℝ) := by
    rw [hpi_xstar, Real.cos_pi_sub, Real.cos_arccos (by norm_num) (by norm_num)]
  have hF_xstar : F xstar = krzyzBoundExact := by
    unfold F krzyzBoundExact
    have hsin_xstar : Real.sin (Real.pi * xstar) = Real.sqrt 69 / 13 := by
      rw [hpi_xstar, Real.sin_pi_sub, Real.sin_arccos]
      have hnum : (1 : ℝ) - (10 / 13) ^ 2 = 69 / 13 ^ 2 := by norm_num
      rw [hnum, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hsin_xstar]
    dsimp only [xstar]
    field_simp [hpi.ne']
  rw [← hF_xstar]
  change F x ≤ F xstar
  rcases le_or_gt x xstar with hle | hgt
  · have hmono : MonotoneOn F (Set.Icc (1 / 2 : ℝ) xstar) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun u _ => (hdF u).continuousAt.continuousWithinAt)
        (fun u _ => (hdF u).hasDerivWithinAt)
        (fun u hu => by
          have huIcc : u ∈ Set.Icc (1 / 2 : ℝ) xstar := interior_subset hu
          have hcos : Real.cos (Real.pi * xstar) ≤ Real.cos (Real.pi * u) :=
            Real.strictAntiOn_cos.antitoneOn
              ⟨by nlinarith [huIcc.1], by nlinarith [huIcc.2, hxstar_hi]⟩
              ⟨by nlinarith [hxstar_lo], by nlinarith [hxstar_hi]⟩
              (by nlinarith [huIcc.2])
          linarith [hcos, hcos_xstar])
    exact hmono ⟨hx_lo, hle⟩ ⟨hxstar_lo, le_rfl⟩ hle
  · have hmono_neg : MonotoneOn (fun u => -F u) (Set.Icc xstar 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun u _ => (hdF u).neg.continuousAt.continuousWithinAt)
        (fun u _ => (hdF u).neg.hasDerivWithinAt)
        (fun u hu => by
          have huIcc : u ∈ Set.Icc xstar 1 := interior_subset hu
          have hcos : Real.cos (Real.pi * u) ≤ Real.cos (Real.pi * xstar) :=
            Real.strictAntiOn_cos.antitoneOn
              ⟨by nlinarith [hxstar_lo], by nlinarith [hxstar_hi]⟩
              ⟨by nlinarith [hxstar_lo, huIcc.1], by nlinarith [huIcc.2]⟩
              (by nlinarith [huIcc.1])
          linarith [hcos, hcos_xstar])
    have hneg := hmono_neg ⟨le_rfl, hxstar_hi⟩ ⟨hgt.le, hx_hi⟩ hgt.le
    linarith

/-- Uniform all-`n` oscillatory cosine-integral upper bound for any `N`-atomic singular inner
configuration (`1 ≤ n`, `N ≤ n`). -/
theorem atomic_cos_integral_le_exact
    (cfg : AtomicConfig) (n : ℕ) (hn : 1 ≤ n) (hN : cfg.N ≤ n) (θ₀ : ℝ) :
    (1 / (2 * Real.pi)) *
      ∫ θ in cfg.firstAngle..(cfg.firstAngle + 2 * Real.pi),
        Real.cos (atomicPhase cfg θ - (n : ℝ) * θ - θ₀) ≤ krzyzBoundExact := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set J := Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi)
  let g : ℝ → ℝ := fun θ => atomicPhase cfg θ - (n : ℝ) * θ - θ₀
  let sublevelSet : Set ℝ := {θ ∈ J | atomicSlope cfg θ < (n : ℝ)}
  let superlevelSet : Set ℝ := {θ ∈ J | (n : ℝ) < atomicSlope cfg θ}
  have hcos_meas : Measurable (fun θ => Real.cos (g θ)) :=
    Real.continuous_cos.measurable.comp
      (((atomicPhase_measurable cfg).sub (measurable_const.mul measurable_id)).sub measurable_const)
  have hcos_int : IntegrableOn (fun θ => Real.cos (g θ)) J volume := by
    refine (integrableOn_const measure_Ioo_lt_top.ne (C := (1 : ℝ))).mono'
      hcos_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun θ => ?_
    exact Real.abs_cos_le_one (g θ)
  have h1mcos_int : IntegrableOn (fun θ => 1 - Real.cos (g θ)) J volume :=
    (integrableOn_const measure_Ioo_lt_top.ne).sub hcos_int
  have hvolJ : ∫ _ in J, (1 : ℝ) = 2 * Real.pi := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def,
      Real.volume_Ioo, add_sub_cancel_left, ENNReal.toReal_ofReal (by linarith)]
  have hcos_eq :
      (1 / (2 * Real.pi)) *
          ∫ θ in cfg.firstAngle..(cfg.firstAngle + 2 * Real.pi), Real.cos (g θ) =
        1 - (1 / (2 * Real.pi)) * ∫ θ in J, (1 - Real.cos (g θ)) := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      MeasureTheory.integral_sub (integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne) hcos_int,
      hvolJ]
    field_simp [hpi.ne']
    ring
  rw [hcos_eq]
  have hdisj : Disjoint sublevelSet superlevelSet := by
    rw [Set.disjoint_left]
    intro θ hsub_mem hsup_mem
    linarith [hsub_mem.2, hsup_mem.2]
  have hsup_m : MeasurableSet superlevelSet :=
    measurableSet_Ioo.inter (measurableSet_lt measurable_const (atomicSlope_measurable cfg))
  have hsub_union : sublevelSet ∪ superlevelSet ⊆ J := by
    rintro θ (h | h) <;> exact h.1
  have hsplit_le :
      (1 / (2 * Real.pi)) * (∫ θ in sublevelSet, (1 - Real.cos (g θ))) +
          (1 / (2 * Real.pi)) * (∫ θ in superlevelSet, (1 - Real.cos (g θ))) ≤
        (1 / (2 * Real.pi)) * ∫ θ in J, (1 - Real.cos (g θ)) := by
    rw [← mul_add, ← MeasureTheory.setIntegral_union hdisj hsup_m
      (h1mcos_int.mono_set (fun _ h => h.1)) (h1mcos_int.mono_set (fun _ h => h.1))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact MeasureTheory.setIntegral_mono_set h1mcos_int
      (Filter.Eventually.of_forall fun θ => sub_nonneg.mpr (Real.cos_le_one _))
      (Filter.Eventually.of_forall hsub_union)
  set x : ℝ := slopeCumul cfg n 1
  obtain ⟨hx_nn, hx_le_one⟩ := slopeCumul_mem_Icc cfg n
  have hsub := sublevelLoss_bound cfg n hn hN θ₀
  by_cases hxhalf : x ≤ 1 / 2
  · have hpi_le : Real.pi ≤ 2 * Real.pi * (1 - x) := by nlinarith [Real.pi_pos]
    have hsub_simp : oscH (2 * Real.pi * (1 - x)) / (2 * Real.pi) = 1 - x - 1 / Real.pi := by
      rw [oscH_eq_sub_two hpi_le]
      field_simp [hpi.ne']
    rw [hsub_simp] at hsub
    have hsup_nn : 0 ≤ (1 / (2 * Real.pi)) * ∫ θ in superlevelSet, (1 - Real.cos (g θ)) :=
      mul_nonneg (by positivity)
        (MeasureTheory.setIntegral_nonneg hsup_m fun θ _ => sub_nonneg.mpr (Real.cos_le_one _))
    have hhalf := half_add_inv_pi_le_krzyzBoundExact
    linarith
  · have hx_ge : (1 / 2 : ℝ) ≤ x := le_of_not_ge hxhalf
    have hle_pi : 2 * Real.pi * (1 - x) ≤ Real.pi := by nlinarith [Real.pi_pos]
    have hsub_simp :
        oscH (2 * Real.pi * (1 - x)) / (2 * Real.pi) =
          1 - x - Real.sin (Real.pi * x) / Real.pi := by
      rw [oscH_eq_sub_two_sin hle_pi]
      have harg : 2 * Real.pi * (1 - x) / 2 = Real.pi - Real.pi * x := by ring
      rw [harg, Real.sin_pi_sub]
      field_simp [hpi.ne']
    rw [hsub_simp] at hsub
    have hsup := superlevelLoss_bound cfg n hn hN θ₀ hx_ge
    have hmax := exact_max_bound hx_ge hx_le_one
    linarith

end KrzyzUniformBound
