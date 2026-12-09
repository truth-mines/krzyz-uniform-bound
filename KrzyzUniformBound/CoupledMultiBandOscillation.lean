module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import KrzyzUniformBound.Defs
public import KrzyzUniformBound.OscillatoryBounds
public import KrzyzUniformBound.SlopeDistribution

/-!
# Coupled Crossing-Point and Multi-Band Slope-Layer Oscillation Bounds

This module sharpens the uniform all-`n` oscillatory cosine-integral bound for atomic singular
inner configurations by combining two analytic mechanisms on each inter-atom interval
`atomOpen cfg j = (t_j, t_{j+1})`:

1. **Inner-crossing phase coupling on the base band `(0, M₀)`**: on each `atomOpen cfg j`, the
   level crossings `a_j < c_{L,j} ≤ c_{R,j} < b_j` of `atomicSlope cfg = n` split the superlevel
   arc into `K_{L,j} = (a_j, c_{L,j})` and `K_{R,j} = (c_{R,j}, b_j)`. Integrating by parts on
   `t ∈ (0, M₀)` while keeping the inner endpoint sines `sin g(c_{L,j})` and `-sin g(c_{R,j})`
   explicit cancels them into `sin g(c_{L,j}) - sin g(c_{R,j}) ≤ oscPsi(Δ_{sub,j})`, cutting the
   base-band boundary penalty in half (from `4 M₀` to `2 M₀` per atom interval) and coupling
   directly with the sublevel interval `(c_{L,j}, c_{R,j})`.
2. **Multi-band Fubini decomposition and convexity subgradient reduction on `(M₀, M₁), …,
   (M_{K-1}, M_K)`**: decomposing `min(1, M_K g') = min(1, M₀ g') + ∑_{k=1}^K (min(1, M_k g') -
   min(1, M_{k-1} g'))` applies integral and finite `oscH`-Jensen bounds on `K` higher slope
   layers, and an Abel-summation subgradient inequality reduces the resulting `(K + 1)`-variable
   convex program directly to the extremal square-root profile `I(s_k²) ≥ s_k I(1)`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace KrzyzUniformBound

/-! ### Multi-band cutoff schedule and concave profile -/

/-- Dimensionless truncation weight `τ(s) = 1 / (s² - 1)` corresponding to slope ratio `γ = s²`. -/
noncomputable def coupledBandTau (s : ℝ) : ℝ :=
  1 / (s ^ 2 - 1)

/-- Normalized layer phase frequency `c(s_{k-1}, s_k) = (s_{k-1} - 1)(s_k - 1) / (s_{k-1} + s_k)`
along the extremal square-root cumulative slope ray `I(s²) = s x`. -/
noncomputable def coupledBandFreq (sPrev sCurr : ℝ) : ℝ :=
  (sPrev - 1) * (sCurr - 1) / (sPrev + sCurr)

/-- A strictly decreasing sequence of `K + 1` slope-ratio cutoffs `s₀ > s₁ > … > s_K > 1`
whose extremal layer frequencies lie in `(0, 1]` (so every layer phase `π c_k x` stays in `[0, π]`
for all `x ∈ [0, 1]`). -/
structure ValidBandSchedule (K : ℕ) where
  s : Fin (K + 1) → ℝ
  hanti : StrictAnti s
  hlast : 1 < s (Fin.last K)
  hfreq_le : ∀ k : Fin K, coupledBandFreq (s k.castSucc) (s k.succ) ≤ 1

/-- Explicit concave upper-bound profile `F_K(x)` produced by coupled inner-crossing cancellation
on band `0` together with `K` higher `oscH` Fubini bands. -/
noncomputable def coupledMultiBandProfile {K : ℕ} (s : Fin (K + 1) → ℝ) (x : ℝ) : ℝ :=
  let sLast := s (Fin.last K)
  let τ₀ := coupledBandTau (s 0)
  (sLast / (sLast + 1)) * x + τ₀ / Real.pi +
    ((1 + τ₀) / Real.pi) * Real.sin (Real.pi * x) +
    ∑ k : Fin K,
      (2 * (coupledBandTau (s k.succ) - coupledBandTau (s k.castSucc)) / Real.pi) *
        Real.sin ((coupledBandFreq (s k.castSucc) (s k.succ) / 2) * Real.pi * x)

/-- Formal `x`-derivative `F_K'(x)` of `coupledMultiBandProfile s`. -/
noncomputable def coupledMultiBandProfileDeriv {K : ℕ} (s : Fin (K + 1) → ℝ) (x : ℝ) : ℝ :=
  let sLast := s (Fin.last K)
  let τ₀ := coupledBandTau (s 0)
  (sLast / (sLast + 1)) + (1 + τ₀) * Real.cos (Real.pi * x) +
    ∑ k : Fin K,
      (coupledBandTau (s k.succ) - coupledBandTau (s k.castSucc)) *
        coupledBandFreq (s k.castSucc) (s k.succ) *
        Real.cos ((coupledBandFreq (s k.castSucc) (s k.succ) / 2) * Real.pi * x)

lemma ValidBandSchedule.one_lt {K : ℕ} (sched : ValidBandSchedule K) (k : Fin (K + 1)) :
    1 < sched.s k := by
  rcases eq_or_lt_of_le (Fin.le_last k) with rfl | hlt
  · exact sched.hlast
  · exact lt_trans sched.hlast (sched.hanti hlt)

lemma coupledBandTau_pos {s : ℝ} (hs : 1 < s) : 0 < coupledBandTau s := by
  unfold coupledBandTau
  have hsq : 1 < s ^ 2 := by nlinarith
  positivity

lemma coupledBandTau_lt_of_gt {s₁ s₂ : ℝ} (hs₂ : 1 < s₂) (hgt : s₂ < s₁) :
    coupledBandTau s₁ < coupledBandTau s₂ := by
  unfold coupledBandTau
  have h1 : 0 < s₂ ^ 2 - 1 := by nlinarith
  have h2 : s₂ ^ 2 - 1 < s₁ ^ 2 - 1 := by nlinarith
  exact one_div_lt_one_div_of_lt h1 h2

lemma coupledBandFreq_pos {s₁ s₂ : ℝ} (hs₁ : 1 < s₁) (hs₂ : 1 < s₂) :
    0 < coupledBandFreq s₁ s₂ := by
  unfold coupledBandFreq
  have hnum : 0 < (s₁ - 1) * (s₂ - 1) := mul_pos (by linarith) (by linarith)
  have hden : 0 < s₁ + s₂ := by linarith
  exact div_pos hnum hden

lemma coupledBandFreq_lt_of_chain {a b c : ℝ} (hc : 1 < c) (hbc : c < b) (hab : b < a) :
    coupledBandFreq b c < coupledBandFreq a b := by
  unfold coupledBandFreq
  have hden₁ : 0 < b + c := by linarith
  have hden₂ : 0 < a + b := by linarith
  rw [div_lt_div_iff₀ hden₁ hden₂]
  have hpos : 0 < (b - 1) * (a - c) * (b + 1) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith [show (a - 1) * (b - 1) * (b + c) - (b - 1) * (c - 1) * (a + b) =
      (b - 1) * (a - c) * (b + 1) by ring]

/-- Concavity tangent-line upper bound for `Real.sin` on `[0, π]`. -/
lemma sin_le_tangent_Icc {θ θ₀ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) (hθ₀ : θ₀ ∈ Set.Icc (0 : ℝ) Real.pi) :
    Real.sin θ ≤ Real.sin θ₀ + Real.cos θ₀ * (θ - θ₀) := by
  let f : ℝ → ℝ := fun u => Real.sin θ₀ + Real.cos θ₀ * (u - θ₀) - Real.sin u
  have hdf : ∀ u : ℝ, HasDerivAt f (Real.cos θ₀ - Real.cos u) u := by
    intro u
    have hlin : HasDerivAt (fun t : ℝ => Real.sin θ₀ + Real.cos θ₀ * (t - θ₀)) (Real.cos θ₀) u := by
      have hsub : HasDerivAt (fun t : ℝ => t - θ₀) 1 u := (hasDerivAt_id u).sub_const θ₀
      have hmul : HasDerivAt (fun t : ℝ => Real.cos θ₀ * (t - θ₀)) (Real.cos θ₀ * 1) u :=
        hsub.const_mul (Real.cos θ₀)
      simpa using hmul.const_add (Real.sin θ₀)
    exact hlin.sub (Real.hasDerivAt_sin u)
  rcases le_or_gt θ θ₀ with hle | hgt
  · have hanti : AntitoneOn f (Set.Icc θ θ₀) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc θ θ₀)
        (fun u _ => (hdf u).continuousAt.continuousWithinAt)
        (fun u _ => (hdf u).hasDerivWithinAt)
        (fun u hu => by
          have huIcc : u ∈ Set.Icc θ θ₀ := interior_subset hu
          have hcos : Real.cos θ₀ ≤ Real.cos u :=
            Real.strictAntiOn_cos.antitoneOn ⟨hθ.1.trans huIcc.1, huIcc.2.trans hθ₀.2⟩ hθ₀ huIcc.2
          linarith)
    have h0 : f θ₀ ≤ f θ := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    dsimp only [f] at h0
    linarith
  · have hmono : MonotoneOn f (Set.Icc θ₀ θ) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc θ₀ θ)
        (fun u _ => (hdf u).continuousAt.continuousWithinAt)
        (fun u _ => (hdf u).hasDerivWithinAt)
        (fun u hu => by
          have huIcc : u ∈ Set.Icc θ₀ θ := interior_subset hu
          have hcos : Real.cos u ≤ Real.cos θ₀ :=
            Real.strictAntiOn_cos.antitoneOn hθ₀ ⟨hθ₀.1.trans huIcc.1, huIcc.2.trans hθ.2⟩ huIcc.1
          linarith)
    have h0 : f θ₀ ≤ f θ := hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le
    dsimp only [f] at h0
    linarith

/-- Because every sine term in `coupledMultiBandProfile` has argument in `[0, π]` and positive
weight on `[0, 1]`, `coupledMultiBandProfile` is bounded above on `[0, 1]` by any tangent line. -/
theorem coupledMultiBandProfile_le_tangent {K : ℕ} (sched : ValidBandSchedule K)
    {x x₀ : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) :
    coupledMultiBandProfile sched.s x ≤
      coupledMultiBandProfile sched.s x₀ + coupledMultiBandProfileDeriv sched.s x₀ * (x - x₀) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs0 : 1 < sched.s 0 := sched.one_lt 0
  have hτ₀ : 0 < coupledBandTau (sched.s 0) := coupledBandTau_pos hs0
  have hsin0 :
      ((1 + coupledBandTau (sched.s 0)) / Real.pi) * Real.sin (Real.pi * x) ≤
        ((1 + coupledBandTau (sched.s 0)) / Real.pi) * Real.sin (Real.pi * x₀) +
          (1 + coupledBandTau (sched.s 0)) * Real.cos (Real.pi * x₀) * (x - x₀) := by
    have htan := sin_le_tangent_Icc
      (θ := Real.pi * x) (θ₀ := Real.pi * x₀)
      ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
      ⟨by nlinarith [hx₀.1], by nlinarith [hx₀.2]⟩
    have hmul := mul_le_mul_of_nonneg_left htan
      (by positivity : 0 ≤ (1 + coupledBandTau (sched.s 0)) / Real.pi)
    have hrhs :
        ((1 + coupledBandTau (sched.s 0)) / Real.pi) *
            (Real.sin (Real.pi * x₀) + Real.cos (Real.pi * x₀) * (Real.pi * x - Real.pi * x₀)) =
          ((1 + coupledBandTau (sched.s 0)) / Real.pi) * Real.sin (Real.pi * x₀) +
            (1 + coupledBandTau (sched.s 0)) * Real.cos (Real.pi * x₀) * (x - x₀) := by
      field_simp [hpi.ne']
    linarith
  have hsum :
      (∑ k : Fin K,
        (2 * (coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)) / Real.pi) *
          Real.sin ((coupledBandFreq (sched.s k.castSucc) (sched.s k.succ) / 2) * Real.pi * x)) ≤
      (∑ k : Fin K,
        (2 * (coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)) / Real.pi) *
          Real.sin ((coupledBandFreq (sched.s k.castSucc) (sched.s k.succ) / 2) * Real.pi * x₀)) +
      (∑ k : Fin K,
        (coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)) *
          coupledBandFreq (sched.s k.castSucc) (sched.s k.succ) *
          Real.cos ((coupledBandFreq (sched.s k.castSucc) (sched.s k.succ) / 2) * Real.pi * x₀)) *
        (x - x₀) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    set ck := coupledBandFreq (sched.s k.castSucc) (sched.s k.succ)
    set dτ := coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)
    have hck_pos : 0 < ck :=
      coupledBandFreq_pos (sched.one_lt k.castSucc) (sched.one_lt k.succ)
    have hck_le : ck ≤ 1 := sched.hfreq_le k
    have hdτ_pos : 0 < dτ := by
      dsimp only [dτ]
      have hlt : coupledBandTau (sched.s k.castSucc) < coupledBandTau (sched.s k.succ) :=
        coupledBandTau_lt_of_gt (sched.one_lt k.succ) (sched.hanti k.castSucc_lt_succ)
      linarith
    have hθ_nn : 0 ≤ (ck / 2) * Real.pi * x :=
      mul_nonneg (mul_nonneg (by linarith) hpi.le) hx.1
    have hθ_le : (ck / 2) * Real.pi * x ≤ Real.pi := by
      have h1 : (ck / 2) * Real.pi ≤ Real.pi := by nlinarith
      calc (ck / 2) * Real.pi * x ≤ (ck / 2) * Real.pi * 1 :=
            mul_le_mul_of_nonneg_left hx.2 (mul_nonneg (by linarith) hpi.le)
        _ ≤ Real.pi := by linarith
    have hθ₀_nn : 0 ≤ (ck / 2) * Real.pi * x₀ :=
      mul_nonneg (mul_nonneg (by linarith) hpi.le) hx₀.1
    have hθ₀_le : (ck / 2) * Real.pi * x₀ ≤ Real.pi := by
      have h1 : (ck / 2) * Real.pi ≤ Real.pi := by nlinarith
      calc (ck / 2) * Real.pi * x₀ ≤ (ck / 2) * Real.pi * 1 :=
            mul_le_mul_of_nonneg_left hx₀.2 (mul_nonneg (by linarith) hpi.le)
        _ ≤ Real.pi := by linarith
    have htan := sin_le_tangent_Icc
      (θ := (ck / 2) * Real.pi * x) (θ₀ := (ck / 2) * Real.pi * x₀)
      ⟨hθ_nn, hθ_le⟩ ⟨hθ₀_nn, hθ₀_le⟩
    have hmul := mul_le_mul_of_nonneg_left htan (by positivity : 0 ≤ 2 * dτ / Real.pi)
    have hrhs :
        (2 * dτ / Real.pi) *
            (Real.sin ((ck / 2) * Real.pi * x₀) +
              Real.cos ((ck / 2) * Real.pi * x₀) * ((ck / 2) * Real.pi * x - (ck / 2) * Real.pi * x₀)) =
          (2 * dτ / Real.pi) * Real.sin ((ck / 2) * Real.pi * x₀) +
            dτ * ck * Real.cos ((ck / 2) * Real.pi * x₀) * (x - x₀) := by
      field_simp [hpi.ne']
    linarith
  unfold coupledMultiBandProfile coupledMultiBandProfileDeriv
  dsimp only
  linarith

/-- Convexity subgradient lower bound for `oscH` at any basepoint `Δ₀ ∈ [0, π]` and any `Δ ≥ 0`. -/
lemma oscH_subgradient_of_le_pi {Δ Δ₀ : ℝ}
    (hΔ : 0 ≤ Δ) (hΔ₀_nn : 0 ≤ Δ₀) (hΔ₀_le : Δ₀ ≤ Real.pi) :
    oscH Δ₀ + (1 - Real.cos (Δ₀ / 2)) * (Δ - Δ₀) ≤ oscH Δ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h0_eq : oscH Δ₀ = Δ₀ - 2 * Real.sin (Δ₀ / 2) := oscH_eq_sub_two_sin hΔ₀_le
  rcases le_or_gt Δ Real.pi with hle | hgt
  · rw [h0_eq, oscH_eq_sub_two_sin hle]
    have htan := sin_le_tangent_Icc
      (θ := Δ / 2) (θ₀ := Δ₀ / 2)
      ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩
    linarith
  · rw [h0_eq, oscH_eq_sub_two hgt.le]
    have htan_pi := sin_le_tangent_Icc
      (θ := Real.pi / 2) (θ₀ := Δ₀ / 2)
      ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩
    rw [Real.sin_pi_div_two] at htan_pi
    have hcos_nn : 0 ≤ Real.cos (Δ₀ / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    nlinarith

/-- Finite Abel-summation positivity: if `d k ≥ 0` for all `k` and `1 ≥ α₀ ≥ α₁ ≥ … ≥ α_{K-1} ≥ 0`,
then `d 0 + ∑_{k=0}^{K-1} α_k (d_{k+1} - d_k) ≥ 0`. -/
lemma abel_diff_nonneg :
    ∀ (K : ℕ) (d : Fin (K + 1) → ℝ) (α : Fin K → ℝ),
      (∀ k, 0 ≤ d k) →
      (∀ k, 0 ≤ α k ∧ α k ≤ 1) →
      Antitone α →
      0 ≤ d 0 + ∑ k : Fin K, α k * (d k.succ - d k.castSucc)
  | 0, d, _, hd, _, _ => by simpa using hd 0
  | K + 1, d, α, hd, hα, hanti => by
      rw [Fin.sum_univ_succ]
      rcases eq_or_lt_of_le (hα 0).1 with hzero | hpos
      · have hall : ∀ j : Fin K, α j.succ = 0 := fun j =>
          le_antisymm ((hanti (Fin.zero_le j.succ)).trans hzero.symm.le) (hα j.succ).1
        have hsum0 : (∑ j : Fin K, α j.succ * (d j.succ.succ - d j.succ.castSucc)) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [hall j]
        rw [← hzero, hsum0]
        linarith [hd 0]
      · let d' : Fin (K + 1) → ℝ := fun j => d j.succ
        let α' : Fin K → ℝ := fun j => α j.succ / α 0
        have hd' : ∀ j, 0 ≤ d' j := fun j => hd j.succ
        have hα' : ∀ j, 0 ≤ α' j ∧ α' j ≤ 1 := fun j =>
          ⟨div_nonneg (hα j.succ).1 hpos.le,
           (div_le_one hpos).mpr (hanti (Fin.zero_le j.succ))⟩
        have hanti' : Antitone α' := fun i j hij =>
          div_le_div_of_nonneg_right (hanti (Fin.succ_le_succ_iff.mpr hij)) hpos.le
        have hih := abel_diff_nonneg K d' α' hd' hα' hanti'
        have hmul := mul_nonneg hpos.le hih
        have hscale :
            α 0 * (d' 0 + ∑ j : Fin K, α' j * (d' j.succ - d' j.castSucc)) =
              α 0 * d 1 + ∑ j : Fin K, α j.succ * (d j.succ.succ - d j.succ.castSucc) := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [d', α']
          have hcast : j.castSucc.succ = j.succ.castSucc := by
            ext; simp
          rw [hcast, ← mul_assoc, mul_div_cancel₀ _ hpos.ne']
        rw [hscale] at hmul
        have hlead : 0 ≤ (1 - α 0) * d 0 := mul_nonneg (sub_nonneg.mpr (hα 0).2) (hd 0)
        have hident :
            d 0 + (α 0 * (d (Fin.succ 0) - d (Fin.castSucc 0)) +
                ∑ i : Fin K, α i.succ * (d i.succ.succ - d i.succ.castSucc)) =
              (1 - α 0) * d 0 +
                (α 0 * d 1 + ∑ j : Fin K, α j.succ * (d j.succ.succ - d j.succ.castSucc)) := by
          have h01 : (Fin.succ (0 : Fin (K + 1))) = (1 : Fin (K + 2)) := rfl
          have h00 : (Fin.castSucc (0 : Fin (K + 1))) = (0 : Fin (K + 2)) := rfl
          rw [h01, h00]
          ring
        linarith

private lemma coupledBandFreq_mono {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 1 < a₁) (hb₁ : 1 < b₁) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    coupledBandFreq a₁ b₁ ≤ coupledBandFreq a₂ b₂ := by
  have hstep1 : coupledBandFreq a₁ b₁ ≤ coupledBandFreq a₂ b₁ := by
    unfold coupledBandFreq
    have hd1 : 0 < a₁ + b₁ := by linarith
    have hd2 : 0 < a₂ + b₁ := by linarith
    rw [div_le_div_iff₀ hd1 hd2]
    have hnn : 0 ≤ (a₂ - a₁) * (b₁ - 1) * (b₁ + 1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith [show (a₂ - 1) * (b₁ - 1) * (a₁ + b₁) - (a₁ - 1) * (b₁ - 1) * (a₂ + b₁) =
        (a₂ - a₁) * (b₁ - 1) * (b₁ + 1) by ring]
  have hstep2 : coupledBandFreq a₂ b₁ ≤ coupledBandFreq a₂ b₂ := by
    unfold coupledBandFreq
    have hd1 : 0 < a₂ + b₁ := by linarith
    have hd2 : 0 < a₂ + b₂ := by linarith
    rw [div_le_div_iff₀ hd1 hd2]
    have hnn : 0 ≤ (b₂ - b₁) * (a₂ - 1) * (a₂ + 1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith [show (a₂ - 1) * (b₂ - 1) * (a₂ + b₁) - (a₂ - 1) * (b₁ - 1) * (a₂ + b₂) =
        (b₂ - b₁) * (a₂ - 1) * (a₂ + 1) by ring]
  exact hstep1.trans hstep2

private lemma fin_sum_succ_sub_castSucc :
    ∀ (K : ℕ) (f : Fin (K + 1) → ℝ),
      (∑ k : Fin K, f k.succ) - (∑ k : Fin K, f k.castSucc) = f (Fin.last K) - f 0
  | 0, _ => by simp
  | K + 1, f => by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hcast : (∑ i : Fin K, f i.castSucc.succ) = ∑ i : Fin K, f i.succ.castSucc :=
        Finset.sum_congr rfl fun i _ => congrArg f (by ext; simp)
      rw [hcast]
      have hih := fin_sum_succ_sub_castSucc K (fun j => f j.castSucc)
      have hlast : f (Fin.last K).succ = f (Fin.last (K + 1)) := rfl
      have hzero : f (Fin.castSucc (0 : Fin (K + 1))) = f 0 := rfl
      linarith

/-- Convexity subgradient + Abel-summation reduction of the `(K + 1)`-band superlevel objective
to the extremal square-root ray `u_k^* = x / (s_k + 1)`. -/
lemma multiband_abel_ray_bound {K : ℕ} (sched : ValidBandSchedule K)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (u : Fin (K + 1) → ℝ)
    (hu_ge : ∀ k : Fin (K + 1), x / (sched.s k + 1) ≤ u k)
    (hu_mono : ∀ k : Fin K, u k.castSucc ≤ u k.succ) :
    x / (sched.s (Fin.last K) + 1) -
      (∑ k : Fin K,
        (2 * (coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)) / Real.pi) *
          Real.sin ((coupledBandFreq (sched.s k.castSucc) (sched.s k.succ) / 2) * Real.pi * x)) ≤
      u 0 +
        ∑ k : Fin K,
          ((coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)) / Real.pi) *
            oscH (Real.pi * ((u k.succ - u k.castSucc) /
              (coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let uStar : Fin (K + 1) → ℝ := fun k => x / (sched.s k + 1)
  let d : Fin (K + 1) → ℝ := fun k => u k - uStar k
  let α : Fin K → ℝ := fun k =>
    1 - Real.cos ((coupledBandFreq (sched.s k.castSucc) (sched.s k.succ) / 2) * Real.pi * x)
  have hd_nn : ∀ k : Fin (K + 1), 0 ≤ d k := fun k => sub_nonneg.mpr (hu_ge k)
  have hα_bounds : ∀ k : Fin K, 0 ≤ α k ∧ α k ≤ 1 := by
    intro k
    set ck := coupledBandFreq (sched.s k.castSucc) (sched.s k.succ)
    have hck_pos : 0 < ck :=
      coupledBandFreq_pos (sched.one_lt k.castSucc) (sched.one_lt k.succ)
    have hck_le : ck ≤ 1 := sched.hfreq_le k
    have harg_nn : 0 ≤ (ck / 2) * Real.pi * x :=
      mul_nonneg (mul_nonneg (by linarith) hpi.le) hx.1
    have harg_le : (ck / 2) * Real.pi * x ≤ Real.pi / 2 := by
      have h1 : (ck / 2) * Real.pi ≤ Real.pi / 2 := by nlinarith
      calc (ck / 2) * Real.pi * x ≤ (ck / 2) * Real.pi * 1 :=
            mul_le_mul_of_nonneg_left hx.2 (mul_nonneg (by linarith) hpi.le)
        _ ≤ Real.pi / 2 := by linarith
    have hcos_nn : 0 ≤ Real.cos ((ck / 2) * Real.pi * x) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, harg_le⟩
    have hcos_le : Real.cos ((ck / 2) * Real.pi * x) ≤ 1 := Real.cos_le_one _
    exact ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
  have hα_anti : Antitone α := by
    intro i j hij
    set ci := coupledBandFreq (sched.s i.castSucc) (sched.s i.succ)
    set cj := coupledBandFreq (sched.s j.castSucc) (sched.s j.succ)
    have hci_pos : 0 < ci := coupledBandFreq_pos (sched.one_lt i.castSucc) (sched.one_lt i.succ)
    have hcj_pos : 0 < cj := coupledBandFreq_pos (sched.one_lt j.castSucc) (sched.one_lt j.succ)
    have hci_le : ci ≤ 1 := sched.hfreq_le i
    have hcj_le_ci : cj ≤ ci :=
      coupledBandFreq_mono (sched.one_lt j.castSucc) (sched.one_lt j.succ)
        (sched.hanti.antitone (Fin.castSucc_le_castSucc_iff.mpr hij))
        (sched.hanti.antitone (Fin.succ_le_succ_iff.mpr hij))
    have hθj_nn : 0 ≤ (cj / 2) * Real.pi * x :=
      mul_nonneg (mul_nonneg (by linarith) hpi.le) hx.1
    have hθi_le : (ci / 2) * Real.pi * x ≤ Real.pi := by
      have h1 : (ci / 2) * Real.pi ≤ Real.pi := by nlinarith
      calc (ci / 2) * Real.pi * x ≤ (ci / 2) * Real.pi * 1 :=
            mul_le_mul_of_nonneg_left hx.2 (mul_nonneg (by linarith) hpi.le)
        _ ≤ Real.pi := by linarith
    have hθ_le : (cj / 2) * Real.pi * x ≤ (ci / 2) * Real.pi * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hpi.le) hx.1
    have hcos : Real.cos ((ci / 2) * Real.pi * x) ≤ Real.cos ((cj / 2) * Real.pi * x) :=
      Real.strictAntiOn_cos.antitoneOn ⟨hθj_nn, hθ_le.trans hθi_le⟩ ⟨hθj_nn.trans hθ_le, hθi_le⟩ hθ_le
    dsimp only [α]
    linarith
  have habel := abel_diff_nonneg K d α hd_nn hα_bounds hα_anti
  have hterm : ∀ k : Fin K,
      (uStar k.succ - uStar k.castSucc) -
          (2 * (coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)) / Real.pi) *
            Real.sin ((coupledBandFreq (sched.s k.castSucc) (sched.s k.succ) / 2) * Real.pi * x) +
          α k * (d k.succ - d k.castSucc) ≤
        ((coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)) / Real.pi) *
          oscH (Real.pi * ((u k.succ - u k.castSucc) /
            (coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)))) := by
    intro k
    set s₁ := sched.s k.castSucc
    set s₂ := sched.s k.succ
    have hs₂ : 1 < s₂ := sched.one_lt k.succ
    have hs₁ : s₂ < s₁ := sched.hanti k.castSucc_lt_succ
    set dτ := coupledBandTau s₂ - coupledBandTau s₁
    set ck := coupledBandFreq s₁ s₂
    have hdτ_pos : 0 < dτ := sub_pos.mpr (coupledBandTau_lt_of_gt hs₂ hs₁)
    have hck_pos : 0 < ck := coupledBandFreq_pos (lt_trans hs₂ hs₁) hs₂
    have hck_le : ck ≤ 1 := sched.hfreq_le k
    have huStar_diff : uStar k.succ - uStar k.castSucc = dτ * (ck * x) := by
      change x / (s₂ + 1) - x / (s₁ + 1) = dτ * (ck * x)
      dsimp only [dτ, ck, coupledBandTau, coupledBandFreq]
      have h1 : s₁ + 1 ≠ 0 := by linarith
      have h2 : s₂ + 1 ≠ 0 := by linarith
      have h3 : s₁ ^ 2 - 1 ≠ 0 := by nlinarith
      have h4 : s₂ ^ 2 - 1 ≠ 0 := by nlinarith
      have h5 : s₁ + s₂ ≠ 0 := by linarith
      field_simp [h1, h2, h3, h4, h5]
      ring
    have hΔ_nn : 0 ≤ Real.pi * ((u k.succ - u k.castSucc) / dτ) :=
      mul_nonneg hpi.le (div_nonneg (sub_nonneg.mpr (hu_mono k)) hdτ_pos.le)
    have hΔ₀_nn : 0 ≤ Real.pi * (ck * x) :=
      mul_nonneg hpi.le (mul_nonneg hck_pos.le hx.1)
    have hΔ₀_le : Real.pi * (ck * x) ≤ Real.pi := by
      have hcx : ck * x ≤ 1 := by nlinarith [hx.1, hx.2, hck_pos, hck_le]
      nlinarith
    have hsub := oscH_subgradient_of_le_pi hΔ_nn hΔ₀_nn hΔ₀_le
    have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ dτ / Real.pi)
    rw [oscH_eq_sub_two_sin hΔ₀_le] at hmul
    have hhalf : (Real.pi * (ck * x)) / 2 = (ck / 2) * Real.pi * x := by ring
    rw [hhalf] at hmul
    have hlhs_eq :
        (dτ / Real.pi) *
            (Real.pi * (ck * x) - 2 * Real.sin ((ck / 2) * Real.pi * x) +
              (1 - Real.cos ((ck / 2) * Real.pi * x)) *
                (Real.pi * ((u k.succ - u k.castSucc) / dτ) - Real.pi * (ck * x))) =
          dτ * (ck * x) - (2 * dτ / Real.pi) * Real.sin ((ck / 2) * Real.pi * x) +
            α k * ((u k.succ - u k.castSucc) - dτ * (ck * x)) := by
      dsimp only [α]
      change (dτ / Real.pi) * _ = _ + (1 - Real.cos ((ck / 2) * Real.pi * x)) * _
      field_simp [hpi.ne', hdτ_pos.ne']
    rw [hlhs_eq, ← huStar_diff] at hmul
    have hd_diff : (u k.succ - u k.castSucc) - (uStar k.succ - uStar k.castSucc) =
        d k.succ - d k.castSucc := by dsimp only [d]; ring
    rw [hd_diff] at hmul
    exact hmul
  have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hterm k
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_le
  rw [fin_sum_succ_sub_castSucc K uStar] at hsum_le
  have hu0 : u 0 = uStar 0 + d 0 := by dsimp only [d]; ring
  linarith [habel, hsum_le, hu0]

/-! ### Weighted layer-cake oscillation bounds on compact and open intervals -/

private lemma slice_measure_mul_eq {A B u : ℝ} (hAB : A < B) (hu : 0 < u) :
    (max A (min B (1 / u)) - A) * u = min 1 (B * u) - min 1 (A * u) := by
  rcases le_or_gt (B * u) 1 with hBu | hBu
  · have hAu : A * u ≤ 1 := (mul_le_mul_of_nonneg_right hAB.le hu.le).trans hBu
    have hB_le : B ≤ 1 / u := (le_div_iff₀ hu).mpr hBu
    rw [min_eq_left hB_le, max_eq_right hAB.le, min_eq_right hBu, min_eq_right hAu]
    ring
  · have hlt_B : 1 / u < B := (div_lt_iff₀ hu).mpr hBu
    rcases le_or_gt (A * u) 1 with hAu | hAu
    · have hA_le : A ≤ 1 / u := (le_div_iff₀ hu).mpr hAu
      rw [min_eq_right hlt_B.le, max_eq_right hA_le, min_eq_left hBu.le, min_eq_right hAu]
      field_simp [hu.ne']
    · have hlt_A : 1 / u < A := (div_lt_iff₀ hu).mpr hAu
      rw [min_eq_right hlt_B.le, max_eq_left hlt_A.le, min_eq_left hBu.le, min_eq_left hAu.le]
      ring

private lemma osc_base_compact_antitone {α β M₀ : ℝ} {g g' : ℝ → ℝ}
    (hαβ : α < β) (hM₀ : 0 < M₀)
    (hdg : ∀ θ ∈ Set.Icc α β, HasDerivAt g (g' θ) θ)
    (hg'_cont : ContinuousOn g' (Set.Icc α β))
    (hg'_anti : AntitoneOn g' (Set.Icc α β))
    (hg'_pos : ∀ θ ∈ Set.Icc α β, 0 < g' θ) :
    (∫ θ in Set.Icc α β, min 1 (M₀ * g' θ)) - M₀ * (Real.sin (g β) + 1) ≤
      ∫ θ in Set.Icc α β, min 1 (M₀ * g' θ) * (1 - Real.cos (g θ)) := by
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
    have hdiv : 1 / g' x ≤ 1 / g' y :=
      one_div_le_one_div_of_le (hg'_pos y hy) (hg'_anti hx hy hxy)
    dsimp only [η, G']
    rw [hclamp_eq hx, hclamp_eq hy]
    exact min_le_min hdiv le_rfl
  have hη_mul : ∀ x, η x * G' x = min 1 (M₀ * G' x) := by
    intro x
    have hpos := hG'_pos x
    dsimp only [η]
    rw [min_mul_of_nonneg _ _ hpos.le, one_div_mul_cancel hpos.ne']
  obtain ⟨x_max, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨α, le_rfl, hαβ.le⟩ hG'_cont.continuousOn
  let C : ℝ := G' x_max
  have hC_nn : 0 ≤ C := (hG'_pos x_max).le
  have hC_bound : ∀ x ∈ Set.Icc α β, G' x ≤ C := fun x hx => hmax hx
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
    have hmem : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p.1 ∈ Set.Icc α β :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hmem] with p hp
    dsimp only [Function.uncurry, slopeKernel]
    split_ifs
    · rw [Real.norm_of_nonneg (hG'_pos p.1).le]; exact hC_bound p.1 hp
    · simpa using hC_nn
  have hlossK_int : Integrable (Function.uncurry lossKernel) (μ.prod ν) := by
    refine Integrable.mono' (integrable_const (2 * C)) hlossK_meas.aestronglyMeasurable ?_
    have hmem : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p.1 ∈ Set.Icc α β :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hmem] with p hp
    dsimp only [Function.uncurry, lossKernel]
    split_ifs
    · have hcos_nn : 0 ≤ 1 - Real.cos (G p.1) := sub_nonneg.mpr (Real.cos_le_one _)
      have hcos_le : 1 - Real.cos (G p.1) ≤ 2 := by linarith [Real.neg_one_le_cos (G p.1)]
      rw [Real.norm_of_nonneg (mul_nonneg (hG'_pos p.1).le hcos_nn)]
      have hGp := hC_bound p.1 hp
      nlinarith
    · simp only [norm_zero]; linarith
  let cut : ℝ → ℝ := fun t => sInf ({β} ∪ {θ ∈ Set.Icc α β | t < η θ})
  have hcut_mem : ∀ t : ℝ, cut t ∈ Set.Icc α β := by
    intro t
    let St : Set ℝ := {β} ∪ {θ ∈ Set.Icc α β | t < η θ}
    have hne : St.Nonempty := ⟨β, Or.inl rfl⟩
    have hbdd : BddBelow St := ⟨α, by rintro θ (rfl | ⟨hθ, _⟩); exacts [hαβ.le, hθ.1]⟩
    exact ⟨le_csInf hne (by rintro θ (rfl | ⟨hθ, _⟩); exacts [hαβ.le, hθ.1]),
      csInf_le hbdd (Or.inl rfl)⟩
  have hcut_ae : ∀ t : ℝ, {θ ∈ Set.Icc α β | t < η θ} =ᵐ[volume] Set.Ioc (cut t) β := by
    intro t
    let St : Set ℝ := {β} ∪ {θ ∈ Set.Icc α β | t < η θ}
    have hbdd : BddBelow St := ⟨α, by rintro θ (rfl | ⟨hθ, _⟩); exacts [hαβ.le, hθ.1]⟩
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
        · exact hnot ⟨hθIcc, lt_of_lt_of_le hθ₁_gt (hη_mono hθ₁_Icc hθIcc hθ₁_lt.le)⟩
    exact ae_eq_set.mpr
      ⟨measure_mono_null hdiff_left ((Set.finite_singleton _).measure_zero volume),
       measure_mono_null hdiff_right ((Set.finite_singleton _).measure_zero volume)⟩
  let Δ : ℝ → ℝ := fun t => g β - g (cut t)
  have hslopeK_col : ∀ t : ℝ, (∫ θ in Set.Icc α β, slopeKernel θ t) = Δ t := by
    intro t
    have hset : MeasurableSet {θ : ℝ | t < η θ} := measurableSet_lt measurable_const hη_cont.measurable
    have hfeq : (fun θ => slopeKernel θ t) = Set.indicator {θ : ℝ | t < η θ} G' := by
      ext θ; simp [slopeKernel, Set.indicator]
    rw [hfeq, MeasureTheory.setIntegral_indicator hset]
    change (∫ θ in {θ ∈ Set.Icc α β | t < η θ}, G' θ) = Δ t
    rw [MeasureTheory.setIntegral_congr_set (hcut_ae t), ← intervalIntegral.integral_of_le (hcut_mem t).2]
    have hd_sub : ∀ θ ∈ Set.uIcc (cut t) β, HasDerivAt g (G' θ) θ := by
      intro θ hθ
      rw [Set.uIcc_of_le (hcut_mem t).2] at hθ
      have hθIcc : θ ∈ Set.Icc α β := ⟨(hcut_mem t).1.trans hθ.1, hθ.2⟩
      simpa [G', hclamp_eq hθIcc] using hdg θ hθIcc
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd_sub (hG'_cont.intervalIntegrable _ _)
  have hlossK_col : ∀ t : ℝ, Δ t - (Real.sin (g β) + 1) ≤ ∫ θ in Set.Icc α β, lossKernel θ t := by
    intro t
    have hset : MeasurableSet {θ : ℝ | t < η θ} := measurableSet_lt measurable_const hη_cont.measurable
    have hfeq : (fun θ => lossKernel θ t) =
        Set.indicator {θ : ℝ | t < η θ} (fun θ => G' θ * (1 - Real.cos (G θ))) := by
      ext θ; simp [lossKernel, Set.indicator]
    rw [hfeq, MeasureTheory.setIntegral_indicator hset]
    change Δ t - (Real.sin (g β) + 1) ≤ ∫ θ in {θ ∈ Set.Icc α β | t < η θ}, G' θ * (1 - Real.cos (G θ))
    rw [MeasureTheory.setIntegral_congr_set (hcut_ae t), ← intervalIntegral.integral_of_le (hcut_mem t).2]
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
        simp only [G, G', hclamp_eq hθIcc]; ring
      exact heq ▸ hsub
    have hint : IntervalIntegrable (fun θ => G' θ * (1 - Real.cos (G θ))) volume (cut t) β :=
      (hG'_cont.mul (continuous_const.sub (Real.continuous_cos.comp hG_cont))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_sub hint]
    dsimp only [Δ]
    linarith [Real.neg_one_le_sin (g (cut t))]
  have hslopeK_row : ∀ θ ∈ Set.Icc α β,
      (∫ t in Set.Ioo (0 : ℝ) M₀, slopeKernel θ t) = min 1 (M₀ * g' θ) := by
    intro θ hθ
    have hfeq : (fun t => slopeKernel θ t) = Set.indicator (Set.Iio (η θ)) (fun _ => G' θ) := by
      ext t; simp [slopeKernel, Set.indicator]
    rw [hfeq, MeasureTheory.setIntegral_indicator measurableSet_Iio,
      MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def]
    have hinter : Set.Ioo (0 : ℝ) M₀ ∩ Set.Iio (η θ) = Set.Ioo (0 : ℝ) (η θ) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
      exact ⟨fun ⟨⟨hp, _⟩, ht⟩ => ⟨hp, ht⟩, fun ⟨hp, ht⟩ => ⟨⟨hp, lt_of_lt_of_le ht (hη_le θ)⟩, ht⟩⟩
    rw [hinter, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (hη_pos θ).le, hη_mul θ]
    simp [G', hclamp_eq hθ]
  have hlossK_row : ∀ θ ∈ Set.Icc α β,
      (∫ t in Set.Ioo (0 : ℝ) M₀, lossKernel θ t) = min 1 (M₀ * g' θ) * (1 - Real.cos (g θ)) := by
    intro θ hθ
    have hfeq : (fun t => lossKernel θ t) =
        Set.indicator (Set.Iio (η θ)) (fun _ => G' θ * (1 - Real.cos (G θ))) := by
      ext t; simp [lossKernel, Set.indicator]
    rw [hfeq, MeasureTheory.setIntegral_indicator measurableSet_Iio,
      MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def]
    have hinter : Set.Ioo (0 : ℝ) M₀ ∩ Set.Iio (η θ) = Set.Ioo (0 : ℝ) (η θ) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
      exact ⟨fun ⟨⟨hp, _⟩, ht⟩ => ⟨hp, ht⟩, fun ⟨hp, ht⟩ => ⟨⟨hp, lt_of_lt_of_le ht (hη_le θ)⟩, ht⟩⟩
    rw [hinter, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (hη_pos θ).le, ← mul_assoc, hη_mul θ]
    simp [G, G', hclamp_eq hθ]
  have hswap_slope := MeasureTheory.integral_integral_swap hslopeK_int
  have hswap_loss := MeasureTheory.integral_integral_swap hlossK_int
  have hΔ_int : IntegrableOn Δ (Set.Ioo (0 : ℝ) M₀) volume := by
    have h := hslopeK_int.integral_prod_right
    have heq : (fun y => ∫ x, Function.uncurry slopeKernel (x, y) ∂μ) = Δ := funext hslopeK_col
    rwa [heq] at h
  have hL_eq : (∫ t in Set.Ioo (0 : ℝ) M₀, Δ t) = ∫ θ in Set.Icc α β, min 1 (M₀ * g' θ) := by
    have hcol : (∫ t in Set.Ioo (0 : ℝ) M₀, Δ t) = ∫ t in Set.Ioo (0 : ℝ) M₀, ∫ θ in Set.Icc α β, slopeKernel θ t := by
      simp_rw [hslopeK_col]
    rw [hcol, ← hswap_slope]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc hslopeK_row
  have hconst_eq : (∫ _ in Set.Ioo (0 : ℝ) M₀, (Real.sin (g β) + 1)) = M₀ * (Real.sin (g β) + 1) := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hM₀.le]
  have hR_eq : (∫ t in Set.Ioo (0 : ℝ) M₀, ∫ θ in Set.Icc α β, lossKernel θ t) =
      ∫ θ in Set.Icc α β, min 1 (M₀ * g' θ) * (1 - Real.cos (g θ)) := by
    rw [← hswap_loss]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc hlossK_row
  have hmono : (∫ t in Set.Ioo (0 : ℝ) M₀, (Δ t - (Real.sin (g β) + 1))) ≤
      ∫ t in Set.Ioo (0 : ℝ) M₀, ∫ θ in Set.Icc α β, lossKernel θ t :=
    MeasureTheory.setIntegral_mono_on
      (hΔ_int.sub (integrableOn_const measure_Ioo_lt_top.ne))
      hlossK_int.integral_prod_right measurableSet_Ioo fun t _ => hlossK_col t
  rw [MeasureTheory.integral_sub hΔ_int (integrableOn_const measure_Ioo_lt_top.ne),
    hL_eq, hconst_eq, hR_eq] at hmono
  exact hmono

private lemma osc_base_open_antitone {a b M₀ : ℝ} {g g' : ℝ → ℝ}
    (hab : a < b) (hM₀ : 0 < M₀)
    (hg_cont : ContinuousOn g (Set.Ioc a b))
    (hdg : ∀ θ ∈ Set.Ioo a b, HasDerivAt g (g' θ) θ)
    (hg'_cont : ContinuousOn g' (Set.Ioo a b))
    (hg'_anti : AntitoneOn g' (Set.Ioo a b))
    (hg'_pos : ∀ θ ∈ Set.Ioo a b, 0 < g' θ) :
    (∫ θ in Set.Ioo a b, min 1 (M₀ * g' θ)) - M₀ * (Real.sin (g b) + 1) ≤
      ∫ θ in Set.Ioo a b, min 1 (M₀ * g' θ) * (1 - Real.cos (g θ)) := by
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
  have hg_aem : AEMeasurable g μ := (hg_cont.mono Set.Ioo_subset_Ioc_self).aemeasurable measurableSet_Ioo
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
      linarith [show 1 / ((k : ℝ) + 3) * (b - a) = (b - a) / ((k : ℝ) + 3) by ring]
    exact ⟨by dsimp [α]; linarith [min_le_left (θ - a) (b - θ)],
           by dsimp [β]; linarith [min_le_right (θ - a) (b - θ)]⟩
  have hmin_tend :
      Tendsto (fun k : ℕ => ∫ θ in Set.Icc (α k) (β k), min 1 (M₀ * g' θ)) atTop
        (𝓝 (∫ θ in Set.Ioo a b, min 1 (M₀ * g' θ))) := by
    have heq : ∀ k : ℕ,
        (∫ θ in Set.Icc (α k) (β k), min 1 (M₀ * g' θ)) =
          ∫ θ, Set.indicator (Set.Icc (α k) (β k)) (fun θ => min 1 (M₀ * g' θ)) θ ∂μ := fun k => by
      rw [MeasureTheory.integral_indicator measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr (hsub k)]
    simp_rw [heq]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun _ => (aemeasurable_const.min (aemeasurable_const.mul hg'_aem)).aestronglyMeasurable.indicator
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
  have hrhs_tend :
      Tendsto (fun k : ℕ => ∫ θ in Set.Icc (α k) (β k), min 1 (M₀ * g' θ) * (1 - Real.cos (g θ))) atTop
        (𝓝 (∫ θ in Set.Ioo a b, min 1 (M₀ * g' θ) * (1 - Real.cos (g θ)))) := by
    have heq : ∀ k : ℕ,
        (∫ θ in Set.Icc (α k) (β k), min 1 (M₀ * g' θ) * (1 - Real.cos (g θ))) =
          ∫ θ, Set.indicator (Set.Icc (α k) (β k))
            (fun θ => min 1 (M₀ * g' θ) * (1 - Real.cos (g θ))) θ ∂μ := fun k => by
      rw [MeasureTheory.integral_indicator measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr (hsub k)]
    simp_rw [heq]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
      (fun _ => ((aemeasurable_const.min (aemeasurable_const.mul hg'_aem)).mul
        (aemeasurable_const.sub (Real.continuous_cos.measurable.comp_aemeasurable
          hg_aem))).aestronglyMeasurable.indicator measurableSet_Icc)
      (integrable_const (2 : ℝ)) ?_ ?_
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      by_cases hk : θ ∈ Set.Icc (α k) (β k)
      · simp only [Set.indicator, hk, ↓reduceIte]
        have h1 : 0 ≤ min 1 (M₀ * g' θ) := le_min zero_le_one (mul_nonneg hM₀.le (hg'_pos θ hθ).le)
        have h2 : min 1 (M₀ * g' θ) ≤ 1 := min_le_left _ _
        have h3 : 0 ≤ 1 - Real.cos (g θ) := sub_nonneg.mpr (Real.cos_le_one _)
        have h4 : 1 - Real.cos (g θ) ≤ 2 := by linarith [Real.neg_one_le_cos (g θ)]
        rw [Real.norm_of_nonneg (mul_nonneg h1 h3)]
        nlinarith
      · simp [Set.indicator, hk]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hmem_ev θ hθ] with k hk
      simp [Set.indicator, hk]
  have hβ_tend : Tendsto β atTop (𝓝[Set.Ioc a b] b) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun k => ⟨lt_trans (hstep k).1 (hstep k).2.1, (hstep k).2.2.le⟩⟩
    have hzero : Tendsto (fun k : ℕ => (b - a) / ((k : ℝ) + 3)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using hinv.const_mul (b - a)
    simpa [β] using tendsto_const_nhds.sub hzero
  have hgβ_tend : Tendsto (fun k : ℕ => g (β k)) atTop (𝓝 (g b)) :=
    (hg_cont b ⟨hab, le_rfl⟩).tendsto.comp hβ_tend
  have hpen_tend :
      Tendsto (fun k : ℕ => M₀ * (Real.sin (g (β k)) + 1)) atTop (𝓝 (M₀ * (Real.sin (g b) + 1))) :=
    ((Real.continuous_sin.continuousAt.tendsto.comp hgβ_tend).add tendsto_const_nhds).const_mul M₀
  exact le_of_tendsto_of_tendsto (hmin_tend.sub hpen_tend) hrhs_tend
    (Filter.Eventually.of_forall fun k =>
      osc_base_compact_antitone (hstep k).2.1 hM₀
        (fun θ hθ => hdg θ (hsub k hθ)) (hg'_cont.mono (hsub k))
        (hg'_anti.mono (hsub k)) (fun θ hθ => hg'_pos θ (hsub k hθ)))

private lemma osc_base_open_monotone {a b M₀ : ℝ} {g g' : ℝ → ℝ}
    (hab : a < b) (hM₀ : 0 < M₀)
    (hg_cont : ContinuousOn g (Set.Ico a b))
    (hdg : ∀ θ ∈ Set.Ioo a b, HasDerivAt g (g' θ) θ)
    (hg'_cont : ContinuousOn g' (Set.Ioo a b))
    (hg'_mono : MonotoneOn g' (Set.Ioo a b))
    (hg'_pos : ∀ θ ∈ Set.Ioo a b, 0 < g' θ) :
    (∫ θ in Set.Ioo a b, min 1 (M₀ * g' θ)) - M₀ * (1 - Real.sin (g a)) ≤
      ∫ θ in Set.Ioo a b, min 1 (M₀ * g' θ) * (1 - Real.cos (g θ)) := by
  let gr : ℝ → ℝ := fun u => -g (-u)
  let gr' : ℝ → ℝ := fun u => g' (-u)
  have hneg_Ioo : ∀ {u}, u ∈ Set.Ioo (-b) (-a) → -u ∈ Set.Ioo a b := fun hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hneg_Ioc : ∀ {u}, u ∈ Set.Ioc (-b) (-a) → -u ∈ Set.Ico a b := fun hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hgr_cont : ContinuousOn gr (Set.Ioc (-b) (-a)) :=
    (hg_cont.comp continuous_neg.continuousOn fun _ hu => hneg_Ioc hu).neg
  have hdgr : ∀ u ∈ Set.Ioo (-b) (-a), HasDerivAt gr (gr' u) u := by
    intro u hu
    have hcomp : HasDerivAt (fun x : ℝ => g (-x)) (g' (-u) * (-1)) u := by
      simpa [Function.comp_def] using (hdg (-u) (hneg_Ioo hu)).comp u (hasDerivAt_id u).neg
    have heq : -(g' (-u) * -1) = gr' u := by dsimp [gr']; ring
    exact heq ▸ hcomp.neg
  have hgr'_cont : ContinuousOn gr' (Set.Ioo (-b) (-a)) :=
    hg'_cont.comp continuous_neg.continuousOn fun _ hu => hneg_Ioo hu
  have hgr'_anti : AntitoneOn gr' (Set.Ioo (-b) (-a)) := fun u₁ hu₁ u₂ hu₂ hle =>
    hg'_mono (hneg_Ioo hu₂) (hneg_Ioo hu₁) (neg_le_neg hle)
  have hgr'_pos : ∀ u ∈ Set.Ioo (-b) (-a), 0 < gr' u := fun u hu => hg'_pos (-u) (hneg_Ioo hu)
  have hbase := osc_base_open_antitone (neg_lt_neg hab) hM₀ hgr_cont hdgr hgr'_cont hgr'_anti hgr'_pos
  have hIoo_neg : ∀ f : ℝ → ℝ, (∫ u in Set.Ioo (-b) (-a), f (-u)) = ∫ θ in Set.Ioo a b, f θ := by
    intro f
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (neg_le_neg hab.le),
      ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_comp_neg, neg_neg, neg_neg]
  have hL : (∫ u in Set.Ioo (-b) (-a), min 1 (M₀ * gr' u)) =
      ∫ θ in Set.Ioo a b, min 1 (M₀ * g' θ) := hIoo_neg (fun θ => min 1 (M₀ * g' θ))
  have hR : (∫ u in Set.Ioo (-b) (-a), min 1 (M₀ * gr' u) * (1 - Real.cos (gr u))) =
      ∫ θ in Set.Ioo a b, min 1 (M₀ * g' θ) * (1 - Real.cos (g θ)) := by
    have hfn : (fun u => min 1 (M₀ * gr' u) * (1 - Real.cos (gr u))) =
        fun u => min 1 (M₀ * g' (-u)) * (1 - Real.cos (g (-u))) := by
      ext u; simp [gr, gr', Real.cos_neg]
    rw [hfn]
    exact hIoo_neg (fun θ => min 1 (M₀ * g' θ) * (1 - Real.cos (g θ)))
  have hsin_end : Real.sin (gr (-a)) + 1 = 1 - Real.sin (g a) := by
    dsimp [gr]
    rw [neg_neg, Real.sin_neg]
    ring
  rwa [hL, hR, hsin_end] at hbase

private lemma osc_slice_compact_antitone {α β A B : ℝ} {g g' : ℝ → ℝ}
    (hαβ : α < β) (_hA : 0 ≤ A) (hAB : A < B)
    (hdg : ∀ θ ∈ Set.Icc α β, HasDerivAt g (g' θ) θ)
    (hg'_cont : ContinuousOn g' (Set.Icc α β))
    (hg'_anti : AntitoneOn g' (Set.Icc α β))
    (hg'_pos : ∀ θ ∈ Set.Icc α β, 0 < g' θ) :
    (B - A) * oscH ((∫ θ in Set.Icc α β, (min 1 (B * g' θ) - min 1 (A * g' θ))) / (B - A)) ≤
      ∫ θ in Set.Icc α β, (min 1 (B * g' θ) - min 1 (A * g' θ)) * (1 - Real.cos (g θ)) := by
  have hBA : 0 < B - A := sub_pos.mpr hAB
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
    dsimp only [clamp]; rw [min_eq_right hx.2, max_eq_right hx.1]
  let G : ℝ → ℝ := fun x => g (clamp x)
  let G' : ℝ → ℝ := fun x => g' (clamp x)
  have hG_cont : Continuous G := hg_cont.comp_continuous hclamp_cont hclamp_mem
  have hG'_cont : Continuous G' := hg'_cont.comp_continuous hclamp_cont hclamp_mem
  have hG'_pos : ∀ x, 0 < G' x := fun x => hg'_pos _ (hclamp_mem x)
  let η : ℝ → ℝ := fun x => 1 / G' x
  have hη_cont : Continuous η := continuous_const.div hG'_cont (fun x => (hG'_pos x).ne')
  have hη_mono : MonotoneOn η (Set.Icc α β) := by
    intro x hx y hy hxy
    dsimp only [η, G']
    rw [hclamp_eq hx, hclamp_eq hy]
    exact one_div_le_one_div_of_le (hg'_pos y hy) (hg'_anti hx hy hxy)
  obtain ⟨x_max, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨α, le_rfl, hαβ.le⟩ hG'_cont.continuousOn
  let C : ℝ := G' x_max
  have hC_nn : 0 ≤ C := (hG'_pos x_max).le
  have hC_bound : ∀ x ∈ Set.Icc α β, G' x ≤ C := fun x hx => hmax hx
  let μ : Measure ℝ := volume.restrict (Set.Icc α β)
  let ν : Measure ℝ := volume.restrict (Set.Ioo A B)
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
    have hmem : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p.1 ∈ Set.Icc α β :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hmem] with p hp
    dsimp only [Function.uncurry, slopeKernel]
    split_ifs
    · rw [Real.norm_of_nonneg (hG'_pos p.1).le]; exact hC_bound p.1 hp
    · simpa using hC_nn
  have hlossK_int : Integrable (Function.uncurry lossKernel) (μ.prod ν) := by
    refine Integrable.mono' (integrable_const (2 * C)) hlossK_meas.aestronglyMeasurable ?_
    have hmem : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p.1 ∈ Set.Icc α β :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hmem] with p hp
    dsimp only [Function.uncurry, lossKernel]
    split_ifs
    · have hcos_nn : 0 ≤ 1 - Real.cos (G p.1) := sub_nonneg.mpr (Real.cos_le_one _)
      have hcos_le : 1 - Real.cos (G p.1) ≤ 2 := by linarith [Real.neg_one_le_cos (G p.1)]
      rw [Real.norm_of_nonneg (mul_nonneg (hG'_pos p.1).le hcos_nn)]
      have hGp := hC_bound p.1 hp
      nlinarith
    · simp only [norm_zero]; linarith
  let cut : ℝ → ℝ := fun t => sInf ({β} ∪ {θ ∈ Set.Icc α β | t < η θ})
  have hcut_mem : ∀ t : ℝ, cut t ∈ Set.Icc α β := by
    intro t
    let St : Set ℝ := {β} ∪ {θ ∈ Set.Icc α β | t < η θ}
    have hne : St.Nonempty := ⟨β, Or.inl rfl⟩
    have hbdd : BddBelow St := ⟨α, by rintro θ (rfl | ⟨hθ, _⟩); exacts [hαβ.le, hθ.1]⟩
    exact ⟨le_csInf hne (by rintro θ (rfl | ⟨hθ, _⟩); exacts [hαβ.le, hθ.1]),
      csInf_le hbdd (Or.inl rfl)⟩
  have hcut_ae : ∀ t : ℝ, {θ ∈ Set.Icc α β | t < η θ} =ᵐ[volume] Set.Ioc (cut t) β := by
    intro t
    let St : Set ℝ := {β} ∪ {θ ∈ Set.Icc α β | t < η θ}
    have hbdd : BddBelow St := ⟨α, by rintro θ (rfl | ⟨hθ, _⟩); exacts [hαβ.le, hθ.1]⟩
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
        · exact hnot ⟨hθIcc, lt_of_lt_of_le hθ₁_gt (hη_mono hθ₁_Icc hθIcc hθ₁_lt.le)⟩
    exact ae_eq_set.mpr
      ⟨measure_mono_null hdiff_left ((Set.finite_singleton _).measure_zero volume),
       measure_mono_null hdiff_right ((Set.finite_singleton _).measure_zero volume)⟩
  let Δ : ℝ → ℝ := fun t => g β - g (cut t)
  have hΔ_nn : ∀ t : ℝ, 0 ≤ Δ t := fun t =>
    sub_nonneg.mpr (hg_mono (hcut_mem t) ⟨hαβ.le, le_rfl⟩ (hcut_mem t).2)
  have hslopeK_col : ∀ t : ℝ, (∫ θ in Set.Icc α β, slopeKernel θ t) = Δ t := by
    intro t
    have hset : MeasurableSet {θ : ℝ | t < η θ} := measurableSet_lt measurable_const hη_cont.measurable
    have hfeq : (fun θ => slopeKernel θ t) = Set.indicator {θ : ℝ | t < η θ} G' := by
      ext θ; simp [slopeKernel, Set.indicator]
    rw [hfeq, MeasureTheory.setIntegral_indicator hset]
    change (∫ θ in {θ ∈ Set.Icc α β | t < η θ}, G' θ) = Δ t
    rw [MeasureTheory.setIntegral_congr_set (hcut_ae t), ← intervalIntegral.integral_of_le (hcut_mem t).2]
    have hd_sub : ∀ θ ∈ Set.uIcc (cut t) β, HasDerivAt g (G' θ) θ := by
      intro θ hθ
      rw [Set.uIcc_of_le (hcut_mem t).2] at hθ
      have hθIcc : θ ∈ Set.Icc α β := ⟨(hcut_mem t).1.trans hθ.1, hθ.2⟩
      simpa [G', hclamp_eq hθIcc] using hdg θ hθIcc
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd_sub (hG'_cont.intervalIntegrable _ _)
  have hlossK_col : ∀ t : ℝ, oscH (Δ t) ≤ ∫ θ in Set.Icc α β, lossKernel θ t := by
    intro t
    have hset : MeasurableSet {θ : ℝ | t < η θ} := measurableSet_lt measurable_const hη_cont.measurable
    have hfeq : (fun θ => lossKernel θ t) =
        Set.indicator {θ : ℝ | t < η θ} (fun θ => G' θ * (1 - Real.cos (G θ))) := by
      ext θ; simp [lossKernel, Set.indicator]
    rw [hfeq, MeasureTheory.setIntegral_indicator hset]
    change oscH (Δ t) ≤ ∫ θ in {θ ∈ Set.Icc α β | t < η θ}, G' θ * (1 - Real.cos (G θ))
    rw [MeasureTheory.setIntegral_congr_set (hcut_ae t), ← intervalIntegral.integral_of_le (hcut_mem t).2]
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
        simp only [G, G', hclamp_eq hθIcc]; ring
      exact heq ▸ hsub
    have hint : IntervalIntegrable (fun θ => G' θ * (1 - Real.cos (G θ))) volume (cut t) β :=
      (hG'_cont.mul (continuous_const.sub (Real.continuous_cos.comp hG_cont))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_sub hint]
    have hg_le : g (cut t) ≤ g β := hg_mono (hcut_mem t) ⟨hαβ.le, le_rfl⟩ (hcut_mem t).2
    have hsin_le := sin_sub_sin_le_oscPsi hg_le
    unfold oscH Δ
    linarith
  have hinter_eq : ∀ z : ℝ, Set.Ioo A B ∩ Set.Iio z = Set.Ioo A (max A (min B z)) := by
    intro z
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio, lt_max_iff, lt_min_iff]
    constructor
    · rintro ⟨⟨hAt, hBt⟩, hzt⟩
      exact ⟨hAt, Or.inr ⟨hBt, hzt⟩⟩
    · rintro ⟨hAt, hltA | ⟨hBt, hzt⟩⟩
      · exfalso; linarith
      · exact ⟨⟨hAt, hBt⟩, hzt⟩
  have hslopeK_row : ∀ θ ∈ Set.Icc α β,
      (∫ t in Set.Ioo A B, slopeKernel θ t) = min 1 (B * g' θ) - min 1 (A * g' θ) := by
    intro θ hθ
    have hfeq : (fun t => slopeKernel θ t) = Set.indicator (Set.Iio (η θ)) (fun _ => G' θ) := by
      ext t; simp [slopeKernel, Set.indicator]
    rw [hfeq, MeasureTheory.setIntegral_indicator measurableSet_Iio,
      MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
      hinter_eq (η θ), Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (le_max_left _ _))]
    dsimp only [η, G']
    rw [hclamp_eq hθ]
    exact slice_measure_mul_eq hAB (hg'_pos θ hθ)
  have hlossK_row : ∀ θ ∈ Set.Icc α β,
      (∫ t in Set.Ioo A B, lossKernel θ t) =
        (min 1 (B * g' θ) - min 1 (A * g' θ)) * (1 - Real.cos (g θ)) := by
    intro θ hθ
    have hfeq : (fun t => lossKernel θ t) =
        Set.indicator (Set.Iio (η θ)) (fun _ => G' θ * (1 - Real.cos (G θ))) := by
      ext t; simp [lossKernel, Set.indicator]
    rw [hfeq, MeasureTheory.setIntegral_indicator measurableSet_Iio,
      MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
      hinter_eq (η θ), Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (le_max_left _ _)), ← mul_assoc]
    dsimp only [η, G, G']
    rw [hclamp_eq hθ, slice_measure_mul_eq hAB (hg'_pos θ hθ)]
  have hswap_slope := MeasureTheory.integral_integral_swap hslopeK_int
  have hswap_loss := MeasureTheory.integral_integral_swap hlossK_int
  have hΔ_int : IntegrableOn Δ (Set.Ioo A B) volume := by
    have h := hslopeK_int.integral_prod_right
    have heq : (fun y => ∫ x, Function.uncurry slopeKernel (x, y) ∂μ) = Δ := funext hslopeK_col
    rwa [heq] at h
  have hoscΔ_int : IntegrableOn (oscH ∘ Δ) (Set.Ioo A B) volume := by
    refine hΔ_int.mono' (oscH_continuous.comp_aestronglyMeasurable hΔ_int.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun t => ?_
    simp only [Function.comp_apply]
    rw [Real.norm_of_nonneg (oscH_nonneg (hΔ_nn t))]
    exact oscH_le_self (hΔ_nn t)
  have hL_eq :
      (∫ t in Set.Ioo A B, Δ t) = ∫ θ in Set.Icc α β, (min 1 (B * g' θ) - min 1 (A * g' θ)) := by
    have hcol : (∫ t in Set.Ioo A B, Δ t) = ∫ t in Set.Ioo A B, ∫ θ in Set.Icc α β, slopeKernel θ t := by
      simp_rw [hslopeK_col]
    rw [hcol, ← hswap_slope]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc hslopeK_row
  have hR_le :
      (∫ t in Set.Ioo A B, oscH (Δ t)) ≤
        ∫ θ in Set.Icc α β, (min 1 (B * g' θ) - min 1 (A * g' θ)) * (1 - Real.cos (g θ)) := by
    have hcol_le := MeasureTheory.setIntegral_mono_on hoscΔ_int hlossK_int.integral_prod_right
      measurableSet_Ioo fun t _ => hlossK_col t
    have hrow_eq : (∫ t in Set.Ioo A B, ∫ θ in Set.Icc α β, lossKernel θ t) =
        ∫ θ in Set.Icc α β, (min 1 (B * g' θ) - min 1 (A * g' θ)) * (1 - Real.cos (g θ)) := by
      rw [← hswap_loss]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc hlossK_row
    exact hrow_eq ▸ hcol_le
  have hvol_ne0 : volume (Set.Ioo A B) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr hBA).ne'
  have hjensen := oscH_convexOn.map_set_average_le (μ := volume) (t := Set.Ioo A B)
    oscH_continuous.continuousOn isClosed_Ici hvol_ne0 measure_Ioo_lt_top.ne
    (Filter.Eventually.of_forall hΔ_nn) hΔ_int hoscΔ_int
  rw [MeasureTheory.setAverage_eq, MeasureTheory.setAverage_eq, MeasureTheory.measureReal_def,
    Real.volume_Ioo, ENNReal.toReal_ofReal hBA.le] at hjensen
  simp only [smul_eq_mul] at hjensen
  rw [hL_eq, ← div_eq_inv_mul] at hjensen
  have hmul :
      (B - A) * oscH ((∫ θ in Set.Icc α β, (min 1 (B * g' θ) - min 1 (A * g' θ))) / (B - A)) ≤
        ∫ t in Set.Ioo A B, oscH (Δ t) := by
    have h := mul_le_mul_of_nonneg_left hjensen hBA.le
    field_simp [hBA.ne'] at h
    exact h
  exact hmul.trans hR_le

private lemma osc_slice_open_antitone {a b A B : ℝ} {g g' : ℝ → ℝ}
    (hab : a < b) (hA : 0 ≤ A) (hAB : A < B)
    (hdg : ∀ θ ∈ Set.Ioo a b, HasDerivAt g (g' θ) θ)
    (hg'_cont : ContinuousOn g' (Set.Ioo a b))
    (hg'_anti : AntitoneOn g' (Set.Ioo a b))
    (hg'_pos : ∀ θ ∈ Set.Ioo a b, 0 < g' θ) :
    (B - A) * oscH ((∫ θ in Set.Ioo a b, (min 1 (B * g' θ) - min 1 (A * g' θ))) / (B - A)) ≤
      ∫ θ in Set.Ioo a b, (min 1 (B * g' θ) - min 1 (A * g' θ)) * (1 - Real.cos (g θ)) := by
  have hg_cont : ContinuousOn g (Set.Ioo a b) := fun θ hθ =>
    (hdg θ hθ).continuousAt.continuousWithinAt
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
      linarith [show 1 / ((k : ℝ) + 3) * (b - a) = (b - a) / ((k : ℝ) + 3) by ring]
    exact ⟨by dsimp [α]; linarith [min_le_left (θ - a) (b - θ)],
           by dsimp [β]; linarith [min_le_right (θ - a) (b - θ)]⟩
  let w : ℝ → ℝ := fun θ => min 1 (B * g' θ) - min 1 (A * g' θ)
  have hw_aem : AEMeasurable w μ :=
    (aemeasurable_const.min (aemeasurable_const.mul hg'_aem)).sub
      (aemeasurable_const.min (aemeasurable_const.mul hg'_aem))
  have hw_bounds : ∀ θ ∈ Set.Ioo a b, 0 ≤ w θ ∧ w θ ≤ 1 := by
    intro θ hθ
    have hpos := hg'_pos θ hθ
    have hmono_min : min 1 (A * g' θ) ≤ min 1 (B * g' θ) :=
      min_le_min le_rfl (mul_le_mul_of_nonneg_right hAB.le hpos.le)
    have hnnA : 0 ≤ min 1 (A * g' θ) := le_min zero_le_one (mul_nonneg hA hpos.le)
    have hleB : min 1 (B * g' θ) ≤ 1 := min_le_left _ _
    exact ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
  have hw_tend :
      Tendsto (fun k : ℕ => ∫ θ in Set.Icc (α k) (β k), w θ) atTop (𝓝 (∫ θ in Set.Ioo a b, w θ)) := by
    have heq : ∀ k : ℕ, (∫ θ in Set.Icc (α k) (β k), w θ) =
        ∫ θ, Set.indicator (Set.Icc (α k) (β k)) w θ ∂μ := fun k => by
      rw [MeasureTheory.integral_indicator measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr (hsub k)]
    simp_rw [heq]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun _ => hw_aem.aestronglyMeasurable.indicator measurableSet_Icc)
      (integrable_const (1 : ℝ)) ?_ ?_
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      by_cases hk : θ ∈ Set.Icc (α k) (β k)
      · simp only [Set.indicator, hk, ↓reduceIte]
        rw [Real.norm_of_nonneg (hw_bounds θ hθ).1]; exact (hw_bounds θ hθ).2
      · simp [Set.indicator, hk]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hmem_ev θ hθ] with k hk
      simp [Set.indicator, hk]
  have hrhs_tend :
      Tendsto (fun k : ℕ => ∫ θ in Set.Icc (α k) (β k), w θ * (1 - Real.cos (g θ))) atTop
        (𝓝 (∫ θ in Set.Ioo a b, w θ * (1 - Real.cos (g θ)))) := by
    have heq : ∀ k : ℕ, (∫ θ in Set.Icc (α k) (β k), w θ * (1 - Real.cos (g θ))) =
        ∫ θ, Set.indicator (Set.Icc (α k) (β k)) (fun θ => w θ * (1 - Real.cos (g θ))) θ ∂μ := fun k => by
      rw [MeasureTheory.integral_indicator measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr (hsub k)]
    simp_rw [heq]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
      (fun _ => (hw_aem.mul (aemeasurable_const.sub
        (Real.continuous_cos.measurable.comp_aemeasurable hg_aem))).aestronglyMeasurable.indicator
        measurableSet_Icc)
      (integrable_const (2 : ℝ)) ?_ ?_
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      by_cases hk : θ ∈ Set.Icc (α k) (β k)
      · simp only [Set.indicator, hk, ↓reduceIte]
        have hw1 := (hw_bounds θ hθ).1
        have hw2 := (hw_bounds θ hθ).2
        have hc1 : 0 ≤ 1 - Real.cos (g θ) := sub_nonneg.mpr (Real.cos_le_one _)
        have hc2 : 1 - Real.cos (g θ) ≤ 2 := by linarith [Real.neg_one_le_cos (g θ)]
        rw [Real.norm_of_nonneg (mul_nonneg hw1 hc1)]
        nlinarith
      · simp [Set.indicator, hk]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hmem_ev θ hθ] with k hk
      simp [Set.indicator, hk]
  have hlhs_tend :
      Tendsto (fun k : ℕ => (B - A) * oscH ((∫ θ in Set.Icc (α k) (β k), w θ) / (B - A))) atTop
        (𝓝 ((B - A) * oscH ((∫ θ in Set.Ioo a b, w θ) / (B - A)))) := by
    have hcont : Continuous (fun L : ℝ => (B - A) * oscH (L / (B - A))) :=
      continuous_const.mul (oscH_continuous.comp (continuous_id.div_const (B - A)))
    exact hcont.continuousAt.tendsto.comp hw_tend
  exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
    (Filter.Eventually.of_forall fun k =>
      osc_slice_compact_antitone (hstep k).2.1 hA hAB
        (fun θ hθ => hdg θ (hsub k hθ)) (hg'_cont.mono (hsub k))
        (hg'_anti.mono (hsub k)) (fun θ hθ => hg'_pos θ (hsub k hθ)))

private lemma osc_slice_open_monotone {a b A B : ℝ} {g g' : ℝ → ℝ}
    (hab : a < b) (hA : 0 ≤ A) (hAB : A < B)
    (hdg : ∀ θ ∈ Set.Ioo a b, HasDerivAt g (g' θ) θ)
    (hg'_cont : ContinuousOn g' (Set.Ioo a b))
    (hg'_mono : MonotoneOn g' (Set.Ioo a b))
    (hg'_pos : ∀ θ ∈ Set.Ioo a b, 0 < g' θ) :
    (B - A) * oscH ((∫ θ in Set.Ioo a b, (min 1 (B * g' θ) - min 1 (A * g' θ))) / (B - A)) ≤
      ∫ θ in Set.Ioo a b, (min 1 (B * g' θ) - min 1 (A * g' θ)) * (1 - Real.cos (g θ)) := by
  let gr : ℝ → ℝ := fun u => -g (-u)
  let gr' : ℝ → ℝ := fun u => g' (-u)
  have hneg_Ioo : ∀ {u}, u ∈ Set.Ioo (-b) (-a) → -u ∈ Set.Ioo a b := fun hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hdgr : ∀ u ∈ Set.Ioo (-b) (-a), HasDerivAt gr (gr' u) u := by
    intro u hu
    have hcomp : HasDerivAt (fun x : ℝ => g (-x)) (g' (-u) * (-1)) u := by
      simpa [Function.comp_def] using (hdg (-u) (hneg_Ioo hu)).comp u (hasDerivAt_id u).neg
    have heq : -(g' (-u) * -1) = gr' u := by dsimp [gr']; ring
    exact heq ▸ hcomp.neg
  have hgr'_cont : ContinuousOn gr' (Set.Ioo (-b) (-a)) :=
    hg'_cont.comp continuous_neg.continuousOn fun _ hu => hneg_Ioo hu
  have hgr'_anti : AntitoneOn gr' (Set.Ioo (-b) (-a)) := fun u₁ hu₁ u₂ hu₂ hle =>
    hg'_mono (hneg_Ioo hu₂) (hneg_Ioo hu₁) (neg_le_neg hle)
  have hgr'_pos : ∀ u ∈ Set.Ioo (-b) (-a), 0 < gr' u := fun u hu => hg'_pos (-u) (hneg_Ioo hu)
  have hbase := osc_slice_open_antitone (neg_lt_neg hab) hA hAB hdgr hgr'_cont hgr'_anti hgr'_pos
  have hIoo_neg : ∀ f : ℝ → ℝ, (∫ u in Set.Ioo (-b) (-a), f (-u)) = ∫ θ in Set.Ioo a b, f θ := by
    intro f
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (neg_le_neg hab.le),
      ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_comp_neg, neg_neg, neg_neg]
  have hL : (∫ u in Set.Ioo (-b) (-a), (min 1 (B * gr' u) - min 1 (A * gr' u))) =
      ∫ θ in Set.Ioo a b, (min 1 (B * g' θ) - min 1 (A * g' θ)) :=
    hIoo_neg (fun θ => min 1 (B * g' θ) - min 1 (A * g' θ))
  have hR : (∫ u in Set.Ioo (-b) (-a), (min 1 (B * gr' u) - min 1 (A * gr' u)) * (1 - Real.cos (gr u))) =
      ∫ θ in Set.Ioo a b, (min 1 (B * g' θ) - min 1 (A * g' θ)) * (1 - Real.cos (g θ)) := by
    have hfn : (fun u => (min 1 (B * gr' u) - min 1 (A * gr' u)) * (1 - Real.cos (gr u))) =
        fun u => (min 1 (B * g' (-u)) - min 1 (A * g' (-u))) * (1 - Real.cos (g (-u))) := by
      ext u; simp [gr, gr', Real.cos_neg]
    rw [hfn]
    exact hIoo_neg (fun θ => (min 1 (B * g' θ) - min 1 (A * g' θ)) * (1 - Real.cos (g θ)))
  rwa [hL, hR] at hbase

/-! ### Finite padded Jensen helpers and slope-layer cumulative identity -/

private lemma jensen_pad_fin {m N : ℕ} (hN : N ≤ m) (hm : 1 ≤ m)
    (w : Fin N → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (m : ℝ) * oscH ((∑ j : Fin N, w j) / (m : ℝ)) ≤ ∑ j : Fin N, oscH (w j) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let v : Fin m → ℝ := fun k => if h : k.1 < N then w ⟨k.1, h⟩ else 0
  have hv_mem : ∀ k : Fin m, v k ∈ Set.Ici (0 : ℝ) := by
    intro k; dsimp only [v]; split_ifs with h
    · exact hw ⟨k.1, h⟩
    · exact Set.self_mem_Ici
  have hv_sum : ∑ k : Fin m, v k = ∑ j : Fin N, w j := by
    let f : ℕ → ℝ := fun k => if h : k < N then w ⟨k, h⟩ else 0
    have hL : ∑ k : Fin m, v k = ∑ k ∈ Finset.range m, f k := Fin.sum_univ_eq_sum_range f m
    have hR : ∑ j : Fin N, w j = ∑ k ∈ Finset.range N, f k := by
      rw [← Fin.sum_univ_eq_sum_range f N]
      exact Finset.sum_congr rfl fun j _ => by simp [f, j.2]
    rw [hL, hR]
    refine (Finset.sum_subset (Finset.range_mono hN) ?_).symm
    intro k _ hnot
    have hge : ¬ k < N := fun h => hnot (Finset.mem_range.mpr h)
    simp [f, hge]
  have hosc_sum : ∑ k : Fin m, oscH (v k) = ∑ j : Fin N, oscH (w j) := by
    let f : ℕ → ℝ := fun k => if h : k < N then oscH (w ⟨k, h⟩) else 0
    have hL : ∑ k : Fin m, oscH (v k) = ∑ k ∈ Finset.range m, f k := by
      rw [← Fin.sum_univ_eq_sum_range f m]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [v, f]; split_ifs <;> simp [oscH_zero]
    have hR : ∑ j : Fin N, oscH (w j) = ∑ k ∈ Finset.range N, f k := by
      rw [← Fin.sum_univ_eq_sum_range f N]
      exact Finset.sum_congr rfl fun j _ => by simp [f, j.2]
    rw [hL, hR]
    refine (Finset.sum_subset (Finset.range_mono hN) ?_).symm
    intro k _ hnot
    have hge : ¬ k < N := fun h => hnot (Finset.mem_range.mpr h)
    simp [f, hge]
  have hw_sum : ∑ _k : Fin m, ((m : ℝ)⁻¹ : ℝ) = 1 := by simp [hm_pos.ne']
  have hjensen := oscH_convexOn.map_sum_le (t := (Finset.univ : Finset (Fin m)))
    (w := fun _ => (m : ℝ)⁻¹) (p := v)
    (fun _ _ => by positivity) hw_sum (fun k _ => hv_mem k)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  rw [hv_sum, hosc_sum, ← div_eq_inv_mul] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hm_pos.le
  field_simp [hm_pos.ne'] at hmul
  exact hmul

private lemma jensen_pad_two_fin {n N : ℕ} (hN : N ≤ n) (hn : 1 ≤ n)
    (wL wR : Fin N → ℝ) (hwL : ∀ j, 0 ≤ wL j) (hwR : ∀ j, 0 ≤ wR j) :
    (2 * (n : ℝ)) * oscH ((∑ j : Fin N, (wL j + wR j)) / (2 * (n : ℝ))) ≤
      ∑ j : Fin N, (oscH (wL j) + oscH (wR j)) := by
  let w2 : Fin (2 * N) → ℝ := fun k =>
    if h : k.1 < N then wL ⟨k.1, h⟩ else wR ⟨k.1 - N, by omega⟩
  have hw2_nn : ∀ k : Fin (2 * N), 0 ≤ w2 k := by
    intro k; dsimp only [w2]; split_ifs with h
    · exact hwL ⟨k.1, h⟩
    · exact hwR ⟨k.1 - N, by omega⟩
  have hpad := jensen_pad_fin (m := 2 * n) (N := 2 * N) (by omega) (by omega) w2 hw2_nn
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; rfl
  have hsum_w : ∑ k : Fin (2 * N), w2 k = ∑ j : Fin N, (wL j + wR j) := by
    let f : ℕ → ℝ := fun k =>
      if h : k < N then wL ⟨k, h⟩ else if h2 : k < 2 * N then wR ⟨k - N, by omega⟩ else 0
    have hL : ∑ k : Fin (2 * N), w2 k = ∑ k ∈ Finset.range (2 * N), f k := by
      rw [← Fin.sum_univ_eq_sum_range f (2 * N)]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [w2, f]
      split_ifs with h1 h2
      · rfl
      · rfl
      · exfalso; exact h2 k.2
    rw [hL, two_mul, Finset.sum_range_add]
    have h1 : ∑ k ∈ Finset.range N, f k = ∑ j : Fin N, wL j := by
      rw [← Fin.sum_univ_eq_sum_range f N]
      exact Finset.sum_congr rfl fun j _ => by simp [f, j.2]
    have h2 : ∑ k ∈ Finset.range N, f (N + k) = ∑ j : Fin N, wR j := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => f (N + k)) N]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hn1 : ¬ N + j.1 < N := by omega
      have hn2 : N + j.1 < 2 * N := by omega
      simp only [f, hn1, hn2, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    rw [h1, h2, Finset.sum_add_distrib]
  have hsum_osc : ∑ k : Fin (2 * N), oscH (w2 k) = ∑ j : Fin N, (oscH (wL j) + oscH (wR j)) := by
    let f : ℕ → ℝ := fun k =>
      if h : k < N then oscH (wL ⟨k, h⟩) else if h2 : k < 2 * N then oscH (wR ⟨k - N, by omega⟩) else 0
    have hL : ∑ k : Fin (2 * N), oscH (w2 k) = ∑ k ∈ Finset.range (2 * N), f k := by
      rw [← Fin.sum_univ_eq_sum_range f (2 * N)]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [w2, f]
      split_ifs with h1 h2
      · rfl
      · rfl
      · exfalso; exact h2 k.2
    rw [hL, two_mul, Finset.sum_range_add]
    have h1 : ∑ k ∈ Finset.range N, f k = ∑ j : Fin N, oscH (wL j) := by
      rw [← Fin.sum_univ_eq_sum_range f N]
      exact Finset.sum_congr rfl fun j _ => by simp [f, j.2]
    have h2 : ∑ k ∈ Finset.range N, f (N + k) = ∑ j : Fin N, oscH (wR j) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => f (N + k)) N]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hn1 : ¬ N + j.1 < N := by omega
      have hn2 : N + j.1 < 2 * N := by omega
      simp only [f, hn1, hn2, ↓reduceDIte]
      exact congrArg oscH (congrArg wR (Fin.ext (by dsimp; omega)))
    rw [h1, h2, Finset.sum_add_distrib]
  rwa [hcast, hsum_w, hsum_osc] at hpad

private lemma superlevel_integral_min_eq (cfg : AtomicConfig) (n : ℕ) (hn : 1 ≤ n)
    {s : ℝ} (hs : 1 < s) :
    (∫ θ in {θ ∈ Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) |
        (n : ℝ) < atomicSlope cfg θ},
      min 1 ((coupledBandTau s / (n : ℝ)) * (atomicSlope cfg θ - (n : ℝ)))) =
      2 * Real.pi * coupledBandTau s * (slopeCumul cfg n (s ^ 2) - slopeCumul cfg n 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  set J := Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi)
  let γ : ℝ := s ^ 2
  have hγ_gt : 1 < γ := by dsimp [γ]; nlinarith
  have hγ_sub_pos : 0 < γ - 1 := sub_pos.mpr hγ_gt
  let M : ℝ := coupledBandTau s / (n : ℝ)
  have hIγ := slopeCumul_eq_integral_min cfg n hn (by positivity : (0 : ℝ) ≤ γ)
  have hI1 := slopeCumul_eq_integral_min cfg n hn (by norm_num : (0 : ℝ) ≤ 1)
  have hint_γ : IntegrableOn (fun θ => min γ (atomicSlope cfg θ / (n : ℝ))) J volume := by
    refine (integrableOn_const measure_Ioo_lt_top.ne (C := γ)).mono'
      (measurable_const.min ((atomicSlope_measurable cfg).div_const _)).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun θ => ?_
    rw [Real.norm_of_nonneg (le_min (by positivity) (div_nonneg (atomicSlope_nonneg cfg θ) hn_pos.le))]
    exact min_le_left _ _
  have hint_1 : IntegrableOn (fun θ => min (1 : ℝ) (atomicSlope cfg θ / (n : ℝ))) J volume := by
    refine (integrableOn_const measure_Ioo_lt_top.ne (C := (1 : ℝ))).mono'
      (measurable_const.min ((atomicSlope_measurable cfg).div_const _)).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun θ => ?_
    rw [Real.norm_of_nonneg (le_min zero_le_one (div_nonneg (atomicSlope_nonneg cfg θ) hn_pos.le))]
    exact min_le_left _ _
  have hdiff_eq :
      (∫ θ in J, (min γ (atomicSlope cfg θ / (n : ℝ)) -
          min (1 : ℝ) (atomicSlope cfg θ / (n : ℝ)))) =
        2 * Real.pi * (slopeCumul cfg n γ - slopeCumul cfg n 1) := by
    rw [MeasureTheory.integral_sub hint_γ hint_1, hIγ, hI1]
    field_simp [hpi.ne']
    rfl
  have hset : MeasurableSet {θ : ℝ | (n : ℝ) < atomicSlope cfg θ} :=
    measurableSet_lt measurable_const (atomicSlope_measurable cfg)
  have hfn :
      (fun θ => min γ (atomicSlope cfg θ / (n : ℝ)) -
          min (1 : ℝ) (atomicSlope cfg θ / (n : ℝ))) =
        Set.indicator {θ : ℝ | (n : ℝ) < atomicSlope cfg θ}
          (fun θ => (γ - 1) * min 1 (M * (atomicSlope cfg θ - (n : ℝ)))) := by
    ext θ
    by_cases hgt : (n : ℝ) < atomicSlope cfg θ
    · have hratio_gt : (1 : ℝ) < atomicSlope cfg θ / (n : ℝ) := (one_lt_div hn_pos).mpr hgt
      simp only [Set.indicator, Set.mem_ofPred_eq, hgt, ↓reduceIte, min_eq_left hratio_gt.le]
      have harg : (γ - 1) * (M * (atomicSlope cfg θ - (n : ℝ))) = atomicSlope cfg θ / (n : ℝ) - 1 := by
        have hs_ne : s ^ 2 - 1 ≠ 0 := by dsimp [γ] at hγ_sub_pos; linarith
        dsimp only [γ, M, coupledBandTau]
        field_simp [hn_pos.ne', hs_ne]
      rw [mul_min_of_nonneg _ _ hγ_sub_pos.le, mul_one, harg, min_sub_sub_right]
    · have hle : atomicSlope cfg θ / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (not_lt.mp hgt)
      have hleγ : atomicSlope cfg θ / (n : ℝ) ≤ γ := hle.trans hγ_gt.le
      simp only [Set.indicator, Set.mem_ofPred_eq, hgt, ↓reduceIte,
        min_eq_right hle, min_eq_right hleγ, sub_self]
  rw [hfn, MeasureTheory.setIntegral_indicator hset] at hdiff_eq
  change (∫ θ in {θ ∈ J | (n : ℝ) < atomicSlope cfg θ},
      (γ - 1) * min 1 (M * (atomicSlope cfg θ - (n : ℝ)))) =
    2 * Real.pi * (slopeCumul cfg n γ - slopeCumul cfg n 1) at hdiff_eq
  rw [MeasureTheory.integral_const_mul] at hdiff_eq
  have hτ : coupledBandTau s = 1 / (γ - 1) := rfl
  calc (∫ θ in {θ ∈ J | (n : ℝ) < atomicSlope cfg θ}, min 1 (M * (atomicSlope cfg θ - (n : ℝ))))
      = (1 / (γ - 1)) * ((γ - 1) *
          ∫ θ in {θ ∈ J | (n : ℝ) < atomicSlope cfg θ}, min 1 (M * (atomicSlope cfg θ - (n : ℝ)))) := by
        field_simp [hγ_sub_pos.ne']
    _ = (1 / (γ - 1)) * (2 * Real.pi * (slopeCumul cfg n γ - slopeCumul cfg n 1)) := by
        rw [hdiff_eq]
    _ = 2 * Real.pi * coupledBandTau s * (slopeCumul cfg n (s ^ 2) - slopeCumul cfg n 1) := by
        rw [hτ]; dsimp [γ]; ring

/-! ### Main coupled multi-band atomic cosine-integral theorem -/

private lemma pointwise_telescoping_min {K : ℕ} (M : Fin (K + 1) → ℝ) (u c : ℝ) (hc : 0 ≤ c) :
    min 1 (M 0 * u) * c +
      (∑ k : Fin K, (min 1 (M k.succ * u) - min 1 (M k.castSucc * u)) * c) ≤ c := by
  rw [← Finset.sum_mul]
  have hsum : (∑ k : Fin K, (min 1 (M k.succ * u) - min 1 (M k.castSucc * u))) =
      min 1 (M (Fin.last K) * u) - min 1 (M 0 * u) := by
    rw [Finset.sum_sub_distrib]
    exact fin_sum_succ_sub_castSucc K (fun k => min 1 (M k * u))
  rw [hsum]
  have hle : min (1 : ℝ) (M (Fin.last K) * u) ≤ 1 := min_le_left _ _
  nlinarith

/-- Per-interval coupled crossing-point + `K`-band Fubini lower bound on `atomOpen cfg j`. -/
private lemma atomOpen_coupled_multiband_loss {K : ℕ} (sched : ValidBandSchedule K)
    (cfg : AtomicConfig) (n : ℕ) (hn : 1 ≤ n) (j : Fin cfg.N) (θ₀ : ℝ) :
    let M : Fin (K + 1) → ℝ := fun k => coupledBandTau (sched.s k) / (n : ℝ)
    let g : ℝ → ℝ := fun θ => atomicPhase cfg θ - (n : ℝ) * θ - θ₀
    let g' : ℝ → ℝ := fun θ => atomicSlope cfg θ - (n : ℝ)
    let subArc : Set ℝ := {θ ∈ atomOpen cfg j | atomicSlope cfg θ < (n : ℝ)}
    let supArc : Set ℝ := {θ ∈ atomOpen cfg j | (n : ℝ) < atomicSlope cfg θ}
    let Δsub : ℝ := ∫ θ in subArc, ((n : ℝ) - atomicSlope cfg θ)
    ∃ (wL wR : Fin K → ℝ),
      (∀ k : Fin K, 0 ≤ wL k ∧ 0 ≤ wR k) ∧
      (∀ k : Fin K,
        (M k.succ - M k.castSucc) * (wL k + wR k) =
          ∫ θ in supArc, (min 1 (M k.succ * g' θ) - min 1 (M k.castSucc * g' θ))) ∧
      (1 / (n : ℝ)) * ((1 + coupledBandTau (sched.s 0)) * oscH Δsub -
          coupledBandTau (sched.s 0) * Δsub) +
        (∫ θ in supArc, min 1 (M 0 * g' θ)) - 2 * M 0 +
        (∑ k : Fin K, (M k.succ - M k.castSucc) * (oscH (wL k) + oscH (wR k))) ≤
        (∫ θ in subArc, (1 - Real.cos (g θ))) + ∫ θ in supArc, (1 - Real.cos (g θ)) := by
  intro M g g' subArc supArc Δsub
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hτ_pos : ∀ k : Fin (K + 1), 0 < coupledBandTau (sched.s k) := fun k =>
    coupledBandTau_pos (sched.one_lt k)
  have hM_pos : ∀ k : Fin (K + 1), 0 < M k := fun k => div_pos (hτ_pos k) hn_pos
  have hM_lt : ∀ k : Fin K, M k.castSucc < M k.succ := fun k =>
    div_lt_div_of_pos_right
      (coupledBandTau_lt_of_gt (sched.one_lt k.succ) (sched.hanti k.castSucc_lt_succ)) hn_pos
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
  have hKL_Ioc_sub : Set.Ioc a cL ⊆ atomOpen cfg j := fun θ hθ =>
    ⟨hθ.1, lt_of_le_of_lt hθ.2 (lt_of_le_of_lt (hcL_le.trans hcR_ge) hcR_lt)⟩
  have hKR_Ico_sub : Set.Ico cR b ⊆ atomOpen cfg j := fun θ hθ =>
    ⟨lt_of_lt_of_le (lt_of_lt_of_le hcL_gt (hcL_le.trans hcR_ge)) hθ.1, hθ.2⟩
  have hKL_sup : KL ⊆ supArc := fun θ hθ => ⟨hKL_sub hθ, hL_gt θ hθ⟩
  have hKR_sup : KR ⊆ supArc := fun θ hθ => ⟨hKR_sub hθ, hR_gt θ hθ⟩
  have hdisj : Disjoint KL KR := by
    rw [Set.disjoint_left]
    intro θ hL hR
    linarith [hL.2, hR.1]
  have hae : ((KL ∪ KR : Set ℝ)) =ᵐ[volume] supArc := by
    have hsub_sup : KL ∪ KR ⊆ supArc := Set.union_subset hKL_sup hKR_sup
    have hdiff_sing : supArc \ (KL ∪ KR) ⊆ {θs} := by
      intro θ ⟨⟨hθ_open, hθ_gt⟩, hnot⟩
      simp only [Set.mem_union, KL, KR, Set.mem_Ioo, not_or] at hnot
      have hgeL : cL ≤ θ := by
        by_contra hlt; exact hnot.1 ⟨hθ_open.1, not_le.mp hlt⟩
      have hleR : θ ≤ cR := by
        by_contra hgt; exact hnot.2 ⟨not_le.mp hgt, hθ_open.2⟩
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
  have hg'_anti_KL : AntitoneOn g' KL := fun x hx y hy hxy =>
    sub_le_sub_right
      (hanti.antitoneOn ⟨hx.1, hx.2.le.trans hcL_le⟩ ⟨hy.1, hy.2.le.trans hcL_le⟩ hxy) (n : ℝ)
  have hg'_mono_KR : MonotoneOn g' KR := fun x hx y hy hxy =>
    sub_le_sub_right
      (hmono.monotoneOn ⟨hcR_ge.trans hx.1.le, hx.2⟩ ⟨hcR_ge.trans hy.1.le, hy.2⟩ hxy) (n : ℝ)
  -- Sublevel coupled term:
  set δsin : ℝ := Real.sin (g cL) - Real.sin (g cR)
  have hsub_coupled :
      δsin ≤ Δsub - oscH Δsub ∧
        (1 / (n : ℝ)) * (Δsub - δsin) ≤ ∫ θ in subArc, (1 - Real.cos (g θ)) := by
    have hsub_arc_eq : subArc = Set.Ioo cL cR := hsub_eq
    rcases eq_or_lt_of_le (hcL_le.trans hcR_ge) with heq | hlt
    · have hΔ0 : Δsub = 0 := by
        change (∫ θ in subArc, ((n : ℝ) - atomicSlope cfg θ)) = 0
        rw [hsub_arc_eq, heq, Set.Ioo_self]; simp
      have hδ0 : δsin = 0 := by dsimp [δsin]; rw [heq, sub_self]
      refine ⟨by rw [hΔ0, hδ0, oscH_zero]; norm_num, ?_⟩
      rw [hΔ0, hδ0, hsub_arc_eq, heq, Set.Ioo_self]
      simp
    · obtain ⟨hcL_val, hcR_val⟩ := hlt_eq hlt
      have hIcc_sub : Set.Icc cL cR ⊆ atomOpen cfg j := fun θ hθ =>
        ⟨lt_of_lt_of_le hcL_gt hθ.1, lt_of_le_of_lt hθ.2 hcR_lt⟩
      have hslope_le : ∀ θ ∈ Set.Icc cL cR, atomicSlope cfg θ ≤ (n : ℝ) := by
        intro θ hθ
        rcases eq_or_lt_of_le hθ.1 with rfl | hgt_L
        · exact hcL_val.le
        · rcases eq_or_lt_of_le hθ.2 with rfl | hlt_R
          · exact hcR_val.le
          · have hmem : θ ∈ subArc := by rw [hsub_arc_eq]; exact ⟨hgt_L, hlt_R⟩
            exact hmem.2.le
      have hΔ_eq : Δsub = g cL - g cR := by
        change (∫ θ in subArc, ((n : ℝ) - atomicSlope cfg θ)) = g cL - g cR
        rw [hsub_arc_eq, MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le hlt.le]
        have hd_neg : ∀ θ ∈ Set.uIcc cL cR, HasDerivAt (fun x => -g x) ((n : ℝ) - atomicSlope cfg θ) θ := by
          intro θ hθ
          rw [Set.uIcc_of_le hlt.le] at hθ
          have h := (hdg_open θ (hIcc_sub hθ)).neg
          have heq : -(g' θ) = (n : ℝ) - atomicSlope cfg θ := by dsimp [g']; ring
          exact heq ▸ h
        have hint : IntervalIntegrable (fun θ => (n : ℝ) - atomicSlope cfg θ) volume cL cR :=
          (continuousOn_const.sub ((continuousOn_atomicSlope_atomOpen cfg j).mono hIcc_sub)).intervalIntegrable_of_Icc hlt.le
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_neg hint]
        ring
      have hg_le : g cR ≤ g cL := by
        have hΔ_nn : 0 ≤ Δsub :=
          MeasureTheory.setIntegral_nonneg
            (measurableSet_Ioo.inter (measurableSet_lt (atomicSlope_measurable cfg) measurable_const))
            fun θ hθ => sub_nonneg.mpr hθ.2.le
        linarith [hΔ_eq]
      have hδ_le : δsin ≤ Δsub - oscH Δsub := by
        rw [hΔ_eq]
        have hpsi := sin_sub_sin_le_oscPsi hg_le
        unfold oscH
        dsimp [δsin]
        linarith
      refine ⟨hδ_le, ?_⟩
      rw [hΔ_eq, hsub_arc_eq, MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hlt.le]
      let F : ℝ → ℝ := fun θ => (Real.sin (g θ) - g θ) / (n : ℝ)
      have hdF : ∀ θ ∈ Set.uIcc cL cR,
          HasDerivAt F (((n : ℝ) - atomicSlope cfg θ) / (n : ℝ) * (1 - Real.cos (g θ))) θ := by
        intro θ hθ
        rw [Set.uIcc_of_le hlt.le] at hθ
        have hg_at := hdg_open θ (hIcc_sub hθ)
        have hsin : HasDerivAt (fun x => Real.sin (g x)) (Real.cos (g θ) * g' θ) θ := by
          simpa [Function.comp_def] using (Real.hasDerivAt_sin (g θ)).comp θ hg_at
        have hdiv := (hsin.sub hg_at).div_const (n : ℝ)
        have heq : (Real.cos (g θ) * g' θ - g' θ) / (n : ℝ) =
            ((n : ℝ) - atomicSlope cfg θ) / (n : ℝ) * (1 - Real.cos (g θ)) := by
          dsimp [g']; field_simp [hn_pos.ne']; ring
        exact heq ▸ hdiv
      have hcont_slope : ContinuousOn (atomicSlope cfg) (Set.Icc cL cR) :=
        (continuousOn_atomicSlope_atomOpen cfg j).mono hIcc_sub
      have hcont_g : ContinuousOn g (Set.Icc cL cR) := hg_cont_open.mono hIcc_sub
      have hint_w :
          IntervalIntegrable (fun θ => ((n : ℝ) - atomicSlope cfg θ) / (n : ℝ) * (1 - Real.cos (g θ)))
            volume cL cR :=
        (((continuousOn_const.sub hcont_slope).div_const (n : ℝ)).mul
          (continuousOn_const.sub (Real.continuous_cos.comp_continuousOn hcont_g))).intervalIntegrable_of_Icc hlt.le
      have hint_cos : IntervalIntegrable (fun θ => 1 - Real.cos (g θ)) volume cL cR :=
        (continuousOn_const.sub (Real.continuous_cos.comp_continuousOn hcont_g)).intervalIntegrable_of_Icc hlt.le
      have hpt : ∀ θ ∈ Set.Icc cL cR,
          ((n : ℝ) - atomicSlope cfg θ) / (n : ℝ) * (1 - Real.cos (g θ)) ≤ 1 - Real.cos (g θ) := by
        intro θ _
        have hfrac_le : ((n : ℝ) - atomicSlope cfg θ) / (n : ℝ) ≤ 1 := by
          rw [div_le_one hn_pos]; linarith [atomicSlope_nonneg cfg θ]
        have hcos_nn : 0 ≤ 1 - Real.cos (g θ) := sub_nonneg.mpr (Real.cos_le_one _)
        nlinarith
      have hmono_int := intervalIntegral.integral_mono_on hlt.le hint_w hint_cos hpt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdF hint_w
      have hF_eq : F cR - F cL = (1 / (n : ℝ)) * ((g cL - g cR) - δsin) := by
        dsimp [F, δsin]; field_simp [hn_pos.ne']; ring
      linarith
  -- Superlevel Band 0 + Bands 1..K on KL and KR:
  let dM : Fin K → ℝ := fun k => M k.succ - M k.castSucc
  have hdM_pos : ∀ k : Fin K, 0 < dM k := fun k => sub_pos.mpr (hM_lt k)
  let wL : Fin K → ℝ := fun k =>
    (∫ θ in KL, (min 1 (M k.succ * g' θ) - min 1 (M k.castSucc * g' θ))) / dM k
  let wR : Fin K → ℝ := fun k =>
    (∫ θ in KR, (min 1 (M k.succ * g' θ) - min 1 (M k.castSucc * g' θ))) / dM k
  have hw_nn : ∀ k : Fin K, 0 ≤ wL k ∧ 0 ≤ wR k := by
    intro k
    refine ⟨div_nonneg ?_ (hdM_pos k).le, div_nonneg ?_ (hdM_pos k).le⟩
    · refine MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun θ hθ => sub_nonneg.mpr ?_
      exact min_le_min le_rfl (mul_le_mul_of_nonneg_right (hM_lt k).le (sub_pos.mpr (hL_gt θ hθ)).le)
    · refine MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun θ hθ => sub_nonneg.mpr ?_
      exact min_le_min le_rfl (mul_le_mul_of_nonneg_right (hM_lt k).le (sub_pos.mpr (hR_gt θ hθ)).le)
  have hbase_L := osc_base_open_antitone hcL_gt (hM_pos 0)
    (hg_cont_open.mono hKL_Ioc_sub) (fun θ hθ => hdg_open θ (hKL_sub hθ))
    (hg'_cont_open.mono hKL_sub) hg'_anti_KL (fun θ hθ => sub_pos.mpr (hL_gt θ hθ))
  have hbase_R := osc_base_open_monotone hcR_lt (hM_pos 0)
    (hg_cont_open.mono hKR_Ico_sub) (fun θ hθ => hdg_open θ (hKR_sub hθ))
    (hg'_cont_open.mono hKR_sub) hg'_mono_KR (fun θ hθ => sub_pos.mpr (hR_gt θ hθ))
  have hslice_L : ∀ k : Fin K,
      dM k * oscH (wL k) ≤
        ∫ θ in KL, (min 1 (M k.succ * g' θ) - min 1 (M k.castSucc * g' θ)) * (1 - Real.cos (g θ)) :=
    fun k => osc_slice_open_antitone hcL_gt (hM_pos k.castSucc).le (hM_lt k)
      (fun θ hθ => hdg_open θ (hKL_sub hθ)) (hg'_cont_open.mono hKL_sub)
      hg'_anti_KL (fun θ hθ => sub_pos.mpr (hL_gt θ hθ))
  have hslice_R : ∀ k : Fin K,
      dM k * oscH (wR k) ≤
        ∫ θ in KR, (min 1 (M k.succ * g' θ) - min 1 (M k.castSucc * g' θ)) * (1 - Real.cos (g θ)) :=
    fun k => osc_slice_open_monotone hcR_lt (hM_pos k.castSucc).le (hM_lt k)
      (fun θ hθ => hdg_open θ (hKR_sub hθ)) (hg'_cont_open.mono hKR_sub)
      hg'_mono_KR (fun θ hθ => sub_pos.mpr (hR_gt θ hθ))
  -- Integrability helpers on atomOpen cfg j (hence on KL, KR, supArc):
  have hg'_meas : Measurable g' := (atomicSlope_measurable cfg).sub measurable_const
  have hcos_meas : Measurable (fun θ => 1 - Real.cos (g θ)) :=
    measurable_const.sub (Real.continuous_cos.measurable.comp
      (((atomicPhase_measurable cfg).sub (measurable_const.mul measurable_id)).sub measurable_const))
  have hint_bdd : ∀ {S : Set ℝ}, MeasurableSet S → S ⊆ supArc → ∀ {f : ℝ → ℝ}, Measurable f →
      (∃ B : ℝ, 0 ≤ B ∧ ∀ θ ∈ supArc, 0 ≤ f θ ∧ f θ ≤ B) → IntegrableOn f S volume := by
    intro S hSm hS f hf ⟨B, _, hB⟩
    have hfin : volume S ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono fun _ h => (hS h).1)
    refine (integrableOn_const hfin (C := B)).mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSm] with θ hθ
    rw [Real.norm_of_nonneg (hB θ (hS hθ)).1]
    exact (hB θ (hS hθ)).2
  have hsupArc_m : MeasurableSet supArc :=
    measurableSet_Ioo.inter (measurableSet_lt measurable_const (atomicSlope_measurable cfg))
  have hmin_bounds : ∀ k : Fin (K + 1), ∀ θ ∈ supArc, 0 ≤ min (1 : ℝ) (M k * g' θ) ∧ min (1 : ℝ) (M k * g' θ) ≤ 1 := by
    intro k θ hθ
    exact ⟨le_min zero_le_one (mul_nonneg (hM_pos k).le (sub_pos.mpr hθ.2).le), min_le_left _ _⟩
  have hdiff_bounds : ∀ k : Fin K, ∀ θ ∈ supArc,
      0 ≤ min (1 : ℝ) (M k.succ * g' θ) - min (1 : ℝ) (M k.castSucc * g' θ) ∧
      min (1 : ℝ) (M k.succ * g' θ) - min (1 : ℝ) (M k.castSucc * g' θ) ≤ 1 := by
    intro k θ hθ
    have hmono_k : min (1 : ℝ) (M k.castSucc * g' θ) ≤ min (1 : ℝ) (M k.succ * g' θ) :=
      min_le_min le_rfl (mul_le_mul_of_nonneg_right (hM_lt k).le (sub_pos.mpr hθ.2).le)
    have hb0 := hmin_bounds k.castSucc θ hθ
    have hb1 := hmin_bounds k.succ θ hθ
    exact ⟨by linarith, by linarith⟩
  have hcos_bounds : ∀ θ ∈ supArc, 0 ≤ 1 - Real.cos (g θ) ∧ 1 - Real.cos (g θ) ≤ 2 := fun θ _ =>
    ⟨sub_nonneg.mpr (Real.cos_le_one _), by linarith [Real.neg_one_le_cos (g θ)]⟩
  have hw_sum : ∀ k : Fin K, dM k * (wL k + wR k) =
      ∫ θ in supArc, (min 1 (M k.succ * g' θ) - min 1 (M k.castSucc * g' θ)) := by
    intro k
    have hne : dM k ≠ 0 := (hdM_pos k).ne'
    have hmul : dM k * (wL k + wR k) =
        (∫ θ in KL, (min 1 (M k.succ * g' θ) - min 1 (M k.castSucc * g' θ))) +
          ∫ θ in KR, (min 1 (M k.succ * g' θ) - min 1 (M k.castSucc * g' θ)) := by
      dsimp only [wL, wR]; rw [← add_div, mul_div_cancel₀ _ hne]
    rw [hmul, ← MeasureTheory.setIntegral_congr_set hae]
    have hmeas_d : Measurable (fun θ => min 1 (M k.succ * g' θ) - min 1 (M k.castSucc * g' θ)) :=
      (measurable_const.min (measurable_const.mul hg'_meas)).sub
        (measurable_const.min (measurable_const.mul hg'_meas))
    exact (MeasureTheory.setIntegral_union hdisj measurableSet_Ioo
      (hint_bdd measurableSet_Ioo hKL_sup hmeas_d ⟨1, zero_le_one, hdiff_bounds k⟩)
      (hint_bdd measurableSet_Ioo hKR_sup hmeas_d ⟨1, zero_le_one, hdiff_bounds k⟩)).symm
  have hM0_union :
      (∫ θ in KL, min 1 (M 0 * g' θ)) + (∫ θ in KR, min 1 (M 0 * g' θ)) =
        ∫ θ in supArc, min 1 (M 0 * g' θ) := by
    rw [← MeasureTheory.setIntegral_congr_set hae]
    have hmeas0 : Measurable (fun θ => min 1 (M 0 * g' θ)) :=
      measurable_const.min (measurable_const.mul hg'_meas)
    exact (MeasureTheory.setIntegral_union hdisj measurableSet_Ioo
      (hint_bdd measurableSet_Ioo hKL_sup hmeas0 ⟨1, zero_le_one, hmin_bounds 0⟩)
      (hint_bdd measurableSet_Ioo hKR_sup hmeas0 ⟨1, zero_le_one, hmin_bounds 0⟩)).symm
  have htele_set : ∀ {S : Set ℝ}, MeasurableSet S → S ⊆ supArc →
      (∫ θ in S, min 1 (M 0 * g' θ) * (1 - Real.cos (g θ))) +
        (∑ k : Fin K, ∫ θ in S,
          (min 1 (M k.succ * g' θ) - min 1 (M k.castSucc * g' θ)) * (1 - Real.cos (g θ))) ≤
        ∫ θ in S, (1 - Real.cos (g θ)) := by
    intro S hSm hS
    have hint0 : IntegrableOn (fun θ => min 1 (M 0 * g' θ) * (1 - Real.cos (g θ))) S volume :=
      hint_bdd hSm hS ((measurable_const.min (measurable_const.mul hg'_meas)).mul hcos_meas)
        ⟨2, by norm_num, fun θ hθ =>
          ⟨mul_nonneg (hmin_bounds 0 θ hθ).1 (hcos_bounds θ hθ).1,
           by nlinarith [hmin_bounds 0 θ hθ, hcos_bounds θ hθ]⟩⟩
    have hintk : ∀ k : Fin K, IntegrableOn
        (fun θ => (min 1 (M k.succ * g' θ) - min 1 (M k.castSucc * g' θ)) * (1 - Real.cos (g θ))) S volume :=
      fun k => hint_bdd hSm hS
        (((measurable_const.min (measurable_const.mul hg'_meas)).sub
          (measurable_const.min (measurable_const.mul hg'_meas))).mul hcos_meas)
        ⟨2, by norm_num, fun θ hθ =>
          ⟨mul_nonneg (hdiff_bounds k θ hθ).1 (hcos_bounds θ hθ).1,
           by nlinarith [hdiff_bounds k θ hθ, hcos_bounds θ hθ]⟩⟩
    have hint_sum : IntegrableOn
        (fun θ => ∑ k : Fin K,
          (min 1 (M k.succ * g' θ) - min 1 (M k.castSucc * g' θ)) * (1 - Real.cos (g θ))) S volume :=
      integrable_finsetSum _ fun k _ => hintk k
    have hsum_eq :
        (∑ k : Fin K, ∫ θ in S,
          (min 1 (M k.succ * g' θ) - min 1 (M k.castSucc * g' θ)) * (1 - Real.cos (g θ))) =
        ∫ θ in S, ∑ k : Fin K,
          (min 1 (M k.succ * g' θ) - min 1 (M k.castSucc * g' θ)) * (1 - Real.cos (g θ)) :=
      (MeasureTheory.integral_finsetSum _ fun k _ => hintk k).symm
    rw [hsum_eq, ← MeasureTheory.integral_add hint0 hint_sum]
    refine MeasureTheory.setIntegral_mono_on (hint0.add hint_sum)
      (hint_bdd hSm hS hcos_meas ⟨2, by norm_num, hcos_bounds⟩) hSm fun θ hθ => ?_
    exact pointwise_telescoping_min M (g' θ) (1 - Real.cos (g θ)) (hcos_bounds θ (hS hθ)).1
  have hKL_total :
      (∫ θ in KL, min 1 (M 0 * g' θ)) - M 0 * (Real.sin (g cL) + 1) +
        (∑ k : Fin K, dM k * oscH (wL k)) ≤ ∫ θ in KL, (1 - Real.cos (g θ)) := by
    have hsum_L := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hslice_L k
    exact (add_le_add hbase_L hsum_L).trans (htele_set measurableSet_Ioo hKL_sup)
  have hKR_total :
      (∫ θ in KR, min 1 (M 0 * g' θ)) - M 0 * (1 - Real.sin (g cR)) +
        (∑ k : Fin K, dM k * oscH (wR k)) ≤ ∫ θ in KR, (1 - Real.cos (g θ)) := by
    have hsum_R := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hslice_R k
    exact (add_le_add hbase_R hsum_R).trans (htele_set measurableSet_Ioo hKR_sup)
  have hcos_union :
      (∫ θ in KL, (1 - Real.cos (g θ))) + (∫ θ in KR, (1 - Real.cos (g θ))) =
        ∫ θ in supArc, (1 - Real.cos (g θ)) := by
    rw [← MeasureTheory.setIntegral_congr_set hae]
    exact (MeasureTheory.setIntegral_union hdisj measurableSet_Ioo
      (hint_bdd measurableSet_Ioo hKL_sup hcos_meas ⟨2, by norm_num, hcos_bounds⟩)
      (hint_bdd measurableSet_Ioo hKR_sup hcos_meas ⟨2, by norm_num, hcos_bounds⟩)).symm
  refine ⟨wL, wR, hw_nn, hw_sum, ?_⟩
  have hsum_osc_comb :
      (∑ k : Fin K, dM k * (oscH (wL k) + oscH (wR k))) =
        (∑ k : Fin K, dM k * oscH (wL k)) + (∑ k : Fin K, dM k * oscH (wR k)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => mul_add _ _ _
  have hτ0_nn : 0 ≤ 1 + coupledBandTau (sched.s 0) := by linarith [hτ_pos 0]
  have hδ_mul :
      ((1 + coupledBandTau (sched.s 0)) / (n : ℝ)) * δsin ≤
        ((1 + coupledBandTau (sched.s 0)) / (n : ℝ)) * (Δsub - oscH Δsub) :=
    mul_le_mul_of_nonneg_left hsub_coupled.1 (div_nonneg hτ0_nn hn_pos.le)
  have hpen_eq :
      (1 / (n : ℝ)) * (Δsub - δsin) - M 0 * (Real.sin (g cL) + 1) - M 0 * (1 - Real.sin (g cR)) =
        (1 / (n : ℝ)) * Δsub - ((1 + coupledBandTau (sched.s 0)) / (n : ℝ)) * δsin - 2 * M 0 := by
    dsimp only [M, δsin]
    field_simp [hn_pos.ne']
    ring
  have halg_sub :
      (1 / (n : ℝ)) * Δsub - ((1 + coupledBandTau (sched.s 0)) / (n : ℝ)) * (Δsub - oscH Δsub) =
        (1 / (n : ℝ)) * ((1 + coupledBandTau (sched.s 0)) * oscH Δsub -
          coupledBandTau (sched.s 0) * Δsub) := by
    field_simp [hn_pos.ne']
    ring
  linarith [hsub_coupled.2, hKL_total, hKR_total, hM0_union, hcos_union,
    hsum_osc_comb, hδ_mul, hpen_eq, halg_sub]

/-- **General coupled crossing-point + `K`-band oscillatory cosine-integral upper bound**:
for any `ValidBandSchedule K` (`s₀ > s₁ > … > s_K > 1`), any `N`-atomic singular inner
configuration `cfg` with `1 ≤ n` and `N ≤ n`, and any phase shift `θ₀ : ℝ`,
`(1 / (2π)) ∫_{t₀}^{t₀+2π} cos(atomicPhase cfg θ - n θ - θ₀) dθ` is bounded above by
`coupledMultiBandProfile sched.s (max (1 / 2) (slopeCumul cfg n 1))`. -/
theorem atomic_cos_integral_le_coupledMultiBand {K : ℕ} (sched : ValidBandSchedule K)
    (cfg : AtomicConfig) (n : ℕ) (hn : 1 ≤ n) (hN : cfg.N ≤ n) (θ₀ : ℝ) :
    (1 / (2 * Real.pi)) *
      ∫ θ in cfg.firstAngle..(cfg.firstAngle + 2 * Real.pi),
        Real.cos (atomicPhase cfg θ - (n : ℝ) * θ - θ₀) ≤
      coupledMultiBandProfile sched.s (max (1 / 2 : ℝ) (slopeCumul cfg n 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  set J := Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi)
  let M : Fin (K + 1) → ℝ := fun k => coupledBandTau (sched.s k) / (n : ℝ)
  let g : ℝ → ℝ := fun θ => atomicPhase cfg θ - (n : ℝ) * θ - θ₀
  let g' : ℝ → ℝ := fun θ => atomicSlope cfg θ - (n : ℝ)
  let sublevelSet : Set ℝ := {θ ∈ J | atomicSlope cfg θ < (n : ℝ)}
  let superlevelSet : Set ℝ := {θ ∈ J | (n : ℝ) < atomicSlope cfg θ}
  let subArc : Fin cfg.N → Set ℝ := fun j => {θ ∈ atomOpen cfg j | atomicSlope cfg θ < (n : ℝ)}
  let supArc : Fin cfg.N → Set ℝ := fun j => {θ ∈ atomOpen cfg j | (n : ℝ) < atomicSlope cfg θ}
  let Δsub : Fin cfg.N → ℝ := fun j => ∫ θ in subArc j, ((n : ℝ) - atomicSlope cfg θ)
  have hcos_meas : Measurable (fun θ => Real.cos (g θ)) :=
    Real.continuous_cos.measurable.comp
      (((atomicPhase_measurable cfg).sub (measurable_const.mul measurable_id)).sub measurable_const)
  have hcos_int : IntegrableOn (fun θ => Real.cos (g θ)) J volume := by
    refine (integrableOn_const measure_Ioo_lt_top.ne (C := (1 : ℝ))).mono'
      hcos_meas.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun θ => Real.abs_cos_le_one (g θ)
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
    field_simp [hpi.ne']; ring
  rw [hcos_eq]
  -- Partition sublevelSet and superlevelSet across atomOpen cfg j:
  have hsubArc_m : ∀ j, MeasurableSet (subArc j) := fun j =>
    measurableSet_Ioo.inter (measurableSet_lt (atomicSlope_measurable cfg) measurable_const)
  have hsupArc_m : ∀ j, MeasurableSet (supArc j) := fun j =>
    measurableSet_Ioo.inter (measurableSet_lt measurable_const (atomicSlope_measurable cfg))
  have hsubArc_disj : Pairwise (fun i j : Fin cfg.N => Disjoint (subArc i) (subArc j)) := fun i j hij =>
    (atomOpen_pairwiseDisjoint cfg hij).mono (fun _ h => h.1) (fun _ h => h.1)
  have hsupArc_disj : Pairwise (fun i j : Fin cfg.N => Disjoint (supArc i) (supArc j)) := fun i j hij =>
    (atomOpen_pairwiseDisjoint cfg hij).mono (fun _ h => h.1) (fun _ h => h.1)
  have hsub_ae : (⋃ j : Fin cfg.N, subArc j) =ᵐ[volume] sublevelSet := by
    have hunion : (⋃ j : Fin cfg.N, subArc j) =
        (⋃ j : Fin cfg.N, atomOpen cfg j) ∩ {θ : ℝ | atomicSlope cfg θ < (n : ℝ)} := by
      ext θ; simp [subArc]
    exact hunion ▸ (iUnion_atomOpen_ae_eq cfg).inter Filter.EventuallyEq.rfl
  have hsup_ae : (⋃ j : Fin cfg.N, supArc j) =ᵐ[volume] superlevelSet := by
    have hunion : (⋃ j : Fin cfg.N, supArc j) =
        (⋃ j : Fin cfg.N, atomOpen cfg j) ∩ {θ : ℝ | (n : ℝ) < atomicSlope cfg θ} := by
      ext θ; simp [supArc]
    exact hunion ▸ (iUnion_atomOpen_ae_eq cfg).inter Filter.EventuallyEq.rfl
  have hdisj_sets : Disjoint sublevelSet superlevelSet := by
    rw [Set.disjoint_left]; intro θ h1 h2; linarith [h1.2, h2.2]
  have hsup_m : MeasurableSet superlevelSet :=
    measurableSet_Ioo.inter (measurableSet_lt measurable_const (atomicSlope_measurable cfg))
  have htotal_ge_sum :
      ∑ j : Fin cfg.N, ((∫ θ in subArc j, (1 - Real.cos (g θ))) +
          ∫ θ in supArc j, (1 - Real.cos (g θ))) ≤
        ∫ θ in J, (1 - Real.cos (g θ)) := by
    rw [Finset.sum_add_distrib,
      ← MeasureTheory.integral_iUnion_fintype hsubArc_m hsubArc_disj
        (fun j => h1mcos_int.mono_set fun _ h => atomOpen_subset cfg j h.1),
      ← MeasureTheory.integral_iUnion_fintype hsupArc_m hsupArc_disj
        (fun j => h1mcos_int.mono_set fun _ h => atomOpen_subset cfg j h.1),
      MeasureTheory.setIntegral_congr_set hsub_ae,
      MeasureTheory.setIntegral_congr_set hsup_ae,
      ← MeasureTheory.setIntegral_union hdisj_sets hsup_m
        (h1mcos_int.mono_set fun _ h => h.1) (h1mcos_int.mono_set fun _ h => h.1)]
    exact MeasureTheory.setIntegral_mono_set h1mcos_int
      (Filter.Eventually.of_forall fun θ => sub_nonneg.mpr (Real.cos_le_one _))
      (Filter.Eventually.of_forall fun θ => by rintro (h | h) <;> exact h.1)
  choose wL wR hw_nn hw_sum hatom using fun j => atomOpen_coupled_multiband_loss sched cfg n hn j θ₀
  have hsum_atoms := (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hatom j).trans htotal_ge_sum
  -- Identify ∑ j, Δsub j = 2 * π * n * (1 - x):
  set x : ℝ := slopeCumul cfg n 1
  obtain ⟨hx_nn, hx_le_one⟩ := slopeCumul_mem_Icc cfg n
  have hΔsub_nn : ∀ j : Fin cfg.N, 0 ≤ Δsub j := fun j =>
    MeasureTheory.setIntegral_nonneg (hsubArc_m j) fun θ hθ => sub_nonneg.mpr hθ.2.le
  have hdiff_int_subArc : ∀ j : Fin cfg.N,
      IntegrableOn (fun θ => (n : ℝ) - atomicSlope cfg θ) (subArc j) volume := by
    intro j
    have hfin : volume (subArc j) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono fun _ h => atomOpen_subset cfg j h.1)
    refine (integrableOn_const hfin (C := (n : ℝ))).mono'
      (measurable_const.sub (atomicSlope_measurable cfg)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (hsubArc_m j)] with θ hθ
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hθ.2.le)]
    linarith [atomicSlope_nonneg cfg θ]
  have hΔsub_sum : ∑ j : Fin cfg.N, Δsub j = 2 * Real.pi * (n : ℝ) * (1 - x) := by
    have hsum_sub : ∑ j : Fin cfg.N, Δsub j = ∫ θ in sublevelSet, ((n : ℝ) - atomicSlope cfg θ) := by
      rw [← MeasureTheory.setIntegral_congr_set hsub_ae,
        MeasureTheory.integral_iUnion_fintype hsubArc_m hsubArc_disj hdiff_int_subArc]
    rw [hsum_sub]
    have hcum := slopeCumul_eq_integral_min cfg n hn (by norm_num : (0 : ℝ) ≤ 1)
    have hmin_int : IntegrableOn (fun θ => min (1 : ℝ) (atomicSlope cfg θ / (n : ℝ))) J volume := by
      refine (integrableOn_const measure_Ioo_lt_top.ne (C := (1 : ℝ))).mono'
        (measurable_const.min ((atomicSlope_measurable cfg).div_const _)).aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun θ => ?_
      rw [Real.norm_of_nonneg (le_min zero_le_one (div_nonneg (atomicSlope_nonneg cfg θ) hn_pos.le))]
      exact min_le_left _ _
    have hsub_int :
        (∫ θ in J, (1 - min (1 : ℝ) (atomicSlope cfg θ / (n : ℝ)))) = 2 * Real.pi * (1 - x) := by
      rw [MeasureTheory.integral_sub (integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne) hmin_int,
        hvolJ]
      rw [show x = slopeCumul cfg n 1 from rfl, hcum]
      field_simp [hpi.ne']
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
      · have hge : (1 : ℝ) ≤ atomicSlope cfg θ / (n : ℝ) := (one_le_div hn_pos).mpr (not_lt.mp hlt)
        simp only [Set.indicator, Set.mem_ofPred_eq, hlt, ↓reduceIte, min_eq_left hge, sub_self]
    rw [hfn, MeasureTheory.setIntegral_indicator hset] at hsub_int
    change (∫ θ in sublevelSet, (1 / (n : ℝ)) * ((n : ℝ) - atomicSlope cfg θ)) =
        2 * Real.pi * (1 - x) at hsub_int
    rw [MeasureTheory.integral_const_mul] at hsub_int
    have hmul := congrArg (fun z => (n : ℝ) * z) hsub_int
    field_simp [hn_pos.ne'] at hmul
    linarith
  have hjensen_sub := jensen_pad_fin hN hn Δsub hΔsub_nn
  rw [hΔsub_sum, show 2 * Real.pi * (n : ℝ) * (1 - x) / (n : ℝ) = 2 * Real.pi * (1 - x) by
    field_simp [hn_pos.ne']] at hjensen_sub
  -- Identify u k = τ_k * (slopeCumul cfg n (s_k²) - x) and the superlevel integrals:
  let u : Fin (K + 1) → ℝ := fun k =>
    coupledBandTau (sched.s k) * (slopeCumul cfg n ((sched.s k) ^ 2) - x)
  have hmin_int_sup : ∀ k : Fin (K + 1),
      IntegrableOn (fun θ => min 1 (M k * g' θ)) superlevelSet volume := by
    intro k
    have hMk : 0 < M k := div_pos (coupledBandTau_pos (sched.one_lt k)) hn_pos
    have hfin : volume superlevelSet ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono fun _ h => h.1)
    refine (integrableOn_const hfin (C := (1 : ℝ))).mono'
      (measurable_const.min (measurable_const.mul
        ((atomicSlope_measurable cfg).sub measurable_const))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hsup_m] with θ hθ
    rw [Real.norm_of_nonneg (le_min zero_le_one (mul_nonneg hMk.le (sub_pos.mpr hθ.2).le))]
    exact min_le_left _ _
  have hM_sum_eq : ∀ k : Fin (K + 1),
      (∑ j : Fin cfg.N, ∫ θ in supArc j, min 1 (M k * g' θ)) = 2 * Real.pi * u k := by
    intro k
    rw [← MeasureTheory.integral_iUnion_fintype hsupArc_m hsupArc_disj
        (fun j => (hmin_int_sup k).mono_set fun _ h => ⟨atomOpen_subset cfg j h.1, h.2⟩),
      MeasureTheory.setIntegral_congr_set hsup_ae]
    dsimp only [superlevelSet, J, M, g', u, x]
    rw [superlevel_integral_min_eq cfg n hn (sched.one_lt k)]
    ring
  have hw_total : ∀ k : Fin K,
      (M k.succ - M k.castSucc) * (∑ j : Fin cfg.N, (wL j k + wR j k)) =
        2 * Real.pi * (u k.succ - u k.castSucc) := by
    intro k
    rw [Finset.mul_sum]
    have hsum_eq : (∑ j : Fin cfg.N, (M k.succ - M k.castSucc) * (wL j k + wR j k)) =
        ∑ j : Fin cfg.N, ∫ θ in supArc j, (min 1 (M k.succ * g' θ) - min 1 (M k.castSucc * g' θ)) :=
      Finset.sum_congr rfl fun j _ => hw_sum j k
    rw [hsum_eq]
    have hsplit :
        (∑ j : Fin cfg.N, ∫ θ in supArc j, (min 1 (M k.succ * g' θ) - min 1 (M k.castSucc * g' θ))) =
          (∑ j : Fin cfg.N, ∫ θ in supArc j, min 1 (M k.succ * g' θ)) -
            (∑ j : Fin cfg.N, ∫ θ in supArc j, min 1 (M k.castSucc * g' θ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact MeasureTheory.integral_sub
        ((hmin_int_sup k.succ).mono_set fun _ h => ⟨atomOpen_subset cfg j h.1, h.2⟩)
        ((hmin_int_sup k.castSucc).mono_set fun _ h => ⟨atomOpen_subset cfg j h.1, h.2⟩)
    rw [hsplit, hM_sum_eq k.succ, hM_sum_eq k.castSucc]
    ring
  have hu_mono : ∀ k : Fin K, u k.castSucc ≤ u k.succ := by
    intro k
    have hdM : 0 < M k.succ - M k.castSucc :=
      sub_pos.mpr (div_lt_div_of_pos_right
        (coupledBandTau_lt_of_gt (sched.one_lt k.succ) (sched.hanti k.castSucc_lt_succ)) hn_pos)
    have hsum_nn : 0 ≤ ∑ j : Fin cfg.N, (wL j k + wR j k) :=
      Finset.sum_nonneg fun j _ => add_nonneg (hw_nn j k).1 (hw_nn j k).2
    have hprod_nn : 0 ≤ 2 * Real.pi * (u k.succ - u k.castSucc) :=
      (hw_total k) ▸ mul_nonneg hdM.le hsum_nn
    nlinarith
  have hu_ge : ∀ k : Fin (K + 1), x / (sched.s k + 1) ≤ u k := by
    intro k
    set sk := sched.s k
    have hsk : 1 < sk := sched.one_lt k
    have hτk : 0 < coupledBandTau sk := coupledBandTau_pos hsk
    have hode := slopeCumul_ge_sqrt cfg n hn (sk ^ 2) (by nlinarith)
    rw [Real.sqrt_sq (by linarith)] at hode
    have hmul : coupledBandTau sk * (sk * x - x) ≤ u k := by
      dsimp only [u]
      exact mul_le_mul_of_nonneg_left (by linarith) hτk.le
    have hident : coupledBandTau sk * (sk * x - x) = x / (sk + 1) := by
      unfold coupledBandTau
      have h1 : sk + 1 ≠ 0 := by linarith
      have h2 : sk ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [h1, h2]; ring
    linarith
  have hband_jensen : ∀ k : Fin K,
      2 * (coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)) *
          oscH (Real.pi * ((u k.succ - u k.castSucc) /
            (coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)))) ≤
        ∑ j : Fin cfg.N, (M k.succ - M k.castSucc) * (oscH (wL j k) + oscH (wR j k)) := by
    intro k
    set dτ := coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)
    have hdτ : 0 < dτ := sub_pos.mpr
      (coupledBandTau_lt_of_gt (sched.one_lt k.succ) (sched.hanti k.castSucc_lt_succ))
    have hdM_eq : M k.succ - M k.castSucc = dτ / (n : ℝ) := by dsimp [M, dτ]; ring
    rw [← Finset.mul_sum, hdM_eq]
    have hjen := jensen_pad_two_fin hN hn (fun j => wL j k) (fun j => wR j k)
      (fun j => (hw_nn j k).1) (fun j => (hw_nn j k).2)
    have havg :
        (∑ j : Fin cfg.N, (wL j k + wR j k)) / (2 * (n : ℝ)) =
          Real.pi * ((u k.succ - u k.castSucc) / dτ) := by
      have hwt := hw_total k
      rw [hdM_eq] at hwt
      field_simp [hn_pos.ne', hdτ.ne'] at hwt ⊢
      linarith
    rw [havg] at hjen
    have hmul := mul_le_mul_of_nonneg_left hjen (by positivity : 0 ≤ dτ / (n : ℝ))
    have hlhs : (dτ / (n : ℝ)) * ((2 * (n : ℝ)) * oscH (Real.pi * ((u k.succ - u k.castSucc) / dτ))) =
        2 * dτ * oscH (Real.pi * ((u k.succ - u k.castSucc) / dτ)) := by
      field_simp [hn_pos.ne']
    rwa [hlhs] at hmul
  -- Combine all summed terms and divide by 2 * π:
  have hN_le : (cfg.N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hN
  have hM0_pos : 0 < M 0 := div_pos (coupledBandTau_pos (sched.one_lt 0)) hn_pos
  have hpen_sum : ∑ _j : Fin cfg.N, (2 * M 0) ≤ 2 * coupledBandTau (sched.s 0) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [M]
    have h1 : (cfg.N : ℝ) * (2 * (coupledBandTau (sched.s 0) / (n : ℝ))) ≤
        (n : ℝ) * (2 * (coupledBandTau (sched.s 0) / (n : ℝ))) :=
      mul_le_mul_of_nonneg_right hN_le (by positivity)
    have h2 : (n : ℝ) * (2 * (coupledBandTau (sched.s 0) / (n : ℝ))) = 2 * coupledBandTau (sched.s 0) := by
      field_simp [hn_pos.ne']
    linarith
  have hτ0_nn : 0 ≤ 1 + coupledBandTau (sched.s 0) :=
    by linarith [coupledBandTau_pos (sched.one_lt 0)]
  have hsub_sum_ge :
      (1 + coupledBandTau (sched.s 0)) * oscH (2 * Real.pi * (1 - x)) -
          2 * Real.pi * coupledBandTau (sched.s 0) * (1 - x) ≤
        ∑ j : Fin cfg.N, (1 / (n : ℝ)) *
          ((1 + coupledBandTau (sched.s 0)) * oscH (Δsub j) -
            coupledBandTau (sched.s 0) * Δsub j) := by
    rw [← Finset.mul_sum]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hΔsub_sum]
    have h1 := mul_le_mul_of_nonneg_left hjensen_sub hτ0_nn
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    have hsimp :
        (1 / (n : ℝ)) * ((1 + coupledBandTau (sched.s 0)) * ((n : ℝ) * oscH (2 * Real.pi * (1 - x)))) =
          (1 + coupledBandTau (sched.s 0)) * oscH (2 * Real.pi * (1 - x)) := by
      field_simp [hn_pos.ne']
    have hsimp2 :
        (1 / (n : ℝ)) * (coupledBandTau (sched.s 0) * (2 * Real.pi * (n : ℝ) * (1 - x))) =
          2 * Real.pi * coupledBandTau (sched.s 0) * (1 - x) := by
      field_simp [hn_pos.ne']
    linarith
  have hbands_sum_ge :
      (∑ k : Fin K,
        2 * (coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)) *
          oscH (Real.pi * ((u k.succ - u k.castSucc) /
            (coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc))))) ≤
        ∑ j : Fin cfg.N, ∑ k : Fin K, (M k.succ - M k.castSucc) * (oscH (wL j k) + oscH (wR j k)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun k _ => hband_jensen k
  have hsum_expand :
      (∑ j : Fin cfg.N,
        ((1 / (n : ℝ)) * ((1 + coupledBandTau (sched.s 0)) * oscH (Δsub j) -
            coupledBandTau (sched.s 0) * Δsub j) +
          (∫ θ in supArc j, min 1 (M 0 * g' θ)) - 2 * M 0 +
          (∑ k : Fin K, (M k.succ - M k.castSucc) * (oscH (wL j k) + oscH (wR j k))))) =
      (∑ j : Fin cfg.N, (1 / (n : ℝ)) * ((1 + coupledBandTau (sched.s 0)) * oscH (Δsub j) -
          coupledBandTau (sched.s 0) * Δsub j)) +
        (∑ j : Fin cfg.N, ∫ θ in supArc j, min 1 (M 0 * g' θ)) -
        (∑ _j : Fin cfg.N, (2 * M 0)) +
        (∑ j : Fin cfg.N, ∑ k : Fin K, (M k.succ - M k.castSucc) * (oscH (wL j k) + oscH (wR j k))) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum_expand, hM_sum_eq 0] at hsum_atoms
  have htotal_2pi :
      (1 + coupledBandTau (sched.s 0)) * oscH (2 * Real.pi * (1 - x)) -
          2 * Real.pi * coupledBandTau (sched.s 0) * (1 - x) +
          2 * Real.pi * u 0 - 2 * coupledBandTau (sched.s 0) +
          (∑ k : Fin K,
            2 * (coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)) *
              oscH (Real.pi * ((u k.succ - u k.castSucc) /
                (coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc))))) ≤
        ∫ θ in J, (1 - Real.cos (g θ)) := by
    linarith [hsum_atoms, hsub_sum_ge, hpen_sum, hbands_sum_ge]
  have habel_ray := multiband_abel_ray_bound sched ⟨hx_nn, hx_le_one⟩ u hu_ge hu_mono
  have habel_2pi := mul_le_mul_of_nonneg_left habel_ray (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  have habel_simp :
      2 * Real.pi *
        (u 0 + ∑ k : Fin K,
          ((coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)) / Real.pi) *
            oscH (Real.pi * ((u k.succ - u k.castSucc) /
              (coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc))))) =
      2 * Real.pi * u 0 + ∑ k : Fin K,
        2 * (coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)) *
          oscH (Real.pi * ((u k.succ - u k.castSucc) /
            (coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)))) := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [hpi.ne']
  rw [habel_simp] at habel_2pi
  have hdiv_bound := mul_le_mul_of_nonneg_left
    (show (1 + coupledBandTau (sched.s 0)) * oscH (2 * Real.pi * (1 - x)) -
        2 * Real.pi * coupledBandTau (sched.s 0) * (1 - x) - 2 * coupledBandTau (sched.s 0) +
        2 * Real.pi * (x / (sched.s (Fin.last K) + 1) -
          ∑ k : Fin K,
            (2 * (coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)) / Real.pi) *
              Real.sin ((coupledBandFreq (sched.s k.castSucc) (sched.s k.succ) / 2) * Real.pi * x)) ≤
      ∫ θ in J, (1 - Real.cos (g θ)) by linarith [htotal_2pi, habel_2pi])
    (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
  -- Split on 1 / 2 ≤ x vs x < 1 / 2:
  have hsLast_pos : 0 < sched.s (Fin.last K) + 1 := by linarith [sched.hlast]
  by_cases hx_half : (1 / 2 : ℝ) ≤ x
  · rw [max_eq_right hx_half]
    have hle_pi : 2 * Real.pi * (1 - x) ≤ Real.pi := by nlinarith
    rw [oscH_eq_sub_two_sin hle_pi] at hdiv_bound
    have hsin_id : Real.sin (2 * Real.pi * (1 - x) / 2) = Real.sin (Real.pi * x) := by
      have harg : 2 * Real.pi * (1 - x) / 2 = Real.pi - Real.pi * x := by ring
      rw [harg, Real.sin_pi_sub]
    rw [hsin_id] at hdiv_bound
    unfold coupledMultiBandProfile
    dsimp only
    have halg : ∀ (p τ sL sv S : ℝ), p ≠ 0 → sL + 1 ≠ 0 →
        1 - (1 / (2 * p)) *
          ((1 + τ) * (2 * p * (1 - x) - 2 * sv) -
            2 * p * τ * (1 - x) - 2 * τ +
            2 * p * (x / (sL + 1) - S)) =
        (sL / (sL + 1)) * x + τ / p + ((1 + τ) / p) * sv + S := by
      intro p τ sL sv S hp hsL
      field_simp [hp, hsL]
      ring
    have halg_inst := halg Real.pi (coupledBandTau (sched.s 0)) (sched.s (Fin.last K))
      (Real.sin (Real.pi * x))
      (∑ k : Fin K,
        (2 * (coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)) / Real.pi) *
          Real.sin ((coupledBandFreq (sched.s k.castSucc) (sched.s k.succ) / 2) * Real.pi * x))
      hpi.ne' hsLast_pos.ne'
    linarith only [hdiv_bound, halg_inst]
  · have hx_lt : x ≤ 1 / 2 := (not_le.mp hx_half).le
    rw [max_eq_left hx_lt]
    have hge_pi : Real.pi ≤ 2 * Real.pi * (1 - x) := by nlinarith only [hpi, hx_lt]
    rw [oscH_eq_sub_two hge_pi] at hdiv_bound
    have hlin_le :
        (sched.s (Fin.last K) / (sched.s (Fin.last K) + 1)) * x ≤
          (sched.s (Fin.last K) / (sched.s (Fin.last K) + 1)) * (1 / 2 : ℝ) := by
      refine mul_le_mul_of_nonneg_left hx_lt ?_
      exact div_nonneg (by linarith [sched.hlast]) hsLast_pos.le
    have hsum_sin_le :
        (∑ k : Fin K,
          (2 * (coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)) / Real.pi) *
            Real.sin ((coupledBandFreq (sched.s k.castSucc) (sched.s k.succ) / 2) * Real.pi * x)) ≤
        ∑ k : Fin K,
          (2 * (coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)) / Real.pi) *
            Real.sin ((coupledBandFreq (sched.s k.castSucc) (sched.s k.succ) / 2) * Real.pi * (1 / 2 : ℝ)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      set ck := coupledBandFreq (sched.s k.castSucc) (sched.s k.succ)
      set dτ := coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)
      have hck_pos : 0 < ck := coupledBandFreq_pos (sched.one_lt k.castSucc) (sched.one_lt k.succ)
      have hck_le : ck ≤ 1 := sched.hfreq_le k
      have hdτ_pos : 0 < dτ := sub_pos.mpr
        (coupledBandTau_lt_of_gt (sched.one_lt k.succ) (sched.hanti k.castSucc_lt_succ))
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
      · have h0 : 0 ≤ (ck / 2) * Real.pi * x :=
          mul_nonneg (mul_nonneg (by linarith only [hck_pos]) hpi.le) hx_nn
        linarith only [hpi, h0]
      · calc (ck / 2) * Real.pi * (1 / 2 : ℝ)
            ≤ (1 / 2 : ℝ) * Real.pi * (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hck_le]) hpi.le) (by norm_num)
          _ ≤ Real.pi / 2 := by linarith only [hpi]
      · exact mul_le_mul_of_nonneg_left hx_lt (mul_nonneg (by linarith only [hck_pos]) hpi.le)
    unfold coupledMultiBandProfile
    dsimp only
    have hsin_half : Real.sin (Real.pi * (1 / 2 : ℝ)) = 1 := by
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [hsin_half, mul_one]
    have halg : ∀ (p τ sL S : ℝ), p ≠ 0 → sL + 1 ≠ 0 →
        1 - (1 / (2 * p)) *
          ((1 + τ) * (2 * p * (1 - x) - 2) -
            2 * p * τ * (1 - x) - 2 * τ +
            2 * p * (x / (sL + 1) - S)) =
        (sL / (sL + 1)) * x + τ / p + (1 + τ) / p + S := by
      intro p τ sL S hp hsL
      field_simp [hp, hsL]
      ring
    have halg_inst := halg Real.pi (coupledBandTau (sched.s 0)) (sched.s (Fin.last K))
      (∑ k : Fin K,
        (2 * (coupledBandTau (sched.s k.succ) - coupledBandTau (sched.s k.castSucc)) / Real.pi) *
          Real.sin ((coupledBandFreq (sched.s k.castSucc) (sched.s k.succ) / 2) * Real.pi * x))
      hpi.ne' hsLast_pos.ne'
    linarith only [hdiv_bound, halg_inst, hlin_le, hsum_sin_le]

/-- Uniform tangent-line upper bound independent of `cfg` and `θ₀`, evaluated at any fixed
basepoint `x₀ ∈ [1 / 2, 1]`. -/
theorem atomic_cos_integral_le_coupledMultiBand_tangent {K : ℕ} (sched : ValidBandSchedule K)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (1 / 2 : ℝ) 1)
    (cfg : AtomicConfig) (n : ℕ) (hn : 1 ≤ n) (hN : cfg.N ≤ n) (θ₀ : ℝ) :
    (1 / (2 * Real.pi)) *
      ∫ θ in cfg.firstAngle..(cfg.firstAngle + 2 * Real.pi),
        Real.cos (atomicPhase cfg θ - (n : ℝ) * θ - θ₀) ≤
      coupledMultiBandProfile sched.s x₀ +
        max (coupledMultiBandProfileDeriv sched.s x₀ * ((1 / 2 : ℝ) - x₀))
            (coupledMultiBandProfileDeriv sched.s x₀ * (1 - x₀)) := by
  have hbase := atomic_cos_integral_le_coupledMultiBand sched cfg n hn hN θ₀
  set y : ℝ := max (1 / 2 : ℝ) (slopeCumul cfg n 1)
  obtain ⟨_, hx_le_one⟩ := slopeCumul_mem_Icc cfg n
  have hy_lo : (1 / 2 : ℝ) ≤ y := le_max_left _ _
  have hy_hi : y ≤ 1 := max_le (by norm_num) hx_le_one
  have htan := coupledMultiBandProfile_le_tangent sched
    (x := y) (x₀ := x₀) ⟨by linarith, hy_hi⟩ ⟨by linarith [hx₀.1], hx₀.2⟩
  set D : ℝ := coupledMultiBandProfileDeriv sched.s x₀
  have hlin : D * (y - x₀) ≤ max (D * ((1 / 2 : ℝ) - x₀)) (D * (1 - x₀)) := by
    rcases le_or_gt 0 D with hD | hD
    · exact (mul_le_mul_of_nonneg_left (by linarith) hD).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left (by linarith) hD.le).trans (le_max_left _ _)
  linarith

end KrzyzUniformBound
