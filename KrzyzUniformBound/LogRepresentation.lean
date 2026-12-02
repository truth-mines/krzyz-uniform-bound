module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Holomorphic Negative-Logarithm Representation on the Unit Disk

Every bounded nonvanishing holomorphic function `f : 𝔻 → ℂ` with `‖f z‖ ≤ 1` is either constant
(so all derivatives of order `n ≥ 1` vanish at the origin) or admits a representation
`f z = ζ * exp (-p z)` with `‖ζ‖ = 1`, `p` holomorphic on `𝔻`, `(p 0).im = 0`, and
`0 < (p z).re` for all `z ∈ 𝔻`.
-/

set_option autoImplicit false

@[expose] public section

namespace KrzyzUniformBound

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
  by_cases hmax : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, ‖f z₀‖ = 1
  · left
    rcases hmax with ⟨z₀, hz₀, hnorm⟩
    have hisMax : IsMaxOn (norm ∘ f) (Metric.ball (0 : ℂ) 1) z₀ := by
      intro z hz
      change ‖f z‖ ≤ ‖f z₀‖
      rw [hnorm]
      exact hf_le z hz
    have hconst : Set.EqOn f (Function.const ℂ (f z₀)) (Metric.ball (0 : ℂ) 1) :=
      Complex.eq_const_of_exists_max hf_diff hz₀ hisMax
    have hfeq : f =ᶠ[nhds (0 : ℂ)] fun _ => f z₀ :=
      Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) hconst
    intro n hn
    rw [hfeq.iteratedDeriv_eq n, iteratedDeriv_const, ite_eq_right (by omega)]
  · right
    push Not at hmax
    have hf_lt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ < 1 := fun z hz =>
      lt_of_le_of_ne (hf_le z hz) (hmax z hz)
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
    have hf0_ne : f 0 ≠ 0 := hf_nz 0 h0_mem
    have hnorm0_pos : 0 < ‖f 0‖ := norm_pos_iff.mpr hf0_ne
    have hnorm0_ne : (‖f 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm0_pos.ne'
    let ζ : ℂ := f 0 / (‖f 0‖ : ℂ)
    have hζ_norm : ‖ζ‖ = 1 := by
      simp [ζ, div_self hnorm0_pos.ne']
    have hlogderiv_diff :
        DifferentiableOn ℂ (fun z => deriv f z / f z) (Metric.ball (0 : ℂ) 1) :=
      (hf_diff.deriv Metric.isOpen_ball).div hf_diff hf_nz
    obtain ⟨q, hq0, hq_deriv⟩ := hlogderiv_diff.isExactOn_ball.with_val_at 0 0
    have hq_diff : DifferentiableOn ℂ q (Metric.ball (0 : ℂ) 1) := fun z hz =>
      (hq_deriv z hz).differentiableAt.differentiableWithinAt
    let G : ℂ → ℂ := fun z => f z * Complex.exp (-q z)
    have hG_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt G 0 z := by
      intro z hz
      have hf_at : HasDerivAt f (deriv f z) z :=
        (hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
      have hexp_at :
          HasDerivAt (fun w => Complex.exp (-q w))
            (Complex.exp (-q z) * -(deriv f z / f z)) z :=
        ((hq_deriv z hz).neg).cexp
      have hmul := hf_at.mul hexp_at
      have hzero :
          deriv f z * Complex.exp (-q z) +
              f z * (Complex.exp (-q z) * -(deriv f z / f z)) = 0 := by
        have hcancel : f z * (deriv f z / f z) = deriv f z :=
          mul_div_cancel₀ (deriv f z) (hf_nz z hz)
        calc
          deriv f z * Complex.exp (-q z) +
              f z * (Complex.exp (-q z) * -(deriv f z / f z))
              = (deriv f z - f z * (deriv f z / f z)) * Complex.exp (-q z) := by ring
          _ = (deriv f z - deriv f z) * Complex.exp (-q z) := by rw [hcancel]
          _ = 0 := by ring
      rw [hzero] at hmul
      exact hmul
    have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) := fun z hz =>
      (hG_deriv z hz).differentiableAt.differentiableWithinAt
    have hG_deriv_eq_zero : Set.EqOn (deriv G) 0 (Metric.ball (0 : ℂ) 1) := fun z hz =>
      (hG_deriv z hz).deriv
    have hG_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, G z = f 0 := by
      intro z hz
      have hconst :=
        Metric.isOpen_ball.is_const_of_deriv_eq_zero
          (convex_ball (0 : ℂ) 1).isPreconnected hG_diff hG_deriv_eq_zero hz h0_mem
      simpa [G, hq0] using hconst
    let p : ℂ → ℂ := fun z => ((-Real.log ‖f 0‖ : ℝ) : ℂ) - q z
    have hp_diff : DifferentiableOn ℂ p (Metric.ball (0 : ℂ) 1) :=
      (differentiableOn_const _).sub hq_diff
    have hp0_im : (p 0).im = 0 := by
      simp [p, hq0]
    have hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = ζ * Complex.exp (-p z) := by
      intro z hz
      have hfz : f z = f 0 * Complex.exp (q z) := by
        have hG_val : f z * Complex.exp (-q z) = f 0 := hG_eq z hz
        calc
          f z = (f z * Complex.exp (-q z)) * Complex.exp (q z) := by
            rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
          _ = f 0 * Complex.exp (q z) := by rw [hG_val]
      have hnegp : -p z = ((Real.log ‖f 0‖ : ℝ) : ℂ) + q z := by
        simp [p, add_comm]
      calc
        f z = f 0 * Complex.exp (q z) := hfz
        _ = (ζ * (‖f 0‖ : ℂ)) * Complex.exp (q z) := by
          rw [show ζ * (‖f 0‖ : ℂ) = f 0 from div_mul_cancel₀ (f 0) hnorm0_ne]
        _ = ζ * ((Real.exp (Real.log ‖f 0‖) : ℂ) * Complex.exp (q z)) := by
          rw [Real.exp_log hnorm0_pos, mul_assoc]
        _ = ζ * (Complex.exp ((Real.log ‖f 0‖ : ℝ) : ℂ) * Complex.exp (q z)) := by
          rw [Complex.ofReal_exp]
        _ = ζ * Complex.exp (-p z) := by
          rw [← Complex.exp_add, ← hnegp]
    have hp_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re := by
      intro z hz
      have hlt : ‖f z‖ < 1 := hf_lt z hz
      rw [hrep z hz, norm_mul, hζ_norm, one_mul, Complex.norm_exp, Complex.neg_re] at hlt
      have hexp : Real.exp (-(p z).re) < Real.exp 0 := by simpa using hlt
      linarith [Real.exp_lt_exp.mp hexp]
    exact ⟨ζ, p, hζ_norm, hp_diff, hp0_im, hp_re, hrep⟩

end KrzyzUniformBound
