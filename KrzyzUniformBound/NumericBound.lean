module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import KrzyzUniformBound.Defs

/-!
# Numerical Bounds for the Uniform Krzyż Constant

This module establishes the explicit rational upper bound `krzyzBoundExact < 86587 / 100000`,
nonnegativity `0 ≤ krzyzBoundExact`, and the lower comparison `1 / 2 + 1 / π ≤ krzyzBoundExact`
used to handle the low-weight regime in `OscillatoryBounds`.
-/

set_option autoImplicit false

@[expose] public section

namespace KrzyzUniformBound

private lemma nonneg_of_hasDerivAt_nonneg_Ici {f f' : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x)
    (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) (hf_zero : 0 ≤ f 0) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx =>
        (hf x (le_of_lt (by simpa [interior_Ici] using hx))).hasDerivWithinAt)
      (fun x hx => hf' x (le_of_lt (by simpa [interior_Ici] using hx)))
  intro x hx
  exact hf_zero.trans (hmono Set.self_mem_Ici hx hx)

private lemma cos_ge_quad {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg_Ici
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (f' := fun t => t - Real.sin t)
    (fun t _ => by
      have hd := (Real.hasDerivAt_cos t).sub
        ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))
      have heq : -Real.sin t - (0 - ↑(2 : ℕ) * t ^ (2 - 1) / 2) = t - Real.sin t := by
        norm_num
        ring
      exact heq ▸ hd)
    (fun t ht => sub_nonneg.mpr (Real.sin_le ht))
    (by simp) x hx
  linarith

private lemma sin_ge_cubic {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg_Ici
    (f := fun t => Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (fun t _ => by
      have hd := (Real.hasDerivAt_sin t).sub
        ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))
      have heq : Real.cos t - (1 - ↑(3 : ℕ) * t ^ (3 - 1) / 6) =
          Real.cos t - (1 - t ^ 2 / 2) := by
        norm_num
        ring
      exact heq ▸ hd)
    (fun t ht => sub_nonneg.mpr (cos_ge_quad ht))
    (by simp) x hx
  linarith

private lemma cos_le_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt_nonneg_Ici
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
    (fun t _ => by
      have hd := (((hasDerivAt_const t (1 : ℝ)).sub
          ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
      have heq : (0 - ↑(2 : ℕ) * t ^ (2 - 1) / 2 + ↑(4 : ℕ) * t ^ (4 - 1) / 24) - (-Real.sin t) =
          Real.sin t - (t - t ^ 3 / 6) := by
        norm_num
        ring
      exact heq ▸ hd)
    (fun t ht => sub_nonneg.mpr (sin_ge_cubic ht))
    (by simp) x hx
  linarith

private lemma sin_le_quintic {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_hasDerivAt_nonneg_Ici
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (fun t _ => by
      have hd := (((hasDerivAt_id t).sub
          ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)
      have heq : (1 - ↑(3 : ℕ) * t ^ (3 - 1) / 6 + ↑(5 : ℕ) * t ^ (5 - 1) / 120) - Real.cos t =
          (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := by
        norm_num
        ring
      exact heq ▸ hd)
    (fun t ht => sub_nonneg.mpr (cos_le_quartic ht))
    (by simp) x hx
  linarith

private lemma cos_ge_sextic {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg_Ici
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (fun t _ => by
      have hd := (Real.hasDerivAt_cos t).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub
          ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub
          ((hasDerivAt_pow 6 t).div_const 720))
      have heq : -Real.sin t -
          (0 - ↑(2 : ℕ) * t ^ (2 - 1) / 2 + ↑(4 : ℕ) * t ^ (4 - 1) / 24 -
            ↑(6 : ℕ) * t ^ (6 - 1) / 720) =
          (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := by
        norm_num
        ring
      exact heq ▸ hd)
    (fun t ht => sub_nonneg.mpr (sin_le_quintic ht))
    (by simp) x hx
  linarith

private lemma arccos_ten_thirteenths_gt :
    (69315 / 100000 : ℝ) < Real.arccos (10 / 13) := by
  have hcos_gt : (10 / 13 : ℝ) < Real.cos (69315 / 100000) := by
    have hsext := cos_ge_sextic (x := (69315 / 100000 : ℝ)) (by norm_num)
    linarith [hsext]
  have hmem : (69315 / 100000 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
    constructor
    · norm_num
    · linarith [Real.pi_gt_three]
  have harc_mem : Real.arccos (10 / 13) ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  by_contra hle
  have hle' : Real.arccos (10 / 13) ≤ (69315 / 100000 : ℝ) := not_lt.mp hle
  have hmono := Real.strictAntiOn_cos.antitoneOn harc_mem hmem hle'
  rw [Real.cos_arccos (by norm_num) (by norm_num)] at hmono
  linarith

private lemma arccos_ten_thirteenths_lt :
    Real.arccos (10 / 13) < (7 / 10 : ℝ) := by
  have hcos_lt : Real.cos (7 / 10 : ℝ) < (10 / 13 : ℝ) := by
    have hquart := cos_le_quartic (x := (7 / 10 : ℝ)) (by norm_num)
    linarith [hquart]
  have hmem : (7 / 10 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
    constructor
    · norm_num
    · linarith [Real.pi_gt_three]
  have harc_mem : Real.arccos (10 / 13) ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  by_contra hge
  have hge' : (7 / 10 : ℝ) ≤ Real.arccos (10 / 13) := not_lt.mp hge
  have hmono := Real.strictAntiOn_cos.antitoneOn hmem harc_mem hge'
  rw [Real.cos_arccos (by norm_num) (by norm_num)] at hmono
  linarith

theorem krzyzBoundExact_nonneg : 0 ≤ krzyzBoundExact := by
  unfold krzyzBoundExact
  have hpi : 0 < Real.pi := Real.pi_pos
  have harc_term : 0 ≤ 1 - Real.arccos (10 / 13) / Real.pi := by
    rw [sub_nonneg, div_le_one hpi]
    exact Real.arccos_le_pi _
  have hsqrt_term : 0 ≤ Real.sqrt 69 / (13 * Real.pi) := by positivity
  have hrat_term : 0 ≤ 18 / (91 * Real.pi) := by positivity
  linarith

theorem half_add_inv_pi_le_krzyzBoundExact :
    (1 / 2 : ℝ) + 1 / Real.pi ≤ krzyzBoundExact := by
  unfold krzyzBoundExact
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_gt_three : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have harc : Real.arccos (10 / 13) < 7 / 10 := arccos_ten_thirteenths_lt
  have hsq : (8 : ℝ) < Real.sqrt 69 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hmul :
      182 * Real.pi * ((1 / 2 : ℝ) + 1 / Real.pi) ≤
        182 * Real.pi *
          ((10 / 13 : ℝ) * (1 - Real.arccos (10 / 13) / Real.pi) +
            Real.sqrt 69 / (13 * Real.pi) + 18 / (91 * Real.pi)) := by
    have hlhs :
        182 * Real.pi * ((1 / 2 : ℝ) + 1 / Real.pi) = 91 * Real.pi + 182 := by
      field_simp [hpi.ne']
      ring
    have hrhs :
        182 * Real.pi *
          ((10 / 13 : ℝ) * (1 - Real.arccos (10 / 13) / Real.pi) +
            Real.sqrt 69 / (13 * Real.pi) + 18 / (91 * Real.pi)) =
          140 * Real.pi - 140 * Real.arccos (10 / 13) + 14 * Real.sqrt 69 + 36 := by
      field_simp [hpi.ne']
      ring
    rw [hlhs, hrhs]
    linarith
  exact le_of_mul_le_mul_left hmul (by positivity)

theorem krzyzBoundExact_lt_rat : krzyzBoundExact < (krzyzBoundRat : ℝ) := by
  unfold krzyzBoundExact krzyzBoundRat
  push_cast
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have harc : (69315 / 100000 : ℝ) < Real.arccos (10 / 13) := arccos_ten_thirteenths_gt
  have hsq : Real.sqrt 69 < 830663 / 100000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hmul :
      91 * Real.pi *
        ((10 / 13 : ℝ) * (1 - Real.arccos (10 / 13) / Real.pi) +
          Real.sqrt 69 / (13 * Real.pi) + 18 / (91 * Real.pi)) <
        91 * Real.pi * (86587 / 100000 : ℝ) := by
    have hlhs :
        91 * Real.pi *
          ((10 / 13 : ℝ) * (1 - Real.arccos (10 / 13) / Real.pi) +
            Real.sqrt 69 / (13 * Real.pi) + 18 / (91 * Real.pi)) =
          70 * Real.pi - 70 * Real.arccos (10 / 13) + 7 * Real.sqrt 69 + 18 := by
      field_simp [hpi.ne']
      ring
    rw [hlhs]
    linarith
  exact lt_of_mul_lt_mul_left hmul (by positivity)

end KrzyzUniformBound
