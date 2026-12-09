module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FinCases
public import KrzyzUniformBound.CoupledMultiBandOscillation
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Numerical Enclosure for the Coupled Multi-Band Uniform Krzyż Constant

This module instantiates `ValidBandSchedule 10` at the eleven rational slope-ratio cutoffs
`s = (7/2, 13/4, 3, 14/5, 13/5, 12/5, 11/5, 2, 9/5, 31/20, 27/20)` and evaluates the tangent-line
certificate of `CoupledMultiBandOscillation` at `x₀ = 29753 / 40000 = 0.743825` to establish:

* `krzyzMultiBandExact_nonneg`: `0 ≤ krzyzMultiBandExact`,
* `krzyzMultiBandExact_lt_rat`: `krzyzMultiBandExact < 85084 / 100000`,
* `krzyzMultiBandExact_lt_three_digit`: `krzyzMultiBandExact < 851 / 1000`.
-/

set_option autoImplicit false

@[expose] public section

namespace KrzyzUniformBound

/-- Eleven-level rational slope-ratio cutoff schedule (`K = 10` higher Fubini slope bands above
the coupled inner-crossing base band). -/
noncomputable def krzyzMultiBandCutoffs : Fin 11 → ℝ :=
  ![7 / 2, 13 / 4, 3, 14 / 5, 13 / 5, 12 / 5, 11 / 5, 2, 9 / 5, 31 / 20, 27 / 20]

/-- Tangent basepoint `x₀ = 29753 / 40000 = 0.743825` near the maximum of
`coupledMultiBandProfile krzyzMultiBandCutoffs` on `[1 / 2, 1]`. -/
noncomputable def krzyzMultiBandBasepoint : ℝ := 29753 / 40000

/-- Exact closed-form uniform all-`n` Krzyż upper bound (`≈ 0.8508332193`) from the coupled
inner-crossing + 10-band slope-layer profile at `x₀ = 29753 / 40000`. -/
noncomputable def krzyzMultiBandExact : ℝ :=
  coupledMultiBandProfile krzyzMultiBandCutoffs krzyzMultiBandBasepoint +
    max (coupledMultiBandProfileDeriv krzyzMultiBandCutoffs krzyzMultiBandBasepoint *
          ((1 / 2 : ℝ) - krzyzMultiBandBasepoint))
        (coupledMultiBandProfileDeriv krzyzMultiBandCutoffs krzyzMultiBandBasepoint *
          (1 - krzyzMultiBandBasepoint))

/-- Explicit rational uniform all-`n` upper bound (`85084 / 100000 = 0.85084`) exceeding
`krzyzMultiBandExact`. -/
def krzyzMultiBandRat : ℚ := 85084 / 100000

private lemma krzyzMultiBandCutoffs_step_gt (k : Fin 10) :
    krzyzMultiBandCutoffs k.succ < krzyzMultiBandCutoffs k.castSucc := by
  fin_cases k <;> norm_num [krzyzMultiBandCutoffs]

lemma krzyzMultiBandCutoffs_strictAnti : StrictAnti krzyzMultiBandCutoffs := by
  have hnat : ∀ (b : ℕ) (hb : b < 11) (a : ℕ) (hab : a < b),
      krzyzMultiBandCutoffs ⟨b, hb⟩ < krzyzMultiBandCutoffs ⟨a, Nat.lt_trans hab hb⟩ := by
    intro b
    induction b with
    | zero => intro _ _ hab; omega
    | succ m ih =>
        intro hm a hab
        have hstep := krzyzMultiBandCutoffs_step_gt ⟨m, Nat.lt_of_succ_lt_succ hm⟩
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
        · exact hstep
        · exact lt_trans hstep (ih (Nat.lt_of_succ_lt hm) a hlt)
  intro i j hij
  exact hnat j.1 j.2 i.1 hij

/-- Validated 11-cutoff (`K = 10`) band schedule. -/
noncomputable def krzyzMultiBandSchedule : ValidBandSchedule 10 where
  s := krzyzMultiBandCutoffs
  hanti := krzyzMultiBandCutoffs_strictAnti
  hlast := by norm_num [krzyzMultiBandCutoffs, Fin.last]
  hfreq_le := by
    intro k
    fin_cases k <;> norm_num [coupledBandFreq, krzyzMultiBandCutoffs]

/-! ### Alternating Taylor enclosures for `sin` and `cos` on `[0, 3 / 2]` -/

private lemma nonneg_of_hasDerivAt_nonneg_Ici {f f' : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x)
    (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) (hf_zero : 0 ≤ f 0) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (le_of_lt (by simpa [interior_Ici] using hx))).hasDerivWithinAt)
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
        norm_num; ring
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
        norm_num; ring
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
        norm_num; ring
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
        norm_num; ring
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
        norm_num; ring
      exact heq ▸ hd)
    (fun t ht => sub_nonneg.mpr (sin_le_quintic ht))
    (by simp) x hx
  linarith

private lemma sin_ge_septic {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg_Ici
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (fun t _ => by
      have hd := (Real.hasDerivAt_sin t).sub
        ((((hasDerivAt_id t).sub
          ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub
          ((hasDerivAt_pow 7 t).div_const 5040))
      have heq : Real.cos t -
          (1 - ↑(3 : ℕ) * t ^ (3 - 1) / 6 + ↑(5 : ℕ) * t ^ (5 - 1) / 120 -
            ↑(7 : ℕ) * t ^ (7 - 1) / 5040) =
          Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := by
        norm_num; ring
      exact heq ▸ hd)
    (fun t ht => sub_nonneg.mpr (cos_ge_sextic ht))
    (by simp) x hx
  linarith

private lemma cos_le_octic {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonneg_of_hasDerivAt_nonneg_Ici
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (fun t _ => by
      have hd := (((((hasDerivAt_const t (1 : ℝ)).sub
          ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub
          ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320)).sub (Real.hasDerivAt_cos t)
      have heq : (0 - ↑(2 : ℕ) * t ^ (2 - 1) / 2 + ↑(4 : ℕ) * t ^ (4 - 1) / 24 -
            ↑(6 : ℕ) * t ^ (6 - 1) / 720 + ↑(8 : ℕ) * t ^ (8 - 1) / 40320) - (-Real.sin t) =
          Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) := by
        norm_num; ring
      exact heq ▸ hd)
    (fun t ht => sub_nonneg.mpr (sin_ge_septic ht))
    (by simp) x hx
  linarith

private lemma sin_le_nonic {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := nonneg_of_hasDerivAt_nonneg_Ici
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (fun t _ => by
      have hd := (((((hasDerivAt_id t).sub
          ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub
          ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)).sub (Real.hasDerivAt_sin t)
      have heq : (1 - ↑(3 : ℕ) * t ^ (3 - 1) / 6 + ↑(5 : ℕ) * t ^ (5 - 1) / 120 -
            ↑(7 : ℕ) * t ^ (7 - 1) / 5040 + ↑(9 : ℕ) * t ^ (9 - 1) / 362880) - Real.cos t =
          (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t := by
        norm_num; ring
      exact heq ▸ hd)
    (fun t ht => sub_nonneg.mpr (cos_le_octic ht))
    (by simp) x hx
  linarith

private lemma sin_cos_pi_mul_bounds {α uLo uHi sHi cLo cHi : ℝ}
    (hα_pos : 0 < α)
    (huLo_nn : 0 ≤ uLo)
    (huLo : uLo ≤ (3141592 / 1000000 : ℝ) * α)
    (huHi : (3141593 / 1000000 : ℝ) * α ≤ uHi)
    (huHi_le : uHi ≤ 3 / 2)
    (hsHi : uHi - uHi ^ 3 / 6 + uHi ^ 5 / 120 - uHi ^ 7 / 5040 + uHi ^ 9 / 362880 ≤ sHi)
    (hcLo : cLo ≤ 1 - uHi ^ 2 / 2 + uHi ^ 4 / 24 - uHi ^ 6 / 720)
    (hcHi : 1 - uLo ^ 2 / 2 + uLo ^ 4 / 24 - uLo ^ 6 / 720 + uLo ^ 8 / 40320 ≤ cHi) :
    Real.sin (Real.pi * α) ≤ sHi ∧
      cLo ≤ Real.cos (Real.pi * α) ∧
      Real.cos (Real.pi * α) ≤ cHi := by
  have hpi_gt : (3141592 / 1000000 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d6
    norm_num at h ⊢
    exact h
  have hpi_lt : Real.pi < (3141593 / 1000000 : ℝ) := by
    have h := Real.pi_lt_d6
    norm_num at h ⊢
    exact h
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hθ_ge : uLo ≤ Real.pi * α :=
    huLo.trans (mul_le_mul_of_nonneg_right hpi_gt.le hα_pos.le)
  have hθ_le : Real.pi * α ≤ uHi :=
    (mul_le_mul_of_nonneg_right hpi_lt.le hα_pos.le).trans huHi
  have huHi_nn : 0 ≤ uHi := huLo_nn.trans (hθ_ge.trans hθ_le)
  have hsin_mono : Real.sin (Real.pi * α) ≤ Real.sin uHi :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith) (by linarith) hθ_le
  have hcos_hi : Real.cos (Real.pi * α) ≤ Real.cos uLo :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨huLo_nn, by linarith⟩ ⟨by linarith, by linarith⟩ hθ_ge
  have hcos_lo : Real.cos uHi ≤ Real.cos (Real.pi * α) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith, by linarith⟩ ⟨huHi_nn, by linarith⟩ hθ_le
  refine ⟨?_, ?_, ?_⟩
  · exact (hsin_mono.trans (sin_le_nonic huHi_nn)).trans hsHi
  · exact (hcLo.trans (cos_ge_sextic huHi_nn)).trans hcos_lo
  · exact (hcos_hi.trans (cos_le_octic huLo_nn)).trans hcHi

/-! ### Nonnegativity and explicit rational enclosure of `krzyzMultiBandExact` -/

theorem krzyzMultiBandExact_nonneg : 0 ≤ krzyzMultiBandExact := by
  unfold krzyzMultiBandExact
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmax_nn :
      0 ≤ max (coupledMultiBandProfileDeriv krzyzMultiBandCutoffs krzyzMultiBandBasepoint *
                ((1 / 2 : ℝ) - krzyzMultiBandBasepoint))
              (coupledMultiBandProfileDeriv krzyzMultiBandCutoffs krzyzMultiBandBasepoint *
                (1 - krzyzMultiBandBasepoint)) := by
    set D := coupledMultiBandProfileDeriv krzyzMultiBandCutoffs krzyzMultiBandBasepoint
    have ha : (1 / 2 : ℝ) - krzyzMultiBandBasepoint ≤ 0 := by
      norm_num [krzyzMultiBandBasepoint]
    have hb : 0 ≤ 1 - krzyzMultiBandBasepoint := by
      norm_num [krzyzMultiBandBasepoint]
    rcases le_or_gt 0 D with hD | hD
    · exact (mul_nonneg hD hb).trans (le_max_right _ _)
    · exact (mul_nonneg_of_nonpos_of_nonpos hD.le ha).trans (le_max_left _ _)
  have hprof_nn : 0 ≤ coupledMultiBandProfile krzyzMultiBandCutoffs krzyzMultiBandBasepoint := by
    change 0 ≤ coupledMultiBandProfile krzyzMultiBandSchedule.s krzyzMultiBandBasepoint
    unfold coupledMultiBandProfile
    dsimp only
    have hsLast : 1 < krzyzMultiBandSchedule.s (Fin.last 10) := krzyzMultiBandSchedule.hlast
    have hτ0 : 0 < coupledBandTau (krzyzMultiBandSchedule.s 0) :=
      coupledBandTau_pos (krzyzMultiBandSchedule.one_lt 0)
    have hx0_nn : 0 ≤ krzyzMultiBandBasepoint := by norm_num [krzyzMultiBandBasepoint]
    have hx0_le : krzyzMultiBandBasepoint ≤ 1 := by norm_num [krzyzMultiBandBasepoint]
    have hsin0_nn : 0 ≤ Real.sin (Real.pi * krzyzMultiBandBasepoint) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    have hsum_nn :
        0 ≤ ∑ k : Fin 10,
          (2 * (coupledBandTau (krzyzMultiBandSchedule.s k.succ) -
              coupledBandTau (krzyzMultiBandSchedule.s k.castSucc)) / Real.pi) *
            Real.sin ((coupledBandFreq (krzyzMultiBandSchedule.s k.castSucc)
              (krzyzMultiBandSchedule.s k.succ) / 2) * Real.pi * krzyzMultiBandBasepoint) := by
      refine Finset.sum_nonneg fun k _ => ?_
      have hdτ : 0 < coupledBandTau (krzyzMultiBandSchedule.s k.succ) -
          coupledBandTau (krzyzMultiBandSchedule.s k.castSucc) :=
        sub_pos.mpr (coupledBandTau_lt_of_gt (krzyzMultiBandSchedule.one_lt k.succ)
          (krzyzMultiBandSchedule.hanti k.castSucc_lt_succ))
      have hck_pos : 0 < coupledBandFreq (krzyzMultiBandSchedule.s k.castSucc)
          (krzyzMultiBandSchedule.s k.succ) :=
        coupledBandFreq_pos (krzyzMultiBandSchedule.one_lt k.castSucc)
          (krzyzMultiBandSchedule.one_lt k.succ)
      have hck_le := krzyzMultiBandSchedule.hfreq_le k
      have harg_le : (coupledBandFreq (krzyzMultiBandSchedule.s k.castSucc)
          (krzyzMultiBandSchedule.s k.succ) / 2) * Real.pi * krzyzMultiBandBasepoint ≤ Real.pi := by
        calc (coupledBandFreq (krzyzMultiBandSchedule.s k.castSucc)
                (krzyzMultiBandSchedule.s k.succ) / 2) * Real.pi * krzyzMultiBandBasepoint
            ≤ (coupledBandFreq (krzyzMultiBandSchedule.s k.castSucc)
                (krzyzMultiBandSchedule.s k.succ) / 2) * Real.pi * 1 :=
              mul_le_mul_of_nonneg_left hx0_le (by positivity)
          _ ≤ Real.pi := by nlinarith
      have hsin_k : 0 ≤ Real.sin ((coupledBandFreq (krzyzMultiBandSchedule.s k.castSucc)
          (krzyzMultiBandSchedule.s k.succ) / 2) * Real.pi * krzyzMultiBandBasepoint) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) harg_le
      positivity
    have hlin_nn : 0 ≤ (krzyzMultiBandSchedule.s (Fin.last 10) /
        (krzyzMultiBandSchedule.s (Fin.last 10) + 1)) * krzyzMultiBandBasepoint :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) hx0_nn
    have hterm0_nn : 0 ≤ coupledBandTau (krzyzMultiBandSchedule.s 0) / Real.pi := by positivity
    have hterm1_nn : 0 ≤ ((1 + coupledBandTau (krzyzMultiBandSchedule.s 0)) / Real.pi) *
        Real.sin (Real.pi * krzyzMultiBandBasepoint) := by positivity
    linarith
  linarith

private lemma fin_sum_univ_ten (f : Fin 10 → ℝ) :
    (∑ k : Fin 10, f k) =
      f ⟨0, by omega⟩ + (f ⟨1, by omega⟩ + (f ⟨2, by omega⟩ + (f ⟨3, by omega⟩ +
      (f ⟨4, by omega⟩ + (f ⟨5, by omega⟩ + (f ⟨6, by omega⟩ + (f ⟨7, by omega⟩ +
      (f ⟨8, by omega⟩ + f ⟨9, by omega⟩)))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

theorem krzyzMultiBandExact_lt_rat : krzyzMultiBandExact < (krzyzMultiBandRat : ℝ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_gt : (3141592 / 1000000 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d6
    norm_num at h ⊢
    exact h
  have hb0 := sin_cos_pi_mul_bounds
    (α := (10247 / 40000 : ℝ)) (uLo := (8047973 / 10000000 : ℝ)) (uHi := (1005997 / 1250000 : ℝ))
    (sHi := (14413807 / 20000000 : ℝ)) (cLo := (34662639 / 50000000 : ℝ)) (cHi := (69325737 / 100000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb1 := sin_cos_pi_mul_bounds
    (α := (29753 / 96000 : ℝ)) (uLo := (2434161 / 2500000 : ℝ)) (uHi := (1217081 / 1250000 : ℝ))
    (sHi := (8269519 / 10000000 : ℝ)) (cLo := (56225287 / 100000000 : ℝ)) (cHi := (2249093 / 4000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb2 := sin_cos_pi_mul_bounds
    (α := (267777 / 1000000 : ℝ)) (uLo := (420623 / 500000 : ℝ)) (uHi := (525779 / 625000 : ℝ))
    (sHi := (9318431 / 12500000 : ℝ)) (cLo := (66652801 / 100000000 : ℝ)) (cHi := (33326727 / 50000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb3 := sin_cos_pi_mul_bounds
    (α := (267777 / 1160000 : ℝ)) (uLo := (7252121 / 10000000 : ℝ)) (uHi := (1813031 / 2500000 : ℝ))
    (sHi := (66329441 / 100000000 : ℝ)) (cLo := (37417833 / 50000000 : ℝ)) (cHi := (74835877 / 100000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb4 := sin_cos_pi_mul_bounds
    (α := (29753 / 150000 : ℝ)) (uLo := (1557863 / 2500000 : ℝ)) (uHi := (1246291 / 2000000 : ℝ))
    (sHi := (29179617 / 50000000 : ℝ)) (cLo := (40602311 / 50000000 : ℝ)) (cHi := (81204697 / 100000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb5 := sin_cos_pi_mul_bounds
    (α := (208271 / 1250000 : ℝ)) (uLo := (261721 / 500000 : ℝ)) (uHi := (2617211 / 5000000 : ℝ))
    (sHi := (1249661 / 2500000 : ℝ)) (cLo := (43305177 / 50000000 : ℝ)) (cHi := (86610379 / 100000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb6 := sin_cos_pi_mul_bounds
    (α := (624813 / 4600000 : ℝ)) (uLo := (426719 / 1000000 : ℝ)) (uHi := (533399 / 1250000 : ℝ))
    (sHi := (41388643 / 100000000 : ℝ)) (cLo := (91032849 / 100000000 : ℝ)) (cHi := (91032861 / 100000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb7 := sin_cos_pi_mul_bounds
    (α := (29753 / 280000 : ℝ)) (uLo := (1669139 / 5000000 : ℝ)) (uHi := (83457 / 250000 : ℝ))
    (sHi := (3276621 / 10000000 : ℝ)) (cLo := (94479497 / 100000000 : ℝ)) (cHi := (18895901 / 20000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb8 := sin_cos_pi_mul_bounds
    (α := (29753 / 380000 : ℝ)) (uLo := (2459783 / 10000000 : ℝ)) (uHi := (491957 / 2000000 : ℝ))
    (sHi := (24350549 / 100000000 : ℝ)) (cLo := (96989951 / 100000000 : ℝ)) (cHi := (96989957 / 100000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb9 := sin_cos_pi_mul_bounds
    (α := (327283 / 6700000 : ℝ)) (uLo := (1534611 / 10000000 : ℝ)) (uHi := (383653 / 2500000 : ℝ))
    (sHi := (15285957 / 100000000 : ℝ)) (cLo := (12353099 / 12500000 : ℝ)) (cHi := (49412397 / 50000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb10 := sin_cos_pi_mul_bounds
    (α := (2290981 / 92800000 : ℝ)) (uLo := (387787 / 5000000 : ℝ)) (uHi := (31023 / 400000 : ℝ))
    (sHi := (7747977 / 100000000 : ℝ)) (cLo := (1557803 / 1562500 : ℝ)) (cHi := (49849697 / 50000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- Rewrite sin(π * x₀) and cos(π * x₀) using y₀ = 1 - x₀ = 10247 / 40000:
  have hsin_x0 : Real.sin (Real.pi * krzyzMultiBandBasepoint) =
      Real.sin (Real.pi * (10247 / 40000 : ℝ)) := by
    have harg : Real.pi * krzyzMultiBandBasepoint = Real.pi - Real.pi * (10247 / 40000 : ℝ) := by
      unfold krzyzMultiBandBasepoint; ring
    rw [harg, Real.sin_pi_sub]
  have hcos_x0 : Real.cos (Real.pi * krzyzMultiBandBasepoint) =
      -Real.cos (Real.pi * (10247 / 40000 : ℝ)) := by
    have harg : Real.pi * krzyzMultiBandBasepoint = Real.pi - Real.pi * (10247 / 40000 : ℝ) := by
      unfold krzyzMultiBandBasepoint; ring
    rw [harg, Real.cos_pi_sub]
  -- Expand the finite sums over Fin 10:
  have hprof_expand :
      coupledMultiBandProfile krzyzMultiBandCutoffs krzyzMultiBandBasepoint =
        (27 / 47 : ℝ) * (29753 / 40000 : ℝ) +
        ((4 / 45 : ℝ) + (49 / 45 : ℝ) * Real.sin (Real.pi * (10247 / 40000 : ℝ)) +
          2 * ((4 / 255 : ℝ)) * Real.sin (Real.pi * (29753 / 96000 : ℝ)) +
          2 * ((25 / 1224 : ℝ)) * Real.sin (Real.pi * (267777 / 1000000 : ℝ)) +
          2 * ((29 / 1368 : ℝ)) * Real.sin (Real.pi * (267777 / 1160000 : ℝ)) +
          2 * ((25 / 912 : ℝ)) * Real.sin (Real.pi * (29753 / 150000 : ℝ)) +
          2 * ((625 / 17136 : ℝ)) * Real.sin (Real.pi * (208271 / 1250000 : ℝ)) +
          2 * ((575 / 11424 : ℝ)) * Real.sin (Real.pi * (624813 / 4600000 : ℝ)) +
          2 * ((7 / 96 : ℝ)) * Real.sin (Real.pi * (29753 / 280000 : ℝ)) +
          2 * ((19 / 168 : ℝ)) * Real.sin (Real.pi * (29753 / 380000 : ℝ)) +
          2 * ((8375 / 31416 : ℝ)) * Real.sin (Real.pi * (327283 / 6700000 : ℝ)) +
          2 * ((92800 / 184569 : ℝ)) * Real.sin (Real.pi * (2290981 / 92800000 : ℝ))) / Real.pi := by
    unfold coupledMultiBandProfile
    rw [fin_sum_univ_ten, hsin_x0]
    dsimp only [krzyzMultiBandCutoffs, krzyzMultiBandBasepoint, coupledBandTau, coupledBandFreq,
      Fin.last, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ]
    norm_num [Fin.ext_iff]
    field_simp [hpi.ne']
    ring_nf
  have hderiv_expand :
      coupledMultiBandProfileDeriv krzyzMultiBandCutoffs krzyzMultiBandBasepoint =
        (27 / 47 : ℝ) - (49 / 45 : ℝ) * Real.cos (Real.pi * (10247 / 40000 : ℝ)) +
          ((2 / 153 : ℝ)) * Real.cos (Real.pi * (29753 / 96000 : ℝ)) +
          ((1 / 68 : ℝ)) * Real.cos (Real.pi * (267777 / 1000000 : ℝ)) +
          ((1 / 76 : ℝ)) * Real.cos (Real.pi * (267777 / 1160000 : ℝ)) +
          ((5 / 342 : ℝ)) * Real.cos (Real.pi * (29753 / 150000 : ℝ)) +
          ((5 / 306 : ℝ)) * Real.cos (Real.pi * (208271 / 1250000 : ℝ)) +
          ((5 / 272 : ℝ)) * Real.cos (Real.pi * (624813 / 4600000 : ℝ)) +
          ((1 / 48 : ℝ)) * Real.cos (Real.pi * (29753 / 280000 : ℝ)) +
          ((1 / 42 : ℝ)) * Real.cos (Real.pi * (29753 / 380000 : ℝ)) +
          ((25 / 714 : ℝ)) * Real.cos (Real.pi * (327283 / 6700000 : ℝ)) +
          ((80 / 2397 : ℝ)) * Real.cos (Real.pi * (2290981 / 92800000 : ℝ)) := by
    unfold coupledMultiBandProfileDeriv
    rw [fin_sum_univ_ten, hcos_x0]
    dsimp only [krzyzMultiBandCutoffs, krzyzMultiBandBasepoint, coupledBandTau, coupledBandFreq,
      Fin.last, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ]
    norm_num [Fin.ext_iff]
    ring_nf
  have hnum_le :
      (4 / 45 : ℝ) + (49 / 45 : ℝ) * Real.sin (Real.pi * (10247 / 40000 : ℝ)) +
          2 * ((4 / 255 : ℝ)) * Real.sin (Real.pi * (29753 / 96000 : ℝ)) +
          2 * ((25 / 1224 : ℝ)) * Real.sin (Real.pi * (267777 / 1000000 : ℝ)) +
          2 * ((29 / 1368 : ℝ)) * Real.sin (Real.pi * (267777 / 1160000 : ℝ)) +
          2 * ((25 / 912 : ℝ)) * Real.sin (Real.pi * (29753 / 150000 : ℝ)) +
          2 * ((625 / 17136 : ℝ)) * Real.sin (Real.pi * (208271 / 1250000 : ℝ)) +
          2 * ((575 / 11424 : ℝ)) * Real.sin (Real.pi * (624813 / 4600000 : ℝ)) +
          2 * ((7 / 96 : ℝ)) * Real.sin (Real.pi * (29753 / 280000 : ℝ)) +
          2 * ((19 / 168 : ℝ)) * Real.sin (Real.pi * (29753 / 380000 : ℝ)) +
          2 * ((8375 / 31416 : ℝ)) * Real.sin (Real.pi * (327283 / 6700000 : ℝ)) +
          2 * ((92800 / 184569 : ℝ)) * Real.sin (Real.pi * (2290981 / 92800000 : ℝ)) ≤
        (22396840029678403 / 16832692800000000 : ℝ) := by
    linarith only [hb0.1, hb1.1, hb2.1, hb3.1, hb4.1, hb5.1, hb6.1, hb7.1, hb8.1, hb9.1, hb10.1]
  have hnum_pos : (0 : ℝ) < (22396840029678403 / 16832692800000000 : ℝ) := by norm_num
  have hprof_lt :
      coupledMultiBandProfile krzyzMultiBandCutoffs krzyzMultiBandBasepoint <
        (1124832045306092803 / 1322036325973440000 : ℝ) := by
    rw [hprof_expand]
    have hdiv1 :
        ((4 / 45 : ℝ) + (49 / 45 : ℝ) * Real.sin (Real.pi * (10247 / 40000 : ℝ)) +
          2 * ((4 / 255 : ℝ)) * Real.sin (Real.pi * (29753 / 96000 : ℝ)) +
          2 * ((25 / 1224 : ℝ)) * Real.sin (Real.pi * (267777 / 1000000 : ℝ)) +
          2 * ((29 / 1368 : ℝ)) * Real.sin (Real.pi * (267777 / 1160000 : ℝ)) +
          2 * ((25 / 912 : ℝ)) * Real.sin (Real.pi * (29753 / 150000 : ℝ)) +
          2 * ((625 / 17136 : ℝ)) * Real.sin (Real.pi * (208271 / 1250000 : ℝ)) +
          2 * ((575 / 11424 : ℝ)) * Real.sin (Real.pi * (624813 / 4600000 : ℝ)) +
          2 * ((7 / 96 : ℝ)) * Real.sin (Real.pi * (29753 / 280000 : ℝ)) +
          2 * ((19 / 168 : ℝ)) * Real.sin (Real.pi * (29753 / 380000 : ℝ)) +
          2 * ((8375 / 31416 : ℝ)) * Real.sin (Real.pi * (327283 / 6700000 : ℝ)) +
          2 * ((92800 / 184569 : ℝ)) * Real.sin (Real.pi * (2290981 / 92800000 : ℝ))) / Real.pi ≤
        (22396840029678403 / 16832692800000000 : ℝ) / Real.pi :=
      div_le_div_of_nonneg_right hnum_le hpi.le
    have hdiv2 : (22396840029678403 / 16832692800000000 : ℝ) / Real.pi <
        (22396840029678403 / 16832692800000000 : ℝ) / (3141592 / 1000000 : ℝ) :=
      div_lt_div_of_pos_left hnum_pos (by norm_num) hpi_gt
    have heq_ub : (27 / 47 : ℝ) * (29753 / 40000 : ℝ) +
        (22396840029678403 / 16832692800000000 : ℝ) / (3141592 / 1000000 : ℝ) = (1124832045306092803 / 1322036325973440000 : ℝ) := by norm_num
    linarith only [hdiv1, hdiv2, heq_ub]
  have hder_lo :
      (-4658772779 / 1912806000000000 : ℝ) ≤
        coupledMultiBandProfileDeriv krzyzMultiBandCutoffs krzyzMultiBandBasepoint := by
    rw [hderiv_expand]
    linarith only [hb0.2.2, hb1.2.1, hb2.2.1, hb3.2.1, hb4.2.1, hb5.2.1,
      hb6.2.1, hb7.2.1, hb8.2.1, hb9.2.1, hb10.2.1]
  have hder_hi :
      coupledMultiBandProfileDeriv krzyzMultiBandCutoffs krzyzMultiBandBasepoint ≤
        (2844674057 / 956403000000000 : ℝ) := by
    rw [hderiv_expand]
    linarith only [hb0.2.1, hb1.2.2, hb2.2.2, hb3.2.2, hb4.2.2, hb5.2.2,
      hb6.2.2, hb7.2.2, hb8.2.2, hb9.2.2, hb10.2.2]
  unfold krzyzMultiBandExact krzyzMultiBandRat
  push_cast
  have hleft :
      coupledMultiBandProfile krzyzMultiBandCutoffs krzyzMultiBandBasepoint +
        coupledMultiBandProfileDeriv krzyzMultiBandCutoffs krzyzMultiBandBasepoint *
          ((1 / 2 : ℝ) - krzyzMultiBandBasepoint) < (85084 / 100000 : ℝ) := by
    have hx_neg : (1 / 2 : ℝ) - krzyzMultiBandBasepoint = (-9753 / 40000 : ℝ) := by
      unfold krzyzMultiBandBasepoint; norm_num
    rw [hx_neg]
    have hmul :
        coupledMultiBandProfileDeriv krzyzMultiBandCutoffs krzyzMultiBandBasepoint *
          (-9753 / 40000 : ℝ) ≤ (-4658772779 / 1912806000000000 : ℝ) * (-9753 / 40000 : ℝ) :=
      mul_le_mul_of_nonpos_right hder_lo (by norm_num)
    have hnum_lt : (1124832045306092803 / 1322036325973440000 : ℝ) + (-4658772779 / 1912806000000000 : ℝ) * (-9753 / 40000 : ℝ) <
        (85084 / 100000 : ℝ) := by norm_num
    linarith only [hprof_lt, hmul, hnum_lt]
  have hright :
      coupledMultiBandProfile krzyzMultiBandCutoffs krzyzMultiBandBasepoint +
        coupledMultiBandProfileDeriv krzyzMultiBandCutoffs krzyzMultiBandBasepoint *
          (1 - krzyzMultiBandBasepoint) < (85084 / 100000 : ℝ) := by
    have hx_pos : 1 - krzyzMultiBandBasepoint = (10247 / 40000 : ℝ) := by
      unfold krzyzMultiBandBasepoint; norm_num
    rw [hx_pos]
    have hmul :
        coupledMultiBandProfileDeriv krzyzMultiBandCutoffs krzyzMultiBandBasepoint *
          (10247 / 40000 : ℝ) ≤ (2844674057 / 956403000000000 : ℝ) * (10247 / 40000 : ℝ) :=
      mul_le_mul_of_nonneg_right hder_hi (by norm_num)
    have hnum_lt : (1124832045306092803 / 1322036325973440000 : ℝ) + (2844674057 / 956403000000000 : ℝ) * (10247 / 40000 : ℝ) <
        (85084 / 100000 : ℝ) := by norm_num
    linarith only [hprof_lt, hmul, hnum_lt]
  rcases max_choice
    (coupledMultiBandProfileDeriv krzyzMultiBandCutoffs krzyzMultiBandBasepoint *
      ((1 / 2 : ℝ) - krzyzMultiBandBasepoint))
    (coupledMultiBandProfileDeriv krzyzMultiBandCutoffs krzyzMultiBandBasepoint *
      (1 - krzyzMultiBandBasepoint)) with hmax | hmax
  · rw [hmax]; exact hleft
  · rw [hmax]; exact hright

theorem krzyzMultiBandExact_lt_three_digit :
    krzyzMultiBandExact < (851 / 1000 : ℝ) := by
  have h := krzyzMultiBandExact_lt_rat
  unfold krzyzMultiBandRat at h
  push_cast at h
  linarith

theorem krzyzMultiBandExact_lt_krzyzBoundExact :
    krzyzMultiBandExact < krzyzBoundExact := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < (3141593 / 1000000 : ℝ) := by
    have h := Real.pi_lt_d6; norm_num at h ⊢; exact h
  have harc_lt : Real.arccos (10 / 13) < (7 / 10 : ℝ) := by
    have hcos : Real.cos (7 / 10 : ℝ) < (10 / 13 : ℝ) := by
      have hq := cos_le_quartic (x := (7 / 10 : ℝ)) (by norm_num)
      linarith
    have hm1 : (7 / 10 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
    have hm2 : Real.arccos (10 / 13) ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    by_contra hge
    have hmono := Real.strictAntiOn_cos.antitoneOn hm1 hm2 (not_lt.mp hge)
    rw [Real.cos_arccos (by norm_num) (by norm_num)] at hmono
    linarith
  have hsq_gt : (83 / 10 : ℝ) < Real.sqrt 69 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpi_gt : (3141592 / 1000000 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d6; norm_num at h ⊢; exact h
  have hold_gt : (86 / 100 : ℝ) < krzyzBoundExact := by
    unfold krzyzBoundExact
    have hmul :
        91 * Real.pi * (86 / 100 : ℝ) <
          91 * Real.pi * ((10 / 13 : ℝ) * (1 - Real.arccos (10 / 13) / Real.pi) +
            Real.sqrt 69 / (13 * Real.pi) + 18 / (91 * Real.pi)) := by
      have hrhs :
          91 * Real.pi * ((10 / 13 : ℝ) * (1 - Real.arccos (10 / 13) / Real.pi) +
            Real.sqrt 69 / (13 * Real.pi) + 18 / (91 * Real.pi)) =
          70 * Real.pi - 70 * Real.arccos (10 / 13) + 7 * Real.sqrt 69 + 18 := by
        field_simp [hpi.ne']; ring
      rw [hrhs]
      linarith
    exact lt_of_mul_lt_mul_left hmul (by positivity)
  have hnew_lt := krzyzMultiBandExact_lt_three_digit
  linarith

end KrzyzUniformBound
