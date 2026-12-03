module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import KrzyzUniformBound.Defs

/-!
# Slope Distribution, Cotangent-Cauchy-Schwarz Inequality, and Layer-Cake ODE

This module analyzes the boundary phase derivative `atomicSlope cfg θ` of an `N`-atomic singular
inner configuration and proves:

* `cotangent_cauchy_schwarz`: for every `lam > 0`, the sublevel integral of `atomicSlope cfg` is
  bounded by `lam` times the superlevel measure.
* `slopeTail` and `slopeCumul`: the tail distribution `S(t)` and cumulative integral `I(t)`.
* `slopeCumul_ge_sqrt`: the layer-cake differential inequality `I(γ) ≥ I(1) √γ` for `n ≥ 1`, `γ ≥ 1`.
* `slopeCumul_mem_Icc`: `0 ≤ I(1) ≤ 1`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace KrzyzUniformBound

/-! ### Atom grid, open intervals, and periodicity -/

/-- The `j`-th summand `m_j / (2 sin²((θ - t_j)/2))` of `atomicSlope cfg θ`. -/
noncomputable def atomTerm (cfg : AtomicConfig) (j : Fin cfg.N) (θ : ℝ) : ℝ :=
  cfg.mass j / (2 * (Real.sin ((θ - cfg.angle j) / 2)) ^ 2)

lemma atomicSlope_eq_sum (cfg : AtomicConfig) (θ : ℝ) :
    atomicSlope cfg θ = ∑ j : Fin cfg.N, atomTerm cfg j θ :=
  rfl

lemma atomTerm_nonneg (cfg : AtomicConfig) (j : Fin cfg.N) (θ : ℝ) :
    0 ≤ atomTerm cfg j θ := by
  unfold atomTerm
  exact div_nonneg (le_of_lt (cfg.hmass j)) (by positivity)

lemma atomicSlope_nonneg (cfg : AtomicConfig) (θ : ℝ) :
    0 ≤ atomicSlope cfg θ :=
  Finset.sum_nonneg fun j _ => atomTerm_nonneg cfg j θ

/-- Ordered grid `t_0 < t_1 < ... < t_{N-1} < t_0 + 2π` of atom angles on `[t_0, t_0 + 2π]`. -/
noncomputable def atomPoint (cfg : AtomicConfig) (k : Fin (cfg.N + 1)) : ℝ :=
  if h : k.1 < cfg.N then cfg.angle ⟨k.1, h⟩ else cfg.firstAngle + 2 * Real.pi

lemma atomPoint_zero (cfg : AtomicConfig) :
    atomPoint cfg 0 = cfg.firstAngle := by
  have hN_pos : 0 < cfg.N := Nat.lt_of_lt_of_le Nat.zero_lt_one cfg.hN
  simp [atomPoint, hN_pos, AtomicConfig.firstAngle]

lemma atomPoint_last (cfg : AtomicConfig) :
    atomPoint cfg (Fin.last cfg.N) = cfg.firstAngle + 2 * Real.pi := by
  simp [atomPoint]

lemma atomPoint_castSucc (cfg : AtomicConfig) (j : Fin cfg.N) :
    atomPoint cfg j.castSucc = cfg.angle j := by
  simp [atomPoint, j.2]

lemma atomPoint_strictMono (cfg : AtomicConfig) :
    StrictMono (atomPoint cfg) := by
  intro a b hab
  have ha : a.1 < cfg.N := by omega
  simp only [atomPoint, ha, ↓reduceDIte]
  by_cases hb : b.1 < cfg.N
  · simp only [hb, ↓reduceDIte]
    exact cfg.hangle_strict (by exact hab)
  · simp only [hb, ↓reduceDIte]
    have hle : (⟨a.1, ha⟩ : Fin cfg.N) ≤ ⟨cfg.N - 1, by omega⟩ := by
      change a.1 ≤ cfg.N - 1
      omega
    have ha_le_last : cfg.angle ⟨a.1, ha⟩ ≤ cfg.angle ⟨cfg.N - 1, by omega⟩ :=
      cfg.hangle_strict.monotone hle
    exact lt_of_le_of_lt ha_le_last cfg.hangle_span

/-- The `j`-th open atom-free interval `(atomPoint cfg j.castSucc, atomPoint cfg j.succ)`. -/
def atomOpen (cfg : AtomicConfig) (j : Fin cfg.N) : Set ℝ :=
  Set.Ioo (atomPoint cfg j.castSucc) (atomPoint cfg j.succ)

lemma atomOpen_nonempty (cfg : AtomicConfig) (j : Fin cfg.N) :
    (atomOpen cfg j).Nonempty :=
  Set.nonempty_Ioo.mpr (atomPoint_strictMono cfg j.castSucc_lt_succ)

lemma atomOpen_subset (cfg : AtomicConfig) (j : Fin cfg.N) :
    atomOpen cfg j ⊆ Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) := by
  intro θ hθ
  refine ⟨?_, ?_⟩
  · have hzero_le : (0 : Fin (cfg.N + 1)) ≤ j.castSucc := Fin.zero_le _
    exact lt_of_le_of_lt (by simpa [atomPoint_zero] using (atomPoint_strictMono cfg).monotone hzero_le)
      hθ.1
  · have hlast : j.succ ≤ Fin.last cfg.N := Fin.le_last _
    exact lt_of_lt_of_le hθ.2
      (by simpa [atomPoint_last] using (atomPoint_strictMono cfg).monotone hlast)

lemma atomOpen_pairwiseDisjoint (cfg : AtomicConfig) :
    Pairwise (fun i j : Fin cfg.N => Disjoint (atomOpen cfg i) (atomOpen cfg j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [Set.disjoint_left]
    intro θ hθi hθj
    have hle : i.succ ≤ j.castSucc := by
      change i.1 + 1 ≤ j.1
      exact hlt
    have hpt : atomPoint cfg i.succ ≤ atomPoint cfg j.castSucc :=
      (atomPoint_strictMono cfg).monotone hle
    linarith [hθi.2, hθj.1]
  · rw [Set.disjoint_left]
    intro θ hθi hθj
    have hle : j.succ ≤ i.castSucc := by
      change j.1 + 1 ≤ i.1
      exact hgt
    have hpt : atomPoint cfg j.succ ≤ atomPoint cfg i.castSucc :=
      (atomPoint_strictMono cfg).monotone hle
    linarith [hθj.2, hθi.1]

lemma mem_iUnion_atomOpen_of_not_mem_range (cfg : AtomicConfig) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi))
    (hnot : θ ∉ Set.range cfg.angle) :
    θ ∈ ⋃ j : Fin cfg.N, atomOpen cfg j := by
  have hex : ∃ k : Fin (cfg.N + 1), θ < atomPoint cfg k :=
    ⟨Fin.last cfg.N, by simpa [atomPoint_last] using hθ.2⟩
  let S : Finset (Fin (cfg.N + 1)) := Finset.univ.filter (fun k => θ < atomPoint cfg k)
  have hSne : S.Nonempty := by
    rcases hex with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let kmin := S.min' hSne
  have hkmin_mem : kmin ∈ S := Finset.min'_mem S hSne
  have hkmin_gt : θ < atomPoint cfg kmin := (Finset.mem_filter.mp hkmin_mem).2
  have hkmin_pos : 0 < kmin.1 := by
    by_contra hk_not_pos
    have hk0 : kmin = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    rw [hk0, atomPoint_zero] at hkmin_gt
    linarith [hθ.1]
  let j : Fin cfg.N := ⟨kmin.1 - 1, by omega⟩
  have hjsucc : j.succ = kmin := Fin.ext (by simp [j]; omega)
  have hj_not_gt : ¬ θ < atomPoint cfg j.castSucc := by
    intro hlt
    have hmem : j.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hle : kmin ≤ j.castSucc := Finset.min'_le S j.castSucc hmem
    have : kmin.1 ≤ kmin.1 - 1 := hle
    omega
  have hj_le : atomPoint cfg j.castSucc ≤ θ := not_lt.mp hj_not_gt
  have hj_lt : atomPoint cfg j.castSucc < θ := by
    refine lt_of_le_of_ne hj_le ?_
    intro heq
    rw [atomPoint_castSucc] at heq
    exact hnot ⟨j, heq⟩
  exact Set.mem_iUnion.mpr ⟨j, ⟨hj_lt, by rwa [hjsucc]⟩⟩

lemma iUnion_atomOpen_ae_eq (cfg : AtomicConfig) :
    (⋃ j : Fin cfg.N, atomOpen cfg j : Set ℝ) =ᵐ[volume]
      Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) := by
  have hsub : (⋃ j : Fin cfg.N, atomOpen cfg j) ⊆
      Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) :=
    Set.iUnion_subset (atomOpen_subset cfg)
  have hdiff :
      Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) \
          (⋃ j : Fin cfg.N, atomOpen cfg j) ⊆ Set.range cfg.angle := by
    intro θ ⟨hθ, hnot⟩
    by_contra hnr
    exact hnot (mem_iUnion_atomOpen_of_not_mem_range cfg hθ hnr)
  have hzero :
      volume (Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) \
        (⋃ j : Fin cfg.N, atomOpen cfg j)) = 0 :=
    measure_mono_null hdiff ((Set.finite_range cfg.angle).measure_zero volume)
  exact Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨hzero, by
    rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩)

lemma sin_half_sub_add_two_pi (θ t : ℝ) :
    Real.sin ((θ + 2 * Real.pi - t) / 2) = -Real.sin ((θ - t) / 2) := by
  have h : (θ + 2 * Real.pi - t) / 2 = (θ - t) / 2 + Real.pi := by ring
  rw [h, Real.sin_add_pi]

lemma cos_half_sub_add_two_pi (θ t : ℝ) :
    Real.cos ((θ + 2 * Real.pi - t) / 2) = -Real.cos ((θ - t) / 2) := by
  have h : (θ + 2 * Real.pi - t) / 2 = (θ - t) / 2 + Real.pi := by ring
  rw [h, Real.cos_add_pi]

lemma atomTerm_periodic (cfg : AtomicConfig) (j : Fin cfg.N) :
    Function.Periodic (atomTerm cfg j) (2 * Real.pi) := by
  intro θ
  unfold atomTerm
  rw [sin_half_sub_add_two_pi, neg_sq]

lemma atomicSlope_periodic (cfg : AtomicConfig) :
    Function.Periodic (atomicSlope cfg) (2 * Real.pi) := by
  intro θ
  simp only [atomicSlope_eq_sum]
  exact Finset.sum_congr rfl fun j _ => atomTerm_periodic cfg j θ

lemma atomTerm_measurable (cfg : AtomicConfig) (j : Fin cfg.N) :
    Measurable (atomTerm cfg j) := by
  unfold atomTerm
  refine measurable_const.div (measurable_const.mul ?_)
  exact (Real.continuous_sin.measurable.comp
    ((measurable_id.sub measurable_const).div_const 2)).pow_const 2

lemma atomicSlope_measurable (cfg : AtomicConfig) :
    Measurable (atomicSlope cfg) := by
  have h : atomicSlope cfg = fun θ => ∑ j : Fin cfg.N, atomTerm cfg j θ :=
    funext (atomicSlope_eq_sum cfg)
  rw [h]
  exact Finset.measurable_sum Finset.univ (fun j _ => atomTerm_measurable cfg j)

lemma atomicPhase_measurable (cfg : AtomicConfig) :
    Measurable (atomicPhase cfg) := by
  unfold atomicPhase
  refine Measurable.neg (Finset.measurable_sum Finset.univ fun j _ => ?_)
  refine measurable_const.mul ?_
  have harg : Measurable (fun θ : ℝ => (θ - cfg.angle j) / 2) :=
    (measurable_id.sub measurable_const).div_const 2
  exact (Real.continuous_cos.measurable.comp harg).div
    (Real.continuous_sin.measurable.comp harg)

/-- Shifting a `T`-periodic set integral on `(a, a + T)` to `(b, b + T)` leaves its value unchanged. -/
lemma periodic_setIntegral_Ioo_eq {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {P : ℝ → Prop}
    (hf : Function.Periodic f T) (hP : ∀ x, P (x + T) ↔ P x)
    (hPm : MeasurableSet {x : ℝ | P x}) (a b : ℝ) :
    ∫ θ in {θ ∈ Set.Ioo a (a + T) | P θ}, f θ =
      ∫ θ in {θ ∈ Set.Ioo b (b + T) | P θ}, f θ := by
  let g : ℝ → ℝ := Set.indicator {x : ℝ | P x} f
  have hg : Function.Periodic g T := by
    intro x
    by_cases hx : P x
    · have hx' : P (x + T) := (hP x).mpr hx
      simp [g, hx, hx', hf x]
    · have hx' : ¬ P (x + T) := fun h => hx ((hP x).mp h)
      simp [g, hx, hx']
  have hInt : ∀ c : ℝ,
      ∫ θ in {θ ∈ Set.Ioo c (c + T) | P θ}, f θ = ∫ θ in c..(c + T), g θ := by
    intro c
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    have hset : {θ ∈ Set.Ioo c (c + T) | P θ} = Set.Ioo c (c + T) ∩ {x : ℝ | P x} := rfl
    rw [hset, ← MeasureTheory.setIntegral_indicator hPm]
  rw [hInt a, hInt b]
  exact hg.intervalIntegral_add_eq a b

/-- Shifting a `T`-periodic measurable set on `(a, a + T)` to `(b, b + T)` preserves its measure. -/
lemma periodic_volume_Ioo_toReal_eq {T : ℝ} (hT : 0 < T) {P : ℝ → Prop}
    (hP : ∀ x, P (x + T) ↔ P x) (hPm : MeasurableSet {x : ℝ | P x}) (a b : ℝ) :
    (volume {θ ∈ Set.Ioo a (a + T) | P θ}).toReal =
      (volume {θ ∈ Set.Ioo b (b + T) | P θ}).toReal := by
  have h := periodic_setIntegral_Ioo_eq hT (f := fun _ : ℝ => (1 : ℝ))
    (fun _ => rfl) hP hPm a b
  simpa [MeasureTheory.measureReal_def] using h

/-- Cyclic shift of `cfg` starting at the first atom strictly after `atomOpen cfg j₀`. -/
noncomputable def AtomicConfig.shiftAfter (cfg : AtomicConfig) (j₀ : Fin cfg.N) : AtomicConfig where
  N := cfg.N
  hN := cfg.hN
  mass i :=
    if h : j₀.1 + 1 + i.1 < cfg.N then
      cfg.mass ⟨j₀.1 + 1 + i.1, h⟩
    else
      cfg.mass ⟨j₀.1 + 1 + i.1 - cfg.N, by omega⟩
  hmass i := by
    split_ifs <;> exact cfg.hmass _
  angle i :=
    if h : j₀.1 + 1 + i.1 < cfg.N then
      cfg.angle ⟨j₀.1 + 1 + i.1, h⟩
    else
      cfg.angle ⟨j₀.1 + 1 + i.1 - cfg.N, by omega⟩ + 2 * Real.pi
  hangle_strict := by
    intro a b hab
    by_cases ha : j₀.1 + 1 + a.1 < cfg.N
    · by_cases hb : j₀.1 + 1 + b.1 < cfg.N
      · simp only [ha, hb, ↓reduceDIte]
        exact cfg.hangle_strict (by change j₀.1 + 1 + a.1 < j₀.1 + 1 + b.1; omega)
      · simp only [ha, hb, ↓reduceDIte]
        have ha_le_last : cfg.angle ⟨j₀.1 + 1 + a.1, ha⟩ ≤ cfg.angle ⟨cfg.N - 1, by omega⟩ :=
          cfg.hangle_strict.monotone (by change j₀.1 + 1 + a.1 ≤ cfg.N - 1; omega)
        have hfirst_le_b : cfg.angle ⟨0, by omega⟩ ≤
            cfg.angle ⟨j₀.1 + 1 + b.1 - cfg.N, by omega⟩ :=
          cfg.hangle_strict.monotone (by change 0 ≤ j₀.1 + 1 + b.1 - cfg.N; omega)
        linarith [cfg.hangle_span]
    · have hb : ¬ (j₀.1 + 1 + b.1 < cfg.N) := by omega
      simp only [ha, hb, ↓reduceDIte]
      have hlt := cfg.hangle_strict
        (a := ⟨j₀.1 + 1 + a.1 - cfg.N, by omega⟩)
        (b := ⟨j₀.1 + 1 + b.1 - cfg.N, by omega⟩)
        (by change j₀.1 + 1 + a.1 - cfg.N < j₀.1 + 1 + b.1 - cfg.N; omega)
      linarith
  hangle_span := by
    have hlast_not : ¬ (j₀.1 + 1 + (cfg.N - 1) < cfg.N) := by omega
    simp only [hlast_not, ↓reduceDIte]
    have hidx : (⟨j₀.1 + 1 + (cfg.N - 1) - cfg.N, by omega⟩ : Fin cfg.N) = j₀ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
    by_cases hnext_lt : j₀.1 + 1 + 0 < cfg.N
    · simp only [hnext_lt, ↓reduceDIte]
      have hlt : cfg.angle j₀ < cfg.angle ⟨j₀.1 + 1 + 0, hnext_lt⟩ :=
        cfg.hangle_strict (by change j₀.1 < j₀.1 + 1 + 0; omega)
      linarith
    · simp only [hnext_lt, ↓reduceDIte]
      have hj₀_le_last : cfg.angle j₀ ≤ cfg.angle ⟨cfg.N - 1, by omega⟩ :=
        cfg.hangle_strict.monotone (by change j₀.1 ≤ cfg.N - 1; omega)
      have h0eq : (⟨j₀.1 + 1 + 0 - cfg.N, by omega⟩ : Fin cfg.N) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h0eq]
      linarith [cfg.hangle_span]

lemma shiftAfter_atomicSlope (cfg : AtomicConfig) (j₀ : Fin cfg.N) (θ : ℝ) :
    atomicSlope (cfg.shiftAfter j₀) θ = atomicSlope cfg θ := by
  let e : Fin cfg.N ≃ Fin cfg.N :=
    { toFun := fun i =>
        if h : j₀.1 + 1 + i.1 < cfg.N then ⟨j₀.1 + 1 + i.1, h⟩
        else ⟨j₀.1 + 1 + i.1 - cfg.N, by omega⟩
      invFun := fun k =>
        if h : j₀.1 + 1 ≤ k.1 then ⟨k.1 - (j₀.1 + 1), by omega⟩
        else ⟨k.1 + cfg.N - (j₀.1 + 1), by omega⟩
      left_inv := fun i => by
        by_cases h : j₀.1 + 1 + i.1 < cfg.N
        · simp only [h, ↓reduceDIte]
          have hge_shift : j₀.1 + 1 ≤ j₀.1 + 1 + i.1 := by omega
          simp only [hge_shift, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        · simp only [h, ↓reduceDIte]
          have hnot_ge : ¬ (j₀.1 + 1 ≤ j₀.1 + 1 + i.1 - cfg.N) := by omega
          simp only [hnot_ge, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
      right_inv := fun k => by
        by_cases h : j₀.1 + 1 ≤ k.1
        · simp only [h, ↓reduceDIte]
          have hlt_N : j₀.1 + 1 + (k.1 - (j₀.1 + 1)) < cfg.N := by omega
          simp only [hlt_N, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        · simp only [h, ↓reduceDIte]
          have hnot_lt : ¬ (j₀.1 + 1 + (k.1 + cfg.N - (j₀.1 + 1)) < cfg.N) := by omega
          simp only [hnot_lt, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega) }
  simp only [atomicSlope_eq_sum]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  unfold atomTerm AtomicConfig.shiftAfter
  by_cases h : j₀.1 + 1 + i.1 < cfg.N
  · simp [e, h]
  · have hei : e i = ⟨j₀.1 + 1 + i.1 - cfg.N, by omega⟩ := by
      simp [e, h]
    rw [hei]
    simp only [h, ↓reduceDIte]
    have hsin :
        Real.sin ((θ - (cfg.angle ⟨j₀.1 + 1 + i.1 - cfg.N, by omega⟩ + 2 * Real.pi)) / 2) =
          -Real.sin ((θ - cfg.angle ⟨j₀.1 + 1 + i.1 - cfg.N, by omega⟩) / 2) := by
      have heq : (θ - (cfg.angle ⟨j₀.1 + 1 + i.1 - cfg.N, by omega⟩ + 2 * Real.pi)) / 2 =
          (θ - cfg.angle ⟨j₀.1 + 1 + i.1 - cfg.N, by omega⟩) / 2 - Real.pi := by ring
      rw [heq, Real.sin_sub_pi]
    rw [hsin, neg_sq]

lemma shiftAfter_angle_bounds (cfg : AtomicConfig) (j₀ : Fin cfg.N) {θ_base : ℝ}
    (hθ : θ_base ∈ atomOpen cfg j₀) :
    θ_base < (cfg.shiftAfter j₀).angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one cfg.hN⟩ ∧
      (cfg.shiftAfter j₀).angle ⟨cfg.N - 1, by
        change cfg.N - 1 < cfg.N; have := cfg.hN; omega⟩ < θ_base + 2 * Real.pi := by
  constructor
  · have hlt : θ_base < atomPoint cfg j₀.succ := hθ.2
    unfold atomPoint at hlt
    unfold AtomicConfig.shiftAfter
    by_cases hnext_lt : j₀.1 + 1 < cfg.N
    · have hnext_lt_add : j₀.1 + 1 + 0 < cfg.N := by omega
      simp only [hnext_lt_add, ↓reduceDIte]
      simpa [hnext_lt] using hlt
    · have hnext_lt_add : ¬ (j₀.1 + 1 + 0 < cfg.N) := by omega
      simp only [hnext_lt_add, ↓reduceDIte]
      have hidx : (⟨j₀.1 + 1 + 0 - cfg.N, by omega⟩ : Fin cfg.N) =
          ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one cfg.hN⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]
      simpa [hnext_lt, AtomicConfig.firstAngle] using hlt
  · have hgt : atomPoint cfg j₀.castSucc < θ_base := hθ.1
    rw [atomPoint_castSucc] at hgt
    unfold AtomicConfig.shiftAfter
    have hlast : ¬ (j₀.1 + 1 + (cfg.N - 1) < cfg.N) := by omega
    simp only [hlast, ↓reduceDIte]
    have hidx : (⟨j₀.1 + 1 + (cfg.N - 1) - cfg.N, by omega⟩ : Fin cfg.N) = j₀ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
    linarith

/-! ### Derivatives, strict convexity, boundary blowup, and level sets -/

lemma sin_half_sub_ne_zero_of_mem_atomOpen (cfg : AtomicConfig) (j : Fin cfg.N)
    {θ : ℝ} (hθ : θ ∈ atomOpen cfg j) (k : Fin cfg.N) :
    Real.sin ((θ - cfg.angle k) / 2) ≠ 0 := by
  by_cases hkj : k ≤ j
  · have hangle_lt : cfg.angle k < θ := by
      have hle : atomPoint cfg k.castSucc ≤ atomPoint cfg j.castSucc :=
        (atomPoint_strictMono cfg).monotone (by exact hkj)
      rw [atomPoint_castSucc] at hle
      exact lt_of_le_of_lt hle hθ.1
    have hθ_lt_wrap : θ < cfg.angle k + 2 * Real.pi := by
      have hθ_lt : θ < cfg.firstAngle + 2 * Real.pi := (atomOpen_subset cfg j hθ).2
      have hfirst : cfg.firstAngle ≤ cfg.angle k :=
        cfg.hangle_strict.monotone (show (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one cfg.hN⟩ : Fin cfg.N) ≤ k from Nat.zero_le k.1)
      linarith
    have hpos : 0 < Real.sin ((θ - cfg.angle k) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    exact hpos.ne'
  · have hjk : j < k := lt_of_not_ge hkj
    have hθ_lt : θ < cfg.angle k := by
      have hle : atomPoint cfg j.succ ≤ atomPoint cfg k.castSucc :=
        (atomPoint_strictMono cfg).monotone (by change j.1 + 1 ≤ k.1; exact hjk)
      rw [atomPoint_castSucc] at hle
      exact lt_of_lt_of_le hθ.2 hle
    have hwrap_lt_θ : cfg.angle k - 2 * Real.pi < θ := by
      have hθ_gt : cfg.firstAngle < θ := (atomOpen_subset cfg j hθ).1
      have hk_lt : cfg.angle k < cfg.firstAngle + 2 * Real.pi := by
        have hle : cfg.angle k ≤ cfg.angle ⟨cfg.N - 1, by omega⟩ :=
          cfg.hangle_strict.monotone (by change k.1 ≤ cfg.N - 1; omega)
        exact lt_of_le_of_lt hle cfg.hangle_span
      linarith
    have hneg : Real.sin ((θ - cfg.angle k) / 2) < 0 := by
      have hpos : 0 < Real.sin ((cfg.angle k - θ) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have heq : (θ - cfg.angle k) / 2 = -((cfg.angle k - θ) / 2) := by ring
      rw [heq, Real.sin_neg]
      linarith
    exact hneg.ne

lemma hasDerivAt_cot_term (m s θ : ℝ) (hsin : Real.sin ((θ - s) / 2) ≠ 0) :
    HasDerivAt (fun x => -(m * (Real.cos ((x - s) / 2) / Real.sin ((x - s) / 2))))
      (m / (2 * (Real.sin ((θ - s) / 2)) ^ 2)) θ := by
  have hu : HasDerivAt (fun x : ℝ => (x - s) / 2) (1 / 2) θ := by
    have h := ((hasDerivAt_id θ).sub_const s).div_const 2
    simpa using h
  have hcos : HasDerivAt (fun x : ℝ => Real.cos ((x - s) / 2))
      (-Real.sin ((θ - s) / 2) * (1 / 2)) θ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos ((θ - s) / 2)).comp θ hu
  have hsin' : HasDerivAt (fun x : ℝ => Real.sin ((x - s) / 2))
      (Real.cos ((θ - s) / 2) * (1 / 2)) θ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin ((θ - s) / 2)).comp θ hu
  have hdiv := hcos.div hsin' hsin
  have hmul := (hdiv.const_mul m).neg
  have hsc : (Real.sin ((θ - s) / 2)) ^ 2 = 1 - (Real.cos ((θ - s) / 2)) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq ((θ - s) / 2)]
  have heq :
      -(m * ((-Real.sin ((θ - s) / 2) * (1 / 2) * Real.sin ((θ - s) / 2) -
          Real.cos ((θ - s) / 2) * (Real.cos ((θ - s) / 2) * (1 / 2))) /
        Real.sin ((θ - s) / 2) ^ 2)) =
      m / (2 * Real.sin ((θ - s) / 2) ^ 2) := by
    field_simp [hsin]
    rw [hsc]
    ring
  exact heq ▸ hmul

lemma hasDerivAt_atomicPhase_of_mem_atomOpen (cfg : AtomicConfig) (j : Fin cfg.N)
    {θ : ℝ} (hθ : θ ∈ atomOpen cfg j) :
    HasDerivAt (atomicPhase cfg) (atomicSlope cfg θ) θ := by
  have hsum :
      HasDerivAt (fun x => ∑ k : Fin cfg.N,
          -(cfg.mass k * (Real.cos ((x - cfg.angle k) / 2) / Real.sin ((x - cfg.angle k) / 2))))
        (∑ k : Fin cfg.N, atomTerm cfg k θ) θ :=
    HasDerivAt.fun_sum fun k _ =>
      hasDerivAt_cot_term (cfg.mass k) (cfg.angle k) θ
        (sin_half_sub_ne_zero_of_mem_atomOpen cfg j hθ k)
  have hfn :
      (fun x => ∑ k : Fin cfg.N,
          -(cfg.mass k * (Real.cos ((x - cfg.angle k) / 2) / Real.sin ((x - cfg.angle k) / 2)))) =
        atomicPhase cfg := by
    ext x
    simp [atomicPhase]
  rwa [hfn] at hsum

private lemma hasDerivAt_single_slope (m s θ : ℝ) (hsin : Real.sin ((θ - s) / 2) ≠ 0) :
    HasDerivAt (fun x => m / (2 * (Real.sin ((x - s) / 2)) ^ 2))
      (-(m / 2) * (Real.cos ((θ - s) / 2) / (Real.sin ((θ - s) / 2)) ^ 3)) θ := by
  have hu : HasDerivAt (fun x : ℝ => (x - s) / 2) (1 / 2) θ := by
    simpa using ((hasDerivAt_id θ).sub_const s).div_const 2
  have hsin' : HasDerivAt (fun x : ℝ => Real.sin ((x - s) / 2))
      (Real.cos ((θ - s) / 2) * (1 / 2)) θ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin ((θ - s) / 2)).comp θ hu
  have hsq : HasDerivAt (fun x : ℝ => 2 * (Real.sin ((x - s) / 2)) ^ 2)
      (2 * ((2 : ℕ) * Real.sin ((θ - s) / 2) ^ (2 - 1) * (Real.cos ((θ - s) / 2) * (1 / 2)))) θ :=
    (hsin'.pow 2).const_mul 2
  have hden : 2 * (Real.sin ((θ - s) / 2)) ^ 2 ≠ 0 := by positivity
  have hdiv := (hasDerivAt_const θ m).div hsq hden
  have heq :
      (0 * (2 * Real.sin ((θ - s) / 2) ^ 2) -
          m * (2 * (↑(2 : ℕ) * Real.sin ((θ - s) / 2) ^ (2 - 1) *
            (Real.cos ((θ - s) / 2) * (1 / 2))))) /
        (2 * Real.sin ((θ - s) / 2) ^ 2) ^ 2 =
      -(m / 2) * (Real.cos ((θ - s) / 2) / Real.sin ((θ - s) / 2) ^ 3) := by
    norm_num
    field_simp [hsin]
  exact heq ▸ hdiv

private lemma hasDerivAt_single_slope_deriv (m s θ : ℝ) (hsin : Real.sin ((θ - s) / 2) ≠ 0) :
    HasDerivAt (fun x => -(m / 2) * (Real.cos ((x - s) / 2) / (Real.sin ((x - s) / 2)) ^ 3))
      ((m / 4) * (1 + 2 * (Real.cos ((θ - s) / 2)) ^ 2) / (Real.sin ((θ - s) / 2)) ^ 4) θ := by
  have hu : HasDerivAt (fun x : ℝ => (x - s) / 2) (1 / 2) θ := by
    simpa using ((hasDerivAt_id θ).sub_const s).div_const 2
  have hcos : HasDerivAt (fun x : ℝ => Real.cos ((x - s) / 2))
      (-Real.sin ((θ - s) / 2) * (1 / 2)) θ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos ((θ - s) / 2)).comp θ hu
  have hsin' : HasDerivAt (fun x : ℝ => Real.sin ((x - s) / 2))
      (Real.cos ((θ - s) / 2) * (1 / 2)) θ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin ((θ - s) / 2)).comp θ hu
  have hcube := hsin'.pow 3
  have hden : (Real.sin ((θ - s) / 2)) ^ 3 ≠ 0 := pow_ne_zero 3 hsin
  have hdiv := (hcos.div hcube hden).const_mul (-(m / 2))
  have hsc : (Real.sin ((θ - s) / 2)) ^ 2 = 1 - (Real.cos ((θ - s) / 2)) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq ((θ - s) / 2)]
  have heq :
      -(m / 2) *
        ((-Real.sin ((θ - s) / 2) * (1 / 2) * Real.sin ((θ - s) / 2) ^ 3 -
            Real.cos ((θ - s) / 2) *
              (↑(3 : ℕ) * Real.sin ((θ - s) / 2) ^ (3 - 1) * (Real.cos ((θ - s) / 2) * (1 / 2)))) /
          (Real.sin ((θ - s) / 2) ^ 3) ^ 2) =
      (m / 4) * (1 + 2 * Real.cos ((θ - s) / 2) ^ 2) / Real.sin ((θ - s) / 2) ^ 4 := by
    norm_num
    field_simp [hsin]
    rw [hsc]
    ring
  exact heq ▸ hdiv

lemma continuousOn_atomicPhase_atomOpen (cfg : AtomicConfig) (j : Fin cfg.N) :
    ContinuousOn (atomicPhase cfg) (atomOpen cfg j) :=
  fun _ hθ => (hasDerivAt_atomicPhase_of_mem_atomOpen cfg j hθ).continuousAt.continuousWithinAt

lemma continuousOn_atomicSlope_atomOpen (cfg : AtomicConfig) (j : Fin cfg.N) :
    ContinuousOn (atomicSlope cfg) (atomOpen cfg j) := by
  intro θ hθ
  have hd : HasDerivAt (atomicSlope cfg)
      (∑ k : Fin cfg.N, -(cfg.mass k / 2) *
        (Real.cos ((θ - cfg.angle k) / 2) / (Real.sin ((θ - cfg.angle k) / 2)) ^ 3)) θ := by
    have hfn : atomicSlope cfg = fun x => ∑ k : Fin cfg.N, atomTerm cfg k x :=
      funext (atomicSlope_eq_sum cfg)
    rw [hfn]
    exact HasDerivAt.fun_sum fun k _ =>
      hasDerivAt_single_slope (cfg.mass k) (cfg.angle k) θ
        (sin_half_sub_ne_zero_of_mem_atomOpen cfg j hθ k)
  exact hd.continuousAt.continuousWithinAt

lemma atomicSlope_pos_of_mem_atomOpen (cfg : AtomicConfig) (j : Fin cfg.N)
    {θ : ℝ} (hθ : θ ∈ atomOpen cfg j) :
    0 < atomicSlope cfg θ := by
  rw [atomicSlope_eq_sum]
  have hterm_pos : 0 < atomTerm cfg j θ := by
    unfold atomTerm
    have hsin : Real.sin ((θ - cfg.angle j) / 2) ≠ 0 :=
      sin_half_sub_ne_zero_of_mem_atomOpen cfg j hθ j
    have hm : 0 < cfg.mass j := cfg.hmass j
    have hsq : 0 < 2 * (Real.sin ((θ - cfg.angle j) / 2)) ^ 2 := by positivity
    exact div_pos hm hsq
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum (fun k _ => atomTerm_nonneg cfg k θ) (Finset.mem_univ j))

lemma strictConvexOn_atomicSlope_atomOpen (cfg : AtomicConfig) (j : Fin cfg.N) :
    StrictConvexOn ℝ (atomOpen cfg j) (atomicSlope cfg) := by
  let D := atomOpen cfg j
  have hDopen : IsOpen D := isOpen_Ioo
  have hDconv : Convex ℝ D := convex_Ioo _ _
  have hterm : ∀ k : Fin cfg.N, StrictConvexOn ℝ D (atomTerm cfg k) := by
    intro k
    refine strictConvexOn_of_deriv2_pos hDconv
      (fun θ hθ => (hasDerivAt_single_slope (cfg.mass k) (cfg.angle k) θ
        (sin_half_sub_ne_zero_of_mem_atomOpen cfg j hθ k)).continuousAt.continuousWithinAt) ?_
    intro θ hθ
    rw [hDopen.interior_eq] at hθ
    have hsin : Real.sin ((θ - cfg.angle k) / 2) ≠ 0 :=
      sin_half_sub_ne_zero_of_mem_atomOpen cfg j hθ k
    have hev : deriv (atomTerm cfg k) =ᶠ[𝓝 θ]
        fun x => -(cfg.mass k / 2) *
          (Real.cos ((x - cfg.angle k) / 2) / (Real.sin ((x - cfg.angle k) / 2)) ^ 3) := by
      filter_upwards [hDopen.mem_nhds hθ] with x hx
      exact (hasDerivAt_single_slope (cfg.mass k) (cfg.angle k) x
        (sin_half_sub_ne_zero_of_mem_atomOpen cfg j hx k)).deriv
    have hd_second : HasDerivAt (deriv (atomTerm cfg k))
        ((cfg.mass k / 4) * (1 + 2 * (Real.cos ((θ - cfg.angle k) / 2)) ^ 2) /
          (Real.sin ((θ - cfg.angle k) / 2)) ^ 4) θ :=
      (hasDerivAt_single_slope_deriv (cfg.mass k) (cfg.angle k) θ hsin).congr_of_eventuallyEq hev
    change 0 < deriv (deriv (atomTerm cfg k)) θ
    rw [hd_second.deriv]
    have hm : 0 < cfg.mass k := cfg.hmass k
    have hnum : 0 < 1 + 2 * (Real.cos ((θ - cfg.angle k) / 2)) ^ 2 := by positivity
    have hden : 0 < (Real.sin ((θ - cfg.angle k) / 2)) ^ 4 := by
      have : 0 < (Real.sin ((θ - cfg.angle k) / 2)) ^ 2 := sq_pos_of_ne_zero hsin
      nlinarith
    positivity
  have hsum : ∀ s : Finset (Fin cfg.N), s.Nonempty →
      StrictConvexOn ℝ D (fun θ => ∑ k ∈ s, atomTerm cfg k θ) := by
    intro s
    refine Finset.cons_induction ?_ ?_ s
    · intro h
      exact absurd h Finset.not_nonempty_empty
    · intro k t hkt ih _
      by_cases ht : t.Nonempty
      · have hfn : (fun θ => ∑ x ∈ Finset.cons k t hkt, atomTerm cfg x θ) =
            atomTerm cfg k + fun θ => ∑ x ∈ t, atomTerm cfg x θ := by
          ext θ
          simp [hkt]
        rw [hfn]
        exact (hterm k).add (ih ht)
      · have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
        have hfn : (fun θ => ∑ x ∈ Finset.cons k t hkt, atomTerm cfg x θ) = atomTerm cfg k := by
          ext θ
          simp [ht0]
        rw [hfn]
        exact hterm k
  have huniv : (Finset.univ : Finset (Fin cfg.N)).Nonempty :=
    ⟨j, Finset.mem_univ j⟩
  have hfn : atomicSlope cfg = fun θ => ∑ k : Fin cfg.N, atomTerm cfg k θ :=
    funext (atomicSlope_eq_sum cfg)
  rw [hfn]
  exact hsum Finset.univ huniv

private lemma tendsto_single_slope_atTop_right (m a : ℝ) (hm : 0 < m) :
    Tendsto (fun θ => m / (2 * (Real.sin ((θ - a) / 2)) ^ 2)) (𝓝[>] a) atTop := by
  have hden_zero : Tendsto (fun θ => 2 * (Real.sin ((θ - a) / 2)) ^ 2) (𝓝[>] a) (𝓝 0) := by
    have hc : Continuous (fun θ : ℝ => 2 * (Real.sin ((θ - a) / 2)) ^ 2) := by fun_prop
    have hsin_zero : 2 * (Real.sin ((a - a) / 2)) ^ 2 = 0 := by simp
    exact hsin_zero ▸ (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hden_pos : ∀ᶠ θ in 𝓝[>] a, 0 < 2 * (Real.sin ((θ - a) / 2)) ^ 2 := by
    have hmem : Set.Ioo a (a + 2 * Real.pi) ∈ 𝓝[>] a :=
      Ioo_mem_nhdsGT (by linarith [Real.pi_pos])
    filter_upwards [hmem] with θ hθ
    have hsin : 0 < Real.sin ((θ - a) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    positivity
  have hgt : Tendsto (fun θ => 2 * (Real.sin ((θ - a) / 2)) ^ 2) (𝓝[>] a) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_zero hden_pos
  have hinv : Tendsto (fun θ => (2 * (Real.sin ((θ - a) / 2)) ^ 2)⁻¹) (𝓝[>] a) atTop :=
    tendsto_inv_nhdsGT_zero.comp hgt
  simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hm hinv

private lemma tendsto_single_slope_atTop_left (m b : ℝ) (hm : 0 < m) :
    Tendsto (fun θ => m / (2 * (Real.sin ((θ - b) / 2)) ^ 2)) (𝓝[<] b) atTop := by
  have hden_zero : Tendsto (fun θ => 2 * (Real.sin ((θ - b) / 2)) ^ 2) (𝓝[<] b) (𝓝 0) := by
    have hc : Continuous (fun θ : ℝ => 2 * (Real.sin ((θ - b) / 2)) ^ 2) := by fun_prop
    have hsin_zero : 2 * (Real.sin ((b - b) / 2)) ^ 2 = 0 := by simp
    exact hsin_zero ▸ (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hden_pos : ∀ᶠ θ in 𝓝[<] b, 0 < 2 * (Real.sin ((θ - b) / 2)) ^ 2 := by
    have hmem : Set.Ioo (b - 2 * Real.pi) b ∈ 𝓝[<] b :=
      Ioo_mem_nhdsLT (by linarith [Real.pi_pos])
    filter_upwards [hmem] with θ hθ
    have hsin : 0 < Real.sin ((b - θ) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2]) (by linarith [hθ.1])
    have heq : (θ - b) / 2 = -((b - θ) / 2) := by ring
    rw [heq, Real.sin_neg, neg_sq]
    positivity
  have hgt : Tendsto (fun θ => 2 * (Real.sin ((θ - b) / 2)) ^ 2) (𝓝[<] b) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_zero hden_pos
  have hinv : Tendsto (fun θ => (2 * (Real.sin ((θ - b) / 2)) ^ 2)⁻¹) (𝓝[<] b) atTop :=
    tendsto_inv_nhdsGT_zero.comp hgt
  simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hm hinv

lemma tendsto_atomicSlope_left (cfg : AtomicConfig) (j : Fin cfg.N) :
    Tendsto (atomicSlope cfg) (𝓝[>] (atomPoint cfg j.castSucc)) atTop := by
  rw [atomPoint_castSucc]
  refine tendsto_atTop_mono (fun θ => ?_)
    (tendsto_single_slope_atTop_right (cfg.mass j) (cfg.angle j) (cfg.hmass j))
  rw [atomicSlope_eq_sum]
  exact Finset.single_le_sum (fun k _ => atomTerm_nonneg cfg k θ) (Finset.mem_univ j)

lemma tendsto_atomicSlope_right (cfg : AtomicConfig) (j : Fin cfg.N) :
    Tendsto (atomicSlope cfg) (𝓝[<] (atomPoint cfg j.succ)) atTop := by
  by_cases hlt : j.1 + 1 < cfg.N
  · have hpt : atomPoint cfg j.succ = cfg.angle ⟨j.1 + 1, hlt⟩ := by
      simp [atomPoint, hlt]
    rw [hpt]
    refine tendsto_atTop_mono (fun θ => ?_)
      (tendsto_single_slope_atTop_left (cfg.mass ⟨j.1 + 1, hlt⟩)
        (cfg.angle ⟨j.1 + 1, hlt⟩) (cfg.hmass _))
    rw [atomicSlope_eq_sum]
    exact Finset.single_le_sum (fun k _ => atomTerm_nonneg cfg k θ)
      (Finset.mem_univ (⟨j.1 + 1, hlt⟩ : Fin cfg.N))
  · have hpt : atomPoint cfg j.succ = cfg.firstAngle + 2 * Real.pi := by
      simp [atomPoint, hlt]
    rw [hpt]
    let k0 : Fin cfg.N := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one cfg.hN⟩
    have hterm_eq : ∀ θ,
        cfg.mass k0 / (2 * (Real.sin ((θ - (cfg.firstAngle + 2 * Real.pi)) / 2)) ^ 2) =
          atomTerm cfg k0 θ := by
      intro θ
      unfold atomTerm AtomicConfig.firstAngle
      have hsin : Real.sin ((θ - (cfg.angle k0 + 2 * Real.pi)) / 2) =
          -Real.sin ((θ - cfg.angle k0) / 2) := by
        have heq : (θ - (cfg.angle k0 + 2 * Real.pi)) / 2 =
            (θ - cfg.angle k0) / 2 - Real.pi := by ring
        rw [heq, Real.sin_sub_pi]
      rw [hsin, neg_sq]
    refine tendsto_atTop_mono (fun θ => ?_)
      (tendsto_single_slope_atTop_left (cfg.mass k0)
        (cfg.firstAngle + 2 * Real.pi) (cfg.hmass k0))
    rw [hterm_eq, atomicSlope_eq_sum]
    exact Finset.single_le_sum (fun k _ => atomTerm_nonneg cfg k θ) (Finset.mem_univ k0)

lemma exists_unique_min_atomOpen (cfg : AtomicConfig) (j : Fin cfg.N) :
    ∃ θs ∈ atomOpen cfg j,
      (∀ θ ∈ atomOpen cfg j, atomicSlope cfg θs ≤ atomicSlope cfg θ) ∧
      StrictAntiOn (atomicSlope cfg) (Set.Ioc (atomPoint cfg j.castSucc) θs) ∧
      StrictMonoOn (atomicSlope cfg) (Set.Ico θs (atomPoint cfg j.succ)) := by
  set a := atomPoint cfg j.castSucc
  set b := atomPoint cfg j.succ
  have hab : a < b := atomPoint_strictMono cfg j.castSucc_lt_succ
  let mid : ℝ := (a + b) / 2
  have hmid : mid ∈ atomOpen cfg j := by
    change a < mid ∧ mid < b
    dsimp only [mid]
    constructor <;> linarith
  let M : ℝ := atomicSlope cfg mid + 1
  have hleft := (tendsto_atomicSlope_left cfg j).eventually (Filter.eventually_gt_atTop M)
  have hright := (tendsto_atomicSlope_right cfg j).eventually (Filter.eventually_gt_atTop M)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hleft hright
  rcases hleft with ⟨δ₁, hδ₁, hL⟩
  rcases hright with ⟨δ₂, hδ₂, hR⟩
  let a' : ℝ := a + min (δ₁ / 2) ((mid - a) / 2)
  let b' : ℝ := b - min (δ₂ / 2) ((b - mid) / 2)
  have ha' : a < a' ∧ a' < mid := by
    have hstep_pos : 0 < min (δ₁ / 2) ((mid - a) / 2) := lt_min (by linarith) (by linarith [hmid.1])
    have hstep_le : min (δ₁ / 2) ((mid - a) / 2) ≤ (mid - a) / 2 := min_le_right _ _
    exact ⟨by linarith, by linarith [hmid.1]⟩
  have hb' : mid < b' ∧ b' < b := by
    have hstep_pos : 0 < min (δ₂ / 2) ((b - mid) / 2) := lt_min (by linarith) (by linarith [hmid.2])
    have hstep_le : min (δ₂ / 2) ((b - mid) / 2) ≤ (b - mid) / 2 := min_le_right _ _
    exact ⟨by linarith [hmid.2], by linarith⟩
  have hsub : Set.Icc a' b' ⊆ atomOpen cfg j := by
    intro θ hθ
    exact ⟨by linarith [ha'.1, hθ.1], by linarith [hb'.2, hθ.2]⟩
  have hcomp : IsCompact (Set.Icc a' b') := isCompact_Icc
  have hne : (Set.Icc a' b').Nonempty := ⟨mid, ha'.2.le, hb'.1.le⟩
  obtain ⟨θs, hθs_mem, hθs_min⟩ :=
    hcomp.exists_isMinOn hne ((continuousOn_atomicSlope_atomOpen cfg j).mono hsub)
  have hθs_open : θs ∈ atomOpen cfg j := hsub hθs_mem
  have hθs_le_mid : atomicSlope cfg θs ≤ atomicSlope cfg mid :=
    hθs_min ⟨ha'.2.le, hb'.1.le⟩
  have hglobal : ∀ θ ∈ atomOpen cfg j, atomicSlope cfg θs ≤ atomicSlope cfg θ := by
    intro θ hθ
    by_cases hlt_left : θ < a'
    · have hdist : dist θ a < δ₁ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hθ.1)]
        have : min (δ₁ / 2) ((mid - a) / 2) ≤ δ₁ / 2 := min_le_left _ _
        linarith
      have hgt : M < atomicSlope cfg θ := hL hdist hθ.1
      linarith
    · by_cases hgt_right : b' < θ
      · have hdist : dist θ b < δ₂ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hθ.2)]
          have : min (δ₂ / 2) ((b - mid) / 2) ≤ δ₂ / 2 := min_le_left _ _
          linarith
        have hgt : M < atomicSlope cfg θ := hR hdist hθ.2
        linarith
      · exact hθs_min ⟨not_lt.mp hlt_left, not_lt.mp hgt_right⟩
  have hconv := strictConvexOn_atomicSlope_atomOpen cfg j
  have hanti : StrictAntiOn (atomicSlope cfg) (Set.Ioc a θs) := by
    intro x hx y hy hxy
    have hx_open : x ∈ atomOpen cfg j := ⟨hx.1, lt_of_le_of_lt hx.2 hθs_open.2⟩
    have hy_open : y ∈ atomOpen cfg j := ⟨hy.1, lt_of_le_of_lt hy.2 hθs_open.2⟩
    rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
    · by_contra hle
      have heq : atomicSlope cfg x = atomicSlope cfg y :=
        le_antisymm (not_lt.mp hle) (hglobal x hx_open)
      have hmid_lt := hconv.2 hx_open hθs_open (ne_of_lt hxy)
        (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
      have hmid_mem : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ atomOpen cfg j :=
        (convex_Ioo a b) hx_open hθs_open (by norm_num) (by norm_num) (by norm_num)
      have hmin_le := hglobal _ hmid_mem
      simp only [smul_eq_mul] at hmid_lt hmin_le
      linarith
    · let t : ℝ := (y - x) / (θs - x)
      have hden : 0 < θs - x := by linarith
      have ht0 : 0 < t := div_pos (by linarith) hden
      have ht1 : 0 < 1 - t := by
        rw [sub_pos, div_lt_one hden]
        linarith
      have hy_eq : (1 - t) • x + t • θs = y := by
        simp only [smul_eq_mul, t]
        field_simp [hden.ne']
        ring
      have hlt := hconv.2 hx_open hθs_open (by linarith) ht1 ht0 (by ring)
      rw [hy_eq] at hlt
      simp only [smul_eq_mul] at hlt
      have hmin_le : atomicSlope cfg θs ≤ atomicSlope cfg x := hglobal x hx_open
      nlinarith
  have hmono : StrictMonoOn (atomicSlope cfg) (Set.Ico θs b) := by
    intro x hx y hy hxy
    have hx_open : x ∈ atomOpen cfg j := ⟨lt_of_lt_of_le hθs_open.1 hx.1, hx.2⟩
    have hy_open : y ∈ atomOpen cfg j := ⟨lt_of_lt_of_le hθs_open.1 hy.1, hy.2⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
    · by_contra hle
      have heq : atomicSlope cfg y = atomicSlope cfg θs :=
        le_antisymm (not_lt.mp hle) (hglobal y hy_open)
      have hmid_lt := hconv.2 hθs_open hy_open (ne_of_lt hxy)
        (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
      have hmid_mem : (1 / 2 : ℝ) • θs + (1 / 2 : ℝ) • y ∈ atomOpen cfg j :=
        (convex_Ioo a b) hθs_open hy_open (by norm_num) (by norm_num) (by norm_num)
      have hmin_le := hglobal _ hmid_mem
      simp only [smul_eq_mul] at hmid_lt hmin_le
      linarith
    · let t : ℝ := (x - θs) / (y - θs)
      have hden : 0 < y - θs := by linarith
      have ht0 : 0 < t := div_pos (by linarith) hden
      have ht1 : 0 < 1 - t := by
        rw [sub_pos, div_lt_one hden]
        linarith
      have hx_eq : (1 - t) • θs + t • y = x := by
        simp only [smul_eq_mul, t]
        field_simp [hden.ne']
        ring
      have hlt := hconv.2 hθs_open hy_open (by linarith) ht1 ht0 (by ring)
      rw [hx_eq] at hlt
      simp only [smul_eq_mul] at hlt
      have hmin_le : atomicSlope cfg θs ≤ atomicSlope cfg y := hglobal y hy_open
      nlinarith
  exact ⟨θs, hθs_open, hglobal, hanti, hmono⟩

lemma exists_levelCrossings_atomOpen (cfg : AtomicConfig) (j : Fin cfg.N) (lam : ℝ) :
    ∃ θs cL cR : ℝ,
      atomPoint cfg j.castSucc < cL ∧ cL ≤ θs ∧ θs ≤ cR ∧ cR < atomPoint cfg j.succ ∧
      StrictAntiOn (atomicSlope cfg) (Set.Ioc (atomPoint cfg j.castSucc) θs) ∧
      StrictMonoOn (atomicSlope cfg) (Set.Ico θs (atomPoint cfg j.succ)) ∧
      (∀ θ ∈ Set.Ioo (atomPoint cfg j.castSucc) cL, lam < atomicSlope cfg θ) ∧
      (∀ θ ∈ Set.Ioo cR (atomPoint cfg j.succ), lam < atomicSlope cfg θ) ∧
      {θ ∈ atomOpen cfg j | atomicSlope cfg θ < lam} = Set.Ioo cL cR ∧
      (cL < cR → atomicSlope cfg cL = lam ∧ atomicSlope cfg cR = lam) ∧
      (cL = cR → cL = θs ∧ lam ≤ atomicSlope cfg θs) ∧
      (∀ θ ∈ atomOpen cfg j, atomicSlope cfg θ = lam → θ = cL ∨ θ = cR) := by
  set a := atomPoint cfg j.castSucc
  set b := atomPoint cfg j.succ
  obtain ⟨θs, hθs, hmin, hanti, hmono⟩ := exists_unique_min_atomOpen cfg j
  by_cases hlt : atomicSlope cfg θs < lam
  · have hL_ev := (tendsto_atomicSlope_left cfg j).eventually (Filter.eventually_gt_atTop lam)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hL_ev
    rcases hL_ev with ⟨δ₁, hδ₁, hL⟩
    let a₁ : ℝ := a + min (δ₁ / 2) ((θs - a) / 2)
    have ha₁_gt : a < a₁ := by
      have : 0 < min (δ₁ / 2) ((θs - a) / 2) := lt_min (by linarith) (by linarith [hθs.1])
      linarith
    have ha₁_lt : a₁ < θs := by
      have : min (δ₁ / 2) ((θs - a) / 2) ≤ (θs - a) / 2 := min_le_right _ _
      linarith [hθs.1]
    have ha₁_val : lam < atomicSlope cfg a₁ := by
      apply hL
      · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ha₁_gt)]
        have : min (δ₁ / 2) ((θs - a) / 2) ≤ δ₁ / 2 := min_le_left _ _
        linarith
      · exact ha₁_gt
    have hcontL : ContinuousOn (atomicSlope cfg) (Set.Icc a₁ θs) :=
      (continuousOn_atomicSlope_atomOpen cfg j).mono fun θ hθ =>
        ⟨lt_of_lt_of_le ha₁_gt hθ.1, lt_of_le_of_lt hθ.2 hθs.2⟩
    have hlamL : lam ∈ Set.Icc (atomicSlope cfg θs) (atomicSlope cfg a₁) :=
      ⟨hlt.le, ha₁_val.le⟩
    obtain ⟨cL, hcL_mem, hcL_eq⟩ := intermediate_value_Icc' ha₁_lt.le hcontL hlamL
    have hcL_gt : a < cL := lt_of_lt_of_le ha₁_gt hcL_mem.1
    have hcL_lt : cL < θs := lt_of_le_of_ne hcL_mem.2 (fun h => by rw [h] at hcL_eq; linarith)
    have hR_ev := (tendsto_atomicSlope_right cfg j).eventually (Filter.eventually_gt_atTop lam)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hR_ev
    rcases hR_ev with ⟨δ₂, hδ₂, hR⟩
    let b₁ : ℝ := b - min (δ₂ / 2) ((b - θs) / 2)
    have hb₁_lt : b₁ < b := by
      have : 0 < min (δ₂ / 2) ((b - θs) / 2) := lt_min (by linarith) (by linarith [hθs.2])
      linarith
    have hb₁_gt : θs < b₁ := by
      have : min (δ₂ / 2) ((b - θs) / 2) ≤ (b - θs) / 2 := min_le_right _ _
      linarith [hθs.2]
    have hb₁_val : lam < atomicSlope cfg b₁ := by
      apply hR
      · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hb₁_lt)]
        have : min (δ₂ / 2) ((b - θs) / 2) ≤ δ₂ / 2 := min_le_left _ _
        linarith
      · exact hb₁_lt
    have hcontR : ContinuousOn (atomicSlope cfg) (Set.Icc θs b₁) :=
      (continuousOn_atomicSlope_atomOpen cfg j).mono fun θ hθ =>
        ⟨lt_of_lt_of_le hθs.1 hθ.1, lt_of_le_of_lt hθ.2 hb₁_lt⟩
    have hlamR : lam ∈ Set.Icc (atomicSlope cfg θs) (atomicSlope cfg b₁) :=
      ⟨hlt.le, hb₁_val.le⟩
    obtain ⟨cR, hcR_mem, hcR_eq⟩ := intermediate_value_Icc hb₁_gt.le hcontR hlamR
    have hcR_lt : cR < b := lt_of_le_of_lt hcR_mem.2 hb₁_lt
    have hcR_gt : θs < cR := lt_of_le_of_ne hcR_mem.1 (fun h => by rw [← h] at hcR_eq; linarith)
    refine ⟨θs, cL, cR, hcL_gt, hcL_lt.le, hcR_gt.le, hcR_lt, hanti, hmono, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro θ hθ
      rw [← hcL_eq]
      exact hanti ⟨hθ.1, le_trans hθ.2.le hcL_lt.le⟩ ⟨hcL_gt, hcL_lt.le⟩ hθ.2
    · intro θ hθ
      rw [← hcR_eq]
      exact hmono ⟨hcR_gt.le, hcR_lt⟩ ⟨le_trans hcR_gt.le hθ.1.le, hθ.2⟩ hθ.1
    · ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
      constructor
      · rintro ⟨hθ_open, hθ_lt⟩
        constructor
        · by_contra hle
          have hθ_le : θ ≤ cL := not_lt.mp hle
          have hge : atomicSlope cfg cL ≤ atomicSlope cfg θ :=
            hanti.antitoneOn ⟨hθ_open.1, le_trans hθ_le hcL_lt.le⟩ ⟨hcL_gt, hcL_lt.le⟩ hθ_le
          linarith
        · by_contra hge
          have hcR_le : cR ≤ θ := not_lt.mp hge
          have hge' : atomicSlope cfg cR ≤ atomicSlope cfg θ :=
            hmono.monotoneOn ⟨hcR_gt.le, hcR_lt⟩ ⟨le_trans hcR_gt.le hcR_le, hθ_open.2⟩ hcR_le
          linarith
      · rintro ⟨hgt_L, hlt_R⟩
        refine ⟨⟨lt_trans hcL_gt hgt_L, lt_trans hlt_R hcR_lt⟩, ?_⟩
        rcases le_or_gt θ θs with hle | hgt
        · rw [← hcL_eq]
          exact hanti ⟨hcL_gt, hcL_lt.le⟩ ⟨lt_trans hcL_gt hgt_L, hle⟩ hgt_L
        · rw [← hcR_eq]
          exact hmono ⟨hgt.le, lt_trans hlt_R hcR_lt⟩ ⟨hcR_gt.le, hcR_lt⟩ hlt_R
    · intro _
      exact ⟨hcL_eq, hcR_eq⟩
    · intro heq
      linarith
    · intro θ hθ hEq
      rcases le_or_gt θ θs with hle | hgt
      · left
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt_cL | hgt_cL
        · have := hanti ⟨hθ.1, hle⟩ ⟨hcL_gt, hcL_lt.le⟩ hlt_cL
          linarith
        · have := hanti ⟨hcL_gt, hcL_lt.le⟩ ⟨hθ.1, hle⟩ hgt_cL
          linarith
      · right
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt_cR | hgt_cR
        · have := hmono ⟨hgt.le, hθ.2⟩ ⟨hcR_gt.le, hcR_lt⟩ hlt_cR
          linarith
        · have := hmono ⟨hcR_gt.le, hcR_lt⟩ ⟨hgt.le, hθ.2⟩ hgt_cR
          linarith
  · have hge : lam ≤ atomicSlope cfg θs := not_lt.mp hlt
    refine ⟨θs, θs, θs, hθs.1, le_rfl, le_rfl, hθs.2, hanti, hmono, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro θ hθ
      have hgt := hanti ⟨hθ.1, hθ.2.le⟩ ⟨hθs.1, le_rfl⟩ hθ.2
      linarith
    · intro θ hθ
      have hgt := hmono ⟨le_rfl, hθs.2⟩ ⟨hθ.1.le, hθ.2⟩ hθ.1
      linarith
    · ext θ
      simp only [Set.mem_ofPred_eq, Set.Ioo_self, Set.mem_empty_iff_false, iff_false, not_and,
        not_lt]
      intro hθ
      exact le_trans hge (hmin θ hθ)
    · intro h
      exact absurd h (lt_irrefl _)
    · intro _
      exact ⟨rfl, hge⟩
    · intro θ hθ hEq
      left
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt_θs | hgt_θs
      · have := hanti ⟨hθ.1, hlt_θs.le⟩ ⟨hθs.1, le_rfl⟩ hlt_θs
        linarith
      · have := hmono ⟨le_rfl, hθs.2⟩ ⟨hgt_θs.le, hθ.2⟩ hgt_θs
        linarith

lemma setOf_atomicSlope_eq_finite (cfg : AtomicConfig) (lam : ℝ) :
    {θ ∈ Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) |
        atomicSlope cfg θ = lam}.Finite := by
  have hsub :
      {θ ∈ Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) | atomicSlope cfg θ = lam} ⊆
        Set.range cfg.angle ∪
          ⋃ j : Fin cfg.N, {θ ∈ atomOpen cfg j | atomicSlope cfg θ = lam} := by
    intro θ ⟨hθ, hEq⟩
    by_cases hr : θ ∈ Set.range cfg.angle
    · exact Or.inl hr
    · right
      have hmem := mem_iUnion_atomOpen_of_not_mem_range cfg hθ hr
      rcases Set.mem_iUnion.mp hmem with ⟨j, hj⟩
      exact Set.mem_iUnion.mpr ⟨j, hj, hEq⟩
  refine Set.Finite.subset ((Set.finite_range cfg.angle).union (Set.finite_iUnion fun j => ?_)) hsub
  obtain ⟨_, cL, cR, _, _, _, _, _, _, _, _, _, _, _, hroots⟩ :=
    exists_levelCrossings_atomOpen cfg j lam
  exact ((Set.finite_singleton cL).union (Set.finite_singleton cR)).subset
    fun θ ⟨hθ, hEq⟩ => hroots θ hθ hEq

lemma volume_atomicSlope_eq_zero (cfg : AtomicConfig) (lam : ℝ) :
    volume {θ ∈ Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) |
        atomicSlope cfg θ = lam} = 0 :=
  (setOf_atomicSlope_eq_finite cfg lam).measure_zero volume

/-! ### Cotangent-Cauchy-Schwarz inequality -/

private lemma cot_outer_integral_eq {m s θ_base a b : ℝ} (hm : 0 < m)
    (ha : θ_base < a) (hsa : a < s) (hsb : s < b) (hb : b < θ_base + 2 * Real.pi) :
    (∫ θ in θ_base..a, m / (2 * (Real.sin ((θ - s) / 2)) ^ 2)) +
        (∫ θ in b..(θ_base + 2 * Real.pi), m / (2 * (Real.sin ((θ - s) / 2)) ^ 2)) =
      2 * Real.sin ((b - a) / 2) *
        Real.sqrt ((m / (2 * (Real.sin ((s - a) / 2)) ^ 2)) *
          (m / (2 * (Real.sin ((b - s) / 2)) ^ 2))) := by
  let F : ℝ → ℝ := fun θ => -(m * (Real.cos ((θ - s) / 2) / Real.sin ((θ - s) / 2)))
  have hsinL : ∀ θ ∈ Set.uIcc θ_base a, Real.sin ((θ - s) / 2) ≠ 0 := by
    intro θ hθ
    rw [Set.uIcc_of_le ha.le] at hθ
    have hpos : 0 < Real.sin ((s - θ) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2]) (by linarith [hθ.1])
    have heq : (θ - s) / 2 = -((s - θ) / 2) := by ring
    rw [heq, Real.sin_neg]
    linarith
  have hsinR : ∀ θ ∈ Set.uIcc b (θ_base + 2 * Real.pi), Real.sin ((θ - s) / 2) ≠ 0 := by
    intro θ hθ
    rw [Set.uIcc_of_le hb.le] at hθ
    have hpos : 0 < Real.sin ((θ - s) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    exact hpos.ne'
  have hcontL : ContinuousOn (fun θ => m / (2 * (Real.sin ((θ - s) / 2)) ^ 2))
      (Set.uIcc θ_base a) := by
    intro θ hθ
    exact (hasDerivAt_single_slope m s θ (hsinL θ hθ)).continuousAt.continuousWithinAt
  have hcontR : ContinuousOn (fun θ => m / (2 * (Real.sin ((θ - s) / 2)) ^ 2))
      (Set.uIcc b (θ_base + 2 * Real.pi)) := by
    intro θ hθ
    exact (hasDerivAt_single_slope m s θ (hsinR θ hθ)).continuousAt.continuousWithinAt
  have hint_left : ∫ θ in θ_base..a, m / (2 * (Real.sin ((θ - s) / 2)) ^ 2) = F a - F θ_base :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ => hasDerivAt_cot_term m s θ (hsinL θ hθ))
      (hcontL.intervalIntegrable)
  have hint_right : ∫ θ in b..(θ_base + 2 * Real.pi), m / (2 * (Real.sin ((θ - s) / 2)) ^ 2) =
      F (θ_base + 2 * Real.pi) - F b :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ => hasDerivAt_cot_term m s θ (hsinR θ hθ))
      (hcontR.intervalIntegrable)
  have hFper : F (θ_base + 2 * Real.pi) = F θ_base := by
    simp only [F, cos_half_sub_add_two_pi, sin_half_sub_add_two_pi, neg_div_neg_eq]
  rw [hint_left, hint_right, hFper]
  have hcancel : (F a - F θ_base) + (F θ_base - F b) = F a - F b := by ring
  rw [hcancel]
  have hu_pos : 0 < Real.sin ((s - a) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hv_pos : 0 < Real.sin ((b - s) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsqrt :
      Real.sqrt ((m / (2 * (Real.sin ((s - a) / 2)) ^ 2)) *
          (m / (2 * (Real.sin ((b - s) / 2)) ^ 2))) =
        m / (2 * Real.sin ((s - a) / 2) * Real.sin ((b - s) / 2)) := by
    have hsq :
        (m / (2 * (Real.sin ((s - a) / 2)) ^ 2)) *
            (m / (2 * (Real.sin ((b - s) / 2)) ^ 2)) =
          (m / (2 * Real.sin ((s - a) / 2) * Real.sin ((b - s) / 2))) ^ 2 := by
      field_simp [hu_pos.ne', hv_pos.ne']
    rw [hsq, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  have hFa : F a = m * (Real.cos ((s - a) / 2) / Real.sin ((s - a) / 2)) := by
    simp only [F]
    have harg_neg : (a - s) / 2 = -((s - a) / 2) := by ring
    rw [harg_neg, Real.cos_neg, Real.sin_neg, div_neg, mul_neg, neg_neg]
  have hFb : F b = -(m * (Real.cos ((b - s) / 2) / Real.sin ((b - s) / 2))) := rfl
  rw [hFa, hFb]
  have hsin_add :
      Real.sin ((b - a) / 2) =
        Real.sin ((s - a) / 2) * Real.cos ((b - s) / 2) +
          Real.cos ((s - a) / 2) * Real.sin ((b - s) / 2) := by
    have hsum : (b - a) / 2 = (s - a) / 2 + (b - s) / 2 := by ring
    rw [hsum, Real.sin_add]
  rw [hsin_add]
  field_simp [hu_pos.ne', hv_pos.ne']
  ring

private lemma block_cotangent_cs (cfg' : AtomicConfig) {θ_base a b lam : ℝ}
    (hlam : 0 < lam) (ha : θ_base < a) (hab : a < b) (hb : b < θ_base + 2 * Real.pi)
    (ha_eq : atomicSlope cfg' a = lam) (hb_eq : atomicSlope cfg' b = lam)
    (B : Finset (Fin cfg'.N))
    (hB : ∀ i ∈ B, a < cfg'.angle i ∧ cfg'.angle i < b)
    (hEdisj : volume ({θ ∈ Set.Ioo θ_base (θ_base + 2 * Real.pi) | atomicSlope cfg' θ ≤ lam} ∩
        Set.Ioo a b) = 0) :
    ∑ i ∈ B, ∫ θ in {θ ∈ Set.Ioo θ_base (θ_base + 2 * Real.pi) | atomicSlope cfg' θ ≤ lam},
        atomTerm cfg' i θ ≤ lam * (b - a) := by
  let E : Set ℝ := {θ ∈ Set.Ioo θ_base (θ_base + 2 * Real.pi) | atomicSlope cfg' θ ≤ lam}
  have hterm_le : ∀ i ∈ B,
      ∫ θ in E, atomTerm cfg' i θ ≤
        2 * Real.sin ((b - a) / 2) * Real.sqrt (atomTerm cfg' i a * atomTerm cfg' i b) := by
    intro i hi
    have hia : a < cfg'.angle i := (hB i hi).1
    have hib : cfg'.angle i < b := (hB i hi).2
    have hsinL : ∀ θ ∈ Set.uIcc θ_base a, Real.sin ((θ - cfg'.angle i) / 2) ≠ 0 := by
      intro θ hθ
      rw [Set.uIcc_of_le ha.le] at hθ
      have hpos : 0 < Real.sin ((cfg'.angle i - θ) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2]) (by linarith [hθ.1])
      have heq : (θ - cfg'.angle i) / 2 = -((cfg'.angle i - θ) / 2) := by ring
      rw [heq, Real.sin_neg]
      linarith
    have hsinR : ∀ θ ∈ Set.uIcc b (θ_base + 2 * Real.pi),
        Real.sin ((θ - cfg'.angle i) / 2) ≠ 0 := by
      intro θ hθ
      rw [Set.uIcc_of_le hb.le] at hθ
      have hpos : 0 < Real.sin ((θ - cfg'.angle i) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
      exact hpos.ne'
    have hcontL : ContinuousOn (atomTerm cfg' i) (Set.Icc θ_base a) := fun θ hθ =>
      (hasDerivAt_single_slope (cfg'.mass i) (cfg'.angle i) θ
        (hsinL θ (Set.uIcc_of_le ha.le ▸ hθ))).continuousAt.continuousWithinAt
    have hcontR : ContinuousOn (atomTerm cfg' i) (Set.Icc b (θ_base + 2 * Real.pi)) := fun θ hθ =>
      (hasDerivAt_single_slope (cfg'.mass i) (cfg'.angle i) θ
        (hsinR θ (Set.uIcc_of_le hb.le ▸ hθ))).continuousAt.continuousWithinAt
    have hintL : IntegrableOn (atomTerm cfg' i) (Set.Ioo θ_base a) volume :=
      (hcontL.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hintR : IntegrableOn (atomTerm cfg' i) (Set.Ioo b (θ_base + 2 * Real.pi)) volume :=
      (hcontR.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    let Ecut : Set ℝ := E \ (Set.Ioo a b ∪ ({a, b} : Set ℝ))
    have hEae : E =ᵐ[volume] Ecut := by
      have hnull : volume (E ∩ (Set.Ioo a b ∪ ({a, b} : Set ℝ))) = 0 := by
        rw [Set.inter_union_distrib_left]
        refine measure_union_null hEdisj ?_
        exact measure_mono_null Set.inter_subset_right
          (((Set.finite_singleton a).union (Set.finite_singleton b)).measure_zero volume)
      exact Filter.EventuallyEq.symm (ae_eq_set.mpr
        ⟨by rw [Set.sdiff_eq_empty.mpr Set.sdiff_subset, measure_empty],
          by simpa [Ecut, Set.sdiff_sdiff_right] using hnull⟩)
    have hsub : Ecut ⊆
        Set.Ioo θ_base a ∪ Set.Ioo b (θ_base + 2 * Real.pi) := by
      intro θ ⟨hθE, hnot⟩
      have hθIoo := hθE.1
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_insert_iff, Set.mem_singleton_iff,
        not_or] at hnot
      rcases lt_or_gt_of_ne hnot.2.1 with hlt_a | hgt_a
      · exact Or.inl ⟨hθIoo.1, hlt_a⟩
      · rcases lt_or_gt_of_ne hnot.2.2 with hlt_b | hgt_b
        · exact absurd ⟨hgt_a, hlt_b⟩ hnot.1
        · exact Or.inr ⟨hgt_b, hθIoo.2⟩
    have hint_le :
        ∫ θ in E, atomTerm cfg' i θ ≤
          ∫ θ in Set.Ioo θ_base a ∪ Set.Ioo b (θ_base + 2 * Real.pi), atomTerm cfg' i θ := by
      rw [MeasureTheory.setIntegral_congr_set hEae]
      exact MeasureTheory.setIntegral_mono_set (hintL.union hintR)
        (Filter.Eventually.of_forall fun θ => atomTerm_nonneg cfg' i θ)
        (Filter.Eventually.of_forall hsub)
    have hdisj : Disjoint (Set.Ioo θ_base a) (Set.Ioo b (θ_base + 2 * Real.pi)) := by
      rw [Set.disjoint_left]
      intro θ hL hR
      linarith [hL.2, hR.1]
    rw [MeasureTheory.setIntegral_union hdisj measurableSet_Ioo hintL hintR] at hint_le
    have heqL : ∫ θ in Set.Ioo θ_base a, atomTerm cfg' i θ =
        ∫ θ in θ_base..a, atomTerm cfg' i θ := by
      rw [intervalIntegral.integral_of_le ha.le,
        MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    have heqR : ∫ θ in Set.Ioo b (θ_base + 2 * Real.pi), atomTerm cfg' i θ =
        ∫ θ in b..(θ_base + 2 * Real.pi), atomTerm cfg' i θ := by
      rw [intervalIntegral.integral_of_le hb.le,
        MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    rw [heqL, heqR] at hint_le
    have hcot := cot_outer_integral_eq (cfg'.hmass i) ha hia hib hb
    have hterm_a :
        cfg'.mass i / (2 * (Real.sin ((cfg'.angle i - a) / 2)) ^ 2) = atomTerm cfg' i a := by
      unfold atomTerm
      have harg_neg : (a - cfg'.angle i) / 2 = -((cfg'.angle i - a) / 2) := by ring
      rw [harg_neg, Real.sin_neg, neg_sq]
    rw [hterm_a] at hcot
    exact hint_le.trans_eq hcot
  have hsum_le :
      ∑ i ∈ B, ∫ θ in E, atomTerm cfg' i θ ≤
        2 * Real.sin ((b - a) / 2) *
          ∑ i ∈ B, Real.sqrt (atomTerm cfg' i a * atomTerm cfg' i b) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm_le
  have hcs_sq :
      (∑ i ∈ B, Real.sqrt (atomTerm cfg' i a) * Real.sqrt (atomTerm cfg' i b)) ^ 2 ≤
        (∑ i ∈ B, Real.sqrt (atomTerm cfg' i a) ^ 2) *
          (∑ i ∈ B, Real.sqrt (atomTerm cfg' i b) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq B
      (fun i => Real.sqrt (atomTerm cfg' i a)) (fun i => Real.sqrt (atomTerm cfg' i b))
  have hsum_eq :
      ∑ i ∈ B, Real.sqrt (atomTerm cfg' i a * atomTerm cfg' i b) =
        ∑ i ∈ B, Real.sqrt (atomTerm cfg' i a) * Real.sqrt (atomTerm cfg' i b) :=
    Finset.sum_congr rfl fun i _ => Real.sqrt_mul (atomTerm_nonneg cfg' i a) _
  have hA_le : ∑ i ∈ B, Real.sqrt (atomTerm cfg' i a) ^ 2 ≤ lam := by
    have heq : ∑ i ∈ B, Real.sqrt (atomTerm cfg' i a) ^ 2 = ∑ i ∈ B, atomTerm cfg' i a :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (atomTerm_nonneg cfg' i a)
    rw [heq, ← ha_eq, atomicSlope_eq_sum]
    exact Finset.sum_le_univ_sum_of_nonneg fun i => atomTerm_nonneg cfg' i a
  have hB_le : ∑ i ∈ B, Real.sqrt (atomTerm cfg' i b) ^ 2 ≤ lam := by
    have heq : ∑ i ∈ B, Real.sqrt (atomTerm cfg' i b) ^ 2 = ∑ i ∈ B, atomTerm cfg' i b :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (atomTerm_nonneg cfg' i b)
    rw [heq, ← hb_eq, atomicSlope_eq_sum]
    exact Finset.sum_le_univ_sum_of_nonneg fun i => atomTerm_nonneg cfg' i b
  have hcs : ∑ i ∈ B, Real.sqrt (atomTerm cfg' i a * atomTerm cfg' i b) ≤ lam := by
    rw [hsum_eq]
    have hsum_a_nn : 0 ≤ ∑ i ∈ B, Real.sqrt (atomTerm cfg' i a) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hprod :
        (∑ i ∈ B, Real.sqrt (atomTerm cfg' i a) ^ 2) *
            (∑ i ∈ B, Real.sqrt (atomTerm cfg' i b) ^ 2) ≤ lam ^ 2 := by
      nlinarith
    have hsq_le :
        (∑ i ∈ B, Real.sqrt (atomTerm cfg' i a) * Real.sqrt (atomTerm cfg' i b)) ^ 2 ≤ lam ^ 2 :=
      hcs_sq.trans hprod
    nlinarith [Finset.sum_nonneg (s := B)
      (f := fun i => Real.sqrt (atomTerm cfg' i a) * Real.sqrt (atomTerm cfg' i b))
      (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hsin_nonneg : 0 ≤ 2 * Real.sin ((b - a) / 2) := by
    have : 0 < Real.sin ((b - a) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith
  have hsin_le : 2 * Real.sin ((b - a) / 2) ≤ b - a := by
    have := Real.sin_le (x := (b - a) / 2) (by linarith)
    linarith
  have hsum_nn : 0 ≤ ∑ i ∈ B, Real.sqrt (atomTerm cfg' i a * atomTerm cfg' i b) :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  calc ∑ i ∈ B, ∫ θ in E, atomTerm cfg' i θ
      ≤ 2 * Real.sin ((b - a) / 2) *
          ∑ i ∈ B, Real.sqrt (atomTerm cfg' i a * atomTerm cfg' i b) := hsum_le
    _ ≤ (b - a) * lam := mul_le_mul hsin_le hcs hsum_nn (by linarith)
    _ = lam * (b - a) := mul_comm _ _

private lemma block_superlevel_ae_subset (cfg' : AtomicConfig) {a b lam : ℝ}
    {p q : ℕ} (hpq : p ≤ q) (hq : q < cfg'.N)
    (hL : ∀ θ ∈ Set.Ioo a (cfg'.angle ⟨p, by omega⟩), lam < atomicSlope cfg' θ)
    (hR : ∀ θ ∈ Set.Ioo (cfg'.angle ⟨q, hq⟩) b, lam < atomicSlope cfg' θ)
    (hclosed : ∀ j : ℕ, p ≤ j → (hj : j < q) →
      ¬ ∃ θ ∈ Set.Ioo (cfg'.angle ⟨j, by omega⟩) (cfg'.angle ⟨j + 1, by omega⟩),
          atomicSlope cfg' θ < lam) :
    ∃ F : Set ℝ, F.Finite ∧
      ∀ θ ∈ Set.Ioo a b, θ ∉ F → lam < atomicSlope cfg' θ := by
  let S := {θ ∈ Set.Ioo a b | ¬ lam < atomicSlope cfg' θ}
  suffices hfin : S.Finite by
    refine ⟨S, hfin, fun θ hθ hnot => ?_⟩
    by_contra h
    exact hnot ⟨hθ, h⟩
  have hsub : S ⊆ Set.range cfg'.angle ∪
      ⋃ j : Fin cfg'.N, {θ ∈ atomOpen cfg' j | atomicSlope cfg' θ = lam} := by
    intro θ ⟨hθIoo, hnotgt⟩
    by_cases hr : θ ∈ Set.range cfg'.angle
    · exact Or.inl hr
    · right
      have hlt_a : ¬ θ < cfg'.angle ⟨p, by omega⟩ := fun hlt => hnotgt (hL θ ⟨hθIoo.1, hlt⟩)
      have hgt_b : ¬ cfg'.angle ⟨q, hq⟩ < θ := fun hgt => hnotgt (hR θ ⟨hgt, hθIoo.2⟩)
      have hge_p : cfg'.angle ⟨p, by omega⟩ ≤ θ := not_lt.mp hlt_a
      have hle_q : θ ≤ cfg'.angle ⟨q, hq⟩ := not_lt.mp hgt_b
      have hθ_in : θ ∈ Set.Ioo cfg'.firstAngle (cfg'.firstAngle + 2 * Real.pi) := by
        constructor
        · have hfirst_le_p : cfg'.firstAngle ≤ cfg'.angle ⟨p, by omega⟩ :=
            cfg'.hangle_strict.monotone
              (show (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one cfg'.hN⟩ : Fin cfg'.N) ≤
                ⟨p, by omega⟩ from Nat.zero_le p)
          refine lt_of_le_of_ne (le_trans hfirst_le_p hge_p) ?_
          intro heq
          exact hr ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one cfg'.hN⟩, heq⟩
        · have hlast : cfg'.angle ⟨q, hq⟩ < cfg'.firstAngle + 2 * Real.pi := by
            have hle : cfg'.angle ⟨q, hq⟩ ≤ cfg'.angle ⟨cfg'.N - 1, by omega⟩ :=
              cfg'.hangle_strict.monotone (by change q ≤ cfg'.N - 1; omega)
            exact lt_of_le_of_lt hle cfg'.hangle_span
          exact lt_of_le_of_lt hle_q hlast
      have hmem := mem_iUnion_atomOpen_of_not_mem_range cfg' hθ_in hr
      rcases Set.mem_iUnion.mp hmem with ⟨j, hj⟩
      have hjp : p ≤ j.1 := by
        by_contra hlt
        have hj1 : j.1 + 1 ≤ p := by omega
        have hle : atomPoint cfg' j.succ ≤ atomPoint cfg' (⟨p, by omega⟩ : Fin cfg'.N).castSucc :=
          (atomPoint_strictMono cfg').monotone (by change j.1 + 1 ≤ p; exact hj1)
        rw [atomPoint_castSucc] at hle
        linarith [hj.2]
      have hjq : j.1 < q := by
        by_contra hge
        have hqj : q ≤ j.1 := not_lt.mp hge
        have hle : cfg'.angle ⟨q, hq⟩ ≤ atomPoint cfg' j.castSucc := by
          rw [atomPoint_castSucc]
          exact cfg'.hangle_strict.monotone (by change q ≤ j.1; exact hqj)
        linarith [hj.1]
      have hge_lam : lam ≤ atomicSlope cfg' θ := by
        by_contra hlt
        have hj_open : θ ∈ Set.Ioo (cfg'.angle ⟨j.1, j.2⟩) (cfg'.angle ⟨j.1 + 1, by omega⟩) := by
          have hcast_eq : atomPoint cfg' j.castSucc = cfg'.angle ⟨j.1, j.2⟩ := atomPoint_castSucc cfg' j
          have hsucc_eq : atomPoint cfg' j.succ = cfg'.angle ⟨j.1 + 1, by omega⟩ := by
            have hlt' : j.1 + 1 < cfg'.N := by omega
            simp [atomPoint, hlt']
          exact ⟨hcast_eq ▸ hj.1, hsucc_eq ▸ hj.2⟩
        exact hclosed j.1 hjp hjq ⟨θ, hj_open, not_le.mp hlt⟩
      have heq_lam : atomicSlope cfg' θ = lam := le_antisymm (not_lt.mp hnotgt) hge_lam
      exact Set.mem_iUnion.mpr ⟨j, hj, heq_lam⟩
  refine Set.Finite.subset ((Set.finite_range cfg'.angle).union (Set.finite_iUnion fun j => ?_)) hsub
  obtain ⟨_, cL, cR, _, _, _, _, _, _, _, _, _, _, _, hroots⟩ :=
    exists_levelCrossings_atomOpen cfg' j lam
  exact ((Set.finite_singleton cL).union (Set.finite_singleton cR)).subset
    fun θ ⟨hθ, hEq⟩ => hroots θ hθ hEq

private lemma cotangent_cs_shifted_aux (cfg' : AtomicConfig) {θ_base lam b_last : ℝ}
    (hlam : 0 < lam)
    (hθN : cfg'.angle ⟨cfg'.N - 1, by have := cfg'.hN; omega⟩ < b_last)
    (hb_last : b_last < θ_base + 2 * Real.pi)
    (hb_last_eq : atomicSlope cfg' b_last = lam)
    (hb_last_gt : ∀ θ ∈ Set.Ioo (cfg'.angle ⟨cfg'.N - 1, by have := cfg'.hN; omega⟩) b_last,
        lam < atomicSlope cfg' θ) :
    ∀ k : ℕ, ∀ p : ℕ, (hp : p < cfg'.N) → cfg'.N - p ≤ k →
      ∀ a : ℝ, θ_base < a → a < cfg'.angle ⟨p, hp⟩ →
        atomicSlope cfg' a = lam →
        (∀ θ ∈ Set.Ioo a (cfg'.angle ⟨p, hp⟩), lam < atomicSlope cfg' θ) →
        ∑ i ∈ Finset.univ.filter (fun i : Fin cfg'.N => p ≤ i.1),
            ∫ θ in {θ ∈ Set.Ioo θ_base (θ_base + 2 * Real.pi) | atomicSlope cfg' θ ≤ lam},
              atomTerm cfg' i θ ≤
          lam * (volume ({θ ∈ Set.Ioo θ_base (θ_base + 2 * Real.pi) |
              lam < atomicSlope cfg' θ} ∩ Set.Ioo a (θ_base + 2 * Real.pi))).toReal := by
  let E : Set ℝ := {θ ∈ Set.Ioo θ_base (θ_base + 2 * Real.pi) | atomicSlope cfg' θ ≤ lam}
  let S := {θ ∈ Set.Ioo θ_base (θ_base + 2 * Real.pi) | lam < atomicSlope cfg' θ}
  intro k
  induction k with
  | zero =>
    intro p hp hle
    omega
  | succ k ih =>
    intro p hp hle a ha ha_lt ha_eq ha_gt
    classical
    let isStop : ℕ → Prop := fun q =>
      p ≤ q ∧ q < cfg'.N ∧
        (q + 1 = cfg'.N ∨
          ∃ hq1 : q + 1 < cfg'.N,
            ∃ θ ∈ Set.Ioo (cfg'.angle ⟨q, by omega⟩) (cfg'.angle ⟨q + 1, hq1⟩),
              atomicSlope cfg' θ < lam)
    have hexStop : ∃ q, isStop q :=
      ⟨cfg'.N - 1, by omega, by omega, Or.inl (by omega)⟩
    let q := Nat.find hexStop
    have hq_spec : isStop q := Nat.find_spec hexStop
    have hpq : p ≤ q := hq_spec.1
    have hqN : q < cfg'.N := hq_spec.2.1
    have hclosed : ∀ j : ℕ, p ≤ j → (hj : j < q) →
        ¬ ∃ θ ∈ Set.Ioo (cfg'.angle ⟨j, by omega⟩) (cfg'.angle ⟨j + 1, by omega⟩),
            atomicSlope cfg' θ < lam := by
      intro j hpj hjq hex
      have hstop_j : isStop j := ⟨hpj, by omega, Or.inr ⟨by omega, hex⟩⟩
      exact (Nat.find_min hexStop hjq) hstop_j
    rcases hq_spec.2.2 with hq_last | ⟨hq1, θcut, hθcut_mem, hθcut_lt⟩
    · have hq_eq : q = cfg'.N - 1 := by omega
      have hidx_q : (⟨q, hqN⟩ : Fin cfg'.N) = ⟨cfg'.N - 1, by omega⟩ := Fin.ext hq_eq
      have hB : ∀ i ∈ Finset.univ.filter (fun i : Fin cfg'.N => p ≤ i.1),
          a < cfg'.angle i ∧ cfg'.angle i < b_last := by
        intro i hi
        have hpi : p ≤ i.1 := (Finset.mem_filter.mp hi).2
        have hp_le_i : cfg'.angle ⟨p, hp⟩ ≤ cfg'.angle i :=
          cfg'.hangle_strict.monotone (by change p ≤ i.1; exact hpi)
        have hi_le_last : cfg'.angle i ≤ cfg'.angle ⟨cfg'.N - 1, by omega⟩ :=
          cfg'.hangle_strict.monotone (by change i.1 ≤ cfg'.N - 1; omega)
        exact ⟨lt_of_lt_of_le ha_lt hp_le_i, lt_of_le_of_lt hi_le_last hθN⟩
      have hab : a < b_last := by
        have hp_le_last : cfg'.angle ⟨p, hp⟩ ≤ cfg'.angle ⟨cfg'.N - 1, by omega⟩ :=
          cfg'.hangle_strict.monotone (by change p ≤ cfg'.N - 1; omega)
        linarith
      obtain ⟨F, hFfin, hF⟩ := block_superlevel_ae_subset cfg' hpq hqN
        ha_gt (hidx_q ▸ hb_last_gt) hclosed
      have hEdisj : volume (E ∩ Set.Ioo a b_last) = 0 := by
        refine measure_mono_null ?_ (hFfin.measure_zero volume)
        intro θ ⟨hθE, hθIoo⟩
        by_contra hnot
        have hgt := hF θ hθIoo hnot
        linarith [hθE.2]
      have hblk := block_cotangent_cs cfg' hlam ha hab hb_last ha_eq hb_last_eq
        (Finset.univ.filter (fun i : Fin cfg'.N => p ≤ i.1)) hB hEdisj
      have hvol : b_last - a ≤ (volume (S ∩ Set.Ioo a (θ_base + 2 * Real.pi))).toReal := by
        have hsub : Set.Ioo a b_last \ F ⊆ S ∩ Set.Ioo a (θ_base + 2 * Real.pi) := by
          intro θ ⟨hθIoo, hnot⟩
          exact ⟨⟨⟨lt_trans ha hθIoo.1, lt_trans hθIoo.2 hb_last⟩, hF θ hθIoo hnot⟩,
            ⟨hθIoo.1, lt_trans hθIoo.2 hb_last⟩⟩
        have hvol_eq : volume (Set.Ioo a b_last \ F) = volume (Set.Ioo a b_last) :=
          measure_sdiff_null (hFfin.measure_zero volume)
        have hle_meas : volume (Set.Ioo a b_last) ≤
            volume (S ∩ Set.Ioo a (θ_base + 2 * Real.pi)) :=
          hvol_eq ▸ measure_mono hsub
        have hfin_meas : volume (S ∩ Set.Ioo a (θ_base + 2 * Real.pi)) ≠ ⊤ := by
          refine ne_top_of_le_ne_top
            (measure_Ioo_lt_top (μ := volume) (a := a) (b := θ_base + 2 * Real.pi)).ne ?_
          exact measure_mono Set.inter_subset_right
        have htoReal := ENNReal.toReal_mono hfin_meas hle_meas
        rwa [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)] at htoReal
      exact hblk.trans (mul_le_mul_of_nonneg_left hvol hlam.le)
    · let jq : Fin cfg'.N := ⟨q, hqN⟩
      have hjq_cast : atomPoint cfg' jq.castSucc = cfg'.angle ⟨q, hqN⟩ :=
        atomPoint_castSucc cfg' jq
      have hjq_succ : atomPoint cfg' jq.succ = cfg'.angle ⟨q + 1, hq1⟩ := by
        simp [atomPoint, jq, hq1]
      obtain ⟨θs, b, a', hb_gt, hb_le, ha'_ge, ha'_lt, _, _, hb_super, ha'_super,
          hsub_eq, hlt_eq, heq_case, _⟩ := exists_levelCrossings_atomOpen cfg' jq lam
      rw [hjq_cast] at hb_gt hb_super
      rw [hjq_succ] at ha'_lt ha'_super
      have hba' : b < a' := by
        have hθcut_open : θcut ∈ atomOpen cfg' jq := ⟨hjq_cast ▸ hθcut_mem.1, hjq_succ ▸ hθcut_mem.2⟩
        have hmem_sub : θcut ∈ Set.Ioo b a' := by
          rw [← hsub_eq]
          exact ⟨hθcut_open, hθcut_lt⟩
        exact lt_trans hmem_sub.1 hmem_sub.2
      obtain ⟨hb_eq, ha'_eq⟩ := hlt_eq hba'
      have hb_lt_end : b < θ_base + 2 * Real.pi := by
        have hq_succ_le_last : cfg'.angle ⟨q + 1, hq1⟩ ≤ cfg'.angle ⟨cfg'.N - 1, by omega⟩ :=
          cfg'.hangle_strict.monotone (by change q + 1 ≤ cfg'.N - 1; omega)
        linarith
      have hab : a < b := by
        have hp_le_q : cfg'.angle ⟨p, hp⟩ ≤ cfg'.angle ⟨q, hqN⟩ :=
          cfg'.hangle_strict.monotone (by change p ≤ q; exact hpq)
        linarith
      have ha'_gt_base : θ_base < a' := by linarith
      obtain ⟨F, hFfin, hF⟩ := block_superlevel_ae_subset cfg' hpq hqN
        ha_gt hb_super hclosed
      have hEdisj : volume (E ∩ Set.Ioo a b) = 0 := by
        refine measure_mono_null ?_ (hFfin.measure_zero volume)
        intro θ ⟨hθE, hθIoo⟩
        by_contra hnot
        have hgt := hF θ hθIoo hnot
        linarith [hθE.2]
      let blockAtoms := Finset.univ.filter (fun i : Fin cfg'.N => p ≤ i.1 ∧ i.1 ≤ q)
      let remAtoms := Finset.univ.filter (fun i : Fin cfg'.N => q + 1 ≤ i.1)
      have hsplit : Finset.univ.filter (fun i : Fin cfg'.N => p ≤ i.1) = blockAtoms ∪ remAtoms := by
        ext i
        simp only [blockAtoms, remAtoms, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hdisjB : Disjoint blockAtoms remAtoms := by
        rw [Finset.disjoint_left]
        intro i hmem_blk hmem_rem
        simp only [blockAtoms, remAtoms, Finset.mem_filter, Finset.mem_univ, true_and] at hmem_blk hmem_rem
        omega
      have hblock_bounds : ∀ i ∈ blockAtoms, a < cfg'.angle i ∧ cfg'.angle i < b := by
        intro i hi
        have ⟨hpi, hiq⟩ := (Finset.mem_filter.mp hi).2
        have hp_le_i : cfg'.angle ⟨p, hp⟩ ≤ cfg'.angle i :=
          cfg'.hangle_strict.monotone (by change p ≤ i.1; exact hpi)
        have hi_le_q : cfg'.angle i ≤ cfg'.angle ⟨q, hqN⟩ :=
          cfg'.hangle_strict.monotone (by change i.1 ≤ q; exact hiq)
        exact ⟨lt_of_lt_of_le ha_lt hp_le_i, lt_of_le_of_lt hi_le_q hb_gt⟩
      have hblock_cs := block_cotangent_cs cfg' hlam ha hab hb_lt_end ha_eq hb_eq blockAtoms hblock_bounds hEdisj
      have hih := ih (q + 1) hq1 (by omega) a' ha'_gt_base ha'_lt ha'_eq ha'_super
      rw [hsplit, Finset.sum_union hdisjB]
      have hvol_block : volume (Set.Ioo a b) ≤ volume (S ∩ Set.Ioo a b) := by
        have hsub : Set.Ioo a b \ F ⊆ S ∩ Set.Ioo a b := by
          intro θ ⟨hθIoo, hnot⟩
          exact ⟨⟨⟨lt_trans ha hθIoo.1, lt_trans hθIoo.2 hb_lt_end⟩, hF θ hθIoo hnot⟩, hθIoo⟩
        rw [← measure_sdiff_null (hFfin.measure_zero volume)]
        exact measure_mono hsub
      have hdisjS : Disjoint (S ∩ Set.Ioo a b) (S ∩ Set.Ioo a' (θ_base + 2 * Real.pi)) := by
        rw [Set.disjoint_left]
        intro θ hblk_mem hrem_mem
        linarith [hblk_mem.2.2, hrem_mem.2.1]
      have hSm : MeasurableSet (S ∩ Set.Ioo a' (θ_base + 2 * Real.pi)) := by
        have hSmeas : MeasurableSet S :=
          measurableSet_Ioo.inter (measurableSet_lt measurable_const (atomicSlope_measurable cfg'))
        exact hSmeas.inter measurableSet_Ioo
      have hsub_union :
          (S ∩ Set.Ioo a b) ∪ (S ∩ Set.Ioo a' (θ_base + 2 * Real.pi)) ⊆
            S ∩ Set.Ioo a (θ_base + 2 * Real.pi) := by
        rintro θ (⟨hS, hIoo⟩ | ⟨hS, hIoo⟩)
        · exact ⟨hS, hIoo.1, lt_trans hIoo.2 hb_lt_end⟩
        · exact ⟨hS, lt_trans (lt_trans hab hba') hIoo.1, hIoo.2⟩
      have hmeas_add :
          volume (Set.Ioo a b) + volume (S ∩ Set.Ioo a' (θ_base + 2 * Real.pi)) ≤
            volume (S ∩ Set.Ioo a (θ_base + 2 * Real.pi)) := by
        calc volume (Set.Ioo a b) + volume (S ∩ Set.Ioo a' (θ_base + 2 * Real.pi))
            ≤ volume (S ∩ Set.Ioo a b) + volume (S ∩ Set.Ioo a' (θ_base + 2 * Real.pi)) :=
              add_le_add hvol_block le_rfl
          _ = volume ((S ∩ Set.Ioo a b) ∪ (S ∩ Set.Ioo a' (θ_base + 2 * Real.pi))) :=
              (measure_union hdisjS hSm).symm
          _ ≤ volume (S ∩ Set.Ioo a (θ_base + 2 * Real.pi)) := measure_mono hsub_union
      have hfin_block : volume (Set.Ioo a b) ≠ ⊤ := (measure_Ioo_lt_top).ne
      have hfin_rem : volume (S ∩ Set.Ioo a' (θ_base + 2 * Real.pi)) ≠ ⊤ :=
        ne_top_of_le_ne_top (measure_Ioo_lt_top).ne (measure_mono Set.inter_subset_right)
      have hfin_all : volume (S ∩ Set.Ioo a (θ_base + 2 * Real.pi)) ≠ ⊤ :=
        ne_top_of_le_ne_top (measure_Ioo_lt_top).ne (measure_mono Set.inter_subset_right)
      have htoReal :
          (b - a) + (volume (S ∩ Set.Ioo a' (θ_base + 2 * Real.pi))).toReal ≤
            (volume (S ∩ Set.Ioo a (θ_base + 2 * Real.pi))).toReal := by
        have h := ENNReal.toReal_mono hfin_all hmeas_add
        rw [ENNReal.toReal_add hfin_block hfin_rem, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith)] at h
        exact h
      calc (∑ i ∈ blockAtoms, ∫ θ in E, atomTerm cfg' i θ) + (∑ i ∈ remAtoms, ∫ θ in E, atomTerm cfg' i θ)
          ≤ lam * (b - a) + lam * (volume (S ∩ Set.Ioo a' (θ_base + 2 * Real.pi))).toReal :=
            add_le_add hblock_cs hih
        _ = lam * ((b - a) + (volume (S ∩ Set.Ioo a' (θ_base + 2 * Real.pi))).toReal) := by ring
        _ ≤ lam * (volume (S ∩ Set.Ioo a (θ_base + 2 * Real.pi))).toReal :=
            mul_le_mul_of_nonneg_left htoReal hlam.le

/-- **Cotangent-Cauchy-Schwarz inequality**: for every `lam > 0`, the integral of
`atomicSlope cfg` over its `lam`-sublevel set is bounded by `lam` times the measure of its
`lam`-superlevel set. -/
theorem cotangent_cauchy_schwarz (cfg : AtomicConfig) (lam : ℝ) (hlam : 0 < lam) :
    ∫ θ in {θ ∈ Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) |
        atomicSlope cfg θ ≤ lam}, atomicSlope cfg θ ≤
      lam * (volume {θ ∈ Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) |
        lam < atomicSlope cfg θ}).toReal := by
  let J := Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi)
  let E0 := {θ ∈ J | atomicSlope cfg θ ≤ lam}
  let S0 := {θ ∈ J | lam < atomicSlope cfg θ}
  by_cases hE0 : volume E0 = 0
  · have hzero : ∫ θ in E0, atomicSlope cfg θ = 0 := by
      simp [Measure.restrict_eq_zero.mpr hE0]
    rw [hzero]
    exact mul_nonneg hlam.le ENNReal.toReal_nonneg
  · have hstrict_pos :
        volume {θ ∈ J | atomicSlope cfg θ < lam ∧ θ ∉ Set.range cfg.angle} ≠ 0 := by
      intro hzero
      have hsub : E0 ⊆ {θ ∈ J | atomicSlope cfg θ < lam ∧ θ ∉ Set.range cfg.angle} ∪
          ({θ ∈ J | atomicSlope cfg θ = lam} ∪ Set.range cfg.angle) := by
        intro θ ⟨hθJ, hle⟩
        by_cases hr : θ ∈ Set.range cfg.angle
        · exact Or.inr (Or.inr hr)
        · rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl ⟨hθJ, hlt, hr⟩
          · exact Or.inr (Or.inl ⟨hθJ, heq⟩)
      have hnull : volume E0 = 0 :=
        measure_mono_null hsub (measure_union_null hzero
          (measure_union_null (volume_atomicSlope_eq_zero cfg lam)
            ((Set.finite_range cfg.angle).measure_zero volume)))
      exact hE0 hnull
    have hne : ({θ ∈ J | atomicSlope cfg θ < lam ∧ θ ∉ Set.range cfg.angle}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, measure_empty] at hstrict_pos
      exact hstrict_pos rfl
    obtain ⟨θ_base, hθJ, hθ_lt, hθ_not_atom⟩ := hne
    have hmem_open := mem_iUnion_atomOpen_of_not_mem_range cfg hθJ hθ_not_atom
    rcases Set.mem_iUnion.mp hmem_open with ⟨j₀, hj₀⟩
    let cfg' := cfg.shiftAfter j₀
    have hslope_eq : atomicSlope cfg' = atomicSlope cfg := funext (shiftAfter_atomicSlope cfg j₀)
    obtain ⟨hθ0, hθN⟩ := shiftAfter_angle_bounds cfg j₀ hj₀
    have hP_le : ∀ x, (atomicSlope cfg (x + 2 * Real.pi) ≤ lam) ↔ (atomicSlope cfg x ≤ lam) := by
      intro x; rw [atomicSlope_periodic cfg x]
    have hP_gt : ∀ x, (lam < atomicSlope cfg (x + 2 * Real.pi)) ↔ (lam < atomicSlope cfg x) := by
      intro x; rw [atomicSlope_periodic cfg x]
    have hPm_le : MeasurableSet {x : ℝ | atomicSlope cfg x ≤ lam} :=
      measurableSet_le (atomicSlope_measurable cfg) measurable_const
    have hPm_gt : MeasurableSet {x : ℝ | lam < atomicSlope cfg x} :=
      measurableSet_lt measurable_const (atomicSlope_measurable cfg)
    have hInt_shift := periodic_setIntegral_Ioo_eq (by positivity : (0 : ℝ) < 2 * Real.pi)
      (atomicSlope_periodic cfg) hP_le hPm_le cfg.firstAngle θ_base
    have hVol_shift := periodic_volume_Ioo_toReal_eq (by positivity : (0 : ℝ) < 2 * Real.pi)
      hP_gt hPm_gt cfg.firstAngle θ_base
    change ∫ θ in {θ ∈ Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) |
        atomicSlope cfg θ ≤ lam}, atomicSlope cfg θ ≤
      lam * (volume {θ ∈ Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) |
        lam < atomicSlope cfg θ}).toReal
    rw [hInt_shift, hVol_shift, ← hslope_eq]
    let E : Set ℝ := {θ ∈ Set.Ioo θ_base (θ_base + 2 * Real.pi) | atomicSlope cfg' θ ≤ lam}
    let S := {θ ∈ Set.Ioo θ_base (θ_base + 2 * Real.pi) | lam < atomicSlope cfg' θ}
    let jLast : Fin cfg'.N := ⟨cfg'.N - 1, by have := cfg'.hN; omega⟩
    have hjLast_cast :
        atomPoint cfg' jLast.castSucc = cfg'.angle ⟨cfg'.N - 1, by have := cfg'.hN; omega⟩ :=
      atomPoint_castSucc cfg' jLast
    have hjLast_succ : atomPoint cfg' jLast.succ =
        cfg'.angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one cfg'.hN⟩ + 2 * Real.pi := by
      have hnot : ¬ (jLast.1 + 1 < cfg'.N) := by simp [jLast]; omega
      simp [atomPoint, hnot, AtomicConfig.firstAngle]
    obtain ⟨θs, b_last, cR, hb_gt, _, _, hcR_lt, _, _, hb_super, hcR_super,
        hsub_eq, hlt_eq, _, _⟩ := exists_levelCrossings_atomOpen cfg' jLast lam
    rw [hjLast_cast] at hb_gt hb_super
    rw [hjLast_succ] at hcR_lt hcR_super
    have hbase_mem : θ_base + 2 * Real.pi ∈ atomOpen cfg' jLast := by
      refine ⟨hjLast_cast ▸ hθN, ?_⟩
      rw [hjLast_succ]
      linarith
    have hbase_lt : atomicSlope cfg' (θ_base + 2 * Real.pi) < lam := by
      rw [atomicSlope_periodic cfg' θ_base, hslope_eq]
      exact hθ_lt
    have hbase_in : θ_base + 2 * Real.pi ∈ Set.Ioo b_last cR := by
      rw [← hsub_eq]
      exact ⟨hbase_mem, hbase_lt⟩
    obtain ⟨hb_eq, hcR_eq⟩ := hlt_eq (lt_trans hbase_in.1 hbase_in.2)
    let a0 : ℝ := cR - 2 * Real.pi
    have ha0_gt : θ_base < a0 := by linarith [hbase_in.2]
    have ha0_lt : a0 < cfg'.angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one cfg'.hN⟩ := by
      linarith [hcR_lt]
    have ha0_eq : atomicSlope cfg' a0 = lam := by
      have hper := atomicSlope_periodic cfg' a0
      have : a0 + 2 * Real.pi = cR := by ring
      rw [← hper, this, hcR_eq]
    have ha0_super : ∀ θ ∈ Set.Ioo a0 (cfg'.angle ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one cfg'.hN⟩),
        lam < atomicSlope cfg' θ := by
      intro θ hθ
      have hper := atomicSlope_periodic cfg' θ
      rw [← hper]
      exact hcR_super (θ + 2 * Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hint_term : ∀ i : Fin cfg'.N, IntegrableOn (atomTerm cfg' i) E volume := by
      intro i
      have hfinE : volume E < ⊤ :=
        lt_of_le_of_lt (measure_mono fun _ h => h.1) measure_Ioo_lt_top
      have hconst : IntegrableOn (fun _ : ℝ => lam) E volume :=
        integrableOn_const hfinE.ne
      refine hconst.mono' (atomTerm_measurable cfg' i).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.inter
        (measurableSet_le (atomicSlope_measurable cfg') measurable_const))] with θ hθ
      rw [Real.norm_of_nonneg (atomTerm_nonneg cfg' i θ)]
      have hle_sum : atomTerm cfg' i θ ≤ atomicSlope cfg' θ := by
        rw [atomicSlope_eq_sum]
        exact Finset.single_le_sum (fun k _ => atomTerm_nonneg cfg' k θ) (Finset.mem_univ i)
      exact hle_sum.trans hθ.2
    have hsplit_int :
        ∫ θ in E, atomicSlope cfg' θ = ∑ i : Fin cfg'.N, ∫ θ in E, atomTerm cfg' i θ := by
      simp only [atomicSlope_eq_sum]
      exact integral_finsetSum Finset.univ fun i _ => hint_term i
    have hind := cotangent_cs_shifted_aux cfg' hlam hb_gt hbase_in.1 hb_eq hb_super
      cfg'.N 0 (Nat.lt_of_lt_of_le Nat.zero_lt_one cfg'.hN) (by omega)
      a0 ha0_gt ha0_lt ha0_eq ha0_super
    have hfilt_univ : Finset.univ.filter (fun i : Fin cfg'.N => 0 ≤ i.1) = Finset.univ := by
      ext i
      simp
    rw [hfilt_univ] at hind
    have hvol_le :
        (volume (S ∩ Set.Ioo a0 (θ_base + 2 * Real.pi))).toReal ≤ (volume S).toReal := by
      have hfinS : volume S ≠ ⊤ :=
        ne_top_of_le_ne_top (measure_Ioo_lt_top).ne (measure_mono fun _ h => h.1)
      exact ENNReal.toReal_mono hfinS (measure_mono Set.inter_subset_left)
    calc ∫ θ in E, atomicSlope cfg' θ
        = ∑ i : Fin cfg'.N, ∫ θ in E, atomTerm cfg' i θ := hsplit_int
      _ ≤ lam * (volume (S ∩ Set.Ioo a0 (θ_base + 2 * Real.pi))).toReal := hind
      _ ≤ lam * (volume S).toReal := mul_le_mul_of_nonneg_left hvol_le hlam.le

/-! ### Slope tail distribution, cumulative integral, and layer-cake ODE -/

/-- Normalized tail distribution `S(t) = (1/(2π)) · |{θ ∈ (t₀, t₀ + 2π) : φ'(θ) > t n}|`. -/
noncomputable def slopeTail (cfg : AtomicConfig) (n : ℕ) (t : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    (volume {θ ∈ Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) |
      t * (n : ℝ) < atomicSlope cfg θ}).toReal

/-- Cumulative integral `I(t) = ∫_0^t S(u) du`. -/
noncomputable def slopeCumul (cfg : AtomicConfig) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, slopeTail cfg n u

lemma slopeTail_nonneg (cfg : AtomicConfig) (n : ℕ) (t : ℝ) :
    0 ≤ slopeTail cfg n t := by
  unfold slopeTail
  have hpi : 0 < Real.pi := Real.pi_pos
  exact mul_nonneg (by positivity) ENNReal.toReal_nonneg

lemma slopeTail_le_one (cfg : AtomicConfig) (n : ℕ) (t : ℝ) :
    slopeTail cfg n t ≤ 1 := by
  unfold slopeTail
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmeas :
      volume {θ ∈ Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) |
          t * (n : ℝ) < atomicSlope cfg θ} ≤
        volume (Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi)) :=
    measure_mono fun _ h => h.1
  have htoReal :
      (volume {θ ∈ Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) |
          t * (n : ℝ) < atomicSlope cfg θ}).toReal ≤ 2 * Real.pi := by
    have h := ENNReal.toReal_mono measure_Ioo_lt_top.ne hmeas
    rw [Real.volume_Ioo, add_sub_cancel_left,
      ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 2 * Real.pi)] at h
    exact h
  calc (1 / (2 * Real.pi)) *
        (volume {θ ∈ Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) |
            t * (n : ℝ) < atomicSlope cfg θ}).toReal
      ≤ (1 / (2 * Real.pi)) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_left htoReal (by positivity)
    _ = 1 := by field_simp [hpi.ne']

lemma slopeTail_antitone (cfg : AtomicConfig) (n : ℕ) :
    Antitone (slopeTail cfg n) := by
  intro t₁ t₂ ht
  unfold slopeTail
  have hpi : 0 < Real.pi := Real.pi_pos
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub :
      {θ ∈ Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) |
          t₂ * (n : ℝ) < atomicSlope cfg θ} ⊆
        {θ ∈ Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) |
          t₁ * (n : ℝ) < atomicSlope cfg θ} := by
    intro θ ⟨hθ, hlt⟩
    refine ⟨hθ, lt_of_le_of_lt ?_ hlt⟩
    exact mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg n)
  have hfin : volume {θ ∈ Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi) |
      t₁ * (n : ℝ) < atomicSlope cfg θ} ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono fun _ h => h.1)
  exact ENNReal.toReal_mono hfin (measure_mono hsub)

theorem slopeCumul_mem_Icc (cfg : AtomicConfig) (n : ℕ) :
    0 ≤ slopeCumul cfg n 1 ∧ slopeCumul cfg n 1 ≤ 1 := by
  unfold slopeCumul
  have hint : IntervalIntegrable (slopeTail cfg n) volume 0 1 :=
    (slopeTail_antitone cfg n).intervalIntegrable
  constructor
  · have h := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      intervalIntegrable_const hint (fun u _ => slopeTail_nonneg cfg n u)
    simpa using h
  · have h := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      hint intervalIntegrable_const (fun u _ => slopeTail_le_one cfg n u)
    simpa using h

lemma slopeTail_continuous (cfg : AtomicConfig) (n : ℕ) (hn : 1 ≤ n) :
    Continuous (slopeTail cfg n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let J := Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi)
  let E : ℝ → Set ℝ := fun s => {θ ∈ J | s * (n : ℝ) < atomicSlope cfg θ}
  have hEm : ∀ s, MeasurableSet (E s) := fun s =>
    measurableSet_Ioo.inter (measurableSet_lt measurable_const (atomicSlope_measurable cfg))
  have hEfin : ∀ s, volume (E s) ≠ ⊤ := fun s =>
    ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono fun _ h => h.1)
  have hg_cont : Continuous (fun s => (volume (E s)).toReal) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hR_iUnion : (⋃ k : ℕ, E (t + 1 / ((k : ℝ) + 1))) = E t := by
      ext θ
      simp only [Set.mem_iUnion, E, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, hθJ, hlt⟩
        refine ⟨hθJ, lt_of_le_of_lt ?_ hlt⟩
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        nlinarith
      · rintro ⟨hθJ, hlt⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < (atomicSlope cfg θ - t * (n : ℝ)) / (n : ℝ)
          by exact div_pos (sub_pos.mpr hlt) hn_pos)
        refine ⟨k, hθJ, ?_⟩
        rw [lt_div_iff₀ hn_pos] at hk
        linarith
    have hR_mono : Monotone (fun k : ℕ => E (t + 1 / ((k : ℝ) + 1))) := by
      intro k₁ k₂ hk θ ⟨hθJ, hlt⟩
      refine ⟨hθJ, lt_of_le_of_lt ?_ hlt⟩
      have hdiv : 1 / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      nlinarith
    have hR_tend : Tendsto (fun k : ℕ => (volume (E (t + 1 / ((k : ℝ) + 1)))).toReal)
        atTop (𝓝 (volume (E t)).toReal) := by
      have hm := MeasureTheory.tendsto_measure_iUnion_atTop (μ := volume) hR_mono
      rw [hR_iUnion] at hm
      exact (ENNReal.continuousAt_toReal (hEfin t)).tendsto.comp hm
    have hL_iInter : (⋂ k : ℕ, E (t - 1 / ((k : ℝ) + 1))) =
        {θ ∈ J | t * (n : ℝ) ≤ atomicSlope cfg θ} := by
      ext θ
      simp only [Set.mem_iInter, E, Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨(h 0).1, ?_⟩
        by_contra hlt
        have hgt : 0 < (t * (n : ℝ) - atomicSlope cfg θ) / (n : ℝ) :=
          div_pos (sub_pos.mpr (not_le.mp hlt)) hn_pos
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hgt
        rw [lt_div_iff₀ hn_pos] at hk
        have hkm := (h k).2
        linarith
      · rintro ⟨hθJ, hle⟩ k
        refine ⟨hθJ, ?_⟩
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        nlinarith
    have hL_anti : Antitone (fun k : ℕ => E (t - 1 / ((k : ℝ) + 1))) := by
      intro k₁ k₂ hk θ ⟨hθJ, hlt⟩
      refine ⟨hθJ, lt_of_le_of_lt ?_ hlt⟩
      have hdiv : 1 / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      nlinarith
    have hvol_eq_le :
        volume {θ ∈ J | t * (n : ℝ) ≤ atomicSlope cfg θ} = volume (E t) := by
      have hunion : {θ ∈ J | t * (n : ℝ) ≤ atomicSlope cfg θ} =
          E t ∪ {θ ∈ J | atomicSlope cfg θ = t * (n : ℝ)} := by
        ext θ
        simp only [E, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hθJ, hle⟩
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl ⟨hθJ, hlt⟩
          · exact Or.inr ⟨hθJ, heq.symm⟩
        · rintro (⟨hθJ, hlt⟩ | ⟨hθJ, heq⟩)
          · exact ⟨hθJ, hlt.le⟩
          · exact ⟨hθJ, heq.ge⟩
      rw [hunion]
      refine le_antisymm ?_ (measure_mono Set.subset_union_left)
      calc volume (E t ∪ {θ ∈ J | atomicSlope cfg θ = t * (n : ℝ)})
          ≤ volume (E t) + volume {θ ∈ J | atomicSlope cfg θ = t * (n : ℝ)} :=
            measure_union_le _ _
        _ = volume (E t) := by
            rw [volume_atomicSlope_eq_zero cfg (t * (n : ℝ)), add_zero]
    have hL_tend : Tendsto (fun k : ℕ => (volume (E (t - 1 / ((k : ℝ) + 1)))).toReal)
        atTop (𝓝 (volume (E t)).toReal) := by
      have hm := MeasureTheory.tendsto_measure_iInter_atTop (μ := volume)
        (fun k => (hEm _).nullMeasurableSet) hL_anti ⟨0, hEfin _⟩
      rw [hL_iInter, hvol_eq_le] at hm
      exact (ENNReal.continuousAt_toReal (hEfin t)).tendsto.comp hm
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨k₁, hk₁⟩ := (Metric.tendsto_atTop.mp hR_tend ε hε)
    obtain ⟨k₂, hk₂⟩ := (Metric.tendsto_atTop.mp hL_tend ε hε)
    have hd_right : |(volume (E (t + 1 / ((k₁ : ℝ) + 1)))).toReal - (volume (E t)).toReal| < ε := by
      simpa [Real.dist_eq] using hk₁ k₁ le_rfl
    have hd_left : |(volume (E (t - 1 / ((k₂ : ℝ) + 1)))).toReal - (volume (E t)).toReal| < ε := by
      simpa [Real.dist_eq] using hk₂ k₂ le_rfl
    have hanti : Antitone (fun s => (volume (E s)).toReal) := by
      intro s₁ s₂ hs
      refine ENNReal.toReal_mono (hEfin s₁) (measure_mono fun θ ⟨hθJ, hlt⟩ => ⟨hθJ, ?_⟩)
      nlinarith
    refine ⟨min (1 / ((k₁ : ℝ) + 1)) (1 / ((k₂ : ℝ) + 1)),
      lt_min (by positivity) (by positivity), ?_⟩
    intro s hs
    rw [Real.dist_eq] at hs ⊢
    have hs_hi : s ≤ t + 1 / ((k₁ : ℝ) + 1) := by
      have hsub_lt : s - t < 1 / ((k₁ : ℝ) + 1) := lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le hs (min_le_left _ _))
      linarith
    have hs_lo : t - 1 / ((k₂ : ℝ) + 1) ≤ s := by
      have hneg_sub_lt : -(s - t) < 1 / ((k₂ : ℝ) + 1) := lt_of_le_of_lt (neg_le_abs _) (lt_of_lt_of_le hs (min_le_right _ _))
      linarith
    have hlo_le := hanti hs_hi
    have hhi_le := hanti hs_lo
    rw [abs_lt] at hd_right hd_left ⊢
    constructor <;> linarith
  exact continuous_const.mul hg_cont

lemma hasDerivAt_slopeCumul (cfg : AtomicConfig) (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    HasDerivAt (slopeCumul cfg n) (slopeTail cfg n t) t := by
  have hc := slopeTail_continuous cfg n hn
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurable.stronglyMeasurableAtFilter)
    hc.continuousAt

/-- Layer-cake Fubini representation of `slopeCumul`. -/
lemma slopeCumul_eq_integral_min (cfg : AtomicConfig) (n : ℕ) (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 ≤ t) :
    slopeCumul cfg n t =
      (1 / (2 * Real.pi)) *
        ∫ θ in Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi),
          min t (atomicSlope cfg θ / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  let J := Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi)
  let F : ℝ → ℝ → ℝ := fun u θ => if u * (n : ℝ) < atomicSlope cfg θ then 1 else 0
  have hF_meas : Measurable (Function.uncurry F) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 * (n : ℝ) < atomicSlope cfg p.2} :=
      measurableSet_lt (measurable_fst.mul measurable_const)
        ((atomicSlope_measurable cfg).comp measurable_snd)
    exact measurable_const.ite hset measurable_const
  have hfinU : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hfinJ : IsFiniteMeasure (volume.restrict J) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hF_int :
      Integrable (Function.uncurry F)
        ((volume.restrict (Set.Ioc (0 : ℝ) t)).prod (volume.restrict J)) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hF_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun p => ?_
    dsimp [Function.uncurry, F]
    split_ifs <;> norm_num
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hLHS :
      (∫ u in Set.Ioc (0 : ℝ) t, ∫ θ in J, F u θ) = 2 * Real.pi * slopeCumul cfg n t := by
    have hinner : ∀ u : ℝ, (∫ θ in J, F u θ) = 2 * Real.pi * slopeTail cfg n u := by
      intro u
      have hset : MeasurableSet {θ : ℝ | u * (n : ℝ) < atomicSlope cfg θ} :=
        measurableSet_lt measurable_const (atomicSlope_measurable cfg)
      have hFeq : (fun θ => F u θ) = Set.indicator {θ : ℝ | u * (n : ℝ) < atomicSlope cfg θ}
          (fun _ => (1 : ℝ)) := by
        ext θ
        simp [F, Set.indicator]
      rw [hFeq, MeasureTheory.setIntegral_indicator hset]
      have hinter : J ∩ {θ : ℝ | u * (n : ℝ) < atomicSlope cfg θ} =
          {θ ∈ J | u * (n : ℝ) < atomicSlope cfg θ} := rfl
      rw [hinter, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
        MeasureTheory.measureReal_def]
      unfold slopeTail
      field_simp [hpi.ne']
      rfl
    simp_rw [hinner]
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le ht]
    rfl
  have hRHS :
      (∫ θ in J, ∫ u in Set.Ioc (0 : ℝ) t, F u θ) =
        ∫ θ in J, min t (atomicSlope cfg θ / (n : ℝ)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    set y : ℝ := atomicSlope cfg θ / (n : ℝ)
    have hy : 0 ≤ y := div_nonneg (atomicSlope_nonneg cfg θ) hn_pos.le
    have hFeq : (fun u => F u θ) = Set.indicator (Set.Iio y) (fun _ => (1 : ℝ)) := by
      ext u
      simp only [F, Set.indicator, Set.mem_Iio, y, lt_div_iff₀ hn_pos]
    rw [hFeq, MeasureTheory.setIntegral_indicator measurableSet_Iio,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def]
    by_cases hty : t < y
    · have hinter : Set.Ioc (0 : ℝ) t ∩ Set.Iio y = Set.Ioc (0 : ℝ) t := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, and_iff_left_iff_imp]
        intro hu
        linarith [hu.2]
      rw [hinter, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht, min_eq_left hty.le]
    · have hyt : y ≤ t := not_lt.mp hty
      have hinter : Set.Ioc (0 : ℝ) t ∩ Set.Iio y = Set.Ioo (0 : ℝ) y := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
        constructor
        · rintro ⟨⟨hu_pos, _⟩, hu_lt⟩
          exact ⟨hu_pos, hu_lt⟩
        · rintro ⟨hu_pos, hu_lt⟩
          exact ⟨⟨hu_pos, le_trans hu_lt.le hyt⟩, hu_lt⟩
      rw [hinter, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hy, min_eq_right hyt]
  rw [hLHS, hRHS] at hswap
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  calc slopeCumul cfg n t
      = (1 / (2 * Real.pi)) * (2 * Real.pi * slopeCumul cfg n t) := by field_simp [hpi.ne']
    _ = (1 / (2 * Real.pi)) * ∫ θ in J, min t (atomicSlope cfg θ / (n : ℝ)) := by rw [hswap]

lemma slopeCumul_le_two_mul_slopeTail (cfg : AtomicConfig) (n : ℕ) (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) :
    slopeCumul cfg n t ≤ 2 * t * slopeTail cfg n t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  set J := Set.Ioo cfg.firstAngle (cfg.firstAngle + 2 * Real.pi)
  let A := {θ ∈ J | atomicSlope cfg θ ≤ t * (n : ℝ)}
  let B := {θ ∈ J | t * (n : ℝ) < atomicSlope cfg θ}
  have hAB : J = A ∪ B := by
    ext θ
    simp only [A, B, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hθ
      rcases le_or_gt (atomicSlope cfg θ) (t * (n : ℝ)) with hle | hgt
      · exact Or.inl ⟨hθ, hle⟩
      · exact Or.inr ⟨hθ, hgt⟩
    · rintro (⟨hθ, _⟩ | ⟨hθ, _⟩) <;> exact hθ
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro θ hA_mem hB_mem
    linarith [hA_mem.2, hB_mem.2]
  have hAm : MeasurableSet A :=
    measurableSet_Ioo.inter (measurableSet_le (atomicSlope_measurable cfg) measurable_const)
  have hBm : MeasurableSet B :=
    measurableSet_Ioo.inter (measurableSet_lt measurable_const (atomicSlope_measurable cfg))
  have hint : IntegrableOn (fun θ => min t (atomicSlope cfg θ / (n : ℝ))) J volume := by
    refine (integrableOn_const (measure_Ioo_lt_top).ne (C := t)).mono' ?_ ?_
    · exact (measurable_const.min ((atomicSlope_measurable cfg).div_const _)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun θ => ?_
      rw [Real.norm_of_nonneg (le_min ht.le (div_nonneg (atomicSlope_nonneg cfg θ) hn_pos.le))]
      exact min_le_left _ _
  rw [slopeCumul_eq_integral_min cfg n hn ht.le]
  change (1 / (2 * Real.pi)) * ∫ θ in J, min t (atomicSlope cfg θ / (n : ℝ)) ≤
    2 * t * slopeTail cfg n t
  rw [hAB, MeasureTheory.setIntegral_union hdisj hBm
      (hint.mono_set (hAB ▸ Set.subset_union_left))
      (hint.mono_set (hAB ▸ Set.subset_union_right))]
  have hIntA :
      (∫ θ in A, min t (atomicSlope cfg θ / (n : ℝ))) =
        (1 / (n : ℝ)) * ∫ θ in A, atomicSlope cfg θ := by
    have hcongr :
        (∫ θ in A, min t (atomicSlope cfg θ / (n : ℝ))) =
          ∫ θ in A, (1 / (n : ℝ)) * atomicSlope cfg θ := by
      refine MeasureTheory.setIntegral_congr_fun hAm fun θ hθ => ?_
      have hle : atomicSlope cfg θ / (n : ℝ) ≤ t := (div_le_iff₀ hn_pos).mpr hθ.2
      rw [min_eq_right hle]
      ring
    rw [hcongr, MeasureTheory.integral_const_mul]
  have hIntB :
      (∫ θ in B, min t (atomicSlope cfg θ / (n : ℝ))) = t * (volume B).toReal := by
    have hcongr : (∫ θ in B, min t (atomicSlope cfg θ / (n : ℝ))) = ∫ _ in B, t := by
      refine MeasureTheory.setIntegral_congr_fun hBm fun θ hθ => ?_
      have hlt : t < atomicSlope cfg θ / (n : ℝ) := (lt_div_iff₀ hn_pos).mpr hθ.2
      exact min_eq_left hlt.le
    rw [hcongr, MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
      mul_comm]
  rw [hIntA, hIntB]
  have hcs := cotangent_cauchy_schwarz cfg (t * (n : ℝ)) (mul_pos ht hn_pos)
  have hA_le : (1 / (n : ℝ)) * ∫ θ in A, atomicSlope cfg θ ≤ t * (volume B).toReal := by
    calc (1 / (n : ℝ)) * ∫ θ in A, atomicSlope cfg θ
        ≤ (1 / (n : ℝ)) * (t * (n : ℝ) * (volume B).toReal) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = t * (volume B).toReal := by field_simp [hn_pos.ne']
  unfold slopeTail
  have hsum_le :
      (1 / (n : ℝ)) * (∫ θ in A, atomicSlope cfg θ) + t * (volume B).toReal ≤
        2 * t * (volume B).toReal := by linarith
  calc (1 / (2 * Real.pi)) *
        ((1 / (n : ℝ)) * (∫ θ in A, atomicSlope cfg θ) + t * (volume B).toReal)
      ≤ (1 / (2 * Real.pi)) * (2 * t * (volume B).toReal) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 2 * t * ((1 / (2 * Real.pi)) * (volume B).toReal) := by ring

/-- Layer-cake differential inequality: `I(1) √γ ≤ I(γ)` for `n ≥ 1` and `γ ≥ 1`. -/
theorem slopeCumul_ge_sqrt (cfg : AtomicConfig) (n : ℕ) (hn : 1 ≤ n)
    (γ : ℝ) (hγ : 1 ≤ γ) :
    slopeCumul cfg n 1 * Real.sqrt γ ≤ slopeCumul cfg n γ := by
  let g : ℝ → ℝ := fun t => slopeCumul cfg n t / Real.sqrt t
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ),
      HasDerivAt g
        ((2 * t * slopeTail cfg n t - slopeCumul cfg n t) / (2 * t * Real.sqrt t)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hdI := hasDerivAt_slopeCumul cfg n hn t
    have hdS : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t :=
      Real.hasDerivAt_sqrt ht_pos.ne'
    have hdiv := hdI.div hdS hsqrt_pos.ne'
    have heq :
        (slopeTail cfg n t * Real.sqrt t - slopeCumul cfg n t * (1 / (2 * Real.sqrt t))) /
            Real.sqrt t ^ 2 =
          (2 * t * slopeTail cfg n t - slopeCumul cfg n t) / (2 * t * Real.sqrt t) := by
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
      field_simp [hsqrt_pos.ne', ht_pos.ne']
      rw [hsq]
      ring
    exact heq ▸ hdiv
  have hmono : MonotoneOn g (Set.Ici (1 : ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (le_of_lt (by simpa [interior_Ici] using ht))).hasDerivWithinAt)
      (fun t ht => by
        have ht1 : 1 < t := by simpa [interior_Ici] using ht
        have ht_pos : 0 < t := lt_trans zero_lt_one ht1
        have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
        have hnum : 0 ≤ 2 * t * slopeTail cfg n t - slopeCumul cfg n t :=
          sub_nonneg.mpr (slopeCumul_le_two_mul_slopeTail cfg n hn ht_pos)
        exact div_nonneg hnum (by positivity))
  have hle : g 1 ≤ g γ := hmono Set.self_mem_Ici hγ hγ
  simp only [g, Real.sqrt_one, div_one] at hle
  have hsqrt_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hγ)
  exact (le_div_iff₀ hsqrt_pos).mp hle

end KrzyzUniformBound
