/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexHilbertFunctionSpaces.PlanarCore
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Kantorovich Modulus Decomposition and Partition-Compression Limits on `L₁(μ, ℝ)`

Provides the scalar operator-theoretic foundation for Theorem 4.3 (`CL-04`):
- Band projections `bandProj`, finite measurable partitions `FinMeasPartition`, partition
  compressions `partComp`, and the disjoint-support `L₁` operator-norm criterion
  `l1_opNorm_le_of_indicatorConst`.
- Contractive restriction `restrictL1` on `L₁(μ, E)` and isometric zero-extension `extendL1` from
  `L₁(μ.restrict B, E)` into `L₁(μ, E)`.
- **Lemma 4.1 (`l1_scalar_operator_pos_decomp`)**: Kantorovich modulus decomposition `T = T⁺ - T⁻`
  into positive bounded operators on `L₁(μ, ℝ)` for finite positive measure `μ`.
- **Lemma 4.2 (`l1_positive_partition_limit`)**: strong `L₁` convergence of finite measurable
  partition compressions `D_π(P) f → m_P · f` for positive `P ∈ L(L₁(μ, ℝ))`.
- **Signed corollary (`l1_scalar_op_partition_limit`)**: for arbitrary `T ∈ L(L₁(μ, ℝ))`,
  existence of a bounded measurable multiplier `m_T` (`|m_T(t)| ≤ ‖T‖`) with `D_π(T) f → m_T · f`
  in `L₁(μ, ℝ)`, plus a.e. uniqueness and linearity of `m_T`.
-/

@[expose] public section

open scoped MeasureTheory ENNReal NNReal

namespace SecondNumericalIndexHilbertFunctionSpaces

/-! ### Band Projections, Finite Measurable Partitions, and `L₁` Helpers -/

section L1Helpers

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem bandProj_memLp (Eset : Set Ω) (hE : MeasurableSet Eset) (f : Ω →₁[μ] E) :
    MeasureTheory.MemLp (Eset.indicator f) 1 μ :=
  (MeasureTheory.Lp.memLp f).indicator (hE.nullMeasurableSet (μ := μ))

/-- Band projection `P_E f = 1_E · f` as a contractive operator on `L₁(μ, E)`. -/
noncomputable def bandProj (Eset : Set Ω) (hE : MeasurableSet Eset) :
    (Ω →₁[μ] E) →L[ℝ] (Ω →₁[μ] E) :=
  LinearMap.mkContinuous
    { toFun := fun f => MeasureTheory.MemLp.toLp (Eset.indicator f) (bandProj_memLp Eset hE f)
      map_add' := fun f g => by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [MeasureTheory.MemLp.coeFn_toLp (bandProj_memLp Eset hE (f + g)),
          MeasureTheory.Lp.coeFn_add (MeasureTheory.MemLp.toLp (Eset.indicator f) (bandProj_memLp Eset hE f))
            (MeasureTheory.MemLp.toLp (Eset.indicator g) (bandProj_memLp Eset hE g)),
          MeasureTheory.MemLp.coeFn_toLp (bandProj_memLp Eset hE f),
          MeasureTheory.MemLp.coeFn_toLp (bandProj_memLp Eset hE g),
          MeasureTheory.Lp.coeFn_add f g] with t h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases ht : t ∈ Eset
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Set.indicator_of_mem ht, h5, Pi.add_apply]
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, add_zero]
      map_smul' := fun c f => by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [MeasureTheory.MemLp.coeFn_toLp (bandProj_memLp Eset hE (c • f)),
          MeasureTheory.Lp.coeFn_smul c (MeasureTheory.MemLp.toLp (Eset.indicator f) (bandProj_memLp Eset hE f)),
          MeasureTheory.MemLp.coeFn_toLp (bandProj_memLp Eset hE f),
          MeasureTheory.Lp.coeFn_smul c f] with t h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
        by_cases ht : t ∈ Eset
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, h4, Pi.smul_apply]
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero] }
    1
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, MeasureTheory.L1.norm_eq_integral_norm, MeasureTheory.L1.norm_eq_integral_norm]
      have hcongr : ∫ t, ‖MeasureTheory.MemLp.toLp (Eset.indicator f) (bandProj_memLp Eset hE f) t‖ ∂μ =
          ∫ t, ‖Eset.indicator f t‖ ∂μ :=
        MeasureTheory.integral_congr_ae <|
          (MeasureTheory.MemLp.coeFn_toLp (bandProj_memLp Eset hE f)).mono fun t ht => by
            dsimp only; rw [ht]
      rw [hcongr]
      refine MeasureTheory.integral_mono
        (((MeasureTheory.L1.integrable_coeFn f).indicator hE).norm)
        (MeasureTheory.L1.integrable_coeFn f).norm fun t => ?_
      by_cases ht : t ∈ Eset <;> simp [ht, norm_nonneg])

theorem bandProj_coeFn (Eset : Set Ω) (hE : MeasurableSet Eset) (f : Ω →₁[μ] E) :
    (bandProj (μ := μ) Eset hE f : Ω → E) =ᵐ[μ] Eset.indicator f :=
  MeasureTheory.MemLp.coeFn_toLp (bandProj_memLp Eset hE f)

private theorem bandProj_congr {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : A = B) (f : Ω →₁[μ] E) :
    bandProj (μ := μ) A hA f = bandProj (μ := μ) B hB f := by
  subst h; rfl

theorem bandProj_norm_eq_setIntegral (Eset : Set Ω) (hE : MeasurableSet Eset) (f : Ω →₁[μ] E) :
    ‖bandProj (μ := μ) Eset hE f‖ = ∫ t in Eset, ‖f t‖ ∂μ := by
  rw [MeasureTheory.L1.norm_eq_integral_norm]
  calc ∫ t, ‖bandProj (μ := μ) Eset hE f t‖ ∂μ
      = ∫ t, ‖Eset.indicator f t‖ ∂μ := MeasureTheory.integral_congr_ae <|
          (bandProj_coeFn Eset hE f).mono fun t ht => by dsimp only; rw [ht]
    _ = ∫ t, Eset.indicator (fun s => ‖f s‖) t ∂μ :=
          MeasureTheory.integral_congr_ae <| Filter.Eventually.of_forall fun t => by
            by_cases ht : t ∈ Eset <;> simp [ht]
    _ = ∫ t in Eset, ‖f t‖ ∂μ := MeasureTheory.integral_indicator hE

private theorem norm_bandProj_le (Eset : Set Ω) (hE : MeasurableSet Eset) (f : Ω →₁[μ] E) :
    ‖bandProj (μ := μ) Eset hE f‖ ≤ ‖f‖ := by
  rw [bandProj_norm_eq_setIntegral, MeasureTheory.L1.norm_eq_integral_norm]
  exact MeasureTheory.setIntegral_le_integral (MeasureTheory.L1.integrable_coeFn f).norm
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)

theorem bandProj_norm_le_one (Eset : Set Ω) (hE : MeasurableSet Eset) :
    ‖bandProj (μ := μ) (E := E) Eset hE‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul, bandProj_norm_eq_setIntegral, MeasureTheory.L1.norm_eq_integral_norm]
    exact MeasureTheory.setIntegral_le_integral (MeasureTheory.L1.integrable_coeFn f).norm
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)

theorem bandProj_comp_bandProj {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (f : Ω →₁[μ] E) :
    bandProj (μ := μ) A hA (bandProj (μ := μ) B hB f) =
      bandProj (μ := μ) (A ∩ B) (hA.inter hB) f := by
  rw [MeasureTheory.Lp.ext_iff]
  filter_upwards [bandProj_coeFn A hA (bandProj B hB f), bandProj_coeFn B hB f,
    bandProj_coeFn (A ∩ B) (hA.inter hB) f] with t h1 h2 h3
  rw [h1, h3]
  by_cases ha : t ∈ A <;> by_cases hb : t ∈ B <;> simp [ha, hb, h2]

theorem bandProj_empty (f : Ω →₁[μ] E) :
    bandProj (μ := μ) ∅ MeasurableSet.empty f = 0 := by
  rw [MeasureTheory.Lp.ext_iff]
  filter_upwards [bandProj_coeFn ∅ MeasurableSet.empty f, MeasureTheory.Lp.coeFn_zero E 1 μ] with t ht hz
  rw [ht, hz, Pi.zero_apply]; simp

theorem bandProj_of_measure_zero {A : Set Ω} (hA : MeasurableSet A) (hμA : μ A = 0)
    (f : Ω →₁[μ] E) : bandProj (μ := μ) A hA f = 0 := by
  rw [MeasureTheory.Lp.ext_iff]
  have hnotA : ∀ᵐ t ∂μ, t ∉ A := MeasureTheory.ae_iff.mpr (by simpa using hμA)
  filter_upwards [bandProj_coeFn A hA f, MeasureTheory.Lp.coeFn_zero E 1 μ, hnotA] with t h1 h2 h3
  rw [h1, h2, Pi.zero_apply, Set.indicator_of_notMem h3]

theorem bandProj_univ (f : Ω →₁[μ] E) :
    bandProj (μ := μ) Set.univ MeasurableSet.univ f = f := by
  rw [MeasureTheory.Lp.ext_iff]
  filter_upwards [bandProj_coeFn Set.univ MeasurableSet.univ f] with t ht
  simpa using ht

theorem bandProj_add_compl {A : Set Ω} (hA : MeasurableSet A) (f : Ω →₁[μ] E) :
    bandProj (μ := μ) A hA f + bandProj (μ := μ) Aᶜ hA.compl f = f := by
  rw [MeasureTheory.Lp.ext_iff]
  filter_upwards [MeasureTheory.Lp.coeFn_add (bandProj A hA f) (bandProj Aᶜ hA.compl f),
    bandProj_coeFn A hA f, bandProj_coeFn Aᶜ hA.compl f] with t hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2]
  by_cases ha : t ∈ A <;> simp [ha]

theorem bandProj_norm_add_compl {A : Set Ω} (hA : MeasurableSet A) (f : Ω →₁[μ] E) :
    ‖bandProj (μ := μ) A hA f‖ + ‖bandProj (μ := μ) Aᶜ hA.compl f‖ = ‖f‖ := by
  rw [bandProj_norm_eq_setIntegral, bandProj_norm_eq_setIntegral, MeasureTheory.L1.norm_eq_integral_norm,
    MeasureTheory.integral_add_compl hA (MeasureTheory.L1.integrable_coeFn f).norm]

theorem bandProj_indicatorConst {A Eset : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet Eset)
    (hμE : μ Eset ≠ ∞) (c : E) :
    bandProj (μ := μ) A hA (MeasureTheory.indicatorConstLp 1 hE hμE c) =
      MeasureTheory.indicatorConstLp 1 (hA.inter hE)
        (ne_top_of_le_ne_top hμE (MeasureTheory.measure_mono Set.inter_subset_right)) c := by
  rw [MeasureTheory.Lp.ext_iff]
  filter_upwards [bandProj_coeFn A hA (MeasureTheory.indicatorConstLp 1 hE hμE c),
    MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hE) (hμs := hμE) (c := c),
    MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hA.inter hE)
      (hμs := ne_top_of_le_ne_top hμE (MeasureTheory.measure_mono Set.inter_subset_right)) (c := c)] with t h1 h2 h3
  rw [h1, h3]
  by_cases ha : t ∈ A <;> by_cases he : t ∈ Eset <;> simp [ha, he, h2]

/-- Operator-norm bound on `L₁(μ, E)` reduced to indicator-constant tests via `Lp.induction`. -/
theorem l1_opNorm_le_of_indicatorConst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : (Ω →₁[μ] E) →L[ℝ] F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (c : E) {s : Set Ω} (hs : MeasurableSet s) (hμs : μ s < ∞),
      ‖T (MeasureTheory.indicatorConstLp 1 hs hμs.ne c)‖ ≤
        C * ‖MeasureTheory.indicatorConstLp 1 hs hμs.ne c‖) :
    ‖T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound T hC fun f => ?_
  refine MeasureTheory.Lp.induction (μ := μ) (p := 1) ENNReal.one_ne_top
    (motive := fun g => ‖T g‖ ≤ C * ‖g‖) ?_ ?_ ?_ f
  · intro c s hs hμs
    exact h c hs hμs
  · intro f₁ f₂ hf₁ hf₂ hdisj ih₁ ih₂
    have hnorm_add : ‖hf₁.toLp f₁ + hf₂.toLp f₂‖ = ‖hf₁.toLp f₁‖ + ‖hf₂.toLp f₂‖ := by
      rw [MeasureTheory.L1.norm_eq_integral_norm, MeasureTheory.L1.norm_eq_integral_norm,
        MeasureTheory.L1.norm_eq_integral_norm,
        ← MeasureTheory.integral_add (MeasureTheory.L1.integrable_coeFn _).norm (MeasureTheory.L1.integrable_coeFn _).norm]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [MeasureTheory.Lp.coeFn_add (hf₁.toLp f₁) (hf₂.toLp f₂),
        hf₁.coeFn_toLp, hf₂.coeFn_toLp] with t hadd h1 h2
      rw [hadd, Pi.add_apply, h1, h2]
      by_cases hf1 : f₁ t = 0
      · simp [hf1]
      · have hf2 : f₂ t = 0 := by
          by_contra hne
          exact Set.disjoint_left.mp hdisj hf1 hne
        simp [hf2]
    calc ‖T (hf₁.toLp f₁ + hf₂.toLp f₂)‖ = ‖T (hf₁.toLp f₁) + T (hf₂.toLp f₂)‖ := by rw [map_add]
      _ ≤ ‖T (hf₁.toLp f₁)‖ + ‖T (hf₂.toLp f₂)‖ := norm_add_le _ _
      _ ≤ C * ‖hf₁.toLp f₁‖ + C * ‖hf₂.toLp f₂‖ := add_le_add ih₁ ih₂
      _ = C * (‖hf₁.toLp f₁‖ + ‖hf₂.toLp f₂‖) := (mul_add _ _ _).symm
      _ = C * ‖hf₁.toLp f₁ + hf₂.toLp f₂‖ := by rw [hnorm_add]
  · exact isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)

/-- Contractive restriction `L₁(μ, E) →L[ℝ] L₁(μ.restrict B, E)`. -/
noncomputable def restrictL1 (B : Set Ω) (hB : MeasurableSet B) :
    (Ω →₁[μ] E) →L[ℝ] (Ω →₁[μ.restrict B] E) :=
  LinearMap.mkContinuous
    { toFun := fun f => (MeasureTheory.Lp.memLp f).restrict B |>.toLp f
      map_add' := fun f g => by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [MeasureTheory.MemLp.coeFn_toLp ((MeasureTheory.Lp.memLp (f + g)).restrict B),
          MeasureTheory.Lp.coeFn_add ((MeasureTheory.Lp.memLp f).restrict B |>.toLp f)
            ((MeasureTheory.Lp.memLp g).restrict B |>.toLp g),
          MeasureTheory.MemLp.coeFn_toLp ((MeasureTheory.Lp.memLp f).restrict B),
          MeasureTheory.MemLp.coeFn_toLp ((MeasureTheory.Lp.memLp g).restrict B),
          MeasureTheory.ae_restrict_of_ae (MeasureTheory.Lp.coeFn_add f g)] with t h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c f => by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [MeasureTheory.MemLp.coeFn_toLp ((MeasureTheory.Lp.memLp (c • f)).restrict B),
          MeasureTheory.Lp.coeFn_smul c ((MeasureTheory.Lp.memLp f).restrict B |>.toLp f),
          MeasureTheory.MemLp.coeFn_toLp ((MeasureTheory.Lp.memLp f).restrict B),
          MeasureTheory.ae_restrict_of_ae (MeasureTheory.Lp.coeFn_smul c f)] with t h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
    1
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, MeasureTheory.L1.norm_eq_integral_norm, MeasureTheory.L1.norm_eq_integral_norm]
      have hcongr : ∫ t, ‖((MeasureTheory.Lp.memLp f).restrict B |>.toLp f) t‖ ∂μ.restrict B =
          ∫ t in B, ‖f t‖ ∂μ :=
        MeasureTheory.integral_congr_ae <|
          (MeasureTheory.MemLp.coeFn_toLp ((MeasureTheory.Lp.memLp f).restrict B)).mono fun t ht =>
            congrArg norm ht
      rw [hcongr]
      exact MeasureTheory.setIntegral_le_integral (MeasureTheory.L1.integrable_coeFn f).norm
        (Filter.Eventually.of_forall fun _ => norm_nonneg _))

theorem restrictL1_coeFn {B : Set Ω} (hB : MeasurableSet B) (f : Ω →₁[μ] E) :
    (restrictL1 (μ := μ) B hB f : Ω → E) =ᵐ[μ.restrict B] f :=
  MeasureTheory.MemLp.coeFn_toLp ((MeasureTheory.Lp.memLp f).restrict B)

theorem restrictL1_norm_le_one {B : Set Ω} (hB : MeasurableSet B) :
    ‖restrictL1 (μ := μ) (E := E) B hB‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul, MeasureTheory.L1.norm_eq_integral_norm, MeasureTheory.L1.norm_eq_integral_norm,
      MeasureTheory.integral_congr_ae ((restrictL1_coeFn hB f).mono fun t ht => congrArg norm ht)]
    exact MeasureTheory.setIntegral_le_integral (MeasureTheory.L1.integrable_coeFn f).norm
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)

theorem extendL1_memLp {B : Set Ω} (hB : MeasurableSet B) (f : Ω →₁[μ.restrict B] E) :
    MeasureTheory.MemLp (B.indicator f) 1 μ :=
  MeasureTheory.memLp_one_iff_integrable.mpr
    ((MeasureTheory.integrable_indicator_iff hB).mpr (MeasureTheory.L1.integrable_coeFn f))

/-- Isometric zero-extension `L₁(μ.restrict B, E) →L[ℝ] L₁(μ, E)`. -/
noncomputable def extendL1 (B : Set Ω) (hB : MeasurableSet B) :
    (Ω →₁[μ.restrict B] E) →L[ℝ] (Ω →₁[μ] E) :=
  LinearMap.mkContinuous
    { toFun := fun f => MeasureTheory.MemLp.toLp (B.indicator f) (extendL1_memLp hB f)
      map_add' := fun f g => by
        rw [MeasureTheory.Lp.ext_iff]
        have hadd_ind : B.indicator (⇑(f + g) : Ω → E) =ᵐ[μ] B.indicator (fun t => f t + g t) := by
          have h1 := (MeasureTheory.ae_restrict_iff' hB).mp (MeasureTheory.Lp.coeFn_add f g)
          filter_upwards [h1] with t ht
          by_cases htb : t ∈ B
          · rw [Set.indicator_of_mem htb, Set.indicator_of_mem htb, ht htb, Pi.add_apply]
          · rw [Set.indicator_of_notMem htb, Set.indicator_of_notMem htb]
        filter_upwards [MeasureTheory.MemLp.coeFn_toLp (extendL1_memLp hB (f + g)),
          MeasureTheory.Lp.coeFn_add (MeasureTheory.MemLp.toLp (B.indicator f) (extendL1_memLp hB f))
            (MeasureTheory.MemLp.toLp (B.indicator g) (extendL1_memLp hB g)),
          MeasureTheory.MemLp.coeFn_toLp (extendL1_memLp hB f),
          MeasureTheory.MemLp.coeFn_toLp (extendL1_memLp hB g), hadd_ind] with t h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5]
        by_cases htb : t ∈ B <;> simp [htb]
      map_smul' := fun c f => by
        rw [MeasureTheory.Lp.ext_iff]
        have hsm_ind : B.indicator (⇑(c • f) : Ω → E) =ᵐ[μ] B.indicator (fun t => c • f t) := by
          have h1 := (MeasureTheory.ae_restrict_iff' hB).mp (MeasureTheory.Lp.coeFn_smul c f)
          filter_upwards [h1] with t ht
          by_cases htb : t ∈ B
          · rw [Set.indicator_of_mem htb, Set.indicator_of_mem htb, ht htb, Pi.smul_apply]
          · rw [Set.indicator_of_notMem htb, Set.indicator_of_notMem htb]
        filter_upwards [MeasureTheory.MemLp.coeFn_toLp (extendL1_memLp hB (c • f)),
          MeasureTheory.Lp.coeFn_smul c (MeasureTheory.MemLp.toLp (B.indicator f) (extendL1_memLp hB f)),
          MeasureTheory.MemLp.coeFn_toLp (extendL1_memLp hB f), hsm_ind] with t h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4]
        by_cases htb : t ∈ B <;> simp [htb] }
    1
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, MeasureTheory.L1.norm_eq_integral_norm, MeasureTheory.L1.norm_eq_integral_norm]
      have hcongr : ∫ t, ‖MeasureTheory.MemLp.toLp (B.indicator f) (extendL1_memLp hB f) t‖ ∂μ =
          ∫ t in B, ‖f t‖ ∂μ := by
        calc ∫ t, ‖MeasureTheory.MemLp.toLp (B.indicator f) (extendL1_memLp hB f) t‖ ∂μ
            = ∫ t, ‖B.indicator f t‖ ∂μ := MeasureTheory.integral_congr_ae <|
                (MeasureTheory.MemLp.coeFn_toLp (extendL1_memLp hB f)).mono fun t ht => by
                  dsimp only; rw [ht]
          _ = ∫ t, B.indicator (fun s => ‖f s‖) t ∂μ := MeasureTheory.integral_congr_ae <|
                Filter.Eventually.of_forall fun t => by by_cases ht : t ∈ B <;> simp [ht]
          _ = ∫ t in B, ‖f t‖ ∂μ := MeasureTheory.integral_indicator hB
      rw [hcongr])

theorem extendL1_coeFn {B : Set Ω} (hB : MeasurableSet B) (f : Ω →₁[μ.restrict B] E) :
    (extendL1 (μ := μ) B hB f : Ω → E) =ᵐ[μ] B.indicator f :=
  MeasureTheory.MemLp.coeFn_toLp (extendL1_memLp hB f)

theorem extendL1_norm {B : Set Ω} (hB : MeasurableSet B) (f : Ω →₁[μ.restrict B] E) :
    ‖extendL1 (μ := μ) B hB f‖ = ‖f‖ := by
  rw [MeasureTheory.L1.norm_eq_integral_norm, MeasureTheory.L1.norm_eq_integral_norm]
  calc ∫ t, ‖extendL1 (μ := μ) B hB f t‖ ∂μ
      = ∫ t, ‖B.indicator f t‖ ∂μ := MeasureTheory.integral_congr_ae <|
          (extendL1_coeFn hB f).mono fun t ht => by dsimp only; rw [ht]
    _ = ∫ t, B.indicator (fun s => ‖f s‖) t ∂μ := MeasureTheory.integral_congr_ae <|
          Filter.Eventually.of_forall fun t => by by_cases ht : t ∈ B <;> simp [ht]
    _ = ∫ t in B, ‖f t‖ ∂μ := MeasureTheory.integral_indicator hB

theorem extendL1_norm_le_one {B : Set Ω} (hB : MeasurableSet B) :
    ‖extendL1 (μ := μ) (E := E) B hB‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul, extendL1_norm]

theorem extendL1_comp_restrictL1 {B : Set Ω} (hB : MeasurableSet B) (f : Ω →₁[μ] E) :
    extendL1 (μ := μ) B hB (restrictL1 (μ := μ) B hB f) = bandProj (μ := μ) B hB f := by
  rw [MeasureTheory.Lp.ext_iff]
  have h1 := (MeasureTheory.ae_restrict_iff' hB).mp (restrictL1_coeFn (μ := μ) hB f)
  filter_upwards [extendL1_coeFn hB (restrictL1 B hB f), bandProj_coeFn B hB f, h1] with t he hb hr
  rw [he, hb]
  by_cases ht : t ∈ B
  · simp [ht, hr ht]
  · simp [ht]

theorem restrictL1_comp_extendL1 {B : Set Ω} (hB : MeasurableSet B) (f : Ω →₁[μ.restrict B] E) :
    restrictL1 (μ := μ) B hB (extendL1 (μ := μ) B hB f) = f := by
  rw [MeasureTheory.Lp.ext_iff]
  filter_upwards [restrictL1_coeFn hB (extendL1 B hB f),
    MeasureTheory.ae_restrict_of_ae (extendL1_coeFn hB f),
    MeasureTheory.ae_restrict_mem hB] with t hr he ht
  rw [hr, he, Set.indicator_of_mem ht]

/-- A finite measurable partition of `Ω` indexed by `Fin n`. -/
structure FinMeasPartition (Ω : Type*) [MeasurableSpace Ω] where
  n : ℕ
  sets : Fin n → Set Ω
  meas : ∀ i, MeasurableSet (sets i)
  disj : Pairwise (Function.onFun Disjoint sets)
  cover : ⋃ i, sets i = Set.univ

namespace FinMeasPartition

/-- Refinement partial order: `π₁.Refines π₂` means every piece of `π₂` is contained in a piece of `π₁`. -/
def Refines (π₁ π₂ : FinMeasPartition Ω) : Prop :=
  ∀ j : Fin π₂.n, ∃ i : Fin π₁.n, π₂.sets j ⊆ π₁.sets i

/-- Trivial 1-set partition `{univ}`. -/
def trivial (Ω : Type*) [MeasurableSpace Ω] : FinMeasPartition Ω where
  n := 1
  sets _ := Set.univ
  meas _ := MeasurableSet.univ
  disj := fun i j hij => absurd (Subsingleton.elim i j) hij
  cover := by ext t; simp

/-- Binary partition `{A, Aᶜ}`. -/
def binary {A : Set Ω} (hA : MeasurableSet A) : FinMeasPartition Ω where
  n := 2
  sets i := if i = 0 then A else Aᶜ
  meas i := by split_ifs; exacts [hA, hA.compl]
  disj := fun i j hij => by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact absurd rfl hij
  cover := by
    ext t; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases ht : t ∈ A
    · exact ⟨0, by simpa using ht⟩
    · exact ⟨1, by simpa using ht⟩

/-- Common refinement `π₁ ∨ π₂` of two finite measurable partitions. -/
def refine (π₁ π₂ : FinMeasPartition Ω) : FinMeasPartition Ω where
  n := π₁.n * π₂.n
  sets k := π₁.sets (finProdFinEquiv.symm k).1 ∩ π₂.sets (finProdFinEquiv.symm k).2
  meas k := (π₁.meas _).inter (π₂.meas _)
  disj := fun k₁ k₂ hne => by
    have hp : finProdFinEquiv.symm k₁ ≠ finProdFinEquiv.symm k₂ :=
      fun h => hne (finProdFinEquiv.symm.injective h)
    by_cases h1 : (finProdFinEquiv.symm k₁).1 = (finProdFinEquiv.symm k₂).1
    · have h2 : (finProdFinEquiv.symm k₁).2 ≠ (finProdFinEquiv.symm k₂).2 :=
        fun h2 => hp (Prod.ext h1 h2)
      exact (π₂.disj h2).mono Set.inter_subset_right Set.inter_subset_right
    · exact (π₁.disj h1).mono Set.inter_subset_left Set.inter_subset_left
  cover := by
    ext t; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have h1 : t ∈ ⋃ i, π₁.sets i := by rw [π₁.cover]; trivial
    have h2 : t ∈ ⋃ j, π₂.sets j := by rw [π₂.cover]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h1
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h2
    refine ⟨finProdFinEquiv (i, j), ?_⟩
    simpa using ⟨hi, hj⟩

theorem refine_left (π₁ π₂ : FinMeasPartition Ω) : Refines π₁ (refine π₁ π₂) := fun k =>
  ⟨(finProdFinEquiv.symm k).1, Set.inter_subset_left⟩

theorem refine_right (π₁ π₂ : FinMeasPartition Ω) : Refines π₂ (refine π₁ π₂) := fun k =>
  ⟨(finProdFinEquiv.symm k).2, Set.inter_subset_right⟩

theorem refines_refl (π : FinMeasPartition Ω) : Refines π π := fun j => ⟨j, Set.Subset.rfl⟩

theorem refines_trans {π₁ π₂ π₃ : FinMeasPartition Ω} (h12 : Refines π₁ π₂)
    (h23 : Refines π₂ π₃) : Refines π₁ π₃ := fun k => by
  obtain ⟨j, hj⟩ := h23 k
  obtain ⟨i, hi⟩ := h12 j
  exact ⟨i, hj.trans hi⟩

/-- Common refinement of a finite family `π : Fin m → FinMeasPartition Ω`. -/
def refineFin : {m : ℕ} → (Fin m → FinMeasPartition Ω) → FinMeasPartition Ω
  | 0, _ => trivial Ω
  | _ + 1, π => (refineFin (fun i => π i.castSucc)).refine (π (Fin.last _))

theorem refineFin_refines : {m : ℕ} → (π : Fin m → FinMeasPartition Ω) →
    ∀ i : Fin m, (π i).Refines (refineFin π)
  | 0, _, i => i.elim0
  | _ + 1, π, i =>
    Fin.lastCases
      (refine_right _ _)
      (fun j => refines_trans (refineFin_refines (fun k => π k.castSucc) j) (refine_left _ _))
      i

theorem sum_bandProj (π : FinMeasPartition Ω) (f : Ω →₁[μ] E) :
    ∑ i : Fin π.n, bandProj (μ := μ) (π.sets i) (π.meas i) f = f := by
  rw [MeasureTheory.Lp.ext_iff]
  have hsum : (⇑(∑ i : Fin π.n, bandProj (μ := μ) (π.sets i) (π.meas i) f) : Ω → E) =ᵐ[μ]
      fun t => ∑ i : Fin π.n, (bandProj (μ := μ) (π.sets i) (π.meas i) f : Ω → E) t := by
    induction (Finset.univ : Finset (Fin π.n)) using Finset.induction_on with
    | empty =>
      filter_upwards [MeasureTheory.Lp.coeFn_zero E 1 μ] with t ht
      rw [Finset.sum_empty, Finset.sum_empty, ht, Pi.zero_apply]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [MeasureTheory.Lp.coeFn_add (bandProj (π.sets a) (π.meas a) f)
        (∑ i ∈ s, bandProj (π.sets i) (π.meas i) f), ih] with t hadd hih
      rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]
  have hall : ∀ᵐ t ∂μ, ∀ i : Fin π.n,
      (bandProj (μ := μ) (π.sets i) (π.meas i) f : Ω → E) t = (π.sets i).indicator f t :=
    Filter.eventually_all.mpr fun i => bandProj_coeFn (π.sets i) (π.meas i) f
  filter_upwards [hsum, hall] with t ht hbi
  rw [ht]
  have htU : t ∈ ⋃ i, π.sets i := by rw [π.cover]; trivial
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp htU
  rw [Finset.sum_eq_single i₀]
  · rw [hbi i₀, Set.indicator_of_mem hi₀]
  · intro i _ hne
    rw [hbi i, Set.indicator_of_notMem (Set.disjoint_left.mp (π.disj hne.symm) hi₀)]
  · intro hi; exact absurd (Finset.mem_univ i₀) hi

theorem sum_norm_bandProj (π : FinMeasPartition Ω) (f : Ω →₁[μ] E) :
    ∑ i : Fin π.n, ‖bandProj (μ := μ) (π.sets i) (π.meas i) f‖ = ‖f‖ := by
  simp_rw [bandProj_norm_eq_setIntegral, MeasureTheory.L1.norm_eq_integral_norm]
  rw [← MeasureTheory.integral_iUnion_fintype π.meas π.disj (fun _ => (MeasureTheory.L1.integrable_coeFn f).norm.integrableOn),
    π.cover, MeasureTheory.Measure.restrict_univ]

theorem norm_sum_bandProj_eq (π : FinMeasPartition Ω) (F : Fin π.n → (Ω →₁[μ] E)) :
    ‖∑ i : Fin π.n, bandProj (μ := μ) (π.sets i) (π.meas i) (F i)‖ =
      ∑ i : Fin π.n, ‖bandProj (μ := μ) (π.sets i) (π.meas i) (F i)‖ := by
  rw [← π.sum_norm_bandProj (∑ j : Fin π.n, bandProj (μ := μ) (π.sets j) (π.meas j) (F j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [map_sum, Finset.sum_eq_single i]
  · rw [bandProj_comp_bandProj]
    exact bandProj_congr _ _ (Set.inter_self _) _
  · intro j _ hji
    rw [bandProj_comp_bandProj,
      bandProj_congr _ MeasurableSet.empty (Set.disjoint_iff_inter_eq_empty.mp (π.disj hji.symm)),
      bandProj_empty]
  · intro hi; exact absurd (Finset.mem_univ i) hi

end FinMeasPartition

/-- Partition compression `D_π(T) f = ∑_{E ∈ π} P_E (T (P_E f))`. -/
noncomputable def partComp (π : FinMeasPartition Ω) (T : (Ω →₁[μ] E) →L[ℝ] (Ω →₁[μ] E)) :
    (Ω →₁[μ] E) →L[ℝ] (Ω →₁[μ] E) :=
  ∑ i : Fin π.n, (bandProj (μ := μ) (π.sets i) (π.meas i)).comp
    (T.comp (bandProj (μ := μ) (π.sets i) (π.meas i)))

private theorem partComp_apply (π : FinMeasPartition Ω) (T : (Ω →₁[μ] E) →L[ℝ] (Ω →₁[μ] E))
    (f : Ω →₁[μ] E) :
    partComp π T f = ∑ i : Fin π.n, bandProj (μ := μ) (π.sets i) (π.meas i)
      (T (bandProj (μ := μ) (π.sets i) (π.meas i) f)) := by
  simp only [partComp, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]

theorem partComp_add (π : FinMeasPartition Ω) (T₁ T₂ : (Ω →₁[μ] E) →L[ℝ] (Ω →₁[μ] E)) :
    partComp π (T₁ + T₂) = partComp π T₁ + partComp π T₂ := by
  refine ContinuousLinearMap.ext fun f => ?_
  simp only [partComp, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, add_apply, map_add, Finset.sum_add_distrib]

theorem partComp_smul (π : FinMeasPartition Ω) (c : ℝ) (T : (Ω →₁[μ] E) →L[ℝ] (Ω →₁[μ] E)) :
    partComp π (c • T) = c • partComp π T := by
  refine ContinuousLinearMap.ext fun f => ?_
  simp only [partComp, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, smul_apply, map_smul, Finset.smul_sum]

theorem norm_partComp_le (π : FinMeasPartition Ω) (T : (Ω →₁[μ] E) →L[ℝ] (Ω →₁[μ] E)) :
    ‖partComp π T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun f => ?_
  calc ‖partComp π T f‖
      = ‖∑ i : Fin π.n, bandProj (π.sets i) (π.meas i) (T (bandProj (π.sets i) (π.meas i) f))‖ := by
          simp only [partComp, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
    _ ≤ ∑ i : Fin π.n, ‖bandProj (π.sets i) (π.meas i) (T (bandProj (π.sets i) (π.meas i) f))‖ :=
          norm_sum_le _ _
    _ ≤ ∑ i : Fin π.n, ‖T (bandProj (π.sets i) (π.meas i) f)‖ :=
          Finset.sum_le_sum fun i _ => norm_bandProj_le (π.sets i) (π.meas i) _
    _ ≤ ∑ i : Fin π.n, ‖T‖ * ‖bandProj (π.sets i) (π.meas i) f‖ :=
          Finset.sum_le_sum fun i _ => T.le_opNorm _
    _ = ‖T‖ * ∑ i : Fin π.n, ‖bandProj (π.sets i) (π.meas i) f‖ := (Finset.mul_sum _ _ _).symm
    _ = ‖T‖ * ‖f‖ := by rw [π.sum_norm_bandProj]

/-- Positive operator on `L₁(μ, ℝ)`. -/
def IsPosL1Op (P : (Ω →₁[μ] ℝ) →L[ℝ] (Ω →₁[μ] ℝ)) : Prop :=
  ∀ f : Ω →₁[μ] ℝ, (∀ᵐ t ∂μ, 0 ≤ f t) → ∀ᵐ t ∂μ, 0 ≤ P f t

theorem integrable_max {f g : Ω → ℝ}
    (hf : MeasureTheory.Integrable f μ) (hg : MeasureTheory.Integrable g μ) :
    MeasureTheory.Integrable (fun t => max (f t) (g t)) μ := by
  refine (hf.norm.add hg.norm).mono' (hf.aestronglyMeasurable.sup hg.aestronglyMeasurable) ?_
  filter_upwards with t
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rcases max_cases (f t) (g t) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith [abs_nonneg (f t), abs_nonneg (g t)]

theorem integrable_min {f g : Ω → ℝ}
    (hf : MeasureTheory.Integrable f μ) (hg : MeasureTheory.Integrable g μ) :
    MeasureTheory.Integrable (fun t => min (f t) (g t)) μ := by
  refine (hf.norm.add hg.norm).mono' (hf.aestronglyMeasurable.inf hg.aestronglyMeasurable) ?_
  filter_upwards with t
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rcases min_cases (f t) (g t) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith [abs_nonneg (f t), abs_nonneg (g t)]

/-- Pointwise absolute value in `L₁(μ, ℝ)`. -/
noncomputable def absLp (f : Ω →₁[μ] ℝ) : Ω →₁[μ] ℝ :=
  MeasureTheory.MemLp.toLp (fun t => |f t|) (MeasureTheory.Lp.memLp f).norm

theorem absLp_coeFn (f : Ω →₁[μ] ℝ) : (absLp f : Ω → ℝ) =ᵐ[μ] fun t => |f t| :=
  MeasureTheory.MemLp.coeFn_toLp (MeasureTheory.Lp.memLp f).norm

theorem posPartLp_memLp (f : Ω →₁[μ] ℝ) : MeasureTheory.MemLp (fun t => max (f t) 0) 1 μ :=
  MeasureTheory.memLp_one_iff_integrable.mpr
    (integrable_max (MeasureTheory.L1.integrable_coeFn f) (MeasureTheory.integrable_zero _ _ _))

/-- Pointwise positive part in `L₁(μ, ℝ)`. -/
noncomputable def posPartLp (f : Ω →₁[μ] ℝ) : Ω →₁[μ] ℝ :=
  MeasureTheory.MemLp.toLp (fun t => max (f t) 0) (posPartLp_memLp f)

/-- Pointwise negative part in `L₁(μ, ℝ)`. -/
noncomputable def negPartLp (f : Ω →₁[μ] ℝ) : Ω →₁[μ] ℝ := posPartLp (-f)

theorem posPartLp_coeFn (f : Ω →₁[μ] ℝ) : (posPartLp f : Ω → ℝ) =ᵐ[μ] fun t => max (f t) 0 :=
  MeasureTheory.MemLp.coeFn_toLp (posPartLp_memLp f)

theorem negPartLp_coeFn (f : Ω →₁[μ] ℝ) : (negPartLp f : Ω → ℝ) =ᵐ[μ] fun t => max (-f t) 0 := by
  filter_upwards [posPartLp_coeFn (-f), MeasureTheory.Lp.coeFn_neg f] with t h1 h2
  dsimp only [negPartLp]
  rw [h1, h2, Pi.neg_apply]

theorem posPartLp_sub_negPartLp (f : Ω →₁[μ] ℝ) : posPartLp f - negPartLp f = f := by
  rw [MeasureTheory.Lp.ext_iff]
  filter_upwards [MeasureTheory.Lp.coeFn_sub (posPartLp f) (negPartLp f),
    posPartLp_coeFn f, negPartLp_coeFn f] with t hs hp hn
  rw [hs, Pi.sub_apply, hp, hn]
  by_cases h : 0 ≤ f t
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring

theorem integral_eq_norm_of_nonneg {f : Ω →₁[μ] ℝ} (hf : ∀ᵐ t ∂μ, 0 ≤ f t) :
    ∫ t, f t ∂μ = ‖f‖ := by
  rw [MeasureTheory.L1.norm_eq_integral_norm]
  refine MeasureTheory.integral_congr_ae (hf.mono fun t ht => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg ht]

theorem scalarMulL1_memLp (m : Ω → ℝ) (hm : Measurable m) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ t, |m t| ≤ C) (f : Ω →₁[μ] ℝ) :
    MeasureTheory.MemLp (fun t => m t * f t) 1 μ := by
  have _ := hC
  refine MeasureTheory.memLp_one_iff_integrable.mpr ?_
  refine ((MeasureTheory.L1.integrable_coeFn f).norm.const_mul C).mono'
    (hm.aestronglyMeasurable.mul (MeasureTheory.Lp.aestronglyMeasurable f)) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hbd t) (abs_nonneg _)

/-- Bounded measurable multiplication operator `f ↦ m · f` on `L₁(μ, ℝ)`. -/
noncomputable def scalarMulL1 (m : Ω → ℝ) (hm : Measurable m) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ t, |m t| ≤ C) : (Ω →₁[μ] ℝ) →L[ℝ] (Ω →₁[μ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => MeasureTheory.MemLp.toLp (fun t => m t * f t) (scalarMulL1_memLp m hm hC hbd f)
      map_add' := fun f g => by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [MeasureTheory.MemLp.coeFn_toLp (scalarMulL1_memLp m hm hC hbd (f + g)),
          MeasureTheory.Lp.coeFn_add
            (MeasureTheory.MemLp.toLp (fun t => m t * f t) (scalarMulL1_memLp m hm hC hbd f))
            (MeasureTheory.MemLp.toLp (fun t => m t * g t) (scalarMulL1_memLp m hm hC hbd g)),
          MeasureTheory.MemLp.coeFn_toLp (scalarMulL1_memLp m hm hC hbd f),
          MeasureTheory.MemLp.coeFn_toLp (scalarMulL1_memLp m hm hC hbd g),
          MeasureTheory.Lp.coeFn_add f g] with t h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [MeasureTheory.MemLp.coeFn_toLp (scalarMulL1_memLp m hm hC hbd (c • f)),
          MeasureTheory.Lp.coeFn_smul c
            (MeasureTheory.MemLp.toLp (fun t => m t * f t) (scalarMulL1_memLp m hm hC hbd f)),
          MeasureTheory.MemLp.coeFn_toLp (scalarMulL1_memLp m hm hC hbd f),
          MeasureTheory.Lp.coeFn_smul c f] with t h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    C
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [MeasureTheory.L1.norm_eq_integral_norm, MeasureTheory.L1.norm_eq_integral_norm,
        ← MeasureTheory.integral_const_mul]
      have hcongr : ∫ t, ‖MeasureTheory.MemLp.toLp (fun s => m s * f s) (scalarMulL1_memLp m hm hC hbd f) t‖ ∂μ =
          ∫ t, |m t * f t| ∂μ := MeasureTheory.integral_congr_ae <|
        (MeasureTheory.MemLp.coeFn_toLp (scalarMulL1_memLp m hm hC hbd f)).mono fun t ht => by
          dsimp only; rw [ht, Real.norm_eq_abs]
      rw [hcongr]
      refine MeasureTheory.integral_mono
        (((MeasureTheory.L1.integrable_coeFn f).norm.const_mul C).mono'
          (continuous_abs.comp_aestronglyMeasurable
            (hm.aestronglyMeasurable.mul (MeasureTheory.Lp.aestronglyMeasurable f)))
          (Filter.Eventually.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hbd t) (abs_nonneg _)))
        ((MeasureTheory.L1.integrable_coeFn f).norm.const_mul C) fun t => ?_
      rw [abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hbd t) (abs_nonneg _))

theorem scalarMulL1_coeFn (m : Ω → ℝ) (hm : Measurable m) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ t, |m t| ≤ C) (f : Ω →₁[μ] ℝ) :
    (scalarMulL1 (μ := μ) m hm hC hbd f : Ω → ℝ) =ᵐ[μ] fun t => m t * f t :=
  MeasureTheory.MemLp.coeFn_toLp (scalarMulL1_memLp m hm hC hbd f)

theorem ae_finset_sum_L1 {ι : Type*} (s : Finset ι) (F : ι → (Ω →₁[μ] E)) :
    (⇑(∑ i ∈ s, F i) : Ω → E) =ᵐ[μ] fun t => ∑ i ∈ s, (F i : Ω → E) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [MeasureTheory.Lp.coeFn_zero E 1 μ] with t ht
    rw [Finset.sum_empty, Finset.sum_empty, ht, Pi.zero_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [MeasureTheory.Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with t hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]

end L1Helpers

/-! ### Lemmas 4.1 & 4.2: Kantorovich Modulus Decomposition and Partition-Compression Limits -/

section KantorovichLemma

variable {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ]

/-- Lemma 4.1: Every bounded real-linear operator `T` on `L₁(μ, ℝ)` (`μ` finite) decomposes as
`T = T⁺ - T⁻` with positive `T⁺, T⁻`. -/
theorem l1_scalar_operator_pos_decomp (T : (Ω →₁[μ] ℝ) →L[ℝ] (Ω →₁[μ] ℝ)) :
    ∃ Tpos Tneg : (Ω →₁[μ] ℝ) →L[ℝ] (Ω →₁[μ] ℝ),
      T = Tpos - Tneg ∧ IsPosL1Op Tpos ∧ IsPosL1Op Tneg := by
  classical
  let 𝒮 : (Ω →₁[μ] ℝ) → Set (Ω →₁[μ] ℝ) := fun f =>
    {g | ∃ (m : ℕ) (fk : Fin m → Ω →₁[μ] ℝ),
      (∀ k, ∀ᵐ t ∂μ, 0 ≤ fk k t) ∧ ∑ k, fk k = f ∧ g = ∑ k, absLp (T (fk k))}
  have h𝒮_nonneg : ∀ {f g : Ω →₁[μ] ℝ}, g ∈ 𝒮 f → ∀ᵐ t ∂μ, 0 ≤ g t := by
    rintro f g ⟨m, fk, _, _, rfl⟩
    have hsum := ae_finset_sum_L1 (Finset.univ : Finset (Fin m)) (fun k => absLp (T (fk k)))
    have hall : ∀ᵐ t ∂μ, ∀ k : Fin m, (absLp (T (fk k)) : Ω → ℝ) t = |T (fk k) t| :=
      Filter.eventually_all.mpr fun k => absLp_coeFn (T (fk k))
    filter_upwards [hsum, hall] with t ht habs
    rw [ht]
    exact Finset.sum_nonneg fun k _ => by rw [habs k]; exact abs_nonneg _
  have h𝒮_bound : ∀ {f g : Ω →₁[μ] ℝ}, (∀ᵐ t ∂μ, 0 ≤ f t) → g ∈ 𝒮 f →
      ∫ t, g t ∂μ ≤ ‖T‖ * ‖f‖ := by
    rintro f g hf ⟨m, fk, hfk, hsum, rfl⟩
    rw [integral_eq_norm_of_nonneg (h𝒮_nonneg ⟨m, fk, hfk, hsum, rfl⟩)]
    have hnorm_sum : ∑ k : Fin m, ‖fk k‖ = ‖f‖ := by
      rw [← integral_eq_norm_of_nonneg hf, ← hsum]
      have h1 : ∀ k, ‖fk k‖ = ∫ t, fk k t ∂μ := fun k => (integral_eq_norm_of_nonneg (hfk k)).symm
      simp_rw [h1]
      rw [← MeasureTheory.integral_finsetSum _ fun k _ => MeasureTheory.L1.integrable_coeFn (fk k)]
      exact MeasureTheory.integral_congr_ae (ae_finset_sum_L1 Finset.univ fk).symm
    calc ‖∑ k : Fin m, absLp (T (fk k))‖
        ≤ ∑ k : Fin m, ‖absLp (T (fk k))‖ := norm_sum_le _ _
      _ = ∑ k : Fin m, ‖T (fk k)‖ := Finset.sum_congr rfl fun k _ => by
            rw [MeasureTheory.L1.norm_eq_integral_norm, MeasureTheory.L1.norm_eq_integral_norm]
            exact MeasureTheory.integral_congr_ae <| (absLp_coeFn (T (fk k))).mono fun t ht => by
              dsimp only; rw [ht, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
      _ ≤ ∑ k : Fin m, ‖T‖ * ‖fk k‖ := Finset.sum_le_sum fun k _ => T.le_opNorm _
      _ = ‖T‖ * ∑ k : Fin m, ‖fk k‖ := (Finset.mul_sum _ _ _).symm
      _ = ‖T‖ * ‖f‖ := by rw [hnorm_sum]
  have h𝒮_dir : ∀ {f g₁ g₂ : Ω →₁[μ] ℝ}, (∀ᵐ t ∂μ, 0 ≤ f t) → g₁ ∈ 𝒮 f → g₂ ∈ 𝒮 f →
      ∃ w ∈ 𝒮 f, (∀ᵐ t ∂μ, g₁ t ≤ w t) ∧ (∀ᵐ t ∂μ, g₂ t ≤ w t) := by
    rintro f g₁ g₂ hf ⟨m₁, fk, hfk, hsum1, rfl⟩ ⟨m₂, gj, hgj, hsum2, rfl⟩
    have hmem_h : ∀ (k : Fin m₁) (j : Fin m₂),
        MeasureTheory.MemLp (fun t => if f t = 0 then 0 else fk k t * gj j t / f t) 1 μ := by
      intro k j
      refine MeasureTheory.memLp_one_iff_integrable.mpr ?_
      have hae_gj : ∀ᵐ t ∂μ, gj j t ≤ f t := by
        filter_upwards [ae_finset_sum_L1 Finset.univ gj, Filter.eventually_all.mpr hgj,
          show (⇑(∑ i : Fin m₂, gj i) : Ω → ℝ) =ᵐ[μ] f from by rw [hsum2]] with t hs hnn hfeq
        rw [← hfeq, hs]
        exact Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ j)
      have hmeas : MeasureTheory.AEStronglyMeasurable
          (fun t => if f t = 0 then 0 else fk k t * gj j t / f t) μ := by
        have h1 : MeasureTheory.AEStronglyMeasurable (fun t => fk k t * gj j t / f t) μ :=
          (((MeasureTheory.Lp.aestronglyMeasurable (fk k)).aemeasurable.mul
            (MeasureTheory.Lp.aestronglyMeasurable (gj j)).aemeasurable).div
            (MeasureTheory.Lp.aestronglyMeasurable f).aemeasurable).aestronglyMeasurable
        exact h1.congr (Filter.Eventually.of_forall fun t => by by_cases h : f t = 0 <;> simp [h])
      refine (MeasureTheory.L1.integrable_coeFn (fk k)).norm.mono' hmeas ?_
      filter_upwards [hf, hfk k, hgj j, hae_gj] with t hft hfkt hgjt hgjle
      by_cases h0 : f t = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, Real.norm_eq_abs]
        have hfpos : 0 < f t := lt_of_le_of_ne hft (Ne.symm h0)
        rw [abs_of_nonneg (div_nonneg (mul_nonneg hfkt hgjt) hfpos.le), abs_of_nonneg hfkt,
          div_le_iff₀ hfpos]
        exact mul_le_mul_of_nonneg_left hgjle hfkt
    let hpair : Fin m₁ → Fin m₂ → (Ω →₁[μ] ℝ) := fun k j =>
      MeasureTheory.MemLp.toLp (fun t => if f t = 0 then 0 else fk k t * gj j t / f t) (hmem_h k j)
    have hh_nonneg : ∀ k j, ∀ᵐ t ∂μ, 0 ≤ hpair k j t := fun k j => by
      filter_upwards [MeasureTheory.MemLp.coeFn_toLp (hmem_h k j), hf, hfk k, hgj j] with t ht hft hfkt hgjt
      rw [ht]; split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg hfkt hgjt) hft
    have hsum_j : ∀ k : Fin m₁, ∑ j : Fin m₂, hpair k j = fk k := fun k => by
      rw [MeasureTheory.Lp.ext_iff]
      filter_upwards [ae_finset_sum_L1 Finset.univ (hpair k),
        Filter.eventually_all.mpr (fun j => MeasureTheory.MemLp.coeFn_toLp (hmem_h k j)),
        ae_finset_sum_L1 Finset.univ gj, show (⇑(∑ j, gj j) : Ω → ℝ) =ᵐ[μ] f from by rw [hsum2],
        ae_finset_sum_L1 Finset.univ fk, Filter.eventually_all.mpr hfk,
        show (⇑(∑ i, fk i) : Ω → ℝ) =ᵐ[μ] f from by rw [hsum1]] with t hs hcoe hgj_sum hfeq2 hfk_sum hfk_nn hfeq1
      rw [hs]
      dsimp only [hpair]
      simp_rw [hcoe]
      by_cases h0 : f t = 0
      · simp only [h0, ↓reduceIte, Finset.sum_const_zero]
        have hle : fk k t ≤ 0 := by
          rw [← h0, ← hfeq1, hfk_sum]
          exact Finset.single_le_sum (fun i _ => hfk_nn i) (Finset.mem_univ k)
        linarith [hfk_nn k]
      · simp only [h0, ↓reduceIte]
        rw [← Finset.sum_div, ← Finset.mul_sum, ← hgj_sum, hfeq2, mul_div_cancel_right₀ _ h0]
    have hsum_k : ∀ j : Fin m₂, ∑ k : Fin m₁, hpair k j = gj j := fun j => by
      rw [MeasureTheory.Lp.ext_iff]
      filter_upwards [ae_finset_sum_L1 Finset.univ (fun k => hpair k j),
        Filter.eventually_all.mpr (fun k => MeasureTheory.MemLp.coeFn_toLp (hmem_h k j)),
        ae_finset_sum_L1 Finset.univ fk, show (⇑(∑ k, fk k) : Ω → ℝ) =ᵐ[μ] f from by rw [hsum1],
        ae_finset_sum_L1 Finset.univ gj, Filter.eventually_all.mpr hgj,
        show (⇑(∑ i, gj i) : Ω → ℝ) =ᵐ[μ] f from by rw [hsum2]] with t hs hcoe hfk_sum hfeq1 hgj_sum hgj_nn hfeq2
      rw [hs]
      dsimp only [hpair]
      simp_rw [hcoe]
      by_cases h0 : f t = 0
      · simp only [h0, ↓reduceIte, Finset.sum_const_zero]
        have hle : gj j t ≤ 0 := by
          rw [← h0, ← hfeq2, hgj_sum]
          exact Finset.single_le_sum (fun i _ => hgj_nn i) (Finset.mem_univ j)
        linarith [hgj_nn j]
      · simp only [h0, ↓reduceIte]
        rw [← Finset.sum_div, ← Finset.sum_mul, ← hfk_sum, hfeq1, mul_comm, mul_div_cancel_right₀ _ h0]
    let hflat : Fin (m₁ * m₂) → (Ω →₁[μ] ℝ) := fun p =>
      hpair (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
    have hflat_sum : ∑ p : Fin (m₁ * m₂), hflat p = f := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      dsimp only [hflat]
      simp only [Equiv.symm_apply_apply]
      simp_rw [hsum_j]
      exact hsum1
    let w : Ω →₁[μ] ℝ := ∑ p : Fin (m₁ * m₂), absLp (T (hflat p))
    refine ⟨w, ⟨m₁ * m₂, hflat, fun p => hh_nonneg _ _, hflat_sum, rfl⟩, ?_, ?_⟩
    · have hw_eq : w = ∑ k : Fin m₁, ∑ j : Fin m₂, absLp (T (hpair k j)) := by
        dsimp only [w]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        dsimp only [hflat]
        simp only [Equiv.symm_apply_apply]
      rw [hw_eq]
      have h1 := ae_finset_sum_L1 Finset.univ (fun k => absLp (T (fk k)))
      have h2 := ae_finset_sum_L1 Finset.univ (fun k => ∑ j : Fin m₂, absLp (T (hpair k j)))
      have h3 : ∀ᵐ t ∂μ, ∀ k, (⇑(∑ j : Fin m₂, absLp (T (hpair k j))) : Ω → ℝ) t =
          ∑ j : Fin m₂, |T (hpair k j) t| := Filter.eventually_all.mpr fun k => by
        filter_upwards [ae_finset_sum_L1 Finset.univ (fun j => absLp (T (hpair k j))),
          Filter.eventually_all.mpr fun j => absLp_coeFn (T (hpair k j))] with t hs ha
        rw [hs]; exact Finset.sum_congr rfl fun j _ => ha j
      have h4 : ∀ᵐ t ∂μ, ∀ k, (absLp (T (fk k)) : Ω → ℝ) t = |∑ j : Fin m₂, T (hpair k j) t| :=
        Filter.eventually_all.mpr fun k => by
          have hTk : T (fk k) = ∑ j : Fin m₂, T (hpair k j) := by rw [← hsum_j k, map_sum]
          filter_upwards [absLp_coeFn (T (fk k)),
            show (T (fk k) : Ω → ℝ) =ᵐ[μ] (⇑(∑ j, T (hpair k j)) : Ω → ℝ) from by rw [hTk],
            ae_finset_sum_L1 Finset.univ (fun j => T (hpair k j))] with t ha htk hs
          rw [ha, htk, hs]
      filter_upwards [h1, h2, h3, h4] with t ht1 ht2 ht3 ht4
      rw [ht1, ht2]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [ht3 k, ht4 k]
      exact Finset.abs_sum_le_sum_abs _ _
    · have hw_eq : w = ∑ j : Fin m₂, ∑ k : Fin m₁, absLp (T (hpair k j)) := by
        dsimp only [w]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type_right]
        dsimp only [hflat]
        simp only [Equiv.symm_apply_apply]
      rw [hw_eq]
      have h1 := ae_finset_sum_L1 Finset.univ (fun j => absLp (T (gj j)))
      have h2 := ae_finset_sum_L1 Finset.univ (fun j => ∑ k : Fin m₁, absLp (T (hpair k j)))
      have h3 : ∀ᵐ t ∂μ, ∀ j, (⇑(∑ k : Fin m₁, absLp (T (hpair k j))) : Ω → ℝ) t =
          ∑ k : Fin m₁, |T (hpair k j) t| := Filter.eventually_all.mpr fun j => by
        filter_upwards [ae_finset_sum_L1 Finset.univ (fun k => absLp (T (hpair k j))),
          Filter.eventually_all.mpr fun k => absLp_coeFn (T (hpair k j))] with t hs ha
        rw [hs]; exact Finset.sum_congr rfl fun k _ => ha k
      have h4 : ∀ᵐ t ∂μ, ∀ j, (absLp (T (gj j)) : Ω → ℝ) t = |∑ k : Fin m₁, T (hpair k j) t| :=
        Filter.eventually_all.mpr fun j => by
          have hTj : T (gj j) = ∑ k : Fin m₁, T (hpair k j) := by rw [← hsum_k j, map_sum]
          filter_upwards [absLp_coeFn (T (gj j)),
            show (T (gj j) : Ω → ℝ) =ᵐ[μ] (⇑(∑ k, T (hpair k j)) : Ω → ℝ) from by rw [hTj],
            ae_finset_sum_L1 Finset.univ (fun k => T (hpair k j))] with t ha htj hs
          rw [ha, htj, hs]
      filter_upwards [h1, h2, h3, h4] with t ht1 ht2 ht3 ht4
      rw [ht1, ht2]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [ht3 j, ht4 j]
      exact Finset.abs_sum_le_sum_abs _ _
  -- Existence of least upper bound `|T|(f)` for every `f ≥ 0` a.e.
  have hlub_ex : ∀ (f : Ω →₁[μ] ℝ), (∀ᵐ t ∂μ, 0 ≤ f t) →
      ∃ L : Ω →₁[μ] ℝ, (∀ᵐ t ∂μ, 0 ≤ L t) ∧ ‖L‖ ≤ ‖T‖ * ‖f‖ ∧
        (∀ g ∈ 𝒮 f, ∀ᵐ t ∂μ, g t ≤ L t) ∧
        (∀ u : Ω →₁[μ] ℝ, (∀ g ∈ 𝒮 f, ∀ᵐ t ∂μ, g t ≤ u t) → ∀ᵐ t ∂μ, L t ≤ u t) := by
    intro f hf
    have h0mem : absLp (T f) ∈ 𝒮 f := ⟨1, fun _ => f, fun _ => hf, by simp, by simp⟩
    let ints : Set ℝ := (fun g : Ω →₁[μ] ℝ => ∫ t, g t ∂μ) '' 𝒮 f
    have hints_ne : ints.Nonempty := ⟨_, absLp (T f), h0mem, rfl⟩
    have hints_bdd : BddAbove ints := ⟨‖T‖ * ‖f‖, by rintro _ ⟨g, hg, rfl⟩; exact h𝒮_bound hf hg⟩
    set s := sSup ints
    have hs_ge : ∀ g ∈ 𝒮 f, ∫ t, g t ∂μ ≤ s := fun g hg => le_csSup hints_bdd ⟨g, hg, rfl⟩
    have hstep_seq : ∀ (n : ℕ) (prev : Ω →₁[μ] ℝ), prev ∈ 𝒮 f →
        ∃ next ∈ 𝒮 f, (∀ᵐ t ∂μ, prev t ≤ next t) ∧ s - 1 / ((n : ℝ) + 1) < ∫ t, next t ∂μ := by
      intro n prev hprev
      obtain ⟨_, ⟨h, hh, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hints_ne (show s - 1 / ((n : ℝ) + 1) < s by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
      obtain ⟨w, hw, hpw, hhw⟩ := h𝒮_dir hf hprev hh
      refine ⟨w, hw, hpw, lt_of_lt_of_le hgt ?_⟩
      exact MeasureTheory.integral_mono_ae (MeasureTheory.L1.integrable_coeFn h) (MeasureTheory.L1.integrable_coeFn w) hhw
    let seq : ℕ → {g : Ω →₁[μ] ℝ // g ∈ 𝒮 f} :=
      Nat.rec ⟨absLp (T f), h0mem⟩ fun n prev =>
        ⟨Classical.choose (hstep_seq n prev.1 prev.2),
         (Classical.choose_spec (hstep_seq n prev.1 prev.2)).1⟩
    have hseq_mono : ∀ n : ℕ, ∀ᵐ t ∂μ, (seq n).1 t ≤ (seq (n + 1)).1 t := fun n =>
      (Classical.choose_spec (hstep_seq n (seq n).1 (seq n).2)).2.1
    have hseq_int : ∀ n : ℕ, s - 1 / ((n : ℝ) + 1) < ∫ t, (seq (n + 1)).1 t ∂μ := fun n =>
      (Classical.choose_spec (hstep_seq n (seq n).1 (seq n).2)).2.2
    have hseq_nn : ∀ n : ℕ, ∀ᵐ t ∂μ, 0 ≤ (seq n).1 t := fun n => h𝒮_nonneg (seq n).2
    let F : ℕ → Ω → ℝ≥0∞ := fun n t => ENNReal.ofReal ((seq n).1 t)
    let Flim : Ω → ℝ≥0∞ := fun t => ⨆ n : ℕ, F n t
    have hF_meas : ∀ n, AEMeasurable (F n) μ := fun n =>
      (MeasureTheory.Lp.aestronglyMeasurable (seq n).1).aemeasurable.ennreal_ofReal
    have hF_mono : ∀ᵐ t ∂μ, Monotone (fun n => F n t) := by
      filter_upwards [MeasureTheory.ae_all_iff.mpr hseq_mono] with t ht
      exact monotone_nat_of_le_succ fun n => ENNReal.ofReal_le_ofReal (ht n)
    have hlint_eq : ∫⁻ t, Flim t ∂μ = ⨆ n : ℕ, ∫⁻ t, F n t ∂μ :=
      MeasureTheory.lintegral_iSup' hF_meas hF_mono
    have hlint_le : ∫⁻ t, Flim t ∂μ ≤ ENNReal.ofReal s := by
      rw [hlint_eq]
      refine iSup_le fun n => ?_
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (MeasureTheory.L1.integrable_coeFn _) (hseq_nn n)]
      exact ENNReal.ofReal_le_ofReal (hs_ge _ (seq n).2)
    have hFlim_lt_top : ∀ᵐ t ∂μ, Flim t < ∞ :=
      MeasureTheory.ae_lt_top' (AEMeasurable.iSup hF_meas)
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint_le)
    let Lfun : Ω → ℝ := fun t => (Flim t).toReal
    have hL_int : MeasureTheory.Integrable Lfun μ := by
      refine ⟨(AEMeasurable.iSup hF_meas).ennreal_toReal.aestronglyMeasurable, ?_⟩
      rw [MeasureTheory.HasFiniteIntegral]
      have hle : ∫⁻ t, ‖Lfun t‖ₑ ∂μ ≤ ∫⁻ t, Flim t ∂μ :=
        MeasureTheory.lintegral_mono fun t => by
          dsimp only [Lfun]; rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_toReal_le
      exact lt_of_le_of_lt hle (lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top)
    let L : Ω →₁[μ] ℝ := (MeasureTheory.memLp_one_iff_integrable.mpr hL_int).toLp Lfun
    have hL_coe : (L : Ω → ℝ) =ᵐ[μ] Lfun := MeasureTheory.MemLp.coeFn_toLp _
    have hL_nn : ∀ᵐ t ∂μ, 0 ≤ L t := hL_coe.mono fun t ht => by rw [ht]; exact ENNReal.toReal_nonneg
    have hseq_le_L : ∀ n : ℕ, ∀ᵐ t ∂μ, (seq n).1 t ≤ L t := fun n => by
      filter_upwards [hL_coe, hFlim_lt_top, hseq_nn n] with t hlt hfin hnn
      rw [hlt]
      have h1 : ENNReal.ofReal ((seq n).1 t) ≤ Flim t := le_iSup (fun m => F m t) n
      have h2 := ENNReal.toReal_mono hfin.ne h1
      rwa [ENNReal.toReal_ofReal hnn] at h2
    have hL_int_eq : ∫ t, L t ∂μ = s := by
      have hle : ∫ t, L t ∂μ ≤ s := by
        have h1 : ∫⁻ t, ENNReal.ofReal (L t) ∂μ ≤ ENNReal.ofReal s := by
          calc ∫⁻ t, ENNReal.ofReal (L t) ∂μ = ∫⁻ t, Flim t ∂μ :=
                MeasureTheory.lintegral_congr_ae <| by
                  filter_upwards [hL_coe, hFlim_lt_top] with t hlt hfin
                  rw [hlt]; exact ENNReal.ofReal_toReal hfin.ne
            _ ≤ ENNReal.ofReal s := hlint_le
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (MeasureTheory.L1.integrable_coeFn L) hL_nn] at h1
        have hs0 : 0 ≤ s := (MeasureTheory.integral_nonneg_of_ae (h𝒮_nonneg h0mem)).trans (hs_ge _ h0mem)
        exact (ENNReal.ofReal_le_ofReal_iff hs0).mp h1
      refine le_antisymm hle ?_
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have h1 := hseq_int n
      have h2 : ∫ t, (seq (n + 1)).1 t ∂μ ≤ ∫ t, L t ∂μ :=
        MeasureTheory.integral_mono_ae (MeasureTheory.L1.integrable_coeFn _) (MeasureTheory.L1.integrable_coeFn L)
          (hseq_le_L (n + 1))
      linarith
    have hL_norm_le : ‖L‖ ≤ ‖T‖ * ‖f‖ := by
      rw [← integral_eq_norm_of_nonneg hL_nn, hL_int_eq]
      exact csSup_le hints_ne (by rintro _ ⟨g, hg, rfl⟩; exact h𝒮_bound hf hg)
    have hL_ub : ∀ g ∈ 𝒮 f, ∀ᵐ t ∂μ, g t ≤ L t := by
      intro g hg
      have hmax_le : ∀ n, ∫ t, max ((seq n).1 t) (g t) ∂μ ≤ s := fun n => by
        obtain ⟨w, hw, hsw, hgw⟩ := h𝒮_dir hf (seq n).2 hg
        refine (MeasureTheory.integral_mono_ae
          (integrable_max (MeasureTheory.L1.integrable_coeFn _) (MeasureTheory.L1.integrable_coeFn g))
          (MeasureTheory.L1.integrable_coeFn w) ?_).trans (hs_ge w hw)
        filter_upwards [hsw, hgw] with t h1 h2; exact max_le h1 h2
      have hlim_max : ∀ᵐ t ∂μ, Filter.Tendsto (fun n => max ((seq n).1 t) (g t)) Filter.atTop (nhds (max (L t) (g t))) := by
        filter_upwards [hL_coe, hFlim_lt_top, MeasureTheory.ae_all_iff.mpr hseq_nn, hF_mono] with t hlt hfin hnn hmono
        have hconv : Filter.Tendsto (fun n => (seq n).1 t) Filter.atTop (nhds (L t)) := by
          rw [hlt]
          have h1 : Filter.Tendsto (fun n => F n t) Filter.atTop (nhds (Flim t)) :=
            tendsto_atTop_iSup hmono
          have h2 := (ENNReal.continuousAt_toReal hfin.ne).tendsto.comp h1
          exact h2.congr fun n => ENNReal.toReal_ofReal (hnn n)
        exact hconv.max tendsto_const_nhds
      have htend_int := MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun t => |L t| + |g t|)
        (fun n => (MeasureTheory.Lp.aestronglyMeasurable _).sup (MeasureTheory.Lp.aestronglyMeasurable g))
        ((MeasureTheory.L1.integrable_coeFn L).abs.add (MeasureTheory.L1.integrable_coeFn g).abs)
        (fun n => by
          filter_upwards [hseq_nn n, hseq_le_L n, h𝒮_nonneg hg] with t h1 h2 h3
          rw [Real.norm_eq_abs, Pi.sup_apply]
          change |max ((seq n).1 t) (g t)| ≤ |L t| + |g t|
          rw [abs_of_nonneg (le_max_of_le_left h1), abs_of_nonneg (h1.trans h2), abs_of_nonneg h3]
          exact max_le (by linarith) (by linarith))
        hlim_max
      have hint_max_le : ∫ t, max (L t) (g t) ∂μ ≤ s :=
        le_of_tendsto htend_int (Filter.Eventually.of_forall hmax_le)
      have hdiff_zero : ∫ t, (max (L t) (g t) - L t) ∂μ = 0 := by
        have hnn : 0 ≤ᵐ[μ] fun t => max (L t) (g t) - L t :=
          Filter.Eventually.of_forall fun t => sub_nonneg.mpr (le_max_left _ _)
        have hge : 0 ≤ ∫ t, (max (L t) (g t) - L t) ∂μ := MeasureTheory.integral_nonneg_of_ae hnn
        rw [MeasureTheory.integral_sub
          (integrable_max (MeasureTheory.L1.integrable_coeFn L) (MeasureTheory.L1.integrable_coeFn g))
          (MeasureTheory.L1.integrable_coeFn L), hL_int_eq] at hge ⊢
        linarith
      have hae0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun t => sub_nonneg.mpr (le_max_left (L t) (g t)))
        ((integrable_max (MeasureTheory.L1.integrable_coeFn L) (MeasureTheory.L1.integrable_coeFn g)).sub
          (MeasureTheory.L1.integrable_coeFn L))).mp hdiff_zero
      filter_upwards [hae0] with t ht
      have hmax : max (L t) (g t) = L t := sub_eq_zero.mp ht
      exact (le_max_right (L t) (g t)).trans_eq hmax
    have hL_least : ∀ u : Ω →₁[μ] ℝ, (∀ g ∈ 𝒮 f, ∀ᵐ t ∂μ, g t ≤ u t) → ∀ᵐ t ∂μ, L t ≤ u t := by
      intro u hu
      have hall : ∀ᵐ t ∂μ, ∀ n, (seq n).1 t ≤ u t :=
        MeasureTheory.ae_all_iff.mpr fun n => hu (seq n).1 (seq n).2
      filter_upwards [hL_coe, hFlim_lt_top, MeasureTheory.ae_all_iff.mpr hseq_nn, hF_mono, hall] with t hlt hfin hnn hmono hle
      have hconv : Filter.Tendsto (fun n => (seq n).1 t) Filter.atTop (nhds (L t)) := by
        rw [hlt]
        have h1 : Filter.Tendsto (fun n => F n t) Filter.atTop (nhds (Flim t)) := tendsto_atTop_iSup hmono
        exact ((ENNReal.continuousAt_toReal hfin.ne).tendsto.comp h1).congr fun n => ENNReal.toReal_ofReal (hnn n)
      exact le_of_tendsto hconv (Filter.Eventually.of_forall hle)
    exact ⟨L, hL_nn, hL_norm_le, hL_ub, hL_least⟩
  let absOpPos : ∀ f : Ω →₁[μ] ℝ, (∀ᵐ t ∂μ, 0 ≤ f t) → (Ω →₁[μ] ℝ) :=
    fun f hf => Classical.choose (hlub_ex f hf)
  have habs_congr : ∀ {f g : Ω →₁[μ] ℝ} (hf : ∀ᵐ t ∂μ, 0 ≤ f t) (hg : ∀ᵐ t ∂μ, 0 ≤ g t),
      f = g → absOpPos f hf = absOpPos g hg := by
    rintro f g hf hg rfl; rfl
  have habs_spec : ∀ f hf, (∀ᵐ t ∂μ, 0 ≤ absOpPos f hf t) ∧ ‖absOpPos f hf‖ ≤ ‖T‖ * ‖f‖ ∧
      (∀ g ∈ 𝒮 f, ∀ᵐ t ∂μ, g t ≤ absOpPos f hf t) ∧
      (∀ u : Ω →₁[μ] ℝ, (∀ g ∈ 𝒮 f, ∀ᵐ t ∂μ, g t ≤ u t) → ∀ᵐ t ∂μ, absOpPos f hf t ≤ u t) :=
    fun f hf => Classical.choose_spec (hlub_ex f hf)
  have habs_smul : ∀ {c : ℝ} (hc : 0 ≤ c) (f : Ω →₁[μ] ℝ) (hf : ∀ᵐ t ∂μ, 0 ≤ f t),
      absOpPos (c • f) (by filter_upwards [MeasureTheory.Lp.coeFn_smul c f, hf] with t h1 h2; rw [h1, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hc h2) =
        c • absOpPos f hf := by
    intro c hc f hf
    have hcf : ∀ᵐ t ∂μ, 0 ≤ (c • f : Ω →₁[μ] ℝ) t := by
      filter_upwards [MeasureTheory.Lp.coeFn_smul c f, hf] with t h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hc h2
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · rw [zero_smul ℝ (absOpPos f hf)]
      have h0 : ‖absOpPos ((0 : ℝ) • f) hcf‖ ≤ 0 :=
        (habs_spec ((0 : ℝ) • f) hcf).2.1.trans_eq (by rw [zero_smul ℝ f, norm_zero, mul_zero])
      exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
    · rw [MeasureTheory.Lp.ext_iff]
      have h1 : ∀ᵐ t ∂μ, absOpPos (c • f) hcf t ≤ (c • absOpPos f hf : Ω →₁[μ] ℝ) t := by
        refine (habs_spec (c • f) hcf).2.2.2 (c • absOpPos f hf) ?_
        rintro _ ⟨m, fk, hfk, hsum, rfl⟩
        have hscaled : ∑ k, absLp (T (c⁻¹ • fk k)) ∈ 𝒮 f := by
          refine ⟨m, fun k => c⁻¹ • fk k, fun k => ?_, ?_, rfl⟩
          · filter_upwards [MeasureTheory.Lp.coeFn_smul c⁻¹ (fk k), hfk k] with t ht hnn
            rw [ht, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (inv_nonneg.mpr hc) hnn
          · rw [← Finset.smul_sum, hsum, inv_smul_smul₀ hcpos.ne']
        have hle := (habs_spec f hf).2.2.1 _ hscaled
        filter_upwards [hle, MeasureTheory.Lp.coeFn_smul c (absOpPos f hf),
          ae_finset_sum_L1 Finset.univ (fun k => absLp (T (fk k))),
          ae_finset_sum_L1 Finset.univ (fun k => absLp (T (c⁻¹ • fk k))),
          Filter.eventually_all.mpr (fun k => absLp_coeFn (T (fk k))),
          Filter.eventually_all.mpr (fun k => absLp_coeFn (T (c⁻¹ • fk k))),
          Filter.eventually_all.mpr (fun k => show (T (c⁻¹ • fk k) : Ω → ℝ) =ᵐ[μ] fun t => c⁻¹ * T (fk k) t from by
            rw [map_smul]; filter_upwards [MeasureTheory.Lp.coeFn_smul c⁻¹ (T (fk k))] with t ht; simpa using ht)] with t hle' hsm hs1 hs2 ha1 ha2 hsc
        rw [hs1, hsm, Pi.smul_apply, smul_eq_mul]
        rw [hs2] at hle'
        have hsum_eq : ∑ k : Fin m, (absLp (T (c⁻¹ • fk k)) : Ω → ℝ) t =
            c⁻¹ * ∑ k : Fin m, (absLp (T (fk k)) : Ω → ℝ) t := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [ha2 k, hsc k, abs_mul, abs_of_pos (inv_pos.mpr hcpos), ha1 k]
        rw [hsum_eq] at hle'
        exact (inv_mul_le_iff₀ hcpos).mp hle'
      have h2 : ∀ᵐ t ∂μ, (c • absOpPos f hf : Ω →₁[μ] ℝ) t ≤ absOpPos (c • f) hcf t := by
        have hle' : ∀ᵐ t ∂μ, absOpPos f hf t ≤ (c⁻¹ • absOpPos (c • f) hcf : Ω →₁[μ] ℝ) t := by
          refine (habs_spec f hf).2.2.2 (c⁻¹ • absOpPos (c • f) hcf) ?_
          rintro _ ⟨m, fk, hfk, hsum, rfl⟩
          have hscaled : ∑ k, absLp (T (c • fk k)) ∈ 𝒮 (c • f) := by
            refine ⟨m, fun k => c • fk k, fun k => ?_, ?_, rfl⟩
            · filter_upwards [MeasureTheory.Lp.coeFn_smul c (fk k), hfk k] with t ht hnn
              rw [ht, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hc hnn
            · rw [← Finset.smul_sum, hsum]
          have hle := (habs_spec (c • f) hcf).2.2.1 _ hscaled
          filter_upwards [hle, MeasureTheory.Lp.coeFn_smul c⁻¹ (absOpPos (c • f) hcf),
            ae_finset_sum_L1 Finset.univ (fun k => absLp (T (fk k))),
            ae_finset_sum_L1 Finset.univ (fun k => absLp (T (c • fk k))),
            Filter.eventually_all.mpr (fun k => absLp_coeFn (T (fk k))),
            Filter.eventually_all.mpr (fun k => absLp_coeFn (T (c • fk k))),
            Filter.eventually_all.mpr (fun k => show (T (c • fk k) : Ω → ℝ) =ᵐ[μ] fun t => c * T (fk k) t from by
              rw [map_smul]; filter_upwards [MeasureTheory.Lp.coeFn_smul c (T (fk k))] with t ht; simpa using ht)] with t hle'' hsm hs1 hs2 ha1 ha2 hsc
          rw [hs1, hsm, Pi.smul_apply, smul_eq_mul]
          rw [hs2] at hle''
          have hsum_eq : ∑ k : Fin m, (absLp (T (c • fk k)) : Ω → ℝ) t =
              c * ∑ k : Fin m, (absLp (T (fk k)) : Ω → ℝ) t := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [ha2 k, hsc k, abs_mul, abs_of_pos hcpos, ha1 k]
          rw [hsum_eq] at hle''
          exact (le_inv_mul_iff₀ hcpos).mpr hle''
        filter_upwards [hle', MeasureTheory.Lp.coeFn_smul c (absOpPos f hf),
          MeasureTheory.Lp.coeFn_smul c⁻¹ (absOpPos (c • f) hcf)] with t hle'' h1' h2'
        rw [h1', Pi.smul_apply, smul_eq_mul]
        rw [h2', Pi.smul_apply, smul_eq_mul] at hle''
        exact (le_inv_mul_iff₀ hcpos).mp hle''
      filter_upwards [h1, h2] with t ht1 ht2; exact le_antisymm ht1 ht2
  have habs_add : ∀ (f₁ f₂ : Ω →₁[μ] ℝ) (hf₁ : ∀ᵐ t ∂μ, 0 ≤ f₁ t) (hf₂ : ∀ᵐ t ∂μ, 0 ≤ f₂ t),
      absOpPos (f₁ + f₂) (by filter_upwards [MeasureTheory.Lp.coeFn_add f₁ f₂, hf₁, hf₂] with t ha h1 h2; rw [ha, Pi.add_apply]; exact add_nonneg h1 h2) =
        absOpPos f₁ hf₁ + absOpPos f₂ hf₂ := by
    intro f₁ f₂ hf₁ hf₂
    have hf12 : ∀ᵐ t ∂μ, 0 ≤ (f₁ + f₂ : Ω →₁[μ] ℝ) t := by
      filter_upwards [MeasureTheory.Lp.coeFn_add f₁ f₂, hf₁, hf₂] with t ha h1 h2
      rw [ha, Pi.add_apply]; exact add_nonneg h1 h2
    rw [MeasureTheory.Lp.ext_iff]
    have hle1 : ∀ᵐ t ∂μ, absOpPos (f₁ + f₂) hf12 t ≤ (absOpPos f₁ hf₁ + absOpPos f₂ hf₂ : Ω →₁[μ] ℝ) t := by
      refine (habs_spec (f₁ + f₂) hf12).2.2.2 (absOpPos f₁ hf₁ + absOpPos f₂ hf₂) ?_
      rintro _ ⟨m, hk, hhk, hsum, rfl⟩
      have hmem1 : ∀ k : Fin m, MeasureTheory.MemLp
          (fun t => if (f₁ + f₂ : Ω →₁[μ] ℝ) t = 0 then 0 else f₁ t * hk k t / (f₁ + f₂ : Ω →₁[μ] ℝ) t) 1 μ := by
        intro k
        refine MeasureTheory.memLp_one_iff_integrable.mpr ?_
        have hmeas : MeasureTheory.AEStronglyMeasurable
            (fun t => if (f₁ + f₂ : Ω →₁[μ] ℝ) t = 0 then 0 else f₁ t * hk k t / (f₁ + f₂ : Ω →₁[μ] ℝ) t) μ :=
          ((((MeasureTheory.Lp.aestronglyMeasurable f₁).aemeasurable.mul
            (MeasureTheory.Lp.aestronglyMeasurable (hk k)).aemeasurable).div
            (MeasureTheory.Lp.aestronglyMeasurable (f₁ + f₂)).aemeasurable).aestronglyMeasurable).congr
            (Filter.Eventually.of_forall fun t => by
              by_cases h : (f₁ + f₂ : Ω →₁[μ] ℝ) t = 0
              · simp only [Pi.div_apply, Pi.mul_apply, h, ↓reduceIte, div_zero]
              · simp only [Pi.div_apply, Pi.mul_apply, h, ↓reduceIte])
        refine (MeasureTheory.L1.integrable_coeFn (hk k)).norm.mono' hmeas ?_
        filter_upwards [hf₁, hf₂, hhk k, MeasureTheory.Lp.coeFn_add f₁ f₂] with t h1 h2 hkt hadd
        by_cases h0 : (f₁ + f₂ : Ω →₁[μ] ℝ) t = 0
        · simp only [h0, ↓reduceIte, norm_zero, norm_nonneg]
        · simp only [h0, ↓reduceIte, Real.norm_eq_abs]
          have hpos : 0 < (f₁ + f₂ : Ω →₁[μ] ℝ) t := lt_of_le_of_ne (by rw [hadd]; exact add_nonneg h1 h2) (Ne.symm h0)
          rw [abs_of_nonneg (div_nonneg (mul_nonneg h1 hkt) hpos.le), abs_of_nonneg hkt, div_le_iff₀ hpos]
          rw [hadd, Pi.add_apply]; nlinarith
      have hmem2 : ∀ k : Fin m, MeasureTheory.MemLp
          (fun t => if (f₁ + f₂ : Ω →₁[μ] ℝ) t = 0 then 0 else f₂ t * hk k t / (f₁ + f₂ : Ω →₁[μ] ℝ) t) 1 μ := by
        intro k
        refine MeasureTheory.memLp_one_iff_integrable.mpr ?_
        have hmeas : MeasureTheory.AEStronglyMeasurable
            (fun t => if (f₁ + f₂ : Ω →₁[μ] ℝ) t = 0 then 0 else f₂ t * hk k t / (f₁ + f₂ : Ω →₁[μ] ℝ) t) μ :=
          ((((MeasureTheory.Lp.aestronglyMeasurable f₂).aemeasurable.mul
            (MeasureTheory.Lp.aestronglyMeasurable (hk k)).aemeasurable).div
            (MeasureTheory.Lp.aestronglyMeasurable (f₁ + f₂)).aemeasurable).aestronglyMeasurable).congr
            (Filter.Eventually.of_forall fun t => by
              by_cases h : (f₁ + f₂ : Ω →₁[μ] ℝ) t = 0
              · simp only [Pi.div_apply, Pi.mul_apply, h, ↓reduceIte, div_zero]
              · simp only [Pi.div_apply, Pi.mul_apply, h, ↓reduceIte])
        refine (MeasureTheory.L1.integrable_coeFn (hk k)).norm.mono' hmeas ?_
        filter_upwards [hf₁, hf₂, hhk k, MeasureTheory.Lp.coeFn_add f₁ f₂] with t h1 h2 hkt hadd
        by_cases h0 : (f₁ + f₂ : Ω →₁[μ] ℝ) t = 0
        · simp only [h0, ↓reduceIte, norm_zero, norm_nonneg]
        · simp only [h0, ↓reduceIte, Real.norm_eq_abs]
          have hpos : 0 < (f₁ + f₂ : Ω →₁[μ] ℝ) t := lt_of_le_of_ne (by rw [hadd]; exact add_nonneg h1 h2) (Ne.symm h0)
          rw [abs_of_nonneg (div_nonneg (mul_nonneg h2 hkt) hpos.le), abs_of_nonneg hkt, div_le_iff₀ hpos]
          rw [hadd, Pi.add_apply]; nlinarith
      let hk1 : Fin m → Ω →₁[μ] ℝ := fun k => MeasureTheory.MemLp.toLp _ (hmem1 k)
      let hk2 : Fin m → Ω →₁[μ] ℝ := fun k => MeasureTheory.MemLp.toLp _ (hmem2 k)
      have hhk1_sum : ∑ k, hk1 k = f₁ := by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [ae_finset_sum_L1 Finset.univ hk1,
          Filter.eventually_all.mpr (fun k => MeasureTheory.MemLp.coeFn_toLp (hmem1 k)),
          ae_finset_sum_L1 Finset.univ hk, show (⇑(∑ k, hk k) : Ω → ℝ) =ᵐ[μ] (f₁ + f₂ : Ω →₁[μ] ℝ) from by rw [hsum],
          MeasureTheory.Lp.coeFn_add f₁ f₂, hf₁, hf₂] with t hs hcoe hks heq hadd h1 h2
        rw [hs]; dsimp only [hk1]; simp_rw [hcoe]
        by_cases h0 : (f₁ + f₂ : Ω →₁[μ] ℝ) t = 0
        · simp only [h0, ↓reduceIte, Finset.sum_const_zero]
          rw [hadd, Pi.add_apply] at h0; linarith
        · simp only [h0, ↓reduceIte]
          rw [← Finset.sum_div, ← Finset.mul_sum, ← hks, heq, mul_div_cancel_right₀ _ h0]
      have hhk2_sum : ∑ k, hk2 k = f₂ := by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [ae_finset_sum_L1 Finset.univ hk2,
          Filter.eventually_all.mpr (fun k => MeasureTheory.MemLp.coeFn_toLp (hmem2 k)),
          ae_finset_sum_L1 Finset.univ hk, show (⇑(∑ k, hk k) : Ω → ℝ) =ᵐ[μ] (f₁ + f₂ : Ω →₁[μ] ℝ) from by rw [hsum],
          MeasureTheory.Lp.coeFn_add f₁ f₂, hf₁, hf₂] with t hs hcoe hks heq hadd h1 h2
        rw [hs]; dsimp only [hk2]; simp_rw [hcoe]
        by_cases h0 : (f₁ + f₂ : Ω →₁[μ] ℝ) t = 0
        · simp only [h0, ↓reduceIte, Finset.sum_const_zero]
          rw [hadd, Pi.add_apply] at h0; linarith
        · simp only [h0, ↓reduceIte]
          rw [← Finset.sum_div, ← Finset.mul_sum, ← hks, heq, mul_div_cancel_right₀ _ h0]
      have hhk_split : ∀ k, hk k = hk1 k + hk2 k := fun k => by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [MeasureTheory.Lp.coeFn_add (hk1 k) (hk2 k),
          MeasureTheory.MemLp.coeFn_toLp (hmem1 k), MeasureTheory.MemLp.coeFn_toLp (hmem2 k),
          MeasureTheory.Lp.coeFn_add f₁ f₂, ae_finset_sum_L1 Finset.univ hk,
          Filter.eventually_all.mpr hhk,
          show (⇑(∑ i, hk i) : Ω → ℝ) =ᵐ[μ] (f₁ + f₂ : Ω →₁[μ] ℝ) from by rw [hsum]] with t ha h1 h2 hadd hks hnn heq
        rw [ha, Pi.add_apply, h1, h2]
        by_cases h0 : (f₁ + f₂ : Ω →₁[μ] ℝ) t = 0
        · simp only [h0, ↓reduceIte, add_zero]
          have hle : hk k t ≤ 0 := by
            rw [← h0, ← heq, hks]
            exact Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ k)
          linarith [hnn k]
        · simp only [h0, ↓reduceIte]
          rw [← add_div, ← add_mul, ← Pi.add_apply, ← hadd, mul_comm, mul_div_cancel_right₀ _ h0]
      have hg1_mem : ∑ k, absLp (T (hk1 k)) ∈ 𝒮 f₁ :=
        ⟨m, hk1, fun k => by
          filter_upwards [MeasureTheory.MemLp.coeFn_toLp (hmem1 k), hf₁, hf12, hhk k] with t ht h1 h12 hkt
          rw [ht]; split_ifs
          · exact le_rfl
          · exact div_nonneg (mul_nonneg h1 hkt) h12, hhk1_sum, rfl⟩
      have hg2_mem : ∑ k, absLp (T (hk2 k)) ∈ 𝒮 f₂ :=
        ⟨m, hk2, fun k => by
          filter_upwards [MeasureTheory.MemLp.coeFn_toLp (hmem2 k), hf₂, hf12, hhk k] with t ht h2 h12 hkt
          rw [ht]; split_ifs
          · exact le_rfl
          · exact div_nonneg (mul_nonneg h2 hkt) h12, hhk2_sum, rfl⟩
      have hle_a := (habs_spec f₁ hf₁).2.2.1 _ hg1_mem
      have hle_b := (habs_spec f₂ hf₂).2.2.1 _ hg2_mem
      filter_upwards [hle_a, hle_b, MeasureTheory.Lp.coeFn_add (absOpPos f₁ hf₁) (absOpPos f₂ hf₂),
        ae_finset_sum_L1 Finset.univ (fun k => absLp (T (hk k))),
        ae_finset_sum_L1 Finset.univ (fun k => absLp (T (hk1 k))),
        ae_finset_sum_L1 Finset.univ (fun k => absLp (T (hk2 k))),
        Filter.eventually_all.mpr (fun k => absLp_coeFn (T (hk k))),
        Filter.eventually_all.mpr (fun k => absLp_coeFn (T (hk1 k))),
        Filter.eventually_all.mpr (fun k => absLp_coeFn (T (hk2 k))),
        Filter.eventually_all.mpr (fun k => show (T (hk k) : Ω → ℝ) =ᵐ[μ] fun t => T (hk1 k) t + T (hk2 k) t from by
          rw [hhk_split k, map_add]; filter_upwards [MeasureTheory.Lp.coeFn_add (T (hk1 k)) (T (hk2 k))] with t ht; simpa using ht)] with t hlea hleb hadd hs hs1 hs2 ha ha1 ha2 hsp
      rw [hs, hadd, Pi.add_apply]
      rw [hs1] at hlea; rw [hs2] at hleb
      have htri : ∑ k : Fin m, (absLp (T (hk k)) : Ω → ℝ) t ≤
          ∑ k : Fin m, (absLp (T (hk1 k)) : Ω → ℝ) t + ∑ k : Fin m, (absLp (T (hk2 k)) : Ω → ℝ) t := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [ha k, ha1 k, ha2 k, hsp k]
        exact abs_add_le _ _
      linarith
    have hle2 : ∀ᵐ t ∂μ, (absOpPos f₁ hf₁ + absOpPos f₂ hf₂ : Ω →₁[μ] ℝ) t ≤ absOpPos (f₁ + f₂) hf12 t := by
      have hstep : ∀ g₂ ∈ 𝒮 f₂, ∀ᵐ t ∂μ, absOpPos f₁ hf₁ t ≤ (absOpPos (f₁ + f₂) hf12 - g₂ : Ω →₁[μ] ℝ) t := by
        rintro g₂ ⟨m₂, gj, hgj, hsum2, rfl⟩
        refine (habs_spec f₁ hf₁).2.2.2 (absOpPos (f₁ + f₂) hf12 - ∑ j, absLp (T (gj j))) ?_
        rintro _ ⟨m₁, fk, hfk, hsum1, rfl⟩
        let combined : Fin (m₁ + m₂) → (Ω →₁[μ] ℝ) := Fin.append fk gj
        have hcomb_mem : ∑ p : Fin (m₁ + m₂), absLp (T (combined p)) ∈ 𝒮 (f₁ + f₂) := by
          refine ⟨m₁ + m₂, combined, fun p => ?_, ?_, rfl⟩
          · refine Fin.addCases (fun i => ?_) (fun j => ?_) p
            · simpa [combined] using hfk i
            · simpa [combined] using hgj j
          · rw [Fin.sum_univ_add]; simp [combined, hsum1, hsum2]
        have hcomb_eq : ∑ p : Fin (m₁ + m₂), absLp (T (combined p)) =
            (∑ i : Fin m₁, absLp (T (fk i))) + (∑ j : Fin m₂, absLp (T (gj j))) := by
          rw [Fin.sum_univ_add]; simp [combined]
        have hle := (habs_spec (f₁ + f₂) hf12).2.2.1 _ hcomb_mem
        rw [hcomb_eq] at hle
        filter_upwards [hle, MeasureTheory.Lp.coeFn_add (∑ i, absLp (T (fk i))) (∑ j, absLp (T (gj j))),
          MeasureTheory.Lp.coeFn_sub (absOpPos (f₁ + f₂) hf12) (∑ j, absLp (T (gj j)))] with t hlt ha hs
        rw [ha, Pi.add_apply] at hlt
        rw [hs, Pi.sub_apply]
        linarith
      have hstep2 : ∀ᵐ t ∂μ, absOpPos f₂ hf₂ t ≤ (absOpPos (f₁ + f₂) hf12 - absOpPos f₁ hf₁ : Ω →₁[μ] ℝ) t := by
        refine (habs_spec f₂ hf₂).2.2.2 (absOpPos (f₁ + f₂) hf12 - absOpPos f₁ hf₁) ?_
        intro g₂ hg₂
        filter_upwards [hstep g₂ hg₂, MeasureTheory.Lp.coeFn_sub (absOpPos (f₁ + f₂) hf12) g₂,
          MeasureTheory.Lp.coeFn_sub (absOpPos (f₁ + f₂) hf12) (absOpPos f₁ hf₁)] with t ht hs1 hs2
        rw [hs1, Pi.sub_apply] at ht
        rw [hs2, Pi.sub_apply]
        linarith
      filter_upwards [hstep2, MeasureTheory.Lp.coeFn_add (absOpPos f₁ hf₁) (absOpPos f₂ hf₂),
        MeasureTheory.Lp.coeFn_sub (absOpPos (f₁ + f₂) hf12) (absOpPos f₁ hf₁)] with t ht ha hs
      rw [ha, Pi.add_apply]; rw [hs, Pi.sub_apply] at ht; linarith
    filter_upwards [hle1, hle2] with t h1 h2; exact le_antisymm h1 h2
  have hpos_nn : ∀ f : Ω →₁[μ] ℝ, ∀ᵐ t ∂μ, 0 ≤ posPartLp f t := fun f =>
    (posPartLp_coeFn f).mono fun t ht => by rw [ht]; exact le_max_right _ _
  have hneg_nn : ∀ f : Ω →₁[μ] ℝ, ∀ᵐ t ∂μ, 0 ≤ negPartLp f t := fun f =>
    (negPartLp_coeFn f).mono fun t ht => by rw [ht]; exact le_max_right _ _
  let absOpFun : (Ω →₁[μ] ℝ) → (Ω →₁[μ] ℝ) := fun f =>
    absOpPos (posPartLp f) (hpos_nn f) - absOpPos (negPartLp f) (hneg_nn f)
  have habsOp_eq_pos : ∀ (f : Ω →₁[μ] ℝ) (hf : ∀ᵐ t ∂μ, 0 ≤ f t), absOpFun f = absOpPos f hf := by
    intro f hf
    have hp : posPartLp f = f := by
      rw [MeasureTheory.Lp.ext_iff]
      filter_upwards [posPartLp_coeFn f, hf] with t ht hnn; rw [ht, max_eq_left hnn]
    have hn : negPartLp f = 0 := by
      rw [MeasureTheory.Lp.ext_iff]
      filter_upwards [negPartLp_coeFn f, hf, MeasureTheory.Lp.coeFn_zero ℝ 1 μ] with t ht hnn hz
      rw [ht, hz, Pi.zero_apply, max_eq_right (by linarith)]
    have hz_nn : ∀ᵐ t ∂μ, (0 : ℝ) ≤ (0 : Ω →₁[μ] ℝ) t := by
      filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 1 μ] with t ht; rw [ht, Pi.zero_apply]
    have h0 : absOpPos (0 : Ω →₁[μ] ℝ) hz_nn = 0 := by
      have h1 := (habs_spec (0 : Ω →₁[μ] ℝ) hz_nn).2.1
      rw [norm_zero, mul_zero] at h1
      exact norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _))
    dsimp only [absOpFun]
    have h1 : absOpPos (posPartLp f) (hpos_nn f) = absOpPos f hf := habs_congr (hpos_nn f) hf hp
    have h2 : absOpPos (negPartLp f) (hneg_nn f) = 0 := (habs_congr (hneg_nn f) hz_nn hn).trans h0
    rw [h1, h2, sub_zero]
  have habsOp_add : ∀ f₁ f₂, absOpFun (f₁ + f₂) = absOpFun f₁ + absOpFun f₂ := by
    intro f₁ f₂
    have hsub : posPartLp (f₁ + f₂) - negPartLp (f₁ + f₂) =
        (posPartLp f₁ + posPartLp f₂) - (negPartLp f₁ + negPartLp f₂) := by
      rw [posPartLp_sub_negPartLp, add_sub_add_comm, posPartLp_sub_negPartLp, posPartLp_sub_negPartLp]
    have hid : posPartLp (f₁ + f₂) + (negPartLp f₁ + negPartLp f₂) =
        (posPartLp f₁ + posPartLp f₂) + negPartLp (f₁ + f₂) :=
      sub_eq_sub_iff_add_eq_add.mp hsub
    have hnn_n : ∀ᵐ t ∂μ, 0 ≤ (negPartLp f₁ + negPartLp f₂ : Ω →₁[μ] ℝ) t := by
      filter_upwards [MeasureTheory.Lp.coeFn_add (negPartLp f₁) (negPartLp f₂), hneg_nn f₁, hneg_nn f₂] with t ha h1 h2
      rw [ha, Pi.add_apply]; exact add_nonneg h1 h2
    have hnn_p : ∀ᵐ t ∂μ, 0 ≤ (posPartLp f₁ + posPartLp f₂ : Ω →₁[μ] ℝ) t := by
      filter_upwards [MeasureTheory.Lp.coeFn_add (posPartLp f₁) (posPartLp f₂), hpos_nn f₁, hpos_nn f₂] with t ha h1 h2
      rw [ha, Pi.add_apply]; exact add_nonneg h1 h2
    have hnn_lhs : ∀ᵐ t ∂μ, 0 ≤ (posPartLp (f₁ + f₂) + (negPartLp f₁ + negPartLp f₂) : Ω →₁[μ] ℝ) t := by
      filter_upwards [MeasureTheory.Lp.coeFn_add (posPartLp (f₁ + f₂)) (negPartLp f₁ + negPartLp f₂), hpos_nn (f₁ + f₂), hnn_n] with t ha h1 h2
      rw [ha, Pi.add_apply]; exact add_nonneg h1 h2
    have hnn_rhs : ∀ᵐ t ∂μ, 0 ≤ ((posPartLp f₁ + posPartLp f₂) + negPartLp (f₁ + f₂) : Ω →₁[μ] ℝ) t := by
      filter_upwards [MeasureTheory.Lp.coeFn_add (posPartLp f₁ + posPartLp f₂) (negPartLp (f₁ + f₂)), hnn_p, hneg_nn (f₁ + f₂)] with t ha h1 h2
      rw [ha, Pi.add_apply]; exact add_nonneg h1 h2
    have hlhs : absOpPos (posPartLp (f₁ + f₂) + (negPartLp f₁ + negPartLp f₂)) hnn_lhs =
        absOpPos (posPartLp (f₁ + f₂)) (hpos_nn _) +
          (absOpPos (negPartLp f₁) (hneg_nn _) + absOpPos (negPartLp f₂) (hneg_nn _)) := by
      rw [habs_add (posPartLp (f₁ + f₂)) (negPartLp f₁ + negPartLp f₂) (hpos_nn _) hnn_n,
        habs_add (negPartLp f₁) (negPartLp f₂) (hneg_nn _) (hneg_nn _)]
    have hrhs : absOpPos ((posPartLp f₁ + posPartLp f₂) + negPartLp (f₁ + f₂)) hnn_rhs =
        (absOpPos (posPartLp f₁) (hpos_nn _) + absOpPos (posPartLp f₂) (hpos_nn _)) +
          absOpPos (negPartLp (f₁ + f₂)) (hneg_nn _) := by
      rw [habs_add (posPartLp f₁ + posPartLp f₂) (negPartLp (f₁ + f₂)) hnn_p (hneg_nn _),
        habs_add (posPartLp f₁) (posPartLp f₂) (hpos_nn _) (hpos_nn _)]
    have heq : absOpPos (posPartLp (f₁ + f₂)) (hpos_nn _) +
          (absOpPos (negPartLp f₁) (hneg_nn _) + absOpPos (negPartLp f₂) (hneg_nn _)) =
        (absOpPos (posPartLp f₁) (hpos_nn _) + absOpPos (posPartLp f₂) (hpos_nn _)) +
          absOpPos (negPartLp (f₁ + f₂)) (hneg_nn _) :=
      hlhs.symm.trans ((habs_congr hnn_lhs hnn_rhs hid).trans hrhs)
    dsimp only [absOpFun]
    rw [sub_eq_sub_iff_add_eq_add.mpr heq, add_sub_add_comm]
  have habsOp_smul : ∀ (c : ℝ) (f : Ω →₁[μ] ℝ), absOpFun (c • f) = c • absOpFun f := by
    intro c f
    by_cases hc : 0 ≤ c
    · have hp : posPartLp (c • f) = c • posPartLp f := by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [posPartLp_coeFn (c • f), MeasureTheory.Lp.coeFn_smul c (posPartLp f),
          posPartLp_coeFn f, MeasureTheory.Lp.coeFn_smul c f] with t h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_max_of_nonneg _ _ hc, mul_zero]
      have hn : negPartLp (c • f) = c • negPartLp f := by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [negPartLp_coeFn (c • f), MeasureTheory.Lp.coeFn_smul c (negPartLp f),
          negPartLp_coeFn f, MeasureTheory.Lp.coeFn_smul c f] with t h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          show -(c * f t) = c * (-f t) by ring, mul_max_of_nonneg _ _ hc, mul_zero]
      dsimp only [absOpFun]
      have hpos_smul_nn : ∀ᵐ t ∂μ, 0 ≤ (c • posPartLp f : Ω →₁[μ] ℝ) t := by
        filter_upwards [MeasureTheory.Lp.coeFn_smul c (posPartLp f), hpos_nn f] with t hs hnn
        rw [hs, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hc hnn
      have hneg_smul_nn : ∀ᵐ t ∂μ, 0 ≤ (c • negPartLp f : Ω →₁[μ] ℝ) t := by
        filter_upwards [MeasureTheory.Lp.coeFn_smul c (negPartLp f), hneg_nn f] with t hs hnn
        rw [hs, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hc hnn
      have h1 : absOpPos (posPartLp (c • f)) (hpos_nn _) = c • absOpPos (posPartLp f) (hpos_nn _) :=
        (habs_congr (hpos_nn _) hpos_smul_nn hp).trans (habs_smul hc (posPartLp f) (hpos_nn f))
      have h2 : absOpPos (negPartLp (c • f)) (hneg_nn _) = c • absOpPos (negPartLp f) (hneg_nn _) :=
        (habs_congr (hneg_nn _) hneg_smul_nn hn).trans (habs_smul hc (negPartLp f) (hneg_nn f))
      rw [h1, h2, smul_sub]
    · have hcn : 0 ≤ -c := by linarith
      have hp : posPartLp (c • f) = (-c) • negPartLp f := by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [posPartLp_coeFn (c • f), MeasureTheory.Lp.coeFn_smul (-c) (negPartLp f),
          negPartLp_coeFn f, MeasureTheory.Lp.coeFn_smul c f] with t h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_max_of_nonneg _ _ hcn, mul_zero]; congr 1; ring
      have hn : negPartLp (c • f) = (-c) • posPartLp f := by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [negPartLp_coeFn (c • f), MeasureTheory.Lp.coeFn_smul (-c) (posPartLp f),
          posPartLp_coeFn f, MeasureTheory.Lp.coeFn_smul c f] with t h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_max_of_nonneg _ _ hcn, mul_zero]; congr 1; ring
      dsimp only [absOpFun]
      have hpos_smul_nn : ∀ᵐ t ∂μ, 0 ≤ ((-c) • negPartLp f : Ω →₁[μ] ℝ) t := by
        filter_upwards [MeasureTheory.Lp.coeFn_smul (-c) (negPartLp f), hneg_nn f] with t hs hnn
        rw [hs, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hcn hnn
      have hneg_smul_nn : ∀ᵐ t ∂μ, 0 ≤ ((-c) • posPartLp f : Ω →₁[μ] ℝ) t := by
        filter_upwards [MeasureTheory.Lp.coeFn_smul (-c) (posPartLp f), hpos_nn f] with t hs hnn
        rw [hs, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hcn hnn
      have h1 : absOpPos (posPartLp (c • f)) (hpos_nn _) = (-c) • absOpPos (negPartLp f) (hneg_nn _) :=
        (habs_congr (hpos_nn _) hpos_smul_nn hp).trans (habs_smul hcn (negPartLp f) (hneg_nn f))
      have h2 : absOpPos (negPartLp (c • f)) (hneg_nn _) = (-c) • absOpPos (posPartLp f) (hpos_nn _) :=
        (habs_congr (hneg_nn _) hneg_smul_nn hn).trans (habs_smul hcn (posPartLp f) (hpos_nn f))
      rw [h1, h2, neg_smul, neg_smul, smul_sub]; abel
  let absOp : (Ω →₁[μ] ℝ) →L[ℝ] (Ω →₁[μ] ℝ) :=
    LinearMap.mkContinuous
      { toFun := absOpFun
        map_add' := habsOp_add
        map_smul' := habsOp_smul }
      ‖T‖
      (fun f => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, absOpFun]
        have hsum_norm : ‖posPartLp f‖ + ‖negPartLp f‖ = ‖f‖ := by
          rw [← integral_eq_norm_of_nonneg (hpos_nn f), ← integral_eq_norm_of_nonneg (hneg_nn f),
            MeasureTheory.L1.norm_eq_integral_norm,
            ← MeasureTheory.integral_add (MeasureTheory.L1.integrable_coeFn _) (MeasureTheory.L1.integrable_coeFn _)]
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [posPartLp_coeFn f, negPartLp_coeFn f] with t hp hn
          rw [hp, hn, Real.norm_eq_abs]
          by_cases h : 0 ≤ f t
          · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
          · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith), abs_of_neg (lt_of_not_ge h), zero_add]
        exact (norm_sub_le _ _).trans <|
          (add_le_add (habs_spec (posPartLp f) (hpos_nn f)).2.1
            (habs_spec (negPartLp f) (hneg_nn f)).2.1).trans_eq (by rw [← mul_add, hsum_norm]))
  let Tpos : (Ω →₁[μ] ℝ) →L[ℝ] (Ω →₁[μ] ℝ) := (1 / 2 : ℝ) • (absOp + T)
  let Tneg : (Ω →₁[μ] ℝ) →L[ℝ] (Ω →₁[μ] ℝ) := (1 / 2 : ℝ) • (absOp - T)
  refine ⟨Tpos, Tneg, ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun f => ?_
    simp only [Tpos, Tneg, sub_apply, smul_apply, add_apply]
    rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℝ, smul_smul]; norm_num
  · intro f hf
    have hge := (habs_spec f hf).2.2.1 (absLp (T f)) ⟨1, fun _ => f, fun _ => hf, by simp, by simp⟩
    have heq : absOp f = absOpPos f hf := habsOp_eq_pos f hf
    filter_upwards [MeasureTheory.Lp.coeFn_smul (1 / 2 : ℝ) (absOp f + T f),
      MeasureTheory.Lp.coeFn_add (absOp f) (T f),
      show (absOp f : Ω → ℝ) =ᵐ[μ] absOpPos f hf from by rw [heq],
      hge, absLp_coeFn (T f)] with t hsm hadd hab hle habs
    change 0 ≤ ((1 / 2 : ℝ) • (absOp f + T f) : Ω →₁[μ] ℝ) t
    rw [hsm, Pi.smul_apply, smul_eq_mul, hadd, Pi.add_apply, hab]
    rw [habs] at hle
    linarith [(abs_le.mp hle).1]
  · intro f hf
    have hge := (habs_spec f hf).2.2.1 (absLp (T f)) ⟨1, fun _ => f, fun _ => hf, by simp, by simp⟩
    have heq : absOp f = absOpPos f hf := habsOp_eq_pos f hf
    filter_upwards [MeasureTheory.Lp.coeFn_smul (1 / 2 : ℝ) (absOp f - T f),
      MeasureTheory.Lp.coeFn_sub (absOp f) (T f),
      show (absOp f : Ω → ℝ) =ᵐ[μ] absOpPos f hf from by rw [heq],
      hge, absLp_coeFn (T f)] with t hsm hsub hab hle habs
    change 0 ≤ ((1 / 2 : ℝ) • (absOp f - T f) : Ω →₁[μ] ℝ) t
    rw [hsm, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, hab]
    rw [habs] at hle
    linarith [(abs_le.mp hle).2]

theorem partComp_mono_refines {P : (Ω →₁[μ] ℝ) →L[ℝ] (Ω →₁[μ] ℝ)} (hP : IsPosL1Op P)
    {π₁ π₂ : FinMeasPartition Ω} (href : π₁.Refines π₂) {f : Ω →₁[μ] ℝ} (hf : ∀ᵐ t ∂μ, 0 ≤ f t) :
    (∀ᵐ t ∂μ, 0 ≤ partComp π₂ P f t) ∧ (∀ᵐ t ∂μ, partComp π₂ P f t ≤ partComp π₁ P f t) := by
  have hband_nn : ∀ {A : Set Ω} (hA : MeasurableSet A) {g : Ω →₁[μ] ℝ},
      (∀ᵐ t ∂μ, 0 ≤ g t) → ∀ᵐ t ∂μ, 0 ≤ bandProj (μ := μ) A hA g t := fun {A} hA {g} hg => by
    filter_upwards [bandProj_coeFn (μ := μ) A hA g, hg] with t ht hnn
    rw [ht]; by_cases h : t ∈ A <;> simp [h, hnn]
  have hband_mono : ∀ {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B), A ⊆ B →
      ∀ᵐ t ∂μ, bandProj (μ := μ) A hA f t ≤ bandProj (μ := μ) B hB f t := fun {A B} hA hB hAB => by
    filter_upwards [bandProj_coeFn (μ := μ) A hA f, bandProj_coeFn (μ := μ) B hB f, hf] with t h1 h2 hnn
    rw [h1, h2]
    by_cases ha : t ∈ A
    · simp [ha, hAB ha]
    · by_cases hb : t ∈ B <;> simp [ha, hb, hnn]
  have hP_mono : ∀ {g₁ g₂ : Ω →₁[μ] ℝ}, (∀ᵐ t ∂μ, g₁ t ≤ g₂ t) → ∀ᵐ t ∂μ, P g₁ t ≤ P g₂ t := by
    intro g₁ g₂ hle
    have hnn : ∀ᵐ t ∂μ, 0 ≤ (g₂ - g₁ : Ω →₁[μ] ℝ) t := by
      filter_upwards [MeasureTheory.Lp.coeFn_sub g₂ g₁, hle] with t hs hl
      rw [hs, Pi.sub_apply]; linarith
    have hPnn := hP (g₂ - g₁) hnn
    rw [map_sub] at hPnn
    filter_upwards [MeasureTheory.Lp.coeFn_sub (P g₂) (P g₁), hPnn] with t hs hp
    rw [hs, Pi.sub_apply] at hp; linarith
  have hnn2 : ∀ᵐ t ∂μ, 0 ≤ partComp π₂ P f t := by
    rw [partComp_apply]
    filter_upwards [ae_finset_sum_L1 Finset.univ (fun j => bandProj (π₂.sets j) (π₂.meas j) (P (bandProj (π₂.sets j) (π₂.meas j) f))),
      Filter.eventually_all.mpr fun j => hband_nn (π₂.meas j) (hP _ (hband_nn (π₂.meas j) hf))] with t hs hall
    rw [hs]; exact Finset.sum_nonneg fun j _ => hall j
  refine ⟨hnn2, ?_⟩
  choose parent hparent using href
  have hstep : ∀ j : Fin π₂.n,
      ∀ᵐ t ∂μ, bandProj (μ := μ) (π₂.sets j) (π₂.meas j) (P (bandProj (π₂.sets j) (π₂.meas j) f)) t ≤
        bandProj (μ := μ) (π₂.sets j) (π₂.meas j) (P (bandProj (π₁.sets (parent j)) (π₁.meas _) f)) t := fun j => by
    have h1 := hP_mono (hband_mono (π₂.meas j) (π₁.meas (parent j)) (hparent j))
    filter_upwards [bandProj_coeFn (π₂.sets j) (π₂.meas j) (P (bandProj (π₂.sets j) (π₂.meas j) f)),
      bandProj_coeFn (π₂.sets j) (π₂.meas j) (P (bandProj (π₁.sets (parent j)) (π₁.meas _) f)), h1] with t ha hb hle
    rw [ha, hb]; by_cases hj : t ∈ π₂.sets j <;> simp [hj, hle]
  have hdecomp1 : partComp π₁ P f =
      ∑ j : Fin π₂.n, bandProj (π₂.sets j) (π₂.meas j) (P (bandProj (π₁.sets (parent j)) (π₁.meas _) f)) := by
    rw [partComp_apply, MeasureTheory.Lp.ext_iff]
    filter_upwards [ae_finset_sum_L1 Finset.univ (fun i => bandProj (π₁.sets i) (π₁.meas i) (P (bandProj (π₁.sets i) (π₁.meas i) f))),
      ae_finset_sum_L1 Finset.univ (fun j => bandProj (π₂.sets j) (π₂.meas j) (P (bandProj (π₁.sets (parent j)) (π₁.meas _) f))),
      Filter.eventually_all.mpr fun i => bandProj_coeFn (π₁.sets i) (π₁.meas i) (P (bandProj (π₁.sets i) (π₁.meas i) f)),
      Filter.eventually_all.mpr fun j => bandProj_coeFn (π₂.sets j) (π₂.meas j) (P (bandProj (π₁.sets (parent j)) (π₁.meas _) f))] with t hs1 hs2 hb1 hb2
    rw [hs1, hs2]
    have ht2 : t ∈ ⋃ j, π₂.sets j := by rw [π₂.cover]; trivial
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp ht2
    have hi₀ : t ∈ π₁.sets (parent j₀) := hparent j₀ hj₀
    rw [Finset.sum_eq_single (parent j₀), Finset.sum_eq_single j₀]
    · rw [hb1 (parent j₀), hb2 j₀, Set.indicator_of_mem hi₀, Set.indicator_of_mem hj₀]
    · intro j _ hne
      rw [hb2 j, Set.indicator_of_notMem (Set.disjoint_left.mp (π₂.disj hne.symm) hj₀)]
    · intro hj; exact absurd (Finset.mem_univ j₀) hj
    · intro i _ hne
      rw [hb1 i, Set.indicator_of_notMem (Set.disjoint_left.mp (π₁.disj hne.symm) hi₀)]
    · intro hi; exact absurd (Finset.mem_univ (parent j₀)) hi
  rw [hdecomp1, partComp_apply]
  filter_upwards [ae_finset_sum_L1 Finset.univ (fun j => bandProj (π₂.sets j) (π₂.meas j) (P (bandProj (π₂.sets j) (π₂.meas j) f))),
    ae_finset_sum_L1 Finset.univ (fun j => bandProj (π₂.sets j) (π₂.meas j) (P (bandProj (π₁.sets (parent j)) (π₁.meas _) f))),
    Filter.eventually_all.mpr hstep] with t hs2 hs1 hall
  rw [hs2, hs1]
  exact Finset.sum_le_sum fun j _ => hall j

set_option maxHeartbeats 400000 in
/-- Lemma 4.2: For a positive operator `P` on `L₁(μ, ℝ)` (`μ` finite), there exists a measurable
multiplier `m : Ω → ℝ` with `0 ≤ m t ≤ ‖P‖` everywhere such that `D_π(P) f → m · f` in `L₁(μ, ℝ)`
along finite measurable partitions `π`. -/
theorem l1_positive_partition_limit (P : (Ω →₁[μ] ℝ) →L[ℝ] (Ω →₁[μ] ℝ)) (hP : IsPosL1Op P) :
    ∃ (m : Ω → ℝ) (hm : Measurable m) (hbd : ∀ t, 0 ≤ m t ∧ m t ≤ ‖P‖),
      ∀ (f : Ω →₁[μ] ℝ) (ε : ℝ), 0 < ε →
        ∃ π₀ : FinMeasPartition Ω, ∀ π : FinMeasPartition Ω, π₀.Refines π →
          ‖partComp π P f - scalarMulL1 m hm (norm_nonneg P)
            (fun t => by rw [abs_of_nonneg (hbd t).1]; exact (hbd t).2) f‖ < ε := by
  have hlim_pos : ∀ (f : Ω →₁[μ] ℝ), (∀ᵐ t ∂μ, 0 ≤ f t) →
      ∃ g : Ω →₁[μ] ℝ, (∀ᵐ t ∂μ, 0 ≤ g t) ∧
        ∀ ε : ℝ, 0 < ε → ∃ π₀ : FinMeasPartition Ω, ∀ π : FinMeasPartition Ω, π₀.Refines π →
          ‖partComp π P f - g‖ < ε := by
    intro f hf
    let ints : Set ℝ := Set.range (fun π : FinMeasPartition Ω => ∫ t, partComp π P f t ∂μ)
    have hints_ne : ints.Nonempty := ⟨_, FinMeasPartition.trivial Ω, rfl⟩
    have hints_bdd : BddBelow ints := ⟨0, by
      rintro _ ⟨π, rfl⟩
      exact MeasureTheory.integral_nonneg_of_ae (partComp_mono_refines hP (π.refines_refl) hf).1⟩
    set I := sInf ints
    have hI_le : ∀ π : FinMeasPartition Ω, I ≤ ∫ t, partComp π P f t ∂μ := fun π =>
      csInf_le hints_bdd ⟨π, rfl⟩
    have hpick : ∀ n : ℕ, ∃ π : FinMeasPartition Ω, ∫ t, partComp π P f t ∂μ < I + 1 / ((n : ℝ) + 1) := fun n => by
      have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨_, ⟨π, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hints_ne (show I < I + 1 / ((n : ℝ) + 1) by linarith)
      exact ⟨π, hlt⟩
    let πseq : ℕ → FinMeasPartition Ω :=
      Nat.rec (Classical.choose (hpick 0)) fun n prev => prev.refine (Classical.choose (hpick (n + 1)))
    have hπ_ref : ∀ n, (πseq n).Refines (πseq (n + 1)) := fun n => FinMeasPartition.refine_left _ _
    have hπ_int : ∀ n, ∫ t, partComp (πseq n) P f t ∂μ < I + 1 / ((n : ℝ) + 1) := fun n => by
      cases n with
      | zero => exact Classical.choose_spec (hpick 0)
      | succ k =>
        have hle := MeasureTheory.integral_mono_ae (MeasureTheory.L1.integrable_coeFn _)
          (MeasureTheory.L1.integrable_coeFn _)
          (partComp_mono_refines hP (FinMeasPartition.refine_right (πseq k) (Classical.choose (hpick (k + 1)))) hf).2
        exact lt_of_le_of_lt hle (Classical.choose_spec (hpick (k + 1)))
    let F : ℕ → Ω → ℝ := fun n t => max 0 (partComp (πseq n) P f t)
    have hF_ae : ∀ n, F n =ᵐ[μ] partComp (πseq n) P f := fun n =>
      (partComp_mono_refines hP (πseq n).refines_refl hf).1.mono fun t ht => max_eq_right ht
    have hF_anti : ∀ᵐ t ∂μ, Antitone (fun n => F n t) := by
      filter_upwards [MeasureTheory.ae_all_iff.mpr fun n => (partComp_mono_refines hP (hπ_ref n) hf).2,
        MeasureTheory.ae_all_iff.mpr hF_ae] with t hle hae
      exact antitone_nat_of_succ_le fun n => by rw [hae n, hae (n + 1)]; exact hle n
    let gfun : Ω → ℝ := fun t => ⨅ n : ℕ, F n t
    have hg_meas : MeasureTheory.AEStronglyMeasurable gfun μ := by
      have hm : ∀ n, AEMeasurable (F n) μ := fun n =>
        ((continuous_const.max continuous_id).measurable.comp_aemeasurable
          (MeasureTheory.Lp.aestronglyMeasurable (partComp (πseq n) P f)).aemeasurable)
      exact (AEMeasurable.iInf hm).aestronglyMeasurable
    have hg_lim : ∀ᵐ t ∂μ, Filter.Tendsto (fun n => F n t) Filter.atTop (nhds (gfun t)) :=
      hF_anti.mono fun t hanti => tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact le_max_left _ _⟩
    have hg_int : MeasureTheory.Integrable gfun μ := by
      refine (MeasureTheory.L1.integrable_coeFn (partComp (πseq 0) P f)).norm.mono' hg_meas ?_
      filter_upwards [hF_anti, hF_ae 0] with t hanti h0
      have hnn : 0 ≤ gfun t := le_ciInf fun n => le_max_left _ _
      have hle0 : gfun t ≤ F 0 t := ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact le_max_left _ _⟩ 0
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs]
      exact (hle0.trans_eq h0).trans (le_abs_self _)
    let g : Ω →₁[μ] ℝ := (MeasureTheory.memLp_one_iff_integrable.mpr hg_int).toLp gfun
    have hg_coe : (g : Ω → ℝ) =ᵐ[μ] gfun := MeasureTheory.MemLp.coeFn_toLp _
    have hg_nn : ∀ᵐ t ∂μ, 0 ≤ g t := hg_coe.mono fun t ht => by rw [ht]; exact le_ciInf fun n => le_max_left _ _
    have hg_int_eq : ∫ t, g t ∂μ = I := by
      have htend := MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun t => ‖partComp (πseq 0) P f t‖)
        (fun n => (MeasureTheory.Lp.aestronglyMeasurable _).congr (hF_ae n).symm)
        (MeasureTheory.L1.integrable_coeFn _).norm
        (fun n => by
          filter_upwards [hF_anti, hF_ae 0] with t hanti h0
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _), Real.norm_eq_abs]
          exact ((hanti (Nat.zero_le n)).trans_eq h0).trans (le_abs_self _))
        hg_lim
      have htend' : Filter.Tendsto (fun n => ∫ t, partComp (πseq n) P f t ∂μ) Filter.atTop (nhds (∫ t, g t ∂μ)) := by
        rw [MeasureTheory.integral_congr_ae hg_coe]
        exact htend.congr fun n => MeasureTheory.integral_congr_ae (hF_ae n)
      have htendI : Filter.Tendsto (fun n => ∫ t, partComp (πseq n) P f t ∂μ) Filter.atTop (nhds I) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa [add_zero] using (tendsto_const_nhds (x := I)).add tendsto_one_div_add_atTop_nhds_zero_nat)
          (fun n => hI_le _) (fun n => (hπ_int n).le)
      exact tendsto_nhds_unique htend' htendI
    have hg_le_all : ∀ π : FinMeasPartition Ω, ∀ᵐ t ∂μ, g t ≤ partComp π P f t := by
      intro π
      set u := partComp π P f
      set u0 := partComp (πseq 0) P f
      have hmin_ge : ∀ n, I ≤ ∫ t, min (u t) (F n t) ∂μ := fun n => by
        let σ := π.refine (πseq n)
        refine (hI_le σ).trans (MeasureTheory.integral_mono_ae (MeasureTheory.L1.integrable_coeFn _)
          (integrable_min (MeasureTheory.L1.integrable_coeFn u) ((MeasureTheory.L1.integrable_coeFn _).congr (hF_ae n).symm)) ?_)
        filter_upwards [(partComp_mono_refines hP (π.refine_left (πseq n)) hf).2,
          (partComp_mono_refines hP (π.refine_right (πseq n)) hf).2, hF_ae n] with t h1 h2 h3
        rw [h3]; exact le_min h1 h2
      have htend := MeasureTheory.tendsto_integral_of_dominated_convergence
        (F := fun n t => min (u t) (F n t))
        (f := fun t => min (u t) (gfun t))
        (fun t => ‖u t‖ + ‖u0 t‖)
        (fun n => (MeasureTheory.Lp.aestronglyMeasurable u).inf
          ((MeasureTheory.Lp.aestronglyMeasurable (partComp (πseq n) P f)).congr (hF_ae n).symm))
        ((MeasureTheory.L1.integrable_coeFn u).norm.add (MeasureTheory.L1.integrable_coeFn u0).norm)
        (fun n => by
          filter_upwards [hF_anti, hF_ae 0, (partComp_mono_refines hP π.refines_refl hf).1] with t hanti h0 hnn
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min hnn (le_max_left _ _)), Real.norm_eq_abs, Real.norm_eq_abs]
          have : min (u t) (F n t) ≤ |u t| := (min_le_left _ _).trans (le_abs_self _)
          linarith [abs_nonneg (u0 t)])
        (hg_lim.mono fun t ht => (tendsto_const_nhds (x := u t)).min ht)
      have hint_min : I ≤ ∫ t, min (u t) (g t) ∂μ := by
        have h1 : I ≤ ∫ t, min (u t) (gfun t) ∂μ :=
          ge_of_tendsto htend (Filter.Eventually.of_forall hmin_ge)
        rwa [MeasureTheory.integral_congr_ae (hg_coe.mono fun t ht => congrArg (min (u t)) ht)]
      have hdiff0 : ∫ t, (g t - min (u t) (g t)) ∂μ = 0 := by
        have hge : 0 ≤ ∫ t, (g t - min (u t) (g t)) ∂μ :=
          MeasureTheory.integral_nonneg fun t => sub_nonneg.mpr (min_le_right _ _)
        rw [MeasureTheory.integral_sub (MeasureTheory.L1.integrable_coeFn g)
          (integrable_min (MeasureTheory.L1.integrable_coeFn u) (MeasureTheory.L1.integrable_coeFn g)), hg_int_eq] at hge ⊢
        linarith
      have hae0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun t => sub_nonneg.mpr (min_le_right (u t) (g t)))
        ((MeasureTheory.L1.integrable_coeFn g).sub
          (integrable_min (MeasureTheory.L1.integrable_coeFn u) (MeasureTheory.L1.integrable_coeFn g)))).mp hdiff0
      filter_upwards [hae0] with t ht
      have hm : min (u t) (g t) = g t := (sub_eq_zero.mp ht).symm
      exact hm ▸ min_le_left _ _
    refine ⟨g, hg_nn, fun ε hε => ?_⟩
    obtain ⟨_, ⟨π₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hints_ne (show I < I + ε by linarith)
    refine ⟨π₀, fun π href => ?_⟩
    have hdiff_nn : ∀ᵐ t ∂μ, 0 ≤ (partComp π P f - g : Ω →₁[μ] ℝ) t := by
      filter_upwards [MeasureTheory.Lp.coeFn_sub (partComp π P f) g, hg_le_all π] with t hs hl
      rw [hs, Pi.sub_apply]; linarith
    rw [← integral_eq_norm_of_nonneg hdiff_nn]
    have hint_sub : ∫ t, (partComp π P f - g : Ω →₁[μ] ℝ) t ∂μ = ∫ t, partComp π P f t ∂μ - I := by
      rw [MeasureTheory.integral_congr_ae ((MeasureTheory.Lp.coeFn_sub (partComp π P f) g).mono fun t ht => by
            rw [ht, Pi.sub_apply]),
        MeasureTheory.integral_sub (MeasureTheory.L1.integrable_coeFn _) (MeasureTheory.L1.integrable_coeFn g), hg_int_eq]
    rw [hint_sub]
    have hle := MeasureTheory.integral_mono_ae (MeasureTheory.L1.integrable_coeFn _) (MeasureTheory.L1.integrable_coeFn _)
      (partComp_mono_refines hP href hf).2
    linarith
  have hlim_all : ∀ f : Ω →₁[μ] ℝ, ∃ g : Ω →₁[μ] ℝ,
      ∀ ε : ℝ, 0 < ε → ∃ π₀ : FinMeasPartition Ω, ∀ π : FinMeasPartition Ω, π₀.Refines π →
        ‖partComp π P f - g‖ < ε := by
    intro f
    have hpos_nn : ∀ᵐ t ∂μ, 0 ≤ posPartLp f t := (posPartLp_coeFn f).mono fun t ht => by rw [ht]; exact le_max_right _ _
    have hneg_nn : ∀ᵐ t ∂μ, 0 ≤ negPartLp f t := (negPartLp_coeFn f).mono fun t ht => by rw [ht]; exact le_max_right _ _
    obtain ⟨gp, _, hgp⟩ := hlim_pos (posPartLp f) hpos_nn
    obtain ⟨gn, _, hgn⟩ := hlim_pos (negPartLp f) hneg_nn
    refine ⟨gp - gn, fun ε hε => ?_⟩
    obtain ⟨π₁, hπ₁⟩ := hgp (ε / 2) (half_pos hε)
    obtain ⟨π₂, hπ₂⟩ := hgn (ε / 2) (half_pos hε)
    refine ⟨π₁.refine π₂, fun π href => ?_⟩
    have hf_eq : f = posPartLp f - negPartLp f := (posPartLp_sub_negPartLp f).symm
    have hsplit : partComp π P f - (gp - gn) =
        (partComp π P (posPartLp f) - gp) - (partComp π P (negPartLp f) - gn) := by
      conv_lhs => rw [hf_eq, map_sub]
      abel
    rw [hsplit]
    have h1 := hπ₁ π (FinMeasPartition.refines_trans (π₁.refine_left π₂) href)
    have h2 := hπ₂ π (FinMeasPartition.refines_trans (π₁.refine_right π₂) href)
    exact (norm_sub_le _ _).trans_lt (by linarith)
  let M : (Ω →₁[μ] ℝ) → (Ω →₁[μ] ℝ) := fun f => Classical.choose (hlim_all f)
  have hM_lim : ∀ (f : Ω →₁[μ] ℝ) (ε : ℝ), 0 < ε →
      ∃ π₀ : FinMeasPartition Ω, ∀ π : FinMeasPartition Ω, π₀.Refines π → ‖partComp π P f - M f‖ < ε :=
    fun f => Classical.choose_spec (hlim_all f)
  have hM_unique : ∀ {f g : Ω →₁[μ] ℝ},
      (∀ ε > 0, ∃ π₀ : FinMeasPartition Ω, ∀ π, π₀.Refines π → ‖partComp π P f - g‖ < ε) → M f = g := by
    intro f g hg
    refine eq_of_sub_eq_zero (norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)))
    rw [zero_add]
    obtain ⟨π₁, h₁⟩ := hM_lim f (ε / 2) (half_pos hε)
    obtain ⟨π₂, h₂⟩ := hg (ε / 2) (half_pos hε)
    let σ := π₁.refine π₂
    have h1 := h₁ σ (π₁.refine_left π₂)
    have h2 := h₂ σ (π₁.refine_right π₂)
    have hsplit : M f - g = (partComp σ P f - g) - (partComp σ P f - M f) := by abel
    rw [hsplit]; exact (norm_sub_le _ _).trans (by linarith)
  have hM_norm : ∀ f, ‖M f‖ ≤ ‖P‖ * ‖f‖ := fun f => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨π₀, hπ₀⟩ := hM_lim f ε hε
    have h1 := hπ₀ π₀ π₀.refines_refl
    have h2 : ‖partComp π₀ P f‖ ≤ ‖P‖ * ‖f‖ :=
      ((partComp π₀ P).le_opNorm f).trans (mul_le_mul_of_nonneg_right (norm_partComp_le π₀ P) (norm_nonneg f))
    have htri := norm_sub_le (partComp π₀ P f) (partComp π₀ P f - M f)
    rw [sub_sub_cancel] at htri; linarith
  have hM_add : ∀ f₁ f₂, M (f₁ + f₂) = M f₁ + M f₂ := fun f₁ f₂ => hM_unique fun ε hε => by
    obtain ⟨π₁, h₁⟩ := hM_lim f₁ (ε / 2) (half_pos hε)
    obtain ⟨π₂, h₂⟩ := hM_lim f₂ (ε / 2) (half_pos hε)
    refine ⟨π₁.refine π₂, fun π href => ?_⟩
    rw [map_add, show partComp π P f₁ + partComp π P f₂ - (M f₁ + M f₂) =
      (partComp π P f₁ - M f₁) + (partComp π P f₂ - M f₂) by abel]
    exact (norm_add_le _ _).trans_lt (by
      linarith [h₁ π (FinMeasPartition.refines_trans (π₁.refine_left π₂) href),
        h₂ π (FinMeasPartition.refines_trans (π₁.refine_right π₂) href)])
  have hM_smul : ∀ (c : ℝ) f, M (c • f) = c • M f := fun c f => hM_unique fun ε hε => by
    obtain ⟨π₀, h₀⟩ := hM_lim f (ε / (|c| + 1)) (div_pos hε (by positivity))
    refine ⟨π₀, fun π href => ?_⟩
    rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
    have h1 := h₀ π href
    calc |c| * ‖partComp π P f - M f‖ ≤ (|c| + 1) * ‖partComp π P f - M f‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (|c| + 1) * (ε / (|c| + 1)) := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hM_band : ∀ {A : Set Ω} (hA : MeasurableSet A) (f : Ω →₁[μ] ℝ),
      M (bandProj A hA f) = bandProj A hA (M f) := by
    intro A hA f
    refine hM_unique fun ε hε => ?_
    obtain ⟨π₀, h₀⟩ := hM_lim f ε hε
    refine ⟨π₀.refine (FinMeasPartition.binary hA), fun π href => ?_⟩
    have hcomm : partComp π P (bandProj A hA f) = bandProj A hA (partComp π P f) := by
      have hsub : ∀ i : Fin π.n, π.sets i ⊆ A ∨ π.sets i ⊆ Aᶜ := fun i => by
        obtain ⟨j, hj⟩ := FinMeasPartition.refines_trans (π₀.refine_right (FinMeasPartition.binary hA)) href i
        fin_cases j
        · left; simpa [FinMeasPartition.binary] using hj
        · right; simpa [FinMeasPartition.binary] using hj
      dsimp only [partComp]
      simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hsub i with hAi | hAci
      · rw [bandProj_comp_bandProj (π.meas i) hA, bandProj_comp_bandProj hA (π.meas i),
          bandProj_congr _ (π.meas i) (Set.inter_eq_left.mpr hAi),
          bandProj_congr _ (π.meas i) (Set.inter_eq_right.mpr hAi)]
      · have hdisj : A ∩ π.sets i = ∅ := Set.disjoint_iff_inter_eq_empty.mp
          (disjoint_compl_right.mono_right hAci)
        have hdisj' : π.sets i ∩ A = ∅ := by rw [Set.inter_comm]; exact hdisj
        rw [bandProj_comp_bandProj (π.meas i) hA, bandProj_comp_bandProj hA (π.meas i),
          bandProj_congr _ MeasurableSet.empty hdisj', bandProj_empty, map_zero, map_zero,
          bandProj_congr _ MeasurableSet.empty hdisj, bandProj_empty]
    rw [hcomm, ← map_sub]
    exact (norm_bandProj_le A hA _).trans_lt (h₀ π (FinMeasPartition.refines_trans (π₀.refine_left _) href))
  let oneL1 : Ω →₁[μ] ℝ := MeasureTheory.indicatorConstLp 1 MeasurableSet.univ (MeasureTheory.measure_ne_top μ _) (1 : ℝ)
  let m0 : Ω →₁[μ] ℝ := M oneL1
  have hm0_nn : ∀ᵐ t ∂μ, 0 ≤ m0 t := by
    have hone_nn : ∀ᵐ t ∂μ, 0 ≤ oneL1 t :=
      (MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := MeasurableSet.univ)
        (hμs := MeasureTheory.measure_ne_top μ _) (c := (1 : ℝ))).mono fun t ht => by
          rw [ht]; simp
    obtain ⟨g, hgnn, hglim⟩ := hlim_pos oneL1 hone_nn
    have heq : m0 = g := hM_unique hglim
    rw [heq]; exact hgnn
  have hm0_le : ∀ᵐ t ∂μ, m0 t ≤ ‖P‖ := by
    by_contra hnot
    have hpos : 0 < μ {t : Ω | ‖P‖ < m0 t} := by
      by_contra h0
      have hzero : μ {t : Ω | ‖P‖ < m0 t} = 0 := le_antisymm (not_lt.mp h0) zero_le
      exact hnot (MeasureTheory.ae_iff.mpr (by simpa [not_le] using hzero))
    obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < μ {t : Ω | ‖P‖ + 1 / ((n : ℝ) + 1) ≤ m0 t} := by
      have hunion : {t : Ω | ‖P‖ < m0 t} = ⋃ n : ℕ, {t : Ω | ‖P‖ + 1 / ((n : ℝ) + 1) ≤ m0 t} := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro hlt; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt); exact ⟨n, by linarith⟩
        · rintro ⟨n, hn⟩
          have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      rw [hunion] at hpos
      by_contra hall
      have hall' : ∀ n : ℕ, μ {t : Ω | ‖P‖ + 1 / ((n : ℝ) + 1) ≤ m0 t} ≤ 0 :=
        fun n => not_lt.mp fun h => hall ⟨n, h⟩
      have h0 : μ (⋃ n : ℕ, {t : Ω | ‖P‖ + 1 / ((n : ℝ) + 1) ≤ m0 t}) = 0 :=
        MeasureTheory.measure_iUnion_null fun n => le_antisymm (hall' n) zero_le
      exact hpos.ne' h0
    let A := MeasureTheory.toMeasurable μ {t : Ω | ‖P‖ + 1 / ((n : ℝ) + 1) ≤ m0 t}
    have hA_meas : MeasurableSet A := MeasureTheory.measurableSet_toMeasurable μ _
    have hA_ae : ∀ᵐ t ∂μ, t ∈ A → ‖P‖ + 1 / ((n : ℝ) + 1) ≤ m0 t := by
      have hm_meas : MeasureTheory.NullMeasurableSet {t : Ω | ‖P‖ + 1 / ((n : ℝ) + 1) ≤ m0 t} μ :=
        (MeasureTheory.Lp.aestronglyMeasurable m0).aemeasurable.nullMeasurableSet_preimage measurableSet_Ici
      have hdiff : μ (A \ {t : Ω | ‖P‖ + 1 / ((n : ℝ) + 1) ≤ m0 t}) = 0 := by
        rw [MeasureTheory.measure_sdiff (MeasureTheory.subset_toMeasurable μ _) hm_meas
          (MeasureTheory.measure_ne_top μ _), MeasureTheory.measure_toMeasurable, tsub_self]
      have hcompl : ∀ᵐ t ∂μ, t ∉ A \ {t : Ω | ‖P‖ + 1 / ((n : ℝ) + 1) ≤ m0 t} :=
        MeasureTheory.ae_iff.mpr (by
          have hset : {t : Ω | ¬ t ∉ A \ {t : Ω | ‖P‖ + 1 / ((n : ℝ) + 1) ≤ m0 t}} =
              A \ {t : Ω | ‖P‖ + 1 / ((n : ℝ) + 1) ≤ m0 t} := by
            ext t; simp only [Set.mem_ofPred_eq, not_not]
          rw [hset]; exact hdiff)
      exact hcompl.mono fun t ht htA => by by_contra hbad; exact ht ⟨htA, hbad⟩
    have hA_pos : 0 < μ.real A := by
      rw [MeasureTheory.measureReal_def]
      exact ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le hn (MeasureTheory.measure_mono (MeasureTheory.subset_toMeasurable μ _))))
        (MeasureTheory.measure_ne_top μ _)
    have hM_A : M (bandProj A hA_meas oneL1) = bandProj A hA_meas m0 := hM_band hA_meas oneL1
    have hnorm_ge : (‖P‖ + 1 / ((n : ℝ) + 1)) * μ.real A ≤ ‖M (bandProj A hA_meas oneL1)‖ := by
      rw [hM_A, bandProj_norm_eq_setIntegral]
      have h1 : (‖P‖ + 1 / ((n : ℝ) + 1)) * μ.real A = ∫ _t in A, (‖P‖ + 1 / ((n : ℝ) + 1)) ∂μ := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
      rw [h1]
      refine MeasureTheory.setIntegral_mono_ae_restrict MeasureTheory.integrableOn_const
        (MeasureTheory.L1.integrable_coeFn m0).norm.integrableOn ?_
      filter_upwards [MeasureTheory.ae_restrict_of_ae hA_ae, MeasureTheory.ae_restrict_mem hA_meas] with t ht htA
      exact (ht htA).trans ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm)
    have hnorm_le : ‖M (bandProj A hA_meas oneL1)‖ ≤ ‖P‖ * μ.real A := by
      have h1 : ‖bandProj A hA_meas oneL1‖ = μ.real A := by
        rw [bandProj_indicatorConst hA_meas MeasurableSet.univ (MeasureTheory.measure_ne_top μ _) (1 : ℝ),
          MeasureTheory.norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, Set.inter_univ]
        simp
      exact (hM_norm _).trans_eq (by rw [h1])
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    nlinarith
  let mRaw : Ω → ℝ := (MeasureTheory.Lp.aestronglyMeasurable m0).mk m0
  have hmRaw_meas : Measurable mRaw := (MeasureTheory.Lp.aestronglyMeasurable m0).stronglyMeasurable_mk.measurable
  have hmRaw_ae : (m0 : Ω → ℝ) =ᵐ[μ] mRaw := (MeasureTheory.Lp.aestronglyMeasurable m0).ae_eq_mk
  let m : Ω → ℝ := fun t => max 0 (min ‖P‖ (mRaw t))
  have hm_meas : Measurable m := measurable_const.max (measurable_const.min hmRaw_meas)
  have hm_bounds : ∀ t, 0 ≤ m t ∧ m t ≤ ‖P‖ := fun t =>
    ⟨le_max_left _ _, max_le (norm_nonneg P) (min_le_left _ _)⟩
  have hm_ae : (m0 : Ω → ℝ) =ᵐ[μ] m := by
    filter_upwards [hmRaw_ae, hm0_nn, hm0_le] with t hraw hnn hle
    dsimp only [m]; rw [← hraw, min_eq_right hle, max_eq_right hnn]
  let mulOp := scalarMulL1 (μ := μ) m hm_meas (norm_nonneg P)
    (fun t => by rw [abs_of_nonneg (hm_bounds t).1]; exact (hm_bounds t).2)
  have hM_eq_mul : ∀ f : Ω →₁[μ] ℝ, M f = mulOp f := by
    let Mclm : (Ω →₁[μ] ℝ) →L[ℝ] (Ω →₁[μ] ℝ) :=
      LinearMap.mkContinuous { toFun := M, map_add' := hM_add, map_smul' := hM_smul } ‖P‖ hM_norm
    suffices h : Mclm = mulOp from fun f => congrArg (fun L => L f) h
    refine ContinuousLinearMap.ext fun f => ?_
    refine MeasureTheory.Lp.induction (μ := μ) (p := 1) ENNReal.one_ne_top
      (motive := fun g => Mclm g = mulOp g) ?_ ?_ ?_ f
    · intro c s hs hμs
      have h1 : MeasureTheory.indicatorConstLp 1 hs hμs.ne c =
          c • bandProj s hs oneL1 := by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hμs.ne) (c := c),
          MeasureTheory.Lp.coeFn_smul c (bandProj s hs oneL1), bandProj_coeFn s hs oneL1,
          MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := MeasurableSet.univ)
            (hμs := MeasureTheory.measure_ne_top μ _) (c := (1 : ℝ))] with t h1 h2 h3 h4
        have h4' : (oneL1 : Ω → ℝ) t = 1 := by
          change (MeasureTheory.indicatorConstLp (μ := μ) 1 MeasurableSet.univ
            (MeasureTheory.measure_ne_top μ _) (1 : ℝ) : Ω → ℝ) t = 1
          rw [h4, Set.indicator_univ]
        rw [h1, h2, Pi.smul_apply, h3]
        by_cases ht : t ∈ s <;> simp [ht, h4']
      change Mclm (MeasureTheory.indicatorConstLp 1 hs hμs.ne c) =
        mulOp (MeasureTheory.indicatorConstLp 1 hs hμs.ne c)
      rw [h1, map_smul, map_smul]
      congr 1
      change M (bandProj s hs oneL1) = mulOp (bandProj s hs oneL1)
      rw [hM_band hs oneL1, MeasureTheory.Lp.ext_iff]
      filter_upwards [bandProj_coeFn s hs m0, scalarMulL1_coeFn m hm_meas (norm_nonneg P) _ (bandProj s hs oneL1),
        bandProj_coeFn s hs oneL1,
        MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := MeasurableSet.univ)
          (hμs := MeasureTheory.measure_ne_top μ _) (c := (1 : ℝ)), hm_ae] with t h1 h2 h3 h4 h5
      have h4' : (oneL1 : Ω → ℝ) t = 1 := by
        change (MeasureTheory.indicatorConstLp (μ := μ) 1 MeasurableSet.univ
          (MeasureTheory.measure_ne_top μ _) (1 : ℝ) : Ω → ℝ) t = 1
        rw [h4, Set.indicator_univ]
      rw [h1, h2, h3]
      by_cases ht : t ∈ s <;> simp [ht, h4', h5]
    · intro f₁ f₂ _ _ _ h1 h2
      rw [map_add, map_add, h1, h2]
    · exact isClosed_eq Mclm.continuous mulOp.continuous
  refine ⟨m, hm_meas, hm_bounds, fun f ε hε => ?_⟩
  obtain ⟨π₀, hπ₀⟩ := hM_lim f ε hε
  refine ⟨π₀, fun π href => ?_⟩
  rw [← hM_eq_mul f]
  exact hπ₀ π href

/-- Signed corollary of Lemmas 4.1 & 4.2: every bounded operator `T` on `L₁(μ, ℝ)` (`μ` finite)
admits a bounded measurable diagonal multiplier `m_T` with `|m_T(t)| ≤ ‖T‖` everywhere
such that `D_π(T) f → m_T · f` in `L₁(μ, ℝ)` along finite measurable partitions `π`
(almost-everywhere uniqueness of `m_T` is proved separately in `l1_partition_limit_ae_eq`). -/
theorem l1_scalar_op_partition_limit (T : (Ω →₁[μ] ℝ) →L[ℝ] (Ω →₁[μ] ℝ)) :
    ∃ (m : Ω → ℝ) (hm : Measurable m) (hbd : ∀ t, |m t| ≤ ‖T‖),
      ∀ (f : Ω →₁[μ] ℝ) (ε : ℝ), 0 < ε →
        ∃ π₀ : FinMeasPartition Ω, ∀ π : FinMeasPartition Ω, π₀.Refines π →
          ‖partComp π T f - scalarMulL1 m hm (norm_nonneg T) hbd f‖ < ε := by
  obtain ⟨Tp, Tn, hT, hTp, hTn⟩ := l1_scalar_operator_pos_decomp T
  obtain ⟨mp, hmp, hbdp, hlimp⟩ := l1_positive_partition_limit Tp hTp
  obtain ⟨mn, hmn, hbdn, hlimn⟩ := l1_positive_partition_limit Tn hTn
  let m0 : Ω → ℝ := fun t => mp t - mn t
  have hm0_meas : Measurable m0 := hmp.sub hmn
  have hm0_bd : ∀ t, |m0 t| ≤ ‖Tp‖ + ‖Tn‖ := fun t => by
    dsimp only [m0]
    calc |mp t - mn t| ≤ |mp t| + |mn t| := abs_sub _ _
      _ = mp t + mn t := by rw [abs_of_nonneg (hbdp t).1, abs_of_nonneg (hbdn t).1]
      _ ≤ ‖Tp‖ + ‖Tn‖ := add_le_add (hbdp t).2 (hbdn t).2
  let M0 := scalarMulL1 (μ := μ) m0 hm0_meas (add_nonneg (norm_nonneg Tp) (norm_nonneg Tn)) hm0_bd
  have hM0_lim : ∀ (f : Ω →₁[μ] ℝ) (ε : ℝ), 0 < ε →
      ∃ π₀ : FinMeasPartition Ω, ∀ π : FinMeasPartition Ω, π₀.Refines π → ‖partComp π T f - M0 f‖ < ε := by
    intro f ε hε
    obtain ⟨π₁, h₁⟩ := hlimp f (ε / 2) (half_pos hε)
    obtain ⟨π₂, h₂⟩ := hlimn f (ε / 2) (half_pos hε)
    refine ⟨π₁.refine π₂, fun π href => ?_⟩
    have hsplit : partComp π T f - M0 f =
        (partComp π Tp f - scalarMulL1 mp hmp (norm_nonneg Tp) (fun t => by rw [abs_of_nonneg (hbdp t).1]; exact (hbdp t).2) f) -
        (partComp π Tn f - scalarMulL1 mn hmn (norm_nonneg Tn) (fun t => by rw [abs_of_nonneg (hbdn t).1]; exact (hbdn t).2) f) := by
      have hTpart : partComp π T f = partComp π Tp f - partComp π Tn f := by
        rw [hT, sub_eq_add_neg, partComp_add, ← neg_one_smul ℝ Tn, partComp_smul, neg_one_smul ℝ (partComp π Tn)]
        simp only [add_apply, neg_apply, sub_eq_add_neg]
      have hMsplit : M0 f =
          scalarMulL1 mp hmp (norm_nonneg Tp) (fun t => by rw [abs_of_nonneg (hbdp t).1]; exact (hbdp t).2) f -
          scalarMulL1 mn hmn (norm_nonneg Tn) (fun t => by rw [abs_of_nonneg (hbdn t).1]; exact (hbdn t).2) f := by
        let Mp := scalarMulL1 (μ := μ) mp hmp (norm_nonneg Tp) (fun t => by rw [abs_of_nonneg (hbdp t).1]; exact (hbdp t).2)
        let Mn := scalarMulL1 (μ := μ) mn hmn (norm_nonneg Tn) (fun t => by rw [abs_of_nonneg (hbdn t).1]; exact (hbdn t).2)
        change M0 f = Mp f - Mn f
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [scalarMulL1_coeFn m0 hm0_meas _ hm0_bd f,
          MeasureTheory.Lp.coeFn_sub (Mp f) (Mn f), scalarMulL1_coeFn mp hmp _ _ f,
          scalarMulL1_coeFn mn hmn _ _ f] with t h1 h2 h3 h4
        rw [h1, h2, Pi.sub_apply, h3, h4]; dsimp only [m0]; ring
      rw [hTpart, hMsplit]; abel
    rw [hsplit]
    have hlt1 := h₁ π (FinMeasPartition.refines_trans (π₁.refine_left π₂) href)
    have hlt2 := h₂ π (FinMeasPartition.refines_trans (π₁.refine_right π₂) href)
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hM0_norm : ∀ f : Ω →₁[μ] ℝ, ‖M0 f‖ ≤ ‖T‖ * ‖f‖ := fun f => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨π₀, hπ₀⟩ := hM0_lim f ε hε
    have h1 := hπ₀ π₀ π₀.refines_refl
    have h2 : ‖partComp π₀ T f‖ ≤ ‖T‖ * ‖f‖ :=
      ((partComp π₀ T).le_opNorm f).trans (mul_le_mul_of_nonneg_right (norm_partComp_le π₀ T) (norm_nonneg f))
    have htri := norm_sub_le (partComp π₀ T f) (partComp π₀ T f - M0 f)
    rw [sub_sub_cancel] at htri; linarith
  -- Deduce `|m0 t| ≤ ‖T‖` a.e. and clamp pointwise to `[-‖T‖, ‖T‖]`.
  have hm0_ae_le : ∀ᵐ t ∂μ, |m0 t| ≤ ‖T‖ := by
    by_contra hnot
    have hpos : 0 < μ {t : Ω | ‖T‖ < |m0 t|} := by
      by_contra h0
      have hzero : μ {t : Ω | ‖T‖ < |m0 t|} = 0 := le_antisymm (not_lt.mp h0) zero_le
      exact hnot (MeasureTheory.ae_iff.mpr (by simpa [not_le] using hzero))
    obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < μ {t : Ω | ‖T‖ + 1 / ((n : ℝ) + 1) ≤ |m0 t|} := by
      have hunion : {t : Ω | ‖T‖ < |m0 t|} = ⋃ n : ℕ, {t : Ω | ‖T‖ + 1 / ((n : ℝ) + 1) ≤ |m0 t|} := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro hlt; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt); exact ⟨n, by linarith⟩
        · rintro ⟨n, hn⟩
          have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      rw [hunion] at hpos
      by_contra hall
      have hall' : ∀ n : ℕ, μ {t : Ω | ‖T‖ + 1 / ((n : ℝ) + 1) ≤ |m0 t|} ≤ 0 :=
        fun n => not_lt.mp fun h => hall ⟨n, h⟩
      have h0 : μ (⋃ n : ℕ, {t : Ω | ‖T‖ + 1 / ((n : ℝ) + 1) ≤ |m0 t|}) = 0 :=
        MeasureTheory.measure_iUnion_null fun n => le_antisymm (hall' n) zero_le
      exact hpos.ne' h0
    let A : Set Ω := {t : Ω | ‖T‖ + 1 / ((n : ℝ) + 1) ≤ |m0 t|}
    have hA_meas : MeasurableSet A := measurableSet_le measurable_const (continuous_abs.measurable.comp hm0_meas)
    have hA_pos : 0 < μ.real A := ENNReal.toReal_pos hn.ne' (MeasureTheory.measure_ne_top μ _)
    let fA : Ω →₁[μ] ℝ := MeasureTheory.indicatorConstLp 1 hA_meas (MeasureTheory.measure_ne_top μ _) (1 : ℝ)
    have hfA_norm : ‖fA‖ = μ.real A := by
      rw [MeasureTheory.norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]; simp
    have hge : (‖T‖ + 1 / ((n : ℝ) + 1)) * μ.real A ≤ ‖M0 fA‖ := by
      rw [MeasureTheory.L1.norm_eq_integral_norm]
      have hcongr : ∫ t, ‖M0 fA t‖ ∂μ = ∫ t in A, |m0 t| ∂μ := by
        calc ∫ t, ‖M0 fA t‖ ∂μ = ∫ t, A.indicator (fun s => |m0 s|) t ∂μ :=
              MeasureTheory.integral_congr_ae <| by
                filter_upwards [scalarMulL1_coeFn m0 hm0_meas _ hm0_bd fA,
                  MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hA_meas)
                    (hμs := MeasureTheory.measure_ne_top μ _) (c := (1 : ℝ))] with t h1 h2
                rw [h1, h2]
                by_cases ht : t ∈ A <;> simp [ht]
          _ = ∫ t in A, |m0 t| ∂μ := MeasureTheory.integral_indicator hA_meas
      rw [hcongr]
      have h1 : (‖T‖ + 1 / ((n : ℝ) + 1)) * μ.real A = ∫ _t in A, (‖T‖ + 1 / ((n : ℝ) + 1)) ∂μ := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
      rw [h1]
      refine MeasureTheory.setIntegral_mono_ae_restrict MeasureTheory.integrableOn_const
        (by
          refine (MeasureTheory.integrableOn_const (C := ‖Tp‖ + ‖Tn‖)).mono'
            (continuous_abs.measurable.comp hm0_meas).aestronglyMeasurable ?_
          filter_upwards with t; rw [Real.norm_eq_abs, abs_abs]; exact hm0_bd t) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem hA_meas] with t ht; exact ht
    have hle : ‖M0 fA‖ ≤ ‖T‖ * μ.real A := (hM0_norm fA).trans_eq (by rw [hfA_norm])
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    nlinarith
  let m : Ω → ℝ := fun t => max (-‖T‖) (min ‖T‖ (m0 t))
  have hm_meas : Measurable m := measurable_const.max (measurable_const.min hm0_meas)
  have hm_bd : ∀ t, |m t| ≤ ‖T‖ := fun t => abs_le.mpr
    ⟨le_max_left _ _, max_le (neg_le_self (norm_nonneg T)) (min_le_left _ _)⟩
  have hm_ae : m =ᵐ[μ] m0 := hm0_ae_le.mono fun t ht => by
    dsimp only [m]
    rw [min_eq_right (abs_le.mp ht).2, max_eq_right (abs_le.mp ht).1]
  have hMeq : ∀ f : Ω →₁[μ] ℝ, scalarMulL1 (μ := μ) m hm_meas (norm_nonneg T) hm_bd f = M0 f := fun f => by
    rw [MeasureTheory.Lp.ext_iff]
    filter_upwards [scalarMulL1_coeFn m hm_meas (norm_nonneg T) hm_bd f,
      scalarMulL1_coeFn m0 hm0_meas _ hm0_bd f, hm_ae] with t h1 h2 h3
    rw [h1, h2, h3]
  refine ⟨m, hm_meas, hm_bd, fun f ε hε => ?_⟩
  obtain ⟨π₀, hπ₀⟩ := hM0_lim f ε hε
  exact ⟨π₀, fun π href => by rw [hMeq f]; exact hπ₀ π href⟩

/-- Uniqueness a.e. of the partition-compression multiplier on a finite measure space. -/
theorem l1_partition_limit_ae_eq {T : (Ω →₁[μ] ℝ) →L[ℝ] (Ω →₁[μ] ℝ)}
    {m₁ m₂ : Ω → ℝ} (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hbd₁ : ∀ t, |m₁ t| ≤ C₁) (hbd₂ : ∀ t, |m₂ t| ≤ C₂)
    (hlim₁ : ∀ (f : Ω →₁[μ] ℝ) (ε : ℝ), 0 < ε →
      ∃ π₀ : FinMeasPartition Ω, ∀ π, π₀.Refines π → ‖partComp π T f - scalarMulL1 m₁ hm₁ hC₁ hbd₁ f‖ < ε)
    (hlim₂ : ∀ (f : Ω →₁[μ] ℝ) (ε : ℝ), 0 < ε →
      ∃ π₀ : FinMeasPartition Ω, ∀ π, π₀.Refines π → ‖partComp π T f - scalarMulL1 m₂ hm₂ hC₂ hbd₂ f‖ < ε) :
    m₁ =ᵐ[μ] m₂ := by
  let oneL1 : Ω →₁[μ] ℝ := MeasureTheory.indicatorConstLp 1 MeasurableSet.univ (MeasureTheory.measure_ne_top μ _) (1 : ℝ)
  have heq : scalarMulL1 m₁ hm₁ hC₁ hbd₁ oneL1 = scalarMulL1 m₂ hm₂ hC₂ hbd₂ oneL1 := by
    refine eq_of_sub_eq_zero (norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)))
    rw [zero_add]
    obtain ⟨π₁, h₁⟩ := hlim₁ oneL1 (ε / 2) (half_pos hε)
    obtain ⟨π₂, h₂⟩ := hlim₂ oneL1 (ε / 2) (half_pos hε)
    let σ := π₁.refine π₂
    have hsplit : scalarMulL1 m₁ hm₁ hC₁ hbd₁ oneL1 - scalarMulL1 m₂ hm₂ hC₂ hbd₂ oneL1 =
        (partComp σ T oneL1 - scalarMulL1 m₂ hm₂ hC₂ hbd₂ oneL1) -
        (partComp σ T oneL1 - scalarMulL1 m₁ hm₁ hC₁ hbd₁ oneL1) := by abel
    rw [hsplit]
    exact (norm_sub_le _ _).trans (by linarith [h₁ σ (π₁.refine_left π₂), h₂ σ (π₁.refine_right π₂)])
  filter_upwards [scalarMulL1_coeFn m₁ hm₁ hC₁ hbd₁ oneL1,
    scalarMulL1_coeFn m₂ hm₂ hC₂ hbd₂ oneL1,
    show (scalarMulL1 m₁ hm₁ hC₁ hbd₁ oneL1 : Ω → ℝ) =ᵐ[μ] scalarMulL1 m₂ hm₂ hC₂ hbd₂ oneL1 from by rw [heq],
    MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := MeasurableSet.univ)
      (hμs := MeasureTheory.measure_ne_top μ _) (c := (1 : ℝ))] with t h1 h2 h3 h4
  simp only [Set.indicator_univ] at h4
  have h1' : m₁ t * 1 = m₂ t * 1 := by
    rw [← h4, ← h1, h3, h2]
  simpa using h1'

end KantorovichLemma

end SecondNumericalIndexHilbertFunctionSpaces
