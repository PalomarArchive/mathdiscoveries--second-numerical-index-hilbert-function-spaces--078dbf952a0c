/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexHilbertFunctionSpaces
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Sanity Theorems for `SecondNumericalIndexHilbertFunctionSpaces` (`Challenge.lean`)

Named theorems only, with zero `sorry` and zero `native_decide`:
1. One canonical hypothesis-satisfiability witness (`∃ b₁, …, ∃ bₙ, True`) for every
   binder-bearing compared theorem in `Challenge.lean` (all 30 binder-bearing theorems;
   `cl05_unit_interval_complex_separation` and `cl07_c_l2_positivity` have zero outer binders).
2. Affirmative and negative calibration tests exercising every public specification
   definition in `Defs.lean` / `Challenge.lean`.

Generated and checked by AI systems.
-/

@[expose] public section

open scoped MeasureTheory ENNReal NNReal

namespace SecondNumericalIndexHilbertFunctionSpaces

/-! ### Internal Concrete Witness Helpers -/

private theorem rank_complex_ge_two : (2 : Cardinal) ≤ Module.rank ℝ ℂ := by
  have hli : LinearIndependent ℝ ![(1 : ℂ), Complex.I] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : (g 0 : ℂ) + (g 1 : ℂ) * Complex.I = 0 := by
      simpa [Fin.sum_univ_two, Complex.real_smul] using hg
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp at hre him
    intro i; fin_cases i; exacts [hre, him]
  simpa using hli.cardinal_le_rank

private theorem not_finiteDimensional_ell2Real : ¬ FiniteDimensional ℝ Ell2Real := by
  intro hfin
  let n := Module.finrank ℝ Ell2Real
  let e : Fin (n + 1) → Ell2Real := fun k => lp.single 2 (k : ℕ) (1 : ℝ)
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hval : (∑ j : Fin (n + 1), g j • e j) (i : ℕ) = 0 := by rw [hg]; rfl
    have hsum : ∀ s : Finset (Fin (n + 1)),
        (∑ j ∈ s, g j • e j) (i : ℕ) = ∑ j ∈ s, g j * (e j) (i : ℕ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply,
          lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ih]
    rw [hsum Finset.univ, Finset.sum_eq_single i] at hval
    · have h1 : (e i) (i : ℕ) = 1 := by dsimp only [e]; rw [lp.single_apply]; simp
      rw [h1, mul_one] at hval; exact hval
    · intro j _ hji
      have h0 : (e j) (i : ℕ) = 0 := by
        dsimp only [e]; rw [lp.single_apply]
        exact Pi.single_eq_of_ne (fun h => hji (Fin.ext h.symm)) _
      rw [h0, mul_zero]
    · intro hni; exact absurd (Finset.mem_univ i) hni
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  omega

private theorem unit_interval_zero_gDelta_notOpen :
    let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    IsGδ ({t₀} : Set (Set.Icc (0 : ℝ) 1)) ∧ ¬ IsOpen ({t₀} : Set (Set.Icc (0 : ℝ) 1)) := by
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  refine ⟨IsClosed.isGδ isClosed_singleton, fun hopen => ?_⟩
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨r, hrpos, hball⟩ := hopen t₀ rfl
  let s : ℝ := min (1 / 2) (r / 2)
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min (by norm_num) (by linarith), (min_le_left _ _).trans (by norm_num)⟩
  have hdist : dist (⟨s, hs_mem⟩ : Set.Icc (0 : ℝ) 1) t₀ < r := by
    change |s - 0| < r
    rw [sub_zero, abs_of_nonneg hs_mem.1]
    exact (min_le_right _ _).trans_lt (by linarith)
  have hEq : (⟨s, hs_mem⟩ : Set.Icc (0 : ℝ) 1) = t₀ := hball hdist
  have hs0 : s = 0 := congrArg Subtype.val hEq
  have hs_pos : 0 < s := lt_min (by norm_num) (by linarith)
  linarith

private theorem ae_eq_count_bool_imp_all {α : Type*} {φ ψ : Bool → α}
    (h : φ =ᵐ[MeasureTheory.Measure.count] ψ) (b : Bool) : φ b = ψ b := by
  by_contra hne
  have h0 : MeasureTheory.Measure.count {x : Bool | ¬ φ x = ψ x} = 0 :=
    MeasureTheory.ae_iff.mp h
  have hsub : ({b} : Set Bool) ⊆ {x : Bool | ¬ φ x = ψ x} := Set.singleton_subset_iff.mpr hne
  have hle := MeasureTheory.measure_mono (μ := MeasureTheory.Measure.count) hsub
  rw [h0, nonpos_iff_eq_zero, MeasureTheory.Measure.count_singleton'] at hle
  · simp at hle
  · exact MeasurableSet.singleton b

private theorem isFiniteMeasure_count_bool :
    MeasureTheory.IsFiniteMeasure (MeasureTheory.Measure.count : MeasureTheory.Measure Bool) :=
  ⟨by
    rw [MeasureTheory.Measure.count_apply_finite Set.univ Set.finite_univ]
    exact ENNReal.natCast_lt_top _⟩

private theorem isFiniteMeasure_count_unit :
    MeasureTheory.IsFiniteMeasure (MeasureTheory.Measure.count : MeasureTheory.Measure Unit) :=
  ⟨by
    rw [MeasureTheory.Measure.count_apply_finite Set.univ Set.finite_univ]
    exact ENNReal.natCast_lt_top _⟩

private theorem rank_bool_Linf_ge_two :
    (2 : Cardinal) ≤ Module.rank ℝ
      (MeasureTheory.Lp ℝ ⊤ (MeasureTheory.Measure.count : MeasureTheory.Measure Bool)) := by
  let g0 : Bool → ℝ := fun b => if b then 0 else 1
  let g1 : Bool → ℝ := fun b => if b then 1 else 0
  have hm0 : MeasureTheory.MemLp g0 ⊤ (MeasureTheory.Measure.count : MeasureTheory.Measure Bool) :=
    MeasureTheory.memLp_top_of_bound
      (measurable_of_countable g0).stronglyMeasurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun b => by cases b <;> norm_num [g0])
  have hm1 : MeasureTheory.MemLp g1 ⊤ (MeasureTheory.Measure.count : MeasureTheory.Measure Bool) :=
    MeasureTheory.memLp_top_of_bound
      (measurable_of_countable g1).stronglyMeasurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun b => by cases b <;> norm_num [g1])
  let f0 := hm0.toLp g0
  let f1 := hm1.toLp g1
  have hli : LinearIndependent ℝ ![f0, f1] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (c 0 • f0 + c 1 • f1 : MeasureTheory.Lp ℝ ⊤ MeasureTheory.Measure.count) = 0 := by
      simpa [Fin.sum_univ_two] using hc
    have hae : (fun b => c 0 * g0 b + c 1 * g1 b) =ᵐ[MeasureTheory.Measure.count] fun _ => (0 : ℝ) := by
      filter_upwards [MeasureTheory.Lp.coeFn_add (c 0 • f0) (c 1 • f1),
        MeasureTheory.Lp.coeFn_smul (c 0) f0, MeasureTheory.Lp.coeFn_smul (c 1) f1,
        hm0.coeFn_toLp, hm1.coeFn_toLp,
        show (⇑(c 0 • f0 + c 1 • f1) : Bool → ℝ) =ᵐ[MeasureTheory.Measure.count]
          (0 : MeasureTheory.Lp ℝ ⊤ MeasureTheory.Measure.count) from by rw [hsum],
        MeasureTheory.Lp.coeFn_zero ℝ ⊤ (MeasureTheory.Measure.count : MeasureTheory.Measure Bool)]
        with b hadd hs0 hs1 h0 h1 hzero hz
      have hlhs : (c 0 • f0 + c 1 • f1) b = c 0 * g0 b + c 1 * g1 b := by
        rw [hadd, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h0, h1]
      rw [← hlhs, hzero, hz]; rfl
    have hc0 : c 0 = 0 := by simpa [g0, g1] using ae_eq_count_bool_imp_all hae false
    have hc1 : c 1 = 0 := by simpa [g0, g1] using ae_eq_count_bool_imp_all hae true
    intro i; fin_cases i; exacts [hc0, hc1]
  simpa using hli.cardinal_le_rank

private theorem rank_bool_L1_ge_two :
    (2 : Cardinal) ≤ Module.rank ℝ
      (Bool →₁[(MeasureTheory.Measure.count : MeasureTheory.Measure Bool)] ℝ) := by
  haveI := isFiniteMeasure_count_bool
  let g0 : Bool → ℝ := fun b => if b then 0 else 1
  let g1 : Bool → ℝ := fun b => if b then 1 else 0
  have hm0 : MeasureTheory.MemLp g0 1 (MeasureTheory.Measure.count : MeasureTheory.Measure Bool) :=
    (MeasureTheory.memLp_top_of_bound
      (measurable_of_countable g0).stronglyMeasurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun b => by cases b <;> norm_num [g0])).mono_exponent le_top
  have hm1 : MeasureTheory.MemLp g1 1 (MeasureTheory.Measure.count : MeasureTheory.Measure Bool) :=
    (MeasureTheory.memLp_top_of_bound
      (measurable_of_countable g1).stronglyMeasurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun b => by cases b <;> norm_num [g1])).mono_exponent le_top
  let f0 := hm0.toLp g0
  let f1 := hm1.toLp g1
  have hli : LinearIndependent ℝ ![f0, f1] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : (c 0 • f0 + c 1 • f1 : Bool →₁[MeasureTheory.Measure.count] ℝ) = 0 := by
      simpa [Fin.sum_univ_two] using hc
    have hae : (fun b => c 0 * g0 b + c 1 * g1 b) =ᵐ[MeasureTheory.Measure.count] fun _ => (0 : ℝ) := by
      filter_upwards [MeasureTheory.Lp.coeFn_add (c 0 • f0) (c 1 • f1),
        MeasureTheory.Lp.coeFn_smul (c 0) f0, MeasureTheory.Lp.coeFn_smul (c 1) f1,
        hm0.coeFn_toLp, hm1.coeFn_toLp,
        show (⇑(c 0 • f0 + c 1 • f1) : Bool → ℝ) =ᵐ[MeasureTheory.Measure.count]
          (0 : Bool →₁[MeasureTheory.Measure.count] ℝ) from by rw [hsum],
        MeasureTheory.Lp.coeFn_zero ℝ 1 (MeasureTheory.Measure.count : MeasureTheory.Measure Bool)]
        with b hadd hs0 hs1 h0 h1 hzero hz
      have hlhs : (c 0 • f0 + c 1 • f1) b = c 0 * g0 b + c 1 * g1 b := by
        rw [hadd, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h0, h1]
      rw [← hlhs, hzero, hz]; rfl
    have hc0 : c 0 = 0 := by simpa [g0, g1] using ae_eq_count_bool_imp_all hae false
    have hc1 : c 1 = 0 := by simpa [g0, g1] using ae_eq_count_bool_imp_all hae true
    intro i; fin_cases i; exacts [hc0, hc1]
  simpa using hli.cardinal_le_rank

private theorem rank_unit_L1_eq_one :
    Module.rank ℝ
      (Unit →₁[(MeasureTheory.Measure.count : MeasureTheory.Measure Unit)] ℝ) = 1 := by
  haveI := isFiniteMeasure_count_unit
  let μ : MeasureTheory.Measure Unit := MeasureTheory.Measure.count
  have hμ1 : μ.real Set.univ = 1 := by
    change (MeasureTheory.Measure.count (Set.univ : Set Unit)).toReal = 1
    rw [MeasureTheory.Measure.count_apply_finite Set.univ Set.finite_univ]
    simp
  let e : (Unit →₁[μ] ℝ) ≃ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ t, f t ∂μ
      map_add' := fun f g => by
        rw [← MeasureTheory.integral_add (MeasureTheory.L1.integrable_coeFn f) (MeasureTheory.L1.integrable_coeFn g)]
        exact MeasureTheory.integral_congr_ae (MeasureTheory.Lp.coeFn_add f g)
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← MeasureTheory.integral_const_mul]
        exact MeasureTheory.integral_congr_ae (MeasureTheory.Lp.coeFn_smul c f)
      invFun := fun r => (MeasureTheory.memLp_const r).toLp (fun _ => r)
      left_inv := fun f => by
        rw [MeasureTheory.Lp.ext_iff]
        have hfconst : ∀ t : Unit, f t = f () := fun t => by cases t; rfl
        have hint : ∫ t, f t ∂μ = f () := by
          have : (fun t : Unit => f t) = fun _ => f () := funext hfconst
          rw [this, MeasureTheory.integral_const, smul_eq_mul, hμ1, one_mul]
        filter_upwards [(MeasureTheory.memLp_const (∫ t, f t ∂μ)).coeFn_toLp] with t ht
        rw [ht, hint, hfconst t]
      right_inv := fun r => by
        dsimp only
        rw [MeasureTheory.integral_congr_ae (MeasureTheory.memLp_const r).coeFn_toLp,
          MeasureTheory.integral_const, smul_eq_mul, hμ1, one_mul] }
  rw [e.rank_eq, Module.rank_self]

/-! ## 1. Canonical Hypothesis-Satisfiability Witnesses for All Binder-Bearing Compared Theorems -/

theorem cl01_c0_nonvacuous :
    ∃ (Γ : Type) (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (_ : (2 : Cardinal) ≤ Module.rank ℝ H), True :=
  ⟨Bool, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    rank_complex_ge_two, trivial⟩

theorem cl01_ellInf_nonvacuous :
    ∃ (Γ : Type) (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (_ : (2 : Cardinal) ≤ Module.rank ℝ H), True :=
  ⟨Bool, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    rank_complex_ge_two, trivial⟩

theorem cl01_ell1_nonvacuous :
    ∃ (Γ : Type) (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (_ : (2 : Cardinal) ≤ Module.rank ℝ H), True :=
  ⟨Bool, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    rank_complex_ge_two, trivial⟩

theorem cl01_singleton_nonvacuous :
    ∃ (Γ : Type) (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : Unique Γ) (_ : Nontrivial H), True :=
  ⟨Unit, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, trivial⟩

theorem cl01_finite_K_nonvacuous :
    ∃ (K : Type) (H : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : Finite K) (_ : Nontrivial K) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : (2 : Cardinal) ≤ Module.rank ℝ H), True :=
  ⟨Bool, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, rank_complex_ge_two, trivial⟩

theorem cl01_stoneCech_nonvacuous :
    ∃ (Γ : Type) (H : Type) (_ : TopologicalSpace Γ) (_ : DiscreteTopology Γ) (_ : Nontrivial Γ)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : FiniteDimensional ℝ H) (_ : (2 : Cardinal) ≤ Module.rank ℝ H), True :=
  ⟨Bool, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, rank_complex_ge_two, trivial⟩

theorem cl02_universal_upper_nonvacuous :
    ∃ (K : Type) (H : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : Nontrivial K) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : (2 : Cardinal) ≤ Module.rank ℝ H), True :=
  ⟨Bool, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, rank_complex_ge_two, trivial⟩

theorem continuousMap_secondNumericalIndex_ge_half_nonvacuous :
    ∃ (K : Type) (H : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : Nonempty K) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : FiniteDimensional ℝ H) (_ : Nontrivial H), True :=
  ⟨Bool, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, trivial⟩

theorem cl02_extremally_disconnected_nonvacuous :
    ∃ (K : Type) (H : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : Nonempty K) (_ : ExtremallyDisconnected K) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H) (_ : FiniteDimensional ℝ H)
      (_ : (2 : Cardinal) ≤ Module.rank ℝ H), True :=
  ⟨Bool, ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨fun U _ => isOpen_discrete (closure U)⟩,
    inferInstance, inferInstance, inferInstance, inferInstance, rank_complex_ge_two, trivial⟩

theorem cl02_Linfty_sigmaFinite_nonvacuous :
    ∃ (Ω : Type) (H : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.SigmaFinite μ) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : FiniteDimensional ℝ H)
      (_ : (2 : Cardinal) ≤ Module.rank ℝ H)
      (_ : (2 : Cardinal) ≤ Module.rank ℝ (MeasureTheory.Lp ℝ ⊤ μ)), True := by
  haveI := isFiniteMeasure_count_bool
  exact ⟨Bool, ℂ, inferInstance, MeasureTheory.Measure.count, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, rank_complex_ge_two, rank_bool_Linf_ge_two, trivial⟩

theorem cl02_complex_Linfty_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.SigmaFinite μ)
      (_ : (2 : Cardinal) ≤ Module.rank ℝ (MeasureTheory.Lp ℝ ⊤ μ)), True := by
  haveI := isFiniteMeasure_count_bool
  exact ⟨Bool, inferInstance, MeasureTheory.Measure.count, inferInstance,
    rank_bool_Linf_ge_two, trivial⟩

theorem cl03_retraction_criterion_nonvacuous :
    ∃ (K : Type) (H : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : Nonempty K) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : FiniteDimensional ℝ H)
      (_ : (2 : Cardinal) ≤ Module.rank ℝ H)
      (F : Set K) (_ : IsClosed F) (_ : ¬ IsCStarEmbedded Fᶜ)
      (_ :
        (∃ r : C(K, K), (∀ t, r t ∈ F) ∧ (∀ t ∈ F, r t = t)) ∨
        (∃ E : C(K, H) →L[ℝ] C(K, H),
          ‖E‖ ≤ 1 ∧ (∀ x t, t ∈ F → E x t = x t) ∧
          (∀ x (v : H), (∀ t ∈ F, x t = v) → ∀ t, E x t = v))), True := by
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  obtain ⟨hg, hni⟩ := unit_interval_zero_gDelta_notOpen
  have hnotCStar : ¬ IsCStarEmbedded ({t₀}ᶜ : Set (Set.Icc (0 : ℝ) 1)) :=
    (nonIsolated_gDelta_gives_half (H := ℂ) rank_complex_ge_two hg hni).1
  have hret : ∃ r : C(Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 1),
      (∀ t, r t ∈ ({t₀} : Set (Set.Icc (0 : ℝ) 1))) ∧
      (∀ t ∈ ({t₀} : Set (Set.Icc (0 : ℝ) 1)), r t = t) :=
    ⟨ContinuousMap.const _ t₀, fun _ => rfl, fun _ ht => ht.symm⟩
  exact ⟨Set.Icc (0 : ℝ) 1, ℂ, inferInstance, inferInstance, inferInstance, ⟨t₀⟩,
    inferInstance, inferInstance, inferInstance, inferInstance, rank_complex_ge_two,
    {t₀}, isClosed_singleton, hnotCStar, Or.inl hret, trivial⟩

theorem nonIsolated_gDelta_gives_half_nonvacuous :
    ∃ (K : Type) (H : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : FiniteDimensional ℝ H) (_ : (2 : Cardinal) ≤ Module.rank ℝ H)
      (t₀ : K) (_ : IsGδ ({t₀} : Set K)) (_ : ¬ IsOpen ({t₀} : Set K)), True := by
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  obtain ⟨hg, hni⟩ := unit_interval_zero_gDelta_notOpen
  exact ⟨Set.Icc (0 : ℝ) 1, ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, rank_complex_ge_two, t₀, hg, hni, trivial⟩

theorem cl03_zfc_witnesses_cubes_onePoint_nonvacuous :
    ∃ (ι : Type) (H : Type) (_ : Uncountable ι) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H) (_ : FiniteDimensional ℝ H)
      (_ : (2 : Cardinal) ≤ Module.rank ℝ H), True :=
  ⟨ℝ, ℂ, not_countable_iff.mp (fun h => Cardinal.not_countable_real (Set.countable_univ_iff.mpr h)),
    inferInstance, inferInstance, inferInstance, inferInstance, rank_complex_ge_two, trivial⟩

theorem cl03_stoneCech_nat_contrast_nonvacuous :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : FiniteDimensional ℝ H)
      (_ : (2 : Cardinal) ≤ Module.rank ℝ H), True :=
  ⟨ℂ, inferInstance, inferInstance, inferInstance, inferInstance, rank_complex_ge_two, trivial⟩

theorem isFSpace_of_isBasicallyDisconnected_nonvacuous :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : IsBasicallyDisconnected X)
      (f : C(X, ℝ)) (g : C(X, ℝ)) (_ : Disjoint {t : X | 0 < f t} {t : X | 0 < g t}), True :=
  ⟨Bool, inferInstance, fun _ => isOpen_discrete _,
    ContinuousMap.const Bool (0 : ℝ), ContinuousMap.const Bool (0 : ℝ),
    by simp [Set.disjoint_left], trivial⟩

theorem isFSpace_no_nonIsolated_gDelta_nonvacuous :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : IsFSpace X) (t₀ : X) (_ : IsGδ ({t₀} : Set X)), True :=
  ⟨Bool, inferInstance, inferInstance, inferInstance,
    isFSpace_of_isBasicallyDisconnected (fun _ => isOpen_discrete _),
    true, (isOpen_discrete _).isGδ, trivial⟩

theorem cl03_basically_disconnected_witness_nonvacuous :
    ∃ (D : Type) (H : Type) (_ : Uncountable D) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H) (_ : FiniteDimensional ℝ H)
      (_ : (2 : Cardinal) ≤ Module.rank ℝ H), True :=
  ⟨ℝ, ℂ, not_countable_iff.mp (fun h => Cardinal.not_countable_real (Set.countable_univ_iff.mpr h)),
    inferInstance, inferInstance, inferInstance, inferInstance, rank_complex_ge_two, trivial⟩

theorem cl04_L1_projection_and_residual_nonvacuous :
    ∃ (Ω : Type) (H : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (_ : (2 : Cardinal) ≤ Module.rank ℝ H), True :=
  ⟨Bool, ℂ, inferInstance, MeasureTheory.Measure.count, inferInstance, inferInstance,
    inferInstance, inferInstance, rank_complex_ge_two, trivial⟩

theorem cl04_L1_upper_bound_nonvacuous :
    ∃ (Ω : Type) (H : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : (2 : Cardinal) ≤ Module.rank ℝ (Ω →₁[μ] ℝ))
      (_ : (2 : Cardinal) ≤ Module.rank ℝ H), True :=
  ⟨Bool, ℂ, inferInstance, MeasureTheory.Measure.count, inferInstance, inferInstance,
    inferInstance, rank_bool_L1_ge_two, rank_complex_ge_two, trivial⟩

theorem cl04_L1_rank_one_nonvacuous :
    ∃ (Ω : Type) (H : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : Nontrivial H) (_ : Module.rank ℝ (Ω →₁[μ] ℝ) = 1), True :=
  ⟨Unit, ℂ, inferInstance, MeasureTheory.Measure.count, inferInstance, inferInstance,
    inferInstance, inferInstance, rank_unit_L1_eq_one, trivial⟩

theorem cl04_L1_exact_index_nonvacuous :
    ∃ (Ω : Type) (H : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (_ : (2 : Cardinal) ≤ Module.rank ℝ H)
      (_ : (2 : Cardinal) ≤ Module.rank ℝ (Ω →₁[μ] ℝ)), True :=
  ⟨Bool, ℂ, inferInstance, MeasureTheory.Measure.count, inferInstance, inferInstance,
    inferInstance, inferInstance, rank_complex_ge_two, rank_bool_L1_ge_two, trivial⟩

theorem cl04_complex_L1_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (_ : (2 : Cardinal) ≤ Module.rank ℝ (Ω →₁[μ] ℝ)), True :=
  ⟨Bool, inferInstance, MeasureTheory.Measure.count, rank_bool_L1_ge_two, trivial⟩

theorem cl05_dual_CKH_isometry_nonvacuous :
    ∃ (K : Type) (H : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : Nontrivial K) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : FiniteDimensional ℝ H)
      (_ : (2 : Cardinal) ≤ Module.rank ℝ H), True :=
  ⟨Bool, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, rank_complex_ge_two, trivial⟩

theorem cl05_dual_CKH_exact_index_nonvacuous :
    ∃ (K : Type) (H : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : Nontrivial K) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : FiniteDimensional ℝ H)
      (_ : (2 : Cardinal) ≤ Module.rank ℝ H), True :=
  ⟨Bool, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, rank_complex_ge_two, trivial⟩

theorem cl05_strict_dual_separation_gDelta_nonvacuous :
    ∃ (K : Type) (H : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : FiniteDimensional ℝ H) (_ : (2 : Cardinal) ≤ Module.rank ℝ H)
      (t₀ : K) (_ : IsGδ ({t₀} : Set K)) (_ : ¬ IsOpen ({t₀} : Set K)), True := by
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  obtain ⟨hg, hni⟩ := unit_interval_zero_gDelta_notOpen
  exact ⟨Set.Icc (0 : ℝ) 1, ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, rank_complex_ge_two, t₀, hg, hni, trivial⟩

theorem cl05_strict_dual_separation_retraction_nonvacuous :
    ∃ (K : Type) (H : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : Nonempty K) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : FiniteDimensional ℝ H)
      (_ : (2 : Cardinal) ≤ Module.rank ℝ H)
      (F : Set K) (_ : IsClosed F) (_ : ¬ IsCStarEmbedded Fᶜ)
      (_ :
        (∃ r : C(K, K), (∀ t, r t ∈ F) ∧ (∀ t ∈ F, r t = t)) ∨
        (∃ E : C(K, H) →L[ℝ] C(K, H),
          ‖E‖ ≤ 1 ∧ (∀ x t, t ∈ F → E x t = x t) ∧
          (∀ x (v : H), (∀ t ∈ F, x t = v) → ∀ t, E x t = v))), True := by
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  obtain ⟨hg, hni⟩ := unit_interval_zero_gDelta_notOpen
  have hnotCStar : ¬ IsCStarEmbedded ({t₀}ᶜ : Set (Set.Icc (0 : ℝ) 1)) :=
    (nonIsolated_gDelta_gives_half (H := ℂ) rank_complex_ge_two hg hni).1
  have hret : ∃ r : C(Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 1),
      (∀ t, r t ∈ ({t₀} : Set (Set.Icc (0 : ℝ) 1))) ∧
      (∀ t ∈ ({t₀} : Set (Set.Icc (0 : ℝ) 1)), r t = t) :=
    ⟨ContinuousMap.const _ t₀, fun _ => rfl, fun _ ht => ht.symm⟩
  exact ⟨Set.Icc (0 : ℝ) 1, ℂ, inferInstance, inferInstance, inferInstance, ⟨t₀⟩,
    inferInstance, inferInstance, inferInstance, inferInstance, rank_complex_ge_two,
    {t₀}, isClosed_singleton, hnotCStar, Or.inl hret, trivial⟩

theorem cl06_lie_algebra_nonvacuous :
    ∃ (K : Type) (H : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : C(K, H) →L[ℝ] C(K, H)), True :=
  ⟨Bool, ℂ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 0, trivial⟩

theorem cl06_infinite_dim_upper_half_nonvacuous :
    ∃ (K : Type) (H : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : Infinite K) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : ¬ FiniteDimensional ℝ H), True :=
  ⟨OnePoint ℕ, Ell2Real, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, not_finiteDimensional_ell2Real, trivial⟩

theorem cl07_strict_breach_nonvacuous :
    ∃ (K : Type) (H : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (t₀ : K) (_ : ¬ IsOpen ({t₀} : Set K)) (_ : IsGδ ({t₀} : Set K))
      (_ : ¬ FiniteDimensional ℝ H), True := by
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  obtain ⟨hg, hni⟩ := unit_interval_zero_gDelta_notOpen
  exact ⟨Set.Icc (0 : ℝ) 1, Ell2Real, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, t₀, hni, hg, not_finiteDimensional_ell2Real, trivial⟩

/-! ## 2. Affirmative and Negative Definition Calibration Tests -/

theorem sanity_isNormingPair_pos :
    IsNormingPair (1 : ℝ) (ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨by norm_num, ContinuousLinearMap.norm_id, rfl⟩

theorem sanity_isNormingPair_neg :
    ¬ IsNormingPair (0 : ℝ) (ContinuousLinearMap.id ℝ ℝ) := by
  rintro ⟨h0, _, _⟩
  norm_num at h0

theorem sanity_numericalRadius_pos :
    numericalRadius (0 : ℝ →L[ℝ] ℝ) = 0 :=
  numericalRadius_zero

theorem sanity_numericalRadius_neg :
    numericalRadius (ContinuousLinearMap.id ℝ ℝ) ≠ 0 := by
  have h1 : (1 : ℝ) ≤ numericalRadius (ContinuousLinearMap.id ℝ ℝ) := by
    simpa using le_numericalRadius (ContinuousLinearMap.id ℝ ℝ) sanity_isNormingPair_pos
  linarith

theorem sanity_quotientNorm_pos :
    quotientNorm (ContinuousLinearMap.id ℝ ℝ) = 1 :=
  quotientNorm_id

theorem sanity_quotientNorm_neg :
    quotientNorm (ContinuousLinearMap.id ℝ ℝ) ≠ 0 := by
  rw [quotientNorm_id]; norm_num

theorem sanity_secondNumericalIndex_pos :
    secondNumericalIndex ℝ = 1 :=
  secondNumericalIndex_hilbert_eq_one

theorem sanity_secondNumericalIndex_neg :
    secondNumericalIndex (lp (fun _ : Bool => ℂ) ⊤) ≠ 1 := by
  rw [(cl01_ellInf (Γ := Bool) (H := ℂ) rank_complex_ge_two).2.2]
  intro h
  have hsq : Real.sqrt (243 / 343) ^ 2 = (1 : ℝ) ^ 2 := congrArg (· ^ 2) h
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

theorem sanity_isSkewAdjoint_pos :
    IsSkewAdjoint (0 : ℂ →L[ℝ] ℂ) := by
  intro u v; simp

theorem sanity_isSkewAdjoint_neg :
    ¬ IsSkewAdjoint (ContinuousLinearMap.id ℝ ℂ) := by
  intro h
  have h1 := h 1 1
  simp at h1
  norm_num at h1

theorem sanity_c0SeqSubspace_pos :
    (0 : lp (fun _ : ℕ => ℝ) ⊤) ∈ c0SeqSubspace ℕ ℝ :=
  (c0SeqSubspace ℕ ℝ).zero_mem

theorem sanity_c0SeqSubspace_neg :
    (⟨fun _ : ℕ => (1 : ℝ), memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; norm_num⟩⟩ :
      lp (fun _ : ℕ => ℝ) ⊤) ∉ c0SeqSubspace ℕ ℝ := by
  intro hmem
  have hlim : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.cofinite (nhds 0) := hmem
  have hconst : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.cofinite (nhds 1) := tendsto_const_nhds
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hconst hlim
  norm_num at h10

theorem sanity_isCStarEmbedded_pos :
    IsCStarEmbedded (Set.univ : Set Bool) := by
  intro b _
  refine ⟨⟨fun t => b ⟨t, trivial⟩, continuous_of_discreteTopology⟩, fun u => rfl⟩

theorem sanity_isCStarEmbedded_neg :
    ¬ IsCStarEmbedded ({(⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)}ᶜ : Set (Set.Icc (0 : ℝ) 1)) := by
  obtain ⟨hg, hni⟩ := unit_interval_zero_gDelta_notOpen
  exact (nonIsolated_gDelta_gives_half (H := ℂ) rank_complex_ge_two hg hni).1

theorem sanity_isBasicallyDisconnected_pos :
    IsBasicallyDisconnected Bool :=
  fun _ => isOpen_discrete _

theorem sanity_isBasicallyDisconnected_neg :
    ¬ IsBasicallyDisconnected (Set.Icc (0 : ℝ) 1) := by
  intro hbd
  have hF : IsFSpace (Set.Icc (0 : ℝ) 1) := isFSpace_of_isBasicallyDisconnected hbd
  obtain ⟨hg, hni⟩ := unit_interval_zero_gDelta_notOpen
  exact hni (isFSpace_no_nonIsolated_gDelta hF ⟨0, by norm_num⟩ hg)

theorem sanity_isFSpace_pos :
    IsFSpace Bool :=
  isFSpace_of_isBasicallyDisconnected sanity_isBasicallyDisconnected_pos

theorem sanity_isFSpace_neg :
    ¬ IsFSpace (Set.Icc (0 : ℝ) 1) := by
  intro hF
  obtain ⟨hg, hni⟩ := unit_interval_zero_gDelta_notOpen
  exact hni (isFSpace_no_nonIsolated_gDelta hF ⟨0, by norm_num⟩ hg)

theorem sanity_onePointLindelofization_pos :
    IsOpen ({some ()} : Set (OnePointLindelofization Unit)) :=
  Or.inl fun h => Option.some_ne_none () (Set.mem_singleton_iff.mp h).symm

theorem sanity_onePointLindelofization_neg :
    ¬ IsOpen ({none} : Set (OnePointLindelofization ℝ)) := by
  rintro (hnot | hcnt)
  · exact hnot rfl
  · have hun : ¬ ({none}ᶜ : Set (Option ℝ)).Countable := by
      intro hc
      have hsub : Set.range (Option.some : ℝ → Option ℝ) ⊆ ({none}ᶜ : Set (Option ℝ)) := by
        rintro _ ⟨x, rfl⟩; simp
      have hr : (Set.range (Option.some : ℝ → Option ℝ)).Countable := hc.mono hsub
      have hR : (Set.univ : Set ℝ).Countable := by
        simpa using hr.preimage (f := (Option.some : ℝ → Option ℝ)) (fun _ _ h => Option.some.inj h)
      exact Cardinal.not_countable_real hR
    exact hun hcnt

theorem sanity_essDisjFamily_pos :
    EssDisjFamily (MeasureTheory.Measure.count : MeasureTheory.Measure Bool) ({{true}, {false}}) := by
  refine ⟨?_, ?_⟩
  · rintro B (rfl | rfl)
    · refine ⟨MeasurableSet.singleton _, ?_, ?_⟩ <;> simp [MeasureTheory.Measure.count_singleton']
    · refine ⟨MeasurableSet.singleton _, ?_, ?_⟩ <;> simp [MeasureTheory.Measure.count_singleton']
  · rintro A (rfl | rfl) B (rfl | rfl) hne
    · exact absurd rfl hne
    · have : ({true} ∩ {false} : Set Bool) = ∅ := by ext x; cases x <;> simp
      rw [this, MeasureTheory.measure_empty]
    · have : ({false} ∩ {true} : Set Bool) = ∅ := by ext x; cases x <;> simp
      rw [this, MeasureTheory.measure_empty]
    · exact absurd rfl hne

theorem sanity_essDisjFamily_neg :
    ¬ EssDisjFamily (MeasureTheory.Measure.count : MeasureTheory.Measure Bool) {∅} := by
  rintro ⟨h, _⟩
  have hpos := (h ∅ rfl).2.1
  simp at hpos

theorem sanity_isMaxEssDisjFamily_pos :
    IsMaxEssDisjFamily (MeasureTheory.Measure.count : MeasureTheory.Measure Bool)
      ({{true}, {false}}) := by
  refine ⟨sanity_essDisjFamily_pos, fun S _ _ hdisj => ?_⟩
  have hT : MeasureTheory.Measure.count (S ∩ {true}) = 0 := hdisj {true} (Or.inl rfl)
  have hF : MeasureTheory.Measure.count (S ∩ {false}) = 0 := hdisj {false} (Or.inr rfl)
  have hunion : S = (S ∩ {true}) ∪ (S ∩ {false}) := by
    ext x; cases x <;> simp
  rw [hunion]
  exact le_antisymm ((MeasureTheory.measure_union_le _ _).trans (by rw [hT, hF, add_zero])) zero_le

theorem sanity_isMaxEssDisjFamily_neg :
    ¬ IsMaxEssDisjFamily (MeasureTheory.Measure.count : MeasureTheory.Measure Bool) {{true}} := by
  rintro ⟨_, hmax⟩
  have h0 : MeasureTheory.Measure.count ({false} : Set Bool) = 0 := by
    refine hmax {false} (MeasurableSet.singleton _) (by simp [MeasureTheory.Measure.count_singleton']) ?_
    rintro B rfl
    have : ({false} ∩ {true} : Set Bool) = ∅ := by ext x; cases x <;> simp
    rw [this, MeasureTheory.measure_empty]
  simp [MeasureTheory.Measure.count_singleton'] at h0

theorem sanity_isLocalSkewMultiplier_pos :
    IsLocalSkewMultiplier (MeasureTheory.Measure.count : MeasureTheory.Measure Bool)
      ({{true}, {false}})
      (0 : (Bool →₁[MeasureTheory.Measure.count] ℂ) →L[ℝ]
        (Bool →₁[MeasureTheory.Measure.count] ℂ)) := by
  classical
  refine ⟨0, le_rfl, fun _ _ => 0, fun _ _ => ⟨fun _ _ => by simp, by simp⟩,
    fun _ _ => MeasureTheory.aestronglyMeasurable_const, fun B hB f => ?_⟩
  let S0 : (Bool →₁[MeasureTheory.Measure.count] ℂ) →L[ℝ]
      (Bool →₁[MeasureTheory.Measure.count] ℂ) := 0
  have h0f : (S0 f : Bool → ℂ) =ᵐ[MeasureTheory.Measure.count] fun _ => (0 : ℂ) := by
    change ⇑(0 : Bool →₁[MeasureTheory.Measure.count] ℂ) =ᵐ[MeasureTheory.Measure.count] _
    exact MeasureTheory.Lp.coeFn_zero ℂ 1 MeasureTheory.Measure.count
  constructor
  · rw [MeasureTheory.Lp.ext_iff]
    have h0lhs : (S0 (MeasureTheory.MemLp.toLp (B.1.indicator f)
          ((MeasureTheory.Lp.memLp f).indicator
            (hB.nullMeasurableSet (μ := MeasureTheory.Measure.count)))) : Bool → ℂ) =ᵐ[MeasureTheory.Measure.count]
        fun _ => (0 : ℂ) := by
      change ⇑(0 : Bool →₁[MeasureTheory.Measure.count] ℂ) =ᵐ[MeasureTheory.Measure.count] _
      exact MeasureTheory.Lp.coeFn_zero ℂ 1 MeasureTheory.Measure.count
    filter_upwards [h0lhs, h0f,
      MeasureTheory.MemLp.coeFn_toLp
        ((MeasureTheory.Lp.memLp (S0 f)).indicator
          (hB.nullMeasurableSet (μ := MeasureTheory.Measure.count)))] with t hlhs h0 h1
    rw [hlhs, h1, Set.indicator_apply]
    split_ifs
    · exact h0.symm
    · rfl
  · filter_upwards [h0f,
      MeasureTheory.MemLp.coeFn_toLp
        ((MeasureTheory.Lp.memLp (S0 f)).indicator
          (hB.nullMeasurableSet (μ := MeasureTheory.Measure.count)))] with t h0 h1
    rw [h1, Set.indicator_apply, Set.indicator_apply]
    split_ifs
    · rw [h0]; rfl
    · rfl

theorem sanity_isLocalSkewMultiplier_neg :
    ¬ IsLocalSkewMultiplier (MeasureTheory.Measure.count : MeasureTheory.Measure Bool)
      ({{true}, {false}})
      (ContinuousLinearMap.id ℝ (Bool →₁[MeasureTheory.Measure.count] ℂ)) := by
  haveI := isFiniteMeasure_count_bool
  rintro ⟨C, _, W, hW, _, hact⟩
  let B : ({{true}, {false}} : Set (Set Bool)) := ⟨{true}, Or.inl rfl⟩
  have hB : MeasurableSet B.1 := MeasurableSet.singleton true
  let f : Bool →₁[MeasureTheory.Measure.count] ℂ :=
    (MeasureTheory.memLp_const (1 : ℂ)).toLp (fun _ => (1 : ℂ))
  have hae := (hact B hB f).2
  have hae2 : (fun b : Bool => B.1.indicator (fun _ => (1 : ℂ)) b) =ᵐ[MeasureTheory.Measure.count]
      B.1.indicator (fun t => W B t 1) := by
    filter_upwards [hae,
      MeasureTheory.MemLp.coeFn_toLp ((MeasureTheory.Lp.memLp f).indicator (hB.nullMeasurableSet (μ := MeasureTheory.Measure.count))),
      (MeasureTheory.memLp_const (1 : ℂ)).coeFn_toLp] with b h1 h2 h3
    change B.1.indicator (fun _ => (1 : ℂ)) b = B.1.indicator (fun t => W B t 1) b
    have h4 : B.1.indicator (fun _ => (1 : ℂ)) b = B.1.indicator f b := by
      simp only [Set.indicator_apply]; split_ifs
      · exact h3.symm
      · rfl
    have h5 : B.1.indicator (fun t => W B t (f t)) b = B.1.indicator (fun t => W B t 1) b := by
      simp only [Set.indicator_apply]; split_ifs
      · rw [h3]
      · rfl
    rw [h4, ← h2, ← h5]; exact h1
  have hpt := ae_eq_count_bool_imp_all hae2 true
  have hmem : true ∈ B.1 := rfl
  rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem] at hpt
  have hskew := inner_self_eq_zero_of_isSkewAdjoint (hW B true).1 (1 : ℂ)
  rw [← hpt] at hskew
  simp at hskew

theorem sanity_isLinftySkewMultiplier_pos :
    IsLinftySkewMultiplier (MeasureTheory.Measure.count : MeasureTheory.Measure Bool)
      (0 : MeasureTheory.Lp ℂ ⊤ MeasureTheory.Measure.count →L[ℝ]
        MeasureTheory.Lp ℂ ⊤ MeasureTheory.Measure.count) := by
  refine ⟨0, le_rfl, fun _ => 0, MeasureTheory.stronglyMeasurable_const,
    fun _ => ⟨fun _ _ => by simp, by simp⟩, fun f => ?_⟩
  filter_upwards [MeasureTheory.Lp.coeFn_zero ℂ ⊤ (MeasureTheory.Measure.count : MeasureTheory.Measure Bool)]
    with t ht
  rw [ContinuousLinearMap.zero_apply, ht, Pi.zero_apply]
  rfl

theorem sanity_isLinftySkewMultiplier_neg :
    ¬ IsLinftySkewMultiplier (MeasureTheory.Measure.count : MeasureTheory.Measure Bool)
      (ContinuousLinearMap.id ℝ (MeasureTheory.Lp ℂ ⊤ MeasureTheory.Measure.count)) := by
  rintro ⟨C, _, L, _, hL, hact⟩
  have hfmem : MeasureTheory.MemLp (fun _ : Bool => (1 : ℂ)) ⊤
      (MeasureTheory.Measure.count : MeasureTheory.Measure Bool) :=
    MeasureTheory.memLp_top_const (1 : ℂ)
  let f : MeasureTheory.Lp ℂ ⊤ MeasureTheory.Measure.count :=
    hfmem.toLp (fun _ => (1 : ℂ))
  have hae : (fun _ : Bool => (1 : ℂ)) =ᵐ[MeasureTheory.Measure.count] fun t => L t 1 := by
    filter_upwards [hact f, hfmem.coeFn_toLp] with b h1 h2
    have h1' : f b = L b (f b) := h1
    rw [h2] at h1'; exact h1'
  have hpt := ae_eq_count_bool_imp_all hae true
  have hskew := inner_self_eq_zero_of_isSkewAdjoint (hL true).1 (1 : ℂ)
  rw [← hpt] at hskew
  simp at hskew

theorem sanity_ell2Real_pos :
    Nontrivial Ell2Real :=
  ⟨⟨0, lp.single 2 (0 : ℕ) (1 : ℝ), fun h => by
    have h0 : (0 : Ell2Real) 0 = (lp.single 2 (0 : ℕ) (1 : ℝ) : Ell2Real) 0 :=
      congrArg (fun f : Ell2Real => f 0) h
    have h1 : (lp.single 2 (0 : ℕ) (1 : ℝ) : Ell2Real) 0 = 1 := by
      rw [lp.single_apply]; simp
    have hzero : (0 : Ell2Real) 0 = 0 := rfl
    rw [hzero, h1] at h0
    norm_num at h0⟩⟩

theorem sanity_ell2Real_neg :
    ¬ FiniteDimensional ℝ Ell2Real :=
  not_finiteDimensional_ell2Real

end SecondNumericalIndexHilbertFunctionSpaces
