/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexHilbertFunctionSpaces.L1Kantorovich
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Order.Zorn
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Theorem Package 4 (Part 1): Exact Second Numerical Index and Lie Algebra of `L₁(μ, H)` (`CL-04`)

Proves unconditionally in pure-kernel Lean 4 for ANY positive measure space `(Ω, Σ, μ)` (NOT
assumed σ-finite) and any finite-dimensional or separable infinite-dimensional real Hilbert space
`H` with `2 ≤ Module.rank ℝ H`:
- Maximal pairwise essentially disjoint finite-measure families `EssDisjFamily` via Zorn's lemma,
  unconditional `HasSum` band-projection decomposition of `L₁(μ, H)`, and local SOT-measurable
  skew multipliers `IsLocalSkewMultiplier`.
- **Step 1 (`l1_localization_state_le`)**: fundamental localization state inequality (4.1) on
  arbitrary `(Ω, μ)` and arbitrary real Hilbert `H`.
- **Step 2 (`l1_finDim_projection_and_residual`)**: finite-dimensional `H` contractive projection
  `P : L(L₁(μ, H)) → Z(L₁(μ, H))` with sharp residual bound `‖U - P U‖ ≤ √(343/243) * v(U)`.
- **Step 3 (`cl04_L1_projection_and_residual`)**: extension to arbitrary separable real Hilbert `H`
  (covering both finite-dimensional and separable infinite-dimensional `H`) plus exact Lie algebra
  characterization `Z(L₁(μ, H)) = IsLocalSkewMultiplier`.
- **Step 4 (`cl04_L1_exact_index`, `cl04_L1_rank_one`, `cl04_complex_L1`)**: exact value
  `n'(L₁(μ, H)) = √(243/343)` whenever `2 ≤ Module.rank ℝ (Ω →₁[μ] ℝ)` (and `1` when rank is `1`),
  and Corollary 4.4 `n'(L₁(μ, ℂ)_ℝ) = √(243/343)` whenever `2 ≤ Module.rank ℝ (Ω →₁[μ] ℝ)`.
-/

@[expose] public section

open scoped MeasureTheory ENNReal NNReal

namespace SecondNumericalIndexHilbertFunctionSpaces

/-! ### Maximal Pairwise Essentially Disjoint Families and Local Skew Multipliers -/

section EssDisjLocalSkew

variable {Ω E H : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}

/-- Existence of a maximal pairwise essentially disjoint family via Zorn's lemma (no σ-finiteness). -/
theorem exists_max_essDisjFamily (μ : MeasureTheory.Measure Ω) :
    ∃ ℱ : Set (Set Ω), IsMaxEssDisjFamily μ ℱ := by
  let 𝒞 : Set (Set (Set Ω)) := {ℱ | EssDisjFamily μ ℱ}
  have hzorn : ∃ ℱ, Maximal (fun X => X ∈ 𝒞) ℱ := by
    refine zorn_subset 𝒞 fun c hc hchain => ?_
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun ℱ hℱ => Set.subset_sUnion_of_mem hℱ⟩
    · rintro B ⟨ℱ, hℱc, hBℱ⟩
      exact (hc hℱc).1 B hBℱ
    · rintro A ⟨ℱ₁, h₁, hA⟩ B ⟨ℱ₂, h₂, hB⟩ hne
      rcases hchain.total h₁ h₂ with h12 | h21
      · exact (hc h₂).2 A (h12 hA) B hB hne
      · exact (hc h₁).2 A hA B (h21 hB) hne
  obtain ⟨ℱ, hmax⟩ := hzorn
  have hℱ : ℱ ∈ 𝒞 := hmax.prop
  refine ⟨ℱ, hℱ, fun S hSm hSfin hSdisj => ?_⟩
  by_contra hne0
  have hSpos : 0 < μ S := pos_iff_ne_zero.mpr hne0
  have hSnot : S ∉ ℱ := fun hSmem => by
    have h0 := hSdisj S hSmem
    rw [Set.inter_self] at h0
    exact hne0 h0
  have hins : insert S ℱ ∈ 𝒞 := by
    refine ⟨?_, ?_⟩
    · rintro B (rfl | hB)
      · exact ⟨hSm, hSpos, hSfin⟩
      · exact hℱ.1 B hB
    · rintro A (rfl | hA) B (rfl | hB) hab
      · exact absurd rfl hab
      · exact hSdisj B hB
      · rw [Set.inter_comm]; exact hSdisj A hA
      · exact hℱ.2 A hA B hB hab
  have hsub : insert S ℱ ⊆ ℱ := hmax.le_of_ge hins (Set.subset_insert S ℱ)
  exact hSnot (hsub (Set.mem_insert S ℱ))

private theorem measure_biUnion_finset_eq_sum_essDisj {ℱ : Set (Set Ω)} (hℱ : EssDisjFamily μ ℱ)
    {S : Set Ω} (hS : MeasurableSet S) (T : Finset (Set Ω)) (hT : (T : Set (Set Ω)) ⊆ ℱ) :
    μ (⋃ B ∈ T, S ∩ B) = ∑ B ∈ T, μ (S ∩ B) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert A T' hAnot ih =>
    have hAℱ : A ∈ ℱ := hT (Finset.mem_insert_self A T')
    have hT' : (T' : Set (Set Ω)) ⊆ ℱ := fun B hB => hT (Finset.mem_insert_of_mem hB)
    rw [Finset.set_biUnion_insert, Finset.sum_insert hAnot]
    have hmeasU : MeasurableSet (⋃ B ∈ T', S ∩ B) :=
      Finset.measurableSet_biUnion T' fun B hB => hS.inter (hℱ.1 B (hT' hB)).1
    have hinter0 : μ ((S ∩ A) ∩ (⋃ B ∈ T', S ∩ B)) = 0 := by
      have hsub : (S ∩ A) ∩ (⋃ B ∈ T', S ∩ B) ⊆ ⋃ B ∈ T', A ∩ B := by
        rintro t ⟨⟨_, htA⟩, htU⟩
        simp only [Set.mem_iUnion, exists_prop] at htU ⊢
        obtain ⟨B, hBT', _, htB⟩ := htU
        exact ⟨B, hBT', htA, htB⟩
      refine le_antisymm ((MeasureTheory.measure_mono hsub).trans ?_) zero_le
      refine (MeasureTheory.measure_biUnion_finset_le T' (fun B => A ∩ B)).trans ?_
      have hsum0 : ∑ B ∈ T', μ (A ∩ B) = 0 := Finset.sum_eq_zero fun B hBT' =>
        hℱ.2 A hAℱ B (hT' hBT') (fun hEq => hAnot (hEq ▸ hBT'))
      rw [hsum0]
    have hadd := MeasureTheory.measure_union_add_inter (μ := μ) (S ∩ A) hmeasU
    rw [hinter0, add_zero] at hadd
    rw [hadd, ih hT']

theorem maxEssDisj_countable_inter {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    {S : Set Ω} (hS : MeasurableSet S) (hSfin : μ S < ∞) :
    ({B ∈ ℱ | 0 < μ (S ∩ B)} : Set (Set Ω)).Countable ∧
      μ (S \ ⋃ B ∈ {B ∈ ℱ | 0 < μ (S ∩ B)}, B) = 0 := by
  have hlevel_fin : ∀ n : ℕ, ({B ∈ ℱ | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ μ (S ∩ B)} : Set (Set Ω)).Finite := by
    intro n
    by_contra hinf
    let M : ℕ := Nat.floor (μ.real S * ((n : ℝ) + 1)) + 2
    obtain ⟨T, hTsub, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf M
    have hTℱ : (T : Set (Set Ω)) ⊆ ℱ := fun B hB => (hTsub hB).1
    have hsum_eq : ∑ B ∈ T, μ (S ∩ B) = μ (⋃ B ∈ T, S ∩ B) :=
      (measure_biUnion_finset_eq_sum_essDisj hℱ.1 hS T hTℱ).symm
    have hleS : ∑ B ∈ T, μ (S ∩ B) ≤ μ S := by
      rw [hsum_eq]
      exact MeasureTheory.measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)
    have hge : (M : ℝ≥0∞) * ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ∑ B ∈ T, μ (S ∩ B) := by
      calc (M : ℝ≥0∞) * ENNReal.ofReal (1 / ((n : ℝ) + 1))
          = ∑ _B ∈ T, ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
              rw [Finset.sum_const, hTcard, nsmul_eq_mul]
        _ ≤ ∑ B ∈ T, μ (S ∩ B) := Finset.sum_le_sum fun B hB => (hTsub hB).2
    have hcomb := hge.trans hleS
    have htoReal := ENNReal.toReal_mono hSfin.ne hcomb
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))] at htoReal
    have hposn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : μ.real S * ((n : ℝ) + 1) < (M : ℝ) := by
      dsimp only [M]; push_cast
      linarith [Nat.lt_floor_add_one (μ.real S * ((n : ℝ) + 1))]
    have hmul : (M : ℝ) * (1 / ((n : ℝ) + 1)) > μ.real S := by
      rw [gt_iff_lt, mul_one_div, lt_div_iff₀ hposn]; exact hlt
    change (M : ℝ) * (1 / ((n : ℝ) + 1)) ≤ μ.real S at htoReal
    linarith
  have hcount : ({B ∈ ℱ | 0 < μ (S ∩ B)} : Set (Set Ω)).Countable := by
    have heq : {B ∈ ℱ | 0 < μ (S ∩ B)} =
        ⋃ n : ℕ, {B ∈ ℱ | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ μ (S ∩ B)} := by
      ext B; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨hB, hpos⟩
        have hfinB : μ (S ∩ B) ≠ ∞ := (lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_left) hSfin).ne
        have hrpos : 0 < (μ (S ∩ B)).toReal := ENNReal.toReal_pos hpos.ne' hfinB
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hrpos
        refine ⟨n, hB, ?_⟩
        rw [← ENNReal.ofReal_toReal hfinB]
        exact ENNReal.ofReal_le_ofReal hn.le
      · rintro ⟨n, hB, hle⟩
        refine ⟨hB, lt_of_lt_of_le ?_ hle⟩
        exact ENNReal.ofReal_pos.mpr (by positivity)
    rw [heq]
    exact Set.countable_iUnion fun n => (hlevel_fin n).countable
  refine ⟨hcount, ?_⟩
  let R : Set Ω := S \ ⋃ B ∈ {B ∈ ℱ | 0 < μ (S ∩ B)}, B
  have hU_meas : MeasurableSet (⋃ B ∈ {B ∈ ℱ | 0 < μ (S ∩ B)}, B) :=
    MeasurableSet.biUnion hcount fun B hB => (hℱ.1.1 B hB.1).1
  refine hℱ.2 R (hS.diff hU_meas) (lt_of_le_of_lt (MeasureTheory.measure_mono Set.diff_subset) hSfin) fun B hB => ?_
  by_cases hpos : 0 < μ (S ∩ B)
  · have hemp : R ∩ B = ∅ := by
      ext t; simp only [R, Set.mem_inter_iff, Set.mem_diff, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, hnot⟩, htB⟩
      exact hnot ⟨B, ⟨hB, hpos⟩, htB⟩
    rw [hemp, MeasureTheory.measure_empty]
  · have h0 : μ (S ∩ B) = 0 := le_antisymm (not_lt.mp hpos) zero_le
    exact le_antisymm ((MeasureTheory.measure_mono (Set.inter_subset_inter_left B Set.diff_subset)).trans_eq h0) zero_le

section HasSumL1

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem essDisj_finset_sum_bandProj {ℱ : Set (Set Ω)} (hℱ : EssDisjFamily μ ℱ)
    (T : Finset ℱ) (f : Ω →₁[μ] E) :
    (⇑(∑ B ∈ T, bandProj (μ := μ) B.1 (hℱ.1 B.1 B.2).1 f) : Ω → E) =ᵐ[μ]
      (⋃ B ∈ T, B.1).indicator f ∧
    ‖f - ∑ B ∈ T, bandProj (μ := μ) B.1 (hℱ.1 B.1 B.2).1 f‖ =
      ‖f‖ - ∑ B ∈ T, ‖bandProj (μ := μ) B.1 (hℱ.1 B.1 B.2).1 f‖ := by
  classical
  have hmeasU : MeasurableSet (⋃ B ∈ T, B.1) :=
    Finset.measurableSet_biUnion T fun B _ => (hℱ.1 B.1 B.2).1
  have hae_disj : ∀ᵐ t ∂μ, ∀ B₁ ∈ T, ∀ B₂ ∈ T, B₁ ≠ B₂ → ¬ (t ∈ B₁.1 ∧ t ∈ B₂.1) := by
    have h1 : ∀ B₁ ∈ T, ∀ B₂ ∈ T, ∀ᵐ t ∂μ, B₁ ≠ B₂ → ¬ (t ∈ B₁.1 ∧ t ∈ B₂.1) := fun B₁ _ B₂ _ => by
      by_cases hEq : B₁ = B₂
      · exact Filter.Eventually.of_forall fun _ h => absurd hEq h
      · have h0 : μ (B₁.1 ∩ B₂.1) = 0 := hℱ.2 B₁.1 B₁.2 B₂.1 B₂.2 (fun h => hEq (Subtype.ext h))
        exact (MeasureTheory.ae_iff.mpr (by simpa [Set.mem_inter_iff] using h0)).mono fun t ht _ => ht
    exact (T.eventually_all.mpr fun B₁ h1' => T.eventually_all.mpr fun B₂ h2' => h1 B₁ h1' B₂ h2')
  have hcoe : (⇑(∑ B ∈ T, bandProj (μ := μ) B.1 (hℱ.1 B.1 B.2).1 f) : Ω → E) =ᵐ[μ]
      (⋃ B ∈ T, B.1).indicator f := by
    filter_upwards [ae_finset_sum_L1 T (fun B : ℱ => bandProj (μ := μ) B.1 (hℱ.1 B.1 B.2).1 f),
      T.eventually_all.mpr (fun B _ => bandProj_coeFn (μ := μ) B.1 (hℱ.1 B.1 B.2).1 f),
      hae_disj] with t hsum hband hdisj
    rw [hsum]
    by_cases ht : t ∈ ⋃ B ∈ T, B.1
    · rw [Set.indicator_of_mem ht]
      simp only [Set.mem_iUnion, exists_prop] at ht
      obtain ⟨B₀, hB₀T, htB₀⟩ := ht
      rw [Finset.sum_eq_single B₀]
      · rw [hband B₀ hB₀T, Set.indicator_of_mem htB₀]
      · intro B hBT hne
        rw [hband B hBT, Set.indicator_of_notMem fun htB => hdisj B₀ hB₀T B hBT hne.symm ⟨htB₀, htB⟩]
      · intro h; exact absurd hB₀T h
    · rw [Set.indicator_of_notMem ht]
      refine Finset.sum_eq_zero fun B hBT => ?_
      rw [hband B hBT, Set.indicator_of_notMem fun htB => ht (Set.mem_biUnion hBT htB)]
  refine ⟨hcoe, ?_⟩
  have hnorm_sum : ∑ B ∈ T, ‖bandProj (μ := μ) B.1 (hℱ.1 B.1 B.2).1 f‖ = ∫ t in ⋃ B ∈ T, B.1, ‖f t‖ ∂μ := by
    have h1 : ∑ B ∈ T, ‖bandProj (μ := μ) B.1 (hℱ.1 B.1 B.2).1 f‖ =
        ∫ t, ∑ B ∈ T, ‖bandProj (μ := μ) B.1 (hℱ.1 B.1 B.2).1 f t‖ ∂μ := by
      simp_rw [MeasureTheory.L1.norm_eq_integral_norm]
      exact (MeasureTheory.integral_finsetSum T fun B _ => (MeasureTheory.L1.integrable_coeFn _).norm).symm
    rw [h1, ← MeasureTheory.integral_indicator hmeasU]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [T.eventually_all.mpr (fun B _ => bandProj_coeFn (μ := μ) B.1 (hℱ.1 B.1 B.2).1 f),
      hae_disj] with t hband hdisj
    by_cases ht : t ∈ ⋃ B ∈ T, B.1
    · rw [Set.indicator_of_mem ht]
      simp only [Set.mem_iUnion, exists_prop] at ht
      obtain ⟨B₀, hB₀T, htB₀⟩ := ht
      rw [Finset.sum_eq_single B₀]
      · rw [hband B₀ hB₀T, Set.indicator_of_mem htB₀]
      · intro B hBT hne
        rw [hband B hBT, Set.indicator_of_notMem fun htB => hdisj B₀ hB₀T B hBT hne.symm ⟨htB₀, htB⟩, norm_zero]
      · intro h; exact absurd hB₀T h
    · rw [Set.indicator_of_notMem ht]
      refine Finset.sum_eq_zero fun B hBT => ?_
      rw [hband B hBT, Set.indicator_of_notMem fun htB => ht (Set.mem_biUnion hBT htB), norm_zero]
  have hnorm_diff : ‖f - ∑ B ∈ T, bandProj (μ := μ) B.1 (hℱ.1 B.1 B.2).1 f‖ =
      ∫ t in (⋃ B ∈ T, B.1)ᶜ, ‖f t‖ ∂μ := by
    rw [MeasureTheory.L1.norm_eq_integral_norm, ← MeasureTheory.integral_indicator hmeasU.compl]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MeasureTheory.Lp.coeFn_sub f (∑ B ∈ T, bandProj (μ := μ) B.1 (hℱ.1 B.1 B.2).1 f), hcoe] with t hs hc
    rw [hs, Pi.sub_apply, hc]
    by_cases ht : t ∈ ⋃ B ∈ T, B.1
    · rw [Set.indicator_of_mem ht, sub_self, norm_zero,
        Set.indicator_of_notMem (show t ∉ (⋃ B ∈ T, B.1)ᶜ from not_not.mpr ht)]
    · rw [Set.indicator_of_notMem ht, sub_zero,
        Set.indicator_of_mem (show t ∈ (⋃ B ∈ T, B.1)ᶜ from ht)]
  rw [hnorm_diff, hnorm_sum, MeasureTheory.L1.norm_eq_integral_norm,
    ← MeasureTheory.integral_add_compl hmeasU (MeasureTheory.L1.integrable_coeFn f).norm]
  ring

/-- Unconditional `L₁` decomposition `f = ∑' B : ℱ, P_B f` and `‖f‖ = ∑' B : ℱ, ‖P_B f‖`. -/
theorem essDisj_hasSum {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ) (f : Ω →₁[μ] E) :
    HasSum (fun B : ℱ => bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 f) f ∧
    HasSum (fun B : ℱ => ‖bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 f‖) ‖f‖ := by
  classical
  -- Show `f` vanishes a.e. outside a countable subfamily `C ⊆ ℱ`.
  let S : ℕ → Set Ω := fun n => MeasureTheory.toMeasurable μ {t : Ω | 1 / ((n : ℝ) + 1) ≤ ‖f t‖}
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n => MeasureTheory.measurableSet_toMeasurable μ _
  have hS_fin : ∀ n, μ (S n) < ∞ := fun n => by
    have hε : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := ENNReal.ofReal_pos.mpr (by positivity)
    have hmark := MeasureTheory.mul_meas_ge_le_lintegral₀ (μ := μ)
      (MeasureTheory.Lp.aestronglyMeasurable f).enorm (ENNReal.ofReal (1 / ((n : ℝ) + 1)))
    have hsub : {t : Ω | 1 / ((n : ℝ) + 1) ≤ ‖f t‖} ⊆ {t : Ω | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ‖f t‖ₑ} := by
      intro t ht; simp only [Set.mem_setOf_eq] at ht ⊢
      rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal ht
    have hle : ENNReal.ofReal (1 / ((n : ℝ) + 1)) * μ (S n) ≤ ∫⁻ t, ‖f t‖ₑ ∂μ := by
      calc ENNReal.ofReal (1 / ((n : ℝ) + 1)) * μ (S n)
          = ENNReal.ofReal (1 / ((n : ℝ) + 1)) * μ {t : Ω | 1 / ((n : ℝ) + 1) ≤ ‖f t‖} := by
              rw [MeasureTheory.measure_toMeasurable]
        _ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) * μ {t : Ω | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ‖f t‖ₑ} :=
              mul_le_mul_of_nonneg_left (MeasureTheory.measure_mono hsub) zero_le
        _ ≤ ∫⁻ t, ‖f t‖ₑ ∂μ := hmark
    have hlt : ENNReal.ofReal (1 / ((n : ℝ) + 1)) * μ (S n) < ∞ :=
      lt_of_le_of_lt hle (MeasureTheory.L1.integrable_coeFn f).2
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hε.ne'] at hlt
    exact lt_irrefl _ hlt
  let C : Set (Set Ω) := ⋃ n : ℕ, {B ∈ ℱ | 0 < μ (S n ∩ B)}
  have hC_sub : C ⊆ ℱ := Set.iUnion_subset fun n B hB => hB.1
  have hC_count : C.Countable := Set.countable_iUnion fun n => (maxEssDisj_countable_inter hℱ (hS_meas n) (hS_fin n)).1
  have hf_outside : ∀ᵐ t ∂μ, t ∉ (⋃ B ∈ C, B) → f t = 0 := by
    have hnull_n : ∀ n : ℕ, μ (S n \ ⋃ B ∈ C, B) = 0 := fun n => by
      refine le_antisymm ?_ zero_le
      have hsub : S n \ ⋃ B ∈ C, B ⊆ S n \ ⋃ B ∈ {B ∈ ℱ | 0 < μ (S n ∩ B)}, B :=
        Set.diff_subset_diff_right (Set.biUnion_subset_biUnion_left fun B hB => Set.mem_iUnion.mpr ⟨n, hB⟩)
      exact (MeasureTheory.measure_mono hsub).trans_eq (maxEssDisj_countable_inter hℱ (hS_meas n) (hS_fin n)).2
    have hall : ∀ᵐ t ∂μ, ∀ n : ℕ, t ∉ S n \ ⋃ B ∈ C, B :=
      MeasureTheory.ae_all_iff.mpr fun n => MeasureTheory.ae_iff.mpr (by
        have hset : {a : Ω | ¬ a ∉ S n \ ⋃ B ∈ C, B} = S n \ ⋃ B ∈ C, B := by
          ext t; exact not_not
        rw [hset]; exact hnull_n n)
    filter_upwards [hall] with t ht hnotC
    by_contra hne0
    have hpos : 0 < ‖f t‖ := norm_pos_iff.mpr hne0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have htSn : t ∈ S n := MeasureTheory.subset_toMeasurable μ _ hn.le
    exact ht n ⟨htSn, hnotC⟩
  have htail : ∀ ε > 0, ∃ T₀ : Finset ℱ, ∀ T : Finset ℱ, T₀ ⊆ T →
      ‖f - ∑ B ∈ T, bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 f‖ < ε := by
    intro ε hε
    by_cases hCne : C.Nonempty
    · obtain ⟨braw, hbraw⟩ := hC_count.exists_eq_range hCne
      let b : ℕ → ℱ := fun k => ⟨braw k, hC_sub (hbraw ▸ Set.mem_range_self k)⟩
      let V : ℕ → Set Ω := fun N => ⋃ k ∈ Finset.range N, (b k).1
      have hV_meas : ∀ N, MeasurableSet (V N) := fun N =>
        Finset.measurableSet_biUnion _ fun k _ => (hℱ.1.1 (b k).1 (b k).2).1
      have hlim_ae : ∀ᵐ t ∂μ, Filter.Tendsto (fun N => (V N)ᶜ.indicator (fun s => ‖f s‖) t) Filter.atTop (nhds 0) := by
        filter_upwards [hf_outside] with t ht
        by_cases htC : t ∈ ⋃ B ∈ C, B
        · simp only [Set.mem_iUnion, exists_prop] at htC
          obtain ⟨B, hBC, htB⟩ := htC
          rw [hbraw] at hBC
          obtain ⟨k, rfl⟩ := hBC
          refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun N hN => ?_
          have htV : t ∈ V N := Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hN)) htB
          simp [htV]
        · have hf0 : f t = 0 := ht htC
          refine tendsto_const_nhds.congr fun N => ?_
          by_cases htV : t ∈ V N <;> simp [htV, hf0]
      have htend := MeasureTheory.tendsto_integral_of_dominated_convergence (μ := μ)
        (fun t => ‖f t‖)
        (fun N => (MeasureTheory.Lp.aestronglyMeasurable f).norm.indicator (hV_meas N).compl)
        (MeasureTheory.L1.integrable_coeFn f).norm
        (fun N => Filter.Eventually.of_forall fun t => by
          by_cases htV : t ∈ V N <;> simp [htV, norm_nonneg])
        hlim_ae
      rw [MeasureTheory.integral_zero] at htend
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend ε hε)
      refine ⟨(Finset.range N).image b, fun T hT => ?_⟩
      have hUsub : V N ⊆ ⋃ B ∈ T, B.1 := by
        rintro t ht
        simp only [V, Set.mem_iUnion, Finset.mem_range, exists_prop] at ht
        obtain ⟨k, hkN, htk⟩ := ht
        exact Set.mem_biUnion (hT (Finset.mem_image_of_mem b (Finset.mem_range.mpr hkN))) htk
      have hdiff_eq : ‖f - ∑ B ∈ T, bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 f‖ =
          ∫ t, (⋃ B ∈ T, B.1)ᶜ.indicator (fun s => ‖f s‖) t ∂μ := by
        rw [MeasureTheory.L1.norm_eq_integral_norm]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [MeasureTheory.Lp.coeFn_sub f (∑ B ∈ T, bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 f),
          (essDisj_finset_sum_bandProj hℱ.1 T f).1] with t hs hc
        rw [hs, Pi.sub_apply, hc]
        by_cases ht : t ∈ ⋃ B ∈ T, B.1
        · rw [Set.indicator_of_mem ht, sub_self, norm_zero,
            Set.indicator_of_notMem (show t ∉ (⋃ B ∈ T, B.1)ᶜ from not_not.mpr ht)]
        · rw [Set.indicator_of_notMem ht, sub_zero,
            Set.indicator_of_mem (show t ∈ (⋃ B ∈ T, B.1)ᶜ from ht)]
      rw [hdiff_eq]
      have hmono : ∫ t, (⋃ B ∈ T, B.1)ᶜ.indicator (fun s => ‖f s‖) t ∂μ ≤
          ∫ t, (V N)ᶜ.indicator (fun s => ‖f s‖) t ∂μ := by
        refine MeasureTheory.integral_mono
          ((MeasureTheory.L1.integrable_coeFn f).norm.indicator (Finset.measurableSet_biUnion T fun B _ => (hℱ.1.1 B.1 B.2).1).compl)
          ((MeasureTheory.L1.integrable_coeFn f).norm.indicator (hV_meas N).compl) fun t => ?_
        by_cases ht : t ∈ ⋃ B ∈ T, B.1
        · rw [Set.indicator_of_notMem (show t ∉ (⋃ B ∈ T, B.1)ᶜ from not_not.mpr ht)]
          exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) t
        · have htV : t ∉ V N := fun h => ht (hUsub h)
          rw [Set.indicator_of_mem (show t ∈ (⋃ B ∈ T, B.1)ᶜ from ht),
            Set.indicator_of_mem (show t ∈ (V N)ᶜ from htV)]
      have hNlt := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.integral_nonneg fun t => Set.indicator_nonneg (fun _ _ => norm_nonneg _) t)] at hNlt
      exact hmono.trans_lt hNlt
    · have hCemp : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hCne
      have hf0 : f = 0 := by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [hf_outside, MeasureTheory.Lp.coeFn_zero E 1 μ] with t ht hz
        rw [hz, Pi.zero_apply]; exact ht (by simp [hCemp])
      refine ⟨∅, fun T _ => ?_⟩
      simp [hf0, hε]
  constructor
  · rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := htail ε hε
    refine ⟨T₀, fun T hT => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    exact hT₀ T hT
  · rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := htail ε hε
    refine ⟨T₀, fun T hT => ?_⟩
    have hdiff := (essDisj_finset_sum_bandProj hℱ.1 T f).2
    have hnn : 0 ≤ ‖f‖ - ∑ B ∈ T, ‖bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 f‖ := hdiff ▸ norm_nonneg _
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hnn, ← hdiff]
    exact hT₀ T hT

end HasSumL1

section LocalSkew

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem aeStronglyMeasurable_apply_of_sot {B : Set Ω} {C : ℝ}
    {W : Ω → (H →L[ℝ] H)} (hWbd : ∀ t, ‖W t‖ ≤ C)
    (hWsot : ∀ u : H, MeasureTheory.AEStronglyMeasurable (fun t => W t u) (μ.restrict B))
    {f : Ω → H} (hf : MeasureTheory.AEStronglyMeasurable f (μ.restrict B)) :
    MeasureTheory.AEStronglyMeasurable (fun t => W t (f t)) (μ.restrict B) := by
  let g := hf.mk f
  have hg_sm : MeasureTheory.StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hfg : f =ᵐ[μ.restrict B] g := hf.ae_eq_mk
  have happrox : ∀ n : ℕ, MeasureTheory.AEStronglyMeasurable (fun t => W t (hg_sm.approx n t)) (μ.restrict B) := by
    intro n
    let s := hg_sm.approx n
    have hdecomp : (fun t => W t (s t)) = ∑ v ∈ s.range, (s ⁻¹' {v}).indicator (fun r => W r v) := by
      ext t
      rw [Finset.sum_apply, Finset.sum_eq_single (s t)]
      · rw [Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton (s t)))]
      · intro v _ hne
        rw [Set.indicator_of_notMem (by simpa [Set.mem_preimage, Set.mem_singleton_iff] using hne.symm)]
      · intro hnot; exact absurd (s.mem_range_self t) hnot
    rw [hdecomp]
    exact Finset.aestronglyMeasurable_sum s.range fun v _ =>
      (hWsot v).indicator (s.measurableSet_fiber v)
  have hlim : ∀ᵐ t ∂(μ.restrict B), Filter.Tendsto (fun n => W t (hg_sm.approx n t)) Filter.atTop (nhds (W t (g t))) :=
    Filter.Eventually.of_forall fun t => (W t).continuous.continuousAt.tendsto.comp (hg_sm.tendsto_approx t)
  exact (aestronglyMeasurable_of_tendsto_ae Filter.atTop happrox hlim).congr
    (hfg.symm.mono fun t ht => by dsimp only; rw [ht])

theorem blockMulOp_memLp {B : Set Ω} (hB : MeasurableSet B) {C : ℝ} (hC : 0 ≤ C)
    (W : Ω → (H →L[ℝ] H)) (hWbd : ∀ t, ‖W t‖ ≤ C)
    (hWsot : ∀ u : H, MeasureTheory.AEStronglyMeasurable (fun t => W t u) (μ.restrict B))
    (f : Ω →₁[μ] H) :
    MeasureTheory.MemLp (B.indicator (fun t => W t (f t))) 1 μ := by
  have _ := hC
  refine MeasureTheory.memLp_one_iff_integrable.mpr ((MeasureTheory.integrable_indicator_iff hB).mpr ?_)
  refine ((MeasureTheory.L1.integrable_coeFn f).restrict.norm.const_mul C).mono'
    (aeStronglyMeasurable_apply_of_sot hWbd hWsot (MeasureTheory.Lp.aestronglyMeasurable f).restrict) ?_
  filter_upwards with t
  exact ((W t).le_opNorm (f t)).trans (mul_le_mul_of_nonneg_right (hWbd t) (norm_nonneg (f t)))

/-- Single-block bounded operator `f ↦ 1_B · W(t) f(t)` on `L₁(μ, H)`. -/
noncomputable def blockMulOp {B : Set Ω} (hB : MeasurableSet B) {C : ℝ} (hC : 0 ≤ C)
    (W : Ω → (H →L[ℝ] H)) (hWbd : ∀ t, ‖W t‖ ≤ C)
    (hWsot : ∀ u : H, MeasureTheory.AEStronglyMeasurable (fun t => W t u) (μ.restrict B)) :
    (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H) :=
  LinearMap.mkContinuous
    { toFun := fun f => (blockMulOp_memLp hB hC W hWbd hWsot f).toLp (B.indicator (fun t => W t (f t)))
      map_add' := fun f g => by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [(blockMulOp_memLp hB hC W hWbd hWsot (f + g)).coeFn_toLp,
          MeasureTheory.Lp.coeFn_add
            ((blockMulOp_memLp hB hC W hWbd hWsot f).toLp (B.indicator (fun t => W t (f t))))
            ((blockMulOp_memLp hB hC W hWbd hWsot g).toLp (B.indicator (fun t => W t (g t)))),
          (blockMulOp_memLp hB hC W hWbd hWsot f).coeFn_toLp,
          (blockMulOp_memLp hB hC W hWbd hWsot g).coeFn_toLp,
          MeasureTheory.Lp.coeFn_add f g] with t h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases ht : t ∈ B
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Set.indicator_of_mem ht, h5, Pi.add_apply, map_add]
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, add_zero]
      map_smul' := fun c f => by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [(blockMulOp_memLp hB hC W hWbd hWsot (c • f)).coeFn_toLp,
          MeasureTheory.Lp.coeFn_smul c
            ((blockMulOp_memLp hB hC W hWbd hWsot f).toLp (B.indicator (fun t => W t (f t)))),
          (blockMulOp_memLp hB hC W hWbd hWsot f).coeFn_toLp,
          MeasureTheory.Lp.coeFn_smul c f] with t h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
        by_cases ht : t ∈ B
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, h4, Pi.smul_apply, map_smul]
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero] }
    C
    (fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [MeasureTheory.L1.norm_eq_integral_norm, MeasureTheory.L1.norm_eq_integral_norm,
        ← MeasureTheory.integral_const_mul]
      have hcongr : ∫ t, ‖(blockMulOp_memLp hB hC W hWbd hWsot f).toLp (B.indicator (fun s => W s (f s))) t‖ ∂μ =
          ∫ t, ‖B.indicator (fun s => W s (f s)) t‖ ∂μ :=
        MeasureTheory.integral_congr_ae <| (blockMulOp_memLp hB hC W hWbd hWsot f).coeFn_toLp.mono fun t ht => by
          dsimp only; rw [ht]
      rw [hcongr]
      refine MeasureTheory.integral_mono
        (MeasureTheory.memLp_one_iff_integrable.mp (blockMulOp_memLp hB hC W hWbd hWsot f)).norm
        ((MeasureTheory.L1.integrable_coeFn f).norm.const_mul C) fun t => ?_
      dsimp only
      by_cases ht : t ∈ B
      · simp only [Set.indicator_of_mem ht]
        exact ((W t).le_opNorm (f t)).trans (mul_le_mul_of_nonneg_right (hWbd t) (norm_nonneg _))
      · simp only [Set.indicator_of_notMem ht, norm_zero]
        exact mul_nonneg hC (norm_nonneg _))

theorem blockMulOp_coeFn {B : Set Ω} (hB : MeasurableSet B) {C : ℝ} (hC : 0 ≤ C)
    (W : Ω → (H →L[ℝ] H)) (hWbd : ∀ t, ‖W t‖ ≤ C)
    (hWsot : ∀ u : H, MeasureTheory.AEStronglyMeasurable (fun t => W t u) (μ.restrict B))
    (f : Ω →₁[μ] H) :
    (blockMulOp (μ := μ) hB hC W hWbd hWsot f : Ω → H) =ᵐ[μ] B.indicator (fun t => W t (f t)) :=
  (blockMulOp_memLp hB hC W hWbd hWsot f).coeFn_toLp

theorem blockMulOp_norm_le {B : Set Ω} (hB : MeasurableSet B) {C : ℝ} (hC : 0 ≤ C)
    (W : Ω → (H →L[ℝ] H)) (hWbd : ∀ t, ‖W t‖ ≤ C)
    (hWsot : ∀ u : H, MeasureTheory.AEStronglyMeasurable (fun t => W t u) (μ.restrict B)) :
    ‖blockMulOp (μ := μ) hB hC W hWbd hWsot‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun f => by
    rw [MeasureTheory.L1.norm_eq_integral_norm, MeasureTheory.L1.norm_eq_integral_norm,
      ← MeasureTheory.integral_const_mul]
    have hcongr : ∫ t, ‖blockMulOp (μ := μ) hB hC W hWbd hWsot f t‖ ∂μ =
        ∫ t, ‖B.indicator (fun s => W s (f s)) t‖ ∂μ :=
      MeasureTheory.integral_congr_ae <| (blockMulOp_coeFn hB hC W hWbd hWsot f).mono fun t ht =>
        congrArg norm ht
    rw [hcongr]
    refine MeasureTheory.integral_mono
      (MeasureTheory.memLp_one_iff_integrable.mp (blockMulOp_memLp hB hC W hWbd hWsot f)).norm
      ((MeasureTheory.L1.integrable_coeFn f).norm.const_mul C) fun t => ?_
    by_cases ht : t ∈ B
    · simp only [Set.indicator_of_mem ht]
      exact ((W t).le_opNorm (f t)).trans (mul_le_mul_of_nonneg_right (hWbd t) (norm_nonneg (f t)))
    · simp only [Set.indicator_of_notMem ht, norm_zero]
      exact mul_nonneg hC (norm_nonneg (f t))

theorem blockMulOp_norm_le_bandProj {B : Set Ω} (hB : MeasurableSet B) {C : ℝ} (hC : 0 ≤ C)
    (W : Ω → (H →L[ℝ] H)) (hWbd : ∀ t, ‖W t‖ ≤ C)
    (hWsot : ∀ u : H, MeasureTheory.AEStronglyMeasurable (fun t => W t u) (μ.restrict B))
    (f : Ω →₁[μ] H) :
    ‖blockMulOp (μ := μ) hB hC W hWbd hWsot f‖ ≤ C * ‖bandProj (μ := μ) B hB f‖ := by
  have heq : blockMulOp (μ := μ) hB hC W hWbd hWsot f =
      blockMulOp (μ := μ) hB hC W hWbd hWsot (bandProj (μ := μ) B hB f) := by
    rw [MeasureTheory.Lp.ext_iff]
    filter_upwards [blockMulOp_coeFn hB hC W hWbd hWsot f,
      blockMulOp_coeFn hB hC W hWbd hWsot (bandProj B hB f),
      bandProj_coeFn B hB f] with t h1 h2 h3
    rw [h1, h2]
    by_cases ht : t ∈ B <;> simp [ht, h3]
  rw [heq]
  exact ((blockMulOp hB hC W hWbd hWsot).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (blockMulOp_norm_le hB hC W hWbd hWsot) (norm_nonneg _))

/-- Assemble a bounded local SOT-measurable skew multiplier on `L₁(μ, H)` from block fields `W_B`
on a maximal pairwise essentially disjoint family `ℱ`, proving `‖M_W‖ ≤ C` and `v(M_W) = 0`. -/
noncomputable def localSkewOp {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    {C : ℝ} (hC : 0 ≤ C) (W : ℱ → Ω → (H →L[ℝ] H))
    (hWskew : ∀ (B : ℱ) (t : Ω), IsSkewAdjoint (W B t))
    (hWbd : ∀ (B : ℱ) (t : Ω), ‖W B t‖ ≤ C)
    (hWsot : ∀ (B : ℱ) (u : H), MeasureTheory.AEStronglyMeasurable (fun t => W B t u) (μ.restrict B.1)) :
    (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H) :=
  let blk : ℱ → (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H) := fun B =>
    blockMulOp (μ := μ) (hℱ.1.1 B.1 B.2).1 hC (W B) (hWbd B) (hWsot B)
  have hsumm_norm : ∀ f : Ω →₁[μ] H, Summable (fun B : ℱ => ‖blk B f‖) := fun f =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun B => blockMulOp_norm_le_bandProj (hℱ.1.1 B.1 B.2).1 hC (W B) (hWbd B) (hWsot B) f)
      ((essDisj_hasSum hℱ f).2.summable.mul_left C)
  have hsumm : ∀ f : Ω →₁[μ] H, Summable (fun B : ℱ => blk B f) := fun f =>
    (hsumm_norm f).of_norm
  LinearMap.mkContinuous
    { toFun := fun f => ∑' B : ℱ, blk B f
      map_add' := fun f g => by
        simp_rw [map_add]
        exact (hsumm f).tsum_add (hsumm g)
      map_smul' := fun c f => by
        simp_rw [map_smul, RingHom.id_apply]
        exact ((hsumm f).hasSum.const_smul c).tsum_eq }
    C
    (fun f => by
      calc ‖∑' B : ℱ, blk B f‖ ≤ ∑' B : ℱ, ‖blk B f‖ := norm_tsum_le_tsum_norm (hsumm_norm f)
        _ ≤ ∑' B : ℱ, C * ‖bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 f‖ :=
            (hsumm_norm f).tsum_le_tsum
              (fun B => blockMulOp_norm_le_bandProj (hℱ.1.1 B.1 B.2).1 hC (W B) (hWbd B) (hWsot B) f)
              ((essDisj_hasSum hℱ f).2.summable.mul_left C)
        _ = C * ∑' B : ℱ, ‖bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 f‖ := tsum_mul_left
        _ = C * ‖f‖ := by rw [(essDisj_hasSum hℱ f).2.tsum_eq])

private theorem localSkewOp_apply {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    {C : ℝ} (hC : 0 ≤ C) (W : ℱ → Ω → (H →L[ℝ] H))
    (hWskew : ∀ (B : ℱ) (t : Ω), IsSkewAdjoint (W B t))
    (hWbd : ∀ (B : ℱ) (t : Ω), ‖W B t‖ ≤ C)
    (hWsot : ∀ (B : ℱ) (u : H), MeasureTheory.AEStronglyMeasurable (fun t => W B t u) (μ.restrict B.1))
    (f : Ω →₁[μ] H) :
    localSkewOp (μ := μ) hℱ hC W hWskew hWbd hWsot f =
      ∑' B : ℱ, blockMulOp (μ := μ) (hℱ.1.1 B.1 B.2).1 hC (W B) (hWbd B) (hWsot B) f :=
  rfl

private theorem localSkewOp_summable_norm {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    {C : ℝ} (hC : 0 ≤ C) (W : ℱ → Ω → (H →L[ℝ] H))
    (hWbd : ∀ (B : ℱ) (t : Ω), ‖W B t‖ ≤ C)
    (hWsot : ∀ (B : ℱ) (u : H), MeasureTheory.AEStronglyMeasurable (fun t => W B t u) (μ.restrict B.1))
    (f : Ω →₁[μ] H) :
    Summable (fun B : ℱ => ‖blockMulOp (μ := μ) (hℱ.1.1 B.1 B.2).1 hC (W B) (hWbd B) (hWsot B) f‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun B => blockMulOp_norm_le_bandProj (hℱ.1.1 B.1 B.2).1 hC (W B) (hWbd B) (hWsot B) f)
    ((essDisj_hasSum hℱ f).2.summable.mul_left C)

private theorem localSkewOp_summable {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    {C : ℝ} (hC : 0 ≤ C) (W : ℱ → Ω → (H →L[ℝ] H))
    (hWbd : ∀ (B : ℱ) (t : Ω), ‖W B t‖ ≤ C)
    (hWsot : ∀ (B : ℱ) (u : H), MeasureTheory.AEStronglyMeasurable (fun t => W B t u) (μ.restrict B.1))
    (f : Ω →₁[μ] H) :
    Summable (fun B : ℱ => blockMulOp (μ := μ) (hℱ.1.1 B.1 B.2).1 hC (W B) (hWbd B) (hWsot B) f) :=
  (localSkewOp_summable_norm hℱ hC W hWbd hWsot f).of_norm

theorem localSkewOp_norm_le {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    {C : ℝ} (hC : 0 ≤ C) (W : ℱ → Ω → (H →L[ℝ] H))
    (hWskew : ∀ (B : ℱ) (t : Ω), IsSkewAdjoint (W B t))
    (hWbd : ∀ (B : ℱ) (t : Ω), ‖W B t‖ ≤ C)
    (hWsot : ∀ (B : ℱ) (u : H), MeasureTheory.AEStronglyMeasurable (fun t => W B t u) (μ.restrict B.1)) :
    ‖localSkewOp (μ := μ) hℱ hC W hWskew hWbd hWsot‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun f => by
    have hsumm_norm := localSkewOp_summable_norm hℱ hC W hWbd hWsot f
    rw [localSkewOp_apply]
    calc ‖∑' B : ℱ, blockMulOp (μ := μ) (hℱ.1.1 B.1 B.2).1 hC (W B) (hWbd B) (hWsot B) f‖
        ≤ ∑' B : ℱ, ‖blockMulOp (μ := μ) (hℱ.1.1 B.1 B.2).1 hC (W B) (hWbd B) (hWsot B) f‖ :=
            norm_tsum_le_tsum_norm hsumm_norm
      _ ≤ ∑' B : ℱ, C * ‖bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 f‖ :=
          hsumm_norm.tsum_le_tsum
            (fun B => blockMulOp_norm_le_bandProj (hℱ.1.1 B.1 B.2).1 hC (W B) (hWbd B) (hWsot B) f)
            ((essDisj_hasSum hℱ f).2.summable.mul_left C)
      _ = C * ∑' B : ℱ, ‖bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 f‖ := tsum_mul_left
      _ = C * ‖f‖ := by rw [(essDisj_hasSum hℱ f).2.tsum_eq]

private theorem bandProj_blockMulOp_self {B : Set Ω} (hB : MeasurableSet B)
    {C : ℝ} (hC : 0 ≤ C) (W : Ω → (H →L[ℝ] H)) (hWbd : ∀ t, ‖W t‖ ≤ C)
    (hWsot : ∀ u : H, MeasureTheory.AEStronglyMeasurable (fun t => W t u) (μ.restrict B))
    (f : Ω →₁[μ] H) :
    bandProj (μ := μ) B hB (blockMulOp (μ := μ) hB hC W hWbd hWsot f) =
      blockMulOp (μ := μ) hB hC W hWbd hWsot f := by
  rw [MeasureTheory.Lp.ext_iff]
  filter_upwards [bandProj_coeFn B hB (blockMulOp hB hC W hWbd hWsot f),
    blockMulOp_coeFn hB hC W hWbd hWsot f] with t h1 h2
  rw [h1]
  by_cases ht : t ∈ B
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht, h2, Set.indicator_of_notMem ht]

private theorem bandProj_blockMulOp_of_ne {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    {C : ℝ} (hC : 0 ≤ C) (W : ℱ → Ω → (H →L[ℝ] H))
    (hWbd : ∀ (B : ℱ) (t : Ω), ‖W B t‖ ≤ C)
    (hWsot : ∀ (B : ℱ) (u : H), MeasureTheory.AEStronglyMeasurable (fun t => W B t u) (μ.restrict B.1))
    (B : ℱ) (hB : MeasurableSet B.1) {B' : ℱ} (hEq : B' ≠ B) (f : Ω →₁[μ] H) :
    bandProj (μ := μ) B.1 hB
      (blockMulOp (μ := μ) (hℱ.1.1 B'.1 B'.2).1 hC (W B') (hWbd B') (hWsot B') f) = 0 := by
  rw [MeasureTheory.Lp.ext_iff]
  have h0 : μ (B.1 ∩ B'.1) = 0 := hℱ.1.2 B.1 B.2 B'.1 B'.2 (fun h => hEq (Subtype.ext h.symm))
  have hnot : ∀ᵐ t ∂μ, ¬ (t ∈ B.1 ∧ t ∈ B'.1) :=
    MeasureTheory.ae_iff.mpr (by simpa [Set.mem_inter_iff] using h0)
  filter_upwards [bandProj_coeFn B.1 hB (blockMulOp (hℱ.1.1 B'.1 B'.2).1 hC (W B') (hWbd B') (hWsot B') f),
    blockMulOp_coeFn (hℱ.1.1 B'.1 B'.2).1 hC (W B') (hWbd B') (hWsot B') f,
    MeasureTheory.Lp.coeFn_zero H 1 μ, hnot] with t h1 h2 hz hn
  rw [h1, hz, Pi.zero_apply]
  by_cases htB : t ∈ B.1
  · rw [Set.indicator_of_mem htB, h2, Set.indicator_of_notMem fun htB' => hn ⟨htB, htB'⟩]
  · rw [Set.indicator_of_notMem htB]

private theorem blockMulOp_bandProj_self {B : Set Ω} (hB : MeasurableSet B)
    {C : ℝ} (hC : 0 ≤ C) (W : Ω → (H →L[ℝ] H)) (hWbd : ∀ t, ‖W t‖ ≤ C)
    (hWsot : ∀ u : H, MeasureTheory.AEStronglyMeasurable (fun t => W t u) (μ.restrict B))
    (f : Ω →₁[μ] H) :
    blockMulOp (μ := μ) hB hC W hWbd hWsot (bandProj (μ := μ) B hB f) =
      blockMulOp (μ := μ) hB hC W hWbd hWsot f := by
  rw [MeasureTheory.Lp.ext_iff]
  filter_upwards [blockMulOp_coeFn hB hC W hWbd hWsot (bandProj B hB f),
    blockMulOp_coeFn hB hC W hWbd hWsot f, bandProj_coeFn B hB f] with t h1 h2 h3
  rw [h1, h2]
  by_cases ht : t ∈ B
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, h3, Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]

private theorem blockMulOp_bandProj_of_ne {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    {C : ℝ} (hC : 0 ≤ C) (W : ℱ → Ω → (H →L[ℝ] H))
    (hWbd : ∀ (B : ℱ) (t : Ω), ‖W B t‖ ≤ C)
    (hWsot : ∀ (B : ℱ) (u : H), MeasureTheory.AEStronglyMeasurable (fun t => W B t u) (μ.restrict B.1))
    (B : ℱ) (hB : MeasurableSet B.1) {B' : ℱ} (hEq : B' ≠ B) (f : Ω →₁[μ] H) :
    blockMulOp (μ := μ) (hℱ.1.1 B'.1 B'.2).1 hC (W B') (hWbd B') (hWsot B')
      (bandProj (μ := μ) B.1 hB f) = 0 := by
  rw [MeasureTheory.Lp.ext_iff]
  have h0 : μ (B.1 ∩ B'.1) = 0 := hℱ.1.2 B.1 B.2 B'.1 B'.2 (fun h => hEq (Subtype.ext h.symm))
  have hnot : ∀ᵐ t ∂μ, ¬ (t ∈ B.1 ∧ t ∈ B'.1) :=
    MeasureTheory.ae_iff.mpr (by simpa [Set.mem_inter_iff] using h0)
  filter_upwards [blockMulOp_coeFn (hℱ.1.1 B'.1 B'.2).1 hC (W B') (hWbd B') (hWsot B') (bandProj B.1 hB f),
    bandProj_coeFn B.1 hB f, MeasureTheory.Lp.coeFn_zero H 1 μ, hnot] with t h1 h2 hz hn
  rw [h1, hz, Pi.zero_apply]
  by_cases htB' : t ∈ B'.1
  · rw [Set.indicator_of_mem htB', h2, Set.indicator_of_notMem fun htB => hn ⟨htB, htB'⟩, map_zero]
  · rw [Set.indicator_of_notMem htB']

theorem localSkewOp_bandProj {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    {C : ℝ} (hC : 0 ≤ C) (W : ℱ → Ω → (H →L[ℝ] H))
    (hWskew : ∀ (B : ℱ) (t : Ω), IsSkewAdjoint (W B t))
    (hWbd : ∀ (B : ℱ) (t : Ω), ‖W B t‖ ≤ C)
    (hWsot : ∀ (B : ℱ) (u : H), MeasureTheory.AEStronglyMeasurable (fun t => W B t u) (μ.restrict B.1))
    (B : ℱ) (hB : MeasurableSet B.1) (f : Ω →₁[μ] H) :
    localSkewOp (μ := μ) hℱ hC W hWskew hWbd hWsot (bandProj (μ := μ) B.1 hB f) =
      blockMulOp (μ := μ) hB hC (W B) (hWbd B) (hWsot B) f ∧
    bandProj (μ := μ) B.1 hB (localSkewOp (μ := μ) hℱ hC W hWskew hWbd hWsot f) =
      blockMulOp (μ := μ) hB hC (W B) (hWbd B) (hWsot B) f := by
  constructor
  · rw [localSkewOp_apply, tsum_eq_single B (fun B' hne =>
        blockMulOp_bandProj_of_ne hℱ hC W hWbd hWsot B hB hne f)]
    exact blockMulOp_bandProj_self hB hC (W B) (hWbd B) (hWsot B) f
  · rw [localSkewOp_apply]
    have hs := (localSkewOp_summable hℱ hC W hWbd hWsot f).hasSum.map
      (bandProj (μ := μ) B.1 hB) (bandProj (μ := μ) B.1 hB).continuous
    rw [← hs.tsum_eq]
    simp only [Function.comp_apply]
    rw [tsum_eq_single B (fun B' hne =>
        bandProj_blockMulOp_of_ne hℱ hC W hWbd hWsot B hB hne f)]
    exact bandProj_blockMulOp_self hB hC (W B) (hWbd B) (hWsot B) f

theorem localSkewOp_isLocalSkew {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    {C : ℝ} (hC : 0 ≤ C) (W : ℱ → Ω → (H →L[ℝ] H))
    (hWskew : ∀ (B : ℱ) (t : Ω), IsSkewAdjoint (W B t))
    (hWbd : ∀ (B : ℱ) (t : Ω), ‖W B t‖ ≤ C)
    (hWsot : ∀ (B : ℱ) (u : H), MeasureTheory.AEStronglyMeasurable (fun t => W B t u) (μ.restrict B.1)) :
    IsLocalSkewMultiplier μ ℱ (localSkewOp (μ := μ) hℱ hC W hWskew hWbd hWsot) := by
  refine ⟨C, hC, W, fun B t => ⟨hWskew B t, hWbd B t⟩, hWsot, fun B hB f => ?_⟩
  obtain ⟨hleft, hright⟩ := localSkewOp_bandProj hℱ hC W hWskew hWbd hWsot B hB f
  refine ⟨hleft.trans hright.symm, ?_⟩
  change (bandProj (μ := μ) B.1 hB (localSkewOp (μ := μ) hℱ hC W hWskew hWbd hWsot f) : Ω → H) =ᵐ[μ]
    B.1.indicator (fun t => W B t (f t))
  rw [hright]
  exact blockMulOp_coeFn hB hC (W B) (hWbd B) (hWsot B) f

private theorem blockMulOp_add_smul_norm_le {B : Set Ω} (hB : MeasurableSet B)
    {C : ℝ} (hC : 0 ≤ C) (W : Ω → (H →L[ℝ] H))
    (hWskew : ∀ t, IsSkewAdjoint (W t))
    (hWbd : ∀ t, ‖W t‖ ≤ C)
    (hWsot : ∀ u : H, MeasureTheory.AEStronglyMeasurable (fun t => W t u) (μ.restrict B))
    {σ s : ℝ} (hσ : |σ| = 1) (hs : 0 < s) (f : Ω →₁[μ] H) :
    ‖bandProj (μ := μ) B hB f + (σ * s) • blockMulOp (μ := μ) hB hC W hWbd hWsot f‖ ≤
      Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖bandProj (μ := μ) B hB f‖ := by
  rw [MeasureTheory.L1.norm_eq_integral_norm, bandProj_norm_eq_setIntegral,
    ← MeasureTheory.integral_const_mul]
  have hae : (fun t => (bandProj (μ := μ) B hB f + (σ * s) • blockMulOp (μ := μ) hB hC W hWbd hWsot f) t) =ᵐ[μ]
      B.indicator (fun t => f t + (σ * s) • W t (f t)) := by
    filter_upwards [MeasureTheory.Lp.coeFn_add (bandProj B hB f) ((σ * s) • blockMulOp hB hC W hWbd hWsot f),
      bandProj_coeFn B hB f, MeasureTheory.Lp.coeFn_smul (σ * s) (blockMulOp hB hC W hWbd hWsot f),
      blockMulOp_coeFn hB hC W hWbd hWsot f] with t hadd hb hsm hblk
    rw [hadd, Pi.add_apply, hb, hsm, Pi.smul_apply, hblk]
    by_cases ht : t ∈ B <;> simp [ht]
  have hcongr : ∫ t, ‖(bandProj (μ := μ) B hB f + (σ * s) • blockMulOp (μ := μ) hB hC W hWbd hWsot f) t‖ ∂μ =
      ∫ t in B, ‖f t + (σ * s) • W t (f t)‖ ∂μ := by
    rw [← MeasureTheory.integral_indicator hB]
    refine MeasureTheory.integral_congr_ae (hae.mono fun t ht => ?_)
    dsimp only at ht ⊢
    rw [ht]
    by_cases htB : t ∈ B <;> simp [htB]
  rw [hcongr]
  have hint_lhs : MeasureTheory.IntegrableOn (fun t => ‖f t + (σ * s) • W t (f t)‖) B μ := by
    refine (MeasureTheory.L1.integrable_coeFn
      (bandProj (μ := μ) B hB f + (σ * s) • blockMulOp (μ := μ) hB hC W hWbd hWsot f)).restrict.norm.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_of_ae hae, MeasureTheory.ae_restrict_mem hB] with t ht htB
    rw [ht, Set.indicator_of_mem htB]
  refine MeasureTheory.setIntegral_mono_ae_restrict hint_lhs
    ((MeasureTheory.L1.integrable_coeFn f).norm.const_mul _).integrableOn ?_
  filter_upwards with t
  have hsq : ‖f t + (σ * s) • W t (f t)‖ ^ 2 ≤ (1 + C ^ 2 * s ^ 2) * ‖f t‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_pos hs,
      inner_smul_right, inner_self_eq_zero_of_isSkewAdjoint (hWskew t) (f t), mul_zero,
      mul_zero, add_zero, mul_pow]
    have hWle : ‖W t (f t)‖ ≤ C * ‖f t‖ :=
      ((W t).le_opNorm (f t)).trans (mul_le_mul_of_nonneg_right (hWbd t) (norm_nonneg (f t)))
    have hWsq : ‖W t (f t)‖ ^ 2 ≤ C ^ 2 * ‖f t‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hWle 2
    nlinarith [sq_nonneg s, hWsq]
  calc ‖f t + (σ * s) • W t (f t)‖ = Real.sqrt (‖f t + (σ * s) • W t (f t)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖f t‖ ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖f t‖ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

theorem numericalRadius_localSkewOp_eq_zero {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    {C : ℝ} (hC : 0 ≤ C) (W : ℱ → Ω → (H →L[ℝ] H))
    (hWskew : ∀ (B : ℱ) (t : Ω), IsSkewAdjoint (W B t))
    (hWbd : ∀ (B : ℱ) (t : Ω), ‖W B t‖ ≤ C)
    (hWsot : ∀ (B : ℱ) (u : H), MeasureTheory.AEStronglyMeasurable (fun t => W B t u) (μ.restrict B.1)) :
    numericalRadius (localSkewOp (μ := μ) hℱ hC W hWskew hWbd hWsot) = 0 := by
  have hbound : ∀ (σ : ℝ), |σ| = 1 → ∀ (s : ℝ), 0 < s →
      ‖ContinuousLinearMap.id ℝ (Ω →₁[μ] H) + (σ * s) • localSkewOp (μ := μ) hℱ hC W hWskew hWbd hWsot‖ ≤
        Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) := by
    intro σ hσ s hs
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f => ?_
    have hsumm_blk := localSkewOp_summable hℱ hC W hWbd hWsot f
    have hhas : HasSum
        (fun B : ℱ => bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 f +
          (σ * s) • blockMulOp (μ := μ) (hℱ.1.1 B.1 B.2).1 hC (W B) (hWbd B) (hWsot B) f)
        (f + (σ * s) • localSkewOp (μ := μ) hℱ hC W hWskew hWbd hWsot f) := by
      rw [localSkewOp_apply]
      exact (essDisj_hasSum hℱ f).1.add (hsumm_blk.hasSum.const_smul (σ * s))
    have hterm : ∀ B : ℱ,
        ‖bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 f +
          (σ * s) • blockMulOp (μ := μ) (hℱ.1.1 B.1 B.2).1 hC (W B) (hWbd B) (hWsot B) f‖ ≤
        Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 f‖ :=
      fun B => blockMulOp_add_smul_norm_le (hℱ.1.1 B.1 B.2).1 hC (W B) (hWskew B) (hWbd B) (hWsot B) hσ hs f
    have hsumm_n : Summable (fun B : ℱ =>
        ‖bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 f +
          (σ * s) • blockMulOp (μ := μ) (hℱ.1.1 B.1 B.2).1 hC (W B) (hWbd B) (hWsot B) f‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
        ((essDisj_hasSum hℱ f).2.summable.mul_left _)
    have happ : (ContinuousLinearMap.id ℝ (Ω →₁[μ] H) +
        (σ * s) • localSkewOp (μ := μ) hℱ hC W hWskew hWbd hWsot) f =
        f + (σ * s) • localSkewOp (μ := μ) hℱ hC W hWskew hWbd hWsot f := by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply]
    rw [happ, ← hhas.tsum_eq]
    calc ‖∑' B : ℱ, (bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 f +
            (σ * s) • blockMulOp (μ := μ) (hℱ.1.1 B.1 B.2).1 hC (W B) (hWbd B) (hWsot B) f)‖
        ≤ ∑' B : ℱ, ‖bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 f +
            (σ * s) • blockMulOp (μ := μ) (hℱ.1.1 B.1 B.2).1 hC (W B) (hWbd B) (hWsot B) f‖ :=
            norm_tsum_le_tsum_norm hsumm_n
      _ ≤ ∑' B : ℱ, Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) *
            ‖bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 f‖ :=
            hsumm_n.tsum_le_tsum hterm ((essDisj_hasSum hℱ f).2.summable.mul_left _)
      _ = Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) *
            ∑' B : ℱ, ‖bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 f‖ := tsum_mul_left
      _ = Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖f‖ := by rw [(essDisj_hasSum hℱ f).2.tsum_eq]
  refine le_antisymm ?_ (numericalRadius_nonneg _)
  refine numericalRadius_le_of_norm_id_add_smul_le le_rfl (sq_nonneg C)
    (fun s hs => by
      have h := hbound 1 (by norm_num) s hs
      rwa [one_mul] at h)
    (fun s hs => by
      have h := hbound (-1) (by norm_num) s hs
      have heq : ContinuousLinearMap.id ℝ (Ω →₁[μ] H) + (-1 * s) • localSkewOp hℱ hC W hWskew hWbd hWsot =
          ContinuousLinearMap.id ℝ (Ω →₁[μ] H) - s • localSkewOp hℱ hC W hWskew hWbd hWsot := by
        refine ContinuousLinearMap.ext fun f => ?_
        let g := localSkewOp hℱ hC W hWskew hWbd hWsot f
        rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
          MeasureTheory.Lp.ext_iff]
        filter_upwards [MeasureTheory.Lp.coeFn_add f ((-1 * s) • g),
          MeasureTheory.Lp.coeFn_sub f (s • g),
          MeasureTheory.Lp.coeFn_smul (-1 * s) g, MeasureTheory.Lp.coeFn_smul s g] with t h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, Pi.sub_apply, h3, h4, Pi.smul_apply, Pi.smul_apply,
          neg_one_mul, neg_smul, sub_eq_add_neg]
      rwa [heq] at h)

end LocalSkew

end EssDisjLocalSkew

/-! ### Theorem 4.3 (`CL-04`): Steps 1–2 (`L₁(μ, H)` Localization and Finite-Dimensional `H`) -/

section Theorem43

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem stronglyMeasurable_clm_apply {f : Ω → (H →L[ℝ] H)}
    (hf : MeasureTheory.StronglyMeasurable f) (u : H) :
    MeasureTheory.StronglyMeasurable (fun t => f t u) :=
  (ContinuousLinearMap.apply ℝ H u).continuous.comp_stronglyMeasurable hf

private theorem stronglyMeasurable_finset_sum {α E : Type*} [NormedAddCommGroup E]
    (s : Finset α) (F : α → Ω → E)
    (hF : ∀ a ∈ s, MeasureTheory.StronglyMeasurable (F a)) :
    MeasureTheory.StronglyMeasurable (fun t => ∑ a ∈ s, F a t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MeasureTheory.stronglyMeasurable_const
  | @insert a s ha ih =>
    have h1 : (fun t => ∑ x ∈ insert a s, F x t) = fun t => F a t + ∑ x ∈ s, F x t := by
      funext t; exact Finset.sum_insert ha
    rw [h1]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun x hx => hF x (Finset.mem_insert_of_mem hx))

private theorem aestronglyMeasurable_inner {u v : Ω → H}
    (hu : MeasureTheory.AEStronglyMeasurable u μ)
    (hv : MeasureTheory.AEStronglyMeasurable v μ) :
    MeasureTheory.AEStronglyMeasurable (fun t => inner ℝ (u t) (v t)) μ := by
  let g := hu.mk u
  have hg_sm : MeasureTheory.StronglyMeasurable g := hu.stronglyMeasurable_mk
  have hug : u =ᵐ[μ] g := hu.ae_eq_mk
  have happrox : ∀ n : ℕ, MeasureTheory.AEStronglyMeasurable (fun t => inner ℝ (hg_sm.approx n t) (v t)) μ := by
    intro n
    let s := hg_sm.approx n
    have hdecomp : (fun t => inner ℝ (s t) (v t)) =
        ∑ w ∈ s.range, (s ⁻¹' {w}).indicator (fun r => inner ℝ w (v r)) := by
      ext t
      rw [Finset.sum_apply, Finset.sum_eq_single (s t)]
      · rw [Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton (s t)))]
      · intro w _ hne
        rw [Set.indicator_of_notMem (by simpa [Set.mem_preimage, Set.mem_singleton_iff] using hne.symm)]
      · intro hnot; exact absurd (s.mem_range_self t) hnot
    rw [hdecomp]
    exact Finset.aestronglyMeasurable_sum s.range fun w _ =>
      (((InnerProductSpace.toDual ℝ H w).continuous.comp_aestronglyMeasurable hv).congr
        (Filter.Eventually.of_forall fun _ => InnerProductSpace.toDual_apply_apply)).indicator
        (s.measurableSet_fiber w)
  have hlim : ∀ᵐ t ∂μ, Filter.Tendsto (fun n => inner ℝ (hg_sm.approx n t) (v t)) Filter.atTop
      (nhds (inner ℝ (g t) (v t))) :=
    Filter.Eventually.of_forall fun t => by
      have hcont : Filter.Tendsto (fun n => InnerProductSpace.toDual ℝ H (v t) (hg_sm.approx n t))
          Filter.atTop (nhds (InnerProductSpace.toDual ℝ H (v t) (g t))) :=
        ((InnerProductSpace.toDual ℝ H (v t)).continuous.continuousAt.tendsto).comp
          (hg_sm.tendsto_approx t)
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm] at hcont
      exact hcont.congr fun n => by rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  exact (aestronglyMeasurable_of_tendsto_ae Filter.atTop happrox hlim).congr
    (hug.symm.mono fun t ht => by dsimp only; rw [ht])

private theorem indicatorConstLp_zero_eq {Eset : Set Ω} (hE : MeasurableSet Eset) (hEfin : μ Eset ≠ ∞) :
    MeasureTheory.indicatorConstLp (μ := μ) 1 hE hEfin (0 : H) = 0 := by
  rw [MeasureTheory.Lp.ext_iff]
  filter_upwards [MeasureTheory.indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hE) (hμs := hEfin) (c := (0 : H)),
    MeasureTheory.Lp.coeFn_zero H 1 μ] with t h1 h2
  rw [h1, h2, Pi.zero_apply]; simp

private theorem indicatorConstLp_smul_eq {Eset : Set Ω} (hE : MeasurableSet Eset) (hEfin : μ Eset ≠ ∞)
    (r : ℝ) (v : H) :
    MeasureTheory.indicatorConstLp (μ := μ) 1 hE hEfin (r • v) =
      r • MeasureTheory.indicatorConstLp (μ := μ) 1 hE hEfin v := by
  rw [MeasureTheory.Lp.ext_iff]
  filter_upwards [MeasureTheory.indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hE) (hμs := hEfin) (c := r • v),
    MeasureTheory.Lp.coeFn_smul r (MeasureTheory.indicatorConstLp (μ := μ) 1 hE hEfin v),
    MeasureTheory.indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hE) (hμs := hEfin) (c := v)] with t h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3]
  by_cases ht : t ∈ Eset <;> simp [ht]

/-- Step 1 (4.1): Fundamental localization state inequality on arbitrary `(Ω, μ)` and arbitrary
real Hilbert space `H`. -/
theorem l1_localization_state_le (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H))
    {E : Set Ω} (hE : MeasurableSet E) (hEpos : 0 < μ E) (hEfin : μ E ≠ ∞)
    {v : H} (hv : ‖v‖ = 1) :
    |(μ.real E)⁻¹ * ∫ t in E, inner ℝ v (U (MeasureTheory.indicatorConstLp 1 hE hEfin v) t) ∂μ| +
      (μ.real E)⁻¹ * ∫ t in Eᶜ, ‖U (MeasureTheory.indicatorConstLp 1 hE hEfin v) t‖ ∂μ ≤
        numericalRadius U := by
  classical
  have hμE_pos : 0 < μ.real E := ENNReal.toReal_pos hEpos.ne' hEfin
  let fEv : Ω →₁[μ] H := (μ.real E)⁻¹ • MeasureTheory.indicatorConstLp 1 hE hEfin v
  have hfEv_norm : ‖fEv‖ = 1 := by
    dsimp only [fEv]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμE_pos),
      MeasureTheory.norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, hv, one_mul,
      ENNReal.toReal_one, div_one, Real.rpow_one, inv_mul_cancel₀ hμE_pos.ne']
  let g : Ω →₁[μ] H := U fEv
  let Idiag : ℝ := ∫ t in E, inner ℝ v (g t) ∂μ
  let σ : ℝ := if 0 ≤ Idiag then 1 else -1
  have hσabs : |σ| = 1 := by by_cases h : 0 ≤ Idiag <;> simp [σ, h]
  let hfn : Ω → H := fun t =>
    if t ∈ E then v else if g t = 0 then 0 else (σ * ‖g t‖⁻¹) • g t
  have hh_meas : MeasureTheory.AEStronglyMeasurable hfn μ := by
    have hg_m := MeasureTheory.Lp.aestronglyMeasurable g
    have hsec : MeasureTheory.AEStronglyMeasurable (fun t => if g t = 0 then (0 : H) else (σ * ‖g t‖⁻¹) • g t) μ :=
      (((show AEMeasurable (fun _ : Ω => σ) μ from aemeasurable_const).mul
        hg_m.norm.aemeasurable.inv).aestronglyMeasurable.smul hg_m).congr
        (Filter.Eventually.of_forall fun t => by by_cases h : g t = 0 <;> simp [h])
    exact (MeasureTheory.AEStronglyMeasurable.piecewise hE.nullMeasurableSet
      (show MeasureTheory.AEStronglyMeasurable (fun _ : Ω => v) (μ.restrict E) from
        MeasureTheory.aestronglyMeasurable_const)
      hsec.restrict).congr
      (Filter.Eventually.of_forall fun t => by simp [hfn, Set.piecewise])
  have hh_norm : ∀ t, ‖hfn t‖ ≤ 1 := fun t => by
    dsimp only [hfn]
    by_cases ht : t ∈ E
    · simp [ht, hv]
    · simp only [ht, ↓reduceIte]
      by_cases hg0 : g t = 0
      · simp [hg0]
      · have hp : 0 < ‖g t‖ := norm_pos_iff.mpr hg0
        simp only [hg0, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_mul, hσabs, one_mul,
          abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne', le_refl]
  have hint_hf : ∀ f : Ω →₁[μ] H, MeasureTheory.Integrable (fun t => inner ℝ (hfn t) (f t)) μ := fun f => by
    refine (MeasureTheory.L1.integrable_coeFn f).norm.mono'
      (aestronglyMeasurable_inner hh_meas (MeasureTheory.Lp.aestronglyMeasurable f)) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs]
    calc |inner ℝ (hfn t) (f t)| ≤ ‖hfn t‖ * ‖f t‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖f t‖ := mul_le_mul_of_nonneg_right (hh_norm t) (norm_nonneg _)
      _ = ‖f t‖ := one_mul _
  let Λ : StrongDual ℝ (Ω →₁[μ] H) :=
    LinearMap.mkContinuous
      { toFun := fun f => ∫ t, inner ℝ (hfn t) (f t) ∂μ
        map_add' := fun f₁ f₂ => by
          rw [← MeasureTheory.integral_add (hint_hf f₁) (hint_hf f₂)]
          exact MeasureTheory.integral_congr_ae <| (MeasureTheory.Lp.coeFn_add f₁ f₂).mono fun t ht => by
            dsimp only; rw [ht, Pi.add_apply, inner_add_right]
        map_smul' := fun c f => by
          rw [RingHom.id_apply, smul_eq_mul, ← MeasureTheory.integral_const_mul]
          exact MeasureTheory.integral_congr_ae <| (MeasureTheory.Lp.coeFn_smul c f).mono fun t ht => by
            dsimp only; rw [ht, Pi.smul_apply, inner_smul_right] }
      1
      (fun f => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [one_mul, MeasureTheory.L1.norm_eq_integral_norm]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
        refine MeasureTheory.integral_mono (hint_hf f).norm (MeasureTheory.L1.integrable_coeFn f).norm fun t => ?_
        rw [Real.norm_eq_abs]
        calc |inner ℝ (hfn t) (f t)| ≤ ‖hfn t‖ * ‖f t‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * ‖f t‖ := mul_le_mul_of_nonneg_right (hh_norm t) (norm_nonneg _)
          _ = ‖f t‖ := one_mul _)
  have hΛ_fEv : Λ fEv = 1 := by
    change ∫ t, inner ℝ (hfn t) (fEv t) ∂μ = 1
    have hcongr : (fun t => inner ℝ (hfn t) (fEv t)) =ᵐ[μ] E.indicator (fun _ => (μ.real E)⁻¹) := by
      filter_upwards [MeasureTheory.Lp.coeFn_smul (μ.real E)⁻¹ (MeasureTheory.indicatorConstLp 1 hE hEfin v),
        MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hE) (hμs := hEfin) (c := v)] with t h1 h2
      rw [h1, Pi.smul_apply, h2]
      by_cases ht : t ∈ E
      · simp [ht, hfn, inner_smul_right, real_inner_self_eq_norm_sq, hv]
      · simp [ht]
    rw [MeasureTheory.integral_congr_ae hcongr, MeasureTheory.integral_indicator_const _ hE,
      smul_eq_mul, mul_inv_cancel₀ hμE_pos.ne']
  have hΛ_norm : ‖Λ‖ = 1 := le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) (by
    have h1 := Λ.le_opNorm fEv
    rw [hΛ_fEv, hfEv_norm, Real.norm_eq_abs, abs_one, mul_one] at h1
    exact h1)
  have hpair : IsNormingPair fEv Λ := ⟨hfEv_norm, hΛ_norm, hΛ_fEv⟩
  have hle := le_numericalRadius U hpair
  have hΛg : Λ g = Idiag + σ * ∫ t in Eᶜ, ‖g t‖ ∂μ := by
    change ∫ t, inner ℝ (hfn t) (g t) ∂μ = _
    rw [← MeasureTheory.integral_add_compl hE (hint_hf g)]
    have h1 : ∫ t in E, inner ℝ (hfn t) (g t) ∂μ = Idiag :=
      MeasureTheory.setIntegral_congr_fun hE fun t ht => by simp [hfn, ht]
    have h2 : ∫ t in Eᶜ, inner ℝ (hfn t) (g t) ∂μ = σ * ∫ t in Eᶜ, ‖g t‖ ∂μ := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun hE.compl fun t ht => ?_
      have htE : t ∉ E := ht
      simp only [hfn, htE, ↓reduceIte]
      by_cases hg0 : g t = 0
      · simp [hg0]
      · have hp : 0 < ‖g t‖ := norm_pos_iff.mpr hg0
        simp only [hg0, ↓reduceIte, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        rw [sq, mul_assoc σ, inv_mul_cancel_left₀ hp.ne']
    rw [h1, h2]
  have habs_Λg : |Λ g| = |Idiag| + ∫ t in Eᶜ, ‖g t‖ ∂μ := by
    have hoff_nn : 0 ≤ ∫ t in Eᶜ, ‖g t‖ ∂μ := MeasureTheory.setIntegral_nonneg hE.compl fun _ _ => norm_nonneg _
    rw [hΛg]
    by_cases h0 : 0 ≤ Idiag
    · simp only [σ, h0, ↓reduceIte, one_mul, abs_of_nonneg h0, abs_of_nonneg (add_nonneg h0 hoff_nn)]
    · have hneg : Idiag < 0 := lt_of_not_ge h0
      simp only [σ, h0, ↓reduceIte, neg_mul, one_mul, abs_of_neg hneg]
      rw [abs_of_neg (by linarith)]; ring
  have hg_coe : (g : Ω → H) =ᵐ[μ] fun t => (μ.real E)⁻¹ • U (MeasureTheory.indicatorConstLp 1 hE hEfin v) t := by
    dsimp only [g, fEv]; rw [map_smul]
    filter_upwards [MeasureTheory.Lp.coeFn_smul (μ.real E)⁻¹ (U (MeasureTheory.indicatorConstLp 1 hE hEfin v))] with t ht
    exact ht
  have hIdiag_eq : Idiag = (μ.real E)⁻¹ * ∫ t in E, inner ℝ v (U (MeasureTheory.indicatorConstLp 1 hE hEfin v) t) ∂μ := by
    dsimp only [Idiag]
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_ae hE (hg_coe.mono fun t ht _ => ?_)
    rw [ht, inner_smul_right]
  have hoff_eq : ∫ t in Eᶜ, ‖g t‖ ∂μ =
      (μ.real E)⁻¹ * ∫ t in Eᶜ, ‖U (MeasureTheory.indicatorConstLp 1 hE hEfin v) t‖ ∂μ := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_ae hE.compl (hg_coe.mono fun t ht _ => ?_)
    rw [ht, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμE_pos)]
  rw [← hIdiag_eq, ← hoff_eq, ← habs_Λg]
  exact hle

/-! #### Step 2: Finite-Dimensional `H` Contractive Projection & Sharp Residual Bound -/

/-- Scalar `(i, j)` matrix entry of `U_B = restrictL1 B ∘ U ∘ extendL1 B` on `L₁(μ.restrict B, ℝ)`. -/
noncomputable def scalarMatrixEntry {B : Set Ω} (hB : MeasurableSet B)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (u v : H) :
    (Ω →₁[μ.restrict B] ℝ) →L[ℝ] (Ω →₁[μ.restrict B] ℝ) :=
  ((InnerProductSpace.toDual ℝ H u).compLpL 1 (μ.restrict B)).comp <|
    (restrictL1 (μ := μ) B hB).comp <|
      U.comp <|
        (extendL1 (μ := μ) B hB).comp <|
          ((ContinuousLinearMap.id ℝ ℝ).smulRight v).compLpL 1 (μ.restrict B)

theorem scalarMatrixEntry_add {B : Set Ω} (hB : MeasurableSet B)
    (U₁ U₂ : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (u v : H) :
    scalarMatrixEntry (μ := μ) hB (U₁ + U₂) u v =
      scalarMatrixEntry (μ := μ) hB U₁ u v + scalarMatrixEntry (μ := μ) hB U₂ u v := by
  ext φ; simp [scalarMatrixEntry]

theorem scalarMatrixEntry_smul {B : Set Ω} (hB : MeasurableSet B)
    (c : ℝ) (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (u v : H) :
    scalarMatrixEntry (μ := μ) hB (c • U) u v =
      c • scalarMatrixEntry (μ := μ) hB U u v := by
  ext φ; simp [scalarMatrixEntry]

section FinDimProjection

variable [FiniteDimensional ℝ H]

private noncomputable def finDimMEntry {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ)
    (i j : Fin (Module.finrank ℝ H)) : Ω → ℝ :=
  letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
  Classical.choose (l1_scalar_op_partition_limit (μ := μ.restrict B.1)
    (scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 U (b i) (b j)))

private theorem finDimMEntry_meas {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ)
    (i j : Fin (Module.finrank ℝ H)) :
    Measurable (finDimMEntry hℱ b U B i j) := by
  letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
  obtain ⟨hm, _, _⟩ := Classical.choose_spec (l1_scalar_op_partition_limit (μ := μ.restrict B.1)
    (scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 U (b i) (b j)))
  exact hm

private theorem finDimMEntry_bd {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ)
    (i j : Fin (Module.finrank ℝ H)) (t : Ω) :
    |finDimMEntry hℱ b U B i j t| ≤
      ‖scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 U (b i) (b j)‖ := by
  letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
  obtain ⟨_, hbd, _⟩ := Classical.choose_spec (l1_scalar_op_partition_limit (μ := μ.restrict B.1)
    (scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 U (b i) (b j)))
  exact hbd t

private theorem finDimMEntry_lim {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ)
    (i j : Fin (Module.finrank ℝ H))
    (φ : Ω →₁[μ.restrict B.1] ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ π₀ : FinMeasPartition Ω, ∀ π, π₀.Refines π →
      ‖partComp π (scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 U (b i) (b j)) φ -
        scalarMulL1 (finDimMEntry hℱ b U B i j) (finDimMEntry_meas hℱ b U B i j)
          (norm_nonneg _) (finDimMEntry_bd hℱ b U B i j) φ‖ < ε := by
  letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
  obtain ⟨_, _, hlim⟩ := Classical.choose_spec (l1_scalar_op_partition_limit (μ := μ.restrict B.1)
    (scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 U (b i) (b j)))
  exact hlim φ ε hε

private noncomputable def finDimMraw {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (t : Ω) : H →L[ℝ] H :=
  ∑ i : Fin (Module.finrank ℝ H), ∑ j : Fin (Module.finrank ℝ H),
    (finDimMEntry hℱ b U B i j t) • ((InnerProductSpace.toDual ℝ H (b j)).smulRight (b i))

private theorem finDimMraw_sm {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) :
    MeasureTheory.StronglyMeasurable (finDimMraw hℱ b U B) :=
  stronglyMeasurable_finset_sum Finset.univ
    (fun i t => ∑ j : Fin (Module.finrank ℝ H),
      (finDimMEntry hℱ b U B i j t) • ((InnerProductSpace.toDual ℝ H (b j)).smulRight (b i)))
    fun i _ => stronglyMeasurable_finset_sum Finset.univ
      (fun j t => (finDimMEntry hℱ b U B i j t) • ((InnerProductSpace.toDual ℝ H (b j)).smulRight (b i)))
      fun j _ => (finDimMEntry_meas hℱ b U B i j).stronglyMeasurable.smul MeasureTheory.stronglyMeasurable_const

private theorem finDimMraw_apply {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (t : Ω) (u : H) :
    finDimMraw hℱ b U B t u =
      ∑ i : Fin (Module.finrank ℝ H),
        (∑ j : Fin (Module.finrank ℝ H), finDimMEntry hℱ b U B i j t * inner ℝ (b j) u) • b i := by
  simp only [finDimMraw, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply, Finset.sum_smul, smul_smul]

private theorem finDimMraw_inner {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (t : Ω)
    (i j : Fin (Module.finrank ℝ H)) :
    inner ℝ (b i) (finDimMraw hℱ b U B t (b j)) = finDimMEntry hℱ b U B i j t := by
  rw [finDimMraw_apply, inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one,
      Finset.sum_eq_single j]
    · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one]
    · intro k _ hkj; rw [b.orthonormal.2 hkj, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro k _ hki; rw [inner_smul_right, b.orthonormal.2 hki.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem finDimMraw_bound_const {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖finDimMraw hℱ b U B t‖ ≤ C := by
  refine ⟨∑ i : Fin (Module.finrank ℝ H), ∑ j : Fin (Module.finrank ℝ H),
      ‖scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 U (b i) (b j)‖,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _, fun t => ?_⟩
  dsimp only [finDimMraw]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_smul, Real.norm_eq_abs]
  have hrank1 : ‖(InnerProductSpace.toDual ℝ H (b j)).smulRight (b i)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simp only [ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply, norm_smul,
      Real.norm_eq_abs, b.orthonormal.1 i, mul_one, one_mul]
    exact (abs_real_inner_le_norm (b j) v).trans (by rw [b.orthonormal.1 j, one_mul])
  exact (mul_le_mul_of_nonneg_left hrank1 (abs_nonneg _)).trans
    ((mul_one _).trans_le (finDimMEntry_bd hℱ b U B i j t))

private noncomputable def finDimUB {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) :
    (Ω →₁[μ.restrict B.1] H) →L[ℝ] (Ω →₁[μ.restrict B.1] H) :=
  (restrictL1 (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1).comp
    (U.comp (extendL1 (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1))

private theorem lp_basis_expand {ν : MeasureTheory.Measure Ω}
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H) (g : Ω →₁[ν] H) :
    g = ∑ j : Fin (Module.finrank ℝ H),
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (b j)).compLpL 1 ν
        ((InnerProductSpace.toDual ℝ H (b j)).compLpL 1 ν g) := by
  rw [MeasureTheory.Lp.ext_iff]
  filter_upwards [ae_finset_sum_L1 Finset.univ
      (fun j => ((ContinuousLinearMap.id ℝ ℝ).smulRight (b j)).compLpL 1 ν
        ((InnerProductSpace.toDual ℝ H (b j)).compLpL 1 ν g)),
    Filter.eventually_all.mpr fun j =>
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (b j)).coeFn_compLpL
        ((InnerProductSpace.toDual ℝ H (b j)).compLpL 1 ν g),
    Filter.eventually_all.mpr fun j =>
      (InnerProductSpace.toDual ℝ H (b j)).coeFn_compLpL g] with t hs hc1 hc2
  rw [hs]
  conv_lhs => rw [← b.sum_repr' (g t)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hc1 j, hc2 j]
  simp [InnerProductSpace.toDual_apply_apply]

private theorem lp_norm_le_sum_coords {ν : MeasureTheory.Measure Ω}
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H) (g : Ω →₁[ν] H) :
    ‖g‖ ≤ ∑ i : Fin (Module.finrank ℝ H),
      ‖(InnerProductSpace.toDual ℝ H (b i)).compLpL 1 ν g‖ := by
  have hcoord_norm : ∀ (i : Fin (Module.finrank ℝ H)) (φ : Ω →₁[ν] ℝ),
      ‖((ContinuousLinearMap.id ℝ ℝ).smulRight (b i)).compLpL 1 ν φ‖ ≤ ‖φ‖ := fun i φ => by
    rw [MeasureTheory.L1.norm_eq_integral_norm, MeasureTheory.L1.norm_eq_integral_norm]
    refine le_of_eq (MeasureTheory.integral_congr_ae <|
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (b i)).coeFn_compLpL φ).mono fun t ht => ?_)
    dsimp only
    rw [ht]
    simp [norm_smul, b.orthonormal.1 i]
  conv_lhs => rw [lp_basis_expand b g]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hcoord_norm i _)

private theorem finDimUB_partComp_coord {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ)
    (π : FinMeasPartition Ω) (u v : H) (φ : Ω →₁[μ.restrict B.1] ℝ) :
    (InnerProductSpace.toDual ℝ H u).compLpL 1 (μ.restrict B.1)
      (partComp π (finDimUB hℱ U B)
        (((ContinuousLinearMap.id ℝ ℝ).smulRight v).compLpL 1 (μ.restrict B.1) φ)) =
    partComp π (scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 U u v) φ := by
  dsimp only [partComp]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hband_in : bandProj (μ := μ.restrict B.1) (π.sets k) (π.meas k)
      (((ContinuousLinearMap.id ℝ ℝ).smulRight v).compLpL 1 (μ.restrict B.1) φ) =
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v).compLpL 1 (μ.restrict B.1)
        (bandProj (μ := μ.restrict B.1) (π.sets k) (π.meas k) φ) := by
    rw [MeasureTheory.Lp.ext_iff]
    filter_upwards [bandProj_coeFn (μ := μ.restrict B.1) (π.sets k) (π.meas k)
        (((ContinuousLinearMap.id ℝ ℝ).smulRight v).compLpL 1 (μ.restrict B.1) φ),
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v).coeFn_compLpL φ,
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v).coeFn_compLpL (bandProj (π.sets k) (π.meas k) φ),
      bandProj_coeFn (μ := μ.restrict B.1) (π.sets k) (π.meas k) φ] with t h1 h2 h3 h4
    rw [h1, h3]
    by_cases hk : t ∈ π.sets k <;> simp [hk, h2, h4]
  rw [hband_in]
  let g := finDimUB hℱ U B (((ContinuousLinearMap.id ℝ ℝ).smulRight v).compLpL 1 (μ.restrict B.1)
    (bandProj (π.sets k) (π.meas k) φ))
  rw [MeasureTheory.Lp.ext_iff]
  filter_upwards [(InnerProductSpace.toDual ℝ H u).coeFn_compLpL (bandProj (π.sets k) (π.meas k) g),
    bandProj_coeFn (μ := μ.restrict B.1) (π.sets k) (π.meas k) g,
    bandProj_coeFn (μ := μ.restrict B.1) (π.sets k) (π.meas k)
      ((InnerProductSpace.toDual ℝ H u).compLpL 1 (μ.restrict B.1) g),
    (InnerProductSpace.toDual ℝ H u).coeFn_compLpL g] with t h1 h2 h3 h4
  change ((InnerProductSpace.toDual ℝ H u).compLpL 1 (μ.restrict B.1) (bandProj (π.sets k) (π.meas k) g) : Ω → ℝ) t =
    (bandProj (π.sets k) (π.meas k) ((InnerProductSpace.toDual ℝ H u).compLpL 1 (μ.restrict B.1) g) : Ω → ℝ) t
  rw [h1, h3]
  by_cases hk : t ∈ π.sets k <;> simp [hk, h2, h4]

private theorem finDimMraw_mulOp_coord {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ t, ‖finDimMraw hℱ b U B t‖ ≤ C)
    (f : Ω →₁[μ.restrict B.1] H) (i : Fin (Module.finrank ℝ H)) :
    (InnerProductSpace.toDual ℝ H (b i)).compLpL 1 (μ.restrict B.1)
      (blockMulOp (μ := μ.restrict B.1) MeasurableSet.univ hC (finDimMraw hℱ b U B) hbd
        (fun u => (stronglyMeasurable_clm_apply (finDimMraw_sm hℱ b U B) u).aestronglyMeasurable) f) =
    ∑ j : Fin (Module.finrank ℝ H),
      scalarMulL1 (finDimMEntry hℱ b U B i j) (finDimMEntry_meas hℱ b U B i j)
        (norm_nonneg _) (finDimMEntry_bd hℱ b U B i j)
        ((InnerProductSpace.toDual ℝ H (b j)).compLpL 1 (μ.restrict B.1) f) := by
  rw [MeasureTheory.Lp.ext_iff]
  filter_upwards [(InnerProductSpace.toDual ℝ H (b i)).coeFn_compLpL
      (blockMulOp (μ := μ.restrict B.1) MeasurableSet.univ hC (finDimMraw hℱ b U B) hbd
        (fun u => (stronglyMeasurable_clm_apply (finDimMraw_sm hℱ b U B) u).aestronglyMeasurable) f),
    blockMulOp_coeFn (μ := μ.restrict B.1) MeasurableSet.univ hC (finDimMraw hℱ b U B) hbd
      (fun u => (stronglyMeasurable_clm_apply (finDimMraw_sm hℱ b U B) u).aestronglyMeasurable) f,
    ae_finset_sum_L1 Finset.univ (fun j => scalarMulL1 (finDimMEntry hℱ b U B i j)
      (finDimMEntry_meas hℱ b U B i j) (norm_nonneg _) (finDimMEntry_bd hℱ b U B i j)
      ((InnerProductSpace.toDual ℝ H (b j)).compLpL 1 (μ.restrict B.1) f)),
    Filter.eventually_all.mpr fun j => scalarMulL1_coeFn (finDimMEntry hℱ b U B i j)
      (finDimMEntry_meas hℱ b U B i j) (norm_nonneg _) (finDimMEntry_bd hℱ b U B i j)
      ((InnerProductSpace.toDual ℝ H (b j)).compLpL 1 (μ.restrict B.1) f),
    Filter.eventually_all.mpr fun j => (InnerProductSpace.toDual ℝ H (b j)).coeFn_compLpL f] with t h1 h2 hs hsm hco
  rw [h1, h2, Set.indicator_univ, hs, InnerProductSpace.toDual_apply_apply, finDimMraw_apply, inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsm j, hco j, InnerProductSpace.toDual_apply_apply]
  · intro k _ hki; rw [inner_smul_right, b.orthonormal.2 hki.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem finDimUB_conv (hd_pos : 0 < Module.finrank ℝ H)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ t, ‖finDimMraw hℱ b U B t‖ ≤ C)
    (f : Ω →₁[μ.restrict B.1] H) (ε : ℝ) (hε : 0 < ε) :
    ∃ π₀ : FinMeasPartition Ω, ∀ π, π₀.Refines π →
      ‖partComp π (finDimUB hℱ U B) f -
        blockMulOp (μ := μ.restrict B.1) MeasurableSet.univ hC (finDimMraw hℱ b U B) hbd
          (fun u => (stronglyMeasurable_clm_apply (finDimMraw_sm hℱ b U B) u).aestronglyMeasurable) f‖ < ε := by
  classical
  have hd_posR : (0 : ℝ) < (Module.finrank ℝ H : ℝ) := Nat.cast_pos.mpr hd_pos
  have hB : MeasurableSet B.1 := (hℱ.1.1 B.1 B.2).1
  letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
  let coord : Fin (Module.finrank ℝ H) → (Ω →₁[μ.restrict B.1] ℝ) := fun j =>
    (InnerProductSpace.toDual ℝ H (b j)).compLpL 1 (μ.restrict B.1) f
  have hε' : 0 < ε / ((Module.finrank ℝ H : ℝ) * (Module.finrank ℝ H : ℝ)) := by positivity
  choose πij hπij using fun p : Fin (Module.finrank ℝ H * Module.finrank ℝ H) =>
    finDimMEntry_lim hℱ b U B (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
      (coord (finProdFinEquiv.symm p).2)
      (ε / ((Module.finrank ℝ H : ℝ) * (Module.finrank ℝ H : ℝ))) hε'
  refine ⟨FinMeasPartition.refineFin πij, fun π href => ?_⟩
  let mulOp := blockMulOp (μ := μ.restrict B.1) MeasurableSet.univ hC (finDimMraw hℱ b U B) hbd
    (fun u => (stronglyMeasurable_clm_apply (finDimMraw_sm hℱ b U B) u).aestronglyMeasurable)
  have hcoord_eq : ∀ i : Fin (Module.finrank ℝ H),
      (InnerProductSpace.toDual ℝ H (b i)).compLpL 1 (μ.restrict B.1) (partComp π (finDimUB hℱ U B) f - mulOp f) =
      ∑ j : Fin (Module.finrank ℝ H),
        (partComp π (scalarMatrixEntry (μ := μ) hB U (b i) (b j)) (coord j) -
          scalarMulL1 (finDimMEntry hℱ b U B i j) (finDimMEntry_meas hℱ b U B i j)
            (norm_nonneg _) (finDimMEntry_bd hℱ b U B i j) (coord j)) := fun i => by
    rw [map_sub, Finset.sum_sub_distrib]
    congr 1
    · conv_lhs => rw [lp_basis_expand b f]
      simp_rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => finDimUB_partComp_coord hℱ U B π (b i) (b j) (coord j)
    · exact finDimMraw_mulOp_coord hℱ b U B hC hbd f i
  calc ‖partComp π (finDimUB hℱ U B) f - mulOp f‖
      ≤ ∑ i : Fin (Module.finrank ℝ H), ‖(InnerProductSpace.toDual ℝ H (b i)).compLpL 1 (μ.restrict B.1)
          (partComp π (finDimUB hℱ U B) f - mulOp f)‖ := lp_norm_le_sum_coords b _
    _ ≤ ∑ i : Fin (Module.finrank ℝ H), ∑ j : Fin (Module.finrank ℝ H),
          ‖partComp π (scalarMatrixEntry (μ := μ) hB U (b i) (b j)) (coord j) -
            scalarMulL1 (finDimMEntry hℱ b U B i j) (finDimMEntry_meas hℱ b U B i j)
              (norm_nonneg _) (finDimMEntry_bd hℱ b U B i j) (coord j)‖ :=
          Finset.sum_le_sum fun i _ => by rw [hcoord_eq i]; exact norm_sum_le _ _
    _ < ∑ _i : Fin (Module.finrank ℝ H), ∑ _j : Fin (Module.finrank ℝ H),
          ε / ((Module.finrank ℝ H : ℝ) * (Module.finrank ℝ H : ℝ)) := by
          haveI : Nonempty (Fin (Module.finrank ℝ H)) := ⟨⟨0, hd_pos⟩⟩
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
          have hp := hπij (finProdFinEquiv (i, j)) π
            (FinMeasPartition.refines_trans (FinMeasPartition.refineFin_refines πij (finProdFinEquiv (i, j))) href)
          simpa using hp
    _ = ε := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hd0 : (Module.finrank ℝ H : ℝ) ≠ 0 := hd_posR.ne'
          rw [← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero hd0 hd0)]

private theorem finDimUB_norm_le {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) :
    ‖finDimUB hℱ U B‖ ≤ ‖U‖ := by
  have hB : MeasurableSet B.1 := (hℱ.1.1 B.1 B.2).1
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg U) fun g => ?_
  change ‖restrictL1 (μ := μ) B.1 hB (U (extendL1 (μ := μ) B.1 hB g))‖ ≤ ‖U‖ * ‖g‖
  have hr1 : ‖restrictL1 (μ := μ) (E := H) B.1 hB‖ ≤ 1 := restrictL1_norm_le_one hB
  calc ‖restrictL1 (μ := μ) (E := H) B.1 hB (U (extendL1 (μ := μ) B.1 hB g))‖
      ≤ ‖restrictL1 (μ := μ) (E := H) B.1 hB‖ * ‖U (extendL1 (μ := μ) B.1 hB g)‖ :=
          (restrictL1 (μ := μ) (E := H) B.1 hB).le_opNorm (U (extendL1 (μ := μ) B.1 hB g))
    _ ≤ 1 * ‖U (extendL1 (μ := μ) B.1 hB g)‖ :=
          mul_le_mul_of_nonneg_right hr1 (norm_nonneg _)
    _ = ‖U (extendL1 (μ := μ) B.1 hB g)‖ := one_mul _
    _ ≤ ‖U‖ * ‖extendL1 (μ := μ) B.1 hB g‖ := U.le_opNorm _
    _ = ‖U‖ * ‖g‖ := by rw [extendL1_norm]

private theorem finDimMraw_mulOp_norm_le (hd_pos : 0 < Module.finrank ℝ H)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ)
    {C : ℝ} (hC : 0 ≤ C) (hCbd : ∀ t, ‖finDimMraw hℱ b U B t‖ ≤ C)
    (f : Ω →₁[μ.restrict B.1] H) :
    ‖blockMulOp (μ := μ.restrict B.1) MeasurableSet.univ hC (finDimMraw hℱ b U B) hCbd
      (fun u => (stronglyMeasurable_clm_apply (finDimMraw_sm hℱ b U B) u).aestronglyMeasurable) f‖ ≤
      ‖U‖ * ‖f‖ := by
  let mulOp := blockMulOp (μ := μ.restrict B.1) MeasurableSet.univ hC (finDimMraw hℱ b U B) hCbd
    (fun u => (stronglyMeasurable_clm_apply (finDimMraw_sm hℱ b U B) u).aestronglyMeasurable)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨π₀, hπ₀⟩ := finDimUB_conv hd_pos hℱ b U B hC hCbd f ε hε
  have h1 := hπ₀ π₀ π₀.refines_refl
  have h2 : ‖partComp π₀ (finDimUB hℱ U B) f‖ ≤ ‖U‖ * ‖f‖ :=
    ((partComp π₀ (finDimUB hℱ U B)).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right
        ((norm_partComp_le π₀ (finDimUB hℱ U B)).trans (finDimUB_norm_le hℱ U B)) (norm_nonneg f))
  have htri := norm_sub_le (partComp π₀ (finDimUB hℱ U B) f) (partComp π₀ (finDimUB hℱ U B) f - mulOp f)
  rw [sub_sub_cancel] at htri
  dsimp only [mulOp] at htri
  linarith

private theorem finDimMraw_ae_le_vec (hd_pos : 0 < Module.finrank ℝ H)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ)
    {C : ℝ} (hC : 0 ≤ C) (hCbd : ∀ t, ‖finDimMraw hℱ b U B t‖ ≤ C) (u : H) :
    ∀ᵐ t ∂(μ.restrict B.1), ‖finDimMraw hℱ b U B t u‖ ≤ ‖U‖ * ‖u‖ := by
  letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
  let mulOp := blockMulOp (μ := μ.restrict B.1) MeasurableSet.univ hC (finDimMraw hℱ b U B) hCbd
    (fun w => (stronglyMeasurable_clm_apply (finDimMraw_sm hℱ b U B) w).aestronglyMeasurable)
  by_contra hnot
  have hpos : 0 < (μ.restrict B.1) {t : Ω | ‖U‖ * ‖u‖ < ‖finDimMraw hℱ b U B t u‖} := by
    by_contra h0
    exact hnot (MeasureTheory.ae_iff.mpr (by simpa [not_le] using le_antisymm (not_lt.mp h0) zero_le))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < (μ.restrict B.1) {t : Ω | ‖U‖ * ‖u‖ + 1 / ((n : ℝ) + 1) ≤ ‖finDimMraw hℱ b U B t u‖} := by
    have hun : {t : Ω | ‖U‖ * ‖u‖ < ‖finDimMraw hℱ b U B t u‖} =
        ⋃ n : ℕ, {t : Ω | ‖U‖ * ‖u‖ + 1 / ((n : ℝ) + 1) ≤ ‖finDimMraw hℱ b U B t u‖} := by
      ext t; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · intro hlt; obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt); exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have hpos' : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hun] at hpos
    by_contra hall
    exact hpos.ne' (MeasureTheory.measure_iUnion_null fun n => le_antisymm (not_lt.mp fun h => hall ⟨n, h⟩) zero_le)
  let A : Set Ω := {t : Ω | ‖U‖ * ‖u‖ + 1 / ((n : ℝ) + 1) ≤ ‖finDimMraw hℱ b U B t u‖}
  have hA_meas : MeasurableSet A :=
    (continuous_norm.comp_stronglyMeasurable (stronglyMeasurable_clm_apply (finDimMraw_sm hℱ b U B) u)).measurable
      measurableSet_Ici
  have hA_pos : 0 < (μ.restrict B.1).real A := ENNReal.toReal_pos hn.ne' (MeasureTheory.measure_ne_top _ _)
  let fA : Ω →₁[μ.restrict B.1] H := MeasureTheory.indicatorConstLp 1 hA_meas (MeasureTheory.measure_ne_top _ _) u
  have hfA_norm : ‖fA‖ = (μ.restrict B.1).real A * ‖u‖ := by
    dsimp only [fA]
    rw [MeasureTheory.norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top,
      ENNReal.toReal_one, div_one, Real.rpow_one, mul_comm]
  have hge : (‖U‖ * ‖u‖ + 1 / ((n : ℝ) + 1)) * (μ.restrict B.1).real A ≤ ‖mulOp fA‖ := by
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    have hcongr : ∫ t, ‖mulOp fA t‖ ∂(μ.restrict B.1) = ∫ t in A, ‖finDimMraw hℱ b U B t u‖ ∂(μ.restrict B.1) := by
      rw [← MeasureTheory.integral_indicator hA_meas]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [blockMulOp_coeFn (μ := μ.restrict B.1) MeasurableSet.univ hC (finDimMraw hℱ b U B) hCbd
          (fun w => (stronglyMeasurable_clm_apply (finDimMraw_sm hℱ b U B) w).aestronglyMeasurable) fA,
        MeasureTheory.indicatorConstLp_coeFn (μ := μ.restrict B.1) (p := 1) (hs := hA_meas)
          (hμs := MeasureTheory.measure_ne_top _ _) (c := u)] with t h1 h2
      dsimp only [mulOp]
      rw [h1, Set.indicator_univ]
      dsimp only [fA]
      rw [h2]
      by_cases ht : t ∈ A <;> simp [ht]
    rw [hcongr]
    have hconst : (‖U‖ * ‖u‖ + 1 / ((n : ℝ) + 1)) * (μ.restrict B.1).real A =
        ∫ _t in A, (‖U‖ * ‖u‖ + 1 / ((n : ℝ) + 1)) ∂(μ.restrict B.1) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    refine MeasureTheory.setIntegral_mono_ae_restrict
      (MeasureTheory.integrable_const (μ := μ.restrict B.1) (‖U‖ * ‖u‖ + 1 / ((n : ℝ) + 1))).integrableOn
      ((MeasureTheory.integrable_const (μ := μ.restrict B.1) (C * ‖u‖)).integrableOn.mono'
        (continuous_norm.comp_stronglyMeasurable
          (stronglyMeasurable_clm_apply (finDimMraw_sm hℱ b U B) u)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact ((finDimMraw hℱ b U B t).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hCbd t) (norm_nonneg u)))) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hA_meas] with t ht; exact ht
  have hle : ‖mulOp fA‖ ≤ ‖U‖ * ((μ.restrict B.1).real A * ‖u‖) :=
    (finDimMraw_mulOp_norm_le hd_pos hℱ b U B hC hCbd fA).trans_eq (by rw [hfA_norm])
  have hpos_prod : (0 : ℝ) < 1 / ((n : ℝ) + 1) * (μ.restrict B.1).real A :=
    mul_pos (by positivity) hA_pos
  nlinarith

private theorem finDimMraw_ae_le (hd_pos : 0 < Module.finrank ℝ H)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) :
    ∀ᵐ t ∂(μ.restrict B.1), ‖finDimMraw hℱ b U B t‖ ≤ ‖U‖ := by
  obtain ⟨C, hC, hCbd⟩ := finDimMraw_bound_const hℱ b U B
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense H
  have hall : ∀ᵐ t ∂(μ.restrict B.1), ∀ u ∈ D, ‖finDimMraw hℱ b U B t u‖ ≤ ‖U‖ * ‖u‖ :=
    (MeasureTheory.ae_ball_iff hDcount).mpr fun u _ => finDimMraw_ae_le_vec hd_pos hℱ b U B hC hCbd u
  filter_upwards [hall] with t ht
  refine ContinuousLinearMap.opNorm_le_bound (finDimMraw hℱ b U B t) (norm_nonneg U) fun u => ?_
  have hcl : IsClosed {x : H | ‖finDimMraw hℱ b U B t x‖ ≤ ‖U‖ * ‖x‖} :=
    isClosed_le (finDimMraw hℱ b U B t).continuous.norm (continuous_const.mul continuous_norm)
  exact hcl.closure_subset_iff.mpr (fun v hv => ht v hv) (hDdense u)

private noncomputable def finDimMclamp {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) : Ω → (H →L[ℝ] H) :=
  {t : Ω | ‖finDimMraw hℱ b U B t‖ ≤ ‖U‖}.indicator (finDimMraw hℱ b U B)

private theorem finDimMclamp_sm {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) :
    MeasureTheory.StronglyMeasurable (finDimMclamp hℱ b U B) :=
  (finDimMraw_sm hℱ b U B).indicator
    ((continuous_norm.comp_stronglyMeasurable (finDimMraw_sm hℱ b U B)).measurable measurableSet_Iic)

private theorem finDimMclamp_bd {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (t : Ω) :
    ‖finDimMclamp hℱ b U B t‖ ≤ ‖U‖ := by
  dsimp only [finDimMclamp]
  by_cases h : ‖finDimMraw hℱ b U B t‖ ≤ ‖U‖
  · rw [Set.indicator_of_mem (show t ∈ {s : Ω | ‖finDimMraw hℱ b U B s‖ ≤ ‖U‖} from h)]
    exact h
  · rw [Set.indicator_of_notMem (show t ∉ {s : Ω | ‖finDimMraw hℱ b U B s‖ ≤ ‖U‖} from h), norm_zero]
    exact norm_nonneg U

private theorem finDimMclamp_ae (hd_pos : 0 < Module.finrank ℝ H)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) :
    finDimMclamp hℱ b U B =ᵐ[μ.restrict B.1] finDimMraw hℱ b U B :=
  (finDimMraw_ae_le hd_pos hℱ b U B).mono fun t ht =>
    Set.indicator_of_mem (show t ∈ {s : Ω | ‖finDimMraw hℱ b U B s‖ ≤ ‖U‖} from ht) _

private noncomputable def finDimWfield {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (t : Ω) : H →L[ℝ] H :=
  skewPart (finDimMclamp hℱ b U B t)

private theorem finDimWfield_skew {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (t : Ω) :
    IsSkewAdjoint (finDimWfield hℱ b U B t) :=
  isSkewAdjoint_skewPart _

private theorem finDimWfield_bd {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (t : Ω) :
    ‖finDimWfield hℱ b U B t‖ ≤ ‖U‖ :=
  (norm_skewPart_le _).trans (finDimMclamp_bd hℱ b U B t)

private theorem finDimWfield_sot {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (u : H) :
    MeasureTheory.AEStronglyMeasurable (fun t => finDimWfield hℱ b U B t u) (μ.restrict B.1) := by
  have hadj : Continuous (fun L : H →L[ℝ] H => skewPart L) := by
    unfold skewPart
    exact (continuous_id.sub ContinuousLinearMap.adjoint.continuous).const_smul (1 / 2 : ℝ)
  exact (stronglyMeasurable_clm_apply
    (hadj.comp_stronglyMeasurable (finDimMclamp_sm hℱ b U B)) u).aestronglyMeasurable

private noncomputable def finDimPfun {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H) :=
  localSkewOp (μ := μ) hℱ (norm_nonneg U) (finDimWfield hℱ b U)
    (finDimWfield_skew hℱ b U) (finDimWfield_bd hℱ b U) (finDimWfield_sot hℱ b U)

private noncomputable def finDimMmul {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) :
    (Ω →₁[μ.restrict B.1] H) →L[ℝ] (Ω →₁[μ.restrict B.1] H) :=
  blockMulOp (μ := μ.restrict B.1) MeasurableSet.univ (norm_nonneg U) (finDimMclamp hℱ b U B)
    (finDimMclamp_bd hℱ b U B)
    (fun w => (stronglyMeasurable_clm_apply (finDimMclamp_sm hℱ b U B) w).aestronglyMeasurable)

private theorem finDimMmul_coeFn {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (f : Ω →₁[μ.restrict B.1] H) :
    (finDimMmul hℱ b U B f : Ω → H) =ᵐ[μ.restrict B.1] fun t => finDimMclamp hℱ b U B t (f t) := by
  filter_upwards [blockMulOp_coeFn (μ := μ.restrict B.1) MeasurableSet.univ (norm_nonneg U)
    (finDimMclamp hℱ b U B) (finDimMclamp_bd hℱ b U B)
    (fun w => (stronglyMeasurable_clm_apply (finDimMclamp_sm hℱ b U B) w).aestronglyMeasurable) f] with t ht
  simpa [finDimMmul] using ht

private noncomputable def finDimRB {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) :
    (Ω →₁[μ.restrict B.1] H) →L[ℝ] (Ω →₁[μ.restrict B.1] H) :=
  finDimUB hℱ U B - finDimMmul hℱ b U B

private theorem finDimRB_conv (hd_pos : 0 < Module.finrank ℝ H)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ)
    (f : Ω →₁[μ.restrict B.1] H) (ε : ℝ) (hε : 0 < ε) :
    ∃ π₀ : FinMeasPartition Ω, ∀ π, π₀.Refines π → ‖partComp π (finDimRB hℱ b U B) f‖ < ε := by
  obtain ⟨C, hC, hCbd⟩ := finDimMraw_bound_const hℱ b U B
  obtain ⟨π₀, hπ₀⟩ := finDimUB_conv hd_pos hℱ b U B hC hCbd f ε hε
  refine ⟨π₀, fun π href => ?_⟩
  have hMeq : finDimMmul hℱ b U B f =
      blockMulOp (μ := μ.restrict B.1) MeasurableSet.univ hC (finDimMraw hℱ b U B) hCbd
        (fun w => (stronglyMeasurable_clm_apply (finDimMraw_sm hℱ b U B) w).aestronglyMeasurable) f := by
    rw [MeasureTheory.Lp.ext_iff]
    filter_upwards [finDimMmul_coeFn hℱ b U B f,
      blockMulOp_coeFn (μ := μ.restrict B.1) MeasurableSet.univ hC (finDimMraw hℱ b U B) hCbd
        (fun w => (stronglyMeasurable_clm_apply (finDimMraw_sm hℱ b U B) w).aestronglyMeasurable) f,
      finDimMclamp_ae hd_pos hℱ b U B] with t h1 h2 h3
    rw [h1, h2, Set.indicator_univ, h3]
  have hpart_M : partComp π (finDimMmul hℱ b U B) f = finDimMmul hℱ b U B f := by
    dsimp only [partComp]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
    have hcomm : ∀ k : Fin π.n,
        bandProj (μ := μ.restrict B.1) (π.sets k) (π.meas k)
          (finDimMmul hℱ b U B (bandProj (μ := μ.restrict B.1) (π.sets k) (π.meas k) f)) =
        bandProj (μ := μ.restrict B.1) (π.sets k) (π.meas k) (finDimMmul hℱ b U B f) := fun k => by
      rw [MeasureTheory.Lp.ext_iff]
      filter_upwards [bandProj_coeFn (μ := μ.restrict B.1) (π.sets k) (π.meas k)
          (finDimMmul hℱ b U B (bandProj (μ := μ.restrict B.1) (π.sets k) (π.meas k) f)),
        finDimMmul_coeFn hℱ b U B (bandProj (μ := μ.restrict B.1) (π.sets k) (π.meas k) f),
        bandProj_coeFn (μ := μ.restrict B.1) (π.sets k) (π.meas k) f,
        bandProj_coeFn (μ := μ.restrict B.1) (π.sets k) (π.meas k) (finDimMmul hℱ b U B f),
        finDimMmul_coeFn hℱ b U B f] with t h1 h2 h3 h4 h5
      rw [h1, h4]
      by_cases hk : t ∈ π.sets k <;> simp [hk, h2, h3, h5]
    simp_rw [hcomm, π.sum_bandProj]
  have hsplit : partComp π (finDimRB hℱ b U B) f =
      partComp π (finDimUB hℱ U B) f - finDimMmul hℱ b U B f := by
    rw [← hpart_M]
    dsimp only [finDimRB]
    rw [sub_eq_add_neg, partComp_add, ← neg_one_smul ℝ (finDimMmul hℱ b U B), partComp_smul,
      neg_one_smul ℝ (partComp π (finDimMmul hℱ b U B))]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply, sub_eq_add_neg]
  rw [hsplit, hMeq]
  exact hπ₀ π href

private theorem extendL1_indicatorConstLp {B Ek : Set Ω} (hB : MeasurableSet B)
    (hEk : MeasurableSet Ek) (hkB : Ek ⊆ B) (hkfin : μ Ek ≠ ∞)
    (hkfinB : (μ.restrict B) Ek ≠ ∞) (v : H) :
    extendL1 (μ := μ) B hB (MeasureTheory.indicatorConstLp (μ := μ.restrict B) 1 hEk hkfinB v) =
      MeasureTheory.indicatorConstLp (μ := μ) 1 hEk hkfin v := by
  rw [MeasureTheory.Lp.ext_iff]
  have h1 := (MeasureTheory.ae_restrict_iff' hB).mp
    (MeasureTheory.indicatorConstLp_coeFn (μ := μ.restrict B) (p := 1) (hs := hEk) (hμs := hkfinB) (c := v))
  filter_upwards [extendL1_coeFn hB (MeasureTheory.indicatorConstLp (μ := μ.restrict B) 1 hEk hkfinB v),
    h1, MeasureTheory.indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hEk) (hμs := hkfin) (c := v)] with t he h1' h2
  rw [he, h2]
  by_cases htB : t ∈ B
  · simp [htB, h1' htB]
  · have htE : t ∉ Ek := fun h => htB (hkB h)
    simp [htB, htE]

private theorem finDimPfun_piece_diag_diff
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ)
    {Ek : Set Ω} (hEk : MeasurableSet Ek) (hkB : Ek ⊆ B.1)
    (hkpos : 0 < μ Ek) (hkfin : μ Ek ≠ ∞)
    (Mk : H →L[ℝ] H) {ε δk : ℝ}
    (hMk_approx : ∀ {t : Ω}, t ∈ Ek → ‖finDimMclamp hℱ b U B t - Mk‖ < ε)
    {v : H} (hv : ‖v‖ = 1)
    (hRB_v_one :
      letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
        MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
      (μ.real Ek)⁻¹ * ‖bandProj (μ := μ.restrict B.1) Ek hEk
        (finDimRB hℱ b U B (MeasureTheory.indicatorConstLp 1 hEk (MeasureTheory.measure_ne_top _ _) v))‖ ≤ δk) :
    |(μ.real Ek)⁻¹ * ∫ t in Ek, inner ℝ v (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v) t) ∂μ -
      inner ℝ v (Mk v)| ≤ ε + δk := by
  have hB : MeasurableSet B.1 := (hℱ.1.1 B.1 B.2).1
  letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
  letI : MeasureTheory.IsFiniteMeasure (μ.restrict Ek) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr hkfin
  have hμEk_pos : 0 < μ.real Ek := ENNReal.toReal_pos hkpos.ne' hkfin
  let fEk_v : Ω →₁[μ.restrict B.1] H :=
    MeasureTheory.indicatorConstLp 1 hEk (MeasureTheory.measure_ne_top _ _) v
  have hExt_v : extendL1 (μ := μ) B.1 hB fEk_v = MeasureTheory.indicatorConstLp 1 hEk hkfin v :=
    extendL1_indicatorConstLp hB hEk hkB hkfin (MeasureTheory.measure_ne_top _ _) v
  have hint_Mdiff : MeasureTheory.Integrable (fun t => ‖(finDimMclamp hℱ b U B t - Mk) v‖) (μ.restrict Ek) :=
    (MeasureTheory.integrable_const (μ := μ.restrict Ek) (ε * ‖v‖)).mono'
      (continuous_norm.comp_stronglyMeasurable
        (stronglyMeasurable_clm_apply
          ((finDimMclamp_sm hℱ b U B).sub MeasureTheory.stronglyMeasurable_const) v)).aestronglyMeasurable
      (by
        filter_upwards [MeasureTheory.ae_restrict_mem hEk] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact ((finDimMclamp hℱ b U B t - Mk).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hMk_approx ht).le (norm_nonneg v)))
  have hint_RBv : MeasureTheory.Integrable (fun t => ‖finDimRB hℱ b U B fEk_v t‖) (μ.restrict Ek) := by
    have h1 : MeasureTheory.Integrable (fun t => ‖finDimRB hℱ b U B fEk_v t‖) ((μ.restrict B.1).restrict Ek) :=
      (MeasureTheory.L1.integrable_coeFn (finDimRB hℱ b U B fEk_v)).norm.integrableOn
    rwa [MeasureTheory.Measure.restrict_restrict hEk, Set.inter_eq_left.mpr hkB] at h1
  have hconst_int : inner ℝ v (Mk v) = (μ.real Ek)⁻¹ * ∫ _t in Ek, inner ℝ v (Mk v) ∂μ := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, inv_mul_cancel_left₀ hμEk_pos.ne']
  rw [hconst_int, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hμEk_pos)]
  have hsub_int : ∫ t in Ek, inner ℝ v (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v) t) ∂μ -
      ∫ _t in Ek, inner ℝ v (Mk v) ∂μ =
      ∫ t in Ek, inner ℝ v (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v) t - Mk v) ∂μ := by
    have hint_vU : MeasureTheory.Integrable
        (fun t => inner ℝ v (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v) t)) (μ.restrict Ek) :=
      (((InnerProductSpace.toDual ℝ H v).integrable_comp
        (MeasureTheory.L1.integrable_coeFn (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v)))).integrableOn).congr
        (Filter.Eventually.of_forall fun _ => InnerProductSpace.toDual_apply_apply)
    rw [← MeasureTheory.integral_sub hint_vU
      (MeasureTheory.integrable_const (μ := μ.restrict Ek) (inner ℝ v (Mk v)))]
    refine MeasureTheory.setIntegral_congr_fun hEk fun t _ => (inner_sub_right _ _ _).symm
  rw [hsub_int]
  have hUB_on_Ek : (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v) : Ω → H) =ᵐ[μ.restrict Ek]
      (finDimUB hℱ U B fEk_v : Ω → H) := by
    dsimp only [finDimUB]
    simp only [ContinuousLinearMap.comp_apply, hExt_v]
    exact (MeasureTheory.ae_restrict_of_ae_restrict_of_subset hkB
      (restrictL1_coeFn (μ := μ) hB (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v)))).mono fun _ h => h.symm
  have hnorm_diff : |∫ t in Ek, inner ℝ v (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v) t - Mk v) ∂μ| ≤
      ∫ t in Ek, ‖(finDimMclamp hℱ b U B t - Mk) v‖ ∂μ +
        ‖bandProj (μ := μ.restrict B.1) Ek hEk (finDimRB hℱ b U B fEk_v)‖ := by
    have hrb_eq : ‖bandProj (μ := μ.restrict B.1) Ek hEk (finDimRB hℱ b U B fEk_v)‖ =
        ∫ t in Ek, ‖finDimRB hℱ b U B fEk_v t‖ ∂μ := by
      rw [bandProj_norm_eq_setIntegral, MeasureTheory.Measure.restrict_restrict hEk, Set.inter_eq_left.mpr hkB]
    rw [hrb_eq, ← MeasureTheory.integral_add hint_Mdiff hint_RBv, ← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hint_inner_diff : MeasureTheory.Integrable
        (fun t => ‖inner ℝ v (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v) t - Mk v)‖) (μ.restrict Ek) :=
      (((MeasureTheory.L1.integrable_coeFn (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v))).integrableOn.sub
        (MeasureTheory.integrable_const (μ := μ.restrict Ek) (Mk v))).norm).mono'
        (continuous_norm.comp_aestronglyMeasurable
          (((InnerProductSpace.toDual ℝ H v).continuous.comp_aestronglyMeasurable
            ((MeasureTheory.Lp.aestronglyMeasurable (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v))).restrict.sub
              MeasureTheory.aestronglyMeasurable_const)).congr
            (Filter.Eventually.of_forall fun _ => InnerProductSpace.toDual_apply_apply)))
        (Filter.Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
          exact (abs_real_inner_le_norm _ _).trans (by rw [hv, one_mul]; exact le_rfl))
    refine MeasureTheory.setIntegral_mono_ae_restrict hint_inner_diff (hint_Mdiff.add hint_RBv) ?_
    have hRB_ae : (finDimRB hℱ b U B fEk_v : Ω → H) =ᵐ[μ.restrict Ek]
        fun t => finDimUB hℱ U B fEk_v t - finDimMclamp hℱ b U B t v := by
      have h1 := MeasureTheory.ae_restrict_of_ae_restrict_of_subset hkB
        (MeasureTheory.Lp.coeFn_sub (finDimUB hℱ U B fEk_v) (finDimMmul hℱ b U B fEk_v))
      have h2 := MeasureTheory.ae_restrict_of_ae_restrict_of_subset hkB (finDimMmul_coeFn hℱ b U B fEk_v)
      have h3 := MeasureTheory.ae_restrict_of_ae_restrict_of_subset hkB
        (MeasureTheory.indicatorConstLp_coeFn (μ := μ.restrict B.1) (p := 1) (hs := hEk)
          (hμs := MeasureTheory.measure_ne_top _ _) (c := v))
      filter_upwards [h1, h2, h3, MeasureTheory.ae_restrict_mem hEk] with t hs hm hind ht
      change (finDimUB hℱ U B fEk_v - finDimMmul hℱ b U B fEk_v : Ω →₁[μ.restrict B.1] H) t = _
      rw [hs, Pi.sub_apply, hm, hind, Set.indicator_of_mem ht]
    filter_upwards [hUB_on_Ek, hRB_ae] with t hUeq hRBeq
    rw [Real.norm_eq_abs]
    have hcs : |inner ℝ v (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v) t - Mk v)| ≤
        ‖U (MeasureTheory.indicatorConstLp 1 hEk hkfin v) t - Mk v‖ :=
      (abs_real_inner_le_norm _ _).trans (by rw [hv, one_mul])
    have htri : ‖U (MeasureTheory.indicatorConstLp 1 hEk hkfin v) t - Mk v‖ ≤
        ‖(finDimMclamp hℱ b U B t - Mk) v‖ + ‖finDimRB hℱ b U B fEk_v t‖ := by
      rw [hUeq, hRBeq]
      have hid : finDimUB hℱ U B fEk_v t - Mk v =
          (finDimMclamp hℱ b U B t - Mk) v + (finDimUB hℱ U B fEk_v t - finDimMclamp hℱ b U B t v) := by
        simp only [ContinuousLinearMap.sub_apply]; abel
      rw [hid]; exact norm_add_le _ _
    exact hcs.trans htri
  have hM_int : ∫ t in Ek, ‖(finDimMclamp hℱ b U B t - Mk) v‖ ∂μ ≤ ε * μ.real Ek := by
    have h1 : ε * μ.real Ek = ∫ _t in Ek, ε ∂μ := by rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
    rw [h1]
    refine MeasureTheory.setIntegral_mono_ae_restrict hint_Mdiff
      (MeasureTheory.integrable_const (μ := μ.restrict Ek) ε) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hEk] with t ht
    exact ((finDimMclamp hℱ b U B t - Mk).le_opNorm v).trans (by rw [hv, mul_one]; exact (hMk_approx ht).le)
  calc (μ.real Ek)⁻¹ * |∫ t in Ek, inner ℝ v (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v) t - Mk v) ∂μ|
      ≤ (μ.real Ek)⁻¹ * (ε * μ.real Ek + ‖bandProj (μ := μ.restrict B.1) Ek hEk (finDimRB hℱ b U B fEk_v)‖) :=
        mul_le_mul_of_nonneg_left (hnorm_diff.trans (add_le_add hM_int le_rfl)) (inv_nonneg.mpr hμEk_pos.le)
    _ = ε + (μ.real Ek)⁻¹ * ‖bandProj (μ := μ.restrict B.1) Ek hEk (finDimRB hℱ b U B fEk_v)‖ := by
        rw [mul_add, mul_comm ε (μ.real Ek), inv_mul_cancel_left₀ hμEk_pos.ne']
    _ ≤ ε + δk := add_le_add le_rfl hRB_v_one

private theorem finDimPfun_piece_on_bound
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ)
    {Ek : Set Ω} (hEk : MeasurableSet Ek) (hkB : Ek ⊆ B.1)
    (hkpos : 0 < μ Ek) (hkfin : μ Ek ≠ ∞)
    {u : H} (hu : ‖u‖ = 1)
    (Mk : H →L[ℝ] H) {ε δk : ℝ}
    (hMk_approx : ∀ {t : Ω}, t ∈ Ek → ‖finDimMclamp hℱ b U B t - Mk‖ < ε)
    (hRB_u :
      letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
        MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
      (μ.real Ek)⁻¹ * ‖bandProj (μ := μ.restrict B.1) Ek hEk
        (finDimRB hℱ b U B (MeasureTheory.indicatorConstLp 1 hEk (MeasureTheory.measure_ne_top _ _) u))‖ ≤ δk)
    (hP_ind : (finDimPfun hℱ b U (MeasureTheory.indicatorConstLp 1 hEk hkfin u) : Ω → H) =ᵐ[μ]
      B.1.indicator (fun t => finDimWfield hℱ b U B t (MeasureTheory.indicatorConstLp 1 hEk hkfin u t))) :
    ‖bandProj (μ := μ) Ek hEk ((U - finDimPfun hℱ b U) (MeasureTheory.indicatorConstLp 1 hEk hkfin u))‖ ≤
      μ.real Ek * (‖symPart Mk u‖ + ε + δk) := by
  have hB : MeasurableSet B.1 := (hℱ.1.1 B.1 B.2).1
  letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
  letI : MeasureTheory.IsFiniteMeasure (μ.restrict Ek) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr hkfin
  have hμEk_pos : 0 < μ.real Ek := ENNReal.toReal_pos hkpos.ne' hkfin
  let gu : Ω →₁[μ] H := U (MeasureTheory.indicatorConstLp 1 hEk hkfin u)
  let fEk_u : Ω →₁[μ.restrict B.1] H :=
    MeasureTheory.indicatorConstLp 1 hEk (MeasureTheory.measure_ne_top _ _) u
  have hExt_u : extendL1 (μ := μ) B.1 hB fEk_u = MeasureTheory.indicatorConstLp 1 hEk hkfin u :=
    extendL1_indicatorConstLp hB hEk hkB hkfin (MeasureTheory.measure_ne_top _ _) u
  rw [bandProj_norm_eq_setIntegral]
  have hP_coe : (finDimPfun hℱ b U (MeasureTheory.indicatorConstLp 1 hEk hkfin u) : Ω → H) =ᵐ[μ.restrict Ek]
      fun t => finDimWfield hℱ b U B t u := by
    filter_upwards [MeasureTheory.ae_restrict_of_ae hP_ind,
      MeasureTheory.ae_restrict_of_ae (MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hEk) (hμs := hkfin) (c := u)),
      MeasureTheory.ae_restrict_mem hEk] with t hp hind ht
    rw [hp, Set.indicator_of_mem (hkB ht), hind, Set.indicator_of_mem ht]
  have hUB_on_Ek : (gu : Ω → H) =ᵐ[μ.restrict Ek]
      fun t => finDimMclamp hℱ b U B t u + finDimRB hℱ b U B fEk_u t := by
    have h1 := MeasureTheory.ae_restrict_of_ae_restrict_of_subset hkB (restrictL1_coeFn (μ := μ) hB gu)
    have h2 := MeasureTheory.ae_restrict_of_ae_restrict_of_subset hkB
      (MeasureTheory.Lp.coeFn_sub (finDimUB hℱ U B fEk_u) (finDimMmul hℱ b U B fEk_u))
    have h3 := MeasureTheory.ae_restrict_of_ae_restrict_of_subset hkB (finDimMmul_coeFn hℱ b U B fEk_u)
    have h4 := MeasureTheory.ae_restrict_of_ae_restrict_of_subset hkB
      (MeasureTheory.indicatorConstLp_coeFn (μ := μ.restrict B.1) (p := 1) (hs := hEk)
        (hμs := MeasureTheory.measure_ne_top _ _) (c := u))
    filter_upwards [h1, h2, h3, h4, MeasureTheory.ae_restrict_mem hEk] with t h1' h2' h3' h4' ht
    have hUB_t : finDimUB hℱ U B fEk_u t = gu t := by
      dsimp only [finDimUB]; simp only [ContinuousLinearMap.comp_apply, hExt_u]; exact h1'
    have hRB_t : finDimRB hℱ b U B fEk_u t = gu t - finDimMclamp hℱ b U B t u := by
      change (finDimUB hℱ U B fEk_u - finDimMmul hℱ b U B fEk_u : Ω →₁[μ.restrict B.1] H) t = _
      rw [h2', Pi.sub_apply, hUB_t, h3', h4', Set.indicator_of_mem ht]
    rw [hRB_t]; abel
  have hrb_eq : ‖bandProj (μ := μ.restrict B.1) Ek hEk (finDimRB hℱ b U B fEk_u)‖ =
      ∫ t in Ek, ‖finDimRB hℱ b U B fEk_u t‖ ∂μ := by
    rw [bandProj_norm_eq_setIntegral, MeasureTheory.Measure.restrict_restrict hEk, Set.inter_eq_left.mpr hkB]
  have hint_RBu : MeasureTheory.Integrable (fun t => ‖finDimRB hℱ b U B fEk_u t‖) (μ.restrict Ek) := by
    have h1 : MeasureTheory.Integrable (fun t => ‖finDimRB hℱ b U B fEk_u t‖) ((μ.restrict B.1).restrict Ek) :=
      (MeasureTheory.L1.integrable_coeFn (finDimRB hℱ b U B fEk_u)).norm.integrableOn
    rwa [MeasureTheory.Measure.restrict_restrict hEk, Set.inter_eq_left.mpr hkB] at h1
  have hle_sum : ∫ t in Ek, ‖(U - finDimPfun hℱ b U) (MeasureTheory.indicatorConstLp 1 hEk hkfin u) t‖ ∂μ ≤
      ∫ _t in Ek, (‖symPart Mk u‖ + ε) ∂μ + ∫ t in Ek, ‖finDimRB hℱ b U B fEk_u t‖ ∂μ := by
    rw [← MeasureTheory.integral_add (MeasureTheory.integrable_const (μ := μ.restrict Ek) (‖symPart Mk u‖ + ε)) hint_RBu]
    refine MeasureTheory.setIntegral_mono_ae_restrict (MeasureTheory.L1.integrable_coeFn _).norm.integrableOn
      ((MeasureTheory.integrable_const (μ := μ.restrict Ek) (‖symPart Mk u‖ + ε)).add hint_RBu) ?_
    filter_upwards [MeasureTheory.ae_restrict_of_ae (MeasureTheory.Lp.coeFn_sub gu
        (finDimPfun hℱ b U (MeasureTheory.indicatorConstLp 1 hEk hkfin u))),
      hUB_on_Ek, hP_coe, MeasureTheory.ae_restrict_mem hEk] with t hsub hUeq hPeq ht
    change ‖(gu - finDimPfun hℱ b U (MeasureTheory.indicatorConstLp 1 hEk hkfin u)) t‖ ≤ _
    rw [hsub, Pi.sub_apply, hUeq, hPeq]
    have hsym_eq : finDimMclamp hℱ b U B t u - finDimWfield hℱ b U B t u = symPart (finDimMclamp hℱ b U B t) u := by
      dsimp only [finDimWfield]; rw [← ContinuousLinearMap.sub_apply, sub_skewPart]
    have hsym_diff : ‖symPart (finDimMclamp hℱ b U B t) u - symPart Mk u‖ ≤ ε := by
      have hsym_lin : symPart (finDimMclamp hℱ b U B t) - symPart Mk = symPart (finDimMclamp hℱ b U B t - Mk) := by
        ext w
        simp only [symPart, map_sub, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply]
        module
      have hsym_norm : ‖symPart (finDimMclamp hℱ b U B t - Mk)‖ ≤ ‖finDimMclamp hℱ b U B t - Mk‖ := by
        dsimp only [symPart]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have h1 := norm_add_le (finDimMclamp hℱ b U B t - Mk)
          (ContinuousLinearMap.adjoint (finDimMclamp hℱ b U B t - Mk))
        have h2 : ‖ContinuousLinearMap.adjoint (finDimMclamp hℱ b U B t - Mk)‖ = ‖finDimMclamp hℱ b U B t - Mk‖ :=
          LinearIsometryEquiv.norm_map _ _
        linarith
      calc ‖symPart (finDimMclamp hℱ b U B t) u - symPart Mk u‖
          = ‖symPart (finDimMclamp hℱ b U B t - Mk) u‖ := by rw [← ContinuousLinearMap.sub_apply, hsym_lin]
        _ ≤ ‖symPart (finDimMclamp hℱ b U B t - Mk)‖ * ‖u‖ := (symPart _).le_opNorm u
        _ ≤ ‖finDimMclamp hℱ b U B t - Mk‖ * 1 := by rw [hu]; exact mul_le_mul_of_nonneg_right hsym_norm zero_le_one
        _ ≤ ε := by rw [mul_one]; exact (hMk_approx ht).le
    have h1 : ‖finDimMclamp hℱ b U B t u + finDimRB hℱ b U B fEk_u t - finDimWfield hℱ b U B t u‖ ≤
        ‖symPart (finDimMclamp hℱ b U B t) u‖ + ‖finDimRB hℱ b U B fEk_u t‖ := by
      have hid : finDimMclamp hℱ b U B t u + finDimRB hℱ b U B fEk_u t - finDimWfield hℱ b U B t u =
          symPart (finDimMclamp hℱ b U B t) u + finDimRB hℱ b U B fEk_u t := by
        rw [← hsym_eq]; abel
      rw [hid]; exact norm_add_le _ _
    have h2 : ‖symPart (finDimMclamp hℱ b U B t) u‖ ≤ ‖symPart Mk u‖ + ε := by
      linarith [norm_sub_norm_le (symPart (finDimMclamp hℱ b U B t) u) (symPart Mk u)]
    linarith
  have hrb_le : ∫ t in Ek, ‖finDimRB hℱ b U B fEk_u t‖ ∂μ ≤ μ.real Ek * δk := by
    rw [← hrb_eq]
    dsimp only [fEk_u]
    exact (inv_mul_le_iff₀ hμEk_pos).mp hRB_u
  rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hle_sum
  linarith

private theorem finDimPfun_piece_bound
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ)
    {Ek : Set Ω} (hEk : MeasurableSet Ek) (hkB : Ek ⊆ B.1)
    (hkpos : 0 < μ Ek) (hkfin : μ Ek ≠ ∞)
    {u : H} (hu : ‖u‖ = 1)
    (Mk : H →L[ℝ] H) {ε δk : ℝ}
    (hMk_approx : ∀ {t : Ω}, t ∈ Ek → ‖finDimMclamp hℱ b U B t - Mk‖ < ε)
    (hRB_v :
      letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
        MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
      ∀ v : H, ‖v‖ = 1 →
        (μ.real Ek)⁻¹ * ‖bandProj (μ := μ.restrict B.1) Ek hEk
          (finDimRB hℱ b U B (MeasureTheory.indicatorConstLp 1 hEk (MeasureTheory.measure_ne_top _ _) v))‖ ≤ δk) :
    ‖(U - finDimPfun hℱ b U) (MeasureTheory.indicatorConstLp 1 hEk hkfin u)‖ ≤
      μ.real Ek * (Real.sqrt (343 / 243) * numericalRadius U + (Real.sqrt (343 / 243) + 1) * (ε + δk)) := by
  classical
  have hB : MeasurableSet B.1 := (hℱ.1.1 B.1 B.2).1
  letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
  letI : MeasureTheory.IsFiniteMeasure (μ.restrict Ek) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr hkfin
  have hμEk_pos : 0 < μ.real Ek := ENNReal.toReal_pos hkpos.ne' hkfin
  set cInv := Real.sqrt (343 / 243)
  let gu : Ω →₁[μ] H := U (MeasureTheory.indicatorConstLp 1 hEk hkfin u)
  let dir : Ω → H := fun t => if gu t = 0 then 0 else ‖gu t‖⁻¹ • gu t
  have hdir_meas : MeasureTheory.AEStronglyMeasurable dir μ := by
    have hg_m := MeasureTheory.Lp.aestronglyMeasurable gu
    exact (hg_m.norm.aemeasurable.inv.aestronglyMeasurable.smul hg_m).congr
      (Filter.Eventually.of_forall fun t => by by_cases h : gu t = 0 <;> simp [dir, h])
  have hdir_norm : ∀ t, ‖dir t‖ ≤ 1 := fun t => by
    dsimp only [dir]; by_cases h0 : gu t = 0
    · simp [h0]
    · have hp : 0 < ‖gu t‖ := norm_pos_iff.mpr h0
      simp [h0, norm_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hint_dir : ∀ v : H, MeasureTheory.Integrable
      (fun t => inner ℝ (dir t) (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v) t)) (μ.restrict Ekᶜ) := fun v => by
    refine (MeasureTheory.L1.integrable_coeFn (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v))).restrict.norm.mono'
      (aestronglyMeasurable_inner hdir_meas.restrict
        (MeasureTheory.Lp.aestronglyMeasurable (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v))).restrict) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (hdir_norm t) (norm_nonneg _)).trans (one_mul _).le)
  have hdir_int_le : ∀ v : H,
      |∫ t in Ekᶜ, inner ℝ (dir t) (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v) t) ∂μ| ≤
        ∫ t in Ekᶜ, ‖U (MeasureTheory.indicatorConstLp 1 hEk hkfin v) t‖ ∂μ := fun v => by
    rw [← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine MeasureTheory.setIntegral_mono_ae_restrict (hint_dir v).norm
      (MeasureTheory.L1.integrable_coeFn (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v))).norm.integrableOn ?_
    filter_upwards with t
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (hdir_norm t) (norm_nonneg _)).trans (one_mul _).le)
  let φu : StrongDual ℝ H :=
    LinearMap.mkContinuous
      { toFun := fun v => (μ.real Ek)⁻¹ * ∫ t in Ekᶜ, inner ℝ (dir t) (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v) t) ∂μ
        map_add' := fun v₁ v₂ => by
          have hind_add : MeasureTheory.indicatorConstLp (μ := μ) 1 hEk hkfin (v₁ + v₂) =
              MeasureTheory.indicatorConstLp 1 hEk hkfin v₁ + MeasureTheory.indicatorConstLp 1 hEk hkfin v₂ :=
            MeasureTheory.indicatorConstLp_add.symm
          rw [hind_add, map_add, ← mul_add, ← MeasureTheory.integral_add (hint_dir v₁) (hint_dir v₂)]
          congr 1
          refine MeasureTheory.setIntegral_congr_ae hEk.compl
            ((MeasureTheory.Lp.coeFn_add (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v₁))
              (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v₂))).mono fun t ht _ => by
              rw [ht, Pi.add_apply, inner_add_right])
        map_smul' := fun r v => by
          have hind_smul : MeasureTheory.indicatorConstLp (μ := μ) 1 hEk hkfin (r • v) =
              r • MeasureTheory.indicatorConstLp 1 hEk hkfin v :=
            indicatorConstLp_smul_eq hEk hkfin r v
          rw [hind_smul, map_smul, RingHom.id_apply, smul_eq_mul]
          have hcongr : ∫ t in Ekᶜ, inner ℝ (dir t) ((r • U (MeasureTheory.indicatorConstLp 1 hEk hkfin v)) t) ∂μ =
              r * ∫ t in Ekᶜ, inner ℝ (dir t) (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v) t) ∂μ := by
            rw [← MeasureTheory.integral_const_mul]
            refine MeasureTheory.setIntegral_congr_ae hEk.compl
              ((MeasureTheory.Lp.coeFn_smul r (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v))).mono fun t ht _ => by
                rw [ht, Pi.smul_apply, inner_smul_right])
          rw [hcongr]; ring }
      ‖U‖
      (fun v => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hμEk_pos)]
        have hle1 := hdir_int_le v
        have hle2 : ∫ t in Ekᶜ, ‖U (MeasureTheory.indicatorConstLp 1 hEk hkfin v) t‖ ∂μ ≤
            ‖U (MeasureTheory.indicatorConstLp 1 hEk hkfin v)‖ := by
          rw [MeasureTheory.L1.norm_eq_integral_norm]
          exact MeasureTheory.setIntegral_le_integral (MeasureTheory.L1.integrable_coeFn _).norm
            (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        have hle3 : ‖U (MeasureTheory.indicatorConstLp 1 hEk hkfin v)‖ ≤ ‖U‖ * (μ.real Ek * ‖v‖) := by
          refine (U.le_opNorm _).trans_eq ?_
          rw [MeasureTheory.norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
          simp only [ENNReal.toReal_one, div_one, Real.rpow_one, MeasureTheory.measureReal_def]
          ring
        have hcomb := hle1.trans (hle2.trans hle3)
        calc (μ.real Ek)⁻¹ * |∫ t in Ekᶜ, inner ℝ (dir t) (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v) t) ∂μ|
            ≤ (μ.real Ek)⁻¹ * (‖U‖ * (μ.real Ek * ‖v‖)) :=
              mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hμEk_pos.le)
          _ = (μ.real Ek)⁻¹ * μ.real Ek * (‖U‖ * ‖v‖) := by ring
          _ = ‖U‖ * ‖v‖ := by rw [inv_mul_cancel₀ hμEk_pos.ne', one_mul])
  have hφu_le : ∀ v : H, |φu v| ≤ (μ.real Ek)⁻¹ * ∫ t in Ekᶜ, ‖U (MeasureTheory.indicatorConstLp 1 hEk hkfin v) t‖ ∂μ := fun v => by
    dsimp only [φu]; change |(μ.real Ek)⁻¹ * _| ≤ _
    rw [abs_mul, abs_of_pos (inv_pos.mpr hμEk_pos)]
    exact mul_le_mul_of_nonneg_left (hdir_int_le v) (inv_nonneg.mpr hμEk_pos.le)
  have hφu_at_u : φu u = (μ.real Ek)⁻¹ * ∫ t in Ekᶜ, ‖gu t‖ ∂μ := by
    dsimp only [φu]; change (μ.real Ek)⁻¹ * ∫ t in Ekᶜ, inner ℝ (dir t) (gu t) ∂μ = _
    congr 1
    refine MeasureTheory.setIntegral_congr_fun hEk.compl fun t _ => ?_
    dsimp only [dir]; by_cases h0 : gu t = 0
    · simp [h0]
    · have hp : 0 < ‖gu t‖ := norm_pos_iff.mpr h0
      simp only [h0, ↓reduceIte, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      rw [sq, inv_mul_cancel_left₀ hp.ne']
  have hrow_hyp : ∀ v : H, ‖v‖ = 1 →
      |inner ℝ v (Mk v)| + |φu v| ≤ numericalRadius U + ε + δk := by
    intro v hv
    have hstep1 := l1_localization_state_le U hEk hkpos hkfin hv
    have hdiff_diag := finDimPfun_piece_diag_diff hℱ b U B hEk hkB hkpos hkfin Mk
      (fun ht => hMk_approx ht) hv (hRB_v v hv)
    have habs_tri : |inner ℝ v (Mk v)| ≤
        |(μ.real Ek)⁻¹ * ∫ t in Ek, inner ℝ v (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v) t) ∂μ| + (ε + δk) := by
      have := abs_sub_abs_le_abs_sub (inner ℝ v (Mk v))
        ((μ.real Ek)⁻¹ * ∫ t in Ek, inner ℝ v (U (MeasureTheory.indicatorConstLp 1 hEk hkfin v) t) ∂μ)
      rw [abs_sub_comm] at this
      linarith
    linarith [hφu_le v]
  have hhilb := PlanarCore.hilbert_row_functional_le hH Mk φu hrow_hyp hu
  have hφu_nn : 0 ≤ φu u := by
    rw [hφu_at_u]
    exact mul_nonneg (inv_nonneg.mpr hμEk_pos.le)
      (MeasureTheory.setIntegral_nonneg hEk.compl fun _ _ => norm_nonneg _)
  rw [abs_of_nonneg hφu_nn, hφu_at_u] at hhilb
  have hband_ind : bandProj (μ := μ) B.1 hB (MeasureTheory.indicatorConstLp 1 hEk hkfin u) =
      MeasureTheory.indicatorConstLp 1 hEk hkfin u := by
    rw [MeasureTheory.Lp.ext_iff]
    filter_upwards [bandProj_coeFn B.1 hB (MeasureTheory.indicatorConstLp 1 hEk hkfin u),
      MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hEk) (hμs := hkfin) (c := u)] with t hb hi
    rw [hb]
    by_cases htB : t ∈ B.1
    · rw [Set.indicator_of_mem htB]
    · have ht : t ∉ Ek := fun h => htB (hkB h)
      rw [Set.indicator_of_notMem htB, hi, Set.indicator_of_notMem ht]
  have hP_ind : (finDimPfun hℱ b U (MeasureTheory.indicatorConstLp 1 hEk hkfin u) : Ω → H) =ᵐ[μ]
      B.1.indicator (fun t => finDimWfield hℱ b U B t (MeasureTheory.indicatorConstLp 1 hEk hkfin u t)) := by
    have hblk : finDimPfun hℱ b U (MeasureTheory.indicatorConstLp 1 hEk hkfin u) =
        blockMulOp (μ := μ) hB (norm_nonneg U) (finDimWfield hℱ b U B)
          (finDimWfield_bd hℱ b U B) (finDimWfield_sot hℱ b U B)
          (MeasureTheory.indicatorConstLp 1 hEk hkfin u) := by
      conv_lhs => rw [← hband_ind]
      exact (localSkewOp_bandProj hℱ (norm_nonneg U) (finDimWfield hℱ b U)
        (finDimWfield_skew hℱ b U) (finDimWfield_bd hℱ b U) (finDimWfield_sot hℱ b U) B hB
        (MeasureTheory.indicatorConstLp 1 hEk hkfin u)).1
    rw [hblk]
    exact blockMulOp_coeFn hB (norm_nonneg U) (finDimWfield hℱ b U B)
      (finDimWfield_bd hℱ b U B) (finDimWfield_sot hℱ b U B) _
  rw [← bandProj_norm_add_compl hEk]
  have hoff : ‖bandProj (μ := μ) Ekᶜ hEk.compl ((U - finDimPfun hℱ b U) (MeasureTheory.indicatorConstLp 1 hEk hkfin u))‖ =
      ∫ t in Ekᶜ, ‖gu t‖ ∂μ := by
    rw [bandProj_norm_eq_setIntegral]
    have hP_zero : (finDimPfun hℱ b U (MeasureTheory.indicatorConstLp 1 hEk hkfin u) : Ω → H) =ᵐ[μ.restrict Ekᶜ] 0 := by
      filter_upwards [MeasureTheory.ae_restrict_of_ae hP_ind,
        MeasureTheory.ae_restrict_of_ae (MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hEk) (hμs := hkfin) (c := u)),
        MeasureTheory.ae_restrict_mem hEk.compl] with t hp hind hnotEk
      rw [hp]
      by_cases htB : t ∈ B.1
      · rw [Set.indicator_of_mem htB, hind, Set.indicator_of_notMem hnotEk, map_zero, Pi.zero_apply]
      · rw [Set.indicator_of_notMem htB, Pi.zero_apply]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_of_ae (MeasureTheory.Lp.coeFn_sub gu
        (finDimPfun hℱ b U (MeasureTheory.indicatorConstLp 1 hEk hkfin u))), hP_zero] with t hsub hp0
    change ‖(gu - finDimPfun hℱ b U (MeasureTheory.indicatorConstLp 1 hEk hkfin u)) t‖ = ‖gu t‖
    rw [hsub, Pi.sub_apply, hp0, Pi.zero_apply, sub_zero]
  have hon := finDimPfun_piece_on_bound hℱ b U B hEk hkB hkpos hkfin hu Mk
    (fun ht => hMk_approx ht) (hRB_v u hu) hP_ind
  have hhilb_mul : μ.real Ek * ‖symPart Mk u‖ + ∫ t in Ekᶜ, ‖gu t‖ ∂μ ≤
      μ.real Ek * (cInv * (numericalRadius U + ε + δk)) := by
    have hm := mul_le_mul_of_nonneg_left hhilb hμEk_pos.le
    rw [mul_add, mul_inv_cancel_left₀ hμEk_pos.ne'] at hm
    exact hm
  rw [hoff]; linarith

private theorem finDimMclamp_approx_partition
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (π₀ : FinMeasPartition Ω) (L : Fin π₀.n → (H →L[ℝ] H)),
      ∀ (k : Fin π₀.n) {t : Ω}, t ∈ π₀.sets k → ‖finDimMclamp hℱ b U B t - L k‖ < ε := by
  classical
  have hcover : ∃ (K : ℕ) (L : Fin K → (H →L[ℝ] H)),
      Metric.closedBall (0 : H →L[ℝ] H) ‖U‖ ⊆ ⋃ k : Fin K, Metric.ball (L k) ε := by
    have hcomp : IsCompact (Metric.closedBall (0 : H →L[ℝ] H) ‖U‖) := isCompact_closedBall _ _
    obtain ⟨F, hFsub⟩ := hcomp.elim_finite_subcover (fun L : H →L[ℝ] H => Metric.ball L ε)
      (fun _ => Metric.isOpen_ball) (fun L _ => Set.mem_iUnion.mpr ⟨L, Metric.mem_ball_self hε⟩)
    let eF := F.equivFin
    refine ⟨F.card, fun k => (eF.symm k).1, hFsub.trans ?_⟩
    intro L hL
    simp only [Set.mem_iUnion, exists_prop] at hL ⊢
    obtain ⟨M, hMF, hLM⟩ := hL
    exact ⟨eF ⟨M, hMF⟩, by simpa using hLM⟩
  obtain ⟨K, Lcenter, hKcov⟩ := hcover
  let Sk : Fin K → Set Ω := fun k => {t : Ω | ‖finDimMclamp hℱ b U B t - Lcenter k‖ < ε}
  have hSk_meas : ∀ k, MeasurableSet (Sk k) := fun k =>
    (continuous_norm.comp_stronglyMeasurable
      ((finDimMclamp_sm hℱ b U B).sub MeasureTheory.stronglyMeasurable_const)).measurable measurableSet_Iio
  have hSk_cover : ∀ t : Ω, ∃ k : Fin K, t ∈ Sk k := fun t => by
    have hmem : finDimMclamp hℱ b U B t ∈ Metric.closedBall (0 : H →L[ℝ] H) ‖U‖ := by
      simp [Metric.mem_closedBall, dist_zero_right, finDimMclamp_bd hℱ b U B t]
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hKcov hmem)
    exact ⟨k, by simpa [Sk, dist_eq_norm] using hk⟩
  let Pk : Fin K → Set Ω := fun k => Sk k \ ⋃ (j : Fin K), if j < k then Sk j else ∅
  have hPk_meas : ∀ k, MeasurableSet (Pk k) := fun k =>
    (hSk_meas k).diff (MeasurableSet.iUnion fun j => by split_ifs; exacts [hSk_meas j, MeasurableSet.empty])
  have hPk_disj : Pairwise (Function.onFun Disjoint Pk) := by
    intro k₁ k₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro t ht1 ht2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ht2.2 (Set.mem_iUnion.mpr ⟨k₁, by simp [hlt, ht1.1]⟩)
    · exact ht1.2 (Set.mem_iUnion.mpr ⟨k₂, by simp [hgt, ht2.1]⟩)
  have hPk_cov : ⋃ k : Fin K, Pk k = Set.univ := by
    ext t; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hex : ∃ n : ℕ, ∃ hn : n < K, t ∈ Sk ⟨n, hn⟩ := by
      obtain ⟨k, hk⟩ := hSk_cover t; exact ⟨k.1, k.2, hk⟩
    let n₀ := Nat.find hex
    obtain ⟨hn₀, ht₀⟩ := Nat.find_spec hex
    refine ⟨⟨n₀, hn₀⟩, ht₀, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro j
    split_ifs with hj
    · intro htj; exact Nat.find_min hex hj ⟨j.2, htj⟩
    · exact Set.notMem_empty t
  exact ⟨⟨K, Pk, hPk_meas, hPk_disj, hPk_cov⟩, Lcenter, fun k _ ht => ht.1⟩

private theorem finMeasPartition_inA_measure_and_sum
    (σ : FinMeasPartition Ω) {A : Set Ω} (hA : MeasurableSet A) (hAfin : μ A < ∞)
    (hσ_subA : ∀ k : Fin σ.n, σ.sets k ⊆ A ∨ σ.sets k ⊆ Aᶜ)
    (inA : Finset (Fin σ.n)) (hinA : ∀ k, k ∈ inA ↔ σ.sets k ⊆ A ∧ 0 < μ (σ.sets k))
    (u : H) :
    ∑ k ∈ inA, μ.real (σ.sets k) = μ.real A ∧
    MeasureTheory.indicatorConstLp (μ := μ) 1 hA hAfin.ne u =
      ∑ k ∈ inA.attach, MeasureTheory.indicatorConstLp (μ := μ) 1 (σ.meas k.1)
        (lt_of_le_of_lt (MeasureTheory.measure_mono ((hinA k.1).mp k.2).1) hAfin).ne u := by
  classical
  have hA_ae_union : μ (A \ ⋃ k ∈ inA, σ.sets k) = 0 := by
    have hsub : A \ ⋃ k ∈ inA, σ.sets k ⊆
        ⋃ k ∈ Finset.univ.filter (fun k => σ.sets k ⊆ A ∧ μ (σ.sets k) = 0), σ.sets k := by
      intro t ⟨htA, hnot⟩
      have htU : t ∈ ⋃ k : Fin σ.n, σ.sets k := by rw [σ.cover]; trivial
      obtain ⟨k, htk⟩ := Set.mem_iUnion.mp htU
      rcases hσ_subA k with hkA | hkAc
      · refine Set.mem_iUnion₂_of_mem ?_ htk
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ k, hkA, ?_⟩
        by_contra hne0
        exact hnot (Set.mem_iUnion₂_of_mem ((hinA k).mpr ⟨hkA, pos_iff_ne_zero.mpr hne0⟩) htk)
      · exact absurd htA (hkAc htk)
    refine le_antisymm ((MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_biUnion_finset_le _ _).trans ?_)) zero_le
    have h0 : ∑ k ∈ Finset.univ.filter (fun k => σ.sets k ⊆ A ∧ μ (σ.sets k) = 0), μ (σ.sets k) = 0 :=
      Finset.sum_eq_zero fun k hk => (Finset.mem_filter.mp hk).2.2
    exact h0.le
  have hsum_μEk : ∑ k ∈ inA, μ.real (σ.sets k) = μ.real A := by
    have hU_sub : (⋃ k ∈ inA, σ.sets k) ⊆ A := Set.iUnion₂_subset fun k hk => ((hinA k).mp hk).1
    have hU_meas : MeasurableSet (⋃ k ∈ inA, σ.sets k) := Finset.measurableSet_biUnion inA fun k _ => σ.meas k
    have hμeq : μ (⋃ k ∈ inA, σ.sets k) = μ A := by
      have h1 := MeasureTheory.measure_sdiff hU_sub hU_meas.nullMeasurableSet
        (lt_of_le_of_lt (MeasureTheory.measure_mono hU_sub) hAfin).ne
      rw [hA_ae_union] at h1
      have hle : μ (⋃ k ∈ inA, σ.sets k) ≤ μ A := MeasureTheory.measure_mono hU_sub
      exact le_antisymm hle (tsub_eq_zero_iff_le.mp h1.symm)
    simp_rw [MeasureTheory.measureReal_def]
    rw [← hμeq,
      MeasureTheory.measure_biUnion_finset (fun k₁ _ k₂ _ hne => σ.disj hne) (fun k _ => σ.meas k),
      ENNReal.toReal_sum fun k hk => (lt_of_le_of_lt (MeasureTheory.measure_mono ((hinA k).mp hk).1) hAfin).ne]
  refine ⟨hsum_μEk, ?_⟩
  let pieceInd : {k : Fin σ.n // k ∈ inA} → (Ω →₁[μ] H) := fun k =>
    MeasureTheory.indicatorConstLp 1 (σ.meas k.1)
      (lt_of_le_of_lt (MeasureTheory.measure_mono ((hinA k.1).mp k.2).1) hAfin).ne u
  change MeasureTheory.indicatorConstLp (μ := μ) 1 hA hAfin.ne u = ∑ k ∈ inA.attach, pieceInd k
  rw [MeasureTheory.Lp.ext_iff]
  have hnot_diff : ∀ᵐ t ∂μ, t ∉ A \ ⋃ k ∈ inA, σ.sets k :=
    MeasureTheory.ae_iff.mpr (by
      have hset : {t : Ω | ¬ t ∉ A \ ⋃ k ∈ inA, σ.sets k} = A \ ⋃ k ∈ inA, σ.sets k := by
        ext t; exact not_not
      rw [hset]; exact hA_ae_union)
  filter_upwards [MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hA) (hμs := hAfin.ne) (c := u),
    ae_finset_sum_L1 inA.attach pieceInd,
    Filter.eventually_all.mpr (fun k : {k : Fin σ.n // k ∈ inA} =>
      MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := σ.meas k.1)
        (hμs := (lt_of_le_of_lt (MeasureTheory.measure_mono ((hinA k.1).mp k.2).1) hAfin).ne) (c := u)),
    hnot_diff] with t hAcoe hsum hkcoe hnd
  rw [hAcoe, hsum]
  by_cases htA : t ∈ A
  · rw [Set.indicator_of_mem htA]
    have htU : t ∈ ⋃ k ∈ inA, σ.sets k := by
      by_contra hnot; exact hnd ⟨htA, hnot⟩
    simp only [Set.mem_iUnion, exists_prop] at htU
    obtain ⟨k₀, hk₀in, htk₀⟩ := htU
    rw [Finset.sum_eq_single ⟨k₀, hk₀in⟩]
    · dsimp only [pieceInd]; rw [hkcoe ⟨k₀, hk₀in⟩, Set.indicator_of_mem htk₀]
    · intro k _ hne
      have hne' : k.1 ≠ k₀ := fun h => hne (Subtype.ext h)
      dsimp only [pieceInd]
      rw [hkcoe k, Set.indicator_of_notMem (Set.disjoint_left.mp (σ.disj hne'.symm) htk₀)]
    · intro h; exact absurd (Finset.mem_attach _ _) h
  · rw [Set.indicator_of_notMem htA]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    have hnotk : t ∉ σ.sets k.1 := fun h => htA (((hinA k.1).mp k.2).1 h)
    dsimp only [pieceInd]
    rw [hkcoe k, Set.indicator_of_notMem hnotk]

private theorem finDimRB_indicator_le_delta
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ)
    {A Ek : Set Ω} (hA : MeasurableSet A) (hEk : MeasurableSet Ek) (hkA : Ek ⊆ A)
    (hkpos : 0 < μ Ek) (hkfin : μ Ek ≠ ∞)
    {v : H} (hv : ‖v‖ = 1) :
    letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
      MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
    (μ.real Ek)⁻¹ * ‖bandProj (μ := μ.restrict B.1) Ek hEk
      (finDimRB hℱ b U B (MeasureTheory.indicatorConstLp 1 hEk (MeasureTheory.measure_ne_top _ _) v))‖ ≤
    (μ.real Ek)⁻¹ * ∑ j : Fin (Module.finrank ℝ H),
      ‖bandProj (μ := μ.restrict B.1) Ek hEk
        (finDimRB hℱ b U B (bandProj (μ := μ.restrict B.1) Ek hEk
          (MeasureTheory.indicatorConstLp 1 hA (MeasureTheory.measure_ne_top _ _) (b j))))‖ := by
  letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
  have hμEk_pos : 0 < μ.real Ek := ENNReal.toReal_pos hkpos.ne' hkfin
  let fAb : Fin (Module.finrank ℝ H) → (Ω →₁[μ.restrict B.1] H) := fun j =>
    MeasureTheory.indicatorConstLp 1 hA (MeasureTheory.measure_ne_top _ _) (b j)
  have hv_ind : MeasureTheory.indicatorConstLp (μ := μ.restrict B.1) 1 hEk (MeasureTheory.measure_ne_top _ _) v =
      ∑ j : Fin (Module.finrank ℝ H), (inner ℝ (b j) v) • bandProj (μ := μ.restrict B.1) Ek hEk (fAb j) := by
    rw [MeasureTheory.Lp.ext_iff]
    filter_upwards [MeasureTheory.indicatorConstLp_coeFn (μ := μ.restrict B.1) (p := 1) (hs := hEk)
        (hμs := MeasureTheory.measure_ne_top _ _) (c := v),
      ae_finset_sum_L1 Finset.univ (fun j : Fin (Module.finrank ℝ H) => (inner ℝ (b j) v) •
        bandProj (μ := μ.restrict B.1) Ek hEk (fAb j)),
      Filter.eventually_all.mpr fun j => MeasureTheory.Lp.coeFn_smul (inner ℝ (b j) v)
        (bandProj Ek hEk (fAb j)),
      Filter.eventually_all.mpr fun j => bandProj_coeFn (μ := μ.restrict B.1) Ek hEk (fAb j),
      Filter.eventually_all.mpr fun j => MeasureTheory.indicatorConstLp_coeFn (μ := μ.restrict B.1) (p := 1) (hs := hA)
        (hμs := MeasureTheory.measure_ne_top _ _) (c := b j)] with t h1 hs hsm hb hind
    rw [h1, hs]
    by_cases ht : t ∈ Ek
    · rw [Set.indicator_of_mem ht]
      conv_lhs => rw [← b.sum_repr' v]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsm j, Pi.smul_apply, hb j, Set.indicator_of_mem ht]
      dsimp only [fAb]
      rw [hind j, Set.indicator_of_mem (hkA ht)]
    · rw [Set.indicator_of_notMem ht]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      rw [hsm j, Pi.smul_apply, hb j, Set.indicator_of_notMem ht, smul_zero]
  rw [hv_ind, map_sum, map_sum]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    (inv_nonneg.mpr hμEk_pos.le)
  rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs]
  have hcj : |inner ℝ (b j) v| ≤ 1 :=
    (abs_real_inner_le_norm (b j) v).trans (by rw [b.orthonormal.1 j, hv, mul_one])
  exact (mul_le_mul_of_nonneg_right hcj (norm_nonneg _)).trans (one_mul _).le

private theorem finDimPfun_block_bound
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H) (hd_pos : 0 < Module.finrank ℝ H)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ)
    {A : Set Ω} (hA : MeasurableSet A) (hAB : A ⊆ B.1)
    {u : H} (hu : ‖u‖ = 1) :
    ‖(U - finDimPfun hℱ b U) (MeasureTheory.indicatorConstLp 1 hA
      (lt_of_le_of_lt (MeasureTheory.measure_mono hAB) (hℱ.1.1 B.1 B.2).2.2).ne u)‖ ≤
      Real.sqrt (343 / 243) * numericalRadius U * μ.real A := by
  classical
  have hd_posR : (0 : ℝ) < (Module.finrank ℝ H : ℝ) := Nat.cast_pos.mpr hd_pos
  have hAfin : μ A < ∞ := lt_of_le_of_lt (MeasureTheory.measure_mono hAB) (hℱ.1.1 B.1 B.2).2.2
  by_cases hA0 : μ A = 0
  · have hind0 : MeasureTheory.indicatorConstLp (μ := μ) 1 hA hAfin.ne u = 0 := by
      rw [MeasureTheory.Lp.ext_iff]
      have hnot : ∀ᵐ t ∂μ, t ∉ A := MeasureTheory.ae_iff.mpr (by simpa using hA0)
      filter_upwards [MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hA) (hμs := hAfin.ne) (c := u),
        MeasureTheory.Lp.coeFn_zero H 1 μ, hnot] with t h1 h2 h3
      rw [h1, h2, Pi.zero_apply, Set.indicator_of_notMem h3]
    simp [hind0, MeasureTheory.measureReal_def, hA0]
  have hμA_pos : 0 < μ.real A := ENNReal.toReal_pos hA0 hAfin.ne
  letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
  refine le_of_forall_pos_le_add fun η hη => ?_
  set cInv := Real.sqrt (343 / 243)
  have hcInv_pos : 0 < cInv := Real.sqrt_pos.mpr (by norm_num)
  set ε : ℝ := η / (2 * (cInv + 1) * μ.real A)
  have hε : 0 < ε := by positivity
  obtain ⟨π₀, Lcenter, hLcenter⟩ := finDimMclamp_approx_partition hℱ b U B hε
  let fAb : Fin (Module.finrank ℝ H) → (Ω →₁[μ.restrict B.1] H) := fun j =>
    MeasureTheory.indicatorConstLp 1 hA (MeasureTheory.measure_ne_top _ _) (b j)
  choose πj hπj using fun j : Fin (Module.finrank ℝ H) =>
    finDimRB_conv hd_pos hℱ b U B (fAb j) (ε / (Module.finrank ℝ H : ℝ) * μ.real A) (by positivity)
  let σ : FinMeasPartition Ω := ((FinMeasPartition.binary hA).refine π₀).refine (FinMeasPartition.refineFin πj)
  have hσ_bin : (FinMeasPartition.binary hA).Refines σ :=
    FinMeasPartition.refines_trans (FinMeasPartition.refine_left _ _) (FinMeasPartition.refine_left _ _)
  have hσ_π₀ : π₀.Refines σ :=
    FinMeasPartition.refines_trans (FinMeasPartition.refine_right _ _) (FinMeasPartition.refine_left _ _)
  have hσ_πj : ∀ j : Fin (Module.finrank ℝ H), (πj j).Refines σ := fun j =>
    FinMeasPartition.refines_trans (FinMeasPartition.refineFin_refines πj j) (FinMeasPartition.refine_right _ _)
  have hσ_subA : ∀ k : Fin σ.n, σ.sets k ⊆ A ∨ σ.sets k ⊆ Aᶜ := fun k => by
    obtain ⟨i, hi⟩ := hσ_bin k
    fin_cases i
    · left; simpa [FinMeasPartition.binary] using hi
    · right; simpa [FinMeasPartition.binary] using hi
  choose centerIdx hcenterIdx using hσ_π₀
  let Mk : Fin σ.n → (H →L[ℝ] H) := fun k => Lcenter (centerIdx k)
  have hMk_approx : ∀ (k : Fin σ.n) {t : Ω}, t ∈ σ.sets k → ‖finDimMclamp hℱ b U B t - Mk k‖ < ε :=
    fun k _ ht => hLcenter (centerIdx k) (hcenterIdx k ht)
  let inA : Finset (Fin σ.n) := Finset.univ.filter fun k => σ.sets k ⊆ A ∧ 0 < μ (σ.sets k)
  have hinA : ∀ k, k ∈ inA ↔ σ.sets k ⊆ A ∧ 0 < μ (σ.sets k) := fun k => by simp [inA]
  obtain ⟨hsum_μEk, hindA_sum⟩ :=
    finMeasPartition_inA_measure_and_sum σ hA hAfin hσ_subA inA hinA u
  let δ : Fin σ.n → ℝ := fun k =>
    (μ.real (σ.sets k))⁻¹ * ∑ j : Fin (Module.finrank ℝ H),
      ‖bandProj (μ := μ.restrict B.1) (σ.sets k) (σ.meas k)
        (finDimRB hℱ b U B (bandProj (μ := μ.restrict B.1) (σ.sets k) (σ.meas k) (fAb j)))‖
  have hsum_δ : ∑ k ∈ inA, μ.real (σ.sets k) * δ k < ε * μ.real A := by
    have hterm_eq : ∀ k ∈ inA, μ.real (σ.sets k) * δ k =
        ∑ j : Fin (Module.finrank ℝ H), ‖bandProj (μ := μ.restrict B.1) (σ.sets k) (σ.meas k)
          (finDimRB hℱ b U B (bandProj (μ := μ.restrict B.1) (σ.sets k) (σ.meas k) (fAb j)))‖ := fun k hk => by
      have hEkpos : 0 < μ.real (σ.sets k) := ENNReal.toReal_pos ((hinA k).mp hk).2.ne'
        (lt_of_le_of_lt (MeasureTheory.measure_mono ((hinA k).mp hk).1) hAfin).ne
      dsimp only [δ]; rw [mul_inv_cancel_left₀ hEkpos.ne']
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_comm]
    have hj_lt : ∀ j : Fin (Module.finrank ℝ H),
        ∑ k ∈ inA, ‖bandProj (μ := μ.restrict B.1) (σ.sets k) (σ.meas k)
          (finDimRB hℱ b U B (bandProj (μ := μ.restrict B.1) (σ.sets k) (σ.meas k) (fAb j)))‖ <
          ε / (Module.finrank ℝ H : ℝ) * μ.real A := fun j => by
      have hle : ∑ k ∈ inA, ‖bandProj (μ := μ.restrict B.1) (σ.sets k) (σ.meas k)
          (finDimRB hℱ b U B (bandProj (μ := μ.restrict B.1) (σ.sets k) (σ.meas k) (fAb j)))‖ ≤
          ‖partComp σ (finDimRB hℱ b U B) (fAb j)‖ := by
        have hnorm_part : ‖partComp σ (finDimRB hℱ b U B) (fAb j)‖ =
            ∑ k : Fin σ.n, ‖bandProj (μ := μ.restrict B.1) (σ.sets k) (σ.meas k)
              (finDimRB hℱ b U B (bandProj (μ := μ.restrict B.1) (σ.sets k) (σ.meas k) (fAb j)))‖ := by
          simp only [partComp, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
          exact σ.norm_sum_bandProj_eq (μ := μ.restrict B.1)
            (fun k => finDimRB hℱ b U B (bandProj (μ := μ.restrict B.1) (σ.sets k) (σ.meas k) (fAb j)))
        rw [hnorm_part]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _
      exact hle.trans_lt (hπj j σ (hσ_πj j))
    haveI : Nonempty (Fin (Module.finrank ℝ H)) := ⟨⟨0, hd_pos⟩⟩
    calc ∑ j : Fin (Module.finrank ℝ H), ∑ k ∈ inA, ‖bandProj (μ := μ.restrict B.1) (σ.sets k) (σ.meas k)
          (finDimRB hℱ b U B (bandProj (μ := μ.restrict B.1) (σ.sets k) (σ.meas k) (fAb j)))‖
        < ∑ _j : Fin (Module.finrank ℝ H), (ε / (Module.finrank ℝ H : ℝ) * μ.real A) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hj_lt j
      _ = ε * μ.real A := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, mul_div_cancel₀ _ hd_posR.ne']
  have hpiece : ∀ (k : Fin σ.n) (hk : k ∈ inA),
      ‖(U - finDimPfun hℱ b U) (MeasureTheory.indicatorConstLp 1 (σ.meas k)
        (lt_of_le_of_lt (MeasureTheory.measure_mono ((hinA k).mp hk).1) hAfin).ne u)‖ ≤
        μ.real (σ.sets k) * (cInv * numericalRadius U + (cInv + 1) * (ε + δ k)) := fun k hk => by
    have hkA : σ.sets k ⊆ A := ((hinA k).mp hk).1
    have hkB : σ.sets k ⊆ B.1 := hkA.trans hAB
    have hkpos : 0 < μ (σ.sets k) := ((hinA k).mp hk).2
    have hkfin : μ (σ.sets k) ≠ ∞ := (lt_of_le_of_lt (MeasureTheory.measure_mono hkA) hAfin).ne
    exact finDimPfun_piece_bound hH hℱ b U B (σ.meas k) hkB hkpos hkfin hu (Mk k)
      (fun ht => hMk_approx k ht)
      (fun v hv => finDimRB_indicator_le_delta hℱ b U B hA (σ.meas k) hkA hkpos hkfin hv)
  let pieceInd : {k : Fin σ.n // k ∈ inA} → (Ω →₁[μ] H) := fun k =>
    MeasureTheory.indicatorConstLp 1 (σ.meas k.1)
      (lt_of_le_of_lt (MeasureTheory.measure_mono ((hinA k.1).mp k.2).1) hAfin).ne u
  calc ‖(U - finDimPfun hℱ b U) (MeasureTheory.indicatorConstLp 1 hA hAfin.ne u)‖
      = ‖∑ k ∈ inA.attach, (U - finDimPfun hℱ b U) (pieceInd k)‖ := by rw [hindA_sum, map_sum]
    _ ≤ ∑ k ∈ inA.attach, ‖(U - finDimPfun hℱ b U) (pieceInd k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ inA.attach, μ.real (σ.sets k.1) * (cInv * numericalRadius U + (cInv + 1) * (ε + δ k.1)) :=
        Finset.sum_le_sum fun k _ => hpiece k.1 k.2
    _ = ∑ k ∈ inA, μ.real (σ.sets k) * (cInv * numericalRadius U + (cInv + 1) * (ε + δ k)) :=
        Finset.sum_attach inA (fun k => μ.real (σ.sets k) * (cInv * numericalRadius U + (cInv + 1) * (ε + δ k)))
    _ = (cInv * numericalRadius U + (cInv + 1) * ε) * (∑ k ∈ inA, μ.real (σ.sets k)) +
          (cInv + 1) * (∑ k ∈ inA, μ.real (σ.sets k) * δ k) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (cInv * numericalRadius U + (cInv + 1) * ε) * μ.real A + (cInv + 1) * (ε * μ.real A) := by
        rw [hsum_μEk]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_δ.le (by positivity))
    _ = cInv * numericalRadius U * μ.real A + 2 * (cInv + 1) * μ.real A * ε := by ring
    _ = cInv * numericalRadius U * μ.real A + η := by
        dsimp only [ε]
        have hden : 2 * (cInv + 1) * μ.real A ≠ 0 := by positivity
        rw [mul_div_cancel₀ _ hden]

private theorem finDimPfun_residual
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H) (hd_pos : 0 < Module.finrank ℝ H)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) :
    ‖U - finDimPfun hℱ b U‖ ≤ Real.sqrt (343 / 243) * numericalRadius U := by
  refine l1_opNorm_le_of_indicatorConst (U - finDimPfun hℱ b U)
    (mul_nonneg (Real.sqrt_nonneg _) (numericalRadius_nonneg U)) fun c s hs hμs => ?_
  by_cases hc0 : c = 0
  · simp [hc0, indicatorConstLp_zero_eq]
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  set u : H := ‖c‖⁻¹ • c
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcn), inv_mul_cancel₀ hcn.ne']
  let fsc : Ω →₁[μ] H := MeasureTheory.indicatorConstLp 1 hs hμs.ne c
  have hhas := essDisj_hasSum hℱ fsc
  have hhas_map := hhas.1.map (U - finDimPfun hℱ b U) (U - finDimPfun hℱ b U).continuous
  have hterm_le : ∀ B : ℱ, ‖(U - finDimPfun hℱ b U) (bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 fsc)‖ ≤
      Real.sqrt (343 / 243) * numericalRadius U * ‖bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 fsc‖ := fun B => by
    have hBs_meas : MeasurableSet (B.1 ∩ s) := (hℱ.1.1 B.1 B.2).1.inter hs
    have hBs_fin : μ (B.1 ∩ s) < ∞ := lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_left) (hℱ.1.1 B.1 B.2).2.2
    have hband_eq : bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 fsc =
        ‖c‖ • MeasureTheory.indicatorConstLp 1 hBs_meas hBs_fin.ne u := by
      dsimp only [fsc]
      rw [bandProj_indicatorConst (hℱ.1.1 B.1 B.2).1 hs hμs.ne c, ← indicatorConstLp_smul_eq]
      congr 1; simp [u, smul_smul, mul_inv_cancel₀ hcn.ne']
    rw [hband_eq, map_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hcn]
    have hnorm_u : ‖MeasureTheory.indicatorConstLp (μ := μ) 1 hBs_meas hBs_fin.ne u‖ = μ.real (B.1 ∩ s) := by
      rw [MeasureTheory.norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, hu, one_mul]
      simp [MeasureTheory.measureReal_def]
    rw [hnorm_u]
    have hb := finDimPfun_block_bound hH hd_pos hℱ b U B hBs_meas Set.inter_subset_left hu
    calc ‖c‖ * ‖(U - finDimPfun hℱ b U) (MeasureTheory.indicatorConstLp 1 hBs_meas hBs_fin.ne u)‖
        ≤ ‖c‖ * (Real.sqrt (343 / 243) * numericalRadius U * μ.real (B.1 ∩ s)) :=
          mul_le_mul_of_nonneg_left hb hcn.le
      _ = Real.sqrt (343 / 243) * numericalRadius U * (‖c‖ * μ.real (B.1 ∩ s)) := by ring
  have hsumm_lhs : Summable (fun B : ℱ => ‖(U - finDimPfun hℱ b U) (bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 fsc)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
      (hhas.2.summable.mul_left (Real.sqrt (343 / 243) * numericalRadius U))
  change ‖(U - finDimPfun hℱ b U) fsc‖ ≤ Real.sqrt (343 / 243) * numericalRadius U * ‖fsc‖
  rw [← hhas_map.tsum_eq]
  simp only [Function.comp_apply]
  calc ‖∑' B : ℱ, (U - finDimPfun hℱ b U) (bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 fsc)‖
      ≤ ∑' B : ℱ, ‖(U - finDimPfun hℱ b U) (bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 fsc)‖ :=
          norm_tsum_le_tsum_norm hsumm_lhs
    _ ≤ ∑' B : ℱ, Real.sqrt (343 / 243) * numericalRadius U * ‖bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 fsc‖ :=
          hsumm_lhs.tsum_le_tsum hterm_le (hhas.2.summable.mul_left _)
    _ = Real.sqrt (343 / 243) * numericalRadius U * ∑' B : ℱ, ‖bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 fsc‖ :=
          tsum_mul_left
    _ = Real.sqrt (343 / 243) * numericalRadius U * ‖fsc‖ := by rw [hhas.2.tsum_eq]

private theorem finDimMEntry_add_ae
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U₁ U₂ : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ)
    (i j : Fin (Module.finrank ℝ H)) :
    finDimMEntry hℱ b (U₁ + U₂) B i j =ᵐ[μ.restrict B.1]
      fun t => finDimMEntry hℱ b U₁ B i j t + finDimMEntry hℱ b U₂ B i j t := by
  have hB := (hℱ.1.1 B.1 B.2).1
  letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
  have hm_sum : Measurable (fun t => finDimMEntry hℱ b U₁ B i j t + finDimMEntry hℱ b U₂ B i j t) :=
    (finDimMEntry_meas hℱ b U₁ B i j).add (finDimMEntry_meas hℱ b U₂ B i j)
  have hC_sum : 0 ≤ ‖scalarMatrixEntry (μ := μ) hB U₁ (b i) (b j)‖ + ‖scalarMatrixEntry (μ := μ) hB U₂ (b i) (b j)‖ :=
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hbd_sum : ∀ t, |finDimMEntry hℱ b U₁ B i j t + finDimMEntry hℱ b U₂ B i j t| ≤
      ‖scalarMatrixEntry (μ := μ) hB U₁ (b i) (b j)‖ + ‖scalarMatrixEntry (μ := μ) hB U₂ (b i) (b j)‖ := fun t =>
    (abs_add_le _ _).trans (add_le_add (finDimMEntry_bd hℱ b U₁ B i j t) (finDimMEntry_bd hℱ b U₂ B i j t))
  refine l1_partition_limit_ae_eq (T := scalarMatrixEntry (μ := μ) hB (U₁ + U₂) (b i) (b j))
    (finDimMEntry_meas hℱ b (U₁ + U₂) B i j) hm_sum (norm_nonneg _) hC_sum
    (finDimMEntry_bd hℱ b (U₁ + U₂) B i j) hbd_sum (finDimMEntry_lim hℱ b (U₁ + U₂) B i j) ?_
  intro φ ε hε
  obtain ⟨π₁, hπ₁⟩ := finDimMEntry_lim hℱ b U₁ B i j φ (ε / 2) (half_pos hε)
  obtain ⟨π₂, hπ₂⟩ := finDimMEntry_lim hℱ b U₂ B i j φ (ε / 2) (half_pos hε)
  refine ⟨π₁.refine π₂, fun π href => ?_⟩
  have hsplit : partComp π (scalarMatrixEntry (μ := μ) hB (U₁ + U₂) (b i) (b j)) φ -
      scalarMulL1 (fun t => finDimMEntry hℱ b U₁ B i j t + finDimMEntry hℱ b U₂ B i j t) hm_sum hC_sum hbd_sum φ =
      (partComp π (scalarMatrixEntry (μ := μ) hB U₁ (b i) (b j)) φ -
        scalarMulL1 (finDimMEntry hℱ b U₁ B i j) (finDimMEntry_meas hℱ b U₁ B i j)
          (norm_nonneg _) (finDimMEntry_bd hℱ b U₁ B i j) φ) +
      (partComp π (scalarMatrixEntry (μ := μ) hB U₂ (b i) (b j)) φ -
        scalarMulL1 (finDimMEntry hℱ b U₂ B i j) (finDimMEntry_meas hℱ b U₂ B i j)
          (norm_nonneg _) (finDimMEntry_bd hℱ b U₂ B i j) φ) := by
    rw [scalarMatrixEntry_add, partComp_add]
    have hms : scalarMulL1 (fun t => finDimMEntry hℱ b U₁ B i j t + finDimMEntry hℱ b U₂ B i j t) hm_sum hC_sum hbd_sum φ =
        scalarMulL1 (finDimMEntry hℱ b U₁ B i j) (finDimMEntry_meas hℱ b U₁ B i j)
          (norm_nonneg _) (finDimMEntry_bd hℱ b U₁ B i j) φ +
        scalarMulL1 (finDimMEntry hℱ b U₂ B i j) (finDimMEntry_meas hℱ b U₂ B i j)
          (norm_nonneg _) (finDimMEntry_bd hℱ b U₂ B i j) φ := by
      let M1 := scalarMulL1 (μ := μ.restrict B.1) (finDimMEntry hℱ b U₁ B i j)
        (finDimMEntry_meas hℱ b U₁ B i j) (norm_nonneg _) (finDimMEntry_bd hℱ b U₁ B i j)
      let M2 := scalarMulL1 (μ := μ.restrict B.1) (finDimMEntry hℱ b U₂ B i j)
        (finDimMEntry_meas hℱ b U₂ B i j) (norm_nonneg _) (finDimMEntry_bd hℱ b U₂ B i j)
      change scalarMulL1 (fun t => finDimMEntry hℱ b U₁ B i j t + finDimMEntry hℱ b U₂ B i j t) hm_sum hC_sum hbd_sum φ =
        M1 φ + M2 φ
      rw [MeasureTheory.Lp.ext_iff]
      filter_upwards [scalarMulL1_coeFn _ hm_sum hC_sum hbd_sum φ,
        MeasureTheory.Lp.coeFn_add (M1 φ) (M2 φ),
        scalarMulL1_coeFn _ (finDimMEntry_meas hℱ b U₁ B i j) (norm_nonneg _) (finDimMEntry_bd hℱ b U₁ B i j) φ,
        scalarMulL1_coeFn _ (finDimMEntry_meas hℱ b U₂ B i j) (norm_nonneg _) (finDimMEntry_bd hℱ b U₂ B i j) φ] with t ha hb hc hd
      rw [ha, hb, Pi.add_apply]
      dsimp only [M1, M2]
      rw [hc, hd]; ring
    rw [hms, ContinuousLinearMap.add_apply]; abel
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by
    linarith [hπ₁ π (FinMeasPartition.refines_trans (π₁.refine_left π₂) href),
      hπ₂ π (FinMeasPartition.refines_trans (π₁.refine_right π₂) href)])

private theorem finDimPfun_add (hd_pos : 0 < Module.finrank ℝ H)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (U₁ U₂ : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) :
    finDimPfun hℱ b (U₁ + U₂) = finDimPfun hℱ b U₁ + finDimPfun hℱ b U₂ := by
  refine ContinuousLinearMap.ext fun f => ?_
  have hhas := essDisj_hasSum hℱ f
  have hlhs := hhas.1.map (finDimPfun hℱ b (U₁ + U₂)) (finDimPfun hℱ b (U₁ + U₂)).continuous
  have hrhs := hhas.1.map (finDimPfun hℱ b U₁ + finDimPfun hℱ b U₂)
    (finDimPfun hℱ b U₁ + finDimPfun hℱ b U₂).continuous
  rw [← hlhs.tsum_eq, ← hrhs.tsum_eq]
  refine tsum_congr fun B => ?_
  have hB := (hℱ.1.1 B.1 B.2).1
  have hW_ae : ∀ᵐ t ∂(μ.restrict B.1),
      finDimWfield hℱ b (U₁ + U₂) B t = finDimWfield hℱ b U₁ B t + finDimWfield hℱ b U₂ B t := by
    have hall : ∀ᵐ t ∂(μ.restrict B.1), ∀ i j : Fin (Module.finrank ℝ H),
        finDimMEntry hℱ b (U₁ + U₂) B i j t = finDimMEntry hℱ b U₁ B i j t + finDimMEntry hℱ b U₂ B i j t :=
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
        finDimMEntry_add_ae hℱ b U₁ U₂ B i j
    filter_upwards [hall, finDimMclamp_ae hd_pos hℱ b (U₁ + U₂) B,
      finDimMclamp_ae hd_pos hℱ b U₁ B, finDimMclamp_ae hd_pos hℱ b U₂ B] with t ht hc12 hc1 hc2
    dsimp only [finDimWfield]
    rw [hc12, hc1, hc2]
    have hMsum : finDimMraw hℱ b (U₁ + U₂) B t = finDimMraw hℱ b U₁ B t + finDimMraw hℱ b U₂ B t := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [finDimMraw_apply, ContinuousLinearMap.add_apply, ← Finset.sum_add_distrib, ← add_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [ht i j]; ring
    rw [hMsum]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [skewPart, map_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply]
    module
  have hW_ae' := (MeasureTheory.ae_restrict_iff' hB).mp hW_ae
  have h12 := (localSkewOp_bandProj hℱ (norm_nonneg (U₁ + U₂)) (finDimWfield hℱ b (U₁ + U₂))
    (finDimWfield_skew hℱ b (U₁ + U₂)) (finDimWfield_bd hℱ b (U₁ + U₂)) (finDimWfield_sot hℱ b (U₁ + U₂)) B hB f).1
  have h1 := (localSkewOp_bandProj hℱ (norm_nonneg U₁) (finDimWfield hℱ b U₁)
    (finDimWfield_skew hℱ b U₁) (finDimWfield_bd hℱ b U₁) (finDimWfield_sot hℱ b U₁) B hB f).1
  have h2 := (localSkewOp_bandProj hℱ (norm_nonneg U₂) (finDimWfield hℱ b U₂)
    (finDimWfield_skew hℱ b U₂) (finDimWfield_bd hℱ b U₂) (finDimWfield_sot hℱ b U₂) B hB f).1
  simp only [Function.comp_apply, ContinuousLinearMap.add_apply]
  dsimp only [finDimPfun]
  rw [h12, h1, h2, MeasureTheory.Lp.ext_iff]
  filter_upwards [blockMulOp_coeFn hB (norm_nonneg (U₁ + U₂)) (finDimWfield hℱ b (U₁ + U₂) B)
      (finDimWfield_bd hℱ b (U₁ + U₂) B) (finDimWfield_sot hℱ b (U₁ + U₂) B) f,
    MeasureTheory.Lp.coeFn_add
      (blockMulOp hB (norm_nonneg U₁) (finDimWfield hℱ b U₁ B)
        (finDimWfield_bd hℱ b U₁ B) (finDimWfield_sot hℱ b U₁ B) f)
      (blockMulOp hB (norm_nonneg U₂) (finDimWfield hℱ b U₂ B)
        (finDimWfield_bd hℱ b U₂ B) (finDimWfield_sot hℱ b U₂ B) f),
    blockMulOp_coeFn hB (norm_nonneg U₁) (finDimWfield hℱ b U₁ B)
      (finDimWfield_bd hℱ b U₁ B) (finDimWfield_sot hℱ b U₁ B) f,
    blockMulOp_coeFn hB (norm_nonneg U₂) (finDimWfield hℱ b U₂ B)
      (finDimWfield_bd hℱ b U₂ B) (finDimWfield_sot hℱ b U₂ B) f,
    hW_ae'] with t ha hadd hb hc hw
  rw [ha, hadd, Pi.add_apply, hb, hc]
  by_cases ht : t ∈ B.1
  · simp only [Set.indicator_of_mem ht, hw ht, ContinuousLinearMap.add_apply]
  · simp [ht]

private theorem finDimMEntry_smul_ae
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (r : ℝ) (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ)
    (i j : Fin (Module.finrank ℝ H)) :
    finDimMEntry hℱ b (r • U) B i j =ᵐ[μ.restrict B.1]
      fun t => r * finDimMEntry hℱ b U B i j t := by
  have hB := (hℱ.1.1 B.1 B.2).1
  letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
  have hm_sc : Measurable (fun t => r * finDimMEntry hℱ b U B i j t) :=
    measurable_const.mul (finDimMEntry_meas hℱ b U B i j)
  have hC_sc : 0 ≤ |r| * ‖scalarMatrixEntry (μ := μ) hB U (b i) (b j)‖ :=
    mul_nonneg (abs_nonneg r) (norm_nonneg _)
  have hbd_sc : ∀ t, |r * finDimMEntry hℱ b U B i j t| ≤ |r| * ‖scalarMatrixEntry (μ := μ) hB U (b i) (b j)‖ := fun t => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (finDimMEntry_bd hℱ b U B i j t) (abs_nonneg r)
  refine l1_partition_limit_ae_eq (T := scalarMatrixEntry (μ := μ) hB (r • U) (b i) (b j))
    (finDimMEntry_meas hℱ b (r • U) B i j) hm_sc (norm_nonneg _) hC_sc
    (finDimMEntry_bd hℱ b (r • U) B i j) hbd_sc (finDimMEntry_lim hℱ b (r • U) B i j) ?_
  intro φ ε hε
  obtain ⟨π₀, hπ₀⟩ := finDimMEntry_lim hℱ b U B i j φ (ε / (|r| + 1)) (div_pos hε (by positivity))
  refine ⟨π₀, fun π href => ?_⟩
  have hsplit : partComp π (scalarMatrixEntry (μ := μ) hB (r • U) (b i) (b j)) φ -
      scalarMulL1 (fun t => r * finDimMEntry hℱ b U B i j t) hm_sc hC_sc hbd_sc φ =
      r • (partComp π (scalarMatrixEntry (μ := μ) hB U (b i) (b j)) φ -
        scalarMulL1 (finDimMEntry hℱ b U B i j) (finDimMEntry_meas hℱ b U B i j)
          (norm_nonneg _) (finDimMEntry_bd hℱ b U B i j) φ) := by
    rw [scalarMatrixEntry_smul, partComp_smul, ContinuousLinearMap.smul_apply, smul_sub]
    congr 1
    rw [MeasureTheory.Lp.ext_iff]
    filter_upwards [scalarMulL1_coeFn _ hm_sc hC_sc hbd_sc φ,
      MeasureTheory.Lp.coeFn_smul r (scalarMulL1 (finDimMEntry hℱ b U B i j)
        (finDimMEntry_meas hℱ b U B i j) (norm_nonneg _) (finDimMEntry_bd hℱ b U B i j) φ),
      scalarMulL1_coeFn _ (finDimMEntry_meas hℱ b U B i j) (norm_nonneg _) (finDimMEntry_bd hℱ b U B i j) φ] with t ha hb hc
    rw [ha, hb, Pi.smul_apply, smul_eq_mul, hc]; ring
  rw [hsplit, norm_smul, Real.norm_eq_abs]
  calc |r| * ‖partComp π (scalarMatrixEntry (μ := μ) hB U (b i) (b j)) φ -
        scalarMulL1 (finDimMEntry hℱ b U B i j) (finDimMEntry_meas hℱ b U B i j)
          (norm_nonneg _) (finDimMEntry_bd hℱ b U B i j) φ‖
      ≤ (|r| + 1) * ‖partComp π (scalarMatrixEntry (μ := μ) hB U (b i) (b j)) φ -
        scalarMulL1 (finDimMEntry hℱ b U B i j) (finDimMEntry_meas hℱ b U B i j)
          (norm_nonneg _) (finDimMEntry_bd hℱ b U B i j) φ‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (|r| + 1) * (ε / (|r| + 1)) := mul_lt_mul_of_pos_left (hπ₀ π href) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private theorem finDimPfun_smul (hd_pos : 0 < Module.finrank ℝ H)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H)
    (r : ℝ) (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) :
    finDimPfun hℱ b (r • U) = r • finDimPfun hℱ b U := by
  refine ContinuousLinearMap.ext fun f => ?_
  have hhas := essDisj_hasSum hℱ f
  have hlhs := hhas.1.map (finDimPfun hℱ b (r • U)) (finDimPfun hℱ b (r • U)).continuous
  have hrhs := hhas.1.map (r • finDimPfun hℱ b U) (r • finDimPfun hℱ b U).continuous
  rw [← hlhs.tsum_eq, ← hrhs.tsum_eq]
  refine tsum_congr fun B => ?_
  have hB := (hℱ.1.1 B.1 B.2).1
  have hW_ae : ∀ᵐ t ∂(μ.restrict B.1), finDimWfield hℱ b (r • U) B t = r • finDimWfield hℱ b U B t := by
    have hall : ∀ᵐ t ∂(μ.restrict B.1), ∀ i j : Fin (Module.finrank ℝ H),
        finDimMEntry hℱ b (r • U) B i j t = r * finDimMEntry hℱ b U B i j t :=
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
        finDimMEntry_smul_ae hℱ b r U B i j
    filter_upwards [hall, finDimMclamp_ae hd_pos hℱ b (r • U) B, finDimMclamp_ae hd_pos hℱ b U B] with t ht hcr hc1
    dsimp only [finDimWfield]
    rw [hcr, hc1]
    have hMsc : finDimMraw hℱ b (r • U) B t = r • finDimMraw hℱ b U B t := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [finDimMraw_apply, ContinuousLinearMap.smul_apply, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [ht i j]; ring
    rw [hMsc]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [skewPart, map_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply]
    module
  have hW_ae' := (MeasureTheory.ae_restrict_iff' hB).mp hW_ae
  have hr := (localSkewOp_bandProj hℱ (norm_nonneg (r • U)) (finDimWfield hℱ b (r • U))
    (finDimWfield_skew hℱ b (r • U)) (finDimWfield_bd hℱ b (r • U)) (finDimWfield_sot hℱ b (r • U)) B hB f).1
  have h1 := (localSkewOp_bandProj hℱ (norm_nonneg U) (finDimWfield hℱ b U)
    (finDimWfield_skew hℱ b U) (finDimWfield_bd hℱ b U) (finDimWfield_sot hℱ b U) B hB f).1
  simp only [Function.comp_apply, ContinuousLinearMap.smul_apply]
  dsimp only [finDimPfun]
  rw [hr, h1, MeasureTheory.Lp.ext_iff]
  filter_upwards [blockMulOp_coeFn hB (norm_nonneg (r • U)) (finDimWfield hℱ b (r • U) B)
      (finDimWfield_bd hℱ b (r • U) B) (finDimWfield_sot hℱ b (r • U) B) f,
    MeasureTheory.Lp.coeFn_smul r
      (blockMulOp hB (norm_nonneg U) (finDimWfield hℱ b U B)
        (finDimWfield_bd hℱ b U B) (finDimWfield_sot hℱ b U B) f),
    blockMulOp_coeFn hB (norm_nonneg U) (finDimWfield hℱ b U B)
      (finDimWfield_bd hℱ b U B) (finDimWfield_sot hℱ b U B) f,
    hW_ae'] with t ha hsm hb hw
  rw [ha, hsm, Pi.smul_apply, hb]
  by_cases ht : t ∈ B.1
  · simp only [Set.indicator_of_mem ht, hw ht, ContinuousLinearMap.smul_apply]
  · simp [ht]

end FinDimProjection

/-- Given a finite-dimensional real Hilbert space `H` (`2 ≤ rank H`) and a maximal pairwise
essentially disjoint family `ℱ`, constructs the block matrix multipliers `M_B` from the scalar
partition-compression limits of `U` and proves the sharp residual estimate `‖U - M_W‖ ≤ √(343/243) * v(U)`. -/
theorem l1_finDim_projection_on_family [FiniteDimensional ℝ H]
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H) :
    ∃ (P : ((Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) →L[ℝ] ((Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H))),
      (∀ U, ‖P U‖ ≤ ‖U‖) ∧
      (∀ U, IsLocalSkewMultiplier μ ℱ (P U)) ∧
      (∀ U, numericalRadius (P U) = 0) ∧
      (∀ U, P (P U) = P U) ∧
      (∀ U, ‖U - P U‖ ≤ Real.sqrt (343 / 243) * numericalRadius U) ∧
      ∀ (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ),
        letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
          MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
        ∃ (M : Ω → (H →L[ℝ] H)), MeasureTheory.StronglyMeasurable M ∧ (∀ t, ‖M t‖ ≤ ‖U‖) ∧
          (∀ (f : Ω →₁[μ] H), (bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 (P U f) : Ω → H) =ᵐ[μ]
            B.1.indicator (fun t => skewPart (M t) (f t))) ∧
          ∀ (i j : Fin (Module.finrank ℝ H)) (m : Ω → ℝ) (hm : Measurable m)
            {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ t, |m t| ≤ C),
            (∀ (φ : Ω →₁[μ.restrict B.1] ℝ) (ε : ℝ), 0 < ε →
              ∃ π₀ : FinMeasPartition Ω, ∀ π, π₀.Refines π →
                ‖partComp π (scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 U (b i) (b j)) φ -
                  scalarMulL1 m hm hC hbd φ‖ < ε) →
            (fun t => inner ℝ (b i) (M t (b j))) =ᵐ[μ.restrict B.1] m := by
  have hd_pos : 0 < Module.finrank ℝ H := by
    have h2 : (2 : ℕ) ≤ Module.finrank ℝ H := by
      have hcard : ((2 : ℕ) : Cardinal) ≤ ((Module.finrank ℝ H : ℕ) : Cardinal) := by
        rw [Nat.cast_ofNat, Module.finrank_eq_rank]
        exact hH
      exact Nat.cast_le.mp hcard
    omega
  letI : NormedAddCommGroup ((Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) := inferInstance
  letI : NormedSpace ℝ ((Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) := inferInstance
  let P : ((Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) →L[ℝ] ((Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) :=
    LinearMap.mkContinuous
      { toFun := finDimPfun hℱ b
        map_add' := finDimPfun_add hd_pos hℱ b
        map_smul' := finDimPfun_smul hd_pos hℱ b }
      1
      (fun U => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
        exact localSkewOp_norm_le hℱ (norm_nonneg U) (finDimWfield hℱ b U)
          (finDimWfield_skew hℱ b U) (finDimWfield_bd hℱ b U) (finDimWfield_sot hℱ b U))
  refine ⟨P, fun U => by
      change ‖finDimPfun hℱ b U‖ ≤ ‖U‖
      exact localSkewOp_norm_le hℱ (norm_nonneg U) (finDimWfield hℱ b U)
        (finDimWfield_skew hℱ b U) (finDimWfield_bd hℱ b U) (finDimWfield_sot hℱ b U),
    fun U => localSkewOp_isLocalSkew hℱ (norm_nonneg U) (finDimWfield hℱ b U)
      (finDimWfield_skew hℱ b U) (finDimWfield_bd hℱ b U) (finDimWfield_sot hℱ b U),
    fun U => numericalRadius_localSkewOp_eq_zero hℱ (norm_nonneg U) (finDimWfield hℱ b U)
      (finDimWfield_skew hℱ b U) (finDimWfield_bd hℱ b U) (finDimWfield_sot hℱ b U),
    fun U => ?_, fun U => finDimPfun_residual hH hd_pos hℱ b U, fun U B => ?_⟩
  · have h0 : ‖P U - P (P U)‖ ≤ 0 := by
      have h1 : ‖P U - P (P U)‖ ≤ Real.sqrt (343 / 243) * numericalRadius (P U) :=
        finDimPfun_residual hH hd_pos hℱ b (P U)
      have hPv : numericalRadius (P U) = 0 :=
        numericalRadius_localSkewOp_eq_zero hℱ (norm_nonneg U) (finDimWfield hℱ b U)
          (finDimWfield_skew hℱ b U) (finDimWfield_bd hℱ b U) (finDimWfield_sot hℱ b U)
      rw [hPv, mul_zero] at h1
      exact h1
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))).symm
  · refine ⟨finDimMclamp hℱ b U B, finDimMclamp_sm hℱ b U B, finDimMclamp_bd hℱ b U B,
      fun f => ?_, fun i j m hm C hC hbd hlim => ?_⟩
    · change (bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 (finDimPfun hℱ b U f) : Ω → H) =ᵐ[μ] _
      dsimp only [finDimPfun]
      rw [(localSkewOp_bandProj hℱ (norm_nonneg U) (finDimWfield hℱ b U)
        (finDimWfield_skew hℱ b U) (finDimWfield_bd hℱ b U) (finDimWfield_sot hℱ b U)
        B (hℱ.1.1 B.1 B.2).1 f).2]
      exact blockMulOp_coeFn (hℱ.1.1 B.1 B.2).1 (norm_nonneg U) (finDimWfield hℱ b U B)
        (finDimWfield_bd hℱ b U B) (finDimWfield_sot hℱ b U B) f
    · letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
        MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
      have hmeq : finDimMEntry hℱ b U B i j =ᵐ[μ.restrict B.1] m :=
        l1_partition_limit_ae_eq (finDimMEntry_meas hℱ b U B i j) hm (norm_nonneg _) hC
          (finDimMEntry_bd hℱ b U B i j) hbd (finDimMEntry_lim hℱ b U B i j) hlim
      filter_upwards [finDimMclamp_ae hd_pos hℱ b U B, hmeq] with t hc hme
      rw [hc, finDimMraw_inner hℱ b U B t i j, hme]

end Theorem43

end SecondNumericalIndexHilbertFunctionSpaces
