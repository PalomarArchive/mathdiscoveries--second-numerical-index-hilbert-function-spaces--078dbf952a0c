/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexHilbertFunctionSpaces.L1Theorem
public import SecondNumericalIndexHilbertFunctionSpaces.TopologicalDichotomy
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Order.Zorn
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Theorem Package 4 (Part 3): Exact Second Numerical Index of `StrongDual ℝ C(K, H)` and Dual Separation (`CL-05`)

Proves unconditionally in pure-kernel Lean 4 for every compact Hausdorff space `K` with `|K| ≥ 2`
(`Nontrivial K`) and every finite-dimensional real Hilbert space `H` with `2 ≤ Module.rank ℝ H`:
- **Theorem 4.5 (`cl05_dual_CKH_isometry`, `cl05_dual_CKH_exact_index`)**:
  there exists a positive measure space `(Ω, μ)` with `2 ≤ Module.rank ℝ (Ω →₁[μ] ℝ)` and a
  linear isometric equivalence `StrongDual ℝ C(K, H) ≃ₗᵢ[ℝ] L₁(μ, H)`, and hence
  `n'(StrongDual ℝ C(K, H)) = √(243/343)` (the tuple vector-measure identification `M(K, H)` is
  written-only; see `BARRIERS.md`). The proof builds a disjoint-sum positive measure witness `(Ω_disj, μ_disj)` by selecting a maximal mutually
  singular family of regular probability measures via Zorn's lemma and summing its component
  measures, then uses `ContinuousMap.toLp_denseRange` plus radial retraction onto the unit ball of
  `H` to establish the norm identity for the isometry (avoiding Lusin's theorem).
- **Corollary 4.6 (`cl05_strict_dual_separation_gDelta`, `cl05_strict_dual_separation_retraction`,
  `cl05_unit_interval_complex_separation`)**: for every compact Hausdorff `K` with a non-isolated
  `G_δ` point or satisfying `CL-03(1)` (explicitly excluding `βℕ` where `n'(C(βℕ, H)) = √(243/343)`),
  `n'(C(K, H)*) = √(243/343) > 1/2 = n'(C(K, H))` with strict separation `c - 1/2 > 3416 / 10000`.
-/

@[expose] public section

open scoped MeasureTheory ENNReal NNReal CompactlySupported

namespace SecondNumericalIndexHilbertFunctionSpaces

section MeasuresDual

variable {K H : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### Scalar Jordan Decomposition on `C(K, ℝ)*` and Regular Riesz Measures -/

private def toCc (f : C(K, ℝ)) : C_c(K, ℝ) :=
  ⟨f, HasCompactSupport.of_compactSpace f⟩

private def posDualToPosMap (Λ : StrongDual ℝ C(K, ℝ))
    (hpos : ∀ f : C(K, ℝ), (∀ t, 0 ≤ f t) → 0 ≤ Λ f) : C_c(K, ℝ) →ₚ[ℝ] ℝ where
  toFun g := Λ g.toContinuousMap
  map_add' g₁ g₂ := by
    have h : (g₁ + g₂).toContinuousMap = g₁.toContinuousMap + g₂.toContinuousMap := rfl
    rw [h, map_add]
  map_smul' c g := by
    have h : (c • g).toContinuousMap = c • g.toContinuousMap := rfl
    rw [h, map_smul]; rfl
  monotone' g₁ g₂ hle := by
    have hnn : ∀ t, 0 ≤ (g₂.toContinuousMap - g₁.toContinuousMap) t := fun t => sub_nonneg.mpr (hle t)
    have h1 := hpos (g₂.toContinuousMap - g₁.toContinuousMap) hnn
    rw [map_sub] at h1; linarith

/-- Jordan decomposition `Λ = Λ⁺ - Λ⁻` for a bounded linear functional `Λ ∈ StrongDual ℝ C(K, ℝ)`. -/
private theorem scalar_dual_pos_decomp (Λ : StrongDual ℝ C(K, ℝ)) :
    ∃ Λp Λn : StrongDual ℝ C(K, ℝ),
      Λ = Λp - Λn ∧
      (∀ f : C(K, ℝ), (∀ t, 0 ≤ f t) → 0 ≤ Λp f) ∧
      (∀ f : C(K, ℝ), (∀ t, 0 ≤ f t) → 0 ≤ Λn f) := by
  let S : C(K, ℝ) → Set ℝ := fun f => {a : ℝ | ∃ g : C(K, ℝ), (∀ t, 0 ≤ g t ∧ g t ≤ f t) ∧ a = Λ g}
  have hSne : ∀ f : C(K, ℝ), (∀ t, 0 ≤ f t) → (S f).Nonempty := fun f hf =>
    ⟨0, 0, fun t => ⟨le_rfl, hf t⟩, (map_zero Λ).symm⟩
  have hSbdd : ∀ f : C(K, ℝ), (∀ t, 0 ≤ f t) → BddAbove (S f) := fun f hf => by
    refine ⟨‖Λ‖ * ‖f‖, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    have hg_le : ‖g‖ ≤ ‖f‖ := by
      rw [ContinuousMap.norm_le _ (norm_nonneg f)]
      intro t
      rw [Real.norm_eq_abs, abs_of_nonneg (hg t).1]
      exact (hg t).2.trans ((le_abs_self (f t)).trans (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f t))
    exact (le_abs_self (Λ g)).trans (by rw [← Real.norm_eq_abs]; exact (Λ.le_opNorm g).trans (mul_le_mul_of_nonneg_left hg_le (norm_nonneg Λ)))
  let Lp : C(K, ℝ) → ℝ := fun f => sSup (S f)
  have hLp_nn : ∀ f, (∀ t, 0 ≤ f t) → 0 ≤ Lp f := fun f hf =>
    le_csSup (hSbdd f hf) ⟨0, fun t => ⟨le_rfl, hf t⟩, (map_zero Λ).symm⟩
  have hLp_le : ∀ f, (∀ t, 0 ≤ f t) → Lp f ≤ ‖Λ‖ * ‖f‖ := fun f hf =>
    csSup_le (hSne f hf) (by
      rintro _ ⟨g, hg, rfl⟩
      have hg_le : ‖g‖ ≤ ‖f‖ := by
        rw [ContinuousMap.norm_le _ (norm_nonneg f)]
        intro t
        rw [Real.norm_eq_abs, abs_of_nonneg (hg t).1]
        exact (hg t).2.trans ((le_abs_self (f t)).trans (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f t))
      exact (le_abs_self (Λ g)).trans (by rw [← Real.norm_eq_abs]; exact (Λ.le_opNorm g).trans (mul_le_mul_of_nonneg_left hg_le (norm_nonneg Λ))))
  have hLp_ge : ∀ f, (∀ t, 0 ≤ f t) → Λ f ≤ Lp f := fun f hf =>
    le_csSup (hSbdd f hf) ⟨f, fun t => ⟨hf t, le_rfl⟩, rfl⟩
  have hLp_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ f, (∀ t, 0 ≤ f t) → Lp (c • f) = c * Lp f := by
    intro c hc f hf
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · rw [zero_smul, zero_mul]
      refine le_antisymm ?_ (hLp_nn 0 fun _ => le_rfl)
      have := hLp_le 0 (fun _ => le_rfl); simpa using this
    · have hcf : ∀ t, 0 ≤ (c • f) t := fun t => mul_nonneg hc (hf t)
      refine le_antisymm ?_ ?_
      · refine csSup_le (hSne (c • f) hcf) ?_
        rintro _ ⟨g, hg, rfl⟩
        have hg' : c⁻¹ • g ∈ {h : C(K, ℝ) | ∀ t, 0 ≤ h t ∧ h t ≤ f t} := fun t => by
          change 0 ≤ c⁻¹ * g t ∧ c⁻¹ * g t ≤ f t
          exact ⟨mul_nonneg (inv_nonneg.mpr hc) (hg t).1, (inv_mul_le_iff₀ hcpos).mpr (hg t).2⟩
        have h1 : Λ (c⁻¹ • g) ≤ Lp f := le_csSup (hSbdd f hf) ⟨c⁻¹ • g, hg', rfl⟩
        rw [map_smul, smul_eq_mul] at h1
        exact (inv_mul_le_iff₀ hcpos).mp h1
      · rw [← le_div_iff₀' hcpos]
        refine csSup_le (hSne f hf) ?_
        rintro _ ⟨g, hg, rfl⟩
        have hcg : Λ (c • g) ≤ Lp (c • f) := le_csSup (hSbdd (c • f) hcf)
          ⟨c • g, fun t => ⟨mul_nonneg hc (hg t).1, mul_le_mul_of_nonneg_left (hg t).2 hc⟩, rfl⟩
        rw [map_smul, smul_eq_mul] at hcg
        exact (le_div_iff₀' hcpos).mpr hcg
  have hLp_add : ∀ f₁ f₂, (∀ t, 0 ≤ f₁ t) → (∀ t, 0 ≤ f₂ t) → Lp (f₁ + f₂) = Lp f₁ + Lp f₂ := by
    intro f₁ f₂ hf₁ hf₂
    have hf12 : ∀ t, 0 ≤ (f₁ + f₂) t := fun t => add_nonneg (hf₁ t) (hf₂ t)
    refine le_antisymm ?_ ?_
    · refine csSup_le (hSne (f₁ + f₂) hf12) ?_
      rintro _ ⟨g, hg, rfl⟩
      let g₁ : C(K, ℝ) := ⟨fun t => min (g t) (f₁ t), g.continuous.min f₁.continuous⟩
      let g₂ : C(K, ℝ) := g - g₁
      have hg₁ : ∀ t, 0 ≤ g₁ t ∧ g₁ t ≤ f₁ t := fun t => ⟨le_min (hg t).1 (hf₁ t), min_le_right _ _⟩
      have hg₂ : ∀ t, 0 ≤ g₂ t ∧ g₂ t ≤ f₂ t := fun t => by
        change 0 ≤ g t - min (g t) (f₁ t) ∧ g t - min (g t) (f₁ t) ≤ f₂ t
        have h1 : min (g t) (f₁ t) ≤ g t := min_le_left _ _
        have h2 : g t ≤ f₁ t + f₂ t := (hg t).2
        rcases min_cases (g t) (f₁ t) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
        · exact ⟨by linarith, by linarith [hf₂ t]⟩
        · exact ⟨by linarith, by linarith⟩
      have hsum : g = g₁ + g₂ := by ext t; simp [g₂]
      rw [hsum, map_add]
      exact add_le_add (le_csSup (hSbdd f₁ hf₁) ⟨g₁, hg₁, rfl⟩) (le_csSup (hSbdd f₂ hf₂) ⟨g₂, hg₂, rfl⟩)
    · have h1 : ∀ a ∈ S f₁, ∀ b ∈ S f₂, a + b ≤ Lp (f₁ + f₂) := by
        rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
        rw [← map_add]
        exact le_csSup (hSbdd (f₁ + f₂) hf12) ⟨g₁ + g₂, fun t => ⟨add_nonneg (hg₁ t).1 (hg₂ t).1, add_le_add (hg₁ t).2 (hg₂ t).2⟩, rfl⟩
      have h2 : ∀ a ∈ S f₁, Lp f₂ ≤ Lp (f₁ + f₂) - a := fun a ha =>
        csSup_le (hSne f₂ hf₂) fun b hb => by linarith [h1 a ha b hb]
      have h3 : Lp f₁ ≤ Lp (f₁ + f₂) - Lp f₂ :=
        csSup_le (hSne f₁ hf₁) fun a ha => by linarith [h2 a ha]
      linarith
  let posPart : C(K, ℝ) → C(K, ℝ) := fun f => ⟨fun t => max (f t) 0, f.continuous.max continuous_const⟩
  let negPart : C(K, ℝ) → C(K, ℝ) := fun f => ⟨fun t => max (-f t) 0, f.continuous.neg.max continuous_const⟩
  have hpos_nn : ∀ f t, 0 ≤ posPart f t := fun _ _ => le_max_right _ _
  have hneg_nn : ∀ f t, 0 ≤ negPart f t := fun _ _ => le_max_right _ _
  have hsplit : ∀ f, posPart f - negPart f = f := fun f => by
    ext t; change max (f t) 0 - max (-f t) 0 = f t
    by_cases h : 0 ≤ f t
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
  let ΛpFun : C(K, ℝ) → ℝ := fun f => Lp (posPart f) - Lp (negPart f)
  have hΛp_pos : ∀ f, (∀ t, 0 ≤ f t) → ΛpFun f = Lp f := fun f hf => by
    have hp : posPart f = f := by ext t; exact max_eq_left (hf t)
    have hn : negPart f = 0 := by ext t; exact max_eq_right (by linarith [hf t])
    have h0 : Lp 0 = 0 := le_antisymm (by simpa using hLp_le 0 fun _ => le_rfl) (hLp_nn 0 fun _ => le_rfl)
    dsimp only [ΛpFun]; rw [hp, hn, h0, sub_zero]
  have hΛp_add : ∀ f₁ f₂, ΛpFun (f₁ + f₂) = ΛpFun f₁ + ΛpFun f₂ := fun f₁ f₂ => by
    have hid : posPart (f₁ + f₂) + (negPart f₁ + negPart f₂) = (posPart f₁ + posPart f₂) + negPart (f₁ + f₂) := by
      have hsub : posPart (f₁ + f₂) - negPart (f₁ + f₂) = (posPart f₁ + posPart f₂) - (negPart f₁ + negPart f₂) := by
        rw [hsplit, add_sub_add_comm, hsplit, hsplit]
      exact sub_eq_sub_iff_add_eq_add.mp hsub
    have h1 := hLp_add (posPart (f₁ + f₂)) (negPart f₁ + negPart f₂) (hpos_nn _) (fun t => add_nonneg (hneg_nn _ t) (hneg_nn _ t))
    rw [hLp_add _ _ (hneg_nn _) (hneg_nn _)] at h1
    have h2 := hLp_add (posPart f₁ + posPart f₂) (negPart (f₁ + f₂)) (fun t => add_nonneg (hpos_nn _ t) (hpos_nn _ t)) (hneg_nn _)
    rw [hLp_add _ _ (hpos_nn _) (hpos_nn _)] at h2
    rw [hid] at h1
    dsimp only [ΛpFun]; linarith
  have hΛp_smul : ∀ (c : ℝ) f, ΛpFun (c • f) = c * ΛpFun f := fun c f => by
    by_cases hc : 0 ≤ c
    · have hp : posPart (c • f) = c • posPart f := by
        ext t; change max (c * f t) 0 = c * max (f t) 0
        rw [mul_max_of_nonneg _ _ hc, mul_zero]
      have hn : negPart (c • f) = c • negPart f := by
        ext t; change max (-(c * f t)) 0 = c * max (-f t) 0
        rw [show -(c * f t) = c * (-f t) by ring, mul_max_of_nonneg _ _ hc, mul_zero]
      dsimp only [ΛpFun]; rw [hp, hn, hLp_smul hc _ (hpos_nn f), hLp_smul hc _ (hneg_nn f)]; ring
    · have hcn : 0 ≤ -c := by linarith
      have hp : posPart (c • f) = (-c) • negPart f := by
        ext t; change max (c * f t) 0 = (-c) * max (-f t) 0
        rw [mul_max_of_nonneg _ _ hcn, mul_zero]; congr 1; ring
      have hn : negPart (c • f) = (-c) • posPart f := by
        ext t; change max (-(c * f t)) 0 = (-c) * max (f t) 0
        rw [mul_max_of_nonneg _ _ hcn, mul_zero]; congr 1; ring
      dsimp only [ΛpFun]; rw [hp, hn, hLp_smul hcn _ (hneg_nn f), hLp_smul hcn _ (hpos_nn f)]; ring
  let Λp : StrongDual ℝ C(K, ℝ) :=
    LinearMap.mkContinuous
      { toFun := ΛpFun
        map_add' := hΛp_add
        map_smul' := hΛp_smul }
      (2 * ‖Λ‖)
      (fun f => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        dsimp only [ΛpFun]
        have hp_le : ‖posPart f‖ ≤ ‖f‖ := by
          rw [ContinuousMap.norm_le _ (norm_nonneg f)]; intro t
          change |max (f t) 0| ≤ ‖f‖
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le ((le_abs_self (f t)).trans (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f t)) (norm_nonneg f)
        have hn_le : ‖negPart f‖ ≤ ‖f‖ := by
          rw [ContinuousMap.norm_le _ (norm_nonneg f)]; intro t
          change |max (-f t) 0| ≤ ‖f‖
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le ((neg_le_abs (f t)).trans (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f t)) (norm_nonneg f)
        rw [Real.norm_eq_abs]
        have h1 : 0 ≤ Lp (posPart f) := hLp_nn _ (hpos_nn f)
        have h2 : 0 ≤ Lp (negPart f) := hLp_nn _ (hneg_nn f)
        have h3 : Lp (posPart f) ≤ ‖Λ‖ * ‖f‖ := (hLp_le _ (hpos_nn f)).trans (mul_le_mul_of_nonneg_left hp_le (norm_nonneg Λ))
        have h4 : Lp (negPart f) ≤ ‖Λ‖ * ‖f‖ := (hLp_le _ (hneg_nn f)).trans (mul_le_mul_of_nonneg_left hn_le (norm_nonneg Λ))
        rw [abs_le]; constructor <;> linarith)
  let Λn : StrongDual ℝ C(K, ℝ) := Λp - Λ
  refine ⟨Λp, Λn, by ext f; simp [Λn], fun f hf => ?_, fun f hf => ?_⟩
  · change 0 ≤ ΛpFun f; rw [hΛp_pos f hf]; exact hLp_nn f hf
  · change 0 ≤ ΛpFun f - Λ f; rw [hΛp_pos f hf]; linarith [hLp_ge f hf]

/-! ### Regularity Helpers and Radial-Retraction Norm Equality (No Lusin Needed) -/

private theorem regular_add [MeasurableSpace K] [BorelSpace K]
    (μ₁ μ₂ : MeasureTheory.Measure K) [μ₁.Regular] [μ₂.Regular] :
    (μ₁ + μ₂).Regular := by
  haveI : MeasureTheory.IsFiniteMeasureOnCompacts (μ₁ + μ₂) :=
    ⟨fun s hs => by
      rw [MeasureTheory.Measure.add_apply]
      exact ENNReal.add_lt_top.mpr ⟨hs.measure_lt_top, hs.measure_lt_top⟩⟩
  haveI : (μ₁ + μ₂).OuterRegular := ⟨fun A hA r hr => by
    rw [MeasureTheory.Measure.add_apply] at hr
    have h1fin : μ₁ A < ∞ := lt_of_le_of_lt (MeasureTheory.measure_mono (Set.subset_univ A)) isCompact_univ.measure_lt_top
    have h2fin : μ₂ A < ∞ := lt_of_le_of_lt (MeasureTheory.measure_mono (Set.subset_univ A)) isCompact_univ.measure_lt_top
    obtain ⟨δ, hδpos, hδlt⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ μ₁ A + μ₂ A + δ + δ < r := by
      have hsub : 0 < r - (μ₁ A + μ₂ A) := tsub_pos_of_lt hr
      by_cases hrtop : r = ∞
      · refine ⟨1, zero_lt_one, ?_⟩
        rw [hrtop]; exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨h1fin, h2fin⟩, ENNReal.one_lt_top⟩, ENNReal.one_lt_top⟩
      · let d := (r - (μ₁ A + μ₂ A)) / 3
        have hdpos : 0 < d := ENNReal.div_pos hsub.ne' (by norm_num)
        refine ⟨d, hdpos, ?_⟩
        have hd3 : d + d < r - (μ₁ A + μ₂ A) := by
          have hfin : r - (μ₁ A + μ₂ A) ≠ ∞ := ne_top_of_le_ne_top hrtop tsub_le_self
          rw [← ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top hfin (by norm_num), ENNReal.div_ne_top hfin (by norm_num)⟩) hfin,
            ENNReal.toReal_add (ENNReal.div_ne_top hfin (by norm_num)) (ENNReal.div_ne_top hfin (by norm_num))]
          rw [ENNReal.toReal_div, ENNReal.toReal_ofNat]
          have hposR : 0 < (r - (μ₁ A + μ₂ A)).toReal := ENNReal.toReal_pos hsub.ne' hfin
          linarith
        have hlt : μ₁ A + μ₂ A + (d + d) < μ₁ A + μ₂ A + (r - (μ₁ A + μ₂ A)) :=
          ENNReal.add_lt_add_left (ENNReal.add_ne_top.mpr ⟨h1fin.ne, h2fin.ne⟩) hd3
        rwa [add_tsub_cancel_of_le hr.le, ← add_assoc] at hlt
    obtain ⟨U₁, hAU₁, hU₁o, hU₁lt⟩ := MeasureTheory.Measure.OuterRegular.outerRegular (μ := μ₁) hA (μ₁ A + δ)
      (ENNReal.lt_add_right h1fin.ne hδpos.ne')
    obtain ⟨U₂, hAU₂, hU₂o, hU₂lt⟩ := MeasureTheory.Measure.OuterRegular.outerRegular (μ := μ₂) hA (μ₂ A + δ)
      (ENNReal.lt_add_right h2fin.ne hδpos.ne')
    refine ⟨U₁ ∩ U₂, Set.subset_inter hAU₁ hAU₂, hU₁o.inter hU₂o, ?_⟩
    rw [MeasureTheory.Measure.add_apply]
    calc μ₁ (U₁ ∩ U₂) + μ₂ (U₁ ∩ U₂) ≤ μ₁ U₁ + μ₂ U₂ :=
          add_le_add (MeasureTheory.measure_mono Set.inter_subset_left) (MeasureTheory.measure_mono Set.inter_subset_right)
      _ ≤ (μ₁ A + δ) + (μ₂ A + δ) := add_le_add hU₁lt.le hU₂lt.le
      _ = μ₁ A + μ₂ A + δ + δ := by abel
      _ < r := hδlt⟩
  exact ⟨fun U hU r hr => by
    rw [MeasureTheory.Measure.add_apply] at hr
    have h1fin : μ₁ U < ∞ := lt_of_le_of_lt (MeasureTheory.measure_mono (Set.subset_univ U)) isCompact_univ.measure_lt_top
    have h2fin : μ₂ U < ∞ := lt_of_le_of_lt (MeasureTheory.measure_mono (Set.subset_univ U)) isCompact_univ.measure_lt_top
    have hrfin : r ≠ ∞ := (lt_of_lt_of_le hr (ENNReal.add_lt_top.mpr ⟨h1fin, h2fin⟩).le).ne
    have hgap : 0 < (μ₁ U + μ₂ U - r).toReal :=
      ENNReal.toReal_pos (tsub_pos_of_lt hr).ne' (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h1fin.ne, h2fin.ne⟩) tsub_le_self)
    let δ : ℝ≥0∞ := ENNReal.ofReal ((μ₁ U + μ₂ U - r).toReal / 3)
    have hδpos : 0 < δ := ENNReal.ofReal_pos.mpr (by linarith)
    have h1 : ∃ C₁ ⊆ U, IsCompact C₁ ∧ μ₁ U ≤ μ₁ C₁ + δ := by
      by_cases hle : μ₁ U ≤ δ
      · exact ⟨∅, Set.empty_subset U, isCompact_empty, hle.trans (le_add_self)⟩
      · have hlt : μ₁ U - δ < μ₁ U := ENNReal.sub_lt_self h1fin.ne (lt_of_le_of_lt zero_le (lt_of_not_ge hle)).ne' hδpos.ne'
        obtain ⟨C₁, hC₁U, hC₁c, hC₁gt⟩ := MeasureTheory.Measure.Regular.innerRegular (μ := μ₁) hU (μ₁ U - δ) hlt
        refine ⟨C₁, hC₁U, hC₁c, ?_⟩
        exact le_trans (le_tsub_add : μ₁ U ≤ μ₁ U - δ + δ) (add_le_add hC₁gt.le le_rfl)
    have h2 : ∃ C₂ ⊆ U, IsCompact C₂ ∧ μ₂ U ≤ μ₂ C₂ + δ := by
      by_cases hle : μ₂ U ≤ δ
      · exact ⟨∅, Set.empty_subset U, isCompact_empty, hle.trans (le_add_self)⟩
      · have hlt : μ₂ U - δ < μ₂ U := ENNReal.sub_lt_self h2fin.ne (lt_of_le_of_lt zero_le (lt_of_not_ge hle)).ne' hδpos.ne'
        obtain ⟨C₂, hC₂U, hC₂c, hC₂gt⟩ := MeasureTheory.Measure.Regular.innerRegular (μ := μ₂) hU (μ₂ U - δ) hlt
        refine ⟨C₂, hC₂U, hC₂c, ?_⟩
        exact le_trans (le_tsub_add : μ₂ U ≤ μ₂ U - δ + δ) (add_le_add hC₂gt.le le_rfl)
    obtain ⟨C₁, hC₁U, hC₁c, hC₁le⟩ := h1
    obtain ⟨C₂, hC₂U, hC₂c, hC₂le⟩ := h2
    refine ⟨C₁ ∪ C₂, Set.union_subset hC₁U hC₂U, hC₁c.union hC₂c, ?_⟩
    have hsum_le : μ₁ U + μ₂ U ≤ (μ₁ + μ₂) (C₁ ∪ C₂) + (δ + δ) := by
      rw [MeasureTheory.Measure.add_apply]
      calc μ₁ U + μ₂ U ≤ (μ₁ C₁ + δ) + (μ₂ C₂ + δ) := add_le_add hC₁le hC₂le
        _ ≤ (μ₁ (C₁ ∪ C₂) + δ) + (μ₂ (C₁ ∪ C₂) + δ) :=
            add_le_add (add_le_add (MeasureTheory.measure_mono Set.subset_union_left) le_rfl)
              (add_le_add (MeasureTheory.measure_mono Set.subset_union_right) le_rfl)
        _ = (μ₁ (C₁ ∪ C₂) + μ₂ (C₁ ∪ C₂)) + (δ + δ) := by abel
    have hCfin : (μ₁ + μ₂) (C₁ ∪ C₂) ≠ ∞ :=
      (lt_of_le_of_lt (MeasureTheory.measure_mono (Set.subset_univ _))
        (ENNReal.add_lt_top.mpr ⟨isCompact_univ.measure_lt_top, isCompact_univ.measure_lt_top⟩)).ne
    have htoR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hCfin, ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩⟩) hsum_le
    rw [ENNReal.toReal_add hCfin (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩),
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ (μ₁ U + μ₂ U - r).toReal / 3)] at htoR
    have hsubR : (μ₁ U + μ₂ U - r).toReal = (μ₁ U + μ₂ U).toReal - r.toReal :=
      ENNReal.toReal_sub_of_le hr.le (ENNReal.add_ne_top.mpr ⟨h1fin.ne, h2fin.ne⟩)
    have hgtR : r.toReal < ((μ₁ + μ₂) (C₁ ∪ C₂)).toReal := by linarith
    exact (ENNReal.toReal_lt_toReal hrfin hCfin).mp hgtR⟩

/-- Radial retraction onto the unit ball of `H`: continuous, `‖retract x‖ ≤ 1`, and `2`-Lipschitz
relative to any vector `h` with `‖h‖ ≤ 1`. -/
private theorem radial_retract_dist_le (x h : H) (hh : ‖h‖ ≤ 1) :
    ‖(max 1 ‖x‖)⁻¹ • x - h‖ ≤ 2 * ‖x - h‖ := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [max_eq_left hx, inv_one, one_smul]; linarith [norm_nonneg (x - h)]
  · have hxn : 1 < ‖x‖ := lt_of_not_ge hx
    have hxpos : 0 < ‖x‖ := by linarith
    rw [max_eq_right hxn.le]
    have hstep : ‖‖x‖⁻¹ • x - x‖ = ‖x‖ - 1 := by
      have hid : ‖x‖⁻¹ • x - x = (‖x‖⁻¹ - 1) • x := by rw [sub_smul, one_smul]
      rw [hid, norm_smul, Real.norm_eq_abs]
      have hneg : ‖x‖⁻¹ - 1 ≤ 0 := sub_nonpos.mpr ((inv_le_one_iff₀).mpr (Or.inr hxn.le))
      rw [abs_of_nonpos hneg]; field_simp [hxpos.ne']; ring
    have h1 : ‖x‖ - 1 ≤ ‖x - h‖ := by
      have htri := norm_sub_norm_le x h
      linarith
    have htri : ‖‖x‖⁻¹ • x - h‖ ≤ ‖‖x‖⁻¹ • x - x‖ + ‖x - h‖ := by
      have hid : ‖x‖⁻¹ • x - h = (‖x‖⁻¹ • x - x) + (x - h) := by abel
      rw [hid]; exact norm_add_le _ _
    linarith

private theorem md_aestronglyMeasurable_inner {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ν : MeasureTheory.Measure α}
    {f g : α → E} (hf : MeasureTheory.AEStronglyMeasurable f ν)
    (hg : MeasureTheory.AEStronglyMeasurable g ν) :
    MeasureTheory.AEStronglyMeasurable (fun t => inner ℝ (f t) (g t)) ν := by
  have heq : (fun t => inner ℝ (f t) (g t)) =
      fun t => (1 / 2 : ℝ) * ((‖f t + g t‖ * ‖f t + g t‖ - ‖f t‖ * ‖f t‖) - ‖g t‖ * ‖g t‖) := by
    funext t
    have h := norm_add_sq_real (f t) (g t)
    linarith [sq ‖f t + g t‖, sq ‖f t‖, sq ‖g t‖]
  rw [heq]
  exact (((((hf.add hg).norm.mul (hf.add hg).norm).sub (hf.norm.mul hf.norm)).sub
    (hg.norm.mul hg.norm)).const_mul (1 / 2 : ℝ))

/-- Norm equality `‖Λ‖ = ∫ ‖g‖ dν` for any `Λ(x) = ∫ ⟪g, x⟫ dν` with finite regular Borel `ν` and
finite-dimensional `H`, proved directly via `ContinuousMap.toLp_denseRange` + radial retraction
(zero Lusin needed!). -/
private theorem norm_dual_eq_integral_norm_of_regular [FiniteDimensional ℝ H]
    [MeasurableSpace K] [BorelSpace K]
    (ν : MeasureTheory.Measure K) [MeasureTheory.IsFiniteMeasure ν] [ν.Regular]
    (g : K →₁[ν] H) (Λ : StrongDual ℝ C(K, H))
    (hΛ : ∀ x : C(K, H), Λ x = ∫ t, inner ℝ (g t) (x t) ∂ν) :
    ‖Λ‖ = ‖g‖ := by
  classical
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound Λ (norm_nonneg g) fun x => ?_
    rw [hΛ x, MeasureTheory.L1.norm_eq_integral_norm, ← MeasureTheory.integral_mul_const]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine MeasureTheory.integral_mono
      (((MeasureTheory.L1.integrable_coeFn g).norm.mul_const ‖x‖).mono'
        (md_aestronglyMeasurable_inner (MeasureTheory.Lp.aestronglyMeasurable g) x.continuous.aestronglyMeasurable).norm
        (Filter.Eventually.of_forall fun t => by
          rw [norm_norm, Real.norm_eq_abs]
          exact (abs_real_inner_le_norm (g t) (x t)).trans
            (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x t) (norm_nonneg _))))
      ((MeasureTheory.L1.integrable_coeFn g).norm.mul_const ‖x‖) fun t => ?_
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (g t) (x t)).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x t) (norm_nonneg _))
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    -- Truncate `‖g t‖` at level `M` so `∫_{‖g‖ > M} ‖g‖ dν < ε / 3`.
    have htail : Filter.Tendsto (fun n : ℕ => ∫ t, (if (n : ℝ) + 1 < ‖g t‖ then ‖g t‖ else 0) ∂ν) Filter.atTop (nhds 0) := by
      have htend := MeasureTheory.tendsto_integral_of_dominated_convergence (μ := ν)
        (F := fun n t => if (n : ℝ) + 1 < ‖g t‖ then ‖g t‖ else 0)
        (f := fun _ => (0 : ℝ))
        (fun t => ‖g t‖)
        (fun n => by
          have hgn := (MeasureTheory.Lp.aestronglyMeasurable g).norm
          exact (MeasureTheory.AEStronglyMeasurable.piecewise
            (hgn.aemeasurable.nullMeasurableSet_preimage (measurableSet_Ioi (a := (n : ℝ) + 1)))
            hgn.restrict (MeasureTheory.aestronglyMeasurable_const (b := (0 : ℝ)))).congr
            (Filter.Eventually.of_forall fun t => by simp [Set.piecewise]))
        (MeasureTheory.L1.integrable_coeFn g).norm
        (fun n => Filter.Eventually.of_forall fun t => by
          split_ifs
          · rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          · simp [norm_nonneg])
        (Filter.Eventually.of_forall fun t => by
          obtain ⟨N, hN⟩ := exists_nat_gt ‖g t‖
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
          have hnot : ¬ ((n : ℝ) + 1 < ‖g t‖) := by
            have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
            linarith
          simp [hnot])
      simpa using htend
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail (ε / 3) (by positivity)
    have htail_lt : ∫ t, (if (N : ℝ) + 1 < ‖g t‖ then ‖g t‖ else 0) ∂ν < ε / 3 := by
      have h1 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.integral_nonneg fun t => by split_ifs <;> positivity)] at h1
      exact h1
    set M : ℝ := (N : ℝ) + 1
    have hMpos : 0 < M := by positivity
    -- Build measurable direction `h(t) := g(t) / ‖g(t)‖` in `L₁(ν, H)`.
    let hfun : K → H := fun t => if g t = 0 then 0 else ‖g t‖⁻¹ • g t
    have hh_norm : ∀ t, ‖hfun t‖ ≤ 1 := fun t => by
      dsimp only [hfun]; by_cases h0 : g t = 0
      · simp [h0]
      · have hp : 0 < ‖g t‖ := norm_pos_iff.mpr h0
        simp [h0, norm_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    have hh_mem : MeasureTheory.MemLp hfun 1 ν := by
      refine MeasureTheory.memLp_one_iff_integrable.mpr ?_
      have hg_m := MeasureTheory.Lp.aestronglyMeasurable g
      have hmeas : MeasureTheory.AEStronglyMeasurable hfun ν :=
        (hg_m.norm.aemeasurable.inv.aestronglyMeasurable.smul hg_m).congr
          (Filter.Eventually.of_forall fun t => by by_cases h : g t = 0 <;> simp [hfun, h])
      exact (MeasureTheory.integrable_const (1 : ℝ)).mono' hmeas (Filter.Eventually.of_forall hh_norm)
    let hLp : K →₁[ν] H := hh_mem.toLp hfun
    -- Approximate `hLp` in `L₁(ν, H)` by a continuous function `x₀ ∈ C(K, H)` via `ContinuousMap.toLp_denseRange`!
    have hdense := ContinuousMap.toLp_denseRange (α := K) H ν ℝ (p := 1) ENNReal.one_ne_top
    obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := Metric.mem_closure_iff.mp (hdense hLp) (ε / (6 * M)) (by positivity)
    rw [dist_eq_norm, norm_sub_rev] at hx₀
    -- Retract `x₀` radially onto the unit ball `B_H`.
    let x : C(K, H) :=
      ⟨fun t => (max 1 ‖x₀ t‖)⁻¹ • x₀ t,
        (continuous_const.max x₀.continuous.norm).inv₀ (fun t => (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖x₀ t‖)).ne')
          |>.smul x₀.continuous⟩
    have hx_norm : ‖x‖ ≤ 1 := by
      rw [ContinuousMap.norm_le _ zero_le_one]; intro t
      change ‖(max 1 ‖x₀ t‖)⁻¹ • x₀ t‖ ≤ 1
      have hmpos : 0 < max 1 ‖x₀ t‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hmpos), inv_mul_le_iff₀ hmpos, mul_one]
      exact le_max_right 1 ‖x₀ t‖
    have hΛx_le : Λ x ≤ ‖Λ‖ :=
      (le_abs_self (Λ x)).trans (by rw [← Real.norm_eq_abs]; exact (Λ.le_opNorm x).trans ((mul_le_mul_of_nonneg_left hx_norm (norm_nonneg Λ)).trans (mul_one _).le))
    have hdiff_bound : ‖g‖ - Λ x ≤ 2 * M * ‖ContinuousMap.toLp 1 ν ℝ x₀ - hLp‖ +
        2 * ∫ t, (if M < ‖g t‖ then ‖g t‖ else 0) ∂ν := by
      rw [MeasureTheory.L1.norm_eq_integral_norm, hΛ x,
        ← MeasureTheory.integral_sub (MeasureTheory.L1.integrable_coeFn g).norm
          (((MeasureTheory.L1.integrable_coeFn g).norm.mul_const ‖x‖).mono'
            (md_aestronglyMeasurable_inner (MeasureTheory.Lp.aestronglyMeasurable g) x.continuous.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun t => by
              rw [Real.norm_eq_abs]
              exact (abs_real_inner_le_norm (g t) (x t)).trans
                (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x t) (norm_nonneg _))))]
      have hnorm_x0h : ‖ContinuousMap.toLp 1 ν ℝ x₀ - hLp‖ = ∫ t, ‖x₀ t - hfun t‖ ∂ν := by
        rw [MeasureTheory.L1.norm_eq_integral_norm]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [MeasureTheory.Lp.coeFn_sub (ContinuousMap.toLp 1 ν ℝ x₀) hLp,
          ContinuousMap.coeFn_toLp (p := 1) (μ := ν) (𝕜 := ℝ) x₀, hh_mem.coeFn_toLp] with t h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      have htail_int : MeasureTheory.Integrable (fun t => if M < ‖g t‖ then ‖g t‖ else 0) ν := by
        have hgn := (MeasureTheory.Lp.aestronglyMeasurable g).norm
        refine (MeasureTheory.L1.integrable_coeFn g).norm.mono'
          ((MeasureTheory.AEStronglyMeasurable.piecewise
            (hgn.aemeasurable.nullMeasurableSet_preimage (measurableSet_Ioi (a := M)))
            hgn.restrict (MeasureTheory.aestronglyMeasurable_const (b := (0 : ℝ)))).congr
            (Filter.Eventually.of_forall fun t => by simp [Set.piecewise]))
          (Filter.Eventually.of_forall fun t => by split_ifs <;> simp [norm_nonneg])
      have hx0h_int : MeasureTheory.Integrable (fun t => ‖x₀ t - hfun t‖) ν :=
        (MeasureTheory.L1.integrable_coeFn (ContinuousMap.toLp 1 ν ℝ x₀ - hLp)).norm.congr (by
          filter_upwards [MeasureTheory.Lp.coeFn_sub (ContinuousMap.toLp 1 ν ℝ x₀) hLp,
            ContinuousMap.coeFn_toLp (p := 1) (μ := ν) (𝕜 := ℝ) x₀, hh_mem.coeFn_toLp] with t h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3])
      rw [hnorm_x0h, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_add (hx0h_int.const_mul (2 * M)) (htail_int.const_mul 2)]
      refine MeasureTheory.integral_mono
        ((MeasureTheory.L1.integrable_coeFn g).norm.sub
          (((MeasureTheory.L1.integrable_coeFn g).norm.mul_const ‖x‖).mono'
            (md_aestronglyMeasurable_inner (MeasureTheory.Lp.aestronglyMeasurable g) x.continuous.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun t => by
              rw [Real.norm_eq_abs]
              exact (abs_real_inner_le_norm (g t) (x t)).trans
                (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x t) (norm_nonneg _)))))
        (MeasureTheory.Integrable.add (hx0h_int.const_mul (2 * M)) (htail_int.const_mul 2))
        fun t => ?_
      by_cases hgt : M < ‖g t‖
      · simp only [hgt, ↓reduceIte]
        have hcs : -inner ℝ (g t) (x t) ≤ ‖g t‖ := by
          have h1 := (abs_le.mp ((abs_real_inner_le_norm (g t) (x t)).trans
            ((mul_le_mul_of_nonneg_left ((ContinuousMap.norm_coe_le_norm x t).trans hx_norm) (norm_nonneg _)).trans (mul_one _).le))).1
          linarith
        have hnn : 0 ≤ 2 * M * ‖x₀ t - hfun t‖ := by positivity
        linarith
      · simp only [hgt, ↓reduceIte, mul_zero, add_zero]
        have hleM : ‖g t‖ ≤ M := le_of_not_gt hgt
        have hinner_eq : ‖g t‖ - inner ℝ (g t) (x t) = inner ℝ (g t) (hfun t - x t) := by
          rw [inner_sub_right]
          congr 1
          dsimp only [hfun]; by_cases hg0 : g t = 0
          · simp [hg0]
          · have hp : 0 < ‖g t‖ := norm_pos_iff.mpr hg0
            simp only [hg0, ↓reduceIte, inner_smul_right, real_inner_self_eq_norm_sq]
            field_simp [hp.ne']
        rw [hinner_eq]
        calc inner ℝ (g t) (hfun t - x t) ≤ |inner ℝ (g t) (hfun t - x t)| := le_abs_self _
          _ ≤ ‖g t‖ * ‖hfun t - x t‖ := abs_real_inner_le_norm _ _
          _ = ‖g t‖ * ‖x t - hfun t‖ := by rw [norm_sub_rev]
          _ ≤ M * (2 * ‖x₀ t - hfun t‖) :=
              mul_le_mul hleM (radial_retract_dist_le (x₀ t) (hfun t) (hh_norm t)) (norm_nonneg _) hMpos.le
          _ = 2 * M * ‖x₀ t - hfun t‖ := by ring
    have h1 : 2 * M * ‖ContinuousMap.toLp 1 ν ℝ x₀ - hLp‖ < ε / 3 := by
      have hmul : 2 * M * (ε / (6 * M)) = ε / 3 := by field_simp [hMpos.ne']; ring
      calc 2 * M * ‖ContinuousMap.toLp 1 ν ℝ x₀ - hLp‖ < 2 * M * (ε / (6 * M)) :=
            mul_lt_mul_of_pos_left hx₀ (by positivity)
        _ = ε / 3 := hmul
    linarith

/-! ### Theorem 4.5 (`CL-05(1)`): Strong Dual Bochner `L₁` Isometry (Disjoint-Sum Witness `μ_disj`) -/

end MeasuresDual

universe u v

private theorem regular_finsetSum {ι K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] (s : Finset ι) (m : ι → MeasureTheory.Measure K)
    (hm : ∀ i ∈ s, (m i).Regular) : (∑ i ∈ s, m i).Regular := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact inferInstance
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    haveI := hm a (Finset.mem_insert_self a t)
    haveI := ih fun i hi => hm i (Finset.mem_insert_of_mem hi)
    exact regular_add (m a) (∑ i ∈ t, m i)

private theorem aestronglyMeasurable_finsetSum_measure {ι α E : Type*} [MeasurableSpace α]
    [PseudoMetricSpace E] (s : Finset ι)
    (m : ι → MeasureTheory.Measure α) (f : α → E)
    (hf : ∀ i ∈ s, MeasureTheory.AEStronglyMeasurable f (m i)) :
    MeasureTheory.AEStronglyMeasurable f (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add_measure
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem md_measurableSet_sigma {ι α : Type*} [m : MeasurableSpace α]
    {s : Set (Σ _ : ι, α)} :
    MeasurableSet s ↔ ∀ i : ι, MeasurableSet (Sigma.mk (β := fun _ : ι => α) i ⁻¹' s) := by
  change MeasurableSet[⨅ i : ι, m.map (Sigma.mk (β := fun _ : ι => α) i)] s ↔ _
  rw [MeasurableSpace.measurableSet_iInf]
  rfl

private theorem md_measurable_sigmaMk {ι α : Type*} [MeasurableSpace α] (i : ι) :
    Measurable (Sigma.mk (β := fun _ : ι => α) i) :=
  fun _ hs => md_measurableSet_sigma.mp hs i

private theorem md_measurable_from_sigma {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : (Σ _ : ι, α) → β} (hf : ∀ i : ι, Measurable fun x : α => f ⟨i, x⟩) :
    Measurable f :=
  fun _ hs => md_measurableSet_sigma.mpr fun i => hf i hs

private theorem md_sigma_embedding {ι α : Type*} [MeasurableSpace α] (i : ι) :
    MeasurableEmbedding (Sigma.mk (β := fun _ : ι => α) i) :=
  { injective := fun _ _ h => by cases h; rfl
    measurable := md_measurable_sigmaMk i
    measurableSet_image' := fun s hs => by
      rw [md_measurableSet_sigma]
      intro j
      by_cases hEq : j = i
      · subst hEq
        have : Sigma.mk (β := fun _ : ι => α) j ⁻¹' (Sigma.mk (β := fun _ : ι => α) j '' s) = s :=
          Set.preimage_image_eq s fun _ _ h => by cases h; rfl
        rw [this]; exact hs
      · have : Sigma.mk (β := fun _ : ι => α) j ⁻¹' (Sigma.mk (β := fun _ : ι => α) i '' s) = ∅ := by
          ext t; simp [Ne.symm hEq]
        rw [this]; exact MeasurableSet.empty }

private noncomputable abbrev md_sumMeasure {K : Type u} [MeasurableSpace K]
    (ℳ : Set (MeasureTheory.Measure K)) : MeasureTheory.Measure (Σ _ : ℳ, K) :=
  MeasureTheory.Measure.sum fun α : ℳ => α.1.map (Sigma.mk α)

/-- Step A: Zorn's lemma for a maximal pairwise mutually singular family of regular probability
measures on `K`. -/
private theorem md_exists_max_singular_regProb {K : Type u} [TopologicalSpace K]
    [MeasurableSpace K] :
    ∃ ℳ : Set (MeasureTheory.Measure K),
      (∀ α : ℳ, α.1.Regular) ∧
      (∀ α : ℳ, MeasureTheory.IsProbabilityMeasure α.1) ∧
      (∀ ν₁ ∈ ℳ, ∀ ν₂ ∈ ℳ, ν₁ ≠ ν₂ → ν₁ ⟂ₘ ν₂) ∧
      (∀ ρ : MeasureTheory.Measure K, ρ.Regular → MeasureTheory.IsFiniteMeasure ρ →
        (∀ α : ℳ, ρ ⟂ₘ α.1) → ρ = 0) := by
  let RegProb : Set (MeasureTheory.Measure K) :=
    {ν | ν.Regular ∧ MeasureTheory.IsProbabilityMeasure ν}
  let 𝒞 : Set (Set (MeasureTheory.Measure K)) :=
    {ℳ | ℳ ⊆ RegProb ∧ ∀ ν₁ ∈ ℳ, ∀ ν₂ ∈ ℳ, ν₁ ≠ ν₂ → ν₁ ⟂ₘ ν₂}
  obtain ⟨ℳ, hℳ_max⟩ : ∃ ℳ, Maximal (fun X => X ∈ 𝒞) ℳ := by
    refine zorn_subset 𝒞 fun c hc hchain => ?_
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun ℳ hℳ => Set.subset_sUnion_of_mem hℳ⟩
    · rintro ν ⟨ℳ, hℳc, hν⟩; exact (hc hℳc).1 hν
    · rintro ν₁ ⟨ℳ₁, h₁, hν₁⟩ ν₂ ⟨ℳ₂, h₂, hν₂⟩ hne
      rcases hchain.total h₁ h₂ with h12 | h21
      · exact (hc h₂).2 ν₁ (h12 hν₁) ν₂ hν₂ hne
      · exact (hc h₁).2 ν₁ hν₁ ν₂ (h21 hν₂) hne
  obtain ⟨hℳ_prob, hℳ_sing⟩ := hℳ_max.prop
  refine ⟨ℳ, fun α => (hℳ_prob α.2).1, fun α => (hℳ_prob α.2).2, hℳ_sing, ?_⟩
  intro ρ hρreg hρfin hρsing
  by_contra hne0
  have hpos : 0 < ρ Set.univ :=
    pos_iff_ne_zero.mpr fun h => hne0 (MeasureTheory.Measure.measure_univ_eq_zero.mp h)
  have hfin : ρ Set.univ ≠ ∞ := MeasureTheory.measure_ne_top ρ _
  let ν₀ : MeasureTheory.Measure K := (ρ Set.univ)⁻¹ • ρ
  haveI : ρ.Regular := hρreg
  have hν₀_reg : ν₀.Regular :=
    MeasureTheory.Measure.Regular.smul (ENNReal.inv_ne_top.mpr hpos.ne')
  have hν₀_prob : MeasureTheory.IsProbabilityMeasure ν₀ := ⟨by
    dsimp only [ν₀]
    rw [MeasureTheory.Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' hfin]⟩
  have hν₀_sing : ∀ α : ℳ, ν₀ ⟂ₘ α.1 := fun α => (hρsing α).smul _
  have hν₀_not : ν₀ ∉ ℳ := fun hmem => by
    have hself := hν₀_sing ⟨ν₀, hmem⟩
    have h0 : ν₀ = 0 := (MeasureTheory.Measure.MutuallySingular.self_iff ν₀).mp hself
    have h1 : ν₀ Set.univ = 1 := hν₀_prob.measure_univ
    rw [h0, MeasureTheory.Measure.coe_zero, Pi.zero_apply] at h1
    exact zero_ne_one h1
  have hins : insert ν₀ ℳ ∈ 𝒞 := by
    refine ⟨Set.insert_subset ⟨hν₀_reg, hν₀_prob⟩ hℳ_prob, ?_⟩
    rintro μ₁ (rfl | h₁) μ₂ (rfl | h₂) hne
    · exact absurd rfl hne
    · exact hν₀_sing ⟨μ₂, h₂⟩
    · exact (hν₀_sing ⟨μ₁, h₁⟩).symm
    · exact hℳ_sing μ₁ h₁ μ₂ h₂ hne
  exact hν₀_not (hℳ_max.le_of_ge hins (Set.subset_insert ν₀ ℳ) (Set.mem_insert ν₀ ℳ))

/-- Step B: Any finite subset `T : Finset ℳ` of pairwise mutually singular measures admits pairwise
disjoint measurable full-measure supports `D α`. -/
private theorem md_finset_disjoint_supports {K : Type u} [MeasurableSpace K]
    {ℳ : Set (MeasureTheory.Measure K)}
    (hℳ_sing : ∀ ν₁ ∈ ℳ, ∀ ν₂ ∈ ℳ, ν₁ ≠ ν₂ → ν₁ ⟂ₘ ν₂) (T : Finset ℳ) :
    ∃ D : ℳ → Set K, (∀ α ∈ T, MeasurableSet (D α) ∧ α.1 (D α)ᶜ = 0) ∧
      ∀ α ∈ T, ∀ β ∈ T, α ≠ β → Disjoint (D α) (D β) := by
  classical
  have hpair : ∀ α β : ℳ, α ≠ β → ∃ s : Set K, MeasurableSet s ∧ α.1 sᶜ = 0 ∧ β.1 s = 0 :=
    fun α β hne => by
      obtain ⟨s, hs, h1, h2⟩ := hℳ_sing α.1 α.2 β.1 β.2 fun h => hne (Subtype.ext h)
      exact ⟨sᶜ, hs.compl, by simpa using h1, h2⟩
  let pairSet : ℳ → ℳ → Set K := fun α β =>
    if h : α = β then Set.univ else Classical.choose (hpair α β h)
  have hpair_meas : ∀ α β : ℳ, MeasurableSet (pairSet α β) := fun α β => by
    dsimp only [pairSet]; split_ifs with h
    · exact MeasurableSet.univ
    · exact (Classical.choose_spec (hpair α β h)).1
  have hpair_α : ∀ α β : ℳ, α.1 (pairSet α β)ᶜ = 0 := fun α β => by
    dsimp only [pairSet]; split_ifs with h
    · simp
    · exact (Classical.choose_spec (hpair α β h)).2.1
  have hpair_β : ∀ α β : ℳ, α ≠ β → β.1 (pairSet α β) = 0 := fun α β hne => by
    dsimp only [pairSet]; rw [dif_neg hne]
    exact (Classical.choose_spec (hpair α β hne)).2.2
  let D : ℳ → Set K := fun α => (⋂ β ∈ T, pairSet α β) \ (⋃ β ∈ T.erase α, pairSet β α)
  refine ⟨D, fun α hα => ⟨?_, ?_⟩, fun α hα β hβ hne => ?_⟩
  · exact (Finset.measurableSet_biInter T fun β _ => hpair_meas α β).diff
      (Finset.measurableSet_biUnion _ fun β _ => hpair_meas β α)
  · have hsub : (D α)ᶜ ⊆ (⋃ β ∈ T, (pairSet α β)ᶜ) ∪ (⋃ β ∈ T.erase α, pairSet β α) := by
      intro t ht
      simp only [D, Set.mem_compl_iff, Set.mem_diff, not_and, not_not] at ht
      by_cases h1 : t ∈ ⋂ β ∈ T, pairSet α β
      · exact Or.inr (ht h1)
      · left
        simp only [Set.mem_iInter, not_forall] at h1
        obtain ⟨β, hβT, hnot⟩ := h1
        exact Set.mem_biUnion hβT hnot
    refine le_antisymm
      ((MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_union_le _ _).trans ?_))
      zero_le
    have h1 : α.1 (⋃ β ∈ T, (pairSet α β)ᶜ) = 0 := le_antisymm
      ((MeasureTheory.measure_biUnion_finset_le T _).trans
        (by rw [Finset.sum_eq_zero fun β _ => hpair_α α β])) zero_le
    have h2 : α.1 (⋃ β ∈ T.erase α, pairSet β α) = 0 := le_antisymm
      ((MeasureTheory.measure_biUnion_finset_le (T.erase α) _).trans
        (by rw [Finset.sum_eq_zero fun β hβ => hpair_β β α (Finset.ne_of_mem_erase hβ)])) zero_le
    rw [h1, h2, add_zero]
  · rw [Set.disjoint_left]
    intro t htα htβ
    have h1 : t ∈ pairSet α β := (Set.mem_iInter₂.mp htα.1) β hβ
    exact htβ.2 (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne, hα⟩) h1)

/-- Step C helper: integrability of `p ↦ ⟪F p, x p.2⟫` against `md_sumMeasure ℳ`. -/
private theorem md_integrable_inner {K : Type u} {H : Type v}
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (ℳ : Set (MeasureTheory.Measure K))
    (F : (Σ _ : ℳ, K) →₁[md_sumMeasure ℳ] H) (x : C(K, H)) :
    MeasureTheory.Integrable (fun p : Σ _ : ℳ, K => inner ℝ (F p) (x p.2)) (md_sumMeasure ℳ) := by
  have hx_meas : Measurable (fun p : Σ _ : ℳ, K => x p.2) :=
    x.continuous.measurable.comp (md_measurable_from_sigma fun _ => measurable_id)
  refine ((MeasureTheory.L1.integrable_coeFn F).norm.mul_const ‖x‖).mono'
    (md_aestronglyMeasurable_inner (MeasureTheory.Lp.aestronglyMeasurable F)
      hx_meas.aestronglyMeasurable) ?_
  filter_upwards with p
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (F p) (x p.2)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x p.2) (norm_nonneg _))

/-- Step C: Contractive linear embedding `L₁(μ_disj, H) →L[ℝ] StrongDual ℝ C(K, H)`. -/
private noncomputable def md_dualEmbed {K : Type u} {H : Type v}
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (ℳ : Set (MeasureTheory.Measure K)) :
    ((Σ _ : ℳ, K) →₁[md_sumMeasure ℳ] H) →L[ℝ] StrongDual ℝ C(K, H) :=
  let μ := md_sumMeasure ℳ
  let Φfun : ((Σ _ : ℳ, K) →₁[μ] H) → StrongDual ℝ C(K, H) := fun F =>
    LinearMap.mkContinuous
      { toFun := fun x => ∫ p, inner ℝ (F p) (x p.2) ∂μ
        map_add' := fun x₁ x₂ => by
          rw [← MeasureTheory.integral_add (md_integrable_inner ℳ F x₁)
            (md_integrable_inner ℳ F x₂)]
          exact MeasureTheory.integral_congr_ae <|
            Filter.Eventually.of_forall fun p => inner_add_right _ _ _
        map_smul' := fun r x => by
          rw [RingHom.id_apply, smul_eq_mul, ← MeasureTheory.integral_const_mul]
          exact MeasureTheory.integral_congr_ae <|
            Filter.Eventually.of_forall fun p => inner_smul_right _ _ _ }
      ‖F‖
      (fun x => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [MeasureTheory.L1.norm_eq_integral_norm, ← MeasureTheory.integral_mul_const]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
        refine MeasureTheory.integral_mono (md_integrable_inner ℳ F x).norm
          ((MeasureTheory.L1.integrable_coeFn F).norm.mul_const ‖x‖) fun p => ?_
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm (F p) (x p.2)).trans
          (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x p.2) (norm_nonneg _)))
  LinearMap.mkContinuous
    { toFun := Φfun
      map_add' := fun F₁ F₂ => by
        ext x
        change ∫ p, inner ℝ ((F₁ + F₂) p) (x p.2) ∂μ =
          ∫ p, inner ℝ (F₁ p) (x p.2) ∂μ + ∫ p, inner ℝ (F₂ p) (x p.2) ∂μ
        rw [← MeasureTheory.integral_add (md_integrable_inner ℳ F₁ x)
          (md_integrable_inner ℳ F₂ x)]
        exact MeasureTheory.integral_congr_ae <| (MeasureTheory.Lp.coeFn_add F₁ F₂).mono fun p hp => by
          dsimp only; rw [hp, Pi.add_apply, inner_add_left]
      map_smul' := fun r F => by
        ext x
        change ∫ p, inner ℝ ((r • F) p) (x p.2) ∂μ = r * ∫ p, inner ℝ (F p) (x p.2) ∂μ
        rw [← MeasureTheory.integral_const_mul]
        exact MeasureTheory.integral_congr_ae <| (MeasureTheory.Lp.coeFn_smul r F).mono fun p hp => by
          dsimp only; rw [hp, Pi.smul_apply, inner_smul_left, RCLike.conj_to_real] }
    1
    (fun F => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F) fun x => by
        change ‖∫ p, inner ℝ (F p) (x p.2) ∂μ‖ ≤ ‖F‖ * ‖x‖
        rw [MeasureTheory.L1.norm_eq_integral_norm, ← MeasureTheory.integral_mul_const]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
        refine MeasureTheory.integral_mono (md_integrable_inner ℳ F x).norm
          ((MeasureTheory.L1.integrable_coeFn F).norm.mul_const ‖x‖) fun p => ?_
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm (F p) (x p.2)).trans
          (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x p.2) (norm_nonneg _)))

private theorem md_dualEmbed_norm_le {K : Type u} {H : Type v}
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (ℳ : Set (MeasureTheory.Measure K)) (F : (Σ _ : ℳ, K) →₁[md_sumMeasure ℳ] H) :
    ‖md_dualEmbed ℳ F‖ ≤ ‖F‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F) fun x => by
    change ‖∫ p, inner ℝ (F p) (x p.2) ∂md_sumMeasure ℳ‖ ≤ ‖F‖ * ‖x‖
    rw [MeasureTheory.L1.norm_eq_integral_norm, ← MeasureTheory.integral_mul_const]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine MeasureTheory.integral_mono (md_integrable_inner ℳ F x).norm
      ((MeasureTheory.L1.integrable_coeFn F).norm.mul_const ‖x‖) fun p => ?_
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (F p) (x p.2)).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x p.2) (norm_nonneg _))

/-- Step D helper: build the finite-subset truncated functional `ΛT` with exact norm equal to the
truncated `L₁` norm. -/
private theorem md_dualEmbed_trunc {K : Type u} {H : Type v}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {ℳ : Set (MeasureTheory.Measure K)}
    (hℳ_reg : ∀ α : ℳ, α.1.Regular)
    (hℳ_isProb : ∀ α : ℳ, MeasureTheory.IsProbabilityMeasure α.1)
    (hℳ_sing : ∀ ν₁ ∈ ℳ, ∀ ν₂ ∈ ℳ, ν₁ ≠ ν₂ → ν₁ ⟂ₘ ν₂)
    (F : (Σ _ : ℳ, K) →₁[md_sumMeasure ℳ] H) (T : Finset ℳ) :
    ∃ ΛT : StrongDual ℝ C(K, H),
      ‖ΛT‖ = ∑ α ∈ T, ∫ p : Σ _ : ℳ, K, ‖F p‖ ∂(α.1.map (Sigma.mk α)) ∧
      ∀ x : C(K, H),
        ΛT x = ∑ α ∈ T, ∫ p : Σ _ : ℳ, K, inner ℝ (F p) (x p.2) ∂(α.1.map (Sigma.mk α)) := by
  classical
  let Ω := Σ _ : ℳ, K
  have hFint := MeasureTheory.L1.integrable_coeFn F
  obtain ⟨D, hD_prop, hD_disj⟩ := md_finset_disjoint_supports hℳ_sing T
  have hβD_zero : ∀ α ∈ T, ∀ β ∈ T, β ≠ α → β.1 (D α) = 0 := fun α hα β hβ hne =>
    le_antisymm ((MeasureTheory.measure_mono
      (show D α ⊆ (D β)ᶜ from fun _ htα htβ =>
        Set.disjoint_left.mp (hD_disj α hα β hβ hne.symm) htα htβ)).trans_eq
      (hD_prop β hβ).2) zero_le
  let νT : MeasureTheory.Measure K := ∑ α ∈ T, α.1
  haveI : νT.Regular := regular_finsetSum T (fun α => α.1) fun α _ => hℳ_reg α
  haveI : MeasureTheory.IsFiniteMeasure νT := ⟨by
    dsimp only [νT]
    rw [MeasureTheory.Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun α _ => by
      haveI := hℳ_isProb α
      exact MeasureTheory.measure_lt_top α.1 _⟩
  have hslice_int : ∀ α : ℳ, MeasureTheory.Integrable (fun t : K => F ⟨α, t⟩) α.1 := fun α => by
    have h1 := hFint.mono_measure (MeasureTheory.Measure.le_sum _ α)
    exact (MeasureTheory.integrable_map_measure h1.aestronglyMeasurable
      (md_sigma_embedding α).measurable.aemeasurable).mp h1
  have hslice_norm_eq : ∀ α : ℳ,
      ∫ p : Ω, ‖F p‖ ∂(α.1.map (Sigma.mk α)) = ∫ t : K, ‖F ⟨α, t⟩‖ ∂α.1 := fun α => by
    have h1 := hFint.norm.mono_measure (MeasureTheory.Measure.le_sum _ α)
    exact MeasureTheory.integral_map (md_sigma_embedding α).measurable.aemeasurable
      h1.aestronglyMeasurable
  let gTfun : K → H := fun t => ∑ α ∈ T, (D α).indicator (fun s => F ⟨α, s⟩) t
  have hgT_int_α : ∀ α ∈ T,
      MeasureTheory.Integrable (fun t => (D α).indicator (fun s => F ⟨α, s⟩) t) νT := by
    intro α hα
    have hmeas_piece :
        MeasureTheory.AEStronglyMeasurable (fun t => (D α).indicator (fun s => F ⟨α, s⟩) t) νT := by
      refine aestronglyMeasurable_finsetSum_measure T (fun β => β.1) _ fun β hβ => ?_
      by_cases hEq : β = α
      · subst hEq; exact (hslice_int β).aestronglyMeasurable.indicator (hD_prop β hβ).1
      · have hnot : ∀ᵐ t ∂β.1, t ∉ D α :=
          MeasureTheory.ae_iff.mpr (by simp only [not_not, Set.setOf_mem_eq]; exact hβD_zero α hα β hβ hEq)
        have hae0 : (fun t => (D α).indicator (fun s => F ⟨α, s⟩) t) =ᵐ[β.1] 0 :=
          hnot.mono fun t ht => by simp [ht]
        exact MeasureTheory.aestronglyMeasurable_const.congr hae0.symm
    refine ⟨hmeas_piece, ?_⟩
    rw [MeasureTheory.HasFiniteIntegral]
    have hfin_sum : ∫⁻ t, ‖(D α).indicator (fun s => F ⟨α, s⟩) t‖ₑ ∂νT =
        ∫⁻ t, ‖F ⟨α, t⟩‖ₑ ∂α.1 := by
      dsimp only [νT]
      rw [MeasureTheory.lintegral_finsetSum_measure, Finset.sum_eq_single α]
      · refine MeasureTheory.lintegral_congr_ae ?_
        have hmem : ∀ᵐ t ∂α.1, t ∈ D α :=
          MeasureTheory.ae_iff.mpr (show α.1 {t | t ∉ D α} = 0 from (hD_prop α hα).2)
        exact hmem.mono fun t ht => by simp [ht]
      · intro β hβ hne
        have hnot : ∀ᵐ t ∂β.1, t ∉ D α :=
          MeasureTheory.ae_iff.mpr (by simp only [not_not, Set.setOf_mem_eq]; exact hβD_zero α hα β hβ hne)
        have hz : (fun t => ‖(D α).indicator (fun s => F ⟨α, s⟩) t‖ₑ) =ᵐ[β.1] (fun _ => 0) :=
          hnot.mono fun t ht => by simp [ht]
        rw [MeasureTheory.lintegral_congr_ae hz, MeasureTheory.lintegral_zero]
      · intro h; exact absurd hα h
    rw [hfin_sum]; exact (hslice_int α).2
  have hgT_mem : MeasureTheory.MemLp gTfun 1 νT :=
    MeasureTheory.memLp_one_iff_integrable.mpr (MeasureTheory.integrable_finsetSum T hgT_int_α)
  let gT : K →₁[νT] H := hgT_mem.toLp gTfun
  have hgT_norm : ‖gT‖ = ∑ α ∈ T, ∫ p : Ω, ‖F p‖ ∂(α.1.map (Sigma.mk α)) := by
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    have h1 : ∫ t, ‖gT t‖ ∂νT = ∫ t, ‖gTfun t‖ ∂νT :=
      MeasureTheory.integral_congr_ae <| hgT_mem.coeFn_toLp.mono fun t ht => by dsimp only; rw [ht]
    rw [h1]
    have hpt : ∀ t : K, ‖gTfun t‖ = ∑ α ∈ T, (D α).indicator (fun s => ‖F ⟨α, s⟩‖) t := fun t => by
      dsimp only [gTfun]
      by_cases hex : ∃ α ∈ T, t ∈ D α
      · obtain ⟨α₀, hα₀, htα₀⟩ := hex
        rw [Finset.sum_eq_single α₀, Finset.sum_eq_single α₀]
        · simp [htα₀]
        · intro β hβ hne; simp [Set.disjoint_left.mp (hD_disj α₀ hα₀ β hβ hne.symm) htα₀]
        · intro h; exact absurd hα₀ h
        · intro β hβ hne; simp [Set.disjoint_left.mp (hD_disj α₀ hα₀ β hβ hne.symm) htα₀]
        · intro h; exact absurd hα₀ h
      · push Not at hex
        rw [Finset.sum_eq_zero (fun α hα => by simp [hex α hα]), norm_zero,
          Finset.sum_eq_zero (fun α hα => by simp [hex α hα])]
    simp_rw [hpt]
    rw [MeasureTheory.integral_finsetSum T fun α hα => (hgT_int_α α hα).norm.congr
      (Filter.Eventually.of_forall fun t => by by_cases ht : t ∈ D α <;> simp [ht])]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [hslice_norm_eq α]
    dsimp only [νT]
    rw [MeasureTheory.integral_finsetSum_measure (fun β hβ => by
      by_cases hEq : β = α
      · subst hEq; exact (hslice_int β).norm.indicator (hD_prop β hβ).1
      · have hnot : ∀ᵐ t ∂β.1, t ∉ D α :=
          MeasureTheory.ae_iff.mpr (by simp only [not_not, Set.setOf_mem_eq]; exact hβD_zero α hα β hβ hEq)
        exact (MeasureTheory.integrable_zero _ _ _).congr (hnot.mono fun t ht => by simp [ht])),
      Finset.sum_eq_single α]
    · refine MeasureTheory.integral_congr_ae ?_
      have hmem : ∀ᵐ t ∂α.1, t ∈ D α :=
        MeasureTheory.ae_iff.mpr (show α.1 {t | t ∉ D α} = 0 from (hD_prop α hα).2)
      exact hmem.mono fun t ht => by simp [ht]
    · intro β hβ hne
      have hnot : ∀ᵐ t ∂β.1, t ∉ D α :=
        MeasureTheory.ae_iff.mpr (by simp only [not_not, Set.setOf_mem_eq]; exact hβD_zero α hα β hβ hne)
      have hz : (fun t => (D α).indicator (fun s => ‖F ⟨α, s⟩‖) t) =ᵐ[β.1] (fun _ => (0 : ℝ)) :=
        hnot.mono fun t ht => by simp [ht]
      rw [MeasureTheory.integral_congr_ae hz, MeasureTheory.integral_zero]
    · intro h; exact absurd hα h
  have hint_gT : ∀ x : C(K, H),
      MeasureTheory.Integrable (fun t => inner ℝ (gT t) (x t)) νT := fun x =>
    ((MeasureTheory.L1.integrable_coeFn gT).norm.mul_const ‖x‖).mono'
      (md_aestronglyMeasurable_inner (MeasureTheory.Lp.aestronglyMeasurable gT)
        x.continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x t) (norm_nonneg _)))
  let ΛT : StrongDual ℝ C(K, H) :=
    LinearMap.mkContinuous
      { toFun := fun x => ∫ t, inner ℝ (gT t) (x t) ∂νT
        map_add' := fun x₁ x₂ => by
          rw [← MeasureTheory.integral_add (hint_gT x₁) (hint_gT x₂)]
          exact MeasureTheory.integral_congr_ae <|
            Filter.Eventually.of_forall fun t => inner_add_right _ _ _
        map_smul' := fun r x => by
          rw [RingHom.id_apply, smul_eq_mul, ← MeasureTheory.integral_const_mul]
          exact MeasureTheory.integral_congr_ae <|
            Filter.Eventually.of_forall fun t => inner_smul_right _ _ _ }
      ‖gT‖
      (fun x => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [MeasureTheory.L1.norm_eq_integral_norm, ← MeasureTheory.integral_mul_const]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
        refine MeasureTheory.integral_mono (hint_gT x).norm
          ((MeasureTheory.L1.integrable_coeFn gT).norm.mul_const ‖x‖) fun t => ?_
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x t) (norm_nonneg _)))
  refine ⟨ΛT, (norm_dual_eq_integral_norm_of_regular νT gT ΛT fun _ => rfl).trans hgT_norm, ?_⟩
  intro x
  change ∫ t, inner ℝ (gT t) (x t) ∂νT = _
  have hgT_congr : (fun t => inner ℝ (gT t) (x t)) =ᵐ[νT] (fun t => inner ℝ (gTfun t) (x t)) :=
    hgT_mem.coeFn_toLp.mono fun t ht => by dsimp only [gT]; rw [ht]
  rw [MeasureTheory.integral_congr_ae hgT_congr]
  dsimp only [gTfun]
  simp_rw [sum_inner]
  rw [MeasureTheory.integral_finsetSum T fun α hα => by
    refine ((hgT_int_α α hα).norm.mul_const ‖x‖).mono'
      (md_aestronglyMeasurable_inner (hgT_int_α α hα).aestronglyMeasurable
        x.continuous.aestronglyMeasurable) ?_
    filter_upwards with t; rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x t) (norm_nonneg _))]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hmap : ∫ p : Ω, inner ℝ (F p) (x p.2) ∂(α.1.map (Sigma.mk α)) =
      ∫ t : K, inner ℝ (F ⟨α, t⟩) (x t) ∂α.1 := by
    have h1 := (md_integrable_inner ℳ F x).mono_measure (MeasureTheory.Measure.le_sum _ α)
    exact MeasureTheory.integral_map (md_sigma_embedding α).measurable.aemeasurable
      h1.aestronglyMeasurable
  rw [hmap]
  dsimp only [νT]
  rw [MeasureTheory.integral_finsetSum_measure (fun β hβ => by
    by_cases hEq : β = α
    · subst hEq
      refine ((hslice_int β).norm.mul_const ‖x‖).mono'
        (md_aestronglyMeasurable_inner
          ((hslice_int β).aestronglyMeasurable.indicator (hD_prop β hβ).1)
          x.continuous.aestronglyMeasurable) ?_
      filter_upwards with t; rw [Real.norm_eq_abs]
      by_cases ht : t ∈ D β
      · simp only [Set.indicator_of_mem ht]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x t) (norm_nonneg _))
      · simp only [Set.indicator_of_notMem ht, inner_zero_left, abs_zero]
        positivity
    · have hnot : ∀ᵐ t ∂β.1, t ∉ D α :=
        MeasureTheory.ae_iff.mpr (by simp only [not_not, Set.setOf_mem_eq]; exact hβD_zero α hα β hβ hEq)
      exact (MeasureTheory.integrable_zero _ _ _).congr (hnot.mono fun t ht => by simp [ht])),
    Finset.sum_eq_single α]
  · refine MeasureTheory.integral_congr_ae ?_
    have hmem : ∀ᵐ t ∂α.1, t ∈ D α :=
      MeasureTheory.ae_iff.mpr (show α.1 {t | t ∉ D α} = 0 from (hD_prop α hα).2)
    exact hmem.mono fun t ht => by simp [ht]
  · intro β hβ hne
    have hnot : ∀ᵐ t ∂β.1, t ∉ D α :=
      MeasureTheory.ae_iff.mpr (by simp only [not_not, Set.setOf_mem_eq]; exact hβD_zero α hα β hβ hne)
    have hz : (fun t => inner ℝ ((D α).indicator (fun s => F ⟨α, s⟩) t) (x t)) =ᵐ[β.1] (fun _ => (0 : ℝ)) :=
      hnot.mono fun t ht => by simp [ht]
    rw [MeasureTheory.integral_congr_ae hz, MeasureTheory.integral_zero]
  · intro h; exact absurd hα h

/-- Step D: `md_dualEmbed ℳ` is an isometry (`‖Φ F‖ = ‖F‖`). -/
private theorem md_dualEmbed_norm {K : Type u} {H : Type v}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {ℳ : Set (MeasureTheory.Measure K)}
    (hℳ_reg : ∀ α : ℳ, α.1.Regular)
    (hℳ_isProb : ∀ α : ℳ, MeasureTheory.IsProbabilityMeasure α.1)
    (hℳ_sing : ∀ ν₁ ∈ ℳ, ∀ ν₂ ∈ ℳ, ν₁ ≠ ν₂ → ν₁ ⟂ₘ ν₂)
    (F : (Σ _ : ℳ, K) →₁[md_sumMeasure ℳ] H) :
    ‖md_dualEmbed ℳ F‖ = ‖F‖ := by
  classical
  let Ω := Σ _ : ℳ, K
  let Φ := md_dualEmbed (H := H) ℳ
  refine le_antisymm (md_dualEmbed_norm_le ℳ F) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hFint := MeasureTheory.L1.integrable_coeFn F
  have hsumm : Summable (fun α : ℳ => ∫ p : Ω, ‖F p‖ ∂(α.1.map (Sigma.mk α))) :=
    MeasureTheory.Integrable.summable_integral hFint
  have hnorm_eq : ‖F‖ = ∑' α : ℳ, ∫ p : Ω, ‖F p‖ ∂(α.1.map (Sigma.mk α)) := by
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    exact MeasureTheory.integral_sum_measure hFint.norm
  have hhas := hsumm.hasSum
  rw [HasSum, SummationFilter.unconditional_filter] at hhas
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hhas (ε / 3) (by positivity)
  have hTclose : ‖F‖ - ∑ α ∈ T, ∫ p : Ω, ‖F p‖ ∂(α.1.map (Sigma.mk α)) < ε / 3 := by
    have h1 := hT T le_rfl
    rw [Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr
        (hsumm.sum_le_tsum T fun _ _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)),
      ← hnorm_eq]
      at h1
    exact h1
  obtain ⟨ΛT, hΛT_norm, hΛT_sum⟩ := md_dualEmbed_trunc hℳ_reg hℳ_isProb hℳ_sing F T
  have hdiff_le : ‖Φ F - ΛT‖ ≤ ε / 3 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have hΦ_sum : Φ F x =
        ∑' α : ℳ, ∫ p : Ω, inner ℝ (F p) (x p.2) ∂(α.1.map (Sigma.mk α)) :=
      MeasureTheory.integral_sum_measure (md_integrable_inner ℳ F x)
    have hsumm_x :
        Summable (fun α : ℳ => ∫ p : Ω, inner ℝ (F p) (x p.2) ∂(α.1.map (Sigma.mk α))) :=
      (MeasureTheory.hasSum_integral_measure (md_integrable_inner ℳ F x)).summable
    have hdiff_eq : (Φ F - ΛT) x = ∑' α : ℳ,
        if α ∈ T then 0 else ∫ p : Ω, inner ℝ (F p) (x p.2) ∂(α.1.map (Sigma.mk α)) := by
      rw [ContinuousLinearMap.sub_apply, hΦ_sum, hΛT_sum x]
      have hfin_tsum : ∑ α ∈ T, ∫ p : Ω, inner ℝ (F p) (x p.2) ∂(α.1.map (Sigma.mk α)) =
          ∑' α : ℳ,
            if α ∈ T then ∫ p : Ω, inner ℝ (F p) (x p.2) ∂(α.1.map (Sigma.mk α)) else 0 := by
        rw [tsum_eq_sum (s := T) fun α hα => if_neg hα]
        exact Finset.sum_congr rfl fun α hα => (if_pos hα).symm
      rw [hfin_tsum,
        ← hsumm_x.tsum_sub (summable_of_ne_finset_zero (s := T) fun α hα => by simp [hα])]
      congr 1; ext α; by_cases hα : α ∈ T <;> simp [hα]
    rw [hdiff_eq]
    have htail_bd : ∀ α : ℳ,
        ‖if α ∈ T then (0 : ℝ) else ∫ p : Ω, inner ℝ (F p) (x p.2) ∂(α.1.map (Sigma.mk α))‖ ≤
        (if α ∈ T then (0 : ℝ) else ∫ p : Ω, ‖F p‖ ∂(α.1.map (Sigma.mk α))) * ‖x‖ := fun α => by
      by_cases hα : α ∈ T
      · simp [hα]
      · simp only [hα, ↓reduceIte]
        rw [← MeasureTheory.integral_mul_const]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
        refine MeasureTheory.integral_mono
          ((md_integrable_inner ℳ F x).mono_measure (MeasureTheory.Measure.le_sum _ α)).norm
          ((hFint.mono_measure (MeasureTheory.Measure.le_sum _ α)).norm.mul_const ‖x‖) fun p => ?_
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x p.2) (norm_nonneg _))
    have hsumm_tail :
        Summable (fun α : ℳ => if α ∈ T then (0 : ℝ) else ∫ p : Ω, ‖F p‖ ∂(α.1.map (Sigma.mk α))) :=
      Summable.of_nonneg_of_le
        (fun α => by split_ifs <;> [exact le_rfl; exact MeasureTheory.integral_nonneg fun _ => norm_nonneg _])
        (fun α => by split_ifs <;> [exact MeasureTheory.integral_nonneg fun _ => norm_nonneg _; exact le_rfl])
        hsumm
    have hsumm_lhs : Summable (fun α : ℳ =>
        ‖if α ∈ T then (0 : ℝ) else ∫ p : Ω, inner ℝ (F p) (x p.2) ∂(α.1.map (Sigma.mk α))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htail_bd (hsumm_tail.mul_right ‖x‖)
    calc ‖∑' α : ℳ, if α ∈ T then 0 else ∫ p : Ω, inner ℝ (F p) (x p.2) ∂(α.1.map (Sigma.mk α))‖
        ≤ ∑' α : ℳ, ‖if α ∈ T then (0 : ℝ) else ∫ p : Ω, inner ℝ (F p) (x p.2) ∂(α.1.map (Sigma.mk α))‖ :=
          norm_tsum_le_tsum_norm hsumm_lhs
      _ ≤ ∑' α : ℳ, (if α ∈ T then (0 : ℝ) else ∫ p : Ω, ‖F p‖ ∂(α.1.map (Sigma.mk α))) * ‖x‖ :=
          hsumm_lhs.tsum_le_tsum htail_bd (hsumm_tail.mul_right ‖x‖)
      _ = (∑' α : ℳ, if α ∈ T then (0 : ℝ) else ∫ p : Ω, ‖F p‖ ∂(α.1.map (Sigma.mk α))) * ‖x‖ :=
          hsumm_tail.tsum_mul_right ‖x‖
      _ = (‖F‖ - ∑ α ∈ T, ∫ p : Ω, ‖F p‖ ∂(α.1.map (Sigma.mk α))) * ‖x‖ := by
          congr 1
          have hfin_tsum' : ∑ α ∈ T, ∫ p : Ω, ‖F p‖ ∂(α.1.map (Sigma.mk α)) =
              ∑' α : ℳ, if α ∈ T then ∫ p : Ω, ‖F p‖ ∂(α.1.map (Sigma.mk α)) else 0 := by
            rw [tsum_eq_sum (s := T) fun α hα => if_neg hα]
            exact Finset.sum_congr rfl fun α hα => (if_pos hα).symm
          rw [hnorm_eq, hfin_tsum',
            ← hsumm.tsum_sub (summable_of_ne_finset_zero (s := T) fun α hα => by simp [hα])]
          congr 1; ext α; by_cases hα : α ∈ T <;> simp [hα]
      _ ≤ (ε / 3) * ‖x‖ := mul_le_mul_of_nonneg_right hTclose.le (norm_nonneg x)
  have htri : ‖ΛT‖ ≤ ‖Φ F‖ + ‖Φ F - ΛT‖ :=
    ContinuousLinearMap.opNorm_le_bound ΛT (add_nonneg (norm_nonneg (Φ F)) (norm_nonneg (Φ F - ΛT))) fun x => by
      have h1 : ΛT x = Φ F x - (Φ F - ΛT) x := by simp [ContinuousLinearMap.sub_apply]
      have ha : |Φ F x| ≤ ‖Φ F‖ * ‖x‖ := by rw [← Real.norm_eq_abs]; exact (Φ F).le_opNorm x
      have hb : |(Φ F - ΛT) x| ≤ ‖Φ F - ΛT‖ * ‖x‖ := by
        rw [← Real.norm_eq_abs]; exact (Φ F - ΛT).le_opNorm x
      rw [h1, Real.norm_eq_abs]
      calc |Φ F x - (Φ F - ΛT) x| ≤ |Φ F x| + |(Φ F - ΛT) x| := abs_sub _ _
        _ ≤ ‖Φ F‖ * ‖x‖ + ‖Φ F - ΛT‖ * ‖x‖ := add_le_add ha hb
        _ = (‖Φ F‖ + ‖Φ F - ΛT‖) * ‖x‖ := by ring
  rw [hΛT_norm] at htri
  linarith

private theorem md_rnDeriv_le_one_ae {K : Type u} [MeasurableSpace K]
    {ρ ν : MeasureTheory.Measure K} [MeasureTheory.IsFiniteMeasure ν] (hρle : ρ ≤ ν) :
    ∀ᵐ t ∂ν, ρ.rnDeriv ν t ≤ 1 := by
  haveI : MeasureTheory.IsFiniteMeasure ρ :=
    ⟨lt_of_le_of_lt (hρle Set.univ) (MeasureTheory.measure_lt_top ν _)⟩
  have hρac : ρ ≪ ν := MeasureTheory.Measure.absolutelyContinuous_of_le hρle
  by_contra hnot
  have hpos : 0 < ν {t : K | 1 < ρ.rnDeriv ν t} := by
    by_contra h0
    exact hnot (MeasureTheory.ae_iff.mpr (by simpa [not_le] using le_antisymm (not_lt.mp h0) zero_le))
  have hun : {t : K | 1 < ρ.rnDeriv ν t} =
      ⋃ n : ℕ, {t : K | 1 + ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ρ.rnDeriv ν t} := by
    ext t; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro hlt
      by_cases htop : ρ.rnDeriv ν t = ∞
      · exact ⟨0, by rw [htop]; exact le_top⟩
      · have h1lt : (1 : ℝ) < (ρ.rnDeriv ν t).toReal := by
          simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h1lt)
        refine ⟨n, ?_⟩
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
          ← ENNReal.ofReal_toReal htop]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    · rintro ⟨n, hle⟩
      exact lt_of_lt_of_le
        (ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr (by positivity)).ne') hle
  rw [hun] at hpos
  obtain ⟨n, hn⟩ : ∃ n : ℕ,
      0 < ν {t : K | 1 + ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ρ.rnDeriv ν t} := by
    by_contra hall; push Not at hall
    exact hpos.ne' (MeasureTheory.measure_iUnion_null fun n => le_antisymm (hall n) zero_le)
  let s := {t : K | 1 + ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ρ.rnDeriv ν t}
  have hs : MeasurableSet s := (MeasureTheory.Measure.measurable_rnDeriv ρ ν) measurableSet_Ici
  have hge : (1 + ENNReal.ofReal (1 / ((n : ℝ) + 1))) * ν s ≤ ρ s := by
    rw [← MeasureTheory.Measure.withDensity_rnDeriv_eq ρ ν hρac,
      MeasureTheory.withDensity_apply _ hs]
    calc (1 + ENNReal.ofReal (1 / ((n : ℝ) + 1))) * ν s
        = ∫⁻ _t in s, (1 + ENNReal.ofReal (1 / ((n : ℝ) + 1))) ∂ν := by
            rw [MeasureTheory.setLIntegral_const]
      _ ≤ ∫⁻ t in s, ρ.rnDeriv ν t ∂ν :=
            MeasureTheory.setLIntegral_mono_ae' hs (Filter.Eventually.of_forall fun _ ht => ht)
  have hcomb := hge.trans (hρle s)
  have hsfin : ν s ≠ ∞ := MeasureTheory.measure_ne_top ν s
  have hR := ENNReal.toReal_mono hsfin hcomb
  rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal (by positivity)] at hR
  have hsposR : 0 < (ν s).toReal := ENNReal.toReal_pos hn.ne' hsfin
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  nlinarith

/-- Step E1: Represent any `Λ ∈ StrongDual ℝ C(K, H)` as `x ↦ ∫ ⟪gfun t, x t⟫ dνtot` for a finite
regular Borel measure `νtot` and a measurable integrable density `gfun : K → H`. -/
private theorem md_dual_riesz_repr {K : Type u} {H : Type v}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    (Λ : StrongDual ℝ C(K, H)) :
    ∃ (νtot : MeasureTheory.Measure K) (gfun : K → H),
      νtot.Regular ∧ MeasureTheory.IsFiniteMeasure νtot ∧
      Measurable gfun ∧ MeasureTheory.Integrable gfun νtot ∧
      ∀ x : C(K, H), Λ x = ∫ t, inner ℝ (gfun t) (x t) ∂νtot := by
  let b := stdOrthonormalBasis ℝ H
  let d := Module.finrank ℝ H
  let Λcoord : Fin d → StrongDual ℝ C(K, ℝ) := fun k =>
    LinearMap.mkContinuous
      { toFun := fun f => Λ (scaleMap f (ContinuousMap.const K (b k)))
        map_add' := fun f₁ f₂ => by
          have h : scaleMap (f₁ + f₂) (ContinuousMap.const K (b k)) =
              scaleMap f₁ (ContinuousMap.const K (b k)) +
                scaleMap f₂ (ContinuousMap.const K (b k)) := by
            ext t; simp [scaleMap, add_smul]
          rw [h, map_add]
        map_smul' := fun r f => by
          have h : scaleMap (r • f) (ContinuousMap.const K (b k)) =
              r • scaleMap f (ContinuousMap.const K (b k)) := by
            ext t; simp [scaleMap, smul_smul]
          rw [h, map_smul]; rfl }
      ‖Λ‖
      (fun f => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hns : ‖scaleMap f (ContinuousMap.const K (b k))‖ ≤ ‖f‖ := by
          rw [ContinuousMap.norm_le _ (norm_nonneg f)]; intro t
          change ‖f t • b k‖ ≤ ‖f‖
          rw [norm_smul, b.orthonormal.1 k, mul_one]
          exact ContinuousMap.norm_coe_le_norm f t
        exact (Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hns (norm_nonneg Λ)))
  choose Λp Λn hΛeq hΛp_pos hΛn_pos using fun k : Fin d => scalar_dual_pos_decomp (Λcoord k)
  let μp : Fin d → MeasureTheory.Measure K :=
    fun k => RealRMK.rieszMeasure (posDualToPosMap (Λp k) (hΛp_pos k))
  let μn : Fin d → MeasureTheory.Measure K :=
    fun k => RealRMK.rieszMeasure (posDualToPosMap (Λn k) (hΛn_pos k))
  let νtot : MeasureTheory.Measure K := ∑ k : Fin d, (μp k + μn k)
  have hνtot_reg : νtot.Regular := regular_finsetSum Finset.univ (fun k => μp k + μn k) fun k _ => by
    haveI := RealRMK.regular_rieszMeasure (posDualToPosMap (Λp k) (hΛp_pos k))
    haveI := RealRMK.regular_rieszMeasure (posDualToPosMap (Λn k) (hΛn_pos k))
    exact regular_add (μp k) (μn k)
  haveI : νtot.Regular := hνtot_reg
  have hνtot_fin : MeasureTheory.IsFiniteMeasure νtot := ⟨isCompact_univ.measure_lt_top⟩
  haveI : MeasureTheory.IsFiniteMeasure νtot := hνtot_fin
  have hμp_le : ∀ k : Fin d, μp k ≤ νtot := fun k =>
    (MeasureTheory.Measure.le_add_right le_rfl).trans
      (Finset.single_le_sum (f := fun j => μp j + μn j) (fun _ _ => MeasureTheory.Measure.zero_le _)
        (Finset.mem_univ k))
  have hμn_le : ∀ k : Fin d, μn k ≤ νtot := fun k =>
    (MeasureTheory.Measure.le_add_left le_rfl).trans
      (Finset.single_le_sum (f := fun j => μp j + μn j) (fun _ _ => MeasureTheory.Measure.zero_le _)
        (Finset.mem_univ k))
  have hrn_le1 : ∀ k : Fin d,
      ∀ᵐ t ∂νtot, (μp k).rnDeriv νtot t ≤ 1 ∧ (μn k).rnDeriv νtot t ≤ 1 := fun k =>
    (md_rnDeriv_le_one_ae (hμp_le k)).and (md_rnDeriv_le_one_ae (hμn_le k))
  let gfun : K → H := fun t =>
    ∑ k : Fin d, (((μp k).rnDeriv νtot t).toReal - ((μn k).rnDeriv νtot t).toReal) • b k
  have hg_meas : Measurable gfun :=
    Finset.measurable_sum Finset.univ fun k _ =>
      (((MeasureTheory.Measure.measurable_rnDeriv (μp k) νtot).ennreal_toReal).sub
        ((MeasureTheory.Measure.measurable_rnDeriv (μn k) νtot).ennreal_toReal)).smul measurable_const
  have hg_norm_ae : ∀ᵐ t ∂νtot, ‖gfun t‖ ≤ (d : ℝ) := by
    filter_upwards [Filter.eventually_all.mpr hrn_le1] with t ht
    calc ‖gfun t‖
        ≤ ∑ k : Fin d,
            ‖(((μp k).rnDeriv νtot t).toReal - ((μn k).rnDeriv νtot t).toReal) • b k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k : Fin d, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
          rw [norm_smul, b.orthonormal.1 k, mul_one, Real.norm_eq_abs]
          have hp0 : 0 ≤ ((μp k).rnDeriv νtot t).toReal := ENNReal.toReal_nonneg
          have hn0 : 0 ≤ ((μn k).rnDeriv νtot t).toReal := ENNReal.toReal_nonneg
          have hp1 : ((μp k).rnDeriv νtot t).toReal ≤ 1 := by
            simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ht k).1
          have hn1 : ((μn k).rnDeriv νtot t).toReal ≤ 1 := by
            simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ht k).2
          rw [abs_le]; constructor <;> linarith
      _ = (d : ℝ) := by simp [d]
  have hg_int : MeasureTheory.Integrable gfun νtot :=
    (MeasureTheory.integrable_const (d : ℝ)).mono' hg_meas.aestronglyMeasurable hg_norm_ae
  refine ⟨νtot, gfun, hνtot_reg, hνtot_fin, hg_meas, hg_int, ?_⟩
  intro x
  have hx_exp : x = ∑ k : Fin d, scaleMap
      ⟨fun t => inner ℝ (b k) (x t),
        (InnerProductSpace.toDual ℝ H (b k)).continuous.comp x.continuous⟩
      (ContinuousMap.const K (b k)) := by
    ext t
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, scaleMap, ContinuousMap.coe_mk,
      ContinuousMap.const_apply]
    exact (b.sum_repr' (x t)).symm
  conv_lhs => rw [hx_exp, map_sum]
  have hcoord_int : ∀ k : Fin d,
      Λ (scaleMap ⟨fun t => inner ℝ (b k) (x t),
          (InnerProductSpace.toDual ℝ H (b k)).continuous.comp x.continuous⟩
        (ContinuousMap.const K (b k))) =
      ∫ t, (((μp k).rnDeriv νtot t).toReal - ((μn k).rnDeriv νtot t).toReal) *
        inner ℝ (b k) (x t) ∂νtot := by
    intro k
    let fx : C(K, ℝ) :=
      ⟨fun t => inner ℝ (b k) (x t),
        (InnerProductSpace.toDual ℝ H (b k)).continuous.comp x.continuous⟩
    haveI : MeasureTheory.IsFiniteMeasure (μp k) :=
      ⟨lt_of_le_of_lt (hμp_le k Set.univ) (MeasureTheory.measure_lt_top νtot _)⟩
    haveI : MeasureTheory.IsFiniteMeasure (μn k) :=
      ⟨lt_of_le_of_lt (hμn_le k Set.univ) (MeasureTheory.measure_lt_top νtot _)⟩
    have h1 : Λ (scaleMap fx (ContinuousMap.const K (b k))) = Λp k fx - Λn k fx := by
      change Λcoord k fx = Λp k fx - Λn k fx; rw [hΛeq k]; rfl
    have hp_int : Λp k fx = ∫ t, ((μp k).rnDeriv νtot t).toReal * fx t ∂νtot := by
      have hp0 : Λp k fx = ∫ t, fx t ∂(μp k) :=
        (RealRMK.integral_rieszMeasure (posDualToPosMap (Λp k) (hΛp_pos k)) (toCc fx)).symm
      rw [hp0]
      conv_lhs => rw [← MeasureTheory.Measure.withDensity_rnDeriv_eq (μp k) νtot
        (MeasureTheory.Measure.absolutelyContinuous_of_le (hμp_le k))]
      rw [integral_withDensity_eq_integral_toReal_smul
        (MeasureTheory.Measure.measurable_rnDeriv (μp k) νtot)
        (MeasureTheory.Measure.rnDeriv_lt_top (μp k) νtot)]
      rfl
    have hn_int : Λn k fx = ∫ t, ((μn k).rnDeriv νtot t).toReal * fx t ∂νtot := by
      have hn0 : Λn k fx = ∫ t, fx t ∂(μn k) :=
        (RealRMK.integral_rieszMeasure (posDualToPosMap (Λn k) (hΛn_pos k)) (toCc fx)).symm
      rw [hn0]
      conv_lhs => rw [← MeasureTheory.Measure.withDensity_rnDeriv_eq (μn k) νtot
        (MeasureTheory.Measure.absolutelyContinuous_of_le (hμn_le k))]
      rw [integral_withDensity_eq_integral_toReal_smul
        (MeasureTheory.Measure.measurable_rnDeriv (μn k) νtot)
        (MeasureTheory.Measure.rnDeriv_lt_top (μn k) νtot)]
      rfl
    have hint_p : MeasureTheory.Integrable (fun t => ((μp k).rnDeriv νtot t).toReal * fx t) νtot :=
      (MeasureTheory.integrable_const ‖fx‖).mono'
        ((MeasureTheory.Measure.measurable_rnDeriv (μp k) νtot).ennreal_toReal.aestronglyMeasurable.mul
          fx.continuous.aestronglyMeasurable)
        ((hrn_le1 k).mono fun t ht => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          have hp1 : ((μp k).rnDeriv νtot t).toReal ≤ 1 := by
            simpa using ENNReal.toReal_mono ENNReal.one_ne_top ht.1
          exact (mul_le_mul_of_nonneg_right hp1 (abs_nonneg _)).trans
            ((one_mul _).trans_le (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm fx t)))
    have hint_n : MeasureTheory.Integrable (fun t => ((μn k).rnDeriv νtot t).toReal * fx t) νtot :=
      (MeasureTheory.integrable_const ‖fx‖).mono'
        ((MeasureTheory.Measure.measurable_rnDeriv (μn k) νtot).ennreal_toReal.aestronglyMeasurable.mul
          fx.continuous.aestronglyMeasurable)
        ((hrn_le1 k).mono fun t ht => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          have hn1 : ((μn k).rnDeriv νtot t).toReal ≤ 1 := by
            simpa using ENNReal.toReal_mono ENNReal.one_ne_top ht.2
          exact (mul_le_mul_of_nonneg_right hn1 (abs_nonneg _)).trans
            ((one_mul _).trans_le (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm fx t)))
    rw [h1, hp_int, hn_int, ← MeasureTheory.integral_sub hint_p hint_n]
    exact MeasureTheory.integral_congr_ae <| Filter.Eventually.of_forall fun t => by
      change ((μp k).rnDeriv νtot t).toReal * inner ℝ (b k) (x t) -
          ((μn k).rnDeriv νtot t).toReal * inner ℝ (b k) (x t) = _
      ring
  simp_rw [hcoord_int]
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun k _ => by
    refine (MeasureTheory.integrable_const (2 * ‖x‖)).mono'
      ((((MeasureTheory.Measure.measurable_rnDeriv (μp k) νtot).ennreal_toReal.sub
        (MeasureTheory.Measure.measurable_rnDeriv (μn k) νtot).ennreal_toReal).aestronglyMeasurable).mul
        ((InnerProductSpace.toDual ℝ H (b k)).continuous.comp x.continuous).aestronglyMeasurable) ?_
    filter_upwards [hrn_le1 k] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    have hp1 : ((μp k).rnDeriv νtot t).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top ht.1
    have hn1 : ((μn k).rnDeriv νtot t).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top ht.2
    have hdiff : |((μp k).rnDeriv νtot t).toReal - ((μn k).rnDeriv νtot t).toReal| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [ENNReal.toReal_nonneg (a := (μp k).rnDeriv νtot t),
        ENNReal.toReal_nonneg (a := (μn k).rnDeriv νtot t)]
    have hbx : |inner ℝ (b k) (x t)| ≤ ‖x‖ :=
      (abs_real_inner_le_norm (b k) (x t)).trans
        (by rw [b.orthonormal.1 k, one_mul]; exact ContinuousMap.norm_coe_le_norm x t)
    exact mul_le_mul hdiff hbx (abs_nonneg _) (by norm_num)]
  refine MeasureTheory.integral_congr_ae <| Filter.Eventually.of_forall fun t => ?_
  dsimp only [gfun]; rw [sum_inner]
  refine Finset.sum_congr rfl fun k _ => by rw [inner_smul_left, RCLike.conj_to_real]

/-- Step E2a: Only countably many members of the pairwise mutually singular family `ℳ` have nonzero
absolutely continuous component against a finite measure `νtot`. -/
private theorem md_ac_support_countable {K : Type u} [MeasurableSpace K]
    {ℳ : Set (MeasureTheory.Measure K)}
    (hℳ_sing : ∀ ν₁ ∈ ℳ, ∀ ν₂ ∈ ℳ, ν₁ ≠ ν₂ → ν₁ ⟂ₘ ν₂)
    (νtot : MeasureTheory.Measure K) [MeasureTheory.IsFiniteMeasure νtot] :
    ({α : ℳ | 0 < (α.1.withDensity (νtot.rnDeriv α.1)) Set.univ} : Set ℳ).Countable := by
  classical
  let ρac : ℳ → MeasureTheory.Measure K := fun α => α.1.withDensity (νtot.rnDeriv α.1)
  have hρac_fin_sum : ∀ T : Finset ℳ, ∑ α ∈ T, ρac α Set.univ ≤ νtot Set.univ := fun T => by
    obtain ⟨D, hD_prop, hD_disj⟩ := md_finset_disjoint_supports hℳ_sing T
    have hterm : ∀ α ∈ T, ρac α Set.univ ≤ νtot (D α) := fun α hα => by
      have h1 : ρac α Set.univ = ρac α (D α) := by
        have h0 : ρac α (D α)ᶜ = 0 :=
          MeasureTheory.withDensity_absolutelyContinuous α.1 _ (hD_prop α hα).2
        have hadd := MeasureTheory.measure_add_measure_compl (μ := ρac α) (hD_prop α hα).1
        rw [h0, add_zero] at hadd; exact hadd.symm
      rw [h1]
      exact MeasureTheory.Measure.withDensity_rnDeriv_le νtot α.1 (D α)
    calc ∑ α ∈ T, ρac α Set.univ ≤ ∑ α ∈ T, νtot (D α) := Finset.sum_le_sum hterm
      _ = νtot (⋃ α ∈ T, D α) :=
          (MeasureTheory.measure_biUnion_finset (fun α hα β hβ hne => hD_disj α hα β hβ hne)
            (fun α hα => (hD_prop α hα).1)).symm
      _ ≤ νtot Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
  have hlevel_fin : ∀ n : ℕ,
      ({α : ℳ | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ρac α Set.univ} : Set ℳ).Finite := fun n => by
    by_contra hinf
    let M : ℕ := Nat.floor (νtot.real Set.univ * ((n : ℝ) + 1)) + 2
    obtain ⟨T, hTsub, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf M
    have hle : (M : ℝ≥0∞) * ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ νtot Set.univ := by
      calc (M : ℝ≥0∞) * ENNReal.ofReal (1 / ((n : ℝ) + 1))
          = ∑ _α ∈ T, ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
              rw [Finset.sum_const, hTcard, nsmul_eq_mul]
        _ ≤ ∑ α ∈ T, ρac α Set.univ := Finset.sum_le_sum fun α hα => hTsub hα
        _ ≤ νtot Set.univ := hρac_fin_sum T
    have hR := ENNReal.toReal_mono (MeasureTheory.measure_ne_top νtot _) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hR
    have hposn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : νtot.real Set.univ * ((n : ℝ) + 1) < (M : ℝ) := by
      dsimp only [M]; push_cast
      linarith [Nat.lt_floor_add_one (νtot.real Set.univ * ((n : ℝ) + 1))]
    have hgt : νtot.real Set.univ < (M : ℝ) * (1 / ((n : ℝ) + 1)) := by
      rw [mul_one_div, lt_div_iff₀ hposn]; exact hlt
    change (M : ℝ) * (1 / ((n : ℝ) + 1)) ≤ νtot.real Set.univ at hR
    linarith
  have hun : {α : ℳ | 0 < ρac α Set.univ} =
      ⋃ n : ℕ, {α : ℳ | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ρac α Set.univ} := by
    ext α; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro hpos
      have hfin : ρac α Set.univ ≠ ∞ :=
        (lt_of_le_of_lt (MeasureTheory.Measure.withDensity_rnDeriv_le νtot α.1 _)
          (MeasureTheory.measure_lt_top νtot _)).ne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hpos.ne' hfin)
      exact ⟨n, by rw [← ENNReal.ofReal_toReal hfin]; exact ENNReal.ofReal_le_ofReal hn.le⟩
    · rintro ⟨n, hle⟩; exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hle
  change ({α : ℳ | 0 < ρac α Set.univ} : Set ℳ).Countable
  rw [hun]; exact Set.countable_iUnion fun n => (hlevel_fin n).countable

/-- Step E2b: Given a countable subset `C ⊆ ℳ`, construct pairwise disjoint measurable sets `B α`
carrying each `α ∈ C` and isolating `νtot.restrict (B α) = α.withDensity (νtot.rnDeriv α)`. -/
private theorem md_countable_disj_supports {K : Type u} [MeasurableSpace K]
    {ℳ : Set (MeasureTheory.Measure K)}
    (hℳ_isProb : ∀ α : ℳ, MeasureTheory.IsProbabilityMeasure α.1)
    (hℳ_sing : ∀ ν₁ ∈ ℳ, ∀ ν₂ ∈ ℳ, ν₁ ≠ ν₂ → ν₁ ⟂ₘ ν₂)
    (νtot : MeasureTheory.Measure K) [MeasureTheory.IsFiniteMeasure νtot]
    (C : Set ℳ) [Countable C] :
    ∃ B : C → Set K,
      (∀ α : C, MeasurableSet (B α)) ∧
      Pairwise (Function.onFun Disjoint B) ∧
      (∀ α : C, α.1.1 (B α)ᶜ = 0) ∧
      (∀ α : C, νtot.restrict (B α) = α.1.1.withDensity (νtot.rnDeriv α.1.1)) := by
  classical
  have hsing_supp : ∀ α : ℳ,
      ∃ E : Set K, MeasurableSet E ∧ α.1 Eᶜ = 0 ∧ (νtot.singularPart α.1) E = 0 := fun α => by
    obtain ⟨s, hs, h1, h2⟩ := MeasureTheory.Measure.mutuallySingular_singularPart νtot α.1
    exact ⟨s, hs, h2, h1⟩
  have hpair_all : ∀ α β : ℳ,
      ∃ s : Set K, MeasurableSet s ∧ α.1 sᶜ = 0 ∧ (α ≠ β → β.1 s = 0) := fun α β => by
    by_cases h : α = β
    · exact ⟨Set.univ, MeasurableSet.univ, by simp, fun hne => absurd h hne⟩
    · obtain ⟨s, hs, h1, h2⟩ := hℳ_sing α.1 α.2 β.1 β.2 fun heq => h (Subtype.ext heq)
      exact ⟨sᶜ, hs.compl, by simpa using h1, fun _ => h2⟩
  choose E_sing hE_meas hE_α hE_sp using hsing_supp
  choose P_ab hP_meas hP_α hP_β using hpair_all
  let B : C → Set K := fun α =>
    (E_sing α.1 ∩ ⋂ β : C, P_ab α.1 β.1) \ (⋃ (β : C) (_ : β ≠ α), P_ab β.1 α.1)
  have hB_meas : ∀ α : C, MeasurableSet (B α) := fun α =>
    ((hE_meas α.1).inter (MeasurableSet.iInter fun (β : C) => hP_meas α.1 β.1)).diff
      (MeasurableSet.iUnion fun (β : C) => MeasurableSet.iUnion fun _ => hP_meas β.1 α.1)
  have hB_disj : Pairwise (Function.onFun Disjoint B) := fun α β hne => by
    change Disjoint (B α) (B β)
    rw [Set.disjoint_left]; intro t htα htβ
    exact htβ.2 (Set.mem_iUnion.mpr ⟨α, Set.mem_iUnion.mpr ⟨hne, (Set.mem_iInter.mp htα.1.2) β⟩⟩)
  have hB_α : ∀ α : C, α.1.1 (B α)ᶜ = 0 := fun α => by
    have hsub : (B α)ᶜ ⊆
        (E_sing α.1)ᶜ ∪ (⋃ β : C, (P_ab α.1 β.1)ᶜ) ∪ (⋃ (β : C) (_ : β ≠ α), P_ab β.1 α.1) := by
      intro t ht
      simp only [B, Set.mem_compl_iff, Set.mem_diff, Set.mem_inter_iff, not_and, not_not] at ht
      by_cases h1 : t ∈ E_sing α.1
      · by_cases h2 : t ∈ ⋂ β : C, P_ab α.1 β.1
        · exact Or.inr (ht ⟨h1, h2⟩)
        · left; right
          simp only [Set.mem_iInter, not_forall] at h2
          obtain ⟨β, hβ⟩ := h2
          exact Set.mem_iUnion.mpr ⟨β, hβ⟩
      · left; left; exact h1
    refine le_antisymm
      ((MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_union_le _ _).trans ?_))
      zero_le
    have h1 : α.1.1 ((E_sing α.1)ᶜ ∪ ⋃ β : C, (P_ab α.1 β.1)ᶜ) = 0 := le_antisymm
      ((MeasureTheory.measure_union_le _ _).trans (by
        rw [hE_α α.1, zero_add, MeasureTheory.measure_iUnion_null fun (β : C) => hP_α α.1 β.1])) zero_le
    have h2 : α.1.1 (⋃ (β : C) (_ : β ≠ α), P_ab β.1 α.1) = 0 :=
      MeasureTheory.measure_iUnion_null fun β => MeasureTheory.measure_iUnion_null fun hne =>
        hP_β β.1 α.1 fun h => hne (Subtype.ext h)
    rw [h1, h2, add_zero]
  refine ⟨B, hB_meas, hB_disj, hB_α, fun α => ?_⟩
  haveI := hℳ_isProb α.1
  have hdec := MeasureTheory.Measure.haveLebesgueDecomposition_add νtot α.1.1
  let ρ : MeasureTheory.Measure K := α.1.1.withDensity (νtot.rnDeriv α.1.1)
  ext s hs
  rw [MeasureTheory.Measure.restrict_apply hs]
  have hstep : νtot (s ∩ B α) = (νtot.singularPart α.1.1) (s ∩ B α) + ρ (s ∩ B α) :=
    (congrArg (fun m : MeasureTheory.Measure K => m (s ∩ B α)) hdec).trans
      (MeasureTheory.Measure.add_apply _ _ _)
  have hsp0 : (νtot.singularPart α.1.1) (s ∩ B α) = 0 := le_antisymm
    ((MeasureTheory.measure_mono
      (show s ∩ B α ⊆ E_sing α.1 from fun _ ht => ht.2.1.1)).trans_eq (hE_sp α.1))
    zero_le
  have hcompl0 : ρ (s ∩ (B α)ᶜ) = 0 :=
    MeasureTheory.withDensity_absolutelyContinuous α.1.1 _
      (le_antisymm ((MeasureTheory.measure_mono Set.inter_subset_right).trans_eq (hB_α α)) zero_le)
  have hsplit : ρ s = ρ (s ∩ B α) + ρ (s ∩ (B α)ᶜ) := by
    rw [← MeasureTheory.measure_union
      (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2) (hs.inter (hB_meas α).compl),
      Set.inter_union_compl]
  rw [hstep, hsp0, zero_add, hsplit, hcompl0, add_zero]

/-- Step E2c: Decompose any finite regular Borel measure `νtot` as a countable sum of Lebesgue
absolutely continuous components against the maximal singular family `ℳ`. -/
private theorem md_reg_measure_lebesgue_sum {K : Type u} [TopologicalSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] {ℳ : Set (MeasureTheory.Measure K)}
    (hℳ_isProb : ∀ α : ℳ, MeasureTheory.IsProbabilityMeasure α.1)
    (hℳ_sing : ∀ ν₁ ∈ ℳ, ∀ ν₂ ∈ ℳ, ν₁ ≠ ν₂ → ν₁ ⟂ₘ ν₂)
    (hℳ_complete : ∀ ρ : MeasureTheory.Measure K, ρ.Regular → MeasureTheory.IsFiniteMeasure ρ →
      (∀ α : ℳ, ρ ⟂ₘ α.1) → ρ = 0)
    (νtot : MeasureTheory.Measure K) [νtot.Regular] [MeasureTheory.IsFiniteMeasure νtot] :
    ∃ C : Set ℳ, νtot = MeasureTheory.Measure.sum
      fun α : C => α.1.1.withDensity (νtot.rnDeriv α.1.1) := by
  classical
  let ρac : ℳ → MeasureTheory.Measure K := fun α => α.1.withDensity (νtot.rnDeriv α.1)
  let C : Set ℳ := {α : ℳ | 0 < ρac α Set.univ}
  haveI : Countable C := (md_ac_support_countable hℳ_sing νtot).to_subtype
  obtain ⟨B, hB_meas, hB_disj, hB_α, hB_rest⟩ :=
    md_countable_disj_supports hℳ_isProb hℳ_sing νtot C
  let R : Set K := (⋃ α : C, B α)ᶜ
  have hR_meas : MeasurableSet R := (MeasurableSet.iUnion hB_meas).compl
  have hνtot_R0 : νtot R = 0 := by
    have hregR : (νtot.restrict R).Regular :=
      MeasureTheory.Measure.Regular.restrict_of_measure_ne_top (MeasureTheory.measure_ne_top νtot _)
    have hfinR : MeasureTheory.IsFiniteMeasure (νtot.restrict R) :=
      MeasureTheory.isFiniteMeasure_restrict.mpr (MeasureTheory.measure_ne_top νtot _)
    have hzero : νtot.restrict R = 0 := hℳ_complete (νtot.restrict R) hregR hfinR fun α => by
      by_cases hαC : α ∈ C
      · refine ⟨Rᶜ, hR_meas.compl, ?_, ?_⟩
        · rw [MeasureTheory.Measure.restrict_apply hR_meas.compl, Set.compl_inter_self,
            MeasureTheory.measure_empty]
        · rw [compl_compl]
          have hsub : R ⊆ (B ⟨α, hαC⟩)ᶜ :=
            fun t ht htB => ht (Set.mem_iUnion.mpr ⟨⟨α, hαC⟩, htB⟩)
          exact le_antisymm ((MeasureTheory.measure_mono hsub).trans_eq (hB_α ⟨α, hαC⟩)) zero_le
      · have hρ0 : ρac α Set.univ = 0 := le_antisymm (not_lt.mp hαC) zero_le
        haveI := hℳ_isProb α
        have hdec := MeasureTheory.Measure.haveLebesgueDecomposition_add νtot α.1
        have hρzero : ρac α = 0 := MeasureTheory.Measure.measure_univ_eq_zero.mp hρ0
        have hνeq : νtot = νtot.singularPart α.1 := by
          change νtot = νtot.singularPart α.1 + ρac α at hdec
          rw [hρzero, add_zero] at hdec; exact hdec
        have hsing : νtot ⟂ₘ α.1 := by
          rw [hνeq]; exact MeasureTheory.Measure.mutuallySingular_singularPart νtot α.1
        exact hsing.mono_ac
          (MeasureTheory.Measure.absolutelyContinuous_of_le MeasureTheory.Measure.restrict_le_self)
          MeasureTheory.Measure.AbsolutelyContinuous.rfl
    have h1 : (νtot.restrict R) Set.univ = 0 := by rw [hzero]; rfl
    simpa [MeasureTheory.Measure.restrict_apply_univ] using h1
  refine ⟨C, ?_⟩
  ext s hs
  rw [MeasureTheory.Measure.sum_apply _ hs]
  have h1 : νtot s = νtot (s ∩ ⋃ α : C, B α) := by
    have hadd := MeasureTheory.measure_inter_add_diff (μ := νtot) s (MeasurableSet.iUnion hB_meas)
    have hd0 : νtot (s \ ⋃ α : C, B α) = 0 :=
      le_antisymm ((MeasureTheory.measure_mono
        (show s \ ⋃ α : C, B α ⊆ R from fun _ ht => ht.2)).trans_eq hνtot_R0) zero_le
    rw [hd0, add_zero] at hadd; exact hadd.symm
  rw [h1, Set.inter_iUnion, MeasureTheory.measure_iUnion
    (fun _ _ hne => (hB_disj hne).mono Set.inter_subset_right Set.inter_subset_right)
    (fun α => hs.inter (hB_meas α))]
  refine tsum_congr fun α => ?_
  rw [← hB_rest α, MeasureTheory.Measure.restrict_apply hs]

/-- Step E3: `md_dualEmbed ℳ` is surjective onto `StrongDual ℝ C(K, H)`. -/
private theorem md_dualEmbed_surjective {K : Type u} {H : Type v}
    [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {ℳ : Set (MeasureTheory.Measure K)}
    (hℳ_isProb : ∀ α : ℳ, MeasureTheory.IsProbabilityMeasure α.1)
    (hℳ_sing : ∀ ν₁ ∈ ℳ, ∀ ν₂ ∈ ℳ, ν₁ ≠ ν₂ → ν₁ ⟂ₘ ν₂)
    (hℳ_complete : ∀ ρ : MeasureTheory.Measure K, ρ.Regular → MeasureTheory.IsFiniteMeasure ρ →
      (∀ α : ℳ, ρ ⟂ₘ α.1) → ρ = 0) :
    Function.Surjective (md_dualEmbed (H := H) ℳ) := by
  classical
  intro Λ
  let Ω := Σ _ : ℳ, K
  let μ := md_sumMeasure ℳ
  obtain ⟨νtot, gfun, hνtot_reg, hνtot_fin, hg_meas, hg_int, hΛ_repr⟩ := md_dual_riesz_repr Λ
  haveI : νtot.Regular := hνtot_reg
  haveI : MeasureTheory.IsFiniteMeasure νtot := hνtot_fin
  obtain ⟨C, hνtot_eq_sum⟩ := md_reg_measure_lebesgue_sum hℳ_isProb hℳ_sing hℳ_complete νtot
  let ρac : ℳ → MeasureTheory.Measure K := fun α => α.1.withDensity (νtot.rnDeriv α.1)
  let Ffun : Ω → H := fun p =>
    if p.1 ∈ C then (νtot.rnDeriv p.1.1 p.2).toReal • gfun p.2 else 0
  have hF_meas : Measurable Ffun := by
    refine md_measurable_from_sigma fun α => ?_
    dsimp only [Ffun]
    by_cases hα : α ∈ C
    · simp only [hα, ↓reduceIte]
      exact (MeasureTheory.Measure.measurable_rnDeriv νtot α.1).ennreal_toReal.smul hg_meas
    · simp only [hα, ↓reduceIte]; exact measurable_const
  have hF_int : MeasureTheory.Integrable Ffun μ := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [MeasureTheory.HasFiniteIntegral]
    dsimp only [μ, md_sumMeasure]
    rw [MeasureTheory.lintegral_sum_measure]
    have hterm : ∀ α : ℳ, ∫⁻ p : Ω, ‖Ffun p‖ₑ ∂(α.1.map (Sigma.mk α)) =
        if α ∈ C then ∫⁻ t : K, ‖gfun t‖ₑ ∂(ρac α) else 0 := fun α => by
      rw [MeasureTheory.lintegral_map hF_meas.enorm (md_sigma_embedding α).measurable]
      dsimp only [Ffun]
      by_cases hα : α ∈ C
      · simp only [hα, ↓reduceIte]
        rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul _
          (MeasureTheory.Measure.measurable_rnDeriv νtot α.1) hg_meas.enorm]
        refine MeasureTheory.lintegral_congr_ae ?_
        haveI := hℳ_isProb α
        filter_upwards [MeasureTheory.Measure.rnDeriv_lt_top νtot α.1] with t hlt
        dsimp only [Pi.mul_apply]
        rw [enorm_smul, Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt.ne]
      · simp [hα]
    simp_rw [hterm]
    have htsum_sub : (∑' α : ℳ, if α ∈ C then ∫⁻ t : K, ‖gfun t‖ₑ ∂(ρac α) else 0) =
        ∑' α : C, ∫⁻ t : K, ‖gfun t‖ₑ ∂(ρac α.1) := by
      rw [tsum_subtype C (fun α : ℳ => ∫⁻ t : K, ‖gfun t‖ₑ ∂(ρac α))]
      exact tsum_congr fun α => by by_cases h : α ∈ C <;> simp [h]
    rw [htsum_sub, ← MeasureTheory.lintegral_sum_measure]
    change ∫⁻ t : K, ‖gfun t‖ₑ ∂(MeasureTheory.Measure.sum
      fun α : C => α.1.1.withDensity (νtot.rnDeriv α.1.1)) < ∞
    rw [← hνtot_eq_sum]
    exact hg_int.2
  let F : Ω →₁[μ] H := (MeasureTheory.memLp_one_iff_integrable.mpr hF_int).toLp Ffun
  refine ⟨F, ?_⟩
  ext x
  rw [hΛ_repr x]
  change ∫ p : Ω, inner ℝ (F p) (x p.2) ∂μ = ∫ t : K, inner ℝ (gfun t) (x t) ∂νtot
  have hx_meas : Measurable (fun p : Ω => x p.2) :=
    x.continuous.measurable.comp (md_measurable_from_sigma fun _ => measurable_id)
  have hF_congr : (fun p : Ω => inner ℝ (F p) (x p.2)) =ᵐ[μ] (fun p : Ω => inner ℝ (Ffun p) (x p.2)) :=
    (MeasureTheory.memLp_one_iff_integrable.mpr hF_int).coeFn_toLp.mono fun p hp => by
      dsimp only [F]; rw [hp]
  rw [MeasureTheory.integral_congr_ae hF_congr]
  dsimp only [μ, md_sumMeasure]
  rw [MeasureTheory.integral_sum_measure (by
    refine (hF_int.norm.mul_const ‖x‖).mono'
      (md_aestronglyMeasurable_inner hF_meas.aestronglyMeasurable hx_meas.aestronglyMeasurable) ?_
    filter_upwards with p; rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x p.2) (norm_nonneg _)))]
  have hterm_x : ∀ α : ℳ, ∫ p : Ω, inner ℝ (Ffun p) (x p.2) ∂(α.1.map (Sigma.mk α)) =
      if α ∈ C then ∫ t : K, inner ℝ (gfun t) (x t) ∂(ρac α) else 0 := fun α => by
    have hmeas_in : MeasureTheory.AEStronglyMeasurable
        (fun p : Ω => inner ℝ (Ffun p) (x p.2)) (α.1.map (Sigma.mk α)) :=
      md_aestronglyMeasurable_inner hF_meas.aestronglyMeasurable hx_meas.aestronglyMeasurable
    rw [MeasureTheory.integral_map (md_sigma_embedding α).measurable.aemeasurable hmeas_in]
    dsimp only [Ffun]
    by_cases hα : α ∈ C
    · simp only [hα, ↓reduceIte]
      haveI := hℳ_isProb α
      rw [integral_withDensity_eq_integral_toReal_smul
        (MeasureTheory.Measure.measurable_rnDeriv νtot α.1)
        (MeasureTheory.Measure.rnDeriv_lt_top νtot α.1)]
      refine MeasureTheory.integral_congr_ae <| Filter.Eventually.of_forall fun t => by
        dsimp only
        rw [inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
    · simp only [hα, ↓reduceIte, inner_zero_left, MeasureTheory.integral_zero]
  have htsum_sub_x : (∑' α : ℳ, if α ∈ C then ∫ t : K, inner ℝ (gfun t) (x t) ∂(ρac α) else 0) =
      ∑' α : C, ∫ t : K, inner ℝ (gfun t) (x t) ∂(ρac α.1) := by
    rw [tsum_subtype C (fun α : ℳ => ∫ t : K, inner ℝ (gfun t) (x t) ∂(ρac α))]
    exact tsum_congr fun α => by by_cases h : α ∈ C <;> simp [h]
  rw [tsum_congr hterm_x, htsum_sub_x]
  conv_rhs => rw [hνtot_eq_sum]
  refine (MeasureTheory.integral_sum_measure ?_).symm
  rw [← hνtot_eq_sum]
  exact (hg_int.norm.mul_const ‖x‖).mono'
    (md_aestronglyMeasurable_inner hg_meas.aestronglyMeasurable x.continuous.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x t) (norm_nonneg _)))

/-- Step F: `2 ≤ Module.rank ℝ (Ω →₁[μ] ℝ)` from `Nontrivial K` via two distinct Dirac measures. -/
private theorem md_disj_rank_ge_two {K : Type u} [TopologicalSpace K] [T2Space K] [Nontrivial K]
    [MeasurableSpace K] [BorelSpace K] {ℳ : Set (MeasureTheory.Measure K)}
    (hℳ_isProb : ∀ α : ℳ, MeasureTheory.IsProbabilityMeasure α.1)
    (hℳ_complete : ∀ ρ : MeasureTheory.Measure K, ρ.Regular → MeasureTheory.IsFiniteMeasure ρ →
      (∀ α : ℳ, ρ ⟂ₘ α.1) → ρ = 0) :
    (2 : Cardinal) ≤ Module.rank ℝ ((Σ _ : ℳ, K) →₁[md_sumMeasure ℳ] ℝ) := by
  classical
  let Ω := Σ _ : ℳ, K
  let μ := md_sumMeasure ℳ
  obtain ⟨t₁, t₂, hne⟩ := exists_pair_ne K
  have hex_atom : ∀ t : K, ∃ α : ℳ, 0 < α.1 ({t} : Set K) := fun t => by
    by_contra hno; push Not at hno
    have hdir_reg : (MeasureTheory.Measure.dirac t).Regular := by
      haveI : (MeasureTheory.Measure.dirac t).OuterRegular := ⟨fun A hA r hr => by
        by_cases htA : t ∈ A
        · refine ⟨Set.univ, Set.subset_univ A, isOpen_univ, ?_⟩
          simpa [MeasureTheory.Measure.dirac_apply_of_mem htA] using hr
        · refine ⟨{t}ᶜ, fun s hs hst => htA (by rw [Set.mem_singleton_iff] at hst; rwa [← hst]),
            isClosed_singleton.isOpen_compl, ?_⟩
          have h0 : MeasureTheory.Measure.dirac t A = 0 := by
            rw [MeasureTheory.Measure.dirac_apply' _ hA]; exact Set.indicator_of_notMem htA _
          have h1 : MeasureTheory.Measure.dirac t ({t}ᶜ : Set K) = 0 := by
            rw [MeasureTheory.Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]
            exact Set.indicator_of_notMem (by simp) _
          rw [h0] at hr; rwa [h1]⟩
      exact ⟨fun U hU r hr => by
        by_cases htU : t ∈ U
        · refine ⟨{t}, Set.singleton_subset_iff.mpr htU, isCompact_singleton, ?_⟩
          simpa [MeasureTheory.Measure.dirac_apply_of_mem htU] using hr
        · have h0 : MeasureTheory.Measure.dirac t U = 0 := by
            rw [MeasureTheory.Measure.dirac_apply' _ hU.measurableSet]
            exact Set.indicator_of_notMem htU _
          rw [h0] at hr; exact absurd hr (not_lt_of_ge zero_le)⟩
    have hdir_sing : ∀ α : ℳ, MeasureTheory.Measure.dirac t ⟂ₘ α.1 := fun α =>
      ⟨{t}ᶜ, (measurableSet_singleton t).compl, by simp, by
        rw [compl_compl]; exact le_antisymm (hno α) zero_le⟩
    have h0 := hℳ_complete (MeasureTheory.Measure.dirac t) hdir_reg inferInstance hdir_sing
    have h1 : (MeasureTheory.Measure.dirac t) Set.univ = 1 := by simp
    rw [h0, MeasureTheory.Measure.coe_zero, Pi.zero_apply] at h1
    exact zero_ne_one h1
  obtain ⟨α₁, hα₁⟩ := hex_atom t₁
  obtain ⟨α₂, hα₂⟩ := hex_atom t₂
  let p₁ : Ω := ⟨α₁, t₁⟩
  let p₂ : Ω := ⟨α₂, t₂⟩
  have hp_ne : p₁ ≠ p₂ := fun h => hne (congrArg Sigma.snd h)
  have hmeas_pt : ∀ p : Ω, MeasurableSet ({p} : Set Ω) := fun p => by
    rw [md_measurableSet_sigma]; intro β
    by_cases hEq : β = p.1
    · subst hEq
      have : Sigma.mk (β := fun _ : ℳ => K) p.1 ⁻¹' ({p} : Set Ω) = {p.2} := by
        ext t; simp [Sigma.ext_iff]
      rw [this]; exact measurableSet_singleton p.2
    · have : Sigma.mk (β := fun _ : ℳ => K) β ⁻¹' ({p} : Set Ω) = ∅ := by
        ext t
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h; exact hEq (congrArg Sigma.fst h)
      rw [this]; exact MeasurableSet.empty
  have hμ_pt : ∀ (α : ℳ) (t : K), μ ({⟨α, t⟩} : Set Ω) = α.1 {t} := fun α t => by
    dsimp only [μ, md_sumMeasure]
    rw [MeasureTheory.Measure.sum_apply _ (hmeas_pt ⟨α, t⟩), tsum_eq_single α]
    · rw [MeasureTheory.Measure.map_apply (md_sigma_embedding α).measurable (hmeas_pt ⟨α, t⟩)]
      have : Sigma.mk α ⁻¹' ({⟨α, t⟩} : Set Ω) = {t} := by ext s; simp
      rw [this]
    · intro β hβ
      rw [MeasureTheory.Measure.map_apply (md_sigma_embedding β).measurable (hmeas_pt ⟨α, t⟩)]
      have : Sigma.mk β ⁻¹' ({⟨α, t⟩} : Set Ω) = ∅ := by ext s; simp [hβ]
      rw [this, MeasureTheory.measure_empty]
  have h1fin : μ ({p₁} : Set Ω) ≠ ∞ := by
    rw [hμ_pt]; haveI := hℳ_isProb α₁; exact MeasureTheory.measure_ne_top _ _
  have h2fin : μ ({p₂} : Set Ω) ≠ ∞ := by
    rw [hμ_pt]; haveI := hℳ_isProb α₂; exact MeasureTheory.measure_ne_top _ _
  let f₁ : Ω →₁[μ] ℝ := MeasureTheory.indicatorConstLp 1 (hmeas_pt p₁) h1fin (1 : ℝ)
  let f₂ : Ω →₁[μ] ℝ := MeasureTheory.indicatorConstLp 1 (hmeas_pt p₂) h2fin (1 : ℝ)
  have hli : LinearIndependent ℝ ![f₁, f₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let gcomb : Ω →₁[μ] ℝ := c 0 • f₁ + c 1 • f₂
    have h0 : gcomb = 0 := by simpa [gcomb, Fin.sum_univ_two] using hc
    have hae : (gcomb : Ω → ℝ) =ᵐ[μ] 0 := by
      rw [h0]; exact MeasureTheory.Lp.coeFn_zero ℝ 1 μ
    have hcomb : ∀ᵐ p ∂μ, c 0 * ({p₁} : Set Ω).indicator (fun _ => (1 : ℝ)) p +
        c 1 * ({p₂} : Set Ω).indicator (fun _ => (1 : ℝ)) p = 0 := by
      filter_upwards [hae, MeasureTheory.Lp.coeFn_add (c 0 • f₁) (c 1 • f₂),
        MeasureTheory.Lp.coeFn_smul (c 0) f₁, MeasureTheory.Lp.coeFn_smul (c 1) f₂,
        MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hmeas_pt p₁) (hμs := h1fin) (c := (1 : ℝ)),
        MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hmeas_pt p₂) (hμs := h2fin) (c := (1 : ℝ))]
        with p h0' ha hs1 hs2 hi1 hi2
      change (c 0 • f₁ + c 1 • f₂) p = (0 : Ω → ℝ) p at h0'
      rw [ha, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hi1, hi2, Pi.zero_apply] at h0'
      exact h0'
    have hc0 : c 0 = 0 := by
      by_contra hne0
      have hsub : ({p₁} : Set Ω) ⊆ {p : Ω | ¬ (c 0 * ({p₁} : Set Ω).indicator (fun _ => (1 : ℝ)) p +
          c 1 * ({p₂} : Set Ω).indicator (fun _ => (1 : ℝ)) p = 0)} := by
        intro p hp; rw [Set.mem_singleton_iff.mp hp]; simp [hp_ne, hne0]
      have hpos1 : 0 < μ {p₁} := by rw [hμ_pt]; exact hα₁
      exact hpos1.ne' (le_antisymm
        ((MeasureTheory.measure_mono hsub).trans_eq (MeasureTheory.ae_iff.mp hcomb)) zero_le)
    have hc1 : c 1 = 0 := by
      by_contra hne1
      have hsub : ({p₂} : Set Ω) ⊆ {p : Ω | ¬ (c 0 * ({p₁} : Set Ω).indicator (fun _ => (1 : ℝ)) p +
          c 1 * ({p₂} : Set Ω).indicator (fun _ => (1 : ℝ)) p = 0)} := by
        intro p hp; rw [Set.mem_singleton_iff.mp hp]; simp [hp_ne.symm, hne1]
      have hpos2 : 0 < μ {p₂} := by rw [hμ_pt]; exact hα₂
      exact hpos2.ne' (le_antisymm
        ((MeasureTheory.measure_mono hsub).trans_eq (MeasureTheory.ae_iff.mp hcomb)) zero_le)
    intro i; fin_cases i; exacts [hc0, hc1]
  have hrank := hli.cardinal_lift_le_rank
  rw [Cardinal.lift_uzero] at hrank
  simpa using hrank

/-- Theorem 4.5 (`CL-05(1)` isometric representation): for every compact Hausdorff `K` with
`Nontrivial K` and every finite-dimensional real Hilbert space `H` with `2 ≤ Module.rank ℝ H`,
there exists a positive measure space `(Ω, μ)` with `2 ≤ Module.rank ℝ (Ω →₁[μ] ℝ)` and a linear
isometric equivalence `StrongDual ℝ C(K, H) ≃ₗᵢ[ℝ] L₁(μ, H)` (realized in the proof by the
disjoint-sum positive measure witness `md_sumMeasure ℳ`). -/
theorem cl05_dual_CKH_isometry {K : Type u} {H : Type v} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [Nontrivial K] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H] (hH : (2 : Cardinal) ≤ Module.rank ℝ H) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω),
      Nonempty (StrongDual ℝ C(K, H) ≃ₗᵢ[ℝ] (Ω →₁[μ] H)) ∧
      (2 : Cardinal) ≤ Module.rank ℝ (Ω →₁[μ] ℝ) := by
  let _ := hH
  letI : MeasurableSpace K := borel K
  haveI : BorelSpace K := ⟨rfl⟩
  letI : MeasurableSpace H := borel H
  haveI : BorelSpace H := ⟨rfl⟩
  obtain ⟨ℳ, hℳ_reg, hℳ_isProb, hℳ_sing, hℳ_complete⟩ := md_exists_max_singular_regProb (K := K)
  let eFwd : ((Σ _ : ℳ, K) →₁[md_sumMeasure ℳ] H) ≃ₗᵢ[ℝ] StrongDual ℝ C(K, H) :=
    LinearIsometryEquiv.ofSurjective
      { toLinearMap := (md_dualEmbed (H := H) ℳ).toLinearMap
        norm_map' := md_dualEmbed_norm hℳ_reg hℳ_isProb hℳ_sing }
      (md_dualEmbed_surjective hℳ_isProb hℳ_sing hℳ_complete)
  exact ⟨Σ _ : ℳ, K, inferInstance, md_sumMeasure ℳ, ⟨eFwd.symm⟩,
    md_disj_rank_ge_two hℳ_isProb hℳ_complete⟩

/-- Theorem 4.5 (`CL-05(1)` exact second numerical index): for every compact Hausdorff `K` with
`Nontrivial K` and every finite-dimensional real Hilbert space `H` with `2 ≤ Module.rank ℝ H`,
`n'(C(K, H)*) = √(243/343)`. -/
theorem cl05_dual_CKH_exact_index {K H : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [Nontrivial K] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H] (hH : (2 : Cardinal) ≤ Module.rank ℝ H) :
    secondNumericalIndex (StrongDual ℝ C(K, H)) = Real.sqrt (243 / 343) := by
  obtain ⟨Ω, mΩ, μ, ⟨e⟩, hrank⟩ := cl05_dual_CKH_isometry (K := K) (H := H) hH
  rw [secondNumericalIndex_congr e]
  exact cl04_L1_exact_index hH hrank

/-! ### Corollary 4.6 (`CL-05(2)`): Strict Dual Separation `n'(C(K, H)*) - n'(C(K, H)) > 0.3416` -/

theorem sharp_const_sub_half_gt :
    (3416 : ℝ) / 10000 < Real.sqrt (243 / 343) - 1 / 2 := by
  have h1 : ((8416 : ℝ) / 10000) ^ 2 < 243 / 343 := by norm_num
  have h2 : (8416 : ℝ) / 10000 < Real.sqrt (243 / 343) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8416 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) h1
  linarith

/-- Corollary 4.6 (non-isolated `G_δ` branch): for every compact Hausdorff `K` with a non-isolated
`G_δ` point and every finite-dimensional real Hilbert `H` (`2 ≤ dim H`), `n'(C(K, H)*) = √(243/343) > 1/2 = n'(C(K, H))`
with strict gap `> 0.3416`. -/
theorem cl05_strict_dual_separation_gDelta {K H : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H] (hH : (2 : Cardinal) ≤ Module.rank ℝ H)
    {t₀ : K} (hgdelta : IsGδ ({t₀} : Set K)) (hnotiso : ¬ IsOpen ({t₀} : Set K)) :
    secondNumericalIndex (StrongDual ℝ C(K, H)) = Real.sqrt (243 / 343) ∧
    secondNumericalIndex C(K, H) = 1 / 2 ∧
    (3416 : ℝ) / 10000 < secondNumericalIndex (StrongDual ℝ C(K, H)) - secondNumericalIndex C(K, H) := by
  haveI : Nontrivial K := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have huniv : ({t₀} : Set K) = Set.univ := Set.eq_univ_of_forall fun t => Subsingleton.elim t t₀
    exact hnotiso (by rw [huniv]; exact isOpen_univ)
  have hdual := cl05_dual_CKH_exact_index (K := K) (H := H) hH
  have hprim := (nonIsolated_gDelta_gives_half (K := K) (H := H) hH hgdelta hnotiso).2
  refine ⟨hdual, hprim, ?_⟩
  rw [hdual, hprim]; exact sharp_const_sub_half_gt

/-- Corollary 4.6 (`CL-03(1)` retraction / constant-trace extension branch, covering `[0, 1]^κ`,
`{0, 1}^κ`, `α(κ)`, and the basically disconnected `F`-space `βL`, while excluding `βℕ`). -/
theorem cl05_strict_dual_separation_retraction {K H : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Nonempty K] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [FiniteDimensional ℝ H] (hH : (2 : Cardinal) ≤ Module.rank ℝ H)
    {F : Set K} (hF : IsClosed F) (hnotCStar : ¬ IsCStarEmbedded Fᶜ)
    (hExt :
      (∃ r : C(K, K), (∀ t, r t ∈ F) ∧ (∀ t ∈ F, r t = t)) ∨
      (∃ E : C(K, H) →L[ℝ] C(K, H),
        ‖E‖ ≤ 1 ∧ (∀ x t, t ∈ F → E x t = x t) ∧
        (∀ x (v : H), (∀ t ∈ F, x t = v) → ∀ t, E x t = v))) :
    secondNumericalIndex (StrongDual ℝ C(K, H)) = Real.sqrt (243 / 343) ∧
    secondNumericalIndex C(K, H) = 1 / 2 ∧
    (3416 : ℝ) / 10000 < secondNumericalIndex (StrongDual ℝ C(K, H)) - secondNumericalIndex C(K, H) := by
  haveI : Nontrivial K := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hnotCStar
    intro b _
    by_cases hemp : (Fᶜ : Set K).Nonempty
    · obtain ⟨t₀, ht₀⟩ := hemp
      refine ⟨ContinuousMap.const K (b ⟨t₀, ht₀⟩), fun t => ?_⟩
      simp [Subsingleton.elim t ⟨t₀, ht₀⟩]
    · exact ⟨0, fun t => absurd ⟨t.1, t.2⟩ hemp⟩
  have hdual := cl05_dual_CKH_exact_index (K := K) (H := H) hH
  have hprim := (cl03_retraction_criterion (K := K) (H := H) hH hF hnotCStar hExt).2
  refine ⟨hdual, hprim, ?_⟩
  rw [hdual, hprim]; exact sharp_const_sub_half_gt

/-- Concrete specialization of Corollary 4.6: `n'(C([0, 1], ℂ)_ℝ*) = √(243/343) > 1/2 = n'(C([0, 1], ℂ)_ℝ)`. -/
theorem cl05_unit_interval_complex_separation :
    secondNumericalIndex (StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℂ)) = Real.sqrt (243 / 343) ∧
    secondNumericalIndex C(Set.Icc (0 : ℝ) 1, ℂ) = 1 / 2 ∧
    (3416 : ℝ) / 10000 <
      secondNumericalIndex (StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℂ)) -
        secondNumericalIndex C(Set.Icc (0 : ℝ) 1, ℂ) := by
  have hC : (2 : Cardinal) ≤ Module.rank ℝ ℂ := by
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
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hgdelta : IsGδ ({t₀} : Set (Set.Icc (0 : ℝ) 1)) := isClosed_singleton.isGδ
  have hnotiso : ¬ IsOpen ({t₀} : Set (Set.Icc (0 : ℝ) 1)) := by
    intro hopen
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hball⟩ := hopen t₀ rfl
    let s : ℝ := min 1 (ε / 2)
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, min_le_left _ _⟩
    have hs_pos : 0 < s := lt_min zero_lt_one (half_pos hε)
    have hdist : dist (⟨s, hs_mem⟩ : Set.Icc (0 : ℝ) 1) t₀ < ε := by
      change |s - 0| < ε
      rw [sub_zero, abs_of_pos hs_pos]
      exact (min_le_right _ _).trans_lt (by linarith)
    have hEq : (⟨s, hs_mem⟩ : Set.Icc (0 : ℝ) 1) = t₀ := hball hdist
    have hs0 : s = 0 := congrArg Subtype.val hEq
    linarith
  exact cl05_strict_dual_separation_gDelta hC hgdelta hnotiso

end SecondNumericalIndexHilbertFunctionSpaces
