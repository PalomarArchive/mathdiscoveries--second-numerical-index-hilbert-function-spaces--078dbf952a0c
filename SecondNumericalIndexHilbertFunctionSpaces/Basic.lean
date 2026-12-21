/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexHilbertFunctionSpaces.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Core Properties of `numericalRadius`, `quotientNorm`, `secondNumericalIndex`, and Skew Parts

Provides:
- Seminorm/homogeneity lemmas for `numericalRadius` and `quotientNorm`;
- Lower and upper bound criteria for `secondNumericalIndex` and isometric invariance
  `secondNumericalIndex_congr`;
- Small-`s` quadratic criterion (`numericalRadius_le_of_norm_id_add_smul_le`);
- Hilbert-space `symPart`, `skewPart`, `IsSkewAdjoint` lemmas for arbitrary real Hilbert spaces;
- Extraction of an orthonormal pair from `2 ≤ Module.rank ℝ H` and an orthonormal sequence from
  `¬ FiniteDimensional ℝ H`.
-/

@[expose] public section

namespace SecondNumericalIndexHilbertFunctionSpaces

section NormedBasic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem normingPair_apply_le (T : X →L[ℝ] X) {x : X} {f : StrongDual ℝ X}
    (h : IsNormingPair x f) : |f (T x)| ≤ ‖T‖ := by
  have hf := f.le_opNorm (T x)
  have hx := T.le_opNorm x
  rw [Real.norm_eq_abs, h.2.1, one_mul] at hf
  rw [h.1, mul_one] at hx
  exact hf.trans hx

theorem numericalRadius_nonneg (T : X →L[ℝ] X) : 0 ≤ numericalRadius T :=
  Real.sSup_nonneg fun _ ⟨_, _, _, ha⟩ => ha ▸ abs_nonneg _

theorem le_numericalRadius (T : X →L[ℝ] X) {x : X} {f : StrongDual ℝ X}
    (h : IsNormingPair x f) : |f (T x)| ≤ numericalRadius T := by
  apply le_csSup
  · exact ⟨‖T‖, fun _ ⟨_, _, hy, ha⟩ => ha ▸ normingPair_apply_le T hy⟩
  · exact ⟨x, f, h, rfl⟩

theorem numericalRadius_le_of {T : X →L[ℝ] X} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x f, IsNormingPair x f → |f (T x)| ≤ C) : numericalRadius T ≤ C := by
  unfold numericalRadius
  by_cases hne :
      {a : ℝ | ∃ (x : X) (f : StrongDual ℝ X), IsNormingPair x f ∧ a = |f (T x)|}.Nonempty
  · exact csSup_le hne fun _ ⟨x, f, hx, ha⟩ => ha ▸ h x f hx
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hC

theorem numericalRadius_le_norm (T : X →L[ℝ] X) : numericalRadius T ≤ ‖T‖ :=
  numericalRadius_le_of (norm_nonneg T) fun _ _ h => normingPair_apply_le T h

theorem numericalRadius_zero : numericalRadius (0 : X →L[ℝ] X) = 0 :=
  le_antisymm (numericalRadius_le_of le_rfl fun _ _ _ => by simp) (numericalRadius_nonneg _)

theorem numericalRadius_add_le (S T : X →L[ℝ] X) :
    numericalRadius (S + T) ≤ numericalRadius S + numericalRadius T := by
  refine numericalRadius_le_of
    (add_nonneg (numericalRadius_nonneg S) (numericalRadius_nonneg T)) fun x f h => ?_
  rw [add_apply, map_add]
  exact (abs_add_le _ _).trans (add_le_add (le_numericalRadius S h) (le_numericalRadius T h))

theorem numericalRadius_smul_le (c : ℝ) (T : X →L[ℝ] X) :
    numericalRadius (c • T) ≤ |c| * numericalRadius T := by
  refine numericalRadius_le_of
    (mul_nonneg (abs_nonneg c) (numericalRadius_nonneg T)) fun x f h => ?_
  rw [smul_apply, map_smul, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (le_numericalRadius T h) (abs_nonneg c)

theorem numericalRadius_smul (c : ℝ) (T : X →L[ℝ] X) :
    numericalRadius (c • T) = |c| * numericalRadius T := by
  refine le_antisymm (numericalRadius_smul_le c T) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · rw [abs_zero, zero_mul]
    exact numericalRadius_nonneg _
  · have h := numericalRadius_smul_le c⁻¹ (c • T)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at h
    have hc' : 0 < |c| := abs_pos.mpr hc
    calc |c| * numericalRadius T ≤ |c| * (|c|⁻¹ * numericalRadius (c • T)) :=
          mul_le_mul_of_nonneg_left h hc'.le
      _ = numericalRadius (c • T) := mul_inv_cancel_left₀ hc'.ne' _

theorem numericalRadius_neg (T : X →L[ℝ] X) : numericalRadius (-T) = numericalRadius T := by
  rw [← neg_one_smul ℝ T, numericalRadius_smul, abs_neg, abs_one, one_mul]

theorem quotientNorm_nonneg (T : X →L[ℝ] X) : 0 ≤ quotientNorm T :=
  Real.sInf_nonneg fun _ ⟨K, _, ha⟩ => ha ▸ norm_nonneg (T - K)

theorem quotientNorm_le {T K : X →L[ℝ] X} (hK : numericalRadius K = 0) :
    quotientNorm T ≤ ‖T - K‖ :=
  csInf_le ⟨0, fun _ ⟨S, _, ha⟩ => ha ▸ norm_nonneg (T - S)⟩ ⟨K, hK, rfl⟩

theorem quotientNorm_le_norm (T : X →L[ℝ] X) : quotientNorm T ≤ ‖T‖ := by
  simpa using quotientNorm_le (T := T) (K := 0) numericalRadius_zero

theorem le_quotientNorm {T : X →L[ℝ] X} {C : ℝ}
    (h : ∀ K : X →L[ℝ] X, numericalRadius K = 0 → C ≤ ‖T - K‖) : C ≤ quotientNorm T :=
  le_csInf ⟨‖T‖, 0, numericalRadius_zero, by simp⟩ fun _ ⟨K, hK, ha⟩ => ha ▸ h K hK

theorem numericalRadius_le_quotientNorm (T : X →L[ℝ] X) :
    numericalRadius T ≤ quotientNorm T := by
  refine le_quotientNorm fun K hK => ?_
  have h1 : numericalRadius T = numericalRadius ((T - K) + K) := by rw [sub_add_cancel]
  have h2 := numericalRadius_add_le (T - K) K
  have h3 := numericalRadius_le_norm (T - K)
  linarith

theorem quotientNorm_smul (c : ℝ) (T : X →L[ℝ] X) :
    quotientNorm (c • T) = |c| * quotientNorm T := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, abs_zero, zero_mul]
    refine le_antisymm ?_ (quotientNorm_nonneg _)
    simpa using quotientNorm_le (T := (0 : X →L[ℝ] X)) (K := 0) numericalRadius_zero
  · have hc' : 0 < |c| := abs_pos.mpr hc
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' hc']
      refine le_quotientNorm fun K hK => ?_
      have hK' : numericalRadius (c • K) = 0 := by
        rw [numericalRadius_smul, hK, mul_zero]
      have hq := quotientNorm_le (T := c • T) hK'
      rw [← smul_sub, norm_smul, Real.norm_eq_abs] at hq
      exact (div_le_iff₀' hc').mpr hq
    · refine le_quotientNorm fun K hK => ?_
      have hK' : numericalRadius (c⁻¹ • K) = 0 := by
        rw [numericalRadius_smul, hK, mul_zero]
      have hq := quotientNorm_le (T := T) hK'
      have hmul : |c| * ‖T - c⁻¹ • K‖ = ‖c • T - K‖ := by
        rw [← Real.norm_eq_abs, ← norm_smul, smul_sub, smul_smul, mul_inv_cancel₀ hc, one_smul]
      linarith [mul_le_mul_of_nonneg_left hq hc'.le]

theorem exists_normingPair [Nontrivial X] :
    ∃ (x : X) (f : StrongDual ℝ X), IsNormingPair x f := by
  obtain ⟨x, hx⟩ := exists_norm_eq X (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨f, hf, hfx⟩ := exists_dual_vector' ℝ x
  exact ⟨x, f, hx, hf, hfx.trans hx⟩

theorem quotientNorm_id [Nontrivial X] :
    quotientNorm (ContinuousLinearMap.id ℝ X) = 1 := by
  refine le_antisymm ?_ ?_
  · calc quotientNorm (ContinuousLinearMap.id ℝ X) ≤ ‖ContinuousLinearMap.id ℝ X‖ :=
          quotientNorm_le_norm _
      _ = 1 := ContinuousLinearMap.norm_id
  · obtain ⟨x, f, h⟩ := exists_normingPair (X := X)
    refine le_quotientNorm fun K hK => ?_
    have hKf : f (K x) = 0 := abs_nonpos_iff.mp ((le_numericalRadius K h).trans_eq hK)
    have hle := normingPair_apply_le (ContinuousLinearMap.id ℝ X - K) h
    simpa [h.2.2, hKf] using hle

theorem secondNumericalIndex_nonneg (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    0 ≤ secondNumericalIndex X :=
  Real.sInf_nonneg fun _ ⟨T, _, ha⟩ => ha ▸ numericalRadius_nonneg T

theorem secondNumericalIndex_le {T : X →L[ℝ] X} (hT : quotientNorm T = 1) :
    secondNumericalIndex X ≤ numericalRadius T :=
  csInf_le ⟨0, fun _ ⟨S, _, ha⟩ => ha ▸ numericalRadius_nonneg S⟩ ⟨T, hT, rfl⟩

theorem secondNumericalIndex_le_one [Nontrivial X] :
    secondNumericalIndex X ≤ 1 := by
  have hid : numericalRadius (ContinuousLinearMap.id ℝ X) ≤ 1 := by
    calc numericalRadius (ContinuousLinearMap.id ℝ X) ≤ ‖ContinuousLinearMap.id ℝ X‖ :=
          numericalRadius_le_norm _
      _ = 1 := ContinuousLinearMap.norm_id
  exact (secondNumericalIndex_le quotientNorm_id).trans hid

theorem secondNumericalIndex_le_div {T : X →L[ℝ] X} (hpos : 0 < quotientNorm T) :
    secondNumericalIndex X ≤ numericalRadius T / quotientNorm T := by
  set q := quotientNorm T
  have h1 : quotientNorm (q⁻¹ • T) = 1 := by
    rw [quotientNorm_smul, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have h := secondNumericalIndex_le h1
  rw [numericalRadius_smul, abs_inv, abs_of_pos hpos, inv_mul_eq_div] at h
  exact h

theorem le_secondNumericalIndex [Nontrivial X] {c : ℝ}
    (h : ∀ T : X →L[ℝ] X, c * quotientNorm T ≤ numericalRadius T) :
    c ≤ secondNumericalIndex X := by
  refine le_csInf ⟨numericalRadius (ContinuousLinearMap.id ℝ X),
      ContinuousLinearMap.id ℝ X, quotientNorm_id, rfl⟩ ?_
  rintro a ⟨T, hT, rfl⟩
  have h' := h T
  rw [hT, mul_one] at h'
  exact h'

theorem le_secondNumericalIndex_of_residual [Nontrivial X] {M : ℝ} (hM : 0 < M)
    (h : ∀ T : X →L[ℝ] X, ∃ W : X →L[ℝ] X, numericalRadius W = 0 ∧ ‖T - W‖ ≤ M * numericalRadius T) :
    M⁻¹ ≤ secondNumericalIndex X := by
  refine le_secondNumericalIndex fun T => ?_
  obtain ⟨W, hW, hbound⟩ := h T
  have hq : quotientNorm T ≤ M * numericalRadius T :=
    (quotientNorm_le hW).trans hbound
  calc M⁻¹ * quotientNorm T ≤ M⁻¹ * (M * numericalRadius T) :=
        mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hM.le)
    _ = numericalRadius T := inv_mul_cancel_left₀ hM.ne' _

/-- Small-`s` quadratic criterion for `numericalRadius T ≤ a`. -/
theorem numericalRadius_le_of_norm_id_add_smul_le {T : X →L[ℝ] X} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hplus : ∀ s : ℝ, 0 < s →
      ‖ContinuousLinearMap.id ℝ X + s • T‖ ≤ Real.sqrt (1 + 2 * a * s + b * s ^ 2))
    (hminus : ∀ s : ℝ, 0 < s →
      ‖ContinuousLinearMap.id ℝ X - s • T‖ ≤ Real.sqrt (1 + 2 * a * s + b * s ^ 2)) :
    numericalRadius T ≤ a := by
  refine numericalRadius_le_of ha fun x f hpair => ?_
  by_contra hgt
  push Not at hgt
  set c := f (T x)
  set δ := |c| - a
  have hδ : 0 < δ := sub_pos.mpr hgt
  set s := δ / (b + 1)
  have hs : 0 < s := div_pos hδ (by linarith)
  have hrad : 0 ≤ 1 + 2 * a * s + b * s ^ 2 := by positivity
  have hstep : 1 + s * |c| ≤ Real.sqrt (1 + 2 * a * s + b * s ^ 2) := by
    by_cases hc : 0 ≤ c
    · rw [abs_of_nonneg hc]
      have h1 := normingPair_apply_le (ContinuousLinearMap.id ℝ X + s • T) hpair
      have h2 : f ((ContinuousLinearMap.id ℝ X + s • T) x) = 1 + s * c := by
        simp [hpair.2.2, c]
      rw [h2] at h1
      exact (le_abs_self _).trans (h1.trans (hplus s hs))
    · push Not at hc
      rw [abs_of_neg hc]
      have h1 := normingPair_apply_le (ContinuousLinearMap.id ℝ X - s • T) hpair
      have h2 : f ((ContinuousLinearMap.id ℝ X - s • T) x) = 1 + s * (-c) := by
        simp [hpair.2.2, c, sub_eq_add_neg]
      rw [h2] at h1
      exact (le_abs_self _).trans (h1.trans (hminus s hs))
  have hsq : (1 + s * |c|) ^ 2 ≤ 1 + 2 * a * s + b * s ^ 2 := by
    calc (1 + s * |c|) ^ 2 ≤ (Real.sqrt (1 + 2 * a * s + b * s ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hstep 2
      _ = 1 + 2 * a * s + b * s ^ 2 := Real.sq_sqrt hrad
  have hlin : 2 * δ * s ≤ b * s ^ 2 := by
    have : 0 ≤ s ^ 2 * |c| ^ 2 := by positivity
    nlinarith
  have hdiv : 2 * δ ≤ b * s := by
    have : (2 * δ) * s ≤ (b * s) * s := by nlinarith
    exact le_of_mul_le_mul_right this hs
  have hbs : b * s < δ := by
    dsimp only [s]
    rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < b + 1)]
    nlinarith
  linarith

/-- Linear small-`s` criterion (used for direct duality-free `L₁` witness bounds). -/
theorem numericalRadius_le_of_norm_id_add_smul_linear {T : X →L[ℝ] X} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hplus : ∀ s : ℝ, 0 < s →
      ‖ContinuousLinearMap.id ℝ X + s • T‖ ≤ 1 + a * s + b * s ^ 2)
    (hminus : ∀ s : ℝ, 0 < s →
      ‖ContinuousLinearMap.id ℝ X - s • T‖ ≤ 1 + a * s + b * s ^ 2) :
    numericalRadius T ≤ a := by
  refine numericalRadius_le_of ha fun x f hpair => ?_
  by_contra hgt
  push Not at hgt
  set c := f (T x)
  set δ := |c| - a
  have hδ : 0 < δ := sub_pos.mpr hgt
  set s := δ / (2 * (b + 1))
  have hs : 0 < s := div_pos hδ (by linarith)
  have hstep : 1 + s * |c| ≤ 1 + a * s + b * s ^ 2 := by
    by_cases hc : 0 ≤ c
    · rw [abs_of_nonneg hc]
      have h1 := normingPair_apply_le (ContinuousLinearMap.id ℝ X + s • T) hpair
      have h2 : f ((ContinuousLinearMap.id ℝ X + s • T) x) = 1 + s * c := by
        simp [hpair.2.2, c]
      rw [h2] at h1
      exact (le_abs_self _).trans (h1.trans (hplus s hs))
    · push Not at hc
      rw [abs_of_neg hc]
      have h1 := normingPair_apply_le (ContinuousLinearMap.id ℝ X - s • T) hpair
      have h2 : f ((ContinuousLinearMap.id ℝ X - s • T) x) = 1 + s * (-c) := by
        simp [hpair.2.2, c, sub_eq_add_neg]
      rw [h2] at h1
      exact (le_abs_self _).trans (h1.trans (hminus s hs))
  have hdiv : δ ≤ b * s := by
    have : δ * s ≤ (b * s) * s := by nlinarith
    exact le_of_mul_le_mul_right this hs
  have hbs : b * s < δ := by
    dsimp only [s]
    rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (b + 1))]
    nlinarith
  linarith

end NormedBasic

section Isometry

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Conjugation by a linear isometric equivalence. -/
noncomputable def conjOperator (e : X ≃ₗᵢ[ℝ] Y) : (X →L[ℝ] X) ≃ₗᵢ[ℝ] (Y →L[ℝ] Y) where
  toFun T := ((e : X →L[ℝ] Y).comp T).comp (e.symm : Y →L[ℝ] X)
  invFun S := ((e.symm : Y →L[ℝ] X).comp S).comp (e : X →L[ℝ] Y)
  map_add' _ _ := by ext y; simp
  map_smul' _ _ := by ext y; simp
  left_inv _ := by ext x; simp
  right_inv _ := by ext y; simp
  norm_map' T := by
    change ‖((e : X →L[ℝ] Y).comp T).comp (e.symm : Y →L[ℝ] X)‖ = ‖T‖
    rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,
      ContinuousLinearMap.opNorm_linearIsometryEquiv_comp]

theorem numericalRadius_conjOperator (e : X ≃ₗᵢ[ℝ] Y) (T : X →L[ℝ] X) :
    numericalRadius (conjOperator e T) = numericalRadius T := by
  unfold numericalRadius
  congr 1
  ext a
  constructor
  · rintro ⟨y, g, ⟨hy, hg, hgy⟩, rfl⟩
    refine ⟨e.symm y, g.comp (e : X →L[ℝ] Y), ⟨?_, ?_, ?_⟩, rfl⟩
    · rw [e.symm.norm_map, hy]
    · rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, hg]
    · change g (e (e.symm y)) = 1
      rw [e.apply_symm_apply, hgy]
  · rintro ⟨x, f, ⟨hx, hf, hfx⟩, rfl⟩
    refine ⟨e x, f.comp (e.symm : Y →L[ℝ] X), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [e.norm_map, hx]
    · rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, hf]
    · change f (e.symm (e x)) = 1
      rw [e.symm_apply_apply, hfx]
    · change |f (T x)| = |f (e.symm (e (T (e.symm (e x)))))|
      rw [e.symm_apply_apply, e.symm_apply_apply]

theorem quotientNorm_conjOperator (e : X ≃ₗᵢ[ℝ] Y) (T : X →L[ℝ] X) :
    quotientNorm (conjOperator e T) = quotientNorm T := by
  unfold quotientNorm
  congr 1
  ext a
  constructor
  · rintro ⟨K, hK, rfl⟩
    refine ⟨(conjOperator e).symm K, ?_, ?_⟩
    · rw [← numericalRadius_conjOperator e, LinearIsometryEquiv.apply_symm_apply]
      exact hK
    · rw [← LinearIsometryEquiv.norm_map (conjOperator e) (T - (conjOperator e).symm K),
        map_sub, LinearIsometryEquiv.apply_symm_apply]
  · rintro ⟨K, hK, rfl⟩
    refine ⟨conjOperator e K, ?_, ?_⟩
    · rw [numericalRadius_conjOperator]
      exact hK
    · rw [← map_sub, LinearIsometryEquiv.norm_map]

theorem secondNumericalIndex_congr (e : X ≃ₗᵢ[ℝ] Y) :
    secondNumericalIndex X = secondNumericalIndex Y := by
  unfold secondNumericalIndex
  congr 1
  ext a
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨conjOperator e T, by rw [quotientNorm_conjOperator, hT],
      (numericalRadius_conjOperator e T).symm⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨(conjOperator e).symm S, ?_, ?_⟩
    · rw [← quotientNorm_conjOperator e, LinearIsometryEquiv.apply_symm_apply, hS]
    · rw [← numericalRadius_conjOperator e, LinearIsometryEquiv.apply_symm_apply]

end Isometry

section HilbertHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem isSkewAdjoint_iff_adjoint_eq_neg (L : H →L[ℝ] H) :
    IsSkewAdjoint L ↔ ContinuousLinearMap.adjoint L = -L := by
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
    exact h u v
  · intro h u v
    calc inner ℝ u (L v) = inner ℝ ((ContinuousLinearMap.adjoint L) u) v :=
          (ContinuousLinearMap.adjoint_inner_left L v u).symm
      _ = inner ℝ ((-L) u) v := by rw [h]
      _ = -inner ℝ (L u) v := by rw [neg_apply, inner_neg_left]

omit [CompleteSpace H] in
theorem inner_self_eq_zero_of_isSkewAdjoint {L : H →L[ℝ] H}
    (hL : IsSkewAdjoint L) (u : H) : inner ℝ u (L u) = 0 := by
  linarith [hL u u, real_inner_comm u (L u)]

omit [CompleteSpace H] in
theorem isSkewAdjoint_of_inner_self_eq_zero {L : H →L[ℝ] H}
    (h : ∀ u : H, inner ℝ u (L u) = 0) : IsSkewAdjoint L := by
  intro u v
  have huv := h (u + v)
  have hu := h u
  have hv := h v
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hu, hv] at huv
  linarith [real_inner_comm v (L u)]

/-- Symmetric part `(1/2) (A + A†)` on an arbitrary real Hilbert space. -/
noncomputable def symPart (A : H →L[ℝ] H) : H →L[ℝ] H :=
  (1 / 2 : ℝ) • (A + ContinuousLinearMap.adjoint A)

/-- Skew-symmetric part `(1/2) (A - A†)` on an arbitrary real Hilbert space. -/
noncomputable def skewPart (A : H →L[ℝ] H) : H →L[ℝ] H :=
  (1 / 2 : ℝ) • (A - ContinuousLinearMap.adjoint A)

theorem symPart_add_skewPart (A : H →L[ℝ] H) : symPart A + skewPart A = A := by
  ext u
  simp only [symPart, skewPart, add_apply, smul_apply, sub_apply]
  rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ (A u), smul_smul]
  norm_num

theorem sub_skewPart (A : H →L[ℝ] H) : A - skewPart A = symPart A :=
  sub_eq_of_eq_add (symPart_add_skewPart A).symm

theorem isSkewAdjoint_skewPart (A : H →L[ℝ] H) : IsSkewAdjoint (skewPart A) := by
  intro u v
  simp only [skewPart, smul_apply, sub_apply,
    inner_smul_right, inner_smul_left, inner_sub_right, inner_sub_left,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left,
    RCLike.conj_to_real]
  ring

theorem skewPart_eq_self_of_isSkewAdjoint {L : H →L[ℝ] H} (hL : IsSkewAdjoint L) :
    skewPart L = L := by
  have hadj := (isSkewAdjoint_iff_adjoint_eq_neg L).mp hL
  ext u
  simp only [skewPart, hadj, sub_neg_eq_add, smul_apply, add_apply]
  rw [← two_smul ℝ (L u), smul_smul]
  norm_num

theorem norm_skewPart_le (A : H →L[ℝ] H) : ‖skewPart A‖ ≤ ‖A‖ := by
  dsimp only [skewPart]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h1 : ‖A - ContinuousLinearMap.adjoint A‖ ≤ ‖A‖ + ‖ContinuousLinearMap.adjoint A‖ :=
    norm_sub_le _ _
  have h2 : ‖ContinuousLinearMap.adjoint A‖ = ‖A‖ := LinearIsometryEquiv.norm_map _ A
  linarith

theorem symPart_inner_comm (A : H →L[ℝ] H) (u v : H) :
    inner ℝ u (symPart A v) = inner ℝ (symPart A u) v := by
  simp only [symPart, smul_apply, add_apply,
    inner_smul_right, inner_smul_left, inner_add_right, inner_add_left,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left,
    RCLike.conj_to_real]
  ring

theorem inner_symPart_self (A : H →L[ℝ] H) (u : H) :
    inner ℝ u (symPart A u) = inner ℝ u (A u) := by
  simp only [symPart, smul_apply, add_apply,
    inner_smul_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm (A u) u]
  ring

omit [CompleteSpace H] in
theorem symPart_opNorm_le_of_quad {S : H →L[ℝ] H} (hsym : ∀ u v, inner ℝ u (S v) = inner ℝ (S u) v)
    {M : ℝ} (hM : 0 ≤ M) (hquad : ∀ u : H, ‖u‖ = 1 → |inner ℝ u (S u)| ≤ M) :
    ‖S‖ ≤ M := by
  have hq : ∀ x : H, |inner ℝ x (S x)| ≤ M * ‖x‖ ^ 2 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      set u := ‖x‖⁻¹ • x
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxn), inv_mul_cancel₀ hxn.ne']
      have h1 := hquad u hu
      have h2 : inner ℝ u (S u) = ‖x‖⁻¹ ^ 2 * inner ℝ x (S x) := by
        simp only [u, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        ring
      rw [h2, abs_mul, abs_of_nonneg (sq_nonneg _)] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖x‖)
      have hcancel : ‖x‖ ^ 2 * (‖x‖⁻¹ ^ 2 * |inner ℝ x (S x)|) = |inner ℝ x (S x)| := by
        field_simp [hxn.ne']
      linarith
  refine ContinuousLinearMap.opNorm_le_bound S hM fun u => ?_
  by_cases hSu : S u = 0
  · rw [hSu, norm_zero]
    exact mul_nonneg hM (norm_nonneg u)
  · by_cases hu : u = 0
    · simp [hu]
    · have hSu_pos : 0 < ‖S u‖ := norm_pos_iff.mpr hSu
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      set t := Real.sqrt (‖S u‖ / ‖u‖)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hSu_pos hu_pos)
      have ht_sq : t ^ 2 = ‖S u‖ / ‖u‖ := Real.sq_sqrt (div_nonneg hSu_pos.le hu_pos.le)
      set a := t • u
      set b := t⁻¹ • S u
      have hpol : 4 * inner ℝ a (S b) = inner ℝ (a + b) (S (a + b)) - inner ℝ (a - b) (S (a - b)) := by
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
        have hba : inner ℝ b (S a) = inner ℝ a (S b) := by
          rw [hsym, real_inner_comm]
        linarith
      have hab : inner ℝ a (S b) = ‖S u‖ ^ 2 := by
        dsimp only [a, b]
        rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hsym]
        have : t * t⁻¹ = 1 := mul_inv_cancel₀ ht_pos.ne'
        calc t * (t⁻¹ * inner ℝ (S u) (S u)) = (t * t⁻¹) * inner ℝ (S u) (S u) := by ring
          _ = inner ℝ (S u) (S u) := by rw [this, one_mul]
          _ = ‖S u‖ ^ 2 := real_inner_self_eq_norm_sq (S u)
      have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
        rw [norm_add_sq_real, norm_sub_sq_real]; ring
      have hna : ‖a‖ ^ 2 = ‖S u‖ * ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, mul_pow, ht_sq]
        field_simp [hu_pos.ne']
      have hnb : ‖b‖ ^ 2 = ‖S u‖ * ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos), mul_pow, inv_pow, ht_sq]
        field_simp [hSu_pos.ne']
      have h4 : 4 * ‖S u‖ ^ 2 ≤ M * (‖a + b‖ ^ 2 + ‖a - b‖ ^ 2) := by
        have h1 := (abs_le.mp (hq (a + b))).2
        have h2 := (abs_le.mp (hq (a - b))).1
        linarith
      rw [hpar, hna, hnb] at h4
      have hle : ‖S u‖ * ‖S u‖ ≤ (M * ‖u‖) * ‖S u‖ := by nlinarith
      exact le_of_mul_le_mul_right hle hSu_pos

/-- Exact second numerical index of a nonzero real Hilbert space `H` is `1`. -/
theorem secondNumericalIndex_hilbert_eq_one [Nontrivial H] :
    secondNumericalIndex H = 1 := by
  refine le_antisymm secondNumericalIndex_le_one ?_
  have h := le_secondNumericalIndex_of_residual (X := H) zero_lt_one fun T => by
    refine ⟨skewPart T, ?_, ?_⟩
    · refine le_antisymm ?_ (numericalRadius_nonneg _)
      refine numericalRadius_le_of le_rfl fun x f hpair => ?_
      have hfx : ∀ y, f y = inner ℝ x y := by
        intro y
        have hnorm : ‖(InnerProductSpace.toDual ℝ H).symm f‖ = 1 := by
          rw [LinearIsometryEquiv.norm_map, hpair.2.1]
        have hinner : inner ℝ ((InnerProductSpace.toDual ℝ H).symm f) x = 1 := by
          simpa using hpair.2.2
        have hdiff : ‖(InnerProductSpace.toDual ℝ H).symm f - x‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hnorm, hpair.1, hinner]; norm_num
        have heq : (InnerProductSpace.toDual ℝ H).symm f = x := by
          have : ‖(InnerProductSpace.toDual ℝ H).symm f - x‖ = 0 := sq_eq_zero_iff.mp hdiff
          exact sub_eq_zero.mp (norm_eq_zero.mp this)
        rw [← heq]
        exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H)).symm
      rw [hfx, inner_self_eq_zero_of_isSkewAdjoint (isSkewAdjoint_skewPart T), abs_zero]
    · rw [sub_skewPart, one_mul]
      refine symPart_opNorm_le_of_quad (symPart_inner_comm T) (numericalRadius_nonneg T) fun u hu => ?_
      rw [inner_symPart_self]
      have hpair : IsNormingPair u (InnerProductSpace.toDual ℝ H u) := by
        refine ⟨hu, ?_, ?_⟩
        · rw [LinearIsometryEquiv.norm_map, hu]
        · rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq, hu]; norm_num
      simpa [InnerProductSpace.toDual_apply_apply] using le_numericalRadius T hpair
  simpa using h

omit [CompleteSpace H] in
/-- From `2 ≤ Module.rank ℝ H`, extract an orthonormal pair `e₁, e₂ ∈ H`. -/
theorem exists_orthonormal_pair_of_rank_ge_two (hH : (2 : Cardinal) ≤ Module.rank ℝ H) :
    ∃ e₁ e₂ : H, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ inner ℝ e₁ e₂ = 0 := by
  have h1 : (1 : Cardinal) < Module.rank ℝ H := lt_of_lt_of_le (by norm_num) hH
  have hnt : Nontrivial H := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h0 : Module.rank ℝ H = 0 := rank_subsingleton' ℝ H
    rw [h0] at h1
    exact not_lt_of_ge zero_le h1
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : H)
  have hv₁n : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁
  set e₁ := ‖v₁‖⁻¹ • v₁
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv₁n), inv_mul_cancel₀ hv₁n.ne']
  have hex : ∃ v₂ : H, v₂ ∉ Submodule.span ℝ ({e₁} : Set H) := by
    by_contra hall
    push Not at hall
    have htop : Submodule.span ℝ ({e₁} : Set H) = ⊤ :=
      eq_top_iff.mpr fun x _ => hall x
    have hle : Module.rank ℝ H ≤ 1 := by
      have hr : Module.rank ℝ H = Module.rank ℝ ↥(Submodule.span ℝ ({e₁} : Set H)) := by
        rw [htop]
        exact (LinearEquiv.rank_eq Submodule.topEquiv).symm
      rw [hr]
      simpa using rank_span_le (R := ℝ) ({e₁} : Set H)
    exact not_lt_of_ge hle h1
  obtain ⟨v₂, hv₂⟩ := hex
  set w := v₂ - (inner ℝ e₁ v₂) • e₁
  have hw0 : w ≠ 0 := by
    intro h0
    have : v₂ = (inner ℝ e₁ v₂) • e₁ := sub_eq_zero.mp h0
    apply hv₂
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  set e₂ := ‖w‖⁻¹ • w
  refine ⟨e₁, e₂, he₁, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
  · simp only [e₂, w, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, he₁]
    ring

omit [CompleteSpace H] in
/-- From `¬ FiniteDimensional ℝ H`, extract an orthonormal sequence `e : ℕ → H`. -/
theorem exists_orthonormal_seq_of_infinite_dim (hinf : ¬ FiniteDimensional ℝ H) :
    ∃ e : ℕ → H, (∀ n, ‖e n‖ = 1) ∧ ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0 := by
  have step : ∀ (n : ℕ) (f : Fin n → H),
      (∀ i, ‖f i‖ = 1) → (∀ i j, i ≠ j → inner ℝ (f i) (f j) = 0) →
      ∃ u : H, ‖u‖ = 1 ∧ ∀ i : Fin n, inner ℝ (f i) u = 0 := by
    intro n f hfn hfo
    have hex : ∃ v : H, v ∉ Submodule.span ℝ (Set.range f) := by
      by_contra hall
      push Not at hall
      have htop : Submodule.span ℝ (Set.range f) = ⊤ := eq_top_iff.mpr fun x _ => hall x
      have hfin : FiniteDimensional ℝ H :=
        Module.Finite.of_fg_top (htop ▸ Submodule.fg_span (Set.finite_range f))
      exact hinf hfin
    obtain ⟨v, hv⟩ := hex
    set w := v - ∑ i : Fin n, (inner ℝ (f i) v) • f i
    have hw0 : w ≠ 0 := by
      intro h0
      have hv_eq : v = ∑ i : Fin n, (inner ℝ (f i) v) • f i := sub_eq_zero.mp h0
      apply hv
      rw [hv_eq]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
    · intro i
      rw [inner_smul_right]
      have hwi : inner ℝ (f i) w = 0 := by
        dsimp only [w]
        rw [inner_sub_right, inner_sum]
        have hsum : ∑ j : Fin n, inner ℝ (f i) ((inner ℝ (f j) v) • f j) = inner ℝ (f i) v := by
          rw [Finset.sum_eq_single i]
          · rw [inner_smul_right, real_inner_self_eq_norm_sq, hfn i]; ring
          · intro j _ hji
            rw [inner_smul_right, hfo i j hji.symm, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        linarith
      rw [hwi, mul_zero]
  let Obj : ℕ → Type _ := fun n =>
    {f : Fin n → H // (∀ i, ‖f i‖ = 1) ∧ ∀ i j, i ≠ j → inner ℝ (f i) (f j) = 0}
  let nextObj : ∀ n, Obj n → Obj (n + 1) := fun n prev =>
    let hst := step n prev.1 prev.2.1 prev.2.2
    let u := Classical.choose hst
    let hu := Classical.choose_spec hst
    ⟨Fin.snoc prev.1 u,
      ⟨fun i => Fin.lastCases (by rw [Fin.snoc_last]; exact hu.1)
          (fun j => by rw [Fin.snoc_castSucc]; exact prev.2.1 j) i,
       fun i j => by
         refine Fin.lastCases ?_ (fun i' => ?_) i
         · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
           rw [Fin.snoc_last, Fin.snoc_castSucc, real_inner_comm]
           exact hu.2 j'
         · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) j
           · rw [Fin.snoc_castSucc, Fin.snoc_last]
             exact hu.2 i'
           · have hne : i' ≠ j' := fun heq => h (congrArg Fin.castSucc heq)
             rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
             exact prev.2.2 i' j' hne⟩⟩
  let build : ∀ n, Obj n := fun n =>
    Nat.rec ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩ nextObj n
  have build_succ : ∀ n (i : Fin n), (build (n + 1)).1 i.castSucc = (build n).1 i := fun n i => by
    show Fin.snoc (α := fun _ => H) (build n).1
        (Classical.choose (step n (build n).1 (build n).2.1 (build n).2.2)) i.castSucc =
      (build n).1 i
    rw [Fin.snoc_castSucc]
  have build_mono : ∀ {m n : ℕ} (h : m ≤ n) (i : Fin m),
      (build n).1 (i.castLE h) = (build m).1 i := by
    intro m n h
    induction h with
    | refl => intro i; rfl
    | @step k hmk ih =>
      intro i
      change (build (k + 1)).1 (Fin.castSucc (i.castLE hmk)) = (build m).1 i
      rw [build_succ, ih]
  refine ⟨fun n => (build (n + 1)).1 (Fin.last n), ?_, ?_⟩
  · intro n
    exact (build (n + 1)).2.1 (Fin.last n)
  · intro m n hmn
    wlog hlt : m < n generalizing m n
    · rw [real_inner_comm]
      exact this n m hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)
    · have hle : m + 1 ≤ n + 1 := Nat.succ_le_succ hlt.le
      have hm : (build (m + 1)).1 (Fin.last m) = (build (n + 1)).1 ((Fin.last m).castLE hle) :=
        (build_mono hle (Fin.last m)).symm
      dsimp only
      rw [hm]
      apply (build (n + 1)).2.2
      intro heq
      have hval : m = n := congrArg Fin.val heq
      exact hmn hval

end HilbertHelpers

end SecondNumericalIndexHilbertFunctionSpaces
