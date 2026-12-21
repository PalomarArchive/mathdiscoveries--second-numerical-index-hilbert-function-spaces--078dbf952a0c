/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexHilbertFunctionSpaces.PlanarCore
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Claim `CL-01`: Exact Second Numerical Index of `ℓ₁(Γ, H)`, `c₀(Γ, H)`, `ℓ∞(Γ, H)`, Finite `K`, and `C(βΓ, H)`

Proves unconditionally for arbitrary real Hilbert spaces `H` (`2 ≤ Module.rank ℝ H`, finite or
infinite dimensional):
- Exact Lie algebra `Z(X)`, bounded real-linear contractive projection `P : L(X) →L[ℝ] L(X)` onto
  `Z(X)` with sharp bound `‖T - P T‖ ≤ √(343/243) v(T)`, and exact index
  `n'(X) = √(243/343) = 9√21/49` (`|Γ| ≥ 2`) and `1` (`|Γ| = 1`) for all three sequence spaces
  `ℓ∞(Γ, H)`, `c₀(Γ, H)`, and `ℓ₁(Γ, H)`;
- Corollary 2.3: exact `n'(C(K, H)) = √(243/343)` for every finite compact Hausdorff `K`
  (`|K| ≥ 2`) and arbitrary real Hilbert `H` (`2 ≤ Module.rank ℝ H`), and exact
  `n'(C(StoneCech Γ, H)) = √(243/343)` for every discrete `Γ` (`|Γ| ≥ 2`) and finite-dimensional
  real Hilbert `H` (`2 ≤ Module.rank ℝ H`), including `C(StoneCech ℕ, H)`.
-/

@[expose] public section

namespace SecondNumericalIndexHilbertFunctionSpaces

/-! ### Part A: Unified `ℓ∞(Γ, H)` and `c₀(Γ, H)` Engine -/

section SupSubmodule

variable {Γ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Bounded diagonal operator `(ellInfDiagOp L x) j = L j (x j)` on `ℓ∞(Γ, H)`. -/
noncomputable def ellInfDiagOp (L : Γ → (H →L[ℝ] H)) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ j, ‖L j‖ ≤ C) :
    lp (fun _ : Γ => H) ⊤ →L[ℝ] lp (fun _ : Γ => H) ⊤ :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨fun j => L j (x j),
          memℓp_infty ⟨C * ‖x‖, by
            rintro _ ⟨j, rfl⟩
            exact ((L j).le_opNorm (x j)).trans
              (mul_le_mul (hL j) (lp.norm_apply_le_norm ENNReal.top_ne_zero x j) (norm_nonneg _) hC)⟩⟩
      map_add' := fun x y => by apply lp.ext; funext j; exact map_add (L j) (x j) (y j)
      map_smul' := fun c x => by apply lp.ext; funext j; exact map_smul (L j) c (x j) }
    C
    (fun x => lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg x)) fun j =>
      ((L j).le_opNorm (x j)).trans
        (mul_le_mul (hL j) (lp.norm_apply_le_norm ENNReal.top_ne_zero x j) (norm_nonneg _) hC))

omit [CompleteSpace H] in
theorem ellInfDiagOp_apply (L : Γ → (H →L[ℝ] H)) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ j, ‖L j‖ ≤ C) (x : lp (fun _ : Γ => H) ⊤) (j : Γ) :
    ellInfDiagOp L hC hL x j = L j (x j) := rfl

omit [CompleteSpace H] in
theorem norm_ellInfDiagOp_le (L : Γ → (H →L[ℝ] H)) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ j, ‖L j‖ ≤ C) :
    ‖ellInfDiagOp L hC hL‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x =>
    lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg x)) fun j =>
      ((L j).le_opNorm (x j)).trans
        (mul_le_mul (hL j) (lp.norm_apply_le_norm ENNReal.top_ne_zero x j) (norm_nonneg _) hC)

omit [CompleteSpace H] in
theorem c0SeqSubspace_single_mem [DecidableEq Γ] (j : Γ) (u : H) :
    lp.single ⊤ j u ∈ c0SeqSubspace Γ H := by
  change Filter.Tendsto (fun i : Γ => (lp.single ⊤ j u : lp (fun _ : Γ => H) ⊤) i)
    Filter.cofinite (nhds 0)
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_cofinite]
  refine (Set.finite_singleton j).subset fun i hi => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hi ⊢
  by_contra hne
  exact hi (by simp [lp.single_apply, hne])

theorem c0SeqSubspace_diag_mem (L : Γ → (H →L[ℝ] H)) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ j, ‖L j‖ ≤ C) {x : lp (fun _ : Γ => H) ⊤} (hx : x ∈ c0SeqSubspace Γ H) :
    ellInfDiagOp L hC hL x ∈ c0SeqSubspace Γ H := by
  change Filter.Tendsto (fun j : Γ => x j) Filter.cofinite (nhds 0) at hx
  change Filter.Tendsto (fun j : Γ => L j (x j)) Filter.cofinite (nhds 0)
  rw [Metric.tendsto_nhds] at hx ⊢
  intro ε hε
  have hC1 : 0 < C + 1 := by linarith
  filter_upwards [hx (ε / (C + 1)) (div_pos hε hC1)] with j hj
  rw [dist_zero_right] at hj ⊢
  calc ‖L j (x j)‖ ≤ ‖L j‖ * ‖x j‖ := (L j).le_opNorm (x j)
    _ ≤ C * ‖x j‖ := mul_le_mul_of_nonneg_right (hL j) (norm_nonneg _)
    _ ≤ (C + 1) * ‖x j‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hj hC1
    _ = ε := mul_div_cancel₀ ε hC1.ne'

/-- Submodule-restricted diagonal operator on a diagonal-invariant subspace `S ⊆ ℓ∞(Γ, H)`. -/
noncomputable def subSupDiagOp (S : Submodule ℝ (lp (fun _ : Γ => H) ⊤))
    (L : Γ → (H →L[ℝ] H)) {C : ℝ} (hC : 0 ≤ C) (hL : ∀ j, ‖L j‖ ≤ C)
    (hSdiag : ∀ x ∈ S, ellInfDiagOp L hC hL x ∈ S) :
    ↥S →L[ℝ] ↥S :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨ellInfDiagOp L hC hL x.1, hSdiag x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (ellInfDiagOp L hC hL) x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul (ellInfDiagOp L hC hL) c x.1) }
    C
    (fun x => (ellInfDiagOp L hC hL).le_opNorm x.1 |>.trans
      (mul_le_mul_of_nonneg_right (norm_ellInfDiagOp_le L hC hL) (norm_nonneg x)))

omit [CompleteSpace H] in
theorem subSupDiagOp_apply (S : Submodule ℝ (lp (fun _ : Γ => H) ⊤))
    (L : Γ → (H →L[ℝ] H)) {C : ℝ} (hC : 0 ≤ C) (hL : ∀ j, ‖L j‖ ≤ C)
    (hSdiag : ∀ x ∈ S, ellInfDiagOp L hC hL x ∈ S) (x : ↥S) (j : Γ) :
    (subSupDiagOp S L hC hL hSdiag x).1 j = L j (x.1 j) := rfl

omit [CompleteSpace H] in
theorem norm_subSupDiagOp_le (S : Submodule ℝ (lp (fun _ : Γ => H) ⊤))
    (L : Γ → (H →L[ℝ] H)) {C : ℝ} (hC : 0 ≤ C) (hL : ∀ j, ‖L j‖ ≤ C)
    (hSdiag : ∀ x ∈ S, ellInfDiagOp L hC hL x ∈ S) :
    ‖subSupDiagOp S L hC hL hSdiag‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun x =>
    ((ellInfDiagOp L hC hL).le_opNorm x.1).trans
      (mul_le_mul_of_nonneg_right (norm_ellInfDiagOp_le L hC hL) (norm_nonneg x))

/-- Any bounded skew-diagonal operator on `S ⊆ ℓ∞(Γ, H)` has zero numerical radius. -/
theorem numericalRadius_subSupDiagOp_eq_zero (S : Submodule ℝ (lp (fun _ : Γ => H) ⊤))
    (L : Γ → (H →L[ℝ] H)) {C : ℝ} (hC : 0 ≤ C) (hL : ∀ j, ‖L j‖ ≤ C)
    (hSdiag : ∀ x ∈ S, ellInfDiagOp L hC hL x ∈ S)
    (hskew : ∀ j, IsSkewAdjoint (L j)) :
    numericalRadius (subSupDiagOp S L hC hL hSdiag) = 0 := by
  let W := subSupDiagOp S L hC hL hSdiag
  refine le_antisymm ?_ (numericalRadius_nonneg _)
  refine numericalRadius_le_of_norm_id_add_smul_le le_rfl (sq_nonneg C)
    (fun s hs => ?_) (fun s hs => ?_)
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    refine lp.norm_le_of_forall_le (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)) fun j => ?_
    have hrad : 0 ≤ 1 + 2 * 0 * s + C ^ 2 * s ^ 2 := by positivity
    have hsq : ‖x.1 j + s • L j (x.1 j)‖ ^ 2 ≤
        (Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad, norm_add_sq_real, real_inner_smul_right,
        inner_self_eq_zero_of_isSkewAdjoint (hskew j), mul_zero, mul_zero, add_zero,
        norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
      have hxj : ‖x.1 j‖ ^ 2 ≤ ‖x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 j) 2
      have hLj : ‖L j (x.1 j)‖ ^ 2 ≤ (C * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (((L j).le_opNorm (x.1 j)).trans
            (mul_le_mul (hL j) (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 j) (norm_nonneg _) hC)) 2
      nlinarith [sq_nonneg s]
    have hnn : 0 ≤ Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖x‖ := by positivity
    change ‖x.1 j + s • L j (x.1 j)‖ ≤ Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖x‖
    nlinarith [norm_nonneg (x.1 j + s • L j (x.1 j))]
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    refine lp.norm_le_of_forall_le (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)) fun j => ?_
    have hrad : 0 ≤ 1 + 2 * 0 * s + C ^ 2 * s ^ 2 := by positivity
    have hsq : ‖x.1 j - s • L j (x.1 j)‖ ^ 2 ≤
        (Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad, norm_sub_sq_real, real_inner_smul_right,
        inner_self_eq_zero_of_isSkewAdjoint (hskew j), mul_zero, mul_zero, sub_zero,
        norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
      have hxj : ‖x.1 j‖ ^ 2 ≤ ‖x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 j) 2
      have hLj : ‖L j (x.1 j)‖ ^ 2 ≤ (C * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (((L j).le_opNorm (x.1 j)).trans
            (mul_le_mul (hL j) (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 j) (norm_nonneg _) hC)) 2
      nlinarith [sq_nonneg s]
    have hnn : 0 ≤ Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖x‖ := by positivity
    change ‖x.1 j - s • L j (x.1 j)‖ ≤ Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖x‖
    nlinarith [norm_nonneg (x.1 j - s • L j (x.1 j))]

/-- Coordinate embedding `H →L[ℝ] ↥S` placing `u` at site `j`. -/
noncomputable def subSupSingle [DecidableEq Γ] (S : Submodule ℝ (lp (fun _ : Γ => H) ⊤))
    (hSsingle : ∀ j u, lp.single ⊤ j u ∈ S) (j : Γ) : H →L[ℝ] ↥S :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨lp.single ⊤ j u, hSsingle j u⟩
      map_add' := fun u v => Subtype.ext (by ext i; by_cases h : i = j <;> simp [lp.single_apply, h])
      map_smul' := fun c u => Subtype.ext (by ext i; by_cases h : i = j <;> simp [lp.single_apply, h]) }
    1
    (fun u => by
      change ‖lp.single (E := fun _ : Γ => H) ⊤ j u‖ ≤ 1 * ‖u‖
      rw [one_mul, lp.norm_single (by simp)])

theorem subSupSingle_norm [DecidableEq Γ] (S : Submodule ℝ (lp (fun _ : Γ => H) ⊤))
    (hSsingle : ∀ j u, lp.single ⊤ j u ∈ S) (j : Γ) (u : H) :
    ‖subSupSingle S hSsingle j u‖ = ‖u‖ :=
  lp.norm_single (E := fun _ : Γ => H) (by simp) j u

/-- Coordinate evaluation `↥S →L[ℝ] H` at site `j`. -/
noncomputable def subSupEval (S : Submodule ℝ (lp (fun _ : Γ => H) ⊤)) (j : Γ) : ↥S →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => x.1 j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun x => by rw [one_mul]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 j)

/-- Diagonal block `A_j u = (T (δ_j ⊗ u))_j`. -/
noncomputable def subSupDiagBlock [DecidableEq Γ] (S : Submodule ℝ (lp (fun _ : Γ => H) ⊤))
    (hSsingle : ∀ j u, lp.single ⊤ j u ∈ S) (T : ↥S →L[ℝ] ↥S) (j : Γ) : H →L[ℝ] H :=
  (subSupEval S j).comp (T.comp (subSupSingle S hSsingle j))

theorem norm_subSupDiagBlock_le [DecidableEq Γ] (S : Submodule ℝ (lp (fun _ : Γ => H) ⊤))
    (hSsingle : ∀ j u, lp.single ⊤ j u ∈ S) (T : ↥S →L[ℝ] ↥S) (j : Γ) :
    ‖subSupDiagBlock S hSsingle T j‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun u => ?_
  calc ‖(T (subSupSingle S hSsingle j u)).1 j‖
      ≤ ‖T (subSupSingle S hSsingle j u)‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ j
    _ ≤ ‖T‖ * ‖subSupSingle S hSsingle j u‖ := T.le_opNorm _
    _ = ‖T‖ * ‖u‖ := by rw [subSupSingle_norm]

/-- Contractive linear projection `P(T) = diag(skewPart (T_jj))` on a diagonal-invariant subspace
`S ⊆ ℓ∞(Γ, H)`. -/
noncomputable def subSupDiagProj [DecidableEq Γ] (S : Submodule ℝ (lp (fun _ : Γ => H) ⊤))
    (hSsingle : ∀ j u, lp.single ⊤ j u ∈ S)
    (hSdiag : ∀ (L : Γ → (H →L[ℝ] H)) (C : ℝ) (hC : 0 ≤ C) (hL : ∀ j, ‖L j‖ ≤ C),
      ∀ x ∈ S, ellInfDiagOp L hC hL x ∈ S) :
    (↥S →L[ℝ] ↥S) →L[ℝ] (↥S →L[ℝ] ↥S) :=
  letI : NormedAddCommGroup (↥S →L[ℝ] ↥S) := inferInstance
  letI : NormedSpace ℝ (↥S →L[ℝ] ↥S) := inferInstance
  LinearMap.mkContinuous
    { toFun := fun T =>
        subSupDiagOp S (fun j => skewPart (subSupDiagBlock S hSsingle T j))
          (norm_nonneg T)
          (fun j => (norm_skewPart_le _).trans (norm_subSupDiagBlock_le S hSsingle T j))
          (hSdiag _ _ (norm_nonneg T) _)
      map_add' := fun T₁ T₂ => by
        ext x j
        change skewPart (subSupDiagBlock S hSsingle (T₁ + T₂) j) (x.1 j) =
          skewPart (subSupDiagBlock S hSsingle T₁ j) (x.1 j) +
          skewPart (subSupDiagBlock S hSsingle T₂ j) (x.1 j)
        have hblk : subSupDiagBlock S hSsingle (T₁ + T₂) j =
            subSupDiagBlock S hSsingle T₁ j + subSupDiagBlock S hSsingle T₂ j := by
          ext u; rfl
        rw [hblk]
        simp only [skewPart, map_add, add_apply, sub_apply, smul_apply]
        module
      map_smul' := fun c T => by
        ext x j
        change skewPart (subSupDiagBlock S hSsingle (c • T) j) (x.1 j) =
          c • skewPart (subSupDiagBlock S hSsingle T j) (x.1 j)
        have hblk : subSupDiagBlock S hSsingle (c • T) j =
            c • subSupDiagBlock S hSsingle T j := by
          ext u; rfl
        rw [hblk]
        simp only [skewPart, map_smul, smul_apply, sub_apply]
        module }
    1
    (fun T => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact norm_subSupDiagOp_le S _ (norm_nonneg T) _ (hSdiag _ _ (norm_nonneg T) _))

/-- Sharp residual bound `‖T - P(T)‖ ≤ √(343/243) * v(T)` for any `S ⊆ ℓ∞(Γ, H)` containing all
finitely supported vectors and closed under bounded diagonal operators. -/
theorem subSupDiagProj_residual_le [DecidableEq Γ] (hH : (2 : Cardinal) ≤ Module.rank ℝ H)
    (S : Submodule ℝ (lp (fun _ : Γ => H) ⊤))
    (hSsingle : ∀ j u, lp.single ⊤ j u ∈ S)
    (hSdiag : ∀ (L : Γ → (H →L[ℝ] H)) (C : ℝ) (hC : 0 ≤ C) (hL : ∀ j, ‖L j‖ ≤ C),
      ∀ x ∈ S, ellInfDiagOp L hC hL x ∈ S)
    (T : ↥S →L[ℝ] ↥S) :
    ‖T - subSupDiagProj S hSsingle hSdiag T‖ ≤ Real.sqrt (343 / 243) * numericalRadius T := by
  let P := subSupDiagProj S hSsingle hSdiag
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg _) (numericalRadius_nonneg T)) fun x => ?_
  by_cases hx0 : ‖x‖ = 0
  · have hx : x = 0 := norm_eq_zero.mp hx0
    simp [hx]
  have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
  suffices hunit : ∀ y : ↥S, ‖y‖ ≤ 1 →
      ‖(T - P T) y‖ ≤ Real.sqrt (343 / 243) * numericalRadius T by
    have hy : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hxpos.ne']
    have h1 := hunit (‖x‖⁻¹ • x) hy
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos)] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hxpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul, mul_comm ‖x‖] at hmul
    exact hmul
  intro y hy
  change ‖((T - P T) y).1‖ ≤ Real.sqrt (343 / 243) * numericalRadius T
  refine lp.norm_le_of_forall_le (mul_nonneg (Real.sqrt_nonneg _) (numericalRadius_nonneg T))
    fun j => ?_
  set z : ↥S := y - subSupSingle S hSsingle j (y.1 j)
  have hzj : z.1 j = 0 := by
    change y.1 j - (lp.single ⊤ j (y.1 j) : lp (fun _ : Γ => H) ⊤) j = 0
    simp [lp.single_apply]
  have hznorm : ‖z‖ ≤ 1 := by
    change ‖z.1‖ ≤ 1
    refine lp.norm_le_of_forall_le zero_le_one fun i => ?_
    by_cases hij : i = j
    · subst hij; rw [hzj, norm_zero]; exact zero_le_one
    · have hi : z.1 i = y.1 i := by
        change y.1 i - (lp.single ⊤ j (y.1 j) : lp (fun _ : Γ => H) ⊤) i = y.1 i
        simp [lp.single_apply, hij]
      rw [hi]
      exact (lp.norm_apply_le_norm ENNReal.top_ne_zero y.1 i).trans hy
  have hy_split : y = subSupSingle S hSsingle j (y.1 j) + z := by
    dsimp only [z]; abel
  set Aj := subSupDiagBlock S hSsingle T j
  have hval : ((T - P T) y).1 j = symPart Aj (y.1 j) + (T z).1 j := by
    conv_lhs => rw [sub_apply]
    change (T y).1 j - skewPart Aj (y.1 j) = symPart Aj (y.1 j) + (T z).1 j
    have hTy : (T y).1 j = Aj (y.1 j) + (T z).1 j := by
      conv_lhs => rw [hy_split, map_add]
      rfl
    rw [hTy]
    have hsub : Aj (y.1 j) - skewPart Aj (y.1 j) = symPart Aj (y.1 j) := by
      have := congrArg (fun L : H →L[ℝ] H => L (y.1 j)) (sub_skewPart Aj)
      exact this
    abel_nf at hsub ⊢
    rw [← hsub]; abel
  set wvec := ((T - P T) y).1 j
  by_cases hw0 : wvec = 0
  · rw [hw0, norm_zero]; exact mul_nonneg (Real.sqrt_nonneg _) (numericalRadius_nonneg T)
  have hwn : 0 < ‖wvec‖ := norm_pos_iff.mpr hw0
  set v := ‖wvec‖⁻¹ • wvec
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
  set φ : StrongDual ℝ H := InnerProductSpace.toDual ℝ H ((T z).1 j)
  have hrow : ∀ u : H, ‖u‖ = 1 → |inner ℝ u (Aj u)| + |φ u| ≤ numericalRadius T := by
    intro u hu
    set ψ : StrongDual ℝ ↥S := (InnerProductSpace.toDual ℝ H u).comp (subSupEval S j)
    have hψnorm : ‖ψ‖ = 1 := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
        rw [one_mul]
        change |inner ℝ u (a.1 j)| ≤ ‖a‖
        calc |inner ℝ u (a.1 j)| ≤ ‖u‖ * ‖a.1 j‖ := abs_real_inner_le_norm _ _
          _ = ‖a.1 j‖ := by rw [hu, one_mul]
          _ ≤ ‖a‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero a.1 j
      · have h1 := ψ.le_opNorm (subSupSingle S hSsingle j u)
        rw [subSupSingle_norm, hu, mul_one] at h1
        have hvalψ : ψ (subSupSingle S hSsingle j u) = 1 := by
          change inner ℝ u ((lp.single ⊤ j u : lp (fun _ : Γ => H) ⊤) j) = 1
          simp [lp.single_apply, hu]
        rw [hvalψ, Real.norm_eq_abs, abs_one] at h1
        exact h1
    have hpm : ∀ σ : ℝ, |σ| = 1 →
        IsNormingPair (subSupSingle S hSsingle j u + σ • z) ψ := by
      intro σ hσ
      refine ⟨?_, hψnorm, ?_⟩
      · refine le_antisymm ?_ ?_
        · change ‖(subSupSingle S hSsingle j u + σ • z).1‖ ≤ 1
          refine lp.norm_le_of_forall_le zero_le_one fun i => ?_
          by_cases hij : i = j
          · subst hij
            change ‖(lp.single ⊤ i u : lp (fun _ : Γ => H) ⊤) i + σ • z.1 i‖ ≤ 1
            rw [hzj, smul_zero, add_zero]; simp [lp.single_apply, hu]
          · change ‖(lp.single (E := fun _ : Γ => H) ⊤ j u) i + σ • z.1 i‖ ≤ 1
            have h0 : (lp.single (E := fun _ : Γ => H) ⊤ j u) i = 0 :=
              lp.single_apply_ne (E := fun _ : Γ => H) ⊤ j u hij
            rw [h0, zero_add, norm_smul, Real.norm_eq_abs, hσ, one_mul]
            exact (lp.norm_apply_le_norm ENNReal.top_ne_zero z.1 i).trans hznorm
        · have hj := lp.norm_apply_le_norm ENNReal.top_ne_zero (subSupSingle S hSsingle j u + σ • z).1 j
          have heq : (subSupSingle S hSsingle j u + σ • z).1 j = u := by
            change (lp.single ⊤ j u : lp (fun _ : Γ => H) ⊤) j + σ • z.1 j = u
            rw [hzj, smul_zero, add_zero]; simp [lp.single_apply]
          rw [heq, hu] at hj
          exact hj
      · change inner ℝ u ((subSupSingle S hSsingle j u + σ • z).1 j) = 1
        have heq : (subSupSingle S hSsingle j u + σ • z).1 j = u := by
          change (lp.single ⊤ j u : lp (fun _ : Γ => H) ⊤) j + σ • z.1 j = u
          rw [hzj, smul_zero, add_zero]; simp [lp.single_apply]
        rw [heq, real_inner_self_eq_norm_sq, hu]; norm_num
    have hplus := le_numericalRadius T (hpm 1 (by norm_num))
    have hminus := le_numericalRadius T (hpm (-1) (by norm_num))
    have he1 : ψ (T (subSupSingle S hSsingle j u + (1 : ℝ) • z)) =
        inner ℝ u (Aj u) + φ u := by
      rw [one_smul, map_add, map_add]
      change inner ℝ u (Aj u) + inner ℝ u ((T z).1 j) = inner ℝ u (Aj u) + inner ℝ ((T z).1 j) u
      rw [real_inner_comm ((T z).1 j) u]
    have he2 : ψ (T (subSupSingle S hSsingle j u + (-1 : ℝ) • z)) =
        inner ℝ u (Aj u) - φ u := by
      rw [neg_one_smul ℝ z, map_add, map_neg, map_add, map_neg]
      change inner ℝ u (Aj u) + -(inner ℝ u ((T z).1 j)) = inner ℝ u (Aj u) - inner ℝ ((T z).1 j) u
      rw [real_inner_comm ((T z).1 j) u, sub_eq_add_neg]
    rw [he1] at hplus
    rw [he2] at hminus
    rcases abs_cases (inner ℝ u (Aj u)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (φ u) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rcases abs_cases (inner ℝ u (Aj u) + φ u) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
      rcases abs_cases (inner ℝ u (Aj u) - φ u) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
      linarith
  have hrow_v := PlanarCore.hilbert_row_functional_le hH Aj φ hrow hv
  have hinner_eq : ‖wvec‖ = inner ℝ v wvec := by
    dsimp only [v]
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    field_simp [hwn.ne']
  have hyj : ‖y.1 j‖ ≤ 1 := (lp.norm_apply_le_norm ENNReal.top_ne_zero y.1 j).trans hy
  calc ‖wvec‖ = inner ℝ v (symPart Aj (y.1 j) + (T z).1 j) := by rw [hinner_eq, hval]
    _ = inner ℝ (symPart Aj v) (y.1 j) + φ v := by
        rw [inner_add_right, symPart_inner_comm, real_inner_comm ((T z).1 j) v]
        rfl
    _ ≤ ‖symPart Aj v‖ * ‖y.1 j‖ + |φ v| :=
        add_le_add ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) (le_abs_self _)
    _ ≤ ‖symPart Aj v‖ * 1 + |φ v| :=
        add_le_add (mul_le_mul_of_nonneg_left hyj (norm_nonneg _)) le_rfl
    _ = ‖symPart Aj v‖ + |φ v| := by rw [mul_one]
    _ ≤ Real.sqrt (343 / 243) * numericalRadius T := hrow_v

/-- Unified Theorem 2.2 for any diagonal-invariant subspace `S ⊆ ℓ∞(Γ, H)` containing all
finitely supported vectors (covers both `ℓ∞(Γ, H)` and `c₀(Γ, H)`). -/
theorem subSup_secondNumericalIndex_exact [DecidableEq Γ] [Nontrivial Γ]
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H)
    (S : Submodule ℝ (lp (fun _ : Γ => H) ⊤))
    (hSsingle : ∀ j u, lp.single ⊤ j u ∈ S)
    (hSdiag : ∀ (L : Γ → (H →L[ℝ] H)) (C : ℝ) (hC : 0 ≤ C) (hL : ∀ j, ‖L j‖ ≤ C),
      ∀ x ∈ S, ellInfDiagOp L hC hL x ∈ S) :
    (∃ P : (↥S →L[ℝ] ↥S) →L[ℝ] (↥S →L[ℝ] ↥S),
      (∀ T, ‖P T‖ ≤ ‖T‖) ∧
      (∀ T, numericalRadius (P T) = 0) ∧
      (∀ T, numericalRadius T = 0 → P T = T) ∧
      (∀ T, ‖T - P T‖ ≤ Real.sqrt (343 / 243) * numericalRadius T)) ∧
    (∀ T : ↥S →L[ℝ] ↥S,
      numericalRadius T = 0 ↔
        ∃ L : Γ → (H →L[ℝ] H), (∃ C : ℝ, ∀ j, ‖L j‖ ≤ C) ∧
          (∀ j, IsSkewAdjoint (L j)) ∧ ∀ x j, (T x).1 j = L j (x.1 j)) ∧
    secondNumericalIndex ↥S = Real.sqrt (243 / 343) := by
  classical
  let P := subSupDiagProj S hSsingle hSdiag
  have hPnorm : ∀ T, ‖P T‖ ≤ ‖T‖ := fun T =>
    norm_subSupDiagOp_le S _ (norm_nonneg T) _ (hSdiag _ _ (norm_nonneg T) _)
  have hPZ : ∀ T, numericalRadius (P T) = 0 := fun T =>
    numericalRadius_subSupDiagOp_eq_zero S _ (norm_nonneg T) _ (hSdiag _ _ (norm_nonneg T) _) fun j => isSkewAdjoint_skewPart _
  have hPres : ∀ T, ‖T - P T‖ ≤ Real.sqrt (343 / 243) * numericalRadius T :=
    subSupDiagProj_residual_le hH S hSsingle hSdiag
  have hPfix : ∀ T, numericalRadius T = 0 → P T = T := fun T hT => by
    have h0 : ‖T - P T‖ ≤ 0 := by have h := hPres T; rw [hT, mul_zero] at h; exact h
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))).symm
  have hZchar : ∀ T : ↥S →L[ℝ] ↥S,
      numericalRadius T = 0 ↔
        ∃ L : Γ → (H →L[ℝ] H), (∃ C : ℝ, ∀ j, ‖L j‖ ≤ C) ∧
          (∀ j, IsSkewAdjoint (L j)) ∧ ∀ x j, (T x).1 j = L j (x.1 j) := by
    intro T
    constructor
    · intro hT
      refine ⟨fun j => skewPart (subSupDiagBlock S hSsingle T j),
        ⟨‖T‖, fun j => (norm_skewPart_le _).trans (norm_subSupDiagBlock_le S hSsingle T j)⟩,
        fun j => isSkewAdjoint_skewPart _, fun x j => ?_⟩
      calc (T x).1 j = ((P T) x).1 j := by rw [hPfix T hT]
        _ = skewPart (subSupDiagBlock S hSsingle T j) (x.1 j) := rfl
    · rintro ⟨L, ⟨C, hC⟩, hskew, hT⟩
      have hC0 : 0 ≤ max C 0 := le_max_right C 0
      have hL' : ∀ j, ‖L j‖ ≤ max C 0 := fun j => (hC j).trans (le_max_left C 0)
      have hTeq : T = subSupDiagOp S L hC0 hL' (hSdiag L _ hC0 hL') := by
        ext x j; exact hT x j
      rw [hTeq]
      exact numericalRadius_subSupDiagOp_eq_zero S L hC0 hL' (hSdiag L _ hC0 hL') hskew
  obtain ⟨j₀, j₁, hjne⟩ := exists_pair_ne Γ
  obtain ⟨e₁, e₂, he₁, he₂, he12⟩ := exists_orthonormal_pair_of_rank_ge_two hH
  have hSnt : Nontrivial ↥S := by
    refine ⟨⟨subSupSingle S hSsingle j₀ e₁, 0, ?_⟩⟩
    intro h
    have hn := congrArg norm h
    rw [subSupSingle_norm, he₁, norm_zero] at hn
    norm_num at hn
  have hlower : Real.sqrt (243 / 343) ≤ secondNumericalIndex ↥S := by
    rw [← PlanarCore.sharp_const_eq.2.2]
    exact le_secondNumericalIndex_of_residual (Real.sqrt_pos.mpr (by norm_num))
      fun T => ⟨P T, hPZ T, hPres T⟩
  let A := PlanarCore.rank2Op e₁ e₂
  let T₀ : ↥S →L[ℝ] ↥S :=
    (subSupSingle S hSsingle j₀).comp
      (A.comp (subSupEval S j₀) +
        (8 : ℝ) • (((InnerProductSpace.toDual ℝ H e₁).comp (subSupEval S j₁)).smulRight e₂))
  have hT₀_j₀ : ∀ x : ↥S, (T₀ x).1 j₀ = A (x.1 j₀) + (8 * inner ℝ e₁ (x.1 j₁)) • e₂ := by
    intro x
    change (lp.single ⊤ j₀ (A (x.1 j₀) + (8 : ℝ) • ((inner ℝ e₁ (x.1 j₁)) • e₂)) :
      lp (fun _ : Γ => H) ⊤) j₀ = _
    rw [lp.single_apply, Pi.single_eq_same, smul_smul]
  have hT₀_ne : ∀ (x : ↥S) (j : Γ), j ≠ j₀ → (T₀ x).1 j = 0 := by
    intro x j hj
    change (lp.single ⊤ j₀ _ : lp (fun _ : Γ => H) ⊤) j = 0
    rw [lp.single_apply, Pi.single_eq_of_ne hj]
  have hT₀_norm : ∀ x : ↥S, ‖x‖ ≤ 1 → ‖(T₀ x).1 j₀‖ ≤ 15 := by
    intro x hx
    rw [hT₀_j₀]
    have hx0 : ‖x.1 j₀‖ ≤ 1 := (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 j₀).trans hx
    have hx1 : ‖x.1 j₁‖ ≤ 1 := (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 j₁).trans hx
    have hA : ‖A (x.1 j₀)‖ ≤ 7 := by
      have hsq : ‖A (x.1 j₀)‖ ^ 2 ≤ 7 ^ 2 := by
        rw [PlanarCore.rank2Op_norm_sq he₁ he₂ he12]
        have hb := PlanarCore.bessel_pair_sq he₁ he₂ he12 (x.1 j₀)
        nlinarith [sq_nonneg (inner ℝ e₁ (x.1 j₀)), sq_nonneg (inner ℝ e₂ (x.1 j₀)),
          norm_nonneg (x.1 j₀)]
      nlinarith [norm_nonneg (A (x.1 j₀))]
    have h8 : ‖(8 * inner ℝ e₁ (x.1 j₁)) • e₂‖ ≤ 8 := by
      rw [norm_smul, he₂, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
      have h1 : |inner ℝ e₁ (x.1 j₁)| ≤ 1 := by
        calc |inner ℝ e₁ (x.1 j₁)| ≤ ‖e₁‖ * ‖x.1 j₁‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * 1 := mul_le_mul he₁.le hx1 (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      linarith
    exact (norm_add_le _ _).trans (by linarith)
  have hvT₀ : numericalRadius T₀ ≤ 9 := by
    refine numericalRadius_le_of_norm_id_add_smul_le (by norm_num : (0 : ℝ) ≤ 9) (by norm_num : (0 : ℝ) ≤ 225)
      (fun s hs => ?_) (fun s hs => ?_)
    · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
      by_cases hx0 : ‖x‖ = 0
      · have hx : x = 0 := norm_eq_zero.mp hx0; simp [hx]
      have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      suffices h1 : ∀ y : ↥S, ‖y‖ ≤ 1 →
          ‖(ContinuousLinearMap.id ℝ ↥S + s • T₀) y‖ ≤ Real.sqrt (1 + 2 * 9 * s + 225 * s ^ 2) by
        have hy : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hxpos.ne']
        have h := h1 (‖x‖⁻¹ • x) hy
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos)] at h
        have hmul := mul_le_mul_of_nonneg_left h hxpos.le
        rw [← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul, mul_comm ‖x‖] at hmul
        exact hmul
      intro y hy
      change ‖((ContinuousLinearMap.id ℝ ↥S + s • T₀) y).1‖ ≤ Real.sqrt (1 + 2 * 9 * s + 225 * s ^ 2)
      refine lp.norm_le_of_forall_le (Real.sqrt_nonneg _) fun j => ?_
      change ‖y.1 j + s • (T₀ y).1 j‖ ≤ Real.sqrt (1 + 2 * 9 * s + 225 * s ^ 2)
      by_cases hj : j = j₀
      · subst hj
        have hrad : 0 ≤ 1 + 2 * 9 * s + 225 * s ^ 2 := by positivity
        have hy0 : ‖y.1 j‖ ≤ 1 := (lp.norm_apply_le_norm ENNReal.top_ne_zero y.1 j).trans hy
        have hy1 : ‖y.1 j₁‖ ≤ 1 := (lp.norm_apply_le_norm ENNReal.top_ne_zero y.1 j₁).trans hy
        have hinn : |inner ℝ (y.1 j) ((T₀ y).1 j)| ≤ 9 := by
          rw [hT₀_j₀, inner_add_right, inner_smul_right]
          have h1 : |inner ℝ e₁ (y.1 j₁)| ≤ 1 :=
            (abs_real_inner_le_norm _ _).trans (by rw [he₁, one_mul]; exact hy1)
          have h2 := PlanarCore.rank2Op_quad_add_le he₁ he₂ he12 hy0
          have h3 : |8 * inner ℝ e₁ (y.1 j₁) * inner ℝ (y.1 j) e₂| ≤ 8 * |inner ℝ e₂ (y.1 j)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), real_inner_comm e₂ (y.1 j)]
            have : 8 * |inner ℝ e₁ (y.1 j₁)| * |inner ℝ e₂ (y.1 j)| ≤ 8 * 1 * |inner ℝ e₂ (y.1 j)| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1 (by norm_num)) (abs_nonneg _)
            linarith
          exact (abs_add_le _ _).trans (by linarith)
        have hsq : ‖y.1 j + s • (T₀ y).1 j‖ ^ 2 ≤ 1 + 2 * 9 * s + 225 * s ^ 2 := by
          rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
            mul_pow]
          have hyn : ‖y.1 j‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (y.1 j)]
          have htn : ‖(T₀ y).1 j‖ ^ 2 ≤ 225 := by
            have := hT₀_norm y hy; nlinarith [norm_nonneg ((T₀ y).1 j)]
          have hin2 : inner ℝ (y.1 j) ((T₀ y).1 j) ≤ 9 := (abs_le.mp hinn).2
          nlinarith [sq_nonneg s]
        exact Real.le_sqrt_of_sq_le hsq
      · rw [hT₀_ne y j hj, smul_zero, add_zero]
        exact ((lp.norm_apply_le_norm ENNReal.top_ne_zero y.1 j).trans hy).trans (Real.le_sqrt_of_sq_le (by nlinarith))
    · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
      by_cases hx0 : ‖x‖ = 0
      · have hx : x = 0 := norm_eq_zero.mp hx0; simp [hx]
      have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      suffices h1 : ∀ y : ↥S, ‖y‖ ≤ 1 →
          ‖(ContinuousLinearMap.id ℝ ↥S - s • T₀) y‖ ≤ Real.sqrt (1 + 2 * 9 * s + 225 * s ^ 2) by
        have hy : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hxpos.ne']
        have h := h1 (‖x‖⁻¹ • x) hy
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos)] at h
        have hmul := mul_le_mul_of_nonneg_left h hxpos.le
        rw [← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul, mul_comm ‖x‖] at hmul
        exact hmul
      intro y hy
      change ‖((ContinuousLinearMap.id ℝ ↥S - s • T₀) y).1‖ ≤ Real.sqrt (1 + 2 * 9 * s + 225 * s ^ 2)
      refine lp.norm_le_of_forall_le (Real.sqrt_nonneg _) fun j => ?_
      change ‖y.1 j - s • (T₀ y).1 j‖ ≤ Real.sqrt (1 + 2 * 9 * s + 225 * s ^ 2)
      by_cases hj : j = j₀
      · subst hj
        have hy0 : ‖y.1 j‖ ≤ 1 := (lp.norm_apply_le_norm ENNReal.top_ne_zero y.1 j).trans hy
        have hy1 : ‖y.1 j₁‖ ≤ 1 := (lp.norm_apply_le_norm ENNReal.top_ne_zero y.1 j₁).trans hy
        have hinn : |inner ℝ (y.1 j) ((T₀ y).1 j)| ≤ 9 := by
          rw [hT₀_j₀, inner_add_right, inner_smul_right]
          have h1 : |inner ℝ e₁ (y.1 j₁)| ≤ 1 :=
            (abs_real_inner_le_norm _ _).trans (by rw [he₁, one_mul]; exact hy1)
          have h2 := PlanarCore.rank2Op_quad_add_le he₁ he₂ he12 hy0
          have h3 : |8 * inner ℝ e₁ (y.1 j₁) * inner ℝ (y.1 j) e₂| ≤ 8 * |inner ℝ e₂ (y.1 j)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), real_inner_comm e₂ (y.1 j)]
            have : 8 * |inner ℝ e₁ (y.1 j₁)| * |inner ℝ e₂ (y.1 j)| ≤ 8 * 1 * |inner ℝ e₂ (y.1 j)| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1 (by norm_num)) (abs_nonneg _)
            linarith
          exact (abs_add_le _ _).trans (by linarith)
        have hsq : ‖y.1 j - s • (T₀ y).1 j‖ ^ 2 ≤ 1 + 2 * 9 * s + 225 * s ^ 2 := by
          rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
            mul_pow]
          have hyn : ‖y.1 j‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (y.1 j)]
          have htn : ‖(T₀ y).1 j‖ ^ 2 ≤ 225 := by
            have := hT₀_norm y hy; nlinarith [norm_nonneg ((T₀ y).1 j)]
          have hin2 : -9 ≤ inner ℝ (y.1 j) ((T₀ y).1 j) := (abs_le.mp hinn).1
          nlinarith [sq_nonneg s]
        exact Real.le_sqrt_of_sq_le hsq
      · rw [hT₀_ne y j hj, smul_zero, sub_zero]
        exact ((lp.norm_apply_le_norm ENNReal.top_ne_zero y.1 j).trans hy).trans (Real.le_sqrt_of_sq_le (by nlinarith))
  have hqT₀ : 7 * Real.sqrt (7 / 3) ≤ quotientNorm T₀ := by
    refine le_quotientNorm fun K hK => ?_
    obtain ⟨L, _, hskew, hKL⟩ := (hZchar K).mp hK
    have hneg_skew : IsSkewAdjoint (-L j₀) := fun u v => by
      simp only [ContinuousLinearMap.neg_apply, inner_neg_right, inner_neg_left]
      exact congrArg Neg.neg (hskew j₀ u v)
    obtain ⟨v, hv, hlow⟩ := PlanarCore.rank2Op_skew_lower he₁ he₂ he12 hneg_skew
    rw [sub_neg_eq_add] at hlow
    set zvec := (A + L j₀) v
    set w : H := if zvec = 0 then 0 else ‖zvec‖⁻¹ • zvec
    have hwnorm : ‖w‖ ≤ 1 := by
      by_cases hz : zvec = 0
      · simp [w, hz]
      · have hzp : 0 < ‖zvec‖ := norm_pos_iff.mpr hz
        simp only [w, hz, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzp),
          inv_mul_cancel₀ hzp.ne', le_refl]
    have hzw : inner ℝ zvec w = ‖zvec‖ := by
      by_cases hz : zvec = 0
      · simp [w, hz]
      · have hzp : 0 < ‖zvec‖ := norm_pos_iff.mpr hz
        simp only [w, hz, ↓reduceIte, inner_smul_right, real_inner_self_eq_norm_sq]
        rw [sq, ← mul_assoc, inv_mul_cancel₀ hzp.ne', one_mul]
    set σ : ℝ := if 0 ≤ inner ℝ e₂ v then 1 else -1
    have hσabs : |σ| = 1 := by by_cases h : 0 ≤ inner ℝ e₂ v <;> simp [σ, h]
    have hσinner : σ * inner ℝ v e₂ = |inner ℝ e₂ v| := by
      rw [real_inner_comm e₂ v]
      by_cases h : 0 ≤ inner ℝ e₂ v
      · simp [σ, h, abs_of_nonneg h]
      · simp only [σ, h, ↓reduceIte, neg_mul, one_mul, abs_of_neg (lt_of_not_ge h)]
    set x : ↥S := subSupSingle S hSsingle j₀ w + subSupSingle S hSsingle j₁ (σ • e₁)
    have hxnorm : ‖x‖ ≤ 1 := by
      change ‖x.1‖ ≤ 1
      refine lp.norm_le_of_forall_le zero_le_one fun i => ?_
      change ‖(lp.single ⊤ j₀ w : lp (fun _ : Γ => H) ⊤) i +
          (lp.single ⊤ j₁ (σ • e₁) : lp (fun _ : Γ => H) ⊤) i‖ ≤ 1
      by_cases hi0 : i = j₀
      · subst hi0
        have hi1 : i ≠ j₁ := hjne
        simp [lp.single_apply, hi1, hwnorm]
      · by_cases hi1 : i = j₁
        · subst hi1
          simp [lp.single_apply, hi0, norm_smul, Real.norm_eq_abs, hσabs, he₁]
        · simp [lp.single_apply, hi0, hi1]
    have hxj0 : x.1 j₀ = w := by
      change (lp.single ⊤ j₀ w : lp (fun _ : Γ => H) ⊤) j₀ +
        (lp.single ⊤ j₁ (σ • e₁) : lp (fun _ : Γ => H) ⊤) j₀ = w
      simp [lp.single_apply, hjne]
    have hxj1 : x.1 j₁ = σ • e₁ := by
      change (lp.single ⊤ j₀ w : lp (fun _ : Γ => H) ⊤) j₁ +
        (lp.single ⊤ j₁ (σ • e₁) : lp (fun _ : Γ => H) ⊤) j₁ = σ • e₁
      simp [lp.single_apply, hjne.symm]
    have hAsym : ∀ a b : H, inner ℝ a (A b) = inner ℝ (A a) b := fun a b => by
      simp only [A, PlanarCore.rank2Op_apply, inner_sub_right, inner_sub_left,
        inner_smul_right, inner_smul_left, RCLike.conj_to_real,
        real_inner_comm a e₁, real_inner_comm a e₂, real_inner_comm b e₁, real_inner_comm b e₂]
      ring
    have heval : ((T₀ - K) x).1 j₀ = (A - L j₀) w + (8 * σ) • e₂ := by
      change (T₀ x).1 j₀ - (K x).1 j₀ = (A - L j₀) w + (8 * σ) • e₂
      rw [hT₀_j₀, hKL x j₀, hxj0, hxj1, inner_smul_right, real_inner_self_eq_norm_sq, he₁]
      simp only [ContinuousLinearMap.sub_apply]
      have : (8 * (σ * 1 ^ 2)) • e₂ = (8 * σ) • e₂ := by ring_nf
      rw [this]; abel
    have hstep : ‖zvec‖ + 8 * |inner ℝ e₂ v| = inner ℝ v (((T₀ - K) x).1 j₀) := by
      rw [heval, inner_add_right, ContinuousLinearMap.sub_apply, inner_sub_right,
        hAsym v w, hskew j₀ v w, sub_neg_eq_add, inner_smul_right]
      have : inner ℝ (A v) w + inner ℝ (L j₀ v) w = inner ℝ zvec w := by
        dsimp only [zvec]
        rw [ContinuousLinearMap.add_apply, inner_add_left]
      rw [this, hzw, mul_assoc, hσinner]
    have hle1 : inner ℝ v (((T₀ - K) x).1 j₀) ≤ ‖((T₀ - K) x).1 j₀‖ := by
      calc inner ℝ v (((T₀ - K) x).1 j₀)
          ≤ |inner ℝ v (((T₀ - K) x).1 j₀)| := le_abs_self _
        _ ≤ ‖v‖ * ‖((T₀ - K) x).1 j₀‖ := abs_real_inner_le_norm _ _
        _ = ‖((T₀ - K) x).1 j₀‖ := by rw [hv, one_mul]
    have hle2 : ‖((T₀ - K) x).1 j₀‖ ≤ ‖T₀ - K‖ := by
      calc ‖((T₀ - K) x).1 j₀‖ ≤ ‖(T₀ - K) x‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ j₀
        _ ≤ ‖T₀ - K‖ * ‖x‖ := (T₀ - K).le_opNorm x
        _ ≤ ‖T₀ - K‖ * 1 := mul_le_mul_of_nonneg_left hxnorm (norm_nonneg (T₀ - K))
        _ = ‖T₀ - K‖ := mul_one _
    linarith
  have hupper : secondNumericalIndex ↥S ≤ Real.sqrt (243 / 343) := by
    have hqpos : 0 < quotientNorm T₀ := lt_of_lt_of_le (by positivity) hqT₀
    calc secondNumericalIndex ↥S ≤ numericalRadius T₀ / quotientNorm T₀ :=
          secondNumericalIndex_le_div hqpos
      _ ≤ 9 / (7 * Real.sqrt (7 / 3)) := by
          rw [div_le_div_iff₀ hqpos (by positivity)]
          calc numericalRadius T₀ * (7 * Real.sqrt (7 / 3))
              ≤ 9 * (7 * Real.sqrt (7 / 3)) :=
                mul_le_mul_of_nonneg_right hvT₀ (by positivity)
            _ ≤ 9 * quotientNorm T₀ := mul_le_mul_of_nonneg_left hqT₀ (by norm_num)
      _ = Real.sqrt (243 / 343) := PlanarCore.sharp_const_eq.1
  exact ⟨⟨P, hPnorm, hPZ, hPfix, hPres⟩, hZchar, le_antisymm hupper hlower⟩

end SupSubmodule

/-- `CL-01` for `c₀(Γ, H)`: exact second numerical index, contractive projection, and `Z`. -/
theorem cl01_c0 {Γ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [DecidableEq Γ] [Nontrivial Γ] (hH : (2 : Cardinal) ≤ Module.rank ℝ H) :
    (∃ P : (↥(c0SeqSubspace Γ H) →L[ℝ] ↥(c0SeqSubspace Γ H)) →L[ℝ]
        (↥(c0SeqSubspace Γ H) →L[ℝ] ↥(c0SeqSubspace Γ H)),
      (∀ T, ‖P T‖ ≤ ‖T‖) ∧
      (∀ T, numericalRadius (P T) = 0) ∧
      (∀ T, numericalRadius T = 0 → P T = T) ∧
      (∀ T, ‖T - P T‖ ≤ Real.sqrt (343 / 243) * numericalRadius T)) ∧
    (∀ T : ↥(c0SeqSubspace Γ H) →L[ℝ] ↥(c0SeqSubspace Γ H),
      numericalRadius T = 0 ↔
        ∃ L : Γ → (H →L[ℝ] H), (∃ C : ℝ, ∀ j, ‖L j‖ ≤ C) ∧
          (∀ j, IsSkewAdjoint (L j)) ∧ ∀ x j, (T x).1 j = L j (x.1 j)) ∧
    secondNumericalIndex ↥(c0SeqSubspace Γ H) = Real.sqrt (243 / 343) :=
  subSup_secondNumericalIndex_exact hH (c0SeqSubspace Γ H) c0SeqSubspace_single_mem
    fun L _ hC hL _ hx => c0SeqSubspace_diag_mem L hC hL hx

/-- Isometric equivalence `↥(⊤ : Submodule ℝ X) ≃ₗᵢ[ℝ] X`. -/
private def topSubmoduleEquiv (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ↥(⊤ : Submodule ℝ X) ≃ₗᵢ[ℝ] X where
  toLinearEquiv := Submodule.topEquiv
  norm_map' _ := rfl

/-- `CL-01` for `ℓ∞(Γ, H)`: exact second numerical index, contractive projection, and `Z`. -/
theorem cl01_ellInf {Γ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [DecidableEq Γ] [Nontrivial Γ] (hH : (2 : Cardinal) ≤ Module.rank ℝ H) :
    (∃ P : (lp (fun _ : Γ => H) ⊤ →L[ℝ] lp (fun _ : Γ => H) ⊤) →L[ℝ]
        (lp (fun _ : Γ => H) ⊤ →L[ℝ] lp (fun _ : Γ => H) ⊤),
      (∀ T, ‖P T‖ ≤ ‖T‖) ∧
      (∀ T, numericalRadius (P T) = 0) ∧
      (∀ T, numericalRadius T = 0 → P T = T) ∧
      (∀ T, ‖T - P T‖ ≤ Real.sqrt (343 / 243) * numericalRadius T)) ∧
    (∀ T : lp (fun _ : Γ => H) ⊤ →L[ℝ] lp (fun _ : Γ => H) ⊤,
      numericalRadius T = 0 ↔
        ∃ L : Γ → (H →L[ℝ] H), (∃ C : ℝ, ∀ j, ‖L j‖ ≤ C) ∧
          (∀ j, IsSkewAdjoint (L j)) ∧ ∀ x j, (T x) j = L j (x j)) ∧
    secondNumericalIndex (lp (fun _ : Γ => H) ⊤) = Real.sqrt (243 / 343) := by
  let e := topSubmoduleEquiv (lp (fun _ : Γ => H) ⊤)
  obtain ⟨⟨P₀, hP0n, hP0Z, hP0f, hP0r⟩, hZ0, hidx0⟩ :=
    subSup_secondNumericalIndex_exact (Γ := Γ) (H := H) hH ⊤
      (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
  let ce := conjOperator e
  let P : (lp (fun _ : Γ => H) ⊤ →L[ℝ] lp (fun _ : Γ => H) ⊤) →L[ℝ]
      (lp (fun _ : Γ => H) ⊤ →L[ℝ] lp (fun _ : Γ => H) ⊤) :=
    (ce : _ →L[ℝ] _).comp (P₀.comp (ce.symm : _ →L[ℝ] _))
  refine ⟨⟨P, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro T
    change ‖ce (P₀ (ce.symm T))‖ ≤ ‖T‖
    rw [ce.norm_map]
    exact (hP0n _).trans (by rw [ce.symm.norm_map])
  · intro T
    change numericalRadius (ce (P₀ (ce.symm T))) = 0
    rw [numericalRadius_conjOperator]
    exact hP0Z _
  · intro T hT
    have h1 : numericalRadius (ce.symm T) = 0 := by
      rw [← numericalRadius_conjOperator e, ce.apply_symm_apply]; exact hT
    change ce (P₀ (ce.symm T)) = T
    rw [hP0f _ h1, ce.apply_symm_apply]
  · intro T
    have hsub : T - P T = ce (ce.symm T - P₀ (ce.symm T)) := by
      rw [map_sub, ce.apply_symm_apply]; rfl
    rw [hsub, ce.norm_map]
    have h1 := hP0r (ce.symm T)
    rw [← numericalRadius_conjOperator e, ce.apply_symm_apply] at h1
    exact h1
  · intro T
    have hiff := hZ0 (ce.symm T)
    rw [← numericalRadius_conjOperator e, ce.apply_symm_apply] at hiff
    rw [hiff]
    constructor
    · rintro ⟨L, hC, hsk, hact⟩
      exact ⟨L, hC, hsk, fun x j => hact ⟨x, trivial⟩ j⟩
    · rintro ⟨L, hC, hsk, hact⟩
      exact ⟨L, hC, hsk, fun x j => hact x.1 j⟩
  · rw [← secondNumericalIndex_congr e, hidx0]

/-! ### Part B: `ℓ₁(Γ, H)` Exact Second Numerical Index (`CL-01`) -/

section Ell1Spaces

variable {Γ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem ell1_norm_eq_tsum (y : lp (fun _ : Γ => H) 1) : ‖y‖ = ∑' i : Γ, ‖y i‖ := by
  have hp : (0 : ℝ) < (1 : ENNReal).toReal := by simp
  simpa using lp.norm_eq_tsum_rpow hp y

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem ell1_summable_norm (y : lp (fun _ : Γ => H) 1) : Summable (fun i : Γ => ‖y i‖) := by
  have hp : (0 : ℝ) < (1 : ENNReal).toReal := by simp
  simpa using (lp.memℓp y).summable hp

/-- Bounded diagonal operator `(ell1DiagOp L y) j = L j (y j)` on `ℓ₁(Γ, H)`. -/
noncomputable def ell1DiagOp (L : Γ → (H →L[ℝ] H)) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ j, ‖L j‖ ≤ C) :
    lp (fun _ : Γ => H) 1 →L[ℝ] lp (fun _ : Γ => H) 1 :=
  LinearMap.mkContinuous
    { toFun := fun y =>
        ⟨fun j => L j (y j),
          memℓp_gen (by
            simp only [ENNReal.toReal_one, Real.rpow_one]
            refine ((ell1_summable_norm y).mul_left C).of_nonneg_of_le
              (fun j => norm_nonneg _) fun j => ?_
            exact ((L j).le_opNorm (y j)).trans
              (mul_le_mul_of_nonneg_right (hL j) (norm_nonneg _)))⟩
      map_add' := fun x y => by apply lp.ext; funext j; exact map_add (L j) (x j) (y j)
      map_smul' := fun c x => by apply lp.ext; funext j; exact map_smul (L j) c (x j) }
    C
    (fun y => by
      change ‖(⟨fun j => L j (y j), _⟩ : lp (fun _ : Γ => H) 1)‖ ≤ C * ‖y‖
      rw [ell1_norm_eq_tsum, ell1_norm_eq_tsum, ← tsum_mul_left]
      have hs1 : Summable (fun j => ‖L j (y j)‖) :=
        ((ell1_summable_norm y).mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) fun j =>
          ((L j).le_opNorm (y j)).trans (mul_le_mul_of_nonneg_right (hL j) (norm_nonneg _))
      exact hs1.tsum_le_tsum
        (fun j => ((L j).le_opNorm (y j)).trans (mul_le_mul_of_nonneg_right (hL j) (norm_nonneg _)))
        ((ell1_summable_norm y).mul_left C))

omit [CompleteSpace H] in
theorem norm_ell1DiagOp_le (L : Γ → (H →L[ℝ] H)) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ j, ‖L j‖ ≤ C) :
    ‖ell1DiagOp L hC hL‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun y => by
    change ‖(⟨fun j => L j (y j), _⟩ : lp (fun _ : Γ => H) 1)‖ ≤ C * ‖y‖
    rw [ell1_norm_eq_tsum, ell1_norm_eq_tsum, ← tsum_mul_left]
    have hs1 : Summable (fun j => ‖L j (y j)‖) :=
      ((ell1_summable_norm y).mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) fun j =>
        ((L j).le_opNorm (y j)).trans (mul_le_mul_of_nonneg_right (hL j) (norm_nonneg _))
    exact hs1.tsum_le_tsum
      (fun j => ((L j).le_opNorm (y j)).trans (mul_le_mul_of_nonneg_right (hL j) (norm_nonneg _)))
      ((ell1_summable_norm y).mul_left C)

theorem numericalRadius_ell1DiagOp_eq_zero (L : Γ → (H →L[ℝ] H)) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ j, ‖L j‖ ≤ C) (hskew : ∀ j, IsSkewAdjoint (L j)) :
    numericalRadius (ell1DiagOp L hC hL) = 0 := by
  refine le_antisymm ?_ (numericalRadius_nonneg _)
  refine numericalRadius_le_of_norm_id_add_smul_le le_rfl (sq_nonneg C)
    (fun s hs => ?_) (fun s hs => ?_)
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y => ?_
    rw [ell1_norm_eq_tsum, ell1_norm_eq_tsum, ← tsum_mul_left]
    have hrad : 0 ≤ 1 + 2 * 0 * s + C ^ 2 * s ^ 2 := by positivity
    refine (ell1_summable_norm _).tsum_le_tsum (fun j => ?_) ((ell1_summable_norm y).mul_left _)
    have hsq : ‖y j + s • L j (y j)‖ ^ 2 ≤
        (Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖y j‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad, norm_add_sq_real, real_inner_smul_right,
        inner_self_eq_zero_of_isSkewAdjoint (hskew j), mul_zero, mul_zero, add_zero,
        norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
      have hLj : ‖L j (y j)‖ ^ 2 ≤ (C * ‖y j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (((L j).le_opNorm (y j)).trans (mul_le_mul_of_nonneg_right (hL j) (norm_nonneg _))) 2
      nlinarith [sq_nonneg s]
    have hnn : 0 ≤ Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖y j‖ := by positivity
    change ‖y j + s • L j (y j)‖ ≤ Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖y j‖
    nlinarith [norm_nonneg (y j + s • L j (y j))]
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y => ?_
    rw [ell1_norm_eq_tsum, ell1_norm_eq_tsum, ← tsum_mul_left]
    have hrad : 0 ≤ 1 + 2 * 0 * s + C ^ 2 * s ^ 2 := by positivity
    refine (ell1_summable_norm _).tsum_le_tsum (fun j => ?_) ((ell1_summable_norm y).mul_left _)
    have hsq : ‖y j - s • L j (y j)‖ ^ 2 ≤
        (Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖y j‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad, norm_sub_sq_real, real_inner_smul_right,
        inner_self_eq_zero_of_isSkewAdjoint (hskew j), mul_zero, mul_zero, sub_zero,
        norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
      have hLj : ‖L j (y j)‖ ^ 2 ≤ (C * ‖y j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (((L j).le_opNorm (y j)).trans (mul_le_mul_of_nonneg_right (hL j) (norm_nonneg _))) 2
      nlinarith [sq_nonneg s]
    have hnn : 0 ≤ Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖y j‖ := by positivity
    change ‖y j - s • L j (y j)‖ ≤ Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖y j‖
    nlinarith [norm_nonneg (y j - s • L j (y j))]

/-- Bounded dual functional `Λ_F(y) = ∑' i, ⟪F i, y i⟫` on `ℓ₁(Γ, H)`. -/
noncomputable def ell1InnerDual (F : Γ → H) {C : ℝ} (hC : 0 ≤ C) (hF : ∀ i, ‖F i‖ ≤ C) :
    StrongDual ℝ (lp (fun _ : Γ => H) 1) :=
  LinearMap.mkContinuous
    { toFun := fun y => ∑' i : Γ, inner ℝ (F i) (y i)
      map_add' := fun x y => by
        have hs : ∀ z : lp (fun _ : Γ => H) 1, Summable (fun i => inner ℝ (F i) (z i)) := fun z =>
          Summable.of_norm (((ell1_summable_norm z).mul_left C).of_nonneg_of_le
            (fun _ => norm_nonneg _) fun i => by
              rw [Real.norm_eq_abs]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right (hF i) (norm_nonneg _)))
        simp_rw [lp.coeFn_add, Pi.add_apply, inner_add_right]
        exact (hs x).tsum_add (hs y)
      map_smul' := fun c x => by
        simp_rw [lp.coeFn_smul, Pi.smul_apply, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]
        exact tsum_mul_left }
    C
    (fun y => by
      change ‖∑' i : Γ, inner ℝ (F i) (y i)‖ ≤ C * ‖y‖
      have hsn : Summable (fun i => ‖inner ℝ (F i) (y i)‖) :=
        ((ell1_summable_norm y).mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hF i) (norm_nonneg _))
      calc ‖∑' i : Γ, inner ℝ (F i) (y i)‖
          ≤ ∑' i : Γ, ‖inner ℝ (F i) (y i)‖ := norm_tsum_le_tsum_norm hsn
        _ ≤ ∑' i : Γ, C * ‖y i‖ := hsn.tsum_le_tsum (fun i => by
              rw [Real.norm_eq_abs]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right (hF i) (norm_nonneg _)))
            ((ell1_summable_norm y).mul_left C)
        _ = C * ‖y‖ := by rw [tsum_mul_left, ← ell1_norm_eq_tsum])

omit [CompleteSpace H] in
theorem norm_ell1InnerDual_le (F : Γ → H) {C : ℝ} (hC : 0 ≤ C) (hF : ∀ i, ‖F i‖ ≤ C) :
    ‖ell1InnerDual F hC hF‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun y => by
    change ‖∑' i : Γ, inner ℝ (F i) (y i)‖ ≤ C * ‖y‖
    have hsn : Summable (fun i => ‖inner ℝ (F i) (y i)‖) :=
      ((ell1_summable_norm y).mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hF i) (norm_nonneg _))
    calc ‖∑' i : Γ, inner ℝ (F i) (y i)‖
        ≤ ∑' i : Γ, ‖inner ℝ (F i) (y i)‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' i : Γ, C * ‖y i‖ := hsn.tsum_le_tsum (fun i => by
            rw [Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (hF i) (norm_nonneg _)))
          ((ell1_summable_norm y).mul_left C)
      _ = C * ‖y‖ := by rw [tsum_mul_left, ← ell1_norm_eq_tsum]

theorem ell1_opNorm_le_of_single [DecidableEq Γ]
    (U : lp (fun _ : Γ => H) 1 →L[ℝ] lp (fun _ : Γ => H) 1) {M : ℝ} (hM : 0 ≤ M)
    (hcol : ∀ (j : Γ) (u : H), ‖U (lp.single 1 j u)‖ ≤ M * ‖u‖) :
    ‖U‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun y => ?_
  have hsum : HasSum (fun j : Γ => lp.single 1 j (y j)) y :=
    lp.hasSum_single ENNReal.one_ne_top y
  have hUsum : HasSum (fun j : Γ => U (lp.single 1 j (y j))) (U y) :=
    hsum.map U U.continuous
  have hnorm_sum : Summable (fun j : Γ => ‖U (lp.single 1 j (y j))‖) :=
    ((ell1_summable_norm y).mul_left M).of_nonneg_of_le (fun _ => norm_nonneg _) fun j =>
      hcol j (y j)
  calc ‖U y‖ = ‖∑' j : Γ, U (lp.single 1 j (y j))‖ := by rw [hUsum.tsum_eq]
    _ ≤ ∑' j : Γ, ‖U (lp.single 1 j (y j))‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' j : Γ, M * ‖y j‖ :=
        hnorm_sum.tsum_le_tsum (fun j => hcol j (y j)) ((ell1_summable_norm y).mul_left M)
    _ = M * ‖y‖ := by rw [tsum_mul_left, ← ell1_norm_eq_tsum]

/-- Diagonal block `A_j u = (U (δ_j ⊗ u))_j` on `ℓ₁(Γ, H)`. -/
noncomputable def ell1DiagBlock [DecidableEq Γ]
    (U : lp (fun _ : Γ => H) 1 →L[ℝ] lp (fun _ : Γ => H) 1) (j : Γ) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun u => (U (lp.single 1 j u)) j
      map_add' := fun u v => by
        have : lp.single (E := fun _ : Γ => H) 1 j (u + v) =
            lp.single 1 j u + lp.single 1 j v := lp.single_add (E := fun _ : Γ => H) 1 j u v
        rw [this, map_add]; rfl
      map_smul' := fun c u => by
        have : lp.single (E := fun _ : Γ => H) 1 j (c • u) =
            c • lp.single 1 j u := lp.single_smul (E := fun _ : Γ => H) 1 j c u
        rw [this, map_smul]; rfl }
    ‖U‖
    (fun u => by
      change ‖(U (lp.single 1 j u)) j‖ ≤ ‖U‖ * ‖u‖
      calc ‖(U (lp.single 1 j u)) j‖ ≤ ‖U (lp.single 1 j u)‖ := lp.norm_apply_le_norm one_ne_zero _ j
        _ ≤ ‖U‖ * ‖lp.single (E := fun _ : Γ => H) 1 j u‖ := U.le_opNorm _
        _ = ‖U‖ * ‖u‖ := by rw [lp.norm_single zero_lt_one])

omit [CompleteSpace H] in
theorem norm_ell1DiagBlock_le [DecidableEq Γ]
    (U : lp (fun _ : Γ => H) 1 →L[ℝ] lp (fun _ : Γ => H) 1) (j : Γ) :
    ‖ell1DiagBlock U j‖ ≤ ‖U‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg U) fun u => by
    change ‖(U (lp.single 1 j u)) j‖ ≤ ‖U‖ * ‖u‖
    calc ‖(U (lp.single 1 j u)) j‖ ≤ ‖U (lp.single 1 j u)‖ := lp.norm_apply_le_norm one_ne_zero _ j
      _ ≤ ‖U‖ * ‖lp.single (E := fun _ : Γ => H) 1 j u‖ := U.le_opNorm _
      _ = ‖U‖ * ‖u‖ := by rw [lp.norm_single zero_lt_one]

/-- Contractive linear projection `P(U) = diag(skewPart (U_jj))` on `ℓ₁(Γ, H)`. -/
noncomputable def ell1DiagProj [DecidableEq Γ] :
    (lp (fun _ : Γ => H) 1 →L[ℝ] lp (fun _ : Γ => H) 1) →L[ℝ]
      (lp (fun _ : Γ => H) 1 →L[ℝ] lp (fun _ : Γ => H) 1) :=
  letI : NormedAddCommGroup (lp (fun _ : Γ => H) 1 →L[ℝ] lp (fun _ : Γ => H) 1) := inferInstance
  letI : NormedSpace ℝ (lp (fun _ : Γ => H) 1 →L[ℝ] lp (fun _ : Γ => H) 1) := inferInstance
  LinearMap.mkContinuous
    { toFun := fun U =>
        ell1DiagOp (fun j => skewPart (ell1DiagBlock U j)) (norm_nonneg U)
          (fun j => (norm_skewPart_le _).trans (norm_ell1DiagBlock_le U j))
      map_add' := fun U₁ U₂ => by
        ext y j
        change skewPart (ell1DiagBlock (U₁ + U₂) j) (y j) =
          skewPart (ell1DiagBlock U₁ j) (y j) + skewPart (ell1DiagBlock U₂ j) (y j)
        have hblk : ell1DiagBlock (U₁ + U₂) j = ell1DiagBlock U₁ j + ell1DiagBlock U₂ j := by
          ext u; rfl
        rw [hblk]
        simp only [skewPart, map_add, add_apply, sub_apply, smul_apply]
        module
      map_smul' := fun c U => by
        ext y j
        change skewPart (ell1DiagBlock (c • U) j) (y j) = c • skewPart (ell1DiagBlock U j) (y j)
        have hblk : ell1DiagBlock (c • U) j = c • ell1DiagBlock U j := by ext u; rfl
        rw [hblk]
        simp only [skewPart, map_smul, smul_apply, sub_apply]
        module }
    1
    (fun U => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact norm_ell1DiagOp_le _ (norm_nonneg U) _)

/-- Column state inequality on `ℓ₁(Γ, H)`: `|⟪u, A_j u⟫| + ∑'_{i ≠ j} ‖(U (δ_j u))_i‖ ≤ v(U)`. -/
theorem ell1_column_state_le [DecidableEq Γ]
    (U : lp (fun _ : Γ => H) 1 →L[ℝ] lp (fun _ : Γ => H) 1)
    (j : Γ) {u : H} (hu : ‖u‖ = 1) :
    |inner ℝ u (ell1DiagBlock U j u)| +
      ∑' i : Γ, (if i = j then (0 : ℝ) else ‖(U (lp.single 1 j u)) i‖) ≤ numericalRadius U := by
  classical
  set y := U (lp.single 1 j u)
  set ε : ℝ := if 0 ≤ inner ℝ u (y j) then 1 else -1
  have hεabs : |ε| = 1 := by by_cases h : 0 ≤ inner ℝ u (y j) <;> simp [ε, h]
  let F : Γ → H := fun i =>
    if i = j then u
    else if y i = 0 then 0
    else (ε * ‖y i‖⁻¹) • y i
  have hF : ∀ i, ‖F i‖ ≤ 1 := by
    intro i
    by_cases hij : i = j
    · simp [F, hij, hu]
    · by_cases hyi : y i = 0
      · simp [F, hij, hyi]
      · have hpos : 0 < ‖y i‖ := norm_pos_iff.mpr hyi
        simp only [F, hij, hyi, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_mul, hεabs, one_mul,
          abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne', le_refl]
  let Λ := ell1InnerDual F zero_le_one hF
  have hpair : IsNormingPair (lp.single 1 j u) Λ := by
    have hval : Λ (lp.single 1 j u) = 1 := by
      change ∑' i : Γ, inner ℝ (F i) ((lp.single 1 j u : lp (fun _ : Γ => H) 1) i) = 1
      rw [tsum_eq_single j]
      · simp [F, lp.single_apply, hu]
      · intro i hij; simp [lp.single_apply, hij]
    refine ⟨by rw [lp.norm_single zero_lt_one, hu],
      le_antisymm (norm_ell1InnerDual_le F zero_le_one hF) ?_, hval⟩
    have h1 := Λ.le_opNorm (lp.single 1 j u)
    rw [hval, lp.norm_single zero_lt_one, hu, mul_one, Real.norm_eq_abs, abs_one] at h1
    exact h1
  have hbound := le_numericalRadius U hpair
  have hsum_off : Summable (fun i : Γ => if i = j then (0 : ℝ) else ‖y i‖) :=
    (ell1_summable_norm y).of_nonneg_of_le (fun i => by split_ifs <;> positivity)
      (fun i => by split_ifs <;> simp [norm_nonneg])
  have heval : Λ y = ε * (|inner ℝ u (y j)| + ∑' i : Γ, if i = j then (0 : ℝ) else ‖y i‖) := by
    change ∑' i : Γ, inner ℝ (F i) (y i) = _
    have hterm : ∀ i : Γ, inner ℝ (F i) (y i) =
        (if i = j then inner ℝ u (y j) else 0) + ε * (if i = j then (0 : ℝ) else ‖y i‖) := by
      intro i
      by_cases hij : i = j
      · subst hij; simp [F]
      · by_cases hyi : y i = 0
        · simp [F, hij, hyi]
        · have hpos : 0 < ‖y i‖ := norm_pos_iff.mpr hyi
          simp only [F, hij, hyi, ↓reduceIte, zero_add, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq]
          rw [sq, mul_assoc, ← mul_assoc ‖y i‖⁻¹, inv_mul_cancel₀ hpos.ne', one_mul]
    simp_rw [hterm]
    have hs1 : Summable (fun i : Γ => if i = j then inner ℝ u (y j) else 0) :=
      summable_of_ne_finset_zero (s := {j}) fun i hi => by
        simp only [Finset.mem_singleton] at hi; simp [hi]
    rw [hs1.tsum_add (hsum_off.mul_left ε), tsum_ite_eq, tsum_mul_left]
    have hεdiag : inner ℝ u (y j) = ε * |inner ℝ u (y j)| := by
      by_cases h : 0 ≤ inner ℝ u (y j)
      · simp [ε, h, abs_of_nonneg h]
      · simp only [ε, h, ↓reduceIte, abs_of_neg (lt_of_not_ge h)]; ring
    conv_lhs => rw [hεdiag]
    ring
  rw [show Λ (U (lp.single 1 j u)) = Λ y from rfl, heval, abs_mul, hεabs, one_mul,
    abs_of_nonneg (add_nonneg (abs_nonneg _) (tsum_nonneg fun i => by split_ifs <;> positivity))]
    at hbound
  exact hbound

end Ell1Spaces

/-- `CL-01` for `ℓ₁(Γ, H)`: exact second numerical index, contractive projection, and `Z`. -/
theorem cl01_ell1 {Γ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [DecidableEq Γ] [Nontrivial Γ] (hH : (2 : Cardinal) ≤ Module.rank ℝ H) :
    (∃ P : (lp (fun _ : Γ => H) 1 →L[ℝ] lp (fun _ : Γ => H) 1) →L[ℝ]
        (lp (fun _ : Γ => H) 1 →L[ℝ] lp (fun _ : Γ => H) 1),
      (∀ U, ‖P U‖ ≤ ‖U‖) ∧
      (∀ U, numericalRadius (P U) = 0) ∧
      (∀ U, numericalRadius U = 0 → P U = U) ∧
      (∀ U, ‖U - P U‖ ≤ Real.sqrt (343 / 243) * numericalRadius U)) ∧
    (∀ U : lp (fun _ : Γ => H) 1 →L[ℝ] lp (fun _ : Γ => H) 1,
      numericalRadius U = 0 ↔
        ∃ L : Γ → (H →L[ℝ] H), (∃ C : ℝ, ∀ j, ‖L j‖ ≤ C) ∧
          (∀ j, IsSkewAdjoint (L j)) ∧ ∀ y j, (U y) j = L j (y j)) ∧
    secondNumericalIndex (lp (fun _ : Γ => H) 1) = Real.sqrt (243 / 343) := by
  classical
  let P := ell1DiagProj (Γ := Γ) (H := H)
  have hPnorm : ∀ U, ‖P U‖ ≤ ‖U‖ := fun U =>
    norm_ell1DiagOp_le _ (norm_nonneg U) (fun j => (norm_skewPart_le _).trans (norm_ell1DiagBlock_le U j))
  have hPZ : ∀ U, numericalRadius (P U) = 0 := fun U =>
    numericalRadius_ell1DiagOp_eq_zero _ (norm_nonneg U) (fun j => (norm_skewPart_le _).trans (norm_ell1DiagBlock_le U j)) fun j => isSkewAdjoint_skewPart _
  have hPres : ∀ U, ‖U - P U‖ ≤ Real.sqrt (343 / 243) * numericalRadius U := by
    intro U
    refine ell1_opNorm_le_of_single (U - P U)
      (mul_nonneg (Real.sqrt_nonneg _) (numericalRadius_nonneg U)) fun j u => ?_
    by_cases hu0 : u = 0
    · simp [hu0, lp.single_zero]
    have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    suffices hunit : ∀ w : H, ‖w‖ = 1 →
        ‖(U - P U) (lp.single 1 j w)‖ ≤ Real.sqrt (343 / 243) * numericalRadius U by
      have hw : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hun), inv_mul_cancel₀ hun.ne']
      have h1 := hunit (‖u‖⁻¹ • u) hw
      have hsingle : lp.single (E := fun _ : Γ => H) 1 j (‖u‖⁻¹ • u) =
          ‖u‖⁻¹ • lp.single 1 j u := lp.single_smul (E := fun _ : Γ => H) 1 j _ u
      rw [hsingle, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hun)] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 hun.le
      rw [← mul_assoc, mul_inv_cancel₀ hun.ne', one_mul, mul_comm ‖u‖] at hmul
      exact hmul
    intro w hw
    set y := U (lp.single 1 j w)
    let F : Γ → H := fun i =>
      if i = j then 0
      else if y i = 0 then 0
      else ‖y i‖⁻¹ • y i
    have hF : ∀ i, ‖F i‖ ≤ 1 := by
      intro i
      by_cases hij : i = j
      · simp [F, hij]
      · by_cases hyi : y i = 0
        · simp [F, hij, hyi]
        · have hp : 0 < ‖y i‖ := norm_pos_iff.mpr hyi
          simp only [F, hij, hyi, ↓reduceIte, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne', le_refl]
    let φ : StrongDual ℝ H :=
      (ell1InnerDual F zero_le_one hF).comp
        (U.comp (lp.singleContinuousLinearMap (𝕜 := ℝ) (E := fun _ : Γ => H) (p := 1) j))
    have hφ_le : ∀ v : H, |φ v| ≤ ∑' i : Γ, if i = j then (0 : ℝ) else ‖(U (lp.single 1 j v)) i‖ := by
      intro v
      set yv := U (lp.single 1 j v)
      have hsn : Summable (fun i => ‖inner ℝ (F i) (yv i)‖) :=
        (ell1_summable_norm yv).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (by calc ‖F i‖ * ‖yv i‖ ≤ 1 * ‖yv i‖ :=
                      mul_le_mul_of_nonneg_right (hF i) (norm_nonneg _)
                  _ = ‖yv i‖ := one_mul _)
      have hso : Summable (fun i => if i = j then (0 : ℝ) else ‖yv i‖) :=
        (ell1_summable_norm yv).of_nonneg_of_le (fun i => by split_ifs <;> positivity)
          (fun i => by split_ifs <;> simp [norm_nonneg])
      change |∑' i : Γ, inner ℝ (F i) (yv i)| ≤ _
      calc |∑' i : Γ, inner ℝ (F i) (yv i)| = ‖∑' i : Γ, inner ℝ (F i) (yv i)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∑' i : Γ, ‖inner ℝ (F i) (yv i)‖ := norm_tsum_le_tsum_norm hsn
        _ ≤ ∑' i : Γ, if i = j then (0 : ℝ) else ‖yv i‖ :=
            hsn.tsum_le_tsum (fun i => by
              by_cases hij : i = j
              · simp [F, hij]
              · simp only [hij, ↓reduceIte, Real.norm_eq_abs]
                exact (abs_real_inner_le_norm _ _).trans
                  (by calc ‖F i‖ * ‖yv i‖ ≤ 1 * ‖yv i‖ :=
                            mul_le_mul_of_nonneg_right (hF i) (norm_nonneg _)
                        _ = ‖yv i‖ := one_mul _)) hso
    have hrow : ∀ v : H, ‖v‖ = 1 →
        |inner ℝ v (ell1DiagBlock U j v)| + |φ v| ≤ numericalRadius U := fun v hv =>
      (add_le_add le_rfl (hφ_le v)).trans (ell1_column_state_le U j hv)
    have hbound := PlanarCore.hilbert_row_functional_le hH (ell1DiagBlock U j) φ hrow hw
    have hφw : φ w = ∑' i : Γ, if i = j then (0 : ℝ) else ‖y i‖ := by
      change ∑' i : Γ, inner ℝ (F i) (y i) = _
      congr 1; funext i
      by_cases hij : i = j
      · simp [F, hij]
      · by_cases hyi : y i = 0
        · simp [F, hij, hyi]
        · have hp : 0 < ‖y i‖ := norm_pos_iff.mpr hyi
          simp only [F, hij, hyi, ↓reduceIte, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq]
          rw [sq, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
    have hnorm_split : ‖(U - P U) (lp.single 1 j w)‖ =
        ‖symPart (ell1DiagBlock U j) w‖ + ∑' i : Γ, if i = j then (0 : ℝ) else ‖y i‖ := by
      rw [ell1_norm_eq_tsum]
      have hterm : ∀ i : Γ, ‖((U - P U) (lp.single 1 j w)) i‖ =
          (if i = j then ‖symPart (ell1DiagBlock U j) w‖ else 0) +
          (if i = j then (0 : ℝ) else ‖y i‖) := by
        intro i
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, add_zero]
          have hsub : ((U - P U) (lp.single 1 i w)) i = symPart (ell1DiagBlock U i) w := by
            change ell1DiagBlock U i w - skewPart (ell1DiagBlock U i) ((lp.single (E := fun _ : Γ => H) 1 i w) i) = _
            rw [lp.single_apply, Pi.single_eq_same]
            exact congrArg (fun L : H →L[ℝ] H => L w) (sub_skewPart (ell1DiagBlock U i))
          rw [hsub]
        · simp only [hij, ↓reduceIte, zero_add]
          have hsub : ((U - P U) (lp.single 1 j w)) i = y i := by
            change y i - skewPart (ell1DiagBlock U i) ((lp.single (E := fun _ : Γ => H) 1 j w) i) = y i
            rw [lp.single_apply, Pi.single_eq_of_ne hij, map_zero, sub_zero]
          rw [hsub]
      simp_rw [hterm]
      have hs1 : Summable (fun i : Γ => if i = j then ‖symPart (ell1DiagBlock U j) w‖ else 0) :=
        summable_of_ne_finset_zero (s := {j}) fun i hi => by
          simp only [Finset.mem_singleton] at hi; simp [hi]
      have hs2 : Summable (fun i : Γ => if i = j then (0 : ℝ) else ‖y i‖) :=
        (ell1_summable_norm y).of_nonneg_of_le (fun i => by split_ifs <;> positivity)
          (fun i => by split_ifs <;> simp [norm_nonneg])
      rw [hs1.tsum_add hs2, tsum_ite_eq]
    rw [hnorm_split, ← hφw]
    exact (add_le_add le_rfl (le_abs_self (φ w))).trans hbound
  have hPfix : ∀ U, numericalRadius U = 0 → P U = U := fun U hU => by
    have h0 : ‖U - P U‖ ≤ 0 := by have h := hPres U; rw [hU, mul_zero] at h; exact h
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))).symm
  have hZchar : ∀ U : lp (fun _ : Γ => H) 1 →L[ℝ] lp (fun _ : Γ => H) 1,
      numericalRadius U = 0 ↔
        ∃ L : Γ → (H →L[ℝ] H), (∃ C : ℝ, ∀ j, ‖L j‖ ≤ C) ∧
          (∀ j, IsSkewAdjoint (L j)) ∧ ∀ y j, (U y) j = L j (y j) := by
    intro U
    constructor
    · intro hU
      refine ⟨fun j => skewPart (ell1DiagBlock U j),
        ⟨‖U‖, fun j => (norm_skewPart_le _).trans (norm_ell1DiagBlock_le U j)⟩,
        fun j => isSkewAdjoint_skewPart _, fun y j => ?_⟩
      calc (U y) j = ((P U) y) j := by rw [hPfix U hU]
        _ = skewPart (ell1DiagBlock U j) (y j) := rfl
    · rintro ⟨L, ⟨C, hC⟩, hskew, hU⟩
      have hC0 : 0 ≤ max C 0 := le_max_right C 0
      have hL' : ∀ j, ‖L j‖ ≤ max C 0 := fun j => (hC j).trans (le_max_left C 0)
      have hUeq : U = ell1DiagOp L hC0 hL' := by ext y j; exact hU y j
      rw [hUeq]
      exact numericalRadius_ell1DiagOp_eq_zero L hC0 hL' hskew
  obtain ⟨j₀, j₁, hjne⟩ := exists_pair_ne Γ
  obtain ⟨e₁, e₂, he₁, he₂, he12⟩ := exists_orthonormal_pair_of_rank_ge_two hH
  have hnt : Nontrivial (lp (fun _ : Γ => H) 1) := by
    refine ⟨⟨lp.single 1 j₀ e₁, 0, ?_⟩⟩
    intro h
    have hn := congrArg norm h
    rw [lp.norm_single zero_lt_one, he₁, norm_zero] at hn
    norm_num at hn
  have hlower : Real.sqrt (243 / 343) ≤ secondNumericalIndex (lp (fun _ : Γ => H) 1) := by
    rw [← PlanarCore.sharp_const_eq.2.2]
    exact le_secondNumericalIndex_of_residual (Real.sqrt_pos.mpr (by norm_num))
      fun U => ⟨P U, hPZ U, hPres U⟩
  let A := PlanarCore.rank2Op e₁ e₂
  let eval0 : lp (fun _ : Γ => H) 1 →L[ℝ] H :=
    LinearMap.mkContinuous
      { toFun := fun y => y j₀, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      1 (fun y => by rw [one_mul]; exact lp.norm_apply_le_norm one_ne_zero y j₀)
  let T' : lp (fun _ : Γ => H) 1 →L[ℝ] lp (fun _ : Γ => H) 1 :=
    (lp.singleContinuousLinearMap (𝕜 := ℝ) (E := fun _ : Γ => H) (p := 1) j₀).comp (A.comp eval0) +
    (lp.singleContinuousLinearMap (𝕜 := ℝ) (E := fun _ : Γ => H) (p := 1) j₁).comp
      ((8 : ℝ) • (((InnerProductSpace.toDual ℝ H e₂).comp eval0).smulRight e₁))
  have hT'_apply : ∀ (y : lp (fun _ : Γ => H) 1) (j : Γ),
      (T' y) j = (if j = j₀ then A (y j₀) else 0) +
        (if j = j₁ then (8 * inner ℝ e₂ (y j₀)) • e₁ else 0) := by
    intro y j
    change (lp.single 1 j₀ (A (y j₀)) : lp (fun _ : Γ => H) 1) j +
      (lp.single 1 j₁ ((8 : ℝ) • ((inner ℝ e₂ (y j₀)) • e₁)) : lp (fun _ : Γ => H) 1) j = _
    by_cases h0 : j = j₀ <;> by_cases h1 : j = j₁ <;>
      simp [lp.single_apply, Pi.single_apply, h0, h1, smul_smul]
  have hvT' : numericalRadius T' ≤ 9 := by
    refine numericalRadius_le_of_norm_id_add_smul_linear (by norm_num : (0 : ℝ) ≤ 9) (by norm_num : (0 : ℝ) ≤ 49 / 2)
      (fun s hs => ?_) (fun s hs => ?_)
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
      have hterm : ∀ j : Γ, ‖((ContinuousLinearMap.id ℝ (lp (fun _ : Γ => H) 1) + s • T') y) j‖ ≤
          ‖y j‖ + (if j = j₀ then (9 * s + (49 / 2) * s ^ 2) * ‖y j₀‖ - 8 * s * |inner ℝ e₂ (y j₀)|
            else 0) + (if j = j₁ then 8 * s * |inner ℝ e₂ (y j₀)| else 0) := by
        intro j
        change ‖y j + s • (T' y) j‖ ≤ _
        rw [hT'_apply]
        by_cases hj0 : j = j₀
        · subst hj0
          simp only [↓reduceIte, hjne, add_zero, smul_add, smul_zero]
          by_cases hy0 : y j = 0
          · simp [hy0]
          have hyp : 0 < ‖y j‖ := norm_pos_iff.mpr hy0
          set v := ‖y j‖⁻¹ • y j
          have hv : ‖v‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hyp), inv_mul_cancel₀ hyp.ne']
          have hq := PlanarCore.rank2Op_quad_add_le he₁ he₂ he12 hv.le
          have hA2 : ‖A v‖ ^ 2 ≤ 49 := by
            rw [PlanarCore.rank2Op_norm_sq he₁ he₂ he12]
            have hb := PlanarCore.bessel_pair_sq he₁ he₂ he12 v
            rw [hv] at hb
            nlinarith [sq_nonneg (inner ℝ e₁ v), sq_nonneg (inner ℝ e₂ v)]
          have hsq1 : ‖v + s • A v‖ ^ 2 ≤ (1 + s * |inner ℝ v (A v)| + (49 / 2) * s ^ 2) ^ 2 := by
            rw [norm_add_sq_real, real_inner_smul_right, hv, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
              mul_pow]
            have h1 : inner ℝ v (A v) ≤ |inner ℝ v (A v)| := le_abs_self _
            have h2 : 0 ≤ (s * |inner ℝ v (A v)| + (49 / 2) * s ^ 2) ^ 2 := sq_nonneg _
            nlinarith [sq_nonneg s]
          have hle_v : ‖v + s • A v‖ ≤ 1 + s * |inner ℝ v (A v)| + (49 / 2) * s ^ 2 := by
            nlinarith [norm_nonneg (v + s • A v), mul_nonneg hs.le (abs_nonneg (inner ℝ v (A v))), sq_nonneg s]
          have hle_y : ‖y j + s • A (y j)‖ ≤
              ‖y j‖ * (1 + s * |inner ℝ v (A v)| + (49 / 2) * s ^ 2) := by
            have heq : y j + s • A (y j) = ‖y j‖ • (v + s • A v) := by
              dsimp only [v]
              rw [smul_add, map_smul, smul_comm s ‖y j‖⁻¹, smul_smul, smul_smul,
                mul_inv_cancel₀ hyp.ne', one_smul, one_smul]
            rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hyp]
            exact mul_le_mul_of_nonneg_left hle_v hyp.le
          have hinner_v : ‖y j‖ * |inner ℝ e₂ v| = |inner ℝ e₂ (y j)| := by
            rw [show inner ℝ e₂ v = ‖y j‖⁻¹ * inner ℝ e₂ (y j) by simp [v, inner_smul_right],
              abs_mul, abs_of_pos (inv_pos.mpr hyp), ← mul_assoc, mul_inv_cancel₀ hyp.ne', one_mul]
          nlinarith [mul_le_mul_of_nonneg_left hq (mul_nonneg hyp.le hs.le)]
        · by_cases hj1 : j = j₁
          · subst hj1
            simp only [hj0, ↓reduceIte, zero_add]
            have h1 : ‖s • ((8 * inner ℝ e₂ (y j₀)) • e₁)‖ = 8 * s * |inner ℝ e₂ (y j₀)| := by
              rw [norm_smul, norm_smul, he₁, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos hs, abs_mul, abs_of_nonneg (by norm_num)]
              ring
            exact (norm_add_le _ _).trans (by rw [h1]; linarith)
          · simp [hj0, hj1]
      rw [ell1_norm_eq_tsum, ell1_norm_eq_tsum]
      have hs0 : Summable (fun j : Γ =>
          if j = j₀ then (9 * s + (49 / 2) * s ^ 2) * ‖y j₀‖ - 8 * s * |inner ℝ e₂ (y j₀)| else 0) :=
        summable_of_ne_finset_zero (s := {j₀}) fun j hj => by
          simp only [Finset.mem_singleton] at hj; simp [hj]
      have hs1 : Summable (fun j : Γ => if j = j₁ then 8 * s * |inner ℝ e₂ (y j₀)| else 0) :=
        summable_of_ne_finset_zero (s := {j₁}) fun j hj => by
          simp only [Finset.mem_singleton] at hj; simp [hj]
      have htot := (ell1_summable_norm _).tsum_le_tsum hterm (((ell1_summable_norm y).add hs0).add hs1)
      rw [((ell1_summable_norm y).add hs0).tsum_add hs1, (ell1_summable_norm y).tsum_add hs0,
        tsum_ite_eq, tsum_ite_eq] at htot
      have hy0le : ‖y j₀‖ ≤ ∑' i : Γ, ‖y i‖ := by
        rw [← ell1_norm_eq_tsum]; exact lp.norm_apply_le_norm one_ne_zero y j₀
      nlinarith [sq_nonneg s]
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
      have hterm : ∀ j : Γ, ‖((ContinuousLinearMap.id ℝ (lp (fun _ : Γ => H) 1) - s • T') y) j‖ ≤
          ‖y j‖ + (if j = j₀ then (9 * s + (49 / 2) * s ^ 2) * ‖y j₀‖ - 8 * s * |inner ℝ e₂ (y j₀)|
            else 0) + (if j = j₁ then 8 * s * |inner ℝ e₂ (y j₀)| else 0) := by
        intro j
        change ‖y j - s • (T' y) j‖ ≤ _
        rw [hT'_apply]
        by_cases hj0 : j = j₀
        · subst hj0
          simp only [↓reduceIte, hjne, add_zero, smul_add, smul_zero]
          by_cases hy0 : y j = 0
          · simp [hy0]
          have hyp : 0 < ‖y j‖ := norm_pos_iff.mpr hy0
          set v := ‖y j‖⁻¹ • y j
          have hv : ‖v‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hyp), inv_mul_cancel₀ hyp.ne']
          have hq := PlanarCore.rank2Op_quad_add_le he₁ he₂ he12 hv.le
          have hA2 : ‖A v‖ ^ 2 ≤ 49 := by
            rw [PlanarCore.rank2Op_norm_sq he₁ he₂ he12]
            have hb := PlanarCore.bessel_pair_sq he₁ he₂ he12 v
            rw [hv] at hb
            nlinarith [sq_nonneg (inner ℝ e₁ v), sq_nonneg (inner ℝ e₂ v)]
          have hsq1 : ‖v - s • A v‖ ^ 2 ≤ (1 + s * |inner ℝ v (A v)| + (49 / 2) * s ^ 2) ^ 2 := by
            rw [norm_sub_sq_real, real_inner_smul_right, hv, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
              mul_pow]
            have h1 : -|inner ℝ v (A v)| ≤ inner ℝ v (A v) := neg_abs_le _
            have h2 : 0 ≤ (s * |inner ℝ v (A v)| + (49 / 2) * s ^ 2) ^ 2 := sq_nonneg _
            nlinarith [sq_nonneg s]
          have hle_v : ‖v - s • A v‖ ≤ 1 + s * |inner ℝ v (A v)| + (49 / 2) * s ^ 2 := by
            nlinarith [norm_nonneg (v - s • A v), mul_nonneg hs.le (abs_nonneg (inner ℝ v (A v))), sq_nonneg s]
          have hle_y : ‖y j - s • A (y j)‖ ≤
              ‖y j‖ * (1 + s * |inner ℝ v (A v)| + (49 / 2) * s ^ 2) := by
            have heq : y j - s • A (y j) = ‖y j‖ • (v - s • A v) := by
              dsimp only [v]
              rw [smul_sub, map_smul, smul_comm s ‖y j‖⁻¹, smul_smul, smul_smul,
                mul_inv_cancel₀ hyp.ne', one_smul, one_smul]
            rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hyp]
            exact mul_le_mul_of_nonneg_left hle_v hyp.le
          have hinner_v : ‖y j‖ * |inner ℝ e₂ v| = |inner ℝ e₂ (y j)| := by
            rw [show inner ℝ e₂ v = ‖y j‖⁻¹ * inner ℝ e₂ (y j) by simp [v, inner_smul_right],
              abs_mul, abs_of_pos (inv_pos.mpr hyp), ← mul_assoc, mul_inv_cancel₀ hyp.ne', one_mul]
          nlinarith [mul_le_mul_of_nonneg_left hq (mul_nonneg hyp.le hs.le)]
        · by_cases hj1 : j = j₁
          · subst hj1
            simp only [hj0, ↓reduceIte, zero_add]
            have h1 : ‖s • ((8 * inner ℝ e₂ (y j₀)) • e₁)‖ = 8 * s * |inner ℝ e₂ (y j₀)| := by
              rw [norm_smul, norm_smul, he₁, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos hs, abs_mul, abs_of_nonneg (by norm_num)]
              ring
            exact (norm_sub_le _ _).trans (by rw [h1]; linarith)
          · simp [hj0, hj1]
      rw [ell1_norm_eq_tsum, ell1_norm_eq_tsum]
      have hs0 : Summable (fun j : Γ =>
          if j = j₀ then (9 * s + (49 / 2) * s ^ 2) * ‖y j₀‖ - 8 * s * |inner ℝ e₂ (y j₀)| else 0) :=
        summable_of_ne_finset_zero (s := {j₀}) fun j hj => by
          simp only [Finset.mem_singleton] at hj; simp [hj]
      have hs1 : Summable (fun j : Γ => if j = j₁ then 8 * s * |inner ℝ e₂ (y j₀)| else 0) :=
        summable_of_ne_finset_zero (s := {j₁}) fun j hj => by
          simp only [Finset.mem_singleton] at hj; simp [hj]
      have htot := (ell1_summable_norm _).tsum_le_tsum hterm (((ell1_summable_norm y).add hs0).add hs1)
      rw [((ell1_summable_norm y).add hs0).tsum_add hs1, (ell1_summable_norm y).tsum_add hs0,
        tsum_ite_eq, tsum_ite_eq] at htot
      have hy0le : ‖y j₀‖ ≤ ∑' i : Γ, ‖y i‖ := by
        rw [← ell1_norm_eq_tsum]; exact lp.norm_apply_le_norm one_ne_zero y j₀
      nlinarith [sq_nonneg s]
  have hqT' : 7 * Real.sqrt (7 / 3) ≤ quotientNorm T' := by
    refine le_quotientNorm fun K hK => ?_
    obtain ⟨L, _, hskew, hKL⟩ := (hZchar K).mp hK
    obtain ⟨u, hu, hlow⟩ := PlanarCore.rank2Op_skew_lower he₁ he₂ he12 (hskew j₀)
    have hnorm := (T' - K).le_opNorm (lp.single 1 j₀ u)
    rw [lp.norm_single zero_lt_one, hu, mul_one] at hnorm
    have htsum : ‖(T' - K) (lp.single 1 j₀ u)‖ = ‖(A - L j₀) u‖ + 8 * |inner ℝ e₂ u| := by
      rw [ell1_norm_eq_tsum]
      have hterm : ∀ j : Γ, ‖((T' - K) (lp.single 1 j₀ u)) j‖ =
          (if j = j₀ then ‖(A - L j₀) u‖ else 0) +
          (if j = j₁ then 8 * |inner ℝ e₂ u| else 0) := by
        intro j
        change ‖(T' (lp.single 1 j₀ u)) j - (K (lp.single 1 j₀ u)) j‖ = _
        rw [hT'_apply, hKL]
        by_cases hj0 : j = j₀
        · subst hj0
          simp [lp.single_apply, hjne]
        · by_cases hj1 : j = j₁
          · subst hj1
            simp only [hj0, ↓reduceIte, zero_add, lp.single_apply, Pi.single_eq_same,
              Pi.single_eq_of_ne hj0, map_zero, sub_zero, norm_smul, he₁, mul_one,
              Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
          · simp [hj0, hj1, lp.single_apply]
      simp_rw [hterm]
      have hs0 : Summable (fun j : Γ => if j = j₀ then ‖(A - L j₀) u‖ else 0) :=
        summable_of_ne_finset_zero (s := {j₀}) fun j hj => by
          simp only [Finset.mem_singleton] at hj; simp [hj]
      have hs1 : Summable (fun j : Γ => if j = j₁ then 8 * |inner ℝ e₂ u| else 0) :=
        summable_of_ne_finset_zero (s := {j₁}) fun j hj => by
          simp only [Finset.mem_singleton] at hj; simp [hj]
      rw [hs0.tsum_add hs1, tsum_ite_eq, tsum_ite_eq]
    linarith
  have hupper : secondNumericalIndex (lp (fun _ : Γ => H) 1) ≤ Real.sqrt (243 / 343) := by
    have hqpos : 0 < quotientNorm T' := lt_of_lt_of_le (by positivity) hqT'
    calc secondNumericalIndex (lp (fun _ : Γ => H) 1) ≤ numericalRadius T' / quotientNorm T' :=
          secondNumericalIndex_le_div hqpos
      _ ≤ 9 / (7 * Real.sqrt (7 / 3)) := by
          rw [div_le_div_iff₀ hqpos (by positivity)]
          calc numericalRadius T' * (7 * Real.sqrt (7 / 3))
              ≤ 9 * (7 * Real.sqrt (7 / 3)) :=
                mul_le_mul_of_nonneg_right hvT' (by positivity)
            _ ≤ 9 * quotientNorm T' := mul_le_mul_of_nonneg_left hqT' (by norm_num)
      _ = Real.sqrt (243 / 343) := PlanarCore.sharp_const_eq.1
  exact ⟨⟨P, hPnorm, hPZ, hPfix, hPres⟩, hZchar, le_antisymm hupper hlower⟩

/-- Singleton index set `|Γ| = 1`: all three sequence spaces are isometric to `H`, so `n' = 1`. -/
theorem cl01_singleton {Γ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Unique Γ] [Nontrivial H] :
    secondNumericalIndex (lp (fun _ : Γ => H) 1) = 1 ∧
    secondNumericalIndex ↥(c0SeqSubspace Γ H) = 1 ∧
    secondNumericalIndex (lp (fun _ : Γ => H) ⊤) = 1 := by
  let e1 : lp (fun _ : Γ => H) 1 ≃ₗᵢ[ℝ] H :=
    { toFun := fun x => x default
      invFun := fun u => lp.single 1 default u
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by
        ext j; rw [Unique.eq_default j]; simp [lp.single_apply]
      right_inv := fun u => by simp [lp.single_apply]
      norm_map' := fun x => by
        change ‖x default‖ = ‖x‖
        rw [ell1_norm_eq_tsum, tsum_eq_single default fun j hj => absurd (Unique.eq_default j) hj] }
  let eInf : lp (fun _ : Γ => H) ⊤ ≃ₗᵢ[ℝ] H :=
    { toFun := fun x => x default
      invFun := fun u => lp.single ⊤ default u
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by
        ext j; rw [Unique.eq_default j]; simp [lp.single_apply]
      right_inv := fun u => by simp [lp.single_apply]
      norm_map' := fun x => by
        change ‖x default‖ = ‖x‖
        rw [lp.norm_eq_ciSup, ciSup_unique] }
  let e0 : ↥(c0SeqSubspace Γ H) ≃ₗᵢ[ℝ] H :=
    { toFun := fun x => x.1 default
      invFun := fun u => ⟨lp.single ⊤ default u, c0SeqSubspace_single_mem default u⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Subtype.ext (by
        ext j; rw [Unique.eq_default j]; simp [lp.single_apply])
      right_inv := fun u => by simp [lp.single_apply]
      norm_map' := fun x => by
        change ‖x.1 default‖ = ‖x.1‖
        rw [lp.norm_eq_ciSup, ciSup_unique] }
  refine ⟨?_, ?_, ?_⟩
  · rw [secondNumericalIndex_congr e1, secondNumericalIndex_hilbert_eq_one]
  · rw [secondNumericalIndex_congr e0, secondNumericalIndex_hilbert_eq_one]
  · rw [secondNumericalIndex_congr eInf, secondNumericalIndex_hilbert_eq_one]

/-! ### Part C: Corollary 2.3 — Finite `K` and `C(StoneCech Γ, H)` -/

section Corollary23

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Isometric equivalence `C(K, H) ≃ₗᵢ[ℝ] ℓ∞(K, H)` for finite compact Hausdorff `K`. -/
noncomputable def continuousMapFiniteEquivEllInf (K : Type*) [TopologicalSpace K]
    [T2Space K] [Finite K] :
    C(K, H) ≃ₗᵢ[ℝ] lp (fun _ : K => H) ⊤ := by
  haveI : DiscreteTopology K := Finite.instDiscreteTopology
  haveI : CompactSpace K := Finite.compactSpace
  refine
    { toFun := fun f => ⟨fun k => f k, memℓp_infty ⟨‖f‖, by rintro _ ⟨k, rfl⟩; exact f.norm_coe_le_norm k⟩⟩
      invFun := fun x => ⟨fun k => x k, continuous_of_discreteTopology⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      norm_map' := fun f => ?_ }
  refine le_antisymm ?_ ?_
  · exact lp.norm_le_of_forall_le (norm_nonneg f) fun k => f.norm_coe_le_norm k
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro k
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (⟨fun j => f j, _⟩ : lp (fun _ : K => H) ⊤) k

end Corollary23

/-- Corollary 2.3(1): `n'(C(K, H)) = √(243/343)` for every finite Hausdorff `K` (`|K| ≥ 2`) and
every real Hilbert space `H` (`dim H ≥ 2`, finite or infinite dimensional). -/
theorem cl01_finite_K {K H : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Finite K]
    [Nontrivial K] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H) :
    secondNumericalIndex C(K, H) = Real.sqrt (243 / 343) := by
  classical
  rw [secondNumericalIndex_congr (continuousMapFiniteEquivEllInf (H := H) K)]
  exact (cl01_ellInf (Γ := K) hH).2.2

section Corollary23StoneCech

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Isometric equivalence `C(StoneCech Γ, H) ≃ₗᵢ[ℝ] ℓ∞(Γ, H)` for discrete `Γ` and
finite-dimensional `H`. -/
noncomputable def continuousMapStoneCechEquivEllInf (Γ : Type*) [TopologicalSpace Γ]
    [DiscreteTopology Γ] [FiniteDimensional ℝ H] :
    C(StoneCech Γ, H) ≃ₗᵢ[ℝ] lp (fun _ : Γ => H) ⊤ := by
  haveI : ProperSpace H := FiniteDimensional.proper ℝ H
  let extFn : lp (fun _ : Γ => H) ⊤ → C(StoneCech Γ, H) := fun x =>
    let B := Metric.closedBall (0 : H) ‖x‖
    haveI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 ‖x‖)
    let g : Γ → B := fun j => ⟨x j, show x j ∈ Metric.closedBall (0 : H) ‖x‖ from
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero x j)⟩
    ⟨fun t => (stoneCechExtend (continuous_of_discreteTopology (f := g)) t).1,
      continuous_subtype_val.comp (continuous_stoneCechExtend (continuous_of_discreteTopology (f := g)))⟩
  have hext_unit : ∀ (x : lp (fun _ : Γ => H) ⊤) (j : Γ), extFn x (stoneCechUnit j) = x j := by
    intro x j
    dsimp only [extFn, ContinuousMap.coe_mk]
    rw [stoneCechExtend_stoneCechUnit]
  have hext_unique : ∀ (f : C(StoneCech Γ, H)) (x : lp (fun _ : Γ => H) ⊤),
      (∀ j : Γ, f (stoneCechUnit j) = x j) → f = extFn x := by
    intro f x hf
    ext t
    exact congrFun (stoneCech_hom_ext f.continuous (extFn x).continuous (funext fun j => by
      rw [Function.comp_apply, Function.comp_apply, hf j, hext_unit])) t
  let toLp : C(StoneCech Γ, H) → lp (fun _ : Γ => H) ⊤ := fun f =>
    ⟨fun j => f (stoneCechUnit j),
      memℓp_infty ⟨‖f‖, by rintro _ ⟨j, rfl⟩; exact f.norm_coe_le_norm _⟩⟩
  refine
    { toFun := toLp
      invFun := extFn
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => (hext_unique f _ fun _ => rfl).symm
      right_inv := fun x => by ext j; exact hext_unit x j
      norm_map' := fun f => ?_ }
  refine le_antisymm ?_ ?_
  · exact lp.norm_le_of_forall_le (norm_nonneg f) fun j => f.norm_coe_le_norm _
  · set C := ‖toLp f‖
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro t
    have hclosed : IsClosed {s : StoneCech Γ | ‖f s‖ ≤ C} :=
      isClosed_le (continuous_norm.comp f.continuous) continuous_const
    have hsub : Set.range (stoneCechUnit : Γ → StoneCech Γ) ⊆ {s | ‖f s‖ ≤ C} := by
      rintro _ ⟨j, rfl⟩
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero (toLp f) j
    have hmem : t ∈ closure (Set.range (stoneCechUnit : Γ → StoneCech Γ)) :=
      (denseRange_stoneCechUnit (α := Γ)) t
    exact closure_minimal hsub hclosed hmem

end Corollary23StoneCech

/-- Corollary 2.3(2): `n'(C(StoneCech Γ, H)) = √(243/343)` for every discrete `Γ` (`|Γ| ≥ 2`)
and every finite-dimensional real Hilbert space `H` (`dim H ≥ 2`). -/
theorem cl01_stoneCech {Γ H : Type*} [TopologicalSpace Γ] [DiscreteTopology Γ] [Nontrivial Γ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H) :
    secondNumericalIndex C(StoneCech Γ, H) = Real.sqrt (243 / 343) := by
  classical
  rw [secondNumericalIndex_congr (continuousMapStoneCechEquivEllInf (H := H) Γ)]
  exact (cl01_ellInf (Γ := Γ) hH).2.2

end SecondNumericalIndexHilbertFunctionSpaces
