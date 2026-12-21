/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexHilbertFunctionSpaces.PlanarCore
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Exact Lie Algebra `Z(C(K, H))` (`CL-06(1)`), Universal `√(243/343)` Upper Bound (`CL-02(1)`), and Pointwise `2 v(T)` Compression

Proves for compact Hausdorff spaces `K`:
- Proposition 5.1 (`cl06_lie_algebra`): for every compact Hausdorff `K` and every real inner
  product space `H` (finite or infinite dimensional, possibly incomplete), `Z(C(K, H))` consists
  precisely of bounded SOT-continuous skew-symmetric multiplication operators `M_L`
  (`(M_L x) t = L t (x t)`, `∀ t, IsSkewAdjoint (L t)`, `∃ C, ∀ t, ‖L t‖ ≤ C`,
  `∀ y, Continuous (fun t => L t y)`).
- Proposition 3.1 (`cl02_universal_upper`): whenever `Nontrivial K` and `H` is a real Hilbert
  space (`CompleteSpace H`) with `2 ≤ Module.rank ℝ H`, `n'(C(K, H)) ≤ √(243/343)`.
- Spectral-free pointwise 2-plane bisector bound (`continuousMap_pointwise_two_v_bound`): for
  every real Hilbert space `H`, every `T : C(K, H) →L[ℝ] C(K, H)`, every `t : K`, and every
  `x : C(K, H)`, `‖(T x) t - skewPart (constField T t) (x t)‖ ≤ 2 * numericalRadius T * ‖x‖`
  (used both at `t = ∞` in Theorem 5.4 and for `n'(C(K, H)) ≥ 1/2` in finite dim).
-/

@[expose] public section

namespace SecondNumericalIndexHilbertFunctionSpaces

section SOTMultiplier

variable {K H : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bounded SOT-continuous multiplier `(sotMulOp L x) t = L t (x t)` on `C(K, H)`. -/
noncomputable def sotMulOp (L : K → (H →L[ℝ] H)) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ t, ‖L t‖ ≤ C) (hsot : ∀ y : H, Continuous (fun t : K => L t y)) :
    C(K, H) →L[ℝ] C(K, H) :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        ⟨fun t => L t (x t), by
          rw [continuous_iff_continuousAt]
          intro t₀
          rw [ContinuousAt, Metric.tendsto_nhds]
          intro ε hε
          have hC1 : 0 < C + 1 := by linarith
          have hx := Metric.tendsto_nhds.mp (x.continuous.continuousAt (x := t₀))
            (ε / (2 * (C + 1))) (div_pos hε (by positivity))
          have hLt := Metric.tendsto_nhds.mp ((hsot (x t₀)).continuousAt (x := t₀))
            (ε / 2) (by linarith)
          filter_upwards [hx, hLt] with t hxt hlt
          rw [dist_eq_norm] at hxt hlt ⊢
          have hsplit : L t (x t) - L t₀ (x t₀) =
              L t (x t - x t₀) + (L t (x t₀) - L t₀ (x t₀)) := by
            rw [map_sub]; abel
          rw [hsplit]
          calc ‖L t (x t - x t₀) + (L t (x t₀) - L t₀ (x t₀))‖
              ≤ ‖L t (x t - x t₀)‖ + ‖L t (x t₀) - L t₀ (x t₀)‖ := norm_add_le _ _
            _ ≤ ‖L t‖ * ‖x t - x t₀‖ + ‖L t (x t₀) - L t₀ (x t₀)‖ :=
                add_le_add ((L t).le_opNorm _) le_rfl
            _ ≤ C * ‖x t - x t₀‖ + ‖L t (x t₀) - L t₀ (x t₀)‖ :=
                add_le_add (mul_le_mul_of_nonneg_right (hL t) (norm_nonneg _)) le_rfl
            _ ≤ (C + 1) * ‖x t - x t₀‖ + ‖L t (x t₀) - L t₀ (x t₀)‖ :=
                add_le_add (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) le_rfl
            _ < (C + 1) * (ε / (2 * (C + 1))) + ε / 2 :=
                add_lt_add (mul_lt_mul_of_pos_left hxt hC1) hlt
            _ = ε := by field_simp [hC1.ne']; ring⟩
      map_add' := fun x y => by ext t; exact map_add (L t) (x t) (y t)
      map_smul' := fun c x => by ext t; exact map_smul (L t) c (x t) }
    C
    (fun x => by
      refine (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg x))).mpr fun t => ?_
      change ‖L t (x t)‖ ≤ C * ‖x‖
      calc ‖L t (x t)‖ ≤ ‖L t‖ * ‖x t‖ := (L t).le_opNorm (x t)
        _ ≤ C * ‖x‖ := mul_le_mul (hL t) (ContinuousMap.norm_coe_le_norm x t) (norm_nonneg _) hC)

theorem sotMulOp_apply (L : K → (H →L[ℝ] H)) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ t, ‖L t‖ ≤ C) (hsot : ∀ y : H, Continuous (fun t : K => L t y))
    (x : C(K, H)) (t : K) :
    sotMulOp L hC hL hsot x t = L t (x t) := rfl

theorem numericalRadius_sotMulOp_eq_zero (L : K → (H →L[ℝ] H)) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ t, ‖L t‖ ≤ C) (hsot : ∀ y : H, Continuous (fun t : K => L t y))
    (hskew : ∀ t, IsSkewAdjoint (L t)) :
    numericalRadius (sotMulOp L hC hL hsot) = 0 := by
  refine le_antisymm ?_ (numericalRadius_nonneg _)
  refine numericalRadius_le_of_norm_id_add_smul_le le_rfl (sq_nonneg C)
    (fun s hs => ?_) (fun s hs => ?_)
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    refine (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mpr fun t => ?_
    have hrad : 0 ≤ 1 + 2 * 0 * s + C ^ 2 * s ^ 2 := by positivity
    have hsq : ‖x t + s • L t (x t)‖ ^ 2 ≤
        (Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad, norm_add_sq_real, real_inner_smul_right,
        inner_self_eq_zero_of_isSkewAdjoint (hskew t), mul_zero, mul_zero, add_zero,
        norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
      have h1 : ‖x t‖ ^ 2 ≤ ‖x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm x t) 2
      have h2 : ‖L t (x t)‖ ^ 2 ≤ (C * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (((L t).le_opNorm (x t)).trans
            (mul_le_mul (hL t) (ContinuousMap.norm_coe_le_norm x t) (norm_nonneg _) hC)) 2
      nlinarith [sq_nonneg s]
    have hnn : 0 ≤ Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖x‖ := by positivity
    change ‖x t + s • L t (x t)‖ ≤ _
    nlinarith [norm_nonneg (x t + s • L t (x t))]
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    refine (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mpr fun t => ?_
    have hrad : 0 ≤ 1 + 2 * 0 * s + C ^ 2 * s ^ 2 := by positivity
    have hsq : ‖x t - s • L t (x t)‖ ^ 2 ≤
        (Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad, norm_sub_sq_real, real_inner_smul_right,
        inner_self_eq_zero_of_isSkewAdjoint (hskew t), mul_zero, mul_zero, sub_zero,
        norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
      have h1 : ‖x t‖ ^ 2 ≤ ‖x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm x t) 2
      have h2 : ‖L t (x t)‖ ^ 2 ≤ (C * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (((L t).le_opNorm (x t)).trans
            (mul_le_mul (hL t) (ContinuousMap.norm_coe_le_norm x t) (norm_nonneg _) hC)) 2
      nlinarith [sq_nonneg s]
    have hnn : 0 ≤ Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖x‖ := by positivity
    change ‖x t - s • L t (x t)‖ ≤ _
    nlinarith [norm_nonneg (x t - s • L t (x t))]

/-- Pointwise evaluation functional `φ_{t, v}(y) = ⟪v, y t⟫` on `C(K, H)`. -/
noncomputable def evalInnerDual (t : K) (v : H) : StrongDual ℝ C(K, H) :=
  LinearMap.mkContinuous
    { toFun := fun y => inner ℝ v (y t)
      map_add' := fun y₁ y₂ => by simp [inner_add_right]
      map_smul' := fun c y => by simp [inner_smul_right] }
    ‖v‖
    (fun y => by
      change |inner ℝ v (y t)| ≤ ‖v‖ * ‖y‖
      calc |inner ℝ v (y t)| ≤ ‖v‖ * ‖y t‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v‖ * ‖y‖ := mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm y t) (norm_nonneg v))

theorem evalInnerDual_apply (t : K) (v : H) (y : C(K, H)) :
    evalInnerDual t v y = inner ℝ v (y t) := rfl

theorem evalInnerDual_norm (t : K) {v : H} (hv : ‖v‖ = 1) :
    ‖evalInnerDual (K := K) t v‖ = 1 := by
  refine le_antisymm ((LinearMap.mkContinuous_norm_le _ (norm_nonneg v) _).trans_eq hv) ?_
  have hconst : ‖ContinuousMap.const K v‖ ≤ 1 :=
    (ContinuousMap.norm_le _ zero_le_one).mpr fun _ => hv.le
  have h1 := (evalInnerDual t v).le_opNorm (ContinuousMap.const K v)
  have hval : evalInnerDual t v (ContinuousMap.const K v) = 1 := by
    simp [evalInnerDual_apply, real_inner_self_eq_norm_sq, hv]
  rw [hval, Real.norm_eq_abs, abs_one] at h1
  calc (1 : ℝ) ≤ ‖evalInnerDual t v‖ * ‖ContinuousMap.const K v‖ := h1
    _ ≤ ‖evalInnerDual t v‖ * 1 := mul_le_mul_of_nonneg_left hconst (norm_nonneg (evalInnerDual (K := K) t v))
    _ = ‖evalInnerDual t v‖ := mul_one _

/-- Constant-field operator `C(t) y = (T (const y)) t` on `H`. -/
noncomputable def constField (T : C(K, H) →L[ℝ] C(K, H)) (t : K) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun y => T (ContinuousMap.const K y) t
      map_add' := fun u v => by
        have h : ContinuousMap.const K (u + v) = ContinuousMap.const K u + ContinuousMap.const K v := by
          ext; rfl
        rw [h, map_add]; rfl
      map_smul' := fun c u => by
        have h : ContinuousMap.const K (c • u) = c • ContinuousMap.const K u := by ext; rfl
        rw [h, map_smul]; rfl }
    ‖T‖
    (fun y => by
      calc ‖T (ContinuousMap.const K y) t‖
          ≤ ‖T (ContinuousMap.const K y)‖ := ContinuousMap.norm_coe_le_norm _ t
        _ ≤ ‖T‖ * ‖ContinuousMap.const K y‖ := T.le_opNorm _
        _ ≤ ‖T‖ * ‖y‖ := mul_le_mul_of_nonneg_left
            ((ContinuousMap.norm_le _ (norm_nonneg y)).mpr fun _ => le_rfl) (norm_nonneg T))

theorem constField_apply (T : C(K, H) →L[ℝ] C(K, H)) (t : K) (y : H) :
    constField T t y = T (ContinuousMap.const K y) t := rfl

theorem norm_constField_le (T : C(K, H) →L[ℝ] C(K, H)) (t : K) :
    ‖constField T t‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

theorem continuous_constField_apply (T : C(K, H) →L[ℝ] C(K, H)) (y : H) :
    Continuous (fun t : K => constField T t y) :=
  (T (ContinuousMap.const K y)).continuous

/-- Scalar bump times continuous function: `ρ • x` in `C(K, H)`. -/
noncomputable def scaleMap (ρ : C(K, ℝ)) (x : C(K, H)) : C(K, H) :=
  ⟨fun s => ρ s • x s, ρ.continuous.smul x.continuous⟩

/-- Localized Urysohn state inequality: for any `ρ : C(K, ℝ)` with `0 ≤ ρ ≤ 1` and `ρ t = 1`,
every unit `v : H`, and every `z : C(K, H)` with `‖z‖ ≤ 1`,
`|⟪v, (T (ρ • const v)) t⟫| + |⟪v, (T ((1 - ρ) • z)) t⟫| ≤ v(T)`. -/
theorem continuousMap_bump_state_le (T : C(K, H) →L[ℝ] C(K, H)) (t : K)
    {ρ : C(K, ℝ)} (hρ01 : ∀ s, 0 ≤ ρ s ∧ ρ s ≤ 1) (hρt : ρ t = 1)
    {v : H} (hv : ‖v‖ = 1) {z : C(K, H)} (hz : ‖z‖ ≤ 1) :
    |inner ℝ v (T (scaleMap ρ (ContinuousMap.const K v)) t)| +
      |inner ℝ v (T (scaleMap (1 - ρ) z) t)| ≤ numericalRadius T := by
  let xρ := scaleMap ρ (ContinuousMap.const K v)
  let yz := scaleMap (1 - ρ) z
  have hpair : ∀ σ : ℝ, |σ| = 1 → IsNormingPair (xρ + σ • yz) (evalInnerDual t v) := by
    intro σ hσ
    refine ⟨le_antisymm ?_ ?_, evalInnerDual_norm t hv, ?_⟩
    · refine (ContinuousMap.norm_le _ zero_le_one).mpr fun s => ?_
      change ‖ρ s • v + σ • ((1 - ρ s) • z s)‖ ≤ 1
      have h1 := (hρ01 s).1
      have h2 := (hρ01 s).2
      calc ‖ρ s • v + σ • ((1 - ρ s) • z s)‖
          ≤ ‖ρ s • v‖ + ‖σ • ((1 - ρ s) • z s)‖ := norm_add_le _ _
        _ = ρ s * ‖v‖ + |σ| * ((1 - ρ s) * ‖z s‖) := by
            rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.mpr h2)]
        _ ≤ ρ s * 1 + 1 * ((1 - ρ s) * 1) := by
            rw [hv, hσ]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ((ContinuousMap.norm_coe_le_norm z s).trans hz)
                (sub_nonneg.mpr h2)) zero_le_one)
        _ = 1 := by ring
    · have hval : (xρ + σ • yz) t = v := by
        change ρ t • v + σ • ((1 - ρ t) • z t) = v
        rw [hρt]; simp
      calc (1 : ℝ) = ‖v‖ := hv.symm
        _ = ‖(xρ + σ • yz) t‖ := by rw [hval]
        _ ≤ ‖xρ + σ • yz‖ := ContinuousMap.norm_coe_le_norm _ t
    · change inner ℝ v (ρ t • v + σ • ((1 - ρ t) • z t)) = 1
      rw [hρt]; simp [real_inner_self_eq_norm_sq, hv]
  have hp := le_numericalRadius T (hpair 1 (by norm_num))
  have hm := le_numericalRadius T (hpair (-1) (by norm_num))
  have hep : evalInnerDual t v (T (xρ + (1 : ℝ) • yz)) =
      inner ℝ v (T xρ t) + inner ℝ v (T yz t) := by
    simp [evalInnerDual_apply, map_add, inner_add_right]
  have hem : evalInnerDual t v (T (xρ + (-1 : ℝ) • yz)) =
      inner ℝ v (T xρ t) - inner ℝ v (T yz t) := by
    simp [evalInnerDual_apply, map_add, map_neg, inner_add_right, inner_neg_right, sub_eq_add_neg]
  rw [hep] at hp
  rw [hem] at hm
  rcases abs_cases (inner ℝ v (T xρ t)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (inner ℝ v (T yz t)) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases (inner ℝ v (T xρ t) + inner ℝ v (T yz t)) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rcases abs_cases (inner ℝ v (T xρ t) - inner ℝ v (T yz t)) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
    linarith

end SOTMultiplier

/-- Proposition 5.1 (`CL-06(1)`): Exact Lie algebra characterization of `Z(C(K, H))` for every
nonempty compact Hausdorff `K` and arbitrary real inner product space `H`. -/
theorem cl06_lie_algebra {K H : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : C(K, H) →L[ℝ] C(K, H)) :
    numericalRadius T = 0 ↔
      ∃ L : K → (H →L[ℝ] H),
        (∃ C : ℝ, ∀ t, ‖L t‖ ≤ C) ∧
        (∀ y : H, Continuous (fun t : K => L t y)) ∧
        (∀ t, IsSkewAdjoint (L t)) ∧
        ∀ (x : C(K, H)) (t : K), T x t = L t (x t) := by
  constructor
  · intro hT
    refine ⟨constField T, ⟨‖T‖, norm_constField_le T⟩, continuous_constField_apply T, ?_, ?_⟩
    · intro t
      refine isSkewAdjoint_of_inner_self_eq_zero fun u => ?_
      by_cases hu : u = 0
      · simp [hu]
      have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
      set v := ‖u‖⁻¹ • u
      have hv : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hun), inv_mul_cancel₀ hun.ne']
      have hstate := continuousMap_bump_state_le T t (ρ := 1) (fun _ => ⟨zero_le_one, le_rfl⟩) rfl
        hv (z := 0) (by simp)
      rw [hT] at hstate
      have h0 : inner ℝ v (constField T t v) = 0 := by
        have h1 : |inner ℝ v (T (scaleMap 1 (ContinuousMap.const K v)) t)| = 0 := by
          linarith [abs_nonneg (inner ℝ v (T (scaleMap 1 (ContinuousMap.const K v)) t)),
            abs_nonneg (inner ℝ v (T (scaleMap (1 - 1) 0) t))]
        have hsc : scaleMap (1 : C(K, ℝ)) (ContinuousMap.const K v) = ContinuousMap.const K v := by
          ext s; simp [scaleMap]
        rw [hsc] at h1
        exact abs_eq_zero.mp h1
      have hscale : inner ℝ u (constField T t u) = ‖u‖ ^ 2 * inner ℝ v (constField T t v) := by
        simp only [v, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        field_simp [hun.ne']
      rw [hscale, h0, mul_zero]
    · intro x t
      refine eq_of_sub_eq_zero (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      set δ := ε / (‖T‖ + 1)
      have hδ : 0 < δ := div_pos hε (by positivity)
      let U : Set K := {s : K | ‖x s - x t‖ < δ}
      have hUopen : IsOpen U := isOpen_lt (x.continuous.sub continuous_const).norm continuous_const
      have htU : t ∈ U := by change ‖x t - x t‖ < δ; simpa using hδ
      have hρ_ex : ∃ ρ : C(K, ℝ), (∀ s, 0 ≤ ρ s ∧ ρ s ≤ 1) ∧ ρ t = 1 ∧ ∀ s, s ∉ U → ρ s = 0 := by
        by_cases hcompl : (Uᶜ : Set K).Nonempty
        · have hdisj : Disjoint (Uᶜ : Set K) ({t} : Set K) := by
            rw [Set.disjoint_singleton_right]; exact fun h => h htU
          obtain ⟨f, hf0, hf1, hfIcc⟩ :=
            exists_continuous_zero_one_of_isClosed hUopen.isClosed_compl isClosed_singleton hdisj
          exact ⟨f, fun s => ⟨(hfIcc s).1, (hfIcc s).2⟩, hf1 rfl, fun s hs => hf0 hs⟩
        · refine ⟨1, fun _ => ⟨zero_le_one, le_rfl⟩, rfl, fun s hs => ?_⟩
          exact absurd ⟨s, hs⟩ hcompl
      obtain ⟨ρ, hρ01, hρt, hρout⟩ := hρ_ex
      have hrem_zero : ∀ z : C(K, H), T (scaleMap (1 - ρ) z) t = 0 := by
        intro z
        by_cases hz0 : z = 0
        · have : scaleMap (1 - ρ) (0 : C(K, H)) = 0 := by ext s; simp [scaleMap]
          rw [hz0, this, map_zero]; rfl
        have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        set z' := ‖z‖⁻¹ • z
        have hz' : ‖z'‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzn), inv_mul_cancel₀ hzn.ne']
        have hinner0 : ∀ v : H, ‖v‖ = 1 → inner ℝ v (T (scaleMap (1 - ρ) z') t) = 0 := by
          intro v hv
          have hst := continuousMap_bump_state_le T t hρ01 hρt hv hz'
          rw [hT] at hst
          exact abs_eq_zero.mp (by
            linarith [abs_nonneg (inner ℝ v (T (scaleMap ρ (ContinuousMap.const K v)) t)),
              abs_nonneg (inner ℝ v (T (scaleMap (1 - ρ) z') t))])
        have hz'0 : T (scaleMap (1 - ρ) z') t = 0 := by
          set w := T (scaleMap (1 - ρ) z') t
          by_contra hw0
          have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
          have h1 := hinner0 (‖w‖⁻¹ • w) (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne'])
          rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at h1
          have : ‖w‖ = 0 := by
            have h2 : ‖w‖⁻¹ * ‖w‖ ^ 2 = ‖w‖ := by field_simp [hwn.ne']
            linarith
          exact hwn.ne' this
        have hsc : scaleMap (1 - ρ) z = ‖z‖ • scaleMap (1 - ρ) z' := by
          ext s
          change (1 - ρ s) • z s = ‖z‖ • ((1 - ρ s) • (‖z‖⁻¹ • z s))
          rw [smul_smul, smul_smul, mul_comm ‖z‖ (1 - ρ s), mul_assoc, mul_inv_cancel₀ hzn.ne', mul_one]
        rw [hsc, map_smul]
        change ‖z‖ • T (scaleMap (1 - ρ) z') t = 0
        rw [hz'0, smul_zero]
      have hdecomp : x - ContinuousMap.const K (x t) =
          scaleMap (1 - ρ) (x - ContinuousMap.const K (x t)) +
            scaleMap ρ (x - ContinuousMap.const K (x t)) := by
        ext s
        change x s - x t = (1 - ρ s) • (x s - x t) + ρ s • (x s - x t)
        rw [← add_smul]; ring_nf; rw [one_smul]
      have hdiff_eq : T x t - constField T t (x t) =
          T (scaleMap ρ (x - ContinuousMap.const K (x t))) t := by
        have h1 : T x t - constField T t (x t) = T (x - ContinuousMap.const K (x t)) t := by
          rw [map_sub]; rfl
        have h2 : T (x - ContinuousMap.const K (x t)) t =
            T (scaleMap (1 - ρ) (x - ContinuousMap.const K (x t))) t +
              T (scaleMap ρ (x - ContinuousMap.const K (x t))) t := by
          have := congrArg (fun u => T u t) hdecomp
          rw [map_add] at this
          exact this
        rw [h1, h2, hrem_zero, zero_add]
      have hsmall : ‖scaleMap ρ (x - ContinuousMap.const K (x t))‖ ≤ δ := by
        refine (ContinuousMap.norm_le _ hδ.le).mpr fun s => ?_
        change ‖ρ s • (x s - x t)‖ ≤ δ
        by_cases hs : s ∈ U
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ01 s).1]
          calc ρ s * ‖x s - x t‖ ≤ 1 * δ := mul_le_mul (hρ01 s).2 (le_of_lt hs) (norm_nonneg _) zero_le_one
            _ = δ := one_mul δ
        · rw [hρout s hs, zero_smul, norm_zero]; exact hδ.le
      rw [hdiff_eq]
      calc ‖T (scaleMap ρ (x - ContinuousMap.const K (x t))) t‖
          ≤ ‖T (scaleMap ρ (x - ContinuousMap.const K (x t)))‖ := ContinuousMap.norm_coe_le_norm _ t
        _ ≤ ‖T‖ * ‖scaleMap ρ (x - ContinuousMap.const K (x t))‖ := T.le_opNorm _
        _ ≤ ‖T‖ * δ := mul_le_mul_of_nonneg_left hsmall (norm_nonneg T)
        _ ≤ (‖T‖ + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
        _ = ε := mul_div_cancel₀ ε (by positivity)
  · rintro ⟨L, ⟨C, hC⟩, hsot, hskew, hT⟩
    have hC0 : 0 ≤ max C 0 := le_max_right C 0
    have hL' : ∀ t, ‖L t‖ ≤ max C 0 := fun t => (hC t).trans (le_max_left C 0)
    have hTeq : T = sotMulOp L hC0 hL' hsot := by ext x t; exact hT x t
    rw [hTeq]
    exact numericalRadius_sotMulOp_eq_zero L hC0 hL' hsot hskew

/-- Proposition 3.1 (`CL-02(1)`): Universal sharp upper bound `n'(C(K, H)) ≤ √(243/343)` for every
compact Hausdorff `K` with `|K| ≥ 2` and every real Hilbert space `H` with `dim H ≥ 2` (finite
or infinite dimensional). -/
theorem cl02_universal_upper {K H : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [Nontrivial K] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H) :
    secondNumericalIndex C(K, H) ≤ Real.sqrt (243 / 343) := by
  obtain ⟨t₁, t₂, hne⟩ := exists_pair_ne K
  have hdisj : Disjoint ({t₂} : Set K) ({t₁} : Set K) := by
    rw [Set.disjoint_singleton]; exact hne.symm
  obtain ⟨ρ, hρt2, hρt1, hρIcc⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton hdisj
  have hρ0 : ρ t₂ = 0 := hρt2 rfl
  have hρ1 : ρ t₁ = 1 := hρt1 rfl
  obtain ⟨e₁, e₂, he₁, he₂, he12⟩ := exists_orthonormal_pair_of_rank_ge_two hH
  let A := PlanarCore.rank2Op e₁ e₂
  have hA_norm : ∀ u : H, ‖A u‖ ≤ 7 * ‖u‖ := fun u => by
    have hsq : ‖A u‖ ^ 2 ≤ (7 * ‖u‖) ^ 2 := by
      rw [PlanarCore.rank2Op_norm_sq he₁ he₂ he12, mul_pow]
      have hb := PlanarCore.bessel_pair_sq he₁ he₂ he12 u
      nlinarith [sq_nonneg (inner ℝ e₁ u), sq_nonneg (inner ℝ e₂ u)]
    nlinarith [norm_nonneg (A u), norm_nonneg u]
  let T₀ : C(K, H) →L[ℝ] C(K, H) :=
    LinearMap.mkContinuous
      { toFun := fun x =>
          ⟨fun t => ρ t • (A (x t) + (8 * inner ℝ e₁ (x t₂)) • e₂),
            ρ.continuous.smul ((A.continuous.comp x.continuous).add continuous_const)⟩
        map_add' := fun x y => by
          ext t; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, map_add, inner_add_right]
          module
        map_smul' := fun c x => by
          ext t; simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, map_smul,
            inner_smul_right, RingHom.id_apply]
          module }
      15
      (fun x => by
        refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
        change ‖ρ t • (A (x t) + (8 * inner ℝ e₁ (x t₂)) • e₂)‖ ≤ 15 * ‖x‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρIcc t).1]
        have h1 : ‖A (x t)‖ ≤ 7 * ‖x‖ :=
          (hA_norm (x t)).trans (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm x t) (by norm_num))
        have h2 : ‖(8 * inner ℝ e₁ (x t₂)) • e₂‖ ≤ 8 * ‖x‖ := by
          rw [norm_smul, he₂, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
          have : |inner ℝ e₁ (x t₂)| ≤ ‖x‖ :=
            (abs_real_inner_le_norm _ _).trans (by rw [he₁, one_mul]; exact ContinuousMap.norm_coe_le_norm x t₂)
          linarith
        have h3 : ‖A (x t) + (8 * inner ℝ e₁ (x t₂)) • e₂‖ ≤ 15 * ‖x‖ :=
          (norm_add_le _ _).trans (by linarith)
        calc ρ t * ‖A (x t) + (8 * inner ℝ e₁ (x t₂)) • e₂‖
            ≤ 1 * (15 * ‖x‖) := mul_le_mul (hρIcc t).2 h3 (norm_nonneg _) zero_le_one
          _ = 15 * ‖x‖ := one_mul _)
  have hvT₀ : numericalRadius T₀ ≤ 9 := by
    refine numericalRadius_le_of_norm_id_add_smul_le (by norm_num : (0 : ℝ) ≤ 9)
      (by norm_num : (0 : ℝ) ≤ 225)
      (fun s hs => ?_) (fun s hs => ?_)
    · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
      by_cases hx0 : x = 0
      · simp [hx0]
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      suffices h1 : ∀ y : C(K, H), ‖y‖ ≤ 1 →
          ‖(ContinuousLinearMap.id ℝ C(K, H) + s • T₀) y‖ ≤ Real.sqrt (1 + 2 * 9 * s + 225 * s ^ 2) by
        have hy : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hxpos.ne']
        have h := h1 (‖x‖⁻¹ • x) hy
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos)] at h
        have hmul := mul_le_mul_of_nonneg_left h hxpos.le
        rw [← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul, mul_comm ‖x‖] at hmul
        exact hmul
      intro y hy
      refine (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun t => ?_
      change ‖y t + s • (T₀ y t)‖ ≤ Real.sqrt (1 + 2 * 9 * s + 225 * s ^ 2)
      have hyt : ‖y t‖ ≤ 1 := (ContinuousMap.norm_coe_le_norm y t).trans hy
      have hyt2 : ‖y t₂‖ ≤ 1 := (ContinuousMap.norm_coe_le_norm y t₂).trans hy
      have hT0y : ‖T₀ y t‖ ≤ 15 := by
        calc ‖T₀ y t‖ ≤ ‖T₀ y‖ := ContinuousMap.norm_coe_le_norm _ t
          _ ≤ ‖T₀‖ * ‖y‖ := T₀.le_opNorm y
          _ ≤ 15 * 1 := mul_le_mul (LinearMap.mkContinuous_norm_le _ (by norm_num) _) hy (norm_nonneg y) (by norm_num)
          _ = 15 := mul_one 15
      have hinn : |inner ℝ (y t) (T₀ y t)| ≤ 9 := by
        change |inner ℝ (y t) (ρ t • (A (y t) + (8 * inner ℝ e₁ (y t₂)) • e₂))| ≤ 9
        rw [inner_smul_right, abs_mul, abs_of_nonneg (hρIcc t).1, inner_add_right, inner_smul_right]
        have h1 : |inner ℝ e₁ (y t₂)| ≤ 1 :=
          (abs_real_inner_le_norm _ _).trans (by rw [he₁, one_mul]; exact hyt2)
        have h2 := PlanarCore.rank2Op_quad_add_le he₁ he₂ he12 hyt
        have h3 : |8 * inner ℝ e₁ (y t₂) * inner ℝ (y t) e₂| ≤ 8 * |inner ℝ e₂ (y t)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), real_inner_comm e₂ (y t)]
          have : 8 * |inner ℝ e₁ (y t₂)| * |inner ℝ e₂ (y t)| ≤ 8 * 1 * |inner ℝ e₂ (y t)| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (abs_nonneg _)
          linarith
        have h4 : |inner ℝ (y t) (A (y t)) + 8 * inner ℝ e₁ (y t₂) * inner ℝ (y t) e₂| ≤ 9 :=
          (abs_add_le _ _).trans (by linarith)
        calc ρ t * |inner ℝ (y t) (A (y t)) + 8 * inner ℝ e₁ (y t₂) * inner ℝ (y t) e₂|
            ≤ 1 * 9 := mul_le_mul (hρIcc t).2 h4 (abs_nonneg _) zero_le_one
          _ = 9 := one_mul 9
      have hsq : ‖y t + s • T₀ y t‖ ^ 2 ≤ 1 + 2 * 9 * s + 225 * s ^ 2 := by
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
        have : ‖y t‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (y t)]
        have : ‖T₀ y t‖ ^ 2 ≤ 225 := by nlinarith [norm_nonneg (T₀ y t)]
        have : inner ℝ (y t) (T₀ y t) ≤ 9 := (abs_le.mp hinn).2
        nlinarith [sq_nonneg s]
      exact Real.le_sqrt_of_sq_le hsq
    · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
      by_cases hx0 : x = 0
      · simp [hx0]
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      suffices h1 : ∀ y : C(K, H), ‖y‖ ≤ 1 →
          ‖(ContinuousLinearMap.id ℝ C(K, H) - s • T₀) y‖ ≤ Real.sqrt (1 + 2 * 9 * s + 225 * s ^ 2) by
        have hy : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hxpos.ne']
        have h := h1 (‖x‖⁻¹ • x) hy
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos)] at h
        have hmul := mul_le_mul_of_nonneg_left h hxpos.le
        rw [← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul, mul_comm ‖x‖] at hmul
        exact hmul
      intro y hy
      refine (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun t => ?_
      change ‖y t - s • (T₀ y t)‖ ≤ Real.sqrt (1 + 2 * 9 * s + 225 * s ^ 2)
      have hyt : ‖y t‖ ≤ 1 := (ContinuousMap.norm_coe_le_norm y t).trans hy
      have hyt2 : ‖y t₂‖ ≤ 1 := (ContinuousMap.norm_coe_le_norm y t₂).trans hy
      have hT0y : ‖T₀ y t‖ ≤ 15 := by
        calc ‖T₀ y t‖ ≤ ‖T₀ y‖ := ContinuousMap.norm_coe_le_norm _ t
          _ ≤ ‖T₀‖ * ‖y‖ := T₀.le_opNorm y
          _ ≤ 15 * 1 := mul_le_mul (LinearMap.mkContinuous_norm_le _ (by norm_num) _) hy (norm_nonneg y) (by norm_num)
          _ = 15 := mul_one 15
      have hinn : |inner ℝ (y t) (T₀ y t)| ≤ 9 := by
        change |inner ℝ (y t) (ρ t • (A (y t) + (8 * inner ℝ e₁ (y t₂)) • e₂))| ≤ 9
        rw [inner_smul_right, abs_mul, abs_of_nonneg (hρIcc t).1, inner_add_right, inner_smul_right]
        have h1 : |inner ℝ e₁ (y t₂)| ≤ 1 :=
          (abs_real_inner_le_norm _ _).trans (by rw [he₁, one_mul]; exact hyt2)
        have h2 := PlanarCore.rank2Op_quad_add_le he₁ he₂ he12 hyt
        have h3 : |8 * inner ℝ e₁ (y t₂) * inner ℝ (y t) e₂| ≤ 8 * |inner ℝ e₂ (y t)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), real_inner_comm e₂ (y t)]
          have : 8 * |inner ℝ e₁ (y t₂)| * |inner ℝ e₂ (y t)| ≤ 8 * 1 * |inner ℝ e₂ (y t)| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (abs_nonneg _)
          linarith
        have h4 : |inner ℝ (y t) (A (y t)) + 8 * inner ℝ e₁ (y t₂) * inner ℝ (y t) e₂| ≤ 9 :=
          (abs_add_le _ _).trans (by linarith)
        calc ρ t * |inner ℝ (y t) (A (y t)) + 8 * inner ℝ e₁ (y t₂) * inner ℝ (y t) e₂|
            ≤ 1 * 9 := mul_le_mul (hρIcc t).2 h4 (abs_nonneg _) zero_le_one
          _ = 9 := one_mul 9
      have hsq : ‖y t - s • T₀ y t‖ ^ 2 ≤ 1 + 2 * 9 * s + 225 * s ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
        have : ‖y t‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (y t)]
        have : ‖T₀ y t‖ ^ 2 ≤ 225 := by nlinarith [norm_nonneg (T₀ y t)]
        have : -9 ≤ inner ℝ (y t) (T₀ y t) := (abs_le.mp hinn).1
        nlinarith [sq_nonneg s]
      exact Real.le_sqrt_of_sq_le hsq
  have hqT₀ : 7 * Real.sqrt (7 / 3) ≤ quotientNorm T₀ := by
    classical
    refine le_quotientNorm fun S hS => ?_
    obtain ⟨L, _, _, hskew, hSL⟩ := (cl06_lie_algebra S).mp hS
    have hneg : IsSkewAdjoint (-L t₁) := fun u v => by
      simp only [ContinuousLinearMap.neg_apply, inner_neg_right, inner_neg_left]
      exact congrArg Neg.neg (hskew t₁ u v)
    obtain ⟨v, hv, hlow⟩ := PlanarCore.rank2Op_skew_lower he₁ he₂ he12 hneg
    rw [sub_neg_eq_add] at hlow
    set zvec := (A + L t₁) v
    set w : H := if zvec = 0 then 0 else ‖zvec‖⁻¹ • zvec
    have hwn : ‖w‖ ≤ 1 := by
      by_cases hz : zvec = 0
      · simp [w, hz]
      · have hp : 0 < ‖zvec‖ := norm_pos_iff.mpr hz
        simp only [w, hz, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
          inv_mul_cancel₀ hp.ne', le_refl]
    have hzw : inner ℝ zvec w = ‖zvec‖ := by
      by_cases hz : zvec = 0
      · simp [w, hz]
      · have hp : 0 < ‖zvec‖ := norm_pos_iff.mpr hz
        simp only [w, hz, ↓reduceIte, inner_smul_right, real_inner_self_eq_norm_sq, sq]
        rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
    set σ : ℝ := if 0 ≤ inner ℝ e₂ v then 1 else -1
    have hσabs : |σ| = 1 := by by_cases h : 0 ≤ inner ℝ e₂ v <;> simp [σ, h]
    have hσinner : σ * inner ℝ v e₂ = |inner ℝ e₂ v| := by
      rw [real_inner_comm e₂ v]
      by_cases h : 0 ≤ inner ℝ e₂ v
      · simp [σ, h, abs_of_nonneg h]
      · simp only [σ, h, ↓reduceIte, neg_mul, one_mul, abs_of_neg (lt_of_not_ge h)]
    let x : C(K, H) := scaleMap ρ (ContinuousMap.const K w) +
      scaleMap (1 - ρ) (ContinuousMap.const K (σ • e₁))
    have hxnorm : ‖x‖ ≤ 1 := by
      refine (ContinuousMap.norm_le _ zero_le_one).mpr fun s => ?_
      change ‖ρ s • w + (1 - ρ s) • (σ • e₁)‖ ≤ 1
      have h1 := (hρIcc s).1
      have h2 := (hρIcc s).2
      calc ‖ρ s • w + (1 - ρ s) • (σ • e₁)‖
          ≤ ‖ρ s • w‖ + ‖(1 - ρ s) • (σ • e₁)‖ := norm_add_le _ _
        _ = ρ s * ‖w‖ + (1 - ρ s) * (|σ| * ‖e₁‖) := by
            rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.mpr h2)]
        _ ≤ ρ s * 1 + (1 - ρ s) * (1 * 1) := by
            rw [hσabs, he₁]
            exact add_le_add (mul_le_mul_of_nonneg_left hwn h1) le_rfl
        _ = 1 := by ring
    have hxt1 : x t₁ = w := by change ρ t₁ • w + (1 - ρ t₁) • (σ • e₁) = w; rw [hρ1]; simp
    have hxt2 : x t₂ = σ • e₁ := by change ρ t₂ • w + (1 - ρ t₂) • (σ • e₁) = σ • e₁; rw [hρ0]; simp
    have hAsym : ∀ a b : H, inner ℝ a (A b) = inner ℝ (A a) b := fun a b => by
      simp only [A, PlanarCore.rank2Op_apply, inner_sub_right, inner_sub_left,
        inner_smul_right, inner_smul_left, RCLike.conj_to_real,
        real_inner_comm a e₁, real_inner_comm a e₂, real_inner_comm b e₁, real_inner_comm b e₂]
      ring
    have heval : ((T₀ - S) x) t₁ = (A - L t₁) w + (8 * σ) • e₂ := by
      change ρ t₁ • (A (x t₁) + (8 * inner ℝ e₁ (x t₂)) • e₂) - S x t₁ = _
      rw [hρ1, one_smul, hSL x t₁, hxt1, hxt2, inner_smul_right, real_inner_self_eq_norm_sq, he₁]
      simp only [ContinuousLinearMap.sub_apply]
      have : (8 * (σ * 1 ^ 2)) • e₂ = (8 * σ) • e₂ := by ring_nf
      rw [this]; abel
    have hstep : ‖zvec‖ + 8 * |inner ℝ e₂ v| = inner ℝ v (((T₀ - S) x) t₁) := by
      rw [heval, inner_add_right, ContinuousLinearMap.sub_apply, inner_sub_right,
        hAsym v w, hskew t₁ v w, sub_neg_eq_add, inner_smul_right]
      have : inner ℝ (A v) w + inner ℝ (L t₁ v) w = inner ℝ zvec w := by
        dsimp only [zvec]; rw [ContinuousLinearMap.add_apply, inner_add_left]
      rw [this, hzw, mul_assoc, hσinner]
    have hle1 : inner ℝ v (((T₀ - S) x) t₁) ≤ ‖((T₀ - S) x) t₁‖ :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (by rw [hv, one_mul]))
    have hle2 : ‖((T₀ - S) x) t₁‖ ≤ ‖T₀ - S‖ :=
      (ContinuousMap.norm_coe_le_norm _ t₁).trans
        (((T₀ - S).le_opNorm x).trans
          ((mul_le_mul_of_nonneg_left hxnorm (norm_nonneg _)).trans_eq (mul_one _)))
    linarith
  have hqpos : 0 < quotientNorm T₀ := lt_of_lt_of_le (by positivity) hqT₀
  calc secondNumericalIndex C(K, H) ≤ numericalRadius T₀ / quotientNorm T₀ :=
        secondNumericalIndex_le_div hqpos
    _ ≤ 9 / (7 * Real.sqrt (7 / 3)) := by
        rw [div_le_div_iff₀ hqpos (by positivity)]
        calc numericalRadius T₀ * (7 * Real.sqrt (7 / 3))
            ≤ 9 * (7 * Real.sqrt (7 / 3)) := mul_le_mul_of_nonneg_right hvT₀ (by positivity)
          _ ≤ 9 * quotientNorm T₀ := mul_le_mul_of_nonneg_left hqT₀ (by norm_num)
    _ = Real.sqrt (243 / 343) := PlanarCore.sharp_const_eq.1

section BisectorLower

variable {K H : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Spectral-free orthogonal bisector inequality for arbitrary real Hilbert `H`:
if `|⟪v, A v⟫| + ‖B† v‖ ≤ V` for all unit `v ∈ S_H`, then
`‖(symPart A + skewPart B) u‖ ≤ |⟪u, A u⟫| + V` for every unit `u ∈ S_H`. -/
theorem bisector_sym_skew_le {A B : H →L[ℝ] H} {V : ℝ} (hV : 0 ≤ V)
    (hstate : ∀ v : H, ‖v‖ = 1 → |inner ℝ v (A v)| + ‖ContinuousLinearMap.adjoint B v‖ ≤ V)
    {u : H} (hu : ‖u‖ = 1) :
    ‖(symPart A + skewPart B) u‖ ≤ |inner ℝ u (A u)| + V := by
  let S := symPart A
  let R := skewPart B
  set y := (S + R) u
  set α := inner ℝ u (A u)
  have hα : inner ℝ u y = α := by
    dsimp only [y, α, S, R]
    rw [ContinuousLinearMap.add_apply, inner_add_right, inner_symPart_self,
      inner_self_eq_zero_of_isSkewAdjoint (isSkewAdjoint_skewPart B) u, add_zero]
  set vperp := y - α • u
  have horth : inner ℝ u vperp = 0 := by
    dsimp only [vperp]
    rw [inner_sub_right, hα, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]; ring
  have hpyth : ‖y‖ ^ 2 = α ^ 2 + ‖vperp‖ ^ 2 := by
    have hsum : y = α • u + vperp := by dsimp only [vperp]; abel
    have hinner : inner ℝ (α • u) vperp = 0 := by rw [real_inner_smul_left, horth, mul_zero]
    rw [hsum, norm_add_sq_real, hinner, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hu,
      mul_one, sq_abs]
  have hvperp_le : ‖vperp‖ ≤ V := by
    by_cases hv0 : vperp = 0
    · rw [hv0, norm_zero]; exact hV
    have hnv : 0 < ‖vperp‖ := norm_pos_iff.mpr hv0
    set w := ‖vperp‖⁻¹ • vperp
    have hnw : ‖w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
    have huw : inner ℝ u w = 0 := by dsimp only [w]; rw [real_inner_smul_right, horth, mul_zero]
    have hwu : inner ℝ w u = 0 := by rw [real_inner_comm, huw]
    have hwy : inner ℝ w y = ‖vperp‖ := by
      have hsum : y = α • u + vperp := by dsimp only [vperp]; abel
      rw [hsum, inner_add_right, real_inner_smul_right, hwu, mul_zero, zero_add]
      dsimp only [w]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hnv.ne']
    set c := (1 / Real.sqrt 2 : ℝ)
    have hc2 : c ^ 2 = 1 / 2 := by
      dsimp only [c]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    set e := c • (u + w)
    set g := c • (u - w)
    have hne : ‖e‖ = 1 := by
      have hsq : ‖e‖ ^ 2 = 1 := by
        dsimp only [e]
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hc2, norm_add_sq_real, hu, hnw, huw]; ring
      nlinarith [norm_nonneg e]
    have hng : ‖g‖ = 1 := by
      have hsq : ‖g‖ ^ 2 = 1 := by
        dsimp only [g]
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hc2, norm_sub_sq_real, hu, hnw, huw]; ring
      nlinarith [norm_nonneg g]
    have hS_id : 2 * inner ℝ w (S u) = inner ℝ e (S e) - inner ℝ g (S g) := by
      have hScomm : inner ℝ u (S w) = inner ℝ w (S u) := by
        dsimp only [S]; rw [symPart_inner_comm, real_inner_comm]
      dsimp only [e, g]
      simp only [map_smul, map_add, map_sub, inner_smul_left, inner_smul_right,
        inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, RCLike.conj_to_real]
      rw [hScomm]
      calc 2 * inner ℝ w (S u) = 4 * c ^ 2 * inner ℝ w (S u) := by rw [hc2]; ring
        _ = _ := by ring
    have hR_id : 2 * inner ℝ w (R u) =
        inner ℝ (ContinuousLinearMap.adjoint B e) g - inner ℝ (ContinuousLinearMap.adjoint B g) e := by
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      have hRdef : 2 * inner ℝ w (R u) = inner ℝ w (B u) - inner ℝ u (B w) := by
        dsimp only [R, skewPart]
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
          inner_smul_right, inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
          real_inner_comm (B w) u]
        ring
      rw [hRdef]
      dsimp only [e, g]
      simp only [map_smul, map_add, map_sub, inner_smul_left, inner_smul_right,
        inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, RCLike.conj_to_real]
      calc inner ℝ w (B u) - inner ℝ u (B w) = 2 * c ^ 2 * (inner ℝ w (B u) - inner ℝ u (B w)) := by
            rw [hc2]; ring
        _ = _ := by ring
    have h2v : 2 * ‖vperp‖ =
        (inner ℝ e (A e) - inner ℝ g (A g)) +
        (inner ℝ (ContinuousLinearMap.adjoint B e) g - inner ℝ (ContinuousLinearMap.adjoint B g) e) := by
      rw [← hwy, ← inner_symPart_self A e, ← inner_symPart_self A g]
      dsimp only [y]; rw [ContinuousLinearMap.add_apply, inner_add_right, mul_add, hS_id, hR_id]
    have hcs1 : |inner ℝ (ContinuousLinearMap.adjoint B e) g| ≤ ‖ContinuousLinearMap.adjoint B e‖ := by
      simpa [hng] using abs_real_inner_le_norm (ContinuousLinearMap.adjoint B e) g
    have hcs2 : |inner ℝ (ContinuousLinearMap.adjoint B g) e| ≤ ‖ContinuousLinearMap.adjoint B g‖ := by
      simpa [hne] using abs_real_inner_le_norm (ContinuousLinearMap.adjoint B g) e
    have hse := hstate e hne
    have hsg := hstate g hng
    linarith [(abs_le.mp hcs1).2, (abs_le.mp hcs2).1, le_abs_self (inner ℝ e (A e)),
      neg_le_abs (inner ℝ g (A g))]
  have hsq : ‖y‖ ^ 2 ≤ (|α| + V) ^ 2 := by
    have h1 : ‖vperp‖ ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvperp_le 2
    have h2 : 0 ≤ 2 * |α| * V := by positivity
    nlinarith [sq_abs α]
  have hnn : 0 ≤ |α| + V := add_nonneg (abs_nonneg α) hV
  by_contra hlt
  push Not at hlt
  have hlt2 : (|α| + V) * (|α| + V) < ‖y‖ * ‖y‖ := mul_lt_mul'' hlt hlt hnn hnn
  linarith [sq (|α| + V), sq ‖y‖]

/-- Pointwise `2 v(T)` bound at any point `t : K` for arbitrary real Hilbert `H` (finite or
infinite dimensional): `‖(T x) t - skewPart (constField T t) (x t)‖ ≤ 2 * v(T) * ‖x‖`. -/
theorem continuousMap_pointwise_two_v_bound (T : C(K, H) →L[ℝ] C(K, H)) (t : K) (x : C(K, H)) :
    ‖T x t - skewPart (constField T t) (x t)‖ ≤ 2 * numericalRadius T * ‖x‖ := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  suffices hunit : ∀ y : C(K, H), ‖y‖ ≤ 1 →
      ‖T y t - skewPart (constField T t) (y t)‖ ≤ 2 * numericalRadius T by
    have hy : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hxpos.ne']
    have h1 := hunit (‖x‖⁻¹ • x) hy
    have heq : T (‖x‖⁻¹ • x) t - skewPart (constField T t) ((‖x‖⁻¹ • x) t) =
        ‖x‖⁻¹ • (T x t - skewPart (constField T t) (x t)) := by
      rw [map_smul]
      change ‖x‖⁻¹ • (T x t) - skewPart (constField T t) (‖x‖⁻¹ • x t) = _
      rw [map_smul, smul_sub]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos)] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hxpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul, mul_comm ‖x‖] at hmul
    exact hmul
  intro y hy
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / (‖T‖ + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let U : Set K := {s : K | ‖y s - y t‖ < δ}
  have hUopen : IsOpen U := isOpen_lt (y.continuous.sub continuous_const).norm continuous_const
  have htU : t ∈ U := by change ‖y t - y t‖ < δ; simpa using hδ
  have hρ_ex : ∃ ρ : C(K, ℝ), (∀ s, 0 ≤ ρ s ∧ ρ s ≤ 1) ∧ ρ t = 1 ∧ ∀ s, s ∉ U → ρ s = 0 := by
    by_cases hcompl : (Uᶜ : Set K).Nonempty
    · have hdisj : Disjoint (Uᶜ : Set K) ({t} : Set K) := by
        rw [Set.disjoint_singleton_right]; exact fun h => h htU
      obtain ⟨f, hf0, hf1, hfIcc⟩ :=
        exists_continuous_zero_one_of_isClosed hUopen.isClosed_compl isClosed_singleton hdisj
      exact ⟨f, fun s => ⟨(hfIcc s).1, (hfIcc s).2⟩, hf1 rfl, fun s hs => hf0 hs⟩
    · refine ⟨1, fun _ => ⟨zero_le_one, le_rfl⟩, rfl, fun s hs => ?_⟩
      exact absurd ⟨s, hs⟩ hcompl
  obtain ⟨ρ, hρ01, hρt, hρout⟩ := hρ_ex
  let A : H →L[ℝ] H :=
    LinearMap.mkContinuous
      { toFun := fun u => T (scaleMap ρ (ContinuousMap.const K u)) t
        map_add' := fun u v => by
          have h : scaleMap ρ (ContinuousMap.const K (u + v)) =
              scaleMap ρ (ContinuousMap.const K u) + scaleMap ρ (ContinuousMap.const K v) := by
            ext s; simp [scaleMap, smul_add]
          rw [h, map_add]; rfl
        map_smul' := fun c u => by
          have h : scaleMap ρ (ContinuousMap.const K (c • u)) =
              c • scaleMap ρ (ContinuousMap.const K u) := by
            ext s; change ρ s • (c • u) = c • (ρ s • u); rw [smul_comm]
          rw [h, map_smul]; rfl }
      ‖T‖
      (fun u => by
        calc ‖T (scaleMap ρ (ContinuousMap.const K u)) t‖
            ≤ ‖T (scaleMap ρ (ContinuousMap.const K u))‖ := ContinuousMap.norm_coe_le_norm _ t
          _ ≤ ‖T‖ * ‖scaleMap ρ (ContinuousMap.const K u)‖ := T.le_opNorm _
          _ ≤ ‖T‖ * ‖u‖ := mul_le_mul_of_nonneg_left
              ((ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun s => by
                change ‖ρ s • u‖ ≤ ‖u‖
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ01 s).1]
                exact mul_le_of_le_one_left (norm_nonneg u) (hρ01 s).2) (norm_nonneg T))
  let B : H →L[ℝ] H := constField T t - A
  have hA_apply : ∀ u : H, A u = T (scaleMap ρ (ContinuousMap.const K u)) t := fun _ => rfl
  have hB_apply : ∀ u : H, B u = T (scaleMap (1 - ρ) (ContinuousMap.const K u)) t := by
    intro u
    change T (ContinuousMap.const K u) t - T (scaleMap ρ (ContinuousMap.const K u)) t = _
    have hsub : ContinuousMap.const K u - scaleMap ρ (ContinuousMap.const K u) =
        scaleMap (1 - ρ) (ContinuousMap.const K u) := by
      ext s; change u - ρ s • u = (1 - ρ s) • u; rw [sub_smul, one_smul]
    rw [← hsub, map_sub]; rfl
  have hstate : ∀ v : H, ‖v‖ = 1 → |inner ℝ v (A v)| + ‖ContinuousLinearMap.adjoint B v‖ ≤
      numericalRadius T := by
    intro v hv
    set w := ContinuousLinearMap.adjoint B v
    by_cases hw0 : w = 0
    · rw [hw0, norm_zero, add_zero]
      have hst := continuousMap_bump_state_le T t hρ01 hρt hv (z := 0) (by simp)
      rw [← hA_apply v] at hst
      linarith [abs_nonneg (inner ℝ v (T (scaleMap (1 - ρ) 0) t))]
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set z0 : C(K, H) := ContinuousMap.const K (‖w‖⁻¹ • w)
    have hz0 : ‖z0‖ ≤ 1 :=
      (ContinuousMap.norm_le _ zero_le_one).mpr fun _ => by
        change ‖‖w‖⁻¹ • w‖ ≤ 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
    have hst := continuousMap_bump_state_le T t hρ01 hρt hv hz0
    have hBw : inner ℝ v (T (scaleMap (1 - ρ) z0) t) = ‖w‖ := by
      rw [← hB_apply, ← ContinuousLinearMap.adjoint_inner_left]
      change inner ℝ w (‖w‖⁻¹ • w) = ‖w‖
      rw [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hwn.ne']
    rw [hBw, abs_of_pos hwn] at hst
    exact hst
  have hAB : constField T t = A + B := by dsimp only [B]; abel
  have hskew_split : ∀ u : H,
      A u - skewPart (constField T t) u = symPart A u - skewPart B u := by
    intro u
    have h1 : skewPart (constField T t) = skewPart A + skewPart B := by
      rw [hAB]; ext w
      simp only [skewPart, map_add, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.add_apply]; module
    have h2 : A u - skewPart A u = symPart A u :=
      congrArg (fun L : H →L[ℝ] H => L u) (sub_skewPart A)
    rw [h1, ContinuousLinearMap.add_apply]
    abel_nf at h2 ⊢
    rw [← h2]; abel
  have hdecomp : y = scaleMap ρ (ContinuousMap.const K (y t)) + scaleMap (1 - ρ) y +
      scaleMap ρ (y - ContinuousMap.const K (y t)) := by
    ext s
    change y s = ρ s • y t + (1 - ρ s) • y s + ρ s • (y s - y t)
    rw [smul_sub, sub_smul, one_smul]; abel
  have hmain_eq : T y t - skewPart (constField T t) (y t) =
      ((symPart A (y t) - skewPart B (y t)) + T (scaleMap (1 - ρ) y) t) +
      T (scaleMap ρ (y - ContinuousMap.const K (y t))) t := by
    have hTy : T y t = A (y t) + T (scaleMap (1 - ρ) y) t +
        T (scaleMap ρ (y - ContinuousMap.const K (y t))) t := by
      conv_lhs => rw [hdecomp]
      rw [map_add, map_add]; rfl
    rw [hTy, ← hskew_split (y t)]; abel
  set mainVec := (symPart A (y t) - skewPart B (y t)) + T (scaleMap (1 - ρ) y) t
  have hmain_bound : ‖mainVec‖ ≤ 2 * numericalRadius T := by
    by_cases hm0 : mainVec = 0
    · rw [hm0, norm_zero]; exact mul_nonneg (by norm_num) (numericalRadius_nonneg T)
    have hmn : 0 < ‖mainVec‖ := norm_pos_iff.mpr hm0
    set v := ‖mainVec‖⁻¹ • mainVec
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hmn), inv_mul_cancel₀ hmn.ne']
    have hinner_eq : ‖mainVec‖ = inner ℝ v mainVec := by
      dsimp only [v]; rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      field_simp [hmn.ne']
    have hadj_pair : inner ℝ v (symPart A (y t) - skewPart B (y t)) =
        inner ℝ ((symPart A + skewPart B) v) (y t) := by
      rw [inner_sub_right, symPart_inner_comm, isSkewAdjoint_skewPart B v (y t),
        sub_neg_eq_add, ContinuousLinearMap.add_apply, inner_add_left]
    have hbis := bisector_sym_skew_le (numericalRadius_nonneg T) hstate hv
    have hst_y := continuousMap_bump_state_le T t hρ01 hρt hv hy
    rw [← hA_apply v] at hst_y
    have hyt : ‖y t‖ ≤ 1 := (ContinuousMap.norm_coe_le_norm y t).trans hy
    calc ‖mainVec‖ = inner ℝ v mainVec := hinner_eq
      _ = inner ℝ ((symPart A + skewPart B) v) (y t) + inner ℝ v (T (scaleMap (1 - ρ) y) t) := by
          dsimp only [mainVec]; rw [inner_add_right, hadj_pair]
      _ ≤ ‖(symPart A + skewPart B) v‖ * ‖y t‖ + |inner ℝ v (T (scaleMap (1 - ρ) y) t)| :=
          add_le_add ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) (le_abs_self _)
      _ ≤ ‖(symPart A + skewPart B) v‖ * 1 + |inner ℝ v (T (scaleMap (1 - ρ) y) t)| :=
          add_le_add (mul_le_mul_of_nonneg_left hyt (norm_nonneg _)) le_rfl
      _ = ‖(symPart A + skewPart B) v‖ + |inner ℝ v (T (scaleMap (1 - ρ) y) t)| := by rw [mul_one]
      _ ≤ (|inner ℝ v (A v)| + numericalRadius T) + |inner ℝ v (T (scaleMap (1 - ρ) y) t)| :=
          add_le_add hbis le_rfl
      _ ≤ 2 * numericalRadius T := by linarith
  have hsmall : ‖scaleMap ρ (y - ContinuousMap.const K (y t))‖ ≤ δ := by
    refine (ContinuousMap.norm_le _ hδ.le).mpr fun s => ?_
    change ‖ρ s • (y s - y t)‖ ≤ δ
    by_cases hs : s ∈ U
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ01 s).1]
      calc ρ s * ‖y s - y t‖ ≤ 1 * δ := mul_le_mul (hρ01 s).2 (le_of_lt hs) (norm_nonneg _) zero_le_one
        _ = δ := one_mul δ
    · rw [hρout s hs, zero_smul, norm_zero]; exact hδ.le
  have herr : ‖T (scaleMap ρ (y - ContinuousMap.const K (y t))) t‖ ≤ ε := by
    calc ‖T (scaleMap ρ (y - ContinuousMap.const K (y t))) t‖
        ≤ ‖T (scaleMap ρ (y - ContinuousMap.const K (y t)))‖ := ContinuousMap.norm_coe_le_norm _ t
      _ ≤ ‖T‖ * ‖scaleMap ρ (y - ContinuousMap.const K (y t))‖ := T.le_opNorm _
      _ ≤ ‖T‖ * δ := mul_le_mul_of_nonneg_left hsmall (norm_nonneg T)
      _ ≤ (‖T‖ + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε := mul_div_cancel₀ ε (by positivity)
  rw [hmain_eq]
  exact (norm_add_le _ _).trans (add_le_add hmain_bound herr)

end BisectorLower

/-- Universal lower bound `1 / 2 ≤ n'(C(K, H))` for nonempty compact Hausdorff `K` and
finite-dimensional real Hilbert `H` (`Nontrivial H`). -/
theorem continuousMap_secondNumericalIndex_ge_half {K H : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Nonempty K] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [FiniteDimensional ℝ H] [Nontrivial H] :
    (1 / 2 : ℝ) ≤ secondNumericalIndex C(K, H) := by
  haveI : Nontrivial C(K, H) := by
    obtain ⟨u, hu⟩ := exists_ne (0 : H)
    refine ⟨⟨ContinuousMap.const K u, 0, fun h => hu ?_⟩⟩
    obtain ⟨t₀⟩ := ‹Nonempty K›
    exact congrArg (fun f : C(K, H) => f t₀) h
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  rw [hhalf]
  refine le_secondNumericalIndex_of_residual (by norm_num : (0 : ℝ) < 2) fun T => ?_
  have hsot_skew : ∀ y : H, Continuous (fun t : K => skewPart (constField T t) y) := by
    have hnorm_cont : Continuous (fun t : K => constField T t) := by
      -- On finite-dimensional `H`, SOT continuity implies norm continuity via an orthonormal basis.
      let b := stdOrthonormalBasis ℝ H
      have hcoord : ∀ i, Continuous (fun t : K => constField T t (b i)) := fun i =>
        continuous_constField_apply T (b i)
      rw [continuous_iff_continuousAt]
      intro t₀
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hcard_pos : (0 : ℝ) < (Fintype.card (Fin (Module.finrank ℝ H)) : ℝ) + 1 := by positivity
      have hball : ∀ i, ∀ᶠ t in nhds t₀,
          ‖constField T t (b i) - constField T t₀ (b i)‖ <
            ε / ((Fintype.card (Fin (Module.finrank ℝ H)) : ℝ) + 1) := fun i => by
        simpa [dist_eq_norm] using Metric.tendsto_nhds.mp ((hcoord i).continuousAt (x := t₀))
          (ε / ((Fintype.card (Fin (Module.finrank ℝ H)) : ℝ) + 1)) (div_pos hε hcard_pos)
      rw [← Filter.eventually_all] at hball
      filter_upwards [hball] with t ht
      rw [dist_eq_norm]
      have hM_nonneg : 0 ≤ (Fintype.card (Fin (Module.finrank ℝ H)) : ℝ) *
          (ε / ((Fintype.card (Fin (Module.finrank ℝ H)) : ℝ) + 1)) := by positivity
      refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ hM_nonneg fun u => ?_) ?_
      · have hrep : u = ∑ i, inner ℝ (b i) u • b i := (b.sum_repr' u).symm
        conv_lhs => rw [hrep]
        rw [ContinuousLinearMap.sub_apply, map_sum, map_sum, ← Finset.sum_sub_distrib]
        calc ‖∑ i, (constField T t (inner ℝ (b i) u • b i) -
                constField T t₀ (inner ℝ (b i) u • b i))‖
            ≤ ∑ i, ‖constField T t (inner ℝ (b i) u • b i) -
                constField T t₀ (inner ℝ (b i) u • b i)‖ := norm_sum_le _ _
          _ ≤ ∑ i, (ε / ((Fintype.card (Fin (Module.finrank ℝ H)) : ℝ) + 1)) * ‖u‖ := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [map_smul, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
              have hci : |inner ℝ (b i) u| ≤ ‖u‖ :=
                (abs_real_inner_le_norm _ _).trans (by rw [b.orthonormal.1 i, one_mul])
              calc |inner ℝ (b i) u| * ‖constField T t (b i) - constField T t₀ (b i)‖
                  ≤ ‖u‖ * (ε / ((Fintype.card (Fin (Module.finrank ℝ H)) : ℝ) + 1)) :=
                    mul_le_mul hci (ht i).le (norm_nonneg _) (norm_nonneg u)
                _ = (ε / ((Fintype.card (Fin (Module.finrank ℝ H)) : ℝ) + 1)) * ‖u‖ := mul_comm _ _
          _ = ((Fintype.card (Fin (Module.finrank ℝ H)) : ℝ) *
                (ε / ((Fintype.card (Fin (Module.finrank ℝ H)) : ℝ) + 1))) * ‖u‖ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      · rw [mul_div_assoc', div_lt_iff₀ hcard_pos]
        nlinarith
    intro y
    have hcont_skew : Continuous (fun t : K => skewPart (constField T t)) := by
      unfold skewPart
      exact (continuous_const (y := (1 / 2 : ℝ))).smul
        (hnorm_cont.sub (ContinuousLinearMap.adjoint.continuous.comp hnorm_cont))
    exact (ContinuousLinearMap.apply ℝ H y).continuous.comp hcont_skew
  let W := sotMulOp (fun t => skewPart (constField T t)) (norm_nonneg T)
    (fun t => (norm_skewPart_le _).trans (norm_constField_le T t)) hsot_skew
  refine ⟨W, numericalRadius_sotMulOp_eq_zero _ _ _ _ fun t => isSkewAdjoint_skewPart _, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg zero_le_two (numericalRadius_nonneg T)) fun x => ?_
  refine (ContinuousMap.norm_le _
    (mul_nonneg (mul_nonneg zero_le_two (numericalRadius_nonneg T)) (norm_nonneg x))).mpr fun t => ?_
  simpa [W, sotMulOp_apply] using continuousMap_pointwise_two_v_bound T t x

end SecondNumericalIndexHilbertFunctionSpaces
