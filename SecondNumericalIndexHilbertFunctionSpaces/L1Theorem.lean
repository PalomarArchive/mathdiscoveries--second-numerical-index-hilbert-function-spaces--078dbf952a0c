/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexHilbertFunctionSpaces.L1Spaces
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Theorem Package 4 (Part 2): Separable `L₁(μ, H)` Projection, Exact Index, and Complex `L₁(μ, ℂ)_ℝ` (`CL-04`)

Completes Theorem 4.3 and Corollary 4.4 (`CL-04`) in pure-kernel Lean 4:
- **Step 3 (`cl04_L1_projection_and_residual`)**: for ANY positive measure space `(Ω, Σ, μ)` (not
  assumed σ-finite) and ANY finite-dimensional or separable infinite-dimensional real Hilbert space
  `H` with `2 ≤ Module.rank ℝ H`, constructs a contractive real-linear projection
  `P : L(L₁(μ, H)) → Z(L₁(μ, H))` onto the bounded local SOT-measurable skew multipliers
  satisfying `‖U - P U‖ ≤ √(343/243) * v(U)`, and proves `Z(L₁(μ, H)) = IsLocalSkewMultiplier`.
- **Step 4 (`cl04_L1_upper_bound`, `cl04_L1_rank_one`, `cl04_L1_exact_index`)**: proves
  `n'(L₁(μ, H)) = √(243/343)` whenever `2 ≤ Module.rank ℝ (Ω →₁[μ] ℝ)` (and `1` when
  `Module.rank ℝ (Ω →₁[μ] ℝ) = 1`).
- **Corollary 4.4 (`cl04_complex_L1`)**: `n'(L₁(μ, ℂ)_ℝ) = √(243/343)` whenever
  `2 ≤ Module.rank ℝ (Ω →₁[μ] ℝ)`.
-/

@[expose] public section

open scoped MeasureTheory ENNReal NNReal

namespace SecondNumericalIndexHilbertFunctionSpaces

section SeparableL1

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Extract a countable infinite orthonormal Hilbert basis `e : ℕ → H` when `H` is separable and
infinite-dimensional. -/
private theorem exists_nat_hilbertBasis [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℝ H) :
    ∃ e : ℕ → H,
      (∀ n, ‖e n‖ = 1) ∧
      (∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0) ∧
      (∀ x : H, HasSum (fun n => (inner ℝ (e n) x) • e n) x) ∧
      (∀ x : H, HasSum (fun n => (inner ℝ (e n) x) ^ 2) (‖x‖ ^ 2)) := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ H
  have hcount_w : Countable w := by
    obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense H
    haveI : Countable D := hDcount.to_subtype
    have hex : ∀ x : w, ∃ d : D, ‖(x : H) - (d : H)‖ < 1 / 2 := fun x => by
      obtain ⟨d, hdD, hdist⟩ := Metric.mem_closure_iff.mp (hDdense (x : H)) (1 / 2) (by norm_num)
      exact ⟨⟨d, hdD⟩, by rwa [dist_eq_norm] at hdist⟩
    choose f hf using hex
    refine Function.Injective.countable (f := f) fun x y hxy => ?_
    by_contra hne
    have hnorm : ‖(x : H) - (y : H)‖ = Real.sqrt 2 := by
      have hsq : ‖(x : H) - (y : H)‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real]
        have hx : ‖b x‖ = 1 := b.orthonormal.1 x
        have hy : ‖b y‖ = 1 := b.orthonormal.1 y
        have hxy0 : inner ℝ (b x) (b y) = 0 := b.orthonormal.2 hne
        rw [hb] at hx hy hxy0
        rw [hx, hy, hxy0]; norm_num
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hlt : ‖(x : H) - (y : H)‖ < 1 := by
      calc ‖(x : H) - (y : H)‖ = ‖((x : H) - (f x : H)) - ((y : H) - (f y : H))‖ := by
            rw [hxy]; congr 1; abel
        _ ≤ ‖(x : H) - (f x : H)‖ + ‖(y : H) - (f y : H)‖ := norm_sub_le _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add (hf x) (hf y)
        _ = 1 := by norm_num
    rw [hnorm] at hlt
    have hsq : (Real.sqrt 2) ^ 2 < 1 ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    norm_num at hsq
  have hinf_w : Infinite w := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : Fintype w := Fintype.ofFinite w
    have hfinH : FiniteDimensional ℝ H := by
      have : FiniteDimensional ℝ (EuclideanSpace ℝ w) :=
        LinearEquiv.finiteDimensional (EuclideanSpace.equiv w ℝ).symm.toLinearEquiv
      exact LinearEquiv.finiteDimensional b.toOrthonormalBasis.repr.symm.toLinearEquiv
    exact hinf hfinH
  have : Infinite w := hinf_w
  have : Countable w := hcount_w
  obtain ⟨hd⟩ := nonempty_denumerable w
  let eqv : w ≃ ℕ := @Denumerable.eqv w hd
  -- `eqv : w ≃ ℕ`, so `eqv.symm : ℕ ≃ w`.
  let e : ℕ → H := fun n => b (eqv.symm n)
  refine ⟨e, fun n => b.orthonormal.1 (eqv.symm n),
    fun m n hmn => b.orthonormal.2 (fun h => hmn (eqv.symm.injective h)),
    fun x => ?_, fun x => ?_⟩
  · have h1 := (eqv.symm.hasSum_iff).mpr (b.hasSum_repr x)
    exact h1.congr_fun fun n => by
      dsimp only [e, Function.comp_apply]
      exact congrArg (· • b (eqv.symm n)) (b.repr_apply_apply x (eqv.symm n)).symm
  · have h1 := (eqv.symm.hasSum_iff).mpr (b.hasSum_inner_mul_inner x x)
    rw [real_inner_self_eq_norm_sq] at h1
    exact h1.congr_fun fun n => by
      dsimp only [e, Function.comp_apply]
      rw [sq, real_inner_comm (b (eqv.symm n)) x]

/-- Coordinate isometric embedding `ι_n : EuclideanSpace ℝ (Fin n) →L[ℝ] H` along an orthonormal
sequence `e : ℕ → H`. -/
private noncomputable def finEmbed (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0) (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun v => ∑ i : Fin n, v i • e i.1
      map_add' := fun v w => by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    1
    (fun v => by
      rw [one_mul]
      have hsq : ‖∑ i : Fin n, v i • e i.1‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        have hterm : ∀ i : Fin n, inner ℝ (v i • e i.1) (∑ j : Fin n, v j • e j.1) = (v i) ^ 2 := fun i => by
          rw [inner_sum, Finset.sum_eq_single i]
          · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
              he1 i.1, one_pow, mul_one, sq]
          · intro j _ hji
            rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
              he2 i.1 j.1 (fun h => hji.symm (Fin.ext h)), mul_zero, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        simp_rw [hterm]
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
      have hEq : ‖∑ i : Fin n, v i • e i.1‖ = ‖v‖ := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg v), hsq]
      exact hEq.le)

private theorem finEmbed_norm (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0) (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖finEmbed e he1 he2 n v‖ = ‖v‖ := by
  have hsq : ‖finEmbed e he1 he2 n v‖ ^ 2 = ‖v‖ ^ 2 := by
    change ‖∑ i : Fin n, v i • e i.1‖ ^ 2 = ‖v‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have hterm : ∀ i : Fin n, inner ℝ (v i • e i.1) (∑ j : Fin n, v j • e j.1) = (v i) ^ 2 := fun i => by
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          he1 i.1, one_pow, mul_one, sq]
      · intro j _ hji
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          he2 i.1 j.1 (fun h => hji.symm (Fin.ext h)), mul_zero, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hterm, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg v), hsq]

private theorem finEmbed_norm_le (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0) (n : ℕ) :
    ‖finEmbed e he1 he2 n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul, finEmbed_norm]

/-- Coordinate contractive projection `π_n : H →L[ℝ] EuclideanSpace ℝ (Fin n)`. -/
private noncomputable def finProj (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0) (n : ℕ) :
    H →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun u => WithLp.toLp 2 (fun i : Fin n => inner ℝ (e i.1) u)
      map_add' := fun u v => by
        ext i; simp [inner_add_right]
      map_smul' := fun r u => by
        ext i; simp [inner_smul_right] }
    1
    (fun u => by
      rw [one_mul]
      have hbess : ∑ i : Fin n, (inner ℝ (e i.1) u) ^ 2 ≤ ‖u‖ ^ 2 := by
        have hnn : 0 ≤ ‖u - ∑ i : Fin n, (inner ℝ (e i.1) u) • e i.1‖ ^ 2 := sq_nonneg _
        have hexp : ‖u - ∑ i : Fin n, (inner ℝ (e i.1) u) • e i.1‖ ^ 2 =
            ‖u‖ ^ 2 - ∑ i : Fin n, (inner ℝ (e i.1) u) ^ 2 := by
          rw [norm_sub_sq_real]
          have h1 : inner ℝ u (∑ i : Fin n, (inner ℝ (e i.1) u) • e i.1) =
              ∑ i : Fin n, (inner ℝ (e i.1) u) ^ 2 := by
            rw [inner_sum]
            refine Finset.sum_congr rfl fun i _ => by
              rw [inner_smul_right, real_inner_comm u (e i.1), sq]
          have h2 : ‖∑ i : Fin n, (inner ℝ (e i.1) u) • e i.1‖ ^ 2 =
              ∑ i : Fin n, (inner ℝ (e i.1) u) ^ 2 := by
            have := finEmbed_norm e he1 he2 n (WithLp.toLp 2 (fun i : Fin n => inner ℝ (e i.1) u))
            have hsq := congrArg (fun x => x ^ 2) this
            rw [EuclideanSpace.norm_sq_eq] at hsq
            simpa [finEmbed] using hsq
          linarith
        linarith
      have hsq : ‖WithLp.toLp 2 (fun i : Fin n => inner ℝ (e i.1) u)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [Real.norm_eq_abs, sq_abs] using hbess
      calc ‖WithLp.toLp 2 (fun i : Fin n => inner ℝ (e i.1) u)‖
          = Real.sqrt (‖WithLp.toLp 2 (fun i : Fin n => inner ℝ (e i.1) u)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖u‖ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ‖u‖ := Real.sqrt_sq (norm_nonneg u))

private theorem finProj_norm_le (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0) (n : ℕ) :
    ‖finProj e he1 he2 n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    change ‖WithLp.toLp 2 (fun i : Fin n => inner ℝ (e i.1) u)‖ ≤ 1 * ‖u‖
    rw [one_mul]
    have hbess : ∑ i : Fin n, (inner ℝ (e i.1) u) ^ 2 ≤ ‖u‖ ^ 2 := by
      have hnn : 0 ≤ ‖u - ∑ i : Fin n, (inner ℝ (e i.1) u) • e i.1‖ ^ 2 := sq_nonneg _
      have hexp : ‖u - ∑ i : Fin n, (inner ℝ (e i.1) u) • e i.1‖ ^ 2 =
          ‖u‖ ^ 2 - ∑ i : Fin n, (inner ℝ (e i.1) u) ^ 2 := by
        rw [norm_sub_sq_real]
        have h1 : inner ℝ u (∑ i : Fin n, (inner ℝ (e i.1) u) • e i.1) =
            ∑ i : Fin n, (inner ℝ (e i.1) u) ^ 2 := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun i _ => by
            rw [inner_smul_right, real_inner_comm u (e i.1), sq]
        have h2 : ‖∑ i : Fin n, (inner ℝ (e i.1) u) • e i.1‖ ^ 2 =
            ∑ i : Fin n, (inner ℝ (e i.1) u) ^ 2 := by
          have := finEmbed_norm e he1 he2 n (WithLp.toLp 2 (fun i : Fin n => inner ℝ (e i.1) u))
          have hsq := congrArg (fun x => x ^ 2) this
          rw [EuclideanSpace.norm_sq_eq] at hsq
          simpa [finEmbed] using hsq
        linarith
      linarith
    have hsq : ‖WithLp.toLp 2 (fun i : Fin n => inner ℝ (e i.1) u)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs, sq_abs] using hbess
    calc ‖WithLp.toLp 2 (fun i : Fin n => inner ℝ (e i.1) u)‖
        = Real.sqrt (‖WithLp.toLp 2 (fun i : Fin n => inner ℝ (e i.1) u)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖u‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ‖u‖ := Real.sqrt_sq (norm_nonneg u)

private theorem finProj_comp_finEmbed (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0) (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    finProj e he1 he2 n (finEmbed e he1 he2 n v) = v := by
  ext i
  change inner ℝ (e i.1) (∑ j : Fin n, v j • e j.1) = v i
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, he1 i.1, one_pow, mul_one]
  · intro j _ hji
    rw [inner_smul_right, he2 i.1 j.1 (fun h => hji (Fin.ext h.symm)), mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem finEmbed_basisFun (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0) (n : ℕ) (i : Fin n) :
    finEmbed e he1 he2 n (EuclideanSpace.basisFun (Fin n) ℝ i) = e i.1 := by
  change ∑ j : Fin n, (EuclideanSpace.basisFun (Fin n) ℝ i) j • e j.1 = e i.1
  rw [Finset.sum_eq_single i]
  · simp [EuclideanSpace.basisFun_apply]
  · intro j _ hji
    simp [EuclideanSpace.basisFun_apply, hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem finProj_inner_basisFun (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0) (n : ℕ) (i : Fin n) (u : H) :
    inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) (finProj e he1 he2 n u) = inner ℝ (e i.1) u := by
  rw [EuclideanSpace.basisFun_inner]
  rfl

end SeparableL1

section SeparableL1Projection

/-- Reindex a zero-padded sum over `Fin N` (`k ≤ N`) back to `Fin k`. -/
private theorem fin_sum_extend {M : Type*} [AddCommMonoid M] {k N : ℕ} (hk : k ≤ N)
    (f : Fin k → M) :
    ∑ j : Fin N, (if hj : j.1 < k then f ⟨j.1, hj⟩ else 0) = ∑ j : Fin k, f j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N => j.1 < k)]
  have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => ¬ j.1 < k),
      (if hj : j.1 < k then f ⟨j.1, hj⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
  rw [h0, add_zero]
  refine Finset.sum_bij
    (fun (j : Fin N) (hj : j ∈ Finset.univ.filter (fun j : Fin N => j.1 < k)) =>
      (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ hab; exact Fin.ext (congrArg (Fin.val (n := k)) hab)
  · intro b _
    exact ⟨⟨b.1, Nat.lt_of_lt_of_le b.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
  · intro j hj; exact dif_pos (Finset.mem_filter.mp hj).2

/-- Reindex a filtered sum over `{j : Fin N | j.1 < k}` (`k ≤ N`) to `Finset.range k`. -/
private theorem fin_sum_filter_lt {M : Type*} [AddCommMonoid M] {k N : ℕ} (hk : k ≤ N)
    (g : ℕ → M) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < k), g j.1 = ∑ j ∈ Finset.range k, g j := by
  refine Finset.sum_bij (fun (j : Fin N) _ => j.1) ?_ ?_ ?_ ?_
  · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  · intro a _ b _ hab; exact Fin.ext hab
  · intro b hb
    exact ⟨⟨b, Nat.lt_of_lt_of_le (Finset.mem_range.mp hb) hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hb⟩, rfl⟩
  · intro _ _; rfl

/-- Finite `n × n` principal truncation of a real scalar matrix `m : ℕ → ℕ → ℝ` acting on `ℝ^n`. -/
private noncomputable def matrixTruncOp (m : ℕ → ℕ → ℝ) (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin n, ∑ j : Fin n, (m i.1 j.1) •
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace.basisFun (Fin n) ℝ j)).smulRight
      (EuclideanSpace.basisFun (Fin n) ℝ i))

private theorem matrixTruncOp_inner (m : ℕ → ℕ → ℝ) (n : ℕ) (i : Fin n)
    (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) (matrixTruncOp m n v) =
      ∑ j : Fin n, m i.1 j.1 * v j := by
  simp only [matrixTruncOp, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply, inner_sum,
    inner_smul_right]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i,
      one_pow, mul_one, EuclideanSpace.basisFun_inner]
  · intro k _ hki
    exact Finset.sum_eq_zero fun j _ => by
      rw [(EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.2 hki.symm, mul_zero, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem matrix_fin_l2_le (m : ℕ → ℕ → ℝ) {C : ℝ}
    (hbd : ∀ n : ℕ, 2 ≤ n → ‖matrixTruncOp m n‖ ≤ C) (n : ℕ) (c : Fin n → ℝ) :
    ∑ i : Fin n, (∑ j : Fin n, m i.1 j.1 * c j) ^ 2 ≤ C ^ 2 * ∑ j : Fin n, (c j) ^ 2 := by
  let N := max n 2
  have hN2 : 2 ≤ N := le_max_right n 2
  have hnN : n ≤ N := le_max_left n 2
  let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun j : Fin N =>
    if hj : j.1 < n then c ⟨j.1, hj⟩ else 0
  have hv_sq : ‖v‖ ^ 2 = ∑ j : Fin n, (c j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (fin_sum_extend hnN (fun j => (c j) ^ 2))
    change ‖if hj : j.1 < n then c ⟨j.1, hj⟩ else 0‖ ^ 2 = _
    by_cases hj : j.1 < n <;> simp [hj, Real.norm_eq_abs, sq_abs]
  have hTv_coord : ∀ i : Fin N, (matrixTruncOp m N v) i = ∑ j : Fin n, m i.1 j.1 * c j := fun i => by
    rw [← EuclideanSpace.basisFun_inner (Fin N) ℝ (matrixTruncOp m N v) i, matrixTruncOp_inner]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans
      (fin_sum_extend hnN (fun j => m i.1 j.1 * c j))
    change m i.1 j.1 * (if hj : j.1 < n then c ⟨j.1, hj⟩ else 0) = _
    by_cases hj : j.1 < n <;> simp [hj]
  have hTv_le : ‖matrixTruncOp m N v‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 := by
    have h1 : ‖matrixTruncOp m N v‖ ≤ C * ‖v‖ :=
      ((matrixTruncOp m N).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hbd N hN2) (norm_nonneg v))
    calc ‖matrixTruncOp m N v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = C ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
  rw [hv_sq, EuclideanSpace.norm_sq_eq] at hTv_le
  calc ∑ i : Fin n, (∑ j : Fin n, m i.1 j.1 * c j) ^ 2
      = ∑ i ∈ Finset.range n, (∑ j : Fin n, m i j.1 * c j) ^ 2 :=
        Fin.sum_univ_eq_sum_range (fun i => (∑ j : Fin n, m i j.1 * c j) ^ 2) n
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < n), ‖(matrixTruncOp m N v) i‖ ^ 2 := by
        rw [← fin_sum_filter_lt hnN (fun i => (∑ j : Fin n, m i j.1 * c j) ^ 2)]
        exact Finset.sum_congr rfl fun i _ => by rw [hTv_coord i, Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ i : Fin N, ‖(matrixTruncOp m N v) i‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ ≤ C ^ 2 * ∑ j : Fin n, (c j) ^ 2 := hTv_le

private theorem matrix_col_partial_sum_sq_le (m : ℕ → ℕ → ℝ) {C : ℝ}
    (hl2 : ∀ (n : ℕ) (c : Fin n → ℝ),
      ∑ i : Fin n, (∑ j : Fin n, m i.1 j.1 * c j) ^ 2 ≤ C ^ 2 * ∑ j : Fin n, (c j) ^ 2)
    (k p : ℕ) (α : Fin k → ℝ) :
    ∑ i ∈ Finset.range p, (∑ j : Fin k, m i j.1 * α j) ^ 2 ≤ C ^ 2 * ∑ j : Fin k, (α j) ^ 2 := by
  let M := max p k
  let c : Fin M → ℝ := fun j => if hj : j.1 < k then α ⟨j.1, hj⟩ else 0
  have h1 := hl2 M c
  have hc_sq : ∑ j : Fin M, (c j) ^ 2 = ∑ j : Fin k, (α j) ^ 2 := by
    refine (Finset.sum_congr rfl fun j _ => ?_).trans
      (fin_sum_extend (le_max_right p k) (fun j => (α j) ^ 2))
    by_cases hj : j.1 < k <;> simp [c, hj]
  have hrow : ∀ i : Fin M, ∑ j : Fin M, m i.1 j.1 * c j = ∑ j : Fin k, m i.1 j.1 * α j := fun i => by
    refine (Finset.sum_congr rfl fun j _ => ?_).trans
      (fin_sum_extend (le_max_right p k) (fun j => m i.1 j.1 * α j))
    by_cases hj : j.1 < k <;> simp [c, hj]
  rw [hc_sq] at h1
  calc ∑ i ∈ Finset.range p, (∑ j : Fin k, m i j.1 * α j) ^ 2
      = ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.1 < p),
          (∑ j : Fin M, m i.1 j.1 * c j) ^ 2 := by
        rw [← fin_sum_filter_lt (le_max_left p k) (fun i => (∑ j : Fin k, m i j.1 * α j) ^ 2)]
        exact Finset.sum_congr rfl fun i _ => by rw [hrow i]
    _ ≤ ∑ i : Fin M, (∑ j : Fin M, m i.1 j.1 * c j) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ ≤ C ^ 2 * ∑ j : Fin k, (α j) ^ 2 := h1

section InfiniteMatrixOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem ortho_sum_norm_sq (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0) (s : Finset ℕ) (a : ℕ → ℝ) :
    ‖∑ i ∈ s, a i • e i‖ ^ 2 = ∑ i ∈ s, (a i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      he1 i, one_pow, mul_one, sq]
  · intro j _ hji
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, he2 i j hji.symm, mul_zero, mul_zero]
  · intro h; exact absurd hi h

private theorem matrix_col_cauchy (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0) (m : ℕ → ℕ → ℝ) {C : ℝ}
    (hl2 : ∀ (n : ℕ) (c : Fin n → ℝ),
      ∑ i : Fin n, (∑ j : Fin n, m i.1 j.1 * c j) ^ 2 ≤ C ^ 2 * ∑ j : Fin n, (c j) ^ 2)
    (k : ℕ) (u : H) :
    CauchySeq (fun p : ℕ =>
      ∑ i ∈ Finset.range p, (∑ j : Fin k, m i j.1 * inner ℝ (e j.1) u) • e i) := by
  let a : ℕ → ℝ := fun i => ∑ j : Fin k, m i j.1 * inner ℝ (e j.1) u
  have hsumm : Summable (fun i : ℕ => (a i) ^ 2) :=
    summable_of_sum_range_le (fun _ => sq_nonneg _)
      (c := C ^ 2 * ∑ j : Fin k, (inner ℝ (e j.1) u) ^ 2)
      (fun p => matrix_col_partial_sum_sq_le m hl2 k p (fun j => inner ℝ (e j.1) u))
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hsumm.hasSum.tendsto_sum_nat.cauchySeq
    (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun p hp q hq => ?_⟩
  wlog hpq : p ≤ q generalizing p q
  · rw [dist_comm]; exact this q hq p hp (le_of_not_ge hpq)
  rw [dist_eq_norm, norm_sub_rev]
  have hdiff : ∑ i ∈ Finset.range q, a i • e i - ∑ i ∈ Finset.range p, a i • e i =
      ∑ i ∈ Finset.Ico p q, a i • e i := by
    rw [← Finset.sum_range_add_sum_Ico _ hpq, add_sub_cancel_left]
  have hsq : ‖∑ i ∈ Finset.Ico p q, a i • e i‖ ^ 2 = ∑ i ∈ Finset.Ico p q, (a i) ^ 2 :=
    ortho_sum_norm_sq e he1 he2 (Finset.Ico p q) a
  have hdist_sq : ∑ i ∈ Finset.Ico p q, (a i) ^ 2 < ε ^ 2 := by
    have h1 := hN q hq p hp
    rw [Real.dist_eq, ← Finset.sum_range_add_sum_Ico _ hpq, add_sub_cancel_left,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
    exact h1
  change ‖∑ i ∈ Finset.range q, a i • e i - ∑ i ∈ Finset.range p, a i • e i‖ < ε
  rw [hdiff]
  calc ‖∑ i ∈ Finset.Ico p q, a i • e i‖ = Real.sqrt (‖∑ i ∈ Finset.Ico p q, a i • e i‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (hsq ▸ hdist_sq)
    _ = ε := Real.sqrt_sq hε.le

private noncomputable def matrixColOp (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0) (m : ℕ → ℕ → ℝ) {C : ℝ}
    (hl2 : ∀ (n : ℕ) (c : Fin n → ℝ),
      ∑ i : Fin n, (∑ j : Fin n, m i.1 j.1 * c j) ^ 2 ≤ C ^ 2 * ∑ j : Fin n, (c j) ^ 2)
    (k : ℕ) (u : H) : H :=
  Classical.choose (cauchySeq_tendsto_of_complete (matrix_col_cauchy e he1 he2 m hl2 k u))

private theorem matrixColOp_tendsto (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0) (m : ℕ → ℕ → ℝ) {C : ℝ}
    (hl2 : ∀ (n : ℕ) (c : Fin n → ℝ),
      ∑ i : Fin n, (∑ j : Fin n, m i.1 j.1 * c j) ^ 2 ≤ C ^ 2 * ∑ j : Fin n, (c j) ^ 2)
    (k : ℕ) (u : H) :
    Filter.Tendsto
      (fun p : ℕ => ∑ i ∈ Finset.range p, (∑ j : Fin k, m i j.1 * inner ℝ (e j.1) u) • e i)
      Filter.atTop (nhds (matrixColOp e he1 he2 m hl2 k u)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (matrix_col_cauchy e he1 he2 m hl2 k u))

private theorem matrixColOp_norm_le (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0) (m : ℕ → ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hl2 : ∀ (n : ℕ) (c : Fin n → ℝ),
      ∑ i : Fin n, (∑ j : Fin n, m i.1 j.1 * c j) ^ 2 ≤ C ^ 2 * ∑ j : Fin n, (c j) ^ 2)
    (k : ℕ) (u : H) :
    ‖matrixColOp e he1 he2 m hl2 k u‖ ≤ C * ‖finProj e he1 he2 k u‖ := by
  have hpart_le : ∀ p : ℕ,
      ‖∑ i ∈ Finset.range p, (∑ j : Fin k, m i j.1 * inner ℝ (e j.1) u) • e i‖ ≤
        C * ‖finProj e he1 he2 k u‖ := fun p => by
    have hproj_sq : ∑ j : Fin k, (inner ℝ (e j.1) u) ^ 2 = ‖finProj e he1 he2 k u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (inner ℝ (e j.1) u) ^ 2 = ‖inner ℝ (e j.1) u‖ ^ 2
      rw [Real.norm_eq_abs, sq_abs]
    have hle_sq : ‖∑ i ∈ Finset.range p, (∑ j : Fin k, m i j.1 * inner ℝ (e j.1) u) • e i‖ ^ 2 ≤
        (C * ‖finProj e he1 he2 k u‖) ^ 2 := by
      rw [ortho_sum_norm_sq e he1 he2 (Finset.range p), mul_pow, ← hproj_sq]
      exact matrix_col_partial_sum_sq_le m hl2 k p (fun j => inner ℝ (e j.1) u)
    calc ‖∑ i ∈ Finset.range p, (∑ j : Fin k, m i j.1 * inner ℝ (e j.1) u) • e i‖
        = Real.sqrt (‖∑ i ∈ Finset.range p, (∑ j : Fin k, m i j.1 * inner ℝ (e j.1) u) • e i‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((C * ‖finProj e he1 he2 k u‖) ^ 2) := Real.sqrt_le_sqrt hle_sq
      _ = C * ‖finProj e he1 he2 k u‖ := Real.sqrt_sq (mul_nonneg hC (norm_nonneg _))
  exact le_of_tendsto (matrixColOp_tendsto e he1 he2 m hl2 k u).norm
    (Filter.Eventually.of_forall hpart_le)

private theorem matrixColOp_add (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0) (m : ℕ → ℕ → ℝ) {C : ℝ}
    (hl2 : ∀ (n : ℕ) (c : Fin n → ℝ),
      ∑ i : Fin n, (∑ j : Fin n, m i.1 j.1 * c j) ^ 2 ≤ C ^ 2 * ∑ j : Fin n, (c j) ^ 2)
    (k : ℕ) (u v : H) :
    matrixColOp e he1 he2 m hl2 k (u + v) =
      matrixColOp e he1 he2 m hl2 k u + matrixColOp e he1 he2 m hl2 k v :=
  tendsto_nhds_unique (matrixColOp_tendsto e he1 he2 m hl2 k (u + v)) <|
    ((matrixColOp_tendsto e he1 he2 m hl2 k u).add
      (matrixColOp_tendsto e he1 he2 m hl2 k v)).congr fun p => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← add_smul, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ => by rw [inner_add_right, mul_add]

private theorem matrixColOp_smul (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0) (m : ℕ → ℕ → ℝ) {C : ℝ}
    (hl2 : ∀ (n : ℕ) (c : Fin n → ℝ),
      ∑ i : Fin n, (∑ j : Fin n, m i.1 j.1 * c j) ^ 2 ≤ C ^ 2 * ∑ j : Fin n, (c j) ^ 2)
    (k : ℕ) (r : ℝ) (u : H) :
    matrixColOp e he1 he2 m hl2 k (r • u) = r • matrixColOp e he1 he2 m hl2 k u :=
  tendsto_nhds_unique (matrixColOp_tendsto e he1 he2 m hl2 k (r • u)) <|
    ((matrixColOp_tendsto e he1 he2 m hl2 k u).const_smul r).congr fun p => by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ => by rw [inner_smul_right]; ring

private theorem matrixColOp_sub (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0) (m : ℕ → ℕ → ℝ) {C : ℝ}
    (hl2 : ∀ (n : ℕ) (c : Fin n → ℝ),
      ∑ i : Fin n, (∑ j : Fin n, m i.1 j.1 * c j) ^ 2 ≤ C ^ 2 * ∑ j : Fin n, (c j) ^ 2)
    {p q : ℕ} (hpq : p ≤ q) (u : H) :
    matrixColOp e he1 he2 m hl2 q u - matrixColOp e he1 he2 m hl2 p u =
      matrixColOp e he1 he2 m hl2 q (u - finEmbed e he1 he2 p (finProj e he1 he2 p u)) := by
  have hproj_sub : ∀ j : Fin q,
      inner ℝ (e j.1) (u - finEmbed e he1 he2 p (finProj e he1 he2 p u)) =
        if j.1 < p then 0 else inner ℝ (e j.1) u := fun j => by
    rw [inner_sub_right]
    change inner ℝ (e j.1) u - inner ℝ (e j.1) (∑ l : Fin p, inner ℝ (e l.1) u • e l.1) = _
    rw [inner_sum]
    by_cases hlt : j.1 < p
    · rw [if_pos hlt, Finset.sum_eq_single ⟨j.1, hlt⟩]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, he1 j.1, one_pow, mul_one, sub_self]
      · intro l _ hlj; rw [inner_smul_right, he2 j.1 l.1 (fun h => hlj (Fin.ext h.symm)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hlt]
      have h0 : ∑ l : Fin p, inner ℝ (e j.1) (inner ℝ (e l.1) u • e l.1) = 0 :=
        Finset.sum_eq_zero fun l _ => by
          rw [inner_smul_right, he2 j.1 l.1 (fun h => hlt (h ▸ l.2)), mul_zero]
      rw [h0, sub_zero]
  refine tendsto_nhds_unique
    ((matrixColOp_tendsto e he1 he2 m hl2 q u).sub (matrixColOp_tendsto e he1 he2 m hl2 p u)) <|
    (matrixColOp_tendsto e he1 he2 m hl2 q
      (u - finEmbed e he1 he2 p (finProj e he1 he2 p u))).congr fun N => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul]
  congr 1
  simp_rw [hproj_sub]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin q => j.1 < p)]
  have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin q => j.1 < p),
      m i j.1 * (if j.1 < p then 0 else inner ℝ (e j.1) u) = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
  rw [h0, zero_add]
  have hsplit : ∑ j : Fin q, m i j.1 * inner ℝ (e j.1) u =
      (∑ j ∈ Finset.univ.filter (fun j : Fin q => j.1 < p), m i j.1 * inner ℝ (e j.1) u) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin q => ¬ j.1 < p), m i j.1 * inner ℝ (e j.1) u) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hfirst : ∑ j ∈ Finset.univ.filter (fun j : Fin q => j.1 < p), m i j.1 * inner ℝ (e j.1) u =
      ∑ j : Fin p, m i j.1 * inner ℝ (e j.1) u := by
    rw [fin_sum_filter_lt hpq (fun j => m i j * inner ℝ (e j) u),
      ← Fin.sum_univ_eq_sum_range (fun j => m i j * inner ℝ (e j) u) p]
  rw [hsplit, hfirst, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]

/-- Assemble a bounded operator `M : H →L[ℝ] H` of norm `≤ C` with matrix `⟪e i, M (e j)⟫ = m i j`
from uniform `ℓ²` bounds on the finite truncations of `m`. -/
private theorem exists_boundedOp_of_matrix_trunc (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0)
    (hesum : ∀ x : H, HasSum (fun n => (inner ℝ (e n) x) • e n) x)
    (m : ℕ → ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hl2 : ∀ (n : ℕ) (c : Fin n → ℝ),
      ∑ i : Fin n, (∑ j : Fin n, m i.1 j.1 * c j) ^ 2 ≤ C ^ 2 * ∑ j : Fin n, (c j) ^ 2) :
    ∃ M : H →L[ℝ] H, ‖M‖ ≤ C ∧ ∀ i j : ℕ, inner ℝ (e i) (M (e j)) = m i j := by
  have hTfin_cauchy : ∀ u : H, CauchySeq (fun k : ℕ => matrixColOp e he1 he2 m hl2 k u) := fun u => by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hproj_lim : Filter.Tendsto (fun p : ℕ => finEmbed e he1 he2 p (finProj e he1 he2 p u))
        Filter.atTop (nhds u) := by
      refine (hesum u).tendsto_sum_nat.congr fun p => ?_
      change ∑ i ∈ Finset.range p, inner ℝ (e i) u • e i = ∑ i : Fin p, inner ℝ (e i.1) u • e i.1
      exact (Fin.sum_univ_eq_sum_range (fun i => inner ℝ (e i) u • e i) p).symm
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hproj_lim (ε / (C + 1)) (div_pos hε (by positivity))
    refine ⟨N, fun p hp q hq => ?_⟩
    wlog hpq : p ≤ q generalizing p q
    · rw [dist_comm]; exact this q hq p hp (le_of_not_ge hpq)
    rw [dist_eq_norm, norm_sub_rev, matrixColOp_sub e he1 he2 m hl2 hpq u]
    let w : H := u - finEmbed e he1 he2 p (finProj e he1 he2 p u)
    have h1 : ‖matrixColOp e he1 he2 m hl2 q w‖ ≤ C * ‖w‖ :=
      (matrixColOp_norm_le e he1 he2 m hC hl2 q w).trans (mul_le_mul_of_nonneg_left
        (((finProj e he1 he2 q).le_opNorm w).trans
          ((mul_le_mul_of_nonneg_right (finProj_norm_le e he1 he2 q) (norm_nonneg w)).trans
            (one_mul ‖w‖).le)) hC)
    have h2 : ‖w‖ < ε / (C + 1) := by
      have := hN p hp
      rwa [dist_eq_norm, norm_sub_rev] at this
    calc ‖matrixColOp e he1 he2 m hl2 q w‖
        ≤ C * ‖w‖ := h1
      _ ≤ (C + 1) * ‖w‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  let Mfun : H → H := fun u => Classical.choose (cauchySeq_tendsto_of_complete (hTfin_cauchy u))
  have hMfun_lim : ∀ u, Filter.Tendsto (fun k : ℕ => matrixColOp e he1 he2 m hl2 k u)
      Filter.atTop (nhds (Mfun u)) :=
    fun u => Classical.choose_spec (cauchySeq_tendsto_of_complete (hTfin_cauchy u))
  let M : H →L[ℝ] H :=
    LinearMap.mkContinuous
      { toFun := Mfun
        map_add' := fun u v => tendsto_nhds_unique (hMfun_lim (u + v))
          (((hMfun_lim u).add (hMfun_lim v)).congr fun k =>
            (matrixColOp_add e he1 he2 m hl2 k u v).symm)
        map_smul' := fun r u => by
          rw [RingHom.id_apply]
          exact tendsto_nhds_unique (hMfun_lim (r • u))
            (((hMfun_lim u).const_smul r).congr fun k =>
              (matrixColOp_smul e he1 he2 m hl2 k r u).symm) }
      C
      (fun u => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        exact le_of_tendsto (hMfun_lim u).norm (Filter.Eventually.of_forall fun k =>
          (matrixColOp_norm_le e he1 he2 m hC hl2 k u).trans (mul_le_mul_of_nonneg_left
            (((finProj e he1 he2 k).le_opNorm u).trans
              ((mul_le_mul_of_nonneg_right (finProj_norm_le e he1 he2 k) (norm_nonneg u)).trans
                (one_mul _).le)) hC)))
  refine ⟨M, LinearMap.mkContinuous_norm_le _ hC _, fun i j => ?_⟩
  have hconst_k : ∀ k : ℕ, j < k → inner ℝ (e i) (matrixColOp e he1 he2 m hl2 k (e j)) = m i j := by
    intro k hjk
    have hlim_in : Filter.Tendsto (fun p : ℕ => inner ℝ (e i)
        (∑ l ∈ Finset.range p, (∑ r : Fin k, m l r.1 * inner ℝ (e r.1) (e j)) • e l))
        Filter.atTop (nhds (inner ℝ (e i) (matrixColOp e he1 he2 m hl2 k (e j)))) := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        ((InnerProductSpace.toDual ℝ H (e i)).continuous.continuousAt.tendsto).comp
          (matrixColOp_tendsto e he1 he2 m hl2 k (e j))
    have hev : ∀ p : ℕ, i < p → inner ℝ (e i)
        (∑ l ∈ Finset.range p, (∑ r : Fin k, m l r.1 * inner ℝ (e r.1) (e j)) • e l) = m i j := by
      intro p hip
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq, he1 i, one_pow, mul_one,
          Finset.sum_eq_single ⟨j, hjk⟩]
        · rw [real_inner_self_eq_norm_sq, he1 j, one_pow, mul_one]
        · intro r _ hrj; rw [he2 r.1 j (fun h => hrj (Fin.ext h)), mul_zero]
        · intro hj; exact absurd (Finset.mem_univ _) hj
      · intro l _ hli; rw [inner_smul_right, he2 i l hli.symm, mul_zero]
      · intro hi; exact absurd (Finset.mem_range.mpr hip) hi
    exact tendsto_nhds_unique hlim_in
      (tendsto_atTop_of_eventually_const (i₀ := i + 1) fun p hp => hev p hp)
  have hlim_M : Filter.Tendsto (fun k : ℕ => inner ℝ (e i) (matrixColOp e he1 he2 m hl2 k (e j)))
      Filter.atTop (nhds (inner ℝ (e i) (M (e j)))) := by
    change Filter.Tendsto (fun k : ℕ => inner ℝ (e i) (matrixColOp e he1 he2 m hl2 k (e j)))
      Filter.atTop (nhds (inner ℝ (e i) (Mfun (e j))))
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      ((InnerProductSpace.toDual ℝ H (e i)).continuous.continuousAt.tendsto).comp (hMfun_lim (e j))
  exact tendsto_nhds_unique hlim_M
    (tendsto_atTop_of_eventually_const (i₀ := j + 1) fun k hk => hconst_k k hk)

end InfiniteMatrixOp

section FinDimOpLift

variable {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}

private theorem sepFinProjOp_exists {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ (Pn : ((Ω →₁[μ] EuclideanSpace ℝ (Fin n)) →L[ℝ] (Ω →₁[μ] EuclideanSpace ℝ (Fin n))) →L[ℝ]
        ((Ω →₁[μ] EuclideanSpace ℝ (Fin n)) →L[ℝ] (Ω →₁[μ] EuclideanSpace ℝ (Fin n)))),
      (∀ V, ‖V - Pn V‖ ≤ Real.sqrt (343 / 243) * numericalRadius V) ∧
      ∀ (V : (Ω →₁[μ] EuclideanSpace ℝ (Fin n)) →L[ℝ] (Ω →₁[μ] EuclideanSpace ℝ (Fin n))) (B : ℱ),
        ∃ (M : Ω → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))),
          MeasureTheory.StronglyMeasurable M ∧ (∀ t, ‖M t‖ ≤ ‖V‖) ∧
          (∀ f, (bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 (Pn V f) :
              Ω → EuclideanSpace ℝ (Fin n)) =ᵐ[μ]
            B.1.indicator (fun t => skewPart (M t) (f t))) ∧
          ∀ (i j : Fin n) (m : Ω → ℝ) (hm : Measurable m) {C : ℝ} (hC : 0 ≤ C)
            (hbd : ∀ t, |m t| ≤ C),
            (∀ (φ : Ω →₁[μ.restrict B.1] ℝ) (ε : ℝ), 0 < ε →
              ∃ π₀ : FinMeasPartition Ω, ∀ π, π₀.Refines π →
                ‖partComp π (scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 V
                  (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) φ -
                  scalarMulL1 m hm hC hbd φ‖ < ε) →
            (fun t => inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
              (M t (EuclideanSpace.basisFun (Fin n) ℝ j))) =ᵐ[μ.restrict B.1] m := by
  have hfin_rank : (2 : Cardinal) ≤ Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    have h1 : Module.rank ℝ (EuclideanSpace ℝ (Fin n)) = (n : Cardinal) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)]
    rw [h1]; exact_mod_cast hn
  let eFin : Fin n ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm
  let b0 : OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ
      (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).reindex eFin
  have hbi : ∀ k : Fin n, b0 (eFin k) = EuclideanSpace.basisFun (Fin n) ℝ k := fun k => by
    dsimp only [b0]
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply]
  obtain ⟨Pn, _, _, _, _, hres, hM⟩ := l1_finDim_projection_on_family (μ := μ) hfin_rank hℱ b0
  refine ⟨Pn, hres, fun V B => ?_⟩
  obtain ⟨M, hMm, hMbd, hPact, hMij⟩ := hM V B
  refine ⟨M, hMm, hMbd, hPact, ?_⟩
  intro i j m hm C hC hbd hlim
  have hlim' : ∀ (φ : Ω →₁[μ.restrict B.1] ℝ) (ε : ℝ), 0 < ε →
      ∃ π₀ : FinMeasPartition Ω, ∀ π, π₀.Refines π →
        ‖partComp π (scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 V
          (b0 (eFin i)) (b0 (eFin j))) φ - scalarMulL1 m hm hC hbd φ‖ < ε := by
    simp_rw [hbi]; exact hlim
  have h1 := hMij (eFin i) (eFin j) m hm hC hbd hlim'
  simp_rw [hbi] at h1
  exact h1

private noncomputable def sepFinProjOp {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (n : ℕ) (hn : 2 ≤ n) :
    ((Ω →₁[μ] EuclideanSpace ℝ (Fin n)) →L[ℝ] (Ω →₁[μ] EuclideanSpace ℝ (Fin n))) →L[ℝ]
      ((Ω →₁[μ] EuclideanSpace ℝ (Fin n)) →L[ℝ] (Ω →₁[μ] EuclideanSpace ℝ (Fin n))) :=
  Classical.choose (sepFinProjOp_exists hℱ n hn)

private theorem sepFinProjOp_res {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (n : ℕ) (hn : 2 ≤ n)
    (V : (Ω →₁[μ] EuclideanSpace ℝ (Fin n)) →L[ℝ] (Ω →₁[μ] EuclideanSpace ℝ (Fin n))) :
    ‖V - sepFinProjOp hℱ n hn V‖ ≤ Real.sqrt (343 / 243) * numericalRadius V :=
  (Classical.choose_spec (sepFinProjOp_exists hℱ n hn)).1 V

private theorem sepFinProjOp_matrix {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (n : ℕ) (hn : 2 ≤ n)
    (V : (Ω →₁[μ] EuclideanSpace ℝ (Fin n)) →L[ℝ] (Ω →₁[μ] EuclideanSpace ℝ (Fin n)))
    (B : ℱ) :
    ∃ (M : Ω → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))),
      MeasureTheory.StronglyMeasurable M ∧ (∀ t, ‖M t‖ ≤ ‖V‖) ∧
      (∀ f, (bandProj (μ := μ) B.1 (hℱ.1.1 B.1 B.2).1 (sepFinProjOp hℱ n hn V f) :
          Ω → EuclideanSpace ℝ (Fin n)) =ᵐ[μ]
        B.1.indicator (fun t => skewPart (M t) (f t))) ∧
      ∀ (i j : Fin n) (m : Ω → ℝ) (hm : Measurable m) {C : ℝ} (hC : 0 ≤ C)
        (hbd : ∀ t, |m t| ≤ C),
        (∀ (φ : Ω →₁[μ.restrict B.1] ℝ) (ε : ℝ), 0 < ε →
          ∃ π₀ : FinMeasPartition Ω, ∀ π, π₀.Refines π →
            ‖partComp π (scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 V
              (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)) φ -
              scalarMulL1 m hm hC hbd φ‖ < ε) →
        (fun t => inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
          (M t (EuclideanSpace.basisFun (Fin n) ℝ j))) =ᵐ[μ.restrict B.1] m :=
  (Classical.choose_spec (sepFinProjOp_exists hℱ n hn)).2 V B

end FinDimOpLift

section SepProjCore

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Once `P` satisfies `P U ∈ LocalSkew ⊆ Z` and `‖U - P U‖ ≤ √(343/243) * v(U)`, both idempotence
`P (P U) = P U` and the characterization `v(S) = 0 ↔ IsLocalSkewMultiplier μ ℱ S` follow. -/
private theorem cl04_L1_char_of_proj {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (P : ((Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) →L[ℝ] ((Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)))
    (hPloc : ∀ U, IsLocalSkewMultiplier μ ℱ (P U))
    (hPv : ∀ U, numericalRadius (P U) = 0)
    (hPres : ∀ U, ‖U - P U‖ ≤ Real.sqrt (343 / 243) * numericalRadius U) :
    (∀ U, P (P U) = P U) ∧
      (∀ S : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H), numericalRadius S = 0 ↔ IsLocalSkewMultiplier μ ℱ S) := by
  refine ⟨fun U => ?_, fun S => ⟨fun hSv => ?_, fun hSloc => ?_⟩⟩
  · have h0 : ‖P U - P (P U)‖ ≤ 0 := by
      have h1 := hPres (P U); rw [hPv U, mul_zero] at h1; exact h1
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg (P U - P (P U)))))).symm
  · have h0 : ‖S - P S‖ ≤ 0 := by
      have h1 := hPres S; rw [hSv, mul_zero] at h1; exact h1
    have hEq : S = P S := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg (S - P S))))
    rw [hEq]; exact hPloc S
  · obtain ⟨C, hC, W, hW, hWsot, hSact⟩ := hSloc
    have hEq : S = localSkewOp (μ := μ) hℱ hC W (fun B t => (hW B t).1) (fun B t => (hW B t).2) hWsot := by
      refine ContinuousLinearMap.ext fun f => ?_
      have hhas := essDisj_hasSum hℱ f
      have hlhs := hhas.1.map S S.continuous
      have hrhs := hhas.1.map
        (localSkewOp (μ := μ) hℱ hC W (fun B t => (hW B t).1) (fun B t => (hW B t).2) hWsot)
        (localSkewOp (μ := μ) hℱ hC W (fun B t => (hW B t).1) (fun B t => (hW B t).2) hWsot).continuous
      rw [← hlhs.tsum_eq, ← hrhs.tsum_eq]
      refine tsum_congr fun B => ?_
      dsimp only [Function.comp_apply]
      have hB : MeasurableSet B.1 := (hℱ.1.1 B.1 B.2).1
      have hbp_eq : bandProj (μ := μ) B.1 hB f =
          MeasureTheory.MemLp.toLp (B.1.indicator f)
            ((MeasureTheory.Lp.memLp f).indicator (hB.nullMeasurableSet (μ := μ))) :=
        MeasureTheory.Lp.ext ((bandProj_coeFn B.1 hB f).trans (MeasureTheory.MemLp.coeFn_toLp _).symm)
      have hlhs_B : S (bandProj (μ := μ) B.1 hB f) =
          MeasureTheory.MemLp.toLp (B.1.indicator (S f))
            ((MeasureTheory.Lp.memLp (S f)).indicator (hB.nullMeasurableSet (μ := μ))) :=
        (congrArg S hbp_eq).trans (hSact B hB f).1
      have hmid : MeasureTheory.MemLp.toLp (B.1.indicator (S f))
            ((MeasureTheory.Lp.memLp (S f)).indicator (hB.nullMeasurableSet (μ := μ))) =
          blockMulOp (μ := μ) hB hC (W B) (fun t => (hW B t).2) (hWsot B) f := by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [(hSact B hB f).2,
          blockMulOp_coeFn hB hC (W B) (fun t => (hW B t).2) (hWsot B) f] with t h1 h2
        exact h1.trans h2.symm
      have hloc2 := (localSkewOp_bandProj hℱ hC W (fun B t => (hW B t).1)
        (fun B t => (hW B t).2) hWsot B hB f).1
      exact (hlhs_B.trans hmid).trans hloc2.symm
    rw [hEq]
    exact numericalRadius_localSkewOp_eq_zero hℱ hC W (fun B t => (hW B t).1)
      (fun B t => (hW B t).2) hWsot

/-- Finite compression `U_n : L₁(μ, ℝ^n) →L[ℝ] L₁(μ, ℝ^n)` of `U` along an orthonormal basis `e`. -/
private noncomputable def sepCompOp (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0) (n : ℕ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) :
    (Ω →₁[μ] EuclideanSpace ℝ (Fin n)) →L[ℝ] (Ω →₁[μ] EuclideanSpace ℝ (Fin n)) :=
  ((finProj e he1 he2 n).compLpL 1 μ).comp (U.comp ((finEmbed e he1 he2 n).compLpL 1 μ))

private theorem sepCompOp_norm_le (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0) (n : ℕ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) :
    ‖sepCompOp e he1 he2 n U‖ ≤ ‖U‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg U) fun f => ?_
  have hp1 : ‖(finProj e he1 he2 n).compLpL 1 μ‖ ≤ 1 :=
    ((finProj e he1 he2 n).norm_compLpL_le).trans (finProj_norm_le e he1 he2 n)
  have hi1 : ‖(finEmbed e he1 he2 n).compLpL 1 μ‖ ≤ 1 :=
    ((finEmbed e he1 he2 n).norm_compLpL_le).trans (finEmbed_norm_le e he1 he2 n)
  calc ‖(finProj e he1 he2 n).compLpL 1 μ (U ((finEmbed e he1 he2 n).compLpL 1 μ f))‖
      ≤ 1 * ‖U ((finEmbed e he1 he2 n).compLpL 1 μ f)‖ :=
        (((finProj e he1 he2 n).compLpL 1 μ).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hp1 (norm_nonneg _))
    _ = ‖U ((finEmbed e he1 he2 n).compLpL 1 μ f)‖ := one_mul _
    _ ≤ ‖U‖ * ‖(finEmbed e he1 he2 n).compLpL 1 μ f‖ := U.le_opNorm _
    _ ≤ ‖U‖ * (1 * ‖f‖) := mul_le_mul_of_nonneg_left
        ((((finEmbed e he1 he2 n).compLpL 1 μ).le_opNorm f).trans
          (mul_le_mul_of_nonneg_right hi1 (norm_nonneg f))) (norm_nonneg U)
    _ = ‖U‖ * ‖f‖ := by ring

private theorem sepCompOp_numericalRadius_le (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0) (n : ℕ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) :
    numericalRadius (sepCompOp e he1 he2 n U) ≤ numericalRadius U := by
  refine numericalRadius_le_of (numericalRadius_nonneg U) fun f Λ hpair => ?_
  let fH : Ω →₁[μ] H := (finEmbed e he1 he2 n).compLpL 1 μ f
  let ΛH : StrongDual ℝ (Ω →₁[μ] H) := Λ.comp ((finProj e he1 he2 n).compLpL 1 μ)
  have hfH_norm : ‖fH‖ = 1 := by
    rw [MeasureTheory.L1.norm_eq_integral_norm, ← hpair.1, MeasureTheory.L1.norm_eq_integral_norm]
    refine MeasureTheory.integral_congr_ae <|
      ((finEmbed e he1 he2 n).coeFn_compLpL f).mono fun t ht => ?_
    dsimp only
    rw [ht, finEmbed_norm]
  have hproj_embed : ((finProj e he1 he2 n).compLpL 1 μ) fH = f := by
    rw [MeasureTheory.Lp.ext_iff]
    filter_upwards [(finProj e he1 he2 n).coeFn_compLpL fH,
      (finEmbed e he1 he2 n).coeFn_compLpL f] with t h1 h2
    rw [h1, h2, finProj_comp_finEmbed]
  have hΛH_fH : ΛH fH = 1 := by
    change Λ (((finProj e he1 he2 n).compLpL 1 μ) fH) = 1
    rw [hproj_embed, hpair.2.2]
  have hΛH_norm : ‖ΛH‖ = 1 := le_antisymm (by
    have hp1 : ‖(finProj e he1 he2 n).compLpL 1 μ‖ ≤ 1 :=
      ((finProj e he1 he2 n).norm_compLpL_le).trans (finProj_norm_le e he1 he2 n)
    calc ‖ΛH‖ ≤ ‖Λ‖ * ‖(finProj e he1 he2 n).compLpL 1 μ‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul hpair.2.1.le hp1
          (norm_nonneg ((finProj e he1 he2 n).compLpL 1 μ)) zero_le_one
      _ = 1 := one_mul 1) (by
    have h1 := ΛH.le_opNorm fH
    rw [hΛH_fH, hfH_norm, Real.norm_eq_abs, abs_one, mul_one] at h1; exact h1)
  exact le_numericalRadius U ⟨hfH_norm, hΛH_norm, hΛH_fH⟩

/-- Global scalar partition-compression multiplier `m_{ij}` on block `B` for `i, j : ℕ`. -/
private noncomputable def sepMGlobal (e : ℕ → H) {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (i j : ℕ) : Ω → ℝ :=
  letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
  Classical.choose (l1_scalar_op_partition_limit (μ := μ.restrict B.1)
    (scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 U (e i) (e j)))

private theorem sepMGlobal_meas (e : ℕ → H) {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (i j : ℕ) :
    Measurable (sepMGlobal e hℱ U B i j) := by
  letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
  obtain ⟨hm, _, _⟩ := Classical.choose_spec (l1_scalar_op_partition_limit (μ := μ.restrict B.1)
    (scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 U (e i) (e j)))
  exact hm

private theorem sepMGlobal_bd (e : ℕ → H) {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (i j : ℕ) (t : Ω) :
    |sepMGlobal e hℱ U B i j t| ≤
      ‖scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 U (e i) (e j)‖ := by
  letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
  obtain ⟨_, hbd, _⟩ := Classical.choose_spec (l1_scalar_op_partition_limit (μ := μ.restrict B.1)
    (scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 U (e i) (e j)))
  exact hbd t

private theorem sepMGlobal_lim (e : ℕ → H) {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (i j : ℕ)
    (φ : Ω →₁[μ.restrict B.1] ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ π₀ : FinMeasPartition Ω, ∀ π, π₀.Refines π →
      ‖partComp π (scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 U (e i) (e j)) φ -
        scalarMulL1 (sepMGlobal e hℱ U B i j) (sepMGlobal_meas e hℱ U B i j)
          (norm_nonneg (scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 U (e i) (e j)))
          (sepMGlobal_bd e hℱ U B i j) φ‖ < ε := by
  letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
  obtain ⟨_, _, hlim⟩ := Classical.choose_spec (l1_scalar_op_partition_limit (μ := μ.restrict B.1)
    (scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 U (e i) (e j)))
  exact hlim φ ε hε

private theorem scalarMatrixEntry_sepCompOp (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ) (n : ℕ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (i j : Fin n) :
    scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 (sepCompOp e he1 he2 n U)
      (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j) =
    scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 U (e i.1) (e j.1) := by
  have hB : MeasurableSet B.1 := (hℱ.1.1 B.1 B.2).1
  refine ContinuousLinearMap.ext fun φ => ?_
  let in1 : Ω →₁[μ.restrict B.1] EuclideanSpace ℝ (Fin n) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin n) ℝ j)).compLpL
      1 (μ.restrict B.1) φ
  let in2 : Ω →₁[μ.restrict B.1] H :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (e j.1)).compLpL 1 (μ.restrict B.1) φ
  have hleft_in : (finEmbed e he1 he2 n).compLpL 1 μ (extendL1 (μ := μ) B.1 hB in1) =
      extendL1 (μ := μ) B.1 hB in2 := by
    rw [MeasureTheory.Lp.ext_iff]
    have h1 := (MeasureTheory.ae_restrict_iff' hB).mp
      (((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.basisFun (Fin n) ℝ j)).coeFn_compLpL φ)
    have h2 := (MeasureTheory.ae_restrict_iff' hB).mp
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (e j.1)).coeFn_compLpL φ)
    filter_upwards [(finEmbed e he1 he2 n).coeFn_compLpL (extendL1 (μ := μ) B.1 hB in1),
      extendL1_coeFn hB in1, extendL1_coeFn hB in2, h1, h2] with t ha hb hc hd he
    rw [ha, hb, hc]
    by_cases ht : t ∈ B.1
    · dsimp only [in1, in2]
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, hd ht, he ht]
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, map_smul,
        finEmbed_basisFun]
    · simp [ht]
  let gU : Ω →₁[μ] H := U (extendL1 (μ := μ) B.1 hB in2)
  let out1 : Ω →₁[μ.restrict B.1] EuclideanSpace ℝ (Fin n) :=
    restrictL1 (μ := μ) B.1 hB ((finProj e he1 he2 n).compLpL 1 μ gU)
  let out2 : Ω →₁[μ.restrict B.1] H := restrictL1 (μ := μ) B.1 hB gU
  have hcomp_out : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace.basisFun (Fin n) ℝ i)).compLpL 1 (μ.restrict B.1) out1 =
      (InnerProductSpace.toDual ℝ H (e i.1)).compLpL 1 (μ.restrict B.1) out2 := by
    rw [MeasureTheory.Lp.ext_iff]
    filter_upwards [(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace.basisFun (Fin n) ℝ i)).coeFn_compLpL out1,
      restrictL1_coeFn hB ((finProj e he1 he2 n).compLpL 1 μ gU),
      MeasureTheory.ae_restrict_of_ae ((finProj e he1 he2 n).coeFn_compLpL gU),
      (InnerProductSpace.toDual ℝ H (e i.1)).coeFn_compLpL out2,
      restrictL1_coeFn hB gU] with t h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDual_apply_apply, finProj_inner_basisFun]
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace.basisFun (Fin n) ℝ i)).compLpL 1 (μ.restrict B.1)
      (restrictL1 (μ := μ) B.1 hB ((finProj e he1 he2 n).compLpL 1 μ
        (U ((finEmbed e he1 he2 n).compLpL 1 μ (extendL1 (μ := μ) B.1 hB in1))))) =
    (InnerProductSpace.toDual ℝ H (e i.1)).compLpL 1 (μ.restrict B.1) out2
  rw [hleft_in]
  exact hcomp_out

private def sepTruncGood (e : ℕ → H) {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (t : Ω) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ‖matrixTruncOp (fun i j => sepMGlobal e hℱ U B i j t) n‖ ≤ ‖U‖

private theorem sepTruncGood_ae (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) :
    ∀ᵐ t ∂(μ.restrict B.1), sepTruncGood e hℱ U B t := by
  refine MeasureTheory.ae_all_iff.mpr fun n => ?_
  by_cases hn : 2 ≤ n
  · obtain ⟨M, _, hMbd, _, hMij⟩ := sepFinProjOp_matrix hℱ n hn (sepCompOp e he1 he2 n U) B
    have hall_ij : ∀ᵐ t ∂(μ.restrict B.1), ∀ i j : Fin n,
        inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) (M t (EuclideanSpace.basisFun (Fin n) ℝ j)) =
          sepMGlobal e hℱ U B i.1 j.1 t :=
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
        hMij i j (sepMGlobal e hℱ U B i.1 j.1) (sepMGlobal_meas e hℱ U B i.1 j.1)
          (norm_nonneg (scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 U (e i.1) (e j.1)))
          (sepMGlobal_bd e hℱ U B i.1 j.1)
          (fun φ ε hε => by
            obtain ⟨π₀, hπ₀⟩ := sepMGlobal_lim e hℱ U B i.1 j.1 φ ε hε
            exact ⟨π₀, fun π href => by
              rw [scalarMatrixEntry_sepCompOp e he1 he2 hℱ n U B i j]
              exact hπ₀ π href⟩)
    filter_upwards [hall_ij] with t ht _
    have hEq : matrixTruncOp (fun i j => sepMGlobal e hℱ U B i j t) n = M t := by
      refine ContinuousLinearMap.ext fun v => ?_
      ext i
      rw [← EuclideanSpace.basisFun_inner (Fin n) ℝ (matrixTruncOp _ n v) i,
        ← EuclideanSpace.basisFun_inner (Fin n) ℝ (M t v) i, matrixTruncOp_inner]
      conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, inner_smul_right, EuclideanSpace.basisFun_repr, ht i j, mul_comm]
    rw [hEq]; exact (hMbd t).trans (sepCompOp_norm_le e he1 he2 n U)
  · exact Filter.Eventually.of_forall fun _ h => absurd h hn

open Classical in
private noncomputable def sepMFieldOfMatrix (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0)
    (hesum : ∀ x : H, HasSum (fun n => (inner ℝ (e n) x) • e n) x)
    (m : ℕ → ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) : H →L[ℝ] H :=
  if h : ∀ n : ℕ, 2 ≤ n → ‖matrixTruncOp m n‖ ≤ C then
    Classical.choose (exists_boundedOp_of_matrix_trunc e he1 he2 hesum m hC
      (matrix_fin_l2_le m h))
  else 0

private theorem sepMFieldOfMatrix_bd (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0)
    (hesum : ∀ x : H, HasSum (fun n => (inner ℝ (e n) x) • e n) x)
    (m : ℕ → ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) :
    ‖sepMFieldOfMatrix e he1 he2 hesum m C hC‖ ≤ C := by
  unfold sepMFieldOfMatrix
  split_ifs with h
  · exact (Classical.choose_spec (exists_boundedOp_of_matrix_trunc e he1 he2 hesum m hC
      (matrix_fin_l2_le m h))).1
  · rw [norm_zero]; exact hC

private theorem sepMFieldOfMatrix_inner (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0)
    (hesum : ∀ x : H, HasSum (fun n => (inner ℝ (e n) x) • e n) x)
    (m : ℕ → ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, 2 ≤ n → ‖matrixTruncOp m n‖ ≤ C) (i j : ℕ) :
    inner ℝ (e i) (sepMFieldOfMatrix e he1 he2 hesum m C hC (e j)) = m i j := by
  unfold sepMFieldOfMatrix
  rw [dif_pos h]
  exact (Classical.choose_spec (exists_boundedOp_of_matrix_trunc e he1 he2 hesum m hC
    (matrix_fin_l2_le m h))).2 i j

private noncomputable def sepMField (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0)
    (hesum : ∀ x : H, HasSum (fun n => (inner ℝ (e n) x) • e n) x)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (t : Ω) : H →L[ℝ] H :=
  sepMFieldOfMatrix e he1 he2 hesum (fun i j => sepMGlobal e hℱ U B i j t) ‖U‖ (norm_nonneg U)

private theorem sepMField_bd (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0)
    (hesum : ∀ x : H, HasSum (fun n => (inner ℝ (e n) x) • e n) x)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (t : Ω) :
    ‖sepMField e he1 he2 hesum hℱ U B t‖ ≤ ‖U‖ :=
  sepMFieldOfMatrix_bd e he1 he2 hesum (fun i j => sepMGlobal e hℱ U B i j t) ‖U‖ (norm_nonneg U)

private theorem sepMField_inner_ae (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0)
    (hesum : ∀ x : H, HasSum (fun n => (inner ℝ (e n) x) • e n) x)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) :
    ∀ᵐ t ∂(μ.restrict B.1), ∀ i j : ℕ,
      inner ℝ (e i) (sepMField e he1 he2 hesum hℱ U B t (e j)) = sepMGlobal e hℱ U B i j t :=
  (sepTruncGood_ae e he1 he2 hℱ U B).mono fun t ht i j =>
    sepMFieldOfMatrix_inner e he1 he2 hesum (fun i j => sepMGlobal e hℱ U B i j t) ‖U‖
      (norm_nonneg U) ht i j

private noncomputable def sepWField (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0)
    (hesum : ∀ x : H, HasSum (fun n => (inner ℝ (e n) x) • e n) x)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (t : Ω) : H →L[ℝ] H :=
  skewPart (sepMField e he1 he2 hesum hℱ U B t)

private theorem sepWField_skew (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0)
    (hesum : ∀ x : H, HasSum (fun n => (inner ℝ (e n) x) • e n) x)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (t : Ω) :
    IsSkewAdjoint (sepWField e he1 he2 hesum hℱ U B t) :=
  isSkewAdjoint_skewPart _

private theorem sepWField_bd (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0)
    (hesum : ∀ x : H, HasSum (fun n => (inner ℝ (e n) x) • e n) x)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (t : Ω) :
    ‖sepWField e he1 he2 hesum hℱ U B t‖ ≤ ‖U‖ :=
  (norm_skewPart_le _).trans (sepMField_bd e he1 he2 hesum hℱ U B t)

private theorem sepWField_sot (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0)
    (hesum : ∀ x : H, HasSum (fun n => (inner ℝ (e n) x) • e n) x)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (u : H) :
    MeasureTheory.AEStronglyMeasurable (fun t => sepWField e he1 he2 hesum hℱ U B t u)
      (μ.restrict B.1) := by
  have hcoord_meas : ∀ i : ℕ, MeasureTheory.AEStronglyMeasurable
      (fun t => inner ℝ (e i) (sepWField e he1 he2 hesum hℱ U B t u)) (μ.restrict B.1) := by
    intro i
    have hlim : ∀ᵐ t ∂(μ.restrict B.1), Filter.Tendsto
        (fun N : ℕ => (1 / 2 : ℝ) * ∑ j ∈ Finset.range N,
          (sepMGlobal e hℱ U B i j t - sepMGlobal e hℱ U B j i t) * inner ℝ (e j) u)
        Filter.atTop (nhds (inner ℝ (e i) (sepWField e he1 he2 hesum hℱ U B t u))) := by
      filter_upwards [sepMField_inner_ae e he1 he2 hesum hℱ U B] with t hij
      have hW_in : inner ℝ (e i) (sepWField e he1 he2 hesum hℱ U B t u) =
          (1 / 2 : ℝ) * (inner ℝ (e i) (sepMField e he1 he2 hesum hℱ U B t u) -
            inner ℝ (sepMField e he1 he2 hesum hℱ U B t (e i)) u) := by
        dsimp only [sepWField, skewPart]
        rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, inner_smul_right,
          inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
      have hsum_u : Filter.Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, inner ℝ (e j) u • e j)
          Filter.atTop (nhds u) :=
        (hesum u).tendsto_sum_nat
      have h1 : Filter.Tendsto (fun N : ℕ => inner ℝ (e i)
          (sepMField e he1 he2 hesum hℱ U B t (∑ j ∈ Finset.range N, inner ℝ (e j) u • e j)))
          Filter.atTop (nhds (inner ℝ (e i) (sepMField e he1 he2 hesum hℱ U B t u))) := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
          InnerProductSpace.toDual_apply_apply] using
          (((InnerProductSpace.toDual ℝ H (e i)).comp
            (sepMField e he1 he2 hesum hℱ U B t)).continuous.continuousAt.tendsto).comp hsum_u
      have h2 : Filter.Tendsto (fun N : ℕ => inner ℝ
          (sepMField e he1 he2 hesum hℱ U B t (e i))
          (∑ j ∈ Finset.range N, inner ℝ (e j) u • e j))
          Filter.atTop (nhds (inner ℝ (sepMField e he1 he2 hesum hℱ U B t (e i)) u)) := by
        simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
          ((InnerProductSpace.toDual ℝ H
            (sepMField e he1 he2 hesum hℱ U B t (e i))).continuous.continuousAt.tendsto).comp hsum_u
      rw [hW_in]
      refine ((h1.sub h2).const_mul (1 / 2 : ℝ)).congr fun N => ?_
      rw [map_sum, inner_sum, inner_sum, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, inner_smul_right, inner_smul_right, hij i j,
        real_inner_comm (e j) (sepMField e he1 he2 hesum hℱ U B t (e i)), hij j i]
      ring
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop (fun N => ?_) hlim
    exact MeasureTheory.aestronglyMeasurable_const.mul <|
      (Finset.aestronglyMeasurable_sum (Finset.range N)
        (f := fun j x => (sepMGlobal e hℱ U B i j x - sepMGlobal e hℱ U B j i x) * inner ℝ (e j) u)
        fun j _ =>
          (((sepMGlobal_meas e hℱ U B i j).sub (sepMGlobal_meas e hℱ U B j i)).mul
            measurable_const).aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun x => Finset.sum_apply x _ _)
  have hvec_lim : ∀ᵐ t ∂(μ.restrict B.1), Filter.Tendsto
      (fun N : ℕ => ∑ i ∈ Finset.range N,
        inner ℝ (e i) (sepWField e he1 he2 hesum hℱ U B t u) • e i)
      Filter.atTop (nhds (sepWField e he1 he2 hesum hℱ U B t u)) :=
    Filter.Eventually.of_forall fun t =>
      (hesum (sepWField e he1 he2 hesum hℱ U B t u)).tendsto_sum_nat
  exact aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (fun N => (Finset.aestronglyMeasurable_sum (Finset.range N)
      (f := fun i x => inner ℝ (e i) (sepWField e he1 he2 hesum hℱ U B x u) • e i)
      fun i _ => (hcoord_meas i).smul_const (e i)).congr
      (Filter.Eventually.of_forall fun x => Finset.sum_apply x _ _))
    hvec_lim

/-- Local skew-adjoint multiplier projection operator for separable infinite-dimensional `H`. -/
private noncomputable def sepPfun (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0)
    (hesum : ∀ x : H, HasSum (fun n => (inner ℝ (e n) x) • e n) x)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H) :=
  localSkewOp (μ := μ) hℱ (norm_nonneg U) (sepWField e he1 he2 hesum hℱ U)
    (sepWField_skew e he1 he2 hesum hℱ U) (sepWField_bd e he1 he2 hesum hℱ U)
    (sepWField_sot e he1 he2 hesum hℱ U)

private theorem sepPfun_comm_finProj (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0)
    (hesum : ∀ x : H, HasSum (fun n => (inner ℝ (e n) x) • e n) x)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H))
    {s : Set Ω} (hs : MeasurableSet s) (hμs : μ s < ∞)
    {n : ℕ} (hn2 : 2 ≤ n) (u₀ : H) (vn : EuclideanSpace ℝ (Fin n))
    (hvn_emb : finEmbed e he1 he2 n vn = u₀) :
    (finProj e he1 he2 n).compLpL 1 μ
        (sepPfun e he1 he2 hesum hℱ U (MeasureTheory.indicatorConstLp 1 hs hμs.ne u₀)) =
      sepFinProjOp hℱ n hn2 (sepCompOp e he1 he2 n U)
        (MeasureTheory.indicatorConstLp 1 hs hμs.ne vn) := by
  let f₀ : Ω →₁[μ] H := MeasureTheory.indicatorConstLp 1 hs hμs.ne u₀
  let fn : Ω →₁[μ] EuclideanSpace ℝ (Fin n) := MeasureTheory.indicatorConstLp 1 hs hμs.ne vn
  let g₁ := (finProj e he1 he2 n).compLpL 1 μ (sepPfun e he1 he2 hesum hℱ U f₀)
  let g₂ := sepFinProjOp hℱ n hn2 (sepCompOp e he1 he2 n U) fn
  change g₁ = g₂
  rw [← (essDisj_hasSum hℱ g₁).1.tsum_eq, ← (essDisj_hasSum hℱ g₂).1.tsum_eq]
  refine tsum_congr fun B => ?_
  have hB : MeasurableSet B.1 := (hℱ.1.1 B.1 B.2).1
  obtain ⟨M, _, _, hPact, hMij⟩ := sepFinProjOp_matrix hℱ n hn2 (sepCompOp e he1 he2 n U) B
  have hloc_ae : (bandProj (μ := μ) B.1 hB (sepPfun e he1 he2 hesum hℱ U f₀) : Ω → H) =ᵐ[μ]
      B.1.indicator (fun t => sepWField e he1 he2 hesum hℱ U B t (f₀ t)) := by
    dsimp only [sepPfun]
    rw [(localSkewOp_bandProj hℱ (norm_nonneg U) (sepWField e he1 he2 hesum hℱ U)
      (sepWField_skew e he1 he2 hesum hℱ U) (sepWField_bd e he1 he2 hesum hℱ U)
      (sepWField_sot e he1 he2 hesum hℱ U) B hB f₀).2]
    exact blockMulOp_coeFn hB (norm_nonneg U) (sepWField e he1 he2 hesum hℱ U B)
      (sepWField_bd e he1 he2 hesum hℱ U B) (sepWField_sot e he1 he2 hesum hℱ U B) f₀
  have hM_eq_MField : ∀ᵐ t ∂(μ.restrict B.1), ∀ i j : Fin n,
      inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) (M t (EuclideanSpace.basisFun (Fin n) ℝ j)) =
        inner ℝ (e i.1) (sepMField e he1 he2 hesum hℱ U B t (e j.1)) := by
    have h1 : ∀ᵐ t ∂(μ.restrict B.1), ∀ i j : Fin n,
        inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) (M t (EuclideanSpace.basisFun (Fin n) ℝ j)) =
          sepMGlobal e hℱ U B i.1 j.1 t :=
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
        hMij i j (sepMGlobal e hℱ U B i.1 j.1) (sepMGlobal_meas e hℱ U B i.1 j.1)
          (norm_nonneg (scalarMatrixEntry (μ := μ) (hℱ.1.1 B.1 B.2).1 U (e i.1) (e j.1)))
          (sepMGlobal_bd e hℱ U B i.1 j.1)
          (fun φ ε hε => by
            obtain ⟨π₀, hπ₀⟩ := sepMGlobal_lim e hℱ U B i.1 j.1 φ ε hε
            exact ⟨π₀, fun π href => by
              rw [scalarMatrixEntry_sepCompOp e he1 he2 hℱ n U B i j]
              exact hπ₀ π href⟩)
    filter_upwards [h1, sepMField_inner_ae e he1 he2 hesum hℱ U B] with t ha hb i j
    rw [ha i j, hb i.1 j.1]
  have hskew_eq : ∀ᵐ t ∂(μ.restrict B.1),
      finProj e he1 he2 n (sepWField e he1 he2 hesum hℱ U B t u₀) = skewPart (M t) vn := by
    filter_upwards [hM_eq_MField] with t ht
    ext i
    have hleft : (finProj e he1 he2 n (sepWField e he1 he2 hesum hℱ U B t u₀)) i =
        (1 / 2 : ℝ) * ∑ j : Fin n, (inner ℝ (e i.1) (sepMField e he1 he2 hesum hℱ U B t (e j.1)) -
          inner ℝ (e j.1) (sepMField e he1 he2 hesum hℱ U B t (e i.1))) * vn j := by
      change inner ℝ (e i.1) (skewPart (sepMField e he1 he2 hesum hℱ U B t) u₀) = _
      rw [← hvn_emb]
      change inner ℝ (e i.1)
        (skewPart (sepMField e he1 he2 hesum hℱ U B t) (∑ j : Fin n, vn j • e j.1)) = _
      rw [map_sum, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, inner_smul_right]
      simp only [skewPart, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        inner_smul_right, inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
      rw [real_inner_comm (e j.1) (sepMField e he1 he2 hesum hℱ U B t (e i.1))]
      ring
    have hright : (skewPart (M t) vn) i =
        (1 / 2 : ℝ) * ∑ j : Fin n, (inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
          (M t (EuclideanSpace.basisFun (Fin n) ℝ j)) -
          inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ j)
          (M t (EuclideanSpace.basisFun (Fin n) ℝ i))) * vn j := by
      rw [← EuclideanSpace.basisFun_inner (Fin n) ℝ (skewPart (M t) vn) i]
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr vn]
      rw [map_sum, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, inner_smul_right, EuclideanSpace.basisFun_repr]
      simp only [skewPart, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        inner_smul_right, inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
      rw [real_inner_comm (EuclideanSpace.basisFun (Fin n) ℝ j)
        (M t (EuclideanSpace.basisFun (Fin n) ℝ i))]
      ring
    rw [hleft, hright]
    congr 1; refine Finset.sum_congr rfl fun j _ => by rw [ht i j, ht j i]
  have hskew_eq' := (MeasureTheory.ae_restrict_iff' hB).mp hskew_eq
  rw [MeasureTheory.Lp.ext_iff]
  filter_upwards [bandProj_coeFn B.1 hB g₁,
    (finProj e he1 he2 n).coeFn_compLpL (sepPfun e he1 he2 hesum hℱ U f₀),
    bandProj_coeFn B.1 hB (sepPfun e he1 he2 hesum hℱ U f₀), hloc_ae,
    hPact fn, hskew_eq',
    MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hμs.ne) (c := u₀),
    MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hμs.ne) (c := vn)] with
    t hb1 hpr hbp hlocf hact hsk hu0 hvn
  rw [hb1, hact]
  by_cases htB : t ∈ B.1
  · rw [Set.indicator_of_mem htB, Set.indicator_of_mem htB]
    dsimp only [g₁]
    rw [hpr]
    have hPft : sepPfun e he1 he2 hesum hℱ U f₀ t = sepWField e he1 he2 hesum hℱ U B t (f₀ t) := by
      have h1 := hbp.symm.trans hlocf
      rwa [Set.indicator_of_mem htB, Set.indicator_of_mem htB] at h1
    rw [hPft, hu0, hvn]
    by_cases hts : t ∈ s
    · rw [Set.indicator_of_mem hts, Set.indicator_of_mem hts]
      exact hsk htB
    · rw [Set.indicator_of_notMem hts, Set.indicator_of_notMem hts, map_zero, map_zero, map_zero]
  · rw [Set.indicator_of_notMem htB, Set.indicator_of_notMem htB]

private theorem sepPfun_residual_fin (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0)
    (hesum : ∀ x : H, HasSum (fun n => (inner ℝ (e n) x) • e n) x)
    (heparseval : ∀ x : H, HasSum (fun n => (inner ℝ (e n) x) ^ 2) (‖x‖ ^ 2))
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H))
    {s : Set Ω} (hs : MeasurableSet s) (hμs : μ s < ∞)
    (n₀ : ℕ) (v₀ : EuclideanSpace ℝ (Fin n₀)) :
    ‖(U - sepPfun e he1 he2 hesum hℱ U)
        (MeasureTheory.indicatorConstLp 1 hs hμs.ne (finEmbed e he1 he2 n₀ v₀))‖ ≤
      Real.sqrt (343 / 243) * numericalRadius U *
        ‖MeasureTheory.indicatorConstLp 1 hs hμs.ne (finEmbed e he1 he2 n₀ v₀)‖ := by
  let u₀ : H := finEmbed e he1 he2 n₀ v₀
  let f₀ : Ω →₁[μ] H := MeasureTheory.indicatorConstLp 1 hs hμs.ne u₀
  let g : Ω →₁[μ] H := (U - sepPfun e he1 he2 hesum hℱ U) f₀
  have hn_le : ∀ n : ℕ, max n₀ 2 ≤ n →
      ‖(finProj e he1 he2 n).compLpL 1 μ g‖ ≤
        Real.sqrt (343 / 243) * numericalRadius U * ‖f₀‖ := by
    intro n hn
    have hn2 : 2 ≤ n := (le_max_right n₀ 2).trans hn
    have hn0 : n₀ ≤ n := (le_max_left n₀ 2).trans hn
    let vn : EuclideanSpace ℝ (Fin n) := finProj e he1 he2 n u₀
    have hvn_emb : finEmbed e he1 he2 n vn = u₀ := by
      change ∑ i : Fin n, inner ℝ (e i.1) (∑ j : Fin n₀, v₀ j • e j.1) • e i.1 =
        ∑ j : Fin n₀, v₀ j • e j.1
      have hcoef : ∀ i : Fin n, inner ℝ (e i.1) (∑ j : Fin n₀, v₀ j • e j.1) =
          if hi : i.1 < n₀ then v₀ ⟨i.1, hi⟩ else 0 := fun i => by
        rw [inner_sum]
        by_cases hi : i.1 < n₀
        · rw [dif_pos hi, Finset.sum_eq_single ⟨i.1, hi⟩]
          · rw [inner_smul_right, real_inner_self_eq_norm_sq, he1 i.1, one_pow, mul_one]
          · intro j _ hji; rw [inner_smul_right, he2 i.1 j.1 (fun h => hji (Fin.ext h.symm)), mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [dif_neg hi]
          exact Finset.sum_eq_zero fun j _ => by
            rw [inner_smul_right, he2 i.1 j.1 (fun h => hi (h ▸ j.2)), mul_zero]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans
        (fin_sum_extend hn0 (fun j => v₀ j • e j.1))
      rw [hcoef i]
      by_cases hi : i.1 < n₀ <;> simp [hi]
    let fn : Ω →₁[μ] EuclideanSpace ℝ (Fin n) := MeasureTheory.indicatorConstLp 1 hs hμs.ne vn
    have hfn_emb : (finEmbed e he1 he2 n).compLpL 1 μ fn = f₀ := by
      rw [MeasureTheory.Lp.ext_iff]
      filter_upwards [(finEmbed e he1 he2 n).coeFn_compLpL fn,
        MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hμs.ne) (c := vn),
        MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hμs.ne) (c := u₀)] with
        t h1 h2 h3
      rw [h1, h2, h3]
      by_cases ht : t ∈ s <;> simp [ht, hvn_emb]
    have hP_comm' := sepPfun_comm_finProj e he1 he2 hesum hℱ U hs hμs hn2 u₀ vn hvn_emb
    have hproj_g : (finProj e he1 he2 n).compLpL 1 μ g =
        (sepCompOp e he1 he2 n U - sepFinProjOp hℱ n hn2 (sepCompOp e he1 he2 n U)) fn := by
      dsimp only [g, sepCompOp]
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, map_sub,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hfn_emb]
      exact congrArg (((finProj e he1 he2 n).compLpL 1 μ (U f₀)) - ·) hP_comm'
    have hfn_norm : ‖fn‖ = ‖f₀‖ := by
      rw [← hfn_emb, MeasureTheory.L1.norm_eq_integral_norm, MeasureTheory.L1.norm_eq_integral_norm]
      exact (MeasureTheory.integral_congr_ae <|
        ((finEmbed e he1 he2 n).coeFn_compLpL fn).mono fun t ht => by
          rw [ht, finEmbed_norm]).symm
    rw [hproj_g]
    calc ‖(sepCompOp e he1 he2 n U - sepFinProjOp hℱ n hn2 (sepCompOp e he1 he2 n U)) fn‖
        ≤ ‖sepCompOp e he1 he2 n U - sepFinProjOp hℱ n hn2 (sepCompOp e he1 he2 n U)‖ * ‖fn‖ :=
          (sepCompOp e he1 he2 n U - sepFinProjOp hℱ n hn2 (sepCompOp e he1 he2 n U)).le_opNorm fn
      _ ≤ (Real.sqrt (343 / 243) * numericalRadius (sepCompOp e he1 he2 n U)) * ‖f₀‖ := by
          rw [hfn_norm]
          exact mul_le_mul_of_nonneg_right
            (sepFinProjOp_res hℱ n hn2 (sepCompOp e he1 he2 n U)) (norm_nonneg f₀)
      _ ≤ Real.sqrt (343 / 243) * numericalRadius U * ‖f₀‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sepCompOp_numericalRadius_le e he1 he2 n U)
              (Real.sqrt_nonneg _))
            (norm_nonneg f₀)
  have hlim_pt : ∀ᵐ t ∂μ, Filter.Tendsto (fun n : ℕ => ‖finProj e he1 he2 n (g t)‖)
      Filter.atTop (nhds ‖g t‖) :=
    Filter.Eventually.of_forall fun t => by
      have h1 : Filter.Tendsto
          (fun n : ℕ => Real.sqrt (∑ i ∈ Finset.range n, (inner ℝ (e i) (g t)) ^ 2))
          Filter.atTop (nhds (Real.sqrt (‖g t‖ ^ 2))) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp (heparseval (g t)).tendsto_sum_nat
      rw [Real.sqrt_sq (norm_nonneg _)] at h1
      refine h1.congr fun n => ?_
      rw [← Real.sqrt_sq (norm_nonneg (finProj e he1 he2 n (g t))), EuclideanSpace.norm_sq_eq]
      congr 1
      refine (Fin.sum_univ_eq_sum_range (fun i => (inner ℝ (e i) (g t)) ^ 2) n).symm.trans
        (Finset.sum_congr rfl fun i _ => ?_)
      change (inner ℝ (e i.1) (g t)) ^ 2 = ‖inner ℝ (e i.1) (g t)‖ ^ 2
      rw [Real.norm_eq_abs, sq_abs]
  have htend := MeasureTheory.tendsto_integral_of_dominated_convergence (μ := μ)
    (fun t => ‖g t‖)
    (fun n => ((finProj e he1 he2 n).continuous.comp_aestronglyMeasurable
      (MeasureTheory.Lp.aestronglyMeasurable g)).norm)
    (MeasureTheory.L1.integrable_coeFn g).norm
    (fun n => Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact ((finProj e he1 he2 n).le_opNorm (g t)).trans
        ((mul_le_mul_of_nonneg_right (finProj_norm_le e he1 he2 n) (norm_nonneg (g t))).trans
          (one_mul _).le))
    hlim_pt
  have htend' : Filter.Tendsto (fun n : ℕ => ‖(finProj e he1 he2 n).compLpL 1 μ g‖)
      Filter.atTop (nhds ‖g‖) := by
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    refine htend.congr fun n => ?_
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    exact (MeasureTheory.integral_congr_ae <|
      ((finProj e he1 he2 n).coeFn_compLpL g).mono fun t ht => by rw [ht]).symm
  exact le_of_tendsto htend' (Filter.eventually_atTop.mpr ⟨max n₀ 2, hn_le⟩)

private theorem sepPfun_residual (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0)
    (hesum : ∀ x : H, HasSum (fun n => (inner ℝ (e n) x) • e n) x)
    (heparseval : ∀ x : H, HasSum (fun n => (inner ℝ (e n) x) ^ 2) (‖x‖ ^ 2))
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) :
    ‖U - sepPfun e he1 he2 hesum hℱ U‖ ≤ Real.sqrt (343 / 243) * numericalRadius U := by
  refine l1_opNorm_le_of_indicatorConst (U - sepPfun e he1 he2 hesum hℱ U)
    (mul_nonneg (Real.sqrt_nonneg _) (numericalRadius_nonneg U)) fun c s hs hμs => ?_
  have hc_lim : Filter.Tendsto (fun k : ℕ => finEmbed e he1 he2 k (finProj e he1 he2 k c))
      Filter.atTop (nhds c) := by
    refine (hesum c).tendsto_sum_nat.congr fun k => ?_
    change ∑ i ∈ Finset.range k, inner ℝ (e i) c • e i = ∑ i : Fin k, inner ℝ (e i.1) c • e i.1
    exact (Fin.sum_univ_eq_sum_range (fun i => inner ℝ (e i) c • e i) k).symm
  have hind_lim : Filter.Tendsto
      (fun k : ℕ => MeasureTheory.indicatorConstLp (μ := μ) 1 hs hμs.ne
        (finEmbed e he1 he2 k (finProj e he1 he2 k c)))
      Filter.atTop (nhds (MeasureTheory.indicatorConstLp (μ := μ) 1 hs hμs.ne c)) := by
    rw [Metric.tendsto_atTop] at hc_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc_lim (ε / (μ.real s + 1)) (div_pos hε (by positivity))
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm, MeasureTheory.indicatorConstLp_sub,
      MeasureTheory.norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
    have h1 : ‖finEmbed e he1 he2 k (finProj e he1 he2 k c) - c‖ < ε / (μ.real s + 1) := by
      simpa [dist_eq_norm] using hN k hk
    simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
    calc ‖finEmbed e he1 he2 k (finProj e he1 he2 k c) - c‖ * μ.real s
        = μ.real s * ‖finEmbed e he1 he2 k (finProj e he1 he2 k c) - c‖ := mul_comm _ _
      _ ≤ (μ.real s + 1) * ‖finEmbed e he1 he2 k (finProj e he1 he2 k c) - c‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (μ.real s + 1) * (ε / (μ.real s + 1)) := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact le_of_tendsto_of_tendsto
    (((U - sepPfun e he1 he2 hesum hℱ U).continuous.norm.continuousAt.tendsto).comp hind_lim)
    (((continuous_const.mul continuous_norm : Continuous (fun x : Ω →₁[μ] H =>
      Real.sqrt (343 / 243) * numericalRadius U * ‖x‖)).continuousAt.tendsto).comp hind_lim)
    (Filter.Eventually.of_forall fun k =>
      sepPfun_residual_fin e he1 he2 hesum heparseval hℱ U hs hμs k (finProj e he1 he2 k c))

private theorem sepMGlobal_add_ae (e : ℕ → H) {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U₁ U₂ : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (i j : ℕ) :
    sepMGlobal e hℱ (U₁ + U₂) B i j =ᵐ[μ.restrict B.1]
      fun t => sepMGlobal e hℱ U₁ B i j t + sepMGlobal e hℱ U₂ B i j t := by
  have hB : MeasurableSet B.1 := (hℱ.1.1 B.1 B.2).1
  letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
  have hm_sum : Measurable (fun t => sepMGlobal e hℱ U₁ B i j t + sepMGlobal e hℱ U₂ B i j t) :=
    (sepMGlobal_meas e hℱ U₁ B i j).add (sepMGlobal_meas e hℱ U₂ B i j)
  have hC1 : 0 ≤ ‖scalarMatrixEntry (μ := μ) hB U₁ (e i) (e j)‖ :=
    norm_nonneg (scalarMatrixEntry (μ := μ) hB U₁ (e i) (e j))
  have hC2 : 0 ≤ ‖scalarMatrixEntry (μ := μ) hB U₂ (e i) (e j)‖ :=
    norm_nonneg (scalarMatrixEntry (μ := μ) hB U₂ (e i) (e j))
  have hC12 : 0 ≤ ‖scalarMatrixEntry (μ := μ) hB (U₁ + U₂) (e i) (e j)‖ :=
    norm_nonneg (scalarMatrixEntry (μ := μ) hB (U₁ + U₂) (e i) (e j))
  have hC_sum : 0 ≤ ‖scalarMatrixEntry (μ := μ) hB U₁ (e i) (e j)‖ +
      ‖scalarMatrixEntry (μ := μ) hB U₂ (e i) (e j)‖ := add_nonneg hC1 hC2
  have hbd_sum : ∀ t, |sepMGlobal e hℱ U₁ B i j t + sepMGlobal e hℱ U₂ B i j t| ≤
      ‖scalarMatrixEntry (μ := μ) hB U₁ (e i) (e j)‖ +
        ‖scalarMatrixEntry (μ := μ) hB U₂ (e i) (e j)‖ := fun t =>
    (abs_add_le _ _).trans
      (add_le_add (sepMGlobal_bd e hℱ U₁ B i j t) (sepMGlobal_bd e hℱ U₂ B i j t))
  refine l1_partition_limit_ae_eq (T := scalarMatrixEntry (μ := μ) hB (U₁ + U₂) (e i) (e j))
    (sepMGlobal_meas e hℱ (U₁ + U₂) B i j) hm_sum hC12 hC_sum
    (sepMGlobal_bd e hℱ (U₁ + U₂) B i j) hbd_sum (sepMGlobal_lim e hℱ (U₁ + U₂) B i j) ?_
  intro φ ε hε
  obtain ⟨π₁, hπ₁⟩ := sepMGlobal_lim e hℱ U₁ B i j φ (ε / 2) (half_pos hε)
  obtain ⟨π₂, hπ₂⟩ := sepMGlobal_lim e hℱ U₂ B i j φ (ε / 2) (half_pos hε)
  refine ⟨π₁.refine π₂, fun π href => ?_⟩
  let M1 := scalarMulL1 (μ := μ.restrict B.1) (sepMGlobal e hℱ U₁ B i j)
    (sepMGlobal_meas e hℱ U₁ B i j) hC1 (sepMGlobal_bd e hℱ U₁ B i j)
  let M2 := scalarMulL1 (μ := μ.restrict B.1) (sepMGlobal e hℱ U₂ B i j)
    (sepMGlobal_meas e hℱ U₂ B i j) hC2 (sepMGlobal_bd e hℱ U₂ B i j)
  have hsplit : partComp π (scalarMatrixEntry (μ := μ) hB (U₁ + U₂) (e i) (e j)) φ -
      scalarMulL1 (fun t => sepMGlobal e hℱ U₁ B i j t + sepMGlobal e hℱ U₂ B i j t)
        hm_sum hC_sum hbd_sum φ =
      (partComp π (scalarMatrixEntry (μ := μ) hB U₁ (e i) (e j)) φ - M1 φ) +
      (partComp π (scalarMatrixEntry (μ := μ) hB U₂ (e i) (e j)) φ - M2 φ) := by
    rw [scalarMatrixEntry_add, partComp_add]
    have hms : scalarMulL1 (fun t => sepMGlobal e hℱ U₁ B i j t + sepMGlobal e hℱ U₂ B i j t)
        hm_sum hC_sum hbd_sum φ = M1 φ + M2 φ := by
      rw [MeasureTheory.Lp.ext_iff]
      filter_upwards [scalarMulL1_coeFn _ hm_sum hC_sum hbd_sum φ,
        MeasureTheory.Lp.coeFn_add (M1 φ) (M2 φ),
        scalarMulL1_coeFn _ (sepMGlobal_meas e hℱ U₁ B i j) hC1 (sepMGlobal_bd e hℱ U₁ B i j) φ,
        scalarMulL1_coeFn _ (sepMGlobal_meas e hℱ U₂ B i j) hC2 (sepMGlobal_bd e hℱ U₂ B i j) φ] with
        t ha hb hc hd
      rw [ha, hb, Pi.add_apply]
      dsimp only [M1, M2]
      rw [hc, hd]; ring
    rw [hms, ContinuousLinearMap.add_apply]; abel
  rw [hsplit]
  have hb1 : ‖partComp π (scalarMatrixEntry (μ := μ) hB U₁ (e i) (e j)) φ - M1 φ‖ < ε / 2 :=
    hπ₁ π (FinMeasPartition.refines_trans (π₁.refine_left π₂) href)
  have hb2 : ‖partComp π (scalarMatrixEntry (μ := μ) hB U₂ (e i) (e j)) φ - M2 φ‖ < ε / 2 :=
    hπ₂ π (FinMeasPartition.refines_trans (π₁.refine_right π₂) href)
  exact (norm_add_le _ _).trans_lt (by linarith)

private theorem sepWField_add_ae (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0)
    (hesum : ∀ x : H, HasSum (fun n => (inner ℝ (e n) x) • e n) x)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U₁ U₂ : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) :
    ∀ᵐ t ∂(μ.restrict B.1),
      sepWField e he1 he2 hesum hℱ (U₁ + U₂) B t =
        sepWField e he1 he2 hesum hℱ U₁ B t + sepWField e he1 he2 hesum hℱ U₂ B t := by
  have hall : ∀ᵐ t ∂(μ.restrict B.1), ∀ i j : ℕ,
      sepMGlobal e hℱ (U₁ + U₂) B i j t =
        sepMGlobal e hℱ U₁ B i j t + sepMGlobal e hℱ U₂ B i j t :=
    MeasureTheory.ae_all_iff.mpr fun i => MeasureTheory.ae_all_iff.mpr fun j =>
      sepMGlobal_add_ae e hℱ U₁ U₂ B i j
  filter_upwards [hall, sepMField_inner_ae e he1 he2 hesum hℱ (U₁ + U₂) B,
    sepMField_inner_ae e he1 he2 hesum hℱ U₁ B,
    sepMField_inner_ae e he1 he2 hesum hℱ U₂ B] with t ht hm12 hm1 hm2
  have hMsum : sepMField e he1 he2 hesum hℱ (U₁ + U₂) B t =
      sepMField e he1 he2 hesum hℱ U₁ B t + sepMField e he1 he2 hesum hℱ U₂ B t := by
    refine ContinuousLinearMap.ext fun u => ?_
    have hcoord : ∀ i : ℕ, inner ℝ (e i) (sepMField e he1 he2 hesum hℱ (U₁ + U₂) B t u) =
        inner ℝ (e i) ((sepMField e he1 he2 hesum hℱ U₁ B t +
          sepMField e he1 he2 hesum hℱ U₂ B t) u) := fun i => by
      have hsu := (hesum u).tendsto_sum_nat
      have hl : Filter.Tendsto (fun N : ℕ => inner ℝ (e i)
          (sepMField e he1 he2 hesum hℱ (U₁ + U₂) B t
            (∑ j ∈ Finset.range N, inner ℝ (e j) u • e j)))
          Filter.atTop (nhds (inner ℝ (e i) (sepMField e he1 he2 hesum hℱ (U₁ + U₂) B t u))) := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
          InnerProductSpace.toDual_apply_apply] using
          (((InnerProductSpace.toDual ℝ H (e i)).comp
            (sepMField e he1 he2 hesum hℱ (U₁ + U₂) B t)).continuous.continuousAt.tendsto).comp hsu
      have hr : Filter.Tendsto (fun N : ℕ => inner ℝ (e i)
          ((sepMField e he1 he2 hesum hℱ U₁ B t + sepMField e he1 he2 hesum hℱ U₂ B t)
            (∑ j ∈ Finset.range N, inner ℝ (e j) u • e j)))
          Filter.atTop (nhds (inner ℝ (e i) ((sepMField e he1 he2 hesum hℱ U₁ B t +
            sepMField e he1 he2 hesum hℱ U₂ B t) u))) := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
          InnerProductSpace.toDual_apply_apply] using
          (((InnerProductSpace.toDual ℝ H (e i)).comp
            (sepMField e he1 he2 hesum hℱ U₁ B t +
              sepMField e he1 he2 hesum hℱ U₂ B t)).continuous.continuousAt.tendsto).comp hsu
      refine tendsto_nhds_unique hl (hr.congr fun N => ?_)
      rw [map_sum, inner_sum, map_sum, inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, inner_smul_right, map_smul, inner_smul_right, ContinuousLinearMap.add_apply,
        inner_add_right, hm12 i j, hm1 i j, hm2 i j, ht i j]
    exact tendsto_nhds_unique (hesum (sepMField e he1 he2 hesum hℱ (U₁ + U₂) B t u)).tendsto_sum_nat
      ((hesum ((sepMField e he1 he2 hesum hℱ U₁ B t +
        sepMField e he1 he2 hesum hℱ U₂ B t) u)).tendsto_sum_nat.congr fun N =>
        Finset.sum_congr rfl fun i _ => by rw [← hcoord i])
  dsimp only [sepWField]; rw [hMsum]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [skewPart, map_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply]
  module

private theorem sepPfun_add (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0)
    (hesum : ∀ x : H, HasSum (fun n => (inner ℝ (e n) x) • e n) x)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (U₁ U₂ : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) :
    sepPfun e he1 he2 hesum hℱ (U₁ + U₂) =
      sepPfun e he1 he2 hesum hℱ U₁ + sepPfun e he1 he2 hesum hℱ U₂ := by
  refine ContinuousLinearMap.ext fun f => ?_
  have hhas := essDisj_hasSum hℱ f
  have hlhs := hhas.1.map (sepPfun e he1 he2 hesum hℱ (U₁ + U₂))
    (sepPfun e he1 he2 hesum hℱ (U₁ + U₂)).continuous
  have hrhs := hhas.1.map (sepPfun e he1 he2 hesum hℱ U₁ + sepPfun e he1 he2 hesum hℱ U₂)
    (sepPfun e he1 he2 hesum hℱ U₁ + sepPfun e he1 he2 hesum hℱ U₂).continuous
  rw [← hlhs.tsum_eq, ← hrhs.tsum_eq]
  refine tsum_congr fun B => ?_
  have hB : MeasurableSet B.1 := (hℱ.1.1 B.1 B.2).1
  have hW_ae' := (MeasureTheory.ae_restrict_iff' hB).mp
    (sepWField_add_ae e he1 he2 hesum hℱ U₁ U₂ B)
  have h12 := (localSkewOp_bandProj hℱ (norm_nonneg (U₁ + U₂))
    (sepWField e he1 he2 hesum hℱ (U₁ + U₂)) (sepWField_skew e he1 he2 hesum hℱ (U₁ + U₂))
    (sepWField_bd e he1 he2 hesum hℱ (U₁ + U₂)) (sepWField_sot e he1 he2 hesum hℱ (U₁ + U₂))
    B hB f).1
  have h1 := (localSkewOp_bandProj hℱ (norm_nonneg U₁)
    (sepWField e he1 he2 hesum hℱ U₁) (sepWField_skew e he1 he2 hesum hℱ U₁)
    (sepWField_bd e he1 he2 hesum hℱ U₁) (sepWField_sot e he1 he2 hesum hℱ U₁) B hB f).1
  have h2 := (localSkewOp_bandProj hℱ (norm_nonneg U₂)
    (sepWField e he1 he2 hesum hℱ U₂) (sepWField_skew e he1 he2 hesum hℱ U₂)
    (sepWField_bd e he1 he2 hesum hℱ U₂) (sepWField_sot e he1 he2 hesum hℱ U₂) B hB f).1
  simp only [Function.comp_apply, ContinuousLinearMap.add_apply]
  dsimp only [sepPfun]
  rw [h12, h1, h2, MeasureTheory.Lp.ext_iff]
  filter_upwards [blockMulOp_coeFn hB (norm_nonneg (U₁ + U₂))
      (sepWField e he1 he2 hesum hℱ (U₁ + U₂) B) (sepWField_bd e he1 he2 hesum hℱ (U₁ + U₂) B)
      (sepWField_sot e he1 he2 hesum hℱ (U₁ + U₂) B) f,
    MeasureTheory.Lp.coeFn_add
      (blockMulOp (μ := μ) hB (norm_nonneg U₁) (sepWField e he1 he2 hesum hℱ U₁ B)
        (sepWField_bd e he1 he2 hesum hℱ U₁ B) (sepWField_sot e he1 he2 hesum hℱ U₁ B) f)
      (blockMulOp (μ := μ) hB (norm_nonneg U₂) (sepWField e he1 he2 hesum hℱ U₂ B)
        (sepWField_bd e he1 he2 hesum hℱ U₂ B) (sepWField_sot e he1 he2 hesum hℱ U₂ B) f),
    blockMulOp_coeFn hB (norm_nonneg U₁) (sepWField e he1 he2 hesum hℱ U₁ B)
      (sepWField_bd e he1 he2 hesum hℱ U₁ B) (sepWField_sot e he1 he2 hesum hℱ U₁ B) f,
    blockMulOp_coeFn hB (norm_nonneg U₂) (sepWField e he1 he2 hesum hℱ U₂ B)
      (sepWField_bd e he1 he2 hesum hℱ U₂ B) (sepWField_sot e he1 he2 hesum hℱ U₂ B) f,
    hW_ae'] with t ha hadd hb hc hw
  rw [ha, hadd, Pi.add_apply, hb, hc]
  by_cases ht : t ∈ B.1
  · simp only [Set.indicator_of_mem ht, hw ht, ContinuousLinearMap.add_apply]
  · simp [ht]

private theorem sepMGlobal_smul_ae (e : ℕ → H) {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (r : ℝ) (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) (i j : ℕ) :
    sepMGlobal e hℱ (r • U) B i j =ᵐ[μ.restrict B.1]
      fun t => r * sepMGlobal e hℱ U B i j t := by
  have hB : MeasurableSet B.1 := (hℱ.1.1 B.1 B.2).1
  letI : MeasureTheory.IsFiniteMeasure (μ.restrict B.1) :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (hℱ.1.1 B.1 B.2).2.2.ne
  have hm_sc : Measurable (fun t => r * sepMGlobal e hℱ U B i j t) :=
    measurable_const.mul (sepMGlobal_meas e hℱ U B i j)
  have hC1 : 0 ≤ ‖scalarMatrixEntry (μ := μ) hB U (e i) (e j)‖ :=
    norm_nonneg (scalarMatrixEntry (μ := μ) hB U (e i) (e j))
  have hCr : 0 ≤ ‖scalarMatrixEntry (μ := μ) hB (r • U) (e i) (e j)‖ :=
    norm_nonneg (scalarMatrixEntry (μ := μ) hB (r • U) (e i) (e j))
  have hC_sc : 0 ≤ |r| * ‖scalarMatrixEntry (μ := μ) hB U (e i) (e j)‖ :=
    mul_nonneg (abs_nonneg r) hC1
  have hbd_sc : ∀ t, |r * sepMGlobal e hℱ U B i j t| ≤
      |r| * ‖scalarMatrixEntry (μ := μ) hB U (e i) (e j)‖ := fun t => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (sepMGlobal_bd e hℱ U B i j t) (abs_nonneg r)
  refine l1_partition_limit_ae_eq (T := scalarMatrixEntry (μ := μ) hB (r • U) (e i) (e j))
    (sepMGlobal_meas e hℱ (r • U) B i j) hm_sc hCr hC_sc
    (sepMGlobal_bd e hℱ (r • U) B i j) hbd_sc (sepMGlobal_lim e hℱ (r • U) B i j) ?_
  intro φ ε hε
  obtain ⟨π₀, hπ₀⟩ := sepMGlobal_lim e hℱ U B i j φ (ε / (|r| + 1)) (div_pos hε (by positivity))
  refine ⟨π₀, fun π href => ?_⟩
  let M1 := scalarMulL1 (μ := μ.restrict B.1) (sepMGlobal e hℱ U B i j)
    (sepMGlobal_meas e hℱ U B i j) hC1 (sepMGlobal_bd e hℱ U B i j)
  have hsplit : partComp π (scalarMatrixEntry (μ := μ) hB (r • U) (e i) (e j)) φ -
      scalarMulL1 (fun t => r * sepMGlobal e hℱ U B i j t) hm_sc hC_sc hbd_sc φ =
      r • (partComp π (scalarMatrixEntry (μ := μ) hB U (e i) (e j)) φ - M1 φ) := by
    rw [scalarMatrixEntry_smul, partComp_smul, ContinuousLinearMap.smul_apply, smul_sub]
    congr 1
    rw [MeasureTheory.Lp.ext_iff]
    filter_upwards [scalarMulL1_coeFn _ hm_sc hC_sc hbd_sc φ,
      MeasureTheory.Lp.coeFn_smul r (M1 φ),
      scalarMulL1_coeFn _ (sepMGlobal_meas e hℱ U B i j) hC1 (sepMGlobal_bd e hℱ U B i j) φ] with
      t ha hb hc
    rw [ha, hb, Pi.smul_apply, smul_eq_mul]
    dsimp only [M1]
    rw [hc]; ring
  rw [hsplit, norm_smul, Real.norm_eq_abs]
  have hb1 : ‖partComp π (scalarMatrixEntry (μ := μ) hB U (e i) (e j)) φ - M1 φ‖ <
      ε / (|r| + 1) := hπ₀ π href
  calc |r| * ‖partComp π (scalarMatrixEntry (μ := μ) hB U (e i) (e j)) φ - M1 φ‖
      ≤ (|r| + 1) * ‖partComp π (scalarMatrixEntry (μ := μ) hB U (e i) (e j)) φ - M1 φ‖ :=
        mul_le_mul_of_nonneg_right (by linarith)
          (norm_nonneg (partComp π (scalarMatrixEntry (μ := μ) hB U (e i) (e j)) φ - M1 φ))
    _ < (|r| + 1) * (ε / (|r| + 1)) := mul_lt_mul_of_pos_left hb1 (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private theorem sepWField_smul_ae (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0)
    (hesum : ∀ x : H, HasSum (fun n => (inner ℝ (e n) x) • e n) x)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (r : ℝ) (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) (B : ℱ) :
    ∀ᵐ t ∂(μ.restrict B.1),
      sepWField e he1 he2 hesum hℱ (r • U) B t = r • sepWField e he1 he2 hesum hℱ U B t := by
  have hall : ∀ᵐ t ∂(μ.restrict B.1), ∀ i j : ℕ,
      sepMGlobal e hℱ (r • U) B i j t = r * sepMGlobal e hℱ U B i j t :=
    MeasureTheory.ae_all_iff.mpr fun i => MeasureTheory.ae_all_iff.mpr fun j =>
      sepMGlobal_smul_ae e hℱ r U B i j
  filter_upwards [hall, sepMField_inner_ae e he1 he2 hesum hℱ (r • U) B,
    sepMField_inner_ae e he1 he2 hesum hℱ U B] with t ht hmr hm1
  have hMsc : sepMField e he1 he2 hesum hℱ (r • U) B t =
      r • sepMField e he1 he2 hesum hℱ U B t := by
    refine ContinuousLinearMap.ext fun u => ?_
    have hcoord : ∀ i : ℕ, inner ℝ (e i) (sepMField e he1 he2 hesum hℱ (r • U) B t u) =
        inner ℝ (e i) ((r • sepMField e he1 he2 hesum hℱ U B t) u) := fun i => by
      have hsu := (hesum u).tendsto_sum_nat
      have hl : Filter.Tendsto (fun N : ℕ => inner ℝ (e i)
          (sepMField e he1 he2 hesum hℱ (r • U) B t
            (∑ j ∈ Finset.range N, inner ℝ (e j) u • e j)))
          Filter.atTop (nhds (inner ℝ (e i) (sepMField e he1 he2 hesum hℱ (r • U) B t u))) := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
          InnerProductSpace.toDual_apply_apply] using
          (((InnerProductSpace.toDual ℝ H (e i)).comp
            (sepMField e he1 he2 hesum hℱ (r • U) B t)).continuous.continuousAt.tendsto).comp hsu
      have hr' : Filter.Tendsto (fun N : ℕ => inner ℝ (e i)
          ((r • sepMField e he1 he2 hesum hℱ U B t)
            (∑ j ∈ Finset.range N, inner ℝ (e j) u • e j)))
          Filter.atTop (nhds (inner ℝ (e i)
            ((r • sepMField e he1 he2 hesum hℱ U B t) u))) := by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
          InnerProductSpace.toDual_apply_apply] using
          (((InnerProductSpace.toDual ℝ H (e i)).comp
            (r • sepMField e he1 he2 hesum hℱ U B t)).continuous.continuousAt.tendsto).comp hsu
      refine tendsto_nhds_unique hl (hr'.congr fun N => ?_)
      rw [map_sum, inner_sum, map_sum, inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, inner_smul_right, map_smul, inner_smul_right, ContinuousLinearMap.smul_apply,
        inner_smul_right, hmr i j, hm1 i j, ht i j]
    exact tendsto_nhds_unique (hesum (sepMField e he1 he2 hesum hℱ (r • U) B t u)).tendsto_sum_nat
      ((hesum ((r • sepMField e he1 he2 hesum hℱ U B t) u)).tendsto_sum_nat.congr fun N =>
        Finset.sum_congr rfl fun i _ => by rw [← hcoord i])
  dsimp only [sepWField]; rw [hMsc]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [skewPart, map_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply]
  module

private theorem sepPfun_smul (e : ℕ → H) (he1 : ∀ n, ‖e n‖ = 1)
    (he2 : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0)
    (hesum : ∀ x : H, HasSum (fun n => (inner ℝ (e n) x) • e n) x)
    {ℱ : Set (Set Ω)} (hℱ : IsMaxEssDisjFamily μ ℱ)
    (r : ℝ) (U : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) :
    sepPfun e he1 he2 hesum hℱ (r • U) = r • sepPfun e he1 he2 hesum hℱ U := by
  refine ContinuousLinearMap.ext fun f => ?_
  have hhas := essDisj_hasSum hℱ f
  have hlhs := hhas.1.map (sepPfun e he1 he2 hesum hℱ (r • U))
    (sepPfun e he1 he2 hesum hℱ (r • U)).continuous
  have hrhs := hhas.1.map (r • sepPfun e he1 he2 hesum hℱ U)
    (r • sepPfun e he1 he2 hesum hℱ U).continuous
  rw [← hlhs.tsum_eq, ← hrhs.tsum_eq]
  refine tsum_congr fun B => ?_
  have hB : MeasurableSet B.1 := (hℱ.1.1 B.1 B.2).1
  have hW_ae' := (MeasureTheory.ae_restrict_iff' hB).mp
    (sepWField_smul_ae e he1 he2 hesum hℱ r U B)
  have hr := (localSkewOp_bandProj hℱ (norm_nonneg (r • U))
    (sepWField e he1 he2 hesum hℱ (r • U)) (sepWField_skew e he1 he2 hesum hℱ (r • U))
    (sepWField_bd e he1 he2 hesum hℱ (r • U)) (sepWField_sot e he1 he2 hesum hℱ (r • U))
    B hB f).1
  have h1 := (localSkewOp_bandProj hℱ (norm_nonneg U)
    (sepWField e he1 he2 hesum hℱ U) (sepWField_skew e he1 he2 hesum hℱ U)
    (sepWField_bd e he1 he2 hesum hℱ U) (sepWField_sot e he1 he2 hesum hℱ U) B hB f).1
  simp only [Function.comp_apply, ContinuousLinearMap.smul_apply]
  dsimp only [sepPfun]
  rw [hr, h1, MeasureTheory.Lp.ext_iff]
  filter_upwards [blockMulOp_coeFn hB (norm_nonneg (r • U))
      (sepWField e he1 he2 hesum hℱ (r • U) B) (sepWField_bd e he1 he2 hesum hℱ (r • U) B)
      (sepWField_sot e he1 he2 hesum hℱ (r • U) B) f,
    MeasureTheory.Lp.coeFn_smul r
      (blockMulOp (μ := μ) hB (norm_nonneg U) (sepWField e he1 he2 hesum hℱ U B)
        (sepWField_bd e he1 he2 hesum hℱ U B) (sepWField_sot e he1 he2 hesum hℱ U B) f),
    blockMulOp_coeFn hB (norm_nonneg U) (sepWField e he1 he2 hesum hℱ U B)
      (sepWField_bd e he1 he2 hesum hℱ U B) (sepWField_sot e he1 he2 hesum hℱ U B) f,
    hW_ae'] with t ha hsm hb hw
  rw [ha, hsm, Pi.smul_apply, hb]
  by_cases ht : t ∈ B.1
  · simp only [Set.indicator_of_mem ht, hw ht, ContinuousLinearMap.smul_apply]
  · simp [ht]

end SepProjCore

end SeparableL1Projection

/-- Theorem 4.3 Parts 1 & 2 (`CL-04`): for ANY positive measure space `(Ω, Σ, μ)` (NOT assumed
σ-finite) and ANY finite-dimensional or separable infinite-dimensional real Hilbert space `H` with
`2 ≤ Module.rank ℝ H`, there exists a maximal pairwise essentially disjoint family `ℱ` and a
contractive real-linear projection `P : L(L₁(μ, H)) → Z(L₁(μ, H))` onto `IsLocalSkewMultiplier μ ℱ`
satisfying `‖U - P U‖ ≤ √(343/243) * v(U)`. Consequently `Z(L₁(μ, H)) = IsLocalSkewMultiplier μ ℱ`. -/
theorem cl04_L1_projection_and_residual {Ω H : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H) :
    ∃ (ℱ : Set (Set Ω)) (_ : IsMaxEssDisjFamily μ ℱ)
      (P : ((Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) →L[ℝ] ((Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H))),
      (∀ U, ‖P U‖ ≤ ‖U‖) ∧
      (∀ U, IsLocalSkewMultiplier μ ℱ (P U)) ∧
      (∀ U, numericalRadius (P U) = 0) ∧
      (∀ U, P (P U) = P U) ∧
      (∀ U, ‖U - P U‖ ≤ Real.sqrt (343 / 243) * numericalRadius U) ∧
      (∀ S : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H), numericalRadius S = 0 ↔ IsLocalSkewMultiplier μ ℱ S) := by
  classical
  obtain ⟨ℱ, hℱ⟩ := exists_max_essDisjFamily μ
  by_cases hfin : FiniteDimensional ℝ H
  · obtain ⟨P, hPnorm, hPloc, hPv, _, hPres, _⟩ :=
      l1_finDim_projection_on_family hH hℱ (stdOrthonormalBasis ℝ H)
    obtain ⟨hPidem, hchar⟩ := cl04_L1_char_of_proj hℱ P hPloc hPv hPres
    exact ⟨ℱ, hℱ, P, hPnorm, hPloc, hPv, hPidem, hPres, hchar⟩
  · obtain ⟨e, he1, he2, hesum, heparseval⟩ := exists_nat_hilbertBasis hfin
    letI : NormedAddCommGroup ((Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) := inferInstance
    letI : NormedSpace ℝ ((Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) := inferInstance
    let P : ((Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) →L[ℝ] ((Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) :=
      LinearMap.mkContinuous
        { toFun := sepPfun e he1 he2 hesum hℱ
          map_add' := sepPfun_add e he1 he2 hesum hℱ
          map_smul' := fun r U => by
            rw [RingHom.id_apply]; exact sepPfun_smul e he1 he2 hesum hℱ r U }
        1
        (fun U => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
          exact localSkewOp_norm_le hℱ (norm_nonneg U) (sepWField e he1 he2 hesum hℱ U)
            (sepWField_skew e he1 he2 hesum hℱ U) (sepWField_bd e he1 he2 hesum hℱ U)
            (sepWField_sot e he1 he2 hesum hℱ U))
    have hPnorm : ∀ U, ‖P U‖ ≤ ‖U‖ := fun U => by
      change ‖sepPfun e he1 he2 hesum hℱ U‖ ≤ ‖U‖
      exact localSkewOp_norm_le hℱ (norm_nonneg U) (sepWField e he1 he2 hesum hℱ U)
        (sepWField_skew e he1 he2 hesum hℱ U) (sepWField_bd e he1 he2 hesum hℱ U)
        (sepWField_sot e he1 he2 hesum hℱ U)
    have hPloc : ∀ U, IsLocalSkewMultiplier μ ℱ (P U) := fun U =>
      localSkewOp_isLocalSkew hℱ (norm_nonneg U) (sepWField e he1 he2 hesum hℱ U)
        (sepWField_skew e he1 he2 hesum hℱ U) (sepWField_bd e he1 he2 hesum hℱ U)
        (sepWField_sot e he1 he2 hesum hℱ U)
    have hPv : ∀ U, numericalRadius (P U) = 0 := fun U =>
      numericalRadius_localSkewOp_eq_zero hℱ (norm_nonneg U) (sepWField e he1 he2 hesum hℱ U)
        (sepWField_skew e he1 he2 hesum hℱ U) (sepWField_bd e he1 he2 hesum hℱ U)
        (sepWField_sot e he1 he2 hesum hℱ U)
    have hres : ∀ U, ‖U - P U‖ ≤ Real.sqrt (343 / 243) * numericalRadius U :=
      sepPfun_residual e he1 he2 hesum heparseval hℱ
    obtain ⟨hPidem, hchar⟩ := cl04_L1_char_of_proj hℱ P hPloc hPv hres
    exact ⟨ℱ, hℱ, P, hPnorm, hPloc, hPv, hPidem, hres, hchar⟩

/-! #### Step 4: Exact Index of `L₁(μ, H)` and Corollary 4.4 (`L₁(μ, ℂ)_ℝ`) -/

/-- From `2 ≤ Module.rank ℝ (Ω →₁[μ] ℝ)`, extract two disjoint measurable sets of finite positive measure. -/
theorem exists_disjoint_pos_fin_of_rank_ge_two {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (hL1 : (2 : Cardinal) ≤ Module.rank ℝ (Ω →₁[μ] ℝ)) :
    ∃ E₁ E₂ : Set Ω, MeasurableSet E₁ ∧ MeasurableSet E₂ ∧ Disjoint E₁ E₂ ∧
      0 < μ E₁ ∧ μ E₁ < ∞ ∧ 0 < μ E₂ ∧ μ E₂ < ∞ := by
  have hnt : Nontrivial (Ω →₁[μ] ℝ) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h0 : Module.rank ℝ (Ω →₁[μ] ℝ) = 0 := rank_subsingleton' ℝ (Ω →₁[μ] ℝ)
    rw [h0] at hL1
    exact not_lt_of_ge hL1 (by norm_num)
  obtain ⟨f₀, hf₀⟩ := exists_ne (0 : Ω →₁[μ] ℝ)
  have hpos_ex : ∃ A : Set Ω, MeasurableSet A ∧ 0 < μ A ∧ μ A < ∞ := by
    have hpos_norm : 0 < ‖f₀‖ := norm_pos_iff.mpr hf₀
    have hpos_meas : 0 < μ {t : Ω | 0 < |f₀ t|} := by
      by_contra h0
      have hz : μ {t : Ω | 0 < |f₀ t|} = 0 := le_antisymm (not_lt.mp h0) zero_le
      have hae0 : (f₀ : Ω → ℝ) =ᵐ[μ] 0 :=
        MeasureTheory.ae_iff.mpr ((congrArg μ (Set.ext fun _ => abs_pos.symm)).trans hz)
      exact hf₀ (MeasureTheory.Lp.ext (hae0.trans (MeasureTheory.Lp.coeFn_zero ℝ 1 μ).symm))
    have hun : {t : Ω | 0 < |f₀ t|} = ⋃ n : ℕ, {t : Ω | 1 / ((n : ℝ) + 1) ≤ |f₀ t|} := by
      ext t; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · intro h; obtain ⟨n, hn⟩ := exists_nat_one_div_lt h; exact ⟨n, hn.le⟩
      · rintro ⟨n, hn⟩; exact lt_of_lt_of_le (by positivity) hn
    rw [hun] at hpos_meas
    obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < μ {t : Ω | 1 / ((n : ℝ) + 1) ≤ |f₀ t|} := by
      by_contra hall; push Not at hall
      exact hpos_meas.ne' (MeasureTheory.measure_iUnion_null fun n => le_antisymm (hall n) zero_le)
    let A := MeasureTheory.toMeasurable μ {t : Ω | 1 / ((n : ℝ) + 1) ≤ |f₀ t|}
    have hAfin : μ A < ∞ := by
      have hε : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := ENNReal.ofReal_pos.mpr (by positivity)
      have hmark := MeasureTheory.mul_meas_ge_le_lintegral₀ (μ := μ)
        (MeasureTheory.Lp.aestronglyMeasurable f₀).enorm (ENNReal.ofReal (1 / ((n : ℝ) + 1)))
      have hsub : {t : Ω | 1 / ((n : ℝ) + 1) ≤ |f₀ t|} ⊆ {t : Ω | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ‖f₀ t‖ₑ} := by
        intro t ht; simp only [Set.mem_setOf_eq] at ht ⊢
        rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal ht
      have hle1 : ENNReal.ofReal (1 / ((n : ℝ) + 1)) * μ A ≤
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) *
            μ {t : Ω | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ‖f₀ t‖ₑ} := by
        rw [MeasureTheory.measure_toMeasurable]
        exact mul_le_mul_of_nonneg_left (MeasureTheory.measure_mono hsub) zero_le
      have hle : ENNReal.ofReal (1 / ((n : ℝ) + 1)) * μ A < ∞ :=
        lt_of_le_of_lt (hle1.trans hmark) (MeasureTheory.L1.integrable_coeFn f₀).2
      by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop, ENNReal.mul_top hε.ne'] at hle; exact lt_irrefl _ hle
    exact ⟨A, MeasureTheory.measurableSet_toMeasurable μ _, lt_of_lt_of_le hn (MeasureTheory.measure_mono (MeasureTheory.subset_toMeasurable μ _)), hAfin⟩
  obtain ⟨A, hA, hApos, hAfin⟩ := hpos_ex
  by_contra hno
  push Not at hno
  -- Every finite-measure measurable `s` has `1_s` in `ℝ ∙ 1_A`, contradicting `rank ≥ 2`!
  let oneA : Ω →₁[μ] ℝ := MeasureTheory.indicatorConstLp 1 hA hAfin.ne (1 : ℝ)
  have hmem_span : ∀ f : Ω →₁[μ] ℝ, f ∈ Submodule.span ℝ ({oneA} : Set (Ω →₁[μ] ℝ)) := by
    intro f
    refine MeasureTheory.Lp.induction (μ := μ) (p := 1) ENNReal.one_ne_top
      (motive := fun g => g ∈ Submodule.span ℝ ({oneA} : Set (Ω →₁[μ] ℝ))) ?_ ?_ ?_ f
    · intro c s hs hμs
      change MeasureTheory.indicatorConstLp (μ := μ) 1 hs hμs.ne c ∈
        Submodule.span ℝ ({oneA} : Set (Ω →₁[μ] ℝ))
      have hs_diff : μ (s \ A) = 0 := by
        by_contra hne0
        have h1 := hno A (s \ A) hA (hs.diff hA) disjoint_sdiff_self_right hApos hAfin
          (pos_iff_ne_zero.mpr hne0)
        exact not_le_of_gt (lt_of_le_of_lt (MeasureTheory.measure_mono Set.diff_subset) hμs) h1
      have hsplit : μ (s ∩ A) = 0 ∨ μ (A \ s) = 0 := by
        by_contra hboth; push Not at hboth
        have h1 := hno (s ∩ A) (A \ s) (hs.inter hA) (hA.diff hs)
          (Set.disjoint_left.mpr fun t ht1 ht2 => ht2.2 ht1.1)
          (pos_iff_ne_zero.mpr hboth.1) (lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_right) hAfin)
          (pos_iff_ne_zero.mpr hboth.2)
        exact not_le_of_gt (lt_of_le_of_lt (MeasureTheory.measure_mono Set.diff_subset) hAfin) h1
      rcases hsplit with hsA0 | hAs0
      · have hs0 : μ s = 0 := by
          have hsub : s ⊆ (s ∩ A) ∪ (s \ A) := fun t ht => by by_cases h : t ∈ A <;> simp [ht, h]
          exact le_antisymm ((MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_union_le _ _).trans (by rw [hsA0, hs_diff, add_zero]))) zero_le
        have hEq0 : MeasureTheory.indicatorConstLp (μ := μ) 1 hs hμs.ne c = 0 := by
          rw [MeasureTheory.Lp.ext_iff]
          have hnot : ∀ᵐ t ∂μ, t ∉ s := MeasureTheory.ae_iff.mpr (by simpa using hs0)
          filter_upwards [MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hμs.ne) (c := c),
            MeasureTheory.Lp.coeFn_zero ℝ 1 μ, hnot] with t h1 h2 h3
          rw [h1, h2, Pi.zero_apply, Set.indicator_of_notMem h3]
        rw [hEq0]; exact Submodule.zero_mem _
      · have hEq : MeasureTheory.indicatorConstLp (μ := μ) 1 hs hμs.ne c = c • oneA := by
          rw [MeasureTheory.Lp.ext_iff]
          have hn1 : ∀ᵐ t ∂μ, t ∉ s \ A :=
            MeasureTheory.ae_iff.mpr (by simp only [not_not, Set.setOf_mem_eq]; exact hs_diff)
          have hn2 : ∀ᵐ t ∂μ, t ∉ A \ s :=
            MeasureTheory.ae_iff.mpr (by simp only [not_not, Set.setOf_mem_eq]; exact hAs0)
          filter_upwards [MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hμs.ne) (c := c),
            MeasureTheory.Lp.coeFn_smul c oneA,
            MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hA) (hμs := hAfin.ne) (c := (1 : ℝ)),
            hn1, hn2] with t h1 h2 h3 h4 h5
          rw [h1, h2, Pi.smul_apply, h3]
          by_cases hts : t ∈ s
          · have htA : t ∈ A := by by_contra h; exact h4 ⟨hts, h⟩
            simp [hts, htA]
          · have htA : t ∉ A := fun h => h5 ⟨h, hts⟩
            simp [hts, htA]
        rw [hEq]; exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    · intro f₁ f₂ _ _ _ h1 h2; exact Submodule.add_mem _ h1 h2
    · exact Submodule.closed_of_finiteDimensional (Submodule.span ℝ ({oneA} : Set (Ω →₁[μ] ℝ)))
  have htop : Submodule.span ℝ ({oneA} : Set (Ω →₁[μ] ℝ)) = ⊤ := eq_top_iff.mpr fun x _ => hmem_span x
  have hle1 : Module.rank ℝ (Ω →₁[μ] ℝ) ≤ 1 := by
    have hr : Module.rank ℝ (Ω →₁[μ] ℝ) = Module.rank ℝ ↥(Submodule.span ℝ ({oneA} : Set (Ω →₁[μ] ℝ))) := by
      rw [htop]; exact (LinearEquiv.rank_eq Submodule.topEquiv).symm
    rw [hr]; simpa using rank_span_le (R := ℝ) ({oneA} : Set (Ω →₁[μ] ℝ))
  exact not_lt_of_ge hle1 (lt_of_lt_of_le (by norm_num) hL1)

/-- Step 4 upper bound: for ANY positive measure `μ` with `2 ≤ Module.rank ℝ (Ω →₁[μ] ℝ)` and ANY
real Hilbert space `H` with `2 ≤ Module.rank ℝ H`, `n'(L₁(μ, H)) ≤ √(243/343)`. -/
theorem cl04_L1_upper_bound {Ω H : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hL1 : (2 : Cardinal) ≤ Module.rank ℝ (Ω →₁[μ] ℝ))
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H) :
    secondNumericalIndex (Ω →₁[μ] H) ≤ Real.sqrt (243 / 343) := by
  obtain ⟨E₁, E₂, hE₁, hE₂, hdisj, hE₁pos, hE₁fin, hE₂pos, hE₂fin⟩ := exists_disjoint_pos_fin_of_rank_ge_two hL1
  obtain ⟨e₁, e₂, he₁, he₂, he12⟩ := exists_orthonormal_pair_of_rank_ge_two hH
  have hμE₁_pos : 0 < μ.real E₁ := ENNReal.toReal_pos hE₁pos.ne' hE₁fin.ne
  have hμE₂_pos : 0 < μ.real E₂ := ENNReal.toReal_pos hE₂pos.ne' hE₂fin.ne
  let A : H →L[ℝ] H := PlanarCore.rank2Op e₁ e₂
  -- Build witness `T' f = A.compLpL 1 μ (P_{E₁} f) + (8 / μ.real E₂ * ∫_{E₁} ⟪e₂, f t⟫) • 1_{E₂} • e₁`.
  let coeff : (Ω →₁[μ] H) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f => (8 / μ.real E₂) * ∫ t in E₁, inner ℝ e₂ (f t) ∂μ
        map_add' := fun f g => by
          have hint : ∀ h : Ω →₁[μ] H, MeasureTheory.IntegrableOn (fun t => inner ℝ e₂ (h t)) E₁ μ := fun h =>
            ((InnerProductSpace.toDual ℝ H e₂).integrable_comp (MeasureTheory.L1.integrable_coeFn h)).integrableOn.congr
              (Filter.Eventually.of_forall fun _ => InnerProductSpace.toDual_apply_apply)
          rw [← mul_add, ← MeasureTheory.integral_add (hint f) (hint g)]
          congr 1
          refine MeasureTheory.setIntegral_congr_ae hE₁
            ((MeasureTheory.Lp.coeFn_add f g).mono fun t ht _ => by rw [ht, Pi.add_apply, inner_add_right])
        map_smul' := fun r f => by
          rw [RingHom.id_apply, smul_eq_mul]
          have h1 : ∫ t in E₁, inner ℝ e₂ ((r • f) t) ∂μ = r * ∫ t in E₁, inner ℝ e₂ (f t) ∂μ := by
            rw [← MeasureTheory.integral_const_mul]
            refine MeasureTheory.setIntegral_congr_ae hE₁
              ((MeasureTheory.Lp.coeFn_smul r f).mono fun t ht _ => by rw [ht, Pi.smul_apply, inner_smul_right])
          rw [h1]; ring }
      (8 / μ.real E₂)
      (fun f => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (by norm_num) hμE₂_pos)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hint_f : MeasureTheory.Integrable (fun t => inner ℝ e₂ (f t)) μ :=
          ((InnerProductSpace.toDual ℝ H e₂).integrable_comp (MeasureTheory.L1.integrable_coeFn f)).congr
            (Filter.Eventually.of_forall fun _ => InnerProductSpace.toDual_apply_apply)
        calc |∫ t in E₁, inner ℝ e₂ (f t) ∂μ|
            ≤ ∫ t in E₁, ‖inner ℝ e₂ (f t)‖ ∂μ := by
              rw [← Real.norm_eq_abs]
              exact MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ t in E₁, ‖f t‖ ∂μ :=
              MeasureTheory.setIntegral_mono_ae_restrict hint_f.norm.integrableOn
                (MeasureTheory.L1.integrable_coeFn f).norm.integrableOn
                (Filter.Eventually.of_forall fun t => by
                  dsimp only
                  rw [Real.norm_eq_abs]
                  exact (abs_real_inner_le_norm e₂ (f t)).trans (by rw [he₂, one_mul]))
          _ ≤ ‖f‖ := by
              rw [MeasureTheory.L1.norm_eq_integral_norm]
              exact MeasureTheory.setIntegral_le_integral (MeasureTheory.L1.integrable_coeFn f).norm
                (Filter.Eventually.of_forall fun _ => norm_nonneg _))
  let T' : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H) :=
    (A.compLpL 1 μ).comp (bandProj (μ := μ) E₁ hE₁) +
      coeff.smulRight (MeasureTheory.indicatorConstLp 1 hE₂ hE₂fin.ne e₁)
  -- 1. Prove `numericalRadius T' ≤ 9` via linear small-`s` bound `‖I ± s T'‖ ≤ 1 + 9 s + (49/2) s²`.
  have hv_le : numericalRadius T' ≤ 9 := by
    have hpm : ∀ (σ : ℝ), |σ| = 1 → ∀ (s : ℝ), 0 < s →
        ‖ContinuousLinearMap.id ℝ (Ω →₁[μ] H) + (σ * s) • T'‖ ≤ 1 + 9 * s + (49 / 2) * s ^ 2 := by
      intro σ hσ s hs
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
      -- Split `‖f + (σ s) T' f‖ ≤ ‖f + (σ s) A(1_{E₁} f)‖ + 8 s ∫_{E₁} |⟪e₂, f t⟫|`.
      have hterm2 : ‖((σ * s) • coeff.smulRight (MeasureTheory.indicatorConstLp 1 hE₂ hE₂fin.ne e₁)) f‖ ≤
          8 * s * ∫ t in E₁, |inner ℝ e₂ (f t)| ∂μ := by
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, norm_smul,
          Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_pos hs,
          MeasureTheory.norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, he₁, one_mul,
          ENNReal.toReal_one, div_one, Real.rpow_one, ← MeasureTheory.measureReal_def]
        dsimp only [coeff]
        change s * (|(8 / μ.real E₂) * ∫ t in E₁, inner ℝ e₂ (f t) ∂μ| * μ.real E₂) ≤ _
        rw [abs_mul, abs_of_pos (div_pos (by norm_num) hμE₂_pos)]
        have hcancel : (8 / μ.real E₂) * |∫ t in E₁, inner ℝ e₂ (f t) ∂μ| * μ.real E₂ =
            8 * |∫ t in E₁, inner ℝ e₂ (f t) ∂μ| := by field_simp [hμE₂_pos.ne']
        rw [hcancel]
        have hle := MeasureTheory.norm_integral_le_integral_norm (fun t => inner ℝ e₂ (f t)) (μ := μ.restrict E₁)
        simp only [Real.norm_eq_abs] at hle
        nlinarith
      have hterm1 : ‖f + (σ * s) • A.compLpL 1 μ (bandProj (μ := μ) E₁ hE₁ f)‖ =
          ∫ t in E₁, ‖f t + (σ * s) • A (f t)‖ ∂μ + ∫ t in E₁ᶜ, ‖f t‖ ∂μ := by
        rw [MeasureTheory.L1.norm_eq_integral_norm, ← MeasureTheory.integral_add_compl hE₁ (MeasureTheory.L1.integrable_coeFn _).norm]
        congr 1
        · refine MeasureTheory.setIntegral_congr_ae hE₁ ?_
          filter_upwards [MeasureTheory.Lp.coeFn_add f ((σ * s) • A.compLpL 1 μ (bandProj E₁ hE₁ f)),
            MeasureTheory.Lp.coeFn_smul (σ * s) (A.compLpL 1 μ (bandProj E₁ hE₁ f)),
            A.coeFn_compLpL (bandProj E₁ hE₁ f), bandProj_coeFn E₁ hE₁ f] with t ha hsm hA hb ht
          rw [ha, Pi.add_apply, hsm, Pi.smul_apply, hA, hb, Set.indicator_of_mem ht]
        · refine MeasureTheory.setIntegral_congr_ae hE₁.compl ?_
          filter_upwards [MeasureTheory.Lp.coeFn_add f ((σ * s) • A.compLpL 1 μ (bandProj E₁ hE₁ f)),
            MeasureTheory.Lp.coeFn_smul (σ * s) (A.compLpL 1 μ (bandProj E₁ hE₁ f)),
            A.coeFn_compLpL (bandProj E₁ hE₁ f), bandProj_coeFn E₁ hE₁ f] with t ha hsm hA hb ht
          rw [ha, Pi.add_apply, hsm, Pi.smul_apply, hA, hb, Set.indicator_of_notMem ht,
            map_zero, smul_zero, add_zero]
      have hpt : ∀ v : H, ‖v + (σ * s) • A v‖ + 8 * s * |inner ℝ e₂ v| ≤ (1 + 9 * s + (49 / 2) * s ^ 2) * ‖v‖ := by
        intro v
        by_cases hv0 : v = 0
        · simp [hv0]
        have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        set u := ‖v‖⁻¹ • v
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']
        have hquad : |inner ℝ u (A u)| + 8 * |inner ℝ e₂ u| ≤ 9 :=
          PlanarCore.rank2Op_quad_add_le he₁ he₂ he12 hu.le
        have hAnorm : ‖A u‖ ^ 2 ≤ 49 := by
          dsimp only [A]
          rw [PlanarCore.rank2Op_norm_sq he₁ he₂ he12 u]
          have hb := PlanarCore.bessel_pair_sq he₁ he₂ he12 u
          rw [hu, one_pow] at hb
          nlinarith [sq_nonneg (inner ℝ e₂ u)]
        have hsqrt_le : ∀ τ : ℝ, -1 ≤ τ → Real.sqrt (1 + τ) ≤ 1 + τ / 2 := fun τ hτ => by
          rw [Real.sqrt_le_left (by linarith)]
          nlinarith [sq_nonneg τ]
        have hu_step : ‖u + (σ * s) • A u‖ + 8 * s * |inner ℝ e₂ u| ≤ 1 + 9 * s + (49 / 2) * s ^ 2 := by
          have hsq : ‖u + (σ * s) • A u‖ ^ 2 = 1 + (2 * σ * s * inner ℝ u (A u) + s ^ 2 * ‖A u‖ ^ 2) := by
            rw [norm_add_sq_real, hu, one_pow, norm_smul, Real.norm_eq_abs, abs_mul, hσ, one_mul,
              abs_of_pos hs, mul_pow, inner_smul_right]; ring
          have hτ : -1 ≤ 2 * σ * s * inner ℝ u (A u) + s ^ 2 * ‖A u‖ ^ 2 := by
            have := sq_nonneg ‖u + (σ * s) • A u‖; linarith
          have h1 : ‖u + (σ * s) • A u‖ ≤ 1 + σ * s * inner ℝ u (A u) + (1 / 2) * s ^ 2 * ‖A u‖ ^ 2 := by
            calc ‖u + (σ * s) • A u‖ = Real.sqrt (‖u + (σ * s) • A u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
              _ = Real.sqrt (1 + (2 * σ * s * inner ℝ u (A u) + s ^ 2 * ‖A u‖ ^ 2)) := by rw [hsq]
              _ ≤ 1 + (2 * σ * s * inner ℝ u (A u) + s ^ 2 * ‖A u‖ ^ 2) / 2 := hsqrt_le _ hτ
              _ = 1 + σ * s * inner ℝ u (A u) + (1 / 2) * s ^ 2 * ‖A u‖ ^ 2 := by ring
          have h2 : σ * inner ℝ u (A u) ≤ |inner ℝ u (A u)| := by
            calc σ * inner ℝ u (A u) ≤ |σ * inner ℝ u (A u)| := le_abs_self _
              _ = |inner ℝ u (A u)| := by rw [abs_mul, hσ, one_mul]
          nlinarith [sq_nonneg s]
        have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hvn.ne']
        conv_lhs => rw [hv_eq]
        rw [map_smul, smul_comm (σ * s) ‖v‖, ← smul_add, norm_smul, inner_smul_right, abs_mul,
          Real.norm_eq_abs, abs_of_pos hvn]
        nlinarith
      have hsplit_op : (ContinuousLinearMap.id ℝ (Ω →₁[μ] H) + (σ * s) • T') f =
          (f + (σ * s) • A.compLpL 1 μ (bandProj (μ := μ) E₁ hE₁ f)) +
          ((σ * s) • coeff.smulRight (MeasureTheory.indicatorConstLp 1 hE₂ hE₂fin.ne e₁)) f := by
        simp only [T', ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_add]
        abel
      rw [hsplit_op]
      have htri := (norm_add_le _ _).trans (add_le_add (le_of_eq hterm1) hterm2)
      have hE1_int : ∫ t in E₁, ‖f t + (σ * s) • A (f t)‖ ∂μ + 8 * s * ∫ t in E₁, |inner ℝ e₂ (f t)| ∂μ ≤
          (1 + 9 * s + (49 / 2) * s ^ 2) * ∫ t in E₁, ‖f t‖ ∂μ := by
        have hint_1 : MeasureTheory.IntegrableOn (fun t => ‖f t + (σ * s) • A (f t)‖) E₁ μ :=
          ((MeasureTheory.L1.integrable_coeFn f).add
            (MeasureTheory.Integrable.smul (σ * s)
              (A.integrable_comp (MeasureTheory.L1.integrable_coeFn f)))).norm.integrableOn
        have hint_2 : MeasureTheory.IntegrableOn (fun t => 8 * s * |inner ℝ e₂ (f t)|) E₁ μ :=
          ((((InnerProductSpace.toDual ℝ H e₂).integrable_comp (MeasureTheory.L1.integrable_coeFn f)).congr
            (Filter.Eventually.of_forall fun _ => InnerProductSpace.toDual_apply_apply)).abs.const_mul
            (8 * s)).integrableOn
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_add hint_1 hint_2]
        exact MeasureTheory.setIntegral_mono_ae_restrict (hint_1.add hint_2)
          ((MeasureTheory.L1.integrable_coeFn f).norm.const_mul _).integrableOn
          (Filter.Eventually.of_forall fun t => hpt (f t))
      have hEc_int : ∫ t in E₁ᶜ, ‖f t‖ ∂μ ≤ (1 + 9 * s + (49 / 2) * s ^ 2) * ∫ t in E₁ᶜ, ‖f t‖ ∂μ := by
        have hnn : 0 ≤ ∫ t in E₁ᶜ, ‖f t‖ ∂μ := MeasureTheory.setIntegral_nonneg hE₁.compl fun _ _ => norm_nonneg _
        have hge1 : 1 ≤ 1 + 9 * s + (49 / 2) * s ^ 2 := by nlinarith [sq_nonneg s]
        nlinarith
      have htot_f : ∫ t in E₁, ‖f t‖ ∂μ + ∫ t in E₁ᶜ, ‖f t‖ ∂μ = ‖f‖ := by
        rw [MeasureTheory.L1.norm_eq_integral_norm, MeasureTheory.integral_add_compl hE₁ (MeasureTheory.L1.integrable_coeFn f).norm]
      nlinarith
    exact numericalRadius_le_of_norm_id_add_smul_linear (by norm_num : (0 : ℝ) ≤ 9) (by norm_num : (0 : ℝ) ≤ 49 / 2)
      (fun s hs => by simpa using hpm 1 (by norm_num) s hs)
      (fun s hs => by
        have h := hpm (-1) (by norm_num) s hs
        have heq : ContinuousLinearMap.id ℝ (Ω →₁[μ] H) + (-1 * s) • T' =
            ContinuousLinearMap.id ℝ (Ω →₁[μ] H) - s • T' := by
          refine ContinuousLinearMap.ext fun f => ?_
          rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
            ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
            MeasureTheory.Lp.ext_iff]
          filter_upwards [MeasureTheory.Lp.coeFn_add f ((-1 * s) • T' f),
            MeasureTheory.Lp.coeFn_sub f (s • T' f),
            MeasureTheory.Lp.coeFn_smul (-1 * s) (T' f), MeasureTheory.Lp.coeFn_smul s (T' f)] with t h1 h2 h3 h4
          rw [h1, h2, Pi.add_apply, Pi.sub_apply, h3, h4, Pi.smul_apply, Pi.smul_apply,
            neg_one_mul, neg_smul, sub_eq_add_neg]
        rwa [heq] at h)
  -- 2. Prove `7 √(7/3) ≤ quotientNorm T'` directly from Step 1 (`l1_localization_state_le`) + `rank2Op_skew_lower`!
  have hq_ge : 7 * Real.sqrt (7 / 3) ≤ quotientNorm T' := by
    refine le_quotientNorm fun S hSv => ?_
    let Lbar : H →L[ℝ] H :=
      LinearMap.mkContinuous
        { toFun := fun u => (μ.real E₁)⁻¹ • ∫ t in E₁, S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u) t ∂μ
          map_add' := fun u v => by
            rw [← MeasureTheory.indicatorConstLp_add, map_add, ← smul_add,
              ← MeasureTheory.integral_add (MeasureTheory.L1.integrable_coeFn _).integrableOn (MeasureTheory.L1.integrable_coeFn _).integrableOn]
            congr 1
            exact MeasureTheory.setIntegral_congr_ae hE₁
              ((MeasureTheory.Lp.coeFn_add (S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u))
                (S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne v))).mono fun t ht _ => by rw [ht, Pi.add_apply])
          map_smul' := fun r u => by
            have hsm : MeasureTheory.indicatorConstLp (μ := μ) 1 hE₁ hE₁fin.ne (r • u) =
                r • MeasureTheory.indicatorConstLp (μ := μ) 1 hE₁ hE₁fin.ne u := by
              rw [MeasureTheory.Lp.ext_iff]
              filter_upwards [MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hE₁) (hμs := hE₁fin.ne) (c := r • u),
                MeasureTheory.Lp.coeFn_smul r (MeasureTheory.indicatorConstLp (μ := μ) 1 hE₁ hE₁fin.ne u),
                MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hE₁) (hμs := hE₁fin.ne) (c := u)] with t h1 h2 h3
              rw [h1, h2, Pi.smul_apply, h3]; by_cases ht : t ∈ E₁ <;> simp [ht]
            rw [hsm, map_smul, RingHom.id_apply]
            have h1 : ∫ t in E₁, (r • S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u)) t ∂μ =
                r • ∫ t in E₁, S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u) t ∂μ := by
              rw [← MeasureTheory.integral_smul]
              exact MeasureTheory.setIntegral_congr_ae hE₁
                ((MeasureTheory.Lp.coeFn_smul r (S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u))).mono fun t ht _ => by rw [ht, Pi.smul_apply])
            rw [h1, smul_comm] }
        ‖S‖
        (fun u => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμE₁_pos)]
          have h1 : ‖∫ t in E₁, S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u) t ∂μ‖ ≤
              ‖S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u)‖ := by
            refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
            rw [MeasureTheory.L1.norm_eq_integral_norm]
            exact MeasureTheory.setIntegral_le_integral (MeasureTheory.L1.integrable_coeFn _).norm
              (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          have h2 : ‖S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u)‖ ≤ ‖S‖ * (μ.real E₁ * ‖u‖) :=
            (S.le_opNorm _).trans_eq (by
              rw [MeasureTheory.norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
              simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
              ring)
          calc (μ.real E₁)⁻¹ * ‖∫ t in E₁, S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u) t ∂μ‖
              ≤ (μ.real E₁)⁻¹ * (‖S‖ * (μ.real E₁ * ‖u‖)) :=
                mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hμE₁_pos.le)
            _ = ‖S‖ * ‖u‖ := by field_simp [hμE₁_pos.ne'])
    -- Step 1 (`l1_localization_state_le`) immediately gives BOTH `IsSkewAdjoint Lbar` AND `S (1_{E₁} u) = 0` a.e. on `E₁ᶜ`!
    have hS_step1 : ∀ u : H, ‖u‖ = 1 →
        inner ℝ u (Lbar u) = 0 ∧ ∫ t in E₁ᶜ, ‖S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u) t‖ ∂μ = 0 := by
      intro u hu
      have h1 := l1_localization_state_le S hE₁ hE₁pos hE₁fin.ne hu
      rw [hSv] at h1
      have ha_nn : 0 ≤ |(μ.real E₁)⁻¹ * ∫ t in E₁, inner ℝ u (S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u) t) ∂μ| :=
        abs_nonneg _
      have hb_nn : 0 ≤ (μ.real E₁)⁻¹ * ∫ t in E₁ᶜ, ‖S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u) t‖ ∂μ :=
        mul_nonneg (inv_nonneg.mpr hμE₁_pos.le) (MeasureTheory.setIntegral_nonneg hE₁.compl fun _ _ => norm_nonneg _)
      have ha0 : (μ.real E₁)⁻¹ * ∫ t in E₁, inner ℝ u (S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u) t) ∂μ = 0 :=
        abs_eq_zero.mp (le_antisymm (by linarith) ha_nn)
      have hb0 : (μ.real E₁)⁻¹ * ∫ t in E₁ᶜ, ‖S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u) t‖ ∂μ = 0 :=
        le_antisymm (by linarith) hb_nn
      refine ⟨?_, (mul_eq_zero.mp hb0).resolve_left (inv_ne_zero hμE₁_pos.ne')⟩
      dsimp only [Lbar]
      change inner ℝ u ((μ.real E₁)⁻¹ • ∫ t in E₁, S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u) t ∂μ) = 0
      have hcomm : inner ℝ u (∫ t in E₁, S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u) t ∂μ) =
          ∫ t in E₁, inner ℝ u (S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u) t) ∂μ := by
        simpa only [InnerProductSpace.toDual_apply_apply] using
          (ContinuousLinearMap.integral_comp_comm (InnerProductSpace.toDual ℝ H u)
            (MeasureTheory.L1.integrable_coeFn (S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u))).integrableOn).symm
      rw [inner_smul_right, hcomm]
      exact ha0
    have hLbar_skew : IsSkewAdjoint Lbar := isSkewAdjoint_of_inner_self_eq_zero fun u => by
      by_cases hu0 : u = 0
      · simp [hu0]
      have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      set v := ‖u‖⁻¹ • u
      have hv : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hun), inv_mul_cancel₀ hun.ne']
      have hv0 := (hS_step1 v hv).1
      simp only [v, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hv0
      have hinv : (‖u‖⁻¹ : ℝ) ≠ 0 := inv_ne_zero hun.ne'
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hv0).resolve_left hinv)).resolve_left hinv
    obtain ⟨u, hu, hlow⟩ := PlanarCore.rank2Op_skew_lower he₁ he₂ he12 hLbar_skew
    change 7 * Real.sqrt (7 / 3) ≤ ‖(A - Lbar) u‖ + 8 * |inner ℝ e₂ u| at hlow
    let fu : Ω →₁[μ] H := (μ.real E₁)⁻¹ • MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u
    have hfu_norm : ‖fu‖ = 1 := by
      dsimp only [fu]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμE₁_pos),
        MeasureTheory.norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, hu, one_mul,
        ENNReal.toReal_one, div_one, Real.rpow_one, inv_mul_cancel₀ hμE₁_pos.ne']
    have hnorm_ge : ‖(A - Lbar) u‖ + 8 * |inner ℝ e₂ u| ≤ ‖(T' - S) fu‖ := by
      rw [← bandProj_norm_add_compl hE₁ ((T' - S) fu), bandProj_norm_eq_setIntegral, bandProj_norm_eq_setIntegral]
      have hon_ge : ‖(A - Lbar) u‖ ≤ ∫ t in E₁, ‖(T' - S) fu t‖ ∂μ := by
        have hint_eq : ∫ t in E₁, (T' - S) fu t ∂μ = (A - Lbar) u := by
          have hT'_on_E1 : (T' fu : Ω → H) =ᵐ[μ.restrict E₁] fun _ => (μ.real E₁)⁻¹ • A u := by
            have hT'split : T' fu = (μ.real E₁)⁻¹ • (A.compLpL 1 μ (bandProj E₁ hE₁ (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u)) +
                (coeff (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u)) • MeasureTheory.indicatorConstLp 1 hE₂ hE₂fin.ne e₁) := by
              dsimp only [fu]
              rw [map_smul]
              rfl
            let gA := A.compLpL 1 μ (bandProj E₁ hE₁ (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u))
            let gB := (coeff (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u)) • MeasureTheory.indicatorConstLp 1 hE₂ hE₂fin.ne e₁
            rw [hT'split]
            filter_upwards [MeasureTheory.ae_restrict_of_ae (MeasureTheory.Lp.coeFn_smul (μ.real E₁)⁻¹ (gA + gB)),
              MeasureTheory.ae_restrict_of_ae (MeasureTheory.Lp.coeFn_add gA gB),
              MeasureTheory.ae_restrict_of_ae (A.coeFn_compLpL (bandProj E₁ hE₁ (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u))),
              MeasureTheory.ae_restrict_of_ae (bandProj_coeFn E₁ hE₁ (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u)),
              MeasureTheory.ae_restrict_of_ae (MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hE₁) (hμs := hE₁fin.ne) (c := u)),
              MeasureTheory.ae_restrict_of_ae (MeasureTheory.Lp.coeFn_smul (coeff (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u))
                (MeasureTheory.indicatorConstLp 1 hE₂ hE₂fin.ne e₁)),
              MeasureTheory.ae_restrict_of_ae (MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hE₂) (hμs := hE₂fin.ne) (c := e₁)),
              MeasureTheory.ae_restrict_mem hE₁] with t h1 h2 h3 h4 h5 h6 h7 ht1
            have ht2 : t ∉ E₂ := Set.disjoint_left.mp hdisj ht1
            rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, h4, Set.indicator_of_mem ht1, h5, Set.indicator_of_mem ht1,
              h6, Pi.smul_apply, h7, Set.indicator_of_notMem ht2, smul_zero, add_zero]
          have hS_on_E1 : (S fu : Ω → H) =ᵐ[μ.restrict E₁] fun t => (μ.real E₁)⁻¹ • S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u) t := by
            dsimp only [fu]; rw [map_smul]
            exact MeasureTheory.ae_restrict_of_ae
              (MeasureTheory.Lp.coeFn_smul (μ.real E₁)⁻¹ (S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u)))
          have hsub_ae : ((T' - S) fu : Ω → H) =ᵐ[μ.restrict E₁]
              fun t => (μ.real E₁)⁻¹ • A u - (μ.real E₁)⁻¹ • S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u) t := by
            filter_upwards [MeasureTheory.ae_restrict_of_ae (MeasureTheory.Lp.coeFn_sub (T' fu) (S fu)),
              hT'_on_E1, hS_on_E1] with t hs h1 h2
            rw [ContinuousLinearMap.sub_apply, hs, Pi.sub_apply, h1, h2]
          have hint_S : MeasureTheory.IntegrableOn
              (fun t => (μ.real E₁)⁻¹ • S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u) t) E₁ μ :=
            (MeasureTheory.Integrable.smul (μ.real E₁)⁻¹
              (MeasureTheory.L1.integrable_coeFn (S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u)))).integrableOn
          rw [MeasureTheory.integral_congr_ae hsub_ae,
            MeasureTheory.integral_sub (MeasureTheory.integrableOn_const (hs := hE₁fin.ne)) hint_S,
            MeasureTheory.setIntegral_const, smul_smul, mul_inv_cancel₀ hμE₁_pos.ne', one_smul,
            MeasureTheory.integral_smul]
          rfl
        rw [← hint_eq]
        exact MeasureTheory.norm_integral_le_integral_norm _
      have hoff_eq : 8 * |inner ℝ e₂ u| = ∫ t in E₁ᶜ, ‖(T' - S) fu t‖ ∂μ := by
        have hS_zero : (S fu : Ω → H) =ᵐ[μ.restrict E₁ᶜ] 0 := by
          have hint0 : ∫ t in E₁ᶜ, ‖S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u) t‖ ∂μ = 0 := (hS_step1 u hu).2
          have hae0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
            (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (MeasureTheory.L1.integrable_coeFn
              (S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u))).norm.integrableOn).mp hint0
          dsimp only [fu]; rw [map_smul]
          filter_upwards [MeasureTheory.ae_restrict_of_ae
              (MeasureTheory.Lp.coeFn_smul (μ.real E₁)⁻¹ (S (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u))),
            hae0] with t hsm h0
          dsimp only [Pi.zero_apply] at h0
          rw [hsm, Pi.smul_apply, norm_eq_zero.mp h0, smul_zero]; rfl
        have hcoeff_fu : coeff fu = (8 / μ.real E₂) * inner ℝ e₂ u := by
          dsimp only [coeff, fu]
          change (8 / μ.real E₂) * ∫ t in E₁, inner ℝ e₂ (((μ.real E₁)⁻¹ • MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u) t) ∂μ = _
          have h1 : ∫ t in E₁, inner ℝ e₂ (((μ.real E₁)⁻¹ • MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u) t) ∂μ =
              inner ℝ e₂ u := by
            have hcongr : (fun t => inner ℝ e₂ (((μ.real E₁)⁻¹ • MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u) t)) =ᵐ[μ.restrict E₁]
                fun _ => (μ.real E₁)⁻¹ * inner ℝ e₂ u := by
              filter_upwards [MeasureTheory.ae_restrict_of_ae
                  (MeasureTheory.Lp.coeFn_smul (μ.real E₁)⁻¹ (MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne u)),
                MeasureTheory.ae_restrict_of_ae (MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hE₁) (hμs := hE₁fin.ne) (c := u)),
                MeasureTheory.ae_restrict_mem hE₁] with t h1 h2 ht
              rw [h1, Pi.smul_apply, h2, Set.indicator_of_mem ht, inner_smul_right]
            rw [MeasureTheory.integral_congr_ae hcongr,
              MeasureTheory.setIntegral_const, smul_eq_mul, mul_inv_cancel_left₀ hμE₁_pos.ne']
          rw [h1]
        have hT'_off : (T' fu : Ω → H) =ᵐ[μ.restrict E₁ᶜ]
            E₂.indicator (fun _ => ((8 / μ.real E₂) * inner ℝ e₂ u) • e₁) := by
          dsimp only [T']
          let p1 := A.compLpL 1 μ (bandProj E₁ hE₁ fu)
          let p2 := (coeff fu) • MeasureTheory.indicatorConstLp 1 hE₂ hE₂fin.ne e₁
          filter_upwards [MeasureTheory.ae_restrict_of_ae (MeasureTheory.Lp.coeFn_add p1 p2),
            MeasureTheory.ae_restrict_of_ae (A.coeFn_compLpL (bandProj E₁ hE₁ fu)),
            MeasureTheory.ae_restrict_of_ae (bandProj_coeFn E₁ hE₁ fu),
            MeasureTheory.ae_restrict_of_ae (MeasureTheory.Lp.coeFn_smul (coeff fu) (MeasureTheory.indicatorConstLp 1 hE₂ hE₂fin.ne e₁)),
            MeasureTheory.ae_restrict_of_ae (MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hE₂) (hμs := hE₂fin.ne) (c := e₁)),
            MeasureTheory.ae_restrict_mem hE₁.compl] with t hadd hA hb hsm h2 ht1c
          change (p1 + p2) t = _
          rw [hadd, Pi.add_apply, hA, hb, Set.indicator_of_notMem ht1c,
            map_zero, zero_add, hsm, Pi.smul_apply, hcoeff_fu, h2]
          by_cases ht2 : t ∈ E₂
          · rw [Set.indicator_of_mem ht2, Set.indicator_of_mem ht2]
          · rw [Set.indicator_of_notMem ht2, smul_zero, Set.indicator_of_notMem ht2]
        have hcongr : ∫ t in E₁ᶜ, ‖(T' - S) fu t‖ ∂μ =
            ∫ t in E₁ᶜ, E₂.indicator (fun _ => (8 / μ.real E₂) * |inner ℝ e₂ u|) t ∂μ := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [MeasureTheory.ae_restrict_of_ae (MeasureTheory.Lp.coeFn_sub (T' fu) (S fu)),
            hT'_off, hS_zero] with t hsub hT hS
          change ‖(T' fu - S fu) t‖ = _
          rw [hsub, Pi.sub_apply, hT, hS, Pi.zero_apply, sub_zero]
          by_cases ht2 : t ∈ E₂
          · rw [Set.indicator_of_mem ht2, Set.indicator_of_mem ht2, norm_smul, he₁, mul_one,
              Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (by norm_num) hμE₂_pos)]
          · rw [Set.indicator_of_notMem ht2, norm_zero, Set.indicator_of_notMem ht2]
        rw [hcongr, MeasureTheory.integral_indicator hE₂, MeasureTheory.Measure.restrict_restrict hE₂,
          Set.inter_eq_left.mpr (show E₂ ⊆ E₁ᶜ from fun _ h2 h1 => Set.disjoint_left.mp hdisj h1 h2),
          MeasureTheory.setIntegral_const, smul_eq_mul]
        field_simp [hμE₂_pos.ne']
      linarith
    have hle := (T' - S).le_opNorm fu
    rw [hfu_norm, mul_one] at hle
    linarith
  have hq_pos : 0 < quotientNorm T' := lt_of_lt_of_le (by positivity) hq_ge
  calc secondNumericalIndex (Ω →₁[μ] H) ≤ numericalRadius T' / quotientNorm T' :=
        secondNumericalIndex_le_div hq_pos
    _ ≤ 9 / (7 * Real.sqrt (7 / 3)) :=
        div_le_div₀ (by norm_num) hv_le (by positivity) hq_ge
    _ = Real.sqrt (243 / 343) := by
        have h1 : (0 : ℝ) < Real.sqrt (7 / 3) := Real.sqrt_pos.mpr (by norm_num)
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 9 / (7 * Real.sqrt (7 / 3)))]
        congr 1
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 3)]
        norm_num

/-- Rank-1 case of Theorem 4.3 Part 3 (`CL-04`): if `Module.rank ℝ (Ω →₁[μ] ℝ) = 1` and
`[Nontrivial H]`, then `n'(L₁(μ, H)) = 1` (established internally via the linear isometric
equivalence `L₁(μ, H) ≃ₗᵢ[ℝ] H`). -/
theorem cl04_L1_rank_one {Ω H : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    (hL1 : Module.rank ℝ (Ω →₁[μ] ℝ) = 1) :
    secondNumericalIndex (Ω →₁[μ] H) = 1 := by
  have hnt : Nontrivial (Ω →₁[μ] ℝ) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h0 : Module.rank ℝ (Ω →₁[μ] ℝ) = 0 := rank_subsingleton' ℝ (Ω →₁[μ] ℝ)
    rw [h0] at hL1; exact zero_ne_one hL1
  -- Extract an atom `A` with `0 < μ A < ∞` such that every measurable finite-measure set agrees a.e. with `∅` or `A`.
  have hatom : ∃ A : Set Ω, MeasurableSet A ∧ 0 < μ A ∧ μ A < ∞ ∧
      ∀ s : Set Ω, MeasurableSet s → μ s < ∞ → μ s = 0 ∨ (μ (s \ A) = 0 ∧ μ (A \ s) = 0) := by
    obtain ⟨f₀, hf₀⟩ := exists_ne (0 : Ω →₁[μ] ℝ)
    have hpos_meas : 0 < μ {t : Ω | 0 < |f₀ t|} := by
      by_contra h0
      have hz : μ {t : Ω | 0 < |f₀ t|} = 0 := le_antisymm (not_lt.mp h0) zero_le
      have hae0 : (f₀ : Ω → ℝ) =ᵐ[μ] 0 :=
        MeasureTheory.ae_iff.mpr ((congrArg μ (Set.ext fun _ => abs_pos.symm)).trans hz)
      exact hf₀ (MeasureTheory.Lp.ext (hae0.trans (MeasureTheory.Lp.coeFn_zero ℝ 1 μ).symm))
    have hun : {t : Ω | 0 < |f₀ t|} = ⋃ n : ℕ, {t : Ω | 1 / ((n : ℝ) + 1) ≤ |f₀ t|} := by
      ext t; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · intro h; obtain ⟨n, hn⟩ := exists_nat_one_div_lt h; exact ⟨n, hn.le⟩
      · rintro ⟨n, hn⟩; exact lt_of_lt_of_le (by positivity) hn
    rw [hun] at hpos_meas
    obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < μ {t : Ω | 1 / ((n : ℝ) + 1) ≤ |f₀ t|} := by
      by_contra hall; push Not at hall
      exact hpos_meas.ne' (MeasureTheory.measure_iUnion_null fun n => le_antisymm (hall n) zero_le)
    let A := MeasureTheory.toMeasurable μ {t : Ω | 1 / ((n : ℝ) + 1) ≤ |f₀ t|}
    have hA : MeasurableSet A := MeasureTheory.measurableSet_toMeasurable μ _
    have hApos : 0 < μ A := lt_of_lt_of_le hn (MeasureTheory.measure_mono (MeasureTheory.subset_toMeasurable μ _))
    have hAfin : μ A < ∞ := by
      have hε : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := ENNReal.ofReal_pos.mpr (by positivity)
      have hmark := MeasureTheory.mul_meas_ge_le_lintegral₀ (μ := μ)
        (MeasureTheory.Lp.aestronglyMeasurable f₀).enorm (ENNReal.ofReal (1 / ((n : ℝ) + 1)))
      have hsub : {t : Ω | 1 / ((n : ℝ) + 1) ≤ |f₀ t|} ⊆ {t : Ω | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ‖f₀ t‖ₑ} := by
        intro t ht; simp only [Set.mem_setOf_eq] at ht ⊢
        rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal ht
      have hle1 : ENNReal.ofReal (1 / ((n : ℝ) + 1)) * μ A ≤
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) *
            μ {t : Ω | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ‖f₀ t‖ₑ} := by
        rw [MeasureTheory.measure_toMeasurable]
        exact mul_le_mul_of_nonneg_left (MeasureTheory.measure_mono hsub) zero_le
      have hle : ENNReal.ofReal (1 / ((n : ℝ) + 1)) * μ A < ∞ :=
        lt_of_le_of_lt (hle1.trans hmark) (MeasureTheory.L1.integrable_coeFn f₀).2
      by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop, ENNReal.mul_top hε.ne'] at hle; exact lt_irrefl _ hle
    -- No two disjoint measurable finite-measure sets can both have positive measure (else `rank ≥ 2`).
    have hnodisj : ∀ E₁ E₂ : Set Ω, MeasurableSet E₁ → MeasurableSet E₂ → Disjoint E₁ E₂ →
        μ E₁ < ∞ → μ E₂ < ∞ → μ E₁ = 0 ∨ μ E₂ = 0 := by
      intro E₁ E₂ hE₁ hE₂ hdisj h1fin h2fin
      by_contra hboth; push Not at hboth
      let f₁ : Ω →₁[μ] ℝ := MeasureTheory.indicatorConstLp 1 hE₁ h1fin.ne (1 : ℝ)
      let f₂ : Ω →₁[μ] ℝ := MeasureTheory.indicatorConstLp 1 hE₂ h2fin.ne (1 : ℝ)
      have hli : LinearIndependent ℝ ![f₁, f₂] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        let gcomb : Ω →₁[μ] ℝ := g 0 • f₁ + g 1 • f₂
        have h0 : gcomb = 0 := by simpa [gcomb, Fin.sum_univ_two] using hg
        have hae : (gcomb : Ω → ℝ) =ᵐ[μ] 0 := by
          rw [h0]; exact MeasureTheory.Lp.coeFn_zero ℝ 1 μ
        have hcomb : ∀ᵐ t ∂μ, g 0 * E₁.indicator (fun _ => (1 : ℝ)) t + g 1 * E₂.indicator (fun _ => (1 : ℝ)) t = 0 := by
          filter_upwards [hae, MeasureTheory.Lp.coeFn_add (g 0 • f₁) (g 1 • f₂),
            MeasureTheory.Lp.coeFn_smul (g 0) f₁, MeasureTheory.Lp.coeFn_smul (g 1) f₂,
            MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hE₁) (hμs := h1fin.ne) (c := (1 : ℝ)),
            MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hE₂) (hμs := h2fin.ne) (c := (1 : ℝ))] with t h0' ha hsm1 hsm2 hi1 hi2
          dsimp only [gcomb] at h0'
          rw [ha, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hi1, hi2, Pi.zero_apply] at h0'
          exact h0'
        have hg0 : g 0 = 0 := by
          by_contra hne
          have hsub : E₁ ⊆ {t : Ω | ¬ (g 0 * E₁.indicator (fun _ => (1 : ℝ)) t + g 1 * E₂.indicator (fun _ => (1 : ℝ)) t = 0)} := fun t ht1 => by
            have ht2 : t ∉ E₂ := Set.disjoint_left.mp hdisj ht1
            simp [ht1, ht2, hne]
          exact hboth.1 (le_antisymm ((MeasureTheory.measure_mono hsub).trans_eq (MeasureTheory.ae_iff.mp hcomb)) zero_le)
        have hg1 : g 1 = 0 := by
          by_contra hne
          have hsub : E₂ ⊆ {t : Ω | ¬ (g 0 * E₁.indicator (fun _ => (1 : ℝ)) t + g 1 * E₂.indicator (fun _ => (1 : ℝ)) t = 0)} := fun t ht2 => by
            have ht1 : t ∉ E₁ := Set.disjoint_right.mp hdisj ht2
            simp [ht1, ht2, hne]
          exact hboth.2 (le_antisymm ((MeasureTheory.measure_mono hsub).trans_eq (MeasureTheory.ae_iff.mp hcomb)) zero_le)
        intro i; fin_cases i; exacts [hg0, hg1]
      have hge2 : (2 : Cardinal) ≤ Module.rank ℝ (Ω →₁[μ] ℝ) := by
        have hcard := hli.cardinal_lift_le_rank
        rw [Cardinal.lift_uzero] at hcard
        simpa using hcard
      rw [hL1] at hge2
      exact not_lt_of_ge hge2 (by norm_num)
    refine ⟨A, hA, hApos, hAfin, fun s hs hμs => ?_⟩
    have hsA : μ (s \ A) = 0 := (hnodisj A (s \ A) hA (hs.diff hA) disjoint_sdiff_self_right hAfin
      (lt_of_le_of_lt (MeasureTheory.measure_mono Set.diff_subset) hμs)).resolve_left hApos.ne'
    rcases hnodisj (s ∩ A) (A \ s) (hs.inter hA) (hA.diff hs)
      (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.1)
      (lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_right) hAfin)
      (lt_of_le_of_lt (MeasureTheory.measure_mono Set.diff_subset) hAfin) with hsA0 | hAs0
    · left
      have hsub : s ⊆ (s ∩ A) ∪ (s \ A) := fun t ht => by by_cases h : t ∈ A <;> simp [ht, h]
      exact le_antisymm ((MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_union_le _ _).trans (by rw [hsA0, hsA, add_zero]))) zero_le
    · right; exact ⟨hsA, hAs0⟩
  obtain ⟨A, hA, hApos, hAfin, hatom_prop⟩ := hatom
  have hμA_pos : 0 < μ.real A := ENNReal.toReal_pos hApos.ne' hAfin.ne
  -- Build linear isometric equivalence `e : H ≃ₗᵢ[ℝ] (Ω →₁[μ] H)` sending `u ↦ (μ.real A)⁻¹ • 1_A • u`.
  let fwd : H →L[ℝ] (Ω →₁[μ] H) :=
    LinearMap.mkContinuous
      { toFun := fun u => (μ.real A)⁻¹ • MeasureTheory.indicatorConstLp 1 hA hAfin.ne u
        map_add' := fun u v => by rw [← MeasureTheory.indicatorConstLp_add, smul_add]
        map_smul' := fun r u => by
          have hsm : MeasureTheory.indicatorConstLp (μ := μ) 1 hA hAfin.ne (r • u) =
              r • MeasureTheory.indicatorConstLp (μ := μ) 1 hA hAfin.ne u := by
            rw [MeasureTheory.Lp.ext_iff]
            filter_upwards [MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hA) (hμs := hAfin.ne) (c := r • u),
              MeasureTheory.Lp.coeFn_smul r (MeasureTheory.indicatorConstLp (μ := μ) 1 hA hAfin.ne u),
              MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hA) (hμs := hAfin.ne) (c := u)] with t h1 h2 h3
            rw [h1, h2, Pi.smul_apply, h3]; by_cases ht : t ∈ A <;> simp [ht]
          rw [hsm, RingHom.id_apply, smul_comm] }
      1
      (fun u => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμA_pos),
          MeasureTheory.norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
        simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
        exact le_of_eq (by rw [mul_left_comm, inv_mul_cancel₀ hμA_pos.ne', mul_one]))
  have hfwd_norm : ∀ u : H, ‖fwd u‖ = ‖u‖ := fun u => by
    dsimp only [fwd]
    change ‖(μ.real A)⁻¹ • MeasureTheory.indicatorConstLp 1 hA hAfin.ne u‖ = ‖u‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμA_pos),
      MeasureTheory.norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
    rw [mul_left_comm, inv_mul_cancel₀ hμA_pos.ne', mul_one]
  let inv : (Ω →₁[μ] H) →L[ℝ] H :=
    LinearMap.mkContinuous
      { toFun := fun f => ∫ t in A, f t ∂μ
        map_add' := fun f g => by
          rw [← MeasureTheory.integral_add (MeasureTheory.L1.integrable_coeFn f).integrableOn (MeasureTheory.L1.integrable_coeFn g).integrableOn]
          exact MeasureTheory.setIntegral_congr_ae hA ((MeasureTheory.Lp.coeFn_add f g).mono fun t ht _ => by rw [ht, Pi.add_apply])
        map_smul' := fun r f => by
          rw [RingHom.id_apply, ← MeasureTheory.integral_smul]
          exact MeasureTheory.setIntegral_congr_ae hA ((MeasureTheory.Lp.coeFn_smul r f).mono fun t ht _ => by rw [ht, Pi.smul_apply]) }
      1
      (fun f => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [one_mul]
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
        rw [MeasureTheory.L1.norm_eq_integral_norm]
        exact MeasureTheory.setIntegral_le_integral (MeasureTheory.L1.integrable_coeFn f).norm
          (Filter.Eventually.of_forall fun _ => norm_nonneg _))
  have hleft_inv : ∀ u : H, inv (fwd u) = u := fun u => by
    dsimp only [inv, fwd]
    change ∫ t in A, ((μ.real A)⁻¹ • MeasureTheory.indicatorConstLp 1 hA hAfin.ne u) t ∂μ = u
    have hcongr : (fun t => ((μ.real A)⁻¹ • MeasureTheory.indicatorConstLp 1 hA hAfin.ne u) t) =ᵐ[μ.restrict A]
        fun _ => (μ.real A)⁻¹ • u := by
      filter_upwards [MeasureTheory.ae_restrict_of_ae
          (MeasureTheory.Lp.coeFn_smul (μ.real A)⁻¹
            (MeasureTheory.indicatorConstLp 1 hA hAfin.ne u)),
        MeasureTheory.ae_restrict_of_ae (MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hA) (hμs := hAfin.ne) (c := u)),
        MeasureTheory.ae_restrict_mem hA] with t h1 h2 ht
      rw [h1, Pi.smul_apply, h2, Set.indicator_of_mem ht]
    rw [MeasureTheory.integral_congr_ae hcongr,
      MeasureTheory.setIntegral_const, smul_smul, mul_inv_cancel₀ hμA_pos.ne', one_smul]
  have hright_inv : ∀ f : Ω →₁[μ] H, fwd (inv f) = f := by
    intro f
    refine MeasureTheory.Lp.induction (μ := μ) (p := 1) ENNReal.one_ne_top
      (motive := fun g => fwd (inv g) = g) ?_ ?_ ?_ f
    · intro c s hs hμs
      change fwd (inv (MeasureTheory.indicatorConstLp (μ := μ) 1 hs hμs.ne c)) =
        MeasureTheory.indicatorConstLp (μ := μ) 1 hs hμs.ne c
      rcases hatom_prop s hs hμs with hs0 | ⟨hsA, hAs⟩
      · have hEq0 : MeasureTheory.indicatorConstLp (μ := μ) 1 hs hμs.ne c = 0 := by
          rw [MeasureTheory.Lp.ext_iff]
          have hnot : ∀ᵐ t ∂μ, t ∉ s := MeasureTheory.ae_iff.mpr (by simpa using hs0)
          filter_upwards [MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hμs.ne) (c := c),
            MeasureTheory.Lp.coeFn_zero H 1 μ, hnot] with t h1 h2 h3
          rw [h1, h2, Pi.zero_apply, Set.indicator_of_notMem h3]
        rw [hEq0, map_zero, map_zero]
      · have hEq : MeasureTheory.indicatorConstLp (μ := μ) 1 hs hμs.ne c = fwd (μ.real A • c) := by
          have hfwd_val : fwd (μ.real A • c) =
              (μ.real A)⁻¹ • MeasureTheory.indicatorConstLp 1 hA hAfin.ne (μ.real A • c) := rfl
          rw [hfwd_val, MeasureTheory.Lp.ext_iff]
          have hn1 : ∀ᵐ t ∂μ, t ∉ s \ A :=
            MeasureTheory.ae_iff.mpr (by simp only [not_not, Set.setOf_mem_eq]; exact hsA)
          have hn2 : ∀ᵐ t ∂μ, t ∉ A \ s :=
            MeasureTheory.ae_iff.mpr (by simp only [not_not, Set.setOf_mem_eq]; exact hAs)
          filter_upwards [MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hμs.ne) (c := c),
            MeasureTheory.Lp.coeFn_smul (μ.real A)⁻¹ (MeasureTheory.indicatorConstLp 1 hA hAfin.ne (μ.real A • c)),
            MeasureTheory.indicatorConstLp_coeFn (p := 1) (hs := hA) (hμs := hAfin.ne) (c := μ.real A • c),
            hn1, hn2] with t h1 h2 h3 h4 h5
          rw [h1, h2, Pi.smul_apply, h3]
          by_cases hts : t ∈ s
          · have htA : t ∈ A := by by_contra h; exact h4 ⟨hts, h⟩
            simp [hts, htA, smul_smul, inv_mul_cancel₀ hμA_pos.ne']
          · have htA : t ∉ A := fun h => h5 ⟨h, hts⟩
            simp [hts, htA]
        rw [hEq, hleft_inv]
    · intro f₁ f₂ _ _ _ h1 h2; rw [map_add, map_add, h1, h2]
    · exact isClosed_eq (fwd.continuous.comp inv.continuous) continuous_id
  let eIso : H ≃ₗᵢ[ℝ] (Ω →₁[μ] H) :=
    { toFun := fwd
      invFun := inv
      map_add' := fwd.map_add
      map_smul' := fwd.map_smul
      left_inv := hleft_inv
      right_inv := hright_inv
      norm_map' := hfwd_norm }
  rw [← secondNumericalIndex_congr eIso]
  exact secondNumericalIndex_hilbert_eq_one

/-- Theorem 4.3 Part 3 (`CL-04`): for ANY positive measure space `(Ω, Σ, μ)` with
`2 ≤ Module.rank ℝ (Ω →₁[μ] ℝ)` and ANY finite-dimensional or separable infinite-dimensional real
Hilbert space `H` with `2 ≤ Module.rank ℝ H`, `n'(L₁(μ, H)) = √(243/343)`. -/
theorem cl04_L1_exact_index {Ω H : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H)
    (hL1 : (2 : Cardinal) ≤ Module.rank ℝ (Ω →₁[μ] ℝ)) :
    secondNumericalIndex (Ω →₁[μ] H) = Real.sqrt (243 / 343) := by
  refine le_antisymm (cl04_L1_upper_bound hL1 hH) ?_
  obtain ⟨_, _, P, _, _, hPv, _, hPres, _⟩ := cl04_L1_projection_and_residual (μ := μ) hH
  have hntH : Nontrivial H := by
    obtain ⟨e₁, _, he₁, _, _⟩ := exists_orthonormal_pair_of_rank_ge_two hH
    exact ⟨⟨e₁, 0, fun h => by rw [h, norm_zero] at he₁; norm_num at he₁⟩⟩
  have hntL1 : Nontrivial (Ω →₁[μ] H) := by
    obtain ⟨E₁, _, hE₁, _, _, hE₁pos, hE₁fin, _, _⟩ := exists_disjoint_pos_fin_of_rank_ge_two hL1
    obtain ⟨e₁, _, he₁, _, _⟩ := exists_orthonormal_pair_of_rank_ge_two hH
    refine ⟨⟨MeasureTheory.indicatorConstLp 1 hE₁ hE₁fin.ne e₁, 0, fun h => ?_⟩⟩
    have hn : ‖MeasureTheory.indicatorConstLp (μ := μ) 1 hE₁ hE₁fin.ne e₁‖ = 0 := by rw [h, norm_zero]
    rw [MeasureTheory.norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, he₁, one_mul] at hn
    simp only [ENNReal.toReal_one, div_one, Real.rpow_one] at hn
    have hpos : 0 < μ.real E₁ := ENNReal.toReal_pos hE₁pos.ne' hE₁fin.ne
    exact hpos.ne' hn
  have hlow := le_secondNumericalIndex_of_residual (X := Ω →₁[μ] H)
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 343 / 243))
    (fun U => ⟨P U, hPv U, hPres U⟩)
  have hinv : (Real.sqrt (343 / 243))⁻¹ = Real.sqrt (243 / 343) := by
    rw [← Real.sqrt_inv, inv_div]
  rwa [hinv] at hlow

/-- Corollary 4.4 (`CL-04` complex specialization): for every positive measure space `(Ω, Σ, μ)` with
`2 ≤ Module.rank ℝ (Ω →₁[μ] ℝ)`, the realified complex space `L₁(μ, ℂ)_ℝ` satisfies
`n'(L₁(μ, ℂ)_ℝ) = √(243/343)`. -/
theorem cl04_complex_L1 {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (hL1 : (2 : Cardinal) ≤ Module.rank ℝ (Ω →₁[μ] ℝ)) :
    secondNumericalIndex (Ω →₁[μ] ℂ) = Real.sqrt (243 / 343) := by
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
  exact cl04_L1_exact_index hC hL1

end SecondNumericalIndexHilbertFunctionSpaces
