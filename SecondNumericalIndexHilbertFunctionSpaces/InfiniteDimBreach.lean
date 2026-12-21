/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexHilbertFunctionSpaces.ContinuousMapLie
public import SecondNumericalIndexHilbertFunctionSpaces.SequenceSpaces
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Claims `CL-06(2)` and `CL-07`: Infinite-Dimensional Fibres on `C(K, H)`

Proves unconditionally:
- Theorem 5.2 (`cl06_infinite_dim_upper_half`): for every infinite compact Hausdorff `K` and
  every infinite-dimensional real inner product space `H`, `∃ T` with `v(T) = 1/2`,
  `quotientNorm T = 1`, `‖T‖ = 1`, hence `n'(C(K, H)) ≤ 1/2` (strictly separating
  `C(StoneCech ℕ, ℓ₂)` from `ℓ∞(ℕ, ℓ₂)` and `C(StoneCech ℕ, ℓ₂ᵈ)` for finite `d ≥ 2`).
- Theorem 5.3 (`cl07_strict_breach`): for every infinite-dimensional real inner product space `H`
  and every compact Hausdorff `K` with a non-isolated `G_δ` point `t₀`, `∃ T` with `v(T) = 1` and
  `quotientNorm T ≥ √2762 / 25 > 2`, whence `n'(C(K, H)) ≤ 25 / √2762 < 0.4757 < 1/2`
  (including `c(ℓ₂) = C(OnePoint ℕ, ℓ₂)` and `C([0, 1], ℓ₂)`).
- Theorem 5.4 (`cl07_c_l2_positivity`): strict positivity via corner-chopping SOT approximation,
  `n'(C(OnePoint ℕ, ℓ₂)) ≥ 1 / (√(343/243) + √2 * (√(343/243) + 1)) > 2335 / 10000 > 0`.
-/

@[expose] public section

namespace SecondNumericalIndexHilbertFunctionSpaces

section OrthonormalBessel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Real square monotonicity helper (`a ^ 2 ≤ b ^ 2` with `0 ≤ b` implies `a ≤ b`). -/
private theorem le_of_sq_le_sq_real {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
  by_contra hgt
  have hlt : b < a := not_le.mp hgt
  have hmul : b * b < a * a := mul_lt_mul'' hlt hlt hb hb
  linarith [sq a, sq b]

/-- Two-vector Bessel inequality without completeness. -/
private theorem bessel_pair_sq_inner {e₁ e₂ : H} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) (u : H) :
    (inner ℝ e₁ u) ^ 2 + (inner ℝ e₂ u) ^ 2 ≤ ‖u‖ ^ 2 := by
  have hnn : 0 ≤ ‖u - ((inner ℝ e₁ u) • e₁ + (inner ℝ e₂ u) • e₂)‖ ^ 2 := sq_nonneg _
  have hexp : ‖u - ((inner ℝ e₁ u) • e₁ + (inner ℝ e₂ u) • e₂)‖ ^ 2 =
      ‖u‖ ^ 2 - (inner ℝ e₁ u) ^ 2 - (inner ℝ e₂ u) ^ 2 := by
    rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, h1, h2, mul_one, mul_one, sq_abs, sq_abs,
      inner_add_right, inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, h12, real_inner_comm u e₁, real_inner_comm u e₂]
    ring
  linarith

/-- Finite Bessel inequality for an orthonormal sequence `e : ℕ → H`. -/
theorem bessel_finset_le {e : ℕ → H} (he_norm : ∀ n, ‖e n‖ = 1)
    (he_orth : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0) (s : Finset ℕ) (y : H) :
    ∑ k ∈ s, (inner ℝ (e k) y) ^ 2 ≤ ‖y‖ ^ 2 := by
  set p := ∑ k ∈ s, (inner ℝ (e k) y) • e k
  have hnn : 0 ≤ ‖y - p‖ ^ 2 := sq_nonneg _
  have hp_norm : ‖p‖ ^ 2 = ∑ k ∈ s, (inner ℝ (e k) y) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [p]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [inner_sum, Finset.sum_eq_single k]
    · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        he_norm k]; ring
    · intro j _ hjk
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, he_orth k j hjk.symm]; ring
    · intro h; exact absurd hk h
  have hyp : inner ℝ y p = ∑ k ∈ s, (inner ℝ (e k) y) ^ 2 := by
    dsimp only [p]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right, real_inner_comm y (e k)]; ring
  rw [norm_sub_sq_real, hyp, hp_norm] at hnn
  linarith

/-- Weak nullity of an orthonormal sequence: `⟪e n, y⟫ → 0` as `n → ∞`. -/
theorem tendsto_inner_orthonormal_zero {e : ℕ → H} (he_norm : ∀ n, ‖e n‖ = 1)
    (he_orth : ∀ m n, m ≠ n → inner ℝ (e m) (e n) = 0) (y : H) :
    Filter.Tendsto (fun n : ℕ => inner ℝ (e n) y) Filter.atTop (nhds 0) := by
  have hsum : Summable (fun n : ℕ => (inner ℝ (e n) y) ^ 2) :=
    summable_of_sum_range_le (fun _ => sq_nonneg _)
      (fun N => bessel_finset_le he_norm he_orth (Finset.range N) y)
  have hsq : Filter.Tendsto (fun n : ℕ => (inner ℝ (e n) y) ^ 2) Filter.atTop (nhds 0) :=
    hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at hsq ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hsq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
  rw [Real.dist_eq, sub_zero]
  nlinarith [sq_abs (inner ℝ (e n) y), abs_nonneg (inner ℝ (e n) y)]

end OrthonormalBessel

/-! ### Theorem 5.2 (`CL-06(2)`): Universal `n'(C(K, H)) ≤ 1/2` for Infinite `K`, Infinite-Dim `H` -/

section Theorem52

variable {K H : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [T2Space K] in
/-- Every infinite compact space has a non-isolated point. -/
private theorem exists_nonisolated_of_infinite_compact [Infinite K] :
    ∃ p : K, ¬ IsOpen ({p} : Set K) := by
  by_contra hall
  push Not at hall
  have hcov : (Set.univ : Set K) ⊆ ⋃ p : K, ({p} : Set K) := fun t _ =>
    Set.mem_iUnion.mpr ⟨t, rfl⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun p : K => ({p} : Set K)) hall hcov
  have huniv : (Set.univ : Set K) ⊆ (S : Set K) := fun t ht => by
    have hmem := hS ht
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hmem
    rcases hmem with ⟨p, hpS, rfl⟩
    exact hpS
  have hfin : (Set.univ : Set K).Finite := S.finite_toSet.subset huniv
  exact Set.infinite_univ hfin

/-- Infinite sequence of pairwise disjoint nonempty open sets `U n` with points `t n ∈ U n` in
any infinite compact Hausdorff space `K`. -/
private theorem exists_disjoint_open_seq [Infinite K] :
    ∃ (t : ℕ → K) (U : ℕ → Set K),
      (∀ n, IsOpen (U n)) ∧
      (∀ n, t n ∈ U n) ∧
      ∀ m n, m ≠ n → Disjoint (U m) (U n) := by
  obtain ⟨p, hp⟩ := exists_nonisolated_of_infinite_compact (K := K)
  have hstep : ∀ (W : Set K), IsOpen W → p ∈ W →
      ∃ (x : K) (U W' : Set K), IsOpen U ∧ IsOpen W' ∧ x ∈ U ∧ p ∈ W' ∧
        U ⊆ W ∧ W' ⊆ W ∧ Disjoint U W' := by
    intro W hW hpW
    have hex : ∃ x ∈ W, x ≠ p := by
      by_contra hnone
      push Not at hnone
      have heq : W = {p} := Set.ext fun y =>
        ⟨fun hy => hnone y hy, fun hy => by rw [Set.mem_singleton_iff.mp hy]; exact hpW⟩
      exact hp (heq ▸ hW)
    obtain ⟨x, hxW, hxp⟩ := hex
    obtain ⟨U₀, W₀, hU₀, hW₀, hxU₀, hpW₀, hdisj⟩ := t2_separation hxp
    exact ⟨x, U₀ ∩ W, W₀ ∩ W, hU₀.inter hW, hW₀.inter hW, ⟨hxU₀, hxW⟩, ⟨hpW₀, hpW⟩,
      Set.inter_subset_right, Set.inter_subset_right,
      hdisj.mono Set.inter_subset_left Set.inter_subset_left⟩
  let State := {W : Set K // IsOpen W ∧ p ∈ W}
  let nextState : State → (K × Set K × State) := fun W =>
    let x := Classical.choose (hstep W.1 W.2.1 W.2.2)
    let h1 := Classical.choose_spec (hstep W.1 W.2.1 W.2.2)
    let U := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let W' := Classical.choose h2
    let h3 := Classical.choose_spec h2
    (x, U, ⟨W', h3.2.1, h3.2.2.2.1⟩)
  let seqW : ℕ → State :=
    Nat.rec ⟨Set.univ, isOpen_univ, trivial⟩ (fun _ st => (nextState st).2.2)
  let t : ℕ → K := fun n => (nextState (seqW n)).1
  let U : ℕ → Set K := fun n => (nextState (seqW n)).2.1
  have hspec : ∀ n, IsOpen (U n) ∧ t n ∈ U n ∧ U n ⊆ (seqW n).1 ∧
      (seqW (n + 1)).1 ⊆ (seqW n).1 ∧ Disjoint (U n) (seqW (n + 1)).1 := by
    intro n
    set W := seqW n
    let h1 := Classical.choose_spec (hstep W.1 W.2.1 W.2.2)
    let h2 := Classical.choose_spec h1
    let h3 := Classical.choose_spec h2
    exact ⟨h3.1, h3.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2⟩
  have hW_anti : ∀ {m n : ℕ}, m ≤ n → (seqW n).1 ⊆ (seqW m).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact (hspec k).2.2.2.1.trans ih
  refine ⟨t, U, fun n => (hspec n).1, fun n => (hspec n).2.1, fun m n hmn => ?_⟩
  wlog hlt : m < n generalizing m n
  · exact (this n m hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
  have hsub : U n ⊆ (seqW (m + 1)).1 := (hspec n).2.2.1.trans (hW_anti (Nat.succ_le_of_lt hlt))
  exact (hspec m).2.2.2.2.mono_right hsub

end Theorem52

/-- Theorem 5.2 (`CL-06(2)`): for every infinite compact Hausdorff `K` and every
infinite-dimensional real inner product space `H`, there exists `T : C(K, H) →L[ℝ] C(K, H)` with
`v(T) = 1/2`, `quotientNorm T = 1`, and `‖T‖ = 1`, whence `n'(C(K, H)) ≤ 1/2`. -/
theorem cl06_infinite_dim_upper_half {K H : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [Infinite K] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hinf : ¬ FiniteDimensional ℝ H) :
    (∃ T : C(K, H) →L[ℝ] C(K, H),
      numericalRadius T = 1 / 2 ∧ quotientNorm T = 1 ∧ ‖T‖ = 1) ∧
    secondNumericalIndex C(K, H) ≤ 1 / 2 := by
  obtain ⟨t, U, hUopen, htU, hUdisj⟩ := exists_disjoint_open_seq (K := K)
  obtain ⟨e, he_norm, he_orth⟩ := exists_orthonormal_seq_of_infinite_dim (H := H) hinf
  have hbump_ex : ∀ n : ℕ, ∃ ψ : C(K, ℝ),
      ψ (t n) = 1 ∧ (∀ s, s ∉ U n → ψ s = 0) ∧ ∀ s, 0 ≤ ψ s ∧ ψ s ≤ 1 := by
    intro n
    have hdisj : Disjoint ((U n)ᶜ : Set K) ({t n} : Set K) := by
      rw [Set.disjoint_singleton_right]; exact fun h => h (htU n)
    obtain ⟨f, hf0, hf1, hfIcc⟩ :=
      exists_continuous_zero_one_of_isClosed (hUopen n).isClosed_compl isClosed_singleton hdisj
    exact ⟨f, hf1 rfl, fun s hs => hf0 hs, fun s => ⟨(hfIcc s).1, (hfIcc s).2⟩⟩
  choose ψ hψ1 hψ0 hψ01 using hbump_ex
  let φ : ℕ → C(K, ℝ) := fun n =>
    ⟨fun s => max 0 (2 * ψ n s - 1),
      continuous_const.max ((continuous_const.mul (ψ n).continuous).sub continuous_const)⟩
  let F : ℕ → Set K := fun n => {s : K | (1 / 2 : ℝ) ≤ ψ n s}
  have hFclosed : ∀ n, IsClosed (F n) := fun n => isClosed_le continuous_const (ψ n).continuous
  have hFsub : ∀ n, F n ⊆ U n := fun n s hs => by
    by_contra hnot
    have h0 := hψ0 n s hnot
    change (1 / 2 : ℝ) ≤ ψ n s at hs
    linarith
  have hφ01 : ∀ n s, 0 ≤ φ n s ∧ φ n s ≤ 1 := fun n s =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [(hψ01 n s).2])⟩
  have hφ_at : ∀ n, φ n (t n) = 1 := fun n => by
    change max 0 (2 * ψ n (t n) - 1) = 1; rw [hψ1 n]; norm_num
  have hφ_out : ∀ n s, s ∉ F n → φ n s = 0 := fun n s hs => by
    change max 0 (2 * ψ n s - 1) = 0
    have hlt : ψ n s < 1 / 2 := not_le.mp hs
    exact max_eq_left (by linarith)
  have hφ_disj : ∀ {m n : ℕ} {s : K}, m ≠ n → φ m s ≠ 0 → φ n s = 0 := by
    intro m n s hmn hm
    have hsm : s ∈ F m := by by_contra h; exact hm (hφ_out m s h)
    have hsn : s ∉ F n := fun h => Set.disjoint_left.mp (hUdisj m n hmn) (hFsub m hsm) (hFsub n h)
    exact hφ_out n s hsn
  let coeff : C(K, H) → K → ℝ := fun x s => ∑' n : ℕ, φ n s * inner ℝ (e (n + 1)) (x s)
  have hcoeff_on : ∀ (x : C(K, H)) (n : ℕ) (s : K), s ∈ U n →
      coeff x s = φ n s * inner ℝ (e (n + 1)) (x s) := by
    intro x n s hs
    dsimp only [coeff]
    rw [tsum_eq_single n]
    intro m hm
    have hnotF : s ∉ F m := fun h => Set.disjoint_left.mp (hUdisj m n hm) (hFsub m h) hs
    rw [hφ_out m s hnotF, zero_mul]
  have hcoeff_out : ∀ (x : C(K, H)) (s : K), (∀ n, s ∉ U n) → coeff x s = 0 := by
    intro x s hs
    dsimp only [coeff]
    rw [tsum_eq_sum (s := (∅ : Finset ℕ)) fun n _ => by
      rw [hφ_out n s (fun h => hs n (hFsub n h)), zero_mul], Finset.sum_empty]
  have hcoeff_le : ∀ (x : C(K, H)) (s : K), |coeff x s| ≤ ‖x s‖ := by
    intro x s
    by_cases hex : ∃ n : ℕ, s ∈ U n
    · obtain ⟨n, hn⟩ := hex
      rw [hcoeff_on x n s hn, abs_mul, abs_of_nonneg (hφ01 n s).1]
      calc φ n s * |inner ℝ (e (n + 1)) (x s)|
          ≤ 1 * (‖e (n + 1)‖ * ‖x s‖) :=
            mul_le_mul (hφ01 n s).2 (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
        _ = ‖x s‖ := by rw [he_norm (n + 1), one_mul, one_mul]
    · push Not at hex
      rw [hcoeff_out x s hex, abs_zero]
      exact norm_nonneg _
  have hcoeff_cont : ∀ x : C(K, H), Continuous (coeff x) := by
    intro x
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hex : ∃ n : ℕ, s ∈ U n
    · obtain ⟨n, hn⟩ := hex
      have hloc : ContinuousAt (fun r => φ n r * inner ℝ (e (n + 1)) (x r)) s :=
        ((φ n).continuous.mul (continuous_const.inner x.continuous)).continuousAt
      refine hloc.congr ?_
      filter_upwards [(hUopen n).mem_nhds hn] with r hr
      exact (hcoeff_on x n r hr).symm
    · push Not at hex
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have h0 : coeff x s = 0 := hcoeff_out x s hex
      have hx_cont := (Metric.tendsto_nhds.mp (x.continuous.continuousAt (x := s))) (ε / 2) (by linarith)
      have hbess := tendsto_inner_orthonormal_zero he_norm he_orth (x s)
      rw [Metric.tendsto_atTop] at hbess
      obtain ⟨N, hN⟩ := hbess (ε / 2) (by linarith)
      let bad : Set K := ⋃ n ∈ Finset.range N, F n
      have hbad_closed : IsClosed bad :=
        isClosed_biUnion_finset fun n _ => hFclosed n
      have hs_not_bad : s ∉ bad := by
        simp only [bad, Set.mem_iUnion, exists_prop]
        rintro ⟨n, _, hFn⟩
        exact hex n (hFsub n hFn)
      filter_upwards [hx_cont, hbad_closed.isOpen_compl.mem_nhds hs_not_bad] with r hrx hrnb
      rw [Real.dist_eq, h0, sub_zero]
      rw [dist_eq_norm] at hrx
      by_cases hrU : ∃ n : ℕ, r ∈ F n
      · obtain ⟨n, hn⟩ := hrU
        have hnN : N ≤ n := by
          by_contra hlt
          have hmem : r ∈ bad := Set.mem_biUnion (Finset.mem_range.mpr (not_le.mp hlt)) hn
          exact hrnb hmem
        rw [hcoeff_on x n r (hFsub n hn), abs_mul, abs_of_nonneg (hφ01 n r).1]
        have hsplit : inner ℝ (e (n + 1)) (x r) =
            inner ℝ (e (n + 1)) (x r - x s) + inner ℝ (e (n + 1)) (x s) := by
          rw [inner_sub_right]; ring
        have h1 : |inner ℝ (e (n + 1)) (x r - x s)| < ε / 2 :=
          (abs_real_inner_le_norm _ _).trans_lt (by rw [he_norm (n + 1), one_mul]; exact hrx)
        have h2 : |inner ℝ (e (n + 1)) (x s)| < ε / 2 := by
          have := hN (n + 1) (by omega)
          rwa [Real.dist_eq, sub_zero] at this
        have h3 : |inner ℝ (e (n + 1)) (x r)| < ε := by
          rw [hsplit]; exact (abs_add_le _ _).trans_lt (by linarith)
        exact (mul_le_of_le_one_left (abs_nonneg _) (hφ01 n r).2).trans_lt h3
      · push Not at hrU
        have hzero : coeff x r = 0 := by
          dsimp only [coeff]
          rw [tsum_eq_sum (s := (∅ : Finset ℕ)) fun n _ => by
            rw [hφ_out n r (hrU n), zero_mul], Finset.sum_empty]
        rw [hzero, abs_zero]; exact hε
  let T : C(K, H) →L[ℝ] C(K, H) :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨fun s => coeff x s • e 0, (hcoeff_cont x).smul continuous_const⟩
        map_add' := fun x y => by
          ext s
          change coeff (x + y) s • e 0 = coeff x s • e 0 + coeff y s • e 0
          rw [← add_smul]
          congr 1
          by_cases hex : ∃ n : ℕ, s ∈ U n
          · obtain ⟨n, hn⟩ := hex
            rw [hcoeff_on (x + y) n s hn, hcoeff_on x n s hn, hcoeff_on y n s hn]
            change φ n s * inner ℝ (e (n + 1)) (x s + y s) = _
            rw [inner_add_right]; ring
          · push Not at hex
            rw [hcoeff_out (x + y) s hex, hcoeff_out x s hex, hcoeff_out y s hex, add_zero]
        map_smul' := fun c x => by
          ext s
          change coeff (c • x) s • e 0 = c • (coeff x s • e 0)
          rw [smul_smul]
          congr 1
          by_cases hex : ∃ n : ℕ, s ∈ U n
          · obtain ⟨n, hn⟩ := hex
            rw [hcoeff_on (c • x) n s hn, hcoeff_on x n s hn]
            change φ n s * inner ℝ (e (n + 1)) (c • x s) = _
            rw [inner_smul_right]; ring
          · push Not at hex
            rw [hcoeff_out (c • x) s hex, hcoeff_out x s hex, mul_zero] }
      1
      (fun x => by
        rw [one_mul]
        refine (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun s => ?_
        change ‖coeff x s • e 0‖ ≤ ‖x‖
        rw [norm_smul, Real.norm_eq_abs, he_norm 0, mul_one]
        exact (hcoeff_le x s).trans (ContinuousMap.norm_coe_le_norm x s))
  have hTnorm_le : ‖T‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hvT_le : numericalRadius T ≤ 1 / 2 := by
    have hinn : ∀ (x : C(K, H)) (s : K), |inner ℝ (x s) (T x s)| ≤ (1 / 2 : ℝ) * ‖x s‖ ^ 2 := by
      intro x s
      change |inner ℝ (x s) (coeff x s • e 0)| ≤ _
      rw [inner_smul_right, real_inner_comm (e 0) (x s)]
      by_cases hex : ∃ n : ℕ, s ∈ U n
      · obtain ⟨n, hn⟩ := hex
        rw [hcoeff_on x n s hn]
        have hbess := bessel_pair_sq_inner (he_norm 0) (he_norm (n + 1))
          (he_orth 0 (n + 1) (Nat.zero_ne_add_one n)) (x s)
        have h1 : |φ n s * inner ℝ (e (n + 1)) (x s) * inner ℝ (e 0) (x s)| ≤
            |inner ℝ (e (n + 1)) (x s)| * |inner ℝ (e 0) (x s)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hφ01 n s).1]
          have hle := mul_le_mul_of_nonneg_right (hφ01 n s).2 (abs_nonneg (inner ℝ (e (n + 1)) (x s)))
          rw [one_mul] at hle
          exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        have hamgm : |inner ℝ (e (n + 1)) (x s)| * |inner ℝ (e 0) (x s)| ≤
            ((inner ℝ (e (n + 1)) (x s)) ^ 2 + (inner ℝ (e 0) (x s)) ^ 2) / 2 := by
          nlinarith [sq_nonneg (|inner ℝ (e (n + 1)) (x s)| - |inner ℝ (e 0) (x s)|),
            sq_abs (inner ℝ (e (n + 1)) (x s)), sq_abs (inner ℝ (e 0) (x s))]
        linarith
      · push Not at hex
        rw [hcoeff_out x s hex, zero_mul, abs_zero]; positivity
    refine numericalRadius_le_of_norm_id_add_smul_le (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_le_one
      (fun r hr => ?_) (fun r hr => ?_)
    · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
      refine (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mpr fun s => ?_
      have hsq : ‖x s + r • T x s‖ ^ 2 ≤
          (Real.sqrt (1 + 2 * (1 / 2) * r + 1 * r ^ 2) * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), norm_add_sq_real, real_inner_smul_right,
          norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
        have hxs : ‖x s‖ ^ 2 ≤ ‖x‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm x s) 2
        have hTxs : ‖T x s‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          change ‖coeff x s • e 0‖ ^ 2 ≤ ‖x‖ ^ 2
          rw [norm_smul, Real.norm_eq_abs, he_norm 0, mul_one]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hcoeff_le x s).trans (ContinuousMap.norm_coe_le_norm x s)) 2
        have hhi : inner ℝ (x s) (T x s) ≤ (1 / 2 : ℝ) * ‖x s‖ ^ 2 := (abs_le.mp (hinn x s)).2
        nlinarith [sq_nonneg r]
      change ‖x s + r • T x s‖ ≤ Real.sqrt (1 + 2 * (1 / 2) * r + 1 * r ^ 2) * ‖x‖
      exact le_of_sq_le_sq_real hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))
    · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
      refine (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mpr fun s => ?_
      have hsq : ‖x s - r • T x s‖ ^ 2 ≤
          (Real.sqrt (1 + 2 * (1 / 2) * r + 1 * r ^ 2) * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), norm_sub_sq_real, real_inner_smul_right,
          norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
        have hxs : ‖x s‖ ^ 2 ≤ ‖x‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm x s) 2
        have hTxs : ‖T x s‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          change ‖coeff x s • e 0‖ ^ 2 ≤ ‖x‖ ^ 2
          rw [norm_smul, Real.norm_eq_abs, he_norm 0, mul_one]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hcoeff_le x s).trans (ContinuousMap.norm_coe_le_norm x s)) 2
        have hlo : -((1 / 2 : ℝ) * ‖x s‖ ^ 2) ≤ inner ℝ (x s) (T x s) := (abs_le.mp (hinn x s)).1
        nlinarith [sq_nonneg r]
      change ‖x s - r • T x s‖ ≤ Real.sqrt (1 + 2 * (1 / 2) * r + 1 * r ^ 2) * ‖x‖
      exact le_of_sq_le_sq_real hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))
  have hvT_ge : 1 / 2 ≤ numericalRadius T := by
    set u0 := (1 / Real.sqrt 2 : ℝ) • (e 0 + e 1)
    have hu0 : ‖u0‖ = 1 := by
      have hsq : ‖u0‖ ^ 2 = 1 := by
        dsimp only [u0]
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_add_sq_real, he_norm 0, he_norm 1,
          he_orth 0 1 (by norm_num)]
        norm_num
      nlinarith [norm_nonneg u0]
    have hpair : IsNormingPair (ContinuousMap.const K u0) (evalInnerDual (t 0) u0) := by
      refine ⟨le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun _ => hu0.le) ?_,
        evalInnerDual_norm (t 0) hu0, ?_⟩
      · calc (1 : ℝ) = ‖ContinuousMap.const K u0 (t 0)‖ := hu0.symm
          _ ≤ ‖ContinuousMap.const K u0‖ := ContinuousMap.norm_coe_le_norm _ (t 0)
      · simp [evalInnerDual_apply, hu0]
    have hle := le_numericalRadius T hpair
    have hval : evalInnerDual (t 0) u0 (T (ContinuousMap.const K u0)) = 1 / 2 := by
      change inner ℝ u0 (coeff (ContinuousMap.const K u0) (t 0) • e 0) = 1 / 2
      rw [hcoeff_on _ 0 (t 0) (htU 0), hφ_at 0, one_mul, inner_smul_right]
      have h0 : inner ℝ u0 (e 0) = 1 / Real.sqrt 2 := by
        dsimp only [u0]
        rw [inner_smul_left, inner_add_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          he_norm 0, he_orth 1 0 (by norm_num)]; ring
      have h1 : inner ℝ (e 1) u0 = 1 / Real.sqrt 2 := by
        dsimp only [u0]
        rw [inner_smul_right, inner_add_right, he_orth 1 0 (by norm_num), real_inner_self_eq_norm_sq,
          he_norm 1]; ring
      rw [h0]
      change inner ℝ (e 1) u0 * (1 / Real.sqrt 2) = 1 / 2
      rw [h1]
      have : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / (Real.sqrt 2) ^ 2 := by ring
      rw [this, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hval, abs_of_nonneg (by norm_num)] at hle
    exact hle
  have hqT_ge : 1 ≤ quotientNorm T := by
    refine le_quotientNorm fun S hS => ?_
    obtain ⟨L, _, hsot, hskew, hSL⟩ := (cl06_lie_algebra S).mp hS
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hcov : (Set.univ : Set K) ⊆ ⋃ s : K, {r : K | ‖L r (e 0) - L s (e 0)‖ < ε / 2} :=
      fun r _ => Set.mem_iUnion.mpr ⟨r, by simpa using half_pos hε⟩
    have hopen : ∀ s : K, IsOpen {r : K | ‖L r (e 0) - L s (e 0)‖ < ε / 2} := fun s =>
      isOpen_lt ((hsot (e 0)).sub continuous_const).norm continuous_const
    obtain ⟨Fset, hFcov⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
    have hev : ∀ s ∈ Fset, ∀ᶠ n : ℕ in Filter.atTop,
        |inner ℝ (e (n + 1)) (L s (e 0))| < ε / 2 := fun s _ => by
      have htend := (tendsto_inner_orthonormal_zero he_norm he_orth (L s (e 0))).comp
        (Filter.tendsto_add_atTop_nat 1)
      rw [Metric.tendsto_atTop] at htend
      obtain ⟨N, hN⟩ := htend (ε / 2) (by linarith)
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by
        simpa [Real.dist_eq, sub_zero] using hN n hn⟩
    rw [← Filter.eventually_all_finset] at hev
    obtain ⟨n, hn⟩ := hev.exists
    have htmem := hFcov (Set.mem_univ (t n))
    simp only [Set.mem_iUnion, exists_prop] at htmem
    obtain ⟨s, hsF, hts⟩ := htmem
    have hsmall : |inner ℝ (e (n + 1)) (L (t n) (e 0))| < ε := by
      have hsplit : inner ℝ (e (n + 1)) (L (t n) (e 0)) =
          inner ℝ (e (n + 1)) (L (t n) (e 0) - L s (e 0)) + inner ℝ (e (n + 1)) (L s (e 0)) := by
        rw [inner_sub_right]; ring
      rw [hsplit]
      have h1 : |inner ℝ (e (n + 1)) (L (t n) (e 0) - L s (e 0))| < ε / 2 :=
        (abs_real_inner_le_norm _ _).trans_lt (by rw [he_norm (n + 1), one_mul]; exact hts)
      exact (abs_add_le _ _).trans_lt (by linarith [hn s hsF])
    let x := ContinuousMap.const K (e (n + 1))
    have hxnorm : ‖x‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun _ => (he_norm (n + 1)).le
    have heval : inner ℝ (e 0) ((T - S) x (t n)) = 1 + inner ℝ (e (n + 1)) (L (t n) (e 0)) := by
      change inner ℝ (e 0) (coeff x (t n) • e 0 - S x (t n)) = _
      rw [hcoeff_on x n (t n) (htU n), hφ_at n, one_mul, hSL x (t n)]
      change inner ℝ (e 0) (inner ℝ (e (n + 1)) (e (n + 1)) • e 0 - L (t n) (e (n + 1))) = _
      rw [real_inner_self_eq_norm_sq, he_norm (n + 1), one_pow, one_smul, inner_sub_right,
        real_inner_self_eq_norm_sq, he_norm 0, one_pow, hskew (t n) (e 0) (e (n + 1)),
        sub_neg_eq_add, real_inner_comm (L (t n) (e 0)) (e (n + 1))]
    have hbound : |1 + inner ℝ (e (n + 1)) (L (t n) (e 0))| ≤ ‖T - S‖ := by
      rw [← heval]
      calc |inner ℝ (e 0) ((T - S) x (t n))|
          ≤ ‖e 0‖ * ‖(T - S) x (t n)‖ := abs_real_inner_le_norm _ _
        _ = ‖(T - S) x (t n)‖ := by rw [he_norm 0, one_mul]
        _ ≤ ‖(T - S) x‖ := ContinuousMap.norm_coe_le_norm _ (t n)
        _ ≤ ‖T - S‖ * ‖x‖ := (T - S).le_opNorm x
        _ ≤ ‖T - S‖ * 1 := mul_le_mul_of_nonneg_left hxnorm (norm_nonneg (T - S))
        _ = ‖T - S‖ := mul_one _
    linarith [(abs_lt.mp hsmall).1, le_abs_self (1 + inner ℝ (e (n + 1)) (L (t n) (e 0)))]
  have hqT_eq : quotientNorm T = 1 :=
    le_antisymm ((quotientNorm_le_norm T).trans hTnorm_le) hqT_ge
  have hTnorm_eq : ‖T‖ = 1 :=
    le_antisymm hTnorm_le (hqT_ge.trans (quotientNorm_le_norm T))
  have hvT_eq : numericalRadius T = 1 / 2 := le_antisymm hvT_le hvT_ge
  exact ⟨⟨T, hvT_eq, hqT_eq, hTnorm_eq⟩, (secondNumericalIndex_le hqT_eq).trans hvT_eq.le⟩

/-! ### Theorem 5.3 (`CL-07(1)`): Strict Breach `n'(C(K, H)) ≤ 25 / √2762 < 0.4757 < 1/2` -/

section Theorem53

variable {K H : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem exists_gdelta_sep {t₀ : K} (hg : IsGδ ({t₀} : Set K)) :
    ∃ p : C(K, ℝ), (∀ t, 0 ≤ p t ∧ p t ≤ 1) ∧ ∀ t, p t = 0 ↔ t = t₀ := by
  rw [isGδ_iff_eq_iInter_nat] at hg
  obtain ⟨W, hWopen, hWinter⟩ := hg
  have hpick : ∀ n : ℕ, ∃ pₙ : C(K, ℝ),
      pₙ t₀ = 0 ∧ (∀ t, t ∉ W n → pₙ t = 1) ∧ ∀ t, 0 ≤ pₙ t ∧ pₙ t ≤ 1 := by
    intro n
    have ht₀W : t₀ ∈ W n := Set.mem_iInter.mp (hWinter ▸ Set.mem_singleton t₀) n
    have hdisj : Disjoint ({t₀} : Set K) (W n)ᶜ := by
      rw [Set.disjoint_singleton_left]; exact fun h => h ht₀W
    obtain ⟨f, hf0, hf1, hfIcc⟩ :=
      exists_continuous_zero_one_of_isClosed isClosed_singleton (hWopen n).isClosed_compl hdisj
    exact ⟨f, hf0 rfl, fun t ht => hf1 ht, fun t => ⟨(hfIcc t).1, (hfIcc t).2⟩⟩
  choose pₙ hpₙ0 hpₙ1 hpₙ01 using hpick
  have hgeom : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ (n + 1))) :=
    (summable_nat_add_iff 1).mpr summable_geometric_two
  have hcont : Continuous (fun t : K => ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * pₙ n t) :=
    continuous_tsum (fun n => continuous_const.mul (pₙ n).continuous) hgeom fun n t => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hpₙ01 n t).1]
      exact mul_le_of_le_one_right (by positivity) (hpₙ01 n t).2
  refine ⟨⟨fun t => ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * pₙ n t, hcont⟩, fun t => ?_, fun t => ?_⟩
  · have hsumm : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * pₙ n t) :=
      hgeom.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hpₙ01 n t).1)
        (fun n => mul_le_of_le_one_right (by positivity) (hpₙ01 n t).2)
    refine ⟨tsum_nonneg fun n => mul_nonneg (by positivity) (hpₙ01 n t).1, ?_⟩
    calc (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * pₙ n t)
        ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) :=
          hsumm.tsum_le_tsum (fun n => mul_le_of_le_one_right (by positivity) (hpₙ01 n t).2) hgeom
      _ = 1 := by
          have h1 : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = (1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
            rw [← tsum_mul_left]; refine tsum_congr fun n => by ring
          rw [h1, tsum_geometric_two]; norm_num
  · constructor
    · intro hpt
      by_contra hne
      have hnot : t ∉ ⋂ n, W n := by rw [← hWinter]; exact hne
      rw [Set.mem_iInter] at hnot
      push Not at hnot
      obtain ⟨n₀, hn₀⟩ := hnot
      have hsumm : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * pₙ n t) :=
        hgeom.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hpₙ01 n t).1)
          (fun n => mul_le_of_le_one_right (by positivity) (hpₙ01 n t).2)
      have hterm := hsumm.le_tsum n₀ (fun n _ => mul_nonneg (by positivity) (hpₙ01 n t).1)
      rw [hpₙ1 n₀ t hn₀, mul_one] at hterm
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n₀ + 1) := by positivity
      change (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * pₙ n t) = 0 at hpt
      linarith
    · rintro rfl
      change (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * pₙ n t) = 0
      simp [hpₙ0]

private noncomputable def tentFn (r x : ℝ) : ℝ := max 0 (1 - |x - r| / (r / 4))

private theorem tentFn_nonneg (r x : ℝ) : 0 ≤ tentFn r x := le_max_left _ _

private theorem tentFn_le_one {r : ℝ} (hr : 0 < r) (x : ℝ) : tentFn r x ≤ 1 :=
  max_le zero_le_one (by linarith [div_nonneg (abs_nonneg (x - r)) (show (0 : ℝ) ≤ r / 4 by linarith)])

private theorem tentFn_self {r : ℝ} : tentFn r r = 1 := by simp [tentFn]

private theorem tentFn_zero_of_ge {r x : ℝ} (hr : 0 < r) (h : r / 4 ≤ |x - r|) :
    tentFn r x = 0 :=
  max_eq_left (by linarith [(one_le_div (show (0 : ℝ) < r / 4 by linarith)).mpr h])

private theorem continuous_tentFn (r : ℝ) : Continuous (tentFn r) :=
  continuous_const.max (continuous_const.sub (((continuous_id.sub continuous_const).abs).div_const _))

end Theorem53

/-- Theorem 5.3 (`CL-07(1)`): for every infinite-dimensional real inner product space `H` and every
compact Hausdorff `K` with a non-isolated `G_δ` point `t₀`, there exists `T : C(K, H) →L[ℝ] C(K, H)`
with `v(T) = 1` and `quotientNorm T ≥ √2762 / 25 > 2`, whence
`n'(C(K, H)) ≤ 25 / √2762 < 4757 / 10000 < 1 / 2`. -/
theorem cl07_strict_breach {K H : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {t₀ : K} (hni : ¬ IsOpen ({t₀} : Set K)) (hg : IsGδ ({t₀} : Set K))
    (hinf : ¬ FiniteDimensional ℝ H) :
    (∃ T : C(K, H) →L[ℝ] C(K, H),
      numericalRadius T = 1 ∧ Real.sqrt 2762 / 25 ≤ quotientNorm T) ∧
    secondNumericalIndex C(K, H) ≤ 25 / Real.sqrt 2762 ∧
    (25 / Real.sqrt 2762 < (4757 : ℝ) / 10000) ∧
    (25 / Real.sqrt 2762 < 1 / 2) := by
  obtain ⟨p, hp01, hp0⟩ := exists_gdelta_sep hg
  obtain ⟨e, he_norm, he_orth⟩ := exists_orthonormal_seq_of_infinite_dim (H := H) hinf
  have hex_ne : ∀ U : Set K, IsOpen U → t₀ ∈ U → ∃ t ∈ U, t ≠ t₀ := by
    intro U hU ht₀U
    by_contra hall; push Not at hall
    have heq : U = {t₀} := Set.ext fun s =>
      ⟨fun hs => hall s hs, fun hs => by rw [Set.mem_singleton_iff.mp hs]; exact ht₀U⟩
    exact hni (heq ▸ hU)
  have hstep : ∀ ε : ℝ, 0 < ε → ∃ t : K, t ≠ t₀ ∧ p t < ε := fun ε hε => by
    obtain ⟨t, ht, hne⟩ := hex_ne {s | p s < ε} (isOpen_lt p.continuous continuous_const)
      (by change p t₀ < ε; rw [(hp0 t₀).mpr rfl]; exact hε)
    exact ⟨t, hne, ht⟩
  let nextPt : {t : K // t ≠ t₀} → {t : K // t ≠ t₀} := fun ⟨t, ht⟩ =>
    let r := p t
    have hr : 0 < r := lt_of_le_of_ne (hp01 t).1 (fun h => ht ((hp0 t).mp h.symm))
    ⟨Classical.choose (hstep (r / 2) (by linarith)),
      (Classical.choose_spec (hstep (r / 2) (by linarith))).1⟩
  let t0_pt : {t : K // t ≠ t₀} :=
    ⟨Classical.choose (hstep 1 zero_lt_one), (Classical.choose_spec (hstep 1 zero_lt_one)).1⟩
  let seqSub : ℕ → {t : K // t ≠ t₀} := Nat.rec t0_pt (fun _ prev => nextPt prev)
  let seq : ℕ → K := fun n => (seqSub n).1
  have hseq_ne : ∀ n, seq n ≠ t₀ := fun n => (seqSub n).2
  let r : ℕ → ℝ := fun n => p (seq n)
  have hr_pos : ∀ n, 0 < r n := fun n =>
    lt_of_le_of_ne (hp01 (seq n)).1 (fun h => hseq_ne n ((hp0 (seq n)).mp h.symm))
  have hr_half : ∀ n, r (n + 1) < r n / 2 := fun n =>
    (Classical.choose_spec (hstep (r n / 2) (by linarith [hr_pos n]))).2
  have hr_le_pow : ∀ n, r n ≤ (1 / 2 : ℝ) ^ n * r 0 := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      have := hr_half k
      have h2 : (1 / 2 : ℝ) ^ (k + 1) * r 0 = ((1 / 2 : ℝ) ^ k * r 0) / 2 := by ring
      linarith
  have hr_lt : ∀ {m n : ℕ}, m < n → r n < r m / 2 := by
    intro m n hmn; induction n with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hmn) with rfl | hlt
      · exact hr_half m
      · linarith [hr_half k, ih hlt, hr_pos k]
  have hr_tendsto : Filter.Tendsto r Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact squeeze_zero (fun n => (hr_pos n).le) hr_le_pow (by simpa using hpow.mul_const (r 0))
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds t₀) := by
    rw [(nhds_basis_opens t₀).tendsto_right_iff]
    intro U ⟨ht₀U, hUopen⟩
    by_cases hcompl : (Uᶜ : Set K).Nonempty
    · obtain ⟨smin, hsmin, hsmin_le⟩ :=
        hUopen.isClosed_compl.isCompact.exists_isMinOn hcompl p.continuous.continuousOn
      have hne : smin ≠ t₀ := fun h => hsmin (h ▸ ht₀U)
      have hδ : 0 < p smin := lt_of_le_of_ne (hp01 smin).1 (fun h => hne ((hp0 smin).mp h.symm))
      refine (hr_tendsto.eventually (gt_mem_nhds hδ)).mono fun n hn => ?_
      by_contra hnotU
      have hle : p smin ≤ r n := hsmin_le hnotU
      linarith
    · exact Filter.Eventually.of_forall fun n => by
        by_contra hnotU; exact hcompl ⟨seq n, hnotU⟩
  have htent_disj : ∀ {m n : ℕ} {x : ℝ}, m ≠ n → tentFn (r m) x ≠ 0 → tentFn (r n) x = 0 := by
    intro m n x hne hm
    have hxm : |x - r m| < r m / 4 := by
      by_contra hge; exact hm (tentFn_zero_of_ge (hr_pos m) (not_lt.mp hge))
    have hxm_b := abs_lt.mp hxm
    refine tentFn_zero_of_ge (hr_pos n) ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (show r n / 4 ≤ x - r n by linarith [hr_lt hlt, hr_pos m, hr_pos n]).trans (le_abs_self _)
    · exact (show r n / 4 ≤ r n - x by linarith [hr_lt hgt, hr_pos m, hr_pos n]).trans
        (by rw [abs_sub_comm]; exact le_abs_self _)
  let u : K → H := fun t => ∑' n : ℕ, tentFn (r n) (p t) • e (n + 1)
  have hu_at : ∀ n : ℕ, u (seq n) = e (n + 1) := fun n => by
    dsimp only [u]
    rw [tsum_eq_single n]
    · change tentFn (r n) (r n) • e (n + 1) = e (n + 1); rw [tentFn_self, one_smul]
    · intro m hm
      rw [htent_disj hm.symm (by rw [tentFn_self]; norm_num), zero_smul]
  have hu_at_t0 : u t₀ = 0 := by
    dsimp only [u]
    rw [tsum_eq_sum (s := (∅ : Finset ℕ)) fun n _ => by
      rw [(hp0 t₀).mpr rfl, tentFn_zero_of_ge (hr_pos n) (by
        rw [zero_sub, abs_neg, abs_of_pos (hr_pos n)]; linarith [hr_pos n]), zero_smul],
      Finset.sum_empty]
  have hu_props : ∀ t : K, ‖u t‖ ≤ 1 ∧ inner ℝ (e 0) (u t) = 0 := fun t => by
    by_cases hex : ∃ n : ℕ, tentFn (r n) (p t) ≠ 0
    · obtain ⟨n₀, hn₀⟩ := hex
      have heq : u t = tentFn (r n₀) (p t) • e (n₀ + 1) := by
        dsimp only [u]; rw [tsum_eq_single n₀]
        intro n hne; rw [htent_disj hne.symm hn₀, zero_smul]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (tentFn_nonneg _ _), he_norm (n₀ + 1),
        mul_one, inner_smul_right, he_orth 0 (n₀ + 1) (Nat.zero_ne_add_one n₀), mul_zero]
      exact ⟨tentFn_le_one (hr_pos n₀) _, rfl⟩
    · push Not at hex
      have heq : u t = 0 := by dsimp only [u]; simp [hex]
      rw [heq, norm_zero, inner_zero_right]; exact ⟨zero_le_one, rfl⟩
  have hu_contOn : ContinuousOn u {t : K | t ≠ t₀} := by
    intro t ht
    have hpt : 0 < p t := lt_of_le_of_ne (hp01 t).1 (fun h => ht ((hp0 t).mp h.symm))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hr_tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < p t / 4 by linarith)))
    have hagree : ∀ s ∈ {s : K | p t / 2 < p s},
        u s = ∑ n ∈ Finset.range N, tentFn (r n) (p s) • e (n + 1) := by
      intro s hs
      dsimp only [u]
      rw [tsum_eq_sum]
      intro n hn
      have hnN : N ≤ n := not_lt.mp (by simpa [Finset.mem_range] using hn)
      have hrn : r n < p t / 4 := hN n hnN
      have hs' : p t / 2 < p s := hs
      have hge : r n / 4 ≤ |p s - r n| :=
        (show r n / 4 ≤ p s - r n by linarith [hs', hr_pos n]).trans (le_abs_self _)
      rw [tentFn_zero_of_ge (hr_pos n) hge, zero_smul]
    have hfin_cont : Continuous (fun s : K => ∑ n ∈ Finset.range N, tentFn (r n) (p s) • e (n + 1)) :=
      continuous_finset_sum _ fun n _ => ((continuous_tentFn (r n)).comp p.continuous).smul continuous_const
    have hopen : IsOpen {s : K | p t / 2 < p s} := isOpen_lt continuous_const p.continuous
    have hmem : t ∈ {s : K | p t / 2 < p s} := by change p t / 2 < p t; linarith
    refine (hfin_cont.continuousAt.congr ?_).continuousWithinAt
    filter_upwards [hopen.mem_nhds hmem] with s hs
    exact (hagree s hs).symm
  have hu_weak_t0 : ∀ y : H, Filter.Tendsto (fun t : K => inner ℝ (u t) y) (nhds t₀) (nhds 0) := by
    intro y
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hbess := (tendsto_inner_orthonormal_zero he_norm he_orth y).comp
      (Filter.tendsto_add_atTop_nat 1)
    rw [Metric.tendsto_atTop] at hbess
    obtain ⟨N, hN⟩ := hbess ε hε
    have hδ : 0 < r N / 2 := half_pos (hr_pos N)
    have hopen : IsOpen {t : K | p t < r N / 2} := isOpen_lt p.continuous continuous_const
    have ht0mem : t₀ ∈ {t : K | p t < r N / 2} := by
      change p t₀ < r N / 2; rw [(hp0 t₀).mpr rfl]; exact hδ
    filter_upwards [hopen.mem_nhds ht0mem] with t ht
    have ht' : p t < r N / 2 := ht
    rw [Real.dist_eq, sub_zero]
    by_cases hex : ∃ n : ℕ, tentFn (r n) (p t) ≠ 0
    · obtain ⟨n₀, hn₀⟩ := hex
      have hn0N : N ≤ n₀ := by
        by_contra hlt
        have h1 : r N < r n₀ / 2 := hr_lt (not_le.mp hlt)
        have h2 : r n₀ / 4 ≤ |p t - r n₀| :=
          (show r n₀ / 4 ≤ r n₀ - p t by linarith [ht', hr_pos n₀, hr_pos N]).trans
            (by rw [abs_sub_comm]; exact le_abs_self _)
        exact hn₀ (tentFn_zero_of_ge (hr_pos n₀) h2)
      have heq : u t = tentFn (r n₀) (p t) • e (n₀ + 1) := by
        dsimp only [u]; rw [tsum_eq_single n₀]
        intro n hne; rw [htent_disj hne.symm hn₀, zero_smul]
      rw [heq, inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_nonneg (tentFn_nonneg _ _)]
      have hsmall := hN n₀ hn0N
      rw [Real.dist_eq, sub_zero] at hsmall
      exact (mul_le_of_le_one_left (abs_nonneg _) (tentFn_le_one (hr_pos n₀) _)).trans_lt hsmall
    · push Not at hex
      have heq : u t = 0 := by dsimp only [u]; simp [hex]
      rw [heq, inner_zero_left, abs_zero]; exact hε
  let Tfun : C(K, H) → K → H := fun x t =>
    ((-(1 / 2 : ℝ) * inner ℝ (e 0) (x t) + inner ℝ (u t) (x t)) • e 0) -
      (inner ℝ (e 0) (x t - x t₀)) • u t
  have hTfun_cont : ∀ x : C(K, H), Continuous (Tfun x) := by
    intro x
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t = t₀
    · subst ht
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hx := (Metric.tendsto_nhds.mp (x.continuous.continuousAt (x := t))) (ε / 4) (by linarith)
      have hw := (Metric.tendsto_nhds.mp (hu_weak_t0 (x t))) (ε / 4) (by linarith)
      filter_upwards [hx, hw] with s hxs hws
      rw [dist_eq_norm] at hxs ⊢
      rw [Real.dist_eq, sub_zero] at hws
      have ht0_val : Tfun x t = (-(1 / 2 : ℝ) * inner ℝ (e 0) (x t)) • e 0 := by
        simp [Tfun, hu_at_t0]
      rw [ht0_val]
      have hdiff : Tfun x s - (-(1 / 2 : ℝ) * inner ℝ (e 0) (x t)) • e 0 =
          ((-(1 / 2 : ℝ) * inner ℝ (e 0) (x s - x t) + inner ℝ (u s) (x s - x t) +
            inner ℝ (u s) (x t)) • e 0) - (inner ℝ (e 0) (x s - x t)) • u s := by
        dsimp only [Tfun]
        have h1 : inner ℝ (e 0) (x s) - inner ℝ (e 0) (x t) = inner ℝ (e 0) (x s - x t) :=
          (inner_sub_right _ _ _).symm
        have h2 : inner ℝ (u s) (x s) = inner ℝ (u s) (x s - x t) + inner ℝ (u s) (x t) := by
          rw [inner_sub_right]; ring
        rw [h2]; rw [← h1]; module
      rw [hdiff]
      have hA : |inner ℝ (e 0) (x s - x t)| < ε / 4 :=
        (abs_real_inner_le_norm _ _).trans_lt (by rw [he_norm 0, one_mul]; exact hxs)
      have hB : |inner ℝ (u s) (x s - x t)| < ε / 4 :=
        (abs_real_inner_le_norm _ _).trans_lt
          ((mul_le_of_le_one_left (norm_nonneg _) (hu_props s).1).trans_lt hxs)
      have h1 : ‖(-(1 / 2 : ℝ) * inner ℝ (e 0) (x s - x t) + inner ℝ (u s) (x s - x t) +
            inner ℝ (u s) (x t)) • e 0‖ < 3 * ε / 4 := by
        rw [norm_smul, Real.norm_eq_abs, he_norm 0, mul_one]
        calc |-(1 / 2 : ℝ) * inner ℝ (e 0) (x s - x t) + inner ℝ (u s) (x s - x t) +
              inner ℝ (u s) (x t)|
            ≤ |-(1 / 2 : ℝ) * inner ℝ (e 0) (x s - x t)| + |inner ℝ (u s) (x s - x t)| +
              |inner ℝ (u s) (x t)| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          _ = (1 / 2 : ℝ) * |inner ℝ (e 0) (x s - x t)| + |inner ℝ (u s) (x s - x t)| +
              |inner ℝ (u s) (x t)| := by rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
          _ < 3 * ε / 4 := by linarith
      have h2 : ‖(inner ℝ (e 0) (x s - x t)) • u s‖ < ε / 4 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hu_props s).1).trans_lt hA
      exact (norm_sub_le _ _).trans_lt (by linarith)
    · have hopen : IsOpen {s : K | s ≠ t₀} := isClosed_singleton.isOpen_compl
      have hu_at_t : ContinuousAt u t := (hu_contOn t ht).continuousAt (hopen.mem_nhds ht)
      have h1 : ContinuousAt (fun s => (-(1 / 2 : ℝ) * inner ℝ (e 0) (x s) + inner ℝ (u s) (x s)) • e 0) t :=
        ((continuousAt_const.mul (continuousAt_const.inner x.continuous.continuousAt)).add
          (hu_at_t.inner x.continuous.continuousAt)).smul continuousAt_const
      have h2 : ContinuousAt (fun s => inner ℝ (e 0) (x s - x t₀) • u s) t :=
        (continuousAt_const.inner (x.continuous.continuousAt.sub continuousAt_const)).smul hu_at_t
      exact h1.sub h2
  have hTfun_bound : ∀ (x : C(K, H)) (t : K), ‖Tfun x t‖ ≤ (5 / 2 : ℝ) * ‖x‖ := fun x t => by
    have hsq : ‖Tfun x t‖ ^ 2 ≤ ((5 / 2 : ℝ) * ‖x‖) ^ 2 := by
      dsimp only [Tfun]
      rw [norm_sub_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        (hu_props t).2, mul_zero, mul_zero, mul_zero, sub_zero, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, he_norm 0, mul_one]
      have h1 : |-(1 / 2 : ℝ) * inner ℝ (e 0) (x t) + inner ℝ (u t) (x t)| ≤ (3 / 2 : ℝ) * ‖x‖ := by
        have ha : |inner ℝ (e 0) (x t)| ≤ ‖x‖ :=
          (abs_real_inner_le_norm _ _).trans (by rw [he_norm 0, one_mul]; exact ContinuousMap.norm_coe_le_norm x t)
        have hb : |inner ℝ (u t) (x t)| ≤ ‖x‖ :=
          (abs_real_inner_le_norm _ _).trans
            ((mul_le_of_le_one_left (norm_nonneg _) (hu_props t).1).trans (ContinuousMap.norm_coe_le_norm x t))
        calc |-(1 / 2 : ℝ) * inner ℝ (e 0) (x t) + inner ℝ (u t) (x t)|
            ≤ |-(1 / 2 : ℝ) * inner ℝ (e 0) (x t)| + |inner ℝ (u t) (x t)| := abs_add_le _ _
          _ = (1 / 2 : ℝ) * |inner ℝ (e 0) (x t)| + |inner ℝ (u t) (x t)| := by
              rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
          _ ≤ (3 / 2 : ℝ) * ‖x‖ := by linarith
      have h2 : |inner ℝ (e 0) (x t - x t₀)| * ‖u t‖ ≤ 2 * ‖x‖ := by
        have hc : |inner ℝ (e 0) (x t - x t₀)| ≤ 2 * ‖x‖ := by
          have ht1 := ContinuousMap.norm_coe_le_norm x t
          have ht0 := ContinuousMap.norm_coe_le_norm x t₀
          calc |inner ℝ (e 0) (x t - x t₀)|
              ≤ ‖e 0‖ * ‖x t - x t₀‖ := abs_real_inner_le_norm _ _
            _ = ‖x t - x t₀‖ := by rw [he_norm 0, one_mul]
            _ ≤ ‖x t‖ + ‖x t₀‖ := norm_sub_le _ _
            _ ≤ 2 * ‖x‖ := by linarith
        exact (mul_le_of_le_one_right (abs_nonneg _) (hu_props t).1).trans hc
      have h1sq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h2sq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) h2 2
      nlinarith
    exact le_of_sq_le_sq_real hsq (by positivity)
  let T : C(K, H) →L[ℝ] C(K, H) :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨Tfun x, hTfun_cont x⟩
        map_add' := fun x y => by
          refine ContinuousMap.ext fun t => ?_
          simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, Tfun, inner_add_right,
            add_sub_add_comm]; module
        map_smul' := fun c x => by
          refine ContinuousMap.ext fun t => ?_
          simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, Tfun, inner_smul_right,
            ← smul_sub, RingHom.id_apply]; module }
      (5 / 2)
      (fun x => (ContinuousMap.norm_le _ (by positivity)).mpr fun t => hTfun_bound x t)
  have hvT_le : numericalRadius T ≤ 1 := by
    have hinn : ∀ (x : C(K, H)) (t : K), |inner ℝ (x t) (T x t)| ≤ ‖x‖ ^ 2 := by
      intro x t
      change |inner ℝ (x t) (Tfun x t)| ≤ ‖x‖ ^ 2
      have heq : inner ℝ (x t) (Tfun x t) =
          -(1 / 2 : ℝ) * (inner ℝ (e 0) (x t)) ^ 2 +
            inner ℝ (u t) (x t) * inner ℝ (e 0) (x t₀) := by
        dsimp only [Tfun]
        rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_sub_right,
          real_inner_comm (x t) (e 0), real_inner_comm (x t) (u t)]
        ring
      rw [heq]
      have hbess : (inner ℝ (e 0) (x t)) ^ 2 + (inner ℝ (u t) (x t)) ^ 2 ≤ ‖x‖ ^ 2 := by
        have hxt : ‖x t‖ ^ 2 ≤ ‖x‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm x t) 2
        by_cases hu0 : u t = 0
        · rw [hu0, inner_zero_left, zero_pow (by norm_num), add_zero]
          have h1 := pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm (e 0) (x t)).trans
            (by rw [he_norm 0, one_mul])) 2
          rw [sq_abs] at h1; linarith
        · have hun : 0 < ‖u t‖ := norm_pos_iff.mpr hu0
          set uhat := ‖u t‖⁻¹ • u t
          have huh : ‖uhat‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hun), inv_mul_cancel₀ hun.ne']
          have horth : inner ℝ (e 0) uhat = 0 := by
            rw [inner_smul_right, (hu_props t).2, mul_zero]
          have hb := bessel_pair_sq_inner (he_norm 0) huh horth (x t)
          have hsc : (inner ℝ (u t) (x t)) ^ 2 ≤ (inner ℝ uhat (x t)) ^ 2 := by
            have h1 : inner ℝ (u t) (x t) = ‖u t‖ * inner ℝ uhat (x t) := by
              dsimp only [uhat]
              rw [inner_smul_left, RCLike.conj_to_real, ← mul_assoc, mul_inv_cancel₀ hun.ne', one_mul]
            rw [h1, mul_pow]
            have hle : ‖u t‖ ^ 2 ≤ 1 := by nlinarith [(hu_props t).1, norm_nonneg (u t)]
            nlinarith [sq_nonneg (inner ℝ uhat (x t))]
          linarith
      have hy0 : |inner ℝ (e 0) (x t₀)| ≤ ‖x‖ :=
        (abs_real_inner_le_norm _ _).trans
          (by rw [he_norm 0, one_mul]; exact ContinuousMap.norm_coe_le_norm x t₀)
      have hxu_prod : |inner ℝ (u t) (x t) * inner ℝ (e 0) (x t₀)| ≤ |inner ℝ (u t) (x t)| * ‖x‖ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy0 (abs_nonneg _)
      calc |-(1 / 2 : ℝ) * (inner ℝ (e 0) (x t)) ^ 2 +
            inner ℝ (u t) (x t) * inner ℝ (e 0) (x t₀)|
          ≤ |-(1 / 2 : ℝ) * (inner ℝ (e 0) (x t)) ^ 2| +
            |inner ℝ (u t) (x t) * inner ℝ (e 0) (x t₀)| := abs_add_le _ _
        _ = (1 / 2 : ℝ) * (inner ℝ (e 0) (x t)) ^ 2 +
            |inner ℝ (u t) (x t) * inner ℝ (e 0) (x t₀)| := by
            rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg _)]
        _ ≤ (1 / 2 : ℝ) * (‖x‖ ^ 2 - (inner ℝ (u t) (x t)) ^ 2) + |inner ℝ (u t) (x t)| * ‖x‖ := by
            linarith
        _ = ‖x‖ ^ 2 - (1 / 2 : ℝ) * (‖x‖ - |inner ℝ (u t) (x t)|) ^ 2 := by
            rw [← sq_abs (inner ℝ (u t) (x t))]; ring
        _ ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - |inner ℝ (u t) (x t)|)]
    refine numericalRadius_le_of_norm_id_add_smul_le zero_le_one (by norm_num : (0 : ℝ) ≤ 25 / 4)
      (fun s hs => ?_) (fun s hs => ?_)
    · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
      refine (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mpr fun t => ?_
      have hsq : ‖x t + s • T x t‖ ^ 2 ≤
          (Real.sqrt (1 + 2 * 1 * s + 25 / 4 * s ^ 2) * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), norm_add_sq_real, real_inner_smul_right,
          norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
        have h1 : ‖x t‖ ^ 2 ≤ ‖x‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm x t) 2
        have h2 : ‖T x t‖ ^ 2 ≤ (25 / 4 : ℝ) * ‖x‖ ^ 2 := by
          change ‖Tfun x t‖ ^ 2 ≤ (25 / 4 : ℝ) * ‖x‖ ^ 2
          have := pow_le_pow_left₀ (norm_nonneg (Tfun x t)) (hTfun_bound x t) 2; linarith
        have h3 : inner ℝ (x t) (T x t) ≤ ‖x‖ ^ 2 := (abs_le.mp (hinn x t)).2
        nlinarith [sq_nonneg s]
      change ‖x t + s • T x t‖ ≤ Real.sqrt (1 + 2 * 1 * s + 25 / 4 * s ^ 2) * ‖x‖
      exact le_of_sq_le_sq_real hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))
    · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
      refine (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mpr fun t => ?_
      have hsq : ‖x t - s • T x t‖ ^ 2 ≤
          (Real.sqrt (1 + 2 * 1 * s + 25 / 4 * s ^ 2) * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), norm_sub_sq_real, real_inner_smul_right,
          norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
        have h1 : ‖x t‖ ^ 2 ≤ ‖x‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm x t) 2
        have h2 : ‖T x t‖ ^ 2 ≤ (25 / 4 : ℝ) * ‖x‖ ^ 2 := by
          change ‖Tfun x t‖ ^ 2 ≤ (25 / 4 : ℝ) * ‖x‖ ^ 2
          have := pow_le_pow_left₀ (norm_nonneg (Tfun x t)) (hTfun_bound x t) 2; linarith
        have h3 : -(‖x‖ ^ 2) ≤ inner ℝ (x t) (T x t) := (abs_le.mp (hinn x t)).1
        nlinarith [sq_nonneg s]
      change ‖x t - s • T x t‖ ≤ Real.sqrt (1 + 2 * 1 * s + 25 / 4 * s ^ 2) * ‖x‖
      exact le_of_sq_le_sq_real hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))
  have hvT_ge : 1 ≤ numericalRadius T := by
    have hdisj : Disjoint ({t₀} : Set K) ({seq 0} : Set K) := by
      rw [Set.disjoint_singleton]; exact (hseq_ne 0).symm
    obtain ⟨ρ₁, hρ0, hρ1, hρIcc⟩ :=
      exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton hdisj
    let x1 : C(K, H) := scaleMap ρ₁ (ContinuousMap.const K (e 1)) +
      scaleMap (1 - ρ₁) (ContinuousMap.const K (e 0))
    have hx1_norm : ‖x1‖ = 1 := by
      refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun s => ?_) ?_
      · change ‖ρ₁ s • e 1 + (1 - ρ₁ s) • e 0‖ ≤ 1
        calc ‖ρ₁ s • e 1 + (1 - ρ₁ s) • e 0‖
            ≤ ‖ρ₁ s • e 1‖ + ‖(1 - ρ₁ s) • e 0‖ := norm_add_le _ _
          _ = ρ₁ s + (1 - ρ₁ s) := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (hρIcc s).1, abs_of_nonneg (sub_nonneg.mpr (hρIcc s).2),
                he_norm 1, he_norm 0, mul_one, mul_one]
          _ = 1 := by ring
      · have hval : x1 (seq 0) = e 1 := by
          change ρ₁ (seq 0) • e 1 + (1 - ρ₁ (seq 0)) • e 0 = e 1
          rw [hρ1 rfl]; simp
        calc (1 : ℝ) = ‖x1 (seq 0)‖ := by rw [hval, he_norm 1]
          _ ≤ ‖x1‖ := ContinuousMap.norm_coe_le_norm x1 (seq 0)
    have hpair : IsNormingPair x1 (evalInnerDual (seq 0) (e 1)) := by
      refine ⟨hx1_norm, evalInnerDual_norm (seq 0) (he_norm 1), ?_⟩
      change inner ℝ (e 1) (ρ₁ (seq 0) • e 1 + (1 - ρ₁ (seq 0)) • e 0) = 1
      rw [hρ1 rfl]; simp [real_inner_self_eq_norm_sq, he_norm 1]
    have hle := le_numericalRadius T hpair
    have hx1_s0 : x1 (seq 0) = e 1 := by
      change ρ₁ (seq 0) • e 1 + (1 - ρ₁ (seq 0)) • e 0 = e 1; rw [hρ1 rfl]; simp
    have hx1_t0 : x1 t₀ = e 0 := by
      change ρ₁ t₀ • e 1 + (1 - ρ₁ t₀) • e 0 = e 0; rw [hρ0 rfl]; simp
    have hval : evalInnerDual (seq 0) (e 1) (T x1) = 1 := by
      have hu0 : u (seq 0) = e 1 := hu_at 0
      change inner ℝ (e 1) (Tfun x1 (seq 0)) = 1
      dsimp only [Tfun]
      rw [hx1_s0, hx1_t0, hu0, inner_sub_right, inner_smul_right, inner_smul_right,
        he_orth 1 0 (by norm_num), mul_zero, zero_sub, real_inner_self_eq_norm_sq, he_norm 1,
        inner_sub_right, he_orth 0 1 (by norm_num), real_inner_self_eq_norm_sq, he_norm 0]
      norm_num
    rw [hval, abs_one] at hle
    exact hle
  have hqT_ge : Real.sqrt 2762 / 25 ≤ quotientNorm T := by
    refine le_quotientNorm fun S hS => ?_
    obtain ⟨L, _, hsot, hskew, hSL⟩ := (cl06_lie_algebra S).mp hS
    set α : ℝ := 24 / 25
    set β : ℝ := -(7 / 25)
    have hαβ : α ^ 2 + β ^ 2 = 1 := by dsimp [α, β]; norm_num
    have hδ_tendsto : Filter.Tendsto (fun n : ℕ => inner ℝ (e (n + 1)) (L (seq n) (e 0)))
        Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp
        (((hsot (e 0)).continuousAt (x := t₀)).tendsto.comp hseq_tendsto) (ε / 2) (by linarith)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
        ((tendsto_inner_orthonormal_zero he_norm he_orth (L t₀ (e 0))).comp
          (Filter.tendsto_add_atTop_nat 1)) (ε / 2) (by linarith)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero]
      have hsplit : inner ℝ (e (n + 1)) (L (seq n) (e 0)) =
          inner ℝ (e (n + 1)) (L (seq n) (e 0) - L t₀ (e 0)) + inner ℝ (e (n + 1)) (L t₀ (e 0)) := by
        rw [inner_sub_right]; ring
      rw [hsplit]
      have h1 : ‖L (seq n) (e 0) - L t₀ (e 0)‖ < ε / 2 := by
        have := hN₁ n (le_trans (le_max_left _ _) hn)
        change dist (L (seq n) (e 0)) (L t₀ (e 0)) < ε / 2 at this
        rwa [dist_eq_norm] at this
      have h2 : |inner ℝ (e (n + 1)) (L t₀ (e 0))| < ε / 2 := by
        have := hN₂ n (le_trans (le_max_right _ _) hn)
        change dist (inner ℝ (e (n + 1)) (L t₀ (e 0))) 0 < ε / 2 at this
        rwa [Real.dist_eq, sub_zero] at this
      have h1' : |inner ℝ (e (n + 1)) (L (seq n) (e 0) - L t₀ (e 0))| < ε / 2 :=
        (abs_real_inner_le_norm _ _).trans_lt (by rw [he_norm (n + 1), one_mul]; exact h1)
      exact (abs_add_le _ _).trans_lt (by linarith)
    have hseq_lb : ∀ n : ℕ,
        ((-(1 / 2 : ℝ) * α + β) + β * inner ℝ (e (n + 1)) (L (seq n) (e 0))) ^ 2 +
        (-(α + 1) - α * inner ℝ (e (n + 1)) (L (seq n) (e 0))) ^ 2 ≤ ‖T - S‖ ^ 2 := by
      intro n
      have hdisj : Disjoint ({t₀} : Set K) ({seq n} : Set K) := by
        rw [Set.disjoint_singleton]; exact (hseq_ne n).symm
      obtain ⟨ρn, hρ0, hρ1, hρIcc⟩ :=
        exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton hdisj
      set v_n := α • e 0 + β • e (n + 1)
      have hv_n : ‖v_n‖ = 1 := by
        have hsq : ‖v_n‖ ^ 2 = 1 := by
          dsimp only [v_n]
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            he_norm 0, he_norm (n + 1), mul_one, mul_one, sq_abs, sq_abs,
            inner_smul_left, inner_smul_right, RCLike.conj_to_real,
            he_orth 0 (n + 1) (Nat.zero_ne_add_one n)]
          nlinarith [hαβ]
        nlinarith [norm_nonneg v_n]
      let xn : C(K, H) := scaleMap ρn (ContinuousMap.const K v_n) +
        scaleMap (1 - ρn) (ContinuousMap.const K (-e 0))
      have hxn_norm : ‖xn‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun s => by
        change ‖ρn s • v_n + (1 - ρn s) • (-e 0)‖ ≤ 1
        calc ‖ρn s • v_n + (1 - ρn s) • (-e 0)‖
            ≤ ‖ρn s • v_n‖ + ‖(1 - ρn s) • (-e 0)‖ := norm_add_le _ _
          _ = ρn s + (1 - ρn s) := by
              rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (hρIcc s).1, abs_of_nonneg (sub_nonneg.mpr (hρIcc s).2),
                hv_n, he_norm 0, mul_one, mul_one]
          _ = 1 := by ring
      have hx_sn : xn (seq n) = v_n := by
        change ρn (seq n) • v_n + (1 - ρn (seq n)) • (-e 0) = v_n; rw [hρ1 rfl]; simp
      have hx_t0 : xn t₀ = -e 0 := by
        change ρn t₀ • v_n + (1 - ρn t₀) • (-e 0) = -e 0; rw [hρ0 rfl]; simp
      have h0n : inner ℝ (e 0) v_n = α := by
        dsimp only [v_n]
        rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
          he_norm 0, he_orth 0 (n + 1) (Nat.zero_ne_add_one n)]; ring
      have h1n : inner ℝ (e (n + 1)) v_n = β := by
        dsimp only [v_n]
        rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
          he_norm (n + 1), he_orth (n + 1) 0 (Nat.zero_ne_add_one n).symm]; ring
      have hc0 : inner ℝ (e 0) ((T - S) xn (seq n)) =
          (-(1 / 2 : ℝ) * α + β) + β * inner ℝ (e (n + 1)) (L (seq n) (e 0)) := by
        change inner ℝ (e 0) (Tfun xn (seq n) - S xn (seq n)) = _
        rw [hSL xn (seq n), hx_sn]
        dsimp only [Tfun]
        rw [hx_sn, hx_t0, hu_at n, h0n, h1n, inner_sub_right, inner_sub_right, inner_smul_right,
          inner_smul_right, real_inner_self_eq_norm_sq, he_norm 0,
          he_orth 0 (n + 1) (Nat.zero_ne_add_one n)]
        have hLv : inner ℝ (e 0) (L (seq n) v_n) =
            -(β * inner ℝ (e (n + 1)) (L (seq n) (e 0))) := by
          dsimp only [v_n]
          rw [map_add, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right,
            inner_self_eq_zero_of_isSkewAdjoint (hskew (seq n)) (e 0),
            hskew (seq n) (e 0) (e (n + 1)), real_inner_comm (L (seq n) (e 0)) (e (n + 1))]
          ring
        rw [hLv]; ring
      have hc1 : inner ℝ (e (n + 1)) ((T - S) xn (seq n)) =
          -(α + 1) - α * inner ℝ (e (n + 1)) (L (seq n) (e 0)) := by
        change inner ℝ (e (n + 1)) (Tfun xn (seq n) - S xn (seq n)) = _
        rw [hSL xn (seq n), hx_sn]
        dsimp only [Tfun]
        rw [hx_sn, hx_t0, hu_at n, h0n, h1n, inner_sub_right, inner_sub_right, inner_smul_right,
          inner_smul_right, real_inner_self_eq_norm_sq, he_norm (n + 1),
          he_orth (n + 1) 0 (Nat.zero_ne_add_one n).symm, inner_sub_right, h0n,
          inner_neg_right, real_inner_self_eq_norm_sq, he_norm 0]
        have hLv : inner ℝ (e (n + 1)) (L (seq n) v_n) =
            α * inner ℝ (e (n + 1)) (L (seq n) (e 0)) := by
          dsimp only [v_n]
          rw [map_add, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right,
            inner_self_eq_zero_of_isSkewAdjoint (hskew (seq n)) (e (n + 1))]; ring
        rw [hLv]; ring
      have hbess := bessel_pair_sq_inner (he_norm 0) (he_norm (n + 1))
        (he_orth 0 (n + 1) (Nat.zero_ne_add_one n)) ((T - S) xn (seq n))
      rw [hc0, hc1] at hbess
      have hnorm_le : ‖(T - S) xn (seq n)‖ ≤ ‖T - S‖ :=
        (ContinuousMap.norm_coe_le_norm _ (seq n)).trans
          (((T - S).le_opNorm xn).trans
            ((mul_le_mul_of_nonneg_left hxn_norm (norm_nonneg (T - S))).trans_eq (mul_one _)))
      exact hbess.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2)
    have hlim : Filter.Tendsto (fun n : ℕ =>
        ((-(1 / 2 : ℝ) * α + β) + β * inner ℝ (e (n + 1)) (L (seq n) (e 0))) ^ 2 +
        (-(α + 1) - α * inner ℝ (e (n + 1)) (L (seq n) (e 0))) ^ 2)
        Filter.atTop (nhds (2762 / 625)) := by
      have hval : ((-(1 / 2 : ℝ) * α + β) + β * 0) ^ 2 + (-(α + 1) - α * 0) ^ 2 = 2762 / 625 := by
        dsimp [α, β]; norm_num
      rw [← hval]
      exact (((tendsto_const_nhds.add (tendsto_const_nhds.mul hδ_tendsto)).pow 2).add
        ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hδ_tendsto)).pow 2))
    have hsq_ge : (2762 : ℝ) / 625 ≤ ‖T - S‖ ^ 2 :=
      le_of_tendsto hlim (Filter.Eventually.of_forall hseq_lb)
    have hsqrt : Real.sqrt 2762 / 25 = Real.sqrt (2762 / 625) := by
      rw [Real.sqrt_div (by norm_num)]
      congr 1; rw [show (625 : ℝ) = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg (T - S), hsq_ge⟩
  have hvT_eq : numericalRadius T = 1 := le_antisymm hvT_le hvT_ge
  have hqpos : 0 < quotientNorm T := lt_of_lt_of_le (by positivity) hqT_ge
  have hupper : secondNumericalIndex C(K, H) ≤ 25 / Real.sqrt 2762 := by
    calc secondNumericalIndex C(K, H) ≤ numericalRadius T / quotientNorm T :=
          secondNumericalIndex_le_div hqpos
      _ = 1 / quotientNorm T := by rw [hvT_eq]
      _ ≤ 1 / (Real.sqrt 2762 / 25) :=
          one_div_le_one_div_of_le (by positivity) hqT_ge
      _ = 25 / Real.sqrt 2762 := by rw [one_div, inv_div]
  have hdec : 25 / Real.sqrt 2762 < (4757 : ℝ) / 10000 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : ((25 : ℝ) * 10000 / 4757) ^ 2 < 2762 := by norm_num
    have hlt : (25 : ℝ) * 10000 / 4757 < Real.sqrt 2762 :=
      (Real.lt_sqrt (by norm_num)).mpr hsq
    nlinarith
  have hhalf : 25 / Real.sqrt 2762 < 1 / 2 := lt_trans hdec (by norm_num)
  exact ⟨⟨T, hvT_eq, hqT_ge⟩, hupper, hdec, hhalf⟩

/-! ### Theorem 5.4 (`CL-07(2)`): Strict Positivity `n'(c(ℓ₂)) > 0.2335 > 0` via Corner-Chopping -/

section Theorem54

/-- Finite-rank orthogonal projection `P_k` onto coordinates `0, ..., k - 1` of `ℓ₂`. -/
noncomputable def ell2ProjP (k : ℕ) : Ell2Real →L[ℝ] Ell2Real :=
  have hmem : ∀ u : Ell2Real, Memℓp (fun j : ℕ => if j < k then u j else 0) 2 := fun u => by
    refine memℓp_gen ?_
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by rw [ENNReal.toReal_ofNat]; norm_num
    refine ((lp.memℓp u).summable hp).of_nonneg_of_le
      (fun _ => Real.rpow_nonneg (norm_nonneg _) _) fun j => ?_
    exact Real.rpow_le_rpow (norm_nonneg _) (by by_cases h : j < k <;> simp [h]) hp.le
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun j => if j < k then u j else 0, hmem u⟩
      map_add' := fun u v => by
        apply lp.ext; funext j
        change (if j < k then u j + v j else 0) =
          (if j < k then u j else 0) + (if j < k then v j else 0)
        by_cases h : j < k <;> simp [h]
      map_smul' := fun c u => by
        apply lp.ext; funext j
        change (if j < k then c • u j else 0) = c • (if j < k then u j else 0)
        by_cases h : j < k <;> simp [h] }
    1
    (fun u => by
      rw [one_mul]
      let p : Ell2Real := ⟨fun j => if j < k then u j else 0, hmem u⟩
      change ‖p‖ ≤ ‖u‖
      have hsq : ‖p‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum,
          lp.inner_eq_tsum]
        have hsp : Summable fun j : ℕ => inner ℝ (p j) (p j) := lp.summable_inner p p
        have hsu : Summable fun j : ℕ => inner ℝ (u j) (u j) := lp.summable_inner u u
        refine hsp.tsum_le_tsum (fun j => ?_) hsu
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        change ‖if j < k then u j else 0‖ ^ 2 ≤ ‖u j‖ ^ 2
        by_cases h : j < k
        · simp [h]
        · simp [h, sq_nonneg]
      exact le_of_sq_le_sq_real hsq (norm_nonneg u))

/-- Complementary orthogonal projection `Q_k = I - P_k` onto coordinates `j ≥ k` of `ℓ₂`. -/
noncomputable def ell2ProjQ (k : ℕ) : Ell2Real →L[ℝ] Ell2Real :=
  ContinuousLinearMap.id ℝ Ell2Real - ell2ProjP k

private theorem ell2ProjP_apply (k : ℕ) (u : Ell2Real) (j : ℕ) :
    (ell2ProjP k u) j = if j < k then u j else 0 := rfl

private theorem ell2ProjQ_apply (k : ℕ) (u : Ell2Real) (j : ℕ) :
    (ell2ProjQ k u) j = if j < k then 0 else u j := by
  change u j - (if j < k then u j else 0) = _
  split_ifs <;> ring

private theorem ell2ProjP_inner_Q (k : ℕ) (u v : Ell2Real) :
    inner ℝ (ell2ProjP k u) (ell2ProjQ k v) = 0 := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := (∅ : Finset ℕ)) fun j _ => by
    rw [ell2ProjP_apply, ell2ProjQ_apply]; split_ifs <;> simp, Finset.sum_empty]

private theorem ell2ProjP_selfAdjoint (k : ℕ) (u v : Ell2Real) :
    inner ℝ (ell2ProjP k u) v = inner ℝ u (ell2ProjP k v) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun j => ?_
  rw [ell2ProjP_apply, ell2ProjP_apply]
  split_ifs <;> simp

private theorem ell2ProjQ_selfAdjoint (k : ℕ) (u v : Ell2Real) :
    inner ℝ (ell2ProjQ k u) v = inner ℝ u (ell2ProjQ k v) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun j => ?_
  rw [ell2ProjQ_apply, ell2ProjQ_apply]
  split_ifs <;> simp

private theorem ell2ProjP_norm_sq_add_Q (k : ℕ) (u : Ell2Real) :
    ‖ell2ProjP k u‖ ^ 2 + ‖ell2ProjQ k u‖ ^ 2 = ‖u‖ ^ 2 := by
  have hsum : ell2ProjP k u + ell2ProjQ k u = u := by
    simp [ell2ProjQ]
  conv_rhs => rw [← hsum]
  rw [norm_add_sq_real, ell2ProjP_inner_Q, mul_zero, add_zero]

private theorem ell2ProjP_opNorm_le (k : ℕ) : ‖ell2ProjP k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]
    exact le_of_sq_le_sq_real
      (by linarith [ell2ProjP_norm_sq_add_Q k u, sq_nonneg ‖ell2ProjQ k u‖]) (norm_nonneg u)

private theorem ell2ProjQ_opNorm_le (k : ℕ) : ‖ell2ProjQ k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]
    exact le_of_sq_le_sq_real
      (by linarith [ell2ProjP_norm_sq_add_Q k u, sq_nonneg ‖ell2ProjP k u‖]) (norm_nonneg u)

private theorem ell2ProjP_comp_P (k : ℕ) (u : Ell2Real) : ell2ProjP k (ell2ProjP k u) = ell2ProjP k u := by
  apply lp.ext; funext j; by_cases h : j < k <;> simp [ell2ProjP_apply, h]

private theorem ell2ProjQ_comp_Q (k : ℕ) (u : Ell2Real) : ell2ProjQ k (ell2ProjQ k u) = ell2ProjQ k u := by
  apply lp.ext; funext j; by_cases h : j < k <;> simp [ell2ProjQ_apply, h]

private theorem ell2ProjQ_comp_P (k : ℕ) (u : Ell2Real) : ell2ProjQ k (ell2ProjP k u) = 0 := by
  apply lp.ext; funext j; by_cases h : j < k <;> simp [ell2ProjP_apply, ell2ProjQ_apply, h]

private theorem ell2ProjP_comp_Q (k : ℕ) (u : Ell2Real) : ell2ProjP k (ell2ProjQ k u) = 0 := by
  apply lp.ext; funext j; by_cases h : j < k <;> simp [ell2ProjP_apply, ell2ProjQ_apply, h]

private theorem ell2ProjP_sum_basis (k : ℕ) (u : Ell2Real) :
    ell2ProjP k u = ∑ j ∈ Finset.range k, (u j) • lp.single (E := fun _ : ℕ => ℝ) 2 j 1 := by
  apply lp.ext; funext i
  rw [ell2ProjP_apply]
  have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → Ell2Real), (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
    intro s f; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]
  rw [hsum_apply]
  by_cases hi : i < k
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp [lp.single_apply]
    · intro j _ hji; simp [lp.single_apply, hji.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  · rw [if_neg hi, Finset.sum_eq_zero]
    intro j hj
    have hne : i ≠ j := by have := Finset.mem_range.mp hj; omega
    simp [lp.single_apply, hne]

private theorem ell2ProjQ_tendsto_zero (u : Ell2Real) :
    Filter.Tendsto (fun k : ℕ => ‖ell2ProjQ k u‖) Filter.atTop (nhds 0) := by
  have hsum_inner : Summable (fun j : ℕ => inner ℝ (u j) (u j)) := lp.summable_inner u u
  have hsum : Summable (fun j : ℕ => (u j) ^ 2) := by
    simpa [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] using hsum_inner
  have hpart : Filter.Tendsto (fun k : ℕ => ∑ j ∈ Finset.range k, (u j) ^ 2)
      Filter.atTop (nhds (∑' j : ℕ, (u j) ^ 2)) := hsum.hasSum.tendsto_sum_nat
  have hsq_eq : ∀ k : ℕ, ‖ell2ProjQ k u‖ ^ 2 = (∑' j : ℕ, (u j) ^ 2) - ∑ j ∈ Finset.range k, (u j) ^ 2 := by
    intro k
    have htot : ‖u‖ ^ 2 = ∑' j : ℕ, (u j) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
      refine tsum_congr fun j => by simp [pow_two]
    have hP : ‖ell2ProjP k u‖ ^ 2 = ∑ j ∈ Finset.range k, (u j) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
      rw [tsum_eq_sum (s := Finset.range k)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        simp [ell2ProjP_apply, Finset.mem_range.mp hj, pow_two]
      · intro j hj; simp [ell2ProjP_apply, Finset.mem_range.not.mp hj]
    linarith [ell2ProjP_norm_sq_add_Q k u]
  have hsq_tend : Filter.Tendsto (fun k : ℕ => ‖ell2ProjQ k u‖ ^ 2) Filter.atTop (nhds 0) := by
    simp_rw [hsq_eq]
    have hconst : Filter.Tendsto (fun _ : ℕ => ∑' j : ℕ, (u j) ^ 2)
        Filter.atTop (nhds (∑' j : ℕ, (u j) ^ 2)) := tendsto_const_nhds
    simpa [sub_self] using hconst.sub hpart
  rw [Metric.tendsto_atTop] at hsq_tend ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hsq_tend (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun k hk => ?_⟩
  have h1 := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  nlinarith [norm_nonneg (ell2ProjQ k u)]

private theorem exists_natIndicator (n : ℕ) :
    ∃ ρ : C(OnePoint ℕ, ℝ),
      ρ (n : OnePoint ℕ) = 1 ∧ (∀ t : OnePoint ℕ, t ≠ (n : OnePoint ℕ) → ρ t = 0) ∧
      ∀ t : OnePoint ℕ, 0 ≤ ρ t ∧ ρ t ≤ 1 := by
  have hopen : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
    simpa using OnePoint.isOpen_image_coe (s := ({n} : Set ℕ)).mpr (isOpen_discrete _)
  have hdisj : Disjoint (({(n : OnePoint ℕ)} : Set (OnePoint ℕ))ᶜ) {(n : OnePoint ℕ)} := by
    rw [Set.disjoint_singleton_right]; exact fun h => h rfl
  obtain ⟨f, hf0, hf1, hfIcc⟩ :=
    exists_continuous_zero_one_of_isClosed hopen.isClosed_compl isClosed_singleton hdisj
  exact ⟨f, hf1 rfl, fun t ht => hf0 ht, fun t => ⟨(hfIcc t).1, (hfIcc t).2⟩⟩

/-- Isolated-site indicator bump `δ_n : C(OnePoint ℕ, ℝ)` equal to `1` at `↑n` and `0` elsewhere. -/
private noncomputable def natIndicator (n : ℕ) : C(OnePoint ℕ, ℝ) :=
  Classical.choose (exists_natIndicator n)

private theorem natIndicator_self (n : ℕ) : natIndicator n (n : OnePoint ℕ) = 1 :=
  (Classical.choose_spec (exists_natIndicator n)).1

private theorem natIndicator_of_ne {n : ℕ} {t : OnePoint ℕ} (ht : t ≠ (n : OnePoint ℕ)) :
    natIndicator n t = 0 :=
  (Classical.choose_spec (exists_natIndicator n)).2.1 t ht

private theorem natIndicator_mem_Icc (n : ℕ) (t : OnePoint ℕ) :
    0 ≤ natIndicator n t ∧ natIndicator n t ≤ 1 :=
  (Classical.choose_spec (exists_natIndicator n)).2.2 t

private theorem natIndicator_scaleMap_norm_le (n : ℕ) (u : Ell2Real) :
    ‖scaleMap (natIndicator n) (ContinuousMap.const _ u)‖ ≤ ‖u‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun t => by
    change ‖natIndicator n t • u‖ ≤ ‖u‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (natIndicator_mem_Icc n t).1]
    exact mul_le_of_le_one_left (norm_nonneg u) (natIndicator_mem_Icc n t).2

/-- `Ell2Real` has rank at least `2` (in fact infinite). -/
private theorem ell2Real_rank_ge_two : (2 : Cardinal) ≤ Module.rank ℝ Ell2Real := by
  let e : ℕ → Ell2Real := fun n => lp.single 2 n (1 : ℝ)
  have horth : Orthonormal ℝ e := by
    refine ⟨fun n => by simp [e, lp.norm_single (by norm_num : (0 : ENNReal) < 2)], fun i j hij => ?_⟩
    simp [e, lp.inner_single_left, lp.single_apply, hij.symm]
  have hle : Cardinal.mk ℕ ≤ Module.rank ℝ Ell2Real := horth.linearIndependent.cardinal_le_rank
  simp only [Cardinal.mk_nat] at hle
  exact (by norm_num : (2 : Cardinal) ≤ Cardinal.aleph0).trans hle

/-- Isolated-site diagonal block `A_n u = (T (δ_n • const u)) n` on `ℓ₂`. -/
private noncomputable def siteDiagBlock
    (T : C(OnePoint ℕ, Ell2Real) →L[ℝ] C(OnePoint ℕ, Ell2Real)) (n : ℕ) :
    Ell2Real →L[ℝ] Ell2Real :=
  LinearMap.mkContinuous
    { toFun := fun u => T (scaleMap (natIndicator n) (ContinuousMap.const _ u)) (n : OnePoint ℕ)
      map_add' := fun u v => by
        have h : scaleMap (natIndicator n) (ContinuousMap.const _ (u + v)) =
            scaleMap (natIndicator n) (ContinuousMap.const _ u) +
            scaleMap (natIndicator n) (ContinuousMap.const _ v) := by
          refine ContinuousMap.ext fun t => ?_
          change natIndicator n t • (u + v) = natIndicator n t • u + natIndicator n t • v
          exact smul_add _ _ _
        rw [h, map_add]; rfl
      map_smul' := fun c u => by
        have h : scaleMap (natIndicator n) (ContinuousMap.const _ (c • u)) =
            c • scaleMap (natIndicator n) (ContinuousMap.const _ u) := by
          refine ContinuousMap.ext fun t => ?_
          change natIndicator n t • (c • u) = c • (natIndicator n t • u)
          exact smul_comm (natIndicator n t) c u
        rw [h, map_smul]; rfl }
    ‖T‖
    (fun u => by
      calc ‖T (scaleMap (natIndicator n) (ContinuousMap.const _ u)) (n : OnePoint ℕ)‖
          ≤ ‖T (scaleMap (natIndicator n) (ContinuousMap.const _ u))‖ :=
            ContinuousMap.norm_coe_le_norm _ _
        _ ≤ ‖T‖ * ‖scaleMap (natIndicator n) (ContinuousMap.const _ u)‖ := T.le_opNorm _
        _ ≤ ‖T‖ * ‖u‖ :=
            mul_le_mul_of_nonneg_left (natIndicator_scaleMap_norm_le n u) (norm_nonneg T))

private theorem norm_siteDiagBlock_le
    (T : C(OnePoint ℕ, Ell2Real) →L[ℝ] C(OnePoint ℕ, Ell2Real)) (n : ℕ) :
    ‖siteDiagBlock T n‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

/-- Isolated-site residual bound (5.2): `‖T x n - W_n (x n)‖ ≤ √(343/243) * v(T) * ‖x‖`. -/
private theorem siteDiagBlock_residual_le
    (T : C(OnePoint ℕ, Ell2Real) →L[ℝ] C(OnePoint ℕ, Ell2Real)) (n : ℕ)
    (x : C(OnePoint ℕ, Ell2Real)) :
    ‖T x (n : OnePoint ℕ) - skewPart (siteDiagBlock T n) (x (n : OnePoint ℕ))‖ ≤
      Real.sqrt (343 / 243) * numericalRadius T * ‖x‖ := by
  set cInv : ℝ := Real.sqrt (343 / 243)
  set V : ℝ := numericalRadius T
  have hV : 0 ≤ V := numericalRadius_nonneg T
  by_cases hx0 : x = 0
  · simp [hx0]
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  suffices h1 : ∀ y : C(OnePoint ℕ, Ell2Real), ‖y‖ ≤ 1 →
      ‖T y (n : OnePoint ℕ) - skewPart (siteDiagBlock T n) (y (n : OnePoint ℕ))‖ ≤ cInv * V by
    have hy : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxp), inv_mul_cancel₀ hxp.ne']
    have h := h1 (‖x‖⁻¹ • x) hy
    have heq : T (‖x‖⁻¹ • x) (n : OnePoint ℕ) -
          skewPart (siteDiagBlock T n) ((‖x‖⁻¹ • x) (n : OnePoint ℕ)) =
        ‖x‖⁻¹ • (T x (n : OnePoint ℕ) - skewPart (siteDiagBlock T n) (x (n : OnePoint ℕ))) := by
      rw [map_smul]; change ‖x‖⁻¹ • _ - skewPart (siteDiagBlock T n) (‖x‖⁻¹ • _) = _
      rw [map_smul, smul_sub]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxp)] at h
    have hmul := mul_le_mul_of_nonneg_left h hxp.le
    rw [← mul_assoc, mul_inv_cancel₀ hxp.ne', one_mul, mul_comm ‖x‖] at hmul
    exact hmul
  intro y hy
  have hdecomp : y = scaleMap (natIndicator n) (ContinuousMap.const _ (y (n : OnePoint ℕ))) +
      scaleMap (1 - natIndicator n) y := by
    refine ContinuousMap.ext fun t => ?_
    change y t = natIndicator n t • y (n : OnePoint ℕ) + (1 - natIndicator n t) • y t
    by_cases h : t = (n : OnePoint ℕ)
    · subst h; rw [natIndicator_self]; simp
    · rw [natIndicator_of_ne h]; simp
  have hval : T y (n : OnePoint ℕ) - skewPart (siteDiagBlock T n) (y (n : OnePoint ℕ)) =
      symPart (siteDiagBlock T n) (y (n : OnePoint ℕ)) +
        T (scaleMap (1 - natIndicator n) y) (n : OnePoint ℕ) := by
    have hTy : T y (n : OnePoint ℕ) =
        siteDiagBlock T n (y (n : OnePoint ℕ)) +
          T (scaleMap (1 - natIndicator n) y) (n : OnePoint ℕ) := by
      conv_lhs => rw [hdecomp, map_add]
      rfl
    rw [hTy]
    have hsub := congrArg (fun L : Ell2Real →L[ℝ] Ell2Real => L (y (n : OnePoint ℕ)))
      (sub_skewPart (siteDiagBlock T n))
    change siteDiagBlock T n (y (n : OnePoint ℕ)) -
        skewPart (siteDiagBlock T n) (y (n : OnePoint ℕ)) =
      symPart (siteDiagBlock T n) (y (n : OnePoint ℕ)) at hsub
    rw [← hsub]; abel
  set wvec := T y (n : OnePoint ℕ) - skewPart (siteDiagBlock T n) (y (n : OnePoint ℕ))
  by_cases hw0 : wvec = 0
  · rw [hw0, norm_zero]; positivity
  have hwn : 0 < ‖wvec‖ := norm_pos_iff.mpr hw0
  set v := ‖wvec‖⁻¹ • wvec
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
  let φ : StrongDual ℝ Ell2Real :=
    InnerProductSpace.toDual ℝ Ell2Real (T (scaleMap (1 - natIndicator n) y) (n : OnePoint ℕ))
  have hrow : ∀ u : Ell2Real, ‖u‖ = 1 → |inner ℝ u (siteDiagBlock T n u)| + |φ u| ≤ V := fun u hu => by
    have hst := continuousMap_bump_state_le T (n : OnePoint ℕ)
      (natIndicator_mem_Icc n) (natIndicator_self n) hu hy
    have hφu : φ u = inner ℝ u (T (scaleMap (1 - natIndicator n) y) (n : OnePoint ℕ)) := by
      dsimp only [φ]; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [hφu]; exact hst
  have hbound := PlanarCore.hilbert_row_functional_le ell2Real_rank_ge_two (siteDiagBlock T n) φ hrow hv
  have hinner : ‖wvec‖ = inner ℝ v wvec := by
    dsimp only [v]
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, inv_mul_cancel₀ hwn.ne', one_mul]
  have hyn : ‖y (n : OnePoint ℕ)‖ ≤ 1 := (ContinuousMap.norm_coe_le_norm y _).trans hy
  calc ‖wvec‖ = inner ℝ v (symPart (siteDiagBlock T n) (y (n : OnePoint ℕ)) +
        T (scaleMap (1 - natIndicator n) y) (n : OnePoint ℕ)) := by rw [hinner, hval]
    _ = inner ℝ (symPart (siteDiagBlock T n) v) (y (n : OnePoint ℕ)) + φ v := by
        rw [inner_add_right, symPart_inner_comm,
          real_inner_comm (T (scaleMap (1 - natIndicator n) y) (n : OnePoint ℕ)) v]; rfl
    _ ≤ ‖symPart (siteDiagBlock T n) v‖ * ‖y (n : OnePoint ℕ)‖ + |φ v| :=
        add_le_add ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) (le_abs_self _)
    _ ≤ ‖symPart (siteDiagBlock T n) v‖ * 1 + |φ v| :=
        add_le_add (mul_le_mul_of_nonneg_left hyn (norm_nonneg (symPart (siteDiagBlock T n) v))) le_rfl
    _ = ‖symPart (siteDiagBlock T n) v‖ + |φ v| := by rw [mul_one]
    _ ≤ cInv * V := hbound

/-- For each finite rank `k`, `(C n - C ∞) ∘ P_k → 0` in operator norm as `n → ∞`. -/
private theorem exists_cutoff_constField_proj
    (T : C(OnePoint ℕ, Ell2Real) →L[ℝ] C(OnePoint ℕ, Ell2Real)) {ε' : ℝ} (hε' : 0 < ε') (k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖(constField T (n : OnePoint ℕ) - constField T OnePoint.infty).comp (ell2ProjP k)‖ < ε' := by
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨0, fun n _ => ?_⟩
    have hzero :
        (constField T (n : OnePoint ℕ) - constField T OnePoint.infty).comp (ell2ProjP 0) = 0 := by
      refine ContinuousLinearMap.ext fun u => ?_
      simp [ell2ProjP_sum_basis]
    rw [hzero, norm_zero]; exact hε'
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
  let ej : ℕ → Ell2Real := fun j => lp.single (E := fun _ : ℕ => ℝ) 2 j (1 : ℝ)
  have hcoord : ∀ j ∈ Finset.range k, ∀ᶠ n : ℕ in Filter.atTop,
      ‖(constField T (n : OnePoint ℕ) - constField T OnePoint.infty) (ej j)‖ < ε' / (k : ℝ) := by
    intro j _
    have htend := (OnePoint.continuous_iff_from_nat _).mp
      (continuous_constField_apply T (ej j))
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend (ε' / (k : ℝ)) (div_pos hε' hkpos)
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by
      simpa [dist_eq_norm, sub_apply] using hN n hn⟩
  rw [← Filter.eventually_all_finset] at hcoord
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hcoord
  refine ⟨N, fun n hn => ?_⟩
  let D := constField T (n : OnePoint ℕ) - constField T OnePoint.infty
  have hbound : ‖D.comp (ell2ProjP k)‖ ≤ ∑ j ∈ Finset.range k, ‖D (ej j)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun j _ => norm_nonneg (D (ej j))) fun u => ?_
    change ‖D (ell2ProjP k u)‖ ≤ _
    rw [ell2ProjP_sum_basis k u, map_sum]
    let f : ℕ → Ell2Real := fun j => D ((u j) • ej j)
    have h1 : ‖∑ j ∈ Finset.range k, f j‖ ≤ ∑ j ∈ Finset.range k, ‖f j‖ :=
      norm_sum_le (Finset.range k) f
    have h2 : ∑ j ∈ Finset.range k, ‖f j‖ ≤ ∑ j ∈ Finset.range k, ‖D (ej j)‖ * ‖u‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      dsimp only [f]
      rw [map_smul, norm_smul, Real.norm_eq_abs, mul_comm]
      have huj : |u j| ≤ ‖u‖ := by
        simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) u j
      exact mul_le_mul_of_nonneg_left huj (norm_nonneg (D (ej j)))
    rw [← Finset.sum_mul] at h2
    exact h1.trans h2
  have hlt_sum : ∑ j ∈ Finset.range k, ‖D (ej j)‖ < ε' := by
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hk0)
      fun j hj => hN n hn j hj
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hkpos.ne'] at hlt
  exact hbound.trans_lt hlt_sum

/-- Corner-chopping norm estimate for a skew-adjoint operator `Δ` on `ℓ₂`:
`‖Δ - Q_k Δ Q_k‖ ≤ √2 * ‖Δ P_k‖`. -/
private theorem cornerChop_norm_le {Δ : Ell2Real →L[ℝ] Ell2Real} (hΔ : IsSkewAdjoint Δ) (k : ℕ) :
    ‖Δ - (ell2ProjQ k).comp (Δ.comp (ell2ProjQ k))‖ ≤ Real.sqrt 2 * ‖Δ.comp (ell2ProjP k)‖ := by
  set Pk := ell2ProjP k
  set Qk := ell2ProjQ k
  set Mn := ‖Δ.comp Pk‖
  have hMn : 0 ≤ Mn := norm_nonneg (Δ.comp Pk)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg 2) hMn) fun u => ?_
  set uP := Pk u
  set uQ := Qk u
  have hu_eq : u = uP + uQ := by dsimp [uP, uQ, Pk, Qk, ell2ProjQ]; simp
  have hsplit_u : (Δ - Qk.comp (Δ.comp Qk)) u = Pk (Δ uP + Δ uQ) + Qk (Δ uP) := by
    change Δ u - Qk (Δ uQ) = _
    have h2 : Δ u = Pk (Δ u) + Qk (Δ u) := by simp [Pk, Qk, ell2ProjQ]
    have h3 : Δ u = Δ uP + Δ uQ := by rw [← map_add, ← hu_eq]
    rw [h2, h3, map_add Qk (Δ uP) (Δ uQ)]; abel
  have hPΔQ_le : ‖Pk (Δ uQ)‖ ≤ Mn * ‖uQ‖ := by
    by_cases hz : Pk (Δ uQ) = 0
    · rw [hz, norm_zero]; exact mul_nonneg hMn (norm_nonneg uQ)
    have hp : 0 < ‖Pk (Δ uQ)‖ := norm_pos_iff.mpr hz
    set v := ‖Pk (Δ uQ)‖⁻¹ • Pk (Δ uQ)
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    have hinner : ‖Pk (Δ uQ)‖ = -inner ℝ (Δ (Pk v)) uQ := by
      have h1 : ‖Pk (Δ uQ)‖ = inner ℝ v (Pk (Δ uQ)) := by
        dsimp only [v]
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq,
          ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
      have h2 : inner ℝ v (Pk (Δ uQ)) = inner ℝ (Pk v) (Δ uQ) :=
        (ell2ProjP_selfAdjoint k v (Δ uQ)).symm
      exact h1.trans (h2.trans (hΔ (Pk v) uQ))
    rw [hinner]
    calc -inner ℝ (Δ (Pk v)) uQ ≤ |inner ℝ (Δ (Pk v)) uQ| := neg_le_abs _
      _ ≤ ‖Δ (Pk v)‖ * ‖uQ‖ := abs_real_inner_le_norm _ _
      _ ≤ (Mn * ‖v‖) * ‖uQ‖ := mul_le_mul_of_nonneg_right ((Δ.comp Pk).le_opNorm v) (norm_nonneg uQ)
      _ = Mn * ‖uQ‖ := by rw [hv, mul_one]
  have hΔuP_sq : ‖Pk (Δ uP)‖ ^ 2 + ‖Qk (Δ uP)‖ ^ 2 ≤ Mn ^ 2 * ‖uP‖ ^ 2 := by
    have hpyth : ‖Pk (Δ uP)‖ ^ 2 + ‖Qk (Δ uP)‖ ^ 2 = ‖Δ uP‖ ^ 2 :=
      ell2ProjP_norm_sq_add_Q k (Δ uP)
    rw [hpyth]
    have h1 : ‖Δ uP‖ ≤ Mn * ‖uP‖ := by
      have heq : Δ uP = (Δ.comp Pk) uP := by
        change Δ uP = Δ (Pk uP); dsimp only [uP, Pk]; rw [ell2ProjP_comp_P]
      rw [heq]; exact (Δ.comp Pk).le_opNorm uP
    have h2 := pow_le_pow_left₀ (norm_nonneg (Δ uP)) h1 2
    rwa [mul_pow] at h2
  have hPΔuP_le : ‖Pk (Δ uP)‖ ≤ Mn * ‖uP‖ :=
    le_of_sq_le_sq_real
      (by linarith [sq_nonneg ‖Qk (Δ uP)‖, mul_pow Mn ‖uP‖ 2])
      (mul_nonneg hMn (norm_nonneg uP))
  have hsq_u : ‖(Δ - Qk.comp (Δ.comp Qk)) u‖ ^ 2 ≤ (Real.sqrt 2 * Mn * ‖u‖) ^ 2 := by
    have horth : inner ℝ (Pk (Δ uP + Δ uQ)) (Qk (Δ uP)) = 0 := ell2ProjP_inner_Q k _ _
    rw [hsplit_u, norm_add_sq_real, horth, mul_zero, add_zero, map_add]
    have htri := pow_le_pow_left₀ (norm_nonneg (Pk (Δ uP) + Pk (Δ uQ)))
      ((norm_add_le (Pk (Δ uP)) (Pk (Δ uQ))).trans (add_le_add le_rfl hPΔQ_le)) 2
    have hnorm_sum : ‖uP‖ ^ 2 + ‖uQ‖ ^ 2 = ‖u‖ ^ 2 := ell2ProjP_norm_sq_add_Q k u
    have hcs : (‖uP‖ + ‖uQ‖) ^ 2 ≤ 2 * ‖u‖ ^ 2 := by
      nlinarith [sq_nonneg (‖uP‖ - ‖uQ‖), hnorm_sum]
    have hcross : ‖Pk (Δ uP)‖ * (Mn * ‖uQ‖) ≤ Mn * ‖uP‖ * (Mn * ‖uQ‖) :=
      mul_le_mul_of_nonneg_right hPΔuP_le (mul_nonneg hMn (norm_nonneg uQ))
    have hMn2 : (‖uP‖ + ‖uQ‖) ^ 2 * Mn ^ 2 ≤ 2 * ‖u‖ ^ 2 * Mn ^ 2 :=
      mul_le_mul_of_nonneg_right hcs (sq_nonneg Mn)
    have hexp1 : (‖Pk (Δ uP)‖ + Mn * ‖uQ‖) ^ 2 =
        ‖Pk (Δ uP)‖ ^ 2 + 2 * (‖Pk (Δ uP)‖ * (Mn * ‖uQ‖)) + Mn ^ 2 * ‖uQ‖ ^ 2 := by ring
    have hexp2 : (‖uP‖ + ‖uQ‖) ^ 2 * Mn ^ 2 =
        Mn ^ 2 * ‖uP‖ ^ 2 + 2 * (Mn * ‖uP‖ * (Mn * ‖uQ‖)) + Mn ^ 2 * ‖uQ‖ ^ 2 := by ring
    have hexp3 : 2 * ‖u‖ ^ 2 * Mn ^ 2 = 2 * Mn ^ 2 * ‖u‖ ^ 2 := by ring
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  exact le_of_sq_le_sq_real hsq_u (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hMn) (norm_nonneg u))

/-- Theorem 5.4 (`CL-07(2)`): Strict positivity of `n'(c(ℓ₂))` via corner-chopping SOT
approximation:
`1 / (√(343/243) + √2 * (√(343/243) + 1)) ≤ n'(C(OnePoint ℕ, ℓ₂))` and the lower bound strictly
exceeds `2335 / 10000`. -/
theorem cl07_c_l2_positivity :
    1 / (Real.sqrt (343 / 243) + Real.sqrt 2 * (Real.sqrt (343 / 243) + 1)) ≤
      secondNumericalIndex C(OnePoint ℕ, Ell2Real) ∧
    (2335 : ℝ) / 10000 <
      1 / (Real.sqrt (343 / 243) + Real.sqrt 2 * (Real.sqrt (343 / 243) + 1)) := by
  set cInv : ℝ := Real.sqrt (343 / 243)
  set M_const : ℝ := cInv + Real.sqrt 2 * (cInv + 1)
  have hcInv_gt1 : 1 < cInv := by
    have : (1 : ℝ) ^ 2 < 343 / 243 := by norm_num
    exact (Real.lt_sqrt zero_le_one).mpr this
  have hM_pos : 0 < M_const := by positivity
  have hM_ge2 : 2 ≤ M_const := by
    have hsq2 : 1 < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
    nlinarith
  have : Nontrivial C(OnePoint ℕ, Ell2Real) := by
    refine ⟨⟨ContinuousMap.const _ (lp.single 2 0 (1 : ℝ)), 0, fun h => ?_⟩⟩
    have h0 := congrArg (fun f : C(OnePoint ℕ, Ell2Real) => ‖f OnePoint.infty‖) h
    simp [lp.norm_single (by norm_num : (0 : ENNReal) < 2)] at h0
  have hlower : 1 / M_const ≤ secondNumericalIndex C(OnePoint ℕ, Ell2Real) := by
    rw [one_div]
    refine le_secondNumericalIndex fun T => ?_
    set V := numericalRadius T
    have hV : 0 ≤ V := numericalRadius_nonneg T
    suffices hq : quotientNorm T ≤ M_const * V by
      calc M_const⁻¹ * quotientNorm T ≤ M_const⁻¹ * (M_const * V) :=
            mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hM_pos.le)
        _ = V := inv_mul_cancel_left₀ hM_pos.ne' _
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set ε' := ε / (Real.sqrt 2 + 1)
    have hε' : 0 < ε' := div_pos hε (by positivity)
    let C := constField T
    let D_inf := skewPart (C OnePoint.infty)
    let S_inf := symPart (C OnePoint.infty)
    have hSinf_norm : ‖S_inf‖ ≤ V := by
      refine symPart_opNorm_le_of_quad (symPart_inner_comm _) hV fun u hu => ?_
      rw [inner_symPart_self]
      have hpair : IsNormingPair (ContinuousMap.const (OnePoint ℕ) u) (evalInnerDual OnePoint.infty u) := by
        refine ⟨le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun _ => hu.le) ?_,
          evalInnerDual_norm OnePoint.infty hu, ?_⟩
        · calc (1 : ℝ) = ‖ContinuousMap.const (OnePoint ℕ) u OnePoint.infty‖ := hu.symm
            _ ≤ ‖ContinuousMap.const (OnePoint ℕ) u‖ := ContinuousMap.norm_coe_le_norm _ _
        · simp [evalInnerDual_apply, hu]
      exact le_numericalRadius T hpair
    let W : ℕ → (Ell2Real →L[ℝ] Ell2Real) := fun n => skewPart (siteDiagBlock T n)
    have hD_norm : ‖D_inf‖ ≤ ‖T‖ := (norm_skewPart_le _).trans (norm_constField_le T OnePoint.infty)
    have hW_norm : ∀ n, ‖W n‖ ≤ ‖T‖ := fun n => (norm_skewPart_le _).trans (norm_siteDiagBlock_le T n)
    have hsite_res : ∀ (n : ℕ) (x : C(OnePoint ℕ, Ell2Real)),
        ‖T x (n : OnePoint ℕ) - W n (x (n : OnePoint ℕ))‖ ≤ cInv * V * ‖x‖ :=
      fun n x => siteDiagBlock_residual_le T n x
    have hE_norm : ∀ n : ℕ, ‖C (n : OnePoint ℕ) - W n‖ ≤ cInv * V := fun n =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => by
        have h := hsite_res n (ContinuousMap.const (OnePoint ℕ) u)
        have hconst : ‖ContinuousMap.const (OnePoint ℕ) u‖ ≤ ‖u‖ :=
          (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun _ => le_rfl
        exact h.trans (mul_le_mul_of_nonneg_left hconst (by positivity))
    let Nseq : ℕ → ℕ :=
      Nat.rec 0 fun m prev =>
        max (prev + 1) (Classical.choose (exists_cutoff_constField_proj T hε' (m + 1)))
    have hNseq_mono : StrictMono Nseq := strictMono_nat_of_lt_succ fun k => by
      change Nseq k < max (Nseq k + 1) _
      omega
    have hNseq_spec : ∀ k n : ℕ, Nseq k ≤ n →
        ‖(C (n : OnePoint ℕ) - C OnePoint.infty).comp (ell2ProjP k)‖ < ε' := by
      intro k n hkn
      cases k with
      | zero =>
        have hzero : (C (n : OnePoint ℕ) - C OnePoint.infty).comp (ell2ProjP 0) = 0 := by
          refine ContinuousLinearMap.ext fun u => ?_
          simp [ell2ProjP_sum_basis]
        rw [hzero, norm_zero]; exact hε'
      | succ k' =>
        have hkn' : max (Nseq k' + 1)
            (Classical.choose (exists_cutoff_constField_proj T hε' (k' + 1))) ≤ n := hkn
        exact Classical.choose_spec (exists_cutoff_constField_proj T hε' (k' + 1)) n
          (le_trans (le_max_right _ _) hkn')
    let kSeq : ℕ → ℕ :=
      Nat.rec 0 fun n prev => if Nseq (prev + 1) ≤ n + 1 then prev + 1 else prev
    have hkSeq_inv : ∀ n : ℕ, Nseq (kSeq n) ≤ n ∧ n < Nseq (kSeq n + 1) := by
      intro n
      induction n with
      | zero =>
        change Nseq 0 ≤ 0 ∧ 0 < Nseq 1
        have h0 : Nseq 0 = 0 := rfl
        have h1 : Nseq 0 < Nseq 1 := hNseq_mono Nat.zero_lt_one
        omega
      | succ n ih =>
        change Nseq (if Nseq (kSeq n + 1) ≤ n + 1 then kSeq n + 1 else kSeq n) ≤ n + 1 ∧
          n + 1 < Nseq ((if Nseq (kSeq n + 1) ≤ n + 1 then kSeq n + 1 else kSeq n) + 1)
        by_cases h : Nseq (kSeq n + 1) ≤ n + 1
        · rw [if_pos h]
          have hstep : Nseq (kSeq n + 1) < Nseq (kSeq n + 1 + 1) :=
            hNseq_mono (Nat.lt_succ_self (kSeq n + 1))
          omega
        · rw [if_neg h]
          omega
    have hkSeq_bound : ∀ n : ℕ, Nseq (kSeq n) ≤ n := fun n => (hkSeq_inv n).1
    have hkSeq_tendsto : Filter.Tendsto kSeq Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro K
      refine ⟨Nseq K, fun n hn => ?_⟩
      by_contra hlt
      have hle : kSeq n + 1 ≤ K := by omega
      have h1 : Nseq (kSeq n + 1) ≤ Nseq K := hNseq_mono.monotone hle
      have h2 : n < Nseq (kSeq n + 1) := (hkSeq_inv n).2
      omega
    -- Corner-chopped skew multiplier `L_n = D_inf + Q_{k_n} (W_n - D_inf) Q_{k_n}`, `L_∞ = D_inf`.
    letI : DecidableEq (OnePoint ℕ) := Classical.decEq (OnePoint ℕ)
    let L : OnePoint ℕ → (Ell2Real →L[ℝ] Ell2Real) := fun t =>
      if h : t = OnePoint.infty then D_inf
      else
        let n := Classical.choose (OnePoint.ne_infty_iff_exists.mp h)
        D_inf + (ell2ProjQ (kSeq n)).comp ((W n - D_inf).comp (ell2ProjQ (kSeq n)))
    have hL_infty : L OnePoint.infty = D_inf := by
      dsimp only [L]; exact dif_pos rfl
    have hL_coe : ∀ n : ℕ, L (n : OnePoint ℕ) =
        D_inf + (ell2ProjQ (kSeq n)).comp ((W n - D_inf).comp (ell2ProjQ (kSeq n))) := by
      intro n
      have hne : (n : OnePoint ℕ) ≠ OnePoint.infty := OnePoint.coe_ne_infty n
      dsimp only [L]
      rw [dif_neg hne]
      have hn : Classical.choose (OnePoint.ne_infty_iff_exists.mp hne) = n :=
        OnePoint.coe_eq_coe.mp (Classical.choose_spec (OnePoint.ne_infty_iff_exists.mp hne))
      rw [hn]
    have hL_skew : ∀ t, IsSkewAdjoint (L t) := by
      intro t
      have hD : IsSkewAdjoint D_inf := isSkewAdjoint_skewPart (C OnePoint.infty)
      cases t with
      | infty => rw [hL_infty]; exact hD
      | coe n =>
        rw [hL_coe n]
        intro u v
        have hW : IsSkewAdjoint (W n) := isSkewAdjoint_skewPart (siteDiagBlock T n)
        have hDuv := hD u v
        have hWuv := hW (ell2ProjQ (kSeq n) u) (ell2ProjQ (kSeq n) v)
        have hD'uv := hD (ell2ProjQ (kSeq n) u) (ell2ProjQ (kSeq n) v)
        change inner ℝ u (D_inf v + ell2ProjQ (kSeq n) ((W n - D_inf) (ell2ProjQ (kSeq n) v))) =
          -inner ℝ (D_inf u + ell2ProjQ (kSeq n) ((W n - D_inf) (ell2ProjQ (kSeq n) u))) v
        rw [inner_add_right, inner_add_left,
          ← ell2ProjQ_selfAdjoint (kSeq n) u ((W n - D_inf) (ell2ProjQ (kSeq n) v)),
          ell2ProjQ_selfAdjoint (kSeq n) ((W n - D_inf) (ell2ProjQ (kSeq n) u)) v,
          sub_apply, sub_apply, inner_sub_right, inner_sub_left]
        linarith
    have hL_norm : ∀ t, ‖L t‖ ≤ 3 * ‖T‖ := by
      intro t
      cases t with
      | infty => rw [hL_infty]; linarith [norm_nonneg T]
      | coe n =>
        rw [hL_coe n]
        have hQ := ell2ProjQ_opNorm_le (kSeq n)
        have hcomp : ‖(ell2ProjQ (kSeq n)).comp ((W n - D_inf).comp (ell2ProjQ (kSeq n)))‖ ≤ 2 * ‖T‖ := by
          calc ‖(ell2ProjQ (kSeq n)).comp ((W n - D_inf).comp (ell2ProjQ (kSeq n)))‖
              ≤ ‖ell2ProjQ (kSeq n)‖ * ‖(W n - D_inf).comp (ell2ProjQ (kSeq n))‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ 1 * (‖W n - D_inf‖ * ‖ell2ProjQ (kSeq n)‖) :=
                mul_le_mul hQ (ContinuousLinearMap.opNorm_comp_le _ _)
                  (norm_nonneg ((W n - D_inf).comp (ell2ProjQ (kSeq n)))) zero_le_one
            _ ≤ 1 * ((‖W n‖ + ‖D_inf‖) * 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (norm_sub_le _ _) hQ (norm_nonneg (ell2ProjQ (kSeq n)))
                    (add_nonneg (norm_nonneg (W n)) (norm_nonneg D_inf))) zero_le_one
            _ ≤ 2 * ‖T‖ := by linarith [hW_norm n]
        exact (norm_add_le _ _).trans (by linarith)
    have hL_sot : ∀ u : Ell2Real, Continuous (fun t : OnePoint ℕ => L t u) := by
      intro u
      rw [OnePoint.continuous_iff_from_nat, Metric.tendsto_atTop]
      intro δ hδ
      have hTpos : 0 < 2 * ‖T‖ + 1 := by linarith [norm_nonneg T]
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ((ell2ProjQ_tendsto_zero u).comp hkSeq_tendsto)
        (δ / (2 * ‖T‖ + 1)) (div_pos hδ hTpos)
      refine ⟨N, fun n hn => ?_⟩
      rw [hL_coe n, hL_infty]
      change dist (D_inf u + ell2ProjQ (kSeq n) ((W n - D_inf) (ell2ProjQ (kSeq n) u))) (D_inf u) < δ
      rw [dist_eq_norm, add_sub_cancel_left]
      have hQ := ell2ProjQ_opNorm_le (kSeq n)
      have hqn := hN n hn
      change dist ‖ell2ProjQ (kSeq n) u‖ 0 < δ / (2 * ‖T‖ + 1) at hqn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hqn
      calc ‖ell2ProjQ (kSeq n) ((W n - D_inf) (ell2ProjQ (kSeq n) u))‖
          ≤ ‖ell2ProjQ (kSeq n)‖ * ‖(W n - D_inf) (ell2ProjQ (kSeq n) u)‖ :=
            (ell2ProjQ (kSeq n)).le_opNorm _
        _ ≤ 1 * (‖W n - D_inf‖ * ‖ell2ProjQ (kSeq n) u‖) :=
            mul_le_mul hQ ((W n - D_inf).le_opNorm _) (norm_nonneg _) zero_le_one
        _ ≤ (2 * ‖T‖ + 1) * ‖ell2ProjQ (kSeq n) u‖ := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_right
              ((norm_sub_le _ _).trans (by linarith [hW_norm n])) (norm_nonneg _)
        _ < (2 * ‖T‖ + 1) * (δ / (2 * ‖T‖ + 1)) := mul_lt_mul_of_pos_left hqn hTpos
        _ = δ := mul_div_cancel₀ δ hTpos.ne'
    have h3T : 0 ≤ 3 * ‖T‖ := mul_nonneg (by norm_num) (norm_nonneg T)
    let ML := sotMulOp L h3T hL_norm hL_sot
    have hMLZ : numericalRadius ML = 0 :=
      numericalRadius_sotMulOp_eq_zero L h3T hL_norm hL_sot hL_skew
    have hres : ‖T - ML‖ ≤ M_const * V + ε := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
      change ‖T x t - L t (x t)‖ ≤ (M_const * V + ε) * ‖x‖
      cases t with
      | infty =>
        rw [hL_infty]
        change ‖T x OnePoint.infty - skewPart (constField T OnePoint.infty) (x OnePoint.infty)‖ ≤
          (M_const * V + ε) * ‖x‖
        have h1 : ‖T x OnePoint.infty - skewPart (constField T OnePoint.infty) (x OnePoint.infty)‖ ≤
            2 * V * ‖x‖ := continuousMap_pointwise_two_v_bound T OnePoint.infty x
        have h2 : 2 * V ≤ M_const * V + ε := by linarith [mul_le_mul_of_nonneg_right hM_ge2 hV]
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))
      | coe n =>
        set Δ := W n - D_inf
        set Pk := ell2ProjP (kSeq n)
        set Qk := ell2ProjQ (kSeq n)
        have hΔ_skew : IsSkewAdjoint Δ := fun u v => by
          simp only [Δ, sub_apply, inner_sub_right, inner_sub_left]
          linarith [isSkewAdjoint_skewPart (siteDiagBlock T n) u v,
            isSkewAdjoint_skewPart (C OnePoint.infty) u v]
        have hΔ_eq : Δ = (C (n : OnePoint ℕ) - C OnePoint.infty) - (C (n : OnePoint ℕ) - W n) + S_inf := by
          refine ContinuousLinearMap.ext fun u => ?_
          have hCinf := congrArg (fun F : Ell2Real →L[ℝ] Ell2Real => F u) (sub_skewPart (C OnePoint.infty))
          simp only [Δ, D_inf, S_inf, add_apply, sub_apply] at hCinf ⊢
          rw [← hCinf]; abel
        have hMn_le : ‖Δ.comp Pk‖ ≤ ε' + (cInv + 1) * V := by
          have hP1 : ‖Pk‖ ≤ 1 := ell2ProjP_opNorm_le (kSeq n)
          have hsplit : Δ.comp Pk = (C (n : OnePoint ℕ) - C OnePoint.infty).comp Pk -
              (C (n : OnePoint ℕ) - W n).comp Pk + S_inf.comp Pk := by
            rw [hΔ_eq]; refine ContinuousLinearMap.ext fun u => ?_; simp
          rw [hsplit]
          have h1 : ‖(C (n : OnePoint ℕ) - C OnePoint.infty).comp Pk‖ < ε' :=
            hNseq_spec (kSeq n) n (hkSeq_bound n)
          have h2 : ‖(C (n : OnePoint ℕ) - W n).comp Pk‖ ≤ cInv * V :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              ((mul_le_mul (hE_norm n) hP1 (norm_nonneg Pk) (by positivity)).trans_eq (mul_one _))
          have h3 : ‖S_inf.comp Pk‖ ≤ V :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              ((mul_le_mul hSinf_norm hP1 (norm_nonneg Pk) hV).trans_eq (mul_one _))
          have htri : ‖(C (n : OnePoint ℕ) - C OnePoint.infty).comp Pk -
                (C (n : OnePoint ℕ) - W n).comp Pk + S_inf.comp Pk‖ ≤
              ‖(C (n : OnePoint ℕ) - C OnePoint.infty).comp Pk‖ +
              ‖(C (n : OnePoint ℕ) - W n).comp Pk‖ + ‖S_inf.comp Pk‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          linarith
        have hWL_eq : W n - L (n : OnePoint ℕ) = Δ - Qk.comp (Δ.comp Qk) := by
          refine ContinuousLinearMap.ext fun u => ?_
          rw [sub_apply, hL_coe n]
          change W n u - (D_inf u + Qk (Δ (Qk u))) = (W n u - D_inf u) - Qk (Δ (Qk u))
          abel
        have hWL_norm : ‖W n - L (n : OnePoint ℕ)‖ ≤ Real.sqrt 2 * ‖Δ.comp Pk‖ := by
          rw [hWL_eq]; exact cornerChop_norm_le hΔ_skew (kSeq n)
        have hsplit : T x (n : OnePoint ℕ) - L (n : OnePoint ℕ) (x (n : OnePoint ℕ)) =
            (T x (n : OnePoint ℕ) - W n (x (n : OnePoint ℕ))) +
              (W n - L (n : OnePoint ℕ)) (x (n : OnePoint ℕ)) := by
          simp [sub_apply]
        rw [hsplit]
        have h1 := hsite_res n x
        have h2 : ‖(W n - L (n : OnePoint ℕ)) (x (n : OnePoint ℕ))‖ ≤
            Real.sqrt 2 * (ε' + (cInv + 1) * V) * ‖x‖ := by
          calc ‖(W n - L (n : OnePoint ℕ)) (x (n : OnePoint ℕ))‖
              ≤ ‖W n - L (n : OnePoint ℕ)‖ * ‖x (n : OnePoint ℕ)‖ := (W n - L (n : OnePoint ℕ)).le_opNorm _
            _ ≤ (Real.sqrt 2 * ‖Δ.comp Pk‖) * ‖x‖ :=
                mul_le_mul hWL_norm (ContinuousMap.norm_coe_le_norm x _) (norm_nonneg _)
                  (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg (Δ.comp Pk)))
            _ ≤ (Real.sqrt 2 * (ε' + (cInv + 1) * V)) * ‖x‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMn_le (Real.sqrt_nonneg 2))
                  (norm_nonneg x)
        have hε_bound : Real.sqrt 2 * ε' ≤ ε := by
          dsimp only [ε']
          rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_add, mul_one, mul_comm ε]
          linarith
        have hcoef : cInv * V + Real.sqrt 2 * (ε' + (cInv + 1) * V) ≤ M_const * V + ε := by
          dsimp only [M_const]
          linarith [show Real.sqrt 2 * (ε' + (cInv + 1) * V) =
              Real.sqrt 2 * ε' + Real.sqrt 2 * (cInv + 1) * V by ring,
            show (cInv + Real.sqrt 2 * (cInv + 1)) * V =
              cInv * V + Real.sqrt 2 * (cInv + 1) * V by ring]
        refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
        calc cInv * V * ‖x‖ + Real.sqrt 2 * (ε' + (cInv + 1) * V) * ‖x‖
            = (cInv * V + Real.sqrt 2 * (ε' + (cInv + 1) * V)) * ‖x‖ := by ring
          _ ≤ (M_const * V + ε) * ‖x‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg x)
    exact (quotientNorm_le hMLZ).trans hres
  -- Exact rational verification `1 / M_const > 2335 / 10000`.
  have hdec : (2335 : ℝ) / 10000 < 1 / M_const := by
    rw [lt_div_iff₀ hM_pos]
    have hcInv_lt : cInv < 118808 / 100000 :=
      (Real.sqrt_lt_sqrt (by norm_num)
        (by norm_num : (343 : ℝ) / 243 < (118808 / 100000) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
    have hsq2_lt : Real.sqrt 2 < 141422 / 100000 :=
      (Real.sqrt_lt_sqrt (by norm_num)
        (by norm_num : (2 : ℝ) < (141422 / 100000) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
    have hprod : Real.sqrt 2 * (cInv + 1) < (141422 / 100000) * (218808 / 100000) :=
      mul_lt_mul'' hsq2_lt (by linarith) (Real.sqrt_nonneg 2) (by linarith)
    have hM_lt : M_const < 428251 / 100000 := by
      dsimp only [M_const]; linarith
    linarith
  exact ⟨hlower, hdec⟩

end Theorem54

end SecondNumericalIndexHilbertFunctionSpaces
