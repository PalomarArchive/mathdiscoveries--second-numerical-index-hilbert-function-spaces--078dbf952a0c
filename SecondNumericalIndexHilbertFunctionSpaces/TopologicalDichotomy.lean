/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexHilbertFunctionSpaces.ContinuousMapLie
public import SecondNumericalIndexHilbertFunctionSpaces.SequenceSpaces
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.ExtremallyDisconnected
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Theorem Package 3: Topological Dichotomy on `C(K, H)` (`CL-02(2)`, `CL-03(1)`, `CL-03(2)`)

Proves unconditionally in pure-kernel Lean 4:
- Theorem 3.2 (`cl02_extremally_disconnected`, `CL-02(2)`): Dedekind completeness of `C(K, ℝ)` for
  extremally disconnected compact Hausdorff `K`, regular decomposition of scalar operators,
  comeager agreement with pointwise Riesz–Markov–Kakutani diagonal atoms, pointwise atomic
  residual bound `≤ √(343/243) * v(T)`, contractive projection `P : L(C(K, H)) → Z(C(K, H))`, and
  exact value `n'(C(K, H)) = √(243/343)` whenever `|K| ≥ 2` and `2 ≤ dim H < ∞`.
- Theorem 3.4 (`cl03_retraction_criterion`, `CL-03(1)`): For every nonempty compact Hausdorff `K`,
  every finite-dimensional real Hilbert space `H` with `2 ≤ dim H < ∞`, and every closed subset
  `F ⊆ K` whose complement `Fᶜ` is not `C*`-embedded in `K` (`¬ IsCStarEmbedded Fᶜ`), if `F`
  admits either a continuous retraction `r : C(K, K)` onto `F` or a contractive constant-trace
  extension operator on `C(K, H)` (fixing values on `F` and mapping every function constant `= v`
  on `F` to the constant function `v` on all of `K`), then `v(T) = 1`, `‖T + Z‖ = 2`, and
  `n'(C(K, H)) = 1/2`.
- Non-isolated `G_δ` corollary (`nonIsolated_gDelta_gives_half`): For every finite-dimensional
  real Hilbert space `H` with `2 ≤ dim H < ∞`, any compact Hausdorff `K` with a non-isolated `G_δ`
  point satisfies `n'(C(K, H)) = 1/2` (covering `[0, 1]`, Cantor set, `ω + 1`; finite
  dimensionality of `H` is essential since `cl07_strict_breach` gives `n' < 0.4757` for `Ell2Real`).
- Theorem 3.5 (`cl03_zfc_witnesses_cubes_onePoint`, `cl03_stoneCech_nat_contrast`,
  `cl03_basically_disconnected_witness`, `CL-03(2)`): For every finite-dimensional real Hilbert
  space `H` with `2 ≤ dim H < ∞`, ZFC witnesses `[0, 1]^κ`, `{0, 1}^κ`, and `OnePoint κ` for
  uncountable `κ` (with discrete base `κ` in `OnePoint κ`, having no non-isolated `G_δ` points and
  `n' = 1/2`), `StoneCech ℕ` surjection contrast (`n' = √(243/343) > 1/2`), and the basically
  disconnected `F`-space `StoneCech (OnePointLindelofization D)` for uncountable discrete `D` with
  no non-isolated `G_δ` points and `n'(C(βL, H)) = 1/2`.
-/

@[expose] public section

open scoped CompactlySupported MeasureTheory Topology

namespace SecondNumericalIndexHilbertFunctionSpaces

/-! ### Section 1: Theorem 3.2 (`CL-02(2)` — Extremally Disconnected Compact Hausdorff `K`) -/

section ExtremallyDisconnectedTheorem

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

/-- Lemma 3.2a: Dedekind infimum in `C(K, ℝ)` for extremally disconnected compact Hausdorff `K`. -/
theorem dedekind_inf_continuous [ExtremallyDisconnected K] {ℱ : Set C(K, ℝ)}
    (hne : ℱ.Nonempty) {m₀ : ℝ} (hbd : ∀ f ∈ ℱ, ∀ t : K, m₀ ≤ f t) :
    ∃ g : C(K, ℝ), (∀ f ∈ ℱ, ∀ t : K, g t ≤ f t) ∧
      ∀ h : C(K, ℝ), (∀ f ∈ ℱ, ∀ t : K, h t ≤ f t) → ∀ t : K, h t ≤ g t := by
  let p₀ : K → ℝ := fun t => sInf ((fun f : C(K, ℝ) => f t) '' ℱ)
  have hp₀_bdd : ∀ t : K, BddBelow ((fun f : C(K, ℝ) => f t) '' ℱ) := fun t =>
    ⟨m₀, by rintro _ ⟨f, hf, rfl⟩; exact hbd f hf t⟩
  have hp₀_ge : ∀ t : K, m₀ ≤ p₀ t := fun t =>
    le_csInf (hne.image _) (by rintro _ ⟨f, hf, rfl⟩; exact hbd f hf t)
  have hp₀_le : ∀ f ∈ ℱ, ∀ t : K, p₀ t ≤ f t := fun f hf t =>
    csInf_le (hp₀_bdd t) ⟨f, hf, rfl⟩
  have hp₀_usc : ∀ r : ℝ, IsOpen {t : K | p₀ t < r} := by
    intro r
    have heq : {t : K | p₀ t < r} = ⋃ f ∈ ℱ, {t : K | f t < r} := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
      constructor
      · intro hlt
        obtain ⟨y, ⟨f, hf, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (hne.image _) hlt
        exact ⟨f, hf, hy⟩
      · rintro ⟨f, hf, hft⟩
        exact lt_of_le_of_lt (hp₀_le f hf t) hft
    rw [heq]
    exact isOpen_biUnion fun f _ => isOpen_lt f.continuous continuous_const
  let S : K → Set ℝ := fun t =>
    {a : ℝ | ∃ U : Set K, IsOpen U ∧ t ∈ U ∧ ∀ s ∈ U, a ≤ p₀ s}
  have hS_ne : ∀ t : K, (S t).Nonempty := fun t =>
    ⟨m₀, Set.univ, isOpen_univ, trivial, fun s _ => hp₀_ge s⟩
  have hS_bdd : ∀ t : K, BddAbove (S t) := fun t =>
    ⟨p₀ t, by rintro a ⟨U, _, htU, hU⟩; exact hU t htU⟩
  let g₀ : K → ℝ := fun t => sSup (S t)
  have hg₀_le_p₀ : ∀ t : K, g₀ t ≤ p₀ t := fun t =>
    csSup_le (hS_ne t) (by rintro a ⟨U, _, htU, hU⟩; exact hU t htU)
  have hg₀_lsc : ∀ r : ℝ, IsOpen {t : K | r < g₀ t} := by
    intro r
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨a, ⟨U, hUopen, htU, hU⟩, hra⟩ := exists_lt_of_lt_csSup (hS_ne t) ht
    refine Filter.mem_of_superset (hUopen.mem_nhds htU) fun s hs => ?_
    exact lt_of_lt_of_le hra (le_csSup (hS_bdd s) ⟨U, hUopen, hs, hU⟩)
  have hclosure_ge : ∀ r : ℝ, closure {t : K | r < g₀ t} ⊆ {t : K | r ≤ g₀ t} := by
    intro r
    let Ur : Set K := {t : K | r < g₀ t}
    have hUr_open : IsOpen Ur := hg₀_lsc r
    have hdisj : Disjoint Ur {t : K | p₀ t < r} := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      have := hg₀_le_p₀ t
      change r < g₀ t at ht1
      change p₀ t < r at ht2
      linarith
    have hcl_disj : Disjoint (closure Ur) {t : K | p₀ t < r} :=
      hdisj.closure_left (hp₀_usc r)
    have hcl_ge_p₀ : ∀ s ∈ closure Ur, r ≤ p₀ s := by
      intro s hs
      by_contra hlt
      exact Set.disjoint_left.mp hcl_disj hs (not_le.mp hlt)
    have hcl_open : IsOpen (closure Ur) := ExtremallyDisconnected.open_closure Ur hUr_open
    intro t ht
    exact le_csSup (hS_bdd t) ⟨closure Ur, hcl_open, ht, hcl_ge_p₀⟩
  have hg₀_usc : ∀ c₀ : ℝ, IsOpen {t : K | g₀ t < c₀} := by
    intro c₀
    have hcl : IsClosed {t : K | c₀ ≤ g₀ t} := by
      rw [← closure_subset_iff_isClosed]
      intro t ht
      change c₀ ≤ g₀ t
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hsub : {s : K | c₀ ≤ g₀ s} ⊆ {s : K | c₀ - ε < g₀ s} := fun s hs => by
        change c₀ ≤ g₀ s at hs; change c₀ - ε < g₀ s; linarith
      have ht' : t ∈ closure {s : K | c₀ - ε < g₀ s} := closure_mono hsub ht
      have hge := hclosure_ge (c₀ - ε) ht'
      change c₀ - ε ≤ g₀ t at hge
      linarith
    have hcompl : {t : K | g₀ t < c₀} = {t : K | c₀ ≤ g₀ t}ᶜ := by
      ext t; simp [not_le]
    rw [hcompl]
    exact hcl.isOpen_compl
  have hg₀_cont : Continuous g₀ := by
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hopen : IsOpen ({t : K | g₀ t₀ - ε < g₀ t} ∩ {t : K | g₀ t < g₀ t₀ + ε}) :=
      (hg₀_lsc _).inter (hg₀_usc _)
    have hmem : t₀ ∈ {t : K | g₀ t₀ - ε < g₀ t} ∩ {t : K | g₀ t < g₀ t₀ + ε} :=
      ⟨by change g₀ t₀ - ε < g₀ t₀; linarith, by change g₀ t₀ < g₀ t₀ + ε; linarith⟩
    filter_upwards [hopen.mem_nhds hmem] with t ⟨h1, h2⟩
    change g₀ t₀ - ε < g₀ t at h1
    change g₀ t < g₀ t₀ + ε at h2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  refine ⟨⟨g₀, hg₀_cont⟩, fun f hf t => (hg₀_le_p₀ t).trans (hp₀_le f hf t), fun h hh t => ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hopen : IsOpen {s : K | h t - ε < h s} := isOpen_lt continuous_const h.continuous
  have htmem : t ∈ {s : K | h t - ε < h s} := by change h t - ε < h t; linarith
  have hle : h t - ε ≤ g₀ t := by
    refine le_csSup (hS_bdd t) ⟨{s : K | h t - ε < h s}, hopen, htmem, fun s hs => ?_⟩
    change h t - ε < h s at hs
    have hsp : h s ≤ p₀ s := le_csInf (hne.image _) (by rintro _ ⟨f, hf, rfl⟩; exact hh f hf s)
    linarith
  change h t ≤ g₀ t + ε
  linarith

/-- Dual Dedekind supremum in `C(K, ℝ)` for extremally disconnected compact Hausdorff `K`. -/
theorem dedekind_sup_continuous [ExtremallyDisconnected K] {ℱ : Set C(K, ℝ)}
    (hne : ℱ.Nonempty) {M₀ : ℝ} (hbd : ∀ f ∈ ℱ, ∀ t : K, f t ≤ M₀) :
    ∃ g : C(K, ℝ), (∀ f ∈ ℱ, ∀ t : K, f t ≤ g t) ∧
      ∀ h : C(K, ℝ), (∀ f ∈ ℱ, ∀ t : K, f t ≤ h t) → ∀ t : K, g t ≤ h t := by
  let 𝒢 : Set C(K, ℝ) := (fun f => -f) '' ℱ
  have h𝒢_ne : 𝒢.Nonempty := hne.image _
  have h𝒢_bd : ∀ f' ∈ 𝒢, ∀ t : K, -M₀ ≤ f' t := by
    rintro _ ⟨f, hf, rfl⟩ t
    change -M₀ ≤ -f t
    linarith [hbd f hf t]
  obtain ⟨g', hg'1, hg'2⟩ := dedekind_inf_continuous h𝒢_ne h𝒢_bd
  refine ⟨-g', fun f hf t => ?_, fun h hh t => ?_⟩
  · have := hg'1 (-f) ⟨f, hf, rfl⟩ t
    change g' t ≤ -f t at this
    change f t ≤ -g' t
    linarith
  · have h1 := hg'2 (-h) (by rintro _ ⟨f, hf, rfl⟩ s; change -h s ≤ -f s; linarith [hh f hf s]) t
    change -h t ≤ g' t at h1
    change -g' t ≤ h t
    linarith

/-- Lemma 3.2b: Regular positive decomposition `R = R⁺ - R⁻` of any bounded scalar operator on
`C(K, ℝ)` for extremally disconnected compact Hausdorff `K`. -/
theorem scalar_operator_pos_decomp [ExtremallyDisconnected K]
    (R : C(K, ℝ) →L[ℝ] C(K, ℝ)) :
    ∃ Rpos Rneg : C(K, ℝ) →L[ℝ] C(K, ℝ),
      R = Rpos - Rneg ∧
      (∀ f : C(K, ℝ), (∀ t, 0 ≤ f t) → ∀ t, 0 ≤ Rpos f t) ∧
      (∀ f : C(K, ℝ), (∀ t, 0 ≤ f t) → ∀ t, 0 ≤ Rneg f t) := by
  let absF : C(K, ℝ) → C(K, ℝ) := fun f => ⟨fun t => |f t|, f.continuous.abs⟩
  let posPart : C(K, ℝ) → C(K, ℝ) := fun f => ⟨fun t => max (f t) 0, f.continuous.max continuous_const⟩
  let negPart : C(K, ℝ) → C(K, ℝ) := fun f => ⟨fun t => max (-f t) 0, f.continuous.neg.max continuous_const⟩
  have hset_ex : ∀ f : C(K, ℝ), (∀ t, 0 ≤ f t) →
      ∃ g : C(K, ℝ),
        (∀ h : C(K, ℝ), (∀ t, |h t| ≤ f t) → ∀ t, |R h t| ≤ g t) ∧
        (∀ u : C(K, ℝ), (∀ h : C(K, ℝ), (∀ t, |h t| ≤ f t) → ∀ t, |R h t| ≤ u t) →
          ∀ t, g t ≤ u t) := by
    intro f hf
    let ℱ : Set C(K, ℝ) := {k : C(K, ℝ) | ∃ h : C(K, ℝ), (∀ t, |h t| ≤ f t) ∧ k = absF (R h)}
    have hne : ℱ.Nonempty := ⟨absF (R 0), 0, fun t => by simpa using hf t, rfl⟩
    have hbd : ∀ k ∈ ℱ, ∀ t : K, k t ≤ ‖R‖ * ‖f‖ := by
      rintro _ ⟨h, hh, rfl⟩ t
      change |R h t| ≤ ‖R‖ * ‖f‖
      have hhnorm : ‖h‖ ≤ ‖f‖ :=
        (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun s => by
          rw [Real.norm_eq_abs]
          exact (hh s).trans ((le_abs_self (f s)).trans (by
            simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f s))
      calc |R h t| = ‖R h t‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖R h‖ := ContinuousMap.norm_coe_le_norm (R h) t
        _ ≤ ‖R‖ * ‖h‖ := R.le_opNorm h
        _ ≤ ‖R‖ * ‖f‖ := mul_le_mul_of_nonneg_left hhnorm (norm_nonneg R)
    obtain ⟨g, hg1, hg2⟩ := dedekind_sup_continuous hne hbd
    exact ⟨g, fun h hh t => hg1 (absF (R h)) ⟨h, hh, rfl⟩ t,
      fun u hu t => hg2 u (by rintro _ ⟨h, hh, rfl⟩ s; exact hu h hh s) t⟩
  let absOpPos : ∀ f : C(K, ℝ), (∀ t, 0 ≤ f t) → C(K, ℝ) :=
    fun f hf => Classical.choose (hset_ex f hf)
  have habs_ge : ∀ (f : C(K, ℝ)) (hf : ∀ t, 0 ≤ f t) (h : C(K, ℝ)),
      (∀ t, |h t| ≤ f t) → ∀ t, |R h t| ≤ absOpPos f hf t :=
    fun f hf => (Classical.choose_spec (hset_ex f hf)).1
  have habs_le : ∀ (f : C(K, ℝ)) (hf : ∀ t, 0 ≤ f t) (u : C(K, ℝ)),
      (∀ h : C(K, ℝ), (∀ t, |h t| ≤ f t) → ∀ t, |R h t| ≤ u t) →
      ∀ t, absOpPos f hf t ≤ u t :=
    fun f hf => (Classical.choose_spec (hset_ex f hf)).2
  have habs_nonneg : ∀ (f : C(K, ℝ)) (hf : ∀ t, 0 ≤ f t) (t : K), 0 ≤ absOpPos f hf t :=
    fun f hf t => (abs_nonneg (R 0 t)).trans (habs_ge f hf 0 (fun s => by simpa using hf s) t)
  have habs_bound : ∀ (f : C(K, ℝ)) (hf : ∀ t, 0 ≤ f t) (t : K), absOpPos f hf t ≤ ‖R‖ * ‖f‖ := by
    intro f hf t
    refine habs_le f hf (ContinuousMap.const K (‖R‖ * ‖f‖)) (fun h hh s => ?_) t
    have hhnorm : ‖h‖ ≤ ‖f‖ :=
      (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun r => by
        rw [Real.norm_eq_abs]
        exact (hh r).trans ((le_abs_self (f r)).trans (by
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f r))
    calc |R h s| = ‖R h s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖R h‖ := ContinuousMap.norm_coe_le_norm (R h) s
      _ ≤ ‖R‖ * ‖h‖ := R.le_opNorm h
      _ ≤ ‖R‖ * ‖f‖ := mul_le_mul_of_nonneg_left hhnorm (norm_nonneg R)
  have habs_smul : ∀ {c : ℝ} (hc : 0 ≤ c) (f : C(K, ℝ)) (hf : ∀ t, 0 ≤ f t),
      absOpPos (c • f) (fun t => mul_nonneg hc (hf t)) = c • absOpPos f hf := by
    intro c hc f hf
    ext t
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · have h0 : (0 : ℝ) • f = 0 := zero_smul ℝ f
      refine le_antisymm ?_ ?_
      · have hle := habs_bound ((0 : ℝ) • f) (fun t => mul_nonneg le_rfl (hf t)) t
        have hnorm0 : ‖(0 : ℝ) • f‖ = 0 := by rw [h0, norm_zero]
        rw [hnorm0, mul_zero] at hle
        exact hle.trans_eq (by simp)
      · simpa using habs_nonneg ((0 : ℝ) • f) (fun t => mul_nonneg le_rfl (hf t)) t
    · refine le_antisymm ?_ ?_
      · refine habs_le (c • f) (fun s => mul_nonneg hc (hf s)) (c • absOpPos f hf) (fun h hh s => ?_) t
        have hh' : ∀ r, |(c⁻¹ • h) r| ≤ f r := fun r => by
          change |c⁻¹ * h r| ≤ f r
          rw [abs_mul, abs_of_pos (inv_pos.mpr hcpos)]
          have h1 : |h r| ≤ c * f r := hh r
          exact (inv_mul_le_iff₀ hcpos).mpr h1
        have hstep := habs_ge f hf (c⁻¹ • h) hh' s
        rw [map_smul] at hstep
        change |c⁻¹ * R h s| ≤ absOpPos f hf s at hstep
        rw [abs_mul, abs_of_pos (inv_pos.mpr hcpos)] at hstep
        change |R h s| ≤ c * absOpPos f hf s
        exact (inv_mul_le_iff₀ hcpos).mp hstep
      · have hle := habs_le f hf (c⁻¹ • absOpPos (c • f) (fun s => mul_nonneg hc (hf s)))
          (fun h hh s => ?_) t
        · change absOpPos f hf t ≤ c⁻¹ * absOpPos (c • f) (fun s => mul_nonneg hc (hf s)) t at hle
          change c * absOpPos f hf t ≤ absOpPos (c • f) (fun s => mul_nonneg hc (hf s)) t
          exact (le_inv_mul_iff₀ hcpos).mp hle
        · have hh' : ∀ r, |(c • h) r| ≤ (c • f) r := fun r => by
            change |c * h r| ≤ c * f r
            rw [abs_mul, abs_of_pos hcpos]
            exact mul_le_mul_of_nonneg_left (hh r) hc
          have hstep := habs_ge (c • f) (fun s => mul_nonneg hc (hf s)) (c • h) hh' s
          rw [map_smul] at hstep
          change |c * R h s| ≤ absOpPos (c • f) (fun s => mul_nonneg hc (hf s)) s at hstep
          rw [abs_mul, abs_of_pos hcpos] at hstep
          change |R h s| ≤ c⁻¹ * absOpPos (c • f) (fun s => mul_nonneg hc (hf s)) s
          exact (le_inv_mul_iff₀ hcpos).mpr hstep
  have habs_add : ∀ (f₁ f₂ : C(K, ℝ)) (hf₁ : ∀ t, 0 ≤ f₁ t) (hf₂ : ∀ t, 0 ≤ f₂ t),
      absOpPos (f₁ + f₂) (fun t => add_nonneg (hf₁ t) (hf₂ t)) =
        absOpPos f₁ hf₁ + absOpPos f₂ hf₂ := by
    intro f₁ f₂ hf₁ hf₂
    ext t
    refine le_antisymm ?_ ?_
    · refine habs_le (f₁ + f₂) (fun s => add_nonneg (hf₁ s) (hf₂ s))
        (absOpPos f₁ hf₁ + absOpPos f₂ hf₂) (fun g hg s => ?_) t
      let g₁ : C(K, ℝ) := ⟨fun r => max (-f₁ r) (min (g r) (f₁ r)),
        f₁.continuous.neg.max (g.continuous.min f₁.continuous)⟩
      let g₂ : C(K, ℝ) := g - g₁
      have hg₁ : ∀ r, |g₁ r| ≤ f₁ r := fun r => by
        change |max (-f₁ r) (min (g r) (f₁ r))| ≤ f₁ r
        rw [abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith [hf₁ r]) (min_le_right _ _)⟩
      have hg₂ : ∀ r, |g₂ r| ≤ f₂ r := fun r => by
        change |g r - max (-f₁ r) (min (g r) (f₁ r))| ≤ f₂ r
        have hgr := abs_le.mp (hg r)
        change -(f₁ r + f₂ r) ≤ g r ∧ g r ≤ f₁ r + f₂ r at hgr
        by_cases h1 : g r ≤ -f₁ r
        · have hmin : min (g r) (f₁ r) = g r := min_eq_left (by linarith [hf₁ r])
          have hmax : max (-f₁ r) (min (g r) (f₁ r)) = -f₁ r := by rw [hmin]; exact max_eq_left h1
          rw [hmax, sub_neg_eq_add, abs_le]; exact ⟨by linarith, by linarith⟩
        · by_cases h2 : f₁ r ≤ g r
          · have hmin : min (g r) (f₁ r) = f₁ r := min_eq_right h2
            have hmax : max (-f₁ r) (min (g r) (f₁ r)) = f₁ r := by
              rw [hmin]; exact max_eq_right (by linarith [hf₁ r])
            rw [hmax, abs_le]; exact ⟨by linarith, by linarith⟩
          · have hmin : min (g r) (f₁ r) = g r := min_eq_left (le_of_not_ge h2)
            have hmax : max (-f₁ r) (min (g r) (f₁ r)) = g r := by
              rw [hmin]; exact max_eq_right (le_of_not_ge h1)
            rw [hmax, sub_self, abs_zero]; exact hf₂ r
      have hdecomp : g = g₁ + g₂ := by dsimp [g₂]; abel
      rw [hdecomp, map_add]
      change |R g₁ s + R g₂ s| ≤ absOpPos f₁ hf₁ s + absOpPos f₂ hf₂ s
      exact (abs_add_le _ _).trans (add_le_add (habs_ge f₁ hf₁ g₁ hg₁ s) (habs_ge f₂ hf₂ g₂ hg₂ s))
    · have hstep1 : ∀ g₂ : C(K, ℝ), (∀ r, |g₂ r| ≤ f₂ r) →
          ∀ s, absOpPos f₁ hf₁ s ≤ absOpPos (f₁ + f₂) (fun r => add_nonneg (hf₁ r) (hf₂ r)) s - |R g₂ s| := by
        intro g₂ hg₂ s
        refine habs_le f₁ hf₁
          (absOpPos (f₁ + f₂) (fun r => add_nonneg (hf₁ r) (hf₂ r)) - absF (R g₂))
          (fun g₁ hg₁ r => ?_) s
        have hp : ∀ q, |(g₁ + g₂) q| ≤ (f₁ + f₂) q := fun q =>
          (abs_add_le (g₁ q) (g₂ q)).trans (add_le_add (hg₁ q) (hg₂ q))
        have hm : ∀ q, |(g₁ - g₂) q| ≤ (f₁ + f₂) q := fun q =>
          (abs_sub (g₁ q) (g₂ q)).trans (add_le_add (hg₁ q) (hg₂ q))
        have h1 := habs_ge (f₁ + f₂) (fun q => add_nonneg (hf₁ q) (hf₂ q)) (g₁ + g₂) hp r
        have h2 := habs_ge (f₁ + f₂) (fun q => add_nonneg (hf₁ q) (hf₂ q)) (g₁ - g₂) hm r
        rw [map_add] at h1; rw [map_sub] at h2
        change |R g₁ r + R g₂ r| ≤ _ at h1
        change |R g₁ r - R g₂ r| ≤ _ at h2
        change |R g₁ r| ≤ absOpPos (f₁ + f₂) (fun q => add_nonneg (hf₁ q) (hf₂ q)) r - |R g₂ r|
        rcases abs_cases (R g₁ r) with ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases abs_cases (R g₂ r) with ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases abs_cases (R g₁ r + R g₂ r) with ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases abs_cases (R g₁ r - R g₂ r) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      have hstep2 := habs_le f₂ hf₂
        (absOpPos (f₁ + f₂) (fun r => add_nonneg (hf₁ r) (hf₂ r)) - absOpPos f₁ hf₁)
        (fun g₂ hg₂ r => by
          have := hstep1 g₂ hg₂ r
          change |R g₂ r| ≤ _ - absOpPos f₁ hf₁ r
          linarith) t
      change absOpPos f₂ hf₂ t ≤
        absOpPos (f₁ + f₂) (fun r => add_nonneg (hf₁ r) (hf₂ r)) t - absOpPos f₁ hf₁ t at hstep2
      change absOpPos f₁ hf₁ t + absOpPos f₂ hf₂ t ≤ _
      linarith
  have hpos_nn : ∀ f : C(K, ℝ), ∀ t, 0 ≤ posPart f t := fun f t => le_max_right _ _
  have hneg_nn : ∀ f : C(K, ℝ), ∀ t, 0 ≤ negPart f t := fun f t => le_max_right _ _
  have habs_congr : ∀ {f g : C(K, ℝ)} (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t),
      f = g → absOpPos f hf = absOpPos g hg := by
    rintro f _ hf hg rfl; rfl
  let absOpFun : C(K, ℝ) → C(K, ℝ) := fun f =>
    absOpPos (posPart f) (hpos_nn f) - absOpPos (negPart f) (hneg_nn f)
  have habsOp_eq_of_nonneg : ∀ (f : C(K, ℝ)) (hf : ∀ t, 0 ≤ f t), absOpFun f = absOpPos f hf := by
    intro f hf
    have hp : posPart f = f := by ext t; exact max_eq_left (hf t)
    have hn : negPart f = 0 := by ext t; exact max_eq_right (by linarith [hf t])
    have h0 : absOpPos (0 : C(K, ℝ)) (fun _ => le_rfl) = 0 := by
      ext t
      have h1 := habs_bound 0 (fun _ => le_rfl) t
      have h2 := habs_nonneg 0 (fun _ => le_rfl) t
      rw [norm_zero, mul_zero] at h1
      rw [ContinuousMap.zero_apply]
      exact le_antisymm h1 h2
    dsimp only [absOpFun]
    have hpeq : absOpPos (posPart f) (hpos_nn f) = absOpPos f hf := habs_congr (hpos_nn f) hf hp
    have hneq : absOpPos (negPart f) (hneg_nn f) = 0 :=
      (habs_congr (hneg_nn f) (fun _ => le_rfl) hn).trans h0
    rw [hpeq, hneq, sub_zero]
  have habsOp_add : ∀ f₁ f₂ : C(K, ℝ), absOpFun (f₁ + f₂) = absOpFun f₁ + absOpFun f₂ := by
    intro f₁ f₂
    have hid : posPart (f₁ + f₂) + negPart f₁ + negPart f₂ =
        posPart f₁ + posPart f₂ + negPart (f₁ + f₂) := by
      ext t
      change max (f₁ t + f₂ t) 0 + max (-f₁ t) 0 + max (-f₂ t) 0 =
        max (f₁ t) 0 + max (f₂ t) 0 + max (-(f₁ t + f₂ t)) 0
      have hsub : ∀ a : ℝ, max a 0 - max (-a) 0 = a := fun a => by
        by_cases ha : 0 ≤ a
        · rw [max_eq_left ha, max_eq_right (by linarith)]; ring
        · rw [max_eq_right (le_of_not_ge ha), max_eq_left (by linarith)]; ring
      linarith [hsub (f₁ t + f₂ t), hsub (f₁ t), hsub (f₂ t)]
    have hnn_lhs : ∀ t : K, 0 ≤ (posPart (f₁ + f₂) + negPart f₁ + negPart f₂) t :=
      fun t => add_nonneg (add_nonneg (hpos_nn (f₁ + f₂) t) (hneg_nn f₁ t)) (hneg_nn f₂ t)
    have hnn_rhs : ∀ t : K, 0 ≤ (posPart f₁ + posPart f₂ + negPart (f₁ + f₂)) t :=
      fun t => add_nonneg (add_nonneg (hpos_nn f₁ t) (hpos_nn f₂ t)) (hneg_nn (f₁ + f₂) t)
    have hlhs : absOpPos (posPart (f₁ + f₂) + negPart f₁ + negPart f₂) hnn_lhs =
        absOpPos (posPart (f₁ + f₂)) (hpos_nn (f₁ + f₂)) +
          absOpPos (negPart f₁) (hneg_nn f₁) + absOpPos (negPart f₂) (hneg_nn f₂) := by
      rw [habs_add (posPart (f₁ + f₂) + negPart f₁) (negPart f₂)
            (fun t => add_nonneg (hpos_nn (f₁ + f₂) t) (hneg_nn f₁ t)) (hneg_nn f₂),
          habs_add (posPart (f₁ + f₂)) (negPart f₁) (hpos_nn (f₁ + f₂)) (hneg_nn f₁)]
    have hrhs : absOpPos (posPart f₁ + posPart f₂ + negPart (f₁ + f₂)) hnn_rhs =
        absOpPos (posPart f₁) (hpos_nn f₁) +
          absOpPos (posPart f₂) (hpos_nn f₂) + absOpPos (negPart (f₁ + f₂)) (hneg_nn (f₁ + f₂)) := by
      rw [habs_add (posPart f₁ + posPart f₂) (negPart (f₁ + f₂))
            (fun t => add_nonneg (hpos_nn f₁ t) (hpos_nn f₂ t)) (hneg_nn (f₁ + f₂)),
          habs_add (posPart f₁) (posPart f₂) (hpos_nn f₁) (hpos_nn f₂)]
    have heq : absOpPos (posPart (f₁ + f₂)) (hpos_nn (f₁ + f₂)) +
          absOpPos (negPart f₁) (hneg_nn f₁) + absOpPos (negPart f₂) (hneg_nn f₂) =
        absOpPos (posPart f₁) (hpos_nn f₁) +
          absOpPos (posPart f₂) (hpos_nn f₂) + absOpPos (negPart (f₁ + f₂)) (hneg_nn (f₁ + f₂)) :=
      hlhs.symm.trans ((habs_congr hnn_lhs hnn_rhs hid).trans hrhs)
    dsimp only [absOpFun]
    ext t
    have ht := congrArg (fun u : C(K, ℝ) => u t) heq
    simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply] at ht ⊢
    linarith
  have habsOp_smul : ∀ (c : ℝ) (f : C(K, ℝ)), absOpFun (c • f) = c • absOpFun f := by
    intro c f
    by_cases hc : 0 ≤ c
    · have hp : posPart (c • f) = c • posPart f := by
        ext t; change max (c * f t) 0 = c * max (f t) 0
        rw [mul_max_of_nonneg _ _ hc, mul_zero]
      have hn : negPart (c • f) = c • negPart f := by
        ext t; change max (-(c * f t)) 0 = c * max (-f t) 0
        rw [show -(c * f t) = c * (-f t) by ring, mul_max_of_nonneg _ _ hc, mul_zero]
      dsimp only [absOpFun]
      have h1 : absOpPos (posPart (c • f)) (hpos_nn (c • f)) = c • absOpPos (posPart f) (hpos_nn f) :=
        (habs_congr (hpos_nn (c • f)) (fun t => mul_nonneg hc (hpos_nn f t)) hp).trans
          (habs_smul hc (posPart f) (hpos_nn f))
      have h2 : absOpPos (negPart (c • f)) (hneg_nn (c • f)) = c • absOpPos (negPart f) (hneg_nn f) :=
        (habs_congr (hneg_nn (c • f)) (fun t => mul_nonneg hc (hneg_nn f t)) hn).trans
          (habs_smul hc (negPart f) (hneg_nn f))
      rw [h1, h2, smul_sub]
    · have hcn : 0 ≤ -c := by linarith
      have hp : posPart (c • f) = (-c) • negPart f := by
        ext t; change max (c * f t) 0 = (-c) * max (-f t) 0
        rw [mul_max_of_nonneg _ _ hcn, mul_zero]; congr 1; ring
      have hn : negPart (c • f) = (-c) • posPart f := by
        ext t; change max (-(c * f t)) 0 = (-c) * max (f t) 0
        rw [mul_max_of_nonneg _ _ hcn, mul_zero]; congr 1; ring
      dsimp only [absOpFun]
      have h1 : absOpPos (posPart (c • f)) (hpos_nn (c • f)) = (-c) • absOpPos (negPart f) (hneg_nn f) :=
        (habs_congr (hpos_nn (c • f)) (fun t => mul_nonneg hcn (hneg_nn f t)) hp).trans
          (habs_smul hcn (negPart f) (hneg_nn f))
      have h2 : absOpPos (negPart (c • f)) (hneg_nn (c • f)) = (-c) • absOpPos (posPart f) (hpos_nn f) :=
        (habs_congr (hneg_nn (c • f)) (fun t => mul_nonneg hcn (hpos_nn f t)) hn).trans
          (habs_smul hcn (posPart f) (hpos_nn f))
      rw [h1, h2]
      ext t; simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]; ring
  let absOp : C(K, ℝ) →L[ℝ] C(K, ℝ) :=
    LinearMap.mkContinuous
      { toFun := absOpFun
        map_add' := habsOp_add
        map_smul' := habsOp_smul }
      ‖R‖
      (fun f => by
        refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg R) (norm_nonneg f))).mpr fun t => ?_
        change ‖absOpFun f t‖ ≤ ‖R‖ * ‖f‖
        rw [Real.norm_eq_abs]
        have hsum : posPart f + negPart f = absF f := by
          ext s; change max (f s) 0 + max (-f s) 0 = |f s|
          by_cases h : 0 ≤ f s
          · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
          · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith), abs_of_neg (lt_of_not_ge h),
              zero_add]
        have hle_sum : |absOpFun f t| ≤ absOpPos (posPart f + negPart f)
            (fun s => add_nonneg (hpos_nn f s) (hneg_nn f s)) t := by
          rw [habs_add (posPart f) (negPart f) (hpos_nn f) (hneg_nn f)]
          change |absOpPos (posPart f) (hpos_nn f) t - absOpPos (negPart f) (hneg_nn f) t| ≤
            absOpPos (posPart f) (hpos_nn f) t + absOpPos (negPart f) (hneg_nn f) t
          have h1 := habs_nonneg (posPart f) (hpos_nn f) t
          have h2 := habs_nonneg (negPart f) (hneg_nn f) t
          rw [abs_le]; exact ⟨by linarith, by linarith⟩
        have hnorm_abs : ‖posPart f + negPart f‖ ≤ ‖f‖ := by
          rw [hsum]
          refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun s => ?_
          change ‖|f s|‖ ≤ ‖f‖
          rw [Real.norm_eq_abs, abs_abs]
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f s
        exact hle_sum.trans
          ((habs_bound (posPart f + negPart f)
              (fun s => add_nonneg (hpos_nn f s) (hneg_nn f s)) t).trans
            (mul_le_mul_of_nonneg_left hnorm_abs (norm_nonneg R))))
  let Rpos : C(K, ℝ) →L[ℝ] C(K, ℝ) := (1 / 2 : ℝ) • (absOp + R)
  let Rneg : C(K, ℝ) →L[ℝ] C(K, ℝ) := (1 / 2 : ℝ) • (absOp - R)
  refine ⟨Rpos, Rneg, ?_, ?_, ?_⟩
  · ext f t
    simp only [Rpos, Rneg, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.add_apply, smul_eq_mul]
    ring
  · intro f hf t
    change (1 / 2 : ℝ) * (absOpFun f t + R f t) ≥ 0
    rw [habsOp_eq_of_nonneg f hf]
    have hge := habs_ge f hf f (fun s => by rw [abs_of_nonneg (hf s)]) t
    linarith [(abs_le.mp hge).1]
  · intro f hf t
    change (1 / 2 : ℝ) * (absOpFun f t - R f t) ≥ 0
    rw [habsOp_eq_of_nonneg f hf]
    have hge := habs_ge f hf f (fun s => by rw [abs_of_nonneg (hf s)]) t
    linarith [(abs_le.mp hge).2]

/-- Clopen indicator function `1_E : C(K, ℝ)`. -/
private noncomputable def clopenIndicator {E : Set K} (hE : IsClopen E) : C(K, ℝ) :=
  ⟨fun t => by classical exact if t ∈ E then 1 else 0, by
    classical
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t ∈ E
    · have hc : ContinuousAt (fun _ : K => (1 : ℝ)) t := continuousAt_const
      refine hc.congr ?_
      filter_upwards [hE.isOpen.mem_nhds ht] with s hs; simp [hs]
    · have hc : ContinuousAt (fun _ : K => (0 : ℝ)) t := continuousAt_const
      refine hc.congr ?_
      filter_upwards [hE.isClosed.isOpen_compl.mem_nhds ht] with s hs
      have hs' : s ∉ E := hs
      simp [hs']⟩

private theorem clopenIndicator_apply_of_mem {E : Set K} (hE : IsClopen E) {t : K} (ht : t ∈ E) :
    clopenIndicator hE t = 1 := by
  dsimp only [clopenIndicator, ContinuousMap.coe_mk]
  exact if_pos ht

private theorem clopenIndicator_apply_of_notMem {E : Set K} (hE : IsClopen E) {t : K} (ht : t ∉ E) :
    clopenIndicator hE t = 0 := by
  dsimp only [clopenIndicator, ContinuousMap.coe_mk]
  exact if_neg ht

private theorem clopenIndicator_nonneg {E : Set K} (hE : IsClopen E) (t : K) :
    0 ≤ clopenIndicator hE t := by
  by_cases ht : t ∈ E
  · rw [clopenIndicator_apply_of_mem hE ht]; exact zero_le_one
  · rw [clopenIndicator_apply_of_notMem hE ht]

/-- Wrap a continuous function on compact `K` as a compactly supported continuous function. -/
private def toCompactlySupported (f : C(K, ℝ)) : C_c(K, ℝ) :=
  ⟨f, HasCompactSupport.of_compactSpace f⟩

/-- Positive linear functional on `C_c(K, ℝ)` induced by a positive operator `P` at point `t`. -/
private def posOpFunctional (P : C(K, ℝ) →L[ℝ] C(K, ℝ))
    (hP : ∀ f : C(K, ℝ), (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ P f s) (t : K) :
    C_c(K, ℝ) →ₚ[ℝ] ℝ where
  toFun g := P g.toContinuousMap t
  map_add' g₁ g₂ := by
    have h : (g₁ + g₂).toContinuousMap = g₁.toContinuousMap + g₂.toContinuousMap := rfl
    rw [h, map_add]; rfl
  map_smul' c g := by
    have h : (c • g).toContinuousMap = c • g.toContinuousMap := rfl
    rw [h, map_smul]; rfl
  monotone' g₁ g₂ hle := by
    have hnn : ∀ s, 0 ≤ (g₂.toContinuousMap - g₁.toContinuousMap) s := fun s =>
      sub_nonneg.mpr (hle s)
    have hsub := hP (g₂.toContinuousMap - g₁.toContinuousMap) hnn t
    rw [map_sub] at hsub
    change 0 ≤ P g₂.toContinuousMap t - P g₁.toContinuousMap t at hsub
    linarith

/-- Lemma 3.2c: For a positive operator `P` on `C(K, ℝ)` (`K` compact Hausdorff extremally
disconnected, with Borel `MeasurableSpace`), there exists `m_P : C(K, ℝ)` agreeing with the
Riesz–Markov–Kakutani diagonal atom `μ_t.real {t}` on a countable intersection of dense open sets. -/
private theorem positive_operator_comeager_atomic [ExtremallyDisconnected K]
    [MeasurableSpace K] [BorelSpace K]
    (P : C(K, ℝ) →L[ℝ] C(K, ℝ))
    (hP : ∀ f : C(K, ℝ), (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ P f s) :
    ∃ (mP : C(K, ℝ)) (U : ℕ → Set K),
      (∀ n, IsOpen (U n) ∧ Dense (U n)) ∧
      ∀ t ∈ ⋂ n : ℕ, U n,
        mP t = (RealRMK.rieszMeasure (posOpFunctional P hP t)).real ({t} : Set K) := by
  let μ : K → MeasureTheory.Measure K := fun t => RealRMK.rieszMeasure (posOpFunctional P hP t)
  have hint : ∀ (t : K) (f : C(K, ℝ)), ∫ s, f s ∂(μ t) = P f t := fun t f =>
    RealRMK.integral_rieszMeasure (posOpFunctional P hP t) (toCompactlySupported f)
  have hclopen_meas : ∀ (t : K) (E : Set K) (hE : IsClopen E),
      (μ t).real E = P (clopenIndicator hE) t := by
    intro t E hE
    rw [← hint t (clopenIndicator hE)]
    have heq : (fun s => clopenIndicator hE s) = E.indicator (1 : K → ℝ) := by
      ext s
      by_cases hs : s ∈ E
      · exact (clopenIndicator_apply_of_mem hE hs).trans (by simp [hs])
      · exact (clopenIndicator_apply_of_notMem hE hs).trans (by simp [hs])
    rw [heq]
    exact (MeasureTheory.integral_indicator_one hE.isClosed.measurableSet).symm
  let diagClopen : ∀ (E : Set K), IsClopen E → C(K, ℝ) := fun E hE =>
    clopenIndicator hE * P (clopenIndicator hE) +
      clopenIndicator hE.compl * P (clopenIndicator hE.compl)
  let ℱ : Set C(K, ℝ) := {h : C(K, ℝ) | ∃ (E : Set K) (hE : IsClopen E), h = diagClopen E hE}
  have hℱ_ne : ℱ.Nonempty := ⟨diagClopen Set.univ isClopen_univ, Set.univ, isClopen_univ, rfl⟩
  have hℱ_bd : ∀ h ∈ ℱ, ∀ t : K, (0 : ℝ) ≤ h t := by
    rintro _ ⟨E, hE, rfl⟩ t
    dsimp only [diagClopen]
    rw [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.mul_apply]
    have h1 : 0 ≤ P (clopenIndicator hE) t := hP _ (clopenIndicator_nonneg hE) t
    have h2 : 0 ≤ P (clopenIndicator hE.compl) t := hP _ (clopenIndicator_nonneg hE.compl) t
    by_cases ht : t ∈ E
    · rw [clopenIndicator_apply_of_mem hE ht,
        clopenIndicator_apply_of_notMem hE.compl (not_not.mpr ht)]
      linarith
    · rw [clopenIndicator_apply_of_notMem hE ht, clopenIndicator_apply_of_mem hE.compl ht]
      linarith
  obtain ⟨mP, hmP_le, hmP_max⟩ := dedekind_inf_continuous hℱ_ne hℱ_bd
  let p₀ : K → ℝ := fun t => sInf ((fun f : C(K, ℝ) => f t) '' ℱ)
  have hp₀_bdd : ∀ t : K, BddBelow ((fun f : C(K, ℝ) => f t) '' ℱ) := fun t =>
    ⟨0, by rintro _ ⟨f, hf, rfl⟩; exact hℱ_bd f hf t⟩
  have hp₀_eq_atom : ∀ t : K, p₀ t = (μ t).real ({t} : Set K) := by
    intro t
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hlt : μ t {t} < μ t {t} + ENNReal.ofReal ε :=
        ENNReal.lt_add_right (MeasureTheory.measure_ne_top (μ t) {t}) (ENNReal.ofReal_pos.mpr hε).ne'
      obtain ⟨V, htV, hVopen, hVlt⟩ := Set.exists_isOpen_lt_of_lt {t} (μ t {t} + ENNReal.ofReal ε) hlt
      obtain ⟨W, ⟨htW, hWopen⟩, hWcl⟩ := (hasBasis_opens_closure t).mem_iff.mp (hVopen.mem_nhds (htV rfl))
      have hEclop : IsClopen (closure W) :=
        ⟨isClosed_closure, ExtremallyDisconnected.open_closure W hWopen⟩
      have htE : t ∈ closure W := subset_closure htW
      have hdiag_t : diagClopen (closure W) hEclop t = (μ t).real (closure W) := by
        rw [hclopen_meas t (closure W) hEclop]
        dsimp only [diagClopen]
        rw [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.mul_apply,
          clopenIndicator_apply_of_mem hEclop htE,
          clopenIndicator_apply_of_notMem hEclop.compl (not_not.mpr htE),
          one_mul, zero_mul, add_zero]
      have hp_le_E : p₀ t ≤ (μ t).real (closure W) := by
        rw [← hdiag_t]
        exact csInf_le (hp₀_bdd t) ⟨diagClopen (closure W) hEclop, ⟨closure W, hEclop, rfl⟩, rfl⟩
      have hE_le_V : (μ t).real (closure W) ≤ (μ t).real V :=
        MeasureTheory.measureReal_mono hWcl
      have hV_le : (μ t).real V ≤ (μ t).real {t} + ε := by
        have h1 : (μ t V).toReal ≤ (μ t {t} + ENNReal.ofReal ε).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨MeasureTheory.measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hVlt.le
        rw [ENNReal.toReal_add (MeasureTheory.measure_ne_top _ _) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hε.le] at h1
        exact h1
      linarith
    · refine le_csInf (hℱ_ne.image _) ?_
      rintro _ ⟨_, ⟨E, hE, rfl⟩, rfl⟩
      dsimp only [diagClopen]
      rw [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.mul_apply]
      by_cases ht : t ∈ E
      · rw [clopenIndicator_apply_of_mem hE ht,
          clopenIndicator_apply_of_notMem hE.compl (not_not.mpr ht),
          one_mul, zero_mul, add_zero, ← hclopen_meas t E hE]
        exact MeasureTheory.measureReal_mono (Set.singleton_subset_iff.mpr ht)
      · rw [clopenIndicator_apply_of_notMem hE ht,
          clopenIndicator_apply_of_mem hE.compl ht,
          zero_mul, one_mul, zero_add, ← hclopen_meas t Eᶜ hE.compl]
        exact MeasureTheory.measureReal_mono (Set.singleton_subset_iff.mpr ht)
  have hmP_le_p₀ : ∀ t : K, mP t ≤ p₀ t := fun t =>
    le_csInf (hℱ_ne.image _) (by rintro _ ⟨f, hf, rfl⟩; exact hmP_le f hf t)
  let F : ℕ → Set K := fun n => {t : K | 1 / ((n : ℝ) + 1) ≤ p₀ t - mP t}
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n => by
    rw [← isOpen_compl_iff]
    have heq : (F n)ᶜ = ⋃ f ∈ ℱ, {t : K | f t - mP t < 1 / ((n : ℝ) + 1)} := by
      ext t
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le, Set.mem_iUnion, exists_prop, F]
      constructor
      · intro hlt
        have hp : p₀ t < mP t + 1 / ((n : ℝ) + 1) := by linarith
        obtain ⟨y, ⟨f, hf, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (hℱ_ne.image _) hp
        exact ⟨f, hf, by linarith⟩
      · rintro ⟨f, hf, hft⟩
        have := csInf_le (hp₀_bdd t) ⟨f, hf, rfl⟩
        linarith
    rw [heq]
    exact isOpen_biUnion fun f _ => isOpen_lt (f.continuous.sub mP.continuous) continuous_const
  have hF_empty_int : ∀ n : ℕ, interior (F n) = ∅ := by
    intro n
    by_contra hne
    obtain ⟨t₀, ht₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
    let W := closure (interior (F n))
    have hWclop : IsClopen W :=
      ⟨isClosed_closure, ExtremallyDisconnected.open_closure _ isOpen_interior⟩
    have hWsub : W ⊆ F n := (hF_closed n).closure_subset_iff.mpr interior_subset
    let hcand : C(K, ℝ) := mP + (1 / ((n : ℝ) + 1)) • clopenIndicator hWclop
    have hcand_le : ∀ f ∈ ℱ, ∀ t : K, hcand t ≤ f t := by
      intro f hf t
      have hfp : p₀ t ≤ f t := csInf_le (hp₀_bdd t) ⟨f, hf, rfl⟩
      classical
      change mP t + (1 / ((n : ℝ) + 1)) * (if t ∈ W then (1 : ℝ) else 0) ≤ f t
      by_cases ht : t ∈ W
      · simp only [ht, ↓reduceIte, mul_one]
        have hFn : 1 / ((n : ℝ) + 1) ≤ p₀ t - mP t := hWsub ht
        linarith
      · simp only [ht, ↓reduceIte, mul_zero, add_zero]
        exact hmP_le f hf t
    have hbad := hmP_max hcand hcand_le t₀
    have ht₀W : t₀ ∈ W := subset_closure ht₀
    classical
    change mP t₀ + (1 / ((n : ℝ) + 1)) * (if t₀ ∈ W then (1 : ℝ) else 0) ≤ mP t₀ at hbad
    simp only [ht₀W, ↓reduceIte, mul_one] at hbad
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  refine ⟨mP, fun n => (F n)ᶜ, fun n => ⟨(hF_closed n).isOpen_compl, ?_⟩, fun t ht => ?_⟩
  · rw [← interior_compl_eq_empty_iff_dense, compl_compl]
    exact hF_empty_int n
  · rw [← hp₀_eq_atom t]
    refine le_antisymm (hmP_le_p₀ t) ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hmem : t ∈ (F n)ᶜ := Set.mem_iInter.mp ht n
    change ¬ (1 / ((n : ℝ) + 1) ≤ p₀ t - mP t) at hmem
    linarith

private noncomputable def posDecompPos [ExtremallyDisconnected K] (R : C(K, ℝ) →L[ℝ] C(K, ℝ)) :
    C(K, ℝ) →L[ℝ] C(K, ℝ) :=
  Classical.choose (scalar_operator_pos_decomp R)

private noncomputable def posDecompNeg [ExtremallyDisconnected K] (R : C(K, ℝ) →L[ℝ] C(K, ℝ)) :
    C(K, ℝ) →L[ℝ] C(K, ℝ) :=
  Classical.choose (Classical.choose_spec (scalar_operator_pos_decomp R))

private theorem posDecomp_spec [ExtremallyDisconnected K] (R : C(K, ℝ) →L[ℝ] C(K, ℝ)) :
    R = posDecompPos R - posDecompNeg R ∧
    (∀ f : C(K, ℝ), (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ posDecompPos R f s) ∧
    (∀ f : C(K, ℝ), (∀ s, 0 ≤ f s) → ∀ s, 0 ≤ posDecompNeg R f s) :=
  Classical.choose_spec (Classical.choose_spec (scalar_operator_pos_decomp R))

private noncomputable def scalarDiagAtom [ExtremallyDisconnected K]
    [MeasurableSpace K] [BorelSpace K] (R : C(K, ℝ) →L[ℝ] C(K, ℝ)) (t : K) : ℝ :=
  (RealRMK.rieszMeasure (posOpFunctional (posDecompPos R) (posDecomp_spec R).2.1 t)).real {t} -
  (RealRMK.rieszMeasure (posOpFunctional (posDecompNeg R) (posDecomp_spec R).2.2 t)).real {t}

private theorem scalarDiagAtom_add [ExtremallyDisconnected K]
    [MeasurableSpace K] [BorelSpace K] (R₁ R₂ : C(K, ℝ) →L[ℝ] C(K, ℝ)) (t : K) :
    scalarDiagAtom (R₁ + R₂) t = scalarDiagAtom R₁ t + scalarDiagAtom R₂ t := by
  dsimp only [scalarDiagAtom]
  let p12 := posDecompPos (R₁ + R₂)
  let n12 := posDecompNeg (R₁ + R₂)
  let p1 := posDecompPos R₁
  let n1 := posDecompNeg R₁
  let p2 := posDecompPos R₂
  let n2 := posDecompNeg R₂
  have hd12 := posDecomp_spec (R₁ + R₂)
  have hd1 := posDecomp_spec R₁
  have hd2 := posDecomp_spec R₂
  let μL := RealRMK.rieszMeasure (posOpFunctional p12 hd12.2.1 t) +
    RealRMK.rieszMeasure (posOpFunctional n1 hd1.2.2 t) +
    RealRMK.rieszMeasure (posOpFunctional n2 hd2.2.2 t)
  let μR := RealRMK.rieszMeasure (posOpFunctional n12 hd12.2.2 t) +
    RealRMK.rieszMeasure (posOpFunctional p1 hd1.2.1 t) +
    RealRMK.rieszMeasure (posOpFunctional p2 hd2.2.1 t)
  have hμeq : μL = μR := by
    refine MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
    have hI : ∀ (Q : C(K, ℝ) →L[ℝ] C(K, ℝ)) (hQ : ∀ g, (∀ s, 0 ≤ g s) → ∀ s, 0 ≤ Q g s),
        ∫ x, f x ∂(RealRMK.rieszMeasure (posOpFunctional Q hQ t)) = Q f.toContinuousMap t :=
      fun Q hQ => RealRMK.integral_rieszMeasure (posOpFunctional Q hQ t) f
    have hintL : ∫ x, f x ∂μL = p12 f.toContinuousMap t + n1 f.toContinuousMap t + n2 f.toContinuousMap t := by
      dsimp only [μL]
      rw [MeasureTheory.integral_add_measure
            (MeasureTheory.Integrable.add_measure f.integrable f.integrable) f.integrable,
        MeasureTheory.integral_add_measure f.integrable f.integrable, hI, hI, hI]
    have hintR : ∫ x, f x ∂μR = n12 f.toContinuousMap t + p1 f.toContinuousMap t + p2 f.toContinuousMap t := by
      dsimp only [μR]
      rw [MeasureTheory.integral_add_measure
            (MeasureTheory.Integrable.add_measure f.integrable f.integrable) f.integrable,
        MeasureTheory.integral_add_measure f.integrable f.integrable, hI, hI, hI]
    rw [hintL, hintR]
    have e12 := congrArg (fun L : C(K, ℝ) →L[ℝ] C(K, ℝ) => L f.toContinuousMap t) hd12.1
    have e1 := congrArg (fun L : C(K, ℝ) →L[ℝ] C(K, ℝ) => L f.toContinuousMap t) hd1.1
    have e2 := congrArg (fun L : C(K, ℝ) →L[ℝ] C(K, ℝ) => L f.toContinuousMap t) hd2.1
    change R₁ f.toContinuousMap t + R₂ f.toContinuousMap t =
      p12 f.toContinuousMap t - n12 f.toContinuousMap t at e12
    change R₁ f.toContinuousMap t = p1 f.toContinuousMap t - n1 f.toContinuousMap t at e1
    change R₂ f.toContinuousMap t = p2 f.toContinuousMap t - n2 f.toContinuousMap t at e2
    linarith
  have hsing := congrArg (fun m : MeasureTheory.Measure K => m.real {t}) hμeq
  dsimp only [μL, μR] at hsing
  rw [MeasureTheory.measureReal_add_apply, MeasureTheory.measureReal_add_apply,
    MeasureTheory.measureReal_add_apply, MeasureTheory.measureReal_add_apply] at hsing
  change (RealRMK.rieszMeasure (posOpFunctional p12 hd12.2.1 t)).real {t} -
      (RealRMK.rieszMeasure (posOpFunctional n12 hd12.2.2 t)).real {t} =
    ((RealRMK.rieszMeasure (posOpFunctional p1 hd1.2.1 t)).real {t} -
      (RealRMK.rieszMeasure (posOpFunctional n1 hd1.2.2 t)).real {t}) +
    ((RealRMK.rieszMeasure (posOpFunctional p2 hd2.2.1 t)).real {t} -
      (RealRMK.rieszMeasure (posOpFunctional n2 hd2.2.2 t)).real {t})
  linarith

private theorem scalarDiagAtom_smul [ExtremallyDisconnected K]
    [MeasurableSpace K] [BorelSpace K] (c : ℝ) (R : C(K, ℝ) →L[ℝ] C(K, ℝ)) (t : K) :
    scalarDiagAtom (c • R) t = c * scalarDiagAtom R t := by
  dsimp only [scalarDiagAtom]
  let pc := posDecompPos (c • R)
  let nc := posDecompNeg (c • R)
  let p1 := posDecompPos R
  let n1 := posDecompNeg R
  have hdc := posDecomp_spec (c • R)
  have hd1 := posDecomp_spec R
  have hI : ∀ (f : C_c(K, ℝ)) (Q : C(K, ℝ) →L[ℝ] C(K, ℝ))
      (hQ : ∀ g, (∀ s, 0 ≤ g s) → ∀ s, 0 ≤ Q g s),
      ∫ x, f x ∂(RealRMK.rieszMeasure (posOpFunctional Q hQ t)) = Q f.toContinuousMap t :=
    fun f Q hQ => RealRMK.integral_rieszMeasure (posOpFunctional Q hQ t) f
  have hsmul_real : ∀ (a : ℝ) (_ha : 0 ≤ a) (ν : MeasureTheory.Measure K),
      (ENNReal.ofReal a • ν).real {t} = a * ν.real {t} := fun a ha ν => by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha]
  change (RealRMK.rieszMeasure (posOpFunctional pc hdc.2.1 t)).real {t} -
      (RealRMK.rieszMeasure (posOpFunctional nc hdc.2.2 t)).real {t} =
    c * ((RealRMK.rieszMeasure (posOpFunctional p1 hd1.2.1 t)).real {t} -
      (RealRMK.rieszMeasure (posOpFunctional n1 hd1.2.2 t)).real {t})
  by_cases hc : 0 ≤ c
  · let μcN := ENNReal.ofReal c • RealRMK.rieszMeasure (posOpFunctional n1 hd1.2.2 t)
    let μcP := ENNReal.ofReal c • RealRMK.rieszMeasure (posOpFunctional p1 hd1.2.1 t)
    haveI : μcN.Regular := MeasureTheory.Measure.Regular.smul ENNReal.ofReal_ne_top
    haveI : μcP.Regular := MeasureTheory.Measure.Regular.smul ENNReal.ofReal_ne_top
    haveI : MeasureTheory.IsFiniteMeasure μcN :=
      ⟨by dsimp only [μcN]; rw [MeasureTheory.Measure.smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (MeasureTheory.measure_lt_top _ _)⟩
    haveI : MeasureTheory.IsFiniteMeasure μcP :=
      ⟨by dsimp only [μcP]; rw [MeasureTheory.Measure.smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (MeasureTheory.measure_lt_top _ _)⟩
    let μL := RealRMK.rieszMeasure (posOpFunctional pc hdc.2.1 t) + μcN
    let μR := RealRMK.rieszMeasure (posOpFunctional nc hdc.2.2 t) + μcP
    have hμeq : μL = μR := by
      refine MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
      have hL : ∫ x, f x ∂μL = pc f.toContinuousMap t + c * n1 f.toContinuousMap t := by
        dsimp only [μL]
        rw [MeasureTheory.integral_add_measure f.integrable f.integrable]
        dsimp only [μcN]
        rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul, hI, hI]
      have hR : ∫ x, f x ∂μR = nc f.toContinuousMap t + c * p1 f.toContinuousMap t := by
        dsimp only [μR]
        rw [MeasureTheory.integral_add_measure f.integrable f.integrable]
        dsimp only [μcP]
        rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul, hI, hI]
      rw [hL, hR]
      have ec := congrArg (fun L : C(K, ℝ) →L[ℝ] C(K, ℝ) => L f.toContinuousMap t) hdc.1
      have e1 := congrArg (fun L : C(K, ℝ) →L[ℝ] C(K, ℝ) => L f.toContinuousMap t) hd1.1
      change c * R f.toContinuousMap t = pc f.toContinuousMap t - nc f.toContinuousMap t at ec
      change R f.toContinuousMap t = p1 f.toContinuousMap t - n1 f.toContinuousMap t at e1
      rw [e1, mul_sub] at ec
      linarith
    have hsing := congrArg (fun m : MeasureTheory.Measure K => m.real {t}) hμeq
    dsimp only [μL, μR] at hsing
    rw [MeasureTheory.measureReal_add_apply, MeasureTheory.measureReal_add_apply] at hsing
    dsimp only [μcN, μcP] at hsing
    rw [hsmul_real c hc, hsmul_real c hc] at hsing
    rw [mul_sub]
    linarith
  · have hcn : 0 ≤ -c := by linarith
    let μcP := ENNReal.ofReal (-c) • RealRMK.rieszMeasure (posOpFunctional p1 hd1.2.1 t)
    let μcN := ENNReal.ofReal (-c) • RealRMK.rieszMeasure (posOpFunctional n1 hd1.2.2 t)
    haveI : μcP.Regular := MeasureTheory.Measure.Regular.smul ENNReal.ofReal_ne_top
    haveI : μcN.Regular := MeasureTheory.Measure.Regular.smul ENNReal.ofReal_ne_top
    haveI : MeasureTheory.IsFiniteMeasure μcP :=
      ⟨by dsimp only [μcP]; rw [MeasureTheory.Measure.smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (MeasureTheory.measure_lt_top _ _)⟩
    haveI : MeasureTheory.IsFiniteMeasure μcN :=
      ⟨by dsimp only [μcN]; rw [MeasureTheory.Measure.smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (MeasureTheory.measure_lt_top _ _)⟩
    let μL := RealRMK.rieszMeasure (posOpFunctional pc hdc.2.1 t) + μcP
    let μR := RealRMK.rieszMeasure (posOpFunctional nc hdc.2.2 t) + μcN
    have hμeq : μL = μR := by
      refine MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
      have hL : ∫ x, f x ∂μL = pc f.toContinuousMap t + (-c) * p1 f.toContinuousMap t := by
        dsimp only [μL]
        rw [MeasureTheory.integral_add_measure f.integrable f.integrable]
        dsimp only [μcP]
        rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal hcn, smul_eq_mul, hI, hI]
      have hR : ∫ x, f x ∂μR = nc f.toContinuousMap t + (-c) * n1 f.toContinuousMap t := by
        dsimp only [μR]
        rw [MeasureTheory.integral_add_measure f.integrable f.integrable]
        dsimp only [μcN]
        rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal hcn, smul_eq_mul, hI, hI]
      rw [hL, hR]
      have ec := congrArg (fun L : C(K, ℝ) →L[ℝ] C(K, ℝ) => L f.toContinuousMap t) hdc.1
      have e1 := congrArg (fun L : C(K, ℝ) →L[ℝ] C(K, ℝ) => L f.toContinuousMap t) hd1.1
      change c * R f.toContinuousMap t = pc f.toContinuousMap t - nc f.toContinuousMap t at ec
      change R f.toContinuousMap t = p1 f.toContinuousMap t - n1 f.toContinuousMap t at e1
      rw [e1, mul_sub] at ec
      linarith
    have hsing := congrArg (fun m : MeasureTheory.Measure K => m.real {t}) hμeq
    dsimp only [μL, μR] at hsing
    rw [MeasureTheory.measureReal_add_apply, MeasureTheory.measureReal_add_apply] at hsing
    dsimp only [μcP, μcN] at hsing
    rw [hsmul_real (-c) hcn, hsmul_real (-c) hcn, neg_mul, neg_mul] at hsing
    rw [mul_sub]
    linarith

private noncomputable def cl02EntryOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [FiniteDimensional ℝ H]
    (T : C(K, H) →L[ℝ] C(K, H)) (i j : Fin (Module.finrank ℝ H)) : C(K, ℝ) →L[ℝ] C(K, ℝ) :=
  let b := stdOrthonormalBasis ℝ H
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun t => inner ℝ (b i) (T (scaleMap f (ContinuousMap.const K (b j))) t),
          continuous_const.inner (T (scaleMap f (ContinuousMap.const K (b j)))).continuous⟩
      map_add' := fun f g => by
        ext t
        have h : scaleMap (f + g) (ContinuousMap.const K (b j)) =
            scaleMap f (ContinuousMap.const K (b j)) + scaleMap g (ContinuousMap.const K (b j)) := by
          ext s; simp [scaleMap, add_smul]
        rw [h, map_add]; simp [inner_add_right]
      map_smul' := fun c f => by
        ext t
        have h : scaleMap (c • f) (ContinuousMap.const K (b j)) =
            c • scaleMap f (ContinuousMap.const K (b j)) := by
          ext s; simp [scaleMap, mul_smul]
        rw [h, map_smul]; simp [inner_smul_right] }
    ‖T‖
    (fun f => by
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg T) (norm_nonneg f))).mpr fun t => ?_
      rw [Real.norm_eq_abs]
      calc |inner ℝ (b i) (T (scaleMap f (ContinuousMap.const K (b j))) t)|
          ≤ ‖b i‖ * ‖T (scaleMap f (ContinuousMap.const K (b j))) t‖ := abs_real_inner_le_norm _ _
        _ = ‖T (scaleMap f (ContinuousMap.const K (b j))) t‖ := by rw [b.orthonormal.1 i, one_mul]
        _ ≤ ‖T (scaleMap f (ContinuousMap.const K (b j)))‖ := ContinuousMap.norm_coe_le_norm _ t
        _ ≤ ‖T‖ * ‖scaleMap f (ContinuousMap.const K (b j))‖ := T.le_opNorm _
        _ ≤ ‖T‖ * ‖f‖ := mul_le_mul_of_nonneg_left
            ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun s => by
              change ‖f s • b j‖ ≤ ‖f‖
              rw [norm_smul, b.orthonormal.1 j, mul_one]
              exact ContinuousMap.norm_coe_le_norm f s) (norm_nonneg T))

private theorem cl02EntryOp_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [FiniteDimensional ℝ H]
    (T₁ T₂ : C(K, H) →L[ℝ] C(K, H)) (i j : Fin (Module.finrank ℝ H)) :
    cl02EntryOp (T₁ + T₂) i j = cl02EntryOp T₁ i j + cl02EntryOp T₂ i j := by
  let b := stdOrthonormalBasis ℝ H
  ext f t
  change inner ℝ (b i) ((T₁ + T₂) (scaleMap f (ContinuousMap.const K (b j))) t) =
    inner ℝ (b i) (T₁ (scaleMap f (ContinuousMap.const K (b j))) t) +
    inner ℝ (b i) (T₂ (scaleMap f (ContinuousMap.const K (b j))) t)
  rw [ContinuousLinearMap.add_apply, ContinuousMap.add_apply, inner_add_right]

private theorem cl02EntryOp_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [FiniteDimensional ℝ H]
    (c : ℝ) (T : C(K, H) →L[ℝ] C(K, H)) (i j : Fin (Module.finrank ℝ H)) :
    cl02EntryOp (c • T) i j = c • cl02EntryOp T i j := by
  let b := stdOrthonormalBasis ℝ H
  ext f t
  change inner ℝ (b i) ((c • T) (scaleMap f (ContinuousMap.const K (b j))) t) =
    c * inner ℝ (b i) (T (scaleMap f (ContinuousMap.const K (b j))) t)
  rw [ContinuousLinearMap.smul_apply, ContinuousMap.smul_apply, inner_smul_right]

private theorem cl02BuildAtomicField {H : Type*} [ExtremallyDisconnected K]
    [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H) (T : C(K, H) →L[ℝ] C(K, H)) :
    ∃ (M : K → (H →L[ℝ] H)) (U : ℕ → Set K),
      (∀ n, IsOpen (U n) ∧ Dense (U n)) ∧
      (∀ y : H, Continuous (fun t : K => M t y)) ∧
      (∀ t : K, ‖M t‖ ≤ ‖T‖) ∧
      (∀ t ∈ ⋂ n, U n, ∀ i j : Fin (Module.finrank ℝ H),
        inner ℝ (stdOrthonormalBasis ℝ H i) (M t (stdOrthonormalBasis ℝ H j)) =
          scalarDiagAtom (cl02EntryOp T i j) t) ∧
      (∀ t ∈ ⋂ n, U n, ∀ x : C(K, H),
        ‖T x t - skewPart (M t) (x t)‖ ≤ Real.sqrt (343 / 243) * numericalRadius T * ‖x‖) := by
  let b := stdOrthonormalBasis ℝ H
  let d := Module.finrank ℝ H
  let Rpos : Fin d → Fin d → (C(K, ℝ) →L[ℝ] C(K, ℝ)) := fun i j => posDecompPos (cl02EntryOp T i j)
  let Rneg : Fin d → Fin d → (C(K, ℝ) →L[ℝ] C(K, ℝ)) := fun i j => posDecompNeg (cl02EntryOp T i j)
  have hdec := fun i j => posDecomp_spec (cl02EntryOp T i j)
  let μp : Fin d → Fin d → K → MeasureTheory.Measure K := fun i j t =>
    RealRMK.rieszMeasure (posOpFunctional (Rpos i j) (hdec i j).2.1 t)
  let μn : Fin d → Fin d → K → MeasureTheory.Measure K := fun i j t =>
    RealRMK.rieszMeasure (posOpFunctional (Rneg i j) (hdec i j).2.2 t)
  have hcomP := fun i j => positive_operator_comeager_atomic (Rpos i j) (hdec i j).2.1
  have hcomN := fun i j => positive_operator_comeager_atomic (Rneg i j) (hdec i j).2.2
  let mP : Fin d → Fin d → C(K, ℝ) := fun i j => Classical.choose (hcomP i j)
  let mN : Fin d → Fin d → C(K, ℝ) := fun i j => Classical.choose (hcomN i j)
  let UP : Fin d → Fin d → ℕ → Set K := fun i j => Classical.choose (Classical.choose_spec (hcomP i j))
  let UN : Fin d → Fin d → ℕ → Set K := fun i j => Classical.choose (Classical.choose_spec (hcomN i j))
  have hUP : ∀ i j, (∀ n, IsOpen (UP i j n) ∧ Dense (UP i j n)) ∧
      ∀ t ∈ ⋂ n, UP i j n, mP i j t = (μp i j t).real {t} := fun i j =>
    Classical.choose_spec (Classical.choose_spec (hcomP i j))
  have hUN : ∀ i j, (∀ n, IsOpen (UN i j n) ∧ Dense (UN i j n)) ∧
      ∀ t ∈ ⋂ n, UN i j n, mN i j t = (μn i j t).real {t} := fun i j =>
    Classical.choose_spec (Classical.choose_spec (hcomN i j))
  let G : ℕ → Set K := fun n => ⋂ i : Fin d, ⋂ j : Fin d, (UP i j n ∩ UN i j n)
  have hG_open : ∀ n, IsOpen (G n) := fun n =>
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      ((hUP i j).1 n).1.inter ((hUN i j).1 n).1
  have hG_dense : ∀ n, Dense (G n) := fun n => by
    have hfin : (Set.range (fun p : Fin d × Fin d => UP p.1 p.2 n ∩ UN p.1 p.2 n)).Finite :=
      Set.finite_range _
    have heq : G n = ⋂₀ Set.range (fun p : Fin d × Fin d => UP p.1 p.2 n ∩ UN p.1 p.2 n) := by
      ext t; simp [G]
    rw [heq]
    refine hfin.dense_sInter ?_ ?_
    · rintro _ ⟨⟨i, j⟩, rfl⟩; exact ((hUP i j).1 n).1.inter ((hUN i j).1 n).1
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      exact ((hUP i j).1 n).2.inter_of_isOpen_right ((hUN i j).1 n).2 ((hUN i j).1 n).1
  let D : Set K := ⋂ n : ℕ, G n
  have hD_dense : Dense D := dense_iInter_of_isOpen_nat hG_open hG_dense
  let M : K → (H →L[ℝ] H) := fun t =>
    ∑ i : Fin d, ∑ j : Fin d, (mP i j t - mN i j t) •
      ((InnerProductSpace.toDual ℝ H (b j)).smulRight (b i))
  have hM_entry : ∀ (t : K) (i j : Fin d), inner ℝ (b i) (M t (b j)) = mP i j t - mN i j t := by
    intro t i j
    simp only [M, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply, inner_sum,
      inner_smul_right]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [real_inner_self_eq_norm_sq, b.orthonormal.1 i, b.orthonormal.1 j]
      · intro j' _ hne; simp [b.orthonormal.2 hne]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro i' _ hne
      exact Finset.sum_eq_zero fun j' _ => by simp [b.orthonormal.2 hne.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hM_sot : ∀ y : H, Continuous (fun t : K => M t y) := fun y => by
    simp only [M, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
    exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      ((mP i j).continuous.sub (mN i j).continuous).smul continuous_const
  have hM_on_D : ∀ t ∈ D, ∀ i j : Fin d,
      inner ℝ (b i) (M t (b j)) = (μp i j t).real {t} - (μn i j t).real {t} := by
    intro t ht i j
    rw [hM_entry t i j]
    have htp : t ∈ ⋂ n, UP i j n := Set.mem_iInter.mpr fun n =>
      ((Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp ht n) i) j)).1
    have htn : t ∈ ⋂ n, UN i j n := Set.mem_iInter.mpr fun n =>
      ((Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp ht n) i) j)).2
    rw [(hUP i j).2 t htp, (hUN i j).2 t htn]
  have hT_int : ∀ (t : K) (x : C(K, H)) (i : Fin d),
      inner ℝ (b i) (T x t) =
        ∑ j : Fin d, ((∫ s, inner ℝ (b j) (x s) ∂(μp i j t)) -
          (∫ s, inner ℝ (b j) (x s) ∂(μn i j t))) := by
    intro t x i
    have hx_eq : x = ∑ j : Fin d, scaleMap ⟨fun s => inner ℝ (b j) (x s),
        continuous_const.inner x.continuous⟩ (ContinuousMap.const K (b j)) := by
      ext s
      simp only [ContinuousMap.coe_sum, Finset.sum_apply, scaleMap, ContinuousMap.coe_mk,
        ContinuousMap.const_apply]
      exact (b.sum_repr' (x s)).symm
    conv_lhs => rw [hx_eq]
    rw [map_sum, ContinuousMap.coe_sum, Finset.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    let fj : C(K, ℝ) := ⟨fun s => inner ℝ (b j) (x s), continuous_const.inner x.continuous⟩
    have h1 : inner ℝ (b i) (T (scaleMap fj (ContinuousMap.const K (b j))) t) = cl02EntryOp T i j fj t := rfl
    rw [h1, (hdec i j).1]
    change Rpos i j fj t - Rneg i j fj t = _
    have hp : ∫ s, inner ℝ (b j) (x s) ∂(μp i j t) = Rpos i j fj t :=
      RealRMK.integral_rieszMeasure (posOpFunctional (Rpos i j) (hdec i j).2.1 t) (toCompactlySupported fj)
    have hn : ∫ s, inner ℝ (b j) (x s) ∂(μn i j t) = Rneg i j fj t :=
      RealRMK.integral_rieszMeasure (posOpFunctional (Rneg i j) (hdec i j).2.2 t) (toCompactlySupported fj)
    rw [hp, hn]
  have hatom_bounds : ∀ t ∈ D,
      ‖M t‖ ≤ ‖T‖ ∧
      ∀ x : C(K, H), ‖T x t - skewPart (M t) (x t)‖ ≤
        Real.sqrt (343 / 243) * numericalRadius T * ‖x‖ := by
    intro t htD
    let B₀ : C(K, H) → H := fun x =>
      ∑ i : Fin d, (∑ j : Fin d,
        ((∫ s in ({t}ᶜ : Set K), inner ℝ (b j) (x s) ∂(μp i j t)) -
          (∫ s in ({t}ᶜ : Set K), inner ℝ (b j) (x s) ∂(μn i j t)))) • b i
    have hB₀_inner : ∀ (x : C(K, H)) (i : Fin d),
        inner ℝ (b i) (B₀ x) = ∑ j : Fin d,
          ((∫ s in ({t}ᶜ : Set K), inner ℝ (b j) (x s) ∂(μp i j t)) -
            (∫ s in ({t}ᶜ : Set K), inner ℝ (b j) (x s) ∂(μn i j t))) := by
      intro x i
      simp only [B₀, inner_sum, inner_smul_right]
      rw [Finset.sum_eq_single i]
      · simp [real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      · intro i' _ hne; simp [b.orthonormal.2 hne.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hTx_split : ∀ x : C(K, H), T x t = M t (x t) + B₀ x := by
      intro x
      rw [← b.sum_repr' (T x t), ← b.sum_repr' (M t (x t) + B₀ x)]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [inner_add_right, hT_int t x i, hB₀_inner x i]
      have hMx : inner ℝ (b i) (M t (x t)) = ∑ j : Fin d, inner ℝ (b j) (x t) *
          ((μp i j t).real {t} - (μn i j t).real {t}) := by
        conv_lhs => rw [← b.sum_repr' (x t)]
        rw [map_sum, inner_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, inner_smul_right, hM_on_D t htD i j]
      rw [hMx, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      let fj : K → ℝ := fun s => inner ℝ (b j) (x s)
      have hfj_cont : Continuous fj := continuous_const.inner x.continuous
      have hsp : ∫ s, fj s ∂(μp i j t) =
          (∫ s in ({t} : Set K), fj s ∂(μp i j t)) + (∫ s in ({t}ᶜ : Set K), fj s ∂(μp i j t)) := by
        rw [← MeasureTheory.integral_add_compl isClosed_singleton.measurableSet
          (hfj_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      have hsn : ∫ s, fj s ∂(μn i j t) =
          (∫ s in ({t} : Set K), fj s ∂(μn i j t)) + (∫ s in ({t}ᶜ : Set K), fj s ∂(μn i j t)) := by
        rw [← MeasureTheory.integral_add_compl isClosed_singleton.measurableSet
          (hfj_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      have hsingp : ∫ s in ({t} : Set K), fj s ∂(μp i j t) = fj t * (μp i j t).real {t} := by
        rw [MeasureTheory.integral_singleton, smul_eq_mul, mul_comm]
      have hsingn : ∫ s in ({t} : Set K), fj s ∂(μn i j t) = fj t * (μn i j t).real {t} := by
        rw [MeasureTheory.integral_singleton, smul_eq_mul, mul_comm]
      rw [hsp, hsn, hsingp, hsingn]; ring
    let ν : MeasureTheory.Measure K := ∑ i : Fin d, ∑ j : Fin d, (μp i j t + μn i j t)
    have hν_fin : MeasureTheory.IsFiniteMeasure ν := inferInstance
    have hν_outer : ν.OuterRegular := by dsimp only [ν]; infer_instance
    have hμp_le_ν : ∀ i j s, μp i j t s ≤ ν s := fun i j s => by
      have h1 : μp i j t s ≤ (μp i j t + μn i j t) s := by simp
      have h2 : (μp i j t + μn i j t) s ≤ (∑ j' : Fin d, (μp i j' t + μn i j' t)) s := by
        rw [MeasureTheory.Measure.finsetSum_apply]
        exact Finset.single_le_sum (f := fun j' : Fin d => (μp i j' t + μn i j' t) s)
          (fun _ _ => zero_le) (Finset.mem_univ j)
      have h3 : (∑ j' : Fin d, (μp i j' t + μn i j' t)) s ≤ ν s := by
        dsimp only [ν]
        conv_rhs => rw [MeasureTheory.Measure.finsetSum_apply]
        exact Finset.single_le_sum
          (f := fun i' : Fin d => (∑ j' : Fin d, (μp i' j' t + μn i' j' t)) s)
          (fun _ _ => zero_le) (Finset.mem_univ i)
      exact h1.trans (h2.trans h3)
    have hμn_le_ν : ∀ i j s, μn i j t s ≤ ν s := fun i j s => by
      have h1 : μn i j t s ≤ (μp i j t + μn i j t) s := by simp
      have h2 : (μp i j t + μn i j t) s ≤ (∑ j' : Fin d, (μp i j' t + μn i j' t)) s := by
        rw [MeasureTheory.Measure.finsetSum_apply]
        exact Finset.single_le_sum (f := fun j' : Fin d => (μp i j' t + μn i j' t) s)
          (fun _ _ => zero_le) (Finset.mem_univ j)
      have h3 : (∑ j' : Fin d, (μp i j' t + μn i j' t)) s ≤ ν s := by
        dsimp only [ν]
        conv_rhs => rw [MeasureTheory.Measure.finsetSum_apply]
        exact Finset.single_le_sum
          (f := fun i' : Fin d => (∑ j' : Fin d, (μp i' j' t + μn i' j' t)) s)
          (fun _ _ => zero_le) (Finset.mem_univ i)
      exact h1.trans (h2.trans h3)
    have happrox : ∀ {ε : ℝ}, 0 < ε →
        ∃ ρ : C(K, ℝ), (∀ s, 0 ≤ ρ s ∧ ρ s ≤ 1) ∧ ρ t = 1 ∧
          (∀ u : H, ‖u‖ ≤ 1 → ‖T (scaleMap ρ (ContinuousMap.const K u)) t - M t u‖ ≤ ε) ∧
          (∀ z : C(K, H), ‖z‖ ≤ 1 → ‖T (scaleMap (1 - ρ) z) t - B₀ z‖ ≤ ε) := by
      intro ε hε
      set δ := ε / (2 * ((d : ℝ) * (d : ℝ) + 1))
      have hδ : 0 < δ := div_pos hε (by positivity)
      have hlt : ν {t} < ν {t} + ENNReal.ofReal δ :=
        ENNReal.lt_add_right (MeasureTheory.measure_ne_top ν {t}) (ENNReal.ofReal_pos.mpr hδ).ne'
      obtain ⟨U, htU, hUopen, hUlt⟩ := Set.exists_isOpen_lt_of_lt {t} (ν {t} + ENNReal.ofReal δ) hlt
      have hUdiff : ν.real (U \ {t}) ≤ δ := by
        have hsub : ν (U \ {t}) = ν U - ν {t} :=
          MeasureTheory.measure_sdiff htU isClosed_singleton.nullMeasurableSet (MeasureTheory.measure_ne_top ν _)
        have hle : ν (U \ {t}) ≤ ENNReal.ofReal δ := by
          rw [hsub]; exact tsub_le_iff_left.mpr hUlt.le
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        rwa [ENNReal.toReal_ofReal hδ.le] at hto
      have hρ_ex : ∃ ρ : C(K, ℝ), (∀ s, 0 ≤ ρ s ∧ ρ s ≤ 1) ∧ ρ t = 1 ∧ ∀ s, s ∉ U → ρ s = 0 := by
        by_cases hcompl : (Uᶜ : Set K).Nonempty
        · have hdisj : Disjoint (Uᶜ : Set K) ({t} : Set K) := by
            rw [Set.disjoint_singleton_right]; exact fun h => h (htU rfl)
          obtain ⟨f, hf0, hf1, hfIcc⟩ :=
            exists_continuous_zero_one_of_isClosed hUopen.isClosed_compl isClosed_singleton hdisj
          exact ⟨f, fun s => ⟨(hfIcc s).1, (hfIcc s).2⟩, hf1 rfl, fun s hs => hf0 hs⟩
        · refine ⟨1, fun _ => ⟨zero_le_one, le_rfl⟩, rfl, fun s hs => ?_⟩
          exact absurd ⟨s, hs⟩ hcompl
      obtain ⟨ρ, hρ01, hρt, hρout⟩ := hρ_ex
      refine ⟨ρ, hρ01, hρt, ?_, ?_⟩
      · intro u hu
        have hdiff : T (scaleMap ρ (ContinuousMap.const K u)) t - M t u =
            B₀ (scaleMap ρ (ContinuousMap.const K u)) := by
          have hs := hTx_split (scaleMap ρ (ContinuousMap.const K u))
          have hval : scaleMap ρ (ContinuousMap.const K u) t = u := by
            change ρ t • u = u; rw [hρt, one_smul]
          rw [hval] at hs; rw [hs]; abel
        rw [hdiff]
        have hnorm_sum : ‖B₀ (scaleMap ρ (ContinuousMap.const K u))‖ ≤
            ∑ i : Fin d, |inner ℝ (b i) (B₀ (scaleMap ρ (ContinuousMap.const K u)))| := by
          conv_lhs => rw [← b.sum_repr' (B₀ (scaleMap ρ (ContinuousMap.const K u)))]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one]
        refine hnorm_sum.trans ?_
        have hcoord : ∀ i : Fin d, |inner ℝ (b i) (B₀ (scaleMap ρ (ContinuousMap.const K u)))| ≤
            ∑ _j : Fin d, 2 * δ := by
          intro i
          rw [hB₀_inner]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          have hbound_one : ∀ (m : MeasureTheory.Measure K) [MeasureTheory.IsFiniteMeasure m],
              (∀ s, m s ≤ ν s) →
              |∫ s in ({t}ᶜ : Set K), inner ℝ (b j) (ρ s • u) ∂m| ≤ δ := by
            intro m _ hm
            have hzero_out : ∀ s ∈ ({t}ᶜ : Set K) \ (U \ {t}), inner ℝ (b j) (ρ s • u) = 0 := by
              intro s ⟨hst, hnot⟩
              have hsU : s ∉ U := fun h => hnot ⟨h, hst⟩
              rw [hρout s hsU, zero_smul, inner_zero_right]
            have hseteq : ∫ s in ({t}ᶜ : Set K), inner ℝ (b j) (ρ s • u) ∂m =
                ∫ s in (U \ {t}), inner ℝ (b j) (ρ s • u) ∂m :=
              MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
                isClosed_singleton.isOpen_compl.measurableSet (fun s hs => hs.2) hzero_out
            rw [hseteq]
            have hpt : ∀ s ∈ U \ {t}, ‖inner ℝ (b j) (ρ s • u)‖ ≤ 1 := fun s _ => by
              rw [Real.norm_eq_abs, inner_smul_right, abs_mul, abs_of_nonneg (hρ01 s).1]
              have h1 : |inner ℝ (b j) u| ≤ 1 :=
                (abs_real_inner_le_norm _ _).trans (by rw [b.orthonormal.1 j, one_mul]; exact hu)
              exact mul_le_one₀ (hρ01 s).2 (abs_nonneg _) h1
            calc |∫ s in U \ {t}, inner ℝ (b j) (ρ s • u) ∂m|
                = ‖∫ s in U \ {t}, inner ℝ (b j) (ρ s • u) ∂m‖ := (Real.norm_eq_abs _).symm
              _ ≤ 1 * m.real (U \ {t}) := MeasureTheory.norm_setIntegral_le_of_norm_le_const
                  (MeasureTheory.measure_lt_top m _) hpt
              _ = m.real (U \ {t}) := one_mul _
              _ ≤ ν.real (U \ {t}) := ENNReal.toReal_mono (MeasureTheory.measure_ne_top ν _) (hm _)
              _ ≤ δ := hUdiff
          have hp := hbound_one (μp i j t) (hμp_le_ν i j)
          have hn := hbound_one (μn i j t) (hμn_le_ν i j)
          simp only [show ∀ s, scaleMap ρ (ContinuousMap.const K u) s = ρ s • u from fun _ => rfl]
          exact (abs_sub _ _).trans (by linarith)
        calc ∑ i : Fin d, |inner ℝ (b i) (B₀ (scaleMap ρ (ContinuousMap.const K u)))|
            ≤ ∑ _i : Fin d, ∑ _j : Fin d, (2 * δ) := Finset.sum_le_sum fun i _ => hcoord i
          _ = (d : ℝ) * ((d : ℝ) * (2 * δ)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ 2 * ((d : ℝ) * (d : ℝ) + 1) * δ := by nlinarith [hδ]
          _ = ε := mul_div_cancel₀ ε (by positivity)
      · intro z hz
        have hdiff : T (scaleMap (1 - ρ) z) t - B₀ z = -B₀ (scaleMap ρ z) := by
          have hs := hTx_split (scaleMap (1 - ρ) z)
          have hval : scaleMap (1 - ρ) z t = 0 := by
            change (1 - ρ t) • z t = 0; rw [hρt, sub_self, zero_smul]
          rw [hval, map_zero, zero_add] at hs
          have hlin : B₀ (scaleMap (1 - ρ) z) - B₀ z = -B₀ (scaleMap ρ z) := by
            rw [← b.sum_repr' (B₀ (scaleMap (1 - ρ) z) - B₀ z),
              ← b.sum_repr' (-B₀ (scaleMap ρ z))]
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1
            rw [inner_sub_right, inner_neg_right, hB₀_inner, hB₀_inner, hB₀_inner,
              ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hint_id : ∀ (m : MeasureTheory.Measure K) [MeasureTheory.IsFiniteMeasure m],
                (∫ s in ({t}ᶜ : Set K), inner ℝ (b j) ((1 - ρ s) • z s) ∂m) -
                  (∫ s in ({t}ᶜ : Set K), inner ℝ (b j) (z s) ∂m) =
                -(∫ s in ({t}ᶜ : Set K), inner ℝ (b j) (ρ s • z s) ∂m) := by
              intro m _
              have h1 : Continuous (fun s => inner ℝ (b j) ((1 - ρ s) • z s)) :=
                continuous_const.inner ((continuous_const.sub ρ.continuous).smul z.continuous)
              have h2 : Continuous (fun s => inner ℝ (b j) (z s)) :=
                continuous_const.inner z.continuous
              rw [← MeasureTheory.integral_sub
                  (h1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
                  (h2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn,
                ← MeasureTheory.integral_neg]
              refine MeasureTheory.setIntegral_congr_fun isClosed_singleton.isOpen_compl.measurableSet fun s _ => ?_
              rw [inner_smul_right, inner_smul_right]; ring
            simp only [show ∀ s, scaleMap (1 - ρ) z s = (1 - ρ s) • z s from fun _ => rfl,
              show ∀ s, scaleMap ρ z s = ρ s • z s from fun _ => rfl]
            rw [show (∫ s in ({t}ᶜ : Set K), inner ℝ (b j) ((1 - ρ s) • z s) ∂μp i j t) -
                  (∫ s in ({t}ᶜ : Set K), inner ℝ (b j) ((1 - ρ s) • z s) ∂μn i j t) -
                  ((∫ s in ({t}ᶜ : Set K), inner ℝ (b j) (z s) ∂μp i j t) -
                  (∫ s in ({t}ᶜ : Set K), inner ℝ (b j) (z s) ∂μn i j t)) =
                  ((∫ s in ({t}ᶜ : Set K), inner ℝ (b j) ((1 - ρ s) • z s) ∂μp i j t) -
                  (∫ s in ({t}ᶜ : Set K), inner ℝ (b j) (z s) ∂μp i j t)) -
                  ((∫ s in ({t}ᶜ : Set K), inner ℝ (b j) ((1 - ρ s) • z s) ∂μn i j t) -
                  (∫ s in ({t}ᶜ : Set K), inner ℝ (b j) (z s) ∂μn i j t)) by ring]
            rw [hint_id (μp i j t), hint_id (μn i j t)]; ring
          rw [hs]; exact hlin
        rw [hdiff, norm_neg]
        have hnorm_sum : ‖B₀ (scaleMap ρ z)‖ ≤ ∑ i : Fin d, |inner ℝ (b i) (B₀ (scaleMap ρ z))| := by
          conv_lhs => rw [← b.sum_repr' (B₀ (scaleMap ρ z))]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one]
        refine hnorm_sum.trans ?_
        have hcoord : ∀ i : Fin d, |inner ℝ (b i) (B₀ (scaleMap ρ z))| ≤ ∑ _j : Fin d, 2 * δ := by
          intro i
          rw [hB₀_inner]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          have hbound_one : ∀ (m : MeasureTheory.Measure K) [MeasureTheory.IsFiniteMeasure m],
              (∀ s, m s ≤ ν s) →
              |∫ s in ({t}ᶜ : Set K), inner ℝ (b j) (ρ s • z s) ∂m| ≤ δ := by
            intro m _ hm
            have hzero_out : ∀ s ∈ ({t}ᶜ : Set K) \ (U \ {t}), inner ℝ (b j) (ρ s • z s) = 0 := by
              intro s ⟨hst, hnot⟩
              have hsU : s ∉ U := fun h => hnot ⟨h, hst⟩
              rw [hρout s hsU, zero_smul, inner_zero_right]
            have hseteq : ∫ s in ({t}ᶜ : Set K), inner ℝ (b j) (ρ s • z s) ∂m =
                ∫ s in (U \ {t}), inner ℝ (b j) (ρ s • z s) ∂m :=
              MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
                isClosed_singleton.isOpen_compl.measurableSet (fun s hs => hs.2) hzero_out
            rw [hseteq]
            have hpt : ∀ s ∈ U \ {t}, ‖inner ℝ (b j) (ρ s • z s)‖ ≤ 1 := fun s _ => by
              rw [Real.norm_eq_abs, inner_smul_right, abs_mul, abs_of_nonneg (hρ01 s).1]
              have h1 : |inner ℝ (b j) (z s)| ≤ 1 :=
                (abs_real_inner_le_norm _ _).trans (by
                  rw [b.orthonormal.1 j, one_mul]; exact (ContinuousMap.norm_coe_le_norm z s).trans hz)
              exact mul_le_one₀ (hρ01 s).2 (abs_nonneg _) h1
            calc |∫ s in U \ {t}, inner ℝ (b j) (ρ s • z s) ∂m|
                = ‖∫ s in U \ {t}, inner ℝ (b j) (ρ s • z s) ∂m‖ := (Real.norm_eq_abs _).symm
              _ ≤ 1 * m.real (U \ {t}) := MeasureTheory.norm_setIntegral_le_of_norm_le_const
                  (MeasureTheory.measure_lt_top m _) hpt
              _ = m.real (U \ {t}) := one_mul _
              _ ≤ ν.real (U \ {t}) := ENNReal.toReal_mono (MeasureTheory.measure_ne_top ν _) (hm _)
              _ ≤ δ := hUdiff
          have hp := hbound_one (μp i j t) (hμp_le_ν i j)
          have hn := hbound_one (μn i j t) (hμn_le_ν i j)
          dsimp only [scaleMap, ContinuousMap.coe_mk]
          exact (abs_sub _ _).trans (by linarith)
        calc ∑ i : Fin d, |inner ℝ (b i) (B₀ (scaleMap ρ z))|
            ≤ ∑ _i : Fin d, ∑ _j : Fin d, (2 * δ) := Finset.sum_le_sum fun i _ => hcoord i
          _ = (d : ℝ) * ((d : ℝ) * (2 * δ)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ 2 * ((d : ℝ) * (d : ℝ) + 1) * δ := by nlinarith [hδ]
          _ = ε := mul_div_cancel₀ ε (by positivity)
    constructor
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun u => ?_
      by_cases hu0 : u = 0
      · simp [hu0]
      have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      suffices h1 : ∀ w : H, ‖w‖ ≤ 1 → ‖M t w‖ ≤ ‖T‖ by
        have hw : ‖‖u‖⁻¹ • u‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hun), inv_mul_cancel₀ hun.ne']
        have h := h1 (‖u‖⁻¹ • u) hw
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hun)] at h
        have hmul := mul_le_mul_of_nonneg_left h hun.le
        rw [← mul_assoc, mul_inv_cancel₀ hun.ne', one_mul, mul_comm ‖u‖] at hmul
        exact hmul
      intro w hw
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨ρ, hρ01, _, hMapp, _⟩ := happrox hε
      have hTρ : ‖T (scaleMap ρ (ContinuousMap.const K w)) t‖ ≤ ‖T‖ := by
        calc ‖T (scaleMap ρ (ContinuousMap.const K w)) t‖
            ≤ ‖T (scaleMap ρ (ContinuousMap.const K w))‖ := ContinuousMap.norm_coe_le_norm _ t
          _ ≤ ‖T‖ * ‖scaleMap ρ (ContinuousMap.const K w)‖ := T.le_opNorm _
          _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left
              ((ContinuousMap.norm_le _ zero_le_one).mpr fun s => by
                change ‖ρ s • w‖ ≤ 1
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ01 s).1]
                exact mul_le_one₀ (hρ01 s).2 (norm_nonneg w) hw) (norm_nonneg T)
          _ = ‖T‖ := mul_one _
      have htri := norm_sub_le (T (scaleMap ρ (ContinuousMap.const K w)) t)
        (T (scaleMap ρ (ContinuousMap.const K w)) t - M t w)
      rw [sub_sub_cancel] at htri
      linarith [hMapp w hw]
    · intro x
      by_cases hx0 : x = 0
      · simp [hx0]
      have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      suffices h1 : ∀ z : C(K, H), ‖z‖ ≤ 1 →
          ‖T z t - skewPart (M t) (z t)‖ ≤ Real.sqrt (343 / 243) * numericalRadius T by
        have hz : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxp), inv_mul_cancel₀ hxp.ne']
        have h := h1 (‖x‖⁻¹ • x) hz
        have heq : T (‖x‖⁻¹ • x) t - skewPart (M t) ((‖x‖⁻¹ • x) t) =
            ‖x‖⁻¹ • (T x t - skewPart (M t) (x t)) := by
          rw [map_smul]; change ‖x‖⁻¹ • _ - skewPart (M t) (‖x‖⁻¹ • _) = _; rw [map_smul, smul_sub]
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxp)] at h
        have hmul := mul_le_mul_of_nonneg_left h hxp.le
        rw [← mul_assoc, mul_inv_cancel₀ hxp.ne', one_mul, mul_comm ‖x‖] at hmul
        exact hmul
      intro z hz
      set wvec := T z t - skewPart (M t) (z t)
      by_cases hw0 : wvec = 0
      · rw [hw0, norm_zero]; exact mul_nonneg (Real.sqrt_nonneg _) (numericalRadius_nonneg T)
      have hwn : 0 < ‖wvec‖ := norm_pos_iff.mpr hw0
      set v := ‖wvec‖⁻¹ • wvec
      have hv : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
      let φ : StrongDual ℝ H := InnerProductSpace.toDual ℝ H (B₀ z)
      have hrow : ∀ u : H, ‖u‖ = 1 → |inner ℝ u (M t u)| + |φ u| ≤ numericalRadius T := by
        intro u hu
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨ρ, hρ01, hρt, hMapp, hBapp⟩ := happrox (half_pos hε)
        have hst := continuousMap_bump_state_le T t hρ01 hρt hu hz
        have h1 : |inner ℝ u (M t u)| ≤ |inner ℝ u (T (scaleMap ρ (ContinuousMap.const K u)) t)| + ε / 2 := by
          have hdiff : |inner ℝ u (T (scaleMap ρ (ContinuousMap.const K u)) t) - inner ℝ u (M t u)| ≤ ε / 2 := by
            rw [← inner_sub_right]
            exact (abs_real_inner_le_norm _ _).trans (by rw [hu, one_mul]; exact hMapp u hu.le)
          linarith [abs_sub_abs_le_abs_sub (inner ℝ u (M t u))
            (inner ℝ u (T (scaleMap ρ (ContinuousMap.const K u)) t)), abs_sub_comm
            (inner ℝ u (M t u)) (inner ℝ u (T (scaleMap ρ (ContinuousMap.const K u)) t))]
        have h2 : |φ u| ≤ |inner ℝ u (T (scaleMap (1 - ρ) z) t)| + ε / 2 := by
          have hφu : φ u = inner ℝ u (B₀ z) := by
            dsimp only [φ]; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
          rw [hφu]
          have hdiff : |inner ℝ u (T (scaleMap (1 - ρ) z) t) - inner ℝ u (B₀ z)| ≤ ε / 2 := by
            rw [← inner_sub_right]
            exact (abs_real_inner_le_norm _ _).trans (by rw [hu, one_mul]; exact hBapp z hz)
          linarith [abs_sub_abs_le_abs_sub (inner ℝ u (B₀ z))
            (inner ℝ u (T (scaleMap (1 - ρ) z) t)), abs_sub_comm
            (inner ℝ u (B₀ z)) (inner ℝ u (T (scaleMap (1 - ρ) z) t))]
        linarith
      have hplan := PlanarCore.hilbert_row_functional_le hH (M t) φ hrow hv
      have hw_eq : wvec = symPart (M t) (z t) + B₀ z := by
        dsimp only [wvec]; rw [hTx_split z]
        have hsub := congrArg (fun L : H →L[ℝ] H => L (z t)) (sub_skewPart (M t))
        change M t (z t) - skewPart (M t) (z t) = symPart (M t) (z t) at hsub
        abel_nf at hsub ⊢; rw [← hsub]; abel
      have hinner : ‖wvec‖ = inner ℝ v wvec := by
        dsimp only [v]; rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        field_simp [hwn.ne']
      have hzt : ‖z t‖ ≤ 1 := (ContinuousMap.norm_coe_le_norm z t).trans hz
      calc ‖wvec‖ = inner ℝ v (symPart (M t) (z t) + B₀ z) := by rw [hinner, hw_eq]
        _ = inner ℝ (symPart (M t) v) (z t) + φ v := by
            rw [inner_add_right, symPart_inner_comm, real_inner_comm (B₀ z) v]; rfl
        _ ≤ ‖symPart (M t) v‖ * ‖z t‖ + |φ v| :=
            add_le_add ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) (le_abs_self _)
        _ ≤ ‖symPart (M t) v‖ * 1 + |φ v| :=
            add_le_add (mul_le_mul_of_nonneg_left hzt (norm_nonneg (symPart (M t) v))) le_rfl
        _ = ‖symPart (M t) v‖ + |φ v| := by rw [mul_one]
        _ ≤ Real.sqrt (343 / 243) * numericalRadius T := hplan
  have hM_norm_all : ∀ t : K, ‖M t‖ ≤ ‖T‖ := by
    intro t
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun u => ?_
    have hclosed : IsClosed {s : K | ‖M s u‖ ≤ ‖T‖ * ‖u‖} :=
      isClosed_le (hM_sot u).norm continuous_const
    have hsub : D ⊆ {s : K | ‖M s u‖ ≤ ‖T‖ * ‖u‖} := fun s hs =>
      ((M s).le_opNorm u).trans (mul_le_mul_of_nonneg_right (hatom_bounds s hs).1 (norm_nonneg u))
    have hcl : closure D ⊆ {s : K | ‖M s u‖ ≤ ‖T‖ * ‖u‖} := closure_minimal hsub hclosed
    rw [hD_dense.closure_eq] at hcl
    exact hcl trivial
  exact ⟨M, G, fun n => ⟨hG_open n, hG_dense n⟩, hM_sot, hM_norm_all, hM_on_D,
    fun t ht x => (hatom_bounds t ht).2 x⟩

end ExtremallyDisconnectedTheorem

/-- Theorem 3.2 (`CL-02(2)`): Contractive projection onto `Z(C(K, H))` with residual bound
`‖T - P T‖ ≤ √(343/243) * v(T)` for every nonempty extremally disconnected compact Hausdorff `K`
and finite-dimensional real Hilbert space `H` with `2 ≤ dim H`, and exact second numerical
index `n'(C(K, H)) = √(243/343)` (making the residual bound sharp) when `|K| ≥ 2`. -/
theorem cl02_extremally_disconnected {K H : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [Nonempty K] [ExtremallyDisconnected K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H) :
    (∃ P : (C(K, H) →L[ℝ] C(K, H)) →L[ℝ] (C(K, H) →L[ℝ] C(K, H)),
      (∀ T, ‖P T‖ ≤ ‖T‖) ∧
      (∀ T, numericalRadius (P T) = 0) ∧
      (∀ S, numericalRadius S = 0 → P S = S) ∧
      (∀ T, ‖T - P T‖ ≤ Real.sqrt (343 / 243) * numericalRadius T)) ∧
    (Nontrivial K → secondNumericalIndex C(K, H) = Real.sqrt (243 / 343)) := by
  letI : MeasurableSpace K := borel K
  haveI : BorelSpace K := ⟨rfl⟩
  let b := stdOrthonormalBasis ℝ H
  let d := Module.finrank ℝ H
  let M_of : (C(K, H) →L[ℝ] C(K, H)) → K → (H →L[ℝ] H) :=
    fun T => Classical.choose (cl02BuildAtomicField hH T)
  let U_of : (C(K, H) →L[ℝ] C(K, H)) → ℕ → Set K :=
    fun T => Classical.choose (Classical.choose_spec (cl02BuildAtomicField hH T))
  have hM_spec : ∀ T, (∀ n, IsOpen (U_of T n) ∧ Dense (U_of T n)) ∧
      (∀ y, Continuous (fun t => M_of T t y)) ∧
      (∀ t, ‖M_of T t‖ ≤ ‖T‖) ∧
      (∀ t ∈ ⋂ n, U_of T n, ∀ i j : Fin d,
        inner ℝ (b i) (M_of T t (b j)) = scalarDiagAtom (cl02EntryOp T i j) t) ∧
      (∀ t ∈ ⋂ n, U_of T n, ∀ x : C(K, H),
        ‖T x t - skewPart (M_of T t) (x t)‖ ≤ Real.sqrt (343 / 243) * numericalRadius T * ‖x‖) :=
    fun T => Classical.choose_spec (Classical.choose_spec (cl02BuildAtomicField hH T))
  have hskew_sot : ∀ (T : C(K, H) →L[ℝ] C(K, H)) (y : H),
      Continuous (fun t : K => skewPart (M_of T t) y) := by
    intro T y
    have hnorm_cont : Continuous (fun t : K => M_of T t) := by
      rw [continuous_iff_continuousAt]
      intro t₀
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hcard_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      have hball : ∀ i : Fin d, ∀ᶠ t in nhds t₀,
          ‖M_of T t (b i) - M_of T t₀ (b i)‖ < ε / ((d : ℝ) + 1) := fun i => by
        simpa [dist_eq_norm] using (Metric.tendsto_nhds.mp (((hM_spec T).2.1 (b i)).continuousAt (x := t₀)))
          (ε / ((d : ℝ) + 1)) (div_pos hε hcard_pos)
      rw [← Filter.eventually_all] at hball
      filter_upwards [hball] with t ht
      rw [dist_eq_norm]
      have hM_nonneg : 0 ≤ (d : ℝ) * (ε / ((d : ℝ) + 1)) := by positivity
      refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ hM_nonneg fun u => ?_) ?_
      · conv_lhs => rw [← b.sum_repr' u]
        rw [ContinuousLinearMap.sub_apply, map_sum, map_sum, ← Finset.sum_sub_distrib]
        calc ‖∑ i : Fin d, (M_of T t (inner ℝ (b i) u • b i) - M_of T t₀ (inner ℝ (b i) u • b i))‖
            ≤ ∑ i : Fin d, ‖M_of T t (inner ℝ (b i) u • b i) - M_of T t₀ (inner ℝ (b i) u • b i)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _i : Fin d, (ε / ((d : ℝ) + 1)) * ‖u‖ := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [map_smul, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
              have hci : |inner ℝ (b i) u| ≤ ‖u‖ :=
                (abs_real_inner_le_norm _ _).trans (by rw [b.orthonormal.1 i, one_mul])
              calc |inner ℝ (b i) u| * ‖M_of T t (b i) - M_of T t₀ (b i)‖
                  ≤ ‖u‖ * (ε / ((d : ℝ) + 1)) :=
                    mul_le_mul hci (ht i).le (norm_nonneg (M_of T t (b i) - M_of T t₀ (b i))) (norm_nonneg u)
                _ = (ε / ((d : ℝ) + 1)) * ‖u‖ := mul_comm _ _
          _ = ((d : ℝ) * (ε / ((d : ℝ) + 1))) * ‖u‖ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      · rw [mul_div_assoc', div_lt_iff₀ hcard_pos]; nlinarith
    have hcont_skew : Continuous (fun t : K => skewPart (M_of T t)) := by
      unfold skewPart
      exact (hnorm_cont.sub (ContinuousLinearMap.adjoint.continuous.comp hnorm_cont)).const_smul (1 / 2 : ℝ)
    exact (ContinuousLinearMap.apply ℝ H y).continuous.comp hcont_skew
  let Pfun : (C(K, H) →L[ℝ] C(K, H)) → (C(K, H) →L[ℝ] C(K, H)) := fun T =>
    sotMulOp (fun t => skewPart (M_of T t)) (norm_nonneg T)
      (fun t => (norm_skewPart_le _).trans ((hM_spec T).2.2.1 t)) (hskew_sot T)
  have hPfun_zero : ∀ T, numericalRadius (Pfun T) = 0 := fun T =>
    numericalRadius_sotMulOp_eq_zero _ _ _ _ fun t => isSkewAdjoint_skewPart _
  have hPfun_res : ∀ T, ‖T - Pfun T‖ ≤ Real.sqrt (343 / 243) * numericalRadius T := by
    intro T
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) (numericalRadius_nonneg T)) fun x => ?_
    refine (ContinuousMap.norm_le _
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (numericalRadius_nonneg T)) (norm_nonneg x))).mpr fun t => ?_
    have hclosed : IsClosed {s : K | ‖(T - Pfun T) x s‖ ≤ Real.sqrt (343 / 243) * numericalRadius T * ‖x‖} :=
      isClosed_le ((T - Pfun T) x).continuous.norm continuous_const
    have hsub : (⋂ n, U_of T n) ⊆ {s : K | ‖(T - Pfun T) x s‖ ≤ Real.sqrt (343 / 243) * numericalRadius T * ‖x‖} :=
      fun s hs => (hM_spec T).2.2.2.2 s hs x
    have hdense : Dense (⋂ n, U_of T n) :=
      dense_iInter_of_isOpen_nat (fun n => ((hM_spec T).1 n).1) (fun n => ((hM_spec T).1 n).2)
    have hcl := closure_minimal hsub hclosed
    rw [hdense.closure_eq] at hcl
    exact hcl trivial
  have hPfun_fix : ∀ S : C(K, H) →L[ℝ] C(K, H), numericalRadius S = 0 → Pfun S = S := by
    intro S hS
    have hle := hPfun_res S
    rw [hS, mul_zero] at hle
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg (S - Pfun S))))).symm
  have hPfun_add : ∀ T₁ T₂, Pfun (T₁ + T₂) = Pfun T₁ + Pfun T₂ := by
    intro T₁ T₂
    have hdense : Dense (⋂ n, (U_of (T₁ + T₂) n ∩ (U_of T₁ n ∩ U_of T₂ n))) :=
      dense_iInter_of_isOpen_nat
        (fun n => ((hM_spec (T₁ + T₂)).1 n).1.inter (((hM_spec T₁).1 n).1.inter ((hM_spec T₂).1 n).1))
        (fun n => ((hM_spec (T₁ + T₂)).1 n).2.inter_of_isOpen_right
          (((hM_spec T₁).1 n).2.inter_of_isOpen_right ((hM_spec T₂).1 n).2 ((hM_spec T₂).1 n).1)
          (((hM_spec T₁).1 n).1.inter ((hM_spec T₂).1 n).1))
    have hM_eq : ∀ t : K, M_of (T₁ + T₂) t = M_of T₁ t + M_of T₂ t := by
      intro t
      ext u
      have hfun : (fun s : K => M_of (T₁ + T₂) s u) = (fun s : K => M_of T₁ s u + M_of T₂ s u) := by
        refine Continuous.ext_on hdense ((hM_spec (T₁ + T₂)).2.1 u)
          (((hM_spec T₁).2.1 u).add ((hM_spec T₂).2.1 u)) ?_
        intro s hs
        have hs12 : s ∈ ⋂ n, U_of (T₁ + T₂) n := Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hs n).1
        have hs1 : s ∈ ⋂ n, U_of T₁ n := Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hs n).2.1
        have hs2 : s ∈ ⋂ n, U_of T₂ n := Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hs n).2.2
        dsimp only
        rw [← b.sum_repr' (M_of (T₁ + T₂) s u), ← b.sum_repr' (M_of T₁ s u + M_of T₂ s u)]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        conv_lhs => rw [← b.sum_repr' u]
        conv_rhs => rw [← b.sum_repr' u]
        rw [inner_add_right, map_sum, map_sum, map_sum, inner_sum, inner_sum, inner_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, map_smul, map_smul, inner_smul_right, inner_smul_right, inner_smul_right,
          (hM_spec (T₁ + T₂)).2.2.2.1 s hs12 i j, (hM_spec T₁).2.2.2.1 s hs1 i j,
          (hM_spec T₂).2.2.2.1 s hs2 i j, cl02EntryOp_add, scalarDiagAtom_add]
        ring
      exact congrFun hfun t
    ext x t
    change skewPart (M_of (T₁ + T₂) t) (x t) = skewPart (M_of T₁ t) (x t) + skewPart (M_of T₂ t) (x t)
    rw [hM_eq t]
    simp only [skewPart, map_add, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply]
    rw [← smul_add]; congr 1; abel
  have hPfun_smul : ∀ (c : ℝ) (T : C(K, H) →L[ℝ] C(K, H)), Pfun (c • T) = c • Pfun T := by
    intro c T
    have hdense : Dense (⋂ n, (U_of (c • T) n ∩ U_of T n)) :=
      dense_iInter_of_isOpen_nat
        (fun n => ((hM_spec (c • T)).1 n).1.inter ((hM_spec T).1 n).1)
        (fun n => ((hM_spec (c • T)).1 n).2.inter_of_isOpen_right ((hM_spec T).1 n).2 ((hM_spec T).1 n).1)
    have hM_eq : ∀ t : K, M_of (c • T) t = c • M_of T t := by
      intro t
      ext u
      have hfun : (fun s : K => M_of (c • T) s u) = (fun s : K => c • M_of T s u) := by
        refine Continuous.ext_on hdense ((hM_spec (c • T)).2.1 u) (((hM_spec T).2.1 u).const_smul c) ?_
        intro s hs
        have hsc : s ∈ ⋂ n, U_of (c • T) n := Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hs n).1
        have hs1 : s ∈ ⋂ n, U_of T n := Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hs n).2
        dsimp only
        rw [← b.sum_repr' (M_of (c • T) s u), ← b.sum_repr' (c • M_of T s u)]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        conv_lhs => rw [← b.sum_repr' u]
        conv_rhs => rw [← b.sum_repr' u]
        rw [inner_smul_right, map_sum, map_sum, inner_sum, inner_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, map_smul, inner_smul_right, inner_smul_right,
          (hM_spec (c • T)).2.2.2.1 s hsc i j, (hM_spec T).2.2.2.1 s hs1 i j,
          cl02EntryOp_smul, scalarDiagAtom_smul]
        ring
      exact congrFun hfun t
    ext x t
    change skewPart (M_of (c • T) t) (x t) = c • skewPart (M_of T t) (x t)
    rw [hM_eq t]
    simp only [skewPart, map_smulₛₗ, RingHom.id_apply, RCLike.conj_to_real,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply]
    rw [← smul_sub, smul_comm]
  have hPfun_norm : ∀ T, ‖Pfun T‖ ≤ ‖T‖ := fun T =>
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x =>
      (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg T) (norm_nonneg x))).mpr fun t =>
        ((skewPart (M_of T t)).le_opNorm (x t)).trans
          (mul_le_mul ((norm_skewPart_le _).trans ((hM_spec T).2.2.1 t))
            (ContinuousMap.norm_coe_le_norm x t) (norm_nonneg (x t)) (norm_nonneg T))
  letI : NormedAddCommGroup (C(K, H) →L[ℝ] C(K, H)) := inferInstance
  letI : NormedSpace ℝ (C(K, H) →L[ℝ] C(K, H)) := inferInstance
  let P : (C(K, H) →L[ℝ] C(K, H)) →L[ℝ] (C(K, H) →L[ℝ] C(K, H)) :=
    LinearMap.mkContinuous
      { toFun := Pfun
        map_add' := hPfun_add
        map_smul' := hPfun_smul }
      1
      (fun T => by
        change ‖Pfun T‖ ≤ 1 * ‖T‖
        rw [one_mul]
        exact hPfun_norm T)
  have hP_norm : ∀ T, ‖P T‖ ≤ ‖T‖ := hPfun_norm
  refine ⟨⟨P, hP_norm, hPfun_zero, hPfun_fix, hPfun_res⟩, fun hnt => ?_⟩
  haveI : Nontrivial K := hnt
  haveI : Nontrivial H := by
    obtain ⟨e₁, _, he₁, _, _⟩ := exists_orthonormal_pair_of_rank_ge_two hH
    exact ⟨⟨e₁, 0, fun h => by rw [h, norm_zero] at he₁; norm_num at he₁⟩⟩
  haveI : Nontrivial C(K, H) := by
    obtain ⟨u, hu⟩ := exists_ne (0 : H)
    obtain ⟨t₀⟩ := ‹Nonempty K›
    exact ⟨⟨ContinuousMap.const K u, 0, fun h => hu (congrArg (fun f : C(K, H) => f t₀) h)⟩⟩
  refine le_antisymm (cl02_universal_upper hH) ?_
  have hinv : (Real.sqrt (343 / 243))⁻¹ = Real.sqrt (243 / 343) := by
    rw [← Real.sqrt_inv]; norm_num
  rw [← hinv]
  exact le_secondNumericalIndex_of_residual (Real.sqrt_pos.mpr (by norm_num)) fun T =>
    ⟨P T, hPfun_zero T, hPfun_res T⟩

/-! ### Section 2: Theorem 3.4 (`CL-03(1)` — Retraction / Constant-Trace Extension Criterion) -/

section RetractionCriterion

variable {K H : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Any bounded continuous function `b : C(U, ℝ)` (`U = Fᶜ`) that fails to extend continuously to
`K` admits a boundary point `t* ∈ closure U ∩ F` with two distinct cluster values `y₁ < y₂`. -/
private theorem exists_oscillation_point {F : Set K} (hF : IsClosed F)
    (hnotCStar : ¬ IsCStarEmbedded Fᶜ) :
    ∃ (tstar : K) (a : C((Fᶜ : Set K), ℝ)),
      tstar ∈ closure (Fᶜ : Set K) ∩ F ∧
      (∀ u : (Fᶜ : Set K), |a u| ≤ 1) ∧
      (∀ (W : Set K), IsOpen W → tstar ∈ W → ∀ ε : ℝ, 0 < ε →
        (∃ u : (Fᶜ : Set K), u.1 ∈ W ∧ 1 - ε < a u) ∧
        (∃ u : (Fᶜ : Set K), u.1 ∈ W ∧ a u < -1 + ε)) := by
  unfold IsCStarEmbedded at hnotCStar
  push Not at hnotCStar
  obtain ⟨b, ⟨M₀, hM₀⟩, hnoext⟩ := hnotCStar
  have hM₀_nn : 0 ≤ max M₀ 1 := le_trans zero_le_one (le_max_right M₀ 1)
  set M := max M₀ 1
  have hbM : ∀ u : (Fᶜ : Set K), b u ∈ Set.Icc (-M) M := fun u =>
    abs_le.mp ((hM₀ u).trans (le_max_left M₀ 1))
  let U : Set K := Fᶜ
  let clusterVals : K → Set ℝ := fun s =>
    {y : ℝ | ∀ W : Set K, IsOpen W → s ∈ W → ∀ ε : ℝ, 0 < ε → ∃ u : U, u.1 ∈ W ∧ |b u - y| < ε}
  -- Compactness of `[-M, M]` yields a cluster value for every `s ∈ closure U`.
  have hclust_ne : ∀ s ∈ closure U, ∃ y ∈ Set.Icc (-M) M, y ∈ clusterVals s := by
    intro s hs
    by_contra hnone
    push Not at hnone
    have hcov : ∀ y ∈ Set.Icc (-M) M,
        ∃ (Wy : Set K) (εy : ℝ), IsOpen Wy ∧ s ∈ Wy ∧ 0 < εy ∧
          ∀ u : U, u.1 ∈ Wy → εy ≤ |b u - y| := by
      intro y hy
      have hnot := hnone y hy
      simp only [clusterVals, Set.mem_setOf_eq, not_forall, not_exists, not_and, not_lt] at hnot
      obtain ⟨Wy, hWopen, hsW, εy, hεy, hall⟩ := hnot
      exact ⟨Wy, εy, hWopen, hsW, hεy, hall⟩
    choose Wy εy hWopen hsW hεy hsep using hcov
    obtain ⟨Tfin, hTcov⟩ := isCompact_Icc.elim_finite_subcover
      (fun y : Set.Icc (-M) M => Metric.ball y.1 (εy y.1 y.2))
      (fun _ => Metric.isOpen_ball)
      (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hεy y hy)⟩)
    let Wint' : Set K := ⋂ y : Tfin, Wy y.1.1 y.1.2
    have hWint_open : IsOpen Wint' := isOpen_iInter_of_finite fun y => hWopen y.1.1 y.1.2
    have hsWint : s ∈ Wint' := Set.mem_iInter.mpr fun y => hsW y.1.1 y.1.2
    obtain ⟨x, hxW, hxU⟩ := mem_closure_iff.mp hs Wint' hWint_open hsWint
    have hbx : b ⟨x, hxU⟩ ∈ Set.Icc (-M) M := hbM ⟨x, hxU⟩
    obtain ⟨y, hyT, hball⟩ := Set.mem_iUnion₂.mp (hTcov hbx)
    rw [Metric.mem_ball, Real.dist_eq] at hball
    have hxWy : x ∈ Wy y.1 y.2 := Set.mem_iInter.mp hxW ⟨y, hyT⟩
    linarith [hsep y.1 y.2 ⟨x, hxU⟩ hxWy]
  -- There must exist `t* ∈ closure U ∩ F` with two distinct cluster values `y₁ < y₂`.
  have hosc : ∃ tstar ∈ closure U ∩ F, ∃ y₁ y₂ : ℝ, y₁ < y₂ ∧ y₁ ∈ clusterVals tstar ∧ y₂ ∈ clusterVals tstar := by
    by_contra hall
    push Not at hall
    -- Every `s ∈ closure U ∩ F` has a unique cluster value `y_s`, yielding a continuous extension on `closure U`.
    have huniq : ∀ s ∈ closure U ∩ F, ∃ y : ℝ, y ∈ clusterVals s ∧ ∀ z ∈ clusterVals s, z = y := by
      intro s hs
      obtain ⟨y, _, hy⟩ := hclust_ne s hs.1
      refine ⟨y, hy, fun z hz => ?_⟩
      rcases lt_trichotomy z y with hlt | heq | hgt
      · exact absurd hy (hall s hs z y hlt hz)
      · exact heq
      · exact absurd hz (hall s hs y z hgt hy)
    classical
    let btilde : closure U → ℝ := fun s =>
      if h : s.1 ∈ U then b ⟨s.1, h⟩
      else Classical.choose (huniq s.1 ⟨s.2, not_not.mp h⟩)
    have hbtilde_cont : Continuous btilde := by
      rw [continuous_iff_continuousAt]
      intro s
      by_cases hsU : s.1 ∈ U
      · -- `U` is open, so `btilde` agrees with `b` on an open neighborhood of `s`.
        have hopen : IsOpen ((Subtype.val : closure U → K) ⁻¹' U) :=
          hF.isOpen_compl.preimage continuous_subtype_val
        have hcontU : ContinuousAt (fun r : closure U => if h : r.1 ∈ U then b ⟨r.1, h⟩ else 0) s := by
          rw [ContinuousAt, Metric.tendsto_nhds]
          intro ε hε
          have hb_at := Metric.tendsto_nhds.mp (b.continuous.continuousAt (x := ⟨s.1, hsU⟩)) ε hε
          rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hb_at
          obtain ⟨V, hVnhds, hVsub⟩ := Filter.eventually_iff_exists_mem.mp hb_at
          obtain ⟨W, hWU, hWopen, hsW⟩ := mem_nhds_iff.mp (Filter.inter_mem hVnhds (hF.isOpen_compl.mem_nhds hsU))
          filter_upwards [(hWopen.preimage continuous_subtype_val).mem_nhds hsW] with r hr
          have hrU : r.1 ∈ U := (hWU hr).2
          have hrV : r.1 ∈ V := (hWU hr).1
          simp only [hsU, hrU, ↓reduceDIte]
          exact hVsub r.1 hrV ⟨r.1, hrU⟩ rfl
        refine hcontU.congr ?_
        filter_upwards [hopen.mem_nhds hsU] with r hr
        have hrU : r.1 ∈ U := hr
        simp [btilde, hrU]
      · -- `s.1 ∈ closure U ∩ F`: prove continuity at `s` by compactness of `[-M, M] \ ball(y_s, ε/2)`.
        have hsF : s.1 ∈ F := not_not.mp hsU
        let y := Classical.choose (huniq s.1 ⟨s.2, hsF⟩)
        have hy_spec := Classical.choose_spec (huniq s.1 ⟨s.2, hsF⟩)
        have hbt_s : btilde s = y := dif_neg hsU
        rw [ContinuousAt, Metric.tendsto_nhds]
        intro ε hε
        -- First show `∃ W open ∋ s.1` such that `∀ u : U, u.1 ∈ W → |b u - y| < ε / 2`.
        have hW_ex : ∃ W : Set K, IsOpen W ∧ s.1 ∈ W ∧ ∀ u : U, u.1 ∈ W → |b u - y| < ε / 2 := by
          by_contra hnoW
          push Not at hnoW
          -- Compactness of `Sbad := [-M, M] \ (y - ε/2, y + ε/2)` produces a cluster value `z ≠ y`, contradiction.
          let Sbad : Set ℝ := Set.Icc (-M) M ∩ {z : ℝ | ε / 2 ≤ |z - y|}
          have hSbad_comp : IsCompact Sbad :=
            isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
          have hcov_bad : ∀ z ∈ Sbad, ∃ (Wz : Set K) (δz : ℝ), IsOpen Wz ∧ s.1 ∈ Wz ∧ 0 < δz ∧
              ∀ u : U, u.1 ∈ Wz → δz ≤ |b u - z| := by
            intro z hz
            have hne : z ≠ y := fun h => by
              have hbad : ε / 2 ≤ |z - y| := hz.2
              rw [h, sub_self, abs_zero] at hbad
              linarith
            have hnotc : z ∉ clusterVals s.1 := fun hc => hne (hy_spec.2 z hc)
            simp only [clusterVals, Set.mem_setOf_eq, not_forall, not_exists, not_and, not_lt] at hnotc
            obtain ⟨Wz, hWopen, hsW, δz, hδz, hsep⟩ := hnotc
            exact ⟨Wz, δz, hWopen, hsW, hδz, hsep⟩
          choose Wz δz hWopen hsW hδz hsep using hcov_bad
          obtain ⟨Tfin, hTcov⟩ := hSbad_comp.elim_finite_subcover
            (fun z : Sbad => Metric.ball z.1 (δz z.1 z.2))
            (fun _ => Metric.isOpen_ball)
            (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hδz z hz)⟩)
          let Wint : Set K := ⋂ z : Tfin, Wz z.1.1 z.1.2
          have hWint_open : IsOpen Wint := isOpen_iInter_of_finite fun z => hWopen z.1.1 z.1.2
          have hsWint : s.1 ∈ Wint := Set.mem_iInter.mpr fun z => hsW z.1.1 z.1.2
          obtain ⟨u, huW, hubad⟩ := hnoW Wint hWint_open hsWint
          have hbu_mem : b u ∈ Sbad := ⟨hbM u, hubad⟩
          obtain ⟨z, hzT, hball⟩ := Set.mem_iUnion₂.mp (hTcov hbu_mem)
          rw [Metric.mem_ball, Real.dist_eq] at hball
          have huWz : u.1 ∈ Wz z.1 z.2 := Set.mem_iInter.mp huW ⟨z, hzT⟩
          linarith [hsep z.1 z.2 u huWz]
        obtain ⟨W, hWopen, hsW, hWbound⟩ := hW_ex
        filter_upwards [(hWopen.preimage continuous_subtype_val).mem_nhds hsW] with r hr
        rw [hbt_s, Real.dist_eq]
        by_cases hrU : r.1 ∈ U
        · have hbt_r : btilde r = b ⟨r.1, hrU⟩ := dif_pos hrU
          rw [hbt_r]
          exact (hWbound ⟨r.1, hrU⟩ hr).trans (by linarith)
        · have hrF : r.1 ∈ F := not_not.mp hrU
          let yr := Classical.choose (huniq r.1 ⟨r.2, hrF⟩)
          have hyr_clust : yr ∈ clusterVals r.1 := (Classical.choose_spec (huniq r.1 ⟨r.2, hrF⟩)).1
          have hbt_r : btilde r = yr := dif_neg hrU
          rw [hbt_r]
          obtain ⟨u, huW, hbu⟩ := hyr_clust W hWopen hr (ε / 4) (by linarith)
          have h1 := hWbound u huW
          calc |yr - y| = |(yr - b u) + (b u - y)| := by congr 1; ring
            _ ≤ |yr - b u| + |b u - y| := abs_add_le _ _
            _ = |b u - yr| + |b u - y| := by rw [abs_sub_comm]
            _ < ε / 4 + ε / 2 := add_lt_add hbu h1
            _ < ε := by linarith
    -- Extend `btilde` from closed `closure U` to all of compact Hausdorff (normal) `K` via Tietze.
    obtain ⟨B, hB⟩ := ContinuousMap.exists_restrict_eq isClosed_closure ⟨btilde, hbtilde_cont⟩
    obtain ⟨u, hu⟩ := hnoext B
    apply hu
    have h1 := congrArg (fun f : C(closure U, ℝ) => f ⟨u.1, subset_closure u.2⟩) hB
    change B u.1 = btilde ⟨u.1, subset_closure u.2⟩ at h1
    rw [h1]
    dsimp only [btilde]
    exact dif_pos u.2
  obtain ⟨tstar, htstar, y₁, y₂, hlt, hy₁, hy₂⟩ := hosc
  have hdiff : 0 < y₂ - y₁ := sub_pos.mpr hlt
  let a : C(U, ℝ) :=
    ⟨fun u => max (-1 : ℝ) (min 1 ((2 * b u - (y₁ + y₂)) / (y₂ - y₁))),
      continuous_const.max (continuous_const.min
        (((continuous_const.mul b.continuous).sub continuous_const).div_const _))⟩
  have ha1 : ∀ u : U, |a u| ≤ 1 := fun u => by
    change |max (-1 : ℝ) (min 1 _)| ≤ 1
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨tstar, a, htstar, ha1, fun W hWopen htW ε hε => ⟨?_, ?_⟩⟩
  · set δ := min (ε * (y₂ - y₁) / 2) (y₂ - y₁)
    have hδ : 0 < δ := lt_min (by positivity) hdiff
    obtain ⟨u, huW, hub⟩ := hy₂ W hWopen htW δ hδ
    refine ⟨u, huW, ?_⟩
    have hbu_ge : y₂ - δ < b u := by linarith [(abs_lt.mp hub).1]
    have hfrac : 1 - ε < (2 * b u - (y₁ + y₂)) / (y₂ - y₁) := by
      rw [lt_div_iff₀ hdiff]
      have hδ1 : δ ≤ ε * (y₂ - y₁) / 2 := min_le_left _ _
      nlinarith
    change 1 - ε < max (-1 : ℝ) (min 1 ((2 * b u - (y₁ + y₂)) / (y₂ - y₁)))
    exact lt_of_lt_of_le (lt_min (by linarith) hfrac) (le_max_right _ _)
  · set δ := min (ε * (y₂ - y₁) / 2) (y₂ - y₁)
    have hδ : 0 < δ := lt_min (by positivity) hdiff
    obtain ⟨u, huW, hub⟩ := hy₁ W hWopen htW δ hδ
    refine ⟨u, huW, ?_⟩
    have hbu_le : b u < y₁ + δ := by linarith [(abs_lt.mp hub).2]
    have hfrac : (2 * b u - (y₁ + y₂)) / (y₂ - y₁) < -1 + ε := by
      rw [div_lt_iff₀ hdiff]
      have hδ1 : δ ≤ ε * (y₂ - y₁) / 2 := min_le_left _ _
      nlinarith
    change max (-1 : ℝ) (min 1 ((2 * b u - (y₁ + y₂)) / (y₂ - y₁))) < -1 + ε
    exact max_lt (by linarith) (lt_of_le_of_lt (min_le_right _ _) hfrac)

end RetractionCriterion

/-- Theorem 3.4 (`CL-03(1)`): Retraction / constant-trace extension criterion for
`n'(C(K, H)) = 1/2`. -/
theorem cl03_retraction_criterion {K H : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [Nonempty K] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H]
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H)
    {F : Set K} (hF : IsClosed F) (hnotCStar : ¬ IsCStarEmbedded Fᶜ)
    (hExt :
      (∃ r : C(K, K), (∀ t, r t ∈ F) ∧ (∀ t ∈ F, r t = t)) ∨
      (∃ E : C(K, H) →L[ℝ] C(K, H),
        ‖E‖ ≤ 1 ∧ (∀ x t, t ∈ F → E x t = x t) ∧
        (∀ x (v : H), (∀ t ∈ F, x t = v) → ∀ t, E x t = v))) :
    (∃ T : C(K, H) →L[ℝ] C(K, H), numericalRadius T = 1 ∧ quotientNorm T = 2) ∧
    secondNumericalIndex C(K, H) = 1 / 2 := by
  -- Extract the constant-trace contractive extension `E` from either branch.
  have hE_ex : ∃ E : C(K, H) →L[ℝ] C(K, H),
      ‖E‖ ≤ 1 ∧ (∀ x t, t ∈ F → E x t = x t) ∧
      (∀ x (v : H), (∀ t ∈ F, x t = v) → ∀ t, E x t = v) := by
    rcases hExt with ⟨r, hrF, hrFix⟩ | hE
    · refine ⟨LinearMap.mkContinuous
        { toFun := fun x => x.comp r
          map_add' := fun x y => by ext t; rfl
          map_smul' := fun c x => by ext t; rfl }
        1
        (fun x => by
          rw [one_mul]
          refine (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun t =>
            ContinuousMap.norm_coe_le_norm x (r t)),
        LinearMap.mkContinuous_norm_le _ zero_le_one _,
        fun x t ht => by change x (r t) = x t; rw [hrFix t ht],
        fun x v hv t => by change x (r t) = v; exact hv (r t) (hrF t)⟩
    · exact hE
  obtain ⟨E, hEnorm, hEfix, hEconst⟩ := hE_ex
  have hEx_le : ∀ (x : C(K, H)) (t : K), ‖E x t‖ ≤ ‖x‖ := fun x t =>
    (ContinuousMap.norm_coe_le_norm (E x) t).trans
      ((E.le_opNorm x).trans
        ((mul_le_mul_of_nonneg_right hEnorm (norm_nonneg x)).trans_eq (one_mul ‖x‖)))
  obtain ⟨tstar, a, htstar, ha1, hosc⟩ := exists_oscillation_point hF hnotCStar
  obtain ⟨e₁, e₂, he₁, he₂, he12⟩ := exists_orthonormal_pair_of_rank_ge_two hH
  haveI : Nontrivial H := ⟨⟨e₁, 0, fun h => by rw [h, norm_zero] at he₁; norm_num at he₁⟩⟩
  let J : H →L[ℝ] H :=
    (InnerProductSpace.toDual ℝ H e₁).smulRight e₂ - (InnerProductSpace.toDual ℝ H e₂).smulRight e₁
  have hJ_apply : ∀ v : H, J v = inner ℝ e₁ v • e₂ - inner ℝ e₂ v • e₁ := fun _ => rfl
  have hJ_skew : IsSkewAdjoint J := fun u v => by
    simp only [hJ_apply, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
      RCLike.conj_to_real, real_inner_comm u e₁, real_inner_comm u e₂, real_inner_comm v e₁,
      real_inner_comm v e₂]
    ring
  have hJ_norm : ∀ v : H, ‖J v‖ ≤ ‖v‖ := fun v => by
    have hsq : ‖J v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [hJ_apply, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        he₁, he₂, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_comm e₁ e₂, he12, mul_zero, mul_zero, mul_zero, sub_zero]
      have hb := PlanarCore.bessel_pair_sq he₁ he₂ he12 v
      linarith
    nlinarith [norm_nonneg (J v), norm_nonneg v]
  classical
  let Tfun : C(K, H) → C(K, H) := fun x =>
    ⟨fun t => if h : t ∈ (Fᶜ : Set K) then a ⟨t, h⟩ • J (x t - E x t) else 0, by
      rw [continuous_iff_continuousAt]
      intro t
      by_cases ht : t ∈ (Fᶜ : Set K)
      · rw [ContinuousAt, Metric.tendsto_nhds]
        intro ε hε
        have hcontU : ContinuousAt (fun s : (Fᶜ : Set K) => a s • J (x s.1 - E x s.1)) ⟨t, ht⟩ :=
          (a.continuous.smul (J.continuous.comp
            ((x.continuous.comp continuous_subtype_val).sub ((E x).continuous.comp continuous_subtype_val)))).continuousAt
        have hU := Metric.tendsto_nhds.mp hcontU ε hε
        rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hU
        obtain ⟨V, hVnhds, hVsub⟩ := Filter.eventually_iff_exists_mem.mp hU
        filter_upwards [Filter.inter_mem hVnhds (hF.isOpen_compl.mem_nhds ht)] with s ⟨hsV, hsU⟩
        simp only [ht, hsU, ↓reduceDIte]
        exact hVsub s hsV ⟨s, hsU⟩ rfl
      · have htF : t ∈ F := not_not.mp ht
        rw [ContinuousAt, Metric.tendsto_nhds]
        intro ε hε
        have hdiff_at : ContinuousAt (fun s : K => x s - E x s) t :=
          x.continuous.continuousAt.sub (E x).continuous.continuousAt
        have hdiff0 : x t - E x t = 0 := sub_eq_zero.mpr (hEfix x t htF).symm
        have hsmall := Metric.tendsto_nhds.mp hdiff_at ε hε
        filter_upwards [hsmall] with s hs
        rw [dist_eq_norm, hdiff0, sub_zero] at hs
        simp only [ht, ↓reduceDIte, dist_eq_norm, sub_zero]
        by_cases hsU : s ∈ (Fᶜ : Set K)
        · simp only [hsU, ↓reduceDIte, norm_smul, Real.norm_eq_abs]
          calc |a ⟨s, hsU⟩| * ‖J (x s - E x s)‖ ≤ 1 * ‖x s - E x s‖ :=
                mul_le_mul (ha1 _) (hJ_norm _) (norm_nonneg (J (x s - E x s))) zero_le_one
            _ = ‖x s - E x s‖ := one_mul _
            _ < ε := hs
        · simp only [hsU, ↓reduceDIte, norm_zero]; exact hε⟩
  let T : C(K, H) →L[ℝ] C(K, H) :=
    LinearMap.mkContinuous
      { toFun := Tfun
        map_add' := fun x y => by
          ext t; dsimp only [Tfun]
          by_cases ht : t ∈ (Fᶜ : Set K)
          · simp only [ht, ↓reduceDIte, ContinuousMap.coe_mk, ContinuousMap.add_apply, map_add]
            have : (x t + y t) - (E x t + E y t) = (x t - E x t) + (y t - E y t) := by abel
            rw [this, map_add, smul_add]
          · simp only [ht, ↓reduceDIte, ContinuousMap.coe_mk, ContinuousMap.add_apply, add_zero]
        map_smul' := fun c x => by
          ext t; dsimp only [Tfun]
          by_cases ht : t ∈ (Fᶜ : Set K)
          · simp only [ht, ↓reduceDIte, ContinuousMap.coe_mk, ContinuousMap.smul_apply, map_smul,
              RingHom.id_apply]
            rw [← smul_sub, map_smul, smul_comm]
          · simp only [ht, ↓reduceDIte, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
              RingHom.id_apply, smul_zero] }
      2
      (fun x => by
        refine (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg x))).mpr fun t => ?_
        change ‖Tfun x t‖ ≤ 2 * ‖x‖
        dsimp only [Tfun, ContinuousMap.coe_mk]
        split_ifs with ht
        · rw [norm_smul, Real.norm_eq_abs]
          calc |a ⟨t, ht⟩| * ‖J (x t - E x t)‖ ≤ 1 * (‖x t‖ + ‖E x t‖) :=
                mul_le_mul (ha1 _) ((hJ_norm _).trans (norm_sub_le _ _))
                  (norm_nonneg (J (x t - E x t))) zero_le_one
            _ ≤ 1 * (‖x‖ + ‖x‖) := mul_le_mul_of_nonneg_left
                (add_le_add (ContinuousMap.norm_coe_le_norm x t) (hEx_le x t)) zero_le_one
            _ = 2 * ‖x‖ := by ring
        · rw [norm_zero]; exact mul_nonneg (by norm_num) (norm_nonneg x))
  have hTnorm : ‖T‖ ≤ 2 := LinearMap.mkContinuous_norm_le _ (by norm_num : (0 : ℝ) ≤ 2) _
  have hT_inner_le : ∀ (x : C(K, H)) (t : K), |inner ℝ (x t) (T x t)| ≤ ‖x‖ ^ 2 := fun x t => by
    change |inner ℝ (x t) (Tfun x t)| ≤ ‖x‖ ^ 2
    dsimp only [Tfun, ContinuousMap.coe_mk]
    split_ifs with ht
    · simp only [map_sub, inner_smul_right, inner_sub_right,
        inner_self_eq_zero_of_isSkewAdjoint hJ_skew (x t), zero_sub, abs_mul, abs_neg]
      calc |a ⟨t, ht⟩| * |inner ℝ (x t) (J (E x t))|
          ≤ 1 * (‖x t‖ * ‖J (E x t)‖) :=
            mul_le_mul (ha1 _) (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
        _ ≤ 1 * (‖x‖ * ‖x‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul (ContinuousMap.norm_coe_le_norm x t) ((hJ_norm _).trans (hEx_le x t))
              (norm_nonneg (J (E x t))) (norm_nonneg x)) zero_le_one
        _ = ‖x‖ ^ 2 := by ring
    · simp only [inner_zero_right, abs_zero]; exact sq_nonneg ‖x‖
  have hvT_le : numericalRadius T ≤ 1 := by
    refine numericalRadius_le_of_norm_id_add_smul_le zero_le_one (by norm_num : (0 : ℝ) ≤ 4)
      (fun s hs => ?_) (fun s hs => ?_)
    · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
      refine (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mpr fun t => ?_
      have hrad : 0 ≤ 1 + 2 * 1 * s + 4 * s ^ 2 := by positivity
      have hsq : ‖x t + s • T x t‖ ^ 2 ≤ (Real.sqrt (1 + 2 * 1 * s + 4 * s ^ 2) * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hrad, norm_add_sq_real, real_inner_smul_right,
          norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
        have hxt : ‖x t‖ ≤ ‖x‖ := ContinuousMap.norm_coe_le_norm x t
        have hTxt : ‖T x t‖ ≤ 2 * ‖x‖ :=
          (ContinuousMap.norm_coe_le_norm (T x) t).trans
            ((T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hTnorm (norm_nonneg x)))
        have h1 : ‖x t‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg (x t)) hxt 2
        have h2 : ‖T x t‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg (T x t)) hTxt 2
        have h3 : inner ℝ (x t) (T x t) ≤ ‖x‖ ^ 2 := (abs_le.mp (hT_inner_le x t)).2
        nlinarith [sq_nonneg s]
      have hnn : 0 ≤ Real.sqrt (1 + 2 * 1 * s + 4 * s ^ 2) * ‖x‖ := by positivity
      change ‖x t + s • T x t‖ ≤ _
      nlinarith [norm_nonneg (x t + s • T x t)]
    · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
      refine (ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mpr fun t => ?_
      have hrad : 0 ≤ 1 + 2 * 1 * s + 4 * s ^ 2 := by positivity
      have hsq : ‖x t - s • T x t‖ ^ 2 ≤ (Real.sqrt (1 + 2 * 1 * s + 4 * s ^ 2) * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hrad, norm_sub_sq_real, real_inner_smul_right,
          norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
        have hxt : ‖x t‖ ≤ ‖x‖ := ContinuousMap.norm_coe_le_norm x t
        have hTxt : ‖T x t‖ ≤ 2 * ‖x‖ :=
          (ContinuousMap.norm_coe_le_norm (T x) t).trans
            ((T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hTnorm (norm_nonneg x)))
        have h1 : ‖x t‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg (x t)) hxt 2
        have h2 : ‖T x t‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg (T x t)) hTxt 2
        have h3 : -‖x‖ ^ 2 ≤ inner ℝ (x t) (T x t) := (abs_le.mp (hT_inner_le x t)).1
        nlinarith [sq_nonneg s]
      have hnn : 0 ≤ Real.sqrt (1 + 2 * 1 * s + 4 * s ^ 2) * ‖x‖ := by positivity
      change ‖x t - s • T x t‖ ≤ _
      nlinarith [norm_nonneg (x t - s • T x t)]
  have hqT_ge : 2 ≤ quotientNorm T := by
    refine le_quotientNorm fun S hS => ?_
    obtain ⟨L, _, hsot, _, hSL⟩ := (cl06_lie_algebra S).mp hS
    set α₀ : ℝ := inner ℝ e₂ (L tstar e₁)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hcontα : Continuous (fun t : K => inner ℝ e₂ (L t e₁)) := continuous_const.inner (hsot e₁)
    let W : Set K := {t : K | |inner ℝ e₂ (L t e₁) - α₀| < ε / 3}
    have hWopen : IsOpen W := isOpen_lt (hcontα.sub continuous_const).abs continuous_const
    have htW : tstar ∈ W := by change |α₀ - α₀| < ε / 3; simp; linarith
    obtain ⟨⟨u_pos, hupW, hup_a⟩, ⟨u_neg, hunW, hun_a⟩⟩ := hosc W hWopen htW (ε / 3) (by linarith)
    have htest : ∀ u : (Fᶜ : Set K), |2 * a u - inner ℝ e₂ (L u.1 e₁)| ≤ ‖T - S‖ := by
      intro u
      have hdisj : Disjoint F ({u.1} : Set K) := Set.disjoint_singleton_right.mpr u.2
      obtain ⟨ρ, hρF, hρu, hρIcc⟩ := exists_continuous_zero_one_of_isClosed hF isClosed_singleton hdisj
      let xu : C(K, H) := ⟨fun s => (2 * ρ s - 1) • e₁,
        ((continuous_const.mul ρ.continuous).sub continuous_const).smul continuous_const⟩
      have hxu_norm : ‖xu‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun s => by
        change ‖(2 * ρ s - 1) • e₁‖ ≤ 1
        rw [norm_smul, Real.norm_eq_abs, he₁, mul_one, abs_le]
        exact ⟨by linarith [(hρIcc s).1], by linarith [(hρIcc s).2]⟩
      have hxu_F : ∀ s ∈ F, xu s = -e₁ := fun s hs => by
        change (2 * ρ s - 1) • e₁ = -e₁; rw [hρF hs]; simp
      have hExu : E xu u.1 = -e₁ := hEconst xu (-e₁) hxu_F u.1
      have hxu_u : xu u.1 = e₁ := by
        change (2 * ρ u.1 - 1) • e₁ = e₁
        have hρu1 : ρ u.1 = 1 := hρu rfl
        rw [hρu1, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, one_smul]
      have heval : (T - S) xu u.1 = (2 * a u) • e₂ - L u.1 e₁ := by
        change Tfun xu u.1 - S xu u.1 = _
        dsimp only [Tfun, ContinuousMap.coe_mk]
        rw [dif_pos u.2, hSL xu u.1, hxu_u, hExu, sub_neg_eq_add]
        have hJe : J (e₁ + e₁) = (2 : ℝ) • e₂ := by
          rw [map_add, hJ_apply, real_inner_self_eq_norm_sq, he₁, real_inner_comm e₁ e₂, he12,
            one_pow, one_smul, zero_smul, sub_zero, ← two_smul ℝ e₂]
        rw [hJe, smul_smul, mul_comm]
      have hinn : inner ℝ e₂ ((T - S) xu u.1) = 2 * a u - inner ℝ e₂ (L u.1 e₁) := by
        rw [heval, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₂]; ring
      calc |2 * a u - inner ℝ e₂ (L u.1 e₁)| = |inner ℝ e₂ ((T - S) xu u.1)| := by rw [hinn]
        _ ≤ ‖e₂‖ * ‖(T - S) xu u.1‖ := abs_real_inner_le_norm _ _
        _ = ‖(T - S) xu u.1‖ := by rw [he₂, one_mul]
        _ ≤ ‖(T - S) xu‖ := ContinuousMap.norm_coe_le_norm _ u.1
        _ ≤ ‖T - S‖ * ‖xu‖ := (T - S).le_opNorm xu
        _ ≤ ‖T - S‖ * 1 := mul_le_mul_of_nonneg_left hxu_norm (norm_nonneg (T - S))
        _ = ‖T - S‖ := mul_one _
    have h1 := htest u_pos
    have h2 := htest u_neg
    have hw1 : |inner ℝ e₂ (L u_pos.1 e₁) - α₀| < ε / 3 := hupW
    have hw2 : |inner ℝ e₂ (L u_neg.1 e₁) - α₀| < ε / 3 := hunW
    have hb1 := abs_le.mp h1
    have hb2 := abs_le.mp h2
    have hbw1 := abs_lt.mp hw1
    have hbw2 := abs_lt.mp hw2
    linarith
  have hhalf_le : (1 / 2 : ℝ) ≤ secondNumericalIndex C(K, H) :=
    continuousMap_secondNumericalIndex_ge_half
  have hqT_le : quotientNorm T ≤ 2 :=
    (quotientNorm_le_norm T).trans hTnorm
  have hqT_eq : quotientNorm T = 2 := le_antisymm hqT_le hqT_ge
  have hle_half : secondNumericalIndex C(K, H) ≤ 1 / 2 := by
    calc secondNumericalIndex C(K, H) ≤ numericalRadius T / quotientNorm T :=
          secondNumericalIndex_le_div (by linarith)
      _ ≤ 1 / 2 := by rw [hqT_eq]; linarith
  have hidx_eq : secondNumericalIndex C(K, H) = 1 / 2 := le_antisymm hle_half hhalf_le
  have hvT_ge : 1 ≤ numericalRadius T := by
    have h := secondNumericalIndex_le_div (T := T) (by linarith)
    rw [hidx_eq, hqT_eq] at h
    linarith
  exact ⟨⟨T, le_antisymm hvT_le hvT_ge, hqT_eq⟩, hidx_eq⟩

/-! ### Non-Isolated `G_δ` Point Corollary -/

/-- Piecewise-linear tent bump `max 0 (1 - 4 |x - r| / r)` supported in `(3r/4, 5r/4)`. -/
private noncomputable def gdeltaTent (r x : ℝ) : ℝ := max 0 (1 - 4 * |x - r| / r)

private theorem continuous_gdeltaTent (r : ℝ) : Continuous (gdeltaTent r) :=
  continuous_const.max
    (continuous_const.sub ((continuous_const.mul (continuous_id.sub continuous_const).abs).div_const r))

private theorem gdeltaTent_self {r : ℝ} (hr : 0 < r) : gdeltaTent r r = 1 := by
  simp [gdeltaTent, hr.ne']

private theorem gdeltaTent_zero_of_ge {r x : ℝ} (hr : 0 < r) (h : r / 4 ≤ |x - r|) :
    gdeltaTent r x = 0 := by
  dsimp only [gdeltaTent]
  refine max_eq_left ?_
  have : 1 ≤ 4 * |x - r| / r := (one_le_div hr).mpr (by linarith)
  linarith

private theorem gdeltaTent_bounds {r x : ℝ} (hr : 0 < r) : 0 ≤ gdeltaTent r x ∧ gdeltaTent r x ≤ 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  have : 0 ≤ 4 * |x - r| / r := by positivity
  linarith

/-- Given a non-isolated `G_δ` point `t₀` in a compact Hausdorff space `X`, constructs a continuous
function `p : C(X, ℝ)` in `[0, 1]` vanishing solely at `t₀` and a sequence `seq n → t₀` with
strictly positive `p (seq n) → 0` and pairwise disjoint tent supports `gdeltaTent (p (seq n))`. -/
private theorem exists_gdelta_tent_seq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {t₀ : X} (hgdelta : IsGδ ({t₀} : Set X)) (hnotiso : ¬ IsOpen ({t₀} : Set X)) :
    ∃ (p : C(X, ℝ)) (seq : ℕ → X),
      (∀ t, 0 ≤ p t ∧ p t ≤ 1) ∧
      (∀ t, p t = 0 ↔ t = t₀) ∧
      (∀ n, 0 < p (seq n)) ∧
      Filter.Tendsto (fun n => p (seq n)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto seq Filter.atTop (nhds t₀) ∧
      (∀ {m n : ℕ} {x : ℝ}, m ≠ n →
        gdeltaTent (p (seq m)) x ≠ 0 → gdeltaTent (p (seq n)) x = 0) := by
  obtain ⟨q, hq1, _, _, hqIcc⟩ := exists_continuous_one_zero_of_isCompact_of_isGδ
    isCompact_singleton hgdelta isClosed_empty (Set.disjoint_empty _)
  let p : C(X, ℝ) := 1 - q
  have hp01 : ∀ t, 0 ≤ p t ∧ p t ≤ 1 := fun t => by
    change 0 ≤ 1 - q t ∧ 1 - q t ≤ 1; exact ⟨by linarith [(hqIcc t).2], by linarith [(hqIcc t).1]⟩
  have hp0 : ∀ t, p t = 0 ↔ t = t₀ := fun t => by
    change 1 - q t = 0 ↔ t = t₀
    have h1 : q t = 1 ↔ t = t₀ := by
      have hm : t ∈ q ⁻¹' ({1} : Set ℝ) ↔ t ∈ ({t₀} : Set X) := by rw [← hq1]
      simpa using hm
    exact ⟨fun h => h1.mp (by linarith), fun h => by linarith [h1.mpr h]⟩
  have hex_lt : ∀ δ : ℝ, 0 < δ → ∃ t : X, 0 < p t ∧ p t < δ := by
    intro δ hδ
    let U := {t : X | p t < δ}
    have hUopen : IsOpen U := isOpen_lt p.continuous continuous_const
    have ht0U : t₀ ∈ U := by change p t₀ < δ; rw [(hp0 t₀).mpr rfl]; exact hδ
    by_contra hnone; push Not at hnone
    have hsub : U = {t₀} := by
      ext t; constructor
      · intro htU; by_contra hne
        have hpos : 0 < p t := lt_of_le_of_ne (hp01 t).1 (fun h => hne ((hp0 t).mp h.symm))
        exact not_lt_of_ge (hnone t hpos) htU
      · rintro rfl; exact ht0U
    rw [hsub] at hUopen; exact hnotiso hUopen
  let seqSub : ℕ → {x : X // 0 < p x} :=
    Nat.rec
      ⟨Classical.choose (hex_lt 1 zero_lt_one),
       (Classical.choose_spec (hex_lt 1 zero_lt_one)).1⟩
      (fun _ prev =>
        ⟨Classical.choose (hex_lt (p prev.1 / 2) (half_pos prev.2)),
         (Classical.choose_spec (hex_lt (p prev.1 / 2) (half_pos prev.2))).1⟩)
  let seq : ℕ → X := fun n => (seqSub n).1
  have hr_pos : ∀ n, 0 < p (seq n) := fun n => (seqSub n).2
  have hr_half : ∀ n, p (seq (n + 1)) < p (seq n) / 2 := fun n =>
    (Classical.choose_spec (hex_lt (p (seqSub n).1 / 2) (half_pos (seqSub n).2))).2
  have hr_le_pow : ∀ n, p (seq n) ≤ (1 / 2 : ℝ) ^ n * p (seq 0) := by
    intro n; induction n with
    | zero => simp
    | succ k ih => rw [pow_succ]; linarith [hr_half k]
  have hr_lt : ∀ {m n : ℕ}, m < n → p (seq n) < p (seq m) / 2 := by
    intro m n hmn; induction n with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hmn) with rfl | hlt
      · exact hr_half m
      · linarith [hr_half k, ih hlt, hr_pos k]
  have hr_tendsto : Filter.Tendsto (fun n => p (seq n)) Filter.atTop (nhds 0) :=
    squeeze_zero (fun n => (hr_pos n).le) hr_le_pow
      (by
        have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (p (seq 0))
        simpa only [zero_mul] using hpow)
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds t₀) := by
    rw [(nhds_basis_opens t₀).tendsto_right_iff]
    intro U ⟨ht0U, hUopen⟩
    by_cases hcompl : (Uᶜ : Set X).Nonempty
    · obtain ⟨smin, hsmin, hsmin_le⟩ :=
        hUopen.isClosed_compl.isCompact.exists_isMinOn hcompl p.continuous.continuousOn
      have hne : smin ≠ t₀ := fun h => hsmin (h ▸ ht0U)
      have hδ : 0 < p smin := lt_of_le_of_ne (hp01 smin).1 (fun h => hne ((hp0 smin).mp h.symm))
      refine (hr_tendsto.eventually (gt_mem_nhds hδ)).mono fun n hn => ?_
      change p (seq n) < p smin at hn
      by_contra hnotU
      have hle : p smin ≤ p (seq n) := hsmin_le hnotU
      linarith
    · exact Filter.Eventually.of_forall fun n => by
        by_contra hnotU; exact hcompl ⟨seq n, hnotU⟩
  have htent_disj : ∀ {m n : ℕ} {x : ℝ}, m ≠ n →
      gdeltaTent (p (seq m)) x ≠ 0 → gdeltaTent (p (seq n)) x = 0 := by
    intro m n x hne hm
    have hxm : |x - p (seq m)| < p (seq m) / 4 := by
      by_contra hge; exact hm (gdeltaTent_zero_of_ge (hr_pos m) (not_lt.mp hge))
    have hxm_b := abs_lt.mp hxm
    refine gdeltaTent_zero_of_ge (hr_pos n) ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (show p (seq n) / 4 ≤ x - p (seq n) by
        linarith [hr_lt hlt, hr_pos m, hr_pos n]).trans (le_abs_self _)
    · exact (show p (seq n) / 4 ≤ p (seq n) - x by
        linarith [hr_lt hgt, hr_pos m, hr_pos n]).trans
        (by rw [abs_sub_comm]; exact le_abs_self _)
  exact ⟨p, seq, hp01, hp0, hr_pos, hr_tendsto, hseq_tendsto, htent_disj⟩

/-- Any compact Hausdorff space `K` with a non-isolated `G_δ` point `t₀` has `{t₀}ᶜ` not
`C*`-embedded in `K`, hence `n'(C(K, H)) = 1/2` for finite-dimensional `H` with `2 ≤ dim H`. -/
theorem nonIsolated_gDelta_gives_half {K H : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H]
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H)
    {t₀ : K} (hgdelta : IsGδ ({t₀} : Set K)) (hnotiso : ¬ IsOpen ({t₀} : Set K)) :
    ¬ IsCStarEmbedded ({t₀}ᶜ : Set K) ∧ secondNumericalIndex C(K, H) = 1 / 2 := by
  haveI : Nonempty K := ⟨t₀⟩
  obtain ⟨p, seq, hp01, hp0, hr_pos, hr_tendsto, hseq_tendsto, htent_disj⟩ :=
    exists_gdelta_tent_seq hgdelta hnotiso
  have hseq_ne : ∀ n, seq n ≠ t₀ := fun n h => (hr_pos n).ne' ((hp0 _).mpr h)
  have hseq_mem : ∀ n, seq n ∈ ({t₀}ᶜ : Set K) := fun n => Set.mem_compl_singleton_iff.mpr (hseq_ne n)
  let bfun : ({t₀}ᶜ : Set K) → ℝ := fun t => ∑' n : ℕ, (-1 : ℝ) ^ n * gdeltaTent (p (seq n)) (p t.1)
  have hb_cont : Continuous bfun := by
    rw [continuous_iff_continuousAt]
    intro t
    have hpt : 0 < p t.1 := lt_of_le_of_ne (hp01 t.1).1 (fun h => t.2 ((hp0 t.1).mp h.symm))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hr_tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < p t.1 / 4 by linarith)))
    have hagree : ∀ s : ({t₀}ᶜ : Set K), p t.1 / 2 < p s.1 →
        bfun s = ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * gdeltaTent (p (seq n)) (p s.1) := by
      intro s hs
      dsimp only [bfun]
      rw [tsum_eq_sum]
      intro n hn
      have hnN : N ≤ n := not_lt.mp (by simpa [Finset.mem_range] using hn)
      have hrn : p (seq n) < p t.1 / 4 := hN n hnN
      have hge : p (seq n) / 4 ≤ |p s.1 - p (seq n)| :=
        (show p (seq n) / 4 ≤ p s.1 - p (seq n) by linarith [hs, hr_pos n]).trans (le_abs_self _)
      rw [gdeltaTent_zero_of_ge (hr_pos n) hge, mul_zero]
    have hfin_cont : Continuous (fun s : ({t₀}ᶜ : Set K) =>
        ∑ n ∈ Finset.range N, (-1 : ℝ) ^ n * gdeltaTent (p (seq n)) (p s.1)) :=
      continuous_finset_sum _ fun n _ =>
        continuous_const.mul ((continuous_gdeltaTent (p (seq n))).comp (p.continuous.comp continuous_subtype_val))
    have hopen : IsOpen {s : ({t₀}ᶜ : Set K) | p t.1 / 2 < p s.1} :=
      isOpen_lt continuous_const (p.continuous.comp continuous_subtype_val)
    have hmem : t ∈ {s : ({t₀}ᶜ : Set K) | p t.1 / 2 < p s.1} := by change p t.1 / 2 < p t.1; linarith
    refine hfin_cont.continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds hmem] with s hs
    exact (hagree s hs).symm
  have hb_bd : ∀ t : ({t₀}ᶜ : Set K), |bfun t| ≤ 1 := fun t => by
    by_cases hex : ∃ n : ℕ, gdeltaTent (p (seq n)) (p t.1) ≠ 0
    · obtain ⟨n₀, hn₀⟩ := hex
      have heq : bfun t = (-1 : ℝ) ^ n₀ * gdeltaTent (p (seq n₀)) (p t.1) := by
        dsimp only [bfun]; rw [tsum_eq_single n₀]
        intro n hne; rw [htent_disj hne.symm hn₀, mul_zero]
      rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (gdeltaTent_bounds (hr_pos n₀)).1]
      exact (gdeltaTent_bounds (hr_pos n₀)).2
    · push Not at hex
      have heq : bfun t = 0 := by dsimp only [bfun]; simp [hex]
      rw [heq, abs_zero]; exact zero_le_one
  have hb_at : ∀ n : ℕ, bfun ⟨seq n, hseq_mem n⟩ = (-1 : ℝ) ^ n := fun n => by
    dsimp only [bfun]
    rw [tsum_eq_single n]
    · rw [gdeltaTent_self (hr_pos n), mul_one]
    · intro m hm
      rw [htent_disj hm.symm (by rw [gdeltaTent_self (hr_pos n)]; norm_num), mul_zero]
  have hnotCStar : ¬ IsCStarEmbedded ({t₀}ᶜ : Set K) := by
    intro hC
    obtain ⟨B, hB⟩ := hC ⟨bfun, hb_cont⟩ ⟨1, hb_bd⟩
    have hlim : Filter.Tendsto (fun n => B (seq n)) Filter.atTop (nhds (B t₀)) :=
      B.continuous.continuousAt.tendsto.comp hseq_tendsto
    have hval : ∀ n, B (seq n) = (-1 : ℝ) ^ n := fun n => by
      rw [hB ⟨seq n, hseq_mem n⟩, ContinuousMap.coe_mk, hb_at n]
    have hev_sub : Filter.Tendsto (fun k : ℕ => 2 * k) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => by omega⟩
    have hodd_sub : Filter.Tendsto (fun k : ℕ => 2 * k + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => by omega⟩
    have h1 : B t₀ = 1 := tendsto_nhds_unique (hlim.comp hev_sub)
      (tendsto_const_nhds.congr fun k => by
        change (1 : ℝ) = B (seq (2 * k))
        rw [hval, pow_mul, neg_one_sq, one_pow])
    have hm1 : B t₀ = -1 := tendsto_nhds_unique (hlim.comp hodd_sub)
      (tendsto_const_nhds.congr fun k => by
        change (-1 : ℝ) = B (seq (2 * k + 1))
        rw [hval, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul])
    linarith
  have hret : ∃ r : C(K, K), (∀ t, r t ∈ ({t₀} : Set K)) ∧ (∀ t ∈ ({t₀} : Set K), r t = t) :=
    ⟨ContinuousMap.const K t₀, fun _ => rfl, fun _ ht => ht.symm⟩
  exact ⟨hnotCStar, (cl03_retraction_criterion hH isClosed_singleton hnotCStar (Or.inl hret)).2⟩

/-! ### Section 3: Theorem 3.5 (`CL-03(2)` — ZFC Witnesses: Cubes, `α(κ)`, `βℕ`, and `βL`) -/

section ZFCWitnesses

/-- Helper: in any product `ι → Y` with `Uncountable ι` and `Nontrivial Y`, no singleton `{x}`
is a `G_δ` set. -/
private theorem pi_no_gDelta_point {ι Y : Type*} [Uncountable ι] [TopologicalSpace Y]
    [Nontrivial Y] (x : ι → Y) : ¬ IsGδ ({x} : Set (ι → Y)) := by
  intro hg
  obtain ⟨U, hUopen, hUeq⟩ := hg.eq_iInter_nat
  have hcyl : ∀ n : ℕ, ∃ S : Finset ι, ∀ y : ι → Y, (∀ i ∈ S, y i = x i) → y ∈ U n := by
    intro n
    have hxU : x ∈ U n := by
      have hx : x ∈ ⋂ m, U m := by rw [← hUeq]; rfl
      exact Set.mem_iInter.mp hx n
    have hnhds : U n ∈ nhds x := (hUopen n).mem_nhds hxU
    rw [nhds_pi, Filter.mem_pi] at hnhds
    obtain ⟨I, hIfin, t, ht, hsub⟩ := hnhds
    refine ⟨hIfin.toFinset, fun y hy => hsub fun i hi => ?_⟩
    rw [hy i (hIfin.mem_toFinset.mpr hi)]
    exact mem_of_mem_nhds (ht i)
  choose S hS using hcyl
  have hcnt : (⋃ n : ℕ, (S n : Set ι)).Countable :=
    Set.countable_iUnion fun n => (S n).countable_toSet
  have hne : (⋃ n : ℕ, (S n : Set ι))ᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    exact not_countable (Set.countable_univ_iff.mp (hemp ▸ hcnt))
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨y₀, hy₀⟩ := exists_ne (x i₀)
  classical
  let z : ι → Y := Function.update x i₀ y₀
  have hz_mem : z ∈ ⋂ n, U n := Set.mem_iInter.mpr fun n => hS n z fun i hi => by
    have hne_i : i ≠ i₀ := fun heq => hi₀ (Set.mem_iUnion.mpr ⟨n, heq ▸ hi⟩)
    simp [z, Function.update, hne_i]
  rw [← hUeq] at hz_mem
  have hzeq : z i₀ = x i₀ := congrFun hz_mem i₀
  simp [z] at hzeq
  exact hy₀ hzeq

/-- Theorem 3.5(1) (`CL-03(2)`): For any uncountable index type `ι`, the cubes `[0, 1]^ι`,
`{0, 1}^ι`, and the one-point compactification `OnePoint ι` (discrete `ι`) have no non-isolated
`G_δ` points (and the cubes have no `G_δ` points at all), yet satisfy `n'(C(K, H)) = 1/2`. -/
theorem cl03_zfc_witnesses_cubes_onePoint {ι H : Type*} [Uncountable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H) :
    (∀ x : ι → Set.Icc (0 : ℝ) 1, ¬ IsGδ ({x} : Set (ι → Set.Icc (0 : ℝ) 1))) ∧
    secondNumericalIndex C(ι → Set.Icc (0 : ℝ) 1, H) = 1 / 2 ∧
    (∀ x : ι → Bool, ¬ IsGδ ({x} : Set (ι → Bool))) ∧
    secondNumericalIndex C(ι → Bool, H) = 1 / 2 ∧
    (∀ [TopologicalSpace ι] [DiscreteTopology ι],
      (∀ x : OnePoint ι, IsGδ ({x} : Set (OnePoint ι)) → IsOpen ({x} : Set (OnePoint ι))) ∧
      secondNumericalIndex C(OnePoint ι, H) = 1 / 2) := by
  haveI : Nonempty ι := inferInstance
  haveI : Infinite ι := inferInstance
  haveI : Nontrivial (Set.Icc (0 : ℝ) 1) :=
    ⟨⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, ⟨1, ⟨zero_le_one, le_rfl⟩⟩,
      fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  refine ⟨fun x => pi_no_gDelta_point x, ?_, fun x => pi_no_gDelta_point x, ?_, ?_⟩
  · -- `[0, 1]^ι`: apply `cl03_retraction_criterion` with `F = {x | x i₀ = 0}`.
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let z0 : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    let F : Set (ι → Set.Icc (0 : ℝ) 1) := {x | x i₀ = z0}
    have hF : IsClosed F := isClosed_eq (continuous_apply i₀) continuous_const
    classical
    let r : C(ι → Set.Icc (0 : ℝ) 1, ι → Set.Icc (0 : ℝ) 1) :=
      ⟨fun x => Function.update x i₀ z0, continuous_pi fun i => by
        by_cases hi : i = i₀
        · subst hi; simp [Function.update]; exact continuous_const
        · simp [Function.update, hi]; exact continuous_apply i⟩
    have hr : (∀ x, r x ∈ F) ∧ (∀ x ∈ F, r x = x) := by
      refine ⟨fun x => by change Function.update x i₀ z0 i₀ = z0; simp, fun x hx => ?_⟩
      change x i₀ = z0 at hx
      funext i
      change Function.update x i₀ z0 i = x i
      by_cases hi : i = i₀
      · subst hi; simp [hx]
      · simp [hi]
    have hnotC : ¬ IsCStarEmbedded Fᶜ := by
      intro hC
      let b : C((Fᶜ : Set (ι → Set.Icc (0 : ℝ) 1)), ℝ) :=
        ⟨fun x => Real.sin (1 / (x.1 i₀ : ℝ)), by
          refine Real.continuous_sin.comp (continuous_const.div
            (continuous_subtype_val.comp ((continuous_apply i₀).comp continuous_subtype_val)) fun x => ?_)
          intro h0
          exact x.2 (Subtype.ext h0)⟩
      obtain ⟨B, hB⟩ := hC b ⟨1, fun x => Real.abs_sin_le_one _⟩
      let x0 : ι → Set.Icc (0 : ℝ) 1 := fun _ => z0
      have hpi : 0 < Real.pi := Real.pi_pos
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / Real.pi)
      have hk₀_gt : 1 < Real.pi * (k₀ : ℝ) := by
        have h := (div_lt_iff₀ hpi).mp hk₀
        linarith
      have hpos_den : ∀ k : ℕ, 1 < Real.pi / 2 + 2 * Real.pi * ((k + k₀ + 1 : ℕ) : ℝ) := fun k => by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        push_cast; nlinarith
      have hneg_den : ∀ k : ℕ, 1 < 3 * Real.pi / 2 + 2 * Real.pi * ((k + k₀ + 1 : ℕ) : ℝ) := fun k => by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        push_cast; nlinarith
      have hpos_val : ∀ k : ℕ, 1 / (Real.pi / 2 + 2 * Real.pi * ((k + k₀ + 1 : ℕ) : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
        fun k => ⟨by positivity, (div_le_one (by linarith [hpos_den k])).mpr (hpos_den k).le⟩
      have hneg_val : ∀ k : ℕ, 1 / (3 * Real.pi / 2 + 2 * Real.pi * ((k + k₀ + 1 : ℕ) : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
        fun k => ⟨by positivity, (div_le_one (by linarith [hneg_den k])).mpr (hneg_den k).le⟩
      let xp : ℕ → (ι → Set.Icc (0 : ℝ) 1) := fun k =>
        Function.update x0 i₀ ⟨1 / (Real.pi / 2 + 2 * Real.pi * ((k + k₀ + 1 : ℕ) : ℝ)), hpos_val k⟩
      let xn : ℕ → (ι → Set.Icc (0 : ℝ) 1) := fun k =>
        Function.update x0 i₀ ⟨1 / (3 * Real.pi / 2 + 2 * Real.pi * ((k + k₀ + 1 : ℕ) : ℝ)), hneg_val k⟩
      have h0_nat : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have ht0 : Filter.Tendsto (fun k : ℕ => (2 * Real.pi)⁻¹ * ((1 : ℝ) / ((k : ℝ) + 1))) Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using h0_nat.const_mul (2 * Real.pi)⁻¹
      have hxp_tend : Filter.Tendsto xp Filter.atTop (nhds x0) := by
        rw [tendsto_pi_nhds]
        intro i
        by_cases hi : i = i₀
        · subst hi
          simp only [xp, Function.update_self]
          rw [tendsto_subtype_rng]
          change Filter.Tendsto
            (fun k : ℕ => 1 / (Real.pi / 2 + 2 * Real.pi * ((k + k₀ + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0)
          refine squeeze_zero (fun k => (hpos_val k).1) (fun k => ?_) ht0
          rw [← one_div (2 * Real.pi), one_div_mul_one_div]
          have hk0 : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
          exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
        · simp [xp, hi]
      have hxn_tend : Filter.Tendsto xn Filter.atTop (nhds x0) := by
        rw [tendsto_pi_nhds]
        intro i
        by_cases hi : i = i₀
        · subst hi
          simp only [xn, Function.update_self]
          rw [tendsto_subtype_rng]
          change Filter.Tendsto
            (fun k : ℕ => 1 / (3 * Real.pi / 2 + 2 * Real.pi * ((k + k₀ + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0)
          refine squeeze_zero (fun k => (hneg_val k).1) (fun k => ?_) ht0
          rw [← one_div (2 * Real.pi), one_div_mul_one_div]
          have hk0 : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
          exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
        · simp [xn, hi]
      have hsin_shift : ∀ (x : ℝ) (m : ℕ), Real.sin (x + 2 * Real.pi * (m : ℝ)) = Real.sin x := by
        intro x m
        induction m with
        | zero => simp
        | succ n ih =>
          push_cast
          rw [show x + 2 * Real.pi * ((n : ℝ) + 1) = (x + 2 * Real.pi * (n : ℝ) + Real.pi) + Real.pi by ring,
            Real.sin_add_pi, Real.sin_add_pi, neg_neg, ih]
      have hBp : ∀ k : ℕ, B (xp k) = 1 := fun k => by
        have hmem : xp k ∈ Fᶜ := by
          intro hFmem; change xp k i₀ = z0 at hFmem
          have h0 : 1 / (Real.pi / 2 + 2 * Real.pi * ((k + k₀ + 1 : ℕ) : ℝ)) = 0 := by
            have hv := congrArg Subtype.val hFmem
            dsimp only [xp, z0] at hv
            rwa [Function.update_self] at hv
          have hpos : 0 < 1 / (Real.pi / 2 + 2 * Real.pi * ((k + k₀ + 1 : ℕ) : ℝ)) := by positivity
          linarith
        rw [hB ⟨xp k, hmem⟩]
        dsimp only [b, ContinuousMap.coe_mk, xp]
        rw [Function.update_self]
        dsimp only
        rw [one_div_one_div, hsin_shift, Real.sin_pi_div_two]
      have hBn : ∀ k : ℕ, B (xn k) = -1 := fun k => by
        have hmem : xn k ∈ Fᶜ := by
          intro hFmem; change xn k i₀ = z0 at hFmem
          have h0 : 1 / (3 * Real.pi / 2 + 2 * Real.pi * ((k + k₀ + 1 : ℕ) : ℝ)) = 0 := by
            have hv := congrArg Subtype.val hFmem
            dsimp only [xn, z0] at hv
            rwa [Function.update_self] at hv
          have hpos : 0 < 1 / (3 * Real.pi / 2 + 2 * Real.pi * ((k + k₀ + 1 : ℕ) : ℝ)) := by positivity
          linarith
        rw [hB ⟨xn k, hmem⟩]
        dsimp only [b, ContinuousMap.coe_mk, xn]
        rw [Function.update_self]
        dsimp only
        rw [one_div_one_div, hsin_shift,
          show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
      have h1 : B x0 = 1 := tendsto_nhds_unique
        (B.continuous.continuousAt.tendsto.comp hxp_tend)
        (tendsto_const_nhds.congr fun k => (hBp k).symm)
      have hm1 : B x0 = -1 := tendsto_nhds_unique
        (B.continuous.continuousAt.tendsto.comp hxn_tend)
        (tendsto_const_nhds.congr fun k => (hBn k).symm)
      linarith
    exact (cl03_retraction_criterion hH hF hnotC (Or.inl ⟨r, hr⟩)).2
  · -- `{0, 1}^ι`: pick `φ : ℕ ↪ ι`, `F = {x | ∀ n, x (φ n) = false}`, retraction zeroing `range φ`.
    let φ : ℕ ↪ ι := Infinite.natEmbedding ι
    let F : Set (ι → Bool) := {x | ∀ n : ℕ, x (φ n) = false}
    have hF : IsClosed F := by
      have heq : F = ⋂ n : ℕ, {x : ι → Bool | x (φ n) = false} := by ext x; simp [F]
      rw [heq]
      exact isClosed_iInter fun n => isClosed_eq (continuous_apply (φ n)) continuous_const
    classical
    let r : C(ι → Bool, ι → Bool) :=
      ⟨fun x i => if i ∈ Set.range φ then false else x i, continuous_pi fun i => by
        by_cases hi : i ∈ Set.range φ
        · simp [hi]; exact continuous_const
        · simp [hi]; exact continuous_apply i⟩
    have hr : (∀ x, r x ∈ F) ∧ (∀ x ∈ F, r x = x) := by
      refine ⟨fun x n => by simp [r], fun x hx => ?_⟩
      ext i
      by_cases hi : i ∈ Set.range φ
      · rcases hi with ⟨n, rfl⟩; simp [r, hx n]
      · dsimp only [r, ContinuousMap.coe_mk]; exact if_neg hi
    have hnotC : ¬ IsCStarEmbedded Fᶜ := by
      intro hC
      have hex_true : ∀ x : (Fᶜ : Set (ι → Bool)), ∃ n : ℕ, x.1 (φ n) = true := by
        intro x
        have hnot : ¬ ∀ n, x.1 (φ n) = false := x.2
        push Not at hnot
        obtain ⟨n, hn⟩ := hnot
        exact ⟨n, Bool.eq_true_of_not_eq_false hn⟩
      let firstIdx : (Fᶜ : Set (ι → Bool)) → ℕ := fun x => Nat.find (hex_true x)
      let bfun : (Fᶜ : Set (ι → Bool)) → ℝ := fun x => if Even (firstIdx x) then 1 else -1
      have hb_cont : Continuous bfun := by
        rw [continuous_iff_continuousAt]
        intro x
        set N := firstIdx x
        have hN_true : x.1 (φ N) = true := Nat.find_spec (hex_true x)
        have hN_min : ∀ m < N, x.1 (φ m) = false := fun m hm =>
          Bool.eq_false_iff.mpr (Nat.find_min (hex_true x) hm)
        let W : Set (Fᶜ : Set (ι → Bool)) :=
          {y | y.1 (φ N) = true ∧ ∀ m ∈ Finset.range N, y.1 (φ m) = false}
        have hWopen : IsOpen W := by
          have heq : W = (((fun y : (Fᶜ : Set (ι → Bool)) => y.1 (φ N)) ⁻¹' ({true} : Set Bool))) ∩
              ⋂ m ∈ Finset.range N,
                ((fun y : (Fᶜ : Set (ι → Bool)) => y.1 (φ m)) ⁻¹' ({false} : Set Bool)) := by
            ext y; simp [W]
          rw [heq]
          exact ((isOpen_discrete ({true} : Set Bool)).preimage
              ((continuous_apply (φ N)).comp continuous_subtype_val)).inter
            (isOpen_biInter_finset fun m _ =>
              (isOpen_discrete ({false} : Set Bool)).preimage
                ((continuous_apply (φ m)).comp continuous_subtype_val))
        have hxW : x ∈ W := ⟨hN_true, fun m hm => hN_min m (Finset.mem_range.mp hm)⟩
        have hc : ContinuousAt (fun _ : (Fᶜ : Set (ι → Bool)) => if Even N then (1 : ℝ) else -1) x :=
          continuousAt_const
        refine hc.congr ?_
        filter_upwards [hWopen.mem_nhds hxW] with y hy
        have hidx : firstIdx y = N := by
          dsimp only [firstIdx]
          refine le_antisymm (Nat.find_min' (hex_true y) hy.1) ?_
          by_contra hlt
          have hfl : y.1 (φ (Nat.find (hex_true y))) = false :=
            hy.2 _ (Finset.mem_range.mpr (not_le.mp hlt))
          have htr : y.1 (φ (Nat.find (hex_true y))) = true := Nat.find_spec (hex_true y)
          rw [hfl] at htr; cases htr
        simp [bfun, hidx]
      obtain ⟨B, hB⟩ := hC ⟨bfun, hb_cont⟩ ⟨1, fun x => by dsimp [bfun]; split_ifs <;> norm_num⟩
      let x0 : ι → Bool := fun _ => false
      let evec : ℕ → (ι → Bool) := fun n => Function.update x0 (φ n) true
      have hevec_tend : Filter.Tendsto evec Filter.atTop (nhds x0) := by
        rw [tendsto_pi_nhds]
        intro i
        by_cases hi : i ∈ Set.range φ
        · rcases hi with ⟨m, rfl⟩
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop m] with n hn
          have hne : φ m ≠ φ n := fun h => (ne_of_lt hn) (φ.injective h)
          simp [evec, Function.update, hne]
        · have : ∀ n, evec n i = x0 i := fun n => by
            have hne : i ≠ φ n := fun h => hi ⟨n, h.symm⟩
            simp [evec, Function.update, hne]
          simp only [this]; exact tendsto_const_nhds
      have hBe : ∀ n : ℕ, B (evec n) = if Even n then 1 else -1 := fun n => by
        have hmem : evec n ∈ Fᶜ := fun hFmem => by
          have := hFmem n; simp [evec] at this
        rw [hB ⟨evec n, hmem⟩]
        have hidx : firstIdx ⟨evec n, hmem⟩ = n := by
          dsimp only [firstIdx]
          refine le_antisymm (Nat.find_min' (hex_true ⟨evec n, hmem⟩) (by simp [evec])) ?_
          by_contra hlt
          have htr : evec n (φ (Nat.find (hex_true ⟨evec n, hmem⟩))) = true :=
            Nat.find_spec (hex_true ⟨evec n, hmem⟩)
          have hne : φ (Nat.find (hex_true ⟨evec n, hmem⟩)) ≠ φ n :=
            fun h => (ne_of_lt (not_le.mp hlt)) (φ.injective h)
          dsimp only [evec] at htr
          rw [Function.update_of_ne hne] at htr
          exact Bool.false_ne_true htr
        simp [bfun, hidx]
      have hlim := B.continuous.continuousAt.tendsto.comp hevec_tend
      have hev_sub : Filter.Tendsto (fun k : ℕ => 2 * k) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => by omega⟩
      have hodd_sub : Filter.Tendsto (fun k : ℕ => 2 * k + 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => by omega⟩
      have h1 : B x0 = 1 := tendsto_nhds_unique (hlim.comp hev_sub)
        (tendsto_const_nhds.congr fun k => by
          change (1 : ℝ) = B (evec (2 * k))
          rw [hBe (2 * k)]; exact (if_pos ⟨k, by omega⟩).symm)
      have hm1 : B x0 = -1 := tendsto_nhds_unique (hlim.comp hodd_sub)
        (tendsto_const_nhds.congr fun k => by
          change (-1 : ℝ) = B (evec (2 * k + 1))
          rw [hBe (2 * k + 1)]; exact (if_neg fun ⟨m, hm⟩ => by omega).symm)
      linarith
    exact (cl03_retraction_criterion hH hF hnotC (Or.inl ⟨r, hr⟩)).2
  · -- `OnePoint ι` for uncountable discrete `ι`.
    intro _ _
    constructor
    · intro x hx
      cases x with
      | coe d =>
        simpa using OnePoint.isOpen_image_coe (s := ({d} : Set ι)).mpr (isOpen_discrete _)
      | infty =>
        exfalso
        obtain ⟨U, hUopen, hUeq⟩ := hx.eq_iInter_nat
        have hfin : ∀ n : ℕ, (((↑) : ι → OnePoint ι) ⁻¹' (U n))ᶜ.Finite := fun n => by
          have hmem : (OnePoint.infty : OnePoint ι) ∈ U n := by
            have : (OnePoint.infty : OnePoint ι) ∈ ⋂ m, U m := by rw [← hUeq]; rfl
            exact Set.mem_iInter.mp this n
          exact ((OnePoint.isOpen_iff_of_mem hmem).mp (hUopen n)).2.finite_of_discrete
        have hcnt : (⋃ n : ℕ, (((↑) : ι → OnePoint ι) ⁻¹' (U n))ᶜ).Countable :=
          Set.countable_iUnion fun n => (hfin n).countable
        have hne : (⋃ n : ℕ, (((↑) : ι → OnePoint ι) ⁻¹' (U n))ᶜ)ᶜ.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
          exact not_countable (Set.countable_univ_iff.mp (hemp ▸ hcnt))
        obtain ⟨d, hd⟩ := hne
        have hd_mem : (d : OnePoint ι) ∈ ⋂ n, U n := Set.mem_iInter.mpr fun n => by
          by_contra hnot
          exact hd (Set.mem_iUnion.mpr ⟨n, hnot⟩)
        rw [← hUeq] at hd_mem
        exact OnePoint.coe_ne_infty d hd_mem
    · let φ : ℕ ↪ ι := Infinite.natEmbedding ι
      let F : Set (OnePoint ι) := {OnePoint.infty}
      have hF : IsClosed F := isClosed_singleton
      have hnotC : ¬ IsCStarEmbedded Fᶜ := by
        intro hC
        classical
        let bfun : (Fᶜ : Set (OnePoint ι)) → ℝ := fun x =>
          if ∃ k : ℕ, x.1 = (φ (2 * k) : OnePoint ι) then 1 else -1
        have hb_cont : Continuous bfun := by
          rw [continuous_iff_continuousAt]
          intro x
          obtain ⟨d, hd⟩ := OnePoint.ne_infty_iff_exists.mp x.2
          have hopen : IsOpen ({x} : Set (Fᶜ : Set (OnePoint ι))) := by
            have h1 : IsOpen ({(d : OnePoint ι)} : Set (OnePoint ι)) := by
              simpa using OnePoint.isOpen_image_coe (s := ({d} : Set ι)).mpr (isOpen_discrete _)
            have heq : ({x} : Set (Fᶜ : Set (OnePoint ι))) =
                Subtype.val ⁻¹' ({(d : OnePoint ι)} : Set (OnePoint ι)) := by
              ext y; simp [Subtype.ext_iff, hd]
            rw [heq]; exact h1.preimage continuous_subtype_val
          have hc : ContinuousAt (fun _ : (Fᶜ : Set (OnePoint ι)) => bfun x) x := continuousAt_const
          refine hc.congr ?_
          filter_upwards [hopen.mem_nhds rfl] with y hy
          rw [Set.mem_singleton_iff.mp hy]
        obtain ⟨B, hB⟩ := hC ⟨bfun, hb_cont⟩ ⟨1, fun x => by dsimp [bfun]; split_ifs <;> norm_num⟩
        have hU : ∀ ε > 0, (∃ k : ℕ, |B (φ (2 * k) : OnePoint ι) - B OnePoint.infty| < ε) ∧
            (∃ k : ℕ, |B (φ (2 * k + 1) : OnePoint ι) - B OnePoint.infty| < ε) := by
          intro ε hε
          let W := {t : OnePoint ι | |B t - B OnePoint.infty| < ε}
          have hWopen : IsOpen W := isOpen_lt (B.continuous.sub continuous_const).abs continuous_const
          have hinfW : OnePoint.infty ∈ W := by change |B OnePoint.infty - B OnePoint.infty| < ε; simp [hε]
          have hfin : (((↑) : ι → OnePoint ι) ⁻¹' W)ᶜ.Finite :=
            ((OnePoint.isOpen_iff_of_mem hinfW).mp hWopen).2.finite_of_discrete
          have hev_ex : ∃ k : ℕ, (φ (2 * k) : OnePoint ι) ∈ W := by
            by_contra hall; push Not at hall
            have hsub : Set.range (fun k : ℕ => φ (2 * k)) ⊆ (((↑) : ι → OnePoint ι) ⁻¹' W)ᶜ := by
              rintro _ ⟨k, rfl⟩; exact hall k
            have hfin_r : (Set.range (fun k : ℕ => φ (2 * k))).Finite := hfin.subset hsub
            have hinj : Function.Injective (fun k : ℕ => φ (2 * k)) := fun a b h => by
              have := φ.injective h; omega
            exact Set.infinite_range_of_injective hinj hfin_r
          have hodd_ex : ∃ k : ℕ, (φ (2 * k + 1) : OnePoint ι) ∈ W := by
            by_contra hall; push Not at hall
            have hsub : Set.range (fun k : ℕ => φ (2 * k + 1)) ⊆ (((↑) : ι → OnePoint ι) ⁻¹' W)ᶜ := by
              rintro _ ⟨k, rfl⟩; exact hall k
            have hfin_r : (Set.range (fun k : ℕ => φ (2 * k + 1))).Finite := hfin.subset hsub
            have hinj : Function.Injective (fun k : ℕ => φ (2 * k + 1)) := fun a b h => by
              have := φ.injective h; omega
            exact Set.infinite_range_of_injective hinj hfin_r
          exact ⟨hev_ex, hodd_ex⟩
        obtain ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := hU (1 / 2) (by norm_num)
        have hm1 : (φ (2 * k1) : OnePoint ι) ∈ Fᶜ :=
          Set.mem_compl_singleton_iff.mpr (OnePoint.coe_ne_infty _)
        have hv1 : B (φ (2 * k1) : OnePoint ι) = 1 := by
          rw [hB ⟨(φ (2 * k1) : OnePoint ι), hm1⟩, ContinuousMap.coe_mk]
          dsimp only [bfun]
          exact if_pos ⟨k1, rfl⟩
        have hm2 : (φ (2 * k2 + 1) : OnePoint ι) ∈ Fᶜ :=
          Set.mem_compl_singleton_iff.mpr (OnePoint.coe_ne_infty _)
        have hv2 : B (φ (2 * k2 + 1) : OnePoint ι) = -1 := by
          rw [hB ⟨(φ (2 * k2 + 1) : OnePoint ι), hm2⟩, ContinuousMap.coe_mk]
          dsimp only [bfun]
          have hno : ¬ ∃ k : ℕ, (φ (2 * k2 + 1) : OnePoint ι) = (φ (2 * k) : OnePoint ι) := by
            rintro ⟨k, hk⟩; have := φ.injective (OnePoint.coe_eq_coe.mp hk); omega
          exact if_neg hno
        rw [hv1] at hk1; rw [hv2] at hk2
        have hb1 := abs_lt.mp hk1
        have hb2 := abs_lt.mp hk2
        linarith
      have hret : ∃ r : C(OnePoint ι, OnePoint ι),
          (∀ t, r t ∈ F) ∧ (∀ t ∈ F, r t = t) :=
        ⟨ContinuousMap.const _ OnePoint.infty, fun _ => rfl, fun _ ht => ht.symm⟩
      exact (cl03_retraction_criterion hH hF hnotC (Or.inl hret)).2

/-- Theorem 3.5(2) (`CL-03(2)`): `StoneCech ℕ` admits a continuous surjection onto `OnePoint ℕ`,
yet satisfies `n'(C(StoneCech ℕ, H)) = √(243/343) > 1/2`. -/
theorem cl03_stoneCech_nat_contrast {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [FiniteDimensional ℝ H] (hH : (2 : Cardinal) ≤ Module.rank ℝ H) :
    (∃ q : C(StoneCech ℕ, OnePoint ℕ), Function.Surjective q) ∧
    secondNumericalIndex C(StoneCech ℕ, H) = Real.sqrt (243 / 343) ∧
    (1 / 2 : ℝ) < Real.sqrt (243 / 343) := by
  let q : C(StoneCech ℕ, OnePoint ℕ) :=
    ⟨stoneCechExtend (OnePoint.continuous_coe (X := ℕ)),
      continuous_stoneCechExtend (OnePoint.continuous_coe (X := ℕ))⟩
  have hsurj : Function.Surjective q := by
    have hclosed : IsClosed (Set.range q) := (isCompact_range q.continuous).isClosed
    have hsub : Set.range ((↑) : ℕ → OnePoint ℕ) ⊆ Set.range q := by
      rintro _ ⟨n, rfl⟩
      exact ⟨stoneCechUnit n, by
        dsimp only [q, ContinuousMap.coe_mk]
        rw [stoneCechExtend_stoneCechUnit]⟩
    have hdense : Dense (Set.range ((↑) : ℕ → OnePoint ℕ)) := OnePoint.denseRange_coe
    have huniv : Set.range q = Set.univ := by
      refine Set.eq_univ_of_univ_subset ?_
      rw [← hdense.closure_eq]
      exact closure_minimal hsub hclosed
    intro y
    have hy : y ∈ Set.range q := by rw [huniv]; trivial
    exact hy
  have hgt : (1 / 2 : ℝ) < Real.sqrt (243 / 343) := by
    have h1 : (1 / 2 : ℝ) ^ 2 < 243 / 343 := by norm_num
    exact (Real.lt_sqrt (by norm_num)).mpr h1
  exact ⟨⟨q, hsurj⟩, cl01_stoneCech hH, hgt⟩

/-! ### Theorem 3.5(3): ZFC Basically Disconnected `F`-Space Witness `βL` -/

section BasicallyDisconnectedWitness

variable {D : Type*}

/-- Every continuous real function on `OnePointLindelofization D` agrees with its value at `none`
outside a countable subset of `D`. -/
private theorem lindelof_continuous_countable_support (f : C(OnePointLindelofization D, ℝ)) :
    {d : D | f (some d) ≠ f none}.Countable := by
  have heq : {d : D | f (some d) ≠ f none} =
      ⋃ n : ℕ, {d : D | 1 / ((n : ℝ) + 1) ≤ |f (some d) - f none|} := by
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro hne
      have hpos : 0 < |f (some d) - f none| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact ⟨n, hn.le⟩
    · rintro ⟨n, hn⟩ heq
      rw [heq, sub_self, abs_zero] at hn
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [heq]
  refine Set.countable_iUnion fun n => ?_
  let U : Set (OnePointLindelofization D) := {x | |f x - f none| < 1 / ((n : ℝ) + 1)}
  have hUopen : IsOpen U := isOpen_lt (f.continuous.sub continuous_const).abs continuous_const
  have hnoneU : (none : OnePointLindelofization D) ∈ U := by
    change |f none - f none| < 1 / ((n : ℝ) + 1); simp; positivity
  have hUcnt : Uᶜ.Countable := by
    rcases hUopen with hnot | hcnt
    · exact absurd hnoneU hnot
    · exact hcnt
  have hsub : (some : D → OnePointLindelofization D) ''
      {d : D | 1 / ((n : ℝ) + 1) ≤ |f (some d) - f none|} ⊆ Uᶜ := by
    rintro _ ⟨d, hd, rfl⟩ hmem
    change |f (some d) - f none| < 1 / ((n : ℝ) + 1) at hmem
    exact not_lt_of_ge hd hmem
  haveI : Countable ↥(Uᶜ) := hUcnt.to_subtype
  exact Function.Injective.countable
    (f := fun d : {d : D | 1 / ((n : ℝ) + 1) ≤ |f (some d) - f none|} =>
      (⟨some d.1, hsub ⟨d.1, d.2, rfl⟩⟩ : ↥(Uᶜ)))
    fun a b h => Subtype.ext (Option.some.inj (congrArg Subtype.val h))

/-- Any function `OnePointLindelofization D → Y` constant outside a countable subset of `D` is
continuous. -/
private theorem lindelof_continuous_of_countable_diff {Y : Type*} [TopologicalSpace Y]
    {g : OnePointLindelofization D → Y} (hcnt : {d : D | g (some d) ≠ g none}.Countable) :
    Continuous g := by
  rw [continuous_def]
  intro V hV
  by_cases hnone : (none : OnePointLindelofization D) ∈ g ⁻¹' V
  · right
    have hsub : (g ⁻¹' V)ᶜ ⊆ (some : D → OnePointLindelofization D) '' {d : D | g (some d) ≠ g none} := by
      intro x hx
      cases x with
      | none => exact absurd hnone hx
      | some d =>
        exact ⟨d, fun heq => hx (by show g (some d) ∈ V; rw [heq]; exact hnone), rfl⟩
    exact (hcnt.image some).mono hsub
  · exact Or.inl hnone

end BasicallyDisconnectedWitness

/-- If every cozero set of a topological space `X` has open closure (`IsBasicallyDisconnected X`),
then any two disjoint cozero sets of `X` have disjoint closures (`IsFSpace X`); on compact
Hausdorff spaces this coincides with the standard `F`-space condition. -/
theorem isFSpace_of_isBasicallyDisconnected {X : Type*} [TopologicalSpace X]
    (h : IsBasicallyDisconnected X) : IsFSpace X := by
  intro f g hdisj
  have hf_open : IsOpen {t : X | 0 < f t} := isOpen_lt continuous_const f.continuous
  have hg_open : IsOpen {t : X | 0 < g t} := isOpen_lt continuous_const g.continuous
  have h1 : Disjoint (closure {t : X | 0 < f t}) {t : X | 0 < g t} := hdisj.closure_left hg_open
  exact h1.closure_right (h f)

/-- Every compact Hausdorff `F`-space has no non-isolated `G_δ` point. -/
theorem isFSpace_no_nonIsolated_gDelta {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (hF : IsFSpace X) (t₀ : X) (hg : IsGδ ({t₀} : Set X)) : IsOpen ({t₀} : Set X) := by
  by_contra hnotiso
  obtain ⟨p, seq, _, _, hr_pos, _, hseq_tendsto, htent_disj⟩ := exists_gdelta_tent_seq hg hnotiso
  -- Build two disjoint cozero sets `f_even > 0` and `f_odd > 0` both clustering at `t₀`!
  have hsum_geom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let fe : C(X, ℝ) := ⟨fun t => ∑' k : ℕ, (1 / 2 : ℝ) ^ k * gdeltaTent (p (seq (2 * k))) (p t),
    continuous_tsum (fun k => continuous_const.mul ((continuous_gdeltaTent _).comp p.continuous))
      hsum_geom (fun k t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (gdeltaTent_bounds (hr_pos (2 * k))).1]
        exact mul_le_of_le_one_right (by positivity) (gdeltaTent_bounds (hr_pos (2 * k))).2)⟩
  let fo : C(X, ℝ) := ⟨fun t => ∑' k : ℕ, (1 / 2 : ℝ) ^ k * gdeltaTent (p (seq (2 * k + 1))) (p t),
    continuous_tsum (fun k => continuous_const.mul ((continuous_gdeltaTent _).comp p.continuous))
      hsum_geom (fun k t => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (gdeltaTent_bounds (hr_pos (2 * k + 1))).1]
        exact mul_le_of_le_one_right (by positivity) (gdeltaTent_bounds (hr_pos (2 * k + 1))).2)⟩
  have hdisj : Disjoint {t : X | 0 < fe t} {t : X | 0 < fo t} := by
    rw [Set.disjoint_left]
    intro t hfe hfo
    change 0 < fe t at hfe
    change 0 < fo t at hfo
    have hex1 : ∃ k : ℕ, gdeltaTent (p (seq (2 * k))) (p t) ≠ 0 := by
      by_contra h; push Not at h
      have : fe t = 0 := by dsimp only [fe, ContinuousMap.coe_mk]; simp [h]
      linarith
    have hex2 : ∃ j : ℕ, gdeltaTent (p (seq (2 * j + 1))) (p t) ≠ 0 := by
      by_contra h; push Not at h
      have : fo t = 0 := by dsimp only [fo, ContinuousMap.coe_mk]; simp [h]
      linarith
    obtain ⟨k, hk⟩ := hex1
    obtain ⟨j, hj⟩ := hex2
    exact hj (htent_disj (show 2 * k ≠ 2 * j + 1 by omega) hk)
  have ht0_fe : t₀ ∈ closure {t : X | 0 < fe t} := by
    rw [mem_closure_iff]
    intro W hWopen htW
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hseq_tendsto.eventually (hWopen.mem_nhds htW))
    refine ⟨seq (2 * N), hN (2 * N) (by omega), ?_⟩
    change 0 < ∑' k : ℕ, (1 / 2 : ℝ) ^ k * gdeltaTent (p (seq (2 * k))) (p (seq (2 * N)))
    rw [tsum_eq_single N]
    · rw [gdeltaTent_self (hr_pos (2 * N)), mul_one]; positivity
    · intro k hk
      rw [htent_disj (show 2 * N ≠ 2 * k by omega)
        (by rw [gdeltaTent_self (hr_pos (2 * N))]; norm_num), mul_zero]
  have ht0_fo : t₀ ∈ closure {t : X | 0 < fo t} := by
    rw [mem_closure_iff]
    intro W hWopen htW
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hseq_tendsto.eventually (hWopen.mem_nhds htW))
    refine ⟨seq (2 * N + 1), hN (2 * N + 1) (by omega), ?_⟩
    change 0 < ∑' k : ℕ, (1 / 2 : ℝ) ^ k * gdeltaTent (p (seq (2 * k + 1))) (p (seq (2 * N + 1)))
    rw [tsum_eq_single N]
    · rw [gdeltaTent_self (hr_pos (2 * N + 1)), mul_one]; positivity
    · intro k hk
      rw [htent_disj (show 2 * N + 1 ≠ 2 * k + 1 by omega)
        (by rw [gdeltaTent_self (hr_pos (2 * N + 1))]; norm_num), mul_zero]
  exact Set.disjoint_left.mp (hF fe fo hdisj) ht0_fe ht0_fo

/-- Theorem 3.5(3) (`CL-03(2)`): For every uncountable type `D`, the Stone–Čech compactification
`βL = StoneCech (OnePointLindelofization D)` is basically disconnected, hence an `F`-space with
no non-isolated `G_δ` points, yet `βL \ {∞}` is not `C*`-embedded in `βL` and
`n'(C(βL, H)) = 1/2`. -/
theorem cl03_basically_disconnected_witness {D H : Type*} [Uncountable D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H) :
    IsBasicallyDisconnected (StoneCech (OnePointLindelofization D)) ∧
    IsFSpace (StoneCech (OnePointLindelofization D)) ∧
    (∀ x : StoneCech (OnePointLindelofization D),
      IsGδ ({x} : Set (StoneCech (OnePointLindelofization D))) →
      IsOpen ({x} : Set (StoneCech (OnePointLindelofization D)))) ∧
    ¬ IsCStarEmbedded ({stoneCechUnit (α := OnePointLindelofization D) none}ᶜ :
      Set (StoneCech (OnePointLindelofization D))) ∧
    secondNumericalIndex C(StoneCech (OnePointLindelofization D), H) = 1 / 2 := by
  let L := OnePointLindelofization D
  let βL := StoneCech L
  let p : βL := stoneCechUnit (α := L) none
  have hBD : IsBasicallyDisconnected βL := by
    intro f
    let fL : C(L, ℝ) := f.comp ⟨stoneCechUnit (α := L), continuous_stoneCechUnit⟩
    have hcnt := lindelof_continuous_countable_support fL
    classical
    let E : Set L := {x : L | 0 < fL x}
    let indE : L → Bool := fun x => decide (x ∈ E)
    have hind_cont : Continuous indE := by
      refine lindelof_continuous_of_countable_diff ?_
      refine hcnt.mono fun d hd => ?_
      intro heq
      apply hd
      dsimp only [indE, E]
      change decide (0 < fL (some d)) = decide (0 < fL none)
      rw [heq]
    let χ : βL → Bool := stoneCechExtend hind_cont
    have hχ_cont : Continuous χ := continuous_stoneCechExtend hind_cont
    let W : Set βL := χ ⁻¹' {true}
    have hWclop : IsClopen W :=
      ⟨(isClosed_discrete ({true} : Set Bool)).preimage hχ_cont,
       (isOpen_discrete ({true} : Set Bool)).preimage hχ_cont⟩
    have hcl_eq : closure {t : βL | 0 < f t} = W := by
      refine subset_antisymm ?_ ?_
      · refine closure_minimal ?_ hWclop.isClosed
        -- Every `t` with `0 < f t` lies in `W` by density of `stoneCechUnit`.
        intro t ht
        by_contra hnotW
        have hopen : IsOpen ({s : βL | 0 < f s} ∩ Wᶜ) :=
          (isOpen_lt continuous_const f.continuous).inter hWclop.isClosed.isOpen_compl
        obtain ⟨s, ⟨hs1, hs2⟩, ⟨x, rfl⟩⟩ := denseRange_stoneCechUnit.inter_open_nonempty
          ({s : βL | 0 < f s} ∩ Wᶜ) hopen ⟨t, ht, hnotW⟩
        have hχx : χ (stoneCechUnit x) = true := by
          have hs1' : 0 < f (stoneCechUnit x) := hs1
          dsimp only [χ]; rw [stoneCechExtend_stoneCechUnit]; simp [indE, E, fL, hs1']
        exact hs2 hχx
      · -- Conversely `W ⊆ closure {t : βL | 0 < f t}`: every open neighborhood of `t ∈ W` meets `stoneCechUnit '' E`.
        intro t ht
        rw [mem_closure_iff]
        intro V hVopen htV
        have hopen : IsOpen (V ∩ W) := hVopen.inter hWclop.isOpen
        obtain ⟨s, ⟨hsV, hsW⟩, ⟨x, rfl⟩⟩ := denseRange_stoneCechUnit.inter_open_nonempty
          (V ∩ W) hopen ⟨t, htV, ht⟩
        have hχx : χ (stoneCechUnit x) = true := hsW
        dsimp only [χ] at hχx
        rw [stoneCechExtend_stoneCechUnit] at hχx
        have hxE : 0 < f (stoneCechUnit x) := by simpa [indE, E, fL] using hχx
        exact ⟨stoneCechUnit x, hsV, hxE⟩
    rw [hcl_eq]
    exact hWclop.isOpen
  have hFsp : IsFSpace βL := isFSpace_of_isBasicallyDisconnected hBD
  have hnoG : ∀ x : βL, IsGδ ({x} : Set βL) → IsOpen ({x} : Set βL) :=
    isFSpace_no_nonIsolated_gDelta hFsp
  -- Partition uncountable `D = A ⊔ B` into two disjoint uncountable sets via `D ≃ D ⊕ D`.
  have hD_inf : Infinite D := inferInstance
  have hcard_eq : Cardinal.mk D = Cardinal.mk (D ⊕ D) := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.add_eq_self (Cardinal.aleph0_le_mk D)]
  obtain ⟨eSum⟩ := Cardinal.eq.mp hcard_eq
  let A : Set D := {d : D | (eSum d).isLeft}
  let Bset : Set D := {d : D | (eSum d).isRight}
  have hA_unc : ¬ A.Countable := by
    intro hAc
    have hbij : D ↪ A :=
      ⟨fun d => ⟨eSum.symm (Sum.inl d), by simp [A]⟩,
       fun d₁ d₂ h => Sum.inl.inj (eSum.symm.injective (congrArg Subtype.val h))⟩
    haveI : Countable A := hAc.to_subtype
    exact not_countable (Function.Injective.countable hbij.injective)
  have hB_unc : ¬ Bset.Countable := by
    intro hBc
    have hbij : D ↪ Bset :=
      ⟨fun d => ⟨eSum.symm (Sum.inr d), by simp [Bset]⟩,
       fun d₁ d₂ h => Sum.inr.inj (eSum.symm.injective (congrArg Subtype.val h))⟩
    haveI : Countable Bset := hBc.to_subtype
    exact not_countable (Function.Injective.countable hbij.injective)
  -- Build a bounded continuous function `b : βL \ {p} → [-1, 1]` with `b (stoneCechUnit (some d)) = +1` on `A` and `-1` on `Bset`.
  classical
  let sgn : D → ℝ := fun d => if d ∈ A then 1 else -1
  let g0Fun : (C : Set D) → L → Set.Icc (-1 : ℝ) 1 := fun C x =>
    match x with
    | none => ⟨0, by norm_num⟩
    | some d => if d ∈ C then ⟨sgn d, by dsimp [sgn]; split_ifs <;> norm_num⟩ else ⟨0, by norm_num⟩
  let gC : ∀ (C : Set D), C.Countable → C(βL, Set.Icc (-1 : ℝ) 1) := fun C hC =>
    have hg0_cont : Continuous (g0Fun C) := lindelof_continuous_of_countable_diff
      (hC.mono fun d hd => by by_contra hnot; exact hd (by simp [g0Fun, hnot]))
    ⟨stoneCechExtend hg0_cont, continuous_stoneCechExtend hg0_cont⟩
  let c0Fun : (C : Set D) → L → Bool := fun C x =>
    match x with
    | none => false
    | some d => decide (d ∈ C)
  let chiC : ∀ (C : Set D), C.Countable → C(βL, Bool) := fun C hC =>
    have hc0_cont : Continuous (c0Fun C) := lindelof_continuous_of_countable_diff
      (hC.mono fun d hd => by by_contra hnot; exact hd (by simp [c0Fun, hnot]))
    ⟨stoneCechExtend hc0_cont, continuous_stoneCechExtend hc0_cont⟩
  have hgC_unit : ∀ (C : Set D) (hC : C.Countable) (x : L),
      gC C hC (stoneCechUnit x) = g0Fun C x := fun C hC x => by
    dsimp only [gC, ContinuousMap.coe_mk]
    rw [stoneCechExtend_stoneCechUnit]
  have hchiC_unit : ∀ (C : Set D) (hC : C.Countable) (x : L),
      chiC C hC (stoneCechUnit x) = c0Fun C x := fun C hC x => by
    dsimp only [chiC, ContinuousMap.coe_mk]
    rw [stoneCechExtend_stoneCechUnit]
  have hchiC_none : ∀ (C : Set D) (hC : C.Countable),
      chiC C hC (stoneCechUnit (α := L) none) = false :=
    fun C hC => hchiC_unit C hC none
  have hchiC_some : ∀ (C : Set D) (hC : C.Countable) (d : D),
      chiC C hC (stoneCechUnit (α := L) (some d)) = decide (d ∈ C) :=
    fun C hC d => hchiC_unit C hC (some d)
  have hgC_some_val : ∀ (C : Set D) (hC : C.Countable) (d : D),
      (gC C hC (stoneCechUnit (α := L) (some d)) : ℝ) = if d ∈ C then sgn d else 0 := fun C hC d => by
    refine (congrArg Subtype.val (hgC_unit C hC (some d))).trans ?_
    by_cases hd : d ∈ C <;> simp [g0Fun, hd]
  have hcover : ∀ q : βL, q ≠ p → ∃ (C : Set D) (hC : C.Countable), chiC C hC q = true := by
    intro q hqp
    have hdisj : Disjoint ({p} : Set βL) ({q} : Set βL) := Set.disjoint_singleton.mpr hqp.symm
    obtain ⟨f, hfp, hfq, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton hdisj
    let fL : C(L, ℝ) := f.comp ⟨stoneCechUnit (α := L), continuous_stoneCechUnit⟩
    let C : Set D := {d : D | fL (some d) ≠ fL none}
    have hC : C.Countable := lindelof_continuous_countable_support fL
    refine ⟨C, hC, ?_⟩
    -- Since `f q = 1 > 0` and `f (stoneCechUnit x) = 0` for `x ∉ some '' C`, `chiC C hC q = true` by density.
    by_contra hfalse
    have hnot : chiC C hC q = false := Bool.eq_false_iff.mpr hfalse
    have hopen : IsOpen ({t : βL | 0 < f t} ∩ {t : βL | chiC C hC t = false}) :=
      (isOpen_lt continuous_const f.continuous).inter
        ((isOpen_discrete ({false} : Set Bool)).preimage (chiC C hC).continuous)
    have hqmem : q ∈ {t : βL | 0 < f t} ∩ {t : βL | chiC C hC t = false} :=
      ⟨by change 0 < f q; rw [hfq rfl]; norm_num, hnot⟩
    obtain ⟨_, ⟨hft, hct⟩, ⟨x, rfl⟩⟩ := denseRange_stoneCechUnit.inter_open_nonempty _ hopen ⟨q, hqmem⟩
    cases x with
    | none =>
      have : f p = 0 := hfp rfl
      change 0 < f p at hft; linarith
    | some d =>
      have hct0 : chiC C hC (stoneCechUnit (α := L) (some d)) = false := hct
      have hdnot : d ∉ C := decide_eq_false_iff_not.mp ((hchiC_some C hC d).symm.trans hct0)
      have heq : f (stoneCechUnit (α := L) (some d)) = f p := by
        by_contra hne; exact hdnot hne
      have : f p = 0 := hfp rfl
      change 0 < f (stoneCechUnit (α := L) (some d)) at hft; linarith
  have hagree : ∀ (C₁ : Set D) (hC₁ : C₁.Countable) (C₂ : Set D) (hC₂ : C₂.Countable) (t : βL),
      chiC C₁ hC₁ t = true → chiC C₂ hC₂ t = true → gC C₁ hC₁ t = gC C₂ hC₂ t := by
    intro C₁ hC₁ C₂ hC₂ t h1 h2
    by_contra hne
    have hopen : IsOpen ({s : βL | chiC C₁ hC₁ s = true} ∩ {s : βL | chiC C₂ hC₂ s = true} ∩
        {s : βL | gC C₁ hC₁ s ≠ gC C₂ hC₂ s}) :=
      (((isOpen_discrete ({true} : Set Bool)).preimage (chiC C₁ hC₁).continuous).inter
        ((isOpen_discrete ({true} : Set Bool)).preimage (chiC C₂ hC₂).continuous)).inter
        (isOpen_ne_fun (gC C₁ hC₁).continuous (gC C₂ hC₂).continuous)
    obtain ⟨_, ⟨⟨hs1, hs2⟩, hsne⟩, ⟨x, rfl⟩⟩ :=
      denseRange_stoneCechUnit.inter_open_nonempty _ hopen ⟨t, ⟨h1, h2⟩, hne⟩
    cases x with
    | none =>
      have hs1' : chiC C₁ hC₁ (stoneCechUnit (α := L) none) = true := hs1
      have hcontra : false = true := (hchiC_none C₁ hC₁).symm.trans hs1'
      cases hcontra
    | some d =>
      have hs10 : chiC C₁ hC₁ (stoneCechUnit (α := L) (some d)) = true := hs1
      have hs20 : chiC C₂ hC₂ (stoneCechUnit (α := L) (some d)) = true := hs2
      have hs1' : decide (d ∈ C₁) = true := (hchiC_some C₁ hC₁ d).symm.trans hs10
      have hs2' : decide (d ∈ C₂) = true := (hchiC_some C₂ hC₂ d).symm.trans hs20
      have hd1 : d ∈ C₁ := of_decide_eq_true hs1'
      have hd2 : d ∈ C₂ := of_decide_eq_true hs2'
      apply hsne
      apply Subtype.ext
      have h1v : (gC C₁ hC₁ (stoneCechUnit (α := L) (some d)) : ℝ) = sgn d :=
        (hgC_some_val C₁ hC₁ d).trans (if_pos hd1)
      have h2v : (gC C₂ hC₂ (stoneCechUnit (α := L) (some d)) : ℝ) = sgn d :=
        (hgC_some_val C₂ hC₂ d).trans (if_pos hd2)
      exact h1v.trans h2v.symm
  let bfun : ({p}ᶜ : Set βL) → ℝ := fun q =>
    let hne := Set.mem_compl_singleton_iff.mp q.2
    let C := Classical.choose (hcover q.1 hne)
    let hC := Classical.choose (Classical.choose_spec (hcover q.1 hne))
    (gC C hC q.1 : ℝ)
  have hb_cont : Continuous bfun := by
    rw [continuous_iff_continuousAt]
    intro q
    let hqne := Set.mem_compl_singleton_iff.mp q.2
    let C := Classical.choose (hcover q.1 hqne)
    let hC := Classical.choose (Classical.choose_spec (hcover q.1 hqne))
    have hqC : chiC C hC q.1 = true := Classical.choose_spec (Classical.choose_spec (hcover q.1 hqne))
    have hopen : IsOpen {s : ({p}ᶜ : Set βL) | chiC C hC s.1 = true} :=
      (isOpen_discrete ({true} : Set Bool)).preimage ((chiC C hC).continuous.comp continuous_subtype_val)
    have hloc : ContinuousAt (fun s : ({p}ᶜ : Set βL) => (gC C hC s.1 : ℝ)) q :=
      (continuous_subtype_val.comp ((gC C hC).continuous.comp continuous_subtype_val)).continuousAt
    refine hloc.congr ?_
    filter_upwards [hopen.mem_nhds hqC] with s hs
    have hs' : chiC C hC s.1 = true := hs
    let hsne := Set.mem_compl_singleton_iff.mp s.2
    let Cs := Classical.choose (hcover s.1 hsne)
    let hCs := Classical.choose (Classical.choose_spec (hcover s.1 hsne))
    have hsCs : chiC Cs hCs s.1 = true := Classical.choose_spec (Classical.choose_spec (hcover s.1 hsne))
    exact congrArg Subtype.val (hagree C hC Cs hCs s.1 hs' hsCs)
  have hb_bd : ∀ q : ({p}ᶜ : Set βL), |bfun q| ≤ 1 := fun q => by
    dsimp only [bfun]
    let hne := Set.mem_compl_singleton_iff.mp q.2
    let C := Classical.choose (hcover q.1 hne)
    let hC := Classical.choose (Classical.choose_spec (hcover q.1 hne))
    exact abs_le.mpr (gC C hC q.1).2
  have hunit_ne_p : ∀ d : D, stoneCechUnit (α := L) (some d) ≠ p := by
    intro d heq
    have h1 : chiC {d} (Set.countable_singleton d) (stoneCechUnit (α := L) (some d)) =
        chiC {d} (Set.countable_singleton d) (stoneCechUnit (α := L) none) :=
      congrArg (chiC {d} (Set.countable_singleton d)) heq
    have h2 : true = false :=
      (decide_eq_true (Set.mem_singleton d)).symm.trans
        ((hchiC_some {d} (Set.countable_singleton d) d).symm.trans
          (h1.trans (hchiC_none {d} (Set.countable_singleton d))))
    cases h2
  have hunit_mem : ∀ d : D, stoneCechUnit (α := L) (some d) ∈ ({p}ᶜ : Set βL) :=
    fun d => Set.mem_compl_singleton_iff.mpr (hunit_ne_p d)
  have hb_on_D : ∀ d : D, bfun ⟨stoneCechUnit (α := L) (some d), hunit_mem d⟩ = sgn d := by
    intro d
    dsimp only [bfun]
    let hne := Set.mem_compl_singleton_iff.mp (hunit_mem d)
    let C := Classical.choose (hcover _ hne)
    let hC := Classical.choose (Classical.choose_spec (hcover _ hne))
    have hchi : chiC C hC (stoneCechUnit (α := L) (some d)) = true :=
      Classical.choose_spec (Classical.choose_spec (hcover _ hne))
    have hsingle : chiC {d} (Set.countable_singleton d) (stoneCechUnit (α := L) (some d)) = true :=
      (hchiC_some {d} (Set.countable_singleton d) d).trans (decide_eq_true (Set.mem_singleton d))
    have h1 := hagree C hC {d} (Set.countable_singleton d) (stoneCechUnit (α := L) (some d)) hchi hsingle
    exact (congrArg Subtype.val h1).trans
      ((hgC_some_val {d} (Set.countable_singleton d) d).trans (if_pos (Set.mem_singleton d)))
  have hnotCStar : ¬ IsCStarEmbedded ({p}ᶜ : Set βL) := by
    intro hC
    obtain ⟨B, hB⟩ := hC ⟨bfun, hb_cont⟩ ⟨1, hb_bd⟩
    let BL : C(L, ℝ) := B.comp ⟨stoneCechUnit (α := L), continuous_stoneCechUnit⟩
    have hcnt := lindelof_continuous_countable_support BL
    have hexA : ∃ d ∈ A, d ∉ {d : D | BL (some d) ≠ BL none} := by
      by_contra hall; push Not at hall
      exact hA_unc (hcnt.mono hall)
    have hexB : ∃ d ∈ Bset, d ∉ {d : D | BL (some d) ≠ BL none} := by
      by_contra hall; push Not at hall
      exact hB_unc (hcnt.mono hall)
    obtain ⟨dA, hdA, hdAeq⟩ := hexA
    obtain ⟨dB, hdB, hdBeq⟩ := hexB
    have hA_eq : B (stoneCechUnit (α := L) (some dA)) = B p := by
      by_contra hne; exact hdAeq hne
    have hB_eq : B (stoneCechUnit (α := L) (some dB)) = B p := by
      by_contra hne; exact hdBeq hne
    have hA_val : B (stoneCechUnit (α := L) (some dA)) = 1 := by
      rw [hB ⟨stoneCechUnit (α := L) (some dA), hunit_mem dA⟩, ContinuousMap.coe_mk, hb_on_D dA]
      dsimp only [sgn]; exact if_pos hdA
    have hB_notA : dB ∉ A := by
      intro hmem
      have hl : (eSum dB).isLeft = true := hmem
      have hr : (eSum dB).isRight = true := hdB
      cases h : eSum dB <;> simp [h] at hl hr
    have hB_val : B (stoneCechUnit (α := L) (some dB)) = -1 := by
      rw [hB ⟨stoneCechUnit (α := L) (some dB), hunit_mem dB⟩, ContinuousMap.coe_mk, hb_on_D dB]
      dsimp only [sgn]; exact if_neg hB_notA
    linarith
  haveI : Nonempty βL := ⟨p⟩
  have hret : ∃ r : C(βL, βL), (∀ t, r t ∈ ({p} : Set βL)) ∧ (∀ t ∈ ({p} : Set βL), r t = t) :=
    ⟨ContinuousMap.const βL p, fun _ => rfl, fun _ ht => ht.symm⟩
  exact ⟨hBD, hFsp, hnoG, hnotCStar,
    (cl03_retraction_criterion hH isClosed_singleton hnotCStar (Or.inl hret)).2⟩

end ZFCWitnesses

end SecondNumericalIndexHilbertFunctionSpaces
