/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Countable
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ExtremallyDisconnected
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Order.Compact

set_option autoImplicit false

/-!
# Palomar Challenge: Second Numerical Index of Hilbert-Valued Function Spaces

Standalone statement-first specification exposing all 32 compared pure-kernel mathematical
theorems covering Claims `CL-01` through `CL-07` (`SecondNumericalIndexHilbertFunctionSpaces`),
matching `Solution.lean` and `comparator.json`.

Every definition is pure term-mode (zero tactic blocks in definitions; `sorry` appears only as
theorem proof placeholders). Generated and checked by AI systems.
-/

@[expose] public section

namespace SecondNumericalIndexHilbertFunctionSpaces

/-! ## Definitions -/

section CoreDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A norm-one vector and norm-one functional attaining their dual pairing. -/
def IsNormingPair (x : X) (f : StrongDual ℝ X) : Prop :=
  ‖x‖ = 1 ∧ ‖f‖ = 1 ∧ f x = 1

/-- Numerical radius of a real bounded linear operator on a normed space. -/
noncomputable def numericalRadius (T : X →L[ℝ] X) : ℝ :=
  sSup {a : ℝ | ∃ (x : X) (f : StrongDual ℝ X), IsNormingPair x f ∧ a = |f (T x)|}

/-- Operator-norm distance to the zero-numerical-radius operators `Z(X)`. -/
noncomputable def quotientNorm (T : X →L[ℝ] X) : ℝ :=
  sInf {a : ℝ | ∃ K : X →L[ℝ] X, numericalRadius K = 0 ∧ a = ‖T - K‖}

/-- The second numerical index `n'(X)`, using the unit sphere of the quotient `L(X) / Z(X)`. -/
noncomputable def secondNumericalIndex (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : ℝ :=
  sInf {a : ℝ | ∃ T : X →L[ℝ] X, quotientNorm T = 1 ∧ a = numericalRadius T}

end CoreDefs

/-- Skew-symmetry of a bounded real-linear operator on an arbitrary real Hilbert space `H`. -/
def IsSkewAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : H →L[ℝ] H) : Prop :=
  ∀ u v : H, inner ℝ u (L v) = -inner ℝ (L u) v

/-- Closed subspace `c₀(Γ, H) ⊆ ℓ∞(Γ, H)` of families vanishing along `Filter.cofinite`. -/
def c0SeqSubspace (Γ : Type*) (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    Submodule ℝ (lp (fun _ : Γ => H) ⊤) where
  carrier := {x | Filter.Tendsto (fun j : Γ => x j) Filter.cofinite (nhds 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := fun {_ _} hx hy =>
    (add_zero (0 : H)) ▸ Filter.Tendsto.add hx hy
  smul_mem' := fun c {_} hx =>
    (smul_zero (A := H) c) ▸ Filter.Tendsto.const_smul hx c

/-- A subset `U ⊆ K` is `C*`-embedded in `K` if every bounded continuous real function on `U`
admits a continuous real extension to all of `K`. -/
def IsCStarEmbedded {K : Type*} [TopologicalSpace K] (U : Set K) : Prop :=
  ∀ b : C(U, ℝ), (∃ M : ℝ, ∀ u : U, |b u| ≤ M) →
    ∃ B : C(K, ℝ), ∀ u : U, B u.1 = b u

/-- A topological space `K` is basically disconnected if the closure of every cozero set
`{t : K | 0 < f t}` (`f ∈ C(K, ℝ)`) is open. -/
def IsBasicallyDisconnected (K : Type*) [TopologicalSpace K] : Prop :=
  ∀ f : C(K, ℝ), IsOpen (closure {t : K | 0 < f t})

/-- Disjoint-cozero-closure predicate on a topological space `K`: any two disjoint cozero sets
`{t : K | 0 < f t}` and `{t : K | 0 < g t}` have disjoint closures. On compact Hausdorff spaces
this coincides with the standard Gillman–Jerison `F`-space condition (on general topological or
completely regular Hausdorff spaces it is the weaker disjoint-cozero-closure / `F'`-space
condition). -/
def IsFSpace (K : Type*) [TopologicalSpace K] : Prop :=
  ∀ f g : C(K, ℝ),
    Disjoint {t : K | 0 < f t} {t : K | 0 < g t} →
    Disjoint (closure {t : K | 0 < f t}) (closure {t : K | 0 < g t})

/-- One-point Lindelöfization `L = D ∪ {∞}` of a discrete set `D`: a subset `U ⊆ Option D`
is open iff `none ∉ U` or `Uᶜ` is countable. -/
def OnePointLindelofization (D : Type*) : Type _ := Option D

instance instTopologicalSpaceOnePointLindelofization (D : Type*) :
    TopologicalSpace (OnePointLindelofization D) where
  IsOpen U := (none : Option D) ∉ U ∨ Uᶜ.Countable
  isOpen_univ := Or.inr ((Set.compl_univ (α := Option D)).symm ▸ Set.countable_empty)
  isOpen_inter s t hs ht :=
    Or.elim hs
      (fun h => Or.inl fun hst => h hst.1)
      (fun hsc => Or.elim ht
        (fun h => Or.inl fun hst => h hst.2)
        (fun htc => Or.inr ((Set.compl_inter s t).symm ▸ hsc.union htc)))
  isOpen_sUnion S hS :=
    Classical.byCases
      (fun hmem : (none : Option D) ∈ ⋃₀ S =>
        Or.inr (Exists.elim hmem fun U hU =>
          Or.elim (hS U hU.1)
            (fun hnot => False.elim (hnot hU.2))
            (fun hcnt =>
              hcnt.mono (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hU.1)))))
      (fun hnot => Or.inl hnot)

/-- Separable real Hilbert sequence space `ℓ₂(ℕ, ℝ)`. -/
abbrev Ell2Real := lp (fun _ : ℕ => ℝ) 2

section MeasureSpecDefs

open scoped MeasureTheory ENNReal NNReal

variable {Ω H : Type*} [MeasurableSpace Ω]

/-- A family `ℱ` of measurable subsets of `Ω` of finite positive `μ`-measure that are pairwise
essentially disjoint (`μ (A ∩ B) = 0` for `A ≠ B`). -/
def EssDisjFamily (μ : MeasureTheory.Measure Ω) (ℱ : Set (Set Ω)) : Prop :=
  (∀ B ∈ ℱ, MeasurableSet B ∧ 0 < μ B ∧ μ B < ∞) ∧
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → μ (A ∩ B) = 0

/-- A maximal pairwise essentially disjoint family of measurable sets of finite positive measure. -/
def IsMaxEssDisjFamily (μ : MeasureTheory.Measure Ω) (ℱ : Set (Set Ω)) : Prop :=
  EssDisjFamily μ ℱ ∧
  ∀ S : Set Ω, MeasurableSet S → μ S < ∞ → (∀ B ∈ ℱ, μ (S ∩ B) = 0) → μ S = 0

/-- Local SOT-measurable skew-adjoint multiplier operator on `L₁(μ, H)` relative to `ℱ`. -/
def IsLocalSkewMultiplier [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : MeasureTheory.Measure Ω) (ℱ : Set (Set Ω))
    (S : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H)) : Prop :=
  ∃ (C : ℝ) (_ : 0 ≤ C) (W : ℱ → Ω → (H →L[ℝ] H)),
    (∀ (B : ℱ) (t : Ω), IsSkewAdjoint (W B t) ∧ ‖W B t‖ ≤ C) ∧
    (∀ (B : ℱ) (u : H), MeasureTheory.AEStronglyMeasurable (fun t => W B t u) (μ.restrict B.1)) ∧
    ∀ (B : ℱ) (hB : MeasurableSet B.1) (f : Ω →₁[μ] H),
      S (MeasureTheory.MemLp.toLp (B.1.indicator f)
          ((MeasureTheory.Lp.memLp f).indicator (hB.nullMeasurableSet (μ := μ)))) =
        MeasureTheory.MemLp.toLp (B.1.indicator (S f))
          ((MeasureTheory.Lp.memLp (S f)).indicator (hB.nullMeasurableSet (μ := μ))) ∧
      (MeasureTheory.MemLp.toLp (B.1.indicator (S f))
          ((MeasureTheory.Lp.memLp (S f)).indicator (hB.nullMeasurableSet (μ := μ))) : Ω → H) =ᵐ[μ]
        B.1.indicator (fun t => W B t (f t))

/-- Bounded strongly measurable `L_∞` skew-adjoint multiplier operator on `L_∞(μ, H)`. -/
def IsLinftySkewMultiplier [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : MeasureTheory.Measure Ω)
    (S : MeasureTheory.Lp H ⊤ μ →L[ℝ] MeasureTheory.Lp H ⊤ μ) : Prop :=
  ∃ (C : ℝ) (_ : 0 ≤ C) (L : Ω → (H →L[ℝ] H)),
    MeasureTheory.StronglyMeasurable L ∧ (∀ t, IsSkewAdjoint (L t) ∧ ‖L t‖ ≤ C) ∧
    ∀ f : MeasureTheory.Lp H ⊤ μ, (S f : Ω → H) =ᵐ[μ] fun t => L t (f t)

end MeasureSpecDefs

/-! ## Compared Theorems (`CL-01` through `CL-07`, 32 declarations) -/

open scoped MeasureTheory ENNReal NNReal

/-! ### Claim `CL-01`: Sequence Spaces, Finite `K`, and `C(βΓ, H)` -/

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
    secondNumericalIndex ↥(c0SeqSubspace Γ H) = Real.sqrt (243 / 343) := by
  sorry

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
  sorry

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
  sorry

theorem cl01_singleton {Γ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Unique Γ] [Nontrivial H] :
    secondNumericalIndex (lp (fun _ : Γ => H) 1) = 1 ∧
    secondNumericalIndex ↥(c0SeqSubspace Γ H) = 1 ∧
    secondNumericalIndex (lp (fun _ : Γ => H) ⊤) = 1 := by
  sorry

theorem cl01_finite_K {K H : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Finite K]
    [Nontrivial K] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H) :
    secondNumericalIndex C(K, H) = Real.sqrt (243 / 343) := by
  sorry

theorem cl01_stoneCech {Γ H : Type*} [TopologicalSpace Γ] [DiscreteTopology Γ] [Nontrivial Γ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H) :
    secondNumericalIndex C(StoneCech Γ, H) = Real.sqrt (243 / 343) := by
  sorry

/-! ### Claim `CL-02`: Universal `C(K, H)` Bounds, Extremally Disconnected `K`, and `L_∞(μ, H)` -/

theorem cl02_universal_upper {K H : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [Nontrivial K] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H) :
    secondNumericalIndex C(K, H) ≤ Real.sqrt (243 / 343) := by
  sorry

theorem continuousMap_secondNumericalIndex_ge_half {K H : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [Nonempty K] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [FiniteDimensional ℝ H] [Nontrivial H] :
    (1 / 2 : ℝ) ≤ secondNumericalIndex C(K, H) := by
  sorry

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
  sorry

theorem cl02_Linfty_sigmaFinite {Ω H : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.SigmaFinite μ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [FiniteDimensional ℝ H]
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H)
    (hLinf : (2 : Cardinal) ≤ Module.rank ℝ (MeasureTheory.Lp ℝ ⊤ μ)) :
    (∃ P : (MeasureTheory.Lp H ⊤ μ →L[ℝ] MeasureTheory.Lp H ⊤ μ) →L[ℝ]
        (MeasureTheory.Lp H ⊤ μ →L[ℝ] MeasureTheory.Lp H ⊤ μ),
      (∀ T, ‖P T‖ ≤ ‖T‖) ∧
      (∀ T, numericalRadius (P T) = 0) ∧
      (∀ S, numericalRadius S = 0 → P S = S) ∧
      (∀ T, ‖T - P T‖ ≤ Real.sqrt (343 / 243) * numericalRadius T)) ∧
    secondNumericalIndex (MeasureTheory.Lp H ⊤ μ) = Real.sqrt (243 / 343) ∧
    (∀ S : MeasureTheory.Lp H ⊤ μ →L[ℝ] MeasureTheory.Lp H ⊤ μ,
      numericalRadius S = 0 ↔ IsLinftySkewMultiplier μ S) := by
  sorry

theorem cl02_complex_Linfty {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.SigmaFinite μ]
    (hLinf : (2 : Cardinal) ≤ Module.rank ℝ (MeasureTheory.Lp ℝ ⊤ μ)) :
    secondNumericalIndex (MeasureTheory.Lp ℂ ⊤ μ) = Real.sqrt (243 / 343) := by
  sorry

/-! ### Claim `CL-03`: Retraction / Extension Criterion and ZFC Witnesses -/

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
  sorry

theorem nonIsolated_gDelta_gives_half {K H : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H]
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H)
    {t₀ : K} (hgdelta : IsGδ ({t₀} : Set K)) (hnotiso : ¬ IsOpen ({t₀} : Set K)) :
    ¬ IsCStarEmbedded ({t₀}ᶜ : Set K) ∧ secondNumericalIndex C(K, H) = 1 / 2 := by
  sorry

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
  sorry

theorem cl03_stoneCech_nat_contrast {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [FiniteDimensional ℝ H] (hH : (2 : Cardinal) ≤ Module.rank ℝ H) :
    (∃ q : C(StoneCech ℕ, OnePoint ℕ), Function.Surjective q) ∧
    secondNumericalIndex C(StoneCech ℕ, H) = Real.sqrt (243 / 343) ∧
    (1 / 2 : ℝ) < Real.sqrt (243 / 343) := by
  sorry

theorem isFSpace_of_isBasicallyDisconnected {X : Type*} [TopologicalSpace X]
    (h : IsBasicallyDisconnected X) : IsFSpace X := by
  sorry

theorem isFSpace_no_nonIsolated_gDelta {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (hF : IsFSpace X) (t₀ : X) (hg : IsGδ ({t₀} : Set X)) : IsOpen ({t₀} : Set X) := by
  sorry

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
  sorry

/-! ### Claim `CL-04`: Arbitrary Positive-Measure Bochner `L₁(μ, H)` and `L₁(μ, ℂ)_ℝ` -/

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
      (∀ S : (Ω →₁[μ] H) →L[ℝ] (Ω →₁[μ] H),
        numericalRadius S = 0 ↔ IsLocalSkewMultiplier μ ℱ S) := by
  sorry

theorem cl04_L1_upper_bound {Ω H : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hL1 : (2 : Cardinal) ≤ Module.rank ℝ (Ω →₁[μ] ℝ))
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H) :
    secondNumericalIndex (Ω →₁[μ] H) ≤ Real.sqrt (243 / 343) := by
  sorry

theorem cl04_L1_rank_one {Ω H : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    (hL1 : Module.rank ℝ (Ω →₁[μ] ℝ) = 1) :
    secondNumericalIndex (Ω →₁[μ] H) = 1 := by
  sorry

theorem cl04_L1_exact_index {Ω H : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (hH : (2 : Cardinal) ≤ Module.rank ℝ H)
    (hL1 : (2 : Cardinal) ≤ Module.rank ℝ (Ω →₁[μ] ℝ)) :
    secondNumericalIndex (Ω →₁[μ] H) = Real.sqrt (243 / 343) := by
  sorry

theorem cl04_complex_L1 {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (hL1 : (2 : Cardinal) ≤ Module.rank ℝ (Ω →₁[μ] ℝ)) :
    secondNumericalIndex (Ω →₁[μ] ℂ) = Real.sqrt (243 / 343) := by
  sorry

/-! ### Claim `CL-05`: Strong Dual Bochner `L₁` Isometry and Strict Dual Separation -/

universe u v

theorem cl05_dual_CKH_isometry {K : Type u} {H : Type v} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [Nontrivial K] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H] (hH : (2 : Cardinal) ≤ Module.rank ℝ H) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω),
      Nonempty (StrongDual ℝ C(K, H) ≃ₗᵢ[ℝ] (Ω →₁[μ] H)) ∧
      (2 : Cardinal) ≤ Module.rank ℝ (Ω →₁[μ] ℝ) := by
  sorry

theorem cl05_dual_CKH_exact_index {K H : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [Nontrivial K] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H] (hH : (2 : Cardinal) ≤ Module.rank ℝ H) :
    secondNumericalIndex (StrongDual ℝ C(K, H)) = Real.sqrt (243 / 343) := by
  sorry

theorem cl05_strict_dual_separation_gDelta {K H : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H] (hH : (2 : Cardinal) ≤ Module.rank ℝ H)
    {t₀ : K} (hgdelta : IsGδ ({t₀} : Set K)) (hnotiso : ¬ IsOpen ({t₀} : Set K)) :
    secondNumericalIndex (StrongDual ℝ C(K, H)) = Real.sqrt (243 / 343) ∧
    secondNumericalIndex C(K, H) = 1 / 2 ∧
    (3416 : ℝ) / 10000 < secondNumericalIndex (StrongDual ℝ C(K, H)) - secondNumericalIndex C(K, H) := by
  sorry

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
  sorry

theorem cl05_unit_interval_complex_separation :
    secondNumericalIndex (StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℂ)) = Real.sqrt (243 / 343) ∧
    secondNumericalIndex C(Set.Icc (0 : ℝ) 1, ℂ) = 1 / 2 ∧
    (3416 : ℝ) / 10000 <
      secondNumericalIndex (StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℂ)) -
        secondNumericalIndex C(Set.Icc (0 : ℝ) 1, ℂ) := by
  sorry

/-! ### Claim `CL-06`: Lie Algebra `Z(C(K, H))` and Infinite-Dimensional `≤ 1/2` Collapse -/

theorem cl06_lie_algebra {K H : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : C(K, H) →L[ℝ] C(K, H)) :
    numericalRadius T = 0 ↔
      ∃ L : K → (H →L[ℝ] H),
        (∃ C : ℝ, ∀ t, ‖L t‖ ≤ C) ∧
        (∀ y : H, Continuous (fun t : K => L t y)) ∧
        (∀ t, IsSkewAdjoint (L t)) ∧
        ∀ (x : C(K, H)) (t : K), T x t = L t (x t) := by
  sorry

theorem cl06_infinite_dim_upper_half {K H : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [Infinite K] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hinf : ¬ FiniteDimensional ℝ H) :
    (∃ T : C(K, H) →L[ℝ] C(K, H),
      numericalRadius T = 1 / 2 ∧ quotientNorm T = 1 ∧ ‖T‖ = 1) ∧
    secondNumericalIndex C(K, H) ≤ 1 / 2 := by
  sorry

/-! ### Claim `CL-07`: Strict Breach `< 1/2` and Strict Positivity of `n'(c(ℓ₂))` -/

theorem cl07_strict_breach {K H : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {t₀ : K} (hni : ¬ IsOpen ({t₀} : Set K)) (hg : IsGδ ({t₀} : Set K))
    (hinf : ¬ FiniteDimensional ℝ H) :
    (∃ T : C(K, H) →L[ℝ] C(K, H),
      numericalRadius T = 1 ∧ Real.sqrt 2762 / 25 ≤ quotientNorm T) ∧
    secondNumericalIndex C(K, H) ≤ 25 / Real.sqrt 2762 ∧
    (25 / Real.sqrt 2762 < (4757 : ℝ) / 10000) ∧
    (25 / Real.sqrt 2762 < 1 / 2) := by
  sorry

theorem cl07_c_l2_positivity :
    1 / (Real.sqrt (343 / 243) + Real.sqrt 2 * (Real.sqrt (343 / 243) + 1)) ≤
      secondNumericalIndex C(OnePoint ℕ, Ell2Real) ∧
    (2335 : ℝ) / 10000 <
      1 / (Real.sqrt (343 / 243) + Real.sqrt 2 * (Real.sqrt (343 / 243) + 1)) := by
  sorry

end SecondNumericalIndexHilbertFunctionSpaces
