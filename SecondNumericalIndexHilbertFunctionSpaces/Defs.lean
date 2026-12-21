/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Data.Set.Countable
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact

set_option autoImplicit false

/-!
# Core Definitions for `SecondNumericalIndexHilbertFunctionSpaces`

Pure term-mode specification definitions matching `Challenge.lean` identically:
- `IsNormingPair`, `numericalRadius`, `quotientNorm`, `secondNumericalIndex`
- `IsSkewAdjoint`, `c0SeqSubspace`, `Ell2Real`
- `IsCStarEmbedded`, `IsBasicallyDisconnected`, `IsFSpace`, `OnePointLindelofization`
- `EssDisjFamily`, `IsMaxEssDisjFamily`, `IsLocalSkewMultiplier`, `IsLinftySkewMultiplier`
-/

@[expose] public section

namespace SecondNumericalIndexHilbertFunctionSpaces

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

end SecondNumericalIndexHilbertFunctionSpaces
