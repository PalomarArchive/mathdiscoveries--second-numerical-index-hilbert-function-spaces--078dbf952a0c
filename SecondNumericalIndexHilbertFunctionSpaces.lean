/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexHilbertFunctionSpaces.Defs
public import SecondNumericalIndexHilbertFunctionSpaces.Basic
public import SecondNumericalIndexHilbertFunctionSpaces.PlanarCore
public import SecondNumericalIndexHilbertFunctionSpaces.SequenceSpaces
public import SecondNumericalIndexHilbertFunctionSpaces.ContinuousMapLie
public import SecondNumericalIndexHilbertFunctionSpaces.InfiniteDimBreach
public import SecondNumericalIndexHilbertFunctionSpaces.TopologicalDichotomy
public import SecondNumericalIndexHilbertFunctionSpaces.L1Kantorovich
public import SecondNumericalIndexHilbertFunctionSpaces.L1Spaces
public import SecondNumericalIndexHilbertFunctionSpaces.L1Theorem
public import SecondNumericalIndexHilbertFunctionSpaces.MeasuresDual
public import SecondNumericalIndexHilbertFunctionSpaces.LinftySpaces

/-!
# Root Library Barrel for `SecondNumericalIndexHilbertFunctionSpaces`

Re-exports all 12 core modules proving Claims `CL-01` through `CL-07` unconditionally in
pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice,
Quot.sound}` only):
- `Defs`, `Basic`, `PlanarCore`: definitions, core `n'(X)` API, and self-contained sharp constant
  `c = √(243/343) = 9√21/49` via planar and arbitrary-dimension Hilbert row/column inequalities.
- `SequenceSpaces`: `CL-01` (`c₀(Γ, H)`, `ℓ∞(Γ, H)`, `ℓ₁(Γ, H)`, singleton `|Γ| = 1`, finite `K`,
  and `C(βΓ, H)`).
- `ContinuousMapLie`: `CL-06(1)` (`Z(C(K, H))` SOT-continuous skew multipliers), `CL-02(1)`
  (universal upper bound `n'(C(K, H)) ≤ √(243/343)`), and universal lower bound `1/2 ≤ n'(C(K, H))`
  for finite-dimensional `H`.
- `TopologicalDichotomy`: `CL-02(2)` (extremally disconnected `K`), `CL-03(1)` (retraction /
  constant-trace extension criterion and non-isolated `G_δ` corollary), and `CL-03(2)` (ZFC
  witnesses `[0, 1]^κ`, `{0, 1}^κ`, `α(κ)`, `βℕ` contrast, and the basically disconnected `F`-space
  `βL`).
- `LinftySpaces`: `CL-02(3)` and Corollary 4.4(2) (σ-finite `L_∞(μ, H)` and `L_∞(μ, ℂ)_ℝ`).
- `L1Kantorovich`, `L1Spaces`, `L1Theorem`: `CL-04` (arbitrary positive-measure `L₁(μ, H)` for
  finite-dimensional or separable infinite-dimensional `H`, rank-1 case, and `L₁(μ, ℂ)_ℝ`).
- `MeasuresDual`: `CL-05` (existential Bochner `L₁` isometry for `StrongDual ℝ C(K, H)` via a
  disjoint-sum measure witness in the proof, exact dual index `√(243/343)`, and strict dual
  separation `n'(StrongDual ℝ C(K, H)) > n'(C(K, H))` with gap `> 0.3416`).
- `InfiniteDimBreach`: `CL-06(2)` (universal `n'(C(K, H)) ≤ 1/2` for infinite `K`, `dim H = ∞`),
  `CL-07(1)` (strict breach `n'(C(K, H)) ≤ 25/√2762 < 0.4757 < 1/2` at any non-isolated `G_δ`
  point), and `CL-07(2)` (strict positivity `n'(c(ℓ₂)) > 0.2335 > 0`).
-/
