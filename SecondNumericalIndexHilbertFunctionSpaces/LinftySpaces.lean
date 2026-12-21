/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexHilbertFunctionSpaces.TopologicalDichotomy
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Theorem Package 3 (Part 2): Exact Second Numerical Index and Lie Algebra of `L_∞(μ, H)` (`CL-02(3)`)

Proves Corollary 3.3 (`CL-02(3)`) and Corollary 4.4(2) unconditionally in pure-kernel Lean 4 for
every σ-finite positive measure space `(Ω, Σ, μ)` with `2 ≤ Module.rank ℝ (Lp ℝ ⊤ μ)` and every
finite-dimensional real Hilbert space `H` with `2 ≤ Module.rank ℝ H`:
- Constructs the commutative unital `C*`-algebra structure on `L_∞(μ, ℂ)` and applies Mathlib's
  `gelfandStarTransform` to obtain an isometric unital real Banach-algebra isomorphism
  `Φ_ℝ : L_∞(μ, ℝ) ≃ C(K_μ, ℝ)` onto its compact Hausdorff Gelfand spectrum `K_μ`.
- Proves `ExtremallyDisconnected K_μ` from Dedekind completeness of `L_∞(μ, ℝ)` (via an equivalent
  finite measure `ν = μ.withDensity w` constructed from `Measure.spanningSets μ`).
- Lifts `Φ_ℝ` coordinatewise to an isometric isomorphism `L_∞(μ, H) ≃ₗᵢ[ℝ] C(K_μ, H)` and invokes
  `cl02_extremally_disconnected` and `cl06_lie_algebra` to obtain:
  1. Contractive projection `P : L(L_∞(μ, H)) → Z(L_∞(μ, H))` with `‖T - P T‖ ≤ √(343/243) * v(T)`,
  2. Exact index `n'(L_∞(μ, H)) = √(243/343)`,
  3. Exact Lie algebra `Z(L_∞(μ, H)) = {M_L : L ∈ L_∞(μ, L_skew(H))}`,
  4. Complex specialization `n'(L_∞(μ, ℂ)_ℝ) = √(243/343)`.
-/

@[expose] public section

open scoped MeasureTheory ENNReal NNReal

namespace SecondNumericalIndexHilbertFunctionSpaces

section LinftyHelpers

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem lpTop_ae_norm_le (f : MeasureTheory.Lp E ⊤ μ) : ∀ᵐ t ∂μ, ‖f t‖ ≤ ‖f‖ := by
  have h1 : ∀ᵐ t ∂μ, ‖f t‖ₑ ≤ MeasureTheory.eLpNormEssSup f μ := MeasureTheory.ae_le_eLpNormEssSup
  have hfin : MeasureTheory.eLpNormEssSup f μ ≠ ∞ := by
    have hlt := (MeasureTheory.Lp.memLp f).eLpNorm_lt_top
    rw [MeasureTheory.eLpNorm_exponent_top (MeasureTheory.Lp.aestronglyMeasurable f)] at hlt
    exact hlt.ne
  have hnorm : ‖f‖ = (MeasureTheory.eLpNormEssSup f μ).toReal := by
    rw [MeasureTheory.Lp.norm_def, MeasureTheory.eLpNorm_exponent_top (MeasureTheory.Lp.aestronglyMeasurable f)]
  filter_upwards [h1] with t ht
  rw [hnorm]
  have htoR := ENNReal.toReal_mono hfin ht
  rwa [← ofReal_norm_eq_enorm, ENNReal.toReal_ofReal (norm_nonneg _)] at htoR

theorem lpTop_norm_le_of_ae {f : MeasureTheory.Lp E ⊤ μ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ t ∂μ, ‖f t‖ ≤ C) : ‖f‖ ≤ C := by
  rw [MeasureTheory.Lp.norm_def, MeasureTheory.eLpNorm_exponent_top (MeasureTheory.Lp.aestronglyMeasurable f)]
  have h1 : MeasureTheory.eLpNormEssSup f μ ≤ ENNReal.ofReal C :=
    MeasureTheory.eLpNormEssSup_le_of_ae_bound h
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_ofReal hC] at h2

end LinftyHelpers

/-! ### Private `CommCStarAlgebra` Wrapper for `L_∞(μ, ℂ)` -/

section LInfCStar

variable {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}

private structure LInfC (μ : MeasureTheory.Measure Ω) where
  val : MeasureTheory.Lp ℂ ⊤ μ

namespace LInfC

private theorem ext {f g : LInfC μ} (h : f.val = g.val) : f = g := by
  cases f; cases g; congr

private noncomputable instance : NormedAddCommGroup (LInfC μ) where
  add f g := ⟨f.val + g.val⟩
  zero := ⟨0⟩
  neg f := ⟨-f.val⟩
  sub f g := ⟨f.val - g.val⟩
  nsmul n f := ⟨n • f.val⟩
  zsmul n f := ⟨n • f.val⟩
  add_assoc a b c := ext (add_assoc _ _ _)
  zero_add a := ext (zero_add _)
  add_zero a := ext (add_zero _)
  nsmul_zero a := ext (zero_smul _ _)
  nsmul_succ n a := ext (succ_nsmul _ _)
  zsmul_zero' a := ext (zero_smul _ _)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel a := ext (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _)
  norm f := ‖f.val‖
  dist f g := dist f.val g.val
  dist_self f := dist_self f.val
  dist_comm f g := dist_comm f.val g.val
  dist_triangle f g h := dist_triangle f.val g.val h.val
  edist f g := edist f.val g.val
  edist_dist f g := edist_dist f.val g.val
  eq_of_dist_eq_zero h := ext (eq_of_dist_eq_zero h)
  dist_eq f g := dist_eq_norm_neg_add f.val g.val

private theorem norm_def (f : LInfC μ) : ‖f‖ = ‖f.val‖ := rfl

private theorem mul_memLp (f g : MeasureTheory.Lp ℂ ⊤ μ) :
    MeasureTheory.MemLp (fun t => f t * g t) ⊤ μ := by
  refine MeasureTheory.memLp_top_of_bound
    ((MeasureTheory.Lp.aestronglyMeasurable f).mul (MeasureTheory.Lp.aestronglyMeasurable g))
    (‖f‖ * ‖g‖) ?_
  filter_upwards [lpTop_ae_norm_le f, lpTop_ae_norm_le g] with t hf hg
  rw [norm_mul]
  exact mul_le_mul hf hg (norm_nonneg _) (norm_nonneg f)

private theorem star_memLp (f : MeasureTheory.Lp ℂ ⊤ μ) :
    MeasureTheory.MemLp (fun t => star (f t)) ⊤ μ := by
  refine MeasureTheory.memLp_top_of_bound
    (Complex.continuous_conj.comp_aestronglyMeasurable (MeasureTheory.Lp.aestronglyMeasurable f))
    ‖f‖ ?_
  filter_upwards [lpTop_ae_norm_le f] with t hf
  simpa using hf

private noncomputable def mulVal (f g : LInfC μ) : LInfC μ :=
  ⟨(mul_memLp f.val g.val).toLp (fun t => f.val t * g.val t)⟩

private theorem mulVal_coeFn (f g : LInfC μ) :
    ((mulVal f g).val : Ω → ℂ) =ᵐ[μ] fun t => f.val t * g.val t :=
  MeasureTheory.MemLp.coeFn_toLp (mul_memLp f.val g.val)

private noncomputable def oneVal : LInfC μ :=
  ⟨(MeasureTheory.memLp_top_const (1 : ℂ)).toLp (fun _ => (1 : ℂ))⟩

private theorem oneVal_coeFn : (oneVal (μ := μ).val : Ω → ℂ) =ᵐ[μ] fun _ => (1 : ℂ) :=
  MeasureTheory.MemLp.coeFn_toLp (MeasureTheory.memLp_top_const (1 : ℂ))

private noncomputable def starVal (f : LInfC μ) : LInfC μ :=
  ⟨(star_memLp f.val).toLp (fun t => star (f.val t))⟩

private theorem starVal_coeFn (f : LInfC μ) :
    ((starVal f).val : Ω → ℂ) =ᵐ[μ] fun t => star (f.val t) :=
  MeasureTheory.MemLp.coeFn_toLp (star_memLp f.val)

private noncomputable instance : NormedCommRing (LInfC μ) where
  mul := mulVal
  one := oneVal
  dist_eq := dist_eq_norm_neg_add
  mul_assoc a b c := ext <| MeasureTheory.Lp.ext <| by
    filter_upwards [mulVal_coeFn (mulVal a b) c, mulVal_coeFn a b, mulVal_coeFn a (mulVal b c), mulVal_coeFn b c] with t h1 h2 h3 h4
    change ((mulVal (mulVal a b) c).val : Ω → ℂ) t = ((mulVal a (mulVal b c)).val : Ω → ℂ) t
    rw [h1, h2, h3, h4, mul_assoc]
  one_mul a := ext <| MeasureTheory.Lp.ext <| by
    filter_upwards [mulVal_coeFn oneVal a, oneVal_coeFn] with t h1 h2
    change ((mulVal oneVal a).val : Ω → ℂ) t = (a.val : Ω → ℂ) t
    rw [h1, h2, one_mul]
  mul_one a := ext <| MeasureTheory.Lp.ext <| by
    filter_upwards [mulVal_coeFn a oneVal, oneVal_coeFn] with t h1 h2
    change ((mulVal a oneVal).val : Ω → ℂ) t = (a.val : Ω → ℂ) t
    rw [h1, h2, mul_one]
  left_distrib a b c := ext <| MeasureTheory.Lp.ext <| by
    filter_upwards [mulVal_coeFn a (b + c), MeasureTheory.Lp.coeFn_add b.val c.val,
      MeasureTheory.Lp.coeFn_add (mulVal a b).val (mulVal a c).val, mulVal_coeFn a b, mulVal_coeFn a c] with t h1 h2 h3 h4 h5
    change ((mulVal a (b + c)).val : Ω → ℂ) t =
      (((mulVal a b).val + (mulVal a c).val : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t
    rw [h1]
    change (a.val : Ω → ℂ) t * ((b.val + c.val : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t =
      (((mulVal a b).val + (mulVal a c).val : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t
    rw [h2, Pi.add_apply, h3, Pi.add_apply, h4, h5, mul_add]
  right_distrib a b c := ext <| MeasureTheory.Lp.ext <| by
    filter_upwards [mulVal_coeFn (a + b) c, MeasureTheory.Lp.coeFn_add a.val b.val,
      MeasureTheory.Lp.coeFn_add (mulVal a c).val (mulVal b c).val, mulVal_coeFn a c, mulVal_coeFn b c] with t h1 h2 h3 h4 h5
    change ((mulVal (a + b) c).val : Ω → ℂ) t =
      (((mulVal a c).val + (mulVal b c).val : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t
    rw [h1]
    change ((a.val + b.val : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t * (c.val : Ω → ℂ) t =
      (((mulVal a c).val + (mulVal b c).val : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t
    rw [h2, Pi.add_apply, h3, Pi.add_apply, h4, h5, add_mul]
  zero_mul a := ext <| MeasureTheory.Lp.ext <| by
    filter_upwards [mulVal_coeFn 0 a, MeasureTheory.Lp.coeFn_zero ℂ ⊤ μ] with t h1 h2
    change ((mulVal 0 a).val : Ω → ℂ) t = ((0 : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t
    rw [h1]
    change ((0 : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t * (a.val : Ω → ℂ) t =
      ((0 : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t
    rw [h2, Pi.zero_apply, zero_mul]
  mul_zero a := ext <| MeasureTheory.Lp.ext <| by
    filter_upwards [mulVal_coeFn a 0, MeasureTheory.Lp.coeFn_zero ℂ ⊤ μ] with t h1 h2
    change ((mulVal a 0).val : Ω → ℂ) t = ((0 : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t
    rw [h1]
    change (a.val : Ω → ℂ) t * ((0 : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t =
      ((0 : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t
    rw [h2, Pi.zero_apply, mul_zero]
  mul_comm a b := ext <| MeasureTheory.Lp.ext <| by
    filter_upwards [mulVal_coeFn a b, mulVal_coeFn b a] with t h1 h2
    change ((mulVal a b).val : Ω → ℂ) t = ((mulVal b a).val : Ω → ℂ) t
    rw [h1, h2, mul_comm]
  norm_mul_le a b := by
    change ‖(mulVal a b).val‖ ≤ ‖a.val‖ * ‖b.val‖
    refine lpTop_norm_le_of_ae (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
    filter_upwards [mulVal_coeFn a b, lpTop_ae_norm_le a.val, lpTop_ae_norm_le b.val] with t h1 ha hb
    rw [h1, norm_mul]
    exact mul_le_mul ha hb (norm_nonneg _) (norm_nonneg a.val)

private noncomputable instance : StarRing (LInfC μ) where
  star := starVal
  star_involutive a := ext <| MeasureTheory.Lp.ext <| by
    filter_upwards [starVal_coeFn (starVal a), starVal_coeFn a] with t h1 h2
    rw [h1, h2, star_star]
  star_mul a b := ext <| MeasureTheory.Lp.ext <| by
    filter_upwards [starVal_coeFn (mulVal a b), mulVal_coeFn a b, mulVal_coeFn (starVal b) (starVal a),
      starVal_coeFn a, starVal_coeFn b] with t h1 h2 h3 h4 h5
    change ((starVal (mulVal a b)).val : Ω → ℂ) t = ((mulVal (starVal b) (starVal a)).val : Ω → ℂ) t
    rw [h1, h2, h3, h4, h5, star_mul]
  star_add a b := ext <| MeasureTheory.Lp.ext <| by
    filter_upwards [starVal_coeFn (a + b), MeasureTheory.Lp.coeFn_add a.val b.val,
      MeasureTheory.Lp.coeFn_add (starVal a).val (starVal b).val, starVal_coeFn a, starVal_coeFn b] with t h1 h2 h3 h4 h5
    change ((starVal (a + b)).val : Ω → ℂ) t =
      (((starVal a).val + (starVal b).val : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t
    rw [h1]
    change star (((a.val + b.val : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t) =
      (((starVal a).val + (starVal b).val : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t
    rw [h2, Pi.add_apply, h3, Pi.add_apply, h4, h5, star_add]

private noncomputable instance : NormedSpace ℂ (LInfC μ) where
  smul c f := ⟨c • f.val⟩
  one_smul f := ext (one_smul _ _)
  mul_smul c₁ c₂ f := ext (mul_smul _ _ _)
  smul_zero c := ext (smul_zero _)
  smul_add c f g := ext (smul_add _ _ _)
  add_smul c₁ c₂ f := ext (add_smul _ _ _)
  zero_smul f := ext (zero_smul _ _)
  norm_smul_le c f := by change ‖c • f.val‖ ≤ ‖c‖ * ‖f.val‖; exact norm_smul_le c f.val

private noncomputable instance : NormedAlgebra ℂ (LInfC μ) where
  algebraMap :=
    { toFun := fun c => ⟨(MeasureTheory.memLp_top_const c).toLp (fun _ => c)⟩
      map_one' := rfl
      map_mul' := fun c₁ c₂ => ext <| MeasureTheory.Lp.ext <| by
        filter_upwards [MeasureTheory.MemLp.coeFn_toLp (MeasureTheory.memLp_top_const (c₁ * c₂)),
          mulVal_coeFn ⟨(MeasureTheory.memLp_top_const c₁).toLp (fun _ => c₁)⟩
            ⟨(MeasureTheory.memLp_top_const c₂).toLp (fun _ => c₂)⟩,
          MeasureTheory.MemLp.coeFn_toLp (MeasureTheory.memLp_top_const c₁),
          MeasureTheory.MemLp.coeFn_toLp (MeasureTheory.memLp_top_const c₂)] with t h1 h2 h3 h4
        change (((MeasureTheory.memLp_top_const (c₁ * c₂)).toLp (fun _ => c₁ * c₂) : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t =
          ((mulVal ⟨(MeasureTheory.memLp_top_const c₁).toLp (fun _ => c₁)⟩
            ⟨(MeasureTheory.memLp_top_const c₂).toLp (fun _ => c₂)⟩).val : Ω → ℂ) t
        rw [h1, h2, h3, h4]
      map_zero' := ext <| MeasureTheory.Lp.ext <| by
        filter_upwards [MeasureTheory.MemLp.coeFn_toLp (MeasureTheory.memLp_top_const (0 : ℂ)),
          MeasureTheory.Lp.coeFn_zero ℂ ⊤ μ] with t h1 h2
        change (((MeasureTheory.memLp_top_const (0 : ℂ)).toLp (fun _ => (0 : ℂ)) : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t =
          ((0 : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t
        rw [h1, h2]; rfl
      map_add' := fun c₁ c₂ => ext <| MeasureTheory.Lp.ext <| by
        filter_upwards [MeasureTheory.MemLp.coeFn_toLp (MeasureTheory.memLp_top_const (c₁ + c₂)),
          MeasureTheory.Lp.coeFn_add ((MeasureTheory.memLp_top_const c₁).toLp (fun _ => c₁))
            ((MeasureTheory.memLp_top_const c₂).toLp (fun _ => c₂)),
          MeasureTheory.MemLp.coeFn_toLp (MeasureTheory.memLp_top_const c₁),
          MeasureTheory.MemLp.coeFn_toLp (MeasureTheory.memLp_top_const c₂)] with t h1 h2 h3 h4
        change (((MeasureTheory.memLp_top_const (c₁ + c₂)).toLp (fun _ => c₁ + c₂) : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t =
          ((((MeasureTheory.memLp_top_const c₁).toLp (fun _ => c₁) +
            (MeasureTheory.memLp_top_const c₂).toLp (fun _ => c₂)) : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t
        rw [h1, h2, Pi.add_apply, h3, h4] }
  commutes' _ _ := mul_comm _ _
  smul_def' c f := ext <| MeasureTheory.Lp.ext <| by
    filter_upwards [MeasureTheory.Lp.coeFn_smul c f.val,
      mulVal_coeFn ⟨(MeasureTheory.memLp_top_const c).toLp (fun _ => c)⟩ f,
      MeasureTheory.MemLp.coeFn_toLp (MeasureTheory.memLp_top_const c)] with t h1 h2 h3
    change ((c • f.val : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t =
      ((mulVal ⟨(MeasureTheory.memLp_top_const c).toLp (fun _ => c)⟩ f).val : Ω → ℂ) t
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]
  norm_smul_le c f := by change ‖c • f.val‖ ≤ ‖c‖ * ‖f.val‖; exact norm_smul_le c f.val

private noncomputable instance : StarModule ℂ (LInfC μ) where
  star_smul c f := ext <| MeasureTheory.Lp.ext <| by
    filter_upwards [starVal_coeFn (c • f), MeasureTheory.Lp.coeFn_smul c f.val,
      MeasureTheory.Lp.coeFn_smul (star c) (starVal f).val, starVal_coeFn f] with t h1 h2 h3 h4
    change ((starVal (c • f)).val : Ω → ℂ) t =
      ((star c • (starVal f).val : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t
    rw [h1]
    change star (((c • f.val : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t) =
      ((star c • (starVal f).val : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t
    rw [h2, Pi.smul_apply, h3, Pi.smul_apply, h4, star_smul]

private instance : CompleteSpace (LInfC μ) := by
  let e : LInfC μ ≃ᵢ MeasureTheory.Lp ℂ ⊤ μ :=
    { toFun := LInfC.val
      invFun := LInfC.mk
      left_inv := fun ⟨_⟩ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := fun _ _ => rfl }
  exact e.completeSpace_iff.mpr inferInstance

private instance : CStarRing (LInfC μ) where
  norm_mul_self_le a := by
    -- Need `‖a‖ * ‖a‖ ≤ ‖star a * a‖`.
    have hae : ∀ᵐ t ∂μ, ‖a.val t‖ ≤ Real.sqrt ‖(star a * a).val‖ := by
      filter_upwards [lpTop_ae_norm_le (star a * a).val, mulVal_coeFn (starVal a) a, starVal_coeFn a] with t hle hm hs
      have hsq : ‖a.val t‖ ^ 2 = ‖(star a * a).val t‖ := by
        change ‖a.val t‖ ^ 2 = ‖((mulVal (starVal a) a).val : Ω → ℂ) t‖
        rw [hm, hs, norm_mul, norm_star, sq]
      calc ‖a.val t‖ = Real.sqrt (‖a.val t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ = Real.sqrt ‖(star a * a).val t‖ := by rw [hsq]
        _ ≤ Real.sqrt ‖(star a * a).val‖ := Real.sqrt_le_sqrt hle
    have hle := lpTop_norm_le_of_ae (Real.sqrt_nonneg _) hae
    have hsq := pow_le_pow_left₀ (norm_nonneg a.val) hle 2
    rw [Real.sq_sqrt (norm_nonneg _), sq] at hsq
    exact hsq

private noncomputable instance : CommCStarAlgebra (LInfC μ) where

end LInfC

end LInfCStar

/-! ### Private Real Gelfand Isomorphism `L_∞(μ, ℝ) ≃ₗᵢ[ℝ] C(K_μ, ℝ)` -/

section LInfRealGelfand

variable {Ω : Type*} [MeasurableSpace Ω]

private abbrev LInfSpec (μ : MeasureTheory.Measure Ω) :=
  WeakDual.characterSpace ℂ (LInfC μ)

private theorem lpTop_mulR_memLp {μ : MeasureTheory.Measure Ω}
    (f g : MeasureTheory.Lp ℝ ⊤ μ) :
    MeasureTheory.MemLp (fun t => f t * g t) ⊤ μ := by
  refine MeasureTheory.memLp_top_of_bound
    ((MeasureTheory.Lp.aestronglyMeasurable f).mul (MeasureTheory.Lp.aestronglyMeasurable g))
    (‖f‖ * ‖g‖) ?_
  filter_upwards [lpTop_ae_norm_le f, lpTop_ae_norm_le g] with t hf hg
  rw [norm_mul]
  exact mul_le_mul hf hg (norm_nonneg _) (norm_nonneg f)

private noncomputable def lpTopMulR {μ : MeasureTheory.Measure Ω}
    (f g : MeasureTheory.Lp ℝ ⊤ μ) : MeasureTheory.Lp ℝ ⊤ μ :=
  (lpTop_mulR_memLp f g).toLp (fun t => f t * g t)

private theorem lpTopMulR_coeFn {μ : MeasureTheory.Measure Ω}
    (f g : MeasureTheory.Lp ℝ ⊤ μ) :
    (lpTopMulR f g : Ω → ℝ) =ᵐ[μ] fun t => f t * g t :=
  MeasureTheory.MemLp.coeFn_toLp (lpTop_mulR_memLp f g)

private theorem lpTop_sum_coeFn {ι : Type*} {μ : MeasureTheory.Measure Ω}
    (s : Finset ι) (F : ι → MeasureTheory.Lp ℝ ⊤ μ) :
    (⇑(∑ i ∈ s, F i) : Ω → ℝ) =ᵐ[μ] fun t => ∑ i ∈ s, F i t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ ⊤ μ] with t ht
    simpa using ht
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [MeasureTheory.Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with t hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]

private theorem lInfC_nontrivial_of_rank_ge_two {μ : MeasureTheory.Measure Ω}
    (hLinf : (2 : Cardinal) ≤ Module.rank ℝ (MeasureTheory.Lp ℝ ⊤ μ)) :
    Nontrivial (LInfC μ) := by
  have hntR : Nontrivial (MeasureTheory.Lp ℝ ⊤ μ) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h0 : Module.rank ℝ (MeasureTheory.Lp ℝ ⊤ μ) = 0 := rank_subsingleton' ℝ _
    rw [h0] at hLinf
    exact not_lt_of_ge hLinf (by norm_num)
  obtain ⟨f, hf⟩ := exists_ne (0 : MeasureTheory.Lp ℝ ⊤ μ)
  let fc : LInfC μ := ⟨Complex.ofRealCLM.compLpL ⊤ μ f⟩
  refine ⟨⟨fc, 0, fun h => hf ?_⟩⟩
  have hval : (Complex.ofRealCLM.compLpL ⊤ μ f : MeasureTheory.Lp ℂ ⊤ μ) = 0 :=
    congrArg LInfC.val h
  rw [MeasureTheory.Lp.ext_iff]
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL f,
    show (Complex.ofRealCLM.compLpL ⊤ μ f : Ω → ℂ) =ᵐ[μ] 0 from
      hval ▸ MeasureTheory.Lp.coeFn_zero ℂ ⊤ μ,
    MeasureTheory.Lp.coeFn_zero ℝ ⊤ μ] with t h1 h2 h3
  rw [h3, Pi.zero_apply]
  have hc0 : (f t : ℂ) = 0 := by simpa [h1] using h2
  exact Complex.ofReal_eq_zero.mp hc0

private noncomputable def embRealToLInfC {μ : MeasureTheory.Measure Ω}
    (f : MeasureTheory.Lp ℝ ⊤ μ) : LInfC μ :=
  ⟨Complex.ofRealCLM.compLpL ⊤ μ f⟩

private theorem embRealToLInfC_coeFn {μ : MeasureTheory.Measure Ω}
    (f : MeasureTheory.Lp ℝ ⊤ μ) :
    ((embRealToLInfC f).val : Ω → ℂ) =ᵐ[μ] fun t => (f t : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f

private theorem embRealToLInfC_star {μ : MeasureTheory.Measure Ω}
    (f : MeasureTheory.Lp ℝ ⊤ μ) :
    star (embRealToLInfC f) = embRealToLInfC f :=
  LInfC.ext <| MeasureTheory.Lp.ext <| by
    filter_upwards [LInfC.starVal_coeFn (embRealToLInfC f), embRealToLInfC_coeFn f] with t h1 h2
    change ((LInfC.starVal (embRealToLInfC f)).val : Ω → ℂ) t = ((embRealToLInfC f).val : Ω → ℂ) t
    rw [h1, h2, Complex.star_def, Complex.conj_ofReal]

private theorem embRealToLInfC_norm {μ : MeasureTheory.Measure Ω}
    (f : MeasureTheory.Lp ℝ ⊤ μ) :
    ‖embRealToLInfC f‖ = ‖f‖ := by
  change ‖Complex.ofRealCLM.compLpL ⊤ μ f‖ = ‖f‖
  refine le_antisymm ?_ ?_
  · refine lpTop_norm_le_of_ae (norm_nonneg f) ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL f, lpTop_ae_norm_le f] with t h1 h2
    rw [h1, Complex.ofRealCLM_apply, Complex.norm_real]
    exact h2
  · refine lpTop_norm_le_of_ae (norm_nonneg _) ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL f,
      lpTop_ae_norm_le (Complex.ofRealCLM.compLpL ⊤ μ f)] with t h1 h2
    rw [h1, Complex.ofRealCLM_apply, Complex.norm_real] at h2
    exact h2

private noncomputable def gelfandRealFun (μ : MeasureTheory.Measure Ω)
    (f : MeasureTheory.Lp ℝ ⊤ μ) : C(LInfSpec μ, ℝ) :=
  ⟨fun k => (gelfandStarTransform (LInfC μ) (embRealToLInfC f) k).re,
    Complex.continuous_re.comp (gelfandStarTransform (LInfC μ) (embRealToLInfC f)).continuous⟩

private theorem gelfandStarTransform_embReal (μ : MeasureTheory.Measure Ω)
    (f : MeasureTheory.Lp ℝ ⊤ μ) (k : LInfSpec μ) :
    gelfandStarTransform (LInfC μ) (embRealToLInfC f) k = (gelfandRealFun μ f k : ℂ) := by
  have hst : star (gelfandStarTransform (LInfC μ) (embRealToLInfC f)) =
      gelfandStarTransform (LInfC μ) (embRealToLInfC f) := by
    rw [← map_star, embRealToLInfC_star f]
  have hpt : star (gelfandStarTransform (LInfC μ) (embRealToLInfC f) k) =
      gelfandStarTransform (LInfC μ) (embRealToLInfC f) k :=
    congrArg (fun g : C(LInfSpec μ, ℂ) => g k) hst
  exact Complex.ext rfl (by
    have him := congrArg Complex.im hpt
    simp [Complex.star_def] at him
    have him0 : (k (embRealToLInfC f)).im = 0 := by linarith
    exact him0)

private theorem gelfandRealFun_norm (μ : MeasureTheory.Measure Ω)
    (f : MeasureTheory.Lp ℝ ⊤ μ) :
    ‖gelfandRealFun μ f‖ = ‖f‖ := by
  have hΓ_norm : ‖gelfandStarTransform (LInfC μ) (embRealToLInfC f)‖ = ‖embRealToLInfC f‖ := by
    have h0 := (gelfandTransform_isometry (LInfC μ)).dist_eq (embRealToLInfC f) 0
    rw [map_zero, dist_zero_right, dist_zero_right] at h0
    exact h0
  rw [← embRealToLInfC_norm f, ← hΓ_norm]
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro k
    have h1 := ContinuousMap.norm_coe_le_norm (gelfandStarTransform (LInfC μ) (embRealToLInfC f)) k
    rwa [gelfandStarTransform_embReal μ f k, Complex.norm_real] at h1
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro k
    rw [gelfandStarTransform_embReal μ f k, Complex.norm_real]
    exact ContinuousMap.norm_coe_le_norm (gelfandRealFun μ f) k

private theorem gelfandRealFun_add (μ : MeasureTheory.Measure Ω)
    (f g : MeasureTheory.Lp ℝ ⊤ μ) :
    gelfandRealFun μ (f + g) = gelfandRealFun μ f + gelfandRealFun μ g := by
  ext k
  change (gelfandStarTransform (LInfC μ) (embRealToLInfC (f + g)) k).re =
    (gelfandStarTransform (LInfC μ) (embRealToLInfC f) k).re +
      (gelfandStarTransform (LInfC μ) (embRealToLInfC g) k).re
  have hadd : embRealToLInfC (f + g) = embRealToLInfC f + embRealToLInfC g :=
    LInfC.ext (map_add (Complex.ofRealCLM.compLpL ⊤ μ) f g)
  rw [hadd, map_add]; rfl

private theorem gelfandRealFun_smul (μ : MeasureTheory.Measure Ω)
    (r : ℝ) (f : MeasureTheory.Lp ℝ ⊤ μ) :
    gelfandRealFun μ (r • f) = r • gelfandRealFun μ f := by
  ext k
  change (gelfandStarTransform (LInfC μ) (embRealToLInfC (r • f)) k).re =
    r * (gelfandStarTransform (LInfC μ) (embRealToLInfC f) k).re
  have hsm : embRealToLInfC (r • f) = (r : ℂ) • embRealToLInfC f :=
    LInfC.ext <| MeasureTheory.Lp.ext <| by
      filter_upwards [embRealToLInfC_coeFn (r • f), MeasureTheory.Lp.coeFn_smul r f,
        MeasureTheory.Lp.coeFn_smul (r : ℂ) (embRealToLInfC f).val,
        embRealToLInfC_coeFn f] with t h1 h2 h3 h4
      change ((embRealToLInfC (r • f)).val : Ω → ℂ) t =
        (((r : ℂ) • (embRealToLInfC f).val : MeasureTheory.Lp ℂ ⊤ μ) : Ω → ℂ) t
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
        h3, Pi.smul_apply, smul_eq_mul, h4]
  rw [hsm, map_smul]; simp

private theorem gelfandRealFun_mul (μ : MeasureTheory.Measure Ω)
    (f g : MeasureTheory.Lp ℝ ⊤ μ) :
    gelfandRealFun μ (lpTopMulR f g) = gelfandRealFun μ f * gelfandRealFun μ g := by
  ext k
  have hemb_mul : embRealToLInfC (lpTopMulR f g) = embRealToLInfC f * embRealToLInfC g :=
    LInfC.ext <| MeasureTheory.Lp.ext <| by
      filter_upwards [embRealToLInfC_coeFn (lpTopMulR f g), lpTopMulR_coeFn f g,
        LInfC.mulVal_coeFn (embRealToLInfC f) (embRealToLInfC g),
        embRealToLInfC_coeFn f, embRealToLInfC_coeFn g] with t h1 h2 h3 h4 h5
      change ((embRealToLInfC (lpTopMulR f g)).val : Ω → ℂ) t =
        ((LInfC.mulVal (embRealToLInfC f) (embRealToLInfC g)).val : Ω → ℂ) t
      rw [h1, h2, Complex.ofReal_mul, h3, h4, h5]
  have h1 : gelfandStarTransform (LInfC μ) (embRealToLInfC (lpTopMulR f g)) k =
      gelfandStarTransform (LInfC μ) (embRealToLInfC f) k *
        gelfandStarTransform (LInfC μ) (embRealToLInfC g) k := by
    rw [hemb_mul, map_mul]; rfl
  rw [gelfandStarTransform_embReal μ (lpTopMulR f g) k,
    gelfandStarTransform_embReal μ f k,
    gelfandStarTransform_embReal μ g k, ← Complex.ofReal_mul] at h1
  exact Complex.ofReal_injective h1

private theorem gelfandRealFun_surjective (μ : MeasureTheory.Measure Ω) :
    Function.Surjective (gelfandRealFun μ) := by
  intro F
  let Γ : LInfC μ ≃⋆ₐ[ℂ] C(LInfSpec μ, ℂ) := gelfandStarTransform (LInfC μ)
  let Fc : C(LInfSpec μ, ℂ) := ⟨fun k => (F k : ℂ), Complex.continuous_ofReal.comp F.continuous⟩
  let a : LInfC μ := Γ.symm Fc
  have ha_star : star a = a := by
    have hΓst : Γ (star a) = Γ a := by
      rw [map_star]
      change star (Γ (Γ.symm Fc)) = Γ (Γ.symm Fc)
      rw [Γ.apply_symm_apply]
      ext k
      change star (F k : ℂ) = (F k : ℂ)
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [← Γ.symm_apply_apply (star a), hΓst, Γ.symm_apply_apply]
  let fR : MeasureTheory.Lp ℝ ⊤ μ := Complex.reCLM.compLpL ⊤ μ a.val
  have hemb_fR : embRealToLInfC fR = a := LInfC.ext <| MeasureTheory.Lp.ext <| by
    have ha_im0 : ∀ᵐ t ∂μ, (a.val t).im = 0 := by
      have h1 : (LInfC.starVal a).val = a.val := congrArg LInfC.val ha_star
      filter_upwards [LInfC.starVal_coeFn a,
        show ((LInfC.starVal a).val : Ω → ℂ) =ᵐ[μ] a.val from by rw [h1]] with t hst heq
      have him := congrArg Complex.im (hst.symm.trans heq)
      simp [Complex.star_def] at him; linarith
    filter_upwards [embRealToLInfC_coeFn fR, Complex.reCLM.coeFn_compLpL a.val, ha_im0] with t h1 h2 h3
    rw [h1, h2]; exact Complex.ext rfl (by simp [h3])
  refine ⟨fR, ?_⟩
  ext k
  change (Γ (embRealToLInfC fR) k).re = F k
  rw [hemb_fR]
  dsimp only [a]
  rw [Γ.apply_symm_apply]; rfl

private noncomputable def gelfandRealEquiv (μ : MeasureTheory.Measure Ω) :
    MeasureTheory.Lp ℝ ⊤ μ ≃ₗᵢ[ℝ] C(LInfSpec μ, ℝ) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        { toFun := gelfandRealFun μ
          map_add' := gelfandRealFun_add μ
          map_smul' := gelfandRealFun_smul μ }
      norm_map' := gelfandRealFun_norm μ }
    (gelfandRealFun_surjective μ)

private theorem gelfandRealEquiv_mul (μ : MeasureTheory.Measure Ω)
    (f g : MeasureTheory.Lp ℝ ⊤ μ) :
    gelfandRealEquiv μ (lpTopMulR f g) = gelfandRealEquiv μ f * gelfandRealEquiv μ g :=
  gelfandRealFun_mul μ f g

private theorem gelfandRealEquiv_nonneg_iff (μ : MeasureTheory.Measure Ω)
    (f : MeasureTheory.Lp ℝ ⊤ μ) :
    (∀ᵐ t ∂μ, 0 ≤ f t) ↔ ∀ k : LInfSpec μ, 0 ≤ gelfandRealEquiv μ f k := by
  constructor
  · intro hf k
    let gfun : Ω → ℝ := fun t => Real.sqrt (f t)
    have hg_mem : MeasureTheory.MemLp gfun ⊤ μ := by
      refine MeasureTheory.memLp_top_of_bound
        (Real.continuous_sqrt.comp_aestronglyMeasurable (MeasureTheory.Lp.aestronglyMeasurable f))
        (Real.sqrt ‖f‖) ?_
      filter_upwards [lpTop_ae_norm_le f] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hft : f t ≤ ‖f‖ := by
        rw [Real.norm_eq_abs] at ht
        linarith [le_abs_self (f t)]
      exact Real.sqrt_le_sqrt hft
    let g : MeasureTheory.Lp ℝ ⊤ μ := hg_mem.toLp gfun
    have hsq : lpTopMulR g g = f := MeasureTheory.Lp.ext <| by
      filter_upwards [lpTopMulR_coeFn g g, hg_mem.coeFn_toLp, hf] with t hm hg hnn
      rw [hm, hg]; exact Real.mul_self_sqrt hnn
    have hΦsq : gelfandRealEquiv μ f = gelfandRealEquiv μ g * gelfandRealEquiv μ g := by
      rw [← hsq]; exact gelfandRealEquiv_mul μ g g
    rw [hΦsq]; exact mul_self_nonneg (gelfandRealEquiv μ g k)
  · intro hF
    let G : C(LInfSpec μ, ℝ) :=
      ⟨fun k => Real.sqrt (gelfandRealEquiv μ f k),
        Real.continuous_sqrt.comp (gelfandRealEquiv μ f).continuous⟩
    let g : MeasureTheory.Lp ℝ ⊤ μ := (gelfandRealEquiv μ).symm G
    have hΦsq : gelfandRealEquiv μ (lpTopMulR g g) = gelfandRealEquiv μ f := by
      rw [gelfandRealEquiv_mul μ g g]
      ext k
      change gelfandRealEquiv μ g k * gelfandRealEquiv μ g k = gelfandRealEquiv μ f k
      dsimp only [g]
      rw [(gelfandRealEquiv μ).apply_symm_apply]
      exact Real.mul_self_sqrt (hF k)
    have hsq : lpTopMulR g g = f := (gelfandRealEquiv μ).injective hΦsq
    filter_upwards [lpTopMulR_coeFn g g,
      show (lpTopMulR g g : Ω → ℝ) =ᵐ[μ] f from by rw [hsq]] with t hm heq
    rw [← heq, hm]; exact mul_self_nonneg (g t)

private theorem gelfandRealEquiv_le_iff (μ : MeasureTheory.Measure Ω)
    (f g : MeasureTheory.Lp ℝ ⊤ μ) :
    (∀ᵐ t ∂μ, f t ≤ g t) ↔ ∀ k : LInfSpec μ, gelfandRealEquiv μ f k ≤ gelfandRealEquiv μ g k := by
  have h1 := gelfandRealEquiv_nonneg_iff μ (g - f)
  rw [map_sub] at h1
  constructor
  · intro hle k
    have hnn : ∀ᵐ t ∂μ, 0 ≤ (g - f : MeasureTheory.Lp ℝ ⊤ μ) t := by
      filter_upwards [MeasureTheory.Lp.coeFn_sub g f, hle] with t hs h
      rw [hs, Pi.sub_apply]; linarith
    have hk := h1.mp hnn k
    change 0 ≤ gelfandRealEquiv μ g k - gelfandRealEquiv μ f k at hk
    linarith
  · intro hle
    have hnn : ∀ k : LInfSpec μ, 0 ≤ (gelfandRealEquiv μ g - gelfandRealEquiv μ f) k :=
      fun k => sub_nonneg.mpr (hle k)
    filter_upwards [h1.mpr hnn, MeasureTheory.Lp.coeFn_sub g f] with t h hs
    rw [hs, Pi.sub_apply] at h
    linarith

private theorem lInfSpec_nontrivial_of_rank_ge_two {μ : MeasureTheory.Measure Ω}
    [Nontrivial (LInfC μ)]
    (hLinf : (2 : Cardinal) ≤ Module.rank ℝ (MeasureTheory.Lp ℝ ⊤ μ)) :
    Nontrivial (LInfSpec μ) := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  have hle1 : Module.rank ℝ C(LInfSpec μ, ℝ) ≤ 1 := by
    have htop : Submodule.span ℝ ({ContinuousMap.const (LInfSpec μ) (1 : ℝ)} : Set C(LInfSpec μ, ℝ)) = ⊤ := by
      rw [eq_top_iff]; intro F _
      haveI : Nonempty (LInfSpec μ) := inferInstance
      obtain ⟨k₀⟩ := ‹Nonempty (LInfSpec μ)›
      have hEq : F = F k₀ • ContinuousMap.const (LInfSpec μ) (1 : ℝ) := by
        ext k; simp [Subsingleton.elim k k₀]
      rw [hEq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hr : Module.rank ℝ C(LInfSpec μ, ℝ) =
        Module.rank ℝ ↥(Submodule.span ℝ ({ContinuousMap.const (LInfSpec μ) (1 : ℝ)} : Set C(LInfSpec μ, ℝ))) := by
      rw [htop]; exact (LinearEquiv.rank_eq Submodule.topEquiv).symm
    rw [hr]; simpa using rank_span_le (R := ℝ) ({ContinuousMap.const (LInfSpec μ) (1 : ℝ)} : Set C(LInfSpec μ, ℝ))
  have hrank_eq : Module.rank ℝ (MeasureTheory.Lp ℝ ⊤ μ) = Module.rank ℝ C(LInfSpec μ, ℝ) :=
    LinearEquiv.rank_eq (gelfandRealEquiv μ).toLinearEquiv
  rw [hrank_eq] at hLinf
  exact not_lt_of_ge hle1 (lt_of_lt_of_le (by norm_num) hLinf)

end LInfRealGelfand

/-! ### Private Extremal Disconnectedness of `K_μ` via σ-Finite Density -/

section LInfExtremallyDisconnected

variable {Ω : Type*} [MeasurableSpace Ω]

private noncomputable def sigmaFiniteDensityTerm (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.SigmaFinite μ] (n : ℕ) (t : Ω) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ (n + 1) * max 1 (μ (MeasureTheory.spanningSets μ n)))⁻¹ *
    (MeasureTheory.spanningSets μ n).indicator (fun _ => (1 : ℝ≥0∞)) t

private theorem sigmaFiniteDensityTerm_measurable (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.SigmaFinite μ] (n : ℕ) :
    Measurable (sigmaFiniteDensityTerm μ n) :=
  measurable_const.mul
    (measurable_const.indicator (MeasureTheory.measurableSet_spanningSets μ n))

private noncomputable def sigmaFiniteDensity (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.SigmaFinite μ] (t : Ω) : ℝ≥0∞ :=
  ∑' n : ℕ, sigmaFiniteDensityTerm μ n t

private theorem sigmaFiniteDensity_measurable (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.SigmaFinite μ] :
    Measurable (sigmaFiniteDensity μ) := by
  have hw_eq : sigmaFiniteDensity μ =
      fun t => ⨆ N : ℕ, ∑ n ∈ Finset.range N, sigmaFiniteDensityTerm μ n t := by
    funext t
    exact ENNReal.tsum_eq_iSup_nat
  rw [hw_eq]
  exact Measurable.iSup fun N => Finset.measurable_fun_sum (Finset.range N) fun n _ =>
    sigmaFiniteDensityTerm_measurable μ n

private theorem sigmaFiniteDensity_pos (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.SigmaFinite μ] (t : Ω) :
    0 < sigmaFiniteDensity μ t := by
  have ht : t ∈ ⋃ n : ℕ, MeasureTheory.spanningSets μ n := by
    rw [MeasureTheory.iUnion_spanningSets μ]; trivial
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ht
  have hterm_pos : 0 < sigmaFiniteDensityTerm μ n t := by
    dsimp only [sigmaFiniteDensityTerm]
    rw [Set.indicator_of_mem hn, mul_one]
    refine ENNReal.inv_pos.mpr (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) ?_)
    exact (max_lt ENNReal.one_lt_top (MeasureTheory.measure_spanningSets_lt_top μ n)).ne
  have hle : sigmaFiniteDensityTerm μ n t ≤ ∑' k : ℕ, sigmaFiniteDensityTerm μ k t :=
    ENNReal.le_tsum (f := fun k : ℕ => sigmaFiniteDensityTerm μ k t) n
  exact lt_of_lt_of_le hterm_pos hle

private theorem sigmaFiniteDensity_lintegral_lt_top (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.SigmaFinite μ] :
    ∫⁻ t, sigmaFiniteDensity μ t ∂μ < ∞ := by
  change ∫⁻ t, ∑' n : ℕ, sigmaFiniteDensityTerm μ n t ∂μ < ∞
  rw [MeasureTheory.lintegral_tsum fun n => (sigmaFiniteDensityTerm_measurable μ n).aemeasurable]
  have hterm_le : ∀ n : ℕ, ∫⁻ t, sigmaFiniteDensityTerm μ n t ∂μ ≤ ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ := by
    intro n
    dsimp only [sigmaFiniteDensityTerm]
    have h2pow_ne0 : (2 : ℝ≥0∞) ^ (n + 1) ≠ 0 := ENNReal.pow_ne_zero two_ne_zero (n + 1)
    have h2pow_netop : (2 : ℝ≥0∞) ^ (n + 1) ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    rw [MeasureTheory.lintegral_const_mul _
        (measurable_const.indicator (MeasureTheory.measurableSet_spanningSets μ n)),
      MeasureTheory.lintegral_indicator_const (MeasureTheory.measurableSet_spanningSets μ n) 1,
      one_mul,
      ENNReal.mul_inv (Or.inl h2pow_ne0) (Or.inl h2pow_netop),
      mul_assoc]
    have h1 : (max 1 (μ (MeasureTheory.spanningSets μ n)))⁻¹ *
        μ (MeasureTheory.spanningSets μ n) ≤ 1 := by
      have hne0 : max 1 (μ (MeasureTheory.spanningSets μ n)) ≠ 0 :=
        (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
      have hnetop : max 1 (μ (MeasureTheory.spanningSets μ n)) ≠ ∞ :=
        (max_lt ENNReal.one_lt_top (MeasureTheory.measure_spanningSets_lt_top μ n)).ne
      exact (mul_le_mul' le_rfl (le_max_right 1 (μ (MeasureTheory.spanningSets μ n)))).trans_eq
        (ENNReal.inv_mul_cancel hne0 hnetop)
    exact (mul_le_mul' le_rfl h1).trans_eq (mul_one _)
  have hgeom : ∑' n : ℕ, ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ < ∞ := by
    have h2_ne0 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
    have h2_netop : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
    have heq : ∀ n : ℕ, ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ = ((2 : ℝ≥0∞)⁻¹) * ((2 : ℝ≥0∞)⁻¹) ^ n := fun n => by
      rw [pow_succ', ENNReal.mul_inv (Or.inl h2_ne0) (Or.inl h2_netop), ENNReal.inv_pow]
    simp_rw [heq, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    rw [ENNReal.inv_mul_cancel h2_ne0 h2_netop]
    exact ENNReal.one_lt_top
  exact lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm_le) hgeom

private theorem lInfSpec_open_dedekind_sup (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.SigmaFinite μ] (U : Set (LInfSpec μ)) :
    ∃ e : MeasureTheory.Lp ℝ ⊤ μ,
      (∀ k : LInfSpec μ, 0 ≤ gelfandRealEquiv μ e k ∧ gelfandRealEquiv μ e k ≤ 1) ∧
      (∀ f : MeasureTheory.Lp ℝ ⊤ μ,
        (∀ k : LInfSpec μ, 0 ≤ gelfandRealEquiv μ f k ∧ gelfandRealEquiv μ f k ≤ 1 ∧
          (k ∉ U → gelfandRealEquiv μ f k = 0)) →
        ∀ᵐ t ∂μ, f t ≤ e t) ∧
      (∀ u : MeasureTheory.Lp ℝ ⊤ μ,
        (∀ f : MeasureTheory.Lp ℝ ⊤ μ,
          (∀ k : LInfSpec μ, 0 ≤ gelfandRealEquiv μ f k ∧ gelfandRealEquiv μ f k ≤ 1 ∧
            (k ∉ U → gelfandRealEquiv μ f k = 0)) →
          ∀ᵐ t ∂μ, f t ≤ u t) →
        ∀ᵐ t ∂μ, e t ≤ u t) := by
  let w : Ω → ℝ≥0∞ := sigmaFiniteDensity μ
  have hw_meas : Measurable w := sigmaFiniteDensity_measurable μ
  have hw_pos : ∀ t : Ω, 0 < w t := sigmaFiniteDensity_pos μ
  have hw_lint : ∫⁻ t, w t ∂μ < ∞ := sigmaFiniteDensity_lintegral_lt_top μ
  let ν : MeasureTheory.Measure Ω := μ.withDensity w
  haveI : MeasureTheory.IsFiniteMeasure ν := ⟨by
    dsimp only [ν]
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.Measure.restrict_univ]
    exact hw_lint⟩
  have hν_ae_iff : ∀ {p : Ω → Prop}, (∀ᵐ t ∂ν, p t) ↔ ∀ᵐ t ∂μ, p t := fun {p} => by
    dsimp only [ν]
    rw [MeasureTheory.ae_withDensity_iff hw_meas]
    constructor
    · intro h; exact h.mono fun t ht => ht (hw_pos t).ne'
    · intro h; exact h.mono fun t ht _ => ht
  let 𝒮 : Set (MeasureTheory.Lp ℝ ⊤ μ) :=
    {f | ∀ k : LInfSpec μ, 0 ≤ gelfandRealEquiv μ f k ∧ gelfandRealEquiv μ f k ≤ 1 ∧
      (k ∉ U → gelfandRealEquiv μ f k = 0)}
  have h0_mem : (0 : MeasureTheory.Lp ℝ ⊤ μ) ∈ 𝒮 := fun k => by simp
  have h𝒮_norm_le : ∀ f ∈ 𝒮, ‖f‖ ≤ 1 := fun f hf => by
    rw [← (gelfandRealEquiv μ).norm_map f, ContinuousMap.norm_le _ zero_le_one]
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (hf k).1]
    exact (hf k).2.1
  have h𝒮_01 : ∀ f ∈ 𝒮, ∀ᵐ t ∂μ, 0 ≤ f t ∧ f t ≤ 1 := fun f hf => by
    have hnn : ∀ᵐ t ∂μ, 0 ≤ f t := (gelfandRealEquiv_nonneg_iff μ f).mpr fun k => (hf k).1
    have hnorm : ‖f‖ ≤ 1 := h𝒮_norm_le f hf
    have hle1 : ∀ᵐ t ∂μ, f t ≤ 1 := (lpTop_ae_norm_le f).mono fun t ht => by
      rw [Real.norm_eq_abs] at ht
      linarith [le_abs_self (f t)]
    exact hnn.and hle1
  have h𝒮_int : ∀ f ∈ 𝒮, MeasureTheory.Integrable (fun t => f t) ν := fun f hf => by
    have hf_bd : ∀ᵐ t ∂μ, ‖f t‖ ≤ 1 :=
      (lpTop_ae_norm_le f).mono fun t ht => ht.trans (h𝒮_norm_le f hf)
    exact (MeasureTheory.integrable_const (1 : ℝ)).mono'
      ((MeasureTheory.Lp.aestronglyMeasurable f).mono_ac (MeasureTheory.withDensity_absolutelyContinuous μ w))
      (hν_ae_iff.mpr hf_bd)
  have h𝒮_dir : ∀ f₁ ∈ 𝒮, ∀ f₂ ∈ 𝒮,
      ∃ w' ∈ 𝒮, (∀ᵐ t ∂μ, f₁ t ≤ w' t) ∧ (∀ᵐ t ∂μ, f₂ t ≤ w' t) := by
    intro f₁ hf₁ f₂ hf₂
    let Fmax : C(LInfSpec μ, ℝ) :=
      ⟨fun k => max (gelfandRealEquiv μ f₁ k) (gelfandRealEquiv μ f₂ k),
        (gelfandRealEquiv μ f₁).continuous.max (gelfandRealEquiv μ f₂).continuous⟩
    refine ⟨(gelfandRealEquiv μ).symm Fmax, ?_, ?_, ?_⟩
    · intro k; rw [(gelfandRealEquiv μ).apply_symm_apply]
      refine ⟨le_max_of_le_left (hf₁ k).1, max_le (hf₁ k).2.1 (hf₂ k).2.1, fun hk => ?_⟩
      simp [Fmax, (hf₁ k).2.2 hk, (hf₂ k).2.2 hk]
    · exact (gelfandRealEquiv_le_iff μ f₁ ((gelfandRealEquiv μ).symm Fmax)).mpr fun k => by
        rw [(gelfandRealEquiv μ).apply_symm_apply]; exact le_max_left _ _
    · exact (gelfandRealEquiv_le_iff μ f₂ ((gelfandRealEquiv μ).symm Fmax)).mpr fun k => by
        rw [(gelfandRealEquiv μ).apply_symm_apply]; exact le_max_right _ _
  let ints : Set ℝ := (fun f : MeasureTheory.Lp ℝ ⊤ μ => ∫ t, f t ∂ν) '' 𝒮
  have hints_ne : ints.Nonempty := ⟨∫ t, (0 : MeasureTheory.Lp ℝ ⊤ μ) t ∂ν, 0, h0_mem, rfl⟩
  have hints_bdd : BddAbove ints := ⟨ν.real Set.univ, by
    rintro _ ⟨f, hf, rfl⟩
    have h1 : ∀ᵐ t ∂ν, f t ≤ 1 := hν_ae_iff.mpr ((h𝒮_01 f hf).mono fun _ h => h.2)
    calc ∫ t, f t ∂ν ≤ ∫ _t, (1 : ℝ) ∂ν :=
          MeasureTheory.integral_mono_ae (h𝒮_int f hf) (MeasureTheory.integrable_const 1) h1
      _ = ν.real Set.univ := by simp⟩
  set s := sSup ints
  have hs_ge : ∀ f ∈ 𝒮, ∫ t, f t ∂ν ≤ s := fun f hf => le_csSup hints_bdd ⟨f, hf, rfl⟩
  have hstep : ∀ (n : ℕ) (prev : MeasureTheory.Lp ℝ ⊤ μ), prev ∈ 𝒮 →
      ∃ next ∈ 𝒮, (∀ᵐ t ∂μ, prev t ≤ next t) ∧ s - 1 / ((n : ℝ) + 1) < ∫ t, next t ∂ν := by
    intro n prev hprev
    obtain ⟨_, ⟨h, hh, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hints_ne (show s - 1 / ((n : ℝ) + 1) < s by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
    obtain ⟨w', hw', hpw, hhw⟩ := h𝒮_dir prev hprev h hh
    exact ⟨w', hw', hpw, lt_of_lt_of_le hgt
      (MeasureTheory.integral_mono_ae (h𝒮_int h hh) (h𝒮_int w' hw') (hν_ae_iff.mpr hhw))⟩
  let seq : ℕ → {f : MeasureTheory.Lp ℝ ⊤ μ // f ∈ 𝒮} :=
    Nat.rec ⟨0, h0_mem⟩ fun n prev =>
      ⟨Classical.choose (hstep n prev.1 prev.2), (Classical.choose_spec (hstep n prev.1 prev.2)).1⟩
  have hseq_mono : ∀ n : ℕ, ∀ᵐ t ∂μ, (seq n).1 t ≤ (seq (n + 1)).1 t := fun n =>
    (Classical.choose_spec (hstep n (seq n).1 (seq n).2)).2.1
  have hseq_int : ∀ n : ℕ, s - 1 / ((n : ℝ) + 1) < ∫ t, (seq (n + 1)).1 t ∂ν := fun n =>
    (Classical.choose_spec (hstep n (seq n).1 (seq n).2)).2.2
  have hseq_01 : ∀ n : ℕ, ∀ᵐ t ∂μ, 0 ≤ (seq n).1 t ∧ (seq n).1 t ≤ 1 := fun n =>
    h𝒮_01 (seq n).1 (seq n).2
  let Fseq : ℕ → Ω → ℝ := fun n t => max 0 (min 1 ((seq n).1 t))
  have hFseq_01 : ∀ (n : ℕ) (t : Ω), 0 ≤ Fseq n t ∧ Fseq n t ≤ 1 := fun _ _ =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hFseq_bdd : ∀ t : Ω, BddAbove (Set.range fun k : ℕ => Fseq k t) := fun t =>
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (hFseq_01 k t).2⟩
  have hFseq_ae : ∀ n : ℕ, Fseq n =ᵐ[μ] (seq n).1 := fun n =>
    (hseq_01 n).mono fun t ht => by dsimp only [Fseq]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hFseq_mono : ∀ᵐ t ∂μ, Monotone (fun n => Fseq n t) := by
    filter_upwards [MeasureTheory.ae_all_iff.mpr hseq_mono, MeasureTheory.ae_all_iff.mpr hFseq_ae] with t hm hae
    exact monotone_nat_of_le_succ fun n => by rw [hae n, hae (n + 1)]; exact hm n
  let efun : Ω → ℝ := fun t => ⨆ n : ℕ, Fseq n t
  have hefun_01 : ∀ t : Ω, 0 ≤ efun t ∧ efun t ≤ 1 := fun t =>
    ⟨le_ciSup_of_le (hFseq_bdd t) 0 (hFseq_01 0 t).1, ciSup_le fun n => (hFseq_01 n t).2⟩
  have he_mem : MeasureTheory.MemLp efun ⊤ μ := by
    have hm : ∀ n : ℕ, AEMeasurable (Fseq n) μ := fun n =>
      ((MeasureTheory.Lp.aestronglyMeasurable (seq n).1).congr (hFseq_ae n).symm).aemeasurable
    refine MeasureTheory.memLp_top_of_bound (AEMeasurable.iSup hm).aestronglyMeasurable 1 ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (hefun_01 t).1]
    exact (hefun_01 t).2
  let e : MeasureTheory.Lp ℝ ⊤ μ := he_mem.toLp efun
  have he_coe : (e : Ω → ℝ) =ᵐ[μ] efun := he_mem.coeFn_toLp
  have he_lim : ∀ᵐ t ∂μ, Filter.Tendsto (fun n => Fseq n t) Filter.atTop (nhds (e t)) := by
    filter_upwards [hFseq_mono, he_coe] with t hmono hcoe
    rw [hcoe]
    exact tendsto_atTop_ciSup hmono (hFseq_bdd t)
  have he_int_ν : MeasureTheory.Integrable (fun t => e t) ν :=
    (MeasureTheory.integrable_const (1 : ℝ)).mono'
      ((MeasureTheory.Lp.aestronglyMeasurable e).mono_ac (MeasureTheory.withDensity_absolutelyContinuous μ w))
      (hν_ae_iff.mpr <| he_coe.mono fun t ht => by
        rw [ht, Real.norm_eq_abs, abs_of_nonneg (hefun_01 t).1]
        exact (hefun_01 t).2)
  have he_int_eq : ∫ t, e t ∂ν = s := by
    have htend := MeasureTheory.tendsto_integral_of_dominated_convergence (μ := ν)
      (fun _ => (1 : ℝ))
      (fun n => ((MeasureTheory.Lp.aestronglyMeasurable (seq n).1).congr (hFseq_ae n).symm).mono_ac
        (MeasureTheory.withDensity_absolutelyContinuous μ w))
      (MeasureTheory.integrable_const 1)
      (fun n => Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hFseq_01 n t).1]
        exact (hFseq_01 n t).2)
      (hν_ae_iff.mpr he_lim)
    have htend' : Filter.Tendsto (fun n => ∫ t, (seq n).1 t ∂ν) Filter.atTop (nhds (∫ t, e t ∂ν)) :=
      htend.congr fun n => MeasureTheory.integral_congr_ae (hν_ae_iff.mpr (hFseq_ae n))
    have hle : ∫ t, e t ∂ν ≤ s := le_of_tendsto htend' (Filter.Eventually.of_forall fun n => hs_ge _ (seq n).2)
    refine le_antisymm hle (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have h1 := hseq_int n
    have h2 : ∫ t, (seq (n + 1)).1 t ∂ν ≤ ∫ t, e t ∂ν :=
      MeasureTheory.integral_mono_ae (h𝒮_int _ (seq (n + 1)).2) he_int_ν
        (hν_ae_iff.mpr <| by
          filter_upwards [hFseq_ae (n + 1), he_coe] with t hf hc
          rw [← hf, hc]
          exact le_ciSup (hFseq_bdd t) (n + 1))
    linarith
  have he_ub : ∀ f ∈ 𝒮, ∀ᵐ t ∂μ, f t ≤ e t := by
    intro f hf
    have hf01 : ∀ᵐ t ∂μ, 0 ≤ f t ∧ f t ≤ 1 := h𝒮_01 f hf
    have hmax_sm : ∀ n : ℕ, MeasureTheory.AEStronglyMeasurable (fun t => max (Fseq n t) (f t)) ν := fun n =>
      (((MeasureTheory.Lp.aestronglyMeasurable (seq n).1).congr (hFseq_ae n).symm).sup
        (MeasureTheory.Lp.aestronglyMeasurable f)).mono_ac (MeasureTheory.withDensity_absolutelyContinuous μ w)
    have hmax_bd : ∀ n : ℕ, ∀ᵐ t ∂ν, ‖max (Fseq n t) (f t)‖ ≤ 1 := fun n => hν_ae_iff.mpr <| by
      filter_upwards [hf01] with t hft
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_of_le_left (hFseq_01 n t).1)]
      exact max_le (hFseq_01 n t).2 hft.2
    have hmax_le : ∀ n : ℕ, ∫ t, max (Fseq n t) (f t) ∂ν ≤ s := fun n => by
      obtain ⟨w', hw', hsw, hfw⟩ := h𝒮_dir (seq n).1 (seq n).2 f hf
      have h1 : ∀ᵐ t ∂ν, max (Fseq n t) (f t) ≤ w' t := hν_ae_iff.mpr <| by
        filter_upwards [hFseq_ae n, hsw, hfw] with t hfa h1 h2
        rw [hfa]; exact max_le h1 h2
      refine (MeasureTheory.integral_mono_ae
        ((MeasureTheory.integrable_const (1 : ℝ)).mono' (hmax_sm n) (hmax_bd n))
        (h𝒮_int w' hw') h1).trans (hs_ge w' hw')
    have htend := MeasureTheory.tendsto_integral_of_dominated_convergence (μ := ν)
      (fun _ => (1 : ℝ)) hmax_sm (MeasureTheory.integrable_const 1) hmax_bd
      (hν_ae_iff.mpr <| he_lim.mono fun t ht => ht.max tendsto_const_nhds)
    have hint_max : ∫ t, max (e t) (f t) ∂ν ≤ s := le_of_tendsto htend (Filter.Eventually.of_forall hmax_le)
    have hmax_int_ν : MeasureTheory.Integrable (fun t => max (e t) (f t)) ν :=
      (he_int_ν.norm.add (h𝒮_int f hf).norm).mono'
        ((he_int_ν.aestronglyMeasurable).sup (h𝒮_int f hf).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t => by
          simp only [Pi.add_apply, Real.norm_eq_abs]
          rcases max_cases (e t) (f t) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
            linarith [abs_nonneg (e t), abs_nonneg (f t)])
    have hdiff0 : ∫ t, (max (e t) (f t) - e t) ∂ν = 0 := by
      have hge : 0 ≤ ∫ t, (max (e t) (f t) - e t) ∂ν :=
        MeasureTheory.integral_nonneg fun t => sub_nonneg.mpr (le_max_left _ _)
      rw [MeasureTheory.integral_sub hmax_int_ν he_int_ν, he_int_eq] at hge ⊢; linarith
    have hae0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun t => sub_nonneg.mpr (le_max_left (e t) (f t)))
      (hmax_int_ν.sub he_int_ν)).mp hdiff0
    exact hν_ae_iff.mp (hae0.mono fun t ht => (le_max_right (e t) (f t)).trans_eq (sub_eq_zero.mp ht))
  have he_least : ∀ u : MeasureTheory.Lp ℝ ⊤ μ, (∀ f ∈ 𝒮, ∀ᵐ t ∂μ, f t ≤ u t) → ∀ᵐ t ∂μ, e t ≤ u t := by
    intro u hu
    filter_upwards [he_lim, MeasureTheory.ae_all_iff.mpr fun n => hu (seq n).1 (seq n).2,
      MeasureTheory.ae_all_iff.mpr hFseq_ae] with t hlim hle hfa
    exact le_of_tendsto hlim (Filter.Eventually.of_forall fun n => by rw [hfa n]; exact hle n)
  have hE_01 : ∀ k : LInfSpec μ, 0 ≤ gelfandRealEquiv μ e k ∧ gelfandRealEquiv μ e k ≤ 1 := fun k => by
    have hnn : 0 ≤ gelfandRealEquiv μ e k := (gelfandRealEquiv_nonneg_iff μ e).mp
      (he_coe.mono fun t ht => by rw [ht]; exact (hefun_01 t).1) k
    have hnorm : ‖gelfandRealEquiv μ e‖ ≤ 1 := by
      rw [(gelfandRealEquiv μ).norm_map]
      refine lpTop_norm_le_of_ae zero_le_one (he_coe.mono fun t ht => by
        rw [ht, Real.norm_eq_abs, abs_of_nonneg (hefun_01 t).1]
        exact (hefun_01 t).2)
    have hk : |gelfandRealEquiv μ e k| ≤ ‖gelfandRealEquiv μ e‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (gelfandRealEquiv μ e) k
    exact ⟨hnn, (le_abs_self (gelfandRealEquiv μ e k)).trans (hk.trans hnorm)⟩
  exact ⟨e, hE_01, he_ub, he_least⟩

private theorem extremallyDisconnected_lInfSpec (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.SigmaFinite μ] :
    ExtremallyDisconnected (LInfSpec μ) := by
  refine ⟨fun U hU => ?_⟩
  obtain ⟨e, hE_01, he_ub, he_least⟩ := lInfSpec_open_dedekind_sup μ U
  have hE_on_U : ∀ k ∈ U, gelfandRealEquiv μ e k = 1 := by
    intro k hk
    obtain ⟨F, hF0, hF1, hF01⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl isClosed_singleton
      (Set.disjoint_singleton_right.mpr (by simpa using hk))
    have hf_mem : ∀ x : LInfSpec μ, 0 ≤ gelfandRealEquiv μ ((gelfandRealEquiv μ).symm F) x ∧
        gelfandRealEquiv μ ((gelfandRealEquiv μ).symm F) x ≤ 1 ∧
        (x ∉ U → gelfandRealEquiv μ ((gelfandRealEquiv μ).symm F) x = 0) := fun x => by
      rw [(gelfandRealEquiv μ).apply_symm_apply]
      exact ⟨(hF01 x).1, (hF01 x).2, fun hx => hF0 hx⟩
    have hle := (gelfandRealEquiv_le_iff μ ((gelfandRealEquiv μ).symm F) e).mp
      (he_ub ((gelfandRealEquiv μ).symm F) hf_mem) k
    rw [(gelfandRealEquiv μ).apply_symm_apply] at hle
    have hFk : F k = 1 := hF1 rfl
    linarith [(hE_01 k).2]
  have hE_closure : ∀ k ∈ closure U, gelfandRealEquiv μ e k = 1 := fun k hk =>
    (isClosed_eq (gelfandRealEquiv μ e).continuous continuous_const).closure_subset_iff.mpr hE_on_U hk
  have hE_compl : ∀ k ∉ closure U, gelfandRealEquiv μ e k = 0 := by
    intro k hk
    obtain ⟨G, hG0, hG1, hG01⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_closure
      (Set.disjoint_singleton_left.mpr hk)
    have hu_ub : ∀ f : MeasureTheory.Lp ℝ ⊤ μ,
        (∀ x : LInfSpec μ, 0 ≤ gelfandRealEquiv μ f x ∧ gelfandRealEquiv μ f x ≤ 1 ∧
          (x ∉ U → gelfandRealEquiv μ f x = 0)) →
        ∀ᵐ t ∂μ, f t ≤ (gelfandRealEquiv μ).symm G t := fun f hf =>
      (gelfandRealEquiv_le_iff μ f ((gelfandRealEquiv μ).symm G)).mpr fun x => by
        rw [(gelfandRealEquiv μ).apply_symm_apply]
        by_cases hxU : x ∈ U
        · exact (hf x).2.1.trans_eq (hG1 (subset_closure hxU)).symm
        · rw [(hf x).2.2 hxU]; exact (hG01 x).1
    have hle := (gelfandRealEquiv_le_iff μ e ((gelfandRealEquiv μ).symm G)).mp
      (he_least ((gelfandRealEquiv μ).symm G) hu_ub) k
    rw [(gelfandRealEquiv μ).apply_symm_apply] at hle
    have hGk : G k = 0 := hG0 rfl
    linarith [(hE_01 k).1]
  have hcl_eq : closure U = {k : LInfSpec μ | (1 / 2 : ℝ) < gelfandRealEquiv μ e k} := by
    ext k; simp only [Set.mem_setOf_eq]
    constructor
    · intro hk; rw [hE_closure k hk]; norm_num
    · intro hgt; by_contra hnot; rw [hE_compl k hnot] at hgt; norm_num at hgt
  rw [hcl_eq]
  exact isOpen_lt continuous_const (gelfandRealEquiv μ e).continuous

end LInfExtremallyDisconnected

/-! ### Private Coordinatewise Vector Lifting `L_∞(μ, H) ≃ₗᵢ[ℝ] C(K_μ, H)` -/

section LInfVectorLift

variable {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [CompleteSpace H] [FiniteDimensional ℝ H]

private noncomputable def lpCoord (i : Fin (Module.finrank ℝ H)) :
    MeasureTheory.Lp H ⊤ μ →L[ℝ] MeasureTheory.Lp ℝ ⊤ μ :=
  (InnerProductSpace.toDual ℝ H (stdOrthonormalBasis ℝ H i)).compLpL ⊤ μ

private theorem lpCoord_coeFn (i : Fin (Module.finrank ℝ H)) (f : MeasureTheory.Lp H ⊤ μ) :
    (lpCoord μ H i f : Ω → ℝ) =ᵐ[μ] fun t => inner ℝ (stdOrthonormalBasis ℝ H i) (f t) := by
  filter_upwards [(InnerProductSpace.toDual ℝ H (stdOrthonormalBasis ℝ H i)).coeFn_compLpL f] with t ht
  rw [InnerProductSpace.toDual_apply_apply] at ht
  exact ht

private noncomputable def gelfandVecFun (f : MeasureTheory.Lp H ⊤ μ) : C(LInfSpec μ, H) :=
  ∑ i : Fin (Module.finrank ℝ H),
    scaleMap (gelfandRealEquiv μ (lpCoord μ H i f))
      (ContinuousMap.const (LInfSpec μ) (stdOrthonormalBasis ℝ H i))

private theorem gelfandVecFun_apply (f : MeasureTheory.Lp H ⊤ μ) (k : LInfSpec μ) :
    gelfandVecFun μ H f k =
      ∑ i : Fin (Module.finrank ℝ H),
        gelfandRealEquiv μ (lpCoord μ H i f) k • stdOrthonormalBasis ℝ H i := by
  simp [gelfandVecFun, ContinuousMap.coe_sum, Finset.sum_apply, scaleMap]

private theorem gelfandVecFun_norm (f : MeasureTheory.Lp H ⊤ μ) :
    ‖gelfandVecFun μ H f‖ = ‖f‖ := by
  have hsq_eq : ‖gelfandVecFun μ H f‖ ^ 2 = ‖f‖ ^ 2 := by
    let sqSum : MeasureTheory.Lp ℝ ⊤ μ :=
      ∑ i : Fin (Module.finrank ℝ H), lpTopMulR (lpCoord μ H i f) (lpCoord μ H i f)
    have hsq_coe : (sqSum : Ω → ℝ) =ᵐ[μ] fun t => ‖f t‖ ^ 2 := by
      filter_upwards [lpTop_sum_coeFn Finset.univ (fun i => lpTopMulR (lpCoord μ H i f) (lpCoord μ H i f)),
        Filter.eventually_all.mpr fun i => lpTopMulR_coeFn (lpCoord μ H i f) (lpCoord μ H i f),
        Filter.eventually_all.mpr fun i => lpCoord_coeFn μ H i f] with t hs hm hc
      rw [hs]
      have hparseval : ∑ i : Fin (Module.finrank ℝ H), (inner ℝ (stdOrthonormalBasis ℝ H i) (f t)) ^ 2 = ‖f t‖ ^ 2 := by
        have h1 := congrArg (fun x => x ^ 2) ((stdOrthonormalBasis ℝ H).repr.norm_map (f t))
        rw [EuclideanSpace.norm_sq_eq] at h1
        simpa [Real.norm_eq_abs, sq_abs, (stdOrthonormalBasis ℝ H).repr_apply_apply] using h1
      rw [← hparseval]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hm i, hc i, sq]
    have hnorm_sqSum : ‖sqSum‖ = ‖f‖ ^ 2 := by
      refine le_antisymm ?_ ?_
      · refine lpTop_norm_le_of_ae (sq_nonneg _) ?_
        filter_upwards [hsq_coe, lpTop_ae_norm_le f] with t h1 h2
        rw [h1, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) h2 2
      · have hae : ∀ᵐ t ∂μ, ‖f t‖ ≤ Real.sqrt ‖sqSum‖ := by
          filter_upwards [hsq_coe, lpTop_ae_norm_le sqSum] with t h1 h2
          rw [h1, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h2
          calc ‖f t‖ = Real.sqrt (‖f t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
            _ ≤ Real.sqrt ‖sqSum‖ := Real.sqrt_le_sqrt h2
        have h1 := lpTop_norm_le_of_ae (Real.sqrt_nonneg _) hae
        have h2 := pow_le_pow_left₀ (norm_nonneg f) h1 2
        rwa [Real.sq_sqrt (norm_nonneg sqSum)] at h2
    have hΦ_sqSum : ∀ k : LInfSpec μ, gelfandRealEquiv μ sqSum k = ‖gelfandVecFun μ H f k‖ ^ 2 := fun k => by
      have h1 : gelfandRealEquiv μ sqSum =
          ∑ i : Fin (Module.finrank ℝ H),
            gelfandRealEquiv μ (lpCoord μ H i f) * gelfandRealEquiv μ (lpCoord μ H i f) := by
        dsimp only [sqSum]; rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => gelfandRealEquiv_mul μ (lpCoord μ H i f) (lpCoord μ H i f)
      rw [h1, ContinuousMap.coe_sum, Finset.sum_apply, gelfandVecFun_apply μ H f k,
        ← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          (stdOrthonormalBasis ℝ H).orthonormal.1 i, one_pow, mul_one]; rfl
      · intro j _ hji
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          (stdOrthonormalBasis ℝ H).orthonormal.2 hji.symm, mul_zero, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hnorm_Φsq : ‖gelfandRealEquiv μ sqSum‖ = ‖gelfandVecFun μ H f‖ ^ 2 := by
      refine le_antisymm ?_ ?_
      · rw [ContinuousMap.norm_le _ (sq_nonneg _)]; intro k
        rw [Real.norm_eq_abs, hΦ_sqSum k, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm (gelfandVecFun μ H f) k) 2
      · have hle : ‖gelfandVecFun μ H f‖ ≤ Real.sqrt ‖gelfandRealEquiv μ sqSum‖ := by
          rw [ContinuousMap.norm_le _ (Real.sqrt_nonneg _)]; intro k
          have hk : |gelfandRealEquiv μ sqSum k| ≤ ‖gelfandRealEquiv μ sqSum‖ := by
            simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (gelfandRealEquiv μ sqSum) k
          calc ‖gelfandVecFun μ H f k‖ = Real.sqrt (‖gelfandVecFun μ H f k‖ ^ 2) :=
                (Real.sqrt_sq (norm_nonneg _)).symm
            _ = Real.sqrt (gelfandRealEquiv μ sqSum k) := by rw [hΦ_sqSum k]
            _ ≤ Real.sqrt ‖gelfandRealEquiv μ sqSum‖ := Real.sqrt_le_sqrt ((le_abs_self _).trans hk)
        have h2 := pow_le_pow_left₀ (norm_nonneg (gelfandVecFun μ H f)) hle 2
        rwa [Real.sq_sqrt (norm_nonneg (gelfandRealEquiv μ sqSum))] at h2
    rw [← hnorm_Φsq, (gelfandRealEquiv μ).norm_map, hnorm_sqSum]
  rw [← Real.sqrt_sq (norm_nonneg (gelfandVecFun μ H f)), ← Real.sqrt_sq (norm_nonneg f), hsq_eq]

private theorem gelfandVecFun_add (f g : MeasureTheory.Lp H ⊤ μ) :
    gelfandVecFun μ H (f + g) = gelfandVecFun μ H f + gelfandVecFun μ H g := by
  ext k
  simp only [gelfandVecFun, ContinuousMap.coe_sum, ContinuousMap.coe_add, Finset.sum_apply, Pi.add_apply,
    map_add, scaleMap, ContinuousMap.coe_mk, ContinuousMap.const_apply, add_smul, Finset.sum_add_distrib]

private theorem gelfandVecFun_smul (r : ℝ) (f : MeasureTheory.Lp H ⊤ μ) :
    gelfandVecFun μ H (r • f) = r • gelfandVecFun μ H f := by
  ext k
  simp only [gelfandVecFun, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
    map_smul, scaleMap, ContinuousMap.coe_mk, ContinuousMap.const_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

private theorem gelfandVecFun_surjective :
    Function.Surjective (gelfandVecFun μ H) := by
  intro x
  let f : MeasureTheory.Lp H ⊤ μ := ∑ i : Fin (Module.finrank ℝ H),
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (stdOrthonormalBasis ℝ H i)).compLpL ⊤ μ
      ((gelfandRealEquiv μ).symm ⟨fun k => inner ℝ (stdOrthonormalBasis ℝ H i) (x k),
        (InnerProductSpace.toDual ℝ H (stdOrthonormalBasis ℝ H i)).continuous.comp x.continuous⟩)
  refine ⟨f, ?_⟩
  have hcoord_f : ∀ j : Fin (Module.finrank ℝ H), lpCoord μ H j f =
      (gelfandRealEquiv μ).symm ⟨fun k => inner ℝ (stdOrthonormalBasis ℝ H j) (x k),
        (InnerProductSpace.toDual ℝ H (stdOrthonormalBasis ℝ H j)).continuous.comp x.continuous⟩ := by
    intro j
    unfold lpCoord
    dsimp only [f]
    rw [map_sum, Finset.sum_eq_single j]
    · let gj : MeasureTheory.Lp ℝ ⊤ μ :=
        (gelfandRealEquiv μ).symm ⟨fun k => inner ℝ (stdOrthonormalBasis ℝ H j) (x k),
          (InnerProductSpace.toDual ℝ H (stdOrthonormalBasis ℝ H j)).continuous.comp x.continuous⟩
      let ej : MeasureTheory.Lp H ⊤ μ :=
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (stdOrthonormalBasis ℝ H j)).compLpL ⊤ μ gj
      change (((InnerProductSpace.toDual ℝ H (stdOrthonormalBasis ℝ H j)).compLpL ⊤ μ) ej : MeasureTheory.Lp ℝ ⊤ μ) = gj
      rw [MeasureTheory.Lp.ext_iff]
      filter_upwards [(InnerProductSpace.toDual ℝ H (stdOrthonormalBasis ℝ H j)).coeFn_compLpL ej,
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (stdOrthonormalBasis ℝ H j)).coeFn_compLpL gj] with t h1 h2
      rw [h1, h2, InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq,
        (stdOrthonormalBasis ℝ H).orthonormal.1 j, one_pow, mul_one]
    · intro i _ hij
      let gi : MeasureTheory.Lp ℝ ⊤ μ :=
        (gelfandRealEquiv μ).symm ⟨fun k => inner ℝ (stdOrthonormalBasis ℝ H i) (x k),
          (InnerProductSpace.toDual ℝ H (stdOrthonormalBasis ℝ H i)).continuous.comp x.continuous⟩
      let ei : MeasureTheory.Lp H ⊤ μ :=
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (stdOrthonormalBasis ℝ H i)).compLpL ⊤ μ gi
      change (((InnerProductSpace.toDual ℝ H (stdOrthonormalBasis ℝ H j)).compLpL ⊤ μ) ei : MeasureTheory.Lp ℝ ⊤ μ) = 0
      rw [MeasureTheory.Lp.ext_iff]
      filter_upwards [(InnerProductSpace.toDual ℝ H (stdOrthonormalBasis ℝ H j)).coeFn_compLpL ei,
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (stdOrthonormalBasis ℝ H i)).coeFn_compLpL gi,
        MeasureTheory.Lp.coeFn_zero ℝ ⊤ μ] with t h1 h2 h3
      rw [h1, h2, h3, Pi.zero_apply, InnerProductSpace.toDual_apply_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, inner_smul_right,
        (stdOrthonormalBasis ℝ H).orthonormal.2 hij.symm, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  ext k
  simp only [gelfandVecFun, hcoord_f, (gelfandRealEquiv μ).apply_symm_apply, ContinuousMap.coe_sum,
    Finset.sum_apply, scaleMap, ContinuousMap.coe_mk, ContinuousMap.const_apply]
  exact (stdOrthonormalBasis ℝ H).sum_repr' (x k)

private noncomputable def gelfandVecEquiv :
    MeasureTheory.Lp H ⊤ μ ≃ₗᵢ[ℝ] C(LInfSpec μ, H) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap :=
        { toFun := gelfandVecFun μ H
          map_add' := gelfandVecFun_add μ H
          map_smul' := gelfandVecFun_smul μ H }
      norm_map' := gelfandVecFun_norm μ H }
    (gelfandVecFun_surjective μ H)

private theorem gelfandVecEquiv_apply (f : MeasureTheory.Lp H ⊤ μ) (k : LInfSpec μ) :
    gelfandVecEquiv μ H f k =
      ∑ i : Fin (Module.finrank ℝ H),
        gelfandRealEquiv μ (lpCoord μ H i f) k • stdOrthonormalBasis ℝ H i :=
  gelfandVecFun_apply μ H f k

private theorem gelfandRealEquiv_lpCoord_eq_inner (f : MeasureTheory.Lp H ⊤ μ)
    (i : Fin (Module.finrank ℝ H)) (k : LInfSpec μ) :
    gelfandRealEquiv μ (lpCoord μ H i f) k =
      inner ℝ (stdOrthonormalBasis ℝ H i) (gelfandVecEquiv μ H f k) := by
  rw [gelfandVecEquiv_apply μ H f k, inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, (stdOrthonormalBasis ℝ H).orthonormal.1 i,
      one_pow, mul_one]
  · intro m _ hmi
    rw [inner_smul_right, (stdOrthonormalBasis ℝ H).orthonormal.2 hmi.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

end LInfVectorLift

/-! ### Private Lie Algebra Characterization `Z(L_∞(μ, H)) = {M_L}` -/

section LInfLieAlgebra

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem isLinftySkewMultiplier_of_numericalRadius_eq_zero
    [CompleteSpace H] [FiniteDimensional ℝ H]
    (S : MeasureTheory.Lp H ⊤ μ →L[ℝ] MeasureTheory.Lp H ⊤ μ)
    (hSv : numericalRadius S = 0) :
    IsLinftySkewMultiplier μ S := by
  have hKv : numericalRadius (conjOperator (gelfandVecEquiv μ H) S) = 0 := by
    rw [numericalRadius_conjOperator, hSv]
  obtain ⟨L, ⟨C₀, hCL₀⟩, hLsot, hLskew, hSact⟩ :=
    (cl06_lie_algebra (K := LInfSpec μ) (H := H) (conjOperator (gelfandVecEquiv μ H) S)).mp hKv
  let C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hCL : ∀ k, ‖L k‖ ≤ C := fun k => (hCL₀ k).trans (le_max_left _ _)
  let Lij : Fin (Module.finrank ℝ H) → Fin (Module.finrank ℝ H) → MeasureTheory.Lp ℝ ⊤ μ :=
    fun i j =>
      (gelfandRealEquiv μ).symm
        ⟨fun k => inner ℝ (stdOrthonormalBasis ℝ H i) (L k (stdOrthonormalBasis ℝ H j)),
          (InnerProductSpace.toDual ℝ H (stdOrthonormalBasis ℝ H i)).continuous.comp
            (hLsot (stdOrthonormalBasis ℝ H j))⟩
  let rawEntry : Fin (Module.finrank ℝ H) → Fin (Module.finrank ℝ H) → Ω → ℝ := fun i j =>
    (MeasureTheory.Lp.aestronglyMeasurable (Lij i j)).mk (Lij i j)
  have hraw_sm : ∀ i j, MeasureTheory.StronglyMeasurable (rawEntry i j) := fun i j =>
    (MeasureTheory.Lp.aestronglyMeasurable (Lij i j)).stronglyMeasurable_mk
  have hraw_ae : ∀ i j, (Lij i j : Ω → ℝ) =ᵐ[μ] rawEntry i j := fun i j =>
    (MeasureTheory.Lp.aestronglyMeasurable (Lij i j)).ae_eq_mk
  let Mraw : Ω → (H →L[ℝ] H) := fun t =>
    ∑ i : Fin (Module.finrank ℝ H), ∑ j : Fin (Module.finrank ℝ H),
      (rawEntry i j t) •
        ((InnerProductSpace.toDual ℝ H (stdOrthonormalBasis ℝ H j)).smulRight
          (stdOrthonormalBasis ℝ H i))
  have hMraw_sm : MeasureTheory.StronglyMeasurable Mraw :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ =>
      Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ =>
        (hraw_sm i j).smul_const
          ((InnerProductSpace.toDual ℝ H (stdOrthonormalBasis ℝ H j)).smulRight
            (stdOrthonormalBasis ℝ H i))
  let Lskew_raw : Ω → (H →L[ℝ] H) := fun t => skewPart (Mraw t)
  have hLskew_sm : MeasureTheory.StronglyMeasurable Lskew_raw := by
    have hcont : Continuous (fun A : H →L[ℝ] H => skewPart A) := by
      unfold skewPart
      exact (continuous_id.sub
        (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H) (F := H)).continuous).const_smul (1 / 2 : ℝ)
    exact hcont.comp_stronglyMeasurable hMraw_sm
  let Lfield : Ω → (H →L[ℝ] H) := {t | ‖Lskew_raw t‖ ≤ C}.indicator Lskew_raw
  have hLfield_sm : MeasureTheory.StronglyMeasurable Lfield :=
    hLskew_sm.indicator ((continuous_norm.comp_stronglyMeasurable hLskew_sm).measurable measurableSet_Iic)
  have hLij_skew : ∀ i j : Fin (Module.finrank ℝ H), Lij i j = -Lij j i := fun i j => by
    apply (gelfandRealEquiv μ).injective
    dsimp only [Lij]
    rw [map_neg, (gelfandRealEquiv μ).apply_symm_apply, (gelfandRealEquiv μ).apply_symm_apply]
    ext k
    change inner ℝ (stdOrthonormalBasis ℝ H i) (L k (stdOrthonormalBasis ℝ H j)) =
      -inner ℝ (stdOrthonormalBasis ℝ H j) (L k (stdOrthonormalBasis ℝ H i))
    rw [hLskew k (stdOrthonormalBasis ℝ H i) (stdOrthonormalBasis ℝ H j),
      real_inner_comm (stdOrthonormalBasis ℝ H j) (L k (stdOrthonormalBasis ℝ H i))]
  have hMraw_skew_ae : ∀ᵐ t ∂μ, Mraw t = Lskew_raw t := by
    have hall : ∀ᵐ t ∂μ, ∀ i j : Fin (Module.finrank ℝ H), rawEntry i j t = -rawEntry j i t :=
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => by
        filter_upwards [hraw_ae i j, hraw_ae j i,
          show (Lij i j : Ω → ℝ) =ᵐ[μ] (-Lij j i : MeasureTheory.Lp ℝ ⊤ μ) from by rw [hLij_skew i j],
          MeasureTheory.Lp.coeFn_neg (Lij j i)] with t h1 h2 h3 h4
        rw [← h1, h3, h4, Pi.neg_apply, h2]
    filter_upwards [hall] with t ht
    have hsk : IsSkewAdjoint (Mraw t) := fun u v => by
      have h1 : ∀ x y : H, inner ℝ x (Mraw t y) =
          ∑ i : Fin (Module.finrank ℝ H), ∑ j : Fin (Module.finrank ℝ H),
            rawEntry i j t * inner ℝ (stdOrthonormalBasis ℝ H i) x *
              inner ℝ (stdOrthonormalBasis ℝ H j) y := fun x y => by
        dsimp only [Mraw]
        simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
          inner_sum, inner_smul_right]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [real_inner_comm x (stdOrthonormalBasis ℝ H i)]; ring
      calc inner ℝ u (Mraw t v)
          = ∑ i : Fin (Module.finrank ℝ H), ∑ j : Fin (Module.finrank ℝ H),
              rawEntry i j t * inner ℝ (stdOrthonormalBasis ℝ H i) u *
                inner ℝ (stdOrthonormalBasis ℝ H j) v := h1 u v
        _ = ∑ j : Fin (Module.finrank ℝ H), ∑ i : Fin (Module.finrank ℝ H),
              rawEntry i j t * inner ℝ (stdOrthonormalBasis ℝ H i) u *
                inner ℝ (stdOrthonormalBasis ℝ H j) v := Finset.sum_comm
        _ = ∑ j : Fin (Module.finrank ℝ H),
              -(∑ i : Fin (Module.finrank ℝ H),
                rawEntry j i t * inner ℝ (stdOrthonormalBasis ℝ H j) v *
                  inner ℝ (stdOrthonormalBasis ℝ H i) u) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => by rw [ht i j]; ring
        _ = -(∑ j : Fin (Module.finrank ℝ H), ∑ i : Fin (Module.finrank ℝ H),
              rawEntry j i t * inner ℝ (stdOrthonormalBasis ℝ H j) v *
                inner ℝ (stdOrthonormalBasis ℝ H i) u) := by
            rw [← Finset.sum_neg_distrib]
        _ = -inner ℝ v (Mraw t u) := by rw [h1 v u]
        _ = -inner ℝ (Mraw t u) v := by rw [real_inner_comm v (Mraw t u)]
    exact (skewPart_eq_self_of_isSkewAdjoint hsk).symm
  have hS_Mraw : ∀ f : MeasureTheory.Lp H ⊤ μ, (S f : Ω → H) =ᵐ[μ] fun t => Mraw t (f t) := by
    intro f
    have hcoord_Sf : ∀ i : Fin (Module.finrank ℝ H), lpCoord μ H i (S f) =
        ∑ j : Fin (Module.finrank ℝ H), lpTopMulR (Lij i j) (lpCoord μ H j f) := by
      intro i
      apply (gelfandRealEquiv μ).injective
      rw [map_sum]
      ext k
      have h1 := gelfandRealEquiv_lpCoord_eq_inner μ H (S f) i k
      have h2 : gelfandVecEquiv μ H (S f) k = L k (gelfandVecEquiv μ H f k) := by
        have hconj := hSact (gelfandVecEquiv μ H f) k
        change gelfandVecEquiv μ H (S ((gelfandVecEquiv μ H).symm (gelfandVecEquiv μ H f))) k =
          L k (gelfandVecEquiv μ H f k) at hconj
        rwa [(gelfandVecEquiv μ H).symm_apply_apply] at hconj
      rw [h1, h2, gelfandVecEquiv_apply μ H f k, map_sum, inner_sum,
        ContinuousMap.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, inner_smul_right, gelfandRealEquiv_mul μ (Lij i j) (lpCoord μ H j f)]
      change gelfandRealEquiv μ (lpCoord μ H j f) k *
          inner ℝ (stdOrthonormalBasis ℝ H i) (L k (stdOrthonormalBasis ℝ H j)) =
        gelfandRealEquiv μ (Lij i j) k * gelfandRealEquiv μ (lpCoord μ H j f) k
      dsimp only [Lij]
      rw [(gelfandRealEquiv μ).apply_symm_apply, ContinuousMap.coe_mk]
      exact mul_comm _ _
    have hall_coord : ∀ᵐ t ∂μ, ∀ i : Fin (Module.finrank ℝ H),
        inner ℝ (stdOrthonormalBasis ℝ H i) (S f t) =
          ∑ j : Fin (Module.finrank ℝ H),
            rawEntry i j t * inner ℝ (stdOrthonormalBasis ℝ H j) (f t) :=
      Filter.eventually_all.mpr fun i => by
        filter_upwards [lpCoord_coeFn μ H i (S f),
          show (lpCoord μ H i (S f) : Ω → ℝ) =ᵐ[μ]
              (⇑(∑ j : Fin (Module.finrank ℝ H), lpTopMulR (Lij i j) (lpCoord μ H j f)) : Ω → ℝ) from
            by rw [hcoord_Sf i],
          lpTop_sum_coeFn Finset.univ (fun j => lpTopMulR (Lij i j) (lpCoord μ H j f)),
          Filter.eventually_all.mpr fun j => lpTopMulR_coeFn (Lij i j) (lpCoord μ H j f),
          Filter.eventually_all.mpr fun j => hraw_ae i j,
          Filter.eventually_all.mpr fun j => lpCoord_coeFn μ H j f] with t hcS hceq hsum hm hr hcf
        rw [← hcS, hceq, hsum]
        refine Finset.sum_congr rfl fun j _ => by rw [hm j, hr j, hcf j]
    filter_upwards [hall_coord] with t ht
    conv_lhs => rw [← (stdOrthonormalBasis ℝ H).sum_repr' (S f t)]
    simp only [ht, Mraw, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
      InnerProductSpace.toDual_apply_apply, Finset.sum_smul, smul_smul]
  have hMraw_norm_ae : ∀ᵐ t ∂μ, ‖Mraw t‖ ≤ C := by
    have hvec : ∀ v : H, ∀ᵐ t ∂μ, ‖Mraw t v‖ ≤ C * ‖v‖ := fun v => by
      let fv : MeasureTheory.Lp H ⊤ μ := (MeasureTheory.memLp_top_const v).toLp (fun _ => v)
      have hSfv : ‖S fv‖ ≤ C * ‖v‖ := by
        rw [← (gelfandVecEquiv μ H).norm_map (S fv)]
        have hΨSfv : gelfandVecEquiv μ H (S fv) =
            (conjOperator (gelfandVecEquiv μ H) S) (gelfandVecEquiv μ H fv) := by
          change gelfandVecEquiv μ H (S fv) =
            gelfandVecEquiv μ H (S ((gelfandVecEquiv μ H).symm (gelfandVecEquiv μ H fv)))
          rw [(gelfandVecEquiv μ H).symm_apply_apply]
        rw [hΨSfv, ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg v))]
        intro k
        rw [hSact (gelfandVecEquiv μ H fv) k]
        have hΨfv_norm : ‖gelfandVecEquiv μ H fv k‖ ≤ ‖v‖ := by
          refine (ContinuousMap.norm_coe_le_norm (gelfandVecEquiv μ H fv) k).trans ?_
          rw [(gelfandVecEquiv μ H).norm_map]
          refine lpTop_norm_le_of_ae (norm_nonneg v) ?_
          exact (MeasureTheory.MemLp.coeFn_toLp (MeasureTheory.memLp_top_const v)).mono fun t ht =>
            le_of_eq (congrArg norm ht)
        exact ((L k).le_opNorm _).trans (mul_le_mul (hCL k) hΨfv_norm (norm_nonneg _) hC)
      filter_upwards [hS_Mraw fv, lpTop_ae_norm_le (S fv),
        MeasureTheory.MemLp.coeFn_toLp (MeasureTheory.memLp_top_const v)] with t h1 h2 h3
      have h3' : fv t = v := h3
      rw [h3'] at h1
      rw [← h1]
      exact h2.trans hSfv
    obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense H
    have hall : ∀ᵐ t ∂μ, ∀ v ∈ D, ‖Mraw t v‖ ≤ C * ‖v‖ :=
      (MeasureTheory.ae_ball_iff hDcount).mpr fun v _ => hvec v
    filter_upwards [hall] with t ht
    refine ContinuousLinearMap.opNorm_le_bound (Mraw t) hC fun v => ?_
    have hcl : IsClosed {w : H | ‖Mraw t w‖ ≤ C * ‖w‖} :=
      isClosed_le (Mraw t).continuous.norm (continuous_const.mul continuous_norm)
    exact hcl.closure_subset_iff.mpr (fun w hw => ht w hw) (hDdense v)
  refine ⟨C, hC, Lfield, hLfield_sm, fun t => ?_, fun f => ?_⟩
  · dsimp only [Lfield]
    by_cases h : ‖Lskew_raw t‖ ≤ C
    · have hmem : t ∈ {s : Ω | ‖Lskew_raw s‖ ≤ C} := h
      rw [Set.indicator_of_mem hmem]
      exact ⟨isSkewAdjoint_skewPart _, h⟩
    · have hnmem : t ∉ {s : Ω | ‖Lskew_raw s‖ ≤ C} := h
      rw [Set.indicator_of_notMem hnmem]
      exact ⟨fun _ _ => by simp, by rw [norm_zero]; exact hC⟩
  · filter_upwards [hS_Mraw f, hMraw_skew_ae, hMraw_norm_ae] with t h1 h2 h3
    dsimp only [Lfield]
    rw [h1, h2]
    have hmem : t ∈ {s : Ω | ‖Lskew_raw s‖ ≤ C} := by
      change ‖Lskew_raw t‖ ≤ C; rw [← h2]; exact h3
    rw [Set.indicator_of_mem hmem]

private theorem numericalRadius_eq_zero_of_isLinftySkewMultiplier
    (S : MeasureTheory.Lp H ⊤ μ →L[ℝ] MeasureTheory.Lp H ⊤ μ)
    (hS : IsLinftySkewMultiplier μ S) :
    numericalRadius S = 0 := by
  rcases hS with ⟨C, hC, L, _, hL, hSact⟩
  have hpm : ∀ (σ : ℝ), |σ| = 1 → ∀ (s : ℝ), 0 < s →
      ‖ContinuousLinearMap.id ℝ (MeasureTheory.Lp H ⊤ μ) + (σ * s) • S‖ ≤
        Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) := by
    intro σ hσ s hs
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f => ?_
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply]
    refine lpTop_norm_le_of_ae (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f)) ?_
    filter_upwards [MeasureTheory.Lp.coeFn_add f ((σ * s) • S f),
      MeasureTheory.Lp.coeFn_smul (σ * s) (S f), hSact f, lpTop_ae_norm_le f] with t hadd hsm hSf hf
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, hSf]
    have hsq : ‖f t + (σ * s) • L t (f t)‖ ^ 2 ≤ (1 + C ^ 2 * s ^ 2) * ‖f t‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_pos hs,
        inner_smul_right, inner_self_eq_zero_of_isSkewAdjoint (hL t).1 (f t), mul_zero, mul_zero,
        add_zero, mul_pow]
      have hLle : ‖L t (f t)‖ ≤ C * ‖f t‖ :=
        ((L t).le_opNorm (f t)).trans (mul_le_mul_of_nonneg_right (hL t).2 (norm_nonneg _))
      have hLsq : ‖L t (f t)‖ ^ 2 ≤ (C * ‖f t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hLle 2
      nlinarith [sq_nonneg s]
    calc ‖f t + (σ * s) • L t (f t)‖ = Real.sqrt (‖f t + (σ * s) • L t (f t)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖f t‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖f t‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
      _ ≤ Real.sqrt (1 + 2 * 0 * s + C ^ 2 * s ^ 2) * ‖f‖ :=
          mul_le_mul_of_nonneg_left hf (Real.sqrt_nonneg _)
  exact le_antisymm
    (numericalRadius_le_of_norm_id_add_smul_le le_rfl (sq_nonneg C)
      (fun s hs => by simpa using hpm 1 (by norm_num) s hs)
      (fun s hs => by
        have h := hpm (-1) (by norm_num) s hs
        have heq : ContinuousLinearMap.id ℝ (MeasureTheory.Lp H ⊤ μ) + (-1 * s) • S =
            ContinuousLinearMap.id ℝ (MeasureTheory.Lp H ⊤ μ) - s • S := by
          refine ContinuousLinearMap.ext fun f => ?_
          rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
            ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
            MeasureTheory.Lp.ext_iff]
          filter_upwards [MeasureTheory.Lp.coeFn_add f ((-1 * s) • S f),
            MeasureTheory.Lp.coeFn_sub f (s • S f),
            MeasureTheory.Lp.coeFn_smul (-1 * s) (S f), MeasureTheory.Lp.coeFn_smul s (S f)] with t h1 h2 h3 h4
          rw [h1, h2, Pi.add_apply, Pi.sub_apply, h3, h4, Pi.smul_apply, Pi.smul_apply,
            neg_one_mul, neg_smul, sub_eq_add_neg]
        rwa [heq] at h))
    (numericalRadius_nonneg S)

end LInfLieAlgebra

/-! ### Corollary 3.3 (`CL-02(3)`): Sharp Second Numerical Index of σ-Finite `L_∞(μ, H)` -/

/-- Corollary 3.3 (`CL-02(3)`): for every σ-finite positive measure space `(Ω, Σ, μ)` with
`2 ≤ Module.rank ℝ (Lp ℝ ⊤ μ)` and every finite-dimensional real Hilbert space `H` with
`2 ≤ Module.rank ℝ H`, proves (using the internal Gelfand-space linear isometric equivalence
`L_∞(μ, H) ≃ₗᵢ[ℝ] C(K_μ, H)` for a compact Hausdorff extremally disconnected `K_μ` with
`Nontrivial K_μ` as a proof ingredient):
1. There exists a contractive real-linear projection `P : L(L_∞(μ, H)) → Z(L_∞(μ, H))` with
   `‖T - P T‖ ≤ √(343/243) * v(T)`,
2. `n'(L_∞(μ, H)) = √(243/343)`,
3. `Z(L_∞(μ, H)) = {M_L : L ∈ L_∞(μ, L_skew(H))}`. -/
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
  haveI : Nontrivial (LInfC μ) := lInfC_nontrivial_of_rank_ge_two hLinf
  haveI : ExtremallyDisconnected (LInfSpec μ) := extremallyDisconnected_lInfSpec μ
  have hntK : Nontrivial (LInfSpec μ) := lInfSpec_nontrivial_of_rank_ge_two hLinf
  let Ψ : MeasureTheory.Lp H ⊤ μ ≃ₗᵢ[ℝ] C(LInfSpec μ, H) := gelfandVecEquiv μ H
  obtain ⟨⟨PK, hPKnorm, hPKv, hPKfix, hPKres⟩, hKidx⟩ :=
    cl02_extremally_disconnected (K := LInfSpec μ) (H := H) hH
  let P : (MeasureTheory.Lp H ⊤ μ →L[ℝ] MeasureTheory.Lp H ⊤ μ) →L[ℝ]
      (MeasureTheory.Lp H ⊤ μ →L[ℝ] MeasureTheory.Lp H ⊤ μ) :=
    ((conjOperator Ψ).symm : _ →L[ℝ] _).comp (PK.comp (conjOperator Ψ : _ →L[ℝ] _))
  refine ⟨⟨P, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro T
    change ‖(conjOperator Ψ).symm (PK (conjOperator Ψ T))‖ ≤ ‖T‖
    rw [LinearIsometryEquiv.norm_map]
    exact (hPKnorm _).trans_eq (LinearIsometryEquiv.norm_map (conjOperator Ψ) T)
  · intro T
    change numericalRadius ((conjOperator Ψ).symm (PK (conjOperator Ψ T))) = 0
    rw [← numericalRadius_conjOperator Ψ, LinearIsometryEquiv.apply_symm_apply]
    exact hPKv _
  · intro S hSv
    change (conjOperator Ψ).symm (PK (conjOperator Ψ S)) = S
    rw [hPKfix (conjOperator Ψ S) (by rw [numericalRadius_conjOperator, hSv]),
      LinearIsometryEquiv.symm_apply_apply]
  · intro T
    have h1 : T - P T = (conjOperator Ψ).symm (conjOperator Ψ T - PK (conjOperator Ψ T)) := by
      rw [map_sub, LinearIsometryEquiv.symm_apply_apply]; rfl
    rw [h1, LinearIsometryEquiv.norm_map, ← numericalRadius_conjOperator Ψ T]
    exact hPKres (conjOperator Ψ T)
  · rw [secondNumericalIndex_congr Ψ]
    exact hKidx hntK
  · intro S
    exact ⟨isLinftySkewMultiplier_of_numericalRadius_eq_zero S,
      numericalRadius_eq_zero_of_isLinftySkewMultiplier S⟩

/-- Corollary 4.4(2) / `CL-02(3)` complex specialization: for every σ-finite positive measure
space `(Ω, Σ, μ)` with `2 ≤ Module.rank ℝ (Lp ℝ ⊤ μ)`, `n'(L_∞(μ, ℂ)_ℝ) = √(243/343)`. -/
theorem cl02_complex_Linfty {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.SigmaFinite μ]
    (hLinf : (2 : Cardinal) ≤ Module.rank ℝ (MeasureTheory.Lp ℝ ⊤ μ)) :
    secondNumericalIndex (MeasureTheory.Lp ℂ ⊤ μ) = Real.sqrt (243 / 343) := by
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
  exact (cl02_Linfty_sigmaFinite hC hLinf).2.1

end SecondNumericalIndexHilbertFunctionSpaces
