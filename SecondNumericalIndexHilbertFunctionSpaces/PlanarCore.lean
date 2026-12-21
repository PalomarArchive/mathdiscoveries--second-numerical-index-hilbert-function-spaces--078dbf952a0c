/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SecondNumericalIndexHilbertFunctionSpaces.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Self-Contained Lemma Package 1: Planar Inequality, Hilbert Row Lemma, and Rank-2 Witness

Establishes unconditionally (crediting the sharp constant `c = √(243/343) = 9√21/49` and
planar extremal decomposition of `Hughes2026HilbertSum`, `doi:10.5281/zenodo.24748512`):
- Lemma 1.1: scalar rational identity `343/243 - G(r) ≥ 0` on `[0, 1]` with unique equality at `r = 1/3`;
- Lemma 1.2: planar quadratic-plus-linear row inequality with sharp constant `√(343/243)`;
- Lemma 1.3: arbitrary-dimension Hilbert row/column seminorm inequality (`2 ≤ Module.rank ℝ H`);
- Lemma 1.4: rank-2 operator `rank2Op e₁ e₂` satisfying the skew-invariant lower bound
  `‖(rank2Op e₁ e₂ - K) u‖ + 8 |⟪e₂, u⟫| ≥ 7 √(7/3)` (`rank2Op_skew_lower`), used inside the full
  coupled two-coordinate witness (which has numerical radius `v ≤ 9`, quotient-norm floor
  `7 √(7/3)`, and ratio `9 / (7 √(7/3)) = √(243/343)`).
-/

@[expose] public section

namespace SecondNumericalIndexHilbertFunctionSpaces

namespace PlanarCore

/-! ### Lemma 1.1: Scalar Rational Identity and Axial Objective -/

/-- The perpendicular eigenvalue of the normalized axial quadratic. -/
noncomputable def axialEigenvalue (r : ℝ) : ℝ := (1 + 2 * r - r ^ 2) / 2

/-- The row objective at axial coordinate `t`. -/
noncomputable def axialObjective (r t : ℝ) : ℝ :=
  let a := axialEigenvalue r
  Real.sqrt (a ^ 2 - (a ^ 2 - r ^ 4) * t ^ 2) + (1 - r ^ 2) * |t|

private theorem ellipse_bound (a b d t : ℝ) (hd : 0 < d) (hrad : 0 ≤ a ^ 2 - d * t ^ 2) :
    (Real.sqrt (a ^ 2 - d * t ^ 2) + b * |t|) ^ 2 ≤ a ^ 2 * (d + b ^ 2) / d := by
  let x := Real.sqrt (a ^ 2 - d * t ^ 2)
  have hx : x ^ 2 = a ^ 2 - d * |t| ^ 2 := by
    rw [sq_abs]
    exact Real.sq_sqrt hrad
  change (x + b * |t|) ^ 2 ≤ _
  apply (le_div_iff₀ hd).2
  have h : a ^ 2 * (d + b ^ 2) - (x + b * |t|) ^ 2 * d = (b * x - d * |t|) ^ 2 := by
    linear_combination -(d + b ^ 2) * hx
  linarith only [h, sq_nonneg (b * x - d * |t|)]

theorem axial_cubic_pos {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    0 < 27 * r ^ 3 - 225 * r ^ 2 + 441 * r + 157 := by
  nlinarith only [pow_nonneg h0 3, mul_nonneg h0 (sub_nonneg.mpr h1), h0]

theorem scalar_rational_identity {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    343 / 243 - (5 - r) * (r ^ 2 - 2 * r - 1) ^ 2 / (4 * (3 * r + 1)) =
      (3 * r - 1) ^ 2 * (27 * r ^ 3 - 225 * r ^ 2 + 441 * r + 157) / (972 * (3 * r + 1)) ∧
    0 ≤ (3 * r - 1) ^ 2 * (27 * r ^ 3 - 225 * r ^ 2 + 441 * r + 157) / (972 * (3 * r + 1)) := by
  have hden : 0 < 3 * r + 1 := by linarith
  refine ⟨?_, ?_⟩
  · field_simp [hden.ne']
    ring
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (axial_cubic_pos h0 h1).le) (by positivity)

theorem axial_envelope_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (5 - r) * (r ^ 2 - 2 * r - 1) ^ 2 / (4 * (3 * r + 1)) ≤ 343 / 243 := by
  have ⟨heq, hnn⟩ := scalar_rational_identity h0 h1
  linarith

theorem axial_objective_le {r t : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (ht : |t| ≤ 1) :
    axialObjective r t ≤ Real.sqrt (343 / 243) := by
  by_cases he : r = 1
  · subst r
    calc axialObjective 1 t = 1 := by norm_num [axialObjective, axialEigenvalue]
      _ ≤ _ := Real.le_sqrt_of_sq_le (by norm_num)
  have hr : r < 1 := lt_of_le_of_ne h1 he
  let a := axialEigenvalue r
  let d := a ^ 2 - r ^ 4
  have ham : 0 < a - r ^ 2 := by
    have hi : a - r ^ 2 = (1 - r) * (1 + 3 * r) / 2 := by dsimp [a, axialEigenvalue]; ring
    rw [hi]
    have : 0 < 1 - r := sub_pos.mpr hr
    positivity
  have hap : 0 < a + r ^ 2 := by linarith only [ham, sq_nonneg r]
  have hd : 0 < d := by
    have : d = (a - r ^ 2) * (a + r ^ 2) := by dsimp [d]; ring
    rw [this]
    exact mul_pos ham hap
  have ht' : t ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hrad : 0 ≤ a ^ 2 - d * t ^ 2 := by
    have hd' : d = a ^ 2 - r ^ 4 := rfl
    linarith only [mul_le_mul_of_nonneg_left ht' hd.le, hd', pow_nonneg h0 4]
  have hb := ellipse_bound a (1 - r ^ 2) d t hd hrad
  have hratio : a ^ 2 * (d + (1 - r ^ 2) ^ 2) / d =
      (5 - r) * (r ^ 2 - 2 * r - 1) ^ 2 / (4 * (3 * r + 1)) := by
    apply (div_eq_div_iff hd.ne' (by positivity : (0 : ℝ) < 4 * (3 * r + 1)).ne').2
    dsimp [a, d, axialEigenvalue]
    ring
  rw [hratio] at hb
  have hsq := hb.trans (axial_envelope_le h0 h1)
  change Real.sqrt (a ^ 2 - d * t ^ 2) + (1 - r ^ 2) * |t| ≤ _
  exact Real.le_sqrt_of_sq_le hsq

theorem axial_parameters {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let r := (1 - c) / (1 + c)
    let k := 2 / (1 + c) ^ 2
    0 ≤ r ∧ r ≤ 1 ∧ 1 - k * c ^ 2 = axialEigenvalue r ∧
      1 - k * c ^ 2 - k = -r ^ 2 ∧ 2 * k * c = 1 - r ^ 2 := by
  dsimp only
  have hpos : 0 < 1 + c := by linarith
  refine ⟨div_nonneg (sub_nonneg.mpr hc1) hpos.le,
    (div_le_iff₀ hpos).2 (by linarith), ?_, ?_, ?_⟩
  all_goals try unfold axialEigenvalue
  all_goals field_simp [hpos.ne']
  all_goals ring

theorem axial_row_le {r x y : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hxy : x ^ 2 + y ^ 2 = 1) :
    Real.sqrt ((-r ^ 2 * x) ^ 2 + (axialEigenvalue r * y) ^ 2) +
      |(1 - r ^ 2) * x| ≤ Real.sqrt (343 / 243) := by
  have hx : |x| ≤ 1 := (abs_le).2 ⟨by nlinarith [sq_nonneg (x + 1), sq_nonneg y],
    by nlinarith [sq_nonneg (x - 1), sq_nonneg y]⟩
  have hb : 0 ≤ 1 - r ^ 2 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have he : (-r ^ 2 * x) ^ 2 + (axialEigenvalue r * y) ^ 2 =
      (axialEigenvalue r) ^ 2 - ((axialEigenvalue r) ^ 2 - r ^ 4) * x ^ 2 := by
    linear_combination (axialEigenvalue r) ^ 2 * hxy
  rw [he, abs_mul, abs_of_nonneg hb]
  exact axial_objective_le h0 h1 hx

/-! ### Lemma 1.2: Planar Trigonometric Row Inequality -/

private theorem cone_boundary (a b d x y s : ℝ)
    (hu : x ^ 2 + y ^ 2 = 1) (ha : Real.sqrt (b ^ 2 + d ^ 2) ≤ a)
    (hv : 0 < a + b * x + d * y)
    (hs : s = (a ^ 2 - b ^ 2 - d ^ 2) / (2 * (a + b * x + d * y))) :
    0 ≤ s ∧ 0 < a - s ∧ (a - s) ^ 2 = (b + s * x) ^ 2 + (d + s * y) ^ 2 := by
  have hrad : 0 ≤ b ^ 2 + d ^ 2 := by positivity
  have ha0 := (Real.sqrt_nonneg (b ^ 2 + d ^ 2)).trans ha
  have hnum : 0 ≤ a ^ 2 - b ^ 2 - d ^ 2 := by
    nlinarith only [Real.sq_sqrt hrad,
      mul_nonneg (sub_nonneg.mpr ha) (add_nonneg ha0 (Real.sqrt_nonneg (b ^ 2 + d ^ 2)))]
  have hden : 0 < 2 * (a + b * x + d * y) := by positivity
  have hmul := (eq_div_iff hden.ne').mp hs
  refine ⟨hs.symm ▸ div_nonneg hnum hden.le, ?_, ?_⟩
  · have hcircle : (b * x + d * y) ^ 2 + (b * y - d * x) ^ 2 = b ^ 2 + d ^ 2 := by
      calc (b * x + d * y) ^ 2 + (b * y - d * x) ^ 2 = (b ^ 2 + d ^ 2) * (x ^ 2 + y ^ 2) := by ring
        _ = b ^ 2 + d ^ 2 := by rw [hu, mul_one]
    by_contra h
    push Not at h
    have hh := mul_nonpos_of_nonpos_of_nonneg h hden.le
    nlinarith only [hh, hmul, hcircle, sq_pos_of_pos hv, sq_nonneg (b * y - d * x)]
  · linear_combination -hmul - s ^ 2 * hu

private theorem contact_factor (a b c d e : ℝ)
    (hcircle : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      0 ≤ a + b * x + c * y + d * x ^ 2 + e * x * y)
    (hcontact : a + b + d = 0) :
    c + e = 0 ∧
    (∀ x y : ℝ, a + b * x + c * y + d * x ^ 2 + e * x * y =
      (1 - x) * (a - d * x + c * y)) ∧
    (∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → 0 ≤ a - d * x + c * y) := by
  let f := fun t : ℝ ↦ a + b * Real.cos t + c * Real.sin t +
    d * (Real.cos t) ^ 2 + e * Real.cos t * Real.sin t
  have hmin : IsLocalMin f 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have h := hcircle (Real.cos t) (Real.sin t) (Real.cos_sq_add_sin_sq t)
    simpa [f, hcontact] using h
  have hcos : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  have hsin : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have hderiv : HasDerivAt f (c + e) 0 := by
    have hd := ((((hasDerivAt_const 0 a).add (hcos.const_mul b)).add
      (hsin.const_mul c)).add ((hcos.mul hcos).const_mul d)).add
      ((hcos.const_mul e).mul hsin)
    simpa [f, Pi.add_def, Pi.mul_def, pow_two] using hd
  have ht := hmin.hasDerivAt_eq_zero hderiv
  have hf : ∀ x y : ℝ, a + b * x + c * y + d * x ^ 2 + e * x * y =
      (1 - x) * (a - d * x + c * y) := by
    intro x y
    linear_combination x * hcontact + x * y * ht
  refine ⟨ht, hf, ?_⟩
  intro x y hxy
  have haway : ∀ X Y : ℝ, X ^ 2 + Y ^ 2 = 1 → X < 1 → 0 ≤ a - d * X + c * Y := by
    intro X Y hc hX
    exact nonneg_of_mul_nonneg_right ((hf X Y) ▸ hcircle X Y hc) (by linarith)
  by_cases hx : x < 1
  · exact haway x y hxy hx
  have hx1 : x = 1 := by nlinarith [sq_nonneg (x - 1), sq_nonneg y]
  have hy0 : y = 0 := by
    apply sq_eq_zero_iff.mp
    rw [hx1] at hxy
    linarith
  subst x
  subst y
  have lim : Filter.Tendsto (fun t : ℝ ↦ a - d * Real.cos t + c * Real.sin t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (a - d * 1 + c * 0)) := by
    have hc : Continuous (fun t : ℝ ↦ a - d * Real.cos t + c * Real.sin t) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos)] with t ht0 htp
  exact haway _ _ (Real.cos_sq_add_sin_sq t)
    (by
      have hlt : Real.cos t < Real.cos 0 :=
        Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (le_of_lt htp) ht0
      simpa using hlt)

/-- Cartesian coordinates on the real Euclidean unit circle. -/
structure Point where
  x : ℝ
  y : ℝ
  unit_sq : x ^ 2 + y ^ 2 = 1

def dot (u z : Point) : ℝ := u.x * z.x + u.y * z.y

def det (u z : Point) : ℝ := u.x * z.y - u.y * z.x

def edge (u z : Point) : ℝ := 1 - dot u z

def opposite (u : Point) : Point :=
  ⟨-u.x, -u.y, by simpa using u.unit_sq⟩

private theorem dot_det_sq (e z : Point) : dot e z ^ 2 + det e z ^ 2 = 1 := by
  unfold dot det
  linear_combination (z.x ^ 2 + z.y ^ 2) * e.unit_sq + z.unit_sq

private theorem dot_bounds (u z : Point) : -1 ≤ dot u z ∧ dot u z ≤ 1 := by
  have h := dot_det_sq u z
  constructor <;> nlinarith [sq_nonneg (det u z)]

private theorem edge_nonneg (u z : Point) : 0 ≤ edge u z := sub_nonneg.mpr (dot_bounds u z).2

@[simp] private theorem edge_self (u : Point) : edge u u = 0 := by
  unfold edge dot
  nlinarith [u.unit_sq]

@[simp] private theorem dot_opposite (u : Point) : dot u (opposite u) = -1 := by
  unfold dot opposite
  dsimp
  nlinarith [u.unit_sq]

private theorem dot_in_frame (u e z : Point) :
    dot u z = dot e u * dot e z + det e u * det e z := by
  unfold dot det
  linear_combination -(u.x * z.x + u.y * z.y) * e.unit_sq

private theorem exists_axis (u w : Point) : ∃ e : Point,
    0 ≤ dot e u ∧ dot e w = dot e u ∧ det e w = -det e u := by
  let a := u.x + w.x
  let b := u.y + w.y
  let r := Real.sqrt (a ^ 2 + b ^ 2)
  have hr : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hz : r = 0
  · rw [hz] at hr
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    dsimp [a] at ha
    dsimp [b] at hb
    refine ⟨⟨-u.y, u.x, by nlinarith [u.unit_sq]⟩, ?_, ?_, ?_⟩
    · unfold dot; dsimp; nlinarith
    · unfold dot; dsimp; linear_combination -u.y * ha + u.x * hb
    · unfold det; dsimp; linear_combination -u.x * ha - u.y * hb
  · have hp : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
    let e : Point := ⟨a / r, b / r, by field_simp [hz]; nlinarith [hr]⟩
    have hd : (a * u.x + b * u.y) = r ^ 2 / 2 := by
      dsimp [a, b] at *
      linear_combination (u.unit_sq - w.unit_sq - hr) / 2
    refine ⟨e, ?_, ?_, ?_⟩
    · change 0 ≤ a / r * u.x + b / r * u.y
      rw [show a / r * u.x + b / r * u.y = (a * u.x + b * u.y) / r by ring]
      exact div_nonneg (by rw [hd]; positivity) hp.le
    · change a / r * w.x + b / r * w.y = a / r * u.x + b / r * u.y
      field_simp [hz]
      dsimp [a, b]
      linear_combination w.unit_sq - u.unit_sq
    · change a / r * w.y - b / r * w.x = -(a / r * u.y - b / r * u.x)
      field_simp [hz]
      dsimp [a, b]
      ring

private theorem exists_edge_square (u w : Point) :
    ∃ (e : Point) (c : ℝ), 0 ≤ c ∧ c ≤ 1 ∧
      ∀ z : Point, edge u z * edge w z = (dot e z - c) ^ 2 := by
  obtain ⟨e, hc, hd, ht⟩ := exists_axis u w
  refine ⟨e, dot e u, hc, (dot_bounds e u).2, ?_⟩
  intro z
  unfold edge
  rw [dot_in_frame u e z, dot_in_frame w e z, hd, ht]
  linear_combination -(det e z) ^ 2 * dot_det_sq e u +
    ((dot e u) ^ 2 - 1) * dot_det_sq e z

private noncomputable def axialVal (e : Point) (c : ℝ) (z : Point) : ℝ :=
  1 - 2 * (dot e z - c) ^ 2 / (1 + c) ^ 2

private theorem axial_coefficient (e : Point) (c k : ℝ) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hl : ∀ z : Point, -1 ≤ 1 - k * (dot e z - c) ^ 2)
    (v : Point) (hv : 1 - k * (dot e v - c) ^ 2 = -1) :
    k * (1 + c) ^ 2 = 2 := by
  have he := hl (opposite e)
  rw [dot_opposite] at he
  obtain ⟨hlv, huv⟩ := dot_bounds e v
  have h : (dot e v - c) ^ 2 ≤ (1 + c) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + dot e v)
      (by linarith : 0 ≤ 1 + 2 * c - dot e v)]
  nlinarith [mul_le_mul_of_nonneg_left h hk]

private theorem split_of_shifted_defects (P : Point → ℝ) (u v w₁ w₂ : Point)
    (s t k₁ k₂ : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hb : ∀ z, -1 ≤ P z ∧ P z ≤ 1) (hu : P u = 1) (hv : P v = -1)
    (h₁ : ∀ z, 1 - P z - s * (edge u z * edge v z) = k₁ * (edge u z * edge w₁ z))
    (h₂ : ∀ z, 1 + P z - t * (edge u z * edge v z) = k₂ * (edge v z * edge w₂ z)) :
    ∃ (α : ℝ) (e₁ e₂ : Point) (c₁ c₂ : ℝ),
      0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ c₁ ∧ c₁ ≤ 1 ∧ 0 ≤ c₂ ∧ c₂ ≤ 1 ∧
      ∀ z, P z = α * axialVal e₁ c₁ z - (1 - α) * axialVal e₂ c₂ z := by
  obtain ⟨e₁, c₁, hc₁, hc₁', hf₁⟩ := exists_edge_square u w₁
  obtain ⟨e₂, c₂, hc₂, hc₂', hf₂⟩ := exists_edge_square v w₂
  let Q (z : Point) := edge u z * edge v z
  have hQ (z : Point) : 0 ≤ Q z := mul_nonneg (edge_nonneg _ _) (edge_nonneg _ _)
  have hp (z : Point) : P z + s * Q z = 1 - k₁ * (dot e₁ z - c₁) ^ 2 := by
    have h := h₁ z
    rw [hf₁ z] at h
    dsimp [Q]
    linarith
  have hm (z : Point) : -P z + t * Q z = 1 - k₂ * (dot e₂ z - c₂) ^ 2 := by
    have h := h₂ z
    rw [hf₂ z] at h
    dsimp [Q]
    linarith
  have hkv := axial_coefficient e₁ c₁ k₁ hc₁ hk₁
    (fun z => by rw [← hp]; linarith [(hb z).1, mul_nonneg hs (hQ z)])
    v (by rw [← hp]; simp [Q, hv])
  have hku := axial_coefficient e₂ c₂ k₂ hc₂ hk₂
    (fun z => by rw [← hm]; linarith [(hb z).2, mul_nonneg ht (hQ z)])
    u (by rw [← hm]; simp [Q, hu])
  have ha₁ (z : Point) : axialVal e₁ c₁ z = P z + s * Q z := by
    rw [hp]
    unfold axialVal
    field_simp [show 1 + c₁ ≠ 0 by linarith]
    linear_combination (dot e₁ z - c₁) ^ 2 * hkv
  have ha₂ (z : Point) : axialVal e₂ c₂ z = -P z + t * Q z := by
    rw [hm]
    unfold axialVal
    field_simp [show 1 + c₂ ≠ 0 by linarith]
    linear_combination (dot e₂ z - c₂) ^ 2 * hku
  by_cases hst : s + t = 0
  · have hz : s = 0 := by linarith
    exact ⟨1, e₁, e₂, c₁, c₂, by norm_num, by norm_num, hc₁, hc₁', hc₂, hc₂',
      fun z => by simp [ha₁, hz]⟩
  · have hpst : 0 < s + t := lt_of_le_of_ne (add_nonneg hs ht) (Ne.symm hst)
    refine ⟨t / (s + t), e₁, e₂, c₁, c₂, div_nonneg ht hpst.le, ?_, hc₁, hc₁', hc₂, hc₂', ?_⟩
    · exact (div_le_one hpst).mpr (by linarith)
    · intro z
      rw [ha₁, ha₂]
      field_simp [hst]
      ring

private theorem affine_minimum (a b d : ℝ) (h : ∀ z : Point, 0 ≤ a + b * z.x + d * z.y) :
    Real.sqrt (b ^ 2 + d ^ 2) ≤ a := by
  let r := Real.sqrt (b ^ 2 + d ^ 2)
  have hr : r ^ 2 = b ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hz : r = 0
  · have hb : b = 0 := by rw [hz] at hr; nlinarith [sq_nonneg d, sq_nonneg b]
    have h0 := h ⟨1, 0, by norm_num⟩
    change r ≤ a
    simpa [hz, hb] using h0
  · let z : Point := ⟨-b / r, -d / r, by field_simp [hz]; nlinarith [hr]⟩
    have hh := h z
    have hlin : b * z.x + d * z.y = -r := by
      change b * (-b / r) + d * (-d / r) = -r
      field_simp [hz]
      nlinarith [hr]
    change r ≤ a
    linarith

private theorem shift_of_cone_boundary (a b d s : ℝ) (v : Point) (hk : 0 < a - s)
    (hb : (a - s) ^ 2 = (b + s * v.x) ^ 2 + (d + s * v.y) ^ 2) :
    ∃ w : Point, ∀ z : Point,
      a + b * z.x + d * z.y - s * edge v z = (a - s) * edge w z := by
  let w : Point := ⟨-(b + s * v.x) / (a - s), -(d + s * v.y) / (a - s), by
    field_simp [hk.ne']
    nlinarith [hb]⟩
  refine ⟨w, fun z => ?_⟩
  unfold edge dot
  dsimp [w]
  field_simp [hk.ne']
  ring

private theorem split_of_affine_defects (P : Point → ℝ) (u v : Point) (a b d A B D : ℝ)
    (hb : ∀ z, -1 ≤ P z ∧ P z ≤ 1) (hu : P u = 1) (hv : P v = -1)
    (h₁ : ∀ z, 1 - P z = edge u z * (a + b * z.x + d * z.y))
    (h₂ : ∀ z, 1 + P z = edge v z * (A + B * z.x + D * z.y))
    (hn₁ : ∀ z : Point, 0 ≤ a + b * z.x + d * z.y)
    (hn₂ : ∀ z : Point, 0 ≤ A + B * z.x + D * z.y) :
    ∃ (α : ℝ) (e₁ e₂ : Point) (c₁ c₂ : ℝ),
      0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ c₁ ∧ c₁ ≤ 1 ∧ 0 ≤ c₂ ∧ c₂ ≤ 1 ∧
      ∀ z, P z = α * axialVal e₁ c₁ z - (1 - α) * axialVal e₂ c₂ z := by
  have hpos₁ : 0 < a + b * v.x + d * v.y := by
    by_contra hn
    push Not at hn
    have hz := mul_nonpos_of_nonneg_of_nonpos (edge_nonneg u v) hn
    linarith [h₁ v, hv]
  have hpos₂ : 0 < A + B * u.x + D * u.y := by
    by_contra hn
    push Not at hn
    have hz := mul_nonpos_of_nonneg_of_nonpos (edge_nonneg v u) hn
    linarith [h₂ u, hu]
  have hs := cone_boundary a b d v.x v.y _ v.unit_sq (affine_minimum a b d hn₁) hpos₁ rfl
  have ht := cone_boundary A B D u.x u.y _ u.unit_sq (affine_minimum A B D hn₂) hpos₂ rfl
  obtain ⟨w₁, hw₁⟩ := shift_of_cone_boundary a b d _ v hs.2.1 hs.2.2
  obtain ⟨w₂, hw₂⟩ := shift_of_cone_boundary A B D _ u ht.2.1 ht.2.2
  apply split_of_shifted_defects P u v w₁ w₂ _ _ _ _ hs.1 ht.1
    hs.2.1.le ht.2.1.le hb hu hv
  · intro z; rw [h₁]; linear_combination edge u z * hw₁ z
  · intro z; rw [h₂]; linear_combination edge v z * hw₂ z

private def quad (a b c d e x y : ℝ) : ℝ := a + b * x + c * y + d * x ^ 2 + e * x * y

private theorem rotated_contact_factor (a b c d e : ℝ) (u : Point)
    (hpos : ∀ z : Point, 0 ≤ quad a b c d e z.x z.y)
    (hzero : quad a b c d e u.x u.y = 0) :
    ∃ A B C : ℝ, (∀ z : Point, 0 ≤ A + B * z.x + C * z.y) ∧
      ∀ z : Point, quad a b c d e z.x z.y = edge u z * (A + B * z.x + C * z.y) := by
  let m := d * u.y ^ 2 - e * u.x * u.y
  let A := a + m
  let B := b * u.x + c * u.y
  let C := -b * u.y + c * u.x
  let D := d * u.x ^ 2 + e * u.x * u.y - m
  let E := -2 * d * u.x * u.y + e * (u.x ^ 2 - u.y ^ 2)
  have hrot (X Y : ℝ) (h : X ^ 2 + Y ^ 2 = 1) :
      quad a b c d e (u.x * X - u.y * Y) (u.y * X + u.x * Y) = quad A B C D E X Y := by
    dsimp [quad, A, B, C, D, E, m]
    linear_combination (d * u.y ^ 2 - e * u.x * u.y) * h
  have hpos' (X Y : ℝ) (h : X ^ 2 + Y ^ 2 = 1) :
      0 ≤ A + B * X + C * Y + D * X ^ 2 + E * X * Y := by
    change 0 ≤ quad A B C D E X Y
    rw [← hrot X Y h]
    exact hpos ⟨u.x * X - u.y * Y, u.y * X + u.x * Y,
      by linear_combination (X ^ 2 + Y ^ 2) * u.unit_sq + h⟩
  have hzero' : A + B + D = 0 := by
    dsimp [A, B, D, m]
    unfold quad at hzero
    linear_combination hzero
  obtain ⟨_, hf, hp⟩ := contact_factor A B C D E hpos' hzero'
  have hunit (z : Point) : (u.x * z.x + u.y * z.y) ^ 2 + (u.x * z.y - u.y * z.x) ^ 2 = 1 := by
    linear_combination (z.x ^ 2 + z.y ^ 2) * u.unit_sq + z.unit_sq
  have haff (x y : ℝ) :
      A + (-D * u.x - C * u.y) * x + (-D * u.y + C * u.x) * y =
        A - D * (u.x * x + u.y * y) + C * (u.x * y - u.y * x) := by ring
  refine ⟨A, -D * u.x - C * u.y, -D * u.y + C * u.x, ?_, ?_⟩
  · intro z
    rw [haff]
    exact hp _ _ (hunit z)
  · intro z
    have hx : u.x * (u.x * z.x + u.y * z.y) - u.y * (u.x * z.y - u.y * z.x) = z.x := by
      linear_combination z.x * u.unit_sq
    have hy : u.y * (u.x * z.x + u.y * z.y) + u.x * (u.x * z.y - u.y * z.x) = z.y := by
      linear_combination z.y * u.unit_sq
    have hback := hrot _ _ (hunit z)
    rw [hx, hy] at hback
    rw [hback, haff]
    unfold edge dot
    exact hf _ _

/-- A real symmetric `2 × 2` matrix together with a planar linear functional. -/
@[ext] structure Row where
  xx : ℝ
  xy : ℝ
  yy : ℝ
  bx : ℝ
  byCoeff : ℝ

namespace Row

def support (R : Row) (z v : Point) : ℝ :=
  (R.xx * z.x + R.xy * z.y) * v.x + (R.xy * z.x + R.yy * z.y) * v.y +
    R.bx * z.x + R.byCoeff * z.y

def eval (R : Row) (z : Point) : ℝ := R.support z z

def constant (c : ℝ) : Row := ⟨c, 0, c, 0, 0⟩

def combine (a b : ℝ) (R S : Row) : Row :=
  ⟨a * R.xx + b * S.xx, a * R.xy + b * S.xy, a * R.yy + b * S.yy,
   a * R.bx + b * S.bx, a * R.byCoeff + b * S.byCoeff⟩

noncomputable def axial (e : Point) (c : ℝ) : Row :=
  let k := 2 / (1 + c) ^ 2
  ⟨1 - k * c ^ 2 - k * e.x ^ 2, -k * e.x * e.y, 1 - k * c ^ 2 - k * e.y ^ 2,
   2 * k * c * e.x, 2 * k * c * e.y⟩

@[simp] private theorem support_constant (c : ℝ) (z v : Point) :
    (constant c).support z v = c * dot z v := by
  unfold constant support dot; dsimp; ring

@[simp] private theorem eval_constant (c : ℝ) (z : Point) : (constant c).eval z = c := by
  rw [eval, support_constant]; unfold dot; linear_combination c * z.unit_sq

@[simp] private theorem support_combine (a b : ℝ) (R S : Row) (z v : Point) :
    (combine a b R S).support z v = a * R.support z v + b * S.support z v := by
  unfold combine support; dsimp; ring

@[simp] private theorem eval_combine (a b : ℝ) (R S : Row) (z : Point) :
    (combine a b R S).eval z = a * R.eval z + b * S.eval z := support_combine ..

@[simp] private theorem eval_axial (e : Point) (c : ℝ) (z : Point) :
    (axial e c).eval z = axialVal e c z := by
  unfold eval support axial axialVal dot; dsimp
  linear_combination (1 - 2 / (1 + c) ^ 2 * c ^ 2) * z.unit_sq

private theorem eq_of_eval {R S : Row} (h : ∀ z : Point, R.eval z = S.eval z) : R = S := by
  have hxp := h ⟨1, 0, by norm_num⟩
  have hxm := h ⟨-1, 0, by norm_num⟩
  have hyp := h ⟨0, 1, by norm_num⟩
  have hym := h ⟨0, -1, by norm_num⟩
  have hxy := h ⟨3 / 5, 4 / 5, by norm_num⟩
  norm_num [eval, support] at hxp hxm hyp hym hxy
  apply Row.ext <;> linarith only [hxp, hxm, hyp, hym, hxy]

private theorem support_const_bound (c : ℝ) (z v : Point) : |(constant c).support z v| ≤ |c| := by
  rw [support_constant, abs_mul]
  simpa using mul_le_mul_of_nonneg_left (abs_le.mpr (dot_bounds z v)) (abs_nonneg c)

private theorem support_le_of_eval_combine {R S T : Row} {a b C : ℝ}
    (hC : 0 ≤ C) (hw : |a| + |b| ≤ 1)
    (h : ∀ z, R.eval z = a * S.eval z + b * T.eval z)
    (hS : ∀ z v, |S.support z v| ≤ C) (hT : ∀ z v, |T.support z v| ≤ C)
    (z v : Point) : |R.support z v| ≤ C := by
  have he : R = combine a b S T := eq_of_eval (fun z => (h z).trans (eval_combine ..).symm)
  rw [he, support_combine]
  calc |a * S.support z v + b * T.support z v|
      ≤ |a * S.support z v| + |b * T.support z v| := abs_add_le ..
    _ = |a| * |S.support z v| + |b| * |T.support z v| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * C + |b| * C := add_le_add
        (mul_le_mul_of_nonneg_left (hS z v) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hT z v) (abs_nonneg _))
    _ = (|a| + |b|) * C := by ring
    _ ≤ 1 * C := mul_le_mul_of_nonneg_right hw hC
    _ = C := one_mul C

private theorem frame_projection_le (a b x y : ℝ) (hu : x ^ 2 + y ^ 2 = 1) :
    |a * x + b * y| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have he : a ^ 2 + b ^ 2 - (a * x + b * y) ^ 2 = (a * y - b * x) ^ 2 := by
    linear_combination -(a ^ 2 + b ^ 2) * hu
  linarith only [he, sq_nonneg (a * y - b * x)]

private theorem abs_support_axial_le (e z v : Point) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    |(axial e c).support z v| ≤ Real.sqrt (343 / 243) := by
  let r := (1 - c) / (1 + c)
  let k := 2 / (1 + c) ^ 2
  obtain ⟨hr₀, hr₁, hperp, hax, hlin⟩ := axial_parameters h0 h1
  change 1 - k * c ^ 2 = axialEigenvalue r at hperp
  change 1 - k * c ^ 2 - k = -r ^ 2 at hax
  change 2 * k * c = 1 - r ^ 2 at hlin
  have hs : (axial e c).support z v =
      (1 - k * c ^ 2) * dot v z - k * dot e z * dot e v + (2 * k * c) * dot e z := by
    dsimp [axial, support, dot, k]; ring
  have hr : (axial e c).support z v =
      ((-r ^ 2 * dot e z) * dot e v + (axialEigenvalue r * det e z) * det e v) +
        (1 - r ^ 2) * dot e z := by
    rw [hs, dot_in_frame v e z, ← hperp, ← hax, ← hlin]; ring
  rw [hr]
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add (frame_projection_le _ _ _ _ (dot_det_sq e v)) (le_refl _)).trans
    (axial_row_le hr₀ hr₁ (dot_det_sq e z))

private theorem factor_row_defect (R : Row) (s : ℝ) (u : Point)
    (hpos : ∀ z, 0 ≤ 1 + s * R.eval z) (hz : 1 + s * R.eval u = 0) :
    ∃ A B D : ℝ, (∀ z : Point, 0 ≤ A + B * z.x + D * z.y) ∧
      ∀ z : Point, 1 + s * R.eval z = edge u z * (A + B * z.x + D * z.y) := by
  have hq (z : Point) :
      quad (1 + s * R.yy) (s * R.bx) (s * R.byCoeff) (s * (R.xx - R.yy)) (2 * s * R.xy)
        z.x z.y = 1 + s * R.eval z := by
    unfold quad eval support
    linear_combination -(s * R.yy) * z.unit_sq
  obtain ⟨A, B, D, hL, hfac⟩ := rotated_contact_factor
    (1 + s * R.yy) (s * R.bx) (s * R.byCoeff) (s * (R.xx - R.yy)) (2 * s * R.xy) u
    (fun z => by rw [hq z]; exact hpos z) ((hq u).trans hz)
  exact ⟨A, B, D, hL, fun z => (hq z).symm.trans (hfac z)⟩

private theorem support_le_of_contacts (R : Row) (u v : Point)
    (hb : ∀ z, -1 ≤ R.eval z ∧ R.eval z ≤ 1)
    (hu : R.eval u = 1) (hv : R.eval v = -1) (z w : Point) :
    |R.support z w| ≤ Real.sqrt (343 / 243) := by
  obtain ⟨a, b, d, hn₁, h₁⟩ := factor_row_defect R (-1) u
    (fun x => by linarith only [(hb x).2]) (by rw [hu]; norm_num)
  obtain ⟨A, B, D, hn₂, h₂⟩ := factor_row_defect R 1 v
    (fun x => by linarith only [(hb x).1]) (by rw [hv]; norm_num)
  obtain ⟨α, e₁, e₂, c₁, c₂, hα, hα', hc₁, hc₁', hc₂, hc₂', h⟩ :=
    split_of_affine_defects R.eval u v a b d A B D hb hu hv
      (fun x => by simpa only [neg_one_mul, sub_eq_add_neg] using h₁ x)
      (fun x => by simpa only [one_mul] using h₂ x) hn₁ hn₂
  apply support_le_of_eval_combine
    (S := axial e₁ c₁) (T := axial e₂ c₂)
    (a := α) (b := -(1 - α)) (Real.sqrt_nonneg _)
  · rw [abs_of_nonneg hα, abs_neg, abs_of_nonneg (sub_nonneg.mpr hα')]; linarith
  · intro x; simpa only [eval_axial, neg_mul, sub_eq_add_neg] using h x
  · exact fun x y => abs_support_axial_le e₁ x y hc₁ hc₁'
  · exact fun x y => abs_support_axial_le e₂ x y hc₂ hc₂'

private theorem exists_extrema (R : Row) : ∃ u v : Point,
    ∀ z : Point, R.eval v ≤ R.eval z ∧ R.eval z ≤ R.eval u := by
  let circle : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = 1}
  have closed : IsClosed circle :=
    isClosed_eq (by fun_prop : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2)) continuous_const
  have within : circle ⊆ Set.Icc (-1 : ℝ × ℝ) 1 := by
    intro p hp
    change p.1 ^ 2 + p.2 ^ 2 = 1 at hp
    change (-1 ≤ p.1 ∧ -1 ≤ p.2) ∧ p.1 ≤ 1 ∧ p.2 ≤ 1
    constructor <;> constructor <;>
      nlinarith [sq_nonneg p.1, sq_nonneg p.2, sq_nonneg (p.1 - 1),
        sq_nonneg (p.2 - 1), sq_nonneg (p.1 + 1), sq_nonneg (p.2 + 1)]
  have compact : IsCompact circle := isCompact_Icc.of_isClosed_subset closed within
  have inhabited : circle.Nonempty := ⟨(1, 0), by norm_num [circle]⟩
  let f := fun p : ℝ × ℝ =>
    R.xx * p.1 ^ 2 + 2 * R.xy * p.1 * p.2 + R.yy * p.2 ^ 2 + R.bx * p.1 + R.byCoeff * p.2
  have cont : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨a, ha, hmax⟩ := compact.exists_isMaxOn inhabited cont.continuousOn
  obtain ⟨b, hb, hmin⟩ := compact.exists_isMinOn inhabited cont.continuousOn
  refine ⟨⟨a.1, a.2, ha⟩, ⟨b.1, b.2, hb⟩, ?_⟩
  intro z
  have h₁ := isMinOn_iff.mp hmin (z.x, z.y) z.unit_sq
  have h₂ := isMaxOn_iff.mp hmax (z.x, z.y) z.unit_sq
  dsimp [f] at h₁ h₂
  constructor <;> dsimp [eval, support] <;> linarith only [h₁, h₂]

theorem abs_support_le (R : Row) (V : ℝ) (hb : ∀ z : Point, |R.eval z| ≤ V)
    (z w : Point) : |R.support z w| ≤ Real.sqrt (343 / 243) * V := by
  obtain ⟨u, v, ext⟩ := R.exists_extrema
  let hi := R.eval u
  let lo := R.eval v
  let width := (hi - lo) / 2
  let mid := (hi + lo) / 2
  have bounds (a : Point) : lo ≤ R.eval a ∧ R.eval a ≤ hi := ext a
  have hscale : 1 ≤ Real.sqrt (343 / 243) := Real.le_sqrt_of_sq_le (by norm_num)
  have hwidth : 0 ≤ width := by dsimp [width]; linarith [(bounds v).2]
  have mass : width + |mid| ≤ V := by
    have hu := (abs_le.mp (hb u)).2
    have hv := (abs_le.mp (hb v)).1
    dsimp [width, mid, hi, lo]
    rcases le_total 0 ((R.eval u + R.eval v) / 2) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  by_cases hw : width = 0
  · have heq : hi = lo := by dsimp [width] at hw; linarith
    have hR : R = constant lo := by
      apply eq_of_eval; intro a; rw [eval_constant]
      exact le_antisymm ((bounds a).2.trans heq.le) (bounds a).1
    calc |R.support z w| = |(constant lo).support z w| :=
          congrArg (fun S : Row => |S.support z w|) hR
      _ ≤ |lo| := support_const_bound ..
      _ ≤ V := hb v
      _ ≤ Real.sqrt (343 / 243) * V := by
          simpa using mul_le_mul_of_nonneg_right hscale ((abs_nonneg _).trans (hb v))
  have hwpos := lt_of_le_of_ne hwidth (Ne.symm hw)
  let N := combine (1 / width) (-mid / width) R (constant 1)
  have hn (a : Point) : N.eval a = (R.eval a - mid) / width := by
    simp only [N, eval_combine, eval_constant]; ring
  have nhb (a : Point) : -1 ≤ N.eval a ∧ N.eval a ≤ 1 := by
    rw [hn]
    exact ⟨(le_div_iff₀ hwpos).mpr (by dsimp [mid, width]; linarith [(bounds a).1]),
      (div_le_iff₀ hwpos).mpr (by dsimp [mid, width]; linarith [(bounds a).2])⟩
  have nhu : N.eval u = 1 := by
    rw [hn, div_eq_iff hw]; dsimp [mid, width, hi, lo]; ring
  have nhv : N.eval v = -1 := by
    rw [hn, div_eq_iff hw]; dsimp [mid, width, hi, lo]; ring
  have hN := support_le_of_contacts N u v nhb nhu nhv z w
  have hs : R.support z w = width * N.support z w + mid * dot z w := by
    simp only [N, support_combine, support_constant, one_mul]
    field_simp [hw]
    ring
  calc |R.support z w| ≤ |width * N.support z w| + |mid * dot z w| := by
        rw [hs]; exact abs_add_le ..
    _ ≤ width * Real.sqrt (343 / 243) + |mid| * 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hwidth]
        exact add_le_add (mul_le_mul_of_nonneg_left hN hwidth)
          (mul_le_mul_of_nonneg_left (abs_le.mpr (dot_bounds z w)) (abs_nonneg mid))
    _ ≤ (width + |mid|) * Real.sqrt (343 / 243) := by
        rw [add_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hscale (abs_nonneg mid))
    _ ≤ Real.sqrt (343 / 243) * V := by
        rw [mul_comm (Real.sqrt _) V]
        exact mul_le_mul_of_nonneg_right mass (Real.sqrt_nonneg _)

private theorem exists_norm_direction (a b : ℝ) :
    ∃ v : Point, a * v.x + b * v.y = Real.sqrt (a ^ 2 + b ^ 2) := by
  let n := Real.sqrt (a ^ 2 + b ^ 2)
  have hn : n ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hz : n = 0
  · have ha : a = 0 := by rw [hz] at hn; nlinarith [sq_nonneg b]
    refine ⟨⟨1, 0, by norm_num⟩, ?_⟩
    change a * 1 + b * 0 = n
    simp [ha, hz]
  · refine ⟨⟨a / n, b / n, ?_⟩, ?_⟩
    · rw [div_pow, div_pow, ← add_div, ← hn, div_self (pow_ne_zero 2 hz)]
    · change a * (a / n) + b * (b / n) = n
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hz]
      nlinarith only [hn]

theorem norm_bound_of_support (R : Row) (z : Point) {C : ℝ}
    (h : ∀ v : Point, |R.support z v| ≤ C) :
    Real.sqrt ((R.xx * z.x + R.xy * z.y) ^ 2 + (R.xy * z.x + R.yy * z.y) ^ 2) +
      |R.bx * z.x + R.byCoeff * z.y| ≤ C := by
  let a := R.xx * z.x + R.xy * z.y
  let b := R.xy * z.x + R.yy * z.y
  let l := R.bx * z.x + R.byCoeff * z.y
  let n := Real.sqrt (a ^ 2 + b ^ 2)
  obtain ⟨v, hv⟩ := exists_norm_direction a b
  change a * v.x + b * v.y = n at hv
  have hp : R.support z v = n + l := by
    change a * v.x + b * v.y + R.bx * z.x + R.byCoeff * z.y = n + l
    unfold l; linarith only [hv]
  have hm : R.support z (opposite v) = -n + l := by
    change a * (-v.x) + b * (-v.y) + R.bx * z.x + R.byCoeff * z.y = -n + l
    unfold l; linarith only [hv]
  change n + |l| ≤ C
  by_cases hl : 0 ≤ l
  · rw [abs_of_nonneg hl]
    have hh := (abs_le.mp (h v)).2
    rwa [hp] at hh
  · rw [abs_of_neg (lt_of_not_ge hl)]
    have hh := (abs_le.mp (h (opposite v))).1
    rw [hm] at hh
    linarith only [hh]

end Row

/-! ### Lemma 1.3: Arbitrary-Dimension Hilbert Row / Column Seminorm Inequality -/

section HilbertRow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Complete a unit vector `u` to an orthonormal pair `(u, e₂)` spanning `u` and `w`. -/
private theorem exists_ortho_completion (hH : (2 : Cardinal) ≤ Module.rank ℝ H)
    {u : H} (hu : ‖u‖ = 1) (w : H) :
    ∃ e₂ : H, ‖e₂‖ = 1 ∧ inner ℝ u e₂ = 0 ∧
      w = (inner ℝ u w) • u + (inner ℝ e₂ w) • e₂ := by
  set p := w - (inner ℝ u w) • u
  have hup : inner ℝ u p = 0 := by
    simp only [p, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]; ring
  by_cases hp : p = 0
  · obtain ⟨p₁, p₂, hp₁, hp₂, hp12⟩ := exists_orthonormal_pair_of_rank_ge_two hH
    set q₁ := p₁ - (inner ℝ u p₁) • u
    set q₂ := p₂ - (inner ℝ u p₂) • u
    have hq_ne : q₁ ≠ 0 ∨ q₂ ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have h1 : p₁ = (inner ℝ u p₁) • u := sub_eq_zero.mp hboth.1
      have h2 : p₂ = (inner ℝ u p₂) • u := sub_eq_zero.mp hboth.2
      have hn1 : |inner ℝ u p₁| = 1 := by
        have := congrArg norm h1
        rw [hp₁, norm_smul, Real.norm_eq_abs, hu, mul_one] at this
        exact this.symm
      have hn2 : |inner ℝ u p₂| = 1 := by
        have := congrArg norm h2
        rw [hp₂, norm_smul, Real.norm_eq_abs, hu, mul_one] at this
        exact this.symm
      have h12 : inner ℝ p₁ p₂ = inner ℝ u p₁ * inner ℝ u p₂ := by
        conv_lhs => rw [h1, h2]
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu]
        ring
      rw [hp12] at h12
      have habs : |inner ℝ u p₁| * |inner ℝ u p₂| = 0 := by
        rw [← abs_mul, ← h12, abs_zero]
      rw [hn1, hn2] at habs
      norm_num at habs
    have hproj : ∀ q : H, inner ℝ u q = 0 → q ≠ 0 →
        ∃ e₂ : H, ‖e₂‖ = 1 ∧ inner ℝ u e₂ = 0 ∧
          w = (inner ℝ u w) • u + (inner ℝ e₂ w) • e₂ := by
      intro q huq hq0
      have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
      set e₂ := ‖q‖⁻¹ • q
      have he₂ : ‖e₂‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hqn), inv_mul_cancel₀ hqn.ne']
      have hue₂ : inner ℝ u e₂ = 0 := by
        rw [inner_smul_right, huq, mul_zero]
      have hw : w = (inner ℝ u w) • u := sub_eq_zero.mp hp
      have he₂w : inner ℝ e₂ w = 0 := by
        rw [hw, inner_smul_right, real_inner_comm u e₂, hue₂, mul_zero]
      exact ⟨e₂, he₂, hue₂, by rw [he₂w, zero_smul, add_zero]; exact hw⟩
    rcases hq_ne with hq1 | hq2
    · exact hproj q₁ (by simp only [q₁, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hu]; ring) hq1
    · exact hproj q₂ (by simp only [q₂, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hu]; ring) hq2
  · have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp
    set e₂ := ‖p‖⁻¹ • p
    have he₂ : ‖e₂‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpn), inv_mul_cancel₀ hpn.ne']
    have hue₂ : inner ℝ u e₂ = 0 := by rw [inner_smul_right, hup, mul_zero]
    have he₂w : inner ℝ e₂ w = ‖p‖ := by
      have hw : w = (inner ℝ u w) • u + p := by dsimp [p]; abel
      rw [hw, inner_add_right, inner_smul_right, real_inner_comm u e₂, hue₂, mul_zero, zero_add]
      dsimp only [e₂]
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      field_simp [hpn.ne']
    refine ⟨e₂, he₂, hue₂, ?_⟩
    rw [he₂w]
    dsimp only [e₂, p]
    rw [smul_smul, mul_inv_cancel₀ hpn.ne', one_smul]
    abel

/-- Lemma 1.3 (Hilbert row / column seminorm inequality, arbitrary `dim H ≥ 2`, pointwise
functional version): for every bounded operator `A : H →L[ℝ] H` and functional `φ : StrongDual ℝ H`,
if `|⟪v, A v⟫| + |φ v| ≤ V` on the unit sphere `S_H`, then `‖symPart A u‖ + |φ u| ≤ √(343/243) * V`
for every unit vector `u ∈ S_H`. -/
theorem hilbert_row_functional_le (hH : (2 : Cardinal) ≤ Module.rank ℝ H)
    (A : H →L[ℝ] H) (φ : StrongDual ℝ H) {V : ℝ}
    (hb : ∀ v : H, ‖v‖ = 1 → |inner ℝ v (A v)| + |φ v| ≤ V)
    {u : H} (hu : ‖u‖ = 1) :
    ‖symPart A u‖ + |φ u| ≤ Real.sqrt (343 / 243) * V := by
  obtain ⟨e₂, he₂, hue₂, hspan⟩ := exists_ortho_completion hH hu (symPart A u)
  let S := symPart A
  let R : Row :=
    ⟨inner ℝ u (S u), inner ℝ u (S e₂), inner ℝ e₂ (S e₂), φ u, φ e₂⟩
  have hSsym : inner ℝ e₂ (S u) = inner ℝ u (S e₂) := by
    rw [real_inner_comm, symPart_inner_comm]
  have hReval : ∀ z : Point, |R.eval z| ≤ V := by
    intro z
    set v := z.x • u + z.y • e₂
    have hv : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        dsimp only [v]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          hu, he₂, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, hue₂]
        linear_combination z.unit_sq
      have : ‖v‖ = Real.sqrt 1 := by rw [← hsq, Real.sqrt_sq (norm_nonneg v)]
      simpa using this
    have heq : R.eval z = inner ℝ v (A v) + φ v := by
      rw [← inner_symPart_self A v]
      change R.eval z = inner ℝ v (S v) + φ v
      dsimp only [v, Row.eval, Row.support, R]
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, smul_eq_mul, hSsym]
      ring
    rw [heq]
    exact (abs_add_le _ _).trans (hb v hv)
  have hnb := Row.norm_bound_of_support R ⟨1, 0, by norm_num⟩
    (fun w => Row.abs_support_le R V hReval ⟨1, 0, by norm_num⟩ w)
  have hnorm : ‖S u‖ = Real.sqrt (R.xx ^ 2 + R.xy ^ 2) := by
    have hsq : ‖S u‖ ^ 2 = R.xx ^ 2 + R.xy ^ 2 := by
      conv_lhs => rw [hspan]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        hu, he₂, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hue₂]
      dsimp only [R]
      rw [hSsym]
      ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hsimp : Real.sqrt ((R.xx * 1 + R.xy * 0) ^ 2 + (R.xy * 1 + R.yy * 0) ^ 2) +
      |R.bx * 1 + R.byCoeff * 0| = ‖S u‖ + |φ u| := by
    rw [hnorm]
    simp only [mul_one, mul_zero, add_zero, R]
  linarith

/-- Lemma 1.3 (seminorm supremum form): for any nonempty symmetric bounded family `Φ ⊆ H*`
with `q u = sSup {φ u | φ ∈ Φ}`, `‖symPart A u‖ + q u ≤ √(343/243) * V` whenever
`|⟪v, A v⟫| + q v ≤ V` on `S_H`. -/
theorem hilbert_row_seminorm_le (hH : (2 : Cardinal) ≤ Module.rank ℝ H)
    (A : H →L[ℝ] H) {Φ : Set (StrongDual ℝ H)} (hΦne : Φ.Nonempty)
    (hΦsym : ∀ φ ∈ Φ, -φ ∈ Φ) (hΦbdd : ∃ M : ℝ, ∀ φ ∈ Φ, ‖φ‖ ≤ M)
    {q : H → ℝ} (hq : ∀ u : H, q u = sSup {a : ℝ | ∃ φ ∈ Φ, a = φ u})
    {V : ℝ} (hb : ∀ v : H, ‖v‖ = 1 → |inner ℝ v (A v)| + q v ≤ V)
    {u : H} (hu : ‖u‖ = 1) :
    ‖symPart A u‖ + q u ≤ Real.sqrt (343 / 243) * V := by
  obtain ⟨M, hM⟩ := hΦbdd
  have hbdd_set : ∀ w : H, BddAbove {a : ℝ | ∃ φ ∈ Φ, a = φ w} := by
    intro w
    refine ⟨M * ‖w‖, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    calc φ w ≤ |φ w| := le_abs_self _
      _ = ‖φ w‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖φ‖ * ‖w‖ := φ.le_opNorm w
      _ ≤ M * ‖w‖ := mul_le_mul_of_nonneg_right (hM φ hφ) (norm_nonneg w)
  have habs_le_q : ∀ φ ∈ Φ, ∀ v : H, |φ v| ≤ q v := by
    intro φ hφ v
    rw [hq v, abs_le]
    constructor
    · have hneg : (-φ) v ≤ sSup {a : ℝ | ∃ ψ ∈ Φ, a = ψ v} :=
        le_csSup (hbdd_set v) ⟨-φ, hΦsym φ hφ, rfl⟩
      simp only [ContinuousLinearMap.neg_apply] at hneg
      linarith
    · exact le_csSup (hbdd_set v) ⟨φ, hφ, rfl⟩
  rw [hq u]
  have hsSup : sSup {a : ℝ | ∃ φ ∈ Φ, a = φ u} ≤ Real.sqrt (343 / 243) * V - ‖symPart A u‖ := by
    refine csSup_le ?_ ?_
    · obtain ⟨φ₀, hφ₀⟩ := hΦne
      exact ⟨φ₀ u, φ₀, hφ₀, rfl⟩
    · rintro _ ⟨φ, hφ, rfl⟩
      have hstep := hilbert_row_functional_le hH A φ
        (fun v hv => (add_le_add le_rfl (habs_le_q φ hφ v)).trans (hb v hv)) hu
      linarith [le_abs_self (φ u)]
  linarith

/-! ### Lemma 1.4: Extremal Rank-2 Witness Algebra -/

/-- Extremal symmetric rank-2 operator `A u = 7 ⟪e₁, u⟫ e₁ - ⟪e₂, u⟫ e₂`. -/
noncomputable def rank2Op (e₁ e₂ : H) : H →L[ℝ] H :=
  (7 : ℝ) • ((InnerProductSpace.toDual ℝ H e₁).smulRight e₁) -
    (InnerProductSpace.toDual ℝ H e₂).smulRight e₂

theorem rank2Op_apply (e₁ e₂ u : H) :
    rank2Op e₁ e₂ u = (7 * inner ℝ e₁ u) • e₁ - (inner ℝ e₂ u) • e₂ := by
  simp only [rank2Op, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply, smul_smul]

theorem rank2Op_inner_self {e₁ e₂ : H} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : inner ℝ e₁ e₂ = 0)
    (u : H) :
    inner ℝ u (rank2Op e₁ e₂ u) = 7 * (inner ℝ e₁ u) ^ 2 - (inner ℝ e₂ u) ^ 2 := by
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
  rw [rank2Op_apply, inner_sub_right, inner_smul_right, inner_smul_right,
    real_inner_comm u e₁, real_inner_comm u e₂]
  ring

theorem rank2Op_norm_sq {e₁ e₂ : H} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : inner ℝ e₁ e₂ = 0)
    (u : H) :
    ‖rank2Op e₁ e₂ u‖ ^ 2 = 49 * (inner ℝ e₁ u) ^ 2 + (inner ℝ e₂ u) ^ 2 := by
  rw [rank2Op_apply, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    h1, h2, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, h12]
  ring

theorem bessel_pair_sq {e₁ e₂ : H} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : inner ℝ e₁ e₂ = 0)
    (u : H) :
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

/-- Lemma 1.4(1): `|⟪u, A u⟫| + 8 |⟪u, e₂⟫| ≤ 9` on the unit sphere `S_H`. -/
theorem rank2Op_quad_add_le {e₁ e₂ : H} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : inner ℝ e₁ e₂ = 0)
    {u : H} (hu : ‖u‖ ≤ 1) :
    |inner ℝ u (rank2Op e₁ e₂ u)| + 8 * |inner ℝ e₂ u| ≤ 9 := by
  rw [rank2Op_inner_self h1 h2 h12 u]
  set x := inner ℝ e₁ u
  set y := inner ℝ e₂ u
  set t := |y|
  have ht0 : 0 ≤ t := abs_nonneg y
  have hbess : x ^ 2 + t ^ 2 ≤ 1 := by
    rw [sq_abs]
    exact (bessel_pair_sq h1 h2 h12 u).trans (by nlinarith [norm_nonneg u])
  have ht1 : t ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg (t - 1)]
  have h1' : 7 * x ^ 2 - t ^ 2 + 8 * t ≤ 9 := by
    nlinarith [sq_nonneg (2 * t - 1)]
  have h2' : -(7 * x ^ 2 - t ^ 2) + 8 * t ≤ 9 := by
    nlinarith [sq_nonneg x, mul_nonneg (sub_nonneg.mpr ht1) (by linarith : 0 ≤ 9 + t)]
  rw [← sq_abs y]
  rcases abs_cases (7 * x ^ 2 - t ^ 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

/-- Lemma 1.4(3): for every skew-symmetric `K`, there exists a unit vector `u ∈ S_H` realizing
`‖(A - K) u‖ + 8 |⟪e₂, u⟫| ≥ 7 √(7/3)`. -/
theorem rank2Op_skew_lower {e₁ e₂ : H} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : inner ℝ e₁ e₂ = 0)
    {K : H →L[ℝ] H} (hK : IsSkewAdjoint K) :
    ∃ u : H, ‖u‖ = 1 ∧ 7 * Real.sqrt (7 / 3) ≤ ‖(rank2Op e₁ e₂ - K) u‖ + 8 * |inner ℝ e₂ u| := by
  set a := Real.sqrt (5 / 12)
  set b := Real.sqrt (7 / 12)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = 5 / 12 := Real.sq_sqrt (by norm_num)
  have hb2 : b ^ 2 = 7 / 12 := Real.sq_sqrt (by norm_num)
  set s := inner ℝ e₂ (K e₁)
  set σ : ℝ := if 0 ≤ s then 1 else -1
  have hσ2 : σ ^ 2 = 1 := by by_cases hs : 0 ≤ s <;> simp [σ, hs]
  have hσs : 0 ≤ σ * s := by
    by_cases hs : 0 ≤ s
    · simp [σ, hs]
    · simp only [σ, hs, ↓reduceIte, neg_mul, one_mul]; linarith
  set u := a • e₁ + (σ * b) • e₂
  have h21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact h12
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      dsimp only [u]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        h1, h2, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, h12]
      nlinarith [ha2, hb2, hσ2]
    have : ‖u‖ = Real.sqrt 1 := by rw [← hsq, Real.sqrt_sq (norm_nonneg u)]
    simpa using this
  have hu1 : inner ℝ e₁ u = a := by
    simp only [u, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, h1, h12]; ring
  have hu2 : inner ℝ e₂ u = σ * b := by
    simp only [u, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, h2, h21]; ring
  have hK11 : inner ℝ e₁ (K e₁) = 0 := inner_self_eq_zero_of_isSkewAdjoint hK e₁
  have hK22 : inner ℝ e₂ (K e₂) = 0 := inner_self_eq_zero_of_isSkewAdjoint hK e₂
  have hK12 : inner ℝ e₁ (K e₂) = -s := by
    rw [hK e₁ e₂, real_inner_comm e₂ (K e₁)]
  have hc1 : inner ℝ e₁ ((rank2Op e₁ e₂ - K) u) = 7 * a + σ * b * s := by
    rw [ContinuousLinearMap.sub_apply, rank2Op_apply, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, h1, h12, hu1]
    have hKu : inner ℝ e₁ (K u) = -(σ * b * s) := by
      simp only [u, map_add, map_smul, inner_add_right, inner_smul_right, hK11, hK12]; ring
    rw [hKu]; ring
  have hc2 : inner ℝ e₂ ((rank2Op e₁ e₂ - K) u) = -(σ * b + a * s) := by
    rw [ContinuousLinearMap.sub_apply, rank2Op_apply, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, h2, h21, hu2]
    have hKu : inner ℝ e₂ (K u) = a * s := by
      simp only [u, map_add, map_smul, inner_add_right, inner_smul_right, hK22]; ring
    rw [hKu]; ring
  have hnorm_sq : 21 ≤ ‖(rank2Op e₁ e₂ - K) u‖ ^ 2 := by
    have hbess := bessel_pair_sq h1 h2 h12 ((rank2Op e₁ e₂ - K) u)
    rw [hc1, hc2] at hbess
    have hexp : (7 * a + σ * b * s) ^ 2 + (-(σ * b + a * s)) ^ 2 =
        21 + s ^ 2 + 16 * a * b * (σ * s) := by
      have : (7 * a + σ * b * s) ^ 2 + (-(σ * b + a * s)) ^ 2 =
          49 * a ^ 2 + σ ^ 2 * b ^ 2 + (a ^ 2 + σ ^ 2 * b ^ 2) * s ^ 2 +
            16 * a * b * (σ * s) := by ring
      rw [this, ha2, hb2, hσ2]; ring
    have hcross : 0 ≤ 16 * a * b * (σ * s) := by positivity
    nlinarith [sq_nonneg s]
  have hnorm_ge : Real.sqrt 21 ≤ ‖(rank2Op e₁ e₂ - K) u‖ :=
    Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hnorm_sq⟩
  have h8 : 8 * |inner ℝ e₂ u| = 8 * b := by
    rw [hu2, abs_mul, abs_of_nonneg hb0]
    have hσabs : |σ| = 1 := by by_cases hs : 0 ≤ s <;> simp [σ, hs]
    rw [hσabs, one_mul]
  have hcomb : 7 * Real.sqrt (7 / 3) = Real.sqrt 21 + 8 * b := by
    have h1eq : 8 * b = (4 / 3) * Real.sqrt 21 := by
      symm
      rw [show (4 / 3 : ℝ) * Real.sqrt 21 = Real.sqrt ((4 / 3) ^ 2 * 21) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
      rw [show (8 : ℝ) * b = Real.sqrt (8 ^ 2 * (7 / 12)) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
      congr 1; norm_num
    have h2eq : 7 * Real.sqrt (7 / 3) = (7 / 3) * Real.sqrt 21 := by
      rw [show (7 : ℝ) * Real.sqrt (7 / 3) = Real.sqrt (7 ^ 2 * (7 / 3)) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
      rw [show (7 / 3 : ℝ) * Real.sqrt 21 = Real.sqrt ((7 / 3) ^ 2 * 21) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
      congr 1; norm_num
    linarith
  exact ⟨u, hu, by linarith [h8, hcomb]⟩

/-- Lemma 1.4(4): algebraic identity `9 / (7 √(7/3)) = √(243/343) = 9 √21 / 49`. -/
theorem sharp_const_eq :
    9 / (7 * Real.sqrt (7 / 3)) = Real.sqrt (243 / 343) ∧
    Real.sqrt (243 / 343) = 9 * Real.sqrt 21 / 49 ∧
    (Real.sqrt (343 / 243))⁻¹ = Real.sqrt (243 / 343) := by
  have h1 : 9 / (7 * Real.sqrt (7 / 3)) = Real.sqrt (243 / 343) := by
    have hpos : 0 < 7 * Real.sqrt (7 / 3) := by positivity
    rw [div_eq_iff hpos.ne']
    have hsq : (Real.sqrt (243 / 343) * (7 * Real.sqrt (7 / 3))) ^ 2 = 9 ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have hnn : 0 ≤ Real.sqrt (243 / 343) * (7 * Real.sqrt (7 / 3)) := by positivity
    have hdiff : (Real.sqrt (243 / 343) * (7 * Real.sqrt (7 / 3)) - 9) *
        (Real.sqrt (243 / 343) * (7 * Real.sqrt (7 / 3)) + 9) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h | h <;> linarith
  have h2 : Real.sqrt (243 / 343) = 9 * Real.sqrt 21 / 49 := by
    have hsq : (9 * Real.sqrt 21 / 49) ^ 2 = 243 / 343 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)).mpr
      (by nlinarith [hsq])
  have h3 : (Real.sqrt (343 / 243))⁻¹ = Real.sqrt (243 / 343) := by
    rw [← Real.sqrt_inv]
    congr 1; norm_num
  exact ⟨h1, h2, h3⟩

end HilbertRow

end PlanarCore

end SecondNumericalIndexHilbertFunctionSpaces
