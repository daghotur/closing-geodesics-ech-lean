import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

/-!
# Section 2: Guiding Example — Refraction on a Modulated Torus

This module formalizes the two key mathematical facts of Section 2 of the paper:
1. **First-order blindness to directions:** on the flat torus `𝕋²`, the invariant
   measure `μ₀` supported on horizontal and vertical geodesics `θ ∈ {0, π/2, π, 3π/2}`
   reproduces `½ tr(h)` for every symmetric 2-tensor `h`.
2. **Second-order Clairaut refraction gap:** for a zero-mean conformal grating,
   every transverse geodesic of slope angle `θ` obeys
   `¼ - 1/(8 sin² θ) = ⅛ (1 - cot² θ) ≤ ⅛`,
   falling short of the ECH Weyl law growth `¼` by a factor of at least two,
   and becoming strictly shorter whenever `|cot θ| > 1`.
3. **Cauchy–Schwarz L¹ ≤ L² contrast:** `(∫₀¹ exp(f(y)/2) dy)² ≤ ∫₀¹ exp(f(y)) dy`.
-/

namespace ClosingGeodesicsECH.Section2

open Real MeasureTheory

/-- Evaluation of a symmetric 2-tensor `h = [[h₁₁, h₁₂], [h₁₂, h₂₂]]` on the unit
vector `(cos θ, sin θ)`. -/
noncomputable def symQuadForm (h₁₁ h₁₂ h₂₂ θ : ℝ) : ℝ :=
  h₁₁ * (Real.cos θ) ^ 2 + 2 * h₁₂ * Real.cos θ * Real.sin θ + h₂₂ * (Real.sin θ) ^ 2

/-- **First-order blindness on `𝕋²` (Section 2).**
Averaging `v ↦ h(v, v)` over the four cardinal directions `{0, π/2, π, 3π/2}`
yields `½ (h₁₁ + h₂₂) = ½ tr(h)` identically for every symmetric 2-tensor `h`. -/
theorem first_order_blindness (h₁₁ h₁₂ h₂₂ : ℝ) :
    (1 / 4 : ℝ) * (symQuadForm h₁₁ h₁₂ h₂₂ 0
      + symQuadForm h₁₁ h₁₂ h₂₂ (π / 2)
      + symQuadForm h₁₁ h₁₂ h₂₂ π
      + symQuadForm h₁₁ h₁₂ h₂₂ (3 * π / 2))
    = (1 / 2 : ℝ) * (h₁₁ + h₂₂) := by
  unfold symQuadForm
  have hcos3 : Real.cos (3 * π / 2) = 0 := by
    have : 3 * π / 2 = π + π / 2 := by ring
    rw [this, Real.cos_add, Real.cos_pi, Real.cos_pi_div_two, Real.sin_pi]
    ring
  have hsin3 : Real.sin (3 * π / 2) = -1 := by
    have : 3 * π / 2 = π + π / 2 := by ring
    rw [this, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
    ring
  rw [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_pi, Real.sin_pi, hcos3, hsin3]
  ring

/-- **Exact second-order Clairaut refraction identity (eq. (2.2)).**
For every angle `θ` with `sin θ ≠ 0`,
`¼ - 1/(8 sin² θ) = ⅛ (1 - cot² θ)`. -/
theorem clairaut_second_order_identity {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    (1 / 4 : ℝ) - 1 / (8 * (Real.sin θ) ^ 2)
      = (1 / 8 : ℝ) * (1 - (Real.cos θ / Real.sin θ) ^ 2) := by
  have hs2 : (Real.sin θ) ^ 2 ≠ 0 := pow_ne_zero 2 hsin
  have hpyth : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  field_simp [hs2, hsin]
  linarith

/-- **Factor-of-2 transverse deficit (eq. (2.1) vs. (2.2)).**
For every `a ≥ 0` (representing `⟨f²⟩`) and every transverse angle `θ`,
`(a / 8) (1 - cot² θ) ≤ a / 8`, and if `a > 0` it is strictly less than
the Weyl law growth `a / 4` by at least a factor of two. -/
theorem transverse_refraction_deficit {a θ : ℝ} (ha : 0 ≤ a) :
    (a / 8) * (1 - (Real.cos θ / Real.sin θ) ^ 2) ≤ a / 8 := by
  have hsq : 0 ≤ (Real.cos θ / Real.sin θ) ^ 2 := sq_nonneg _
  nlinarith

theorem transverse_strictly_below_weyl {a θ : ℝ} (ha : 0 < a) :
    (a / 8) * (1 - (Real.cos θ / Real.sin θ) ^ 2) < a / 4 := by
  have h := transverse_refraction_deficit (θ := θ) ha.le
  linarith

/-- **Oblique shortening (Section 2).**
Whenever `a > 0` and `|cot θ| > 1` (i.e., `θ ∈ (0, π/4) ∪ (3π/4, π)`),
the second-order length change is strictly negative: oblique geodesics become shorter. -/
theorem oblique_geodesic_shortening {a θ : ℝ} (ha : 0 < a)
    (hcot : 1 < |Real.cos θ / Real.sin θ|) :
    (a / 8) * (1 - (Real.cos θ / Real.sin θ) ^ 2) < 0 := by
  have h1 : (1 : ℝ) < (Real.cos θ / Real.sin θ) ^ 2 := by
    have hcot' : |(1 : ℝ)| < |Real.cos θ / Real.sin θ| := by simpa using hcot
    have := sq_lt_sq.mpr hcot'
    simpa using this
  nlinarith

/-- **Geometric Cauchy–Schwarz contrast (`L¹ ≤ L²`) on `[0, 1]`.**
For any continuous modulation `f : ℝ → ℝ`,
`(∫ y in 0..1, exp (f y / 2)) ^ 2 ≤ ∫ y in 0..1, exp (f y)`. -/
theorem cauchy_schwarz_L1_le_L2 {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ y in (0 : ℝ)..1, Real.exp (f y / 2)) ^ 2
      ≤ ∫ y in (0 : ℝ)..1, Real.exp (f y) := by
  have hcont1 : Continuous (fun y => Real.exp (f y / 2)) :=
    Real.continuous_exp.comp (hf.div_const 2)
  have hcont2 : Continuous (fun y => Real.exp (f y)) :=
    Real.continuous_exp.comp hf
  have hnn : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ (Real.exp (f y / 2) - ∫ z in (0 : ℝ)..1, Real.exp (f z / 2)) ^ 2 :=
    fun _ _ => sq_nonneg _
  set μ : ℝ := ∫ z in (0 : ℝ)..1, Real.exp (f z / 2)
  have hint_nonneg : 0 ≤ ∫ y in (0 : ℝ)..1, (Real.exp (f y / 2) - μ) ^ 2 := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro y hy
    exact sq_nonneg _
  have hexp_sq : ∀ y, (Real.exp (f y / 2)) ^ 2 = Real.exp (f y) := by
    intro y
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hexpand :
      (∫ y in (0 : ℝ)..1, (Real.exp (f y / 2) - μ) ^ 2)
        = (∫ y in (0 : ℝ)..1, Real.exp (f y)) - μ ^ 2 := by
    have h1 : (fun y => (Real.exp (f y / 2) - μ) ^ 2)
        = fun y => Real.exp (f y) - 2 * μ * Real.exp (f y / 2) + μ ^ 2 := by
      ext y
      have := hexp_sq y
      linarith [sq_sub_sq (Real.exp (f y / 2)) μ, show (Real.exp (f y / 2) - μ) ^ 2 =
        (Real.exp (f y / 2)) ^ 2 - 2 * μ * Real.exp (f y / 2) + μ ^ 2 by ring]
    rw [h1]
    have hi1 : IntervalIntegrable (fun y => Real.exp (f y)) volume 0 1 :=
      hcont2.intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun y => 2 * μ * Real.exp (f y / 2)) volume 0 1 :=
      (continuous_const.mul hcont1).intervalIntegrable 0 1
    have hi3 : IntervalIntegrable (fun _ : ℝ => μ ^ 2) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
        intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_mul]
    ring
  linarith

end ClosingGeodesicsECH.Section2
