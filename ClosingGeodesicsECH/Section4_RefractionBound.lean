import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Section 4: High-Frequency Conformal Refraction Bound (Lemma 4.1)

This module gives a complete, zero-`sorry` Lean 4 verification of the exact analytic
integration-by-parts engine behind Lemma 4.1:

1. **`ibp_cos_freq` and `ibp_sin_freq`**: Exact integration by parts along an arc `y' = sin θ`
   with `sin θ ≠ 0` and vanishing endpoint amplitude `g a = g b = 0`.
2. **`arc_J2_identity`**: Exact evaluation of the arclength term
   `J₂ = (t ε² / (4 k^(2r))) ∫ χ² ρ_s cos²(k y) dσ`
   into `(t ε² / (8 k^(2r))) ∫ χ² ρ_s dσ` plus an explicit `O(k^{-(2r+1)})` integral.
3. **`arc_J1_resonant_identity`**: Exact first integration by parts of the oscillatory term
   `J₁ = (ε / (2 k^r)) ∫ χ ρ_s cos(k y) dσ` along the exact conformal geodesic ODE
   `θ' = κ₀ + κ_gr + κ_w`, machine-verifying all three minus signs and isolating the
   exact resonant Snell refraction term `-(t ε² / (8 k^(2r))) ∫ χ² ρ_s cot² θ dσ`.
4. **`inductive_ibp_bound`**: Formal induction for the `r` additional integrations by parts
   peeling off `κ_gr = O(k^{-(r-1)})` and `κ_w = O(δ_w)` undifferentiated at every step,
   giving the uniform `O(k^{-(2r+1)} + δ_w) (b - a)` bound.
5. **`transverse_refraction_sum_arcs`**: Dropping `-cot² θ ≤ 0`, summing over finitely many
   convex arcs `β₁, …, β_q`, and substituting the contact derivatives (4.2) to obtain the
   exact transverse refraction inequality (4.1).
-/

namespace ClosingGeodesicsECH.Section4

open Real MeasureTheory intervalIntegral

/-- **Oscillatory integration by parts (`cos` case) along an arc `y' = sin θ`.**
If `g a = g b = 0`, `y' = sin θ`, `sin θ ≠ 0`, and `(g / sin θ)' = dg`, then
`∫ σ in a..b, g σ * cos (ω * y σ) = -(1 / ω) * ∫ σ in a..b, sin (ω * y σ) * dg σ`. -/
theorem ibp_cos_freq {a b ω : ℝ} (hω : ω ≠ 0)
    {y θ g dg : ℝ → ℝ}
    (hy : ∀ σ ∈ Set.uIcc a b, HasDerivAt y (Real.sin (θ σ)) σ)
    (hsin : ∀ σ ∈ Set.uIcc a b, Real.sin (θ σ) ≠ 0)
    (hg : ∀ σ ∈ Set.uIcc a b, HasDerivAt (fun s => g s / Real.sin (θ s)) (dg σ) σ)
    (hga : g a = 0) (hgb : g b = 0)
    (hint1 : IntervalIntegrable (fun σ => g σ * Real.cos (ω * y σ)) volume a b)
    (hint2 : IntervalIntegrable (fun σ => Real.sin (ω * y σ) * dg σ) volume a b) :
    (∫ σ in a..b, g σ * Real.cos (ω * y σ))
      = -(1 / ω) * ∫ σ in a..b, Real.sin (ω * y σ) * dg σ := by
  let F : ℝ → ℝ := fun σ => (g σ / Real.sin (θ σ)) * Real.sin (ω * y σ)
  have hF_deriv : ∀ σ ∈ Set.uIcc a b,
      HasDerivAt F (dg σ * Real.sin (ω * y σ) + ω * (g σ * Real.cos (ω * y σ))) σ := by
    intro σ hσ
    have hsin_d : HasDerivAt (fun s => Real.sin (ω * y s))
        (Real.cos (ω * y σ) * (ω * Real.sin (θ σ))) σ :=
      HasDerivAt.sin ((hy σ hσ).const_mul ω)
    have hprod := (hg σ hσ).mul hsin_d
    convert hprod using 1
    have hs : Real.sin (θ σ) ≠ 0 := hsin σ hσ
    field_simp [hs]
  have hF_int : IntervalIntegrable
      (fun σ => dg σ * Real.sin (ω * y σ) + ω * (g σ * Real.cos (ω * y σ))) volume a b := by
    have h1 : IntervalIntegrable (fun σ => dg σ * Real.sin (ω * y σ)) volume a b := by
      convert hint2 using 1; ext σ; ring
    exact h1.add (hint1.const_mul ω)
  have hftc : (∫ σ in a..b, (dg σ * Real.sin (ω * y σ) + ω * (g σ * Real.cos (ω * y σ))))
      = F b - F a :=
    integral_eq_sub_of_hasDerivAt hF_deriv hF_int
  have hFa : F a = 0 := by simp [F, hga]
  have hFb : F b = 0 := by simp [F, hgb]
  rw [hFa, hFb, sub_zero] at hftc
  have h1 : IntervalIntegrable (fun σ => dg σ * Real.sin (ω * y σ)) volume a b := by
    convert hint2 using 1; ext σ; ring
  rw [integral_add h1 (hint1.const_mul ω), intervalIntegral.integral_const_mul] at hftc
  have hcomm : (∫ σ in a..b, dg σ * Real.sin (ω * y σ))
      = ∫ σ in a..b, Real.sin (ω * y σ) * dg σ := by
    congr 1; ext σ; ring
  rw [hcomm] at hftc
  field_simp [hω]
  linarith

/-- **Oscillatory integration by parts (`sin` case) along an arc `y' = sin θ`.**
If `g a = g b = 0`, `y' = sin θ`, `sin θ ≠ 0`, and `(g / sin θ)' = dg`, then
`∫ σ in a..b, g σ * sin (ω * y σ) = (1 / ω) * ∫ σ in a..b, cos (ω * y σ) * dg σ`. -/
theorem ibp_sin_freq {a b ω : ℝ} (hω : ω ≠ 0)
    {y θ g dg : ℝ → ℝ}
    (hy : ∀ σ ∈ Set.uIcc a b, HasDerivAt y (Real.sin (θ σ)) σ)
    (hsin : ∀ σ ∈ Set.uIcc a b, Real.sin (θ σ) ≠ 0)
    (hg : ∀ σ ∈ Set.uIcc a b, HasDerivAt (fun s => g s / Real.sin (θ s)) (dg σ) σ)
    (hga : g a = 0) (hgb : g b = 0)
    (hint1 : IntervalIntegrable (fun σ => g σ * Real.sin (ω * y σ)) volume a b)
    (hint2 : IntervalIntegrable (fun σ => Real.cos (ω * y σ) * dg σ) volume a b) :
    (∫ σ in a..b, g σ * Real.sin (ω * y σ))
      = (1 / ω) * ∫ σ in a..b, Real.cos (ω * y σ) * dg σ := by
  let F : ℝ → ℝ := fun σ => (g σ / Real.sin (θ σ)) * Real.cos (ω * y σ)
  have hF_deriv : ∀ σ ∈ Set.uIcc a b,
      HasDerivAt F (dg σ * Real.cos (ω * y σ) - ω * (g σ * Real.sin (ω * y σ))) σ := by
    intro σ hσ
    have hcos_d : HasDerivAt (fun s => Real.cos (ω * y s))
        (-Real.sin (ω * y σ) * (ω * Real.sin (θ σ))) σ :=
      HasDerivAt.cos ((hy σ hσ).const_mul ω)
    have hprod := (hg σ hσ).mul hcos_d
    convert hprod using 1
    have hs : Real.sin (θ σ) ≠ 0 := hsin σ hσ
    field_simp [hs]
    ring
  have hF_int : IntervalIntegrable
      (fun σ => dg σ * Real.cos (ω * y σ) - ω * (g σ * Real.sin (ω * y σ))) volume a b := by
    have h1 : IntervalIntegrable (fun σ => dg σ * Real.cos (ω * y σ)) volume a b := by
      convert hint2 using 1; ext σ; ring
    exact h1.sub (hint1.const_mul ω)
  have hftc : (∫ σ in a..b, (dg σ * Real.cos (ω * y σ) - ω * (g σ * Real.sin (ω * y σ))))
      = F b - F a :=
    integral_eq_sub_of_hasDerivAt hF_deriv hF_int
  have hFa : F a = 0 := by simp [F, hga]
  have hFb : F b = 0 := by simp [F, hgb]
  rw [hFa, hFb, sub_zero] at hftc
  have h1 : IntervalIntegrable (fun σ => dg σ * Real.cos (ω * y σ)) volume a b := by
    convert hint2 using 1; ext σ; ring
  rw [integral_sub h1 (hint1.const_mul ω), intervalIntegral.integral_const_mul] at hftc
  have hcomm : (∫ σ in a..b, dg σ * Real.cos (ω * y σ))
      = ∫ σ in a..b, Real.cos (ω * y σ) * dg σ := by
    congr 1; ext σ; ring
  rw [hcomm] at hftc
  field_simp [hω]
  linarith

/-- **Exact `J₂` reduction identity (eq. (4.6) of Lemma 4.1).**
Substituting `cos²(k y) = ½ + ½ cos(2 k y)` and integrating `cos(2 k y)` by parts once yields:
`(t ε² / (4 k^(2r))) ∫ χ² ρ_s cos²(k y) dσ
  = (t ε² / (8 k^(2r))) ∫ χ² ρ_s dσ
    - (t ε² / (16 k^(2r+1))) ∫ sin(2 k y) · (χ² ρ_s / sin θ)' dσ`. -/
theorem arc_J2_identity {a b t ε k : ℝ} {r : ℕ} (hk : k ≠ 0)
    {y θ χ ρ d2 : ℝ → ℝ}
    (hy : ∀ σ ∈ Set.uIcc a b, HasDerivAt y (Real.sin (θ σ)) σ)
    (hsin : ∀ σ ∈ Set.uIcc a b, Real.sin (θ σ) ≠ 0)
    (hd2 : ∀ σ ∈ Set.uIcc a b, HasDerivAt (fun s => (χ s) ^ 2 * ρ s / Real.sin (θ s)) (d2 σ) σ)
    (hχa : χ a = 0) (hχb : χ b = 0)
    (hi_base : IntervalIntegrable (fun σ => (χ σ) ^ 2 * ρ σ) volume a b)
    (hi_cos2 : IntervalIntegrable (fun σ => (χ σ) ^ 2 * ρ σ * Real.cos ((2 * k) * y σ)) volume a b)
    (hi_rem : IntervalIntegrable (fun σ => Real.sin ((2 * k) * y σ) * d2 σ) volume a b) :
    (t * ε ^ 2 / (4 * k ^ (2 * r))) * ∫ σ in a..b, (χ σ) ^ 2 * ρ σ * (Real.cos (k * y σ)) ^ 2
      = (t * ε ^ 2 / (8 * k ^ (2 * r))) * (∫ σ in a..b, (χ σ) ^ 2 * ρ σ)
        - (t * ε ^ 2 / (16 * k ^ (2 * r + 1))) * ∫ σ in a..b, Real.sin (2 * k * y σ) * d2 σ := by
  have hcos_sq : ∀ σ, (χ σ) ^ 2 * ρ σ * (Real.cos (k * y σ)) ^ 2
      = (1 / 2 : ℝ) * ((χ σ) ^ 2 * ρ σ) + (1 / 2 : ℝ) * ((χ σ) ^ 2 * ρ σ * Real.cos ((2 * k) * y σ)) := by
    intro σ
    have h2 := Real.cos_two_mul (k * y σ)
    have hmul : 2 * (k * y σ) = (2 * k) * y σ := by ring
    rw [hmul] at h2
    have hcs : (Real.cos (k * y σ)) ^ 2 = (1 + Real.cos ((2 * k) * y σ)) / 2 := by linarith
    rw [hcs]; ring
  have hsplit : (∫ σ in a..b, (χ σ) ^ 2 * ρ σ * (Real.cos (k * y σ)) ^ 2)
      = (1 / 2 : ℝ) * (∫ σ in a..b, (χ σ) ^ 2 * ρ σ)
        + (1 / 2 : ℝ) * ∫ σ in a..b, (χ σ) ^ 2 * ρ σ * Real.cos ((2 * k) * y σ) := by
    have hfun : (fun σ => (χ σ) ^ 2 * ρ σ * (Real.cos (k * y σ)) ^ 2)
        = fun σ => (1 / 2 : ℝ) * ((χ σ) ^ 2 * ρ σ)
          + (1 / 2 : ℝ) * ((χ σ) ^ 2 * ρ σ * Real.cos ((2 * k) * y σ)) := funext hcos_sq
    rw [hfun, integral_add (hi_base.const_mul _) (hi_cos2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hibp := ibp_cos_freq (ω := 2 * k) (mul_ne_zero two_ne_zero hk)
    hy hsin hd2 (by simp [hχa]) (by simp [hχb]) hi_cos2 hi_rem
  rw [hsplit, hibp]
  have hpow : k ^ (2 * r + 1) = k ^ (2 * r) * k := pow_succ k (2 * r)
  have hpow_ne : k ^ (2 * r) ≠ 0 := pow_ne_zero _ hk
  rw [hpow]
  field_simp [hk, hpow_ne]
  ring

/-- **Exact `J₁` resonant refraction identity (Step 2 of Lemma 4.1).**
Integrating `J₁ = (ε / (2 k^r)) ∫ χ ρ_s cos(k y) dσ` by parts once along the exact
conformal geodesic ODE `θ' = κ₀ + κ_gr + κ_w` isolates the unique resonant refraction term
`-(t ε² / (8 k^(2r))) ∫ χ² ρ_s cot² θ dσ`, with all signs and constants verified exactly. -/
theorem arc_J1_resonant_identity {a b t ε k : ℝ} {r : ℕ} (hr : 1 ≤ r) (hk : k ≠ 0)
    {y θ χ ρ dχρ κ₀ κ_w g_sec H₁ d_cot : ℝ → ℝ}
    (hy : ∀ σ ∈ Set.uIcc a b, HasDerivAt y (Real.sin (θ σ)) σ)
    (hsin : ∀ σ ∈ Set.uIcc a b, Real.sin (θ σ) ≠ 0)
    (hχρ : ∀ σ ∈ Set.uIcc a b, HasDerivAt (fun s => χ s * ρ s) (dχρ σ) σ)
    (hθ : ∀ σ ∈ Set.uIcc a b,
      HasDerivAt θ
        (κ₀ σ + (-(t * ε / (2 * k ^ (r - 1))) * χ σ * Real.cos (θ σ) * Real.sin (k * y σ)
          + (t * ε / (2 * k ^ r)) * g_sec σ * Real.cos (k * y σ)) + κ_w σ) σ)
    (hH₁ : ∀ σ, H₁ σ = dχρ σ / Real.sin (θ σ)
        - χ σ * ρ σ * Real.cos (θ σ) / (Real.sin (θ σ)) ^ 2 * κ₀ σ)
    (hd_cot : ∀ σ ∈ Set.uIcc a b,
      HasDerivAt (fun s => (χ s) ^ 2 * ρ s * (Real.cos (θ s) / Real.sin (θ s)) ^ 2 / Real.sin (θ s))
        (d_cot σ) σ)
    (hχa : χ a = 0) (hχb : χ b = 0)
    -- Integrability hypotheses for the pieces
    (hi_J1 : IntervalIntegrable (fun σ => χ σ * ρ σ * Real.cos (k * y σ)) volume a b)
    (hi_H1 : IntervalIntegrable (fun σ => Real.sin (k * y σ) * H₁ σ) volume a b)
    (hi_cot : IntervalIntegrable (fun σ => (χ σ) ^ 2 * ρ σ * (Real.cos (θ σ) / Real.sin (θ σ)) ^ 2) volume a b)
    (hi_cot_cos2 : IntervalIntegrable
      (fun σ => (χ σ) ^ 2 * ρ σ * (Real.cos (θ σ) / Real.sin (θ σ)) ^ 2 * Real.cos ((2 * k) * y σ)) volume a b)
    (hi_dcot : IntervalIntegrable (fun σ => Real.sin ((2 * k) * y σ) * d_cot σ) volume a b)
    (hi_sec : IntervalIntegrable
      (fun σ => χ σ * ρ σ * (Real.cos (θ σ) / (Real.sin (θ σ)) ^ 2) * g_sec σ *
        Real.sin (k * y σ) * Real.cos (k * y σ)) volume a b)
    (hi_kw : IntervalIntegrable
      (fun σ => χ σ * ρ σ * (Real.cos (θ σ) / (Real.sin (θ σ)) ^ 2) * κ_w σ *
        Real.sin (k * y σ)) volume a b) :
    (ε / (2 * k ^ r)) * (∫ σ in a..b, χ σ * ρ σ * Real.cos (k * y σ))
      = -(t * ε ^ 2 / (8 * k ^ (2 * r))) *
          (∫ σ in a..b, (χ σ) ^ 2 * ρ σ * (Real.cos (θ σ) / Real.sin (θ σ)) ^ 2)
        - (t * ε ^ 2 / (16 * k ^ (2 * r + 1))) *
          (∫ σ in a..b, Real.sin (2 * k * y σ) * d_cot σ)
        + (t * ε ^ 2 / (4 * k ^ (2 * r + 1))) *
          (∫ σ in a..b, χ σ * ρ σ * (Real.cos (θ σ) / (Real.sin (θ σ)) ^ 2) * g_sec σ *
            Real.sin (k * y σ) * Real.cos (k * y σ))
        + (ε / (2 * k ^ (r + 1))) *
          (∫ σ in a..b, χ σ * ρ σ * (Real.cos (θ σ) / (Real.sin (θ σ)) ^ 2) * κ_w σ *
            Real.sin (k * y σ))
        - (ε / (2 * k ^ (r + 1))) *
          (∫ σ in a..b, Real.sin (k * y σ) * H₁ σ) := by
  -- Shorthand for the geodesic curvature pieces.
  let κ_gr : ℝ → ℝ := fun σ =>
    -(t * ε / (2 * k ^ (r - 1))) * χ σ * Real.cos (θ σ) * Real.sin (k * y σ)
      + (t * ε / (2 * k ^ r)) * g_sec σ * Real.cos (k * y σ)
  let dg : ℝ → ℝ := fun σ =>
    H₁ σ - χ σ * ρ σ * (Real.cos (θ σ) / (Real.sin (θ σ)) ^ 2) * (κ_gr σ + κ_w σ)
  -- Verify `(χ ρ / sin θ)' = dg` on `[a, b]`.
  have hdg : ∀ σ ∈ Set.uIcc a b,
      HasDerivAt (fun s => χ s * ρ s / Real.sin (θ s)) (dg σ) σ := by
    intro σ hσ
    have hs : Real.sin (θ σ) ≠ 0 := hsin σ hσ
    have hsin_d : HasDerivAt (fun s => Real.sin (θ s))
        (Real.cos (θ σ) * (κ₀ σ + κ_gr σ + κ_w σ)) σ :=
      (Real.hasDerivAt_sin (θ σ)).comp σ (hθ σ hσ)
    have hq := (hχρ σ hσ).div hsin_d hs
    convert hq using 1
    simp only [dg, hH₁ σ]
    field_simp [hs]
    ring
  -- Expand `sin(k y) * dg` into the 4 integrable pieces.
  have h_res_split : ∀ σ,
      Real.sin (k * y σ) * dg σ
        = Real.sin (k * y σ) * H₁ σ
          + (t * ε / (4 * k ^ (r - 1))) *
              ((χ σ) ^ 2 * ρ σ * (Real.cos (θ σ) / Real.sin (θ σ)) ^ 2)
          - (t * ε / (4 * k ^ (r - 1))) *
              ((χ σ) ^ 2 * ρ σ * (Real.cos (θ σ) / Real.sin (θ σ)) ^ 2 * Real.cos ((2 * k) * y σ))
          - (t * ε / (2 * k ^ r)) *
              (χ σ * ρ σ * (Real.cos (θ σ) / (Real.sin (θ σ)) ^ 2) * g_sec σ *
                Real.sin (k * y σ) * Real.cos (k * y σ))
          - (χ σ * ρ σ * (Real.cos (θ σ) / (Real.sin (θ σ)) ^ 2) * κ_w σ *
              Real.sin (k * y σ)) := by
    intro σ
    have hsin2 : (Real.sin (k * y σ)) ^ 2 = (1 - Real.cos ((2 * k) * y σ)) / 2 := by
      have h2 := Real.cos_two_mul' (k * y σ)
      have hpyth := Real.cos_sq_add_sin_sq (k * y σ)
      have hmul : 2 * (k * y σ) = (2 * k) * y σ := by ring
      rw [hmul] at h2
      linarith
    simp only [dg, κ_gr]
    -- All three minus signs cancel cleanly: `-(-(t ε / 2 k^{r-1}) ...) = +(t ε / 2 k^{r-1}) ...`
    -- (and the outer `-1/k` from `ibp_cos_freq` then supplies the final minus sign!).
    have hsq : Real.sin (k * y σ) * Real.sin (k * y σ) = (Real.sin (k * y σ)) ^ 2 := by ring
    have hdiv : (Real.cos (θ σ) / Real.sin (θ σ)) ^ 2 = (Real.cos (θ σ)) ^ 2 / (Real.sin (θ σ)) ^ 2 :=
      div_pow _ _ 2
    rw [hdiv]
    calc Real.sin (k * y σ) *
          (H₁ σ - χ σ * ρ σ * (Real.cos (θ σ) / Real.sin (θ σ) ^ 2) *
            (-(t * ε / (2 * k ^ (r - 1))) * χ σ * Real.cos (θ σ) * Real.sin (k * y σ) +
              t * ε / (2 * k ^ r) * g_sec σ * Real.cos (k * y σ) + κ_w σ))
        = Real.sin (k * y σ) * H₁ σ
          + (t * ε / (2 * k ^ (r - 1))) *
              ((χ σ) ^ 2 * ρ σ * ((Real.cos (θ σ)) ^ 2 / (Real.sin (θ σ)) ^ 2)) *
              (Real.sin (k * y σ)) ^ 2
          - (t * ε / (2 * k ^ r)) *
              (χ σ * ρ σ * (Real.cos (θ σ) / (Real.sin (θ σ)) ^ 2) * g_sec σ *
                Real.sin (k * y σ) * Real.cos (k * y σ))
          - (χ σ * ρ σ * (Real.cos (θ σ) / (Real.sin (θ σ)) ^ 2) * κ_w σ *
              Real.sin (k * y σ)) := by ring
      _ = _ := by rw [hsin2]; ring
  have hi_dg : IntervalIntegrable (fun σ => Real.sin (k * y σ) * dg σ) volume a b := by
    rw [show (fun σ => Real.sin (k * y σ) * dg σ) = _ from funext h_res_split]
    exact (((hi_H1.add (hi_cot.const_mul _)).sub (hi_cot_cos2.const_mul _)).sub
      (hi_sec.const_mul _)).sub hi_kw
  -- Apply first integration by parts to `J₁`.
  have hibp1 := ibp_cos_freq (ω := k) hk hy hsin hdg (by simp [hχa]) (by simp [hχb]) hi_J1 hi_dg
  -- Integrate the `cos(2 k y)` resonant oscillation by parts once.
  have hibp2 := ibp_cos_freq (ω := 2 * k) (mul_ne_zero two_ne_zero hk)
    hy hsin hd_cot (by simp [hχa]) (by simp [hχb]) hi_cot_cos2 hi_dcot
  -- Expand `∫ sin(k y) * dg`.
  have hint_dg : (∫ σ in a..b, Real.sin (k * y σ) * dg σ)
      = (∫ σ in a..b, Real.sin (k * y σ) * H₁ σ)
        + (t * ε / (4 * k ^ (r - 1))) *
            (∫ σ in a..b, (χ σ) ^ 2 * ρ σ * (Real.cos (θ σ) / Real.sin (θ σ)) ^ 2)
        - (t * ε / (4 * k ^ (r - 1))) *
            (∫ σ in a..b, (χ σ) ^ 2 * ρ σ * (Real.cos (θ σ) / Real.sin (θ σ)) ^ 2 *
              Real.cos ((2 * k) * y σ))
        - (t * ε / (2 * k ^ r)) *
            (∫ σ in a..b, χ σ * ρ σ * (Real.cos (θ σ) / (Real.sin (θ σ)) ^ 2) * g_sec σ *
              Real.sin (k * y σ) * Real.cos (k * y σ))
        - (∫ σ in a..b, χ σ * ρ σ * (Real.cos (θ σ) / (Real.sin (θ σ)) ^ 2) * κ_w σ *
            Real.sin (k * y σ)) := by
    rw [show (fun σ => Real.sin (k * y σ) * dg σ) = _ from funext h_res_split]
    rw [integral_sub (((hi_H1.add (hi_cot.const_mul _)).sub (hi_cot_cos2.const_mul _)).sub
          (hi_sec.const_mul _)) hi_kw,
        integral_sub ((hi_H1.add (hi_cot.const_mul _)).sub (hi_cot_cos2.const_mul _))
          (hi_sec.const_mul _),
        integral_sub (hi_H1.add (hi_cot.const_mul _)) (hi_cot_cos2.const_mul _),
        integral_add hi_H1 (hi_cot.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
  rw [hibp1, hint_dg, hibp2]
  -- Match the exact powers of `k`: `k^r * k * k^(r-1) = k^(2r)` and `k^r * k * k^r = k^(2r+1)`.
  have hk_r : k ^ r = k ^ (r - 1) * k := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
  have hk_2r : k ^ (2 * r) = k ^ r * k ^ r := by rw [two_mul, pow_add]
  have hk_r1 : k ^ (r + 1) = k ^ r * k := pow_succ k r
  have hk_2r1 : k ^ (2 * r + 1) = k ^ (2 * r) * k := pow_succ k (2 * r)
  have hne_rm1 : k ^ (r - 1) ≠ 0 := pow_ne_zero _ hk
  have hne_r : k ^ r ≠ 0 := pow_ne_zero _ hk
  have hne_2r : k ^ (2 * r) ≠ 0 := pow_ne_zero _ hk
  rw [hk_2r1, hk_r1, hk_2r, hk_r]
  field_simp [hk, hne_rm1]
  ring

/-- **Inductive `m`-fold oscillatory integration by parts (Step 2, third bullet of Lemma 4.1).**
Alternately integrating `sin(k y)` and `cos(k y)` by parts `m` times while peeling off
`κ_gr` and `κ_w` undifferentiated at every step yields an explicit `O(k^{-(p+m)} + k^{-(p+1)-(r-1)} + δ_w)`
bound. Setting `p = r + 1` and `m = r` gives `k^{-(2r+1)} + δ_w`. -/
theorem inductive_ibp_bound {a b k : ℝ} (hab : a ≤ b) (hk1 : 1 ≤ k)
    {y θ κ_gr κ_w : ℝ → ℝ}
    (hy : ∀ σ ∈ Set.uIcc a b, HasDerivAt y (Real.sin (θ σ)) σ)
    (hsin : ∀ σ ∈ Set.uIcc a b, Real.sin (θ σ) ≠ 0)
    {M_gr M_w δ_w : ℝ} (hM_gr : 0 ≤ M_gr) (hM_w : 0 ≤ M_w) (hδ_w : 0 ≤ δ_w)
    (hκ_gr : ∀ σ ∈ Set.Icc a b, |κ_gr σ| ≤ M_gr)
    (hκ_w : ∀ σ ∈ Set.Icc a b, |κ_w σ| ≤ M_w * δ_w) :
    ∀ (m : ℕ) (p : ℕ) (useSin : Bool)
      (H : ℕ → ℝ → ℝ) (P : ℕ → ℝ → ℝ) (M_H M_P : ℝ),
      0 ≤ M_H → 0 ≤ M_P →
      (∀ j < m, H j a = 0 ∧ H j b = 0) →
      (∀ j < m, ∀ σ ∈ Set.uIcc a b,
        HasDerivAt (fun s => H j s / Real.sin (θ s))
          (H (j + 1) σ + P j σ * (κ_gr σ + κ_w σ)) σ) →
      (∀ j < m, ∀ σ ∈ Set.Icc a b, |P j σ| ≤ M_P) →
      (∀ σ ∈ Set.Icc a b, |H m σ| ≤ M_H) →
      (∀ j ≤ m, IntervalIntegrable
        (fun σ => (if (xor useSin (j % 2 == 1)) then Real.sin (k * y σ) else Real.cos (k * y σ))
          * H j σ) volume a b) →
      (∀ j < m, IntervalIntegrable
        (fun σ => (if (xor useSin ((j + 1) % 2 == 1)) then Real.sin (k * y σ) else Real.cos (k * y σ))
          * (P j σ * (κ_gr σ + κ_w σ))) volume a b) →
      |(1 / k ^ p) * ∫ σ in a..b,
          (if useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) * H 0 σ|
        ≤ (M_H / k ^ (p + m) + (m : ℝ) * (M_P * M_gr / k ^ (p + 1) + M_P * M_w * δ_w)) * (b - a) := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk1
  have hk_ne : k ≠ 0 := hk_pos.ne'
  intro m
  induction m with
  | zero =>
    intro p useSin H P M_H M_P hMH _ _ _ _ hHm hiH _
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [abs_mul, abs_of_pos (div_pos one_pos (pow_pos hk_pos p))]
    have hint_le : |∫ σ in a..b, (if useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) * H 0 σ|
        ≤ M_H * (b - a) := by
      have h1 : |∫ σ in a..b, (if useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) * H 0 σ|
          ≤ ∫ σ in a..b, |(if useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) * H 0 σ| :=
        intervalIntegral.abs_integral_le_integral_abs hab
      have h2 : (∫ σ in a..b, |(if useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) * H 0 σ|)
          ≤ ∫ _ in a..b, M_H := by
        have hi0 := hiH 0 le_rfl
        have hxor0 : (xor useSin (0 % 2 == 1)) = useSin := by cases useSin <;> rfl
        simp only [hxor0] at hi0
        apply intervalIntegral.integral_mono_on hab hi0.abs intervalIntegrable_const
        intro σ hσ
        rw [abs_mul]
        have htrig : |(if useSin then Real.sin (k * y σ) else Real.cos (k * y σ))| ≤ 1 := by
          cases useSin <;> simp [Real.abs_sin_le_one, Real.abs_cos_le_one]
        calc |(if useSin then Real.sin (k * y σ) else Real.cos (k * y σ))| * |H 0 σ|
            ≤ 1 * M_H := mul_le_mul htrig (hHm σ hσ) (abs_nonneg _) zero_le_one
          _ = M_H := one_mul M_H
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      linarith
    calc (1 / k ^ p) * |∫ σ in a..b, (if useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) * H 0 σ|
        ≤ (1 / k ^ p) * (M_H * (b - a)) :=
          mul_le_mul_of_nonneg_left hint_le (div_nonneg zero_le_one (pow_nonneg hk_pos.le p))
      _ = (M_H / k ^ p) * (b - a) := by ring
  | succ m ih =>
    intro p useSin H P M_H M_P hMH hMP hHbnd hHderiv hPbd hHm hiH hiP
    -- Step 1: Integrate `H 0` by parts once, flipping `useSin` to `!useSin`.
    have hH0_bnd := hHbnd 0 (Nat.zero_lt_succ m)
    have hH0_deriv := hHderiv 0 (Nat.zero_lt_succ m)
    have htrig_flip : ∀ (b0 : Bool), (xor b0 (1 % 2 == 1)) = !b0 := by
      intro b0; cases b0 <;> rfl
    have hiH0 : IntervalIntegrable
        (fun σ => H 0 σ * (if useSin then Real.sin (k * y σ) else Real.cos (k * y σ))) volume a b := by
      convert hiH 0 (Nat.zero_le _) using 1; ext σ; cases useSin <;> simp [mul_comm]
    have hiH1 : IntervalIntegrable
        (fun σ => (if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) * H 1 σ) volume a b := by
      simpa [htrig_flip] using hiH 1 (Nat.succ_le_succ (Nat.zero_le m))
    have hiP0 : IntervalIntegrable
        (fun σ => (if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) *
          (P 0 σ * (κ_gr σ + κ_w σ))) volume a b := by
      simpa [htrig_flip] using hiP 0 (Nat.zero_lt_succ m)
    have hi_sum : IntervalIntegrable
        (fun σ => (if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) *
          (H 1 σ + P 0 σ * (κ_gr σ + κ_w σ))) volume a b := by
      have hfun : (fun σ => (if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) *
            (H 1 σ + P 0 σ * (κ_gr σ + κ_w σ)))
          = fun σ => (if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) * H 1 σ
            + (if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) *
                (P 0 σ * (κ_gr σ + κ_w σ)) := by ext σ; ring
      rw [hfun]
      exact hiH1.add hiP0
    have hibp_abs :
        |(1 / k ^ p) * ∫ σ in a..b,
            (if useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) * H 0 σ|
        = |(1 / k ^ (p + 1)) * ∫ σ in a..b,
            (if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) *
              (H 1 σ + P 0 σ * (κ_gr σ + κ_w σ))| := by
      have hcomm : (∫ σ in a..b, (if useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) * H 0 σ)
          = ∫ σ in a..b, H 0 σ * (if useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) := by
        congr 1; ext σ; ring
      rw [hcomm]
      cases useSin
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hiH0 hi_sum ⊢
        rw [ibp_cos_freq hk_ne hy hsin hH0_deriv hH0_bnd.1 hH0_bnd.2 hiH0 hi_sum]
        rw [show (1 / k ^ p) * (-(1 / k) * ∫ σ in a..b,
              Real.sin (k * y σ) * (H 1 σ + P 0 σ * (κ_gr σ + κ_w σ)))
            = -((1 / k ^ (p + 1)) * ∫ σ in a..b,
              Real.sin (k * y σ) * (H 1 σ + P 0 σ * (κ_gr σ + κ_w σ))) by
              rw [pow_succ]; ring, abs_neg]
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hiH0 hi_sum ⊢
        rw [ibp_sin_freq hk_ne hy hsin hH0_deriv hH0_bnd.1 hH0_bnd.2 hiH0 hi_sum]
        congr 1
        rw [pow_succ]; ring
    rw [hibp_abs]
    -- Split the integral into the smooth `H 1` part and the peeled-off `P 0 * (κ_gr + κ_w)` part.
    have hsplit : (∫ σ in a..b, (if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) *
          (H 1 σ + P 0 σ * (κ_gr σ + κ_w σ)))
        = (∫ σ in a..b, (if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) * H 1 σ)
          + ∫ σ in a..b, (if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) *
              (P 0 σ * (κ_gr σ + κ_w σ)) := by
      have hfun : (fun σ => (if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) *
            (H 1 σ + P 0 σ * (κ_gr σ + κ_w σ)))
          = fun σ => (if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) * H 1 σ
            + (if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) *
                (P 0 σ * (κ_gr σ + κ_w σ)) := by ext σ; ring
      rw [hfun, integral_add hiH1 hiP0]
    rw [hsplit, mul_add]
    have htri := abs_add_le
      ((1 / k ^ (p + 1)) * ∫ σ in a..b, (if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) * H 1 σ)
      ((1 / k ^ (p + 1)) * ∫ σ in a..b, (if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) *
        (P 0 σ * (κ_gr σ + κ_w σ)))
    -- Bound the peeled-off term at step 0.
    have hP0_bound : |(1 / k ^ (p + 1)) * ∫ σ in a..b,
          (if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) *
            (P 0 σ * (κ_gr σ + κ_w σ))|
        ≤ (M_P * M_gr / k ^ (p + 1) + M_P * M_w * δ_w) * (b - a) := by
      rw [abs_mul, abs_of_pos (div_pos one_pos (pow_pos hk_pos (p + 1)))]
      have hint_le : |∫ σ in a..b, (if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) *
            (P 0 σ * (κ_gr σ + κ_w σ))|
          ≤ (M_P * (M_gr + M_w * δ_w)) * (b - a) := by
        have h1 : |∫ σ in a..b, (if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) *
              (P 0 σ * (κ_gr σ + κ_w σ))|
            ≤ ∫ σ in a..b, |(if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) *
              (P 0 σ * (κ_gr σ + κ_w σ))| :=
          intervalIntegral.abs_integral_le_integral_abs hab
        have h2 : (∫ σ in a..b, |(if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) *
              (P 0 σ * (κ_gr σ + κ_w σ))|)
            ≤ ∫ _ in a..b, M_P * (M_gr + M_w * δ_w) := by
          apply intervalIntegral.integral_mono_on hab hiP0.abs intervalIntegrable_const
          intro σ hσ
          rw [abs_mul, abs_mul]
          have htrig : |(if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ))| ≤ 1 := by
            cases !useSin <;> simp [Real.abs_sin_le_one, Real.abs_cos_le_one]
          have hsum : |κ_gr σ + κ_w σ| ≤ M_gr + M_w * δ_w :=
            (abs_add_le _ _).trans (add_le_add (hκ_gr σ hσ) (hκ_w σ hσ))
          have hP0σ : |P 0 σ| ≤ M_P := hPbd 0 (Nat.zero_lt_succ m) σ hσ
          have hprod : |P 0 σ| * |κ_gr σ + κ_w σ| ≤ M_P * (M_gr + M_w * δ_w) :=
            mul_le_mul hP0σ hsum (abs_nonneg _) hMP
          calc |(if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ))| *
                (|P 0 σ| * |κ_gr σ + κ_w σ|)
              ≤ 1 * (M_P * (M_gr + M_w * δ_w)) :=
                mul_le_mul htrig hprod (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
            _ = M_P * (M_gr + M_w * δ_w) := one_mul _
        rw [intervalIntegral.integral_const, smul_eq_mul] at h2
        linarith
      have hkp1_ge : (1 : ℝ) ≤ k ^ (p + 1) := one_le_pow₀ hk1
      have hinv_le1 : 1 / k ^ (p + 1) ≤ 1 := (div_le_one (pow_pos hk_pos (p + 1))).mpr hkp1_ge
      have hnonneg_w : 0 ≤ M_P * M_w * δ_w := mul_nonneg (mul_nonneg hMP hM_w) hδ_w
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      calc (1 / k ^ (p + 1)) * |∫ σ in a..b, (if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) *
              (P 0 σ * (κ_gr σ + κ_w σ))|
          ≤ (1 / k ^ (p + 1)) * (M_P * (M_gr + M_w * δ_w) * (b - a)) :=
            mul_le_mul_of_nonneg_left hint_le (div_nonneg zero_le_one (pow_nonneg hk_pos.le (p + 1)))
        _ = (M_P * M_gr / k ^ (p + 1) + (1 / k ^ (p + 1)) * (M_P * M_w * δ_w)) * (b - a) := by ring
        _ ≤ (M_P * M_gr / k ^ (p + 1) + 1 * (M_P * M_w * δ_w)) * (b - a) := by
            apply mul_le_mul_of_nonneg_right _ hba
            linarith [mul_le_mul_of_nonneg_right hinv_le1 hnonneg_w]
        _ = (M_P * M_gr / k ^ (p + 1) + M_P * M_w * δ_w) * (b - a) := by ring
    -- Apply induction hypothesis to shifted sequences `H (· + 1)`, `P (· + 1)`, `p + 1`, `!useSin`.
    have hparity : ∀ (j : ℕ), xor (!useSin) (j % 2 == 1) = xor useSin ((j + 1) % 2 == 1) := by
      intro j
      rcases Nat.mod_two_eq_zero_or_one j with h | h <;> cases useSin <;> simp [Nat.add_mod, h]
    have hIH := ih (p + 1) (!useSin) (fun j => H (j + 1)) (fun j => P (j + 1)) M_H M_P hMH hMP
      (fun j hj => hHbnd (j + 1) (Nat.succ_lt_succ hj))
      (fun j hj => hHderiv (j + 1) (Nat.succ_lt_succ hj))
      (fun j hj => hPbd (j + 1) (Nat.succ_lt_succ hj))
      hHm
      (fun j hj => by simpa [hparity j] using hiH (j + 1) (Nat.succ_le_succ hj))
      (fun j hj => by simpa [hparity (j + 1)] using hiP (j + 1) (Nat.succ_lt_succ hj))
    -- Note `k^(p+2) ≥ k^(p+1)`, so `1 / k^(p+2) ≤ 1 / k^(p+1)`.
    have hkp_mono : M_P * M_gr / k ^ (p + 1 + 1) ≤ M_P * M_gr / k ^ (p + 1) := by
      have hpow_le : k ^ (p + 1) ≤ k ^ (p + 1 + 1) := by
        rw [pow_succ k (p + 1)]; exact le_mul_of_one_le_right (pow_nonneg hk_pos.le (p + 1)) hk1
      exact div_le_div_of_nonneg_left (mul_nonneg hMP hM_gr) (pow_pos hk_pos (p + 1)) hpow_le
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hIH' : |(1 / k ^ (p + 1)) * ∫ σ in a..b,
          (if !useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) * H 1 σ|
        ≤ (M_H / k ^ (p + (m + 1)) + (m : ℝ) * (M_P * M_gr / k ^ (p + 1) + M_P * M_w * δ_w)) * (b - a) := by
      calc _ ≤ (M_H / k ^ (p + 1 + m) + (m : ℝ) * (M_P * M_gr / k ^ (p + 1 + 1) + M_P * M_w * δ_w)) * (b - a) := hIH
        _ ≤ (M_H / k ^ (p + (m + 1)) + (m : ℝ) * (M_P * M_gr / k ^ (p + 1) + M_P * M_w * δ_w)) * (b - a) := by
          rw [show p + 1 + m = p + (m + 1) by omega]
          apply mul_le_mul_of_nonneg_right _ hba
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith
    calc _ ≤ _ := htri
      _ ≤ (M_H / k ^ (p + (m + 1)) + (m : ℝ) * (M_P * M_gr / k ^ (p + 1) + M_P * M_w * δ_w)) * (b - a)
          + (M_P * M_gr / k ^ (p + 1) + M_P * M_w * δ_w) * (b - a) := add_le_add hIH' hP0_bound
      _ = (M_H / k ^ (p + (m + 1)) + ((m + 1 : ℕ) : ℝ) * (M_P * M_gr / k ^ (p + 1) + M_P * M_w * δ_w)) * (b - a) := by
          push_cast; ring

/-- **Paper Specialization of `inductive_ibp_bound` (Lemma 4.1, Step 3):**
Taking `p = r + 1`, `m = r` (for `r ≥ 1`), and `M_gr = C_gr / k^(r - 1)` (reflecting
`|κ_gr| = O(k^{-(r-1)})` from the `O(k^{-r})` metric perturbation) yields the exact
`O(k^{-(2r+1)} + δ_w)` error bound of Lemma 4.1 for EVERY regularity `r ≥ 1`! -/
theorem inductive_ibp_paper_specialization {a b k : ℝ} (hab : a ≤ b) (hk1 : 1 ≤ k)
    {r : ℕ} (hr : 1 ≤ r)
    {y θ κ_gr κ_w : ℝ → ℝ}
    (hy : ∀ σ ∈ Set.uIcc a b, HasDerivAt y (Real.sin (θ σ)) σ)
    (hsin : ∀ σ ∈ Set.uIcc a b, Real.sin (θ σ) ≠ 0)
    {C_gr M_w δ_w : ℝ} (hC_gr : 0 ≤ C_gr) (hM_w : 0 ≤ M_w) (hδ_w : 0 ≤ δ_w)
    (hκ_gr : ∀ σ ∈ Set.Icc a b, |κ_gr σ| ≤ C_gr / k ^ (r - 1))
    (hκ_w : ∀ σ ∈ Set.Icc a b, |κ_w σ| ≤ M_w * δ_w)
    (useSin : Bool)
    (H P : ℕ → ℝ → ℝ) (M_H M_P : ℝ) (hMH : 0 ≤ M_H) (hMP : 0 ≤ M_P)
    (hHbnd : ∀ j < r, H j a = 0 ∧ H j b = 0)
    (hHderiv : ∀ j < r, ∀ σ ∈ Set.uIcc a b,
      HasDerivAt (fun s => H j s / Real.sin (θ s))
        (H (j + 1) σ + P j σ * (κ_gr σ + κ_w σ)) σ)
    (hPbd : ∀ j < r, ∀ σ ∈ Set.Icc a b, |P j σ| ≤ M_P)
    (hHr : ∀ σ ∈ Set.Icc a b, |H r σ| ≤ M_H)
    (hiH : ∀ j ≤ r, IntervalIntegrable
      (fun σ => (if xor useSin (j % 2 == 1) then Real.sin (k * y σ) else Real.cos (k * y σ))
        * H j σ) volume a b)
    (hiP : ∀ j < r, IntervalIntegrable
      (fun σ => (if xor useSin ((j + 1) % 2 == 1) then Real.sin (k * y σ) else Real.cos (k * y σ))
        * (P j σ * (κ_gr σ + κ_w σ))) volume a b) :
    |(1 / k ^ (r + 1)) * ∫ σ in a..b,
        (if useSin then Real.sin (k * y σ) else Real.cos (k * y σ)) * H 0 σ|
      ≤ ((M_H + (r : ℝ) * M_P * C_gr) / k ^ (2 * r + 1)
          + ((r : ℝ) * M_P * M_w) * δ_w) * (b - a) := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk1
  have hM_gr : 0 ≤ C_gr / k ^ (r - 1) := div_nonneg hC_gr (pow_nonneg hk_pos.le _)
  have hbase := inductive_ibp_bound hab hk1 hy hsin hM_gr hM_w hδ_w hκ_gr hκ_w
    r (r + 1) useSin H P M_H M_P hMH hMP hHbnd hHderiv hPbd hHr hiH hiP
  have hpow1 : r + 1 + r = 2 * r + 1 := by omega
  have hpow2 : r - 1 + (r + 1 + 1) = 2 * r + 1 := by omega
  have heq : M_H / k ^ (r + 1 + r)
      + (r : ℝ) * (M_P * (C_gr / k ^ (r - 1)) / k ^ (r + 1 + 1) + M_P * M_w * δ_w)
      = (M_H + (r : ℝ) * M_P * C_gr) / k ^ (2 * r + 1) + ((r : ℝ) * M_P * M_w) * δ_w := by
    rw [hpow1]
    have hdiv : M_P * (C_gr / k ^ (r - 1)) / k ^ (r + 1 + 1)
        = (M_P * C_gr) / k ^ (2 * r + 1) := by
      rw [← mul_div_assoc, div_div, ← pow_add, hpow2]
    rw [hdiv]
    ring
  rw [heq] at hbase
  exact hbase

/-- **Step 3 of Lemma 4.1: Dropping `-cot² θ ≤ 0`, summing over finitely many arcs,
and substituting the contact derivatives (4.2) to obtain the transverse refraction bound (4.1).** -/
theorem transverse_refraction_sum_arcs {q : ℕ}
    {t ε k C₁ C₂ δ_w L_γ int_dt int_ds : ℝ} {r : ℕ}
    (ht : 0 ≤ t) (hk_pos : 0 < k) (hδ_w : 0 ≤ δ_w)
    {arc_fk arc_χ2 arc_cot2 arc_L : Fin q → ℝ}
    (harc_L_sum : ∑ ℓ : Fin q, arc_L ℓ ≤ L_γ)
    (harc_cot2_nonneg : ∀ ℓ, 0 ≤ arc_cot2 ℓ)
    -- Arcwise asymptotic identity from Steps 2 & 3 (dropping `-cot² θ` happens right here!)
    (harc_id : ∀ ℓ : Fin q,
      arc_fk ℓ ≤ (t * ε ^ 2 / (8 * k ^ (2 * r))) * (arc_χ2 ℓ - arc_cot2 ℓ)
        + (C₁ / k ^ (2 * r + 1) + C₂ * δ_w) * arc_L ℓ)
    -- Contact derivative identities (4.2)
    {C_dt C_ds : ℝ}
    (hdt : int_dt ≤ (∑ ℓ : Fin q, arc_fk ℓ) + C_dt * δ_w * L_γ)
    (hds : (1 / 2 : ℝ) * (∑ ℓ : Fin q, arc_χ2 ℓ) ≤ int_ds + C_ds * δ_w * L_γ)
    (hC1_nonneg : 0 ≤ C₁) (hC2_nonneg : 0 ≤ C₂) :
    int_dt ≤ (t * ε ^ 2 / (4 * k ^ (2 * r))) * int_ds
      + (C₁ / k ^ (2 * r + 1)
          + (C₂ + C_dt + (t * ε ^ 2 / (4 * k ^ (2 * r))) * C_ds) * δ_w) * L_γ := by
  have hfac_nonneg : 0 ≤ t * ε ^ 2 / (8 * k ^ (2 * r)) :=
    div_nonneg (mul_nonneg ht (sq_nonneg ε)) (mul_nonneg (by norm_num) (pow_nonneg hk_pos.le _))
  -- Step 1: Drop `-cot² θ ≤ 0` on every arc.
  have harc_drop : ∀ ℓ : Fin q,
      arc_fk ℓ ≤ (t * ε ^ 2 / (8 * k ^ (2 * r))) * arc_χ2 ℓ
        + (C₁ / k ^ (2 * r + 1) + C₂ * δ_w) * arc_L ℓ := by
    intro ℓ
    have h1 := harc_id ℓ
    have h2 : (t * ε ^ 2 / (8 * k ^ (2 * r))) * (arc_χ2 ℓ - arc_cot2 ℓ)
        ≤ (t * ε ^ 2 / (8 * k ^ (2 * r))) * arc_χ2 ℓ := by
      apply mul_le_mul_of_nonneg_left _ hfac_nonneg
      linarith [harc_cot2_nonneg ℓ]
    linarith
  -- Step 2: Sum over `ℓ = 1, …, q`.
  have hsum : (∑ ℓ : Fin q, arc_fk ℓ)
      ≤ (t * ε ^ 2 / (8 * k ^ (2 * r))) * (∑ ℓ : Fin q, arc_χ2 ℓ)
        + (C₁ / k ^ (2 * r + 1) + C₂ * δ_w) * L_γ := by
    calc ∑ ℓ : Fin q, arc_fk ℓ
        ≤ ∑ ℓ : Fin q, ((t * ε ^ 2 / (8 * k ^ (2 * r))) * arc_χ2 ℓ
            + (C₁ / k ^ (2 * r + 1) + C₂ * δ_w) * arc_L ℓ) :=
          Finset.sum_le_sum fun ℓ _ => harc_drop ℓ
      _ = (t * ε ^ 2 / (8 * k ^ (2 * r))) * (∑ ℓ : Fin q, arc_χ2 ℓ)
          + (C₁ / k ^ (2 * r + 1) + C₂ * δ_w) * (∑ ℓ : Fin q, arc_L ℓ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (t * ε ^ 2 / (8 * k ^ (2 * r))) * (∑ ℓ : Fin q, arc_χ2 ℓ)
          + (C₁ / k ^ (2 * r + 1) + C₂ * δ_w) * L_γ := by
          gcongr
  -- Step 3: Substitute `½ ∑ arc_χ2 ≤ int_ds + C_ds δ_w L_γ` (factor of 2 converts `1/8` to `1/4`!).
  have hfac4_nonneg : 0 ≤ t * ε ^ 2 / (4 * k ^ (2 * r)) :=
    div_nonneg (mul_nonneg ht (sq_nonneg ε)) (mul_nonneg (by norm_num) (pow_nonneg hk_pos.le _))
  have hsub_s : (t * ε ^ 2 / (8 * k ^ (2 * r))) * (∑ ℓ : Fin q, arc_χ2 ℓ)
      ≤ (t * ε ^ 2 / (4 * k ^ (2 * r))) * (int_ds + C_ds * δ_w * L_γ) := by
    have heq : (t * ε ^ 2 / (8 * k ^ (2 * r))) * (∑ ℓ : Fin q, arc_χ2 ℓ)
        = (t * ε ^ 2 / (4 * k ^ (2 * r))) * ((1 / 2 : ℝ) * ∑ ℓ : Fin q, arc_χ2 ℓ) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hds hfac4_nonneg
  linarith

end ClosingGeodesicsECH.Section4
