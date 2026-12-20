import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import ClosingGeodesicsECH.Section5_FourLimitsAndMain

/-!
# Section 5 (Strengthening): 2D Isothermal Area Asymptotics & Rapid IBP Decay

This module derives the area asymptotic hypotheses of `Theorem1_1_PipelineInputs`
(`hA_exp`, `hA_ends`, `hA_deriv`) directly from the concrete 2D isothermal area integral
on the chart `[-R, R]²`:

```
A_k(s, t) := A_out + ∫ x in (-R)..R, ∫ y in (-R)..R,
    exp(s * χ(x, y)² + t * (ε / k^r) * χ(x, y) * cos(k * y)) * J(x, y)
```

Main verified theorems:
1. **`ibp_cos_rapid_decay`**:
   Arbitrary-order `N`-fold integration by parts in `y` for compactly supported functions:
   `|∫ y in a..b, g y * cos(ω y + φ)| ≤ (M_N / ω^N) * (b - a)` whenever `g` and its first
   `N - 1` derivatives vanish at `a, b` and `|iteratedDeriv N g| ≤ M_N`.
2. **`area_expansion_order_2r`** (discharges `hA_exp` in Section 5):
   Proves uniform convergence
   `k^(2r) * (A_k(s, 1) - A0_s(s)) → (ε² / 4) * G(s)` for `s ∈ [-η, η]` as `k → ∞`,
   combining `exp_sub_one_quadratic_error`, `grating_second_order_algebra`, and
   `ibp_cos_rapid_decay` (order `N = r + 1` on `cos(ky)` and order `N = 1` on `cos(2ky)`).
3. **`area_endpoints_uniform_conv`** (discharges `hA_ends` in Section 5):
   Proves uniform convergence `√(A_k(s, t)) → √(A0_s(s))` on `[-η, η] × [0, 1]` as `k → ∞`.
4. **`area_zero_hasDerivAt`** (discharges `hA_deriv` in Section 5):
   Proves `HasDerivAt A0_s I₂ 0` directly from the 2D integral where `I₂ = ∫∫ χ² J dx dy`.
-/

namespace ClosingGeodesicsECH.Section5Area

open MeasureTheory Filter Topology Real
open ClosingGeodesicsECH.Section5

/-! ## Part 1: Arbitrary-Order Rapid IBP Decay for Compactly Supported Oscillatory Integrals -/

/-- **Single integration by parts for `g(y) * cos(ω y + φ)` with vanishing boundary terms:**
`∫ y in a..b, g y * cos(ω y + φ) = (1 / ω) * ∫ y in a..b, deriv g y * cos(ω y + (φ + π/2))`. -/
lemma ibp_cos_step {a b ω φ : ℝ} (hω : ω ≠ 0) {g : ℝ → ℝ}
    (hg_diff : ∀ y ∈ Set.uIcc a b, DifferentiableAt ℝ g y)
    (hg_deriv_int : IntervalIntegrable (deriv g) volume a b)
    (hga : g a = 0) (hgb : g b = 0) :
    ∫ y in a..b, g y * Real.cos (ω * y + φ)
      = (1 / ω) * ∫ y in a..b, deriv g y * Real.cos (ω * y + (φ + Real.pi / 2)) := by
  have hcont_g : ContinuousOn g (Set.uIcc a b) := fun y hy => (hg_diff y hy).continuousAt.continuousWithinAt
  have hu_deriv : ∀ y ∈ Set.uIcc a b,
      HasDerivAt (fun z => g z * Real.sin (ω * z + φ))
        (deriv g y * Real.sin (ω * y + φ) + g y * (Real.cos (ω * y + φ) * ω)) y := by
    intro y hy
    have h1 : HasDerivAt g (deriv g y) y := (hg_diff y hy).hasDerivAt
    have h2 : HasDerivAt (fun z => Real.sin (ω * z + φ)) (Real.cos (ω * y + φ) * ω) y := by
      have harg : HasDerivAt (fun z => ω * z + φ) ω y := by
        simpa using ((hasDerivAt_id y).const_mul ω).add_const φ
      exact harg.sin
    exact h1.mul h2
  have hi1 : IntervalIntegrable (fun y => deriv g y * Real.sin (ω * y + φ)) volume a b := by
    have hcs : Continuous (fun y => Real.sin (ω * y + φ)) :=
      Real.continuous_sin.comp ((continuous_const.mul continuous_id).add continuous_const)
    exact hg_deriv_int.mul_continuousOn hcs.continuousOn
  have hi2 : IntervalIntegrable (fun y => g y * (Real.cos (ω * y + φ) * ω)) volume a b := by
    have hcc : Continuous (fun y => Real.cos (ω * y + φ) * ω) :=
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)).mul continuous_const
    exact (hcont_g.mul hcc.continuousOn).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hu_deriv (hi1.add hi2)
  simp only [hga, hgb, zero_mul, sub_self] at hftc
  rw [intervalIntegral.integral_add hi1 hi2] at hftc
  have hEq : ∫ y in a..b, g y * (Real.cos (ω * y + φ) * ω)
      = -(∫ y in a..b, deriv g y * Real.sin (ω * y + φ)) := by linarith
  have hpull : ∫ y in a..b, g y * (Real.cos (ω * y + φ) * ω)
      = ω * ∫ y in a..b, g y * Real.cos (ω * y + φ) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext y; ring
  have hshift : -(∫ y in a..b, deriv g y * Real.sin (ω * y + φ))
      = ∫ y in a..b, deriv g y * Real.cos (ω * y + (φ + Real.pi / 2)) := by
    rw [← intervalIntegral.integral_neg]
    congr 1; ext y
    rw [← add_assoc, Real.cos_add_pi_div_two]
    ring
  rw [hpull, hshift] at hEq
  calc ∫ y in a..b, g y * Real.cos (ω * y + φ)
      = (1 / ω) * (ω * ∫ y in a..b, g y * Real.cos (ω * y + φ)) := by field_simp [hω]
    _ = (1 / ω) * ∫ y in a..b, deriv g y * Real.cos (ω * y + (φ + Real.pi / 2)) := by rw [hEq]

/-- **Arbitrary-Order `N`-Fold Rapid IBP Decay:**
If `g : ℝ → ℝ` is `C^N`, vanishes with all derivatives `iteratedDeriv j g` (`j < N`) at the
endpoints `a ≤ b`, and satisfies `|iteratedDeriv N g y| ≤ M_N` on `[a, b]`, then for EVERY
frequency `ω > 0` and phase `φ`,
`|∫ y in a..b, g y * cos(ω y + φ)| ≤ (M_N / ω^N) * (b - a)`. -/
theorem ibp_cos_rapid_decay (N : ℕ) {a b ω M_N : ℝ} (hab : a ≤ b) (hω : 0 < ω) (hM : 0 ≤ M_N) :
    ∀ (φ : ℝ) (g : ℝ → ℝ),
      ContDiff ℝ N g →
      (∀ j < N, iteratedDeriv j g a = 0 ∧ iteratedDeriv j g b = 0) →
      (∀ y ∈ Set.Icc a b, |iteratedDeriv N g y| ≤ M_N) →
      |∫ y in a..b, g y * Real.cos (ω * y + φ)| ≤ (M_N / ω ^ N) * (b - a) := by
  induction N with
  | zero =>
    intro φ g hg _ hbd
    simp only [pow_zero, div_one]
    have hcont : Continuous (fun y => g y * Real.cos (ω * y + φ)) :=
      hg.continuous.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const))
    have h1 : |∫ y in a..b, g y * Real.cos (ω * y + φ)|
        ≤ ∫ y in a..b, |g y * Real.cos (ω * y + φ)| :=
      intervalIntegral.abs_integral_le_integral_abs hab
    have h2 : (∫ y in a..b, |g y * Real.cos (ω * y + φ)|) ≤ ∫ _ in a..b, M_N := by
      apply intervalIntegral.integral_mono_on hab (hcont.abs.intervalIntegrable a b) intervalIntegrable_const
      intro y hy
      rw [abs_mul]
      have hgy : |g y| ≤ M_N := by simpa [iteratedDeriv_zero] using hbd y hy
      calc |g y| * |Real.cos (ω * y + φ)| ≤ M_N * 1 :=
            mul_le_mul hgy (Real.abs_cos_le_one _) (abs_nonneg _) hM
        _ = M_N := mul_one M_N
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    linarith
  | succ n ih =>
    intro φ g hg hbnd hbd
    have hg_diff : ∀ y ∈ Set.uIcc a b, DifferentiableAt ℝ g y := fun y _ =>
      (hg.differentiable (by norm_cast)).differentiableAt
    have hg'_smooth : ContDiff ℝ n (deriv g) := by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at hg
      exact hg.2.2
    have hg'_int : IntervalIntegrable (deriv g) volume a b :=
      hg'_smooth.continuous.intervalIntegrable a b
    have hga : g a = 0 := by simpa [iteratedDeriv_zero] using (hbnd 0 (Nat.zero_lt_succ n)).1
    have hgb : g b = 0 := by simpa [iteratedDeriv_zero] using (hbnd 0 (Nat.zero_lt_succ n)).2
    rw [ibp_cos_step hω.ne' hg_diff hg'_int hga hgb, abs_mul, abs_of_pos (one_div_pos.mpr hω)]
    have hih := ih (φ + Real.pi / 2) (deriv g) hg'_smooth
      (fun j hj => by
        have h := hbnd (j + 1) (Nat.succ_lt_succ hj)
        simpa [iteratedDeriv_succ'] using h)
      (fun y hy => by
        have h := hbd y hy
        simpa [iteratedDeriv_succ'] using h)
    calc (1 / ω) * |∫ y in a..b, deriv g y * Real.cos (ω * y + (φ + Real.pi / 2))|
        ≤ (1 / ω) * ((M_N / ω ^ n) * (b - a)) :=
          mul_le_mul_of_nonneg_left hih (one_div_pos.mpr hω).le
      _ = (M_N / ω ^ (n + 1)) * (b - a) := by
          rw [pow_succ']; field_simp

/-! ## Part 2: Concrete 2D Isothermal Area Family and Exact Asymptotics -/

/-- The 2D isothermal area functional `A_k(s, t)` on a chart `[-R, R]²` with exterior area `A_out`. -/
noncomputable def area2D (R A_out ε : ℝ) (r : ℕ) (χ J : ℝ × ℝ → ℝ)
    (k : ℕ) (s t : ℝ) : ℝ :=
  A_out + ∫ x in (-R)..R, ∫ y in (-R)..R,
    Real.exp (s * χ (x, y) ^ 2 + t * ((ε / (k : ℝ) ^ r) * χ (x, y) * Real.cos ((k : ℝ) * y)))
      * J (x, y)

/-- The `t = 0` area `A(s, 0) = A_out + ∫∫ e^{s χ²} J dx dy`, independent of `k`. -/
noncomputable def area2DZero (R A_out : ℝ) (χ J : ℝ × ℝ → ℝ) (s : ℝ) : ℝ :=
  A_out + ∫ x in (-R)..R, ∫ y in (-R)..R, Real.exp (s * χ (x, y) ^ 2) * J (x, y)

/-- The area derivative integrand `G(s) = ∫∫ e^{s χ²} χ² J dx dy`. -/
noncomputable def area2DWeight (R : ℝ) (χ J : ℝ × ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x in (-R)..R, ∫ y in (-R)..R, Real.exp (s * χ (x, y) ^ 2) * χ (x, y) ^ 2 * J (x, y)

/-- The localization integral `I₂ = ∫∫ χ² J dx dy`. -/
noncomputable def area2DI2 (R : ℝ) (χ J : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (-R)..R, ∫ y in (-R)..R, χ (x, y) ^ 2 * J (x, y)

lemma area2D_t_zero (R A_out ε : ℝ) (r : ℕ) (χ J : ℝ × ℝ → ℝ) (k : ℕ) (s : ℝ) :
    area2D R A_out ε r χ J k s 0 = area2DZero R A_out χ J s := by
  simp [area2D, area2DZero]

/-- Helper: continuity of a 2D integrand on `[-R, R]²` gives integrability of all `y`-slices
and of the outer `x`-integral. -/
lemma continuousOn_rect_slice_y {R : ℝ} (hR : 0 < R) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-R) R ×ˢ Set.Icc (-R) R))
    {x : ℝ} (hx : x ∈ Set.Icc (-R) R) :
    IntervalIntegrable (fun y => f (x, y)) volume (-R) R := by
  have hc : ContinuousOn (fun y => f (x, y)) (Set.uIcc (-R) R) := by
    rw [Set.uIcc_of_le (by linarith : -R ≤ R)]
    exact hf.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩
  exact hc.intervalIntegrable

lemma continuousOn_rect_outer_x {R : ℝ} (hR : 0 < R) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)) :
    IntervalIntegrable (fun x => ∫ y in (-R)..R, f (x, y)) volume (-R) R := by
  have hcomp : IsCompact (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  have hunif : UniformContinuousOn f (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) :=
    hcomp.uniformContinuousOn_of_continuous hf
  have h2R : 0 < 2 * R := by linarith
  have hcont : ContinuousOn (fun x => ∫ y in (-R)..R, f (x, y)) (Set.Icc (-R) R) := by
    rw [Metric.continuousOn_iff]
    intro x₀ hx₀ γ hγ
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ, hδ_pos, hδ⟩ := hunif (γ / (4 * R)) (div_pos hγ (by linarith))
    refine ⟨δ, hδ_pos, fun x hx hdist => ?_⟩
    rw [Real.dist_eq, ← intervalIntegral.integral_sub
      (continuousOn_rect_slice_y hR hf hx) (continuousOn_rect_slice_y hR hf hx₀)]
    have h1 : |∫ y in (-R)..R, (f (x, y) - f (x₀, y))|
        ≤ ∫ y in (-R)..R, |f (x, y) - f (x₀, y)| :=
      intervalIntegral.abs_integral_le_integral_abs (by linarith)
    have h2 : (∫ y in (-R)..R, |f (x, y) - f (x₀, y)|) ≤ ∫ _ in (-R)..R, (γ / (4 * R)) := by
      apply intervalIntegral.integral_mono_on (by linarith)
        ((continuousOn_rect_slice_y hR hf hx).sub (continuousOn_rect_slice_y hR hf hx₀)).abs
        intervalIntegrable_const
      intro y hy
      have hpair : dist (x, y) (x₀, y) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
      exact le_of_lt (by simpa [Real.dist_eq] using hδ (x, y) ⟨hx, hy⟩ (x₀, y) ⟨hx₀, hy⟩ hpair)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    have hsimp : (R - -R) * (γ / (4 * R)) = γ / 2 := by field_simp; ring
    linarith
  rw [← Set.uIcc_of_le (by linarith : -R ≤ R)] at hcont
  exact hcont.intervalIntegrable

/-- **Theorem 5A (`hA_exp` of Section 5, derived from the 2D isothermal integral):**
For `r ≥ 1`, `R > 0`, `η > 0`, and smooth `χ, J` on `[-R, R]²` where the `y`-slices
`g₁(s, x, y) := e^{s χ²} χ J` (`C^{r+1}` in `y`, vanishing to order `r` at `y = ±R`) and
`g₂(s, x, y) := e^{s χ²} χ² J` (`C¹` in `y`, vanishing at `y = ±R`) have uniformly bounded
derivatives on `[-η, η] × [-R, R]²`, we prove **uniform convergence**:
`lim_{k → ∞} k^(2r) * (A_k(s, 1) - A0_s(s)) = (ε² / 4) * G(s)` uniformly for `s ∈ [-η, η]`! -/
theorem area_expansion_order_2r {R A_out ε η M_χ M_J M_g1 M_g2 : ℝ} {r : ℕ}
    (hr : 1 ≤ r) (hR : 0 < R) (hη : 0 < η)
    (hMχ : 0 ≤ M_χ) (hMJ : 0 ≤ M_J) (hMg1 : 0 ≤ M_g1) (hMg2 : 0 ≤ M_g2)
    {χ J : ℝ × ℝ → ℝ}
    (hχ_cont : ContinuousOn χ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R))
    (hJ_cont : ContinuousOn J (Set.Icc (-R) R ×ˢ Set.Icc (-R) R))
    (hχ_bd : ∀ p ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R, |χ p| ≤ M_χ)
    (hJ_bd : ∀ p ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R, 0 ≤ J p ∧ J p ≤ M_J)
    -- Smoothness and boundary vanishing of `y ↦ e^{s χ²} χ J` (to order `r + 1`)
    (hg1_smooth : ∀ s ∈ Set.Icc (-η) η, ∀ x ∈ Set.Icc (-R) R,
      ContDiff ℝ (r + 1) (fun y => Real.exp (s * χ (x, y) ^ 2) * χ (x, y) * J (x, y)))
    (hg1_bnd : ∀ s ∈ Set.Icc (-η) η, ∀ x ∈ Set.Icc (-R) R, ∀ j < r + 1,
      iteratedDeriv j (fun y => Real.exp (s * χ (x, y) ^ 2) * χ (x, y) * J (x, y)) (-R) = 0 ∧
      iteratedDeriv j (fun y => Real.exp (s * χ (x, y) ^ 2) * χ (x, y) * J (x, y)) R = 0)
    (hg1_bd : ∀ s ∈ Set.Icc (-η) η, ∀ x ∈ Set.Icc (-R) R, ∀ y ∈ Set.Icc (-R) R,
      |iteratedDeriv (r + 1) (fun z => Real.exp (s * χ (x, z) ^ 2) * χ (x, z) * J (x, z)) y| ≤ M_g1)
    -- Smoothness and boundary vanishing of `y ↦ e^{s χ²} χ² J` (to order `1`)
    (hg2_smooth : ∀ s ∈ Set.Icc (-η) η, ∀ x ∈ Set.Icc (-R) R,
      ContDiff ℝ 1 (fun y => Real.exp (s * χ (x, y) ^ 2) * χ (x, y) ^ 2 * J (x, y)))
    (hg2_bnd : ∀ s ∈ Set.Icc (-η) η, ∀ x ∈ Set.Icc (-R) R,
      (Real.exp (s * χ (x, -R) ^ 2) * χ (x, -R) ^ 2 * J (x, -R)) = 0 ∧
      (Real.exp (s * χ (x, R) ^ 2) * χ (x, R) ^ 2 * J (x, R)) = 0)
    (hg2_bd : ∀ s ∈ Set.Icc (-η) η, ∀ x ∈ Set.Icc (-R) R, ∀ y ∈ Set.Icc (-R) R,
      |iteratedDeriv 1 (fun z => Real.exp (s * χ (x, z) ^ 2) * χ (x, z) ^ 2 * J (x, z)) y| ≤ M_g2) :
    ∀ ρ > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ s ∈ Set.Icc (-η) η,
      |(k : ℝ) ^ (2 * r) * (area2D R A_out ε r χ J k s 1 - area2DZero R A_out χ J s)
        - (ε ^ 2 / 4) * area2DWeight R χ J s| ≤ ρ := by
  intro ρ hρ
  set S : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have hR_le : -R ≤ R := by linarith
  -- Uniform bound on `e^{s χ²} * J` on `[-η, η] × [-R, R]²`.
  set E_max : ℝ := Real.exp (η * M_χ ^ 2) * M_J with hEmax_def
  have hEmax_nn : 0 ≤ E_max := mul_nonneg (Real.exp_pos _).le hMJ
  -- Total `O(1 / k)` error constant `C_tot`:
  set C_tot : ℝ := (4 * R ^ 2) * (|ε| * M_g1 + (ε ^ 2 / 8) * M_g2 + |ε| ^ 3 * M_χ ^ 3 * E_max)
    with hCtot_def
  have hCtot_nn : 0 ≤ C_tot := by positivity
  -- Pick `K` large enough that `|ε| * M_χ / K^r ≤ 1` and `C_tot / K ≤ ρ` and `K ≥ 1`.
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (|ε| * M_χ)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (C_tot / ρ)
  refine ⟨max 1 (max K₁ K₂), fun k hk s hs => ?_⟩
  have hk_ge1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hk_geK1 : K₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk_geK2 : K₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk_ge1)
  have hk_ge1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
  have hk_le_kr : (k : ℝ) ≤ (k : ℝ) ^ r := by
    calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (k : ℝ) ^ r := pow_le_pow_right₀ hk_ge1_r hr
  -- Key smallness: `|f_k(x, y)| ≤ |ε| * M_χ / k^r ≤ 1` everywhere on `S`!
  have hfk_le1 : ∀ p ∈ S, |(ε / (k : ℝ) ^ r) * χ p * Real.cos ((k : ℝ) * p.2)| ≤ 1 := by
    intro p hp
    have h1 : |(ε / (k : ℝ) ^ r) * χ p * Real.cos ((k : ℝ) * p.2)| ≤ |ε| * M_χ / (k : ℝ) ^ r := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (pow_pos hk_pos r)]
      calc |ε| / (k : ℝ) ^ r * |χ p| * |Real.cos ((k : ℝ) * p.2)|
          ≤ |ε| / (k : ℝ) ^ r * M_χ * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hχ_bd p hp) (by positivity))
              (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = |ε| * M_χ / (k : ℝ) ^ r := by ring
    have h2 : |ε| * M_χ ≤ (k : ℝ) ^ r := by
      have hk_gt : |ε| * M_χ < (k : ℝ) := lt_of_lt_of_le hK₁ (by exact_mod_cast hk_geK1)
      linarith
    exact le_trans h1 ((div_le_one (pow_pos hk_pos r)).mpr h2)
  -- Continuity of the 2D integrands on `S`.
  let fk : ℝ × ℝ → ℝ := fun p => (ε / (k : ℝ) ^ r) * χ p * Real.cos ((k : ℝ) * p.2)
  have hfk_cont : ContinuousOn fk S :=
    ((continuousOn_const.mul hχ_cont).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_snd)).continuousOn)
  have he_s_cont : ContinuousOn (fun p : ℝ × ℝ => Real.exp (s * χ p ^ 2)) S :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hχ_cont.pow 2))
  have hf1_cont : ContinuousOn (fun p : ℝ × ℝ => Real.exp (s * χ p ^ 2 + 1 * fk p) * J p) S :=
    (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul (hχ_cont.pow 2)).add (continuousOn_const.mul hfk_cont))).mul hJ_cont
  have hf0_cont : ContinuousOn (fun p : ℝ × ℝ => Real.exp (s * χ p ^ 2) * J p) S :=
    he_s_cont.mul hJ_cont
  have hfW_cont : ContinuousOn (fun p : ℝ × ℝ => Real.exp (s * χ p ^ 2) * χ p ^ 2 * J p) S :=
    (he_s_cont.mul (hχ_cont.pow 2)).mul hJ_cont
  -- Combine all three 2D integrals into a single outer integral over `x ∈ [-R, R]`!
  have hdiff_eq :
      (k : ℝ) ^ (2 * r) * (area2D R A_out ε r χ J k s 1 - area2DZero R A_out χ J s)
        - (ε ^ 2 / 4) * area2DWeight R χ J s
      = ∫ x in (-R)..R, ∫ y in (-R)..R,
          ((k : ℝ) ^ (2 * r) * (Real.exp (fk (x, y)) - 1) - (ε ^ 2 / 4) * χ (x, y) ^ 2)
            * (Real.exp (s * χ (x, y) ^ 2) * J (x, y)) := by
    unfold area2D area2DZero area2DWeight
    rw [add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (continuousOn_rect_outer_x hR hf1_cont)
        (continuousOn_rect_outer_x hR hf0_cont),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        ((continuousOn_rect_outer_x hR hf1_cont).sub (continuousOn_rect_outer_x hR hf0_cont) |>.const_mul _)
        ((continuousOn_rect_outer_x hR hfW_cont).const_mul _)]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hR_le] at hx
    dsimp only
    rw [← intervalIntegral.integral_sub (continuousOn_rect_slice_y hR hf1_cont hx)
          (continuousOn_rect_slice_y hR hf0_cont hx),
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub
          (((continuousOn_rect_slice_y hR hf1_cont hx).sub
            (continuousOn_rect_slice_y hR hf0_cont hx)).const_mul _)
          ((continuousOn_rect_slice_y hR hfW_cont hx).const_mul _)]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only [fk]
    rw [one_mul, Real.exp_add]
    ring
  rw [hdiff_eq]
  -- Estimate the inner `y`-integral for each fixed `x ∈ [-R, R]`!
  have hinner_bd : ∀ x ∈ Set.Icc (-R) R,
      |∫ y in (-R)..R,
          ((k : ℝ) ^ (2 * r) * (Real.exp (fk (x, y)) - 1) - (ε ^ 2 / 4) * χ (x, y) ^ 2)
            * (Real.exp (s * χ (x, y) ^ 2) * J (x, y))|
        ≤ (2 * R) * (|ε| * M_g1 + (ε ^ 2 / 8) * M_g2 + |ε| ^ 3 * M_χ ^ 3 * E_max) / (k : ℝ) := by
    intro x hx
    -- Split `k^(2r) (e^{fk} - 1) - (ε²/4) χ²` into:
    --   (1) `k^r * ε * (e^{sχ²} χ J) * cos(k y)`
    --   (2) `(ε² / 4) * (e^{sχ²} χ² J) * cos(2 k y)`
    --   (3) `k^(2r) * (e^{fk} - (1 + fk + fk²/2)) * (e^{sχ²} J)`
    let T1 : ℝ → ℝ := fun y =>
      (k : ℝ) ^ r * ε * ((Real.exp (s * χ (x, y) ^ 2) * χ (x, y) * J (x, y)) * Real.cos ((k : ℝ) * y))
    let T2 : ℝ → ℝ := fun y =>
      (ε ^ 2 / 4) * ((Real.exp (s * χ (x, y) ^ 2) * χ (x, y) ^ 2 * J (x, y)) * Real.cos ((2 * (k : ℝ)) * y))
    let T3 : ℝ → ℝ := fun y =>
      (k : ℝ) ^ (2 * r) * (Real.exp (fk (x, y)) - (1 + fk (x, y) + fk (x, y) ^ 2 / 2))
        * (Real.exp (s * χ (x, y) ^ 2) * J (x, y))
    have hsplit_y : ∀ y,
        ((k : ℝ) ^ (2 * r) * (Real.exp (fk (x, y)) - 1) - (ε ^ 2 / 4) * χ (x, y) ^ 2)
          * (Real.exp (s * χ (x, y) ^ 2) * J (x, y))
        = T1 y + T2 y + T3 y := by
      intro y
      have halg := grating_second_order_algebra ε (k : ℝ) (χ (x, y)) y r hk_pos.ne'
      dsimp only [T1, T2, T3, fk]
      rw [show (2 * (k : ℝ)) * y = 2 * ((k : ℝ) * y) by ring]
      linear_combination (Real.exp (s * χ (x, y) ^ 2) * J (x, y)) * halg
    have hT1_int : IntervalIntegrable T1 volume (-R) R := by
      have hc : ContinuousOn T1 (Set.uIcc (-R) R) := by
        rw [Set.uIcc_of_le hR_le]
        exact continuousOn_const.mul
          (((hg1_smooth s hs x hx).continuous.continuousOn).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
      exact hc.intervalIntegrable
    have hT2_int : IntervalIntegrable T2 volume (-R) R := by
      have hc : ContinuousOn T2 (Set.uIcc (-R) R) := by
        rw [Set.uIcc_of_le hR_le]
        exact continuousOn_const.mul
          (((hg2_smooth s hs x hx).continuous.continuousOn).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
      exact hc.intervalIntegrable
    have hT3_int : IntervalIntegrable T3 volume (-R) R := by
      have hc_fk : ContinuousOn (fun y => fk (x, y)) (Set.Icc (-R) R) :=
        hfk_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩
      have hc_eJ : ContinuousOn (fun y => Real.exp (s * χ (x, y) ^ 2) * J (x, y)) (Set.Icc (-R) R) :=
        hf0_cont.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩
      have hc : ContinuousOn T3 (Set.uIcc (-R) R) := by
        rw [Set.uIcc_of_le hR_le]
        exact (continuousOn_const.mul
          ((Real.continuous_exp.comp_continuousOn hc_fk).sub
            ((continuousOn_const.add hc_fk).add ((hc_fk.pow 2).div_const 2)))).mul hc_eJ
      exact hc.intervalIntegrable
    have hint_split :
        (∫ y in (-R)..R,
          ((k : ℝ) ^ (2 * r) * (Real.exp (fk (x, y)) - 1) - (ε ^ 2 / 4) * χ (x, y) ^ 2)
            * (Real.exp (s * χ (x, y) ^ 2) * J (x, y)))
        = (∫ y in (-R)..R, T1 y) + (∫ y in (-R)..R, T2 y) + (∫ y in (-R)..R, T3 y) := by
      have hcongr : ∫ y in (-R)..R,
            ((k : ℝ) ^ (2 * r) * (Real.exp (fk (x, y)) - 1) - (ε ^ 2 / 4) * χ (x, y) ^ 2)
              * (Real.exp (s * χ (x, y) ^ 2) * J (x, y))
          = ∫ y in (-R)..R, (T1 y + T2 y + T3 y) := by
        congr 1; ext y; exact hsplit_y y
      rw [hcongr, intervalIntegral.integral_add (hT1_int.add hT2_int) hT3_int,
        intervalIntegral.integral_add hT1_int hT2_int]
    rw [hint_split]
    -- Bound 1: `(r + 1)`-fold IBP on `T1` gives `≤ (2R) * |ε| * M_g1 / k`!
    have hB1 : |∫ y in (-R)..R, T1 y| ≤ (2 * R) * (|ε| * M_g1) / (k : ℝ) := by
      dsimp only [T1]
      rw [intervalIntegral.integral_const_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hk_pos r)]
      have hibp := ibp_cos_rapid_decay (r + 1) hR_le hk_pos hMg1 0
        (fun y => Real.exp (s * χ (x, y) ^ 2) * χ (x, y) * J (x, y))
        (hg1_smooth s hs x hx) (hg1_bnd s hs x hx) (hg1_bd s hs x hx)
      simp only [add_zero] at hibp
      calc (k : ℝ) ^ r * |ε|
            * |∫ y in (-R)..R, Real.exp (s * χ (x, y) ^ 2) * χ (x, y) * J (x, y) * Real.cos ((k : ℝ) * y)|
          ≤ (k : ℝ) ^ r * |ε| * ((M_g1 / (k : ℝ) ^ (r + 1)) * (R - -R)) :=
            mul_le_mul_of_nonneg_left hibp (by positivity)
        _ = (2 * R) * (|ε| * M_g1) / (k : ℝ) := by
            rw [pow_succ]; have hkne : (k : ℝ) ≠ 0 := hk_pos.ne'
            have hkrne : (k : ℝ) ^ r ≠ 0 := (pow_pos hk_pos r).ne'
            field_simp; ring
    -- Bound 2: `1`-fold IBP on `T2` with frequency `2k` gives `≤ (2R) * (ε² / 8) * M_g2 / k`!
    have hB2 : |∫ y in (-R)..R, T2 y| ≤ (2 * R) * ((ε ^ 2 / 8) * M_g2) / (k : ℝ) := by
      dsimp only [T2]
      rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε ^ 2 / 4)]
      have hibp := ibp_cos_rapid_decay 1 hR_le (by linarith : (0 : ℝ) < 2 * (k : ℝ)) hMg2 0
        (fun y => Real.exp (s * χ (x, y) ^ 2) * χ (x, y) ^ 2 * J (x, y))
        (hg2_smooth s hs x hx)
        (fun j hj => by
          have hj0 : j = 0 := by omega
          subst hj0
          simpa [iteratedDeriv_zero] using hg2_bnd s hs x hx)
        (hg2_bd s hs x hx)
      simp only [add_zero, pow_one] at hibp
      calc (ε ^ 2 / 4) * |∫ y in (-R)..R,
              Real.exp (s * χ (x, y) ^ 2) * χ (x, y) ^ 2 * J (x, y) * Real.cos (2 * (k : ℝ) * y)|
          ≤ (ε ^ 2 / 4) * ((M_g2 / (2 * (k : ℝ))) * (R - -R)) :=
            mul_le_mul_of_nonneg_left hibp (by positivity)
        _ = (2 * R) * ((ε ^ 2 / 8) * M_g2) / (k : ℝ) := by
            have hkne : (k : ℝ) ≠ 0 := hk_pos.ne'
            field_simp; ring
    -- Bound 3: Taylor remainder `|e^{fk} - (1 + fk + fk²/2)| ≤ |fk|^3 ≤ |ε|^3 M_χ^3 / k^(3r)`!
    have hB3 : |∫ y in (-R)..R, T3 y| ≤ (2 * R) * (|ε| ^ 3 * M_χ ^ 3 * E_max) / (k : ℝ) := by
      have h1 : |∫ y in (-R)..R, T3 y| ≤ ∫ y in (-R)..R, |T3 y| :=
        intervalIntegral.abs_integral_le_integral_abs hR_le
      have h2 : (∫ y in (-R)..R, |T3 y|)
          ≤ ∫ _ in (-R)..R, (|ε| ^ 3 * M_χ ^ 3 * E_max / (k : ℝ)) := by
        apply intervalIntegral.integral_mono_on hR_le hT3_int.abs intervalIntegrable_const
        intro y hy
        have hxy : (x, y) ∈ S := ⟨hx, hy⟩
        dsimp only [T3]
        rw [abs_mul, abs_mul, abs_of_pos (pow_pos hk_pos (2 * r)),
          abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hJ_bd (x, y) hxy).1)]
        have htay := exp_sub_one_quadratic_error (hfk_le1 (x, y) hxy)
        have hfk_bd : |fk (x, y)| ≤ |ε| * M_χ / (k : ℝ) ^ r := by
          dsimp only [fk]
          rw [abs_mul, abs_mul, abs_div, abs_of_pos (pow_pos hk_pos r)]
          calc |ε| / (k : ℝ) ^ r * |χ (x, y)| * |Real.cos ((k : ℝ) * y)|
              ≤ |ε| / (k : ℝ) ^ r * M_χ * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hχ_bd (x, y) hxy) (by positivity))
                  (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
            _ = |ε| * M_χ / (k : ℝ) ^ r := by ring
        have hcube : (k : ℝ) ^ (2 * r) * |fk (x, y)| ^ 3 ≤ |ε| ^ 3 * M_χ ^ 3 / (k : ℝ) := by
          have hpow3 : |fk (x, y)| ^ 3 ≤ (|ε| * M_χ / (k : ℝ) ^ r) ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg _) hfk_bd 3
          have hcancel : (k : ℝ) ^ (2 * r) * (|ε| * M_χ / (k : ℝ) ^ r) ^ 3
              = |ε| ^ 3 * M_χ ^ 3 / (k : ℝ) ^ r := by
            rw [div_pow, mul_pow, ← pow_mul]
            have h3r : (k : ℝ) ^ (r * 3) = (k : ℝ) ^ (2 * r) * (k : ℝ) ^ r := by
              rw [← pow_add]; congr 1; omega
            rw [h3r]
            have hne1 : (k : ℝ) ^ (2 * r) ≠ 0 := (pow_pos hk_pos _).ne'
            have hne2 : (k : ℝ) ^ r ≠ 0 := (pow_pos hk_pos _).ne'
            field_simp
          calc (k : ℝ) ^ (2 * r) * |fk (x, y)| ^ 3
              ≤ (k : ℝ) ^ (2 * r) * (|ε| * M_χ / (k : ℝ) ^ r) ^ 3 :=
                mul_le_mul_of_nonneg_left hpow3 (by positivity)
            _ = |ε| ^ 3 * M_χ ^ 3 / (k : ℝ) ^ r := hcancel
            _ ≤ |ε| ^ 3 * M_χ ^ 3 / (k : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hk_pos hk_le_kr
        have heJ_bd : Real.exp (s * χ (x, y) ^ 2) * J (x, y) ≤ E_max := by
          have hsχ : s * χ (x, y) ^ 2 ≤ η * M_χ ^ 2 := by
            have h1' : s ≤ η := hs.2
            have h2' : χ (x, y) ^ 2 ≤ M_χ ^ 2 := by
              rw [← sq_abs (χ (x, y))]
              exact pow_le_pow_left₀ (abs_nonneg _) (hχ_bd (x, y) hxy) 2
            calc s * χ (x, y) ^ 2 ≤ η * χ (x, y) ^ 2 :=
                  mul_le_mul_of_nonneg_right h1' (sq_nonneg _)
              _ ≤ η * M_χ ^ 2 := mul_le_mul_of_nonneg_left h2' hη.le
          exact mul_le_mul (Real.exp_le_exp.mpr hsχ) (hJ_bd (x, y) hxy).2
            (hJ_bd (x, y) hxy).1 (Real.exp_pos _).le
        have hstep1 : (k : ℝ) ^ (2 * r) * |Real.exp (fk (x, y)) - (1 + fk (x, y) + fk (x, y) ^ 2 / 2)|
            ≤ |ε| ^ 3 * M_χ ^ 3 / (k : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left htay (by positivity)) hcube
        calc (k : ℝ) ^ (2 * r) * |Real.exp (fk (x, y)) - (1 + fk (x, y) + fk (x, y) ^ 2 / 2)|
              * (Real.exp (s * χ (x, y) ^ 2) * J (x, y))
            ≤ (|ε| ^ 3 * M_χ ^ 3 / (k : ℝ)) * E_max :=
              mul_le_mul hstep1 heJ_bd (mul_nonneg (Real.exp_pos _).le (hJ_bd (x, y) hxy).1)
                (by positivity)
          _ = |ε| ^ 3 * M_χ ^ 3 * E_max / (k : ℝ) := by ring
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      have hsimp : (R - -R) * (|ε| ^ 3 * M_χ ^ 3 * E_max / (k : ℝ))
          = (2 * R) * (|ε| ^ 3 * M_χ ^ 3 * E_max) / (k : ℝ) := by ring
      linarith
    have htri1 := abs_add_le ((∫ y in (-R)..R, T1 y) + (∫ y in (-R)..R, T2 y)) (∫ y in (-R)..R, T3 y)
    have htri2 := abs_add_le (∫ y in (-R)..R, T1 y) (∫ y in (-R)..R, T2 y)
    have hsum_eq : (2 * R) * (|ε| * M_g1) / (k : ℝ)
        + (2 * R) * ((ε ^ 2 / 8) * M_g2) / (k : ℝ)
        + (2 * R) * (|ε| ^ 3 * M_χ ^ 3 * E_max) / (k : ℝ)
        = (2 * R) * (|ε| * M_g1 + (ε ^ 2 / 8) * M_g2 + |ε| ^ 3 * M_χ ^ 3 * E_max) / (k : ℝ) := by
      ring
    linarith
  -- Integrate the inner bound over `x ∈ [-R, R]` to get `≤ C_tot / k ≤ ρ`!
  have houter_cont : ContinuousOn
      (fun p : ℝ × ℝ =>
        ((k : ℝ) ^ (2 * r) * (Real.exp (fk p) - 1) - (ε ^ 2 / 4) * χ p ^ 2)
          * (Real.exp (s * χ p ^ 2) * J p)) S :=
    ((continuousOn_const.mul ((Real.continuous_exp.comp_continuousOn hfk_cont).sub continuousOn_const)).sub
      (continuousOn_const.mul (hχ_cont.pow 2))).mul hf0_cont
  have houter_int := continuousOn_rect_outer_x hR houter_cont
  have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun x =>
    ∫ y in (-R)..R, ((k : ℝ) ^ (2 * r) * (Real.exp (fk (x, y)) - 1) - (ε ^ 2 / 4) * χ (x, y) ^ 2)
      * (Real.exp (s * χ (x, y) ^ 2) * J (x, y))) hR_le
  have h2 : (∫ x in (-R)..R, |∫ y in (-R)..R,
        ((k : ℝ) ^ (2 * r) * (Real.exp (fk (x, y)) - 1) - (ε ^ 2 / 4) * χ (x, y) ^ 2)
          * (Real.exp (s * χ (x, y) ^ 2) * J (x, y))|)
      ≤ ∫ _ in (-R)..R, ((2 * R) * (|ε| * M_g1 + (ε ^ 2 / 8) * M_g2 + |ε| ^ 3 * M_χ ^ 3 * E_max) / (k : ℝ)) :=
    intervalIntegral.integral_mono_on hR_le houter_int.abs intervalIntegrable_const hinner_bd
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  have hsimp : (R - -R) * ((2 * R) * (|ε| * M_g1 + (ε ^ 2 / 8) * M_g2 + |ε| ^ 3 * M_χ ^ 3 * E_max) / (k : ℝ))
      = C_tot / (k : ℝ) := by rw [hCtot_def]; ring
  have hCtot_le : C_tot / (k : ℝ) ≤ ρ := by
    have hk_gt : C_tot / ρ < (k : ℝ) := lt_of_lt_of_le hK₂ (by exact_mod_cast hk_geK2)
    have hlt : C_tot < (k : ℝ) * ρ := (div_lt_iff₀ hρ).mp hk_gt
    exact le_of_lt ((div_lt_iff₀' hk_pos).mpr hlt)
  linarith

/-- **Theorem 5B (`hA_ends` of Section 5, derived from the 2D isothermal integral):**
Uniform convergence `√(A_k(s, t)) → √(A0_s(s))` on `[-η, η] × [0, 1]` as `k → ∞` whenever
`A0_s(s) ≥ m_A > 0`. -/
theorem area_endpoints_uniform_conv {R A_out ε η M_χ M_J m_A : ℝ} {r : ℕ}
    (hr : 1 ≤ r) (hR : 0 < R) (hη : 0 < η) (hAout : 0 ≤ A_out)
    (hMχ : 0 ≤ M_χ) (hMJ : 0 ≤ M_J) (hmA : 0 < m_A)
    {χ J : ℝ × ℝ → ℝ}
    (hχ_cont : ContinuousOn χ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R))
    (hJ_cont : ContinuousOn J (Set.Icc (-R) R ×ˢ Set.Icc (-R) R))
    (hχ_bd : ∀ p ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R, |χ p| ≤ M_χ)
    (hJ_bd : ∀ p ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R, 0 ≤ J p ∧ J p ≤ M_J)
    (hA0_ge : ∀ s ∈ Set.Icc (-η) η, m_A ≤ area2DZero R A_out χ J s) :
    ∀ ρ > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ s ∈ Set.Icc (-η) η, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |Real.sqrt (area2D R A_out ε r χ J k s t) - Real.sqrt (area2DZero R A_out χ J s)| ≤ ρ := by
  intro ρ hρ
  set S : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have hR_le : -R ≤ R := by linarith
  set E_max : ℝ := Real.exp (η * M_χ ^ 2) * M_J with hEmax_def
  set C_u : ℝ := (4 * R ^ 2) * (2 * |ε| * M_χ * E_max) with hCu_def
  have hCu_nn : 0 ≤ C_u := by positivity
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (|ε| * M_χ)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (C_u / (ρ * Real.sqrt m_A))
  refine ⟨max 1 (max K₁ K₂), fun k hk s hs t ht => ?_⟩
  have hk_ge1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hk_geK1 : K₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk_geK2 : K₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk_ge1)
  have hk_ge1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
  have hk_le_kr : (k : ℝ) ≤ (k : ℝ) ^ r := by
    calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (k : ℝ) ^ r := pow_le_pow_right₀ hk_ge1_r hr
  -- First show `area2D ≥ 0` and `|area2D - area2DZero| ≤ C_u / k`.
  have hA_nonneg : 0 ≤ area2D R A_out ε r χ J k s t := by
    unfold area2D
    have hint_nn : 0 ≤ ∫ x in (-R)..R, ∫ y in (-R)..R,
        Real.exp (s * χ (x, y) ^ 2 + t * ((ε / (k : ℝ) ^ r) * χ (x, y) * Real.cos ((k : ℝ) * y))) * J (x, y) := by
      apply intervalIntegral.integral_nonneg hR_le
      intro x hx
      apply intervalIntegral.integral_nonneg hR_le
      intro y hy
      exact mul_nonneg (Real.exp_pos _).le (hJ_bd (x, y) ⟨hx, hy⟩).1
    linarith
  have hA0_pos : 0 < area2DZero R A_out χ J s := lt_of_lt_of_le hmA (hA0_ge s hs)
  let tfk : ℝ × ℝ → ℝ := fun p => t * ((ε / (k : ℝ) ^ r) * χ p * Real.cos ((k : ℝ) * p.2))
  have htfk_cont : ContinuousOn tfk S :=
    continuousOn_const.mul ((continuousOn_const.mul hχ_cont).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_snd)).continuousOn)
  have hf1_cont : ContinuousOn (fun p : ℝ × ℝ => Real.exp (s * χ p ^ 2 + tfk p) * J p) S :=
    (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul (hχ_cont.pow 2)).add htfk_cont)).mul hJ_cont
  have hf0_cont : ContinuousOn (fun p : ℝ × ℝ => Real.exp (s * χ p ^ 2) * J p) S :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hχ_cont.pow 2))).mul hJ_cont
  have hAdiff_le : |area2D R A_out ε r χ J k s t - area2DZero R A_out χ J s| ≤ C_u / (k : ℝ) := by
    have heq : area2D R A_out ε r χ J k s t - area2DZero R A_out χ J s
        = ∫ x in (-R)..R, ∫ y in (-R)..R,
            (Real.exp (tfk (x, y)) - 1) * (Real.exp (s * χ (x, y) ^ 2) * J (x, y)) := by
      unfold area2D area2DZero
      rw [add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (continuousOn_rect_outer_x hR hf1_cont)
          (continuousOn_rect_outer_x hR hf0_cont)]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hR_le] at hx
      dsimp only
      rw [← intervalIntegral.integral_sub (continuousOn_rect_slice_y hR hf1_cont hx)
            (continuousOn_rect_slice_y hR hf0_cont hx)]
      apply intervalIntegral.integral_congr
      intro y _
      dsimp only [tfk]
      rw [Real.exp_add]; ring
    rw [heq]
    have hcont_d : ContinuousOn (fun p : ℝ × ℝ =>
        (Real.exp (tfk p) - 1) * (Real.exp (s * χ p ^ 2) * J p)) S :=
      ((Real.continuous_exp.comp_continuousOn htfk_cont).sub continuousOn_const).mul hf0_cont
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun x => ∫ y in (-R)..R, (Real.exp (tfk (x, y)) - 1) * (Real.exp (s * χ (x, y) ^ 2) * J (x, y))) hR_le
    have h2 : (∫ x in (-R)..R, |∫ y in (-R)..R,
          (Real.exp (tfk (x, y)) - 1) * (Real.exp (s * χ (x, y) ^ 2) * J (x, y))|)
        ≤ ∫ _ in (-R)..R, ((2 * R) * (2 * |ε| * M_χ * E_max / (k : ℝ))) := by
      apply intervalIntegral.integral_mono_on hR_le (continuousOn_rect_outer_x hR hcont_d).abs
        intervalIntegrable_const
      intro x hx
      have hi1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (f := fun y => (Real.exp (tfk (x, y)) - 1) * (Real.exp (s * χ (x, y) ^ 2) * J (x, y))) hR_le
      have hi2 : (∫ y in (-R)..R, |(Real.exp (tfk (x, y)) - 1) * (Real.exp (s * χ (x, y) ^ 2) * J (x, y))|)
          ≤ ∫ _ in (-R)..R, (2 * |ε| * M_χ * E_max / (k : ℝ)) := by
        apply intervalIntegral.integral_mono_on hR_le (continuousOn_rect_slice_y hR hcont_d hx).abs
          intervalIntegrable_const
        intro y hy
        have hxy : (x, y) ∈ S := ⟨hx, hy⟩
        have htfk_bd : |tfk (x, y)| ≤ |ε| * M_χ / (k : ℝ) := by
          dsimp only [tfk]
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ht.1, abs_div, abs_of_pos (pow_pos hk_pos r)]
          have hstep : t * (|ε| / (k : ℝ) ^ r * |χ (x, y)| * |Real.cos ((k : ℝ) * y)|)
              ≤ 1 * (|ε| / (k : ℝ) ^ r * M_χ * 1) :=
            mul_le_mul ht.2
              (mul_le_mul (mul_le_mul_of_nonneg_left (hχ_bd (x, y) hxy) (by positivity))
                (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
              (by positivity) zero_le_one
          have hdiv : |ε| * M_χ / (k : ℝ) ^ r ≤ |ε| * M_χ / (k : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hk_pos hk_le_kr
          linarith [show 1 * (|ε| / (k : ℝ) ^ r * M_χ * 1) = |ε| * M_χ / (k : ℝ) ^ r by ring]
        have htfk_le1 : |tfk (x, y)| ≤ 1 := by
          have hk_gt : |ε| * M_χ < (k : ℝ) := lt_of_lt_of_le hK₁ (by exact_mod_cast hk_geK1)
          exact le_trans htfk_bd ((div_le_one hk_pos).mpr hk_gt.le)
        have hexp_bd : |Real.exp (tfk (x, y)) - 1| ≤ 2 * |ε| * M_χ / (k : ℝ) := by
          have hb := Real.exp_bound htfk_le1 (n := 1) (by norm_num)
          simp [Nat.factorial] at hb
          linarith [show (|ε| * M_χ / (k : ℝ)) * 2 = 2 * |ε| * M_χ / (k : ℝ) by ring]
        have heJ_bd : Real.exp (s * χ (x, y) ^ 2) * J (x, y) ≤ E_max := by
          have hsχ : s * χ (x, y) ^ 2 ≤ η * M_χ ^ 2 := by
            have h2' : χ (x, y) ^ 2 ≤ M_χ ^ 2 := by
              rw [← sq_abs (χ (x, y))]
              exact pow_le_pow_left₀ (abs_nonneg _) (hχ_bd (x, y) hxy) 2
            calc s * χ (x, y) ^ 2 ≤ η * χ (x, y) ^ 2 := mul_le_mul_of_nonneg_right hs.2 (sq_nonneg _)
              _ ≤ η * M_χ ^ 2 := mul_le_mul_of_nonneg_left h2' hη.le
          exact mul_le_mul (Real.exp_le_exp.mpr hsχ) (hJ_bd (x, y) hxy).2
            (hJ_bd (x, y) hxy).1 (Real.exp_pos _).le
        rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hJ_bd (x, y) hxy).1)]
        calc |Real.exp (tfk (x, y)) - 1| * (Real.exp (s * χ (x, y) ^ 2) * J (x, y))
            ≤ (2 * |ε| * M_χ / (k : ℝ)) * E_max :=
              mul_le_mul hexp_bd heJ_bd (mul_nonneg (Real.exp_pos _).le (hJ_bd (x, y) hxy).1)
                (by positivity)
          _ = 2 * |ε| * M_χ * E_max / (k : ℝ) := by ring
      rw [intervalIntegral.integral_const, smul_eq_mul] at hi2
      linarith [show (R - -R) * (2 * |ε| * M_χ * E_max / (k : ℝ))
        = (2 * R) * (2 * |ε| * M_χ * E_max / (k : ℝ)) by ring]
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    have hsimp : (R - -R) * ((2 * R) * (2 * |ε| * M_χ * E_max / (k : ℝ))) = C_u / (k : ℝ) := by
      rw [hCu_def]; ring
    linarith
  -- Transfer via `√a - √b = (a - b) / (√a + √b)` and `√a + √b ≥ √m_A > 0`!
  rw [sqrt_sub_sqrt_eq_div hA_nonneg hA0_pos, abs_div]
  have hden_ge : Real.sqrt m_A ≤ Real.sqrt (area2D R A_out ε r χ J k s t)
      + Real.sqrt (area2DZero R A_out χ J s) := by
    linarith [Real.sqrt_nonneg (area2D R A_out ε r χ J k s t), Real.sqrt_le_sqrt (hA0_ge s hs)]
  have hden_pos : 0 < Real.sqrt (area2D R A_out ε r χ J k s t)
      + Real.sqrt (area2DZero R A_out χ J s) :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr hmA) hden_ge
  rw [abs_of_pos hden_pos]
  have hCu_le : C_u / ((k : ℝ) * Real.sqrt m_A) ≤ ρ := by
    have hk_gt : C_u / (ρ * Real.sqrt m_A) < (k : ℝ) := lt_of_lt_of_le hK₂ (by exact_mod_cast hk_geK2)
    have hlt : C_u < (k : ℝ) * (ρ * Real.sqrt m_A) :=
      (div_lt_iff₀ (mul_pos hρ (Real.sqrt_pos.mpr hmA))).mp hk_gt
    have hlt2 : C_u < ρ * ((k : ℝ) * Real.sqrt m_A) := by linarith
    exact le_of_lt ((div_lt_iff₀ (mul_pos hk_pos (Real.sqrt_pos.mpr hmA))).mpr hlt2)
  calc |area2D R A_out ε r χ J k s t - area2DZero R A_out χ J s|
        / (Real.sqrt (area2D R A_out ε r χ J k s t) + Real.sqrt (area2DZero R A_out χ J s))
      ≤ (C_u / (k : ℝ)) / Real.sqrt m_A :=
        div_le_div₀ (by positivity) hAdiff_le (Real.sqrt_pos.mpr hmA) hden_ge
    _ = C_u / ((k : ℝ) * Real.sqrt m_A) := by rw [div_div]
    _ ≤ ρ := hCu_le

/-- **Theorem 5C (`hA_deriv` of Section 5, derived directly from the 2D isothermal integral):**
`HasDerivAt (area2DZero R A_out χ J) (area2DI2 R χ J) 0`. -/
theorem area_zero_hasDerivAt {R A_out M_χ M_J : ℝ} (hR : 0 < R) (hMJ : 0 ≤ M_J)
    {χ J : ℝ × ℝ → ℝ}
    (hχ_cont : ContinuousOn χ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R))
    (hJ_cont : ContinuousOn J (Set.Icc (-R) R ×ˢ Set.Icc (-R) R))
    (hχ_bd : ∀ p ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R, |χ p| ≤ M_χ)
    (hJ_bd : ∀ p ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R, 0 ≤ J p ∧ J p ≤ M_J) :
    HasDerivAt (area2DZero R A_out χ J) (area2DI2 R χ J) 0 := by
  set S : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have hR_le : -R ≤ R := by linarith
  -- Show `|A(s, 0) - A(0, 0) - s * I₂| ≤ C_q * s^2` for `|s| ≤ δ_s`, hence slope → `I₂`!
  set C_q : ℝ := (4 * R ^ 2) * (M_χ ^ 4 * M_J) with hCq_def
  set δ_s : ℝ := 1 / (M_χ ^ 2 + 1) with hδs_def
  have hδs_pos : 0 < δ_s := div_pos zero_lt_one (by positivity)
  have hquad : ∀ s : ℝ, |s| ≤ δ_s →
      |area2DZero R A_out χ J s - area2DZero R A_out χ J 0 - s * area2DI2 R χ J|
        ≤ C_q * s ^ 2 := by
    intro s hs
    have hfs_cont : ContinuousOn (fun p : ℝ × ℝ => Real.exp (s * χ p ^ 2) * J p) S :=
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hχ_cont.pow 2))).mul hJ_cont
    have hf0_cont : ContinuousOn (fun p : ℝ × ℝ => Real.exp (0 * χ p ^ 2) * J p) S :=
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hχ_cont.pow 2))).mul hJ_cont
    have hfI_cont : ContinuousOn (fun p : ℝ × ℝ => χ p ^ 2 * J p) S :=
      (hχ_cont.pow 2).mul hJ_cont
    have heq : area2DZero R A_out χ J s - area2DZero R A_out χ J 0 - s * area2DI2 R χ J
        = ∫ x in (-R)..R, ∫ y in (-R)..R,
            (Real.exp (s * χ (x, y) ^ 2) - (1 + s * χ (x, y) ^ 2)) * J (x, y) := by
      unfold area2DZero area2DI2
      rw [add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (continuousOn_rect_outer_x hR hfs_cont)
          (continuousOn_rect_outer_x hR hf0_cont),
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub
          ((continuousOn_rect_outer_x hR hfs_cont).sub (continuousOn_rect_outer_x hR hf0_cont))
          ((continuousOn_rect_outer_x hR hfI_cont).const_mul s)]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hR_le] at hx
      dsimp only
      rw [← intervalIntegral.integral_sub (continuousOn_rect_slice_y hR hfs_cont hx)
            (continuousOn_rect_slice_y hR hf0_cont hx),
          ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub
            ((continuousOn_rect_slice_y hR hfs_cont hx).sub (continuousOn_rect_slice_y hR hf0_cont hx))
            ((continuousOn_rect_slice_y hR hfI_cont hx).const_mul s)]
      apply intervalIntegral.integral_congr
      intro y _
      simp only [zero_mul, Real.exp_zero, one_mul]
      ring
    rw [heq]
    have hcont_r : ContinuousOn (fun p : ℝ × ℝ =>
        (Real.exp (s * χ p ^ 2) - (1 + s * χ p ^ 2)) * J p) S :=
      ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hχ_cont.pow 2))).sub
        (continuousOn_const.add (continuousOn_const.mul (hχ_cont.pow 2)))).mul hJ_cont
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun x => ∫ y in (-R)..R, (Real.exp (s * χ (x, y) ^ 2) - (1 + s * χ (x, y) ^ 2)) * J (x, y))
      hR_le
    have h2 : (∫ x in (-R)..R, |∫ y in (-R)..R,
          (Real.exp (s * χ (x, y) ^ 2) - (1 + s * χ (x, y) ^ 2)) * J (x, y)|)
        ≤ ∫ _ in (-R)..R, ((2 * R) * (M_χ ^ 4 * M_J * s ^ 2)) := by
      apply intervalIntegral.integral_mono_on hR_le (continuousOn_rect_outer_x hR hcont_r).abs
        intervalIntegrable_const
      intro x hx
      have hi1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (f := fun y => (Real.exp (s * χ (x, y) ^ 2) - (1 + s * χ (x, y) ^ 2)) * J (x, y)) hR_le
      have hi2 : (∫ y in (-R)..R, |(Real.exp (s * χ (x, y) ^ 2) - (1 + s * χ (x, y) ^ 2)) * J (x, y)|)
          ≤ ∫ _ in (-R)..R, (M_χ ^ 4 * M_J * s ^ 2) := by
        apply intervalIntegral.integral_mono_on hR_le (continuousOn_rect_slice_y hR hcont_r hx).abs
          intervalIntegrable_const
        intro y hy
        have hxy : (x, y) ∈ S := ⟨hx, hy⟩
        have hχ2 : χ (x, y) ^ 2 ≤ M_χ ^ 2 := by
          rw [← sq_abs (χ (x, y))]
          exact pow_le_pow_left₀ (abs_nonneg _) (hχ_bd (x, y) hxy) 2
        have hsχ_le1 : |s * χ (x, y) ^ 2| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (χ (x, y)))]
          calc |s| * χ (x, y) ^ 2 ≤ δ_s * M_χ ^ 2 :=
                mul_le_mul hs hχ2 (sq_nonneg _) hδs_pos.le
            _ = M_χ ^ 2 / (M_χ ^ 2 + 1) := by rw [hδs_def]; ring
            _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        have hbd := Real.exp_bound hsχ_le1 (n := 2) (by norm_num)
        have hsum : ∑ m ∈ Finset.range 2, (s * χ (x, y) ^ 2) ^ m / (m.factorial : ℝ)
            = 1 + s * χ (x, y) ^ 2 := by
          simp [Finset.sum_range_succ, Nat.factorial]
        rw [hsum] at hbd
        have hcoef : ((2 : ℕ).succ : ℝ) / (((2 : ℕ).factorial : ℝ) * (2 : ℝ)) ≤ 1 := by
          norm_num [Nat.factorial]
        have hexp_r : |Real.exp (s * χ (x, y) ^ 2) - (1 + s * χ (x, y) ^ 2)| ≤ M_χ ^ 4 * s ^ 2 := by
          have hsq : |s * χ (x, y) ^ 2| ^ 2 ≤ M_χ ^ 4 * s ^ 2 := by
            rw [sq_abs, mul_pow]
            have h4 : (χ (x, y) ^ 2) ^ 2 ≤ (M_χ ^ 2) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg _) hχ2 2
            nlinarith [sq_nonneg s]
          calc |Real.exp (s * χ (x, y) ^ 2) - (1 + s * χ (x, y) ^ 2)|
              ≤ |s * χ (x, y) ^ 2| ^ 2 * (((2 : ℕ).succ : ℝ) / (((2 : ℕ).factorial : ℝ) * (2 : ℝ))) := hbd
            _ ≤ (M_χ ^ 4 * s ^ 2) * 1 := mul_le_mul hsq hcoef (by positivity) (by positivity)
            _ = M_χ ^ 4 * s ^ 2 := mul_one _
        rw [abs_mul, abs_of_nonneg (hJ_bd (x, y) hxy).1]
        calc |Real.exp (s * χ (x, y) ^ 2) - (1 + s * χ (x, y) ^ 2)| * J (x, y)
            ≤ (M_χ ^ 4 * s ^ 2) * M_J :=
              mul_le_mul hexp_r (hJ_bd (x, y) hxy).2 (hJ_bd (x, y) hxy).1 (by positivity)
          _ = M_χ ^ 4 * M_J * s ^ 2 := by ring
      rw [intervalIntegral.integral_const, smul_eq_mul] at hi2
      linarith [show (R - -R) * (M_χ ^ 4 * M_J * s ^ 2) = (2 * R) * (M_χ ^ 4 * M_J * s ^ 2) by ring]
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    have hsimp : (R - -R) * ((2 * R) * (M_χ ^ 4 * M_J * s ^ 2)) = C_q * s ^ 2 := by
      rw [hCq_def]; ring
    linarith
  -- Deduce `HasDerivAt` from the quadratic error bound via `hasDerivAt_iff_tendsto_slope`!
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro γ hγ
  have hmem : Metric.ball (0 : ℝ) (min δ_s (γ / (C_q + 1))) ∈ 𝓝 (0 : ℝ) :=
    Metric.ball_mem_nhds 0 (lt_min hδs_pos (div_pos hγ (by positivity)))
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with s hs_ball hs_ne
  have hs_abs : |s| < min δ_s (γ / (C_q + 1)) := by simpa [Metric.mem_ball, Real.dist_eq] using hs_ball
  have hs_le_δ : |s| ≤ δ_s := le_of_lt (lt_of_lt_of_le hs_abs (min_le_left _ _))
  have hs_lt_γ : |s| < γ / (C_q + 1) := lt_of_lt_of_le hs_abs (min_le_right _ _)
  have hs_ne0 : s ≠ 0 := hs_ne
  rw [Real.dist_eq, slope_def_field, sub_zero]
  have hrew : (area2DZero R A_out χ J s - area2DZero R A_out χ J 0) / s - area2DI2 R χ J
      = (area2DZero R A_out χ J s - area2DZero R A_out χ J 0 - s * area2DI2 R χ J) / s := by
    field_simp [hs_ne0]
  rw [hrew, abs_div]
  have h1 := hquad s hs_le_δ
  have h2 : |area2DZero R A_out χ J s - area2DZero R A_out χ J 0 - s * area2DI2 R χ J| / |s|
      ≤ C_q * |s| := by
    calc _ ≤ (C_q * s ^ 2) / |s| := div_le_div_of_nonneg_right h1 (abs_nonneg s)
      _ = (C_q * |s| ^ 2) / |s| := by rw [sq_abs]
      _ = C_q * |s| := by
          have ha : |s| ≠ 0 := abs_ne_zero.mpr hs_ne0
          field_simp
  have hCq_nn : 0 ≤ C_q := by positivity
  calc |area2DZero R A_out χ J s - area2DZero R A_out χ J 0 - s * area2DI2 R χ J| / |s|
      ≤ C_q * |s| := h2
    _ ≤ (C_q + 1) * |s| := by nlinarith [abs_nonneg s]
    _ < (C_q + 1) * (γ / (C_q + 1)) := mul_lt_mul_of_pos_left hs_lt_γ (by positivity)
    _ = γ := mul_div_cancel₀ γ (by positivity)

end ClosingGeodesicsECH.Section5Area
