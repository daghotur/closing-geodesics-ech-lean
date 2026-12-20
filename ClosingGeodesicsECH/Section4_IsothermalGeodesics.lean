import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic
import ClosingGeodesicsECH.Section4_RefractionBound
import ClosingGeodesicsECH.Section5_FourLimitsAndMain

/-!
# Section 4 (Strengthening): Isothermal Geodesic ODE, Curvature Decomposition & C^r Bounds

This module bridges the isothermal metric `g̃_{s,t} = e^{ψ_s + t f_k + w_{s,t}} (dx² + dy²)`
directly to the hypotheses of `Section4_RefractionBound` (Lemma 4.1):

1. **Exact Isothermal Geodesic Curvature ODE (`isothermal_geodesic_angle_ode_metric`,
   `isothermal_geodesic_angle_ode_euclid`)**:
   Starting from the Euler–Lagrange equations of `L = ½ e^{u(x,y)} (ẋ² + ẏ²)` along a
   unit-speed geodesic `ẋ = e^{-u/2} cos θ`, `ẏ = e^{-u/2} sin θ`, we prove unconditionally
   (for ALL angles `θ ∈ ℝ`, without dividing by `sin θ` or `cos θ`):
   - in metric arclength `τ`: `dθ/dτ = ½ e^{-u/2} (-sin θ · u_x + cos θ · u_y)`,
   - in Euclidean arclength `σ` (`dτ/dσ = e^{u/2}`):
     `dx/dσ = cos θ`, `dy/dσ = sin θ`, `dθ/dσ = ½ (-sin θ · u_x + cos θ · u_y)`.

2. **Exact Conformal Grating Curvature Decomposition (`grating_curvature_decomposition`,
   `grating_curvature_bound`)**:
   For `u = ψ_s + t f_k + w` with `f_k(x, y) = (ε / k^r) χ(x, y) cos(k y)`, proves the exact
   formula (4.4) of the paper:
   `κ_gr = -(t ε / (2 k^{r-1})) χ cos θ sin(ky) + (t ε / (2 k^r)) (cos θ χ_y - sin θ χ_x) cos(ky)`
   and explicit uniform bounds `|κ_gr| ≤ C_gr / k^{r-1}` and `|κ_w| ≤ δ_w`.

3. **Uniform `C^r` Bound on the High-Frequency Grating (`grating_cr_y_deriv_bound`)**:
   Proves by induction on `n ≤ r` (Leibniz rule) that every `n`-th `y`-derivative of
   `(ε / k^r) χ(y) cos(k y)` is bounded by `|ε| * 2^n * M_χ` uniformly for all `k ≥ 1`.

4. **Arclength Expansion & Contact Derivative Identities (`arclength_expansion_J1_J2_error`,
   `contact_derivative_identities`)**:
   Derives eqs. (4.2) and (4.5)–(4.6), including why `r ≥ 2` gives `3r ≥ 2r + 1`.

5. **Inductive Chain Rule Along the Geodesic ODE (`geodesic_arc_quotient_deriv`)**:
   Derives eqs. (4.7) and (4.8), showing that differentiating `H(x(σ), y(σ), θ(σ)) / sin(θ(σ))`
   along the exact ODE (4.3) splits identically into a `k`-independent smooth term plus
   `P * (κ_gr + κ_w)`, directly feeding `Section4_RefractionBound.inductive_ibp_paper_specialization`.
-/

namespace ClosingGeodesicsECH.Section4Isothermal

open Real

/-! ## Part 1: Exact Isothermal Geodesic Curvature ODE from Euler–Lagrange -/

/-- **Isothermal Geodesic ODE in Metric Arclength `τ`:**
For the isothermal metric `g = e^{u(x, y)} (dx² + dy²)`, let `γ(τ) = (x(τ), y(τ))` be a
unit-speed geodesic (`ẋ = e^{-u/2} cos θ`, `ẏ = e^{-u/2} sin θ`) solving the Euler–Lagrange
equations `d/dτ (e^u ẋ) = ½ u_x` and `d/dτ (e^u ẏ) = ½ u_y`.
Note that `e^u ẋ = e^{u/2} cos θ` and `e^u ẏ = e^{u/2} sin θ`.
Then for EVERY angle `θ(τ)` (no division by `sin θ` or `cos θ`),
`θ'(τ) = ½ e^{-u(x(τ), y(τ))/2} (-sin θ(τ) · u_x + cos θ(τ) · u_y)`! -/
theorem isothermal_geodesic_angle_ode_metric {τ₀ : ℝ}
    {x y θ : ℝ → ℝ} {u : ℝ × ℝ → ℝ} {u_x u_y θ' : ℝ}
    -- Unit-speed velocity `(x', y') = e^{-u/2} (cos θ, sin θ)` at `τ₀`
    (hx : HasDerivAt x (Real.exp (-u (x τ₀, y τ₀) / 2) * Real.cos (θ τ₀)) τ₀)
    (hy : HasDerivAt y (Real.exp (-u (x τ₀, y τ₀) / 2) * Real.sin (θ τ₀)) τ₀)
    (hθ : HasDerivAt θ θ' τ₀)
    -- `u` is Fréchet differentiable at `(x τ₀, y τ₀)` with partials `(u_x, u_y)`
    (hu : HasFDerivAt u
      (u_x • ContinuousLinearMap.fst ℝ ℝ ℝ + u_y • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x τ₀, y τ₀))
    -- Euler–Lagrange equations: `d/dτ (e^{u/2} cos θ) = ½ u_x`, `d/dτ (e^{u/2} sin θ) = ½ u_y`
    (hEL_x : HasDerivAt (fun τ => Real.exp (u (x τ, y τ) / 2) * Real.cos (θ τ))
      ((1 / 2 : ℝ) * u_x) τ₀)
    (hEL_y : HasDerivAt (fun τ => Real.exp (u (x τ, y τ) / 2) * Real.sin (θ τ))
      ((1 / 2 : ℝ) * u_y) τ₀) :
    θ' = (1 / 2 : ℝ) * Real.exp (-u (x τ₀, y τ₀) / 2)
      * (-Real.sin (θ τ₀) * u_x + Real.cos (θ τ₀) * u_y) := by
  set u0 : ℝ := u (x τ₀, y τ₀) with hu0_def
  set c : ℝ := Real.cos (θ τ₀) with hc_def
  set s : ℝ := Real.sin (θ τ₀) with hs_def
  set e_pos : ℝ := Real.exp (u0 / 2) with hepos_def
  set e_neg : ℝ := Real.exp (-u0 / 2) with heneg_def
  have he_mul : e_pos * e_neg = 1 := by
    rw [hepos_def, heneg_def, ← Real.exp_add, show u0 / 2 + -u0 / 2 = 0 by ring, Real.exp_zero]
  have he_pos_gt : 0 < e_pos := Real.exp_pos _
  -- Chain rule for `τ ↦ u (x τ, y τ)`.
  let γ : ℝ → ℝ × ℝ := fun τ => (x τ, y τ)
  have hγ : HasDerivAt γ (e_neg * c, e_neg * s) τ₀ := hx.prodMk hy
  have hu_γ : HasDerivAt (fun τ => u (x τ, y τ)) (u_x * (e_neg * c) + u_y * (e_neg * s)) τ₀ := by
    have hcomp := HasFDerivAt.comp_hasDerivAt (l := u) (f := γ) (x := τ₀) hu hγ
    change HasDerivAt (fun τ => u (x τ, y τ)) _ τ₀ at hcomp
    simpa [mul_comm] using hcomp
  have hexp_γ : HasDerivAt (fun τ => Real.exp (u (x τ, y τ) / 2))
      (e_pos * ((u_x * (e_neg * c) + u_y * (e_neg * s)) / 2)) τ₀ := by
    have h1 := (hu_γ.div_const 2).exp
    simpa [e_pos, hu0_def, mul_comm] using h1
  -- Differentiate `e^{u/2} cos θ` and `e^{u/2} sin θ` directly by the product rule!
  have hd_x := hexp_γ.mul hθ.cos
  have hd_y := hexp_γ.mul hθ.sin
  have heq_x := hd_x.unique hEL_x
  have heq_y := hd_y.unique hEL_y
  -- Simplify `e_pos * e_neg = 1` in both identities and combine `-s * heq_x + c * heq_y`!
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ τ₀)
  have hcomb : e_pos * θ' = (1 / 2 : ℝ) * (-s * u_x + c * u_y) := by
    have h1 : (1 / 2 : ℝ) * (u_x * c + u_y * s) * c - e_pos * s * θ' = (1 / 2 : ℝ) * u_x := by
      have hmul1 : e_pos * ((u_x * (e_neg * c) + u_y * (e_neg * s)) / 2) * c
          = (1 / 2 : ℝ) * (u_x * c + u_y * s) * c := by
        calc e_pos * ((u_x * (e_neg * c) + u_y * (e_neg * s)) / 2) * c
            = (e_pos * e_neg) * ((1 / 2 : ℝ) * (u_x * c + u_y * s) * c) := by ring
          _ = (1 / 2 : ℝ) * (u_x * c + u_y * s) * c := by rw [he_mul, one_mul]
      linarith [heq_x]
    have h2 : (1 / 2 : ℝ) * (u_x * c + u_y * s) * s + e_pos * c * θ' = (1 / 2 : ℝ) * u_y := by
      have hmul2 : e_pos * ((u_x * (e_neg * c) + u_y * (e_neg * s)) / 2) * s
          = (1 / 2 : ℝ) * (u_x * c + u_y * s) * s := by
        calc e_pos * ((u_x * (e_neg * c) + u_y * (e_neg * s)) / 2) * s
            = (e_pos * e_neg) * ((1 / 2 : ℝ) * (u_x * c + u_y * s) * s) := by ring
          _ = (1 / 2 : ℝ) * (u_x * c + u_y * s) * s := by rw [he_mul, one_mul]
      linarith [heq_y]
    -- Eliminate `(u_x c + u_y s)` via `-s * h1 + c * h2`!
    linear_combination -s * h1 + c * h2 - (e_pos * θ') * hsc
  calc θ' = e_neg * (e_pos * θ') := by rw [← mul_assoc, mul_comm e_neg e_pos, he_mul, one_mul]
    _ = e_neg * ((1 / 2 : ℝ) * (-s * u_x + c * u_y)) := by rw [hcomb]
    _ = (1 / 2 : ℝ) * e_neg * (-s * u_x + c * u_y) := by ring

/-- **Isothermal Geodesic ODE in Euclidean Arclength `σ` (Eq. (4.3)):**
Reparametrizing `τ = τ(σ)` with `dτ/dσ = e^{u/2}` transforms the metric-arclength geodesic
into `(x̃(σ), ỹ(σ), θ̃(σ))` obeying **exact equation (4.3)**:
`dx̃/dσ = cos θ̃`, `dỹ/dσ = sin θ̃`, `dθ̃/dσ = ½ (-sin θ̃ · u_x + cos θ̃ · u_y)`! -/
theorem isothermal_geodesic_angle_ode_euclid {σ₀ : ℝ}
    {τ x y θ : ℝ → ℝ} {u : ℝ × ℝ → ℝ} {u_x u_y θ' : ℝ}
    (hτ : HasDerivAt τ (Real.exp (u (x (τ σ₀), y (τ σ₀)) / 2)) σ₀)
    (hx : HasDerivAt x (Real.exp (-u (x (τ σ₀), y (τ σ₀)) / 2) * Real.cos (θ (τ σ₀))) (τ σ₀))
    (hy : HasDerivAt y (Real.exp (-u (x (τ σ₀), y (τ σ₀)) / 2) * Real.sin (θ (τ σ₀))) (τ σ₀))
    (hθ : HasDerivAt θ θ' (τ σ₀))
    (hu : HasFDerivAt u
      (u_x • ContinuousLinearMap.fst ℝ ℝ ℝ + u_y • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x (τ σ₀), y (τ σ₀)))
    (hEL_x : HasDerivAt (fun t => Real.exp (u (x t, y t) / 2) * Real.cos (θ t))
      ((1 / 2 : ℝ) * u_x) (τ σ₀))
    (hEL_y : HasDerivAt (fun t => Real.exp (u (x t, y t) / 2) * Real.sin (θ t))
      ((1 / 2 : ℝ) * u_y) (τ σ₀)) :
    HasDerivAt (x ∘ τ) (Real.cos (θ (τ σ₀))) σ₀ ∧
    HasDerivAt (y ∘ τ) (Real.sin (θ (τ σ₀))) σ₀ ∧
    HasDerivAt (θ ∘ τ) ((1 / 2 : ℝ) * (-Real.sin (θ (τ σ₀)) * u_x + Real.cos (θ (τ σ₀)) * u_y)) σ₀ := by
  have hθ' := isothermal_geodesic_angle_ode_metric hx hy hθ hu hEL_x hEL_y
  have he_cancel : Real.exp (-u (x (τ σ₀), y (τ σ₀)) / 2)
      * Real.exp (u (x (τ σ₀), y (τ σ₀)) / 2) = 1 := by
    rw [← Real.exp_add,
      show -u (x (τ σ₀), y (τ σ₀)) / 2 + u (x (τ σ₀), y (τ σ₀)) / 2 = 0 by ring, Real.exp_zero]
  refine ⟨?_, ?_, ?_⟩
  · have hc := hx.comp σ₀ hτ
    convert hc using 1
    calc Real.cos (θ (τ σ₀)) = 1 * Real.cos (θ (τ σ₀)) := (one_mul _).symm
      _ = (Real.exp (-u (x (τ σ₀), y (τ σ₀)) / 2)
            * Real.exp (u (x (τ σ₀), y (τ σ₀)) / 2)) * Real.cos (θ (τ σ₀)) := by rw [he_cancel]
      _ = Real.exp (-u (x (τ σ₀), y (τ σ₀)) / 2) * Real.cos (θ (τ σ₀))
            * Real.exp (u (x (τ σ₀), y (τ σ₀)) / 2) := by ring
  · have hc := hy.comp σ₀ hτ
    convert hc using 1
    calc Real.sin (θ (τ σ₀)) = 1 * Real.sin (θ (τ σ₀)) := (one_mul _).symm
      _ = (Real.exp (-u (x (τ σ₀), y (τ σ₀)) / 2)
            * Real.exp (u (x (τ σ₀), y (τ σ₀)) / 2)) * Real.sin (θ (τ σ₀)) := by rw [he_cancel]
      _ = Real.exp (-u (x (τ σ₀), y (τ σ₀)) / 2) * Real.sin (θ (τ σ₀))
            * Real.exp (u (x (τ σ₀), y (τ σ₀)) / 2) := by ring
  · have hc := hθ.comp σ₀ hτ
    rw [hθ'] at hc
    convert hc using 1
    calc (1 / 2 : ℝ) * (-Real.sin (θ (τ σ₀)) * u_x + Real.cos (θ (τ σ₀)) * u_y)
        = (1 / 2 : ℝ) * 1 * (-Real.sin (θ (τ σ₀)) * u_x + Real.cos (θ (τ σ₀)) * u_y) := by ring
      _ = (1 / 2 : ℝ) * (Real.exp (-u (x (τ σ₀), y (τ σ₀)) / 2)
            * Real.exp (u (x (τ σ₀), y (τ σ₀)) / 2))
            * (-Real.sin (θ (τ σ₀)) * u_x + Real.cos (θ (τ σ₀)) * u_y) := by rw [he_cancel]
      _ = (1 / 2 : ℝ) * Real.exp (-u (x (τ σ₀), y (τ σ₀)) / 2)
            * (-Real.sin (θ (τ σ₀)) * u_x + Real.cos (θ (τ σ₀)) * u_y)
            * Real.exp (u (x (τ σ₀), y (τ σ₀)) / 2) := by ring

/-! ## Part 2: Conformal Grating Curvature Decomposition (Eq. (4.4)) & Bounds -/

/-- **Exact Grating Curvature Decomposition (Section 4, Eq. (4.3)–(4.4)):**
For the conformal exponent `u(x, y) = ψ_s(x, y) + t * ((ε / k^r) * χ(x, y) * cos(k y)) + w(x, y)`,
computing `∂_x u` and `∂_y u` explicitly yields the EXACT splitting
`½ (-sin θ · u_x + cos θ · u_y) = κ₀ + κ_gr + κ_w` of equation (4.4)! -/
theorem grating_curvature_decomposition {p : ℝ × ℝ} {t ε k θ : ℝ} {r : ℕ}
    (hr : 1 ≤ r) (hk : k ≠ 0)
    {ψ χ w : ℝ × ℝ → ℝ} {ψ_x ψ_y χ_x χ_y w_x w_y : ℝ}
    (hψ : HasFDerivAt ψ (ψ_x • ContinuousLinearMap.fst ℝ ℝ ℝ + ψ_y • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hχ : HasFDerivAt χ (χ_x • ContinuousLinearMap.fst ℝ ℝ ℝ + χ_y • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hw : HasFDerivAt w (w_x • ContinuousLinearMap.fst ℝ ℝ ℝ + w_y • ContinuousLinearMap.snd ℝ ℝ ℝ) p) :
    let f_k : ℝ × ℝ → ℝ := fun q => (ε / k ^ r) * χ q * Real.cos (k * q.2)
    let u : ℝ × ℝ → ℝ := fun q => ψ q + t * f_k q + w q
    let u_x : ℝ := ψ_x + t * ((ε / k ^ r) * χ_x * Real.cos (k * p.2)) + w_x
    let u_y : ℝ := ψ_y + t * ((ε / k ^ r) * (χ_y * Real.cos (k * p.2) - k * χ p * Real.sin (k * p.2))) + w_y
    HasFDerivAt u (u_x • ContinuousLinearMap.fst ℝ ℝ ℝ + u_y • ContinuousLinearMap.snd ℝ ℝ ℝ) p ∧
    (1 / 2 : ℝ) * (-Real.sin θ * u_x + Real.cos θ * u_y)
      = (1 / 2 : ℝ) * (-Real.sin θ * ψ_x + Real.cos θ * ψ_y)
        + (-(t * ε / (2 * k ^ (r - 1))) * χ p * Real.cos θ * Real.sin (k * p.2)
            + (t * ε / (2 * k ^ r)) * (Real.cos θ * χ_y - Real.sin θ * χ_x) * Real.cos (k * p.2))
        + (1 / 2 : ℝ) * (-Real.sin θ * w_x + Real.cos θ * w_y) := by
  intro f_k u u_x u_y
  constructor
  · -- Compute `HasFDerivAt f_k` by product rule + chain rule.
    have hcos : HasFDerivAt (fun q : ℝ × ℝ => Real.cos (k * q.2))
        ((-k * Real.sin (k * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have hky : HasFDerivAt (fun q : ℝ × ℝ => k * q.2)
          (k • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        simpa using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul k
      have h1 := (Real.hasDerivAt_cos (k * p.2)).comp_hasFDerivAt p hky
      change HasFDerivAt (fun q : ℝ × ℝ => Real.cos (k * q.2)) _ p at h1
      have hclm : (-Real.sin (k * p.2)) • (k • ContinuousLinearMap.snd ℝ ℝ ℝ)
          = (-k * Real.sin (k * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        apply ContinuousLinearMap.ext; intro ⟨v1, v2⟩; simp; ring
      rwa [hclm] at h1
    have hfk : HasFDerivAt f_k
        (((ε / k ^ r) * χ_x * Real.cos (k * p.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ
          + ((ε / k ^ r) * (χ_y * Real.cos (k * p.2) - k * χ p * Real.sin (k * p.2)))
              • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have hprod : HasFDerivAt f_k _ p := (hχ.const_mul (ε / k ^ r)).mul hcos
      convert hprod using 1
      apply ContinuousLinearMap.ext; intro ⟨v1, v2⟩; simp; ring
    have hu_deriv : HasFDerivAt u _ p := (hψ.add (hfk.const_mul t)).add hw
    convert hu_deriv using 1
    apply ContinuousLinearMap.ext; intro ⟨v1, v2⟩; simp [u_x, u_y]; ring
  · -- Verify the exact algebraic identity `k / k^r = 1 / k^(r - 1)`.
    have hpow : k ^ r = k ^ (r - 1) * k := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    have hkr_ne : k ^ (r - 1) ≠ 0 := pow_ne_zero (r - 1) hk
    dsimp only [u_x, u_y]
    rw [hpow]
    field_simp [hk, hkr_ne]
    ring

/-- **Uniform Pointwise Bounds on `κ_gr` and `κ_w` (Section 4, Step 2):**
For `k ≥ 1`, `r ≥ 1`, `t ∈ [0, 1]`, and `|χ|, |χ_x|, |χ_y| ≤ M_χ`, `|w_x|, |w_y| ≤ δ_w`:
`|κ_gr| ≤ (3 / 2 * |ε| * M_χ) / k^(r - 1)` and `|κ_w| ≤ δ_w`. -/
theorem grating_curvature_bound {t ε k y θ χ_val χ_x χ_y w_x w_y M_χ δ_w : ℝ} {r : ℕ}
    (hk1 : 1 ≤ k) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hχ : |χ_val| ≤ M_χ) (hχx : |χ_x| ≤ M_χ) (hχy : |χ_y| ≤ M_χ)
    (hwx : |w_x| ≤ δ_w) (hwy : |w_y| ≤ δ_w) :
    |-(t * ε / (2 * k ^ (r - 1))) * χ_val * Real.cos θ * Real.sin (k * y)
        + (t * ε / (2 * k ^ r)) * (Real.cos θ * χ_y - Real.sin θ * χ_x) * Real.cos (k * y)|
      ≤ (3 / 2 * |ε| * M_χ) / k ^ (r - 1) ∧
    |(1 / 2 : ℝ) * (-Real.sin θ * w_x + Real.cos θ * w_y)| ≤ δ_w := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk1
  have hM_nn : 0 ≤ M_χ := le_trans (abs_nonneg _) hχ
  have hδ_nn : 0 ≤ δ_w := le_trans (abs_nonneg _) hwx
  have hpow_le : k ^ (r - 1) ≤ k ^ r := pow_le_pow_right₀ hk1 (Nat.sub_le r 1)
  have hpow_pos : 0 < k ^ (r - 1) := pow_pos hk_pos _
  have hpow_r_pos : 0 < k ^ r := pow_pos hk_pos _
  have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hsin : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have hcosk : |Real.cos (k * y)| ≤ 1 := Real.abs_cos_le_one _
  have hsink : |Real.sin (k * y)| ≤ 1 := Real.abs_sin_le_one _
  constructor
  · have h1 : |-(t * ε / (2 * k ^ (r - 1))) * χ_val * Real.cos θ * Real.sin (k * y)|
        ≤ (|ε| * M_χ) / (2 * k ^ (r - 1)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_div, abs_mul,
        abs_of_nonneg ht0, abs_of_pos (mul_pos two_pos hpow_pos)]
      have hprod1 : t * |ε| ≤ |ε| := by nlinarith [abs_nonneg ε]
      have hprod2 : |χ_val| * |Real.cos θ| ≤ M_χ := by
        calc |χ_val| * |Real.cos θ| ≤ M_χ * 1 := mul_le_mul hχ hcos (abs_nonneg _) hM_nn
          _ = M_χ := mul_one _
      have hprod3 : (t * |ε| / (2 * k ^ (r - 1))) * |χ_val| * |Real.cos θ| * |Real.sin (k * y)|
          ≤ (|ε| / (2 * k ^ (r - 1))) * M_χ * 1 := by
        have ha : (t * |ε| / (2 * k ^ (r - 1))) * (|χ_val| * |Real.cos θ|)
            ≤ (|ε| / (2 * k ^ (r - 1))) * M_χ :=
          mul_le_mul (div_le_div_of_nonneg_right hprod1 (by positivity)) hprod2
            (by positivity) (by positivity)
        have hb : (t * |ε| / (2 * k ^ (r - 1))) * |χ_val| * |Real.cos θ| * |Real.sin (k * y)|
            = ((t * |ε| / (2 * k ^ (r - 1))) * (|χ_val| * |Real.cos θ|)) * |Real.sin (k * y)| := by
          ring
        rw [hb]
        exact mul_le_mul ha hsink (abs_nonneg _) (by positivity)
      linarith [show (|ε| / (2 * k ^ (r - 1))) * M_χ * 1 = (|ε| * M_χ) / (2 * k ^ (r - 1)) by ring]
    have h2 : |(t * ε / (2 * k ^ r)) * (Real.cos θ * χ_y - Real.sin θ * χ_x) * Real.cos (k * y)|
        ≤ (|ε| * M_χ) / k ^ (r - 1) := by
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_nonneg ht0,
        abs_of_pos (mul_pos two_pos hpow_r_pos)]
      have hdiff : |Real.cos θ * χ_y - Real.sin θ * χ_x| ≤ 2 * M_χ := by
        calc |Real.cos θ * χ_y - Real.sin θ * χ_x|
            ≤ |Real.cos θ * χ_y| + |Real.sin θ * χ_x| := abs_sub _ _
          _ = |Real.cos θ| * |χ_y| + |Real.sin θ| * |χ_x| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * M_χ + 1 * M_χ := add_le_add
              (mul_le_mul hcos hχy (abs_nonneg _) zero_le_one)
              (mul_le_mul hsin hχx (abs_nonneg _) zero_le_one)
          _ = 2 * M_χ := by ring
      have hdiv_le : t * |ε| / (2 * k ^ r) ≤ |ε| / (2 * k ^ (r - 1)) := by
        calc t * |ε| / (2 * k ^ r) ≤ |ε| / (2 * k ^ r) :=
              div_le_div_of_nonneg_right (by nlinarith [abs_nonneg ε]) (by positivity)
          _ ≤ |ε| / (2 * k ^ (r - 1)) :=
              div_le_div_of_nonneg_left (abs_nonneg ε) (by positivity) (by linarith)
      have hprod : (t * |ε| / (2 * k ^ r)) * |Real.cos θ * χ_y - Real.sin θ * χ_x| * |Real.cos (k * y)|
          ≤ (|ε| / (2 * k ^ (r - 1))) * (2 * M_χ) * 1 := by
        exact mul_le_mul
          (mul_le_mul hdiv_le hdiff (abs_nonneg _) (by positivity))
          hcosk (abs_nonneg _) (by positivity)
      linarith [show (|ε| / (2 * k ^ (r - 1))) * (2 * M_χ) * 1 = (|ε| * M_χ) / k ^ (r - 1) by ring]
    have htri := abs_add_le
      (-(t * ε / (2 * k ^ (r - 1))) * χ_val * Real.cos θ * Real.sin (k * y))
      ((t * ε / (2 * k ^ r)) * (Real.cos θ * χ_y - Real.sin θ * χ_x) * Real.cos (k * y))
    have hsum : (|ε| * M_χ) / (2 * k ^ (r - 1)) + (|ε| * M_χ) / k ^ (r - 1)
        = (3 / 2 * |ε| * M_χ) / k ^ (r - 1) := by ring
    linarith
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum : |-Real.sin θ * w_x + Real.cos θ * w_y| ≤ 2 * δ_w := by
      calc |-Real.sin θ * w_x + Real.cos θ * w_y|
          ≤ |-Real.sin θ * w_x| + |Real.cos θ * w_y| := abs_add_le _ _
        _ = |Real.sin θ| * |w_x| + |Real.cos θ| * |w_y| := by rw [abs_mul, abs_neg, abs_mul]
        _ ≤ 1 * δ_w + 1 * δ_w := add_le_add
            (mul_le_mul hsin hwx (abs_nonneg _) zero_le_one)
            (mul_le_mul hcos hwy (abs_nonneg _) zero_le_one)
        _ = 2 * δ_w := by ring
    linarith

/-! ## Part 3: Uniform `C^r` Bound on the High-Frequency Grating `f_k` -/

/-- Exact `n`-th derivative of `y ↦ cos(k y + φ)` has absolute value `≤ k^n`. -/
lemma abs_iteratedDeriv_cos_mul_add (n : ℕ) (k φ y : ℝ) (hk : 0 ≤ k) :
    |iteratedDeriv n (fun z : ℝ => Real.cos (k * z + φ)) y| ≤ k ^ n := by
  induction n generalizing φ with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero]
    exact Real.abs_cos_le_one _
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hderiv_eq : deriv (fun z : ℝ => Real.cos (k * z + φ))
        = fun z : ℝ => k * Real.cos (k * z + (φ + Real.pi / 2)) := by
      ext z
      have h1 : HasDerivAt (fun w : ℝ => k * w + φ) k z := by
        simpa using ((hasDerivAt_id z).const_mul k).add_const φ
      have h2 := h1.cos
      rw [h2.deriv, ← add_assoc, Real.cos_add_pi_div_two]
      ring
    rw [hderiv_eq, iteratedDeriv_const_mul_field]
    rw [abs_mul, abs_of_nonneg hk, pow_succ']
    exact mul_le_mul_of_nonneg_left (ih (φ + Real.pi / 2)) hk

/-- **Uniform `C^r` Bound on `f_k(y) = (ε / k^r) * χ(y) * cos(k y)` (Section 4, line 263):**
For every `n ≤ r` and every `k ≥ 1`, if `χ` is `C^n` with `|iteratedDeriv j χ y| ≤ M_χ` for
all `j ≤ n`, then `|iteratedDeriv n (fun y => (ε / k^r) * χ y * cos(k y)) y| ≤ |ε| * 2^n * M_χ`
independently of `k ≥ 1`! -/
theorem grating_cr_y_deriv_bound {r n : ℕ} (hnr : n ≤ r) {ε k M_χ y : ℝ}
    (hk1 : 1 ≤ k) (hM : 0 ≤ M_χ)
    {χ : ℝ → ℝ} (hχ_smooth : ContDiff ℝ n χ)
    (hχ_bd : ∀ j ≤ n, |iteratedDeriv j χ y| ≤ M_χ) :
    |iteratedDeriv n (fun z : ℝ => (ε / k ^ r) * χ z * Real.cos (k * z)) y|
      ≤ |ε| * (2 : ℝ) ^ n * M_χ := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk1
  have hcos_smooth : ContDiff ℝ n (fun z : ℝ => Real.cos (k * z)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hrew : (fun z : ℝ => (ε / k ^ r) * χ z * Real.cos (k * z))
      = fun z : ℝ => (ε / k ^ r) * (χ z * Real.cos (k * z)) := by ext z; ring
  rw [hrew, iteratedDeriv_const_mul_field, abs_mul, abs_div, abs_of_pos (pow_pos hk_pos r)]
  -- Apply Leibniz rule `iteratedDeriv_mul`!
  have hleib : iteratedDeriv n (fun z => χ z * Real.cos (k * z)) y
      = ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * iteratedDeriv j χ y
            * iteratedDeriv (n - j) (fun z => Real.cos (k * z)) y := by
    have h := iteratedDeriv_mul (x := y) (hχ_smooth.contDiffAt) (hcos_smooth.contDiffAt)
    change iteratedDeriv n (fun z => χ z * Real.cos (k * z)) y = _ at h
    simpa [mul_assoc] using h
  rw [hleib]
  have hsum_le : |∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * iteratedDeriv j χ y
          * iteratedDeriv (n - j) (fun z => Real.cos (k * z)) y|
      ≤ (2 : ℝ) ^ n * M_χ * k ^ r := by
    calc |∑ j ∈ Finset.range (n + 1),
            (n.choose j : ℝ) * iteratedDeriv j χ y
              * iteratedDeriv (n - j) (fun z => Real.cos (k * z)) y|
        ≤ ∑ j ∈ Finset.range (n + 1),
            |(n.choose j : ℝ) * iteratedDeriv j χ y
              * iteratedDeriv (n - j) (fun z => Real.cos (k * z)) y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (M_χ * k ^ r) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hcos_j : |iteratedDeriv (n - j) (fun z : ℝ => Real.cos (k * z)) y| ≤ k ^ r := by
            have h0 := abs_iteratedDeriv_cos_mul_add (n - j) k 0 y hk_pos.le
            simp only [add_zero] at h0
            exact le_trans h0 (pow_le_pow_right₀ hk1 (by omega))
          have hprod : |iteratedDeriv j χ y|
              * |iteratedDeriv (n - j) (fun z : ℝ => Real.cos (k * z)) y| ≤ M_χ * k ^ r :=
            mul_le_mul (hχ_bd j hjn) hcos_j (abs_nonneg _) hM
          calc (n.choose j : ℝ) * |iteratedDeriv j χ y|
                * |iteratedDeriv (n - j) (fun z : ℝ => Real.cos (k * z)) y|
              = (n.choose j : ℝ) * (|iteratedDeriv j χ y|
                  * |iteratedDeriv (n - j) (fun z : ℝ => Real.cos (k * z)) y|) := by ring
            _ ≤ (n.choose j : ℝ) * (M_χ * k ^ r) :=
                mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
      _ = (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ)) * (M_χ * k ^ r) := by
          rw [← Finset.sum_mul]
      _ = (2 : ℝ) ^ n * M_χ * k ^ r := by
          have hbin : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) = (2 : ℝ) ^ n := by
            exact_mod_cast Nat.sum_range_choose n
          rw [hbin]; ring
  calc (|ε| / k ^ r) * |∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * iteratedDeriv j χ y
            * iteratedDeriv (n - j) (fun z => Real.cos (k * z)) y|
      ≤ (|ε| / k ^ r) * ((2 : ℝ) ^ n * M_χ * k ^ r) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = |ε| * (2 : ℝ) ^ n * M_χ := by
        have hkr : k ^ r ≠ 0 := (pow_pos hk_pos r).ne'
        field_simp

/-! ## Part 4: Contact Derivative & Arclength Expansion Identities (Eqs. (4.2), (4.5)–(4.6)) -/

/-- **Contact Derivative Identities (Section 4, Step 1, Eq. (4.2)):**
For `λ(s, t) = e^{(1/2)(s χ² + t f_k + w(s, t))} λ₀`:
`∂_t λ = ½ (f_k + ∂_t w) λ` and `∂_s λ = ½ (χ² + ∂_s w) λ`. -/
theorem contact_derivative_identities {s₀ t₀ χ f_k lam₀ : ℝ}
    {w_t w_s : ℝ → ℝ} {dw_t dw_s : ℝ}
    (hwt : HasDerivAt w_t dw_t t₀)
    (hws : HasDerivAt w_s dw_s s₀) :
    HasDerivAt (fun t => Real.exp ((1 / 2 : ℝ) * (s₀ * χ ^ 2 + t * f_k + w_t t)) * lam₀)
      ((1 / 2 : ℝ) * (f_k + dw_t)
        * (Real.exp ((1 / 2 : ℝ) * (s₀ * χ ^ 2 + t₀ * f_k + w_t t₀)) * lam₀)) t₀ ∧
    HasDerivAt (fun s => Real.exp ((1 / 2 : ℝ) * (s * χ ^ 2 + t₀ * f_k + w_s s)) * lam₀)
      ((1 / 2 : ℝ) * (χ ^ 2 + dw_s)
        * (Real.exp ((1 / 2 : ℝ) * (s₀ * χ ^ 2 + t₀ * f_k + w_s s₀)) * lam₀)) s₀ := by
  constructor
  · have hexp_arg : HasDerivAt (fun t => (1 / 2 : ℝ) * (s₀ * χ ^ 2 + t * f_k + w_t t))
        ((1 / 2 : ℝ) * (f_k + dw_t)) t₀ := by
      have h1 : HasDerivAt (fun t => s₀ * χ ^ 2 + t * f_k + w_t t) (f_k + dw_t) t₀ := by
        have ht : HasDerivAt (fun t => t * f_k) f_k t₀ := by simpa using (hasDerivAt_id t₀).mul_const f_k
        have hsum : HasDerivAt (fun t => s₀ * χ ^ 2 + t * f_k + w_t t) (0 + f_k + dw_t) t₀ :=
          ((hasDerivAt_const t₀ (s₀ * χ ^ 2)).add ht).add hwt
        simpa only [zero_add] using hsum
      exact h1.const_mul (1 / 2 : ℝ)
    have h2 := (hexp_arg.exp).mul_const lam₀
    convert h2 using 1; ring
  · have hexp_arg : HasDerivAt (fun s => (1 / 2 : ℝ) * (s * χ ^ 2 + t₀ * f_k + w_s s))
        ((1 / 2 : ℝ) * (χ ^ 2 + dw_s)) s₀ := by
      have h1 : HasDerivAt (fun s => s * χ ^ 2 + t₀ * f_k + w_s s) (χ ^ 2 + dw_s) s₀ := by
        have hs : HasDerivAt (fun s => s * χ ^ 2) (χ ^ 2) s₀ := by
          simpa using (hasDerivAt_id s₀).mul_const (χ ^ 2)
        have hsum : HasDerivAt (fun s => s * χ ^ 2 + t₀ * f_k + w_s s) (χ ^ 2 + dw_s) s₀ :=
          (hs.add_const (t₀ * f_k)).add hws
        exact hsum
      exact h1.const_mul (1 / 2 : ℝ)
    have h2 := (hexp_arg.exp).mul_const lam₀
    convert h2 using 1; ring

/-- **Arclength Expansion into `J₁ + J₂ + O(k^{-3r} + δ_w)` (Section 4, Eq. (4.6)):**
For `r ≥ 2`, `k ≥ 1`, `t ∈ [0, 1]`, `|f_k| ≤ M_f / k^r` with `M_f ≤ 1`, and `|w| ≤ δ_w ≤ 1`,
`½ f_k ρ_s e^{(t/2) f_k + w/2}` decomposes into `½ f_k ρ_s + (t/4) f_k² ρ_s` plus an error
explicitly bounded by `(M_f³ / k^(2r + 1) + 2 M_f δ_w) ρ_s` (using `3r ≥ 2r + 1` for `r ≥ 2`)! -/
theorem arclength_expansion_J1_J2_error {t k ρ_s f_k w M_f δ_w : ℝ} {r : ℕ}
    (hr : 2 ≤ r) (hk1 : 1 ≤ k) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hρ : 0 ≤ ρ_s) (hMf0 : 0 ≤ M_f) (hMf1 : M_f ≤ 1) (hδ1 : δ_w ≤ 1)
    (hfk : |f_k| ≤ M_f / k ^ r) (hw : |w| ≤ δ_w) :
    |(1 / 2 : ℝ) * f_k * ρ_s * Real.exp ((t / 2) * f_k + w / 2)
        - ((1 / 2 : ℝ) * f_k * ρ_s + (t / 4) * f_k ^ 2 * ρ_s)|
      ≤ (M_f ^ 3 / k ^ (2 * r + 1) + 2 * M_f * δ_w) * ρ_s := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk1
  have hkr_ge1 : 1 ≤ k ^ r := one_le_pow₀ hk1
  have hfk_le1 : |f_k| ≤ 1 := by
    calc |f_k| ≤ M_f / k ^ r := hfk
      _ ≤ 1 / 1 := div_le_div₀ zero_le_one hMf1 zero_lt_one hkr_ge1
      _ = 1 := div_one 1
  -- Bound `|e^{(t/2) f_k} - (1 + (t/2) f_k)| ≤ |(t/2) f_k|^2 ≤ f_k^2` via `Real.exp_bound` (n = 2).
  have htfk_le1 : |(t / 2) * f_k| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    calc (t / 2) * |f_k| ≤ (1 / 2) * 1 := mul_le_mul (by linarith) hfk_le1 (abs_nonneg _) (by norm_num)
      _ ≤ 1 := by norm_num
  have hexp_f : |Real.exp ((t / 2) * f_k) - (1 + (t / 2) * f_k)| ≤ f_k ^ 2 := by
    have hb := Real.exp_bound htfk_le1 (n := 2) (by norm_num)
    have hsum : ∑ m ∈ Finset.range 2, ((t / 2) * f_k) ^ m / (m.factorial : ℝ) = 1 + (t / 2) * f_k := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum] at hb
    have hcoef : ((2 : ℕ).succ : ℝ) / (((2 : ℕ).factorial : ℝ) * (2 : ℝ)) ≤ 1 := by
      norm_num [Nat.factorial]
    have hsq : |((t / 2) * f_k)| ^ 2 ≤ f_k ^ 2 := by
      rw [sq_abs, mul_pow]
      have ht2 : (t / 2) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg f_k]
    calc |Real.exp ((t / 2) * f_k) - (1 + (t / 2) * f_k)|
        ≤ |((t / 2) * f_k)| ^ 2 * (((2 : ℕ).succ : ℝ) / (((2 : ℕ).factorial : ℝ) * (2 : ℝ))) := hb
      _ ≤ f_k ^ 2 * 1 := mul_le_mul hsq hcoef (by positivity) (sq_nonneg f_k)
      _ = f_k ^ 2 := mul_one _
  -- Bound `|e^{w/2} - 1| ≤ δ_w` for `|w/2| ≤ 1/2`.
  have hw2_le1 : |w / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
  have hexp_w : |Real.exp (w / 2) - 1| ≤ δ_w := by
    have hb := Real.exp_bound hw2_le1 (n := 1) (by norm_num)
    simp [Nat.factorial] at hb
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hb
    linarith
  -- Split `e^{a + b} - (1 + a) = (e^a - (1 + a)) + e^a * (e^b - 1)`.
  have hsplit : (1 / 2 : ℝ) * f_k * ρ_s * Real.exp ((t / 2) * f_k + w / 2)
      - ((1 / 2 : ℝ) * f_k * ρ_s + (t / 4) * f_k ^ 2 * ρ_s)
      = (1 / 2 : ℝ) * f_k * ρ_s * (Real.exp ((t / 2) * f_k) - (1 + (t / 2) * f_k))
        + (1 / 2 : ℝ) * f_k * ρ_s * Real.exp ((t / 2) * f_k) * (Real.exp (w / 2) - 1) := by
    rw [Real.exp_add]; ring
  rw [hsplit]
  have htri := abs_add_le
    ((1 / 2 : ℝ) * f_k * ρ_s * (Real.exp ((t / 2) * f_k) - (1 + (t / 2) * f_k)))
    ((1 / 2 : ℝ) * f_k * ρ_s * Real.exp ((t / 2) * f_k) * (Real.exp (w / 2) - 1))
  -- Term 1: `≤ ½ |f_k|^3 ρ_s ≤ (M_f^3 / k^(3r)) ρ_s ≤ (M_f^3 / k^(2r+1)) ρ_s`.
  have ht1_bd : |(1 / 2 : ℝ) * f_k * ρ_s * (Real.exp ((t / 2) * f_k) - (1 + (t / 2) * f_k))|
      ≤ (M_f ^ 3 / k ^ (2 * r + 1)) * ρ_s := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hρ]
    have hcube : |f_k| * f_k ^ 2 ≤ M_f ^ 3 / k ^ (2 * r + 1) := by
      have h1 : |f_k| * f_k ^ 2 = |f_k| ^ 3 := by rw [← sq_abs f_k]; ring
      rw [h1]
      have h2 : |f_k| ^ 3 ≤ (M_f / k ^ r) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hfk 3
      have h3 : (M_f / k ^ r) ^ 3 = M_f ^ 3 / k ^ (3 * r) := by
        rw [div_pow, ← pow_mul, mul_comm r 3]
      have h4 : M_f ^ 3 / k ^ (3 * r) ≤ M_f ^ 3 / k ^ (2 * r + 1) :=
        div_le_div_of_nonneg_left (pow_nonneg hMf0 3) (pow_pos hk_pos _)
          (pow_le_pow_right₀ hk1 (by omega))
      linarith
    have hmul : (1 / 2 : ℝ) * |f_k| * ρ_s * |Real.exp ((t / 2) * f_k) - (1 + (t / 2) * f_k)|
        ≤ (1 / 2 : ℝ) * (|f_k| * f_k ^ 2) * ρ_s := by
      have hsub := mul_le_mul_of_nonneg_left hexp_f (by positivity : 0 ≤ (1 / 2 : ℝ) * |f_k| * ρ_s)
      linarith
    have hhalf : (1 / 2 : ℝ) * (|f_k| * f_k ^ 2) * ρ_s ≤ (|f_k| * f_k ^ 2) * ρ_s := by
      have hnn : 0 ≤ (|f_k| * f_k ^ 2) * ρ_s := by positivity
      linarith
    exact le_trans (le_trans hmul hhalf) (mul_le_mul_of_nonneg_right hcube hρ)
  -- Term 2: `≤ ½ M_f e^{1/2} δ_w ρ_s ≤ 2 M_f δ_w ρ_s` (since `e^{1/2} ≤ e^1 ≤ 4`).
  have ht2_bd : |(1 / 2 : ℝ) * f_k * ρ_s * Real.exp ((t / 2) * f_k) * (Real.exp (w / 2) - 1)|
      ≤ (2 * M_f * δ_w) * ρ_s := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg hρ, abs_of_pos (Real.exp_pos _)]
    have hexp_le4 : Real.exp ((t / 2) * f_k) ≤ 4 := by
      have hle1 : (t / 2) * f_k ≤ 1 := le_trans (le_abs_self _) htfk_le1
      have he1 : Real.exp ((t / 2) * f_k) ≤ Real.exp 1 := Real.exp_le_exp.mpr hle1
      -- `exp(1) ≤ 1 + 1 + 1 = 3 ≤ 4` from `exp_bound` at `x = 1, n = 2`!
      have he1_bd := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 2) (by norm_num)
      simp [Finset.sum_range_succ, Nat.factorial] at he1_bd
      have h3 : Real.exp 1 ≤ 4 := by linarith [(abs_le.mp he1_bd).2]
      linarith
    have hfk_M : |f_k| ≤ M_f := by
      calc |f_k| ≤ M_f / k ^ r := hfk
        _ ≤ M_f / 1 := div_le_div_of_nonneg_left hMf0 zero_lt_one hkr_ge1
        _ = M_f := div_one M_f
    have hp1 : (1 / 2 : ℝ) * |f_k| * Real.exp ((t / 2) * f_k) ≤ 2 * M_f := by
      have h1 : (1 / 2 : ℝ) * |f_k| * Real.exp ((t / 2) * f_k) ≤ (1 / 2 : ℝ) * M_f * 4 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfk_M (by norm_num)) hexp_le4
          (Real.exp_pos _).le (by positivity)
      linarith
    have hp2 : (1 / 2 : ℝ) * |f_k| * ρ_s * Real.exp ((t / 2) * f_k) * |Real.exp (w / 2) - 1|
        = ((1 / 2 : ℝ) * |f_k| * Real.exp ((t / 2) * f_k)) * |Real.exp (w / 2) - 1| * ρ_s := by
      ring
    rw [hp2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hp1 hexp_w (abs_nonneg _) (by positivity)) hρ
  linarith

/-! ## Part 5: Inductive Chain Rule Along the Geodesic ODE (Eqs. (4.7) & (4.8)) -/

/-- **Inductive Geodesic-Arc Quotient Differentiation (Section 4, Eqs. (4.7) & (4.8)):**
Let `H : ℝ × ℝ × ℝ → ℝ` be differentiable at `(x(σ), y(σ), θ(σ))` with partial derivatives
`(H_x, H_y, H_θ)`, and let `(x, y, θ)` satisfy the isothermal geodesic ODE (4.3):
`x' = cos θ`, `y' = sin θ`, `θ' = κ₀ + κ_gr + κ_w` with `sin θ ≠ 0`.
Then `d/dσ (H(x(σ), y(σ), θ(σ)) / sin(θ(σ)))` splits **IDENTICALLY** as
`H_next + P * (κ_gr + κ_w)`, where
- `H_next := (cos θ · H_x + sin θ · H_y + κ₀ · H_θ) / sin θ - H · cos θ · κ₀ / sin² θ`
  (smooth, supported in `supp(χ)`, independent of `k` and `w`), and
- `P := H_θ / sin θ - H · cos θ / sin² θ` (`= ∂_θ(H / sin θ)`).
This is the exact recurrence hypothesis `hHderiv` of
`Section4_RefractionBound.inductive_ibp_paper_specialization`! -/
theorem geodesic_arc_quotient_deriv {σ₀ : ℝ}
    {x y θ : ℝ → ℝ} {κ₀ κ_gr κ_w : ℝ}
    {H : ℝ × ℝ × ℝ → ℝ} {H_x H_y H_θ : ℝ}
    (hx : HasDerivAt x (Real.cos (θ σ₀)) σ₀)
    (hy : HasDerivAt y (Real.sin (θ σ₀)) σ₀)
    (hθ : HasDerivAt θ (κ₀ + κ_gr + κ_w) σ₀)
    (hsin : Real.sin (θ σ₀) ≠ 0)
    (hH : HasFDerivAt H
      (H_x • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
        + H_y • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        + H_θ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      (x σ₀, y σ₀, θ σ₀)) :
    let H_next : ℝ :=
      (Real.cos (θ σ₀) * H_x + Real.sin (θ σ₀) * H_y + κ₀ * H_θ) / Real.sin (θ σ₀)
        - H (x σ₀, y σ₀, θ σ₀) * Real.cos (θ σ₀) * κ₀ / Real.sin (θ σ₀) ^ 2
    let P : ℝ := H_θ / Real.sin (θ σ₀) - H (x σ₀, y σ₀, θ σ₀) * Real.cos (θ σ₀) / Real.sin (θ σ₀) ^ 2
    HasDerivAt (fun σ => H (x σ, y σ, θ σ) / Real.sin (θ σ))
      (H_next + P * (κ_gr + κ_w)) σ₀ := by
  intro H_next P
  let γ : ℝ → ℝ × ℝ × ℝ := fun σ => (x σ, y σ, θ σ)
  have hγ : HasDerivAt γ (Real.cos (θ σ₀), Real.sin (θ σ₀), κ₀ + κ_gr + κ_w) σ₀ :=
    hx.prodMk (hy.prodMk hθ)
  have hH_comp : HasDerivAt (fun σ => H (x σ, y σ, θ σ))
      (H_x * Real.cos (θ σ₀) + H_y * Real.sin (θ σ₀) + H_θ * (κ₀ + κ_gr + κ_w)) σ₀ := by
    have hc := HasFDerivAt.comp_hasDerivAt (l := H) (f := γ) (x := σ₀) hH hγ
    change HasDerivAt (fun σ => H (x σ, y σ, θ σ)) _ σ₀ at hc
    simpa using hc
  have hsin_comp : HasDerivAt (fun σ => Real.sin (θ σ))
      (Real.cos (θ σ₀) * (κ₀ + κ_gr + κ_w)) σ₀ := hθ.sin
  have hquot := hH_comp.div hsin_comp hsin
  convert hquot using 1
  dsimp only [H_next, P]
  field_simp [hsin]
  ring

end ClosingGeodesicsECH.Section4Isothermal
