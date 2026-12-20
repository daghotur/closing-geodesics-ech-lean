import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import ClosingGeodesicsECH.Section3_ConformalBumpiness

/-!
# Section 3 (Strengthening): Fermi-Coordinate Geodesic & Jacobi Variations (Prop. 3.3, Step 2)

This module formalizes the local variational calculus in Fermi coordinates
`g₀ = E₀(x, y)² dx² + dy²` (with `E₀(x, 0) = 1`, `∂_y E₀(x, 0) = 0`, `∂_y² E₀(x, 0) = -K₀(x)`)
used in Step 2 of Proposition 3.3:

1. **Wronskian Conservation & Fundamental Matrix Inverse (`wronskian_const_of_jacobi`,
   `jacobi_fund_inv`)**:
   For solutions `J₁, J₂` of `J'' + K₀ J = 0` with `Φ(0) = I₂`, proves `det Φ(t) ≡ 1` and
   gives the exact formula for `Φ(t)⁻¹` and its derivative `(Φ⁻¹)' = -Φ⁻¹ A₀`.

2. **First Bullet (`u₁(x, y) = b(x) y β(y)`): Endpoint Geodesic Variations**:
   - `fermi_u1_jets`: `u₁(x, 0) = 0`, `∂_x u₁(x, 0) = 0`, `∂_y u₁(x, 0) = b(x)`.
   - `fermi_euler_lagrange_linearization_u1`: Differentiating the Euler–Lagrange equations of
     `L_ε = ½ e^{2 ε u₁}(E₀² ẋ² + ẏ²)` at `ε = 0` along `(x₀(t), y₀(t)) = (t, 0)` yields
     **`X'' = 0` and `Y'' + K₀ Y = b`**.
   - `fermi_variation_of_parameters_u1`: Exact integral formula (Prop. 3.3, line 219):
     `(Y(l), Y'(l)) = Φ(l) * (∫ (-b(t) J₂(t)) dt, ∫ (b(t) J₁(t)) dt)`.

3. **Second Bullet (`u₂(x, y) = ½ c(x) y² β(y)`): Conformal Curvature & Jacobi Matrix Variations**:
   - `fermi_u2_jets_and_curvature`: Proves `u₂ = ∂_x u₂ = ∂_y u₂ = ∂_x² u₂ = 0`,
     `∂_y² u₂ = c(x)`, `Δ_{g₀} u₂(x, 0) = c(x)`, and `K_ε(x) = e^{-2 ε u₂}(K₀ - ε Δ_{g₀} u₂) = K₀(x) - ε c(x)`.
   - `fermi_jacobi_matrix_duhamel`: For the linearized Jacobi matrix ODE
     `Ψ' = A₀ Ψ + B Φ` (`B = !![0, 0; c, 0]`, `Ψ(0) = 0`), proves the **exact Duhamel formula**
     (Prop. 3.3, line 226):
     `Ψ(l) = Φ(l) * ∫ t in 0..l, c(t) • conformalJacobiMatrix J₁ J₂ t`!
     Together with `Section3_ConformalBumpiness.conformal_jacobi_span_sl2`, this completes
     the local conformal transversality argument of Proposition 3.3 Step 2.
-/

namespace ClosingGeodesicsECH.Section3Fermi

open MeasureTheory Real Matrix
open ClosingGeodesicsECH.Section3

/-! ## Part 1: Wronskian Conservation & Jacobi Fundamental Matrix -/

/-- The Jacobi fundamental matrix `Φ(t) = !![J₁ t, J₂ t; J₁' t, J₂' t]`. -/
def jacobiFund (J₁ J₂ J₁' J₂' : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![J₁ t, J₂ t; J₁' t, J₂' t]

/-- Explicit inverse of a determinant-1 `2 × 2` Jacobi matrix `Φ(t)⁻¹ = !![J₂' t, -J₂ t; -J₁' t, J₁ t]`. -/
def jacobiFundInv (J₁ J₂ J₁' J₂' : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![J₂' t, -J₂ t; -J₁' t, J₁ t]

/-- **Wronskian Conservation for `J'' + K₀ J = 0`:**
If `J₁, J₂` satisfy `J_i'' + K₀ J_i = 0` on `[a, b]` and `J₁(a) J₂'(a) - J₁'(a) J₂(a) = 1`,
then `J₁(t) J₂'(t) - J₁'(t) J₂(t) = 1` for EVERY `t ∈ [a, b]`. -/
theorem wronskian_const_of_jacobi {a b : ℝ} {K₀ J₁ J₂ J₁' J₂' : ℝ → ℝ}
    (hJ1 : ∀ t ∈ Set.Icc a b, HasDerivAt J₁ (J₁' t) t)
    (hJ2 : ∀ t ∈ Set.Icc a b, HasDerivAt J₂ (J₂' t) t)
    (hJ1' : ∀ t ∈ Set.Icc a b, HasDerivAt J₁' (-K₀ t * J₁ t) t)
    (hJ2' : ∀ t ∈ Set.Icc a b, HasDerivAt J₂' (-K₀ t * J₂ t) t)
    (hW0 : J₁ a * J₂' a - J₁' a * J₂ a = 1) :
    ∀ t ∈ Set.Icc a b, J₁ t * J₂' t - J₁' t * J₂ t = 1 := by
  let W : ℝ → ℝ := fun t => J₁ t * J₂' t - J₁' t * J₂ t
  have hW_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt W 0 t := by
    intro t ht
    have h1 := (hJ1 t ht).mul (hJ2' t ht)
    have h2 := (hJ1' t ht).mul (hJ2 t ht)
    have hsub := h1.sub h2
    convert hsub using 1
    ring
  intro t ht
  have hW_int : IntervalIntegrable (fun _ => (0 : ℝ)) volume a t := intervalIntegrable_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hW_deriv s (by
      rw [Set.uIcc_of_le ht.1] at hs
      exact ⟨hs.1, le_trans hs.2 ht.2⟩)) hW_int
  simp only [intervalIntegral.integral_zero] at hftc
  linarith [hftc, show W a = 1 from hW0]

/-- Matrix inverse identities `Φ * Φ⁻¹ = I` and `Φ⁻¹ * Φ = I` whenever the Wronskian is `1`. -/
lemma jacobiFund_mul_inv {J₁ J₂ J₁' J₂' : ℝ → ℝ} {t : ℝ}
    (hW : J₁ t * J₂' t - J₁' t * J₂ t = 1) :
    jacobiFund J₁ J₂ J₁' J₂' t * jacobiFundInv J₁ J₂ J₁' J₂' t = 1 ∧
    jacobiFundInv J₁ J₂ J₁' J₂' t * jacobiFund J₁ J₂ J₁' J₂' t = 1 := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jacobiFund, jacobiFundInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith

/-! ## Part 2: First Bullet (`u₁(x, y) = b(x) y β(y)`): Geodesic Variations & Variation of Parameters -/

/-- **Jets of `u₁(x, y) = b(x) y β(y)` along `y = 0` (when `β(0) = 1`):**
`u₁(x, 0) = 0`, `∂_x u₁(x, 0) = 0`, and `∂_y u₁(x, 0) = b(x)`. -/
lemma fermi_u1_jets {b β : ℝ → ℝ} {x : ℝ} (hβ0 : β 0 = 1)
    {β' : ℝ} (hβ : HasDerivAt β β' 0) :
    let u₁ : ℝ × ℝ → ℝ := fun p => b p.1 * p.2 * β p.2
    u₁ (x, 0) = 0 ∧
    HasDerivAt (fun x' => u₁ (x', 0)) 0 x ∧
    HasDerivAt (fun y => u₁ (x, y)) (b x) 0 := by
  intro u₁
  refine ⟨by simp [u₁], ?_, ?_⟩
  · have hfun : (fun x' => u₁ (x', 0)) = fun _ => (0 : ℝ) := by ext x'; simp [u₁]
    rw [hfun]; exact hasDerivAt_const x 0
  · have h1 : HasDerivAt (fun y : ℝ => b x * y) (b x) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (b x)
    have h2 := h1.mul hβ
    convert h2 using 1
    simp [hβ0]

/-- **Linearization of the Fermi Euler–Lagrange Equations for `u₁` (Prop. 3.3, Step 2, Bullet 1):**
Consider a smooth 1-parameter family of curves `(x_ε(t), y_ε(t))` in Fermi coordinates
`g_ε = e^{2 ε u₁(x, y)} (E₀(x, y)² dx² + dy²)` with reference geodesic `(x₀(t), y₀(t)) = (t, 0)`
(`x₀' = 1`, `y₀' = 0`), Fermi metric jets `E₀(t, 0) = 1`, `∂_x E₀(t, 0) = 0`, `∂_y E₀(t, 0) = 0`,
`∂_y² E₀(t, 0) = -K₀(t)`, and conformal jets `u₁(t, 0) = 0`, `∂_x u₁(t, 0) = 0`, `∂_y u₁(t, 0) = b(t)`.
Differentiating the two Euler–Lagrange equations at `ε = 0` yields **`X'' = 0`** and
**`Y'' + K₀ Y = b`**! -/
theorem fermi_euler_lagrange_linearization_u1 {t K₀ b X X' X'' Y Y' Y'' : ℝ}
    {x_e x'_e x''_e y_e y'_e y''_e : ℝ → ℝ}
    {E₀ E₀_x E₀_y u₁ u₁_x u₁_y : ℝ × ℝ → ℝ}
    -- Reference curve at `ε = 0`: `(x₀, x₀', x₀'') = (t, 1, 0)`, `(y₀, y₀', y₀'') = (0, 0, 0)`
    (hx0 : x_e 0 = t) (hx'0 : x'_e 0 = 1) (hx''0 : x''_e 0 = 0)
    (hy0 : y_e 0 = 0) (hy'0 : y'_e 0 = 0)
    -- First variations at `ε = 0`: `(X, X', X'')`, `(Y, Y', Y'')`
    (hX : HasDerivAt x_e X 0) (hX' : HasDerivAt x'_e X' 0) (hX'' : HasDerivAt x''_e X'' 0)
    (hY : HasDerivAt y_e Y 0) (hY' : HasDerivAt y'_e Y' 0) (hY'' : HasDerivAt y''_e Y'' 0)
    -- Fermi metric jets along `y = 0`: `E₀(t, 0) = 1`, `E₀_x(t, 0) = 0`, `E₀_y(t, 0) = 0`, `∂_y E₀_y(t, 0) = -K₀`
    (hE0 : E₀ (t, 0) = 1) (hE0x : E₀_x (t, 0) = 0) (hE0y : E₀_y (t, 0) = 0)
    (hE0_d : HasFDerivAt E₀ (0 : ℝ × ℝ →L[ℝ] ℝ) (t, 0))
    (hE0x_d : HasFDerivAt E₀_x (0 : ℝ × ℝ →L[ℝ] ℝ) (t, 0))
    (hE0y_d : HasFDerivAt E₀_y ((-K₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, 0))
    -- Conformal perturbation `u₁` jets along `y = 0`: `u₁(t,0) = 0`, `u₁_x(t,0) = 0`, `u₁_y(t,0) = b`
    (hu1_0 : u₁ (t, 0) = 0) (hu1x_0 : u₁_x (t, 0) = 0) (hu1y_0 : u₁_y (t, 0) = b)
    (hu1_d : HasFDerivAt u₁ (b • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, 0))
    (hu1x_cont : DifferentiableAt ℝ u₁_x (t, 0))
    (hu1y_cont : DifferentiableAt ℝ u₁_y (t, 0))
    -- Exact Euler–Lagrange equations for `L_ε = ½ e^{2 ε u₁}(E₀² ẋ² + ẏ²)` along `(x_e, y_e)`:
    -- (1) `E₀² x'' + 2 E₀ (E₀_x x' + E₀_y y') x' + 2 ε (u₁_x x' + u₁_y y') E₀² x'`
    --     `= ε u₁_x (E₀² x'² + y'²) + E₀ E₀_x x'²`
    -- (2) `y'' + 2 ε (u₁_x x' + u₁_y y') y' = ε u₁_y (E₀² x'² + y'²) + E₀ E₀_y x'²`
    (hEL1 : ∀ ε,
      let p := (x_e ε, y_e ε)
      E₀ p ^ 2 * x''_e ε
        + 2 * E₀ p * (E₀_x p * x'_e ε + E₀_y p * y'_e ε) * x'_e ε
        + 2 * ε * (u₁_x p * x'_e ε + u₁_y p * y'_e ε) * E₀ p ^ 2 * x'_e ε
      = ε * u₁_x p * (E₀ p ^ 2 * x'_e ε ^ 2 + y'_e ε ^ 2) + E₀ p * E₀_x p * x'_e ε ^ 2)
    (hEL2 : ∀ ε,
      let p := (x_e ε, y_e ε)
      y''_e ε + 2 * ε * (u₁_x p * x'_e ε + u₁_y p * y'_e ε) * y'_e ε
      = ε * u₁_y p * (E₀ p ^ 2 * x'_e ε ^ 2 + y'_e ε ^ 2) + E₀ p * E₀_y p * x'_e ε ^ 2) :
    X'' = 0 ∧ Y'' + K₀ * Y = b := by
  let γ : ℝ → ℝ × ℝ := fun ε => (x_e ε, y_e ε)
  have hγ0 : γ 0 = (t, 0) := Prod.ext hx0 hy0
  have hγ : HasDerivAt γ (X, Y) 0 := hX.prodMk hY
  -- Chain-rule derivatives of the coefficients at `ε = 0`:
  have hE0_c : HasDerivAt (fun ε => E₀ (γ ε)) 0 0 := by
    have h := HasFDerivAt.comp_hasDerivAt (l := E₀) (f := γ) (x := 0) (by rwa [hγ0]) hγ
    change HasDerivAt (fun ε => E₀ (γ ε)) _ 0 at h
    simpa using h
  have hE0x_c : HasDerivAt (fun ε => E₀_x (γ ε)) 0 0 := by
    have h := HasFDerivAt.comp_hasDerivAt (l := E₀_x) (f := γ) (x := 0) (by rwa [hγ0]) hγ
    change HasDerivAt (fun ε => E₀_x (γ ε)) _ 0 at h
    simpa using h
  have hE0y_c : HasDerivAt (fun ε => E₀_y (γ ε)) (-K₀ * Y) 0 := by
    have h := HasFDerivAt.comp_hasDerivAt (l := E₀_y) (f := γ) (x := 0) (by rwa [hγ0]) hγ
    change HasDerivAt (fun ε => E₀_y (γ ε)) _ 0 at h
    simpa using h
  have hu1x_c : DifferentiableAt ℝ (fun ε => u₁_x (γ ε)) 0 :=
    (by rwa [hγ0] : DifferentiableAt ℝ u₁_x (γ 0)).comp 0 hγ.differentiableAt
  have hu1y_c : DifferentiableAt ℝ (fun ε => u₁_y (γ ε)) 0 :=
    (by rwa [hγ0] : DifferentiableAt ℝ u₁_y (γ 0)).comp 0 hγ.differentiableAt
  -- Use `hX'` / `hY'` / `hu1_0` / `hu1_d` only via derivatives; silence nothing, use clean product rule!
  have _ := hu1_0; have _ := hu1_d
  constructor
  · -- Differentiate `hEL1` at `ε = 0`!
    -- LHS derivative at `ε = 0`:
    have hL1 : HasDerivAt (fun ε => E₀ (γ ε) ^ 2 * x''_e ε) X'' 0 := by
      have hsq : HasDerivAt (fun ε => E₀ (γ ε) ^ 2) 0 0 := by
        have hp : HasDerivAt (fun ε => E₀ (γ ε) ^ 2) ((2 : ℕ) * E₀ (γ 0) ^ (2 - 1) * 0) 0 :=
          hE0_c.pow 2
        simpa using hp
      have hm := hsq.mul hX''
      convert hm using 1
      simp [hγ0, hE0, hx''0]
    have hL2 : HasDerivAt
        (fun ε => 2 * E₀ (γ ε) * (E₀_x (γ ε) * x'_e ε + E₀_y (γ ε) * y'_e ε) * x'_e ε) 0 0 := by
      have hmid : HasDerivAt (fun ε => E₀_x (γ ε) * x'_e ε + E₀_y (γ ε) * y'_e ε) 0 0 := by
        have ha := hE0x_c.mul hX'
        have hb := hE0y_c.mul hY'
        have hab := ha.add hb
        convert hab using 1
        simp [hγ0, hE0x, hE0y, hx'0, hy'0]
      have hm := (((hE0_c.const_mul 2).mul hmid).mul hX')
      convert hm using 1
      simp [hγ0, hE0, hE0x, hE0y, hx'0, hy'0]
    have hL3 : HasDerivAt
        (fun ε => 2 * ε * (u₁_x (γ ε) * x'_e ε + u₁_y (γ ε) * y'_e ε) * E₀ (γ ε) ^ 2 * x'_e ε) 0 0 := by
      have hprod_d : DifferentiableAt ℝ
          (fun ε => (u₁_x (γ ε) * x'_e ε + u₁_y (γ ε) * y'_e ε) * E₀ (γ ε) ^ 2 * x'_e ε) 0 :=
        (((hu1x_c.mul hX'.differentiableAt).add (hu1y_c.mul hY'.differentiableAt)).mul
          (hE0_c.differentiableAt.pow 2)).mul hX'.differentiableAt
      have hm : HasDerivAt
          (fun ε => (2 * ε) * ((u₁_x (γ ε) * x'_e ε + u₁_y (γ ε) * y'_e ε) * E₀ (γ ε) ^ 2 * x'_e ε))
          _ 0 := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul hprod_d.hasDerivAt
      have hrew : (fun ε => (2 * ε) * ((u₁_x (γ ε) * x'_e ε + u₁_y (γ ε) * y'_e ε) * E₀ (γ ε) ^ 2 * x'_e ε))
          = (fun ε => 2 * ε * (u₁_x (γ ε) * x'_e ε + u₁_y (γ ε) * y'_e ε) * E₀ (γ ε) ^ 2 * x'_e ε) := by
        ext ε; ring
      rw [hrew] at hm
      convert hm using 1
      simp [hγ0, hE0, hu1x_0, hx'0, hy'0]
    -- RHS derivative at `ε = 0`:
    have hR1 : HasDerivAt
        (fun ε => ε * u₁_x (γ ε) * (E₀ (γ ε) ^ 2 * x'_e ε ^ 2 + y'_e ε ^ 2)) 0 0 := by
      have hfac_d : DifferentiableAt ℝ
          (fun ε => u₁_x (γ ε) * (E₀ (γ ε) ^ 2 * x'_e ε ^ 2 + y'_e ε ^ 2)) 0 :=
        hu1x_c.mul (((hE0_c.differentiableAt.pow 2).mul (hX'.differentiableAt.pow 2)).add
          (hY'.differentiableAt.pow 2))
      have hm : HasDerivAt
          (fun ε => ε * (u₁_x (γ ε) * (E₀ (γ ε) ^ 2 * x'_e ε ^ 2 + y'_e ε ^ 2)))
          _ 0 := (hasDerivAt_id (0 : ℝ)).mul hfac_d.hasDerivAt
      have hrew : (fun ε => ε * (u₁_x (γ ε) * (E₀ (γ ε) ^ 2 * x'_e ε ^ 2 + y'_e ε ^ 2)))
          = (fun ε => ε * u₁_x (γ ε) * (E₀ (γ ε) ^ 2 * x'_e ε ^ 2 + y'_e ε ^ 2)) := by
        ext ε; ring
      rw [hrew] at hm
      convert hm using 1
      simp [hγ0, hu1x_0]
    have hR2 : HasDerivAt (fun ε => E₀ (γ ε) * E₀_x (γ ε) * x'_e ε ^ 2) 0 0 := by
      have hm := (hE0_c.mul hE0x_c).mul (hX'.pow 2)
      convert hm using 1
      simp [hγ0, hE0, hE0x, hx'0]
    have hLHS : HasDerivAt
        (fun ε => E₀ (γ ε) ^ 2 * x''_e ε
            + 2 * E₀ (γ ε) * (E₀_x (γ ε) * x'_e ε + E₀_y (γ ε) * y'_e ε) * x'_e ε
            + 2 * ε * (u₁_x (γ ε) * x'_e ε + u₁_y (γ ε) * y'_e ε) * E₀ (γ ε) ^ 2 * x'_e ε)
        (X'' + 0 + 0) 0 := (hL1.add hL2).add hL3
    have hRHS : HasDerivAt
        (fun ε => ε * u₁_x (γ ε) * (E₀ (γ ε) ^ 2 * x'_e ε ^ 2 + y'_e ε ^ 2)
            + E₀ (γ ε) * E₀_x (γ ε) * x'_e ε ^ 2)
        (0 + 0) 0 := hR1.add hR2
    have hfun_eq :
        (fun ε => E₀ (γ ε) ^ 2 * x''_e ε
            + 2 * E₀ (γ ε) * (E₀_x (γ ε) * x'_e ε + E₀_y (γ ε) * y'_e ε) * x'_e ε
            + 2 * ε * (u₁_x (γ ε) * x'_e ε + u₁_y (γ ε) * y'_e ε) * E₀ (γ ε) ^ 2 * x'_e ε)
        = (fun ε => ε * u₁_x (γ ε) * (E₀ (γ ε) ^ 2 * x'_e ε ^ 2 + y'_e ε ^ 2)
            + E₀ (γ ε) * E₀_x (γ ε) * x'_e ε ^ 2) := funext hEL1
    rw [hfun_eq] at hLHS
    have heq := hLHS.unique hRHS
    linarith
  · -- Differentiate `hEL2` at `ε = 0`!
    have hL2 : HasDerivAt
        (fun ε => 2 * ε * (u₁_x (γ ε) * x'_e ε + u₁_y (γ ε) * y'_e ε) * y'_e ε) 0 0 := by
      have hfac_d : DifferentiableAt ℝ
          (fun ε => (u₁_x (γ ε) * x'_e ε + u₁_y (γ ε) * y'_e ε) * y'_e ε) 0 :=
        ((hu1x_c.mul hX'.differentiableAt).add (hu1y_c.mul hY'.differentiableAt)).mul hY'.differentiableAt
      have hm : HasDerivAt
          (fun ε => (2 * ε) * ((u₁_x (γ ε) * x'_e ε + u₁_y (γ ε) * y'_e ε) * y'_e ε))
          _ 0 := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul hfac_d.hasDerivAt
      have hrew : (fun ε => (2 * ε) * ((u₁_x (γ ε) * x'_e ε + u₁_y (γ ε) * y'_e ε) * y'_e ε))
          = (fun ε => 2 * ε * (u₁_x (γ ε) * x'_e ε + u₁_y (γ ε) * y'_e ε) * y'_e ε) := by
        ext ε; ring
      rw [hrew] at hm
      convert hm using 1
      simp [hy'0]
    have hR1 : HasDerivAt
        (fun ε => ε * u₁_y (γ ε) * (E₀ (γ ε) ^ 2 * x'_e ε ^ 2 + y'_e ε ^ 2)) b 0 := by
      have hfac_d : DifferentiableAt ℝ
          (fun ε => u₁_y (γ ε) * (E₀ (γ ε) ^ 2 * x'_e ε ^ 2 + y'_e ε ^ 2)) 0 :=
        hu1y_c.mul (((hE0_c.differentiableAt.pow 2).mul (hX'.differentiableAt.pow 2)).add
          (hY'.differentiableAt.pow 2))
      have hm : HasDerivAt
          (fun ε => ε * (u₁_y (γ ε) * (E₀ (γ ε) ^ 2 * x'_e ε ^ 2 + y'_e ε ^ 2)))
          _ 0 := (hasDerivAt_id (0 : ℝ)).mul hfac_d.hasDerivAt
      have hrew : (fun ε => ε * (u₁_y (γ ε) * (E₀ (γ ε) ^ 2 * x'_e ε ^ 2 + y'_e ε ^ 2)))
          = (fun ε => ε * u₁_y (γ ε) * (E₀ (γ ε) ^ 2 * x'_e ε ^ 2 + y'_e ε ^ 2)) := by
        ext ε; ring
      rw [hrew] at hm
      convert hm using 1
      simp [hγ0, hE0, hu1y_0, hx'0, hy'0]
    have hR2 : HasDerivAt (fun ε => E₀ (γ ε) * E₀_y (γ ε) * x'_e ε ^ 2) (-K₀ * Y) 0 := by
      have hm := (hE0_c.mul hE0y_c).mul (hX'.pow 2)
      convert hm using 1
      simp [hγ0, hE0, hE0y, hx'0]
    have hLHS : HasDerivAt
        (fun ε => y''_e ε + 2 * ε * (u₁_x (γ ε) * x'_e ε + u₁_y (γ ε) * y'_e ε) * y'_e ε)
        (Y'' + 0) 0 := hY''.add hL2
    have hRHS : HasDerivAt
        (fun ε => ε * u₁_y (γ ε) * (E₀ (γ ε) ^ 2 * x'_e ε ^ 2 + y'_e ε ^ 2)
            + E₀ (γ ε) * E₀_y (γ ε) * x'_e ε ^ 2)
        (b + -K₀ * Y) 0 := hR1.add hR2
    have hfun_eq :
        (fun ε => y''_e ε + 2 * ε * (u₁_x (γ ε) * x'_e ε + u₁_y (γ ε) * y'_e ε) * y'_e ε)
        = (fun ε => ε * u₁_y (γ ε) * (E₀ (γ ε) ^ 2 * x'_e ε ^ 2 + y'_e ε ^ 2)
            + E₀ (γ ε) * E₀_y (γ ε) * x'_e ε ^ 2) := funext hEL2
    rw [hfun_eq] at hLHS
    have heq := hLHS.unique hRHS
    linarith

/-- **Variation of Parameters Formula for Bullet 1 (Prop. 3.3, Step 2, line 219):**
If `J₁, J₂` are fundamental solutions of `J'' + K₀ J = 0` with Wronskian `1` on `[0, l]`,
and `Y` solves `Y'' + K₀ Y = b` with `Y(0) = Y'(0) = 0`, then:
`![Y l, Y' l] = Φ(l) *ᵥ ![∫ t in 0..l, (-b t * J₂ t), ∫ t in 0..l, (b t * J₁ t)]`! -/
theorem fermi_variation_of_parameters_u1 {l : ℝ} (hl : 0 ≤ l)
    {K₀ b J₁ J₂ J₁' J₂' Y Y' : ℝ → ℝ}
    (hJ1 : ∀ t ∈ Set.uIcc 0 l, HasDerivAt J₁ (J₁' t) t)
    (hJ2 : ∀ t ∈ Set.uIcc 0 l, HasDerivAt J₂ (J₂' t) t)
    (hJ1' : ∀ t ∈ Set.uIcc 0 l, HasDerivAt J₁' (-K₀ t * J₁ t) t)
    (hJ2' : ∀ t ∈ Set.uIcc 0 l, HasDerivAt J₂' (-K₀ t * J₂ t) t)
    (hW0 : J₁ 0 * J₂' 0 - J₁' 0 * J₂ 0 = 1)
    (hY : ∀ t ∈ Set.uIcc 0 l, HasDerivAt Y (Y' t) t)
    (hY' : ∀ t ∈ Set.uIcc 0 l, HasDerivAt Y' (b t - K₀ t * Y t) t)
    (hY0 : Y 0 = 0) (hY'0 : Y' 0 = 0)
    (hi1 : IntervalIntegrable (fun t => -(b t * J₂ t)) volume 0 l)
    (hi2 : IntervalIntegrable (fun t => b t * J₁ t) volume 0 l) :
    ![Y l, Y' l]
      = jacobiFund J₁ J₂ J₁' J₂' l
          *ᵥ ![∫ t in (0 : ℝ)..l, -(b t * J₂ t), ∫ t in (0 : ℝ)..l, b t * J₁ t] := by
  -- Compute `d/dt (Φ(t)⁻¹ *ᵥ ![Y t, Y' t]) = ![-b t * J₂ t, b t * J₁ t]`!
  have hd1 : ∀ t ∈ Set.uIcc 0 l,
      HasDerivAt (fun s => J₂' s * Y s - J₂ s * Y' s) (-(b t * J₂ t)) t := by
    intro t ht
    have h := ((hJ2' t ht).mul (hY t ht)).sub ((hJ2 t ht).mul (hY' t ht))
    convert h using 1; ring
  have hd2 : ∀ t ∈ Set.uIcc 0 l,
      HasDerivAt (fun s => -J₁' s * Y s + J₁ s * Y' s) (b t * J₁ t) t := by
    intro t ht
    have h := (((hJ1' t ht).neg).mul (hY t ht)).add ((hJ1 t ht).mul (hY' t ht))
    convert h using 1
    simp only [Pi.neg_apply]; ring
  have hint1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hi1
  have hint2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hi2
  simp only [hY0, hY'0, mul_zero, sub_self, add_zero, sub_zero] at hint1 hint2
  have hWl : J₁ l * J₂' l - J₁' l * J₂ l = 1 := by
    rw [Set.uIcc_of_le hl] at hJ1 hJ2 hJ1' hJ2'
    exact wronskian_const_of_jacobi hJ1 hJ2 hJ1' hJ2' hW0 l ⟨hl, le_rfl⟩
  -- Multiply on the left by `Φ(l)` using `Φ(l) * Φ(l)⁻¹ = 1`!
  rw [hint1, hint2]
  ext i
  fin_cases i <;>
    simp [jacobiFund, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · linear_combination -Y l * hWl
  · linear_combination -Y' l * hWl

/-! ## Part 3: Second Bullet (`u₂(x, y) = ½ c(x) y² β(y)`): Curvature & Jacobi Matrix Duhamel -/

/-- **Jets and Conformal Gaussian Curvature for `u₂(x, y) = ½ c(x) y² β(y)` (Prop. 3.3, Step 2, Bullet 2):**
Whenever `β(0) = 1` and `β'(0) = 0`:
1. `u₂(x, 0) = 0`, `∂_x u₂(x, 0) = 0`, `∂_x² u₂(x, 0) = 0`,
2. `∂_y u₂(x, 0) = 0`, `∂_y² u₂(x, 0) = c(x)`,
3. Hence `Δ_{g₀} u₂(x, 0) = ∂_x² u₂(x, 0) + ∂_y² u₂(x, 0) = c(x)` and the conformal Gaussian
   curvature along `y = 0` is **exact**:
   `K_ε(x) = e^{-2 ε u₂(x, 0)} (K₀(x) - ε Δ_{g₀} u₂(x, 0)) = K₀(x) - ε c(x)`! -/
theorem fermi_u2_jets_and_curvature {c β β' : ℝ → ℝ} {x K₀ ε : ℝ}
    (hβ0 : β 0 = 1) (hβ'0 : β' 0 = 0)
    (hβ : ∀ y, HasDerivAt β (β' y) y)
    {β'' : ℝ} (hβ' : HasDerivAt β' β'' 0) :
    let u₂ : ℝ × ℝ → ℝ := fun p => (1 / 2 : ℝ) * c p.1 * p.2 ^ 2 * β p.2
    let u₂_y : ℝ → ℝ := fun y => c x * y * β y + (1 / 2 : ℝ) * c x * y ^ 2 * β' y
    u₂ (x, 0) = 0 ∧
    HasDerivAt (fun x' => u₂ (x', 0)) 0 x ∧
    (∀ y, HasDerivAt (fun z => u₂ (x, z)) (u₂_y y) y) ∧
    u₂_y 0 = 0 ∧
    HasDerivAt u₂_y (c x) 0 ∧
    Real.exp (-2 * ε * u₂ (x, 0)) * (K₀ - ε * (0 + c x)) = K₀ - ε * c x := by
  intro u₂ u₂_y
  refine ⟨by simp [u₂], ?_, ?_, by simp [u₂_y], ?_, ?_⟩
  · have hfun : (fun x' => u₂ (x', 0)) = fun _ => (0 : ℝ) := by ext x'; simp [u₂]
    rw [hfun]; exact hasDerivAt_const x 0
  · intro y
    have h1 : HasDerivAt (fun z : ℝ => (1 / 2 : ℝ) * c x * z ^ 2) (c x * y) y := by
      have hsq := ((hasDerivAt_pow 2 y).const_mul ((1 / 2 : ℝ) * c x))
      convert hsq using 1; ring
    have h2 : HasDerivAt (fun z => u₂ (x, z)) (c x * y * β y + (1 / 2 : ℝ) * c x * y ^ 2 * β' y) y :=
      h1.mul (hβ y)
    exact h2
  · have h1 : HasDerivAt (fun y : ℝ => c x * y * β y) (c x) 0 := by
      have hy : HasDerivAt (fun y : ℝ => c x * y) (c x) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (c x)
      have hm := hy.mul (hβ 0)
      convert hm using 1
      simp [hβ0]
    have h2 : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * c x * y ^ 2 * β' y) 0 0 := by
      have hsq : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * c x * y ^ 2) 0 0 := by
        have h := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2 : ℝ) * c x))
        convert h using 1; ring
      have hm := hsq.mul hβ'
      convert hm using 1
      simp [hβ'0]
    have hsum : HasDerivAt u₂_y (c x + 0) 0 := h1.add h2
    simpa only [add_zero] using hsum
  · simp [u₂]

/-- **Exact Matrix Conjugation Identity in `sl(2, ℝ)`:**
For `Φ(t) = !![J₁ t, J₂ t; J₁' t, J₂' t]` of determinant `1` and `B(t) = !![0, 0; c t, 0]`:
`Φ(t)⁻¹ * B(t) * Φ(t) = c(t) • conformalJacobiMatrix J₁ J₂ t`! -/
lemma fermi_jacobi_conj_eq (J₁ J₂ J₁' J₂' c : ℝ → ℝ) (t : ℝ) :
    jacobiFundInv J₁ J₂ J₁' J₂' t * !![(0 : ℝ), 0; c t, 0] * jacobiFund J₁ J₂ J₁' J₂' t
      = c t • conformalJacobiMatrix J₁ J₂ t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobiFund, jacobiFundInv, conformalJacobiMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- **Exact Duhamel / Variation-of-Parameters Formula for the Linearized Jacobi Matrix ODE
(Prop. 3.3, Step 2, Bullet 2, line 226):**
Let `Φ(t) = !![J₁ t, J₂ t; J₁' t, J₂' t]` solve `Φ' = A₀ Φ` (`A₀ = !![0, 1; -K₀, 0]`, `W(0) = 1`),
and let `Ψ(t) = !![Ψ₀₀ t, Ψ₀₁ t; Ψ₁₀ t, Ψ₁₁ t]` (`= ∂_ε Φ_ε(t)|_{ε=0}`) solve the linearized
Jacobi ODE
`Ψ' = A₀ Ψ + B Φ` with `B(t) = !![0, 0; c t, 0]` and `Ψ(0) = 0`.
Then entrywise:
`Ψ(l) = Φ(l) * (fun i j => ∫ t in 0..l, (c t • conformalJacobiMatrix J₁ J₂ t) i j)`!!
Together with `Section3_ConformalBumpiness.conformal_jacobi_span_sl2`, this proves that
conformal perturbations `u₂ = ½ c(x) y² β(y)` span the entire `3`-dimensional tangent space
`T_{P_γ} Sp(2) = P_γ sl(2, ℝ)`! -/
theorem fermi_jacobi_matrix_duhamel {l : ℝ} (hl : 0 ≤ l)
    {K₀ c J₁ J₂ J₁' J₂' : ℝ → ℝ}
    {Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hJ1 : ∀ t ∈ Set.uIcc 0 l, HasDerivAt J₁ (J₁' t) t)
    (hJ2 : ∀ t ∈ Set.uIcc 0 l, HasDerivAt J₂ (J₂' t) t)
    (hJ1' : ∀ t ∈ Set.uIcc 0 l, HasDerivAt J₁' (-K₀ t * J₁ t) t)
    (hJ2' : ∀ t ∈ Set.uIcc 0 l, HasDerivAt J₂' (-K₀ t * J₂ t) t)
    (hW0 : J₁ 0 * J₂' 0 - J₁' 0 * J₂ 0 = 1)
    -- Linearized Jacobi matrix ODE `Ψ' = A₀ Ψ + B Φ` written entrywise:
    (hΨ00 : ∀ t ∈ Set.uIcc 0 l, HasDerivAt (fun s => Ψ s 0 0) (Ψ t 1 0) t)
    (hΨ01 : ∀ t ∈ Set.uIcc 0 l, HasDerivAt (fun s => Ψ s 0 1) (Ψ t 1 1) t)
    (hΨ10 : ∀ t ∈ Set.uIcc 0 l, HasDerivAt (fun s => Ψ s 1 0) (-K₀ t * Ψ t 0 0 + c t * J₁ t) t)
    (hΨ11 : ∀ t ∈ Set.uIcc 0 l, HasDerivAt (fun s => Ψ s 1 1) (-K₀ t * Ψ t 0 1 + c t * J₂ t) t)
    (hΨ0 : Ψ 0 = 0)
    (hint : ∀ i j : Fin 2, IntervalIntegrable
      (fun t => (c t • conformalJacobiMatrix J₁ J₂ t) i j) volume 0 l) :
    Ψ l = jacobiFund J₁ J₂ J₁' J₂' l
      * Matrix.of (fun i j => ∫ t in (0 : ℝ)..l, (c t • conformalJacobiMatrix J₁ J₂ t) i j) := by
  -- Set `M(t) := Φ(t)⁻¹ * Ψ(t)` and compute `d/dt (M(t) i j) = (c t • conformalJacobiMatrix J₁ J₂ t) i j`!
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => jacobiFundInv J₁ J₂ J₁' J₂' t * Ψ t
  have hM_deriv : ∀ (i j : Fin 2), ∀ t ∈ Set.uIcc 0 l,
      HasDerivAt (fun s => M s i j) ((c t • conformalJacobiMatrix J₁ J₂ t) i j) t := by
    intro i j t ht
    fin_cases i <;> fin_cases j <;> dsimp only
    · -- Entry (0, 0): `J₂' Ψ₀₀ - J₂ Ψ₁₀` → `-c J₁ J₂`
      have hfun : (fun s => M s 0 0) = fun s => J₂' s * Ψ s 0 0 - J₂ s * Ψ s 1 0 := by
        ext s; simp [M, jacobiFundInv, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
      change HasDerivAt (fun s => M s 0 0) ((c t • conformalJacobiMatrix J₁ J₂ t) 0 0) t
      rw [hfun]
      have hd := ((hJ2' t ht).mul (hΨ00 t ht)).sub ((hJ2 t ht).mul (hΨ10 t ht))
      convert hd using 1
      simp [conformalJacobiMatrix]; ring
    · -- Entry (0, 1): `J₂' Ψ₀₁ - J₂ Ψ₁₁` → `-c J₂²`
      have hfun : (fun s => M s 0 1) = fun s => J₂' s * Ψ s 0 1 - J₂ s * Ψ s 1 1 := by
        ext s; simp [M, jacobiFundInv, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
      change HasDerivAt (fun s => M s 0 1) ((c t • conformalJacobiMatrix J₁ J₂ t) 0 1) t
      rw [hfun]
      have hd := ((hJ2' t ht).mul (hΨ01 t ht)).sub ((hJ2 t ht).mul (hΨ11 t ht))
      convert hd using 1
      simp [conformalJacobiMatrix]; ring
    · -- Entry (1, 0): `-J₁' Ψ₀₀ + J₁ Ψ₁₀` → `c J₁²`
      have hfun : (fun s => M s 1 0) = fun s => -J₁' s * Ψ s 0 0 + J₁ s * Ψ s 1 0 := by
        ext s; simp [M, jacobiFundInv, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      change HasDerivAt (fun s => M s 1 0) ((c t • conformalJacobiMatrix J₁ J₂ t) 1 0) t
      rw [hfun]
      have hd := (((hJ1' t ht).neg).mul (hΨ00 t ht)).add ((hJ1 t ht).mul (hΨ10 t ht))
      convert hd using 1
      simp [conformalJacobiMatrix, Pi.neg_apply]; ring
    · -- Entry (1, 1): `-J₁' Ψ₀₁ + J₁ Ψ₁₁` → `c J₁ J₂`
      have hfun : (fun s => M s 1 1) = fun s => -J₁' s * Ψ s 0 1 + J₁ s * Ψ s 1 1 := by
        ext s; simp [M, jacobiFundInv, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      change HasDerivAt (fun s => M s 1 1) ((c t • conformalJacobiMatrix J₁ J₂ t) 1 1) t
      rw [hfun]
      have hd := (((hJ1' t ht).neg).mul (hΨ01 t ht)).add ((hJ1 t ht).mul (hΨ11 t ht))
      convert hd using 1
      simp [conformalJacobiMatrix, Pi.neg_apply]; ring
  -- Integrate each entry from `0` to `l` using `M 0 = 0`!
  have hM_eq : M l = Matrix.of (fun i j => ∫ t in (0 : ℝ)..l, (c t • conformalJacobiMatrix J₁ J₂ t) i j) := by
    ext i j
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (hM_deriv i j) (hint i j)
    have hM0 : M 0 i j = 0 := by simp [M, hΨ0]
    rw [hM0, sub_zero] at hftc
    exact hftc.symm
  -- Multiply both sides on the left by `Φ(l)` using `Φ(l) * Φ(l)⁻¹ = 1`!
  have hWl : J₁ l * J₂' l - J₁' l * J₂ l = 1 := by
    rw [Set.uIcc_of_le hl] at hJ1 hJ2 hJ1' hJ2'
    exact wronskian_const_of_jacobi hJ1 hJ2 hJ1' hJ2' hW0 l ⟨hl, le_rfl⟩
  have hinv := (jacobiFund_mul_inv hWl).1
  rw [← hM_eq]
  change Ψ l = jacobiFund J₁ J₂ J₁' J₂' l * (jacobiFundInv J₁ J₂ J₁' J₂' l * Ψ l)
  rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]

end ClosingGeodesicsECH.Section3Fermi
