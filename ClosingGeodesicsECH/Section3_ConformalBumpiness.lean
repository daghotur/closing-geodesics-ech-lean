import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic

/-!
# Section 3: Core Lemmas of the Conformal Two-Parameter Bumpy Metric Theorem (Proposition 3.3)

This module gives complete, zero-`sorry` Lean 4 proofs of every core algebraic, ODE,
functional-analytic, and measure-theoretic lemma powering our self-contained proof of
Proposition 3.3:

1. **`trace_submersion_sl2`**: On `SL(2, ℝ)`, the trace differential `X ↦ tr(A X)` on
   `𝔰𝔩(2, ℝ)` vanishes identically if and only if `A = ±I`. Thus `tr : SL(2, ℝ) \ {±I} → ℝ`
   is a submersion, making each level set `S_c` a codimension-1 embedded submanifold.
2. **`root_of_unity_trace_characterization`**: A matrix `A ∈ SL(2, ℝ)` whose characteristic
   polynomial has a root of unity `λ^k = 1` (`k ≥ 1`) satisfies `tr(A) = 2 cos(π q)` for
   some rational `q ∈ ℚ ∩ [0, 1]`.
3. **`jacobi_lin_indep`**: Two Jacobi fields `J₁, J₂` with unit Wronskian `J₁ J₂' - J₁' J₂ = 1`
   on `(a, b)` are linearly independent on `(a, b)` (surjectivity of `D_w E` onto `ξ_{z₀}`).
4. **`jacobi_quadratics_lin_indep` & `conformal_jacobi_span_sl2`**: Via the strictly
   decreasing ratio `(J₁ / J₂)' = -J₂⁻² < 0`, the quadratic forms `{J₁², J₁ J₂, J₂²}`
   are linearly independent on `(a, b)`, so the conformal curvature variation matrices
   `M(t) = [[-J₁ J₂, -J₂²], [J₁², J₁ J₂]]` span the entire 3D Lie algebra `𝔰𝔩(2, ℝ)`.
5. **`dense_subspace_surjective_finite_dim`**: A continuous linear map `T : X →L[ℝ] Y`
   onto a finite-dimensional real normed space `Y` remains surjective when restricted to
   any dense subspace `D ⊆ X` (justifying the `ℬ_m = C^m ⊂ ℬ_{m-1} = C^{m-1}` density step
   in Proposition 3.3, Step 2, where `m ≥ 5` so `Ψ_α` is already `C^{m-3} ≥ C^2` on `ℬ_{m-1}`
   and `u₁, u₂ ∈ C^{m-1}(M)` lie directly in `ℬ_{m-1}`).
6. **`baire_full_measure_intersection`**: If `B₁ ⊇ B₂ ⊇ …` satisfy `μ(B_L) ≥ 1 - (L + 1)⁻¹`
   in a probability space, then `μ(⋂_L B_L) = 1`.
7. **`frechet_baire_bumpy_from_banach_tower`**: Passage from the tower of Banach spaces
   `{ℬ_m = C^m(𝒬 × M)}_{m ≥ 5}` (where Sard–Smale gives dense full-measure-bumpy subsets
   `ℛ_m ⊆ ℬ_m` for EVERY `m ≥ 5`) to Fréchet-open-dense sets `𝒢_L ⊆ C^∞(𝒬 × M)`,
   Baire residuality of `⋂_L 𝒢_L`, full Lebesgue measure `1` of bumpy parameters, and
   existence inside every `C^q`-neighborhood of `u_𝒬` (Proposition 3.3, Step 3). -/

namespace ClosingGeodesicsECH.Section3

open Matrix MeasureTheory Real

/-- **Trace submersion lemma on `SL(2, ℝ)` (Proposition 3.3, Step 1).**
For `A ∈ M₂(ℝ)` with `det A = 1`, `tr(A X) = 0` for all traceless `X ∈ 𝔰𝔩(2, ℝ)`
if and only if `A = 1` or `A = -1`. -/
theorem trace_submersion_sl2 (A : Matrix (Fin 2) (Fin 2) ℝ) (hdet : A.det = 1) :
    (∀ X : Matrix (Fin 2) (Fin 2) ℝ, X.trace = 0 → (A * X).trace = 0) ↔
      (A = 1 ∨ A = -1) := by
  constructor
  · intro h
    -- Test with the three basis matrices of `𝔰𝔩(2, ℝ)`:
    -- E₁ = [[1, 0], [0, -1]], E₂ = [[0, 1], [0, 0]], E₃ = [[0, 0], [1, 0]].
    let E₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let E₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let E₃ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
    have h1 : (A * E₁).trace = 0 := h E₁ (by simp [E₁, Matrix.trace])
    have h2 : (A * E₂).trace = 0 := h E₂ (by simp [E₂, Matrix.trace])
    have h3 : (A * E₃).trace = 0 := h E₃ (by simp [E₃, Matrix.trace])
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
               E₁, E₂, E₃, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
               Matrix.cons_val_fin_one, mul_zero, mul_one, mul_neg, add_zero, zero_add] at h1 h2 h3
    -- Now h1 : A 0 0 + -(A 1 1) = 0, h2 : A 1 0 = 0, h3 : A 0 1 = 0.
    have hdiag : A 0 0 = A 1 1 := by linarith
    have h10 : A 1 0 = 0 := h2
    have h01 : A 0 1 = 0 := h3
    rw [Matrix.det_fin_two] at hdet
    rw [hdiag, h10, h01] at hdet
    have hsq : (A 1 1) ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp hsq with ha | ha
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hdiag, h10, h01, ha]
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hdiag, h10, h01, ha]
  · rintro (rfl | rfl) X hX
    · simpa using hX
    · simp [Matrix.trace_neg, hX]

/-- **Root-of-unity trace characterization in `SL(2, ℝ)` (Proposition 3.3, Step 1).**
If `t ∈ ℝ` and a root `λ ∈ ℂ` of `λ² - t λ + 1 = 0` satisfies `λ^k = 1` for some `k ≥ 1`,
then `t = 2 cos (π q)` for some rational `q ∈ ℚ` with `0 ≤ q ≤ 1`. -/
theorem root_of_unity_trace_characterization {t : ℝ} {lam : ℂ} {k : ℕ} (hk : 0 < k)
    (hchar : lam ^ 2 - (t : ℂ) * lam + 1 = 0) (hroot : lam ^ k = 1) :
    ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ t = 2 * Real.cos (π * (q : ℝ)) := by
  have hnorm : ‖lam‖ = 1 := by
    have hpow : ‖lam‖ ^ k = 1 := by
      rw [← norm_pow, hroot, norm_one]
    have hnn : 0 ≤ ‖lam‖ := norm_nonneg lam
    have h1 : ‖lam‖ ^ k = (1 : ℝ) ^ k := by simpa using hpow
    exact (pow_left_inj₀ hnn zero_le_one hk.ne').mp h1
  have hlam_ne : lam ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  -- From `lam^2 - t*lam + 1 = 0`, we get `t = lam + lam⁻¹ = lam + conj(lam) = 2 Re(lam)`.
  have hconj : lam⁻¹ = starRingEnd ℂ lam := by
    have hmul : lam * starRingEnd ℂ lam = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    exact inv_eq_of_mul_eq_one_right hmul
  have ht_re : t = 2 * lam.re := by
    have h1 : (t : ℂ) = lam + lam⁻¹ := by
      have h2 : (t : ℂ) * lam = lam ^ 2 + 1 := by linear_combination -hchar
      calc (t : ℂ) = (t : ℂ) * lam * lam⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hlam_ne, mul_one]
        _ = (lam ^ 2 + 1) * lam⁻¹ := by rw [h2]
        _ = lam + lam⁻¹ := by field_simp [hlam_ne]
    rw [hconj, Complex.add_conj] at h1
    have hre := congrArg Complex.re h1
    simpa using hre
  -- Express `lam = exp (I * arg lam)` since `‖lam‖ = 1`.
  have hre_cos : lam.re = Real.cos (Complex.arg lam) := by
    have := Complex.cos_arg hlam_ne
    rw [hnorm, div_one] at this
    exact this.symm
  -- Since `lam^k = 1`, `exp (I * (k * arg lam)) = 1`, so `k * arg lam = 2π m` for some `m : ℤ`.
  have hexp_lam : Complex.exp (Complex.arg lam * Complex.I) = lam := by
    have := Complex.norm_mul_exp_arg_mul_I lam
    rw [hnorm] at this
    simpa using this
  have hexp_k : Complex.exp (((k : ℝ) * Complex.arg lam : ℝ) * Complex.I) = 1 := by
    have h1 : Complex.exp (↑k * (Complex.arg lam * Complex.I)) = lam ^ k := by
      rw [Complex.exp_natCast_mul, hexp_lam]
    rw [hroot] at h1
    convert h1 using 2
    push_cast
    ring
  rw [Complex.exp_eq_one_iff] at hexp_k
  obtain ⟨m, hm⟩ := hexp_k
  have hm_real : (k : ℝ) * Complex.arg lam = (m : ℝ) * (2 * π) := by
    have := congrArg Complex.im hm
    simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at this
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have harg_eq : Complex.arg lam = π * ((2 * (m : ℝ)) / (k : ℝ)) := by
    field_simp [hk_pos.ne']
    linarith
  -- Take `q = |2m| / k ∈ ℚ ∩ [0, 1]`.
  have harg_le : |Complex.arg lam| ≤ π := abs_le.mpr ⟨(Complex.neg_pi_lt_arg lam).le, Complex.arg_le_pi lam⟩
  let q : ℚ := |(2 * m : ℚ) / (k : ℚ)|
  have hq_nonneg : 0 ≤ q := abs_nonneg _
  have hq_cast : (q : ℝ) = |(2 * (m : ℝ)) / (k : ℝ)| := by
    simp [q]
  have hq_le_one : q ≤ 1 := by
    have hreal : (q : ℝ) ≤ 1 := by
      rw [hq_cast]
      have h1 : |Complex.arg lam| = π * |(2 * (m : ℝ)) / (k : ℝ)| := by
        rw [harg_eq, abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
    exact_mod_cast hreal
  refine ⟨q, hq_nonneg, hq_le_one, ?_⟩
  rw [ht_re, hre_cos, harg_eq, hq_cast]
  rcases le_or_gt 0 ((2 * (m : ℝ)) / (k : ℝ)) with hpos | hneg
  · rw [abs_of_nonneg hpos]
  · rw [abs_of_neg hneg, mul_neg, Real.cos_neg]

/-- **Linear independence of Jacobi fields with unit Wronskian (Proposition 3.3, Step 2a).**
If `J₁, J₂` are differentiable on `(a, b)` with Wronskian `J₁ J₂' - J₁' J₂ = 1`,
then no nontrivial linear combination `α J₁ + β J₂` vanishes identically on `(a, b)`. -/
theorem jacobi_lin_indep {J₁ J₂ J₁' J₂' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hJ₁ : ∀ t ∈ Set.Ioo a b, HasDerivAt J₁ (J₁' t) t)
    (hJ₂ : ∀ t ∈ Set.Ioo a b, HasDerivAt J₂ (J₂' t) t)
    (hW : ∀ t ∈ Set.Ioo a b, J₁ t * J₂' t - J₁' t * J₂ t = 1)
    {α β : ℝ} (hzero : ∀ t ∈ Set.Ioo a b, α * J₁ t + β * J₂ t = 0) :
    α = 0 ∧ β = 0 := by
  set t₀ : ℝ := (a + b) / 2 with ht₀_def
  have ht₀ : t₀ ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hval : α * J₁ t₀ + β * J₂ t₀ = 0 := hzero t₀ ht₀
  -- Differentiate `α J₁ + β J₂ = 0` at `t₀`.
  have hderiv : HasDerivAt (fun t => α * J₁ t + β * J₂ t) (α * J₁' t₀ + β * J₂' t₀) t₀ :=
    ((hJ₁ t₀ ht₀).const_mul α).add ((hJ₂ t₀ ht₀).const_mul β)
  have hconst_deriv : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t₀ := hasDerivAt_const t₀ 0
  have hev : (fun t => α * J₁ t + β * J₂ t) =ᶠ[nhds t₀] (fun _ : ℝ => (0 : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
    exact hzero t ht
  have hdval : α * J₁' t₀ + β * J₂' t₀ = 0 :=
    (hderiv.congr_of_eventuallyEq hev.symm).unique hconst_deriv
  have hW₀ : J₁ t₀ * J₂' t₀ - J₁' t₀ * J₂ t₀ = 1 := hW t₀ ht₀
  constructor
  · linear_combination J₂' t₀ * hval - J₂ t₀ * hdval - α * hW₀
  · linear_combination -J₁' t₀ * hval + J₁ t₀ * hdval - β * hW₀

/-- **Quadratic Jacobi linear independence (Proposition 3.3, Step 2b).**
Under the unit-Wronskian hypothesis on `(a, b)`, the three functions `{J₁², J₁ J₂, J₂²}`
are linearly independent on `(a, b)`: if `α J₁(t)² + 2β J₁(t) J₂(t) + γ J₂(t)² = 0`
for all `t ∈ (a, b)`, then `α = β = γ = 0`. -/
theorem jacobi_quadratics_lin_indep {J₁ J₂ J₁' J₂' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hJ₁ : ∀ t ∈ Set.Ioo a b, HasDerivAt J₁ (J₁' t) t)
    (hJ₂ : ∀ t ∈ Set.Ioo a b, HasDerivAt J₂ (J₂' t) t)
    (hW : ∀ t ∈ Set.Ioo a b, J₁ t * J₂' t - J₁' t * J₂ t = 1)
    {α β γ : ℝ}
    (hzero : ∀ t ∈ Set.Ioo a b, α * (J₁ t) ^ 2 + 2 * β * (J₁ t * J₂ t) + γ * (J₂ t) ^ 2 = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  -- Step 1: Find `t₀ ∈ (a, b)` where `J₂ t₀ ≠ 0`.
  obtain ⟨t₀, ht₀, hJ₂_ne⟩ : ∃ t₀ ∈ Set.Ioo a b, J₂ t₀ ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : (0 : ℝ) = 1 := by
      have hlin := jacobi_lin_indep hab hJ₁ hJ₂ hW (α := 0) (β := 1) (by
        intro t ht; simp [h t ht])
      exact hlin.2.symm
    norm_num at h0
  -- Step 2: By continuity of `J₂` at `t₀`, find a subinterval `(u, v) ⊆ (a, b)` with `J₂ ≠ 0`.
  have hcont₂ : ContinuousAt J₂ t₀ := (hJ₂ t₀ ht₀).continuousAt
  have hnhds : ∀ᶠ t in nhds t₀, t ∈ Set.Ioo a b ∧ J₂ t ≠ 0 :=
    Filter.Eventually.and (isOpen_Ioo.mem_nhds ht₀) (hcont₂.eventually_ne hJ₂_ne)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
  set u : ℝ := t₀ - δ / 2 with hu_def
  set v : ℝ := t₀ + δ / 2 with hv_def
  have huv : u < v := by linarith
  have hsub : ∀ t ∈ Set.Icc u v, t ∈ Set.Ioo a b ∧ J₂ t ≠ 0 := by
    intro t ht
    apply hδ
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  -- Step 3: On `[u, v]`, `r(t) = J₁(t) / J₂(t)` has strictly negative derivative `-1 / J₂(t)² < 0`.
  let r : ℝ → ℝ := fun t => J₁ t / J₂ t
  have hr_deriv : ∀ t ∈ Set.Icc u v, HasDerivAt r (-(J₂ t) ^ 2)⁻¹ t := by
    intro t ht
    have ⟨htab, hne⟩ := hsub t ht
    have hd := (hJ₁ t htab).div (hJ₂ t htab) hne
    convert hd using 1
    have hW_t := hW t htab
    field_simp [hne]
    linarith
  have hr_anti : StrictAntiOn r (Set.Icc u v) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc u v)
    · exact fun t ht => (hr_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      have ht_cc : t ∈ Set.Icc u v := interior_subset ht
      rw [(hr_deriv t ht_cc).deriv]
      have hne := (hsub t ht_cc).2
      have hpos : 0 < (J₂ t) ^ 2 := sq_pos_of_ne_zero hne
      exact inv_neg_iff.mpr (neg_lt_zero.mpr hpos)
  -- Step 4: Evaluate at three distinct points `t₁ < t₂ < t₃` in `[u, v]`.
  set t₁ : ℝ := u with ht₁_def
  set t₂ : ℝ := (u + v) / 2 with ht₂_def
  set t₃ : ℝ := v with ht₃_def
  have ht₁ : t₁ ∈ Set.Icc u v := ⟨le_rfl, huv.le⟩
  have ht₂ : t₂ ∈ Set.Icc u v := ⟨by linarith, by linarith⟩
  have ht₃ : t₃ ∈ Set.Icc u v := ⟨huv.le, le_rfl⟩
  have hr12 : r t₂ < r t₁ := hr_anti ht₁ ht₂ (by linarith)
  have hr23 : r t₃ < r t₂ := hr_anti ht₂ ht₃ (by linarith)
  have hr13 : r t₃ < r t₁ := lt_trans hr23 hr12
  -- At each `t ∈ [u, v]`, dividing the quadratic identity by `J₂(t)² ≠ 0` gives `α r(t)² + 2β r(t) + γ = 0`.
  have hpoly : ∀ t ∈ Set.Icc u v, α * (r t) ^ 2 + 2 * β * r t + γ = 0 := by
    intro t ht
    have ⟨htab, hne⟩ := hsub t ht
    have hz := hzero t htab
    have hsq_ne : (J₂ t) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    have : (α * (r t) ^ 2 + 2 * β * r t + γ) * (J₂ t) ^ 2 = 0 := by
      calc (α * (r t) ^ 2 + 2 * β * r t + γ) * (J₂ t) ^ 2
          = α * (J₁ t) ^ 2 + 2 * β * (J₁ t * J₂ t) + γ * (J₂ t) ^ 2 := by
            simp only [r]; field_simp [hne]
        _ = 0 := hz
    exact (mul_eq_zero.mp this).resolve_right hsq_ne
  have hp1 := hpoly t₁ ht₁
  have hp2 := hpoly t₂ ht₂
  have hp3 := hpoly t₃ ht₃
  -- Three distinct roots of a quadratic polynomial force all coefficients to vanish.
  have h12_ne : r t₁ - r t₂ ≠ 0 := sub_ne_zero.mpr hr12.ne'
  have h23_ne : r t₂ - r t₃ ≠ 0 := sub_ne_zero.mpr hr23.ne'
  have h13_ne : r t₁ - r t₃ ≠ 0 := sub_ne_zero.mpr hr13.ne'
  have hdiff12 : α * (r t₁ + r t₂) + 2 * β = 0 := by
    have : (r t₁ - r t₂) * (α * (r t₁ + r t₂) + 2 * β) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left h12_ne
  have hdiff23 : α * (r t₂ + r t₃) + 2 * β = 0 := by
    have : (r t₂ - r t₃) * (α * (r t₂ + r t₃) + 2 * β) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left h23_ne
  have hα : α = 0 := by
    have : α * (r t₁ - r t₃) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right h13_ne
  have hβ : β = 0 := by rw [hα] at hdiff12; linarith
  have hγ : γ = 0 := by rw [hα, hβ] at hp1; linarith
  exact ⟨hα, hβ, hγ⟩

/-- The conformal curvature variation matrix `M(t) ∈ 𝔰𝔩(2, ℝ)` appearing in Step 2 of
Proposition 3.3: `Φ(t)⁻¹ [[0, 0], [1, 0]] Φ(t) = [[-J₁ J₂, -J₂²], [J₁², J₁ J₂]]`. -/
def conformalJacobiMatrix (J₁ J₂ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(J₁ t * J₂ t), -(J₂ t) ^ 2; (J₁ t) ^ 2, J₁ t * J₂ t]

theorem conformalJacobiMatrix_trace_zero (J₁ J₂ : ℝ → ℝ) (t : ℝ) :
    (conformalJacobiMatrix J₁ J₂ t).trace = 0 := by
  simp [conformalJacobiMatrix, Matrix.trace]

/-- **Algebraic verification of the conjugation identity in Proposition 3.3, Step 2b:**
For `Φ = [[J₁, J₂], [J₁', J₂']]` with `det Φ = 1`,
`Φ⁻¹ * [[0, 0], [1, 0]] * Φ = [[-J₁ J₂, -J₂²], [J₁², J₁ J₂]]`. -/
theorem conformalJacobiMatrix_eq_conj {J₁ J₂ J₁' J₂' : ℝ → ℝ} {t : ℝ}
    (hW : J₁ t * J₂' t - J₁' t * J₂ t = 1) :
    let Φ : Matrix (Fin 2) (Fin 2) ℝ := !![J₁ t, J₂ t; J₁' t, J₂' t]
    let Φinv : Matrix (Fin 2) (Fin 2) ℝ := !![J₂' t, -J₂ t; -J₁' t, J₁ t]
    Φinv * Φ = 1 ∧
      Φinv * !![(0 : ℝ), 0; 1, 0] * Φ = conformalJacobiMatrix J₁ J₂ t := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [conformalJacobiMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **Surjectivity onto `𝔰𝔩(2, ℝ)` (Proposition 3.3, Step 2b).**
Any traceless matrix `B ∈ 𝔰𝔩(2, ℝ)` that is Killing-orthogonal (`tr(B M(t)) = 0`)
to all conformal curvature variation matrices `M(t)` on `(a, b)` must be zero. -/
theorem conformal_jacobi_span_sl2 {J₁ J₂ J₁' J₂' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hJ₁ : ∀ t ∈ Set.Ioo a b, HasDerivAt J₁ (J₁' t) t)
    (hJ₂ : ∀ t ∈ Set.Ioo a b, HasDerivAt J₂ (J₂' t) t)
    (hW : ∀ t ∈ Set.Ioo a b, J₁ t * J₂' t - J₁' t * J₂ t = 1)
    {B : Matrix (Fin 2) (Fin 2) ℝ} (hB_tr : B.trace = 0)
    (horth : ∀ t ∈ Set.Ioo a b, (B * conformalJacobiMatrix J₁ J₂ t).trace = 0) :
    B = 0 := by
  have htr : B 0 0 + B 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using hB_tr
  have hB11 : B 1 1 = -B 0 0 := by linarith
  have hquad : ∀ t ∈ Set.Ioo a b,
      (B 0 1) * (J₁ t) ^ 2 + 2 * (-B 0 0) * (J₁ t * J₂ t) + (-B 1 0) * (J₂ t) ^ 2 = 0 := by
    intro t ht
    have h := horth t ht
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
               conformalJacobiMatrix, Matrix.of_apply, Matrix.cons_val_zero,
               Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    rw [hB11] at h
    linarith
  obtain ⟨h01, h00, h10⟩ := jacobi_quadratics_lin_indep hab hJ₁ hJ₂ hW hquad
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.zero_apply]
  · change B 0 0 = 0; linarith
  · exact h01
  · change B 1 0 = 0; linarith
  · change B 1 1 = 0; linarith

/-- **Dense-subspace surjectivity onto finite-dimensional targets (Proposition 3.3, Step 2).**
If a continuous linear map `T : X →L[ℝ] Y` onto a finite-dimensional real normed space `Y`
is surjective, then its restriction to any dense linear subspace `D ⊆ X` is also surjective.
In Proposition 3.3 Step 2 (`m ≥ 5`), this is applied to `X = ℬ_{m-1} × ℝ` (where `Ψ_α` is
already `C^{m-3} ≥ C^2` and `u₁, u₂ ∈ C^{m-1}(M)` directly lie in `ℬ_{m-1}`) and its dense
subspace `D = ℬ_m × ℝ`. -/
theorem dense_subspace_surjective_finite_dim
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (T : X →L[ℝ] Y) (hT : Function.Surjective T)
    (D : Submodule ℝ X) (hD : Dense (D : Set X)) :
    ∀ y : Y, ∃ x ∈ D, T x = y := by
  -- The image `T(D)` is a linear subspace of finite-dimensional `Y`, hence closed.
  let TD : Submodule ℝ Y := D.map T.toLinearMap
  have hclosed : IsClosed (TD : Set Y) := Submodule.isClosed_of_finiteDimensional TD
  -- Since `D` is dense in `X` and `T` is continuous and surjective, `T(D)` is dense in `Y`.
  have hdense : Dense (TD : Set Y) := by
    have h1 : (TD : Set Y) = T '' (D : Set X) := by
      ext y; simp [TD]
    rw [h1]
    exact hT.denseRange.dense_image T.continuous hD
  intro y
  have hy : y ∈ (TD : Set Y) := by
    rw [← hclosed.closure_eq, hdense.closure_eq]
    trivial
  obtain ⟨x, hx, hTx⟩ := hy
  exact ⟨x, hx, hTx⟩

/-- **Full-measure countable intersection lemma (Proposition 3.3, Step 3).**
In a probability measure space `(Ω, μ)`, if a decreasing sequence of measurable sets
`B₁ ⊇ B₂ ⊇ …` satisfies `μ(B_L) ≥ 1 - (L + 1)⁻¹` (in `ℝ≥0∞`) for every `L : ℕ`,
then `μ(⋂ L, B L) = 1`. -/
theorem baire_full_measure_intersection
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (hμ1 : μ Set.univ = 1)
    (B : ℕ → Set Ω) (hmeas : ∀ L, MeasurableSet (B L)) (hanti : Antitone B)
    (hbound : ∀ L : ℕ, (1 : ENNReal) - ((L : ENNReal) + 1)⁻¹ ≤ μ (B L)) :
    μ (⋂ L, B L) = 1 := by
  have hfin : ∃ i, μ (B i) ≠ ⊤ := by
    refine ⟨0, ne_top_of_le_ne_top ENNReal.one_ne_top ?_⟩
    calc μ (B 0) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := hμ1
  have hlim : Filter.Tendsto (fun L => μ (B L)) Filter.atTop (nhds (μ (⋂ L, B L))) :=
    tendsto_measure_iInter_atTop (fun L => (hmeas L).nullMeasurableSet) hanti hfin
  have hle1 : μ (⋂ L, B L) ≤ 1 := by
    calc μ (⋂ L, B L) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := hμ1
  -- Show `(1 : ENNReal) - (L + 1)⁻¹ → 1` as `L → ∞`.
  have hinv_zero : Filter.Tendsto (fun L : ℕ => ((L : ENNReal) + 1)⁻¹) Filter.atTop (nhds 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    refine ⟨N, fun n hn => ?_⟩
    have h1 : (N : ENNReal) ≤ (n : ENNReal) + 1 := by
      calc (N : ENNReal) ≤ (n : ENNReal) := Nat.cast_le.mpr hn
        _ ≤ (n : ENNReal) + 1 := le_self_add
    exact (ENNReal.inv_le_inv.mpr h1).trans hN.le
  have hsub_one : Filter.Tendsto (fun L : ℕ => (1 : ENNReal) - ((L : ENNReal) + 1)⁻¹)
      Filter.atTop (nhds 1) := by
    have := ENNReal.Tendsto.sub tendsto_const_nhds hinv_zero (Or.inl ENNReal.one_ne_top)
    simpa using this
  have hge1 : 1 ≤ μ (⋂ L, B L) :=
    le_of_tendsto_of_tendsto hsub_one hlim (Filter.Eventually.of_forall hbound)
  exact le_antisymm hle1 hge1

/-- **Passage from the Banach Tower `{ℬ_m}_{m ≥ 5}` to the Fréchet Space `C^∞(𝒬 × M, ℝ)`
(Proposition 3.3, Step 3):**
Let `X` be a Baire topological space (representing the Fréchet space `C^∞(𝒬 × M, ℝ)`),
embedded into a tower of pseudometric Banach spaces `B : ℕ → Type*` (`B m = C^m(𝒬 × M, ℝ)`)
via maps `ι : ∀ m, X → B m` compatible with `B 2` via continuous inclusions
`ι₂ : ∀ m, 5 ≤ m → B m → B 2`. Suppose:
1. For every `m ≥ 5`, `ι m` has dense range in `B m`, and the Fréchet topology on `X` has a
   neighborhood basis of pullbacks `ι m ⁻¹' ball(ι m v₀, δ₁)` (`m ≥ 5`, `δ₁ > 0`).
2. For each `L : ℕ`, `𝒢₂ L := {v : B 2 | 1 - (L + 1)⁻¹ < μ {τ | LBumpy L v τ}}` is open in `B 2`
   (from `C²`-openness of `L`-bumpiness + inner regularity of `μ`), with `LBumpy L v`
   measurable and antitone in `L`.
3. For EVERY `m ≥ 5` (Sard–Smale in `ℬ_m`), there is a dense set `R m ⊆ B m` whose elements
   are bumpy for `μ`-a.e. `τ` (`μ {τ | ∀ L, LBumpy L (ι₂ m hm w) τ} = 1`).

Then:
- Each `𝒢 L := (ι 2) ⁻¹' (𝒢₂ L)` is open and dense in the Fréchet space `X`,
- `⋂ L, 𝒢 L` is residual and dense in `X`,
- Every `v ∈ ⋂ L, 𝒢 L` is bumpy for `μ`-almost every `τ ∈ Ω`, and
- Every nonempty open neighborhood `N_u` in `X` (in particular any `C^q`-ball around `u_𝒬`)
  contains a smooth family `v_tilde ∈ N_u` that is bumpy for `μ`-almost every `τ ∈ Ω`! -/
theorem frechet_baire_bumpy_from_banach_tower
    {X Ω : Type*} [TopologicalSpace X] [BaireSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) (hμ1 : μ Set.univ = 1)
    (B : ℕ → Type*) [∀ m, PseudoMetricSpace (B m)]
    (ι : ∀ m, X → B m)
    (hι2_cont : Continuous (ι 2))
    (hι_dense : ∀ m ≥ 5, DenseRange (ι m))
    (ι₂ : ∀ m, 5 ≤ m → B m → B 2)
    (hι₂_cont : ∀ m (hm : 5 ≤ m), Continuous (ι₂ m hm))
    (hι₂_compat : ∀ m (hm : 5 ≤ m) (v : X), ι₂ m hm (ι m v) = ι 2 v)
    (hfrechet_basis : ∀ W : Set X, IsOpen W → W.Nonempty →
      ∃ (v₀ : X) (m : ℕ) (_ : 5 ≤ m) (δ₁ : ℝ) (_ : 0 < δ₁),
        ι m ⁻¹' Metric.ball (ι m v₀) δ₁ ⊆ W)
    (LBumpy : ℕ → B 2 → Ω → Prop)
    (hLB_meas : ∀ L v, MeasurableSet {τ : Ω | LBumpy L v τ})
    (hLB_anti : ∀ v, Antitone (fun L => {τ : Ω | LBumpy L v τ}))
    (h𝒢₂_open : ∀ L : ℕ, IsOpen {v : B 2 |
      (1 : ENNReal) - ((L : ENNReal) + 1)⁻¹ < μ {τ : Ω | LBumpy L v τ}})
    (R : ∀ m, 5 ≤ m → Set (B m))
    (hR_dense : ∀ m (hm : 5 ≤ m), Dense (R m hm))
    (hR_bumpy : ∀ m (hm : 5 ≤ m), ∀ w ∈ R m hm,
      μ {τ : Ω | ∀ L, LBumpy L (ι₂ m hm w) τ} = 1) :
    let 𝒢 : ℕ → Set X := fun L =>
      {v : X | (1 : ENNReal) - ((L : ENNReal) + 1)⁻¹ < μ {τ : Ω | LBumpy L (ι 2 v) τ}}
    (∀ L, IsOpen (𝒢 L) ∧ Dense (𝒢 L)) ∧
    (⋂ L, 𝒢 L) ∈ residual X ∧
    Dense (⋂ L, 𝒢 L) ∧
    (∀ v ∈ (⋂ L, 𝒢 L), μ {τ : Ω | ∀ L, LBumpy L (ι 2 v) τ} = 1) ∧
    (∀ N_u : Set X, IsOpen N_u → N_u.Nonempty →
      ∃ v_tilde ∈ N_u, μ {τ : Ω | ∀ L, LBumpy L (ι 2 v_tilde) τ} = 1) := by
  intro 𝒢
  -- Step A: Show `𝒢 L` is open and dense in the Fréchet space `X` for every `L : ℕ`.
  have hOD : ∀ L, IsOpen (𝒢 L) ∧ Dense (𝒢 L) := by
    intro L
    have hopen : IsOpen (𝒢 L) := (h𝒢₂_open L).preimage hι2_cont
    refine ⟨hopen, ?_⟩
    rw [dense_iff_inter_open]
    intro W hW hW_ne
    -- Pick a basic Fréchet ball `ι m ⁻¹' ball(ι m v₀, δ₁) ⊆ W` with `m ≥ 5`.
    obtain ⟨v₀, m, hm, δ₁, hδ₁, hball_sub⟩ := hfrechet_basis W hW hW_ne
    -- Pick `v_m ∈ R m hm` within `δ₁ / 2` of `ι m v₀` in `B m`.
    have hball_half_open : IsOpen (Metric.ball (ι m v₀) (δ₁ / 2)) := Metric.isOpen_ball
    have hball_half_ne : (Metric.ball (ι m v₀) (δ₁ / 2)).Nonempty :=
      ⟨ι m v₀, Metric.mem_ball_self (half_pos hδ₁)⟩
    obtain ⟨v_m, hv_m_ball, hv_m_R⟩ :=
      (dense_iff_inter_open.mp (hR_dense m hm)) _ hball_half_open hball_half_ne
    -- Since `v_m ∈ R m hm`, `μ {τ | LBumpy L (ι₂ m hm v_m) τ} = 1 > 1 - (L + 1)⁻¹`.
    have hvm_in_𝒢₂ : (1 : ENNReal) - ((L : ENNReal) + 1)⁻¹
        < μ {τ : Ω | LBumpy L (ι₂ m hm v_m) τ} := by
      have hμ_eq1 : μ {τ : Ω | LBumpy L (ι₂ m hm v_m) τ} = 1 := by
        apply le_antisymm
        · calc μ {τ : Ω | LBumpy L (ι₂ m hm v_m) τ} ≤ μ Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := hμ1
        · calc (1 : ENNReal) = μ {τ : Ω | ∀ L', LBumpy L' (ι₂ m hm v_m) τ} :=
              (hR_bumpy m hm v_m hv_m_R).symm
            _ ≤ μ {τ : Ω | LBumpy L (ι₂ m hm v_m) τ} :=
              measure_mono fun τ hτ => hτ L
      rw [hμ_eq1]
      have hinv_pos : (0 : ENNReal) < ((L : ENNReal) + 1)⁻¹ :=
        ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top L, ENNReal.one_ne_top⟩)
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hinv_pos.ne'
    -- By continuity of `ι₂ m hm` and openness of `𝒢₂ L`, find `δ₂ > 0` around `v_m` in `B m`.
    have hpre_open : IsOpen ((ι₂ m hm) ⁻¹' {v : B 2 |
        (1 : ENNReal) - ((L : ENNReal) + 1)⁻¹ < μ {τ : Ω | LBumpy L v τ}}) :=
      (h𝒢₂_open L).preimage (hι₂_cont m hm)
    obtain ⟨η_K, hηK_pos, hηK_ball⟩ := Metric.isOpen_iff.mp hpre_open v_m hvm_in_𝒢₂
    set δ₂ : ℝ := min (δ₁ / 2) η_K
    have hδ₂_pos : 0 < δ₂ := lt_min (half_pos hδ₁) hηK_pos
    -- Approximate `v_m` in `B m` by a smooth `v_tilde ∈ X` within `δ₂`!
    obtain ⟨w_approx, hw_ball, ⟨v_tilde, rfl⟩⟩ :=
      (dense_iff_inter_open.mp (hι_dense m hm)) _ Metric.isOpen_ball
        ⟨v_m, Metric.mem_ball_self hδ₂_pos⟩
    refine ⟨v_tilde, ?_, ?_⟩
    · -- `v_tilde ∈ W` by the triangle inequality `δ₂ + δ₁ / 2 ≤ δ₁`.
      apply hball_sub
      show dist (ι m v_tilde) (ι m v₀) < δ₁
      have h1 : dist (ι m v_tilde) v_m < δ₁ / 2 :=
        lt_of_lt_of_le (Metric.mem_ball.mp hw_ball) (min_le_left _ _)
      have h2 : dist v_m (ι m v₀) < δ₁ / 2 := Metric.mem_ball.mp hv_m_ball
      calc dist (ι m v_tilde) (ι m v₀)
          ≤ dist (ι m v_tilde) v_m + dist v_m (ι m v₀) := dist_triangle _ _ _
        _ < δ₁ / 2 + δ₁ / 2 := add_lt_add h1 h2
        _ = δ₁ := add_halves δ₁
    · -- `v_tilde ∈ 𝒢 L` since `dist (ι m v_tilde) v_m < η_K` and `ι₂ m hm (ι m v_tilde) = ι 2 v_tilde`!
      have hmem_ηK : ι m v_tilde ∈ Metric.ball v_m η_K :=
        Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hw_ball) (min_le_right _ _))
      have h𝒢2 := hηK_ball hmem_ηK
      show (1 : ENNReal) - ((L : ENNReal) + 1)⁻¹ < μ {τ : Ω | LBumpy L (ι 2 v_tilde) τ}
      rwa [← hι₂_compat m hm v_tilde]
  -- Step B: Baire Category Theorem in `X`.
  have hres : (⋂ L, 𝒢 L) ∈ residual X := by
    rw [countable_iInter_mem]
    intro L
    exact residual_of_dense_open (hOD L).1 (hOD L).2
  have hden : Dense (⋂ L, 𝒢 L) :=
    dense_iInter_of_isOpen (fun L => (hOD L).1) (fun L => (hOD L).2)
  -- Step C: Every `v ∈ ⋂ L, 𝒢 L` is bumpy for `μ`-a.e. `τ` via `baire_full_measure_intersection`.
  have hfull : ∀ v ∈ (⋂ L, 𝒢 L), μ {τ : Ω | ∀ L, LBumpy L (ι 2 v) τ} = 1 := by
    intro v hv
    have heq_set : {τ : Ω | ∀ L, LBumpy L (ι 2 v) τ} = ⋂ L, {τ : Ω | LBumpy L (ι 2 v) τ} := by
      ext τ; simp
    rw [heq_set]
    exact baire_full_measure_intersection μ hμ1
      (fun L => {τ : Ω | LBumpy L (ι 2 v) τ})
      (fun L => hLB_meas L (ι 2 v))
      (hLB_anti (ι 2 v))
      (fun L => le_of_lt ((Set.mem_iInter.mp hv) L))
  -- Step D: Density gives `v_tilde` inside every nonempty open `N_u` (e.g. `C^q`-ball).
  have hexists : ∀ N_u : Set X, IsOpen N_u → N_u.Nonempty →
      ∃ v_tilde ∈ N_u, μ {τ : Ω | ∀ L, LBumpy L (ι 2 v_tilde) τ} = 1 := by
    intro N_u hNu_open hNu_ne
    obtain ⟨v_tilde, hv_Nu, hv_inter⟩ := (dense_iff_inter_open.mp hden) N_u hNu_open hNu_ne
    exact ⟨v_tilde, hv_Nu, hfull v_tilde hv_inter⟩
  exact ⟨hOD, hres, hden, hfull, hexists⟩

end ClosingGeodesicsECH.Section3
