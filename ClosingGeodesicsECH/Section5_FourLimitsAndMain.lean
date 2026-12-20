import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic

/-!
# Section 5: Four-Limit Contradiction, Theorem 1.1, and Corollaries 1.2–1.4

This module formalizes the complete proof architecture of Section 5 of
*The C^∞ Closing Lemma in the Unit Tangent Bundle of Closed Riemannian Surfaces
via Two-Parameter ECH*, together with Corollaries 1.2, 1.3, and 1.4:

1. **Integrated Differential Inequality (`integrated_diff_ineq`)**:
   Integrates the a.e. two-parameter differential inequality (5.1) over
   `[-η, η] × [0, 1]` using 2D Fubini (`integral_prod`, `integral_prod_symm`)
   and the 1D Fundamental Theorem of Calculus along horizontal and vertical slices.

2. **Limit 1 (`limit1_weyl_dct`)**:
   Passes `m → ∞` (Weyl law) via the Dominated Convergence Theorem for interval integrals.

3. **Limit 2 (`limit2_remove_bumpy`)**:
   Passes `δ_w → 0⁺` to eliminate the bumpy perturbation `w_{s,t}`, obtaining (5.2).

4. **High-Frequency Algebra & Limit 3 (`exp_sub_one_quadratic_error`,
   `grating_second_order_algebra`, `sqrt_sub_sqrt_eq_div`, `limit3_high_frequency`)**:
   Verifies the exact `O(k^{-2r})` Taylor expansion, the exact `ε² / 8` prefactor on both
   sides, and passes `k → ∞` holding `η` fixed.

5. **Limit 4 (`limit4_contradiction`)**:
   Divides by `ε² / 8 > 0` and takes `η → 0⁺`, showing LHS → `I₂ / √A₀` and
   RHS → `∂_s √A(0, 0) = I₂ / (2 √A₀)`, yielding the contradiction `1 ≤ 1/2` (`False`).

6. **Master Assembly (`theorem1_1_conformal_closing`, `theorem1_1_part2_approx`)**:
   Chains all five steps end-to-end with external geometric inputs isolated as explicit
   typed hypotheses (no custom `axiom`s).

7. **Corollaries 1.2, 1.3, 1.4**:
   - `corollary1_2_baire_generic_density`: `BaireSpace` residuality for countable basis.
   - `corollary1_3_exact_orbit_norm_bound`: Exact triangle-inequality pullback bound
     `‖φ* g̃ - g‖ < ε₀ / 3 + 2 (ε₀ / 3) = ε₀`.
   - `maupertuis_energy_level_iff`, `maupertuis_differential_ratio`,
     `maupertuis_conformal_potential`, and `corollary1_4_supercritical_baire`:
     Exact Jacobi–Maupertuis differential identity `dK|_{H_V=E} = (2(E-V))⁻¹ dH_V`
     and Baire residuality across all supercritical energies via rational shells.
-/

namespace ClosingGeodesicsECH.Section5

open MeasureTheory Filter Topology Real

/-! ## Step 1: 2D Fubini + FTC on `[-η, η] × [0, 1]` -/

/-- **Integrated Differential Inequality (Section 5, Eq. (5.1) → integrated form):**
Integrating the almost-everywhere differential inequality
`∂_t F(s, t) ≤ α * t * ∂_s F(s, t) + β * F(s, t)` over `(-η, η] × (0, 1]` via Fubini's
theorem and applying the 1D Fundamental Theorem of Calculus along a.e. vertical and
horizontal slices yields the integrated boundary inequality. -/
theorem integrated_diff_ineq {η α β : ℝ} (hη : 0 < η)
    {F F_t F_s : ℝ → ℝ → ℝ}
    (hFt_int : Integrable (fun p : ℝ × ℝ => F_t p.1 p.2)
      ((volume.restrict (Set.Ioc (-η) η)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))))
    (hFs_int : Integrable (fun p : ℝ × ℝ => α * p.2 * F_s p.1 p.2)
      ((volume.restrict (Set.Ioc (-η) η)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))))
    (hF_int : Integrable (fun p : ℝ × ℝ => F p.1 p.2)
      ((volume.restrict (Set.Ioc (-η) η)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))))
    (hpde : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc (-η) η)).prod
        (volume.restrict (Set.Ioc (0 : ℝ) 1))),
      F_t p.1 p.2 ≤ α * p.2 * F_s p.1 p.2 + β * F p.1 p.2)
    (hFTC_t : ∀ᵐ s ∂(volume.restrict (Set.Ioc (-η) η)),
      ∫ t in (0 : ℝ)..1, F_t s t = F s 1 - F s 0)
    (hFTC_s : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ∫ s in (-η)..η, F_s s t = F η t - F (-η) t) :
    (1 / (2 * η)) * (∫ s in (-η)..η, (F s 1 - F s 0))
      ≤ α * (∫ t in (0 : ℝ)..1, t * ((F η t - F (-η) t) / (2 * η)))
        + β * ((1 / (2 * η)) * (∫ s in (-η)..η, ∫ t in (0 : ℝ)..1, F s t)) := by
  set μ_s : Measure ℝ := volume.restrict (Set.Ioc (-η) η)
  set μ_t : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hη_le : -η ≤ η := by linarith
  have h01_le : (0 : ℝ) ≤ 1 := by norm_num
  have h2η_pos : 0 < 2 * η := by linarith
  -- Step 1a: Integrate the a.e. inequality over `μ_s.prod μ_t`.
  have hint_mono :
      ∫ p : ℝ × ℝ, F_t p.1 p.2 ∂(μ_s.prod μ_t)
        ≤ ∫ p : ℝ × ℝ, (α * p.2 * F_s p.1 p.2 + β * F p.1 p.2) ∂(μ_s.prod μ_t) :=
    integral_mono_ae hFt_int (hFs_int.add (hF_int.const_mul β)) hpde
  -- Split RHS integral.
  rw [integral_add hFs_int (hF_int.const_mul β), integral_const_mul] at hint_mono
  -- Step 1b: Evaluate LHS by Fubini (`integral_prod`) + vertical FTC (`hFTC_t`).
  have hLHS : ∫ p : ℝ × ℝ, F_t p.1 p.2 ∂(μ_s.prod μ_t)
      = ∫ s in (-η)..η, (F s 1 - F s 0) := by
    rw [integral_prod (fun p : ℝ × ℝ => F_t p.1 p.2) hFt_int]
    have hcongr : (fun s => ∫ t, F_t s t ∂μ_t) =ᵐ[μ_s] (fun s => F s 1 - F s 0) := by
      filter_upwards [hFTC_t] with s hs
      rw [← intervalIntegral.integral_of_le h01_le]
      exact hs
    rw [integral_congr_ae hcongr, ← intervalIntegral.integral_of_le hη_le]
  -- Step 1c: Evaluate first RHS term by Fubini (`integral_prod_symm`) + horizontal FTC (`hFTC_s`).
  have hRHS1 : ∫ p : ℝ × ℝ, α * p.2 * F_s p.1 p.2 ∂(μ_s.prod μ_t)
      = ∫ t in (0 : ℝ)..1, (α * t) * (F η t - F (-η) t) := by
    rw [integral_prod_symm (fun p : ℝ × ℝ => α * p.2 * F_s p.1 p.2) hFs_int]
    have hcongr : (fun t => ∫ s, α * t * F_s s t ∂μ_s)
        =ᵐ[μ_t] (fun t => (α * t) * (F η t - F (-η) t)) := by
      filter_upwards [hFTC_s] with t ht
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hη_le, ht]
    rw [integral_congr_ae hcongr, ← intervalIntegral.integral_of_le h01_le]
  -- Step 1d: Evaluate second RHS term by Fubini (`integral_prod`).
  have hRHS2 : ∫ p : ℝ × ℝ, F p.1 p.2 ∂(μ_s.prod μ_t)
      = ∫ s in (-η)..η, ∫ t in (0 : ℝ)..1, F s t := by
    rw [integral_prod (fun p : ℝ × ℝ => F p.1 p.2) hF_int]
    have hcongr : (fun s => ∫ t, F s t ∂μ_t) = (fun s => ∫ t in (0 : ℝ)..1, F s t) := by
      ext s; exact (intervalIntegral.integral_of_le h01_le).symm
    rw [hcongr, ← intervalIntegral.integral_of_le hη_le]
  rw [hLHS, hRHS1, hRHS2] at hint_mono
  -- Step 1e: Divide both sides by `2 * η > 0` and rearrange the first RHS term.
  have hdiv := mul_le_mul_of_nonneg_left hint_mono (div_nonneg zero_le_one h2η_pos.le)
  have hRHS1_eq : (1 / (2 * η)) * ∫ t in (0 : ℝ)..1, (α * t) * (F η t - F (-η) t)
      = α * ∫ t in (0 : ℝ)..1, t * ((F η t - F (-η) t) / (2 * η)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1; ext t; ring
  calc (1 / (2 * η)) * (∫ s in (-η)..η, (F s 1 - F s 0))
      ≤ (1 / (2 * η)) * ((∫ t in (0 : ℝ)..1, (α * t) * (F η t - F (-η) t))
          + β * (∫ s in (-η)..η, ∫ t in (0 : ℝ)..1, F s t)) := hdiv
    _ = (1 / (2 * η)) * (∫ t in (0 : ℝ)..1, (α * t) * (F η t - F (-η) t))
          + β * ((1 / (2 * η)) * (∫ s in (-η)..η, ∫ t in (0 : ℝ)..1, F s t)) := by ring
    _ = α * (∫ t in (0 : ℝ)..1, t * ((F η t - F (-η) t) / (2 * η)))
          + β * ((1 / (2 * η)) * (∫ s in (-η)..η, ∫ t in (0 : ℝ)..1, F s t)) := by
          rw [hRHS1_eq]

/-! ## Step 2: Limit 1 (`m → ∞`, ECH Weyl Law via Dominated Convergence) -/

/-- **Limit 1 (`m → ∞`, holding `η, k, δ_w` fixed):**
If normalized spectral functions `F m` satisfy the integrated inequality for every `m`,
are uniformly bounded by `M₀` on `[-η, η] × [0, 1]`, and converge pointwise to `F_inf`,
then `F_inf` satisfies the exact same integrated inequality. -/
theorem limit1_weyl_dct {η α β M₀ : ℝ} (hη : 0 < η)
    {F : ℕ → ℝ → ℝ → ℝ} {F_inf : ℝ → ℝ → ℝ}
    (hF_meas_s : ∀ m, ∀ t ∈ ({(0 : ℝ), 1} : Set ℝ),
      AEStronglyMeasurable (fun s => F m s t) (volume.restrict (Set.uIoc (-η) η)))
    (hF_meas_t : ∀ m, ∀ s ∈ ({-η, η} : Set ℝ),
      AEStronglyMeasurable (fun t => F m s t) (volume.restrict (Set.uIoc (0 : ℝ) 1)))
    (hF_meas_st : ∀ m, ∀ s ∈ Set.uIoc (-η) η,
      AEStronglyMeasurable (fun t => F m s t) (volume.restrict (Set.uIoc (0 : ℝ) 1)))
    (hF_meas_int : ∀ m,
      AEStronglyMeasurable (fun s => ∫ t in (0 : ℝ)..1, F m s t)
        (volume.restrict (Set.uIoc (-η) η)))
    (hbound : ∀ m, ∀ s ∈ Set.Icc (-η) η, ∀ t ∈ Set.Icc (0 : ℝ) 1, |F m s t| ≤ M₀)
    (hconv : ∀ s ∈ Set.Icc (-η) η, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun m => F m s t) atTop (𝓝 (F_inf s t)))
    (hineq : ∀ m : ℕ,
      (1 / (2 * η)) * (∫ s in (-η)..η, (F m s 1 - F m s 0))
        ≤ α * (∫ t in (0 : ℝ)..1, t * ((F m η t - F m (-η) t) / (2 * η)))
          + β * ((1 / (2 * η)) * (∫ s in (-η)..η, ∫ t in (0 : ℝ)..1, F m s t))) :
    (1 / (2 * η)) * (∫ s in (-η)..η, (F_inf s 1 - F_inf s 0))
      ≤ α * (∫ t in (0 : ℝ)..1, t * ((F_inf η t - F_inf (-η) t) / (2 * η)))
        + β * ((1 / (2 * η)) * (∫ s in (-η)..η, ∫ t in (0 : ℝ)..1, F_inf s t)) := by
  have hη_le : -η ≤ η := by linarith
  have h01_le : (0 : ℝ) ≤ 1 := by norm_num
  have h2η_pos : 0 < 2 * η := by linarith
  have huIoc_s : Set.uIoc (-η) η ⊆ Set.Icc (-η) η := by
    rw [Set.uIoc_of_le hη_le]; exact Set.Ioc_subset_Icc_self
  have huIoc_t : Set.uIoc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le h01_le]; exact Set.Ioc_subset_Icc_self
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, h01_le⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨h01_le, le_rfl⟩
  have hnegη_mem : -η ∈ Set.Icc (-η) η := ⟨le_rfl, hη_le⟩
  have hposη_mem : η ∈ Set.Icc (-η) η := ⟨hη_le, le_rfl⟩
  -- 1. DCT for LHS: `∫ s in (-η)..η, (F m s 1 - F m s 0)`.
  have hLHS_lim : Tendsto
      (fun m => (1 / (2 * η)) * ∫ s in (-η)..η, (F m s 1 - F m s 0))
      atTop (𝓝 ((1 / (2 * η)) * ∫ s in (-η)..η, (F_inf s 1 - F_inf s 0))) := by
    apply Tendsto.const_mul
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * M₀)
    · exact Eventually.of_forall fun m =>
        (hF_meas_s m 1 (by simp)).sub (hF_meas_s m 0 (by simp))
    · refine Eventually.of_forall fun m => Eventually.of_forall fun s hs => ?_
      have hs' := huIoc_s hs
      rw [Real.norm_eq_abs]
      calc |F m s 1 - F m s 0| ≤ |F m s 1| + |F m s 0| := abs_sub _ _
        _ ≤ M₀ + M₀ := add_le_add (hbound m s hs' 1 h1_mem) (hbound m s hs' 0 h0_mem)
        _ = 2 * M₀ := by ring
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun s hs => ?_
      have hs' := huIoc_s hs
      exact (hconv s hs' 1 h1_mem).sub (hconv s hs' 0 h0_mem)
  -- 2. DCT for RHS term 1: `∫ t in 0..1, t * ((F m η t - F m (-η) t) / (2 * η))`.
  have hRHS1_lim : Tendsto
      (fun m => α * ∫ t in (0 : ℝ)..1, t * ((F m η t - F m (-η) t) / (2 * η)))
      atTop (𝓝 (α * ∫ t in (0 : ℝ)..1, t * ((F_inf η t - F_inf (-η) t) / (2 * η)))) := by
    apply Tendsto.const_mul
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M₀ / η)
    · exact Eventually.of_forall fun m =>
        continuous_id.aestronglyMeasurable.mul
          ((continuous_id.div_const (2 * η)).comp_aestronglyMeasurable
            ((hF_meas_t m η (by simp)).sub (hF_meas_t m (-η) (by simp))))
    · refine Eventually.of_forall fun m => Eventually.of_forall fun t ht => ?_
      have ht' := huIoc_t ht
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg ht'.1, abs_of_pos h2η_pos]
      have hdiff : |F m η t - F m (-η) t| ≤ 2 * M₀ := by
        calc |F m η t - F m (-η) t| ≤ |F m η t| + |F m (-η) t| := abs_sub _ _
          _ ≤ M₀ + M₀ := add_le_add (hbound m η hposη_mem t ht') (hbound m (-η) hnegη_mem t ht')
          _ = 2 * M₀ := by ring
      have hdiv_le : |F m η t - F m (-η) t| / (2 * η) ≤ M₀ / η := by
        calc |F m η t - F m (-η) t| / (2 * η)
            ≤ (2 * M₀) / (2 * η) := div_le_div_of_nonneg_right hdiff h2η_pos.le
          _ = M₀ / η := by field_simp
      calc t * (|F m η t - F m (-η) t| / (2 * η))
          ≤ 1 * (M₀ / η) := mul_le_mul ht'.2 hdiv_le
            (div_nonneg (abs_nonneg _) h2η_pos.le) zero_le_one
        _ = M₀ / η := one_mul _
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun t ht => ?_
      have ht' := huIoc_t ht
      exact tendsto_const_nhds.mul
        (((hconv η hposη_mem t ht').sub (hconv (-η) hnegη_mem t ht')).div_const _)
  -- 3. Iterated DCT for RHS term 2: double integral `∫ s in (-η)..η, ∫ t in 0..1, F m s t`.
  have hinner_lim : ∀ s ∈ Set.uIoc (-η) η,
      Tendsto (fun m => ∫ t in (0 : ℝ)..1, F m s t)
        atTop (𝓝 (∫ t in (0 : ℝ)..1, F_inf s t)) := by
    intro s hs
    have hs' := huIoc_s hs
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M₀)
    · exact Eventually.of_forall fun m => hF_meas_st m s hs
    · refine Eventually.of_forall fun m => Eventually.of_forall fun t ht => ?_
      rw [Real.norm_eq_abs]; exact hbound m s hs' t (huIoc_t ht)
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun t ht => hconv s hs' t (huIoc_t ht)
  have hRHS2_lim : Tendsto
      (fun m => β * ((1 / (2 * η)) * ∫ s in (-η)..η, ∫ t in (0 : ℝ)..1, F m s t))
      atTop (𝓝 (β * ((1 / (2 * η)) * ∫ s in (-η)..η, ∫ t in (0 : ℝ)..1, F_inf s t))) := by
    apply Tendsto.const_mul
    apply Tendsto.const_mul
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M₀)
    · exact Eventually.of_forall hF_meas_int
    · refine Eventually.of_forall fun m => Eventually.of_forall fun s hs => ?_
      have hs' := huIoc_s hs
      rw [Real.norm_eq_abs]
      have hint_m : IntervalIntegrable (fun t => F m s t) volume (0 : ℝ) 1 := by
        rw [intervalIntegrable_iff]
        exact (intervalIntegrable_iff.mp (intervalIntegrable_const (c := M₀))).mono'
          (hF_meas_st m s hs)
          (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht => by
            rw [Real.norm_eq_abs]; exact hbound m s hs' t (huIoc_t ht))
      have h1 : |∫ t in (0 : ℝ)..1, F m s t| ≤ ∫ t in (0 : ℝ)..1, |F m s t| :=
        intervalIntegral.abs_integral_le_integral_abs h01_le
      have h2 : (∫ t in (0 : ℝ)..1, |F m s t|) ≤ ∫ _ in (0 : ℝ)..1, M₀ := by
        apply intervalIntegral.integral_mono_on h01_le hint_m.abs intervalIntegrable_const
        intro t ht; exact hbound m s hs' t ht
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      linarith
    · exact intervalIntegrable_const
    · exact Eventually.of_forall hinner_lim
  exact le_of_tendsto_of_tendsto hLHS_lim (hRHS1_lim.add hRHS2_lim)
    (Eventually.of_forall hineq)

/-! ## Step 3: Limit 2 (`δ_w → 0⁺`, Eliminating the Bumpy Perturbation) -/

/-- Helper: if `f` is continuous on `[-η, η] × [0, 1]`, each slice is `IntervalIntegrable`,
and `s ↦ ∫ t in 0..1, f(s, t)` is continuous (hence `IntervalIntegrable`). -/
lemma continuousOn_slice_s {η : ℝ} (hη : 0 < η) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc (-η) η ×ˢ Set.Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s => f s t) volume (-η) η := by
  have hcont : ContinuousOn (fun s => f s t) (Set.uIcc (-η) η) := by
    rw [Set.uIcc_of_le (by linarith : -η ≤ η)]
    exact hf.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, ht⟩
  exact hcont.intervalIntegrable

lemma continuousOn_slice_t {η : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc (-η) η ×ˢ Set.Icc (0 : ℝ) 1))
    {s : ℝ} (hs : s ∈ Set.Icc (-η) η) :
    IntervalIntegrable (fun t => f s t) volume (0 : ℝ) 1 := by
  have hcont : ContinuousOn (fun t => f s t) (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact hf.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hs, ht⟩
  exact hcont.intervalIntegrable

lemma continuousOn_integral_t {η : ℝ} (hη : 0 < η) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Set.Icc (-η) η ×ˢ Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable (fun s => ∫ t in (0 : ℝ)..1, f s t) volume (-η) η := by
  have hcomp : IsCompact (Set.Icc (-η) η ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hunif : UniformContinuousOn (Function.uncurry f) (Set.Icc (-η) η ×ˢ Set.Icc (0 : ℝ) 1) :=
    hcomp.uniformContinuousOn_of_continuous hf
  have hcont : ContinuousOn (fun s => ∫ t in (0 : ℝ)..1, f s t) (Set.Icc (-η) η) := by
    rw [Metric.continuousOn_iff]
    intro s₀ hs₀ ε hε
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun s hs hdist => ?_⟩
    rw [Real.dist_eq, ← intervalIntegral.integral_sub
      (continuousOn_slice_t hf hs) (continuousOn_slice_t hf hs₀)]
    have h1 : |∫ t in (0 : ℝ)..1, (f s t - f s₀ t)|
        ≤ ∫ t in (0 : ℝ)..1, |f s t - f s₀ t| :=
      intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    have h2 : (∫ t in (0 : ℝ)..1, |f s t - f s₀ t|) ≤ ∫ _ in (0 : ℝ)..1, (ε / 2) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((continuousOn_slice_t hf hs).sub (continuousOn_slice_t hf hs₀)).abs
        intervalIntegrable_const
      intro t ht
      have hpair : dist (s, t) (s₀, t) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
      exact le_of_lt (by simpa [Real.dist_eq] using hδ (s, t) ⟨hs, ht⟩ (s₀, t) ⟨hs₀, ht⟩ hpair)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    linarith
  rw [← Set.uIcc_of_le (by linarith : -η ≤ η)] at hcont
  exact hcont.intervalIntegrable

/-- **Limit 2 (`δ_w → 0⁺`, holding `η, k` fixed):**
Passing `δ_w → 0⁺` eliminates the bumpy perturbation `w_{s,t}` completely and yields
equation (5.2) using `F_inf ≤ 2 √A₀`. -/
theorem limit2_remove_bumpy {η ε k C₁ C₂ A₀ δ_star : ℝ} {r : ℕ}
    (hη : 0 < η) (hk_pos : 0 < k) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {F_tilde : ℝ → ℝ → ℝ → ℝ} {F_inf : ℝ → ℝ → ℝ}
    (hFt_cont : ∀ δ ∈ Set.Ioo (0 : ℝ) δ_star,
      ContinuousOn (Function.uncurry (F_tilde δ)) (Set.Icc (-η) η ×ˢ Set.Icc (0 : ℝ) 1))
    (hFi_cont : ContinuousOn (Function.uncurry F_inf) (Set.Icc (-η) η ×ˢ Set.Icc (0 : ℝ) 1))
    (hunif : ∀ ρ > 0, ∃ δ₀ ∈ Set.Ioo (0 : ℝ) δ_star, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
      ∀ s ∈ Set.Icc (-η) η, ∀ t ∈ Set.Icc (0 : ℝ) 1, |F_tilde δ s t - F_inf s t| ≤ ρ)
    (hFi_le : ∀ s ∈ Set.Icc (-η) η, ∀ t ∈ Set.Icc (0 : ℝ) 1, F_inf s t ≤ 2 * Real.sqrt A₀)
    (hineq : ∀ δ ∈ Set.Ioo (0 : ℝ) δ_star,
      (1 / (2 * η)) * (∫ s in (-η)..η, (F_tilde δ s 1 - F_tilde δ s 0))
        ≤ (ε ^ 2 / (4 * k ^ (2 * r))) * (∫ t in (0 : ℝ)..1,
            t * ((F_tilde δ η t - F_tilde δ (-η) t) / (2 * η)))
          + (C₁ / k ^ (2 * r + 1) + C₂ * δ)
            * ((1 / (2 * η)) * (∫ s in (-η)..η, ∫ t in (0 : ℝ)..1, F_tilde δ s t))) :
    (1 / (2 * η)) * (∫ s in (-η)..η, (F_inf s 1 - F_inf s 0))
      ≤ (ε ^ 2 / (4 * k ^ (2 * r))) * (∫ t in (0 : ℝ)..1,
          t * ((F_inf η t - F_inf (-η) t) / (2 * η)))
        + 2 * C₁ * Real.sqrt A₀ / k ^ (2 * r + 1) := by
  have hη_le : -η ≤ η := by linarith
  have h01_le : (0 : ℝ) ≤ 1 := by norm_num
  have h2η_pos : 0 < 2 * η := by linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, h01_le⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨h01_le, le_rfl⟩
  have hnegη_mem : -η ∈ Set.Icc (-η) η := ⟨le_rfl, hη_le⟩
  have hposη_mem : η ∈ Set.Icc (-η) η := ⟨hη_le, le_rfl⟩
  set α : ℝ := ε ^ 2 / (4 * k ^ (2 * r)) with hα_def
  set β₀ : ℝ := C₁ / k ^ (2 * r + 1) with hβ₀_def
  have hα_nonneg : 0 ≤ α :=
    div_nonneg (sq_nonneg ε) (mul_nonneg (by norm_num) (pow_nonneg hk_pos.le _))
  have hβ₀_nonneg : 0 ≤ β₀ := div_nonneg hC₁ (pow_nonneg hk_pos.le _)
  -- Show `LHS_inf ≤ RHS_inf + γ` for every `γ > 0`.
  apply le_of_forall_pos_le_add
  intro γ hγ
  set M_err : ℝ := 2 + α / η + β₀ + C₂ * (2 * Real.sqrt A₀ + 1) with hMerr_def
  have hMerr_pos : 0 < M_err := by
    have h1 : 0 ≤ α / η := div_nonneg hα_nonneg hη.le
    have h2 : 0 ≤ C₂ * (2 * Real.sqrt A₀ + 1) :=
      mul_nonneg hC₂ (by positivity)
    linarith
  set ρ : ℝ := min 1 (γ / M_err) with hρ_def
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (div_pos hγ hMerr_pos)
  have hρ_le1 : ρ ≤ 1 := min_le_left _ _
  have hρ_le : ρ ≤ γ / M_err := min_le_right _ _
  obtain ⟨δ₀, hδ₀_mem, hδ₀⟩ := hunif ρ hρ_pos
  set δ : ℝ := min (δ₀ / 2) ρ with hδ_def
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_mem.1) hρ_pos
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_mem.1)
  have hδ_lt_star : δ < δ_star := lt_trans hδ_lt_δ₀ hδ₀_mem.2
  have hδ_le_ρ : δ ≤ ρ := min_le_right _ _
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) δ_star := ⟨hδ_pos, hδ_lt_star⟩
  have hclose := hδ₀ δ ⟨hδ_pos, hδ_lt_δ₀⟩
  -- Compare LHS_inf vs LHS(δ): difference ≤ 2 * ρ.
  have hLHS_diff :
      (1 / (2 * η)) * (∫ s in (-η)..η, (F_inf s 1 - F_inf s 0))
        ≤ (1 / (2 * η)) * (∫ s in (-η)..η, (F_tilde δ s 1 - F_tilde δ s 0)) + 2 * ρ := by
    have hi_inf := (continuousOn_slice_s hη hFi_cont h1_mem).sub
      (continuousOn_slice_s hη hFi_cont h0_mem)
    have hi_til := (continuousOn_slice_s hη (hFt_cont δ hδ_mem) h1_mem).sub
      (continuousOn_slice_s hη (hFt_cont δ hδ_mem) h0_mem)
    have hsub : (∫ s in (-η)..η, (F_inf s 1 - F_inf s 0))
        - (∫ s in (-η)..η, (F_tilde δ s 1 - F_tilde δ s 0))
        ≤ ∫ _ in (-η)..η, (2 * ρ) := by
      rw [← intervalIntegral.integral_sub hi_inf hi_til]
      apply intervalIntegral.integral_mono_on hη_le (hi_inf.sub hi_til) intervalIntegrable_const
      intro s hs
      have h1 := (abs_le.mp (hclose s hs 1 h1_mem)).1
      have h0 := (abs_le.mp (hclose s hs 0 h0_mem)).2
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hsub
    have hmul := mul_le_mul_of_nonneg_left hsub (div_nonneg zero_le_one h2η_pos.le)
    have hsimp : (1 / (2 * η)) * ((η - -η) * (2 * ρ)) = 2 * ρ := by field_simp; ring
    linarith
  -- Compare RHS1(δ) vs RHS1_inf: difference ≤ (α / η) * ρ.
  have hRHS1_diff :
      α * (∫ t in (0 : ℝ)..1, t * ((F_tilde δ η t - F_tilde δ (-η) t) / (2 * η)))
        ≤ α * (∫ t in (0 : ℝ)..1, t * ((F_inf η t - F_inf (-η) t) / (2 * η)))
          + (α / η) * ρ := by
    have hi_t : ∀ f : ℝ → ℝ → ℝ,
        ContinuousOn (Function.uncurry f) (Set.Icc (-η) η ×ˢ Set.Icc (0 : ℝ) 1) →
        IntervalIntegrable (fun t => t * ((f η t - f (-η) t) / (2 * η))) volume (0 : ℝ) 1 := by
      intro f hf
      have hc : ContinuousOn (fun t => t * ((f η t - f (-η) t) / (2 * η))) (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le h01_le]
        have hc1 : ContinuousOn (fun t => f η t) (Set.Icc (0 : ℝ) 1) :=
          hf.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hposη_mem, ht⟩
        have hc2 : ContinuousOn (fun t => f (-η) t) (Set.Icc (0 : ℝ) 1) :=
          hf.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hnegη_mem, ht⟩
        exact continuousOn_id.mul ((hc1.sub hc2).div_const _)
      exact hc.intervalIntegrable
    have hi_til := hi_t (F_tilde δ) (hFt_cont δ hδ_mem)
    have hi_inf := hi_t F_inf hFi_cont
    have hsub : (∫ t in (0 : ℝ)..1, t * ((F_tilde δ η t - F_tilde δ (-η) t) / (2 * η)))
        - (∫ t in (0 : ℝ)..1, t * ((F_inf η t - F_inf (-η) t) / (2 * η)))
        ≤ ∫ _ in (0 : ℝ)..1, (ρ / η) := by
      rw [← intervalIntegral.integral_sub hi_til hi_inf]
      apply intervalIntegral.integral_mono_on h01_le (hi_til.sub hi_inf) intervalIntegrable_const
      intro t ht
      have h1 := (abs_le.mp (hclose η hposη_mem t ht)).2
      have h2 := (abs_le.mp (hclose (-η) hnegη_mem t ht)).1
      have hnum : (F_tilde δ η t - F_tilde δ (-η) t) - (F_inf η t - F_inf (-η) t) ≤ 2 * ρ := by
        linarith
      have hdiv : ((F_tilde δ η t - F_tilde δ (-η) t) - (F_inf η t - F_inf (-η) t)) / (2 * η)
          ≤ ρ / η := by
        calc ((F_tilde δ η t - F_tilde δ (-η) t) - (F_inf η t - F_inf (-η) t)) / (2 * η)
            ≤ (2 * ρ) / (2 * η) := div_le_div_of_nonneg_right hnum h2η_pos.le
          _ = ρ / η := by field_simp
      have heq : t * ((F_tilde δ η t - F_tilde δ (-η) t) / (2 * η))
          - t * ((F_inf η t - F_inf (-η) t) / (2 * η))
          = t * (((F_tilde δ η t - F_tilde δ (-η) t) - (F_inf η t - F_inf (-η) t)) / (2 * η)) := by
        ring
      rw [heq]
      calc t * (((F_tilde δ η t - F_tilde δ (-η) t) - (F_inf η t - F_inf (-η) t)) / (2 * η))
          ≤ t * (ρ / η) := mul_le_mul_of_nonneg_left hdiv ht.1
        _ ≤ 1 * (ρ / η) := mul_le_mul_of_nonneg_right ht.2 (div_nonneg hρ_pos.le hη.le)
        _ = ρ / η := one_mul _
    rw [intervalIntegral.integral_const, smul_eq_mul] at hsub
    have hmul := mul_le_mul_of_nonneg_left hsub hα_nonneg
    have hsimp : α * ((1 - 0) * (ρ / η)) = (α / η) * ρ := by ring
    linarith
  -- Bound the double integral of `F_tilde δ`: `≤ 2 √A₀ + ρ`.
  have havg_le : (1 / (2 * η)) * ∫ s in (-η)..η, ∫ t in (0 : ℝ)..1, F_tilde δ s t
      ≤ 2 * Real.sqrt A₀ + ρ := by
    have houter : (∫ s in (-η)..η, ∫ t in (0 : ℝ)..1, F_tilde δ s t)
        ≤ ∫ _ in (-η)..η, (2 * Real.sqrt A₀ + ρ) := by
      apply intervalIntegral.integral_mono_on hη_le
        (continuousOn_integral_t hη (hFt_cont δ hδ_mem)) intervalIntegrable_const
      intro s hs
      have hinner : (∫ t in (0 : ℝ)..1, F_tilde δ s t)
          ≤ ∫ _ in (0 : ℝ)..1, (2 * Real.sqrt A₀ + ρ) := by
        apply intervalIntegral.integral_mono_on h01_le
          (continuousOn_slice_t (hFt_cont δ hδ_mem) hs) intervalIntegrable_const
        intro t ht
        have h1 := (abs_le.mp (hclose s hs t ht)).2
        have h2 := hFi_le s hs t ht
        linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at hinner
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at houter
    have hmul := mul_le_mul_of_nonneg_left houter (div_nonneg zero_le_one h2η_pos.le)
    have hsimp : (1 / (2 * η)) * ((η - -η) * (2 * Real.sqrt A₀ + ρ)) = 2 * Real.sqrt A₀ + ρ := by
      field_simp; ring
    linarith
  -- Combine with `hineq δ hδ_mem`!
  have hRHS2_le : (β₀ + C₂ * δ) * ((1 / (2 * η)) * ∫ s in (-η)..η, ∫ t in (0 : ℝ)..1, F_tilde δ s t)
      ≤ 2 * C₁ * Real.sqrt A₀ / k ^ (2 * r + 1) + (β₀ + C₂ * (2 * Real.sqrt A₀ + 1)) * ρ := by
    have hfac_nonneg : 0 ≤ β₀ + C₂ * δ := add_nonneg hβ₀_nonneg (mul_nonneg hC₂ hδ_pos.le)
    have h1 := mul_le_mul_of_nonneg_left havg_le hfac_nonneg
    have h2 : C₂ * δ * (2 * Real.sqrt A₀ + ρ) ≤ C₂ * (2 * Real.sqrt A₀ + 1) * ρ := by
      have hsq : 0 ≤ 2 * Real.sqrt A₀ + ρ := by positivity
      calc C₂ * δ * (2 * Real.sqrt A₀ + ρ)
          ≤ C₂ * ρ * (2 * Real.sqrt A₀ + 1) := by
            have ha : C₂ * δ ≤ C₂ * ρ := mul_le_mul_of_nonneg_left hδ_le_ρ hC₂
            have hb : 2 * Real.sqrt A₀ + ρ ≤ 2 * Real.sqrt A₀ + 1 := by linarith
            exact mul_le_mul ha hb hsq (mul_nonneg hC₂ hρ_pos.le)
        _ = C₂ * (2 * Real.sqrt A₀ + 1) * ρ := by ring
    have hβ0_eq : β₀ * (2 * Real.sqrt A₀) = 2 * C₁ * Real.sqrt A₀ / k ^ (2 * r + 1) := by
      rw [hβ₀_def]; ring
    linarith
  have htotal_err : (2 + α / η + β₀ + C₂ * (2 * Real.sqrt A₀ + 1)) * ρ ≤ γ := by
    have h1 : M_err * ρ ≤ M_err * (γ / M_err) := mul_le_mul_of_nonneg_left hρ_le hMerr_pos.le
    rw [mul_div_cancel₀ _ hMerr_pos.ne'] at h1
    exact h1
  have hmain := hineq δ hδ_mem
  linarith

/-! ## Step 4: High-Frequency Algebra and Limit 3 (`k → ∞`) -/

/-- Exact Taylor error bound for `e^x - (1 + x + x²/2)` when `|x| ≤ 1`. -/
lemma exp_sub_one_quadratic_error {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ |x| ^ 3 := by
  have hb := Real.exp_bound hx (n := 3) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb
  have hcoef : ((3 : ℕ).succ : ℝ) / (((3 : ℕ).factorial : ℝ) * (3 : ℝ)) ≤ 1 := by
    norm_num [Nat.factorial]
  calc |Real.exp x - (1 + x + x ^ 2 / 2)|
      ≤ |x| ^ 3 * (((3 : ℕ).succ : ℝ) / (((3 : ℕ).factorial : ℝ) * (3 : ℝ))) := hb
    _ ≤ |x| ^ 3 * 1 := mul_le_mul_of_nonneg_left hcoef (pow_nonneg (abs_nonneg x) 3)
    _ = |x| ^ 3 := mul_one _

/-- Exact second-order grating identity: expanding `k^(2r) * (f_k + ½ f_k²)` with
`f_k = ε k^{-r} χ cos(ky)` and `cos²(ky) = ½ + ½ cos(2ky)` produces the exact
non-oscillatory resonance `(ε² / 4) * χ²`. -/
theorem grating_second_order_algebra (ε k χ y : ℝ) (r : ℕ) (hk : k ≠ 0) :
    let f_k : ℝ := (ε / k ^ r) * χ * Real.cos (k * y)
    k ^ (2 * r) * (f_k + f_k ^ 2 / 2)
      = k ^ r * ε * χ * Real.cos (k * y)
        + (ε ^ 2 / 4) * χ ^ 2
        + (ε ^ 2 / 4) * χ ^ 2 * Real.cos (2 * (k * y)) := by
  intro f_k
  have hcos2 : Real.cos (k * y) ^ 2 = (1 + Real.cos (2 * (k * y))) / 2 := by
    have h := Real.cos_two_mul (k * y)
    linarith
  have hpow : k ^ (2 * r) = (k ^ r) ^ 2 := by rw [← pow_mul, mul_comm 2 r]
  have hkr : k ^ r ≠ 0 := pow_ne_zero r hk
  calc k ^ (2 * r) * (f_k + f_k ^ 2 / 2)
      = (k ^ r) ^ 2 * ((ε / k ^ r) * χ * Real.cos (k * y)
          + ((ε / k ^ r) * χ) ^ 2 * Real.cos (k * y) ^ 2 / 2) := by
          rw [hpow]; simp only [f_k]; ring
    _ = k ^ r * ε * χ * Real.cos (k * y)
          + (ε ^ 2 / 2) * χ ^ 2 * Real.cos (k * y) ^ 2 := by
          field_simp
    _ = k ^ r * ε * χ * Real.cos (k * y)
          + (ε ^ 2 / 2) * χ ^ 2 * ((1 + Real.cos (2 * (k * y))) / 2) := by
          rw [hcos2]
    _ = k ^ r * ε * χ * Real.cos (k * y)
          + (ε ^ 2 / 4) * χ ^ 2
          + (ε ^ 2 / 4) * χ ^ 2 * Real.cos (2 * (k * y)) := by ring

/-- Exact square-root difference identity `√a - √b = (a - b) / (√a + √b)`. -/
lemma sqrt_sub_sqrt_eq_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Real.sqrt a - Real.sqrt b = (a - b) / (Real.sqrt a + Real.sqrt b) := by
  have hden : 0 < Real.sqrt a + Real.sqrt b :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg a) (Real.sqrt_pos.mpr hb)
  rw [eq_div_iff hden.ne']
  calc (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b)
      = Real.sqrt a ^ 2 - Real.sqrt b ^ 2 := by ring
    _ = a - b := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb.le]

/-- Exact integral `∫ t in 0..1, t = 1 / 2`. -/
lemma integral_id_zero_one : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
    intro t _
    have h := (hasDerivAt_pow 2 t).div_const 2
    convert h using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable _ _)]
  norm_num

/-- **Limit 3 (`k → ∞`, holding `η` fixed):**
Multiplying (5.2) by `k^(2r)` and letting `k → ∞` produces the exact prefactor `ε² / 8`
on both sides:
`(ε² / 8) * (1 / (2η)) ∫_{-η}^η (G(s) / √A(s, 0)) ds ≤ (ε² / 8) * (√A(η, 0) - √A(-η, 0)) / (2η)`. -/
theorem limit3_high_frequency {η ε C₁ A₀ : ℝ} {r : ℕ}
    (hη : 0 < η) (hr : 1 ≤ r) (hC₁ : 0 ≤ C₁)
    {A_k : ℕ → ℝ → ℝ → ℝ} {A0_s G : ℝ → ℝ}
    (hA_k_nonneg : ∀ k ≥ 1, ∀ s ∈ Set.Icc (-η) η, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ A_k k s t)
    (hA0_pos : ∀ s ∈ Set.Icc (-η) η, 0 < A0_s s)
    (hA_k_cont : ∀ k ≥ 1,
      ContinuousOn (Function.uncurry (A_k k)) (Set.Icc (-η) η ×ˢ Set.Icc (0 : ℝ) 1))
    (hA0_cont : ContinuousOn A0_s (Set.Icc (-η) η))
    (hG_cont : ContinuousOn G (Set.Icc (-η) η))
    -- Uniform `O(k^{-2r})` area expansion from Section 5
    (hA_exp : ∀ ρ > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ s ∈ Set.Icc (-η) η,
      |(k : ℝ) ^ (2 * r) * (A_k k s 1 - A0_s s) - (ε ^ 2 / 4) * G s| ≤ ρ)
    -- Uniform convergence at the endpoints `s = ±η` for `t ∈ [0, 1]`
    (hA_ends : ∀ ρ > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |Real.sqrt (A_k k η t) - Real.sqrt (A0_s η)| ≤ ρ ∧
      |Real.sqrt (A_k k (-η) t) - Real.sqrt (A0_s (-η))| ≤ ρ)
    -- Equation (5.2) for every `k ≥ 1`
    (hineq : ∀ k : ℕ, 1 ≤ k →
      (1 / (2 * η)) * (∫ s in (-η)..η, (Real.sqrt (A_k k s 1) - Real.sqrt (A0_s s)))
        ≤ (ε ^ 2 / (4 * (k : ℝ) ^ (2 * r))) * (∫ t in (0 : ℝ)..1,
            t * ((Real.sqrt (A_k k η t) - Real.sqrt (A_k k (-η) t)) / (2 * η)))
          + 2 * C₁ * Real.sqrt A₀ / (k : ℝ) ^ (2 * r + 1)) :
    (ε ^ 2 / 8) * ((1 / (2 * η)) * ∫ s in (-η)..η, G s / Real.sqrt (A0_s s))
      ≤ (ε ^ 2 / 8) * ((Real.sqrt (A0_s η) - Real.sqrt (A0_s (-η))) / (2 * η)) := by
  have hη_le : -η ≤ η := by linarith
  have h01_le : (0 : ℝ) ≤ 1 := by norm_num
  have h2η_pos : 0 < 2 * η := by linarith
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨h01_le, le_rfl⟩
  have hnegη_mem : -η ∈ Set.Icc (-η) η := ⟨le_rfl, hη_le⟩
  have hposη_mem : η ∈ Set.Icc (-η) η := ⟨hη_le, le_rfl⟩
  have hIcc_ne : (Set.Icc (-η) η).Nonempty := ⟨0, by linarith, by linarith⟩
  -- Positive lower bound `m_A > 0` for `A0_s` on `[-η, η]`.
  obtain ⟨s_min, hs_min_mem, hs_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hA0_cont
  set m_A : ℝ := A0_s s_min with hmA_def
  have hmA_pos : 0 < m_A := hA0_pos s_min hs_min_mem
  have hsqrt_mA_pos : 0 < Real.sqrt m_A := Real.sqrt_pos.mpr hmA_pos
  -- Upper bound `M_G ≥ 0` for `|G|` on `[-η, η]`.
  obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hG_cont.abs
  set M_G : ℝ := |G s_max| with hMG_def
  have hMG_nonneg : 0 ≤ M_G := abs_nonneg _
  -- Integrability of the limiting LHS integrand `s ↦ (ε² / 8) * (G s / √(A0_s s))`.
  have hi_G : IntervalIntegrable (fun s => (ε ^ 2 / 8) * (G s / Real.sqrt (A0_s s)))
      volume (-η) η := by
    have hc : ContinuousOn (fun s => (ε ^ 2 / 8) * (G s / Real.sqrt (A0_s s)))
        (Set.uIcc (-η) η) := by
      rw [Set.uIcc_of_le hη_le]
      exact continuousOn_const.mul (hG_cont.div hA0_cont.sqrt fun s hs =>
        (Real.sqrt_pos.mpr (hA0_pos s hs)).ne')
    exact hc.intervalIntegrable
  -- Show `LHS_lim ≤ RHS_lim + γ` for every `γ > 0`.
  apply le_of_forall_pos_le_add
  intro γ hγ
  -- Allocate `γ / 4` to each of 4 error sources:
  -- (a) `k^(2r)(A_k - A0) - (ε²/4) G`, (b) `1/(√A_k + √A0) - 1/(2 √A0)`,
  -- (c) RHS endpoint convergence `√A_k(±η, t) → √A0(±η)`, (d) `2 C₁ √A₀ / k`.
  -- (a) Choose `K₁` so `|k^(2r)(A_k - A0) - (ε²/4) G| ≤ min 1 ((γ/4) * √m_A)`.
  set ρ₁ : ℝ := min 1 ((γ / 4) * Real.sqrt m_A) with hρ₁_def
  have hρ₁_pos : 0 < ρ₁ := lt_min zero_lt_one (mul_pos (by linarith) hsqrt_mA_pos)
  obtain ⟨K₁, hK₁⟩ := hA_exp ρ₁ hρ₁_pos
  -- (c) Choose `K₂` so `|√A_k(±η, t) - √A0(±η)| ≤ (γ/4) * η / ((ε²/4) + 1)`.
  set ρ₂ : ℝ := (γ / 4) * η / (ε ^ 2 / 4 + 1) with hρ₂_def
  have hρ₂_pos : 0 < ρ₂ := div_pos (mul_pos (by linarith) hη) (by positivity)
  obtain ⟨K₂, hK₂⟩ := hA_ends ρ₂ hρ₂_pos
  -- (b) & (d): Pick `K₃` large enough that `k ≥ K₃` kills both the `1 / k^(2r)` and `1 / k` errors.
  set B_err : ℝ := (ε ^ 2 / 4) * M_G * ((ε ^ 2 / 4) * M_G + 1) / (2 * m_A * Real.sqrt m_A)
      + 2 * C₁ * Real.sqrt A₀ with hBerr_def
  have hBerr_nonneg : 0 ≤ B_err := by
    have h1 : 0 ≤ (ε ^ 2 / 4) * M_G * ((ε ^ 2 / 4) * M_G + 1) / (2 * m_A * Real.sqrt m_A) :=
      div_nonneg (mul_nonneg (mul_nonneg (by positivity) hMG_nonneg) (by positivity))
        (by positivity)
    have h2 : 0 ≤ 2 * C₁ * Real.sqrt A₀ := by positivity
    linarith
  obtain ⟨K₃, hK₃⟩ := exists_nat_gt (B_err / (γ / 4))
  set k : ℕ := max 1 (max K₁ (max K₂ K₃)) with hk_def
  have hk_ge1 : 1 ≤ k := le_max_left _ _
  have hk_geK1 : K₁ ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk_geK2 : K₂ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hk_geK3 : K₃ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk_ge1)
  have hk_ge1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
  have hk_pow_pos : (0 : ℝ) < (k : ℝ) ^ (2 * r) := pow_pos hk_pos _
  have hk_le_pow : (k : ℝ) ≤ (k : ℝ) ^ (2 * r) := by
    calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (k : ℝ) ^ (2 * r) := pow_le_pow_right₀ hk_ge1_real (by omega)
  -- Scale (5.2) at `k` by `k^(2r) > 0`.
  have hscaled := mul_le_mul_of_nonneg_left (hineq k hk_ge1) hk_pow_pos.le
  -- Simplify the scaled RHS.
  have hRHS_k_eq : (k : ℝ) ^ (2 * r) * ((ε ^ 2 / (4 * (k : ℝ) ^ (2 * r))) *
        (∫ t in (0 : ℝ)..1, t * ((Real.sqrt (A_k k η t) - Real.sqrt (A_k k (-η) t)) / (2 * η)))
        + 2 * C₁ * Real.sqrt A₀ / (k : ℝ) ^ (2 * r + 1))
      = (ε ^ 2 / 4) * (∫ t in (0 : ℝ)..1,
            t * ((Real.sqrt (A_k k η t) - Real.sqrt (A_k k (-η) t)) / (2 * η)))
        + 2 * C₁ * Real.sqrt A₀ / (k : ℝ) := by
    have hne : (k : ℝ) ^ (2 * r) ≠ 0 := hk_pow_pos.ne'
    have hkne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hpow : (k : ℝ) ^ (2 * r + 1) = (k : ℝ) ^ (2 * r) * (k : ℝ) := pow_succ _ _
    rw [hpow]
    field_simp
  -- Estimate LHS error: pointwise bound on `[-η, η]`.
  have hi_LHS_k : IntervalIntegrable
      (fun s => (k : ℝ) ^ (2 * r) * (Real.sqrt (A_k k s 1) - Real.sqrt (A0_s s))) volume (-η) η := by
    have hc : ContinuousOn
        (fun s => (k : ℝ) ^ (2 * r) * (Real.sqrt (A_k k s 1) - Real.sqrt (A0_s s)))
        (Set.uIcc (-η) η) := by
      rw [Set.uIcc_of_le hη_le]
      have hc1 : ContinuousOn (fun s => A_k k s 1) (Set.Icc (-η) η) :=
        (hA_k_cont k hk_ge1).comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, h1_mem⟩
      exact continuousOn_const.mul (hc1.sqrt.sub hA0_cont.sqrt)
    exact hc.intervalIntegrable
  have hLHS_err :
      (ε ^ 2 / 8) * ((1 / (2 * η)) * ∫ s in (-η)..η, G s / Real.sqrt (A0_s s))
        - (k : ℝ) ^ (2 * r) * ((1 / (2 * η)) *
            ∫ s in (-η)..η, (Real.sqrt (A_k k s 1) - Real.sqrt (A0_s s)))
        ≤ γ / 4 + ((ε ^ 2 / 4) * M_G * ((ε ^ 2 / 4) * M_G + 1) / (2 * m_A * Real.sqrt m_A))
            / (k : ℝ) := by
    have hrew : (ε ^ 2 / 8) * ((1 / (2 * η)) * ∫ s in (-η)..η, G s / Real.sqrt (A0_s s))
        - (k : ℝ) ^ (2 * r) * ((1 / (2 * η)) *
            ∫ s in (-η)..η, (Real.sqrt (A_k k s 1) - Real.sqrt (A0_s s)))
        = (1 / (2 * η)) * ∫ s in (-η)..η,
            ((ε ^ 2 / 8) * (G s / Real.sqrt (A0_s s))
              - (k : ℝ) ^ (2 * r) * (Real.sqrt (A_k k s 1) - Real.sqrt (A0_s s))) := by
      rw [intervalIntegral.integral_sub hi_G hi_LHS_k,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [hrew]
    set C_b : ℝ := γ / 4
      + ((ε ^ 2 / 4) * M_G * ((ε ^ 2 / 4) * M_G + 1) / (2 * m_A * Real.sqrt m_A)) / (k : ℝ)
      with hCb_def
    have hint_le : (∫ s in (-η)..η,
          ((ε ^ 2 / 8) * (G s / Real.sqrt (A0_s s))
            - (k : ℝ) ^ (2 * r) * (Real.sqrt (A_k k s 1) - Real.sqrt (A0_s s))))
        ≤ ∫ _ in (-η)..η, C_b := by
      apply intervalIntegral.integral_mono_on hη_le (hi_G.sub hi_LHS_k) intervalIntegrable_const
      intro s hs
      have hA0s : 0 < A0_s s := hA0_pos s hs
      have hAks : 0 ≤ A_k k s 1 := hA_k_nonneg k hk_ge1 s hs 1 h1_mem
      have hsq0_pos : 0 < Real.sqrt (A0_s s) := Real.sqrt_pos.mpr hA0s
      have hsq0_ge : Real.sqrt m_A ≤ Real.sqrt (A0_s s) := Real.sqrt_le_sqrt (hs_min hs)
      have hsum_ge : Real.sqrt m_A ≤ Real.sqrt (A_k k s 1) + Real.sqrt (A0_s s) := by
        linarith [Real.sqrt_nonneg (A_k k s 1)]
      have hsum_pos : 0 < Real.sqrt (A_k k s 1) + Real.sqrt (A0_s s) :=
        lt_of_lt_of_le hsqrt_mA_pos hsum_ge
      have hsq_diff := sqrt_sub_sqrt_eq_div hAks hA0s
      -- Exact algebraic decomposition of the difference:
      have hdecomp :
          (ε ^ 2 / 8) * (G s / Real.sqrt (A0_s s))
            - (k : ℝ) ^ (2 * r) * (Real.sqrt (A_k k s 1) - Real.sqrt (A0_s s))
          = ((ε ^ 2 / 4) * G s - (k : ℝ) ^ (2 * r) * (A_k k s 1 - A0_s s))
              / (Real.sqrt (A_k k s 1) + Real.sqrt (A0_s s))
            + (ε ^ 2 / 4) * G s * (A_k k s 1 - A0_s s)
              / (2 * Real.sqrt (A0_s s) * (Real.sqrt (A_k k s 1) + Real.sqrt (A0_s s)) ^ 2) := by
        rw [hsq_diff]
        have hsq_eq : Real.sqrt (A_k k s 1) ^ 2 - Real.sqrt (A0_s s) ^ 2 = A_k k s 1 - A0_s s := by
          rw [Real.sq_sqrt hAks, Real.sq_sqrt hA0s.le]
        have hne1 : Real.sqrt (A0_s s) ≠ 0 := hsq0_pos.ne'
        have hne2 : Real.sqrt (A_k k s 1) + Real.sqrt (A0_s s) ≠ 0 := hsum_pos.ne'
        field_simp
        rw [← hsq_eq]
        ring
      rw [hdecomp]
      -- Bound term 1 by `γ / 4`.
      have hclose1 := hK₁ k hk_geK1 s hs
      have ht1 : ((ε ^ 2 / 4) * G s - (k : ℝ) ^ (2 * r) * (A_k k s 1 - A0_s s))
            / (Real.sqrt (A_k k s 1) + Real.sqrt (A0_s s)) ≤ γ / 4 := by
        have hnum : (ε ^ 2 / 4) * G s - (k : ℝ) ^ (2 * r) * (A_k k s 1 - A0_s s) ≤ ρ₁ := by
          have := (abs_le.mp hclose1).1; linarith
        calc _ ≤ ρ₁ / (Real.sqrt (A_k k s 1) + Real.sqrt (A0_s s)) :=
              div_le_div_of_nonneg_right hnum hsum_pos.le
          _ ≤ ρ₁ / Real.sqrt m_A :=
              div_le_div_of_nonneg_left hρ₁_pos.le hsqrt_mA_pos hsum_ge
          _ ≤ ((γ / 4) * Real.sqrt m_A) / Real.sqrt m_A :=
              div_le_div_of_nonneg_right (min_le_right _ _) hsqrt_mA_pos.le
          _ = γ / 4 := mul_div_cancel_right₀ _ hsqrt_mA_pos.ne'
      -- Bound term 2 by `... / k`.
      have hGs : |G s| ≤ M_G := hs_max hs
      have hAdiff : |A_k k s 1 - A0_s s| ≤ ((ε ^ 2 / 4) * M_G + 1) / (k : ℝ) := by
        have h1 : |(k : ℝ) ^ (2 * r) * (A_k k s 1 - A0_s s)| ≤ (ε ^ 2 / 4) * M_G + 1 := by
          have htri := abs_sub_abs_le_abs_sub
            ((k : ℝ) ^ (2 * r) * (A_k k s 1 - A0_s s)) ((ε ^ 2 / 4) * G s)
          have hGterm : |(ε ^ 2 / 4) * G s| ≤ (ε ^ 2 / 4) * M_G := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left hGs (by positivity)
          have hρ1 : ρ₁ ≤ 1 := min_le_left _ _
          linarith
        rw [abs_mul, abs_of_pos hk_pow_pos] at h1
        have hdiv := (le_div_iff₀' hk_pow_pos).mpr h1
        exact le_trans hdiv (div_le_div_of_nonneg_left (by positivity) hk_pos hk_le_pow)
      have hden_ge : 2 * m_A * Real.sqrt m_A
          ≤ 2 * Real.sqrt (A0_s s) * (Real.sqrt (A_k k s 1) + Real.sqrt (A0_s s)) ^ 2 := by
        have hsq_sq : m_A ≤ (Real.sqrt (A_k k s 1) + Real.sqrt (A0_s s)) ^ 2 := by
          calc m_A = Real.sqrt m_A ^ 2 := (Real.sq_sqrt hmA_pos.le).symm
            _ ≤ (Real.sqrt (A_k k s 1) + Real.sqrt (A0_s s)) ^ 2 :=
              pow_le_pow_left₀ hsqrt_mA_pos.le hsum_ge 2
        have hmul := mul_le_mul hsq0_ge hsq_sq hmA_pos.le hsq0_pos.le
        linarith
      have hden_pos : 0 < 2 * m_A * Real.sqrt m_A := by positivity
      have ht2 : (ε ^ 2 / 4) * G s * (A_k k s 1 - A0_s s)
            / (2 * Real.sqrt (A0_s s) * (Real.sqrt (A_k k s 1) + Real.sqrt (A0_s s)) ^ 2)
          ≤ ((ε ^ 2 / 4) * M_G * ((ε ^ 2 / 4) * M_G + 1) / (2 * m_A * Real.sqrt m_A)) / (k : ℝ) := by
        have hnum_le : (ε ^ 2 / 4) * G s * (A_k k s 1 - A0_s s)
            ≤ (ε ^ 2 / 4) * M_G * (((ε ^ 2 / 4) * M_G + 1) / (k : ℝ)) := by
          calc (ε ^ 2 / 4) * G s * (A_k k s 1 - A0_s s)
              ≤ |(ε ^ 2 / 4) * G s * (A_k k s 1 - A0_s s)| := le_abs_self _
            _ = (ε ^ 2 / 4) * |G s| * |A_k k s 1 - A0_s s| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
            _ ≤ (ε ^ 2 / 4) * M_G * (((ε ^ 2 / 4) * M_G + 1) / (k : ℝ)) := by
                apply mul_le_mul (mul_le_mul_of_nonneg_left hGs (by positivity)) hAdiff
                  (abs_nonneg _) (mul_nonneg (by positivity) hMG_nonneg)
        calc _ ≤ ((ε ^ 2 / 4) * M_G * (((ε ^ 2 / 4) * M_G + 1) / (k : ℝ)))
              / (2 * Real.sqrt (A0_s s) * (Real.sqrt (A_k k s 1) + Real.sqrt (A0_s s)) ^ 2) :=
              div_le_div_of_nonneg_right hnum_le (by positivity)
          _ ≤ ((ε ^ 2 / 4) * M_G * (((ε ^ 2 / 4) * M_G + 1) / (k : ℝ)))
              / (2 * m_A * Real.sqrt m_A) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
          _ = ((ε ^ 2 / 4) * M_G * ((ε ^ 2 / 4) * M_G + 1) / (2 * m_A * Real.sqrt m_A))
              / (k : ℝ) := by ring
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (div_nonneg zero_le_one h2η_pos.le)
    have hsimp : (1 / (2 * η)) * ((η - -η) * C_b) = C_b := by field_simp; ring
    linarith
  -- Estimate RHS endpoint error: `≤ γ / 4`.
  have hRHS_err :
      (ε ^ 2 / 4) * ∫ t in (0 : ℝ)..1,
          t * ((Real.sqrt (A_k k η t) - Real.sqrt (A_k k (-η) t)) / (2 * η))
        ≤ (ε ^ 2 / 8) * ((Real.sqrt (A0_s η) - Real.sqrt (A0_s (-η))) / (2 * η)) + γ / 4 := by
    have hRHS_const :
        (ε ^ 2 / 8) * ((Real.sqrt (A0_s η) - Real.sqrt (A0_s (-η))) / (2 * η))
          = (ε ^ 2 / 4) * ∫ t in (0 : ℝ)..1,
              t * ((Real.sqrt (A0_s η) - Real.sqrt (A0_s (-η))) / (2 * η)) := by
      rw [intervalIntegral.integral_mul_const, integral_id_zero_one]; ring
    rw [hRHS_const]
    have hi_k : IntervalIntegrable
        (fun t => t * ((Real.sqrt (A_k k η t) - Real.sqrt (A_k k (-η) t)) / (2 * η)))
        volume (0 : ℝ) 1 := by
      have hc : ContinuousOn
          (fun t => t * ((Real.sqrt (A_k k η t) - Real.sqrt (A_k k (-η) t)) / (2 * η)))
          (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le h01_le]
        have hc1 : ContinuousOn (fun t => A_k k η t) (Set.Icc (0 : ℝ) 1) :=
          (hA_k_cont k hk_ge1).comp (continuousOn_const.prodMk continuousOn_id)
            fun t ht => ⟨hposη_mem, ht⟩
        have hc2 : ContinuousOn (fun t => A_k k (-η) t) (Set.Icc (0 : ℝ) 1) :=
          (hA_k_cont k hk_ge1).comp (continuousOn_const.prodMk continuousOn_id)
            fun t ht => ⟨hnegη_mem, ht⟩
        exact continuousOn_id.mul ((hc1.sqrt.sub hc2.sqrt).div_const _)
      exact hc.intervalIntegrable
    have hi_0 : IntervalIntegrable
        (fun t => t * ((Real.sqrt (A0_s η) - Real.sqrt (A0_s (-η))) / (2 * η)))
        volume (0 : ℝ) 1 :=
      (continuous_id.mul continuous_const).intervalIntegrable _ _
    have hsub : (∫ t in (0 : ℝ)..1,
            t * ((Real.sqrt (A_k k η t) - Real.sqrt (A_k k (-η) t)) / (2 * η)))
        - (∫ t in (0 : ℝ)..1,
            t * ((Real.sqrt (A0_s η) - Real.sqrt (A0_s (-η))) / (2 * η)))
        ≤ ∫ _ in (0 : ℝ)..1, (ρ₂ / η) := by
      rw [← intervalIntegral.integral_sub hi_k hi_0]
      apply intervalIntegral.integral_mono_on h01_le (hi_k.sub hi_0) intervalIntegrable_const
      intro t ht
      obtain ⟨he1, he2⟩ := hK₂ k hk_geK2 t ht
      have h1 := (abs_le.mp he1).2
      have h2 := (abs_le.mp he2).1
      have hnum : (Real.sqrt (A_k k η t) - Real.sqrt (A_k k (-η) t))
          - (Real.sqrt (A0_s η) - Real.sqrt (A0_s (-η))) ≤ 2 * ρ₂ := by linarith
      have hdiv : ((Real.sqrt (A_k k η t) - Real.sqrt (A_k k (-η) t))
            - (Real.sqrt (A0_s η) - Real.sqrt (A0_s (-η)))) / (2 * η) ≤ ρ₂ / η := by
        calc _ ≤ (2 * ρ₂) / (2 * η) := div_le_div_of_nonneg_right hnum h2η_pos.le
          _ = ρ₂ / η := by field_simp
      have heq : t * ((Real.sqrt (A_k k η t) - Real.sqrt (A_k k (-η) t)) / (2 * η))
          - t * ((Real.sqrt (A0_s η) - Real.sqrt (A0_s (-η))) / (2 * η))
          = t * (((Real.sqrt (A_k k η t) - Real.sqrt (A_k k (-η) t))
              - (Real.sqrt (A0_s η) - Real.sqrt (A0_s (-η)))) / (2 * η)) := by ring
      rw [heq]
      calc _ ≤ t * (ρ₂ / η) := mul_le_mul_of_nonneg_left hdiv ht.1
        _ ≤ 1 * (ρ₂ / η) := mul_le_mul_of_nonneg_right ht.2 (div_nonneg hρ₂_pos.le hη.le)
        _ = ρ₂ / η := one_mul _
    rw [intervalIntegral.integral_const, smul_eq_mul] at hsub
    have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ ε ^ 2 / 4)
    have hbound_ρ₂ : (ε ^ 2 / 4) * ((1 - 0) * (ρ₂ / η)) ≤ γ / 4 := by
      rw [hρ₂_def]
      have h1 : (ε ^ 2 / 4) * ((1 - 0) * (((γ / 4) * η / (ε ^ 2 / 4 + 1)) / η))
          = (γ / 4) * ((ε ^ 2 / 4) / (ε ^ 2 / 4 + 1)) := by field_simp; ring
      rw [h1]
      have hfrac : (ε ^ 2 / 4) / (ε ^ 2 / 4 + 1) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      calc (γ / 4) * ((ε ^ 2 / 4) / (ε ^ 2 / 4 + 1)) ≤ (γ / 4) * 1 :=
            mul_le_mul_of_nonneg_left hfrac (by linarith)
        _ = γ / 4 := mul_one _
    linarith
  -- Finally bound `B_err / k ≤ γ / 4`!
  have hBerr_div : B_err / (k : ℝ) ≤ γ / 4 := by
    have hk_gt : B_err / (γ / 4) < (k : ℝ) :=
      lt_of_lt_of_le hK₃ (by exact_mod_cast hk_geK3)
    have h1 : B_err < (k : ℝ) * (γ / 4) := (div_lt_iff₀ (by linarith : (0 : ℝ) < γ / 4)).mp hk_gt
    exact le_of_lt ((div_lt_iff₀' hk_pos).mpr h1)
  have hBerr_split :
      ((ε ^ 2 / 4) * M_G * ((ε ^ 2 / 4) * M_G + 1) / (2 * m_A * Real.sqrt m_A)) / (k : ℝ)
        + 2 * C₁ * Real.sqrt A₀ / (k : ℝ) = B_err / (k : ℝ) := by
    rw [hBerr_def]; ring
  rw [hRHS_k_eq] at hscaled
  linarith

/-! ## Step 5: Limit 4 (`η → 0⁺`) and the Contradiction `1 ≤ 1/2` -/

/-- Symmetric integral average converges to the value at `0` for any function continuous at `0`. -/
lemma tendsto_sym_avg_zero {h : ℝ → ℝ} {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hcont : ContinuousAt h 0)
    (hint : ∀ η ∈ Set.Ioc (0 : ℝ) η₀, IntervalIntegrable h volume (-η) η) :
    Tendsto (fun η => (1 / (2 * η)) * ∫ s in (-η)..η, h s) (𝓝[>] (0 : ℝ)) (𝓝 (h 0)) := by
  rw [Metric.tendsto_nhds]
  intro γ hγ
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont (γ / 2) (half_pos hγ)
  have hmem : Set.Ioo (0 : ℝ) (min η₀ δ) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min hη₀ hδ_pos)
  filter_upwards [hmem] with η hη
  have hη_pos : 0 < η := hη.1
  have hη_le : -η ≤ η := by linarith
  have h2η_pos : 0 < 2 * η := by linarith
  have hη_mem : η ∈ Set.Ioc (0 : ℝ) η₀ := ⟨hη_pos, le_of_lt (lt_of_lt_of_le hη.2 (min_le_left _ _))⟩
  have hη_lt_δ : η < δ := lt_of_lt_of_le hη.2 (min_le_right _ _)
  have hconst : h 0 = (1 / (2 * η)) * ∫ _ in (-η)..η, h 0 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp; ring
  rw [Real.dist_eq, hconst, ← mul_sub, ← intervalIntegral.integral_sub (hint η hη_mem)
    intervalIntegrable_const, abs_mul, abs_of_pos (div_pos one_pos h2η_pos)]
  have h1 : |∫ s in (-η)..η, (h s - h 0)| ≤ ∫ s in (-η)..η, |h s - h 0| :=
    intervalIntegral.abs_integral_le_integral_abs hη_le
  have h2 : (∫ s in (-η)..η, |h s - h 0|) ≤ ∫ _ in (-η)..η, (γ / 2) := by
    apply intervalIntegral.integral_mono_on hη_le
      ((hint η hη_mem).sub intervalIntegrable_const).abs intervalIntegrable_const
    intro s hs
    have hs_dist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact le_of_lt (by simpa [Real.dist_eq] using hδ hs_dist)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  have hsimp : (1 / (2 * η)) * ((η - -η) * (γ / 2)) = γ / 2 := by field_simp; ring
  have h3 : (1 / (2 * η)) * |∫ s in (-η)..η, (h s - h 0)| ≤ γ / 2 := by
    calc (1 / (2 * η)) * |∫ s in (-η)..η, (h s - h 0)|
        ≤ (1 / (2 * η)) * ((η - -η) * (γ / 2)) :=
          mul_le_mul_of_nonneg_left (le_trans h1 h2) (div_nonneg zero_le_one h2η_pos.le)
      _ = γ / 2 := hsimp
  linarith

/-- Symmetric difference quotient `(f(η) - f(-η)) / (2η)` converges to `f'(0)` as `η → 0⁺`. -/
lemma tendsto_sym_diff_quot_zero {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) :
    Tendsto (fun η => (f η - f (-η)) / (2 * η)) (𝓝[>] (0 : ℝ)) (𝓝 f') := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hf
  have hpos : Tendsto (fun η : ℝ => (f η - f 0) / η) (𝓝[>] (0 : ℝ)) (𝓝 f') := by
    have h1 := hslope.comp (tendsto_nhdsWithin_mono_left
      (show Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ from fun x hx => ne_of_gt hx) tendsto_id)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η _
    simp [slope_def_field]
  have hneg : Tendsto (fun η : ℝ => (f (-η) - f 0) / (-η)) (𝓝[>] (0 : ℝ)) (𝓝 f') := by
    have hneg_tend : Tendsto (fun η : ℝ => -η) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun η : ℝ => -η) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
          simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
        exact neg_ne_zero.mpr hη.ne'
    have h1 := hslope.comp hneg_tend
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η _
    simp [slope_def_field]
  have havg : Tendsto (fun η : ℝ => ((f η - f 0) / η + (f (-η) - f 0) / (-η)) / 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((f' + f') / 2)) :=
    (hpos.add hneg).div_const 2
  rw [show (f' + f') / 2 = f' by ring] at havg
  refine havg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  have hne : η ≠ 0 := hη.ne'
  field_simp; ring

/-- **Limit 4 (`η → 0⁺`) and the Contradiction `1 ≤ 1/2` (Section 5):**
Dividing the post-Limit-3 inequality by `ε² / 8 > 0` and taking `η → 0⁺` yields
`I₂ / √A₀ ≤ I₂ / (2 √A₀)`, which contradicts `I₂ > 0` and `A₀ > 0`. -/
theorem limit4_contradiction {A_s G : ℝ → ℝ} {A₀ I₂ ε η₀ : ℝ}
    (hA₀ : 0 < A₀) (hI₂ : 0 < I₂) (hε : ε ≠ 0) (hη₀ : 0 < η₀)
    (hA_zero : A_s 0 = A₀) (hG_zero : G 0 = I₂)
    (hA_deriv : HasDerivAt A_s I₂ 0)
    (hG_cont : ContinuousAt G 0)
    (hint : ∀ η ∈ Set.Ioc (0 : ℝ) η₀,
      IntervalIntegrable (fun s => G s / Real.sqrt (A_s s)) volume (-η) η)
    (hineq : ∀ η ∈ Set.Ioc (0 : ℝ) η₀,
      (ε ^ 2 / 8) * ((1 / (2 * η)) * ∫ s in (-η)..η, G s / Real.sqrt (A_s s))
        ≤ (ε ^ 2 / 8) * ((Real.sqrt (A_s η) - Real.sqrt (A_s (-η))) / (2 * η))) :
    False := by
  have hε8 : 0 < ε ^ 2 / 8 := div_pos (sq_pos_of_ne_zero hε) (by norm_num)
  have hsqA₀_pos : 0 < Real.sqrt A₀ := Real.sqrt_pos.mpr hA₀
  -- Cancel `ε² / 8 > 0`.
  have hcancel : ∀ η ∈ Set.Ioc (0 : ℝ) η₀,
      (1 / (2 * η)) * ∫ s in (-η)..η, G s / Real.sqrt (A_s s)
        ≤ (Real.sqrt (A_s η) - Real.sqrt (A_s (-η))) / (2 * η) := fun η hη =>
    le_of_mul_le_mul_left (hineq η hη) hε8
  -- LHS → `I₂ / √A₀`.
  have hcont_h : ContinuousAt (fun s => G s / Real.sqrt (A_s s)) 0 := by
    have hA_cont : ContinuousAt A_s 0 := hA_deriv.continuousAt
    exact hG_cont.div (Real.continuous_sqrt.continuousAt.comp hA_cont)
      (by rw [hA_zero]; exact hsqA₀_pos.ne')
  have hLHS_lim : Tendsto
      (fun η => (1 / (2 * η)) * ∫ s in (-η)..η, G s / Real.sqrt (A_s s))
      (𝓝[>] (0 : ℝ)) (𝓝 (I₂ / Real.sqrt A₀)) := by
    have h := tendsto_sym_avg_zero hη₀ hcont_h hint
    simpa [hA_zero, hG_zero] using h
  -- RHS → `∂_s √A(0) = I₂ / (2 √A₀)`.
  have hsqrt_deriv : HasDerivAt (fun s => Real.sqrt (A_s s)) (I₂ / (2 * Real.sqrt A₀)) 0 := by
    have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (A_s 0))) (A_s 0) :=
      Real.hasDerivAt_sqrt (by rw [hA_zero]; exact hA₀.ne')
    have hcomp : HasDerivAt (fun s => Real.sqrt (A_s s)) (1 / (2 * Real.sqrt A₀) * I₂) 0 := by
      simpa only [Function.comp_def, hA_zero] using h1.comp (0 : ℝ) hA_deriv
    have heq : 1 / (2 * Real.sqrt A₀) * I₂ = I₂ / (2 * Real.sqrt A₀) := by ring
    rwa [heq] at hcomp
  have hRHS_lim : Tendsto
      (fun η => (Real.sqrt (A_s η) - Real.sqrt (A_s (-η))) / (2 * η))
      (𝓝[>] (0 : ℝ)) (𝓝 (I₂ / (2 * Real.sqrt A₀))) :=
    tendsto_sym_diff_quot_zero hsqrt_deriv
  -- Pass to the limit `η → 0⁺`: `I₂ / √A₀ ≤ I₂ / (2 √A₀)`.
  have hlim_ineq : I₂ / Real.sqrt A₀ ≤ I₂ / (2 * Real.sqrt A₀) := by
    apply le_of_tendsto_of_tendsto hLHS_lim hRHS_lim
    filter_upwards [Ioc_mem_nhdsGT hη₀] with η hη using hcancel η hη
  -- Contradiction: multiplying by `2 √A₀ > 0` yields `2 I₂ ≤ I₂`, contradicting `I₂ > 0`!
  have hcontra : 2 * I₂ ≤ I₂ := by
    have hmul := mul_le_mul_of_nonneg_right hlim_ineq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt A₀)
    have hL : (I₂ / Real.sqrt A₀) * (2 * Real.sqrt A₀) = 2 * I₂ := by
      field_simp [hsqA₀_pos.ne']
    have hR : (I₂ / (2 * Real.sqrt A₀)) * (2 * Real.sqrt A₀) = I₂ := by
      field_simp [hsqA₀_pos.ne']
    linarith
  linarith

/-! ## Step 6: End-to-End Assembly of Theorem 1.1 -/

/-- Explicit interface bundling the geometric/analytical inputs for the proof of Theorem 1.1(1).
All external results not yet in Mathlib (the ECH Weyl law [CGHR15], manifold geodesic flow
differentiability/Rademacher, and the Banach-manifold Sard–Smale step of Proposition 3.3)
enter explicitly as typed fields here — there are zero custom `axiom`s. -/
structure Theorem1_1_PipelineInputs where
  /-- Regularity `r ≥ 1`, positive constants `A₀, I₂, ε, η₀, C₁, C₂`. -/
  r : ℕ
  hr : 1 ≤ r
  A₀ : ℝ
  hA₀ : 0 < A₀
  I₂ : ℝ
  hI₂ : 0 < I₂
  ε : ℝ
  hε : ε ≠ 0
  η₀ : ℝ
  hη₀ : 0 < η₀
  C₁ : ℝ
  hC₁ : 0 ≤ C₁
  C₂ : ℝ
  hC₂ : 0 ≤ C₂
  /-- Unperturbed conformal family areas `A_k(s, t)`, `A(s, 0)`, and `G(s) = ∫_M e^{sχ²} χ² dA`. -/
  A_k : ℕ → ℝ → ℝ → ℝ
  A0_s : ℝ → ℝ
  G : ℝ → ℝ
  hA_zero : A0_s 0 = A₀
  hG_zero : G 0 = I₂
  hA_deriv : HasDerivAt A0_s I₂ 0
  hG_cont_all : ContinuousOn G (Set.Icc (-η₀) η₀)
  hA0_cont_all : ContinuousOn A0_s (Set.Icc (-η₀) η₀)
  hA0_pos_all : ∀ s ∈ Set.Icc (-η₀) η₀, 0 < A0_s s
  hA_k_nonneg : ∀ k ≥ 1, ∀ s ∈ Set.Icc (-η₀) η₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ A_k k s t
  hA_k_le : ∀ k ≥ 1, ∀ s ∈ Set.Icc (-η₀) η₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, A_k k s t ≤ 4 * A₀
  hA_k_zero : ∀ k ≥ 1, ∀ s ∈ Set.Icc (-η₀) η₀, A_k k s 0 = A0_s s
  hA_k_cont : ∀ k ≥ 1,
    ContinuousOn (Function.uncurry (A_k k)) (Set.Icc (-η₀) η₀ ×ˢ Set.Icc (0 : ℝ) 1)
  hA_exp : ∀ η ∈ Set.Ioc (0 : ℝ) η₀, ∀ ρ > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ s ∈ Set.Icc (-η) η,
    |(k : ℝ) ^ (2 * r) * (A_k k s 1 - A0_s s) - (ε ^ 2 / 4) * G s| ≤ ρ
  hA_ends : ∀ η ∈ Set.Ioc (0 : ℝ) η₀, ∀ ρ > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    |Real.sqrt (A_k k η t) - Real.sqrt (A0_s η)| ≤ ρ ∧
    |Real.sqrt (A_k k (-η) t) - Real.sqrt (A0_s (-η))| ≤ ρ
  /-- The target existence proposition: "there exists a smooth bumpy conformal metric `g̃`
  within `C^r`-tolerance `ε₀` admitting a prime nondegenerate closed geodesic intersecting `U`". -/
  ExistsClosingMetric : Prop
  /-- **Contradiction Input (Props 3.1 + 3.2 + 3.3 + Lemma 4.1):**
  If `¬ ExistsClosingMetric`, then for every `η ∈ (0, η₀]` and every `k ≥ 1` there is a
  threshold `δ_* > 0` and a family of perturbed spectral functions `F_m` and areas `F̃_∞`
  satisfying the a.e. PDE inequality (5.1), Weyl convergence, and uniform convergence as `δ_w → 0⁺`. -/
  contradiction_families :
    ¬ ExistsClosingMetric →
    ∀ η ∈ Set.Ioc (0 : ℝ) η₀, ∀ k : ℕ, 1 ≤ k →
      ∃ (δ_star : ℝ) (_ : 0 < δ_star) (F_tilde : ℝ → ℝ → ℝ → ℝ),
        (∀ δ ∈ Set.Ioo (0 : ℝ) δ_star,
          ContinuousOn (Function.uncurry (F_tilde δ)) (Set.Icc (-η) η ×ˢ Set.Icc (0 : ℝ) 1)) ∧
        (∀ ρ > 0, ∃ δ₀ ∈ Set.Ioo (0 : ℝ) δ_star, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
          ∀ s ∈ Set.Icc (-η) η, ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |F_tilde δ s t - Real.sqrt (A_k k s t)| ≤ ρ) ∧
        (∀ δ ∈ Set.Ioo (0 : ℝ) δ_star,
          ∃ (M₀ : ℝ) (_ : 0 ≤ M₀) (F F_t F_s : ℕ → ℝ → ℝ → ℝ),
            (∀ m, Integrable (fun p : ℝ × ℝ => F_t m p.1 p.2)
              ((volume.restrict (Set.Ioc (-η) η)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1)))) ∧
            (∀ m, Integrable (fun p : ℝ × ℝ => (ε ^ 2 / (4 * (k : ℝ) ^ (2 * r))) * p.2 * F_s m p.1 p.2)
              ((volume.restrict (Set.Ioc (-η) η)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1)))) ∧
            (∀ m, Integrable (fun p : ℝ × ℝ => F m p.1 p.2)
              ((volume.restrict (Set.Ioc (-η) η)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1)))) ∧
            (∀ m, ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc (-η) η)).prod
                (volume.restrict (Set.Ioc (0 : ℝ) 1))),
              F_t m p.1 p.2
                ≤ (ε ^ 2 / (4 * (k : ℝ) ^ (2 * r))) * p.2 * F_s m p.1 p.2
                  + (C₁ / (k : ℝ) ^ (2 * r + 1) + C₂ * δ) * F m p.1 p.2) ∧
            (∀ m, ∀ᵐ s ∂(volume.restrict (Set.Ioc (-η) η)),
              ∫ t in (0 : ℝ)..1, F_t m s t = F m s 1 - F m s 0) ∧
            (∀ m, ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
              ∫ s in (-η)..η, F_s m s t = F m η t - F m (-η) t) ∧
            (∀ m, ∀ t ∈ ({(0 : ℝ), 1} : Set ℝ),
              AEStronglyMeasurable (fun s => F m s t) (volume.restrict (Set.uIoc (-η) η))) ∧
            (∀ m, ∀ s ∈ ({-η, η} : Set ℝ),
              AEStronglyMeasurable (fun t => F m s t) (volume.restrict (Set.uIoc (0 : ℝ) 1))) ∧
            (∀ m, ∀ s ∈ Set.uIoc (-η) η,
              AEStronglyMeasurable (fun t => F m s t) (volume.restrict (Set.uIoc (0 : ℝ) 1))) ∧
            (∀ m, AEStronglyMeasurable (fun s => ∫ t in (0 : ℝ)..1, F m s t)
              (volume.restrict (Set.uIoc (-η) η))) ∧
            (∀ m, ∀ s ∈ Set.Icc (-η) η, ∀ t ∈ Set.Icc (0 : ℝ) 1, |F m s t| ≤ M₀) ∧
            (∀ s ∈ Set.Icc (-η) η, ∀ t ∈ Set.Icc (0 : ℝ) 1,
              Tendsto (fun m => F m s t) atTop (𝓝 (F_tilde δ s t))))

/-- **Master Theorem 1.1(1) Assembly:**
Chaining `integrated_diff_ineq` → `limit1_weyl_dct` → `limit2_remove_bumpy` →
`limit3_high_frequency` → `limit4_contradiction` proves `I.ExistsClosingMetric`. -/
theorem theorem1_1_conformal_closing (I : Theorem1_1_PipelineInputs) :
    I.ExistsClosingMetric := by
  by_contra hneg
  -- Step A: For every `η ∈ (0, η₀]`, derive the post-Limit-3 inequality.
  have hlim3 : ∀ η ∈ Set.Ioc (0 : ℝ) I.η₀,
      (I.ε ^ 2 / 8) * ((1 / (2 * η)) * ∫ s in (-η)..η, I.G s / Real.sqrt (I.A0_s s))
        ≤ (I.ε ^ 2 / 8) * ((Real.sqrt (I.A0_s η) - Real.sqrt (I.A0_s (-η))) / (2 * η)) := by
    intro η hη_mem
    have hη_pos : 0 < η := hη_mem.1
    have hsub : Set.Icc (-η) η ⊆ Set.Icc (-I.η₀) I.η₀ :=
      Set.Icc_subset_Icc (by linarith [hη_mem.2]) hη_mem.2
    have hprod_sub : Set.Icc (-η) η ×ˢ Set.Icc (0 : ℝ) 1
        ⊆ Set.Icc (-I.η₀) I.η₀ ×ˢ Set.Icc (0 : ℝ) 1 :=
      Set.prod_mono hsub Set.Subset.rfl
    -- Apply Limit 3!
    apply limit3_high_frequency hη_pos I.hr I.hC₁
      (fun k hk s hs t ht => I.hA_k_nonneg k hk s (hsub hs) t ht)
      (fun s hs => I.hA0_pos_all s (hsub hs))
      (fun k hk => (I.hA_k_cont k hk).mono hprod_sub)
      (I.hA0_cont_all.mono hsub)
      (I.hG_cont_all.mono hsub)
      (I.hA_exp η hη_mem)
      (I.hA_ends η hη_mem)
    -- Prove equation (5.2) for each `k ≥ 1` via Fubini/FTC → Limit 1 → Limit 2.
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    obtain ⟨δ_star, _, F_tilde, hFt_cont, hunif, hfam⟩ :=
      I.contradiction_families hneg η hη_mem k hk
    have hlim2 := limit2_remove_bumpy hη_pos hk_pos I.hC₁ I.hC₂
      (r := I.r) (ε := I.ε) (A₀ := I.A₀) (δ_star := δ_star)
      (F_inf := fun s t => Real.sqrt (I.A_k k s t))
      hFt_cont
      (by
        change ContinuousOn (fun p : ℝ × ℝ => Real.sqrt (Function.uncurry (I.A_k k) p)) _
        exact ((I.hA_k_cont k hk).mono hprod_sub).sqrt)
      hunif
      (fun s hs t ht => by
        have hle := I.hA_k_le k hk s (hsub hs) t ht
        calc Real.sqrt (I.A_k k s t) ≤ Real.sqrt (4 * I.A₀) := Real.sqrt_le_sqrt hle
          _ = 2 * Real.sqrt I.A₀ := by
              rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
              norm_num)
      (fun δ hδ => by
        obtain ⟨M₀, _, F, F_t, F_s, hFt_i, hFs_i, hF_i, hpde, hFTC_t, hFTC_s,
          hFm_s, hFm_t, hFm_st, hFm_int, hbd, hcv⟩ := hfam δ hδ
        exact limit1_weyl_dct hη_pos hFm_s hFm_t hFm_st hFm_int hbd hcv
          (fun m => integrated_diff_ineq hη_pos (hFt_i m) (hFs_i m) (hF_i m)
            (hpde m) (hFTC_t m) (hFTC_s m)))
    -- Replace `A_k k s 0` with `A0_s s` on the LHS using `hA_k_zero`.
    have hcongr_lhs : ∫ s in (-η)..η, (Real.sqrt (I.A_k k s 1) - Real.sqrt (I.A_k k s 0))
        = ∫ s in (-η)..η, (Real.sqrt (I.A_k k s 1) - Real.sqrt (I.A0_s s)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [Set.uIcc_of_le (by linarith : -η ≤ η)] at hs
      rw [I.hA_k_zero k hk s (hsub hs)]
    rw [hcongr_lhs] at hlim2
    exact hlim2
  -- Step B: Apply Limit 4 (`η → 0⁺`) to obtain `False`!
  have hG_cont0 : ContinuousAt I.G 0 :=
    I.hG_cont_all.continuousAt (Icc_mem_nhds (by linarith [I.hη₀]) I.hη₀)
  have hint : ∀ η ∈ Set.Ioc (0 : ℝ) I.η₀,
      IntervalIntegrable (fun s => I.G s / Real.sqrt (I.A0_s s)) volume (-η) η := by
    intro η hη_mem
    have hsub : Set.Icc (-η) η ⊆ Set.Icc (-I.η₀) I.η₀ :=
      Set.Icc_subset_Icc (by linarith [hη_mem.2]) hη_mem.2
    have hc : ContinuousOn (fun s => I.G s / Real.sqrt (I.A0_s s)) (Set.uIcc (-η) η) := by
      rw [Set.uIcc_of_le (by linarith [hη_mem.1] : -η ≤ η)]
      exact (I.hG_cont_all.mono hsub).div (I.hA0_cont_all.mono hsub).sqrt
        fun s hs => (Real.sqrt_pos.mpr (I.hA0_pos_all s (hsub hs))).ne'
    exact hc.intervalIntegrable
  exact limit4_contradiction I.hA₀ I.hI₂ I.hε I.hη₀ I.hA_zero I.hG_zero
    I.hA_deriv hG_cont0 hint hlim3

/-- **Theorem 1.1(2) (`C^r` metric approximation by smooth metrics):**
If smooth metrics are dense in the `C^r` metric space and Theorem 1.1(1) holds for every
smooth metric, then the closing lemma holds for every `C^r` metric by the triangle inequality
with tolerance `ε₀ / 2 + ε₀ / 2 = ε₀`. -/
theorem theorem1_1_part2_approx {X : Type*} [PseudoMetricSpace X]
    {IsSmooth HasClosing : X → Prop}
    (hsmooth_dense : ∀ g : X, ∀ δ > 0, ∃ g' : X, IsSmooth g' ∧ dist g' g < δ)
    (hthm1 : ∀ g' : X, IsSmooth g' → ∀ δ > 0, ∃ g_tilde : X, IsSmooth g_tilde ∧ dist g_tilde g' < δ ∧ HasClosing g_tilde)
    (g : X) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ g_tilde : X, IsSmooth g_tilde ∧ dist g_tilde g < ε₀ ∧ HasClosing g_tilde := by
  obtain ⟨g', hg'_smooth, hg'_dist⟩ := hsmooth_dense g (ε₀ / 2) (half_pos hε₀)
  obtain ⟨g_tilde, hg_tilde_smooth, hg_tilde_dist, hg_tilde_close⟩ :=
    hthm1 g' hg'_smooth (ε₀ / 2) (half_pos hε₀)
  refine ⟨g_tilde, hg_tilde_smooth, ?_, hg_tilde_close⟩
  calc dist g_tilde g ≤ dist g_tilde g' + dist g' g := dist_triangle g_tilde g' g
    _ < ε₀ / 2 + ε₀ / 2 := add_lt_add hg_tilde_dist hg'_dist
    _ = ε₀ := add_halves ε₀

/-! ## Step 7: Corollaries 1.2, 1.3, and 1.4 -/

/-- **Corollary 1.2 (`C^r`-Generic Density in the Unit Tangent Bundle via Baire Category):**
In any Baire space `X` (covering `ℳ^r(M)` and conformal classes `[g]_r ≅ C^r(M, ℝ)` for
every `r ∈ {2, …, ∞}`), if `{𝒰_n}_{n : ℕ}` are open and dense sets corresponding to a
countable basis of `𝕊(TM)`, then `⋂ n, 𝒰_n` is residual (and dense) in `X`. -/
theorem corollary1_2_baire_generic_density {X : Type*} [TopologicalSpace X] [BaireSpace X]
    (𝒰 : ℕ → Set X)
    (hopen : ∀ n, IsOpen (𝒰 n))
    (hdense : ∀ n, Dense (𝒰 n)) :
    (⋂ n, 𝒰 n) ∈ residual X ∧ Dense (⋂ n, 𝒰 n) := by
  constructor
  · rw [countable_iInter_mem]
    intro n
    exact residual_of_dense_open (hopen n) (hdense n)
  · exact dense_iInter_of_isOpen hopen hdense

/-- **Corollary 1.3 (Exact-Orbit Closing Lemma — Corrected Pullback Norm Bound):**
For a linear pullback operator `φ_star` on a real normed space `E` of symmetric 2-tensors:
if `‖φ_star g - g‖ < ε₀ / 3`, `∀ h, ‖φ_star h‖ ≤ 2 * ‖h‖`, and `‖g̃ - g‖ < ε₀ / 3`, then
`‖φ_star g̃ - g‖ < ε₀`. -/
theorem corollary1_3_exact_orbit_norm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ_star : E →ₗ[ℝ] E) {g g_tilde : E} {ε₀ : ℝ}
    (hφ_g : ‖φ_star g - g‖ < ε₀ / 3)
    (hφ_op : ∀ h : E, ‖φ_star h‖ ≤ 2 * ‖h‖)
    (hg_tilde : ‖g_tilde - g‖ < ε₀ / 3) :
    ‖φ_star g_tilde - g‖ < ε₀ := by
  have hsplit : φ_star g_tilde - g = (φ_star g - g) + φ_star (g_tilde - g) := by
    rw [map_sub]; abel
  calc ‖φ_star g_tilde - g‖
      = ‖(φ_star g - g) + φ_star (g_tilde - g)‖ := by rw [hsplit]
    _ ≤ ‖φ_star g - g‖ + ‖φ_star (g_tilde - g)‖ := norm_add_le _ _
    _ ≤ ‖φ_star g - g‖ + 2 * ‖g_tilde - g‖ := by linarith [hφ_op (g_tilde - g)]
    _ < ε₀ / 3 + 2 * (ε₀ / 3) := by linarith
    _ = ε₀ := by ring

/-- **Corollary 1.4 (Jacobi–Maupertuis Energy Level Equivalence):**
For `E > V`, the kinetic Hamiltonian `K = (H_V - V) / (2 * (E - V))` satisfies
`K = 1 / 2 ↔ H_V = E`. -/
lemma maupertuis_energy_level_iff {H_val V_val E : ℝ} (hEV : V_val < E) :
    (H_val - V_val) / (2 * (E - V_val)) = 1 / 2 ↔ H_val = E := by
  have hpos : 0 < 2 * (E - V_val) := by linarith
  rw [div_eq_iff hpos.ne']
  constructor <;> intro h <;> linarith

/-- **Corollary 1.4 (Jacobi–Maupertuis Exact Differential Identity on `Σ_{V, E}`):**
On the energy hypersurface `{H_V = E}` (where `E > V`), the Fréchet derivative of the
Jacobi–Maupertuis kinetic Hamiltonian `K(z) = (H_V(z) - V(z)) / (2 * (E - V(z)))`
satisfies `dK = (1 / (2 * (E - V))) • dH_V` identically — the `dV` terms cancel exactly! -/
theorem maupertuis_differential_ratio {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {H_V V : Z → ℝ} {dH dV : Z →L[ℝ] ℝ} {z : Z} {E : ℝ}
    (hH : HasFDerivAt H_V dH z)
    (hV : HasFDerivAt V dV z)
    (hEV : V z < E)
    (hlevel : H_V z = E) :
    HasFDerivAt (fun x => (H_V x - V x) / (2 * (E - V x)))
      ((1 / (2 * (E - V z))) • dH) z := by
  have hden_ne : 2 * (E - V z) ≠ 0 := by linarith
  have hnum : HasFDerivAt (fun x => H_V x - V x) (dH - dV) z := hH.sub hV
  have hden : HasFDerivAt (fun x => 2 * (E - V x)) ((-2 : ℝ) • dV) z := by
    have h1 : HasFDerivAt (fun x => E - V x) (-dV) z := by
      have hsub : HasFDerivAt (fun x => E - V x) (0 - dV) z :=
        (hasFDerivAt_const E z).sub hV
      simpa only [zero_sub] using hsub
    have h2 : HasFDerivAt (fun x => (2 : ℝ) * (E - V x)) ((2 : ℝ) • (-dV)) z :=
      h1.const_mul (2 : ℝ)
    convert h2 using 1
    ext v; simp
  have hinv : HasFDerivAt (fun x => (2 * (E - V x))⁻¹)
      ((-((2 * (E - V z)) ^ 2)⁻¹) • ((-2 : ℝ) • dV)) z := by
    have hinv0 : HasDerivAt (fun t : ℝ => t⁻¹) (-((2 * (E - V z)) ^ 2)⁻¹) (2 * (E - V z)) := by
      have h := hasDerivAt_inv hden_ne
      simpa [div_eq_mul_inv] using h
    exact hinv0.comp_hasFDerivAt z hden
  have hprod : HasFDerivAt (fun x => (H_V x - V x) * (2 * (E - V x))⁻¹)
      ((H_V z - V z) • ((-((2 * (E - V z)) ^ 2)⁻¹) • ((-2 : ℝ) • dV))
        + (2 * (E - V z))⁻¹ • (dH - dV)) z := hnum.mul hinv
  have hfun : (fun x => (H_V x - V x) * (2 * (E - V x))⁻¹)
      = (fun x => (H_V x - V x) / (2 * (E - V x))) := by
    ext x; rw [div_eq_mul_inv]
  rw [hfun] at hprod
  convert hprod using 1
  ext v
  simp [hlevel]
  field_simp [hden_ne]
  ring

/-- **Corollary 1.4 (Conformal Perturbation → Potential Perturbation Identity):**
Setting `Ṽ := E - (E - V) * exp(w)` preserves supercriticality `Ṽ < E`, matches the
conformal Jacobi–Maupertuis metric `2(E - Ṽ) = exp(w) * (2(E - V))`, and satisfies
`Ṽ - V = -(E - V) * (exp(w) - 1)`. -/
lemma maupertuis_conformal_potential {E V w : ℝ} (hEV : V < E) :
    let V_tilde := E - (E - V) * Real.exp w
    V_tilde < E ∧
    2 * (E - V_tilde) = Real.exp w * (2 * (E - V)) ∧
    V_tilde - V = -(E - V) * (Real.exp w - 1) := by
  intro V_tilde
  refine ⟨?_, ?_, ?_⟩
  · have hpos : 0 < (E - V) * Real.exp w := mul_pos (by linarith) (Real.exp_pos w)
    linarith
  · simp only [V_tilde]; ring
  · simp only [V_tilde]; ring

/-- **Corollary 1.4(2) (Baire Generic Density Across All Supercritical Energy Levels):**
In a real normed Baire space `X` of potentials equipped with a continuous functional
`maxV : X → ℝ` satisfying `maxV (V + c • one) = maxV V + c` (addition of constants shifts
the maximum by `c`), let `{E_k}_{k : ℕ}` enumerate a countable set of energies (e.g. `ℚ`).
If for each `k, n`, `D k n ⊆ {V | maxV V < E k}` is open in `X` and dense in
`{V | maxV V < E k}`, then:
1. Every `D̃ k n := D k n ∪ {V | maxV V > E k}` is open and dense in `X`,
2. `ℛ := ⋂ k, ⋂ n, D̃ k n` is residual and dense in `X`, and
3. Every `V ∈ ℛ` belongs to `⋂ n, D k n` for EVERY `k` with `maxV V < E k`. -/
theorem corollary1_4_supercritical_baire {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [BaireSpace X]
    (maxV : X → ℝ) (hmaxV_cont : Continuous maxV)
    (one : X) (hmaxV_shift : ∀ (V : X) (c : ℝ), maxV (V + c • one) = maxV V + c)
    (E : ℕ → ℝ) (D : ℕ → ℕ → Set X)
    (hD_open : ∀ k n, IsOpen (D k n))
    (hD_dense_sub : ∀ k n, ∀ W : Set X, IsOpen W →
      (W ∩ {V : X | maxV V < E k}).Nonempty → (W ∩ D k n).Nonempty) :
    let D_tilde : ℕ → ℕ → Set X := fun k n => D k n ∪ {V : X | E k < maxV V}
    (∀ k n, IsOpen (D_tilde k n) ∧ Dense (D_tilde k n)) ∧
    (⋂ k, ⋂ n, D_tilde k n) ∈ residual X ∧
    Dense (⋂ k, ⋂ n, D_tilde k n) ∧
    (∀ V ∈ (⋂ k, ⋂ n, D_tilde k n), ∀ k, maxV V < E k → ∀ n, V ∈ D k n) := by
  intro D_tilde
  -- Step 1: Each `D_tilde k n` is open and dense in `X`.
  have hOD : ∀ k n, IsOpen (D_tilde k n) ∧ Dense (D_tilde k n) := by
    intro k n
    have hgt_open : IsOpen {V : X | E k < maxV V} :=
      isOpen_Ioi.preimage hmaxV_cont
    have hlt_open : IsOpen {V : X | maxV V < E k} :=
      isOpen_Iio.preimage hmaxV_cont
    refine ⟨(hD_open k n).union hgt_open, ?_⟩
    rw [dense_iff_inter_open]
    intro W hW hW_ne
    obtain ⟨V₀, hV₀⟩ := hW_ne
    rcases lt_trichotomy (maxV V₀) (E k) with hlt | heq | hgt
    · -- Case 1: `maxV V₀ < E k` → use density of `D k n` in `{maxV < E k}`.
      obtain ⟨V₁, hV₁W, hV₁D⟩ := hD_dense_sub k n W hW ⟨V₀, hV₀, hlt⟩
      exact ⟨V₁, hV₁W, Or.inl hV₁D⟩
    · -- Case 2: `maxV V₀ = E k` → nudge `V₀ + c • one ∈ W` with `c > 0`!
      have hcont_shift : Continuous (fun c : ℝ => V₀ + c • one) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hpre_open : IsOpen {c : ℝ | V₀ + c • one ∈ W} := hW.preimage hcont_shift
      have h0_mem : (0 : ℝ) ∈ {c : ℝ | V₀ + c • one ∈ W} := by simpa using hV₀
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_mem
      have hc_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos
      refine ⟨V₀ + (δ / 2) • one, hball hc_mem, Or.inr ?_⟩
      show E k < maxV (V₀ + (δ / 2) • one)
      rw [hmaxV_shift, heq]
      linarith
    · -- Case 3: `maxV V₀ > E k` → `V₀` itself lies in `{E k < maxV}`!
      exact ⟨V₀, hV₀, Or.inr hgt⟩
  -- Step 2: Countable intersection over `ℕ × ℕ` is residual and dense in `X`.
  have hpair_eq : (⋂ p : ℕ × ℕ, D_tilde p.1 p.2) = ⋂ k, ⋂ n, D_tilde k n := by
    ext V; simp
  have hres : (⋂ k, ⋂ n, D_tilde k n) ∈ residual X := by
    rw [← hpair_eq, countable_iInter_mem]
    intro p
    exact residual_of_dense_open (hOD p.1 p.2).1 (hOD p.1 p.2).2
  have hden : Dense (⋂ k, ⋂ n, D_tilde k n) := by
    rw [← hpair_eq]
    exact dense_iInter_of_isOpen (fun p => (hOD p.1 p.2).1) (fun p => (hOD p.1 p.2).2)
  -- Step 3: Membership conclusion on every supercritical level `maxV V < E k`.
  have hmem : ∀ V ∈ (⋂ k, ⋂ n, D_tilde k n), ∀ k, maxV V < E k → ∀ n, V ∈ D k n := by
    intro V hV k hlt n
    have hVkn : V ∈ D_tilde k n := by
      simp only [Set.mem_iInter] at hV
      exact hV k n
    rcases hVkn with hD | hgt
    · exact hD
    · exfalso; exact not_lt.mpr (le_of_lt hlt) hgt
  exact ⟨hOD, hres, hden, hmem⟩

end ClosingGeodesicsECH.Section5
