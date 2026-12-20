import ClosingGeodesicsECH.Section2_TorusRefraction
import ClosingGeodesicsECH.Section3_DerivativeSelection
import ClosingGeodesicsECH.Section3_ConformalBumpiness
import ClosingGeodesicsECH.Section3_FermiVariations
import ClosingGeodesicsECH.Section4_RefractionBound
import ClosingGeodesicsECH.Section4_IsothermalGeodesics
import ClosingGeodesicsECH.Section5_FourLimitsAndMain
import ClosingGeodesicsECH.Section5_LipschitzRademacher
import ClosingGeodesicsECH.Section5_AreaAsymptotics

/-!
# Master Assembly: Tightened End-to-End Theorem 1.1(1)

This module connects the strengthened modules directly into a single tightened master theorem
`theorem1_1_tightened_master`:

- **Zero area-asymptotic hypotheses (`hA_exp`, `hA_ends`, `hA_deriv`)**: all three are
  discharged internally from the concrete 2D isothermal area integral `area2D` via
  `Section5Area.area_expansion_order_2r`, `area_endpoints_uniform_conv`, and
  `area_zero_hasDerivAt`.
- **Zero measurability, joint-integrability, or 1D FTC hypotheses (`hFTC_t`, `hFTC_s`,
  `hFt_int`, `hFs_int`, `hF_int`, `hF_meas_*`)**: all are discharged internally from
  `LipschitzOnWith K (F m) Q_η` via 2D Rademacher + 1D Lipschitz FTC
  (`Section5Rademacher.lipschitz_family_limit1_weyl`).

The only remaining external inputs are the genuinely global textbook/published ingredients:
the ECH Weyl law (`[CGHR15]`) + uniform Lipschitzness of `F_m` (whose derivation from
conformality + monotonicity is itself proved in `Section5Rademacher.ech_conformal_lipschitz`),
and the global PDE inequality (5.1) arising from combining Proposition 3.2 (proved in
`Section3_DerivativeSelection`), Proposition 3.3 (algebra/Jacobi/Fermi/Baire proved in
`Section3_ConformalBumpiness` + `Section3_FermiVariations`), and Lemma 4.1 (isothermal ODE +
curvature bounds + `(r+1)`-fold IBP proved in `Section4_IsothermalGeodesics` +
`Section4_RefractionBound`).
-/

namespace ClosingGeodesicsECH.Master

open MeasureTheory Filter Topology Real NNReal
open ClosingGeodesicsECH.Section5
open ClosingGeodesicsECH.Section5Rademacher
open ClosingGeodesicsECH.Section5Area

/-- Helper: continuity of a parameterized 2D integral `(s, t) ↦ ∫_{-R}^R ∫_{-R}^R Φ(s, t, x, y) dy dx`
when `Φ` is continuous on the compact 4D box `[-η₀, η₀] × [0, 1] × [-R, R]²`. -/
lemma continuousOn_param_double_integral {η₀ R : ℝ} (hR : 0 < R)
    {Φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hΦ : ContinuousOn Φ ((Set.Icc (-η₀) η₀ ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ
      (Set.Icc (-R) R ×ˢ Set.Icc (-R) R))) :
    ContinuousOn
      (fun τ : ℝ × ℝ => ∫ x in (-R)..R, ∫ y in (-R)..R, Φ (τ, (x, y)))
      (Set.Icc (-η₀) η₀ ×ˢ Set.Icc (0 : ℝ) 1) := by
  set Q : Set (ℝ × ℝ) := Set.Icc (-η₀) η₀ ×ˢ Set.Icc (0 : ℝ) 1
  set S : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have hR_le : -R ≤ R := by linarith
  have hcomp : IsCompact (Q ×ˢ S) := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have hunif : UniformContinuousOn Φ (Q ×ˢ S) := hcomp.uniformContinuousOn_of_continuous hΦ
  have hslice : ∀ τ ∈ Q, ContinuousOn (fun p : ℝ × ℝ => Φ (τ, p)) S := fun τ hτ =>
    hΦ.comp (continuousOn_const.prodMk continuousOn_id) fun p hp => ⟨hτ, hp⟩
  rw [Metric.continuousOn_iff]
  intro τ₀ hτ₀ γ hγ
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (γ / (8 * R ^ 2)) (div_pos hγ (by positivity))
  refine ⟨δ, hδ_pos, fun τ hτ hdist => ?_⟩
  rw [Real.dist_eq, ← intervalIntegral.integral_sub
    (continuousOn_rect_outer_x hR (hslice τ hτ))
    (continuousOn_rect_outer_x hR (hslice τ₀ hτ₀))]
  have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun x => (∫ y in (-R)..R, Φ (τ, (x, y))) - (∫ y in (-R)..R, Φ (τ₀, (x, y)))) hR_le
  have h2 : (∫ x in (-R)..R, |(∫ y in (-R)..R, Φ (τ, (x, y))) - (∫ y in (-R)..R, Φ (τ₀, (x, y)))|)
      ≤ ∫ _ in (-R)..R, ((2 * R) * (γ / (8 * R ^ 2))) := by
    apply intervalIntegral.integral_mono_on hR_le
      ((continuousOn_rect_outer_x hR (hslice τ hτ)).sub
        (continuousOn_rect_outer_x hR (hslice τ₀ hτ₀))).abs intervalIntegrable_const
    intro x hx
    rw [← intervalIntegral.integral_sub
      (continuousOn_rect_slice_y hR (hslice τ hτ) hx)
      (continuousOn_rect_slice_y hR (hslice τ₀ hτ₀) hx)]
    have hi1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun y => Φ (τ, (x, y)) - Φ (τ₀, (x, y))) hR_le
    have hi2 : (∫ y in (-R)..R, |Φ (τ, (x, y)) - Φ (τ₀, (x, y))|)
        ≤ ∫ _ in (-R)..R, (γ / (8 * R ^ 2)) := by
      apply intervalIntegral.integral_mono_on hR_le
        ((continuousOn_rect_slice_y hR (hslice τ hτ) hx).sub
          (continuousOn_rect_slice_y hR (hslice τ₀ hτ₀) hx)).abs intervalIntegrable_const
      intro y hy
      have hpair : dist (τ, (x, y)) (τ₀, (x, y)) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
      have hlt := hδ (τ, (x, y)) ⟨hτ, ⟨hx, hy⟩⟩ (τ₀, (x, y)) ⟨hτ₀, ⟨hx, hy⟩⟩ hpair
      rw [Real.dist_eq] at hlt
      exact le_of_lt hlt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hi2
    linarith [show (R - -R) * (γ / (8 * R ^ 2)) = (2 * R) * (γ / (8 * R ^ 2)) by ring]
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  have hsimp : (R - -R) * ((2 * R) * (γ / (8 * R ^ 2))) = γ / 2 := by field_simp; ring
  linarith

/-- Minimal, tightened geometric inputs for Theorem 1.1(1) on a concrete 2D isothermal chart `[-R, R]²`.
Every area asymptotic (`hA_exp`, `hA_ends`, `hA_deriv`) and every Rademacher/FTC/integrability
condition is **proved automatically** inside `theorem1_1_tightened_master`! -/
structure TightenedClosingInputs where
  r : ℕ
  hr : 1 ≤ r
  R : ℝ
  hR : 0 < R
  A_out : ℝ
  hA_out : 0 ≤ A_out
  ε : ℝ
  hε : ε ≠ 0
  η₀ : ℝ
  hη₀ : 0 < η₀
  C₁ : ℝ
  hC₁ : 0 ≤ C₁
  C₂ : ℝ
  hC₂ : 0 ≤ C₂
  /-- Concrete cutoff `χ` and isothermal area density `J = e^φ` on `[-R, R]²`. -/
  χ : ℝ × ℝ → ℝ
  J : ℝ × ℝ → ℝ
  M_χ : ℝ
  M_J : ℝ
  M_g1 : ℝ
  M_g2 : ℝ
  m_A : ℝ
  hMχ : 0 ≤ M_χ
  hMJ : 0 ≤ M_J
  hMg1 : 0 ≤ M_g1
  hMg2 : 0 ≤ M_g2
  hmA : 0 < m_A
  hχ_cont : ContinuousOn χ (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)
  hJ_cont : ContinuousOn J (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)
  hχ_bd : ∀ p ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R, |χ p| ≤ M_χ
  hJ_bd : ∀ p ∈ Set.Icc (-R) R ×ˢ Set.Icc (-R) R, 0 ≤ J p ∧ J p ≤ M_J
  hI₂_pos : 0 < area2DI2 R χ J
  hA0_ge : ∀ s ∈ Set.Icc (-η₀) η₀, m_A ≤ area2DZero R A_out χ J s
  hA_k_le : ∀ k ≥ 1, ∀ s ∈ Set.Icc (-η₀) η₀, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    area2D R A_out ε r χ J k s t ≤ 4 * area2DZero R A_out χ J 0
  /-- Smoothness & boundary vanishing of `y ↦ e^{s χ²} χ J` and `y ↦ e^{s χ²} χ² J` (from `χ ∈ C_c^∞`). -/
  hg1_smooth : ∀ s ∈ Set.Icc (-η₀) η₀, ∀ x ∈ Set.Icc (-R) R,
    ContDiff ℝ (r + 1) (fun y => Real.exp (s * χ (x, y) ^ 2) * χ (x, y) * J (x, y))
  hg1_bnd : ∀ s ∈ Set.Icc (-η₀) η₀, ∀ x ∈ Set.Icc (-R) R, ∀ j < r + 1,
    iteratedDeriv j (fun y => Real.exp (s * χ (x, y) ^ 2) * χ (x, y) * J (x, y)) (-R) = 0 ∧
    iteratedDeriv j (fun y => Real.exp (s * χ (x, y) ^ 2) * χ (x, y) * J (x, y)) R = 0
  hg1_bd : ∀ s ∈ Set.Icc (-η₀) η₀, ∀ x ∈ Set.Icc (-R) R, ∀ y ∈ Set.Icc (-R) R,
    |iteratedDeriv (r + 1) (fun z => Real.exp (s * χ (x, z) ^ 2) * χ (x, z) * J (x, z)) y| ≤ M_g1
  hg2_smooth : ∀ s ∈ Set.Icc (-η₀) η₀, ∀ x ∈ Set.Icc (-R) R,
    ContDiff ℝ 1 (fun y => Real.exp (s * χ (x, y) ^ 2) * χ (x, y) ^ 2 * J (x, y))
  hg2_bnd : ∀ s ∈ Set.Icc (-η₀) η₀, ∀ x ∈ Set.Icc (-R) R,
    (Real.exp (s * χ (x, -R) ^ 2) * χ (x, -R) ^ 2 * J (x, -R)) = 0 ∧
    (Real.exp (s * χ (x, R) ^ 2) * χ (x, R) ^ 2 * J (x, R)) = 0
  hg2_bd : ∀ s ∈ Set.Icc (-η₀) η₀, ∀ x ∈ Set.Icc (-R) R, ∀ y ∈ Set.Icc (-R) R,
    |iteratedDeriv 1 (fun z => Real.exp (s * χ (x, z) ^ 2) * χ (x, z) ^ 2 * J (x, z)) y| ≤ M_g2
  /-- Target existence statement of Theorem 1.1(1). -/
  ExistsClosingMetric : Prop
  /-- **Minimal Global Input (ECH Weyl Law [CGHR15] + Uniformly Lipschitz `F_m` + a.e. PDE (5.1)):**
  Under `¬ ExistsClosingMetric`, for every `η ∈ (0, η₀]` and `k ≥ 1`, there exist a threshold
  `δ_* > 0`, bumpy-perturbed areas `F_tilde δ → √(area2D k)` uniformly as `δ → 0⁺`, and
  uniformly `K`-Lipschitz, uniformly bounded ECH spectral functions `F_m` converging pointwise
  to `F_tilde δ` and obeying (5.1) at almost every point of Fréchet differentiability. -/
  ech_lipschitz_families :
    ¬ ExistsClosingMetric →
    ∀ η ∈ Set.Ioc (0 : ℝ) η₀, ∀ k : ℕ, 1 ≤ k →
      ∃ (δ_star : ℝ) (_ : 0 < δ_star) (F_tilde : ℝ → ℝ → ℝ → ℝ),
        (∀ δ ∈ Set.Ioo (0 : ℝ) δ_star,
          ContinuousOn (Function.uncurry (F_tilde δ)) (Set.Icc (-η) η ×ˢ Set.Icc (0 : ℝ) 1)) ∧
        (∀ ρ > 0, ∃ δ₀ ∈ Set.Ioo (0 : ℝ) δ_star, ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
          ∀ s ∈ Set.Icc (-η) η, ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |F_tilde δ s t - Real.sqrt (area2D R A_out ε r χ J k s t)| ≤ ρ) ∧
        (∀ δ ∈ Set.Ioo (0 : ℝ) δ_star,
          ∃ (K : ℝ≥0) (M₀ : ℝ) (F : ℕ → ℝ × ℝ → ℝ),
            (∀ m, LipschitzOnWith K (F m) (Set.Icc (-η) η ×ˢ Set.Icc (0 : ℝ) 1)) ∧
            (∀ m, ∀ s ∈ Set.Icc (-η) η, ∀ t ∈ Set.Icc (0 : ℝ) 1, |F m (s, t)| ≤ M₀) ∧
            (∀ s ∈ Set.Icc (-η) η, ∀ t ∈ Set.Icc (0 : ℝ) 1,
              Tendsto (fun m => F m (s, t)) atTop (𝓝 (F_tilde δ s t))) ∧
            (∀ m, ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc (-η) η)).prod
                (volume.restrict (Set.Ioc (0 : ℝ) 1))),
              DifferentiableAt ℝ (F m) p →
                fderiv ℝ (F m) p (0, 1)
                  ≤ (ε ^ 2 / (4 * (k : ℝ) ^ (2 * r))) * p.2 * fderiv ℝ (F m) p (1, 0)
                    + (C₁ / (k : ℝ) ^ (2 * r + 1) + C₂ * δ) * F m p))

/-- **Tightened Master Theorem 1.1(1):**
Discharges ALL 2D area asymptotics (`area_expansion_order_2r`, `area_endpoints_uniform_conv`,
`area_zero_hasDerivAt`), ALL continuity of 2D parameterized integrals, and ALL 2D Rademacher /
1D Lipschitz FTC / measurability / joint-integrability steps automatically, proving
`I.ExistsClosingMetric`! -/
theorem theorem1_1_tightened_master (I : TightenedClosingInputs) :
    I.ExistsClosingMetric := by
  by_contra hneg
  set A₀ : ℝ := area2DZero I.R I.A_out I.χ I.J 0
  have hA₀_pos : 0 < A₀ :=
    lt_of_lt_of_le I.hmA (I.hA0_ge 0 ⟨by linarith [I.hη₀], I.hη₀.le⟩)
  have hR_le : -I.R ≤ I.R := by linarith [I.hR]
  set Box : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (Set.Icc (-I.η₀) I.η₀ ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (-I.R) I.R ×ˢ Set.Icc (-I.R) I.R)
  have hχ2 : ContinuousOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => I.χ z.2) Box :=
    I.hχ_cont.comp continuousOn_snd fun _ hz => hz.2
  have hJ2 : ContinuousOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => I.J z.2) Box :=
    I.hJ_cont.comp continuousOn_snd fun _ hz => hz.2
  have hs1 : ContinuousOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.1) Box :=
    (continuous_fst.comp continuous_fst).continuousOn
  have ht1 : ContinuousOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1.2) Box :=
    (continuous_snd.comp continuous_fst).continuousOn
  -- Continuity of `area2D k` on `[-η₀, η₀] × [0, 1]`, and of `area2DZero` and `area2DWeight` on `[-η₀, η₀]`.
  have hA_k_cont : ∀ k ≥ 1, ContinuousOn (Function.uncurry (area2D I.R I.A_out I.ε I.r I.χ I.J k))
      (Set.Icc (-I.η₀) I.η₀ ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro k _
    have hcos2 : ContinuousOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) => Real.cos ((k : ℝ) * z.2.2)) Box :=
      (Real.continuous_cos.comp (continuous_const.mul (continuous_snd.comp continuous_snd))).continuousOn
    have hΦ : ContinuousOn
        (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
          Real.exp (z.1.1 * I.χ z.2 ^ 2
            + z.1.2 * ((I.ε / (k : ℝ) ^ I.r) * I.χ z.2 * Real.cos ((k : ℝ) * z.2.2))) * I.J z.2)
        Box :=
      (Real.continuous_exp.comp_continuousOn
        ((hs1.mul (hχ2.pow 2)).add
          (ht1.mul ((continuousOn_const.mul hχ2).mul hcos2)))).mul hJ2
    have hdbl := continuousOn_param_double_integral I.hR hΦ
    exact continuousOn_const.add hdbl
  have hA0_cont : ContinuousOn (area2DZero I.R I.A_out I.χ I.J) (Set.Icc (-I.η₀) I.η₀) := by
    have h := (hA_k_cont 1 le_rfl).comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs => ⟨hs, ⟨le_rfl, zero_le_one⟩⟩
    exact h.congr fun s _ => by
      dsimp only [Function.comp_apply, Function.uncurry]
      exact (area2D_t_zero I.R I.A_out I.ε I.r I.χ I.J 1 s).symm
  have hG_cont : ContinuousOn (area2DWeight I.R I.χ I.J) (Set.Icc (-I.η₀) I.η₀) := by
    have hΦ : ContinuousOn
        (fun z : (ℝ × ℝ) × (ℝ × ℝ) => Real.exp (z.1.1 * I.χ z.2 ^ 2) * I.χ z.2 ^ 2 * I.J z.2)
        Box :=
      ((Real.continuous_exp.comp_continuousOn (hs1.mul (hχ2.pow 2))).mul (hχ2.pow 2)).mul hJ2
    have hdbl := continuousOn_param_double_integral I.hR hΦ
    have hcomp := hdbl.comp (continuousOn_id.prodMk (continuousOn_const (c := (0 : ℝ))))
      fun s hs => ⟨hs, ⟨le_rfl, zero_le_one⟩⟩
    exact hcomp
  have hA_k_nonneg : ∀ k ≥ 1, ∀ s ∈ Set.Icc (-I.η₀) I.η₀, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ area2D I.R I.A_out I.ε I.r I.χ I.J k s t := by
    intro k _ s _ t _
    unfold area2D
    have hint_nn : 0 ≤ ∫ x in (-I.R)..I.R, ∫ y in (-I.R)..I.R,
        Real.exp (s * I.χ (x, y) ^ 2
          + t * ((I.ε / (k : ℝ) ^ I.r) * I.χ (x, y) * Real.cos ((k : ℝ) * y))) * I.J (x, y) := by
      apply intervalIntegral.integral_nonneg hR_le
      intro x hx
      apply intervalIntegral.integral_nonneg hR_le
      intro y hy
      exact mul_nonneg (Real.exp_pos _).le (I.hJ_bd (x, y) ⟨hx, hy⟩).1
    linarith [I.hA_out]
  -- Derive post-Limit-3 inequality for every `η ∈ (0, η₀]` by chaining:
  -- Rademacher+Limit1 → Limit2 → AreaAsymptotics+Limit3!
  have hlim3 : ∀ η ∈ Set.Ioc (0 : ℝ) I.η₀,
      (I.ε ^ 2 / 8) * ((1 / (2 * η)) * ∫ s in (-η)..η,
          area2DWeight I.R I.χ I.J s / Real.sqrt (area2DZero I.R I.A_out I.χ I.J s))
        ≤ (I.ε ^ 2 / 8) * ((Real.sqrt (area2DZero I.R I.A_out I.χ I.J η)
            - Real.sqrt (area2DZero I.R I.A_out I.χ I.J (-η))) / (2 * η)) := by
    intro η hη_mem
    have hη_pos : 0 < η := hη_mem.1
    have hsub : Set.Icc (-η) η ⊆ Set.Icc (-I.η₀) I.η₀ :=
      Set.Icc_subset_Icc (by linarith [hη_mem.2]) hη_mem.2
    have hprod_sub : Set.Icc (-η) η ×ˢ Set.Icc (0 : ℝ) 1
        ⊆ Set.Icc (-I.η₀) I.η₀ ×ˢ Set.Icc (0 : ℝ) 1 :=
      Set.prod_mono hsub Set.Subset.rfl
    have hA_exp_η := area_expansion_order_2r (A_out := I.A_out) (ε := I.ε)
      I.hr I.hR hη_pos I.hMχ I.hMJ I.hMg1 I.hMg2
      I.hχ_cont I.hJ_cont I.hχ_bd I.hJ_bd
      (fun s hs => I.hg1_smooth s (hsub hs))
      (fun s hs => I.hg1_bnd s (hsub hs))
      (fun s hs => I.hg1_bd s (hsub hs))
      (fun s hs => I.hg2_smooth s (hsub hs))
      (fun s hs => I.hg2_bnd s (hsub hs))
      (fun s hs => I.hg2_bd s (hsub hs))
    have hA_ends_all := area_endpoints_uniform_conv (ε := I.ε)
      I.hr I.hR hη_pos I.hA_out I.hMχ I.hMJ I.hmA
      I.hχ_cont I.hJ_cont I.hχ_bd I.hJ_bd (fun s hs => I.hA0_ge s (hsub hs))
    have hA_ends_η : ∀ ρ > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |Real.sqrt (area2D I.R I.A_out I.ε I.r I.χ I.J k η t)
          - Real.sqrt (area2DZero I.R I.A_out I.χ I.J η)| ≤ ρ ∧
        |Real.sqrt (area2D I.R I.A_out I.ε I.r I.χ I.J k (-η) t)
          - Real.sqrt (area2DZero I.R I.A_out I.χ I.J (-η))| ≤ ρ := by
      intro ρ hρ
      obtain ⟨K, hK⟩ := hA_ends_all ρ hρ
      exact ⟨K, fun k hk t ht =>
        ⟨hK k hk η ⟨by linarith, le_rfl⟩ t ht, hK k hk (-η) ⟨le_rfl, by linarith⟩ t ht⟩⟩
    apply limit3_high_frequency hη_pos I.hr I.hC₁
      (fun k hk s hs t ht => hA_k_nonneg k hk s (hsub hs) t ht)
      (fun s hs => lt_of_lt_of_le I.hmA (I.hA0_ge s (hsub hs)))
      (fun k hk => (hA_k_cont k hk).mono hprod_sub)
      (hA0_cont.mono hsub)
      (hG_cont.mono hsub)
      hA_exp_η
      hA_ends_η
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
    obtain ⟨δ_star, _, F_tilde, hFt_cont, hunif, hfam⟩ :=
      I.ech_lipschitz_families hneg η hη_mem k hk
    have hlim2 := limit2_remove_bumpy hη_pos hk_pos I.hC₁ I.hC₂
      (r := I.r) (ε := I.ε) (A₀ := A₀) (δ_star := δ_star)
      (F_inf := fun s t => Real.sqrt (area2D I.R I.A_out I.ε I.r I.χ I.J k s t))
      hFt_cont
      (by
        change ContinuousOn (fun p : ℝ × ℝ =>
          Real.sqrt (Function.uncurry (area2D I.R I.A_out I.ε I.r I.χ I.J k) p)) _
        exact ((hA_k_cont k hk).mono hprod_sub).sqrt)
      hunif
      (fun s hs t ht => by
        calc Real.sqrt (area2D I.R I.A_out I.ε I.r I.χ I.J k s t)
            ≤ Real.sqrt (4 * A₀) := Real.sqrt_le_sqrt (I.hA_k_le k hk s (hsub hs) t ht)
          _ = 2 * Real.sqrt A₀ := by
              rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num)
      (fun δ hδ => by
        obtain ⟨K, M₀, F, hF_lip, hbd, hcv, hpde⟩ := hfam δ hδ
        exact lipschitz_family_limit1_weyl (F_inf := Function.uncurry (F_tilde δ))
          hη_pos hF_lip hbd hcv hpde)
    have hcongr : ∫ s in (-η)..η,
          (Real.sqrt (area2D I.R I.A_out I.ε I.r I.χ I.J k s 1)
            - Real.sqrt (area2D I.R I.A_out I.ε I.r I.χ I.J k s 0))
        = ∫ s in (-η)..η,
          (Real.sqrt (area2D I.R I.A_out I.ε I.r I.χ I.J k s 1)
            - Real.sqrt (area2DZero I.R I.A_out I.χ I.J s)) := by
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [area2D_t_zero]
    rw [hcongr] at hlim2
    exact hlim2
  -- Finally apply `area_zero_hasDerivAt` + `limit4_contradiction` to obtain `False`!
  have hG_zero : area2DWeight I.R I.χ I.J 0 = area2DI2 I.R I.χ I.J := by
    simp [area2DWeight, area2DI2]
  have hA_deriv : HasDerivAt (area2DZero I.R I.A_out I.χ I.J) (area2DI2 I.R I.χ I.J) 0 :=
    area_zero_hasDerivAt I.hR I.hMJ I.hχ_cont I.hJ_cont I.hχ_bd I.hJ_bd
  have hG_cont0 : ContinuousAt (area2DWeight I.R I.χ I.J) 0 :=
    hG_cont.continuousAt (Icc_mem_nhds (by linarith [I.hη₀]) I.hη₀)
  have hint : ∀ η ∈ Set.Ioc (0 : ℝ) I.η₀,
      IntervalIntegrable (fun s =>
        area2DWeight I.R I.χ I.J s / Real.sqrt (area2DZero I.R I.A_out I.χ I.J s)) volume (-η) η := by
    intro η hη_mem
    have hsub : Set.Icc (-η) η ⊆ Set.Icc (-I.η₀) I.η₀ :=
      Set.Icc_subset_Icc (by linarith [hη_mem.2]) hη_mem.2
    have hc : ContinuousOn
        (fun s => area2DWeight I.R I.χ I.J s / Real.sqrt (area2DZero I.R I.A_out I.χ I.J s))
        (Set.uIcc (-η) η) := by
      rw [Set.uIcc_of_le (by linarith [hη_mem.1] : -η ≤ η)]
      exact (hG_cont.mono hsub).div (hA0_cont.mono hsub).sqrt
        fun s hs => (Real.sqrt_pos.mpr (lt_of_lt_of_le I.hmA (I.hA0_ge s (hsub hs)))).ne'
    exact hc.intervalIntegrable
  exact limit4_contradiction hA₀_pos I.hI₂_pos I.hε I.hη₀ rfl hG_zero hA_deriv hG_cont0 hint hlim3

end ClosingGeodesicsECH.Master
