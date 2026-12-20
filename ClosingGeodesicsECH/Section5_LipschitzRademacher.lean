import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import ClosingGeodesicsECH.Section5_FourLimitsAndMain

/-!
# Section 5 (Strengthening): ECH Uniform Lipschitzness and 2D Rademacher FTC

This module eliminates the manual integrability, measurability, and 1D FTC hypotheses
(`hFTC_t`, `hFTC_s`, `hFt_int`, `hFs_int`, `hF_int`, `hF_meas_*`) from Section 5 by
proving them directly from:

1. **ECH Conformality + Monotonicity (`ech_conformal_lipschitz`)**:
   If `c_m` obeys Proposition 3.1(2)–(4) (conformality, monotonicity, nonnegativity, and
   uniform Weyl bound `c_m(0) / √(4πm) ≤ M_c`) and `u(τ, x)` is uniformly Lipschitz and
   bounded in `τ ∈ Q_η`, then the normalized spectral functions
   `F_m(τ) := c_m(u(τ)) / √(4πm)` are **uniformly Lipschitz** and **uniformly bounded**
   on `Q_η = [-η, η] × [0, 1]` with explicit constants independent of `m`.

2. **2D Rademacher + 1D Lipschitz FTC (`lipschitz_2d_rademacher_integrated_ineq`)**:
   Using Mathlib's Rademacher theorem (`LipschitzWith.ae_differentiableAt`) and
   Lebesgue FTC for absolutely continuous functions
   (`LipschitzOnWith.absolutelyContinuousOnInterval`,
   `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`), ANY function `F : ℝ × ℝ → ℝ`
   that is `LipschitzOnWith K F ([-η, η] × [0, 1])` is a.e. Fréchet differentiable on
   `(-η, η) × (0, 1)`, has jointly integrable partial derivatives, satisfies 1D FTC on
   every vertical and horizontal slice, and therefore turns the a.e. PDE inequality (5.1)
   at points of differentiability directly into the integrated inequality of Section 5.

3. **Uniformly Lipschitz Limit 1 (`lipschitz_family_limit1_weyl`)**:
   Combines `lipschitz_2d_rademacher_integrated_ineq` with `Section5.limit1_weyl_dct`,
   so a uniformly Lipschitz, uniformly bounded sequence `F_m` converging pointwise to `F_inf`
   passes directly from the a.e. PDE inequality (5.1) to the post-Limit-1 inequality for `F_inf`.
-/

namespace ClosingGeodesicsECH.Section5Rademacher

open MeasureTheory Filter Topology Real NNReal
open ClosingGeodesicsECH.Section5

/-! ## Part 1: Uniform Lipschitzness & Uniform Boundedness of ECH Spectral Functions -/

/-- Elementary exponential bound: for `0 ≤ x ≤ R`, `exp(x) - 1 ≤ x * exp(R)`. -/
lemma exp_sub_one_le_mul_exp {x R : ℝ} (hx0 : 0 ≤ x) (hxR : x ≤ R) :
    Real.exp x - 1 ≤ x * Real.exp R := by
  have h1 : Real.exp x - 1 ≤ x * Real.exp x := by
    have hneg := Real.add_one_le_exp (-x)
    have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos x).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne'] at hmul
    linarith
  have h2 : x * Real.exp x ≤ x * Real.exp R :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxR) hx0
  linarith

/-- **Proposition 3.1(2)–(4) ⇒ Uniform Lipschitzness & Uniform Boundedness of `F_m`:**
Let `c : (M → ℝ) → ℝ` represent `c_m(Y, e^{u/2} λ₀)` obeying conformality
`c(u + Δ) = e^{Δ/2} c(u)`, monotonicity `u ≤ v → c(u) ≤ c(v)`, and `0 ≤ c(0) ≤ M₀`.
If `u : Q → M → ℝ` is uniformly `L`-Lipschitz and uniformly bounded by `B` on a set
`Q` of diameter at most `D`, then `τ ↦ c(u τ)` is uniformly bounded by `M₀ * e^{B/2}`
and Lipschitz on `Q` with constant `(L / 2) * e^{(B + L * D) / 2} * M₀`! -/
theorem ech_conformal_lipschitz {M Q_type : Type*} [PseudoMetricSpace Q_type]
    {c : (M → ℝ) → ℝ}
    (hc_conf : ∀ (Δ : ℝ) (u : M → ℝ), c (fun x => u x + Δ) = Real.exp (Δ / 2) * c u)
    (hc_mono : ∀ u v : M → ℝ, (∀ x, u x ≤ v x) → c u ≤ c v)
    (hc_nonneg : 0 ≤ c (fun _ => 0))
    {M₀ : ℝ} (hc_bound0 : c (fun _ => 0) ≤ M₀)
    {Q : Set Q_type} {u : Q_type → M → ℝ} {L B D : ℝ}
    (hL : 0 ≤ L)
    (hu_bound : ∀ τ ∈ Q, ∀ x : M, |u τ x| ≤ B)
    (hu_lip : ∀ τ₁ ∈ Q, ∀ τ₂ ∈ Q, ∀ x : M, |u τ₁ x - u τ₂ x| ≤ L * dist τ₁ τ₂)
    (hQ_diam : ∀ τ₁ ∈ Q, ∀ τ₂ ∈ Q, dist τ₁ τ₂ ≤ D) :
    (∀ τ ∈ Q, 0 ≤ c (u τ) ∧ c (u τ) ≤ M₀ * Real.exp (B / 2)) ∧
    (∀ τ₁ ∈ Q, ∀ τ₂ ∈ Q,
      |c (u τ₁) - c (u τ₂)|
        ≤ ((L / 2) * Real.exp ((B + L * D) / 2) * M₀) * dist τ₁ τ₂) := by
  have hM₀ : 0 ≤ M₀ := le_trans hc_nonneg hc_bound0
  have hbd : ∀ τ ∈ Q, 0 ≤ c (u τ) ∧ c (u τ) ≤ M₀ * Real.exp (B / 2) := by
    intro τ hτ
    constructor
    · have hlo : c (fun _ => (0 : ℝ) + (-B)) ≤ c (u τ) :=
        hc_mono _ _ fun x => by linarith [(abs_le.mp (hu_bound τ hτ x)).1]
      rw [hc_conf] at hlo
      exact le_trans (mul_nonneg (Real.exp_pos _).le hc_nonneg) hlo
    · have hhi : c (u τ) ≤ c (fun _ => (0 : ℝ) + B) :=
        hc_mono _ _ fun x => by linarith [(abs_le.mp (hu_bound τ hτ x)).2]
      rw [hc_conf] at hhi
      have h1 : Real.exp (B / 2) * c (fun _ => 0) ≤ Real.exp (B / 2) * M₀ :=
        mul_le_mul_of_nonneg_left hc_bound0 (Real.exp_pos _).le
      linarith
  have hlip : ∀ τ₁ ∈ Q, ∀ τ₂ ∈ Q,
      |c (u τ₁) - c (u τ₂)|
        ≤ ((L / 2) * Real.exp ((B + L * D) / 2) * M₀) * dist τ₁ τ₂ := by
    intro τ₁ hτ₁ τ₂ hτ₂
    have hone : ∀ a ∈ Q, ∀ b ∈ Q,
        c (u a) - c (u b) ≤ ((L / 2) * Real.exp ((B + L * D) / 2) * M₀) * dist a b := by
      intro a ha b hb
      set dab : ℝ := L * dist a b with hdab_def
      have hdab0 : 0 ≤ dab := mul_nonneg hL dist_nonneg
      have hdabD : dab ≤ L * D := mul_le_mul_of_nonneg_left (hQ_diam a ha b hb) hL
      have hle : c (u a) ≤ Real.exp (dab / 2) * c (u b) := by
        have h1 : c (u a) ≤ c (fun x => u b x + dab) :=
          hc_mono _ _ fun x => by linarith [(abs_le.mp (hu_lip a ha b hb x)).2]
        rwa [hc_conf] at h1
      have hsub : c (u a) - c (u b) ≤ (Real.exp (dab / 2) - 1) * c (u b) := by linarith
      have hexp : Real.exp (dab / 2) - 1 ≤ (dab / 2) * Real.exp (L * D / 2) :=
        exp_sub_one_le_mul_exp (by linarith) (by linarith)
      have hcb_nn : 0 ≤ c (u b) := (hbd b hb).1
      have hcb_le : c (u b) ≤ M₀ * Real.exp (B / 2) := (hbd b hb).2
      have hcomb : (dab / 2) * Real.exp (L * D / 2) * (M₀ * Real.exp (B / 2))
          = ((L / 2) * Real.exp ((B + L * D) / 2) * M₀) * dist a b := by
        rw [hdab_def, show (B + L * D) / 2 = B / 2 + L * D / 2 by ring, Real.exp_add]
        ring
      calc c (u a) - c (u b)
          ≤ (Real.exp (dab / 2) - 1) * c (u b) := hsub
        _ ≤ ((dab / 2) * Real.exp (L * D / 2)) * (M₀ * Real.exp (B / 2)) :=
            mul_le_mul hexp hcb_le hcb_nn (by positivity)
        _ = ((L / 2) * Real.exp ((B + L * D) / 2) * M₀) * dist a b := hcomb
    rw [abs_le]
    refine ⟨?_, hone τ₁ hτ₁ τ₂ hτ₂⟩
    have hsym := hone τ₂ hτ₂ τ₁ hτ₁
    rw [dist_comm] at hsym
    linarith
  exact ⟨hbd, hlip⟩

/-! ## Part 2: Global Clamped Extension and 2D Rademacher + 1D Lipschitz FTC -/

/-- Coordinatewise clamp onto `[a, b]`. -/
def clamp (a b x : ℝ) : ℝ := max a (min x b)

lemma clamp_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clamp a b x ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

lemma clamp_eq_self {a b x : ℝ} (hx : x ∈ Set.Icc a b) : clamp a b x = x := by
  unfold clamp
  rw [min_eq_left hx.2, max_eq_right hx.1]

lemma lipschitzWith_clamp (a b : ℝ) : LipschitzWith 1 (clamp a b) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, clamp]
  have h1 : |max a (min x b) - max a (min y b)| ≤ |min x b - min y b| := by
    rw [abs_le]; constructor <;>
      rcases max_cases a (min x b) with ⟨hmx, _⟩ | ⟨hmx, _⟩ <;>
      rcases max_cases a (min y b) with ⟨hmy, _⟩ | ⟨hmy, _⟩ <;>
      simp only [hmx, hmy] <;>
      linarith [le_abs_self (min x b - min y b), neg_le_abs (min x b - min y b)]
  have h2 : |min x b - min y b| ≤ |x - y| := by
    rw [abs_le]; constructor <;>
      rcases min_cases x b with ⟨hmx, _⟩ | ⟨hmx, _⟩ <;>
      rcases min_cases y b with ⟨hmy, _⟩ | ⟨hmy, _⟩ <;>
      simp only [hmx, hmy] <;>
      linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  exact le_trans h1 h2

/-- Global `1`-Lipschitz projection onto `[-η, η] × [0, 1]`. -/
def clampRect (η : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (clamp (-η) η p.1, clamp 0 1 p.2)

lemma clampRect_mem {η : ℝ} (hη : 0 < η) (p : ℝ × ℝ) :
    clampRect η p ∈ Set.Icc (-η) η ×ˢ Set.Icc (0 : ℝ) 1 :=
  ⟨clamp_mem_Icc (by linarith) p.1, clamp_mem_Icc (by norm_num) p.2⟩

lemma clampRect_eq_self {η : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ Set.Icc (-η) η ×ˢ Set.Icc (0 : ℝ) 1) :
    clampRect η p = p :=
  Prod.ext (clamp_eq_self hp.1) (clamp_eq_self hp.2)

lemma lipschitzWith_clampRect (η : ℝ) : LipschitzWith 1 (clampRect η) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  simp only [NNReal.coe_one, one_mul, Prod.dist_eq, clampRect]
  have h1 := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_clamp (-η) η)) p.1 q.1
  have h2 := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_clamp 0 1)) p.2 q.2
  simp only [NNReal.coe_one, one_mul] at h1 h2
  exact max_le (le_trans h1 (le_max_left _ _)) (le_trans h2 (le_max_right _ _))

/-- Helper: if `g : ℝ → ℝ` has derivative `L` at `x`, then the discrete difference quotients
`(n + 1) * (g(x + 1/(n + 1)) - g(x))` converge to `L` as `n → ∞`. -/
lemma tendsto_discrete_diff_quot {g : ℝ → ℝ} {L x : ℝ} (hg : HasDerivAt g L x) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (g (x + 1 / ((n : ℝ) + 1)) - g x)) atTop (𝓝 L) := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hg
  have hseq : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add hinv
    · refine Eventually.of_forall fun n => ?_
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ne_of_gt (by linarith)
  have hcomp := hslope.comp hseq
  refine hcomp.congr fun n => ?_
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left, one_div]
  field_simp

/-- Helper: if `g : ℝ × ℝ → ℝ` is Fréchet differentiable at `(s, t)`, then its horizontal
slice `s' ↦ g (s', t)` has derivative `fderiv ℝ g (s, t) (1, 0)` at `s`. -/
lemma hasDerivAt_fst_of_differentiableAt {g : ℝ × ℝ → ℝ} {s t : ℝ}
    (hg : DifferentiableAt ℝ g (s, t)) :
    HasDerivAt (fun s' : ℝ => g (s', t)) (fderiv ℝ g (s, t) (1, 0)) s :=
  hg.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))

/-- Helper: if `g : ℝ × ℝ → ℝ` is Fréchet differentiable at `(s, t)`, then its vertical
slice `t' ↦ g (s, t')` has derivative `fderiv ℝ g (s, t) (0, 1)` at `t`. -/
lemma hasDerivAt_snd_of_differentiableAt {g : ℝ × ℝ → ℝ} {s t : ℝ}
    (hg : DifferentiableAt ℝ g (s, t)) :
    HasDerivAt (fun t' : ℝ => g (s, t')) (fderiv ℝ g (s, t) (0, 1)) t :=
  hg.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))

/-- Helper: if `g : ℝ × ℝ → ℝ` is globally `K`-Lipschitz, then its vertical partial
derivative `p ↦ deriv (fun t' => g (p.1, t')) p.2` is integrable on any finite measure
absolutely continuous with respect to Lebesgue measure on `ℝ × ℝ` (here `volume.restrict s`). -/
lemma lipschitzWith_snd_deriv_integrable {g : ℝ × ℝ → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) {s : Set (ℝ × ℝ)}
    (hs_fin : volume s < ⊤) :
    Integrable (fun p : ℝ × ℝ => deriv (fun t' => g (p.1, t')) p.2) (volume.restrict s) := by
  have hhaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hfin : IsFiniteMeasure (volume.restrict s) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hs_fin⟩
  let G : ℕ → ℝ × ℝ → ℝ := fun n p =>
    ((n : ℝ) + 1) * (g (p.1, p.2 + 1 / ((n : ℝ) + 1)) - g p)
  have hG_bound : ∀ n p, ‖G n p‖ ≤ (K : ℝ) := by
    intro n p
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
    have hlip_p := (lipschitzWith_iff_dist_le_mul.mp hg) (p.1, p.2 + 1 / ((n : ℝ) + 1)) p
    have hdist_p : dist (p.1, p.2 + 1 / ((n : ℝ) + 1)) p = 1 / ((n : ℝ) + 1) := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos (one_div_pos.mpr hpos), max_eq_right (one_div_pos.mpr hpos).le]
    rw [Real.dist_eq, hdist_p] at hlip_p
    calc ((n : ℝ) + 1) * |g (p.1, p.2 + 1 / ((n : ℝ) + 1)) - g p|
        ≤ ((n : ℝ) + 1) * ((K : ℝ) * (1 / ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hlip_p hpos.le
      _ = (K : ℝ) := by field_simp
  have hG_lim : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict s),
      Tendsto (fun n => G n p) atTop (𝓝 (deriv (fun t' => g (p.1, t')) p.2)) := by
    filter_upwards [ae_restrict_of_ae hg.ae_differentiableAt] with ⟨x, y⟩ hdiff
    have hd := hasDerivAt_snd_of_differentiableAt hdiff
    rw [hd.deriv]
    exact tendsto_discrete_diff_quot hd
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => deriv (fun t' => g (p.1, t')) p.2)
      (volume.restrict s) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) hG_lim
    exact (continuous_const.mul
      ((hg.continuous.comp
        (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub
        hg.continuous)).aestronglyMeasurable
  refine Integrable.mono' (integrable_const (K : ℝ)) hmeas ?_
  filter_upwards [hG_lim] with p hp
  exact le_of_tendsto hp.norm (Eventually.of_forall fun n => hG_bound n p)

/-- Helper: if `g : ℝ × ℝ → ℝ` is globally `K`-Lipschitz, then its horizontal partial
derivative `p ↦ deriv (fun s' => g (s', p.2)) p.1` is measurable and a.e. bounded by `K`
on `volume.restrict s`. -/
lemma lipschitzWith_fst_deriv_meas_bound {g : ℝ × ℝ → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (s : Set (ℝ × ℝ)) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => deriv (fun s' => g (s', p.2)) p.1) (volume.restrict s) ∧
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict s), |deriv (fun s' => g (s', p.2)) p.1| ≤ (K : ℝ) := by
  have hhaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  let G : ℕ → ℝ × ℝ → ℝ := fun n p =>
    ((n : ℝ) + 1) * (g (p.1 + 1 / ((n : ℝ) + 1), p.2) - g p)
  have hG_bound : ∀ n p, |G n p| ≤ (K : ℝ) := by
    intro n p
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [abs_mul, abs_of_pos hpos]
    have hlip_p := (lipschitzWith_iff_dist_le_mul.mp hg) (p.1 + 1 / ((n : ℝ) + 1), p.2) p
    have hdist_p : dist (p.1 + 1 / ((n : ℝ) + 1), p.2) p = 1 / ((n : ℝ) + 1) := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos (one_div_pos.mpr hpos), max_eq_left (one_div_pos.mpr hpos).le]
    rw [Real.dist_eq, hdist_p] at hlip_p
    calc ((n : ℝ) + 1) * |g (p.1 + 1 / ((n : ℝ) + 1), p.2) - g p|
        ≤ ((n : ℝ) + 1) * ((K : ℝ) * (1 / ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hlip_p hpos.le
      _ = (K : ℝ) := by field_simp
  have hG_lim : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict s),
      Tendsto (fun n => G n p) atTop (𝓝 (deriv (fun s' => g (s', p.2)) p.1)) := by
    filter_upwards [ae_restrict_of_ae hg.ae_differentiableAt] with ⟨x, y⟩ hdiff
    have hd := hasDerivAt_fst_of_differentiableAt hdiff
    rw [hd.deriv]
    exact tendsto_discrete_diff_quot hd
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) hG_lim, ?_⟩
  · exact (continuous_const.mul
      ((hg.continuous.comp
        ((continuous_fst.add continuous_const).prodMk continuous_snd)).sub
        hg.continuous)).aestronglyMeasurable
  · filter_upwards [hG_lim] with p hp
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hp)
      (Eventually.of_forall fun n => hG_bound n p)

/-- **2D Rademacher + 1D Lipschitz FTC → Integrated Differential Inequality (Section 5):**
Let `F : ℝ × ℝ → ℝ` be `LipschitzOnWith K F ([-η, η] × [0, 1])`.
Then **without any manual integrability, measurability, or FTC assumptions**:
if at almost every point `p = (s, t) ∈ (-η, η) × (0, 1)` where `F` is Fréchet
differentiable we have the PDE inequality (5.1)
`fderiv ℝ F p (0, 1) ≤ α * p.2 * fderiv ℝ F p (1, 0) + β * F p`,
then `F` automatically obeys the integrated boundary inequality of Section 5! -/
theorem lipschitz_2d_rademacher_integrated_ineq {η α β : ℝ} {K : ℝ≥0} (hη : 0 < η)
    {F : ℝ × ℝ → ℝ}
    (hF_lip : LipschitzOnWith K F (Set.Icc (-η) η ×ˢ Set.Icc (0 : ℝ) 1))
    (hpde : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc (-η) η)).prod
        (volume.restrict (Set.Ioc (0 : ℝ) 1))),
      DifferentiableAt ℝ F p →
        fderiv ℝ F p (0, 1) ≤ α * p.2 * fderiv ℝ F p (1, 0) + β * F p) :
    (1 / (2 * η)) * (∫ s in (-η)..η, (F (s, 1) - F (s, 0)))
      ≤ α * (∫ t in (0 : ℝ)..1, t * ((F (η, t) - F (-η, t)) / (2 * η)))
        + β * ((1 / (2 * η)) * (∫ s in (-η)..η, ∫ t in (0 : ℝ)..1, F (s, t))) := by
  set μ_s : Measure ℝ := volume.restrict (Set.Ioc (-η) η)
  set μ_t : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  set μ : Measure (ℝ × ℝ) := μ_s.prod μ_t
  set Q : Set (ℝ × ℝ) := Set.Icc (-η) η ×ˢ Set.Icc (0 : ℝ) 1
  set Q_open : Set (ℝ × ℝ) := Set.Ioo (-η) η ×ˢ Set.Ioo (0 : ℝ) 1
  set S_ioc : Set (ℝ × ℝ) := Set.Ioc (-η) η ×ˢ Set.Ioc (0 : ℝ) 1
  have hη_le : -η ≤ η := by linarith
  have h01_le : (0 : ℝ) ≤ 1 := by norm_num
  -- 1. Build the globally `K`-Lipschitz clamped extension `F_ext`.
  let F_ext : ℝ × ℝ → ℝ := fun p => F (clampRect η p)
  have hF_ext_lip : LipschitzWith K F_ext := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro p q
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hF_lip)
      (clampRect η p) (clampRect_mem hη p) (clampRect η q) (clampRect_mem hη q)
    have h2 := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_clampRect η)) p q
    simp only [NNReal.coe_one, one_mul] at h2
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
  have hF_ext_eq : ∀ p ∈ Q, F_ext p = F p := fun p hp => by
    simp only [F_ext, clampRect_eq_self hp]
  have hQ_open_sub : Q_open ⊆ Q :=
    Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have hQ_open_isOpen : IsOpen Q_open := isOpen_Ioo.prod isOpen_Ioo
  have hμ_eq : μ = volume.restrict S_ioc := by
    simp only [μ, μ_s, μ_t, S_ioc, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hS_fin : volume S_ioc < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp [Real.volume_Ioc]
  have hμ_fin : IsFiniteMeasure μ := by
    rw [hμ_eq]; exact ⟨by simpa [Measure.restrict_apply_univ] using hS_fin⟩
  have hμ_Q_open : ∀ᵐ p : ℝ × ℝ ∂μ, p ∈ Q_open := by
    rw [hμ_eq, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    have h1 : ∀ᵐ s : ℝ, s ∈ Set.Ioc (-η) η → s ∈ Set.Ioo (-η) η := by
      have hne : ∀ᵐ s : ℝ, s ≠ η := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with s hne hs
      exact ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩
    have h2 : ∀ᵐ t : ℝ, t ∈ Set.Ioc (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 := by
      have hne : ∀ᵐ t : ℝ, t ≠ (1 : ℝ) := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with t hne ht
      exact ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
    have hfst : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume : Measure ℝ)),
        p.1 ∈ Set.Ioc (-η) η → p.1 ∈ Set.Ioo (-η) η :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h1
    have hsnd : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume : Measure ℝ)),
        p.2 ∈ Set.Ioc (0 : ℝ) 1 → p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h2
    rw [Measure.volume_eq_prod]
    filter_upwards [hfst, hsnd] with p hp1 hp2 hp
    exact ⟨hp1 hp.1, hp2 hp.2⟩
  -- 2. Apply Mathlib's 2D Rademacher theorem to `F_ext` and transfer to `F` on `Q_open`!
  have hRad_ext : ∀ᵐ p : ℝ × ℝ ∂μ, DifferentiableAt ℝ F_ext p := by
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]; infer_instance
    rw [hμ_eq]
    exact ae_restrict_of_ae hF_ext_lip.ae_differentiableAt
  have hRad_F : ∀ᵐ p : ℝ × ℝ ∂μ,
      p ∈ Q_open ∧ DifferentiableAt ℝ F p ∧ fderiv ℝ F p = fderiv ℝ F_ext p := by
    filter_upwards [hμ_Q_open, hRad_ext] with p hp_open hdiff_ext
    have hev : F =ᶠ[𝓝 p] F_ext := by
      filter_upwards [hQ_open_isOpen.mem_nhds hp_open] with q hq
      exact (hF_ext_eq q (hQ_open_sub hq)).symm
    refine ⟨hp_open, hev.differentiableAt_iff.mpr hdiff_ext, hev.fderiv_eq⟩
  -- 3. Define 1D partial derivatives `F_s` and `F_t`, which match `F_ext` a.e.
  let F_s : ℝ → ℝ → ℝ := fun s t => deriv (fun s' => F (s', t)) s
  let F_t : ℝ → ℝ → ℝ := fun s t => deriv (fun t' => F (s, t')) t
  have hpartials : ∀ᵐ p : ℝ × ℝ ∂μ,
      F_s p.1 p.2 = fderiv ℝ F p (1, 0) ∧ F_t p.1 p.2 = fderiv ℝ F p (0, 1) ∧
      F_s p.1 p.2 = deriv (fun s' => F_ext (s', p.2)) p.1 ∧
      F_t p.1 p.2 = deriv (fun t' => F_ext (p.1, t')) p.2 := by
    filter_upwards [hRad_ext, hRad_F] with ⟨s, t⟩ hdiff_ext ⟨_, hdiff, hfd_eq⟩
    refine ⟨(hasDerivAt_fst_of_differentiableAt hdiff).deriv,
      (hasDerivAt_snd_of_differentiableAt hdiff).deriv, ?_, ?_⟩
    · dsimp only [F_s]
      rw [(hasDerivAt_fst_of_differentiableAt hdiff).deriv,
        (hasDerivAt_fst_of_differentiableAt hdiff_ext).deriv, hfd_eq]
    · dsimp only [F_t]
      rw [(hasDerivAt_snd_of_differentiableAt hdiff).deriv,
        (hasDerivAt_snd_of_differentiableAt hdiff_ext).deriv, hfd_eq]
  -- 4. Joint integrability of `F`, `F_t`, and `α * p.2 * F_s` on `μ` via the helper lemmas!
  have hF_int : Integrable (fun p : ℝ × ℝ => F p) μ := by
    have hcomp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF_ext_lip.continuous.continuousOn
    have hF_ext_int : Integrable F_ext μ := by
      refine Integrable.mono' (integrable_const M) hF_ext_lip.continuous.aestronglyMeasurable ?_
      filter_upwards [hμ_Q_open] with p hp
      exact hM p (hQ_open_sub hp)
    refine hF_ext_int.congr ?_
    filter_upwards [hμ_Q_open] with p hp
    exact hF_ext_eq p (hQ_open_sub hp)
  have hFt_int : Integrable (fun p : ℝ × ℝ => F_t p.1 p.2) μ := by
    have h1 : Integrable (fun p : ℝ × ℝ => deriv (fun t' => F_ext (p.1, t')) p.2) μ := by
      rw [hμ_eq]
      exact lipschitzWith_snd_deriv_integrable hF_ext_lip hS_fin
    refine h1.congr ?_
    filter_upwards [hpartials] with p hp
    exact hp.2.2.2.symm
  have hFs_int : Integrable (fun p : ℝ × ℝ => α * p.2 * F_s p.1 p.2) μ := by
    obtain ⟨hFs_ext_meas, hFs_ext_bd⟩ := lipschitzWith_fst_deriv_meas_bound hF_ext_lip S_ioc
    rw [← hμ_eq] at hFs_ext_meas hFs_ext_bd
    have hFs_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => F_s p.1 p.2) μ :=
      hFs_ext_meas.congr (by filter_upwards [hpartials] with p hp; exact hp.2.2.1.symm)
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => α * p.2 * F_s p.1 p.2) μ :=
      (continuous_const.mul continuous_snd).aestronglyMeasurable.mul hFs_meas
    refine Integrable.mono' (integrable_const (|α| * (K : ℝ))) hm ?_
    filter_upwards [hμ_Q_open, hpartials, hFs_ext_bd] with p hp hpart hbd_ext
    rw [hpart.2.2.1, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp.2.1]
    have h1 : |α| * p.2 ≤ |α| * 1 := mul_le_mul_of_nonneg_left hp.2.2.le (abs_nonneg α)
    calc |α| * p.2 * |deriv (fun s' => F_ext (s', p.2)) p.1|
        ≤ (|α| * 1) * (K : ℝ) := mul_le_mul h1 hbd_ext (abs_nonneg _)
          (mul_nonneg (abs_nonneg α) zero_le_one)
      _ = |α| * (K : ℝ) := by ring
  -- 5. 1D FTC on EVERY vertical and horizontal slice via Mathlib's `AbsolutelyContinuousOnInterval`!
  have hFTC_t : ∀ᵐ s ∂μ_s, ∫ t in (0 : ℝ)..1, F_t s t = F (s, 1) - F (s, 0) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun s hs => ?_
    have hs_mem : s ∈ Set.Icc (-η) η := Set.Ioc_subset_Icc_self hs
    have hlip_t : LipschitzOnWith K (fun t : ℝ => F (s, t)) (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le h01_le, lipschitzOnWith_iff_dist_le_mul]
      intro t₁ ht₁ t₂ ht₂
      have h := (lipschitzOnWith_iff_dist_le_mul.mp hF_lip) (s, t₁) ⟨hs_mem, ht₁⟩ (s, t₂) ⟨hs_mem, ht₂⟩
      simpa [Prod.dist_eq] using h
    exact hlip_t.absolutelyContinuousOnInterval.integral_deriv_eq_sub
  have hFTC_s : ∀ᵐ t ∂μ_t, ∫ s in (-η)..η, F_s s t = F (η, t) - F (-η, t) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun t ht => ?_
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
    have hlip_s : LipschitzOnWith K (fun s : ℝ => F (s, t)) (Set.uIcc (-η) η) := by
      rw [Set.uIcc_of_le hη_le, lipschitzOnWith_iff_dist_le_mul]
      intro s₁ hs₁ s₂ hs₂
      have h := (lipschitzOnWith_iff_dist_le_mul.mp hF_lip) (s₁, t) ⟨hs₁, ht_mem⟩ (s₂, t) ⟨hs₂, ht_mem⟩
      simpa [Prod.dist_eq] using h
    exact hlip_s.absolutelyContinuousOnInterval.integral_deriv_eq_sub
  -- 6. Apply `Section5.integrated_diff_ineq`!
  have hpde' : ∀ᵐ p : ℝ × ℝ ∂μ, F_t p.1 p.2 ≤ α * p.2 * F_s p.1 p.2 + β * F p := by
    filter_upwards [hRad_F, hpartials, hpde] with p ⟨_, hdiff, _⟩ ⟨hFs_eq, hFt_eq, _, _⟩ hpde_p
    rw [hFs_eq, hFt_eq]
    exact hpde_p hdiff
  exact integrated_diff_ineq (F := fun s t => F (s, t)) (F_t := F_t) (F_s := F_s)
    hη hFt_int hFs_int hF_int hpde' hFTC_t hFTC_s

/-- **Combined Rademacher + Weyl Limit 1 for a Uniformly Lipschitz Sequence `F_m`:**
If `F : ℕ → ℝ × ℝ → ℝ` is uniformly `K`-Lipschitz and uniformly bounded by `M₀` on
`Q_η = [-η, η] × [0, 1]`, obeys the a.e. PDE inequality (5.1) at points of Fréchet
differentiability, and converges pointwise to `F_inf`, then `F_inf` satisfies the
post-Limit-1 integrated inequality — with ZERO manual measurability, integrability, or
1D FTC hypotheses! -/
theorem lipschitz_family_limit1_weyl {η α β M₀ : ℝ} {K : ℝ≥0} (hη : 0 < η)
    {F : ℕ → ℝ × ℝ → ℝ} {F_inf : ℝ × ℝ → ℝ}
    (hF_lip : ∀ m, LipschitzOnWith K (F m) (Set.Icc (-η) η ×ˢ Set.Icc (0 : ℝ) 1))
    (hbound : ∀ m, ∀ s ∈ Set.Icc (-η) η, ∀ t ∈ Set.Icc (0 : ℝ) 1, |F m (s, t)| ≤ M₀)
    (hconv : ∀ s ∈ Set.Icc (-η) η, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun m => F m (s, t)) atTop (𝓝 (F_inf (s, t))))
    (hpde : ∀ m, ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc (-η) η)).prod
        (volume.restrict (Set.Ioc (0 : ℝ) 1))),
      DifferentiableAt ℝ (F m) p →
        fderiv ℝ (F m) p (0, 1) ≤ α * p.2 * fderiv ℝ (F m) p (1, 0) + β * F m p) :
    (1 / (2 * η)) * (∫ s in (-η)..η, (F_inf (s, 1) - F_inf (s, 0)))
      ≤ α * (∫ t in (0 : ℝ)..1, t * ((F_inf (η, t) - F_inf (-η, t)) / (2 * η)))
        + β * ((1 / (2 * η)) * (∫ s in (-η)..η, ∫ t in (0 : ℝ)..1, F_inf (s, t))) := by
  have hη_le : -η ≤ η := by linarith
  have h01_le : (0 : ℝ) ≤ 1 := by norm_num
  have hcont : ∀ m, ContinuousOn (Function.uncurry fun s t => F m (s, t))
      (Set.Icc (-η) η ×ˢ Set.Icc (0 : ℝ) 1) := fun m => (hF_lip m).continuousOn
  exact limit1_weyl_dct (F := fun m s t => F m (s, t)) (F_inf := fun s t => F_inf (s, t))
    hη
    (fun m t ht => by
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
        rcases ht with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
      rw [Set.uIoc_of_le hη_le]
      exact (continuousOn_slice_s hη (hcont m) ht_mem).aestronglyMeasurable)
    (fun m s hs => by
      have hs_mem : s ∈ Set.Icc (-η) η := by
        rcases hs with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
      rw [Set.uIoc_of_le h01_le]
      exact (continuousOn_slice_t (hcont m) hs_mem).aestronglyMeasurable)
    (fun m s hs => by
      rw [Set.uIoc_of_le hη_le] at hs
      rw [Set.uIoc_of_le h01_le]
      exact (continuousOn_slice_t (hcont m) (Set.Ioc_subset_Icc_self hs)).aestronglyMeasurable)
    (fun m => by
      rw [Set.uIoc_of_le hη_le]
      exact (continuousOn_integral_t hη (hcont m)).aestronglyMeasurable)
    hbound hconv
    (fun m => lipschitz_2d_rademacher_integrated_ineq hη (hF_lip m) (hpde m))

end ClosingGeodesicsECH.Section5Rademacher
