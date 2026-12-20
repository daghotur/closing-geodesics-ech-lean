import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Section 3: Simultaneous Derivative Selection (Proposition 3.2)

This module gives a complete, self-contained, zero-`sorry` Lean 4 proof of the
analytical core of Proposition 3.2 (Irie [Iri21, Lemma 3.4]):

If a function `c : E → ℝ` on a real normed vector space `E` is Fréchet differentiable
at `τ₀`, and on some neighborhood of `τ₀` takes values in finitely many functions
`a₁, …, a_J : E → ℝ` that are differentiable at `τ₀`, then there exists a **single**
index `i* : Fin J` such that simultaneously
  `a_{i*}(τ₀) = c(τ₀)`  and  `fderiv ℝ a_{i*} τ₀ = fderiv ℝ c τ₀`.
-/

namespace ClosingGeodesicsECH.Section3

open Filter Topology

/-- **Infinite-field hyperplane avoidance lemma.**
A vector space over `ℝ` cannot be covered by finitely many proper linear subspaces. -/
theorem exists_not_mem_finset_submodules {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (W : ι → Submodule ℝ E)
    (hproper : ∀ i ∈ s, W i ≠ ⊤) :
    ∃ v : E, ∀ i ∈ s, v ∉ W i := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    have hproper_s : ∀ i ∈ s, W i ≠ ⊤ := fun i hi => hproper i (Finset.mem_insert_of_mem hi)
    obtain ⟨u, hu⟩ := ih hproper_s
    by_cases hua : u ∉ W a
    · refine ⟨u, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hua
      · exact hu i his
    · push Not at hua
      have hWa : W a ≠ ⊤ := hproper a (Finset.mem_insert_self a s)
      obtain ⟨w, hw⟩ : ∃ w : E, w ∉ W a := by
        by_contra h
        push Not at h
        apply hWa
        ext x
        simp [h x]
      -- For each `i ∈ s`, at most one `r : ℝ` satisfies `r • u + w ∈ W i`.
      have huniq : ∀ i ∈ s, ∀ r₁ r₂ : ℝ,
          r₁ • u + w ∈ W i → r₂ • u + w ∈ W i → r₁ = r₂ := by
        intro i hi r₁ r₂ h1 h2
        by_contra hne
        have hdiff : (r₁ - r₂) • u ∈ W i := by
          have hsub : (r₁ • u + w) - (r₂ • u + w) ∈ W i := (W i).sub_mem h1 h2
          convert hsub using 1
          rw [sub_smul]
          abel
        have hinv : (r₁ - r₂)⁻¹ • ((r₁ - r₂) • u) ∈ W i := (W i).smul_mem _ hdiff
        rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hinv
        exact hu i hi hinv
      -- Collect the (at most `s.card`) bad scalars `r` in a finite set.
      let bad : Finset ℝ := s.biUnion fun i =>
        if h : ∃ r : ℝ, r • u + w ∈ W i then {Classical.choose h} else ∅
      obtain ⟨r, hr⟩ : ∃ r : ℝ, r ∉ bad := Infinite.exists_notMem_finset bad
      refine ⟨r • u + w, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · intro hmem
        have hru : r • u ∈ W i := (W i).smul_mem r hua
        have hwmem : w ∈ W i := by
          have := (W i).sub_mem hmem hru
          convert this using 1
          abel
        exact hw hwmem
      · intro hmem
        have hex : ∃ r' : ℝ, r' • u + w ∈ W i := ⟨r, hmem⟩
        have heq : r = Classical.choose hex :=
          huniq i his r (Classical.choose hex) hmem (Classical.choose_spec hex)
        apply hr
        rw [Finset.mem_biUnion]
        refine ⟨i, his, ?_⟩
        simp [hex, heq]

/-- **Proposition 3.2 (Simultaneous Derivative Selection).**
If `c : E → ℝ` and finitely many `a : Fin J → E → ℝ` are Fréchet differentiable at `τ₀`,
and `c τ ∈ {a i τ | i : Fin J}` for all `τ` in a neighborhood of `τ₀`, then a single index
`i* : Fin J` realizes both the value `c τ₀` and the full Fréchet derivative at `τ₀`. -/
theorem simultaneous_derivative_selection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : ℕ} {c : E → ℝ} {a : Fin J → E → ℝ}
    {Dc : E →L[ℝ] ℝ} {Da : Fin J → E →L[ℝ] ℝ} {τ₀ : E}
    (hc : HasFDerivAt c Dc τ₀)
    (ha : ∀ i : Fin J, HasFDerivAt (a i) (Da i) τ₀)
    (hspec : ∀ᶠ τ in 𝓝 τ₀, ∃ i : Fin J, c τ = a i τ) :
    ∃ i : Fin J, a i τ₀ = c τ₀ ∧ Da i = Dc := by
  classical
  -- Step 1: For every direction `v : E`, some index `i` matches both value and directional derivative.
  have hdir : ∀ v : E, ∃ i : Fin J, a i τ₀ = c τ₀ ∧ Da i v = Dc v := by
    intro v
    -- Define the sequence `τ n = τ₀ + (n + 1)⁻¹ • v → τ₀`.
    let t : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
    let τ : ℕ → E := fun n => τ₀ + t n • v
    have ht_pos : ∀ n, 0 < t n := fun n => inv_pos.mpr (by positivity)
    have ht_tendsto : Tendsto t atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hτ_tendsto : Tendsto τ atTop (𝓝 τ₀) := by
      have h1 : Tendsto (fun n => t n • v) atTop (𝓝 ((0 : ℝ) • v)) :=
        ht_tendsto.smul_const v
      simpa [τ] using tendsto_const_nhds.add h1
    have hev : ∀ᶠ n in atTop, ∃ i : Fin J, c (τ n) = a i (τ n) :=
      hτ_tendsto.eventually hspec
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    -- By pigeonhole on the finite type `Fin J`, some index `i` occurs infinitely often.
    let idx : ℕ → Fin J := fun n => Classical.choose (hN₀ (n + N₀) (Nat.le_add_left N₀ n))
    have hidx : ∀ n, c (τ (n + N₀)) = a (idx n) (τ (n + N₀)) :=
      fun n => Classical.choose_spec (hN₀ (n + N₀) (Nat.le_add_left N₀ n))
    obtain ⟨i, hi_inf_coe⟩ := Finite.exists_infinite_fiber idx
    have hi_inf : (idx ⁻¹' {i}).Infinite := Set.infinite_coe_iff.mp hi_inf_coe
    -- Extract a strictly increasing subsequence `φ : ℕ → ℕ` with `idx (φ k) = i`.
    have hfreq : ∀ M : ℕ, ∃ m ≥ M, c (τ m) = a i (τ m) := by
      intro M
      obtain ⟨n, hn_mem, hn_ge⟩ := hi_inf.exists_gt M
      refine ⟨n + N₀, by omega, ?_⟩
      have heq : idx n = i := hn_mem
      rw [← heq]
      exact hidx n
    -- Build a monotone extraction `φ : ℕ → ℕ` with `φ k ≥ k` and `c (τ (φ k)) = a i (τ (φ k))`.
    let φ : ℕ → ℕ := fun k => Classical.choose (hfreq k)
    have hφ_ge : ∀ k, k ≤ φ k := fun k => (Classical.choose_spec (hfreq k)).1
    have hφ_eq : ∀ k, c (τ (φ k)) = a i (τ (φ k)) := fun k => (Classical.choose_spec (hfreq k)).2
    have hφ_tendsto : Tendsto φ atTop atTop :=
      tendsto_atTop_mono hφ_ge tendsto_id
    have hτφ_tendsto : Tendsto (fun k => τ (φ k)) atTop (𝓝 τ₀) :=
      hτ_tendsto.comp hφ_tendsto
    -- Continuity forces `a i τ₀ = c τ₀`.
    have hval : a i τ₀ = c τ₀ := by
      have hc_lim : Tendsto (fun k => c (τ (φ k))) atTop (𝓝 (c τ₀)) :=
        hc.continuousAt.tendsto.comp hτφ_tendsto
      have ha_lim : Tendsto (fun k => a i (τ (φ k))) atTop (𝓝 (a i τ₀)) :=
        (ha i).continuousAt.tendsto.comp hτφ_tendsto
      have hc_lim' : Tendsto (fun k => a i (τ (φ k))) atTop (𝓝 (c τ₀)) := by
        simpa [hφ_eq] using hc_lim
      exact tendsto_nhds_unique ha_lim hc_lim'
    -- Differentiability along `t (φ k)` forces `Da i v = Dc v`.
    have hderiv_ray : ∀ {f : E → ℝ} {Df : E →L[ℝ] ℝ}, HasFDerivAt f Df τ₀ →
        Tendsto (fun k => (t (φ k))⁻¹ * (f (τ (φ k)) - f τ₀)) atTop (𝓝 (Df v)) := by
      intro f Df hf
      let g : ℝ → E := fun s => τ₀ + s • v
      have hg0 : g 0 = τ₀ := by simp [g]
      have hline : HasDerivAt g v 0 := by
        have h1 : HasDerivAt (fun s : ℝ => s • v) ((1 : ℝ) • v) 0 :=
          (hasDerivAt_id (0 : ℝ)).smul_const v
        rw [one_smul] at h1
        exact h1.const_add τ₀
      have hcomp : HasDerivAt (f ∘ g) (Df v) 0 :=
        HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := g) (l := f)
          (by rw [hg0]; exact hf) hline
      rw [hasDerivAt_iff_tendsto_slope_zero] at hcomp
      have htφ_ne : ∀ k, t (φ k) ≠ 0 := fun k => (ht_pos (φ k)).ne'
      have htφ_nhds : Tendsto (fun k => t (φ k)) atTop (𝓝[≠] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (ht_tendsto.comp hφ_tendsto) (Eventually.of_forall htφ_ne)
      have hres := hcomp.comp htφ_nhds
      refine hres.congr fun k => ?_
      simp [g, τ, smul_eq_mul]
    have hDc_lim := hderiv_ray hc
    have hDa_lim := hderiv_ray (ha i)
    have hDa_lim' : Tendsto (fun k => (t (φ k))⁻¹ * (c (τ (φ k)) - c τ₀)) atTop (𝓝 (Da i v)) := by
      convert hDa_lim using 1
      ext k
      rw [hφ_eq k, hval]
    exact ⟨i, hval, tendsto_nhds_unique hDa_lim' hDc_lim⟩
  -- Step 2: Apply hyperplane avoidance on the finite set `I₀ = {i | a i τ₀ = c τ₀}`.
  let I₀ : Finset (Fin J) := Finset.univ.filter (fun i => a i τ₀ = c τ₀)
  let W : Fin J → Submodule ℝ E := fun i => LinearMap.ker ((Da i - Dc).toLinearMap)
  by_contra hnone
  push Not at hnone
  have hproper : ∀ i ∈ I₀, W i ≠ ⊤ := by
    intro i hi htop
    have hval : a i τ₀ = c τ₀ := (Finset.mem_filter.mp hi).2
    apply hnone i hval
    ext v
    have hv : v ∈ W i := by rw [htop]; trivial
    have : (Da i - Dc) v = 0 := hv
    exact sub_eq_zero.mp this
  obtain ⟨v, hv⟩ := exists_not_mem_finset_submodules I₀ W hproper
  obtain ⟨i, hval, hdv⟩ := hdir v
  have hi : i ∈ I₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hval⟩
  apply hv i hi
  change (Da i - Dc) v = 0
  exact sub_eq_zero.mpr hdv

end ClosingGeodesicsECH.Section3
