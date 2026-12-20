# Lean 4 Companion Verification (`ClosingGeodesicsECH`)

Machine-checked Lean 4 (`v4.37.1`) + Mathlib4 formalization accompanying:

> Artem Miroshnikov, *The $C^\infty$ Closing Lemma in the Unit Tangent Bundle of Closed Riemannian Surfaces via Two-Parameter ECH*

## Verification Summary

| Metric | Value |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.37.1` |
| Mathlib4 revision | `v4.37.1` (pinned in `lakefile.toml` & `lake-manifest.json`) |
| Total lines | **5,611** (10 substantive modules + 29-line root importer) |
| Verified declarations | **90** (**59 `theorem`s** + **31 `lemma`s**) |
| `sorry` count | **0** |
| Custom `axiom` count | **0** |
| Allowed axioms (`#print axioms`) | `propext`, `Classical.choice`, `Quot.sound` |

## Build & Axiom Audit

```bash
lake exe cache get   # optional: download prebuilt Mathlib4 cache
lake build
```

To audit that the master theorem depends only on Lean's standard logical axioms and contains no `sorry` or hidden postulates:

```bash
lake env lean --stdin <<'EOF'
import ClosingGeodesicsECH
#print axioms ClosingGeodesicsECH.Master.theorem1_1_tightened_master
EOF
```

Expected output:
```text
'ClosingGeodesicsECH.Master.theorem1_1_tightened_master' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Module-by-Module Index

| Module | Lines | Theorems / Lemmas | Paper Coverage & Key Verified Declarations |
|---|---:|---:|---|
| [`ClosingGeodesicsECH.lean`](ClosingGeodesicsECH.lean) | 29 | — | Root library importer (`ClosingGeodesicsECH`) |
| [`Section2_TorusRefraction.lean`](ClosingGeodesicsECH/Section2_TorusRefraction.lean) | 136 | 6 / 0 | **Section 2:** First-order blindness (`first_order_blindness`), Clairaut second-order expansion (`clairaut_second_order_identity`), factor-of-2 refraction deficit (`transverse_refraction_deficit`, `transverse_strictly_below_weyl`), oblique shortening for $\lvert\cot\theta\rvert > 1$ (`oblique_geodesic_shortening`), Cauchy–Schwarz $L^1 \le L^2$ (`cauchy_schwarz_L1_le_L2`) |
| [`Section3_DerivativeSelection.lean`](ClosingGeodesicsECH/Section3_DerivativeSelection.lean) | 196 | 2 / 0 | **Proposition 3.2 (Irie [Iri21, Lemma 3.4]):** Finite union of proper subspaces avoidance (`exists_not_mem_finset_submodules`), full simultaneous derivative selection (`simultaneous_derivative_selection`) |
| [`Section3_ConformalBumpiness.lean`](ClosingGeodesicsECH/Section3_ConformalBumpiness.lean) | 538 | 10 / 0 | **Proposition 3.3 (Algebra, Spanning & Baire):** $\mathrm{tr} : \mathrm{SL}(2,\mathbb{R}) \to \mathbb{R}$ submersion (`trace_submersion_sl2`), root-of-unity trace locus (`root_of_unity_trace_characterization`), Jacobi quadratic linear independence & $\mathfrak{sl}(2,\mathbb{R})$ spanning (`jacobi_lin_indep`, `jacobi_quadratics_lin_indep`, `conformal_jacobi_span_sl2`), dense-subspace finite-dimensional surjectivity (`dense_subspace_surjective_finite_dim`), Baire full-measure intersection (`baire_full_measure_intersection`), Banach-tower-to-Fréchet Baire density (`frechet_baire_bumpy_from_banach_tower`) |
| [`Section3_FermiVariations.lean`](ClosingGeodesicsECH/Section3_FermiVariations.lean) | 488 | 5 / 3 | **Proposition 3.3 (Fermi ODEs & Duhamel):** Constant Jacobi Wronskian (`wronskian_const_of_jacobi`), Fermi Euler–Lagrange linearization for normal variations $u_1$ (`fermi_euler_lagrange_linearization_u1`), variation of parameters (`fermi_variation_of_parameters_u1`), conformal curvature variation for $u_2$ (`fermi_u2_jets_and_curvature`), Jacobi matrix Duhamel integral formula (`fermi_jacobi_matrix_duhamel`) |
| [`Section4_IsothermalGeodesics.lean`](ClosingGeodesicsECH/Section4_IsothermalGeodesics.lean) | 596 | 8 / 1 | **Lemma 4.1 (Geodesic ODE & Estimates):** Exact isothermal geodesic angle ODE in metric and Euclidean arclength (`isothermal_geodesic_angle_ode_metric`, `isothermal_geodesic_angle_ode_euclid`), grating curvature decomposition & bounds (`grating_curvature_decomposition`, `grating_curvature_bound`), $C^r$ Leibniz bound (`grating_cr_y_deriv_bound`), contact derivative identities (`contact_derivative_identities`), $J_1$/$J_2$ arclength expansion (`arclength_expansion_J1_J2_error`), arcwise quotient derivative (`geodesic_arc_quotient_deriv`) |
| [`Section4_RefractionBound.lean`](ClosingGeodesicsECH/Section4_RefractionBound.lean) | 628 | 7 / 0 | **Lemma 4.1 (IBP & Summation):** Oscillatory IBP (`ibp_cos_freq`, `ibp_sin_freq`), resonant $J_1$ and $J_2$ identities (`arc_J2_identity`, `arc_J1_resonant_identity`), $(r+1)$-fold inductive IBP bound & exact $k^{-(2r+1)}$ specialization (`inductive_ibp_bound`, `inductive_ibp_paper_specialization`), arcwise summation (`transverse_refraction_sum_arcs`) |
| [`Section5_LipschitzRademacher.lean`](ClosingGeodesicsECH/Section5_LipschitzRademacher.lean) | 496 | 3 / 12 | **Section 5 (Lipschitz & Rademacher):** Conformal ECH Lipschitz estimate (`ech_conformal_lipschitz`), 2D Rademacher + Fubini + FTC integrated differential inequality (`lipschitz_2d_rademacher_integrated_ineq`), Lipschitz-family Limit 1 via dominated convergence (`lipschitz_family_limit1_weyl`) |
| [`Section5_AreaAsymptotics.lean`](ClosingGeodesicsECH/Section5_AreaAsymptotics.lean) | 817 | 4 / 4 | **Section 5 (Area Asymptotics):** $N$-fold cosine rapid decay $O(k^{-N})$ (`ibp_cos_rapid_decay`), exact $O(k^{-2r})$ area expansion (`area_expansion_order_2r`), uniform endpoint convergence (`area_endpoints_uniform_conv`), derivative $\partial_s \sqrt{A(s, 0)}|_{s=0}$ (`area_zero_hasDerivAt`) |
| [`Section5_FourLimitsAndMain.lean`](ClosingGeodesicsECH/Section5_FourLimitsAndMain.lean) | 1,342 | 13 / 10 | **Section 5 (Main Theorems & Corollaries):** Integrated differential inequality & all 4 limits (`integrated_diff_ineq`, `limit1_weyl_dct`, `limit2_remove_bumpy`, `limit3_high_frequency`, `limit4_contradiction`), Theorem 1.1(1)–(2) (`theorem1_1_conformal_closing`, `theorem1_1_part2_approx`), Corollaries 1.2–1.4 (`corollary1_2_baire_generic_density`, `corollary1_3_exact_orbit_norm_bound`, `maupertuis_differential_ratio`, `corollary1_4_supercritical_baire`) |
| [`MasterAssembly.lean`](ClosingGeodesicsECH/MasterAssembly.lean) | 345 | 1 / 1 | **End-to-End Tightened Pipeline:** Connects Lipschitz/Rademacher Limit 1, exact 2D area asymptotics, Limits 2–4, and the final contradiction $1 \le \frac{1}{2}$ in a single master theorem (`theorem1_1_tightened_master`) |

## Explicit Verification Boundary

In keeping with formal verification standards, we clearly separate what is **machine-checked** in Lean 4 from the **external published and global manifold foundations** supplied as typed hypotheses to `ClosingGeodesicsECH.Master.theorem1_1_tightened_master`:

### Machine-Checked in Lean 4 (Zero `sorry`, Zero Custom Axioms)
- Every local analytic estimate, ODE linearization, variational spanning argument, $(r+1)$-fold integration by parts, resonant cancellation, high-frequency area asymptotic, Lipschitz–Rademacher–Fubini inequality, Baire category argument, Maupertuis algebraic/differential correspondence, and all four limiting passages yielding the contradiction $1 \le \frac{1}{2}$.

### Typed External Hypotheses (Not Re-Formalized in Mathlib4)
1. **ECH Spectral Invariants & Weyl Law** ([CGHR15], [Iri15]): existence, spectrality, conformality, monotonicity, and volume asymptotics of three-dimensional ECH capacities on $(S^*_g M, \xi)$.
2. **Global Sard–Smale Transversality** ([Sma65]): Fredholm Banach-manifold formulation of the parameterized closed-geodesic evaluation map and generic transversality on $C^m$ conformal slices (whose local Jacobi spanning, $\mathfrak{sl}(2, \mathbb{R})$ trace submersion, and Banach-to-Fréchet Baire density *are* machine-checked in `Section3_ConformalBumpiness.lean` and `Section3_FermiVariations.lean`).
3. **Standard Global Surface-Manifold Charts**: existence of local isothermal and Fermi coordinates on closed smooth surfaces, strict geodesic convexity of small metric balls $B_R(x_0)$, and global Hamiltonian/Poincaré orbit correspondence for Maupertuis' principle.

## License

Copyright 2026 Artem Miroshnikov. Licensed under the [Apache License, Version 2.0](LICENSE).
