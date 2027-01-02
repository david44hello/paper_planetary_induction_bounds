<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs obey Lean's kernel rules | passed |
| nanoda | an independent proof checker | passed |
| Comparator | the 38 compared theorems match their stated Lean declarations in RegistryChallenge.lean | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_planetary_induction_bounds/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: *Magnetic Soundings Cap How Deep a Planet Can Hide Its Conductors, Even in Fully 3D Interiors*

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_planetary_induction_bounds).

## Scope and Results

This package formalizes Master Lemma 0 and all five main theorems (Theorems 1–5) of version 1 of the paper in Lean 4 (`v4.37.1`, Mathlib `v4.37.1`), with 38 compared headline declarations in [`RegistryChallenge.lean`](RegistryChallenge.lean) and [`RegistrySolution.lean`](RegistrySolution.lean) plus 5 non-vacuous concrete witnesses in [`PlanetaryInduction/Witnesses.lean`](PlanetaryInduction/Witnesses.lean). Every declaration uses only Lean's three standard axioms, with zero custom Lean axioms.

The complete theorem-by-theorem mapping is recorded in [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) and explained in [`WHAT_TO_READ.md`](WHAT_TO_READ.md):

- **Master Lemma 0 (8 compared declarations, [`PlanetaryInduction/MasterLemma0.lean`](PlanetaryInduction/MasterLemma0.lean)):** weak Ampère complex energy identity (`master0A_weak_ampere_energy`), uniform Laplace-axis spectral bound (`master0A_QtildeLaplace_le_theta_Mtot`), Laplace-axis primal minimum principle (`master0A_primal_min`), dual Young lower bound (`master0A_dual_young`), spherical and periodic-MT finite-measure Poisson bridges (`master0A_poisson_bridge_finite`, `master0B_poisson_bridge_finite`), zero array-averaged Swift skew equivalence (`master0B_swift_skew_zero_iff`), and sector coercivity rotation (`master0B_coercivity_rotation`). Additional supporting results (reciprocity, `M_tot`/`L₁` positive semidefiniteness, conductivity monotonicity, Regime (I) zero-atom limit, Regime (III) static PEC limit, MT dual Young bound, and overburden shift) are proved in the same file.
- **Theorem 1 (8 compared declarations, [`PlanetaryInduction/Theorem1.lean`](PlanetaryInduction/Theorem1.lean)):** spherical block Stieltjes–Pick positivity `G ⪰ 0, H ⪰ 0` (`theorem1a_spherical_GH_posSemidef`), periodic MT block positivity `K⁽⁰⁾ ⪰ e₀ M₀ e₀ᴴ ⪰ 0` and `K⁽¹⁾ ⪰ 1 A₀ 1ᴴ ⪰ 0` (`theorem1a_periodic_K0K1_posSemidef`), galvanic invariance of the phase tensor (`theorem1b_galvanic_invariance`), similarity of `Φ = X_W⁻¹ Y_W` to a real symmetric PSD matrix (`theorem1b_similar_to_posSemidef`), exact passive phase-tensor spectral characterization (`theorem1b_passive_iff_similar_psd`) and Caldwell–Bibby–Brown skew bound (`theorem1b_passive_iff_skew`), port-flux balance (`theorem1c_port_flux_balance`), and the exact planar DC logarithmic-spiral reversal `-α` with rank-1 laminate `κ_eff > 1` (`theorem1c_planar_spiral_obstruction`).
- **Theorem 2 (8 compared declarations, [`PlanetaryInduction/Theorem2.lean`](PlanetaryInduction/Theorem2.lean)):** augmented PSD blocks and Albert Moore–Penrose burial-depth ceiling `Q_∞(r_max) ⪰ M_tot ⪰ qᴴ G⁺ q` (`theorem2a_depth_block_and_pinv`, with Albert's generalized Schur complement proved directly in [`PlanetaryInduction/LinearAlgebra.lean`](PlanetaryInduction/LinearAlgebra.lean)), single-mode scalar burial-depth ceiling (`theorem2a_scalar_depth_ceiling`), dipole phase-free ceiling `A ≤ cos φ` and `a - r_max ≤ a(1 - (A / cos φ)^(1/3)) ≤ a(1 - A^(1/3))` (`theorem2a_dipole_phase_free_ceiling`), strict block-Schur elimination identity (`theorem2a_strict_block_schur`), augmented `L₁` block PSD and Moore–Penrose conductance floor `L₁ ⪰ fᴴ H⁺ f` (`theorem2b_L1_block_and_pinv`), zonal dipole phase-free conductance floor (`theorem2b_zonal_dipole_conductance_floor`), periodic MT depth ceiling (`theorem2c_mt_depth_bound`), and periodic MT Regime (II) DC conductance floor (`theorem2c_mt_conductance_floor`).
- **Theorem 3 (7 compared declarations, [`PlanetaryInduction/Theorem3.lean`](PlanetaryInduction/Theorem3.lean)):** uniform two-sided Cayley coercivity of `Y_ext(-is)` (`theorem3a_cayley_coercivity`), exact uniform thin-shell admittance `(ℓ + 1)/(s μ₀ a) + S` (`theorem3a_uniform_shell_admittance`), Schur-elimination inequality `Y_eff ⪯ Y_II` (`theorem3a_schur_elimination_le`), non-perturbative two-sided ocean–mantle screening sandwich (`theorem3b_ocean_mantle_sandwich`), 1D-mantle coast-effect enclosure and two-sided resolution bounds (`theorem3c_1d_mantle_enclosure`), algebraic isotropy criterion `(S R)_sym = 0 ↔ S = s₀ I₂` (`theorem3c_rigidity_isotropy_iff`), and Fenchel-dual percolation lower bound (`theorem3c_fenchel_percolation_lower`).
- **Theorem 4 (3 compared declarations, [`PlanetaryInduction/Theorem4.lean`](PlanetaryInduction/Theorem4.lean)):** conductivity-independent broadband quadrature sum rule (`theorem4a_broadband_quadrature_sum_rule`), 3D heterogeneity-suppression sum rule and degree-`ℓ` trace ceiling (`theorem4b_heterogeneity_suppression_sum_rule`), and Regime (III) array-MT penetration-depth sum rule with overburden ceiling and finite-band `[ω₁, ω₂]` lower bound (`theorem4c_mt_penetration_sum_rule`), using improper integrals proved directly in [`PlanetaryInduction/Integrals.lean`](PlanetaryInduction/Integrals.lean).
- **Theorem 5 (4 compared declarations, [`PlanetaryInduction/Theorem5.lean`](PlanetaryInduction/Theorem5.lean)):** two-sided spherical Voigt–Reuss radial-average trace envelope with `ε ↓ 0` regularization squeeze (`theorem5a_spherical_voigt_reuss_envelope`), zero-frequency slope conductance corollary (`theorem5a_zero_freq_conductance_corollary`), two-sided periodic MT Voigt–Reuss horizontal-average `C` and `W` envelopes (`theorem5b_mt_voigt_reuss_envelope`), and the `45°`-dipping anisotropy proof that the full `3 × 3` inverse strictly exceeds the naive `2 × 2` horizontal-subblock inverse whenever `σ_xz ≠ 0` (`theorem5b_dipping_anisotropy_3x3_vs_2x2`).

## Cited Background Inputs and Scope Boundaries

No custom Lean axioms are declared. Classical PDE, functional-analysis, and harmonic-analysis theorems cited by the paper enter strictly as explicit typed hypotheses on structures (`SphericalSpectralMeasure`, `PeriodicMTMeasure`, `OceanMantleVarSystem`) and theorems:

1. **3D curl–curl Maxwell PDE spaces, compactness, and spectral representation:** Hardy–Sobolev embedding and Helmholtz–Leray isomorphism in `ℝ³` (Girault–Raviart 1986; Evans 2010), Rellich–Kondrachov compact embedding and trace (Evans 2010; Nečas 2012), de Rham orthogonality (Girault–Raviart 1986; Monk 2003), spectral theorem for compact self-adjoint operators (Reed–Simon 1980), Lax–Milgram analyticity (Evans 2010; Kato 1976), and matrix Herglotz–Nevanlinna / Stieltjes representation (Gesztesy–Tsekanovskii 2000; Krein–Nudelman 1977).
2. **Harmonic analysis, duality, trace spaces, and phase-tensor parameterization:** spherical harmonic addition / Unsöld tangential isotropy (Arfken–Weber–Harris 2013; Jackson 1999), Caldwell–Bibby–Brown phase-tensor SVD parameterization (Caldwell–Bibby–Brown 2004), Fenchel–Rockafellar quadratic duality and rank-1 lamination (Ekeland–Témam 1999; Milton 2002), monotone/dominated convergence and Tonelli's theorem (Rudin 1987), $H(\mathrm{div})$ normal-trace Green's formula (Girault–Raviart 1986; Monk 2003), and $H(\mathrm{curl})$ tangential traces, surface Hodge decomposition, and harmonic lifting on $S^2$ (Monk 2003; Buffa–Costabel–Sheen 2002; Nédélec 2001; Evans 2010).

Albert's generalized Schur complement characterization (Albert 1969; Horn–Johnson 2013) is **not** assumed—it is proved directly in [`PlanetaryInduction/LinearAlgebra.lean`](PlanetaryInduction/LinearAlgebra.lean).

**Explicit scope boundaries (not formalized in Lean):**
- The finite-sum multi-frequency Stieltjes–Pick, depth/conductance, Poisson-bridge, and broadband sum-rule theorems (`master0A_poisson_bridge_finite`, `master0B_poisson_bridge_finite`, `theorem1a_*`, `theorem2a_depth_block_and_pinv`, `theorem2b_L1_block_and_pinv`, `theorem4a_*`, `theorem4b_*`, `theorem4c_*`) are proved for finite discrete spectral measures (`[Fintype K]`); passage from finite partial sums to infinite series and general continuous Stieltjes measures uses standard monotone/dominated convergence and Tonelli's theorem (Rudin 1987).
- The elliptic regularity / unique-continuation step lifting the pointwise algebraic isotropy criterion `(S R)_sym = 0 ↔ S = s₀ I₂` (`theorem3c_rigidity_isotropy_iff`) to almost-everywhere constancy of a measurable thin-sheet conductance on $S^2$, as well as the numerical computations in Figures 1–3 and Table 1, are not formalized in Lean.

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for a detailed guide to the modules, hypotheses, witnesses, and verification runs.

## How to Verify

Install [elan](https://github.com/leanprover/elan) (the toolchain pinned in `lean-toolchain` is Lean `v4.37.1`), then from this `lean/` directory run:

```bash
bash scripts/check.sh
```

Expected output ends with `ALL_CHECKS_PASSED`, confirming zero `sorry` or custom postulates in the solution modules, a clean build of `PlanetaryInduction`, `RegistryChallenge`, and `RegistrySolution`, and standard-axiom-only `#print axioms` output for all 38 compared headline theorems and 5 concrete witnesses. To compare the challenge and solution declarations directly:

```bash
lake --no-cache comparator
```

Expected final line: `Your solution is okay!`

## Rights

Copyright (C) 2026–now Dave Goel. All rights reserved.
