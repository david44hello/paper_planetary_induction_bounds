-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanetaryInduction.Defs
public import PlanetaryInduction.LinearAlgebra
public import PlanetaryInduction.MasterLemma0

/-!
# Theorem 5: Non-Perturbative 3D Voigt–Reuss Radial- and Horizontal-Average Induction Envelope

Proves Theorem 5(a) (spherical radial-average Voigt–Reuss trace envelope, ε ↓ 0 regularization
squeeze, zero-frequency conductance corollary, and rank-deficient `diag(1,1,0)` witness) and
Theorem 5(b) (periodic MT horizontal-average Voigt–Reuss trace envelope, ε ↓ 0 squeeze, and
45°-dipping anisotropy proof that the full `3 × 3` inverse strictly exceeds the naive `2 × 2`
horizontal-subblock inverse whenever `σ_xz ≠ 0`).
-/

public section

namespace PlanetaryInduction

open Matrix Real
open scoped ComplexOrder

/-! ## Theorem 5(a): Spherical Planetary Voigt–Reuss Radial-Average Envelope -/

section Theorem5a

/-- **Theorem 5(a) — Spherical Voigt Upper Bound (Primal Trial, Step 5.1):**
If for each order `m` of degree `ℓ` (`|m| ≤ ℓ`, `2ℓ + 1` modes), the 3D Laplace-axis primal
energy is bounded above by evaluating at the 1D radial minimizer `A^{1D}_{ℓm}` of `σ̄_⊥(r)`,
and summing over `m` invokes Unsöld tangential isotropy to give
`∑_m E_3D(A^{1D}_{ℓm}) = (2ℓ + 1) * E_1D[σ̄_⊥]`, then
`∑_m Q_3D,m(-i s) ≤ (2ℓ + 1) * Q_1D[σ̄_⊥](-i s)`. -/
theorem theorem5a_voigt_upper_bound {M : Type*} [Fintype M]
    (Q3D : M → ℝ) (trial3D : M → ℝ) (Q1D_bar : ℝ)
    (hprimal : ∀ m : M, Q3D m ≤ trial3D m)
    (hunsold : ∑ m : M, trial3D m = (Fintype.card M : ℝ) * Q1D_bar) :
    ∑ m : M, Q3D m ≤ (Fintype.card M : ℝ) * Q1D_bar := by
  calc ∑ m : M, Q3D m ≤ ∑ m : M, trial3D m := Finset.sum_le_sum fun m _ => hprimal m
    _ = (Fintype.card M : ℝ) * Q1D_bar := hunsold

/-- **Theorem 5(a) — Spherical Reuss Lower Bound with `ε ↓ 0` Regularization Squeeze (Step 5.2):**
Given regularized families `Q3D_eps(ε) ↓ Q3D` and `Q1D_reuss_eps(ε) ↓ Q1D_reuss` as `ε ↓ 0`
satisfying the dual-trial lower bound `(2ℓ + 1) Q1D_reuss_eps(ε) ≤ tr_ℓ(Q3D_eps(ε))` for every
`ε > 0`, taking the `ε ↓ 0` limit proves `(2ℓ + 1) Q1D_reuss ≤ tr_ℓ(Q3D)` in full generality
(including insulating zones and rank-deficient anisotropy). -/
theorem theorem5a_reuss_lower_squeeze {c : ℝ}
    (trQ3D_eps Q1D_reuss_eps : ℝ → ℝ) (trQ3D Q1D_reuss : ℝ)
    (h_eps : ∀ ε > 0, c * Q1D_reuss_eps ε ≤ trQ3D_eps ε)
    (hlim_3D : Filter.Tendsto trQ3D_eps (nhdsWithin 0 (Set.Ioi 0)) (nhds trQ3D))
    (hlim_1D : Filter.Tendsto Q1D_reuss_eps (nhdsWithin 0 (Set.Ioi 0)) (nhds Q1D_reuss)) :
    c * Q1D_reuss ≤ trQ3D := by
  exact le_of_tendsto_of_tendsto (hlim_1D.const_mul c) hlim_3D
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => h_eps ε hε)

/-- **Theorem 5(a) — Combined Two-Sided Spherical Voigt–Reuss Envelope (`eq:thm5_sph`):**
Combines the Reuss lower bound and Voigt upper bound into
`(2ℓ + 1) Q_ℓ^{1D}[σ̲_⊥](-i s) ≤ tr_ℓ(Q̃_3D(-i s)) ≤ (2ℓ + 1) Q_ℓ^{1D}[σ̄_⊥](-i s)`. -/
theorem theorem5a_spherical_voigt_reuss_envelope {M : Type*} [Fintype M]
    (Q3D : M → ℝ) (trial3D : M → ℝ)
    (trQ3D_eps Q1D_reuss_eps : ℝ → ℝ) (Q1D_reuss Q1D_voigt : ℝ)
    (hprimal : ∀ m : M, Q3D m ≤ trial3D m)
    (hunsold : ∑ m : M, trial3D m = (Fintype.card M : ℝ) * Q1D_voigt)
    (h_eps : ∀ ε > 0, (Fintype.card M : ℝ) * Q1D_reuss_eps ε ≤ trQ3D_eps ε)
    (hlim_3D : Filter.Tendsto trQ3D_eps (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ m : M, Q3D m)))
    (hlim_1D : Filter.Tendsto Q1D_reuss_eps (nhdsWithin 0 (Set.Ioi 0)) (nhds Q1D_reuss)) :
    (Fintype.card M : ℝ) * Q1D_reuss ≤ ∑ m : M, Q3D m ∧
    ∑ m : M, Q3D m ≤ (Fintype.card M : ℝ) * Q1D_voigt :=
  ⟨theorem5a_reuss_lower_squeeze trQ3D_eps Q1D_reuss_eps _ Q1D_reuss h_eps hlim_3D hlim_1D,
   theorem5a_voigt_upper_bound Q3D trial3D Q1D_voigt hprimal hunsold⟩

/-- **Theorem 5(a) — Zero-Frequency Slope Conductance Consequence (Step 5.2):**
If a 1D radial isotropic model `σ_1D` matches `tr_ℓ(L₁)` of a 3D interior, then
`S_{2ℓ}[σ_1D] ≤ S_{2ℓ}[σ_3D]`. -/
theorem theorem5a_zero_freq_conductance_corollary {μ0 a S1D S3D trL1 : ℝ} {ℓ : ℕ}
    (hμ : 0 < μ0) (ha : 0 < a) (hℓ : 1 ≤ ℓ)
    (h1D_eq : trL1 = (μ0 * (ℓ : ℝ) * a / ((ℓ : ℝ) + 1)) * S1D)
    (h3D_le : trL1 ≤ (μ0 * (ℓ : ℝ) * a / ((ℓ : ℝ) + 1)) * S3D) :
    S1D ≤ S3D := by
  have hc : 0 < μ0 * (ℓ : ℝ) * a / ((ℓ : ℝ) + 1) := by
    have : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega); positivity
  rw [h1D_eq] at h3D_le
  exact le_of_mul_le_mul_left h3D_le hc

/-- **Theorem 5(a,b) — Rank-Deficient Horizontal-Conducting Tensor `diag(1, 1, 0)` Witness:**
For `σ = diag(1, 1, 0)`, the regularized full `3 × 3` inverse `(σ + ε I₃)⁻¹` has horizontal
trace `(1 + ε)⁻¹ + (1 + ε)⁻¹`, whose regularized harmonic mean `(1 + ε)` converges to `1` as
`ε ↓ 0` (strictly positive despite `det σ = 0`!). -/
theorem theorem5_rank_deficient_diag_witness {ε : ℝ} (hε : 0 < ε) :
    let σ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, 0]
    let σ_eps : Matrix (Fin 3) (Fin 3) ℝ := σ + ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    σ_eps⁻¹ = diagonal ![(1 + ε)⁻¹, (1 + ε)⁻¹, ε⁻¹] ∧
    (trHoriz σ_eps⁻¹ / 2)⁻¹ = 1 + ε := by
  intro σ σ_eps
  have h1ε : 1 + ε ≠ 0 := by linarith
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have hinv : σ_eps⁻¹ = diagonal ![(1 + ε)⁻¹, (1 + ε)⁻¹, ε⁻¹] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [σ_eps, σ, Matrix.mul_apply, diagonal,
        mul_inv_cancel₀ h1ε, mul_inv_cancel₀ hε0]
  refine ⟨hinv, ?_⟩
  rw [hinv]
  simp only [trHoriz, diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [h1ε]
  ring

end Theorem5a

/-! ## Theorem 5(b): Periodic MT Voigt–Reuss Horizontal-Average Envelope & Dipping Anisotropy -/

section Theorem5b

/-- **Theorem 5(b) — Periodic MT Voigt–Reuss Horizontal-Average Envelope (`eq:thm5_mt`):**
For any `s > 0`, `μ₀ > 0`, primal Voigt lower bound `2 C_1D[σ̄_h](-i s) ≤ tr C̄_3D(-i s)` and
`ε ↓ 0` regularized dual Reuss upper bound `tr C̄_3D[σ_ε](-i s) ≤ 2 C_1D[σ̲_{h,ε}](-i s)` yield
both the `C`-matrix envelope and the `W`-matrix envelope (`W(-i s) = s μ₀ C(-i s)`):
`2 C_1D[σ̄_h] ≤ tr C̄_3D ≤ 2 C_1D[σ̲_h]` and `2 W_1D[σ̄_h] ≤ tr W̄_3D ≤ 2 W_1D[σ̲_h]`. -/
theorem theorem5b_mt_voigt_reuss_envelope {s μ0 : ℝ} (hs : 0 < s) (hμ : 0 < μ0)
    (trC3D C1D_voigt C1D_reuss : ℝ)
    (trC3D_eps C1D_reuss_eps : ℝ → ℝ)
    (hvoigt : 2 * C1D_voigt ≤ trC3D)
    (hreuss_eps : ∀ ε > 0, trC3D_eps ε ≤ 2 * C1D_reuss_eps ε)
    (hlim_3D : Filter.Tendsto trC3D_eps (nhdsWithin 0 (Set.Ioi 0)) (nhds trC3D))
    (hlim_1D : Filter.Tendsto C1D_reuss_eps (nhdsWithin 0 (Set.Ioi 0)) (nhds C1D_reuss)) :
    (2 * C1D_voigt ≤ trC3D ∧ trC3D ≤ 2 * C1D_reuss) ∧
    (2 * (s * μ0 * C1D_voigt) ≤ s * μ0 * trC3D ∧
      s * μ0 * trC3D ≤ 2 * (s * μ0 * C1D_reuss)) := by
  have hreuss : trC3D ≤ 2 * C1D_reuss :=
    le_of_tendsto_of_tendsto hlim_3D (hlim_1D.const_mul 2)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => hreuss_eps ε hε)
  have hsm : 0 < s * μ0 := mul_pos hs hμ
  exact ⟨⟨hvoigt, hreuss⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- **Theorem 5(b) — Why Full `3 × 3` Inverse Is Essential for Dipping Anisotropy (Step 5.3 & Fig. 3):**
Consider a symmetric positive-definite `3 × 3` dipping-anisotropy conductivity tensor
`σ = [[a, 0, c], [0, b, 0], [c, 0, d]]` with `a, b, d > 0`, `a d - c² > 0`, and nonzero dip
coupling `c = σ_xz ≠ 0`.
1. The `(0,0)` entry of the full `3 × 3` inverse `σ⁻¹` is `d / (a d - c²)`, strictly larger
   than the naive `2 × 2` horizontal inverse entry `a⁻¹`, with exact positive gap
   `c² / (a (a d - c²)) > 0`.
2. Hence the exact `3 × 3` harmonic mean `σ̲_h = 2 / tr_h(σ⁻¹)` is strictly smaller than the
   naive `2 × 2` harmonic mean `2 / (a⁻¹ + b⁻¹)` (which therefore produces an invalid, too-tight
   Reuss upper bound on `tr C̄(-i s)`, as seen in Fig. 3(a) of the paper!). -/
theorem theorem5b_dipping_anisotropy_3x3_vs_2x2 {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (_hd : 0 < d) (hdet : 0 < a * d - c ^ 2) (hc : c ≠ 0) :
    let σ : Matrix (Fin 3) (Fin 3) ℝ := !![a, 0, c; 0, b, 0; c, 0, d]
    let σ_inv : Matrix (Fin 3) (Fin 3) ℝ :=
      !![d / (a * d - c ^ 2), 0, -c / (a * d - c ^ 2);
         0, b⁻¹, 0;
         -c / (a * d - c ^ 2), 0, a / (a * d - c ^ 2)]
    σ * σ_inv = 1 ∧
    trHoriz σ_inv = a⁻¹ + b⁻¹ + c ^ 2 / (a * (a * d - c ^ 2)) ∧
    a⁻¹ + b⁻¹ < trHoriz σ_inv ∧
    (trHoriz σ_inv / 2)⁻¹ < ((a⁻¹ + b⁻¹) / 2)⁻¹ := by
  intro σ σ_inv
  have hdet0 : a * d - c ^ 2 ≠ 0 := ne_of_gt hdet
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hmul : σ * σ_inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [σ, σ_inv, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [hdet0, hb0] <;> ring
  have hgap : trHoriz σ_inv = a⁻¹ + b⁻¹ + c ^ 2 / (a * (a * d - c ^ 2)) := by
    have htr : trHoriz σ_inv = d / (a * d - c ^ 2) + b⁻¹ := by
      simp [trHoriz, σ_inv]
    have h00 : d / (a * d - c ^ 2) = a⁻¹ + c ^ 2 / (a * (a * d - c ^ 2)) := by
      rw [eq_comm]
      have hden_prod : a * (a * d - c ^ 2) ≠ 0 := mul_ne_zero ha0 hdet0
      rw [inv_eq_one_div, div_add_div _ _ ha0 hden_prod,
        div_eq_div_iff (mul_ne_zero ha0 hden_prod) hdet0]
      ring
    linarith [htr, h00]
  have hc_pos : 0 < c ^ 2 / (a * (a * d - c ^ 2)) :=
    div_pos (sq_pos_of_ne_zero hc) (mul_pos ha hdet)
  have hlt_tr : a⁻¹ + b⁻¹ < trHoriz σ_inv := by linarith
  have hpos_naive : 0 < (a⁻¹ + b⁻¹) / 2 := by positivity
  have hlt_reuss : (trHoriz σ_inv / 2)⁻¹ < ((a⁻¹ + b⁻¹) / 2)⁻¹ :=
    inv_strictAnti₀ hpos_naive (by linarith)
  exact ⟨hmul, hgap, hlt_tr, hlt_reuss⟩

end Theorem5b

end PlanetaryInduction
