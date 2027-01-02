-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanetaryInduction.Defs
public import PlanetaryInduction.LinearAlgebra
public import PlanetaryInduction.Integrals
public import PlanetaryInduction.MasterLemma0

/-!
# Theorem 4: Exact 3D Broadband Causal Induction Sum Rules

Proves all parts of Theorem 4(a), 4(b), and 4(c) of
*Magnetic Soundings Cap How Deep a Planet Can Hide Its Conductors, Even in Fully 3D Interiors*
(version 1), with complete proofs and no custom postulates.
-/

public section

namespace PlanetaryInduction

open Matrix Complex MeasureTheory Set Real
open scoped ComplexOrder

section Theorem4

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **Theorem 4(a) — Conductivity-Independent Planetary Broadband Quadrature Sum Rule (`eq:thm4_heat`):**
For any finite spherical spectral measure `(τ, M)` (`τ_k > 0`, `M_k ⪰ 0`) with
`M_tot = ∑_k M_k ⪯ Q_∞(r_max)`:
1. Entrywise exact broadband integral:
   `(2 / π) ∫_0^∞ ω⁻¹ Im(Q̃(ω)) dω = M_tot`,
2. Loewner ceiling `M_tot ⪯ Q_∞(r_max)`. -/
theorem theorem4a_broadband_quadrature_sum_rule {K : Type*} [Fintype K]
    (τ : K → ℝ) (hτ : ∀ k, 0 < τ k)
    (M : K → Matrix ι ι ℝ) (_hM : ∀ k, (M k).PosSemidef)
    (Qinf : Matrix ι ι ℝ) (hM_le : LoewnerLE (∑ k : K, M k) Qinf) :
    let imQ : ℝ → Matrix ι ι ℝ := fun ω α β =>
      ∑ k : K, ((ω * τ k) / (1 + ω ^ 2 * (τ k) ^ 2)) * M k α β
    (∀ α β, (2 / π) * ∫ ω in Ioi (0 : ℝ), ω⁻¹ * imQ ω α β = (∑ k : K, M k) α β) ∧
    LoewnerLE (∑ k : K, M k) Qinf := by
  intro imQ
  refine ⟨fun α β => ?_, hM_le⟩
  have hrew : ∀ ω ∈ Ioi (0 : ℝ),
      ω⁻¹ * imQ ω α β = ∑ k : K, M k α β * (τ k / (1 + ω ^ 2 * (τ k) ^ 2)) := by
    intro ω hω
    have hω0 : ω ≠ 0 := ne_of_gt hω
    dsimp [imQ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hden : 1 + ω ^ 2 * (τ k) ^ 2 ≠ 0 := by positivity
    field_simp [hω0, hden]
  rw [setIntegral_congr_fun measurableSet_Ioi hrew]
  have hint : ∀ k : K,
      IntegrableOn (fun ω : ℝ => M k α β * (τ k / (1 + ω ^ 2 * (τ k) ^ 2))) (Ioi 0) := fun k =>
    (integrableOn_Ioi_zero_lorentzian (hτ k)).const_mul (M k α β)
  rw [integral_finset_sum' Finset.univ (fun k _ => hint k), Finset.mul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, ← mul_assoc, mul_comm (2 / π) (M k α β), mul_assoc,
    integral_sumrule_im (hτ k), mul_one]

omit [DecidableEq ι] in
/-- **Theorem 4(b) — 3D Heterogeneity-Suppression Sum Rule (`eq:thm4_het`):**
For any finite spherical spectral measure `(τ, M)` (`τ_k > 0`, `M_k ⪰ 0`):
1. Entrywise exact broadband integral:
   `(2 / π) ∫_0^∞ ω⁻² Re(Q̃(ω)) dω = L₁ = ∑_k τ_k M_k`,
2. Degree-`ℓ` trace inequality: whenever `tr_ℓ(L₁) ≤ (μ₀ ℓ a / (ℓ + 1)) S_{2ℓ}`,
   `(2 / π) ∫_0^∞ ω⁻² tr_ℓ(Re(Q̃(ω))) dω ≤ (μ₀ ℓ a / (ℓ + 1)) S_{2ℓ}`. -/
theorem theorem4b_heterogeneity_suppression_sum_rule {K : Type*} [Fintype K]
    (τ : K → ℝ) (hτ : ∀ k, 0 < τ k)
    (M : K → Matrix ι ι ℝ)
    (deg : ι → ℕ) (ℓ : ℕ) (μ0 a S2ℓ : ℝ)
    (hL1_bound : trDeg deg ℓ (∑ k : K, τ k • M k) ≤ (μ0 * (ℓ : ℝ) * a / ((ℓ : ℝ) + 1)) * S2ℓ) :
    let reQ : ℝ → Matrix ι ι ℝ := fun ω α β =>
      ∑ k : K, ((ω ^ 2 * (τ k) ^ 2) / (1 + ω ^ 2 * (τ k) ^ 2)) * M k α β
    (∀ α β, (2 / π) * ∫ ω in Ioi (0 : ℝ), (ω ^ 2)⁻¹ * reQ ω α β = (∑ k : K, τ k • M k) α β) ∧
    (2 / π) * ∫ ω in Ioi (0 : ℝ), (ω ^ 2)⁻¹ * trDeg deg ℓ (reQ ω) ≤
      (μ0 * (ℓ : ℝ) * a / ((ℓ : ℝ) + 1)) * S2ℓ := by
  intro reQ
  have hentry : ∀ α β,
      (2 / π) * ∫ ω in Ioi (0 : ℝ), (ω ^ 2)⁻¹ * reQ ω α β = (∑ k : K, τ k • M k) α β := by
    intro α β
    have hrew : ∀ ω ∈ Ioi (0 : ℝ),
        (ω ^ 2)⁻¹ * reQ ω α β = ∑ k : K, M k α β * ((τ k) ^ 2 / (1 + ω ^ 2 * (τ k) ^ 2)) := by
      intro ω hω
      have hω0 : ω ≠ 0 := ne_of_gt hω
      dsimp [reQ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hden : 1 + ω ^ 2 * (τ k) ^ 2 ≠ 0 := by positivity
      field_simp [hω0, hden]
    rw [setIntegral_congr_fun measurableSet_Ioi hrew]
    have hint : ∀ k : K,
        IntegrableOn (fun ω : ℝ => M k α β * ((τ k) ^ 2 / (1 + ω ^ 2 * (τ k) ^ 2))) (Ioi 0) := by
      intro k
      have heq : (fun ω : ℝ => M k α β * ((τ k) ^ 2 / (1 + ω ^ 2 * (τ k) ^ 2))) =
          fun ω => (M k α β * τ k) * (τ k / (1 + ω ^ 2 * (τ k) ^ 2)) := by ext ω; ring
      rw [heq]
      exact (integrableOn_Ioi_zero_lorentzian (hτ k)).const_mul _
    rw [integral_finset_sum' Finset.univ (fun k _ => hint k), Finset.mul_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, ← mul_assoc, mul_comm (2 / π) (M k α β), mul_assoc,
      integral_sumrule_re (hτ k), Matrix.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨hentry, ?_⟩
  have htr_int : (2 / π) * ∫ ω in Ioi (0 : ℝ), (ω ^ 2)⁻¹ * trDeg deg ℓ (reQ ω) =
      trDeg deg ℓ (∑ k : K, τ k • M k) := by
    have hsplit : ∀ ω : ℝ, (ω ^ 2)⁻¹ * trDeg deg ℓ (reQ ω) =
        ∑ α : ι, if deg α = ℓ then (ω ^ 2)⁻¹ * reQ ω α α else 0 := by
      intro ω
      unfold trDeg
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => by split_ifs <;> ring
    simp_rw [hsplit]
    have hint_α : ∀ α : ι,
        IntegrableOn (fun ω : ℝ => if deg α = ℓ then (ω ^ 2)⁻¹ * reQ ω α α else 0) (Ioi 0) := by
      intro α
      split_ifs
      · have hrew : (fun ω : ℝ => ∑ k : K, (M k α α * τ k) * (τ k / (1 + ω ^ 2 * (τ k) ^ 2))) =ᵐ[volume.restrict (Ioi 0)]
            (fun ω : ℝ => (ω ^ 2)⁻¹ * reQ ω α α) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
          have hω0 : ω ≠ 0 := ne_of_gt hω
          dsimp [reQ]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hden : 1 + ω ^ 2 * (τ k) ^ 2 ≠ 0 := by positivity
          field_simp [hω0, hden]
        exact (integrable_finset_sum' Finset.univ fun k _ =>
          (integrableOn_Ioi_zero_lorentzian (hτ k)).const_mul _).congr hrew
      · exact integrableOn_zero
    rw [integral_finset_sum' Finset.univ (fun α _ => hint_α α), Finset.mul_sum]
    unfold trDeg
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs
    · exact hentry α α
    · simp
  linarith

/-- **Theorem 4(c) — Regime (III) Array-MT Penetration-Depth Sum Rule (`eq:thm4_mt`):**
For a Regime-(III) periodic MT measure with `M₀ = 0`, finite static limit
`C̄(0) = A₀ + ∑_k lam_k⁻¹ W_k = L I₂`, and `A₀ ⪰ h₀ I₂` (`0 ≤ h₀ < L`):
1. Exact broadband sum rule: `(2 / π) ∫_0^∞ ω⁻¹ (-Im C̄(ω)) dω = C̄(0) - A₀ = L I₂ - A₀`,
2. Overburden ceiling: `L I₂ - A₀ ⪯ (L - h₀) I₂`,
3. Finite-band lower bound on `[ω₁, ω₂]` (`0 < ω₁ ≤ ω₂`):
   for every `x ∈ ℝ²`, `(2 / π) ∫_{ω₁}^{ω₂} ω⁻¹ (-xᵀ Im(C̄(ω)) x) dω ≤ xᵀ (L I₂ - A₀) x`. -/
theorem theorem4c_mt_penetration_sum_rule {K : Type*} [Fintype K]
    (A0 : Matrix (Fin 2) (Fin 2) ℝ)
    (lam : K → ℝ) (hlam : ∀ k, 0 < lam k)
    (W : K → Matrix (Fin 2) (Fin 2) ℝ) (hW : ∀ k, (W k).PosSemidef)
    {L h0 : ℝ}
    (hstatic : A0 + ∑ k : K, (lam k)⁻¹ • W k = L • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hA0_ge : LoewnerLE (h0 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) A0) :
    let negImC : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ω i j =>
      ∑ k : K, (ω / ((lam k) ^ 2 + ω ^ 2)) * W k i j
    (∀ i j, (2 / π) * ∫ ω in Ioi (0 : ℝ), ω⁻¹ * negImC ω i j =
      (L • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A0) i j) ∧
    LoewnerLE (L • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A0)
      ((L - h0) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    ∀ {ω1 ω2 : ℝ}, 0 < ω1 → ω1 ≤ ω2 → ∀ x : Fin 2 → ℝ,
      (2 / π) * ∫ ω in Icc ω1 ω2, ω⁻¹ * (x ⬝ᵥ (negImC ω).mulVec x) ≤
        x ⬝ᵥ (L • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A0).mulVec x := by
  intro negImC
  have hsum_eq : ∑ k : K, (lam k)⁻¹ • W k = L • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A0 := by
    rw [← hstatic]; abel
  have hentry : ∀ i j, (2 / π) * ∫ ω in Ioi (0 : ℝ), ω⁻¹ * negImC ω i j =
      (L • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A0) i j := by
    intro i j
    have hrew : ∀ ω ∈ Ioi (0 : ℝ),
        ω⁻¹ * negImC ω i j = ∑ k : K, W k i j * (((lam k) ^ 2 + ω ^ 2)⁻¹) := by
      intro ω hω
      have hω0 : ω ≠ 0 := ne_of_gt hω
      dsimp [negImC]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hden : (lam k) ^ 2 + ω ^ 2 ≠ 0 := by have := hlam k; positivity
      field_simp [hω0, hden]
    rw [setIntegral_congr_fun measurableSet_Ioi hrew]
    have hint : ∀ k : K,
        IntegrableOn (fun ω : ℝ => W k i j * ((lam k) ^ 2 + ω ^ 2)⁻¹) (Ioi 0) := fun k =>
      (integrableOn_Ioi_zero_inv_sq_add_sq (hlam k)).const_mul _
    rw [integral_finset_sum' Finset.univ (fun k _ => hint k), Finset.mul_sum, ← hsum_eq,
      Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, ← mul_assoc, mul_comm (2 / π) (W k i j), mul_assoc,
      integral_sumrule_mt (hlam k), Matrix.smul_apply, smul_eq_mul, mul_comm]
  have hover : LoewnerLE (L • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A0)
      ((L - h0) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    unfold LoewnerLE at *
    have hdiff : (L - h0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (L • 1 - A0) = A0 - h0 • 1 := by
      rw [sub_smul]; abel
    rwa [hdiff]
  refine ⟨hentry, hover, ?_⟩
  intro ω1 ω2 hω1 _h12 x
  have hquad_nn : ∀ ω ∈ Ioi (0 : ℝ), 0 ≤ ω⁻¹ * (x ⬝ᵥ (negImC ω).mulVec x) := by
    intro ω hω
    have hpsd : (negImC ω).PosSemidef := by
      have hsum_mat : negImC ω = ∑ k : K, (ω / ((lam k) ^ 2 + ω ^ 2)) • W k := by
        ext i j; simp [negImC, Matrix.sum_apply]
      rw [hsum_mat]
      exact Matrix.posSemidef_sum Finset.univ fun k _ =>
        (hW k).smul (by have := hlam k; have : 0 < ω := hω; positivity)
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hω))
      (by simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg x)
  have hint_ij : ∀ i j, IntegrableOn (fun ω : ℝ => ω⁻¹ * negImC ω i j) (Ioi 0) := by
    intro i j
    have hrew : (fun ω : ℝ => ∑ k : K, W k i j * ((lam k) ^ 2 + ω ^ 2)⁻¹) =ᵐ[volume.restrict (Ioi 0)]
        (fun ω : ℝ => ω⁻¹ * negImC ω i j) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
      have hω0 : ω ≠ 0 := ne_of_gt hω
      dsimp [negImC]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      have hden : (lam k) ^ 2 + ω ^ 2 ≠ 0 := by have := hlam k; positivity
      field_simp [hω0, hden]
    exact (integrable_finset_sum' Finset.univ fun k _ =>
      (integrableOn_Ioi_zero_inv_sq_add_sq (hlam k)).const_mul _).congr hrew
  have hsplit : (fun ω : ℝ => ω⁻¹ * (x ⬝ᵥ (negImC ω).mulVec x)) =
      (fun ω : ℝ =>
        ((x 0 * x 0) * (ω⁻¹ * negImC ω 0 0) + (x 0 * x 1) * (ω⁻¹ * negImC ω 0 1)) +
        ((x 1 * x 0) * (ω⁻¹ * negImC ω 1 0) + (x 1 * x 1) * (ω⁻¹ * negImC ω 1 1))) := by
    ext ω; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  have hquad_int : IntegrableOn (fun ω : ℝ => ω⁻¹ * (x ⬝ᵥ (negImC ω).mulVec x)) (Ioi 0) := by
    rw [hsplit]
    exact (((hint_ij 0 0).const_mul _).add ((hint_ij 0 1).const_mul _)).add
      (((hint_ij 1 0).const_mul _).add ((hint_ij 1 1).const_mul _))
  have hsub : Icc ω1 ω2 ⊆ Ioi (0 : ℝ) := fun ω hω => lt_of_lt_of_le hω1 hω.1
  have hmono : ∫ ω in Icc ω1 ω2, ω⁻¹ * (x ⬝ᵥ (negImC ω).mulVec x) ≤
      ∫ ω in Ioi (0 : ℝ), ω⁻¹ * (x ⬝ᵥ (negImC ω).mulVec x) :=
    setIntegral_mono_set hquad_int
      (ae_restrict_of_forall_mem measurableSet_Ioi hquad_nn) (Filter.Eventually.of_forall hsub)
  have hfull : (2 / π) * ∫ ω in Ioi (0 : ℝ), ω⁻¹ * (x ⬝ᵥ (negImC ω).mulVec x) =
      x ⬝ᵥ (L • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A0).mulVec x := by
    let f00 : ℝ → ℝ := fun ω => (x 0 * x 0) * (ω⁻¹ * negImC ω 0 0)
    let f01 : ℝ → ℝ := fun ω => (x 0 * x 1) * (ω⁻¹ * negImC ω 0 1)
    let f10 : ℝ → ℝ := fun ω => (x 1 * x 0) * (ω⁻¹ * negImC ω 1 0)
    let f11 : ℝ → ℝ := fun ω => (x 1 * x 1) * (ω⁻¹ * negImC ω 1 1)
    have hf00 : IntegrableOn f00 (Ioi 0) := (hint_ij 0 0).const_mul _
    have hf01 : IntegrableOn f01 (Ioi 0) := (hint_ij 0 1).const_mul _
    have hf10 : IntegrableOn f10 (Ioi 0) := (hint_ij 1 0).const_mul _
    have hf11 : IntegrableOn f11 (Ioi 0) := (hint_ij 1 1).const_mul _
    have hsplit' : (fun ω : ℝ => ω⁻¹ * (x ⬝ᵥ (negImC ω).mulVec x)) =
        (f00 + f01) + (f10 + f11) := by
      ext ω; dsimp [f00, f01, f10, f11]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hsplit']
    have hi1 : ∫ ω in Ioi (0 : ℝ), ((f00 + f01) + (f10 + f11)) ω =
        (∫ ω in Ioi (0 : ℝ), (f00 + f01) ω) + (∫ ω in Ioi (0 : ℝ), (f10 + f11) ω) :=
      integral_add (hf00.add hf01) (hf10.add hf11)
    have hi2 : ∫ ω in Ioi (0 : ℝ), (f00 + f01) ω =
        (∫ ω in Ioi (0 : ℝ), f00 ω) + (∫ ω in Ioi (0 : ℝ), f01 ω) :=
      integral_add hf00 hf01
    have hi3 : ∫ ω in Ioi (0 : ℝ), (f10 + f11) ω =
        (∫ ω in Ioi (0 : ℝ), f10 ω) + (∫ ω in Ioi (0 : ℝ), f11 ω) :=
      integral_add hf10 hf11
    rw [hi1, hi2, hi3]
    simp only [f00, f01, f10, f11, integral_const_mul, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [← hentry 0 0, ← hentry 0 1, ← hentry 1 0, ← hentry 1 1]
    ring
  have hpi : 0 ≤ 2 / π := by positivity
  nlinarith

end Theorem4

end PlanetaryInduction
