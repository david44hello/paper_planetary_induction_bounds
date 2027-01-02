-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanetaryInduction.Defs
public import PlanetaryInduction.LinearAlgebra
public import PlanetaryInduction.MasterLemma0
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Theorem 1: Necessary 3D Stieltjes–Pick Conditions, Galvanic-Immune Phase-Tensor Bounds,
and Port-Flux / Planar Logarithmic-Spiral Obstructions

Proves all parts of Theorem 1(a), 1(b), 1(c)(i), and 1(c)(ii) of
*Magnetic Soundings Cap How Deep a Planet Can Hide Its Conductors, Even in Fully 3D Interiors*
(version 1), with complete proofs and no custom postulates.
-/

public section

namespace PlanetaryInduction

open Matrix Complex MeasureTheory Set Real
open scoped ComplexOrder

/-! ## Theorem 1(a): Multi-Frequency Necessary Matrix Stieltjes–Pick Conditions -/

section Theorem1a

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Partial-fraction algebraic identity for the spherical `G`-block kernel. -/
lemma stieltjes_G_kernel_identity {ωj ωk τ : ℝ} (hj : 0 < ωj) (hk : 0 < ωk) :
    ((ωk : ℂ) * ((Complex.I * (ωj : ℂ) * (τ : ℂ)) / (1 + Complex.I * (ωj : ℂ) * (τ : ℂ))) +
     (ωj : ℂ) * (star ((Complex.I * (ωk : ℂ) * (τ : ℂ)) / (1 + Complex.I * (ωk : ℂ) * (τ : ℂ))))) /
      ((ωj + ωk : ℝ) : ℂ) =
    (((Complex.I * (ωj : ℂ) * (τ : ℂ)) / (1 + Complex.I * (ωj : ℂ) * (τ : ℂ))) *
     star ((Complex.I * (ωk : ℂ) * (τ : ℂ)) / (1 + Complex.I * (ωk : ℂ) * (τ : ℂ)))) := by
  have h1 : (1 : ℂ) + Complex.I * (ωj : ℂ) * (τ : ℂ) ≠ 0 := by
    intro h0; have := congr_arg Complex.re h0; simp at this
  have h2 : (1 : ℂ) - Complex.I * (ωk : ℂ) * (τ : ℂ) ≠ 0 := by
    intro h0; have := congr_arg Complex.re h0; simp at this
  have hsum : (ωj : ℂ) + (ωk : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hstar : star ((Complex.I * (ωk : ℂ) * (τ : ℂ)) / (1 + Complex.I * (ωk : ℂ) * (τ : ℂ))) =
      (-Complex.I * (ωk : ℂ) * (τ : ℂ)) / (1 - Complex.I * (ωk : ℂ) * (τ : ℂ)) := by
    rw [star_div₀, star_add, star_one, star_mul', star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hstar, Complex.ofReal_add, div_eq_iff hsum]
  have hprod : (1 + Complex.I * (ωj : ℂ) * (τ : ℂ)) * (1 - Complex.I * (ωk : ℂ) * (τ : ℂ)) ≠ 0 :=
    mul_ne_zero h1 h2
  apply mul_right_cancel₀ hprod
  have hL1 : (Complex.I * (ωj : ℂ) * (τ : ℂ) / (1 + Complex.I * (ωj : ℂ) * (τ : ℂ))) *
      (1 + Complex.I * (ωj : ℂ) * (τ : ℂ)) = Complex.I * (ωj : ℂ) * (τ : ℂ) :=
    div_mul_cancel₀ _ h1
  have hL2 : (-Complex.I * (ωk : ℂ) * (τ : ℂ) / (1 - Complex.I * (ωk : ℂ) * (τ : ℂ))) *
      (1 - Complex.I * (ωk : ℂ) * (τ : ℂ)) = -Complex.I * (ωk : ℂ) * (τ : ℂ) :=
    div_mul_cancel₀ _ h2
  calc ((ωk : ℂ) * (Complex.I * (ωj : ℂ) * (τ : ℂ) / (1 + Complex.I * (ωj : ℂ) * (τ : ℂ))) +
        (ωj : ℂ) * (-Complex.I * (ωk : ℂ) * (τ : ℂ) / (1 - Complex.I * (ωk : ℂ) * (τ : ℂ)))) *
        ((1 + Complex.I * (ωj : ℂ) * (τ : ℂ)) * (1 - Complex.I * (ωk : ℂ) * (τ : ℂ)))
      = (ωk : ℂ) * ((Complex.I * (ωj : ℂ) * (τ : ℂ) / (1 + Complex.I * (ωj : ℂ) * (τ : ℂ))) *
          (1 + Complex.I * (ωj : ℂ) * (τ : ℂ))) * (1 - Complex.I * (ωk : ℂ) * (τ : ℂ)) +
        (ωj : ℂ) * ((-Complex.I * (ωk : ℂ) * (τ : ℂ) / (1 - Complex.I * (ωk : ℂ) * (τ : ℂ))) *
          (1 - Complex.I * (ωk : ℂ) * (τ : ℂ))) * (1 + Complex.I * (ωj : ℂ) * (τ : ℂ)) := by ring
    _ = (ωk : ℂ) * (Complex.I * (ωj : ℂ) * (τ : ℂ)) * (1 - Complex.I * (ωk : ℂ) * (τ : ℂ)) +
        (ωj : ℂ) * (-Complex.I * (ωk : ℂ) * (τ : ℂ)) * (1 + Complex.I * (ωj : ℂ) * (τ : ℂ)) := by
          rw [hL1, hL2]
    _ = (Complex.I * (ωj : ℂ) * (τ : ℂ)) * (-Complex.I * (ωk : ℂ) * (τ : ℂ)) *
        ((ωj : ℂ) + (ωk : ℂ)) := by ring_nf
    _ = ((Complex.I * (ωj : ℂ) * (τ : ℂ) / (1 + Complex.I * (ωj : ℂ) * (τ : ℂ))) *
          (-Complex.I * (ωk : ℂ) * (τ : ℂ) / (1 - Complex.I * (ωk : ℂ) * (τ : ℂ)))) *
          ((ωj : ℂ) + (ωk : ℂ)) *
          ((1 + Complex.I * (ωj : ℂ) * (τ : ℂ)) * (1 - Complex.I * (ωk : ℂ) * (τ : ℂ))) := by
          rw [show (Complex.I * (ωj : ℂ) * (τ : ℂ)) * (-Complex.I * (ωk : ℂ) * (τ : ℂ)) =
            ((Complex.I * (ωj : ℂ) * (τ : ℂ) / (1 + Complex.I * (ωj : ℂ) * (τ : ℂ))) *
              (1 + Complex.I * (ωj : ℂ) * (τ : ℂ))) *
            ((-Complex.I * (ωk : ℂ) * (τ : ℂ) / (1 - Complex.I * (ωk : ℂ) * (τ : ℂ))) *
              (1 - Complex.I * (ωk : ℂ) * (τ : ℂ))) by rw [hL1, hL2]]; ring

/-- Partial-fraction algebraic identity for the spherical `H`-block kernel. -/
lemma stieltjes_H_kernel_identity {ωj ωk τ : ℝ} (hj : 0 < ωj) (hk : 0 < ωk) :
    ((ωj : ℂ) * ((τ : ℂ) / (1 + Complex.I * (ωj : ℂ) * (τ : ℂ))) +
     (ωk : ℂ) * (star ((τ : ℂ) / (1 + Complex.I * (ωk : ℂ) * (τ : ℂ))))) /
      ((ωj + ωk : ℝ) : ℂ) =
    (τ : ℂ) * ((1 / (1 + Complex.I * (ωj : ℂ) * (τ : ℂ))) *
      star (1 / (1 + Complex.I * (ωk : ℂ) * (τ : ℂ)))) := by
  have h1 : (1 : ℂ) + Complex.I * (ωj : ℂ) * (τ : ℂ) ≠ 0 := by
    intro h0; have := congr_arg Complex.re h0; simp at this
  have h2 : (1 : ℂ) - Complex.I * (ωk : ℂ) * (τ : ℂ) ≠ 0 := by
    intro h0; have := congr_arg Complex.re h0; simp at this
  have hsum : (ωj : ℂ) + (ωk : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hstar1 : star ((τ : ℂ) / (1 + Complex.I * (ωk : ℂ) * (τ : ℂ))) =
      (τ : ℂ) / (1 - Complex.I * (ωk : ℂ) * (τ : ℂ)) := by
    rw [star_div₀, star_add, star_one, star_mul', star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I]; ring
  have hstar2 : star ((1 : ℂ) / (1 + Complex.I * (ωk : ℂ) * (τ : ℂ))) =
      1 / (1 - Complex.I * (ωk : ℂ) * (τ : ℂ)) := by
    rw [star_div₀, star_one, star_add, star_one, star_mul', star_mul', Complex.star_def,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [hstar1, hstar2, Complex.ofReal_add, div_eq_iff hsum]
  have hprod : (1 + Complex.I * (ωj : ℂ) * (τ : ℂ)) * (1 - Complex.I * (ωk : ℂ) * (τ : ℂ)) ≠ 0 :=
    mul_ne_zero h1 h2
  apply mul_right_cancel₀ hprod
  have hL1 : ((1 : ℂ) / (1 + Complex.I * (ωj : ℂ) * (τ : ℂ))) *
      (1 + Complex.I * (ωj : ℂ) * (τ : ℂ)) = 1 := div_mul_cancel₀ _ h1
  have hL2 : ((1 : ℂ) / (1 - Complex.I * (ωk : ℂ) * (τ : ℂ))) *
      (1 - Complex.I * (ωk : ℂ) * (τ : ℂ)) = 1 := div_mul_cancel₀ _ h2
  have hT1 : ((τ : ℂ) / (1 + Complex.I * (ωj : ℂ) * (τ : ℂ))) *
      (1 + Complex.I * (ωj : ℂ) * (τ : ℂ)) = (τ : ℂ) := div_mul_cancel₀ _ h1
  have hT2 : ((τ : ℂ) / (1 - Complex.I * (ωk : ℂ) * (τ : ℂ))) *
      (1 - Complex.I * (ωk : ℂ) * (τ : ℂ)) = (τ : ℂ) := div_mul_cancel₀ _ h2
  calc ((ωj : ℂ) * ((τ : ℂ) / (1 + Complex.I * (ωj : ℂ) * (τ : ℂ))) +
        (ωk : ℂ) * ((τ : ℂ) / (1 - Complex.I * (ωk : ℂ) * (τ : ℂ)))) *
        ((1 + Complex.I * (ωj : ℂ) * (τ : ℂ)) * (1 - Complex.I * (ωk : ℂ) * (τ : ℂ)))
      = (ωj : ℂ) * (((τ : ℂ) / (1 + Complex.I * (ωj : ℂ) * (τ : ℂ))) *
          (1 + Complex.I * (ωj : ℂ) * (τ : ℂ))) * (1 - Complex.I * (ωk : ℂ) * (τ : ℂ)) +
        (ωk : ℂ) * (((τ : ℂ) / (1 - Complex.I * (ωk : ℂ) * (τ : ℂ))) *
          (1 - Complex.I * (ωk : ℂ) * (τ : ℂ))) * (1 + Complex.I * (ωj : ℂ) * (τ : ℂ)) := by ring
    _ = (ωj : ℂ) * (τ : ℂ) * (1 - Complex.I * (ωk : ℂ) * (τ : ℂ)) +
        (ωk : ℂ) * (τ : ℂ) * (1 + Complex.I * (ωj : ℂ) * (τ : ℂ)) := by rw [hT1, hT2]
    _ = (τ : ℂ) * (1 * 1) * ((ωj : ℂ) + (ωk : ℂ)) := by ring
    _ = (τ : ℂ) * ((1 / (1 + Complex.I * (ωj : ℂ) * (τ : ℂ))) *
          (1 / (1 - Complex.I * (ωk : ℂ) * (τ : ℂ)))) * ((ωj : ℂ) + (ωk : ℂ)) *
          ((1 + Complex.I * (ωj : ℂ) * (τ : ℂ)) * (1 - Complex.I * (ωk : ℂ) * (τ : ℂ))) := by
          rw [show (1 : ℂ) * 1 =
            ((1 / (1 + Complex.I * (ωj : ℂ) * (τ : ℂ))) * (1 + Complex.I * (ωj : ℂ) * (τ : ℂ))) *
            ((1 / (1 - Complex.I * (ωk : ℂ) * (τ : ℂ))) * (1 - Complex.I * (ωk : ℂ) * (τ : ℂ)))
            by rw [hL1, hL2]]; ring

/-- Partial-fraction algebraic identity for the periodic MT `K⁽⁰⁾` kernel. -/
lemma stieltjes_K0_kernel_identity {ωj ωk lam : ℝ} (hj : 0 < ωj) (hk : 0 < ωk) :
    Complex.I * (((lam : ℂ) + Complex.I * (ωj : ℂ))⁻¹ -
      star (((lam : ℂ) + Complex.I * (ωk : ℂ))⁻¹)) / ((ωj + ωk : ℝ) : ℂ) =
    ((lam : ℂ) + Complex.I * (ωj : ℂ))⁻¹ * star (((lam : ℂ) + Complex.I * (ωk : ℂ))⁻¹) := by
  have h1 : (lam : ℂ) + Complex.I * (ωj : ℂ) ≠ 0 := by
    intro h0; have := congr_arg Complex.im h0; simp at this; linarith
  have h2 : (lam : ℂ) - Complex.I * (ωk : ℂ) ≠ 0 := by
    intro h0; have := congr_arg Complex.im h0; simp at this; linarith
  have hsum : (ωj : ℂ) + (ωk : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hstar : star (((lam : ℂ) + Complex.I * (ωk : ℂ))⁻¹) =
      ((lam : ℂ) - Complex.I * (ωk : ℂ))⁻¹ := by
    rw [star_inv₀, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I]; ring
  rw [hstar, Complex.ofReal_add, div_eq_iff hsum]
  apply mul_right_cancel₀ (mul_ne_zero h1 h2)
  have hL1 : ((lam : ℂ) + Complex.I * (ωj : ℂ))⁻¹ * ((lam : ℂ) + Complex.I * (ωj : ℂ)) = 1 :=
    inv_mul_cancel₀ h1
  have hL2 : ((lam : ℂ) - Complex.I * (ωk : ℂ))⁻¹ * ((lam : ℂ) - Complex.I * (ωk : ℂ)) = 1 :=
    inv_mul_cancel₀ h2
  calc Complex.I * (((lam : ℂ) + Complex.I * (ωj : ℂ))⁻¹ - ((lam : ℂ) - Complex.I * (ωk : ℂ))⁻¹) *
        (((lam : ℂ) + Complex.I * (ωj : ℂ)) * ((lam : ℂ) - Complex.I * (ωk : ℂ)))
      = Complex.I * ((((lam : ℂ) + Complex.I * (ωj : ℂ))⁻¹ * ((lam : ℂ) + Complex.I * (ωj : ℂ))) *
          ((lam : ℂ) - Complex.I * (ωk : ℂ)) -
          (((lam : ℂ) - Complex.I * (ωk : ℂ))⁻¹ * ((lam : ℂ) - Complex.I * (ωk : ℂ))) *
          ((lam : ℂ) + Complex.I * (ωj : ℂ))) := by ring
    _ = Complex.I * (1 * ((lam : ℂ) - Complex.I * (ωk : ℂ)) - 1 * ((lam : ℂ) + Complex.I * (ωj : ℂ))) := by
          rw [hL1, hL2]
    _ = (1 * 1) * ((ωj : ℂ) + (ωk : ℂ)) := by ring_nf; simp only [Complex.I_sq]; ring
    _ = ((lam : ℂ) + Complex.I * (ωj : ℂ))⁻¹ * ((lam : ℂ) - Complex.I * (ωk : ℂ))⁻¹ *
          ((ωj : ℂ) + (ωk : ℂ)) *
          (((lam : ℂ) + Complex.I * (ωj : ℂ)) * ((lam : ℂ) - Complex.I * (ωk : ℂ))) := by
          rw [show (1 : ℂ) * 1 =
            (((lam : ℂ) + Complex.I * (ωj : ℂ))⁻¹ * ((lam : ℂ) + Complex.I * (ωj : ℂ))) *
            (((lam : ℂ) - Complex.I * (ωk : ℂ))⁻¹ * ((lam : ℂ) - Complex.I * (ωk : ℂ)))
            by rw [hL1, hL2]]; ring

/-- Partial-fraction algebraic identity for the periodic MT `K⁽¹⁾` kernel. -/
lemma stieltjes_K1_kernel_identity {ωj ωk lam : ℝ} (hj : 0 < ωj) (hk : 0 < ωk) :
    ((ωj : ℂ) * ((lam : ℂ) + Complex.I * (ωj : ℂ))⁻¹ +
      (ωk : ℂ) * star (((lam : ℂ) + Complex.I * (ωk : ℂ))⁻¹)) / ((ωj + ωk : ℝ) : ℂ) =
    (lam : ℂ) * (((lam : ℂ) + Complex.I * (ωj : ℂ))⁻¹ *
      star (((lam : ℂ) + Complex.I * (ωk : ℂ))⁻¹)) := by
  have h1 : (lam : ℂ) + Complex.I * (ωj : ℂ) ≠ 0 := by
    intro h0; have := congr_arg Complex.im h0; simp at this; linarith
  have h2 : (lam : ℂ) - Complex.I * (ωk : ℂ) ≠ 0 := by
    intro h0; have := congr_arg Complex.im h0; simp at this; linarith
  have hsum : (ωj : ℂ) + (ωk : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hstar : star (((lam : ℂ) + Complex.I * (ωk : ℂ))⁻¹) =
      ((lam : ℂ) - Complex.I * (ωk : ℂ))⁻¹ := by
    rw [star_inv₀, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I]; ring
  rw [hstar, Complex.ofReal_add, div_eq_iff hsum]
  apply mul_right_cancel₀ (mul_ne_zero h1 h2)
  have hL1 : ((lam : ℂ) + Complex.I * (ωj : ℂ))⁻¹ * ((lam : ℂ) + Complex.I * (ωj : ℂ)) = 1 :=
    inv_mul_cancel₀ h1
  have hL2 : ((lam : ℂ) - Complex.I * (ωk : ℂ))⁻¹ * ((lam : ℂ) - Complex.I * (ωk : ℂ)) = 1 :=
    inv_mul_cancel₀ h2
  calc ((ωj : ℂ) * ((lam : ℂ) + Complex.I * (ωj : ℂ))⁻¹ +
        (ωk : ℂ) * ((lam : ℂ) - Complex.I * (ωk : ℂ))⁻¹) *
        (((lam : ℂ) + Complex.I * (ωj : ℂ)) * ((lam : ℂ) - Complex.I * (ωk : ℂ)))
      = (ωj : ℂ) * (((lam : ℂ) + Complex.I * (ωj : ℂ))⁻¹ * ((lam : ℂ) + Complex.I * (ωj : ℂ))) *
          ((lam : ℂ) - Complex.I * (ωk : ℂ)) +
        (ωk : ℂ) * (((lam : ℂ) - Complex.I * (ωk : ℂ))⁻¹ * ((lam : ℂ) - Complex.I * (ωk : ℂ))) *
          ((lam : ℂ) + Complex.I * (ωj : ℂ)) := by ring
    _ = (ωj : ℂ) * 1 * ((lam : ℂ) - Complex.I * (ωk : ℂ)) +
        (ωk : ℂ) * 1 * ((lam : ℂ) + Complex.I * (ωj : ℂ)) := by rw [hL1, hL2]
    _ = (lam : ℂ) * (1 * 1) * ((ωj : ℂ) + (ωk : ℂ)) := by ring
    _ = (lam : ℂ) * (((lam : ℂ) + Complex.I * (ωj : ℂ))⁻¹ * ((lam : ℂ) - Complex.I * (ωk : ℂ))⁻¹) *
          ((ωj : ℂ) + (ωk : ℂ)) *
          (((lam : ℂ) + Complex.I * (ωj : ℂ)) * ((lam : ℂ) - Complex.I * (ωk : ℂ))) := by
          rw [show (1 : ℂ) * 1 =
            (((lam : ℂ) + Complex.I * (ωj : ℂ))⁻¹ * ((lam : ℂ) + Complex.I * (ωj : ℂ))) *
            (((lam : ℂ) - Complex.I * (ωk : ℂ))⁻¹ * ((lam : ℂ) - Complex.I * (ωk : ℂ)))
            by rw [hL1, hL2]]; ring

/-- Helper: rank-1 Gram block `(f j * star (f k)) * (M α β)` is positive semidefinite
whenever `M : Matrix ι ι ℝ` is PSD. -/
lemma posSemidef_gram_block {N : ℕ} (f : Fin N → ℂ) {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    (Matrix.of fun (p q : Fin N × ι) =>
      f p.1 * star (f q.1) * (M p.2 q.2 : ℂ)).PosSemidef := by
  let C : Matrix ι (Fin N × ι) ℂ := fun α p => if α = p.2 then star (f p.1) else 0
  have hMC : (ofRealMat M).PosSemidef := posSemidef_ofRealMat hM
  have heq : (Matrix.of fun (p q : Fin N × ι) => f p.1 * star (f q.1) * (M p.2 q.2 : ℂ)) =
      Cᴴ * ofRealMat M * C := by
    ext ⟨j, α⟩ ⟨k, β⟩
    change f j * star (f k) * (M α β : ℂ) =
      ∑ γ : ι, (∑ δ : ι, star (C δ (j, α)) * ofRealMat M δ γ) * C γ (k, β)
    simp only [C, ofRealMat, star_ite, star_zero, star_star, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [heq]
  exact hMC.conjTranspose_mul_mul_same C

/-- **Theorem 1(a) — Spherical Block Stieltjes–Pick Positivity (`G ⪰ 0` and `H ⪰ 0`, eq. `eq:thm1_GH`):**
For any finite spherical spectral measure `(τ, M)` (`τ_k > 0`, `M_k ⪰ 0`) and any `N` positive
frequencies `ω_1, ..., ω_N > 0`, both `MN × MN` block Hermitian matrices `G` and `H` are
positive semidefinite. -/
theorem theorem1a_spherical_GH_posSemidef {K : Type*} [Fintype K] {N : ℕ}
    (τ : K → ℝ) (hτ : ∀ k, 0 < τ k)
    (M : K → Matrix ι ι ℝ) (hM : ∀ k, (M k).PosSemidef)
    (ω : Fin N → ℝ) (hω : ∀ j, 0 < ω j) :
    let Q : Fin N → Matrix ι ι ℂ := fun j α β =>
      ∑ k : K, ((Complex.I * (ω j : ℂ) * (τ k : ℂ)) /
        (1 + Complex.I * (ω j : ℂ) * (τ k : ℂ))) * (M k α β : ℂ)
    let F : Fin N → Matrix ι ι ℂ := fun j α β =>
      ∑ k : K, ((τ k : ℂ) / (1 + Complex.I * (ω j : ℂ) * (τ k : ℂ))) * (M k α β : ℂ)
    (GBlock Q ω).PosSemidef ∧ (HBlock F ω).PosSemidef := by
  intro Q F
  have hM_sym : ∀ k α β, M k β α = M k α β := fun k α β => by
    have := congr_fun (congr_fun (hM k).1 α) β; simpa [conjTranspose_apply] using this
  constructor
  · have hG_eq : GBlock Q ω = ∑ k : K, Matrix.of (fun (p q : Fin N × ι) =>
        ((Complex.I * (ω p.1 : ℂ) * (τ k : ℂ)) / (1 + Complex.I * (ω p.1 : ℂ) * (τ k : ℂ))) *
        star ((Complex.I * (ω q.1 : ℂ) * (τ k : ℂ)) / (1 + Complex.I * (ω q.1 : ℂ) * (τ k : ℂ))) *
        (M k p.2 q.2 : ℂ)) := by
      ext ⟨j, α⟩ ⟨l, β⟩
      simp only [GBlock, Matrix.sum_apply, Matrix.of_apply, conjTranspose_apply]
      change ((ω l : ℂ) * Q j α β + (ω j : ℂ) * star (Q l β α)) / ((ω j + ω l : ℝ) : ℂ) =
        ∑ k : K, ((Complex.I * (ω j : ℂ) * (τ k : ℂ)) / (1 + Complex.I * (ω j : ℂ) * (τ k : ℂ))) *
          star ((Complex.I * (ω l : ℂ) * (τ k : ℂ)) / (1 + Complex.I * (ω l : ℂ) * (τ k : ℂ))) *
          (M k α β : ℂ)
      simp only [Q, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hms : M k β α = M k α β := hM_sym k α β
      rw [hms]
      have hid := stieltjes_G_kernel_identity (τ := τ k) (hω j) (hω l)
      simp only [Complex.star_def] at hid
      have hfac : ((ω l : ℂ) * ((Complex.I * (ω j : ℂ) * (τ k : ℂ)) / (1 + Complex.I * (ω j : ℂ) * (τ k : ℂ)) * (M k α β : ℂ)) +
            (ω j : ℂ) * ((starRingEnd ℂ) ((Complex.I * (ω l : ℂ) * (τ k : ℂ)) / (1 + Complex.I * (ω l : ℂ) * (τ k : ℂ))) * (M k α β : ℂ))) /
            ((ω j + ω l : ℝ) : ℂ) =
          (((ω l : ℂ) * ((Complex.I * (ω j : ℂ) * (τ k : ℂ)) / (1 + Complex.I * (ω j : ℂ) * (τ k : ℂ))) +
              (ω j : ℂ) * ((starRingEnd ℂ) ((Complex.I * (ω l : ℂ) * (τ k : ℂ)) / (1 + Complex.I * (ω l : ℂ) * (τ k : ℂ))))) /
              ((ω j + ω l : ℝ) : ℂ)) * (M k α β : ℂ) := by ring
      rw [hfac, hid]
    rw [hG_eq]
    exact Matrix.posSemidef_sum Finset.univ fun k _ =>
      posSemidef_gram_block
        (fun j => (Complex.I * (ω j : ℂ) * (τ k : ℂ)) / (1 + Complex.I * (ω j : ℂ) * (τ k : ℂ)))
        (hM k)
  · have hH_eq : HBlock F ω = ∑ k : K, Matrix.of (fun (p q : Fin N × ι) =>
        (1 / (1 + Complex.I * (ω p.1 : ℂ) * (τ k : ℂ))) *
        star (1 / (1 + Complex.I * (ω q.1 : ℂ) * (τ k : ℂ))) *
        ((τ k • M k) p.2 q.2 : ℂ)) := by
      ext ⟨j, α⟩ ⟨l, β⟩
      simp only [HBlock, Matrix.sum_apply, Matrix.of_apply, conjTranspose_apply]
      change ((ω j : ℂ) * F j α β + (ω l : ℂ) * star (F l β α)) / ((ω j + ω l : ℝ) : ℂ) =
        ∑ k : K, (1 / (1 + Complex.I * (ω j : ℂ) * (τ k : ℂ))) *
          star (1 / (1 + Complex.I * (ω l : ℂ) * (τ k : ℂ))) *
          ((τ k • M k) α β : ℂ)
      simp only [F, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hms : M k β α = M k α β := hM_sym k α β
      rw [hms]
      have hid := stieltjes_H_kernel_identity (τ := τ k) (hω j) (hω l)
      simp only [Complex.star_def] at hid
      have hfac : ((ω j : ℂ) * ((τ k : ℂ) / (1 + Complex.I * (ω j : ℂ) * (τ k : ℂ)) * (M k α β : ℂ)) +
            (ω l : ℂ) * ((starRingEnd ℂ) ((τ k : ℂ) / (1 + Complex.I * (ω l : ℂ) * (τ k : ℂ))) * (M k α β : ℂ))) /
            ((ω j + ω l : ℝ) : ℂ) =
          (((ω j : ℂ) * ((τ k : ℂ) / (1 + Complex.I * (ω j : ℂ) * (τ k : ℂ))) +
              (ω l : ℂ) * ((starRingEnd ℂ) ((τ k : ℂ) / (1 + Complex.I * (ω l : ℂ) * (τ k : ℂ))))) /
              ((ω j + ω l : ℝ) : ℂ)) * (M k α β : ℂ) := by ring
      have hsm : ((τ k • M k) α β : ℂ) = (τ k : ℂ) * (M k α β : ℂ) := by
        simp [Matrix.smul_apply]
      rw [hfac, hid, hsm]; ring
    rw [hH_eq]
    exact Matrix.posSemidef_sum Finset.univ fun k _ =>
      posSemidef_gram_block
        (fun j => 1 / (1 + Complex.I * (ω j : ℂ) * (τ k : ℂ)))
        ((hM k).smul (le_of_lt (hτ k)))

/-- **Theorem 1(a) — Periodic MT Block Stieltjes–Pick Positivity (`K⁽⁰⁾ ⪰ 0` and `K⁽¹⁾ ⪰ 0`, eq. `eq:thm1_K`):**
For any `A₀ ⪰ 0`, `M₀ ⪰ 0`, finite positive spectrum `(lam_k, W_k)` (`lam_k > 0`, `W_k ⪰ 0`),
and `N` positive frequencies `ω_1, ..., ω_N > 0`, both `2N × 2N` block Hermitian matrices `K⁽⁰⁾`
and `K⁽¹⁾` are positive semidefinite; moreover `K⁽⁰⁾ ⪰ e₀ M₀ e₀ᴴ` and
`K⁽¹⁾ ⪰ (1 ⊗ I₂) A₀ (1 ⊗ I₂)ᴴ`. -/
theorem theorem1a_periodic_K0K1_posSemidef {K : Type*} [Fintype K] {N : ℕ}
    (A0 M0 : Matrix (Fin 2) (Fin 2) ℝ) (hA0 : A0.PosSemidef) (hM0 : M0.PosSemidef)
    (lam : K → ℝ) (hlam : ∀ k, 0 < lam k)
    (W : K → Matrix (Fin 2) (Fin 2) ℝ) (hW : ∀ k, (W k).PosSemidef)
    (ω : Fin N → ℝ) (hω : ∀ j, 0 < ω j) :
    let C : Fin N → Matrix (Fin 2) (Fin 2) ℂ := fun j a b =>
      (A0 a b : ℂ) + (M0 a b : ℂ) / (Complex.I * (ω j : ℂ)) +
        ∑ k : K, ((lam k : ℂ) + Complex.I * (ω j : ℂ))⁻¹ * (W k a b : ℂ)
    (K0Block C ω).PosSemidef ∧ (K1Block C ω).PosSemidef ∧
    LoewnerLE (e0Stack ω * ofRealMat M0 * (e0Stack ω)ᴴ) (K0Block C ω) ∧
    LoewnerLE (onesBlock * ofRealMat A0 * (onesBlock (N := N))ᴴ) (K1Block C ω) := by
  intro C
  have hA0_sym : ∀ a b, A0 b a = A0 a b := fun a b => by
    have := congr_fun (congr_fun hA0.1 a) b; simpa [conjTranspose_apply] using this
  have hM0_sym : ∀ a b, M0 b a = M0 a b := fun a b => by
    have := congr_fun (congr_fun hM0.1 a) b; simpa [conjTranspose_apply] using this
  have hW_sym : ∀ k a b, W k b a = W k a b := fun k a b => by
    have := congr_fun (congr_fun (hW k).1 a) b; simpa [conjTranspose_apply] using this
  have hK0_decomp : K0Block C ω =
      e0Stack ω * ofRealMat M0 * (e0Stack ω)ᴴ +
      ∑ k : K, Matrix.of (fun (p q : Fin N × Fin 2) =>
        ((lam k : ℂ) + Complex.I * (ω p.1 : ℂ))⁻¹ *
        star (((lam k : ℂ) + Complex.I * (ω q.1 : ℂ))⁻¹) * (W k p.2 q.2 : ℂ)) := by
    ext ⟨j, a⟩ ⟨l, b⟩
    have hj0 : (ω j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hω j))
    have hl0 : (ω l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hω l))
    have hsum : (ω j : ℂ) + (ω l : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by linarith [hω j, hω l])
    have he0_entry : (e0Stack ω * ofRealMat M0 * (e0Stack ω)ᴴ) (j, a) (l, b) =
        ((ω j : ℂ)⁻¹) * ((ω l : ℂ)⁻¹) * (M0 a b : ℂ) := by
      change ∑ c : Fin 2, (∑ d : Fin 2, e0Stack ω (j, a) d * ofRealMat M0 d c) *
          star (e0Stack ω (l, b) c) = _
      simp only [e0Stack, ofRealMat, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        star_ite, star_zero, Complex.star_def, map_inv₀, Complex.conj_ofReal]
      ring
    change Complex.I * (C j a b - star (C l b a)) / ((ω j + ω l : ℝ) : ℂ) =
      (e0Stack ω * ofRealMat M0 * (e0Stack ω)ᴴ) (j, a) (l, b) +
      (∑ k : K, Matrix.of (fun (p q : Fin N × Fin 2) =>
        ((lam k : ℂ) + Complex.I * (ω p.1 : ℂ))⁻¹ *
        star (((lam k : ℂ) + Complex.I * (ω q.1 : ℂ))⁻¹) * (W k p.2 q.2 : ℂ))) (j, a) (l, b)
    rw [he0_entry]
    simp only [C, Matrix.sum_apply, Matrix.of_apply, star_add, star_div₀, star_mul', star_sum,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    have hterm_M0 : Complex.I * ((M0 a b : ℂ) / (Complex.I * (ω j : ℂ)) -
        (M0 a b : ℂ) / ((ω l : ℂ) * -Complex.I)) / ((ω j + ω l : ℝ) : ℂ) =
        (ω j : ℂ)⁻¹ * (ω l : ℂ)⁻¹ * (M0 a b : ℂ) := by
      rw [Complex.ofReal_add, div_eq_iff hsum]
      apply mul_right_cancel₀ (mul_ne_zero hj0 hl0)
      have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
      have h1 : (M0 a b : ℂ) / (Complex.I * (ω j : ℂ)) * (Complex.I * (ω j : ℂ)) = (M0 a b : ℂ) :=
        div_mul_cancel₀ _ (mul_ne_zero hI0 hj0)
      have h2 : (M0 a b : ℂ) / ((ω l : ℂ) * -Complex.I) * ((ω l : ℂ) * -Complex.I) = (M0 a b : ℂ) :=
        div_mul_cancel₀ _ (mul_ne_zero hl0 (neg_ne_zero.mpr hI0))
      have hinv1 : (ω j : ℂ)⁻¹ * (ω j : ℂ) = 1 := inv_mul_cancel₀ hj0
      have hinv2 : (ω l : ℂ)⁻¹ * (ω l : ℂ) = 1 := inv_mul_cancel₀ hl0
      calc Complex.I * ((M0 a b : ℂ) / (Complex.I * (ω j : ℂ)) -
            (M0 a b : ℂ) / ((ω l : ℂ) * -Complex.I)) * ((ω j : ℂ) * (ω l : ℂ))
          = ((M0 a b : ℂ) / (Complex.I * (ω j : ℂ)) * (Complex.I * (ω j : ℂ))) * (ω l : ℂ) +
            ((M0 a b : ℂ) / ((ω l : ℂ) * -Complex.I) * ((ω l : ℂ) * -Complex.I)) * (ω j : ℂ) := by ring
        _ = (M0 a b : ℂ) * (ω l : ℂ) + (M0 a b : ℂ) * (ω j : ℂ) := by rw [h1, h2]
        _ = (1 * 1) * (M0 a b : ℂ) * ((ω j : ℂ) + (ω l : ℂ)) := by ring
        _ = (ω j : ℂ)⁻¹ * (ω l : ℂ)⁻¹ * (M0 a b : ℂ) * ((ω j : ℂ) + (ω l : ℂ)) *
            ((ω j : ℂ) * (ω l : ℂ)) := by
            rw [show (1 : ℂ) * 1 = ((ω j : ℂ)⁻¹ * (ω j : ℂ)) * ((ω l : ℂ)⁻¹ * (ω l : ℂ))
              by rw [hinv1, hinv2]]; ring
    have hterm_W : Complex.I * ((∑ k : K, ((lam k : ℂ) + Complex.I * (ω j : ℂ))⁻¹ * (W k a b : ℂ)) -
        (∑ k : K, (W k b a : ℂ) * (starRingEnd ℂ) (((lam k : ℂ) + Complex.I * (ω l : ℂ))⁻¹))) /
        ((ω j + ω l : ℝ) : ℂ) =
        ∑ k : K, ((lam k : ℂ) + Complex.I * (ω j : ℂ))⁻¹ *
          (starRingEnd ℂ) (((lam k : ℂ) + Complex.I * (ω l : ℂ))⁻¹) * (W k a b : ℂ) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hw : W k b a = W k a b := hW_sym k a b
      rw [hw]
      have hid := stieltjes_K0_kernel_identity (lam := lam k) (hω j) (hω l)
      simp only [Complex.star_def] at hid
      have hfac : Complex.I * (((lam k : ℂ) + Complex.I * (ω j : ℂ))⁻¹ * (W k a b : ℂ) -
              (W k a b : ℂ) * (starRingEnd ℂ) (((lam k : ℂ) + Complex.I * (ω l : ℂ))⁻¹)) /
              ((ω j + ω l : ℝ) : ℂ) =
          (Complex.I * (((lam k : ℂ) + Complex.I * (ω j : ℂ))⁻¹ -
              (starRingEnd ℂ) (((lam k : ℂ) + Complex.I * (ω l : ℂ))⁻¹)) /
              ((ω j + ω l : ℝ) : ℂ)) * (W k a b : ℂ) := by ring
      rw [hfac, hid]
    have hA_eq : A0 b a = A0 a b := hA0_sym a b
    have hM_eq : M0 b a = M0 a b := hM0_sym a b
    rw [hA_eq, hM_eq]
    have hA_cancel : (A0 a b : ℂ) + (M0 a b : ℂ) / (Complex.I * (ω j : ℂ)) +
          ∑ k : K, ((lam k : ℂ) + Complex.I * (ω j : ℂ))⁻¹ * (W k a b : ℂ) -
          ((A0 a b : ℂ) + (M0 a b : ℂ) / ((ω l : ℂ) * -Complex.I) +
          ∑ k : K, (W k b a : ℂ) * (starRingEnd ℂ) (((lam k : ℂ) + Complex.I * (ω l : ℂ))⁻¹)) =
        ((M0 a b : ℂ) / (Complex.I * (ω j : ℂ)) - (M0 a b : ℂ) / ((ω l : ℂ) * -Complex.I)) +
        ((∑ k : K, ((lam k : ℂ) + Complex.I * (ω j : ℂ))⁻¹ * (W k a b : ℂ)) -
         (∑ k : K, (W k b a : ℂ) * (starRingEnd ℂ) (((lam k : ℂ) + Complex.I * (ω l : ℂ))⁻¹))) := by
      ring
    have hgoal_rew : Complex.I * ((A0 a b : ℂ) + (M0 a b : ℂ) / (Complex.I * (ω j : ℂ)) +
          ∑ k : K, ((lam k : ℂ) + Complex.I * (ω j : ℂ))⁻¹ * (W k a b : ℂ) -
          ((A0 a b : ℂ) + (M0 a b : ℂ) / ((ω l : ℂ) * -Complex.I) +
          ∑ k : K, (W k b a : ℂ) * (starRingEnd ℂ) (((lam k : ℂ) + Complex.I * (ω l : ℂ))⁻¹))) /
          ((ω j + ω l : ℝ) : ℂ) =
        (ω j : ℂ)⁻¹ * (ω l : ℂ)⁻¹ * (M0 a b : ℂ) +
        ∑ k : K, ((lam k : ℂ) + Complex.I * (ω j : ℂ))⁻¹ *
          (starRingEnd ℂ) (((lam k : ℂ) + Complex.I * (ω l : ℂ))⁻¹) * (W k a b : ℂ) := by
      rw [hA_cancel, mul_add, add_div, hterm_M0, hterm_W]
    have hswapW : (∑ k : K, (starRingEnd ℂ) (((lam k : ℂ) + Complex.I * (ω l : ℂ))⁻¹) * (W k b a : ℂ)) =
        ∑ k : K, (W k b a : ℂ) * (starRingEnd ℂ) (((lam k : ℂ) + Complex.I * (ω l : ℂ))⁻¹) :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hcommI : (-Complex.I * (ω l : ℂ)) = (ω l : ℂ) * -Complex.I := mul_comm _ _
    rw [hswapW, hcommI]
    exact hgoal_rew
  have hK1_decomp : K1Block C ω =
      onesBlock * ofRealMat A0 * (onesBlock (N := N))ᴴ +
      ∑ k : K, Matrix.of (fun (p q : Fin N × Fin 2) =>
        ((lam k : ℂ) + Complex.I * (ω p.1 : ℂ))⁻¹ *
        star (((lam k : ℂ) + Complex.I * (ω q.1 : ℂ))⁻¹) * ((lam k • W k) p.2 q.2 : ℂ)) := by
    ext ⟨j, a⟩ ⟨l, b⟩
    have hj0 : (ω j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hω j))
    have hl0 : (ω l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hω l))
    have hsum : (ω j : ℂ) + (ω l : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by linarith [hω j, hω l])
    have h1_entry : (onesBlock * ofRealMat A0 * (onesBlock (N := N))ᴴ) (j, a) (l, b) = (A0 a b : ℂ) := by
      change ∑ c : Fin 2, (∑ d : Fin 2, onesBlock (N := N) (j, a) d * ofRealMat A0 d c) *
          star (onesBlock (N := N) (l, b) c) = _
      simp [onesBlock, ofRealMat]
    change ((ω j : ℂ) * C j a b + (ω l : ℂ) * star (C l b a)) / ((ω j + ω l : ℝ) : ℂ) =
      (onesBlock * ofRealMat A0 * (onesBlock (N := N))ᴴ) (j, a) (l, b) +
      (∑ k : K, Matrix.of (fun (p q : Fin N × Fin 2) =>
        ((lam k : ℂ) + Complex.I * (ω p.1 : ℂ))⁻¹ *
        star (((lam k : ℂ) + Complex.I * (ω q.1 : ℂ))⁻¹) * ((lam k • W k) p.2 q.2 : ℂ))) (j, a) (l, b)
    rw [h1_entry]
    simp only [C, Matrix.sum_apply, Matrix.of_apply, star_add, star_div₀, star_mul', star_sum,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    have hA_eq : A0 b a = A0 a b := hA0_sym a b
    have hM_eq : M0 b a = M0 a b := hM0_sym a b
    rw [hA_eq, hM_eq]
    have hterm_AM : ((ω j : ℂ) * ((A0 a b : ℂ) + (M0 a b : ℂ) / (Complex.I * (ω j : ℂ))) +
        (ω l : ℂ) * ((A0 a b : ℂ) + (M0 a b : ℂ) / ((ω l : ℂ) * -Complex.I))) /
        ((ω j + ω l : ℝ) : ℂ) = (A0 a b : ℂ) := by
      rw [Complex.ofReal_add, div_eq_iff hsum]
      have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
      have h1 : (ω j : ℂ) * ((M0 a b : ℂ) / (Complex.I * (ω j : ℂ))) = (M0 a b : ℂ) / Complex.I := by
        rw [eq_div_iff hI0]
        calc (ω j : ℂ) * ((M0 a b : ℂ) / (Complex.I * (ω j : ℂ))) * Complex.I
            = (M0 a b : ℂ) / (Complex.I * (ω j : ℂ)) * (Complex.I * (ω j : ℂ)) := by ring
          _ = (M0 a b : ℂ) := div_mul_cancel₀ _ (mul_ne_zero hI0 hj0)
      have h2 : (ω l : ℂ) * ((M0 a b : ℂ) / ((ω l : ℂ) * -Complex.I)) = -(M0 a b : ℂ) / Complex.I := by
        rw [eq_div_iff hI0]
        calc (ω l : ℂ) * ((M0 a b : ℂ) / ((ω l : ℂ) * -Complex.I)) * Complex.I
            = -((M0 a b : ℂ) / ((ω l : ℂ) * -Complex.I) * ((ω l : ℂ) * -Complex.I)) := by ring
          _ = -(M0 a b : ℂ) := by rw [div_mul_cancel₀ _ (mul_ne_zero hl0 (neg_ne_zero.mpr hI0))]
      calc (ω j : ℂ) * ((A0 a b : ℂ) + (M0 a b : ℂ) / (Complex.I * (ω j : ℂ))) +
            (ω l : ℂ) * ((A0 a b : ℂ) + (M0 a b : ℂ) / ((ω l : ℂ) * -Complex.I))
          = (ω j : ℂ) * (A0 a b : ℂ) + (ω j : ℂ) * ((M0 a b : ℂ) / (Complex.I * (ω j : ℂ))) +
            (ω l : ℂ) * (A0 a b : ℂ) + (ω l : ℂ) * ((M0 a b : ℂ) / ((ω l : ℂ) * -Complex.I)) := by ring
        _ = (ω j : ℂ) * (A0 a b : ℂ) + (M0 a b : ℂ) / Complex.I +
            (ω l : ℂ) * (A0 a b : ℂ) + -(M0 a b : ℂ) / Complex.I := by rw [h1, h2]
        _ = (A0 a b : ℂ) * ((ω j : ℂ) + (ω l : ℂ)) := by ring
    have hterm_W : ((ω j : ℂ) * (∑ k : K, ((lam k : ℂ) + Complex.I * (ω j : ℂ))⁻¹ * (W k a b : ℂ)) +
        (ω l : ℂ) * (∑ k : K, (W k b a : ℂ) * (starRingEnd ℂ) (((lam k : ℂ) + Complex.I * (ω l : ℂ))⁻¹))) /
        ((ω j + ω l : ℝ) : ℂ) =
        ∑ k : K, ((lam k : ℂ) + Complex.I * (ω j : ℂ))⁻¹ *
          (starRingEnd ℂ) (((lam k : ℂ) + Complex.I * (ω l : ℂ))⁻¹) * ((lam k : ℂ) * (W k a b : ℂ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hw : W k b a = W k a b := hW_sym k a b
      rw [hw]
      have hid := stieltjes_K1_kernel_identity (lam := lam k) (hω j) (hω l)
      simp only [Complex.star_def] at hid
      have hfac : ((ω j : ℂ) * (((lam k : ℂ) + Complex.I * (ω j : ℂ))⁻¹ * (W k a b : ℂ)) +
            (ω l : ℂ) * ((W k a b : ℂ) * (starRingEnd ℂ) (((lam k : ℂ) + Complex.I * (ω l : ℂ))⁻¹))) /
            ((ω j + ω l : ℝ) : ℂ) =
          (((ω j : ℂ) * ((lam k : ℂ) + Complex.I * (ω j : ℂ))⁻¹ +
              (ω l : ℂ) * (starRingEnd ℂ) (((lam k : ℂ) + Complex.I * (ω l : ℂ))⁻¹)) /
              ((ω j + ω l : ℝ) : ℂ)) * (W k a b : ℂ) := by ring
      rw [hfac, hid]; ring
    have hsplit_num : (ω j : ℂ) * ((A0 a b : ℂ) + (M0 a b : ℂ) / (Complex.I * (ω j : ℂ)) +
          ∑ k : K, ((lam k : ℂ) + Complex.I * (ω j : ℂ))⁻¹ * (W k a b : ℂ)) +
        (ω l : ℂ) * ((A0 a b : ℂ) + (M0 a b : ℂ) / ((ω l : ℂ) * -Complex.I) +
          ∑ k : K, (W k b a : ℂ) * (starRingEnd ℂ) (((lam k : ℂ) + Complex.I * (ω l : ℂ))⁻¹)) =
        ((ω j : ℂ) * ((A0 a b : ℂ) + (M0 a b : ℂ) / (Complex.I * (ω j : ℂ))) +
         (ω l : ℂ) * ((A0 a b : ℂ) + (M0 a b : ℂ) / ((ω l : ℂ) * -Complex.I))) +
        ((ω j : ℂ) * (∑ k : K, ((lam k : ℂ) + Complex.I * (ω j : ℂ))⁻¹ * (W k a b : ℂ)) +
         (ω l : ℂ) * (∑ k : K, (W k b a : ℂ) * (starRingEnd ℂ) (((lam k : ℂ) + Complex.I * (ω l : ℂ))⁻¹))) := by
      ring
    have hgoal1 : ((ω j : ℂ) * ((A0 a b : ℂ) + (M0 a b : ℂ) / (Complex.I * (ω j : ℂ)) +
          ∑ k : K, ((lam k : ℂ) + Complex.I * (ω j : ℂ))⁻¹ * (W k a b : ℂ)) +
        (ω l : ℂ) * ((A0 a b : ℂ) + (M0 a b : ℂ) / ((ω l : ℂ) * -Complex.I) +
          ∑ k : K, (W k b a : ℂ) * (starRingEnd ℂ) (((lam k : ℂ) + Complex.I * (ω l : ℂ))⁻¹))) /
          ((ω j + ω l : ℝ) : ℂ) =
        (A0 a b : ℂ) + ∑ k : K, ((lam k : ℂ) + Complex.I * (ω j : ℂ))⁻¹ *
          (starRingEnd ℂ) (((lam k : ℂ) + Complex.I * (ω l : ℂ))⁻¹) * ((lam k : ℂ) * (W k a b : ℂ)) := by
      rw [hsplit_num, add_div, hterm_AM, hterm_W]
    have hswapW : (∑ k : K, (starRingEnd ℂ) (((lam k : ℂ) + Complex.I * (ω l : ℂ))⁻¹) * (W k b a : ℂ)) =
        ∑ k : K, (W k b a : ℂ) * (starRingEnd ℂ) (((lam k : ℂ) + Complex.I * (ω l : ℂ))⁻¹) :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hcommI : (-Complex.I * (ω l : ℂ)) = (ω l : ℂ) * -Complex.I := mul_comm _ _
    rw [hswapW, hcommI]
    convert hgoal1 using 2
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsm : ((lam k • W k) a b : ℂ) = (lam k : ℂ) * (W k a b : ℂ) := by
      simp [Matrix.smul_apply]
    rw [hsm]
  have hsum0 : (∑ k : K, Matrix.of (fun (p q : Fin N × Fin 2) =>
      ((lam k : ℂ) + Complex.I * (ω p.1 : ℂ))⁻¹ *
      star (((lam k : ℂ) + Complex.I * (ω q.1 : ℂ))⁻¹) * (W k p.2 q.2 : ℂ))).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun k _ =>
      posSemidef_gram_block (fun j => ((lam k : ℂ) + Complex.I * (ω j : ℂ))⁻¹) (hW k)
  have hsum1 : (∑ k : K, Matrix.of (fun (p q : Fin N × Fin 2) =>
      ((lam k : ℂ) + Complex.I * (ω p.1 : ℂ))⁻¹ *
      star (((lam k : ℂ) + Complex.I * (ω q.1 : ℂ))⁻¹) * ((lam k • W k) p.2 q.2 : ℂ))).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun k _ =>
      posSemidef_gram_block (fun j => ((lam k : ℂ) + Complex.I * (ω j : ℂ))⁻¹)
        ((hW k).smul (le_of_lt (hlam k)))
  have hM0C : (ofRealMat M0).PosSemidef := posSemidef_ofRealMat hM0
  have hA0C : (ofRealMat A0).PosSemidef := posSemidef_ofRealMat hA0
  have heM0 : (e0Stack ω * ofRealMat M0 * (e0Stack ω)ᴴ).PosSemidef :=
    hM0C.mul_mul_conjTranspose_same (e0Stack ω)
  have h1A0 : (onesBlock * ofRealMat A0 * (onesBlock (N := N))ᴴ).PosSemidef :=
    hA0C.mul_mul_conjTranspose_same onesBlock
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hK0_decomp]; exact heM0.add hsum0
  · rw [hK1_decomp]; exact h1A0.add hsum1
  · unfold LoewnerLE; rw [hK0_decomp, add_sub_cancel_left]; exact hsum0
  · unfold LoewnerLE; rw [hK1_decomp, add_sub_cancel_left]; exact hsum1

end Theorem1a

/-! ## Theorem 1(b): Galvanic-Distortion-Immune Necessary Spectral Condition -/

section Theorem1b

/-- **Theorem 1(b) — Galvanic Invariance (`Φ(C_gal Z) = Φ(Z) = X_W⁻¹ Y_W`):**
Multiplying `Z = X + i Y` on the left by any invertible real matrix `C_gal ∈ GL₂(ℝ)` leaves the
Caldwell–Bibby–Brown phase tensor `Φ = X⁻¹ Y` completely invariant, and `Φ = (R X)⁻¹ (R Y)`. -/
theorem theorem1b_galvanic_invariance (C_gal : Matrix (Fin 2) (Fin 2) ℝ)
    (hC : IsUnit C_gal.det) (Z : Matrix (Fin 2) (Fin 2) ℂ) (_hX : IsUnit (matRe Z).det) :
    phaseTensor (ofRealMat C_gal * Z) = phaseTensor Z ∧
    phaseTensor Z = (rot90 * matRe Z)⁻¹ * (rot90 * matIm Z) := by
  have hre : matRe (ofRealMat C_gal * Z) = C_gal * matRe Z := by
    ext i j
    simp [matRe, ofRealMat, Matrix.mul_apply]
  have him : matIm (ofRealMat C_gal * Z) = C_gal * matIm Z := by
    ext i j
    simp [matIm, ofRealMat, Matrix.mul_apply]
  have hR_unit : IsUnit rot90.det := by rw [rot90_det]; exact isUnit_one
  constructor
  · unfold phaseTensor
    rw [hre, him, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc C_gal⁻¹ C_gal,
      Matrix.nonsing_inv_mul _ hC, Matrix.one_mul]
  · unfold phaseTensor
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc rot90⁻¹ rot90,
      Matrix.nonsing_inv_mul _ hR_unit, Matrix.one_mul]

/-- **Theorem 1(b) — Similarity to Real Symmetric PSD Matrix:**
If `X_W = R X` and `Y_W = R Y` are real symmetric PSD with `det X ≠ 0`, then `X_W` is strictly
positive definite, and `Φ = X_W⁻¹ Y_W` is similar via `X_W^{1/2}` to the real symmetric PSD matrix
`S = X_W^{-1/2} Y_W X_W^{-1/2}`. -/
theorem theorem1b_similar_to_posSemidef {X_W Y_W : Matrix (Fin 2) (Fin 2) ℝ}
    (hXW_psd : X_W.PosSemidef) (hYW_psd : Y_W.PosSemidef) (hdet : X_W.det ≠ 0) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P.det ∧ (P * (X_W⁻¹ * Y_W) * P⁻¹).PosSemidef := by
  have hXW_pd : X_W.PosDef := (Matrix.PosSemidef.posDef_iff_det_ne_zero hXW_psd).mpr hdet
  have hP_pd : (hermSqrt X_W).PosDef := posDef_hermSqrt hXW_pd
  set P : Matrix (Fin 2) (Fin 2) ℝ := hermSqrt X_W
  have hP_unit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_pd.isUnit
  have hP_sq : P * P = X_W := hermSqrt_mul_self hXW_psd
  have hP_sym : Pᵀ = P := hP_pd.1.eq
  have hPinv_sym : (P⁻¹)ᵀ = P⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hP_sym]
  have hXinv : X_W⁻¹ = P⁻¹ * P⁻¹ := by
    rw [← hP_sq, Matrix.mul_inv_rev]
  refine ⟨P, hP_unit, ?_⟩
  have hsim : P * (X_W⁻¹ * Y_W) * P⁻¹ = (P⁻¹)ᴴ * Y_W * P⁻¹ := by
    rw [hXinv]
    change P * (P⁻¹ * P⁻¹ * Y_W) * P⁻¹ = (P⁻¹)ᵀ * Y_W * P⁻¹
    rw [hPinv_sym]
    calc P * (P⁻¹ * P⁻¹ * Y_W) * P⁻¹
        = ((P * P⁻¹) * P⁻¹) * Y_W * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P⁻¹ * Y_W * P⁻¹ := by rw [Matrix.mul_nonsing_inv _ hP_unit, Matrix.one_mul]
  rw [hsim]
  exact hYW_psd.conjTranspose_mul_mul_same P⁻¹

lemma trace_conj_eq {P Φ : Matrix (Fin 2) (Fin 2) ℝ} (hP : IsUnit P.det) :
    (P * Φ * P⁻¹).trace = Φ.trace := by
  rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]

lemma det_conj_eq {P Φ : Matrix (Fin 2) (Fin 2) ℝ} (hP : IsUnit P.det) :
    (P * Φ * P⁻¹).det = Φ.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, mul_comm (P.det * Φ.det),
    ← mul_assoc, Ring.inverse_mul_cancel _ hP, one_mul]

/-- **Theorem 1(b) — Exact Algebraic Characterization (`eq:thm1_phi`):**
A real `2 × 2` matrix `Φ` is similar to a real symmetric PSD matrix if and only if
`IsPassivePhaseTensor Φ`, i.e. `det Φ ≥ 0`, `tr Φ ≥ 0`, `(tr Φ)² ≥ 4 det Φ`, and
`(tr Φ)² = 4 det Φ → Φ = (1/2)(tr Φ) I₂`. -/
theorem theorem1b_passive_iff_similar_psd (Φ : Matrix (Fin 2) (Fin 2) ℝ) :
    (∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P.det ∧ (P * Φ * P⁻¹).PosSemidef) ↔
      IsPassivePhaseTensor Φ := by
  have h1inv : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  constructor
  · rintro ⟨P, hP, hS⟩
    set S : Matrix (Fin 2) (Fin 2) ℝ := P * Φ * P⁻¹
    have htr : S.trace = Φ.trace := trace_conj_eq hP
    have hdet : S.det = Φ.det := det_conj_eq hP
    have hsym : S 1 0 = S 0 1 := by
      have := congr_fun (congr_fun hS.1 0) 1; simpa [conjTranspose_apply] using this
    have htr_val : S.trace = S 0 0 + S 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
    have hdet_val : S.det = S 0 0 * S 1 1 - S 0 1 * S 1 0 := by simp [Matrix.det_fin_two]
    have hdisc : S.trace ^ 2 - 4 * S.det = (S 0 0 - S 1 1) ^ 2 + 4 * (S 0 1) ^ 2 := by
      rw [htr_val, hdet_val, hsym]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hdet]; exact hS.det_nonneg
    · rw [← htr]; exact hS.trace_nonneg
    · rw [← htr, ← hdet]; nlinarith [hdisc]
    · intro heq
      have h0 : (S 0 0 - S 1 1) ^ 2 + 4 * (S 0 1) ^ 2 = 0 := by
        rw [← hdisc, htr, hdet, heq, sub_self]
      have hdiag : S 0 0 = S 1 1 := by nlinarith
      have hoff : S 0 1 = 0 := by nlinarith
      have hS_scal : S = ((1 / 2 : ℝ) * Φ.trace) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j; fin_cases i <;> fin_cases j
        · simp [htr.symm, htr_val]; linarith
        · simp [hoff]
        · simp [hsym, hoff]
        · simp [htr.symm, htr_val]; linarith
      have hΦ_eq : Φ = P⁻¹ * S * P := by
        simp only [S]
        calc Φ = (P⁻¹ * P) * Φ * (P⁻¹ * P) := by
              rw [Matrix.nonsing_inv_mul _ hP, Matrix.one_mul, Matrix.mul_one]
          _ = P⁻¹ * (P * Φ * P⁻¹) * P := by simp only [Matrix.mul_assoc]
      conv_lhs =>
        rw [hΦ_eq, hS_scal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
          Matrix.nonsing_inv_mul _ hP]
  · rintro ⟨hdet, htr, hdisc, hscal⟩
    by_cases heq : Φ.trace ^ 2 = 4 * Φ.det
    · refine ⟨1, by simp, ?_⟩
      rw [Matrix.one_mul, h1inv, Matrix.mul_one, hscal heq]
      exact Matrix.PosSemidef.one.smul (by linarith)
    · have hD_pos : 0 < Φ.trace ^ 2 - 4 * Φ.det :=
        lt_of_le_of_ne (sub_nonneg.mpr hdisc) (Ne.symm (sub_ne_zero.mpr heq))
      set d : ℝ := Real.sqrt (Φ.trace ^ 2 - 4 * Φ.det)
      have hd_pos : 0 < d := Real.sqrt_pos.mpr hD_pos
      have hd_sq : d ^ 2 = Φ.trace ^ 2 - 4 * Φ.det := Real.sq_sqrt (le_of_lt hD_pos)
      set l1 : ℝ := (Φ.trace + d) / 2
      set l2 : ℝ := (Φ.trace - d) / 2
      have hl1_nn : 0 ≤ l1 := by dsimp [l1]; linarith
      have hl2_nn : 0 ≤ l2 := by
        have : d ≤ Φ.trace := by
          rw [← Real.sqrt_sq htr]
          exact Real.sqrt_le_sqrt (by linarith)
        dsimp [l2]; linarith
      have htr_val : Φ.trace = Φ 0 0 + Φ 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
      have hdet_val : Φ.det = Φ 0 0 * Φ 1 1 - Φ 0 1 * Φ 1 0 := by simp [Matrix.det_fin_two]
      by_cases h01 : Φ 0 1 ≠ 0
      · let Q : Matrix (Fin 2) (Fin 2) ℝ := !![Φ 0 1, Φ 0 1; l1 - Φ 0 0, l2 - Φ 0 0]
        have hQdet : Q.det = -Φ 0 1 * d := by
          simp [Q, Matrix.det_fin_two, l1, l2]; ring
        have hQunit : IsUnit Q.det :=
          isUnit_iff_ne_zero.mpr (by rw [hQdet]; exact mul_ne_zero (neg_ne_zero.mpr h01) (ne_of_gt hd_pos))
        have hQmul : Φ * Q = Q * Matrix.diagonal ![l1, l2] := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Q, Matrix.mul_apply, Matrix.diagonal] <;>
            nlinarith [htr_val, hdet_val, hd_sq, show l1 = (Φ.trace + d) / 2 from rfl,
              show l2 = (Φ.trace - d) / 2 from rfl]
        refine ⟨Q⁻¹, by rw [Matrix.det_nonsing_inv]; exact hQunit.ringInverse, ?_⟩
        have hsim : Q⁻¹ * Φ * (Q⁻¹)⁻¹ = Matrix.diagonal ![l1, l2] := by
          rw [inv_inv_of_isUnit_det hQunit, Matrix.mul_assoc, hQmul, ← Matrix.mul_assoc,
            Matrix.nonsing_inv_mul _ hQunit, Matrix.one_mul]
        rw [hsim, Matrix.posSemidef_diagonal_iff]
        intro i; fin_cases i <;> assumption
      · push Not at h01
        by_cases h10 : Φ 1 0 ≠ 0
        · -- Lower-triangular with distinct real eigenvalues Φ 0 0 ≠ Φ 1 1 (both ≥ 0)
          have hdiff_ne : Φ 0 0 - Φ 1 1 ≠ 0 := by
            intro h0
            have : Φ.trace ^ 2 - 4 * Φ.det = (Φ 0 0 - Φ 1 1) ^ 2 := by
              rw [htr_val, hdet_val, h01]; ring
            nlinarith
          let Q : Matrix (Fin 2) (Fin 2) ℝ := !![Φ 0 0 - Φ 1 1, 0; Φ 1 0, 1]
          have hQdet : Q.det = Φ 0 0 - Φ 1 1 := by simp [Q, Matrix.det_fin_two]
          have hQunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr (by rw [hQdet]; exact hdiff_ne)
          have hQmul : Φ * Q = Q * Matrix.diagonal ![Φ 0 0, Φ 1 1] := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Q, Matrix.mul_apply, Matrix.diagonal, h01] <;> ring
          refine ⟨Q⁻¹, by rw [Matrix.det_nonsing_inv]; exact hQunit.ringInverse, ?_⟩
          have hsim : Q⁻¹ * Φ * (Q⁻¹)⁻¹ = Matrix.diagonal ![Φ 0 0, Φ 1 1] := by
            rw [inv_inv_of_isUnit_det hQunit, Matrix.mul_assoc, hQmul, ← Matrix.mul_assoc,
              Matrix.nonsing_inv_mul _ hQunit, Matrix.one_mul]
          rw [hsim, Matrix.posSemidef_diagonal_iff]
          have hprod_nn : 0 ≤ Φ 0 0 * Φ 1 1 := by
            have : Φ.det = Φ 0 0 * Φ 1 1 := by rw [hdet_val, h01]; ring
            linarith
          have hsum_nn : 0 ≤ Φ 0 0 + Φ 1 1 := by linarith
          have h00 : 0 ≤ Φ 0 0 := by nlinarith
          have h11 : 0 ≤ Φ 1 1 := by nlinarith
          intro i; fin_cases i <;> assumption
        · push Not at h10
          refine ⟨1, by simp, ?_⟩
          rw [Matrix.one_mul, h1inv, Matrix.mul_one]
          have hdiag_eq : Φ = Matrix.diagonal ![Φ 0 0, Φ 1 1] := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10]
          rw [hdiag_eq, Matrix.posSemidef_diagonal_iff]
          have h00 : 0 ≤ Φ 0 0 := by nlinarith [htr_val, hdet_val, h01, h10]
          have h11 : 0 ≤ Φ 1 1 := by nlinarith [htr_val, hdet_val, h01, h10]
          intro i; fin_cases i <;> assumption

/-- **Theorem 1(b) — Exact Equivalence Between Trace–Det Condition (`eq:thm1_phi`) and
SVD Skew Condition (`eq:thm1_beta`, Step 1.2).** -/
theorem theorem1b_passive_iff_skew (Φ : Matrix (Fin 2) (Fin 2) ℝ) (hΦ_ne : Φ ≠ 0)
    (Φmax Φmin cos2β sin2β : ℝ)
    (_hmin_nn : 0 ≤ Φmin) (hmax_ge : Φmin ≤ Φmax) (hsum_pos : 0 < Φmax + Φmin)
    (hunit : cos2β ^ 2 + sin2β ^ 2 = 1)
    (hdet_svd : 0 ≤ Φ.det → Φ.det = Φmax * Φmin)
    (htr_svd : Φ.trace = (Φmax + Φmin) * cos2β)
    (hskew_svd : Φ 0 1 - Φ 1 0 = (Φmax + Φmin) * sin2β) :
    IsPassivePhaseTensor Φ ↔ IsPassiveSkew Φ Φmax Φmin cos2β sin2β := by
  have hdisc_id : 0 ≤ Φ.det →
      Φ.trace ^ 2 - 4 * Φ.det = (Φmax - Φmin) ^ 2 - (Φmax + Φmin) ^ 2 * sin2β ^ 2 := by
    intro hdet
    rw [htr_svd, hdet_svd hdet]
    have hcs : cos2β ^ 2 = 1 - sin2β ^ 2 := by linarith
    calc ((Φmax + Φmin) * cos2β) ^ 2 - 4 * (Φmax * Φmin)
        = (Φmax + Φmin) ^ 2 * (1 - sin2β ^ 2) - 4 * (Φmax * Φmin) := by rw [mul_pow, hcs]
      _ = (Φmax - Φmin) ^ 2 - (Φmax + Φmin) ^ 2 * sin2β ^ 2 := by ring
  constructor
  · rintro ⟨hdet, htr, hdisc, hscal⟩
    have htr_pos : 0 < Φ.trace := by
      rcases lt_or_eq_of_le htr with hlt | heq
      · exact hlt
      · exfalso
        have hdet0 : Φ.det = 0 := by nlinarith
        have h0 : Φ = 0 := by
          have := hscal (by nlinarith)
          simpa [← heq] using this
        exact hΦ_ne h0
    have hcos_pos : 0 < cos2β := by nlinarith [htr_svd]
    refine ⟨hdet, hcos_pos, ?_⟩
    by_cases hD : 4 * Φ.det < Φ.trace ^ 2
    · left
      have hsq : (Φmax + Φmin) ^ 2 * sin2β ^ 2 < (Φmax - Φmin) ^ 2 := by
        linarith [hdisc_id hdet]
      have habs : |(Φmax + Φmin) * sin2β| < Φmax - Φmin := by
        have hdiff_nn : 0 ≤ Φmax - Φmin := by linarith
        nlinarith [sq_abs ((Φmax + Φmin) * sin2β), abs_nonneg ((Φmax + Φmin) * sin2β)]
      rw [abs_mul, abs_of_pos hsum_pos] at habs
      rwa [lt_div_iff₀ hsum_pos, mul_comm]
    · right
      have heq : Φ.trace ^ 2 = 4 * Φ.det := le_antisymm (not_lt.mp hD) hdisc
      have hΦs := hscal heq
      have hsin0 : sin2β = 0 := by
        have h01 : Φ 0 1 = 0 := by rw [hΦs]; simp
        have h10 : Φ 1 0 = 0 := by rw [hΦs]; simp
        nlinarith [hskew_svd]
      have hmax_eq : Φmax = Φmin := by
        have := hdisc_id hdet
        rw [heq, sub_self, hsin0] at this
        nlinarith
      exact ⟨hmax_eq, hsin0⟩
  · rintro ⟨hdet, hcos_pos, hbranch⟩
    have htr_pos : 0 < Φ.trace := by rw [htr_svd]; exact mul_pos hsum_pos hcos_pos
    rcases hbranch with hstrict | ⟨hmax_eq, hsin0⟩
    · have habs : (Φmax + Φmin) * |sin2β| < Φmax - Φmin := by
        rwa [lt_div_iff₀ hsum_pos, mul_comm] at hstrict
      have hsq : (Φmax + Φmin) ^ 2 * sin2β ^ 2 < (Φmax - Φmin) ^ 2 := by
        have h1 : 0 ≤ (Φmax + Φmin) * |sin2β| := by positivity
        nlinarith [sq_abs sin2β]
      have hD_pos : 0 < Φ.trace ^ 2 - 4 * Φ.det := by linarith [hdisc_id hdet]
      exact ⟨hdet, le_of_lt htr_pos, by linarith, fun heq => by linarith⟩
    · have hcos1 : cos2β = 1 := by
        have hsq1 : cos2β ^ 2 = 1 := by rw [hsin0] at hunit; linarith
        nlinarith
      have htr_eq : Φ.trace = 2 * Φmax := by
        rw [htr_svd, hmax_eq, hcos1]; ring
      have hdet_eq : Φ.det = Φmax ^ 2 := by
        rw [hdet_svd hdet, hmax_eq]; ring
      have hskew0 : Φ 0 1 = Φ 1 0 := by
        rw [hsin0, mul_zero] at hskew_svd; linarith
      have htr_val : Φ.trace = Φ 0 0 + Φ 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
      have hdet_val : Φ.det = Φ 0 0 * Φ 1 1 - Φ 0 1 * Φ 1 0 := by simp [Matrix.det_fin_two]
      have hsq0 : (Φ 0 0 - Φ 1 1) ^ 2 + 4 * (Φ 0 1) ^ 2 = 0 := by
        have hd' : Φ.det = Φ 0 0 * Φ 1 1 - Φ 0 1 * Φ 0 1 := by rw [hdet_val, ← hskew0]
        have hid : (Φ 0 0 - Φ 1 1) ^ 2 + 4 * (Φ 0 1) ^ 2 =
            (Φ 0 0 + Φ 1 1) ^ 2 - 4 * (Φ 0 0 * Φ 1 1 - Φ 0 1 * Φ 0 1) := by ring
        rw [hid, ← htr_val, ← hd', htr_eq, hdet_eq]; ring
      have hdiag : Φ 0 0 = Φ 1 1 := by nlinarith
      have hoff : Φ 0 1 = 0 := by nlinarith
      refine ⟨hdet, le_of_lt htr_pos, by nlinarith, fun _ => ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [htr_val, hdiag, hoff, hskew0.symm] <;> ring

/-- **Theorem 1(b) — Explicit Algebraic Sharpness Witness (Step 1.2):**
For `0 < ε < 1`, `X_W = diag(1, ε)`, `Y_W = [[1, √ε/2], [√ε/2, ε]]` are both strictly SPD
and yield a passive phase tensor `Φ = X_W⁻¹ Y_W`. -/
theorem theorem1b_sharpness_witness {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1) :
    let X_W : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, ε]
    let Y_W : Matrix (Fin 2) (Fin 2) ℝ := !![1, Real.sqrt ε / 2; Real.sqrt ε / 2, ε]
    X_W.PosDef ∧ Y_W.PosDef ∧ IsPassivePhaseTensor (X_W⁻¹ * Y_W) := by
  intro X_W Y_W
  have hX_pd : X_W.PosDef := by
    have hdiag : X_W = Matrix.diagonal ![1, ε] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [X_W]
    rw [hdiag, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i
    · simp
    · simpa using hε0
  have hY_pd : Y_W.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Y_W]
    · intro x hx
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Y_W,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt (le_of_lt hε0)
      have hquad : x 0 * (1 * x 0 + Real.sqrt ε / 2 * x 1) +
          x 1 * (Real.sqrt ε / 2 * x 0 + ε * x 1) =
          (x 0 + Real.sqrt ε / 2 * x 1) ^ 2 + (3 / 4 : ℝ) * ε * (x 1) ^ 2 := by
        nlinarith [hsq]
      rw [hquad]
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := by
          intro h0; apply hx; ext i; fin_cases i <;> assumption
        have hpos : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hx0
        simp [hx1]; linarith
      · have hpos : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero hx1
        nlinarith [sq_nonneg (x 0 + Real.sqrt ε / 2 * x 1)]
  refine ⟨hX_pd, hY_pd, ?_⟩
  rw [← theorem1b_passive_iff_similar_psd]
  exact theorem1b_similar_to_posSemidef hX_pd.posSemidef hY_pd.posSemidef
    (ne_of_gt hX_pd.det_pos)

end Theorem1b

/-! ## Theorem 1(c): Uniform-`H₀` Port-Flux Balance & Planar DC Logarithmic-Spiral Obstruction -/

section Theorem1c

/-- **Theorem 1(c)(i) — Global Uniform-`H₀` Port-Flux Balance (`eq:thm1_flux`):**
For any integrable density `s : α → ℝ` on a measure space `(α, μ)` with total integral equal to
`D` (Ohmic dissipation or reactive magnetic energy), splitting over `S_neg = {x | s x < 0}` gives
`∫_{S_negᶜ} s dμ = ∫_{S_neg} |s| dμ + D`. -/
theorem theorem1c_port_flux_balance {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : α → ℝ} (hs : Integrable s μ) {D : ℝ} (htot : ∫ x, s x ∂μ = D) :
    let S_neg : Set α := {x | s x < 0}
    (∫ x in S_negᶜ, s x ∂μ) = (∫ x in S_neg, |s x| ∂μ) + D := by
  intro S_neg
  have hmeas : NullMeasurableSet S_neg μ := by
    rcases hs.aestronglyMeasurable.aemeasurable with ⟨g, hg, hsg⟩
    refine ⟨{x | g x < 0}, measurableSet_lt hg measurable_const, ?_⟩
    filter_upwards [hsg] with x hx
    simp only [Set.mem_ofPred_eq, S_neg, hx]
  have hsplit : (∫ x in S_negᶜ, s x ∂μ) + (∫ x in S_neg, s x ∂μ) = ∫ x, s x ∂μ := by
    rw [add_comm]
    exact MeasureTheory.integral_add_compl₀ hmeas hs
  have hneg : ∫ x in S_neg, |s x| ∂μ = -(∫ x in S_neg, s x ∂μ) := by
    rw [← integral_neg]
    refine setIntegral_congr_ae₀ hmeas ?_
    filter_upwards with x hx
    exact abs_of_neg hx
  linarith

/-- **Theorem 1(c)(ii) — Planar DC Logarithmic-Spiral Algebraic Identities & Reversal (`eq:thm1_alpha`):**
For every local conductivity contrast `κ > 1`:
1. `c̃² - s̃² = 1`, `c̃ γ₊ + i s̃ = 1`, and `c̃ (γ₊² - 1) + 2 i s̃ γ₊ = 0`,
2. Setting `R / r₀ = exp(π (κ + 1) / (κ - 1))`, the core-to-exterior electric-field ratio
   `(r₀ / R)^{γ₊ - 1}` equals `-α` (exact `180°` field reversal!) with
   `α = exp(π (√κ - 1)/(√κ + 1)) > 1`,
3. For rank-1 two-phase lamination, `κ_eff = (κ + 1)² / (4 κ) > 1`. -/
theorem theorem1c_planar_spiral_obstruction {κ : ℝ} (hκ : 1 < κ) :
    spiralC κ ^ 2 - spiralS κ ^ 2 = 1 ∧
    ((spiralC κ : ℂ) * spiralGamma κ + Complex.I * (spiralS κ : ℂ) = 1) ∧
    ((spiralC κ : ℂ) * (spiralGamma κ ^ 2 - 1) + 2 * Complex.I * (spiralS κ : ℂ) * spiralGamma κ = 0) ∧
    (Complex.exp (-(spiralGamma κ - 1) * ((Real.pi * (κ + 1) / (κ - 1) : ℝ) : ℂ)) =
      -(spiralAlpha κ : ℂ)) ∧
    1 < spiralAlpha κ ∧
    1 < laminateKappaEff κ := by
  have hκ_pos : 0 < κ := by linarith
  have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (le_of_lt hκ_pos)
  have hsr_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
  have hsr_gt1 : 1 < Real.sqrt κ := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hsr0 : Real.sqrt κ ≠ 0 := ne_of_gt hsr_pos
  have hkp1 : κ + 1 ≠ 0 := by linarith
  have hkm1 : κ - 1 ≠ 0 := by linarith
  have hsrp1 : Real.sqrt κ + 1 ≠ 0 := by linarith
  set c : ℝ := spiralC κ
  set s : ℝ := spiralS κ
  set a : ℝ := 2 * Real.sqrt κ / (κ + 1)
  set b : ℝ := (κ - 1) / (κ + 1)
  have hgam : spiralGamma κ = (a : ℂ) - Complex.I * (b : ℂ) := rfl
  have hc2s2 : c ^ 2 - s ^ 2 = 1 := by
    dsimp [c, s, spiralC, spiralS]
    field_simp [hsr0]
    nlinarith [hsq]
  have hJr_re : c * a = 1 := by
    dsimp [c, a, spiralC]; field_simp [hsr0, hkp1]
  have hJr_im : -c * b + s = 0 := by
    dsimp [c, s, b, spiralC, spiralS]; field_simp [hsr0, hkp1]; ring
  have hJr : (c : ℂ) * spiralGamma κ + Complex.I * (s : ℂ) = 1 := by
    rw [hgam]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, zero_mul, sub_zero,
        add_zero, one_mul]
      linarith [hJr_re]
    · simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, zero_mul,
        add_zero, one_mul, mul_zero]
      linarith [hJr_im]
  have hpde : (c : ℂ) * (spiralGamma κ ^ 2 - 1) +
      2 * Complex.I * (s : ℂ) * spiralGamma κ = 0 := by
    -- Algebraic shortcut from hc2s2 and hJr:
    -- c * (c * (γ² - 1) + 2 i s γ) = (c γ + i s)² - (c² - s²) = 1² - 1 = 0!
    have hc_pos : 0 < c := by dsimp [c, spiralC]; positivity
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
    have hc2s2C : (c : ℂ) ^ 2 - (s : ℂ) ^ 2 = 1 := by exact_mod_cast hc2s2
    have hmul : (c : ℂ) * ((c : ℂ) * (spiralGamma κ ^ 2 - 1) +
        2 * Complex.I * (s : ℂ) * spiralGamma κ) = 0 := by
      have hsq_id : ((c : ℂ) * spiralGamma κ + Complex.I * (s : ℂ)) ^ 2 -
          ((c : ℂ) ^ 2 - (s : ℂ) ^ 2) =
          (c : ℂ) * ((c : ℂ) * (spiralGamma κ ^ 2 - 1) +
            2 * Complex.I * (s : ℂ) * spiralGamma κ) := by
        ring_nf; simp only [Complex.I_sq]; ring
      rw [← hsq_id, hJr, hc2s2C]; ring
    exact (mul_eq_zero.mp hmul).resolve_left hcC
  have hrev : Complex.exp (-(spiralGamma κ - 1) * ((Real.pi * (κ + 1) / (κ - 1) : ℝ) : ℂ)) =
      -(spiralAlpha κ : ℂ) := by
    set L : ℝ := Real.pi * (κ + 1) / (κ - 1)
    set M : ℝ := Real.pi * (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    have hre_exp : (1 - a) * L = M := by
      dsimp [a, L, M]; field_simp [hkp1, hkm1, hsrp1]; nlinarith [hsq]
    have him_exp : b * L = Real.pi := by
      dsimp [b, L]; field_simp [hkp1, hkm1]
    have hexp_eq : -(spiralGamma κ - 1) * (L : ℂ) = (M : ℂ) + (Real.pi : ℂ) * Complex.I := by
      rw [hgam]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.add_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
          zero_mul, sub_zero, add_zero, mul_zero]
        linarith [hre_exp]
      · simp only [Complex.mul_im, Complex.neg_im, Complex.sub_im, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im,
          sub_zero, add_zero, mul_zero, one_mul, mul_one]
        linarith [him_exp]
    rw [hexp_eq, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
    unfold spiralAlpha
    ring
  have halpha_gt1 : 1 < spiralAlpha κ := by
    unfold spiralAlpha
    rw [Real.one_lt_exp_iff]
    exact div_pos (mul_pos Real.pi_pos (by linarith)) (by linarith)
  have hlam_gt1 : 1 < laminateKappaEff κ := by
    unfold laminateKappaEff
    rw [one_lt_div (by positivity)]
    nlinarith
  exact ⟨hc2s2, hJr, hpde, hrev, halpha_gt1, hlam_gt1⟩

end Theorem1c

end PlanetaryInduction
