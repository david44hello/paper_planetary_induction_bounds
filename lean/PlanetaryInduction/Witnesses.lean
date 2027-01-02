-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanetaryInduction.Defs
public import PlanetaryInduction.LinearAlgebra
public import PlanetaryInduction.Integrals
public import PlanetaryInduction.MasterLemma0
public import PlanetaryInduction.Theorem1
public import PlanetaryInduction.Theorem2
public import PlanetaryInduction.Theorem3
public import PlanetaryInduction.Theorem4
public import PlanetaryInduction.Theorem5

/-!
# Concrete Non-Vacuous Witnesses and Worked Regimes

Verifies that every main structure and theorem in `PlanetaryInduction` is inhabited by explicit
non-trivial physical examples (not vacuous or degenerate), and proves the worked counterexamples
and worked examples from version 1 of the paper:
1. Uniform thin spherical conducting shell (`M_1 = (1/2) I`, non-zero `Q̃(ω)`, exact saturation).
2. Discriminating phase-tensor witnesses: positive diagonal passes Theorem 1(b), while the
   defective Jordan block `[[1, 1], [0, 1]]` and nilpotent block `[[0, 1], [0, 0]]` both FAIL
   `IsPassivePhaseTensor`, proving the condition is genuinely non-trivial.
3. Non-trivial `OceanMantleVarSystem` with strict coastal screening gap `ΔS_coast > 0`
   (anisotropic/heterogeneous ocean over 1D radial mantle).
4. Concrete `45°`-dipping anisotropy witness (`a = 2, b = 1, c = 1, d = 2`) where the full
   `3 × 3` inverse strictly exceeds the naive `2 × 2` horizontal inverse (`tr_h(σ⁻¹) = 5/3 > 3/2`).
5. Concrete planar logarithmic-spiral reversal at `κ = 4` (`α = exp(π / 3) > 1`, `κ_eff = 25/16 > 1`).
-/

public section

namespace PlanetaryInduction

open Matrix Complex Real
open scoped ComplexOrder

/-- **Witness 1 (Non-vacuous `SphericalSpectralMeasure`):**
Single-mode dipole thin shell at radius `a = 1`, relaxation time `τ = 1`, mass `M = [[1/2]]`.
Satisfies all hypotheses of `SphericalSpectralMeasure`, has `Q̃(1) = (1/4) + (1/4) i ≠ 0`, and
saturates `M_tot = Q_∞(1) = 1/2`. -/
noncomputable def witnessUniformThinShell : SphericalSpectralMeasure (Fin 1) where
  K := Fin 1
  τ := fun _ => 1
  hτ_pos := fun _ => by norm_num
  M := fun _ => !![(1 / 2 : ℝ)]
  hM_psd := fun _ => by
    have hdiag : (!![(1 / 2 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) = diagonal ![1 / 2] := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i; norm_num
  hM_summable := fun _ _ => (hasSum_fintype _).summable
  τ_max := 1
  hτ_max_nonneg := by norm_num
  hτ_le := fun _ => le_refl 1

theorem witnessUniformThinShell_nondegenerate :
    witnessUniformThinShell.Mtot 0 0 = 1 / 2 ∧
    witnessUniformThinShell.QtildeLaplace 1 0 0 = 1 / 4 ∧
    witnessUniformThinShell.Mtot = QInfty (fun _ => 1) 1 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [witnessUniformThinShell, SphericalSpectralMeasure.Mtot, tsum_fintype]
  · simp [witnessUniformThinShell, SphericalSpectralMeasure.QtildeLaplace, tsum_fintype]
    norm_num
  · ext i j; fin_cases i; fin_cases j
    simp [witnessUniformThinShell, SphericalSpectralMeasure.Mtot, QInfty, tsum_fintype]
    norm_num

/-- **Witness 2 (Discriminating Phase-Tensor Examples for Theorem 1(b)):**
1. The defective Jordan block `[[1, 1], [0, 1]]` has `det = 1 > 0`, `tr = 2 > 0`, `tr² = 4 det`,
   yet FAILS `IsPassivePhaseTensor` (since it is not a scalar multiple of `I₂`).
2. The nilpotent block `[[0, 1], [0, 0]]` has `det = 0`, `tr = 0`, yet FAILS `IsPassivePhaseTensor`.
3. The negative-determinant matrix `diag(2, -1)` FAILS `IsPassivePhaseTensor`.
4. The strictly positive diagonal matrix `diag(2, 1)` PASSES `IsPassivePhaseTensor`. -/
theorem witness_phase_tensor_discriminating :
    ¬ IsPassivePhaseTensor !![1, 1; 0, 1] ∧
    ¬ IsPassivePhaseTensor !![0, 1; 0, 0] ∧
    ¬ IsPassivePhaseTensor !![2, 0; 0, -1] ∧
    IsPassivePhaseTensor !![2, 0; 0, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hscal := h.2.2.2 (by simp [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]; norm_num)
    have h01 := congr_fun (congr_fun hscal 0) 1
    simp at h01
  · intro h
    have hscal := h.2.2.2 (by simp [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two])
    have h01 := congr_fun (congr_fun hscal 0) 1
    simp at h01
  · intro h
    have hd := h.1
    simp [Matrix.det_fin_two] at hd
    norm_num at hd
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
    all_goals norm_num

/-- **Witness 3 (Non-Trivial `OceanMantleVarSystem` with Strict Coastal Screening Gap):**
For `qOcean e φ = (e - φ)² + e²` and `qMantle e φ = 2 e² + φ²` (a 1D radial mantle minimized at
`φ = 0`), on `e = 1`:
- `shortedOcean 1 = 1` (attained at `φ = 1`),
- `clampedOcean 1 = 2` (at `φ = 0`), so coastal deficit `ΔS_coast = 1 > 0`,
- `isolatedMantle 1 = clampedMantle 1 = 2` (attained at `φ = 0`),
- `totalEnergy 1 = 7 / 2` (attained at `φ = 1 / 2`), strictly inside `(3, 4)`! -/
def witnessOceanMantle : OceanMantleVarSystem ℝ ℝ where
  qOcean := fun e φ => (e - φ) ^ 2 + e ^ 2
  qMantle := fun e φ => 2 * e ^ 2 + φ ^ 2
  hqOcean_nonneg := fun e φ => by positivity
  hqMantle_nonneg := fun e φ => by positivity

theorem witnessOceanMantle_strict_sandwich :
    witnessOceanMantle.shortedOcean 1 = 1 ∧
    witnessOceanMantle.clampedOcean 1 = 2 ∧
    witnessOceanMantle.isolatedMantle 1 = 2 ∧
    witnessOceanMantle.totalEnergy 1 = 7 / 2 := by
  have h1d : ∀ φ : ℝ, witnessOceanMantle.qMantle 1 0 ≤ witnessOceanMantle.qMantle 1 φ := by
    intro φ; simp [witnessOceanMantle]; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold OceanMantleVarSystem.shortedOcean
    apply le_antisymm
    · refine csInf_le ⟨0, by rintro _ ⟨φ, rfl⟩; exact witnessOceanMantle.hqOcean_nonneg 1 φ⟩
        ⟨1, by simp [witnessOceanMantle]⟩
    · refine le_csInf ⟨2, 0, by simp [witnessOceanMantle]; norm_num⟩ ?_
      rintro _ ⟨φ, rfl⟩; simp [witnessOceanMantle]; positivity
  · simp [OceanMantleVarSystem.clampedOcean, witnessOceanMantle]; norm_num
  · have := (theorem3c_1d_mantle_enclosure witnessOceanMantle 1 h1d).1
    simpa [OceanMantleVarSystem.clampedMantle, witnessOceanMantle] using this
  · unfold OceanMantleVarSystem.totalEnergy
    apply le_antisymm
    · refine csInf_le ⟨0, (by
          rintro _ ⟨φ, rfl⟩
          exact add_nonneg (witnessOceanMantle.hqOcean_nonneg 1 φ)
            (witnessOceanMantle.hqMantle_nonneg 1 φ))⟩
        ⟨1 / 2, (by simp [witnessOceanMantle]; norm_num)⟩
    · refine le_csInf ⟨4, 0, (by simp [witnessOceanMantle]; norm_num)⟩ ?_
      rintro _ ⟨φ, rfl⟩
      simp only [witnessOceanMantle]
      nlinarith [sq_nonneg (φ - 1 / 2)]

/-- **Witness 4 (Concrete `45°`-Dipping Anisotropy Counterexample to Naive `2 × 2` Inverse):**
For `σ = [[2, 0, 1], [0, 1, 0], [1, 0, 2]]`, exact `tr_h(σ⁻¹) = 5/3 > 3/2 = tr(σ_hh⁻¹)`,
so the exact `3 × 3` Reuss mean is `6/5 < 4/3` (naive `2 × 2` mean). -/
theorem witness_dipping_anisotropy_concrete :
    let σ_inv : Matrix (Fin 3) (Fin 3) ℝ :=
      !![(2 : ℝ) / 3, 0, -1 / 3; 0, 1, 0; -1 / 3, 0, 2 / 3]
    (!![(2 : ℝ), 0, 1; 0, 1, 0; 1, 0, 2] * σ_inv = 1) ∧
    trHoriz σ_inv = 5 / 3 ∧
    (trHoriz σ_inv / 2)⁻¹ = 6 / 5 ∧
    (6 / 5 : ℝ) < 4 / 3 := by
  have h := theorem5b_dipping_anisotropy_3x3_vs_2x2 (a := 2) (b := 1) (c := 1) (d := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · convert h.1 using 2; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · simp [trHoriz]; norm_num
  · simp [trHoriz]; norm_num

/-- **Witness 5 (Planar DC Logarithmic Spiral at `κ = 4`):**
At `κ = 4`, `α(4) = exp(π / 3) > 1` and rank-1 laminate `κ_eff(4) = 25 / 16 > 1`. -/
theorem witness_spiral_kappa4 :
    spiralAlpha 4 = Real.exp (Real.pi / 3) ∧
    laminateKappaEff 4 = 25 / 16 ∧
    1 < spiralAlpha 4 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsp := theorem1c_planar_spiral_obstruction (κ := 4) (by norm_num)
  refine ⟨?_, ?_, hsp.2.2.2.2.1⟩
  · unfold spiralAlpha; rw [h4]; ring_nf
  · unfold laminateKappaEff; norm_num

end PlanetaryInduction
