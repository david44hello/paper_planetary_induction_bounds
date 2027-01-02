-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Definitions: Three-Dimensional Planetary Electromagnetic Induction Bounds

All shared definitions referenced by Master Lemma 0 and Theorems 1–5 of
*Magnetic Soundings Cap How Deep a Planet Can Hide Its Conductors, Even in Fully 3D Interiors*
(version 1).

No custom postulates are declared anywhere in this package. External classical PDE and functional
analysis results appear solely as explicit typed hypotheses on structures and theorems.
-/

@[expose] public section

namespace PlanetaryInduction

open Matrix Complex MeasureTheory

/-! ## 1. Basic Linear Algebra, Rotation, Loewner Order, and Spectral Pseudoinverse -/

/-- The 90-degree rotation matrix `R = [[0, -1], [1, 0]]` (`Rᵀ = R⁻¹ = -R`, `det R = 1`). -/
def rot90 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1; 1, 0]

/-- Complex lift of `rot90`. -/
noncomputable def rot90C : Matrix (Fin 2) (Fin 2) ℂ :=
  rot90.map (algebraMap ℝ ℂ)

/-- Loewner positive-semidefinite order `A ⪯ B` on matrices over `R` (`B - A` is PSD). -/
def LoewnerLE {n R : Type*} [Fintype n] [CommRing R] [PartialOrder R] [StarRing R]
    (A B : Matrix n n R) : Prop :=
  (B - A).PosSemidef

/-- Strict Loewner positive-definite order `A ≺ B` (`B - A` is PD). -/
def LoewnerLT {n R : Type*} [Fintype n] [CommRing R] [PartialOrder R] [StarRing R]
    (A B : Matrix n n R) : Prop :=
  (B - A).PosDef

/-- Real part of a complex matrix, entrywise. -/
def matRe {m n : Type*} (A : Matrix m n ℂ) : Matrix m n ℝ :=
  fun i j => (A i j).re

/-- Imaginary part of a complex matrix, entrywise. -/
def matIm {m n : Type*} (A : Matrix m n ℂ) : Matrix m n ℝ :=
  fun i j => (A i j).im

/-- Complex lift of a real matrix, entrywise. -/
def ofRealMat {m n : Type*} (A : Matrix m n ℝ) : Matrix m n ℂ :=
  fun i j => (A i j : ℂ)

/-- Spectral Hermitian Moore–Penrose pseudoinverse `A⁺ = U * diag(λᵢ⁻¹) * Uᴴ` for a Hermitian
matrix `A` (with `0⁻¹ = 0` in `ℝ`). For non-Hermitian inputs, returns `0`. -/
noncomputable def hermPinv {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (A : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  if hA : A.IsHermitian then
    (hA.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i => ((hA.eigenvalues i)⁻¹ : 𝕜)) *
      (star (hA.eigenvectorUnitary : Matrix n n 𝕜))
  else 0

/-- Orthogonal range projector `A * A⁺` of a Hermitian matrix. -/
noncomputable def hermRangeProj {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (A : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  A * hermPinv A

/-- Horizontal `2 × 2` trace `tr_h(A) = A_{00} + A_{11}` of a `3 × 3` matrix. -/
def trHoriz (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  A 0 0 + A 1 1

/-- Tangential trace `tr_⊥(A) = tr((I₃ - r̂ r̂ᵀ) A)` of a `3 × 3` matrix with respect to
a unit normal `rhat : Fin 3 → ℝ`. -/
def trPerp (rhat : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  A.trace - dotProduct rhat (A.mulVec rhat)

/-! ## 2. Spherical Mode Structure, `Q_∞(r)`, and Discrete Spectral Measure (Master Lemma 0(A)) -/

/-- Diagonal perfect-conductor response matrix `Q_∞(r)` for a finite mode set `ι` with
spherical-harmonic degrees `deg : ι → ℕ` (requiring `deg α ≥ 1`) and planetary radius `a > 0`:
entry `α` equals `(ℓ / (ℓ + 1)) * (r / a)^(2ℓ + 1)`. -/
noncomputable def QInfty {ι : Type*} [DecidableEq ι] (deg : ι → ℕ) (a r : ℝ) : Matrix ι ι ℝ :=
  diagonal (fun α => ((deg α : ℝ) / ((deg α : ℝ) + 1)) * (r / a) ^ (2 * deg α + 1))

/-- Complex lift of `QInfty`. -/
noncomputable def QInftyC {ι : Type*} [DecidableEq ι] (deg : ι → ℕ) (a r : ℝ) : Matrix ι ι ℂ :=
  ofRealMat (QInfty deg a r)

/-- Degree-dependent diagonal matrix `D_{f(ℓ)}` on mode set `ι`. -/
def diagDeg {ι R : Type*} [DecidableEq ι] [Zero R] (deg : ι → ℕ) (f : ℕ → R) : Matrix ι ι R :=
  diagonal (fun α => f (deg α))

/-- Sum of diagonal entries over modes of fixed degree `ℓ` (`tr_ℓ`). -/
def trDeg {ι R : Type*} [Fintype ι] [AddCommMonoid R] (deg : ι → ℕ) (ℓ : ℕ)
    (A : Matrix ι ι R) : R :=
  ∑ α : ι, if deg α = ℓ then A α α else 0

/-- Discrete grouped Stieltjes–Herglotz spectral measure for 3D spherical planetary induction
on a finite mode set `ι` (Master Lemma 0(A)(ii), eq. `eq:L0A_stieltjes`).
Supports empty, finite, or countable index sets `K` with `τ_k > 0`, real symmetric PSD `M_k`,
and summable total mass `∑_k M_k`. -/
structure SphericalSpectralMeasure (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Observable relaxation-mode index type (empty, finite, or countable). -/
  K : Type*
  /-- Positive relaxation times `τ_k > 0`. -/
  τ : K → ℝ
  /-- Strictly positive relaxation times. -/
  hτ_pos : ∀ k, 0 < τ k
  /-- Real symmetric PSD mode residue matrices `M_k`. -/
  M : K → Matrix ι ι ℝ
  /-- Each `M_k` is positive semidefinite (hence real symmetric). -/
  hM_psd : ∀ k, (M k).PosSemidef
  /-- Entrywise summability of `M_k`. -/
  hM_summable : ∀ α β, Summable (fun k => M k α β)
  /-- Upper bound on relaxation times (from compactness of `S = K K*`, `τ_k ≤ ‖S‖`). -/
  τ_max : ℝ
  hτ_max_nonneg : 0 ≤ τ_max
  hτ_le : ∀ k, τ k ≤ τ_max

/-- Canonical spherical transfer matrix `Q̃(ω) = ∑_k (i ω τ_k / (1 + i ω τ_k)) M_k`. -/
noncomputable def SphericalSpectralMeasure.Qtilde {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SphericalSpectralMeasure ι) (ω : ℝ) : Matrix ι ι ℂ :=
  fun α β => ∑' k : S.K, ((Complex.I * (ω : ℂ) * (S.τ k : ℂ)) /
    (1 + Complex.I * (ω : ℂ) * (S.τ k : ℂ))) * (S.M k α β : ℂ)

/-- Laplace-axis spherical transfer matrix `Q̃(-i s) = ∑_k (s τ_k / (1 + s τ_k)) M_k` (`s > 0`). -/
noncomputable def SphericalSpectralMeasure.QtildeLaplace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SphericalSpectralMeasure ι) (s : ℝ) : Matrix ι ι ℝ :=
  fun α β => ∑' k : S.K, ((s * S.τ k) / (1 + s * S.τ k)) * S.M k α β

/-- Divided spherical transfer matrix `F(ω) = Q̃(ω) / (i ω) = ∑_k (τ_k / (1 + i ω τ_k)) M_k`. -/
noncomputable def SphericalSpectralMeasure.Ftilde {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SphericalSpectralMeasure ι) (ω : ℝ) : Matrix ι ι ℂ :=
  fun α β => ∑' k : S.K, ((S.τ k : ℂ) / (1 + Complex.I * (ω : ℂ) * (S.τ k : ℂ))) * (S.M k α β : ℂ)

/-- Total spectral mass `M_tot = ∑_k M_k`. -/
noncomputable def SphericalSpectralMeasure.Mtot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SphericalSpectralMeasure ι) : Matrix ι ι ℝ :=
  fun α β => ∑' k : S.K, S.M k α β

/-- First spectral moment `L₁ = ∑_k τ_k M_k`. -/
noncomputable def SphericalSpectralMeasure.L1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SphericalSpectralMeasure ι) : Matrix ι ι ℝ :=
  fun α β => ∑' k : S.K, S.τ k * S.M k α β

/-- Multi-frequency spherical Pick matrix `G` (`MN × MN` block Hermitian, eq. `eq:thm1_GH`):
`G_{(j,α),(k,β)} = (ω_k Q̃(ω_j) + ω_j Q̃(ω_k)ᴴ)_{α,β} / (ω_j + ω_k)`. -/
noncomputable def GBlock {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (Q : Fin N → Matrix ι ι ℂ) (ω : Fin N → ℝ) : Matrix (Fin N × ι) (Fin N × ι) ℂ :=
  fun ⟨j, α⟩ ⟨k, β⟩ =>
    (((ω k : ℂ) * Q j α β + (ω j : ℂ) * (Q k)ᴴ α β) / ((ω j + ω k : ℝ) : ℂ))

/-- Multi-frequency spherical divided Pick matrix `H` (`MN × MN` block Hermitian, eq. `eq:thm1_GH`):
`H_{(j,α),(k,β)} = (ω_j F(ω_j) + ω_k F(ω_k)ᴴ)_{α,β} / (ω_j + ω_k)`. -/
noncomputable def HBlock {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (F : Fin N → Matrix ι ι ℂ) (ω : Fin N → ℝ) : Matrix (Fin N × ι) (Fin N × ι) ℂ :=
  fun ⟨j, α⟩ ⟨k, β⟩ =>
    (((ω j : ℂ) * F j α β + (ω k : ℂ) * (F k)ᴴ α β) / ((ω j + ω k : ℝ) : ℂ))

/-- Stacked `NM × M` response matrix `q = [Q̃(ω₁); ...; Q̃(ω_N)]`. -/
def qStack {ι : Type*} {N : ℕ} (Q : Fin N → Matrix ι ι ℂ) : Matrix (Fin N × ι) ι ℂ :=
  fun ⟨j, α⟩ β => Q j α β

/-- Stacked `NM × M` divided response matrix `f = [F(ω₁); ...; F(ω_N)]`. -/
def fStack {ι : Type*} {N : ℕ} (F : Fin N → Matrix ι ι ℂ) : Matrix (Fin N × ι) ι ℂ :=
  fun ⟨j, α⟩ β => F j α β

/-! ## 3. Periodic 3D MT Cell Stieltjes Measure and Pick Matrices (Master Lemma 0(B), Theorem 1) -/

/-- Matrix Stieltjes measure for the 3D laterally periodic MT cell (Master Lemma 0(B)(ii),
eq. `eq:L0B_stieltjes`):
`C̄(ω) = A₀ + M₀ / (i ω) + ∫_{(0,∞)} (λ + i ω)⁻¹ dM(λ)`
where `dM(λ) = W(λ) dμ(λ)` with `W(λ) ∈ Sym₊(ℝ²)` and `μ` a positive measure on `(0, ∞)`. -/
structure PeriodicMTMeasure where
  /-- High-frequency real symmetric PSD constant `A₀ ⪰ 0`. -/
  A0 : Matrix (Fin 2) (Fin 2) ℝ
  hA0_psd : A0.PosSemidef
  /-- Zero-frequency atom `M₀ ⪰ 0` (`M₀ = 0` in Regimes I & III; `M₀ = (μ₀ R S_eff^DC Rᵀ)⁻¹` in Regime II). -/
  M0 : Matrix (Fin 2) (Fin 2) ℝ
  hM0_psd : M0.PosSemidef
  /-- Underlying positive scalar Borel measure on `ℝ` supported on `(0, ∞)`. -/
  μ : Measure ℝ
  /-- Radon–Nikodym PSD matrix density `W(lam) ⪰ 0`. -/
  W : ℝ → Matrix (Fin 2) (Fin 2) ℝ
  hW_psd : ∀ lam, (W lam).PosSemidef
  /-- Measurability & `(1 + lam)⁻¹` integrability of `W` on `(0, ∞)`. -/
  hW_int : ∀ i j, IntegrableOn (fun lam => (1 + lam)⁻¹ * W lam i j) (Set.Ioi 0) μ

/-- Periodic array `C̄(ω) = A₀ + M₀ / (i ω) + ∫_{(0,∞)} (lam + i ω)⁻¹ W(lam) dμ(lam)`. -/
noncomputable def PeriodicMTMeasure.Cbar (P : PeriodicMTMeasure) (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => (P.A0 i j : ℂ) + (P.M0 i j : ℂ) / (Complex.I * (ω : ℂ)) +
    ∫ lam in Set.Ioi (0 : ℝ), (((lam : ℂ) + Complex.I * (ω : ℂ))⁻¹ * (P.W lam i j : ℂ)) ∂P.μ

/-- Laplace-axis periodic array `C̄(-i s) = A₀ + s⁻¹ M₀ + ∫_{(0,∞)} (lam + s)⁻¹ W(lam) dμ(lam)` (`s > 0`). -/
noncomputable def PeriodicMTMeasure.CbarLaplace (P : PeriodicMTMeasure) (s : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => P.A0 i j + s⁻¹ * P.M0 i j +
    ∫ lam in Set.Ioi (0 : ℝ), ((lam + s)⁻¹ * P.W lam i j) ∂P.μ

/-- Rotated array impedance `W̄(ω) = i ω μ₀ C̄(ω)`. -/
noncomputable def PeriodicMTMeasure.Wbar (P : PeriodicMTMeasure) (μ0 ω : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (Complex.I * (ω : ℂ) * (μ0 : ℂ)) • P.Cbar ω

/-- Array impedance `Z̄(ω) = Rᵀ W̄(ω)` (since `R⁻¹ = Rᵀ = -R`). -/
noncomputable def PeriodicMTMeasure.Zbar (P : PeriodicMTMeasure) (μ0 ω : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  rot90Cᵀ * P.Wbar μ0 ω

/-- Periodic MT block Pick matrix `K⁽⁰⁾` (`2N × 2N`, eq. `eq:thm1_K`):
`K⁽⁰⁾_{jk} = i (C̄(ω_j) - C̄(ω_k)ᴴ) / (ω_j + ω_k)`. -/
noncomputable def K0Block {N : ℕ} (C : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (ω : Fin N → ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  fun ⟨j, a⟩ ⟨k, b⟩ =>
    Complex.I * (C j a b - (C k)ᴴ a b) / ((ω j + ω k : ℝ) : ℂ)

/-- Periodic MT block Pick matrix `K⁽¹⁾` (`2N × 2N`, eq. `eq:thm1_K`):
`K⁽¹⁾_{jk} = (ω_j C̄(ω_j) + ω_k C̄(ω_k)ᴴ) / (ω_j + ω_k)`. -/
noncomputable def K1Block {N : ℕ} (C : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (ω : Fin N → ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  fun ⟨j, a⟩ ⟨k, b⟩ =>
    ((ω j : ℂ) * C j a b + (ω k : ℂ) * (C k)ᴴ a b) / ((ω j + ω k : ℝ) : ℂ)

/-- Stacked `2N × 2` frequency weight block `e₀ = [ω₁⁻¹ I₂; ...; ω_N⁻¹ I₂]`. -/
noncomputable def e0Stack {N : ℕ} (ω : Fin N → ℝ) : Matrix (Fin N × Fin 2) (Fin 2) ℂ :=
  fun ⟨j, a⟩ b => if a = b then ((ω j)⁻¹ : ℂ) else 0

/-- Stacked `2N × 2` unit block `1 ⊗ I₂ = [I₂; ...; I₂]`. -/
def onesBlock {N : ℕ} : Matrix (Fin N × Fin 2) (Fin 2) ℂ :=
  fun ⟨_, a⟩ b => if a = b then 1 else 0

/-! ## 4. Caldwell–Bibby–Brown Phase Tensor & Planar Logarithmic Spiral (Theorem 1(b,c)) -/

/-- The Caldwell–Bibby–Brown phase tensor `Φ = X⁻¹ Y` of a complex `2 × 2` impedance `Z = X + i Y`. -/
noncomputable def phaseTensor (Z : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (matRe Z)⁻¹ * matIm Z

/-- Passive spectral condition `eq:thm1_phi`: `det Φ ≥ 0`, `tr Φ ≥ 0`, `(tr Φ)² ≥ 4 det Φ`,
and `(tr Φ)² = 4 det Φ → Φ = (1/2)(tr Φ) I₂`. -/
def IsPassivePhaseTensor (Φ : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  0 ≤ Φ.det ∧ 0 ≤ Φ.trace ∧ 4 * Φ.det ≤ Φ.trace ^ 2 ∧
    (Φ.trace ^ 2 = 4 * Φ.det → Φ = ((1 / 2 : ℝ) * Φ.trace) • (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Equivalent SVD / skew-angle characterization `eq:thm1_beta` for `Φ ≠ 0` with singular values
`Φmax ≥ Φmin ≥ 0` and skew `2β` satisfying `tr Φ = (Φmax + Φmin) cos(2β)`,
`Φ₀₁ - Φ₁₀ = (Φmax + Φmin) sin(2β)`: `det Φ ≥ 0`, `cos(2β) > 0`, and either
`|sin(2β)| < (Φmax - Φmin) / (Φmax + Φmin)` or `(Φmax = Φmin ∧ sin(2β) = 0)`. -/
def IsPassiveSkew (Φ : Matrix (Fin 2) (Fin 2) ℝ) (Φmax Φmin cos2β sin2β : ℝ) : Prop :=
  0 ≤ Φ.det ∧ 0 < cos2β ∧
    (|sin2β| < (Φmax - Φmin) / (Φmax + Φmin) ∨ (Φmax = Φmin ∧ sin2β = 0))

/-- Planar DC logarithmic-spiral anisotropy parameter `c̃ = (κ + 1) / (2 √κ)`. -/
noncomputable def spiralC (κ : ℝ) : ℝ := (κ + 1) / (2 * Real.sqrt κ)

/-- Planar DC logarithmic-spiral anisotropy parameter `s̃ = (κ - 1) / (2 √κ)`. -/
noncomputable def spiralS (κ : ℝ) : ℝ := (κ - 1) / (2 * Real.sqrt κ)

/-- Complex exponent `γ₊ = 2√κ/(κ + 1) - i (κ - 1)/(κ + 1)` of the logarithmic spiral. -/
noncomputable def spiralGamma (κ : ℝ) : ℂ :=
  ((2 * Real.sqrt κ / (κ + 1) : ℝ) : ℂ) - Complex.I * (((κ - 1) / (κ + 1) : ℝ) : ℂ)

/-- Core electric-field amplification factor `α(κ) = exp(π (√κ - 1)/(√κ + 1))`. -/
noncomputable def spiralAlpha (κ : ℝ) : ℝ :=
  Real.exp (Real.pi * (Real.sqrt κ - 1) / (Real.sqrt κ + 1))

/-- Rank-1 two-phase laminate effective conductivity contrast `κ_eff = (κ + 1)² / (4 κ)`. -/
noncomputable def laminateKappaEff (κ : ℝ) : ℝ := (κ + 1) ^ 2 / (4 * κ)

/-! ## 5. Spherical Surface Admittance Cayley Transform & Ocean–Mantle Sandwich (Theorem 3) -/

/-- Exact weighted symmetric Cayley transform `Y_ext(-i s)` from eq. `eq:thm3_cayley` on a
finite mode set `ι` with degrees `deg : ι → ℕ`. -/
noncomputable def YextCayley {ι : Type*} [Fintype ι] [DecidableEq ι]
    (deg : ι → ℕ) (s μ0 a : ℝ) (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  let Dsqrt : Matrix ι ι ℝ := diagDeg deg (fun ℓ => Real.sqrt ((ℓ : ℝ) * ((ℓ : ℝ) + 1)))
  let D21sqrt : Matrix ι ι ℝ := diagDeg deg (fun ℓ => Real.sqrt (2 * (ℓ : ℝ) + 1))
  let D1 : Matrix ι ι ℝ := diagDeg deg (fun ℓ => (ℓ : ℝ) + 1)
  let B : Matrix ι ι ℝ := D21sqrt * (1 + Q)⁻¹ * D21sqrt - D1
  (1 / (s * μ0 * a)) • (Dsqrt * B⁻¹ * Dsqrt)

/-- Exterior diagonal matrix `D_ext = diag(ℓ / (s μ₀ a))` appearing in Theorem 3(a) Schur
elimination (`eq:thm3_schur_eff`). -/
noncomputable def DextMat {ι : Type*} [DecidableEq ι] (deg : ι → ℕ) (s μ0 a : ℝ) : Matrix ι ι ℝ :=
  diagDeg deg (fun ℓ => (ℓ : ℝ) / (s * μ0 * a))

/-- Shared-potential ocean–mantle quadratic-form system on a toroidal mode space `E` and surface
potential space `Φ` (Theorem 3(b,c), Step 3.2). -/
structure OceanMantleVarSystem (E Φ : Type*) [Zero Φ] where
  /-- Ocean dissipation quadratic functional `q_ocean(e, φ)`. -/
  qOcean : E → Φ → ℝ
  /-- Mantle dissipation quadratic functional `q_mantle,s(e, φ)`. -/
  qMantle : E → Φ → ℝ
  /-- Nonnegativity of ocean dissipation. -/
  hqOcean_nonneg : ∀ e φ, 0 ≤ qOcean e φ
  /-- Nonnegativity of mantle dissipation. -/
  hqMantle_nonneg : ∀ e φ, 0 ≤ qMantle e φ

/-- Total ocean+mantle variational energy `I_tot(e) = inf_φ (qOcean e φ + qMantle e φ)`. -/
noncomputable def OceanMantleVarSystem.totalEnergy {E Φ : Type*} [Zero Φ]
    (S : OceanMantleVarSystem E Φ) (e : E) : ℝ :=
  sInf (Set.range (fun φ => S.qOcean e φ + S.qMantle e φ))

/-- Galvanically shorted isolated-ocean energy `inf_φ qOcean e φ`. -/
noncomputable def OceanMantleVarSystem.shortedOcean {E Φ : Type*} [Zero Φ]
    (S : OceanMantleVarSystem E Φ) (e : E) : ℝ :=
  sInf (Set.range (fun φ => S.qOcean e φ))

/-- Isolated-mantle energy `inf_φ qMantle e φ`. -/
noncomputable def OceanMantleVarSystem.isolatedMantle {E Φ : Type*} [Zero Φ]
    (S : OceanMantleVarSystem E Φ) (e : E) : ℝ :=
  sInf (Set.range (fun φ => S.qMantle e φ))

/-- Pure toroidal (poloidal-clamped, `φ = 0`) ocean energy `qOcean e 0`. -/
def OceanMantleVarSystem.clampedOcean {E Φ : Type*} [Zero Φ]
    (S : OceanMantleVarSystem E Φ) (e : E) : ℝ :=
  S.qOcean e 0

/-- Poloidal-clamped (`φ = 0`) mantle energy `qMantle e 0`. -/
def OceanMantleVarSystem.clampedMantle {E Φ : Type*} [Zero Φ]
    (S : OceanMantleVarSystem E Φ) (e : E) : ℝ :=
  S.qMantle e 0

/-! ## 6. Voigt–Reuss Averaged Conductivities (Theorem 5) -/

/-- Regularized harmonic-mean horizontal conductivity `σ̲_h,ε(z)` from a finite or continuous
average of `tr_h((σ + ε I₃)⁻¹) / 2` (eq. `eq:thm5_mt_means`). -/
noncomputable def reussHorizFromAvg (avgTrInv : ℝ) : ℝ := avgTrInv⁻¹

end PlanetaryInduction
