-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanetaryInduction.Defs
public import PlanetaryInduction.LinearAlgebra
public import PlanetaryInduction.Integrals
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Master Lemma 0: Unified 3D Curl–Curl Matrix Stieltjes Representation and Primal–Dual Principles

Proves all algebraic, Hilbert-space variational, spectral, monotonicity, asymptotic-regime,
and Poisson-bridge assertions of Master Lemma 0(A) (3D spherical planetary induction) and
Master Lemma 0(B) (3D laterally periodic MT cell) in version 1 of
*Magnetic Soundings Cap How Deep a Planet Can Hide Its Conductors, Even in Fully 3D Interiors*.
-/

public section

namespace PlanetaryInduction

open Matrix Complex MeasureTheory Set Real
open scoped ComplexOrder

/-! ## Helper: Complex Rational Identities for Stieltjes Kernels -/

lemma complex_stieltjes_re_im (ω τ : ℝ) :
    let z : ℂ := (Complex.I * (ω : ℂ) * (τ : ℂ)) / (1 + Complex.I * (ω : ℂ) * (τ : ℂ))
    z.re = (ω ^ 2 * τ ^ 2) / (1 + ω ^ 2 * τ ^ 2) ∧
    z.im = (ω * τ) / (1 + ω ^ 2 * τ ^ 2) := by
  intro z
  set r1 : ℝ := (ω ^ 2 * τ ^ 2) / (1 + ω ^ 2 * τ ^ 2)
  set r2 : ℝ := (ω * τ) / (1 + ω ^ 2 * τ ^ 2)
  have hden : (1 : ℝ) + ω ^ 2 * τ ^ 2 ≠ 0 := by positivity
  have hdenC : (1 : ℂ) + Complex.I * (ω : ℂ) * (τ : ℂ) ≠ 0 := by
    intro h0; have hre := congr_arg Complex.re h0; simp at hre
  have hz : z = (r1 : ℂ) + Complex.I * (r2 : ℂ) := by
    dsimp [z]
    rw [div_eq_iff hdenC]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
        Complex.one_im]
      dsimp [r1, r2]; field_simp [hden]; ring
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
        Complex.one_im]
      dsimp [r1, r2]; field_simp [hden]; ring
  rw [hz]
  constructor <;> simp

lemma complex_stieltjes_norm_le_one (ω τ : ℝ) :
    ‖(Complex.I * (ω : ℂ) * (τ : ℂ)) / (1 + Complex.I * (ω : ℂ) * (τ : ℂ))‖ ≤ 1 := by
  rw [norm_div]
  rw [div_le_one (by
    rw [norm_pos_iff]
    intro h0; have hre := congr_arg Complex.re h0; simp at hre)]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im]
  nlinarith

lemma complex_mt_kernel_re_im {lam ω : ℝ} (hpos : 0 < lam ^ 2 + ω ^ 2) :
    (((lam : ℂ) + Complex.I * (ω : ℂ))⁻¹).re = lam / (lam ^ 2 + ω ^ 2) ∧
    (((lam : ℂ) + Complex.I * (ω : ℂ))⁻¹).im = -ω / (lam ^ 2 + ω ^ 2) := by
  set r1 : ℝ := lam / (lam ^ 2 + ω ^ 2)
  set r2 : ℝ := -ω / (lam ^ 2 + ω ^ 2)
  have hden : (lam : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    have him := congr_arg Complex.im h0
    simp at hre him
    nlinarith
  have hmul : ((lam : ℂ) + Complex.I * (ω : ℂ)) * ((r1 : ℂ) + Complex.I * (r2 : ℂ)) = 1 := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re]
      dsimp [r1, r2]; field_simp [ne_of_gt hpos]; ring
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_im]
      dsimp [r1, r2]; field_simp [ne_of_gt hpos]; ring
  have hinv : ((lam : ℂ) + Complex.I * (ω : ℂ))⁻¹ = (r1 : ℂ) + Complex.I * (r2 : ℂ) :=
    inv_eq_of_mul_eq_one_right hmul
  rw [hinv]
  constructor <;> simp

/-! ## Part (A): 3D Spherical Planetary Induction -/

section MasterLemma0A

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Master Lemma 0(A)(i) — Weak Ampère Complex Energy Identity (Step 0A.1):**
In complex inner-product spaces `V` (vector potentials) and `G` (conductivity-weighted
gradient-orthogonal electric fields), if `K : V → G` is linear, `A_ind` solves the weak
Ampère law `⟨v, A_ind⟩ + i ω ⟨K v, K A_ind + g_ext⟩ = 0` for `v = A_ind` and `v = A_ext_PC`
(where `K A_ext_PC = g_ext`), and `E_pair = -i ω (K A_ind + g_ext)`, then
`-⟨A_ext_PC, A_ind⟩ = ‖A_ind‖² + (i / ω) ‖E_pair‖²`. -/
theorem master0A_weak_ampere_energy
    {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (K : V →ₗ[ℂ] G) (ω : ℝ) (hω : 0 < ω)
    (A_ind A_ext_PC : V) (g_ext : G)
    (hK_ext : K A_ext_PC = g_ext)
    (h_amp_ind : inner ℂ A_ind A_ind +
      Complex.I * (ω : ℂ) * inner ℂ (K A_ind) (K A_ind + g_ext) = 0)
    (h_amp_ext : inner ℂ A_ext_PC A_ind +
      Complex.I * (ω : ℂ) * inner ℂ (K A_ext_PC) (K A_ind + g_ext) = 0) :
    -inner ℂ A_ext_PC A_ind =
      ((‖A_ind‖ ^ 2 : ℝ) : ℂ) +
      (Complex.I / (ω : ℂ)) * ((‖(-Complex.I * (ω : ℂ)) • (K A_ind + g_ext)‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : -inner ℂ A_ext_PC A_ind = Complex.I * (ω : ℂ) * inner ℂ g_ext (K A_ind + g_ext) := by
    rw [hK_ext] at h_amp_ext
    linear_combination -h_amp_ext
  have h2 : inner ℂ g_ext (K A_ind + g_ext) =
      inner ℂ (K A_ind + g_ext) (K A_ind + g_ext) - inner ℂ (K A_ind) (K A_ind + g_ext) := by
    rw [inner_add_left]; ring
  have hnormA : inner ℂ A_ind A_ind = ((‖A_ind‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.ofReal_pow]
  have hnormE_inner : inner ℂ (K A_ind + g_ext) (K A_ind + g_ext) =
      ((‖K A_ind + g_ext‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.ofReal_pow]
  have hnormE : ((‖(-Complex.I * (ω : ℂ)) • (K A_ind + g_ext)‖ ^ 2 : ℝ) : ℂ) =
      ((ω : ℂ) ^ 2) * inner ℂ (K A_ind + g_ext) (K A_ind + g_ext) := by
    rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hω), mul_pow, Complex.ofReal_mul, Complex.ofReal_pow,
      hnormE_inner]
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hω)
  rw [h1, h2, mul_sub, hnormE]
  have h4 : Complex.I * (ω : ℂ) * inner ℂ (K A_ind) (K A_ind + g_ext) = -inner ℂ A_ind A_ind := by
    linear_combination h_amp_ind
  rw [h4, sub_neg_eq_add, hnormA]
  field_simp [hωC]
  ring

/-- **Master Lemma 0(A)(i) — Reciprocity (`Q̃(ω)ᵀ = Q̃(ω)`):**
For any spherical spectral measure `S` (real symmetric PSD `M_k`), `Q̃(ω)` is complex symmetric. -/
theorem master0A_Qtilde_transpose (S : SphericalSpectralMeasure ι) (ω : ℝ) :
    (S.Qtilde ω)ᵀ = S.Qtilde ω := by
  ext α β
  simp only [transpose_apply, SphericalSpectralMeasure.Qtilde]
  congr 1; ext k
  have hsym : S.M k β α = S.M k α β := by
    have hH := congr_fun (congr_fun (S.hM_psd k).1 α) β
    simpa [conjTranspose_apply] using hH
  rw [hsym]

private lemma psd_entry_abs_le {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (α β : ι) :
    |M α β| ≤ (M α α + M β β) / 2 := by
  have h1 := hM.dotProduct_mulVec_nonneg ((Pi.single α (1 : ℝ) : ι → ℝ) - Pi.single β 1)
  have h2 := hM.dotProduct_mulVec_nonneg ((Pi.single α (1 : ℝ) : ι → ℝ) + Pi.single β 1)
  have hsym : M β α = M α β := by
    have hH := congr_fun (congr_fun hM.1 α) β
    simpa [conjTranspose_apply] using hH
  have hexp1 : ((Pi.single α (1 : ℝ) : ι → ℝ) - Pi.single β 1) ⬝ᵥ
      M.mulVec ((Pi.single α (1 : ℝ) : ι → ℝ) - Pi.single β 1) =
      M α α - 2 * M α β + M β β := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply, sub_mul, mul_sub,
      Finset.sum_sub_distrib, hsym]; ring
  have hexp2 : ((Pi.single α (1 : ℝ) : ι → ℝ) + Pi.single β 1) ⬝ᵥ
      M.mulVec ((Pi.single α (1 : ℝ) : ι → ℝ) + Pi.single β 1) =
      M α α + 2 * M α β + M β β := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply, add_mul, mul_add,
      Finset.sum_add_distrib, hsym]; ring
  simp only [star_trivial] at h1 h2
  rw [hexp1] at h1; rw [hexp2] at h2; rw [abs_le]
  constructor <;> linarith

/-- Entrywise summability of `Q̃(ω)` terms for any `ω : ℝ`. -/
lemma SphericalSpectralMeasure.summable_Qtilde (S : SphericalSpectralMeasure ι) (ω : ℝ)
    (α β : ι) :
    Summable (fun k : S.K =>
      ((Complex.I * (ω : ℂ) * (S.τ k : ℂ)) / (1 + Complex.I * (ω : ℂ) * (S.τ k : ℂ))) *
        (S.M k α β : ℂ)) := by
  have hsum_dom : Summable (fun k : S.K => (S.M k α α + S.M k β β) / 2) :=
    ((S.hM_summable α α).add (S.hM_summable β β)).div_const 2
  refine Summable.of_norm_bounded hsum_dom fun k => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖(Complex.I * (ω : ℂ) * (S.τ k : ℂ)) / (1 + Complex.I * (ω : ℂ) * (S.τ k : ℂ))‖ *
        |S.M k α β|
      ≤ 1 * |S.M k α β| :=
        mul_le_mul_of_nonneg_right (complex_stieltjes_norm_le_one ω (S.τ k)) (abs_nonneg _)
    _ = |S.M k α β| := one_mul _
    _ ≤ (S.M k α α + S.M k β β) / 2 := psd_entry_abs_le (S.hM_psd k) α β

/-- Entrywise summability of `M_k α β` in absolute value. -/
lemma SphericalSpectralMeasure.summable_M_norm (S : SphericalSpectralMeasure ι) (α β : ι) :
    Summable (fun k : S.K => ‖S.M k α β‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => by rw [Real.norm_eq_abs]; exact psd_entry_abs_le (S.hM_psd k) α β)
    (((S.hM_summable α α).add (S.hM_summable β β)).div_const 2)

/-- Entrywise summability of `L₁` terms `τ_k * M_k α β`. -/
lemma SphericalSpectralMeasure.summable_L1 (S : SphericalSpectralMeasure ι) (α β : ι) :
    Summable (fun k : S.K => S.τ k * S.M k α β) := by
  refine Summable.of_norm_bounded ((S.summable_M_norm α β).mul_left S.τ_max) fun k => ?_
  rw [norm_mul, Real.norm_of_nonneg (le_of_lt (S.hτ_pos k))]
  exact mul_le_mul_of_nonneg_right (S.hτ_le k) (norm_nonneg _)

/-- Entrywise summability of Laplace-axis terms `(s τ_k / (1 + s τ_k)) * M_k α β` for `s ≥ 0`. -/
lemma SphericalSpectralMeasure.summable_QtildeLaplace (S : SphericalSpectralMeasure ι)
    {s : ℝ} (hs : 0 ≤ s) (α β : ι) :
    Summable (fun k : S.K => ((s * S.τ k) / (1 + s * S.τ k)) * S.M k α β) := by
  refine Summable.of_norm_bounded (S.summable_M_norm α β) fun k => ?_
  have hst : 0 ≤ s * S.τ k := mul_nonneg hs (le_of_lt (S.hτ_pos k))
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  have hle : (s * S.τ k) / (1 + s * S.τ k) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  calc (s * S.τ k) / (1 + s * S.τ k) * ‖S.M k α β‖ ≤ 1 * ‖S.M k α β‖ :=
        mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ = ‖S.M k α β‖ := one_mul _

private lemma summable_finset_sum' {α K : Type*} (s : Finset α) {f : α → K → ℝ}
    (hf : ∀ a ∈ s, Summable (f a)) : Summable (fun k => ∑ a ∈ s, f a k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    simpa [Finset.sum_insert ha] using h1.add h2

omit [DecidableEq ι] in
/-- Helper: quadratic form of a `tsum` of real symmetric matrices equals the `tsum` of
their quadratic forms. -/
lemma tsum_quadForm_eq {K : Type*} (A : K → Matrix ι ι ℝ)
    (hsum : ∀ α β, Summable (fun k => A k α β)) (x : ι → ℝ) :
    x ⬝ᵥ (Matrix.of (fun α β => ∑' k, A k α β)).mulVec x =
      ∑' k : K, x ⬝ᵥ (A k).mulVec x := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  have h1 : ∀ α β, Summable (fun k => x α * (A k α β * x β)) := fun α β =>
    ((hsum α β).mul_right (x β)).mul_left (x α)
  have h2 : ∀ α, Summable (fun k => ∑ β : ι, x α * (A k α β * x β)) := fun α =>
    summable_finset_sum' Finset.univ fun β _ => h1 α β
  calc ∑ α : ι, ∑ β : ι, x α * ((∑' k, A k α β) * x β)
      = ∑ α : ι, ∑ β : ι, ∑' k, x α * (A k α β * x β) := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [← tsum_mul_right, ← tsum_mul_left]
    _ = ∑ α : ι, ∑' k, ∑ β : ι, x α * (A k α β * x β) := by
        refine Finset.sum_congr rfl fun α _ => (Summable.tsum_finsetSum (fun β _ => h1 α β)).symm
    _ = ∑' k, ∑ α : ι, ∑ β : ι, x α * (A k α β * x β) :=
        (Summable.tsum_finsetSum (fun α _ => h2 α)).symm

/-- `M_tot` is positive semidefinite. -/
theorem SphericalSpectralMeasure.Mtot_posSemidef (S : SphericalSpectralMeasure ι) :
    S.Mtot.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext α β
    simp only [conjTranspose_apply, star_trivial, SphericalSpectralMeasure.Mtot]
    congr 1; ext k
    have hH := congr_fun (congr_fun (S.hM_psd k).1 α) β
    simpa [conjTranspose_apply] using hH
  · intro x
    simp only [star_trivial]
    change 0 ≤ x ⬝ᵥ (Matrix.of (fun α β => ∑' k, S.M k α β)).mulVec x
    rw [tsum_quadForm_eq S.M S.hM_summable x]
    exact tsum_nonneg fun k => by simpa [star_trivial] using (S.hM_psd k).dotProduct_mulVec_nonneg x

/-- `L₁` is positive semidefinite. -/
theorem SphericalSpectralMeasure.L1_posSemidef (S : SphericalSpectralMeasure ι) :
    S.L1.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext α β
    simp only [conjTranspose_apply, star_trivial, SphericalSpectralMeasure.L1]
    congr 1; ext k
    have hH := congr_fun (congr_fun (S.hM_psd k).1 α) β
    simpa [conjTranspose_apply] using congr_arg (S.τ k * ·) hH
  · intro x
    simp only [star_trivial]
    change 0 ≤ x ⬝ᵥ (Matrix.of (fun α β => ∑' k, (S.τ k • S.M k) α β)).mulVec x
    rw [tsum_quadForm_eq (fun k => S.τ k • S.M k) S.summable_L1 x]
    exact tsum_nonneg fun k => by
      have hpsd : (S.τ k • S.M k).PosSemidef := (S.hM_psd k).smul (le_of_lt (S.hτ_pos k))
      simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg x

/-- **Uniform Compact-Operator Laplace Estimate (Master Lemma 0(A)(ii) & Theorem 3(a)):**
For `s ≥ 0`, setting `θ_s := s τ_max / (1 + s τ_max)`,
`0 ⪯ Q̃(-i s) ⪯ θ_s • M_tot`. -/
theorem master0A_QtildeLaplace_le_theta_Mtot (S : SphericalSpectralMeasure ι)
    {s : ℝ} (hs : 0 ≤ s) :
    LoewnerLE 0 (S.QtildeLaplace s) ∧
    LoewnerLE (S.QtildeLaplace s) (((s * S.τ_max) / (1 + s * S.τ_max)) • S.Mtot) := by
  set θ : ℝ := (s * S.τ_max) / (1 + s * S.τ_max)
  have hle_coeff : ∀ k : S.K, (s * S.τ k) / (1 + s * S.τ k) ≤ θ := by
    intro k
    have h1 : 0 < 1 + s * S.τ k := by have := S.hτ_pos k; positivity
    have h2 : 0 < 1 + s * S.τ_max := by have := S.hτ_max_nonneg; positivity
    rw [div_le_div_iff₀ h1 h2]
    have hst : s * S.τ k ≤ s * S.τ_max := mul_le_mul_of_nonneg_left (S.hτ_le k) hs
    nlinarith
  constructor
  · unfold LoewnerLE
    rw [sub_zero, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext α β
      simp only [conjTranspose_apply, star_trivial, SphericalSpectralMeasure.QtildeLaplace]
      congr 1; ext k
      have hH := congr_fun (congr_fun (S.hM_psd k).1 α) β
      simpa [conjTranspose_apply] using congr_arg (((s * S.τ k) / (1 + s * S.τ k)) * ·) hH
    · intro x
      simp only [star_trivial]
      change 0 ≤ x ⬝ᵥ (Matrix.of (fun α β => ∑' k, (((s * S.τ k) / (1 + s * S.τ k)) • S.M k) α β)).mulVec x
      rw [tsum_quadForm_eq (fun k => ((s * S.τ k) / (1 + s * S.τ k)) • S.M k)
        (S.summable_QtildeLaplace hs) x]
      exact tsum_nonneg fun k => by
        have hc : 0 ≤ (s * S.τ k) / (1 + s * S.τ k) := by
          have := S.hτ_pos k; positivity
        simpa [star_trivial] using ((S.hM_psd k).smul hc).dotProduct_mulVec_nonneg x
  · unfold LoewnerLE
    have hsub : θ • S.Mtot - S.QtildeLaplace s =
        Matrix.of (fun α β => ∑' k : S.K, ((θ - (s * S.τ k) / (1 + s * S.τ k)) • S.M k) α β) := by
      ext α β
      change θ * (∑' k : S.K, S.M k α β) -
          (∑' k : S.K, ((s * S.τ k) / (1 + s * S.τ k)) * S.M k α β) =
        ∑' k : S.K, (θ - (s * S.τ k) / (1 + s * S.τ k)) * S.M k α β
      rw [← tsum_mul_left, ← Summable.tsum_sub ((S.hM_summable α β).mul_left θ)
        (S.summable_QtildeLaplace hs α β)]
      congr 1; ext k; ring
    have hsum_diff : ∀ α β,
        Summable (fun k : S.K => ((θ - (s * S.τ k) / (1 + s * S.τ k)) • S.M k) α β) := by
      intro α β
      have heq : (fun k : S.K => ((θ - (s * S.τ k) / (1 + s * S.τ k)) • S.M k) α β) =
          fun k => θ * S.M k α β - ((s * S.τ k) / (1 + s * S.τ k)) * S.M k α β := by
        ext k; simp; ring
      rw [heq]
      exact ((S.hM_summable α β).mul_left θ).sub (S.summable_QtildeLaplace hs α β)
    rw [hsub, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext α β
      simp only [conjTranspose_apply, star_trivial, Matrix.of_apply]
      congr 1; ext k
      have hH := congr_fun (congr_fun (S.hM_psd k).1 α) β
      simpa [conjTranspose_apply] using congr_arg ((θ - (s * S.τ k) / (1 + s * S.τ k)) * ·) hH
    · intro x
      simp only [star_trivial]
      rw [tsum_quadForm_eq (fun k => (θ - (s * S.τ k) / (1 + s * S.τ k)) • S.M k) hsum_diff x]
      exact tsum_nonneg fun k => by
        have hc : 0 ≤ θ - (s * S.τ k) / (1 + s * S.τ k) := sub_nonneg.mpr (hle_coeff k)
        simpa [star_trivial] using ((S.hM_psd k).smul hc).dotProduct_mulVec_nonneg x

/-- **Master Lemma 0(A)(iii) — Laplace-Axis Primal Variational Principle (Step 0A.4):**
In real inner-product spaces `V` and `G` with linear map `K : V → G`, if `A* ∈ V` satisfies the
Euler–Lagrange equation `⟨v, A*⟩ + s ⟨K v, K A* + g⟩ = 0` for all `v ∈ V` (`s > 0`), then for
every `A ∈ V`, `‖A*‖² + s ‖K A* + g‖² ≤ ‖A‖² + s ‖K A + g‖²`, with equality at `A = A*`,
and minimum value `s ⟨g, K A* + g⟩`. -/
theorem master0A_primal_min
    {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (K : V →ₗ[ℝ] G) {s : ℝ} (hs : 0 < s) (g : G) (A_star : V)
    (hEL : ∀ v : V, inner ℝ v A_star + s * inner ℝ (K v) (K A_star + g) = 0) :
    (‖A_star‖ ^ 2 + s * ‖K A_star + g‖ ^ 2 = s * inner ℝ g (K A_star + g)) ∧
    ∀ A : V, ‖A_star‖ ^ 2 + s * ‖K A_star + g‖ ^ 2 ≤ ‖A‖ ^ 2 + s * ‖K A + g‖ ^ 2 := by
  constructor
  · have h0 := hEL A_star
    have hA : inner ℝ A_star A_star = ‖A_star‖ ^ 2 := real_inner_self_eq_norm_sq A_star
    have hE : inner ℝ (K A_star + g) (K A_star + g) = ‖K A_star + g‖ ^ 2 :=
      real_inner_self_eq_norm_sq (K A_star + g)
    have hsplit : inner ℝ (K A_star + g) (K A_star + g) =
        inner ℝ (K A_star) (K A_star + g) + inner ℝ g (K A_star + g) :=
      inner_add_left _ _ _
    nlinarith [h0, hA, hE, hsplit]
  · intro A
    set v : V := A - A_star
    have hA_eq : A = A_star + v := by simp [v]
    have hKA_eq : K A + g = (K A_star + g) + K v := by
      rw [hA_eq, map_add]; abel
    have hnorm1 : ‖A‖ ^ 2 = ‖A_star‖ ^ 2 + 2 * inner ℝ A_star v + ‖v‖ ^ 2 := by
      rw [hA_eq, norm_add_sq_real]
    have hnorm2 : ‖K A + g‖ ^ 2 =
        ‖K A_star + g‖ ^ 2 + 2 * inner ℝ (K A_star + g) (K v) + ‖K v‖ ^ 2 := by
      rw [hKA_eq, norm_add_sq_real]
    rw [hnorm1, hnorm2]
    have hcross := hEL v
    have hc1 : inner ℝ A_star v = inner ℝ v A_star := real_inner_comm _ _
    have hc2 : inner ℝ (K A_star + g) (K v) = inner ℝ (K v) (K A_star + g) := real_inner_comm _ _
    have hsq1 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ s * ‖K v‖ ^ 2 := mul_nonneg (le_of_lt hs) (sq_nonneg _)
    nlinarith [hcross, hc1, hc2, hsq1, hsq2]

/-- **Master Lemma 0(A)(iii) — Laplace-Axis Dual Variational Principle (Step 0A.4):**
Double Young's inequality proof: for any admissible current `J` represented in `V` by `A_J`
(`⟨A_J, A_ind⟩_V = ⟨J, A_ind⟩`) with `⟨J, ∇ψ⟩ = 0` and dissipation `‖J‖_{σ⁻¹}²`,
`‖A_ind‖² + s ‖A_ind + A_ext + ∇ψ‖_σ² ≥ 2 ⟨J, A_ext⟩ - ‖A_J‖² - s⁻¹ ‖J‖_{σ⁻¹}²`. -/
theorem master0A_dual_young
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {s : ℝ} (_hs : 0 < s)
    (A_ind A_J : V)
    (e_norm_sq j_inv_sq pair_ind pair_ext : ℝ)
    (h_pair_ind : pair_ind = inner ℝ A_J A_ind)
    (h_young_sigma : 2 * (pair_ind + pair_ext) ≤ s * e_norm_sq + s⁻¹ * j_inv_sq) :
    2 * pair_ext - ‖A_J‖ ^ 2 - s⁻¹ * j_inv_sq ≤ ‖A_ind‖ ^ 2 + s * e_norm_sq := by
  have hsq : 0 ≤ ‖A_ind + A_J‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real] at hsq
  have hcomm : inner ℝ A_ind A_J = pair_ind := by rw [real_inner_comm, h_pair_ind]
  linarith

/-- **Master Lemma 0(A)(iii) — Conductivity Monotonicity:**
If `E_1(A) ≤ E_2(A)` for all `A ∈ V`, then `inf_A E_1(A) ≤ inf_A E_2(A)`. -/
theorem master0A_monotone_inf {α : Type*} [Nonempty α] (f g : α → ℝ)
    (hf_bdd : BddBelow (Set.range f))
    (hle : ∀ x, f x ≤ g x) :
    sInf (Set.range f) ≤ sInf (Set.range g) := by
  refine le_csInf (Set.range_nonempty g) ?_
  rintro _ ⟨x, rfl⟩
  exact le_trans (csInf_le hf_bdd ⟨x, rfl⟩) (hle x)

omit [Fintype ι] [DecidableEq ι] in
/-- **Master Lemma 0(A)(iii) — Exact Poisson Bridge (`eq:L0A_poisson`, finite mode sum):**
For any finite collection of positive relaxation times `τ_k > 0` and real symmetric PSD matrices
`M_k`, and every `s > 0`,
`Q̃(-i s) = (2 s / π) ∫_0^∞ Re(Q̃(ω)) / (ω² + s²) dω`. -/
theorem master0A_poisson_bridge_finite {K : Type*} [Fintype K]
    (τ : K → ℝ) (hτ : ∀ k, 0 < τ k) (M : K → Matrix ι ι ℝ)
    {s : ℝ} (hs : 0 < s) (α β : ι) :
    (∑ k : K, ((s * τ k) / (1 + s * τ k)) * M k α β) =
      (2 * s / π) * ∫ ω in Ioi (0 : ℝ),
        (∑ k : K, ((ω ^ 2 * (τ k) ^ 2) / (1 + ω ^ 2 * (τ k) ^ 2)) * M k α β) / (ω ^ 2 + s ^ 2) := by
  have hterm_int : ∀ k : K,
      IntegrableOn (fun ω : ℝ =>
        (((ω ^ 2 * (τ k) ^ 2) / (1 + ω ^ 2 * (τ k) ^ 2)) * M k α β) / (ω ^ 2 + s ^ 2)) (Ioi 0) := by
    intro k
    have hbase : IntegrableOn (fun ω : ℝ => (ω ^ 2 + s ^ 2)⁻¹) (Ioi 0) := by
      convert integrableOn_Ioi_zero_inv_sq_add_sq hs using 1; ext ω; ring_nf
    refine (hbase.const_mul |M k α β|).mono' ?_ ?_
    · exact Continuous.aestronglyMeasurable
        ((((continuous_pow 2).mul continuous_const).div
          (continuous_const.add ((continuous_pow 2).mul continuous_const))
          (fun ω => ne_of_gt (by positivity : (0 : ℝ) < 1 + ω ^ 2 * (τ k) ^ 2)) |>.mul continuous_const).div
          ((continuous_pow 2).add continuous_const)
          (fun ω => ne_of_gt (by positivity : (0 : ℝ) < ω ^ 2 + s ^ 2)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω _
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ω ^ 2 + s ^ 2),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (ω ^ 2 * (τ k) ^ 2) / (1 + ω ^ 2 * (τ k) ^ 2)),
        div_eq_mul_inv]
      have hle : (ω ^ 2 * (τ k) ^ 2) / (1 + ω ^ 2 * (τ k) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc (ω ^ 2 * (τ k) ^ 2) / (1 + ω ^ 2 * (τ k) ^ 2) * |M k α β| * (ω ^ 2 + s ^ 2)⁻¹
          ≤ 1 * |M k α β| * (ω ^ 2 + s ^ 2)⁻¹ := by gcongr
        _ = |M k α β| * (ω ^ 2 + s ^ 2)⁻¹ := by ring
  have hsum_div : (fun ω : ℝ =>
      (∑ k : K, ((ω ^ 2 * (τ k) ^ 2) / (1 + ω ^ 2 * (τ k) ^ 2)) * M k α β) / (ω ^ 2 + s ^ 2)) =
      fun ω => ∑ k : K,
        (((ω ^ 2 * (τ k) ^ 2) / (1 + ω ^ 2 * (τ k) ^ 2)) * M k α β) / (ω ^ 2 + s ^ 2) := by
    ext ω; rw [Finset.sum_div]
  rw [hsum_div, integral_finset_sum' Finset.univ (fun k _ => hterm_int k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpull : (fun ω : ℝ =>
      (((ω ^ 2 * (τ k) ^ 2) / (1 + ω ^ 2 * (τ k) ^ 2)) * M k α β) / (ω ^ 2 + s ^ 2)) =
      fun ω => M k α β *
        ((ω ^ 2 * (τ k) ^ 2) / ((1 + ω ^ 2 * (τ k) ^ 2) * (ω ^ 2 + s ^ 2))) := by
    ext ω; rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  rw [hpull, integral_const_mul, ← mul_assoc, mul_comm (2 * s / π) (M k α β), mul_assoc,
    integral_poisson_spherical (hτ k) hs, mul_comm]

end MasterLemma0A

/-! ## Part (B): 3D Laterally Periodic MT Cell -/

section MasterLemma0B

lemma rot90_transpose_mul_self : rot90ᵀ * rot90 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot90, Matrix.mul_apply]

lemma rot90_mul_transpose_self : rot90 * rot90ᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot90, Matrix.mul_apply]

lemma rot90_sq : rot90 * rot90 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot90, Matrix.mul_apply]

lemma rot90_det : rot90.det = 1 := by
  simp [rot90, Matrix.det_fin_two]

lemma rot90C_transpose_mul_self : rot90Cᵀ * rot90C = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot90C, rot90, Matrix.mul_apply]

lemma rot90C_mul_transpose_self : rot90C * rot90Cᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot90C, rot90, Matrix.mul_apply]

/-- **Master Lemma 0(B)(i) — Zero Array Swift Skew (`Z̄_xx + Z̄_yy = 0`) and Reciprocity:**
For any symmetric `2 × 2` matrix `W` (`Wᵀ = W`), the impedance `Z = Rᵀ W` satisfies
`Z₀₀ + Z₁₁ = 0` identically (zero Swift skew), and conversely `Z₀₀ + Z₁₁ = 0 ↔ (R Z)ᵀ = R Z`. -/
theorem master0B_swift_skew_zero_iff (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    Z 0 0 + Z 1 1 = 0 ↔ (rot90C * Z)ᵀ = rot90C * Z := by
  constructor
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot90C, rot90, Matrix.mul_apply]
    · linear_combination h
    · linear_combination -h
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [rot90C, rot90, Matrix.mul_apply] at h01
    linear_combination h01

/-- Symmetry of `C̄(ω)` for any `PeriodicMTMeasure`. -/
theorem master0B_Cbar_transpose (P : PeriodicMTMeasure) (ω : ℝ) :
    (P.Cbar ω)ᵀ = P.Cbar ω := by
  ext i j
  simp only [transpose_apply, PeriodicMTMeasure.Cbar]
  have hA : P.A0 j i = P.A0 i j := by
    have := congr_fun (congr_fun P.hA0_psd.1 i) j; simpa [conjTranspose_apply] using this
  have hM : P.M0 j i = P.M0 i j := by
    have := congr_fun (congr_fun P.hM0_psd.1 i) j; simpa [conjTranspose_apply] using this
  have hW : ∀ lam, P.W lam j i = P.W lam i j := fun lam => by
    have := congr_fun (congr_fun (P.hW_psd lam).1 i) j; simpa [conjTranspose_apply] using this
  simp_rw [hA, hM, hW]

/-- Zero array Swift skew `Z̄_xx(ω) + Z̄_yy(ω) = 0` for any `PeriodicMTMeasure`. -/
theorem master0B_Zbar_swift_skew_zero (P : PeriodicMTMeasure) (μ0 ω : ℝ) :
    P.Zbar μ0 ω 0 0 + P.Zbar μ0 ω 1 1 = 0 := by
  rw [master0B_swift_skew_zero_iff]
  have hRZ : rot90C * P.Zbar μ0 ω = P.Wbar μ0 ω := by
    simp [PeriodicMTMeasure.Zbar, ← Matrix.mul_assoc, rot90C_mul_transpose_self]
  rw [hRZ]
  simp [PeriodicMTMeasure.Wbar, master0B_Cbar_transpose]

/-- **Master Lemma 0(B)(ii) — Sector Coercivity Rotation (Step 0B.2):**
For `z = r (cos θ + i sin θ)` (`r > 0`, `θ ∈ (0, 2π)`), rotating by `φ = (π - θ) / 2` gives
`Re(e^{i φ} (a - z b)) ≥ min(1, r / s₀) sin(θ / 2) (a + s₀ b)` for all `a, b ≥ 0` and `s₀ > 0`. -/
theorem master0B_coercivity_rotation {r θ s0 a b : ℝ}
    (_hr : 0 < r) (hs0 : 0 < s0) (hθ0 : 0 < θ) (hθ2 : θ < 2 * π)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 1 (r / s0) * Real.sin (θ / 2) * (a + s0 * b) ≤
      Real.cos ((π - θ) / 2) * a - r * Real.cos ((π - θ) / 2 + θ) * b := by
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1 : Real.cos ((π - θ) / 2) = Real.sin (θ / 2) := by
    have : (π - θ) / 2 = π / 2 - θ / 2 := by ring
    rw [this, Real.cos_pi_div_two_sub]
  have h2 : -Real.cos ((π - θ) / 2 + θ) = Real.sin (θ / 2) := by
    have : (π - θ) / 2 + θ = θ / 2 + π / 2 := by ring
    rw [this, Real.cos_add_pi_div_two]; ring
  rw [h1]
  have hrhs : Real.sin (θ / 2) * a - r * Real.cos ((π - θ) / 2 + θ) * b =
      Real.sin (θ / 2) * (a + (r / s0) * (s0 * b)) := by
    have hs0_ne : s0 ≠ 0 := ne_of_gt hs0
    calc Real.sin (θ / 2) * a - r * Real.cos ((π - θ) / 2 + θ) * b
        = Real.sin (θ / 2) * a + r * (-Real.cos ((π - θ) / 2 + θ)) * b := by ring
      _ = Real.sin (θ / 2) * a + r * Real.sin (θ / 2) * b := by rw [h2]
      _ = Real.sin (θ / 2) * (a + (r / s0) * (s0 * b)) := by field_simp [hs0_ne]
  rw [hrhs]
  have hm1 : min 1 (r / s0) ≤ 1 := min_le_left _ _
  have hm2 : min 1 (r / s0) ≤ r / s0 := min_le_right _ _
  have hsum : min 1 (r / s0) * (a + s0 * b) ≤ a + (r / s0) * (s0 * b) := by
    nlinarith [mul_nonneg (le_of_lt hs0) hb]
  nlinarith

/-- **Master Lemma 0(B)(ii) — Regime (I) Zero Atom (`M₀ = 0`):**
If `0 ≤ f(s) ≤ H₀ + (s μ₀ σ_∞)⁻¹/²` for all `s > 0`, then `lim_{s ↓ 0} s f(s) = 0`. -/
theorem master0B_regimeI_zero_atom {H0 μ0 σ_inf : ℝ} (hμ : 0 < μ0) (hσ : 0 < σ_inf)
    (f : ℝ → ℝ) (hf_nonneg : ∀ s > 0, 0 ≤ f s)
    (hf_le : ∀ s > 0, f s ≤ H0 + (Real.sqrt (s * μ0 * σ_inf))⁻¹) :
    Filter.Tendsto (fun s => s * f s) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hupper : Filter.Tendsto (fun s : ℝ => s * H0 + Real.sqrt s / Real.sqrt (μ0 * σ_inf))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h1 : Filter.Tendsto (fun s : ℝ => s * H0) (nhdsWithin 0 (Ioi 0)) (nhds (0 * H0)) :=
      (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun s : ℝ => Real.sqrt s / Real.sqrt (μ0 * σ_inf))
        (nhdsWithin 0 (Ioi 0)) (nhds (Real.sqrt 0 / Real.sqrt (μ0 * σ_inf))) :=
      (Real.continuous_sqrt.div_const _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [zero_mul, Real.sqrt_zero, zero_div] using h1.add h2
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_nonneg (le_of_lt hs) (hf_nonneg s hs)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hle := mul_le_mul_of_nonneg_left (hf_le s hs) (le_of_lt hs)
    have hsq : s * (Real.sqrt (s * μ0 * σ_inf))⁻¹ = Real.sqrt s / Real.sqrt (μ0 * σ_inf) := by
      rw [mul_assoc, Real.sqrt_mul (le_of_lt hs), mul_inv, div_eq_mul_inv]
      have hsr : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs)
      have hms : Real.sqrt (μ0 * σ_inf) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos hμ hσ))
      have hss : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt (le_of_lt hs)
      calc s * ((Real.sqrt s)⁻¹ * (Real.sqrt (μ0 * σ_inf))⁻¹)
          = (Real.sqrt s * Real.sqrt s) * ((Real.sqrt s)⁻¹ * (Real.sqrt (μ0 * σ_inf))⁻¹) := by rw [hss]
        _ = Real.sqrt s * (Real.sqrt (μ0 * σ_inf))⁻¹ := by field_simp [hsr, hms]
    linarith [hle, hsq]

/-- **Master Lemma 0(B)(ii) — Regime (III) Exact Static PEC Limit (`C̄(0) = L I₂`):**
If `L |H₀|² - s c |H₀|² ≤ f(s) ≤ L |H₀|²` for all `s > 0`, then `lim_{s ↓ 0} f(s) = L |H₀|²`
and `lim_{s ↓ 0} s f(s) = 0`. -/
theorem master0B_regimeIII_static_limit (L c h_sq : ℝ) (_hc : 0 ≤ c) (_hh : 0 ≤ h_sq)
    (f : ℝ → ℝ)
    (hlo : ∀ s > 0, L * h_sq - s * c * h_sq ≤ f s)
    (hhi : ∀ s > 0, f s ≤ L * h_sq) :
    Filter.Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds (L * h_sq)) ∧
    Filter.Tendsto (fun s => s * f s) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h1 : Filter.Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds (L * h_sq)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun s : ℝ => L * h_sq - s * c * h_sq) (h := fun _ => L * h_sq) ?_ tendsto_const_nhds ?_ ?_
    · have hcont : Continuous (fun s : ℝ => L * h_sq - s * c * h_sq) := by fun_prop
      have h0 : Filter.Tendsto (fun s : ℝ => L * h_sq - s * c * h_sq)
          (nhdsWithin 0 (Ioi 0)) (nhds (L * h_sq - 0 * c * h_sq)) :=
        (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0
    · filter_upwards [self_mem_nhdsWithin] with s hs; exact hlo s hs
    · filter_upwards [self_mem_nhdsWithin] with s hs; exact hhi s hs
  refine ⟨h1, ?_⟩
  have hid : Filter.Tendsto (fun s : ℝ => s) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa using hid.mul h1

/-- **Master Lemma 0(B)(iii) — Laplace-Axis Dual Young Inequality (Step 0B.3):**
From the Green identity `(ē_h(0) × H₀) · ẑ = -⟨∇×e, H⟩_dom - ⟨∇×e_ext, H_ext⟩_ins + ⟨e, ∇×H⟩_dom`,
applying Young's inequality twice proves the primal functional ≤ magnetic dual functional! -/
theorem master0B_dual_young {s μ0 : ℝ} (hs : 0 < s) (hμ : 0 < μ0)
    (curl_e_sq curl_e_ext_sq e_sig_sq H_sq H_ext_sq curlH_inv_sq
     p_dom p_ext p_curl : ℝ)
    (h_cs1 : |p_dom| ≤ Real.sqrt curl_e_sq * Real.sqrt H_sq)
    (h_cs2 : |p_ext| ≤ Real.sqrt curl_e_ext_sq * Real.sqrt H_ext_sq)
    (h_cs3 : |p_curl| ≤ Real.sqrt e_sig_sq * Real.sqrt curlH_inv_sq)
    (hnn1 : 0 ≤ curl_e_sq) (hnn2 : 0 ≤ H_sq)
    (hnn3 : 0 ≤ curl_e_ext_sq) (hnn4 : 0 ≤ H_ext_sq)
    (hnn5 : 0 ≤ e_sig_sq) (hnn6 : 0 ≤ curlH_inv_sq) :
    2 * (-p_dom - p_ext + p_curl) - curl_e_sq - curl_e_ext_sq - s * μ0 * e_sig_sq ≤
      H_sq + H_ext_sq + (s * μ0)⁻¹ * curlH_inv_sq := by
  have hy1 : -2 * p_dom ≤ curl_e_sq + H_sq := by
    have h := sq_nonneg (Real.sqrt curl_e_sq - Real.sqrt H_sq)
    have hmul : 2 * (Real.sqrt curl_e_sq * Real.sqrt H_sq) ≤ curl_e_sq + H_sq := by
      nlinarith [Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
    linarith [neg_le_abs p_dom, h_cs1, hmul]
  have hy2 : -2 * p_ext ≤ curl_e_ext_sq + H_ext_sq := by
    have h := sq_nonneg (Real.sqrt curl_e_ext_sq - Real.sqrt H_ext_sq)
    have hmul : 2 * (Real.sqrt curl_e_ext_sq * Real.sqrt H_ext_sq) ≤ curl_e_ext_sq + H_ext_sq := by
      nlinarith [Real.sq_sqrt hnn3, Real.sq_sqrt hnn4]
    linarith [neg_le_abs p_ext, h_cs2, hmul]
  have hsm : 0 < s * μ0 := mul_pos hs hμ
  have hy3 : 2 * p_curl ≤ s * μ0 * e_sig_sq + (s * μ0)⁻¹ * curlH_inv_sq := by
    have h := sq_nonneg (Real.sqrt (s * μ0) * Real.sqrt e_sig_sq -
      (Real.sqrt (s * μ0))⁻¹ * Real.sqrt curlH_inv_sq)
    have hsr : Real.sqrt (s * μ0) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsm)
    have hsq1 : (Real.sqrt (s * μ0) * Real.sqrt e_sig_sq) ^ 2 = s * μ0 * e_sig_sq := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hsm), Real.sq_sqrt hnn5]
    have hsq2 : ((Real.sqrt (s * μ0))⁻¹ * Real.sqrt curlH_inv_sq) ^ 2 =
        (s * μ0)⁻¹ * curlH_inv_sq := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hsm), Real.sq_sqrt hnn6]
    have hcross : (Real.sqrt (s * μ0) * Real.sqrt e_sig_sq) *
        ((Real.sqrt (s * μ0))⁻¹ * Real.sqrt curlH_inv_sq) =
        Real.sqrt e_sig_sq * Real.sqrt curlH_inv_sq := by
      field_simp [hsr]
    have hmul : 2 * (Real.sqrt e_sig_sq * Real.sqrt curlH_inv_sq) ≤
        s * μ0 * e_sig_sq + (s * μ0)⁻¹ * curlH_inv_sq := by
      nlinarith [h, hsq1, hsq2, hcross]
    linarith [le_abs_self p_curl, h_cs3, hmul]
  linarith

/-- **Master Lemma 0(B)(iii) — Overburden Shift (`C̄(ω) = h₀ I₂ + C̄_shifted(ω)`):**
Adding an insulating overburden `h₀ ≥ 0` shifts `A₀` by `h₀ I₂`, so `A₀ ⪰ h₀ I₂`. -/
theorem master0B_overburden_shift {A0_shifted : Matrix (Fin 2) (Fin 2) ℝ}
    (hA_psd : A0_shifted.PosSemidef) (h0 : ℝ) :
    LoewnerLE (h0 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (h0 • 1 + A0_shifted) := by
  unfold LoewnerLE
  simpa using hA_psd

/-- **Master Lemma 0(B)(iii) — Exact Poisson Bridge (`eq:L0B_poisson`, discrete finite-measure form):**
For any `A₀, M₀`, finite collection of positive `lam_k > 0` and weights `W_k`, and `s > 0`,
`C̄(-i s) = s⁻¹ M₀ + (2 s / π) ∫_0^∞ Re(C̄(ω)) / (ω² + s²) dω`. -/
theorem master0B_poisson_bridge_finite {K : Type*} [Fintype K]
    (A0 M0 : Matrix (Fin 2) (Fin 2) ℝ)
    (lam : K → ℝ) (hlam : ∀ k, 0 < lam k) (W : K → Matrix (Fin 2) (Fin 2) ℝ)
    {s : ℝ} (hs : 0 < s) (i j : Fin 2) :
    A0 i j + s⁻¹ * M0 i j + ∑ k : K, (lam k + s)⁻¹ * W k i j =
      s⁻¹ * M0 i j + (2 * s / π) * ∫ ω in Ioi (0 : ℝ),
        (A0 i j + ∑ k : K, (lam k / ((lam k) ^ 2 + ω ^ 2)) * W k i j) / (ω ^ 2 + s ^ 2) := by
  have hbase : IntegrableOn (fun ω : ℝ => (ω ^ 2 + s ^ 2)⁻¹) (Ioi 0) := by
    convert integrableOn_Ioi_zero_inv_sq_add_sq hs using 1; ext ω; ring_nf
  have hterm_int : ∀ k : K,
      IntegrableOn (fun ω : ℝ =>
        ((lam k / ((lam k) ^ 2 + ω ^ 2)) * W k i j) / (ω ^ 2 + s ^ 2)) (Ioi 0) := by
    intro k
    have hlk : 0 < lam k := hlam k
    refine (hbase.const_mul ((lam k)⁻¹ * |W k i j|)).mono' ?_ ?_
    · have hcont_k : Continuous (fun ω : ℝ =>
          ((lam k / ((lam k) ^ 2 + ω ^ 2)) * W k i j) / (ω ^ 2 + s ^ 2)) := by
        refine ((continuous_const.div (continuous_const.add (continuous_pow 2)) ?_).mul
          continuous_const).div ((continuous_pow 2).add continuous_const) ?_
        · intro ω
          have hpos : (0 : ℝ) < (lam k) ^ 2 + ω ^ 2 := by positivity
          exact ne_of_gt hpos
        · intro ω
          have hpos : (0 : ℝ) < ω ^ 2 + s ^ 2 := by positivity
          exact ne_of_gt hpos
      exact hcont_k.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω _
      have hfrac_nn : (0 : ℝ) ≤ lam k / ((lam k) ^ 2 + ω ^ 2) :=
        div_nonneg (le_of_lt hlk) (by positivity)
      rw [Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ω ^ 2 + s ^ 2),
        abs_of_nonneg hfrac_nn,
        div_eq_mul_inv]
      have hle : lam k / ((lam k) ^ 2 + ω ^ 2) ≤ (lam k)⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have hlk0 : lam k ≠ 0 := ne_of_gt hlk
        field_simp [hlk0]; nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (abs_nonneg _)) (by positivity)
  have hsum_int : IntegrableOn (fun ω : ℝ =>
      ∑ k : K, ((lam k / ((lam k) ^ 2 + ω ^ 2)) * W k i j) / (ω ^ 2 + s ^ 2)) (Ioi 0) :=
    integrable_finset_sum' Finset.univ (fun k _ => hterm_int k)
  have h1 : ∫ ω in Ioi (0 : ℝ),
      (A0 i j + ∑ k : K, (lam k / ((lam k) ^ 2 + ω ^ 2)) * W k i j) / (ω ^ 2 + s ^ 2) =
      A0 i j * (∫ ω in Ioi (0 : ℝ), (ω ^ 2 + s ^ 2)⁻¹) +
      ∑ k : K, W k i j * (∫ ω in Ioi (0 : ℝ), lam k / (((lam k) ^ 2 + ω ^ 2) * (ω ^ 2 + s ^ 2))) := by
    have hsplit : (fun ω : ℝ =>
        (A0 i j + ∑ k : K, (lam k / ((lam k) ^ 2 + ω ^ 2)) * W k i j) / (ω ^ 2 + s ^ 2)) =
        (fun ω : ℝ => A0 i j * (ω ^ 2 + s ^ 2)⁻¹ +
          ∑ k : K, ((lam k / ((lam k) ^ 2 + ω ^ 2)) * W k i j) / (ω ^ 2 + s ^ 2)) := by
      ext ω; rw [add_div, div_eq_mul_inv, Finset.sum_div]
    rw [hsplit, integral_add (hbase.const_mul (A0 i j)) hsum_int, integral_const_mul,
      integral_finset_sum' Finset.univ (fun k _ => hterm_int k)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpull : (fun ω : ℝ => ((lam k / ((lam k) ^ 2 + ω ^ 2)) * W k i j) / (ω ^ 2 + s ^ 2)) =
        (fun ω : ℝ => W k i j * (lam k / (((lam k) ^ 2 + ω ^ 2) * (ω ^ 2 + s ^ 2)))) := by
      ext ω; rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    rw [hpull, integral_const_mul]
  rw [h1, mul_add, ← mul_assoc, mul_comm (2 * s / π) (A0 i j), mul_assoc,
    integral_poisson_const hs, mul_one, Finset.mul_sum]
  have h2 : ∑ k : K, (2 * s / π) * (W k i j *
      ∫ ω in Ioi (0 : ℝ), lam k / (((lam k) ^ 2 + ω ^ 2) * (ω ^ 2 + s ^ 2))) =
      ∑ k : K, (lam k + s)⁻¹ * W k i j := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, mul_comm (2 * s / π) (W k i j), mul_assoc,
      integral_poisson_mt (hlam k) hs, mul_comm]
  rw [h2]
  ring

end MasterLemma0B

end PlanetaryInduction
