-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Exact Improper Integrals on `(0, ∞)` for Poisson Bridges and Broadband Sum Rules

All six improper integrals appearing in Master Lemma 0(A)(iii), Master Lemma 0(B)(iii),
and Theorem 4(a, b, c) are proved directly from Mathlib with complete proofs.
-/

public section

namespace PlanetaryInduction

open MeasureTheory Set Real

/-- Finite sum of integrable functions is integrable. -/
theorem integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b t hb iht =>
    have hb' := hf b (Finset.mem_insert_self b t)
    have ht' := iht (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hsum : (fun x => ∑ i ∈ insert b t, f i x) = f b + fun x => ∑ i ∈ t, f i x := by
      ext x; simp [Finset.sum_insert hb]
    rw [hsum]
    exact hb'.add ht'

/-- Bochner integral commutes with finite sums of integrable functions. -/
theorem integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum' s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Base integral: `∫_{ω ∈ (0, ∞)} (1 + ω²)⁻¹ dω = π / 2`. -/
theorem integral_Ioi_zero_inv_one_add_sq :
    ∫ ω in Ioi (0 : ℝ), (1 + ω ^ 2)⁻¹ = π / 2 := by
  rw [integral_Ioi_inv_one_add_sq, arctan_zero, sub_zero]

/-- Scaled integral: for `b > 0`, `∫_{ω ∈ (0, ∞)} (b² + ω²)⁻¹ dω = π / (2 b)`. -/
theorem integral_Ioi_zero_inv_sq_add_sq {b : ℝ} (hb : 0 < b) :
    ∫ ω in Ioi (0 : ℝ), (b ^ 2 + ω ^ 2)⁻¹ = π / (2 * b) := by
  have hscale : ∀ ω : ℝ, (b ^ 2 + ω ^ 2)⁻¹ = b⁻¹ ^ 2 * (1 + (b⁻¹ * ω) ^ 2)⁻¹ := by
    intro ω
    have hb0 : b ≠ 0 := ne_of_gt hb
    field_simp [hb0]
  simp_rw [hscale]
  rw [integral_const_mul]
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun x : ℝ => (1 + x ^ 2)⁻¹) (0 : ℝ) (inv_pos.mpr hb)
  simp only [mul_zero, inv_inv, smul_eq_mul] at hcomp
  rw [hcomp, integral_Ioi_zero_inv_one_add_sq]
  have hb0 : b ≠ 0 := ne_of_gt hb
  field_simp [hb0]

/-- Scaled Lorentzian integral: for `τ > 0`, `∫_{ω ∈ (0, ∞)} τ / (1 + ω² τ²) dω = π / 2`. -/
theorem integral_Ioi_zero_lorentzian {τ : ℝ} (hτ : 0 < τ) :
    ∫ ω in Ioi (0 : ℝ), τ / (1 + ω ^ 2 * τ ^ 2) = π / 2 := by
  have hrewrite : ∀ ω : ℝ, τ / (1 + ω ^ 2 * τ ^ 2) = τ⁻¹ * ((τ⁻¹) ^ 2 + ω ^ 2)⁻¹ := by
    intro ω
    have hτ0 : τ ≠ 0 := ne_of_gt hτ
    field_simp [hτ0]
  simp_rw [hrewrite]
  rw [integral_const_mul, integral_Ioi_zero_inv_sq_add_sq (inv_pos.mpr hτ)]
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  field_simp [hτ0]

/-- Integrability of `(b² + ω²)⁻¹` on `(0, ∞)` for `b > 0`. -/
theorem integrableOn_Ioi_zero_inv_sq_add_sq {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun ω : ℝ => (b ^ 2 + ω ^ 2)⁻¹) (Ioi 0) := by
  have hscale : (fun ω : ℝ => (b ^ 2 + ω ^ 2)⁻¹) =
      fun ω => b⁻¹ ^ 2 * (1 + (b⁻¹ * ω) ^ 2)⁻¹ := by
    ext ω; have hb0 : b ≠ 0 := ne_of_gt hb; field_simp [hb0]
  rw [hscale]
  have h1 : Integrable (fun ω : ℝ => (1 + (b⁻¹ * ω) ^ 2)⁻¹) :=
    integrable_inv_one_add_mul_sq (inv_ne_zero (ne_of_gt hb))
  exact (h1.const_mul (b⁻¹ ^ 2)).integrableOn

/-- Integrability of `τ / (1 + ω² τ²)` on `(0, ∞)` for `τ > 0`. -/
theorem integrableOn_Ioi_zero_lorentzian {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun ω : ℝ => τ / (1 + ω ^ 2 * τ ^ 2)) (Ioi 0) := by
  have hrewrite : (fun ω : ℝ => τ / (1 + ω ^ 2 * τ ^ 2)) =
      fun ω => τ⁻¹ * ((τ⁻¹) ^ 2 + ω ^ 2)⁻¹ := by
    ext ω; have hτ0 : τ ≠ 0 := ne_of_gt hτ; field_simp [hτ0]
  rw [hrewrite]
  exact (integrableOn_Ioi_zero_inv_sq_add_sq (inv_pos.mpr hτ)).const_mul τ⁻¹

/-- **Sum Rule 4(a) Kernel Identity:** `(2 / π) ∫_0^∞ τ / (1 + ω² τ²) dω = 1` for `τ > 0`. -/
theorem integral_sumrule_im {τ : ℝ} (hτ : 0 < τ) :
    (2 / π) * ∫ ω in Ioi (0 : ℝ), τ / (1 + ω ^ 2 * τ ^ 2) = 1 := by
  rw [integral_Ioi_zero_lorentzian hτ]
  have hpi : π ≠ 0 := ne_of_gt pi_pos
  field_simp [hpi]

/-- **Sum Rule 4(b) Kernel Identity:** `(2 / π) ∫_0^∞ τ² / (1 + ω² τ²) dω = τ` for `τ > 0`. -/
theorem integral_sumrule_re {τ : ℝ} (hτ : 0 < τ) :
    (2 / π) * ∫ ω in Ioi (0 : ℝ), τ ^ 2 / (1 + ω ^ 2 * τ ^ 2) = τ := by
  have heq : (fun ω : ℝ => τ ^ 2 / (1 + ω ^ 2 * τ ^ 2)) =
      fun ω => τ * (τ / (1 + ω ^ 2 * τ ^ 2)) := by
    ext ω; ring
  rw [heq, integral_const_mul, integral_Ioi_zero_lorentzian hτ]
  have hpi : π ≠ 0 := ne_of_gt pi_pos
  field_simp [hpi]

/-- **Sum Rule 4(c) Kernel Identity:** `(2 / π) ∫_0^∞ (lam² + ω²)⁻¹ dω = lam⁻¹` for `lam > 0`. -/
theorem integral_sumrule_mt {lam : ℝ} (hlam : 0 < lam) :
    (2 / π) * ∫ ω in Ioi (0 : ℝ), (lam ^ 2 + ω ^ 2)⁻¹ = lam⁻¹ := by
  rw [integral_Ioi_zero_inv_sq_add_sq hlam]
  have hpi : π ≠ 0 := ne_of_gt pi_pos
  have hlam0 : lam ≠ 0 := ne_of_gt hlam
  field_simp [hpi, hlam0]

/-- **Poisson Bridge (Constant Term, Master Lemma 0(B)):**
`(2 s / π) ∫_0^∞ (ω² + s²)⁻¹ dω = 1` for `s > 0`. -/
theorem integral_poisson_const {s : ℝ} (hs : 0 < s) :
    (2 * s / π) * ∫ ω in Ioi (0 : ℝ), (ω ^ 2 + s ^ 2)⁻¹ = 1 := by
  have hcomm : (fun ω : ℝ => (ω ^ 2 + s ^ 2)⁻¹) = fun ω => (s ^ 2 + ω ^ 2)⁻¹ := by
    ext ω; ring_nf
  rw [hcomm, integral_Ioi_zero_inv_sq_add_sq hs]
  have hpi : π ≠ 0 := ne_of_gt pi_pos
  have hs0 : s ≠ 0 := ne_of_gt hs
  field_simp [hpi, hs0]

/-- **Poisson Bridge (Periodic MT Kernel, Master Lemma 0(B)):**
`(2 s / π) ∫_0^∞ lam / ((lam² + ω²)(ω² + s²)) dω = 1 / (lam + s)` for `lam > 0, s > 0`. -/
theorem integral_poisson_mt {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) :
    (2 * s / π) * ∫ ω in Ioi (0 : ℝ), lam / ((lam ^ 2 + ω ^ 2) * (ω ^ 2 + s ^ 2)) =
      (lam + s)⁻¹ := by
  by_cases hls : lam = s
  · -- When lam = s, use substitution or direct derivative of ω / (2 s² (s² + ω²)) + arctan(ω/s)/(2 s³)
    subst hls
    have hs0 : lam ≠ 0 := ne_of_gt hlam
    -- Use ∫_0^∞ (1 + x²)⁻² dx = π / 4 via fundamental theorem on F(x) = (1/2) (x / (1 + x²) + arctan x)
    have hbase : ∫ x in Ioi (0 : ℝ), ((1 + x ^ 2) ^ 2)⁻¹ = π / 4 := by
      let F : ℝ → ℝ := fun x => (1 / 2 : ℝ) * (x / (1 + x ^ 2) + arctan x)
      have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (((1 + x ^ 2) ^ 2)⁻¹) x := by
        intro x _
        have hpos : 1 + x ^ 2 ≠ 0 := by positivity
        have h1 : HasDerivAt (fun t : ℝ => t / (1 + t ^ 2))
            ((1 * (1 + x ^ 2) - x * (2 * x)) / (1 + x ^ 2) ^ 2) x := by
          have hd : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
            have h0 := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)
            convert h0 using 1
            ring
          exact (hasDerivAt_id x).div hd hpos
        have h2 : HasDerivAt arctan (1 + x ^ 2)⁻¹ x := by
          simpa [one_div] using hasDerivAt_arctan x
        have h3 := (h1.add h2).const_mul (1 / 2 : ℝ)
        convert h3 using 1
        field_simp [hpos]
        ring
      have hlim : Filter.Tendsto F Filter.atTop (nhds (π / 4)) := by
        have hdiv : Filter.Tendsto (fun x : ℝ => x / (1 + x ^ 2)) Filter.atTop (nhds 0) := by
          have hle : ∀ᶠ x : ℝ in Filter.atTop, ‖x / (1 + x ^ 2)‖ ≤ x⁻¹ := by
            filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hx]
            nlinarith
          exact squeeze_zero_norm' hle tendsto_inv_atTop_zero
        have hsum := hdiv.add (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
        have hhalf : (1 / 2 : ℝ) * (0 + π / 2) = π / 4 := by ring
        rw [← hhalf]
        exact hsum.const_mul (1 / 2 : ℝ)
      have hint : IntegrableOn (fun x : ℝ => ((1 + x ^ 2) ^ 2)⁻¹) (Ioi 0) := by
        refine (integrable_inv_one_add_sq.integrableOn).mono' ?_ ?_
        · exact (Continuous.aestronglyMeasurable
            (((continuous_const.add (continuous_pow 2)).pow 2).inv₀
              (fun x => ne_of_gt (by positivity : (0 : ℝ) < (1 + x ^ 2) ^ 2))))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hge : 1 ≤ 1 + x ^ 2 := by nlinarith
          have hsq : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 2 := by nlinarith
          exact inv_anti₀ (by linarith : (0 : ℝ) < 1 + x ^ 2) hsq
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
      simpa [F, arctan_zero] using hftc
    have hscale : ∀ ω : ℝ, lam / ((lam ^ 2 + ω ^ 2) * (ω ^ 2 + lam ^ 2)) =
        lam⁻¹ ^ 3 * ((1 + (lam⁻¹ * ω) ^ 2) ^ 2)⁻¹ := by
      intro ω; field_simp [hs0]; ring
    simp_rw [hscale]
    rw [integral_const_mul]
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun x : ℝ => ((1 + x ^ 2) ^ 2)⁻¹) (0 : ℝ) (inv_pos.mpr hlam)
    simp only [mul_zero, inv_inv, smul_eq_mul] at hcomp
    rw [hcomp, hbase]
    have hpi : π ≠ 0 := ne_of_gt pi_pos
    field_simp [hpi, hs0]
    ring
  · -- When lam ≠ s, partial fractions!
    have hne : s ^ 2 - lam ^ 2 ≠ 0 := by
      intro h0
      have : (s - lam) * (s + lam) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · exact hls (by linarith)
      · linarith
    have hpf : ∀ ω : ℝ, lam / ((lam ^ 2 + ω ^ 2) * (ω ^ 2 + s ^ 2)) =
        (lam / (s ^ 2 - lam ^ 2)) * (lam ^ 2 + ω ^ 2)⁻¹ -
        (lam / (s ^ 2 - lam ^ 2)) * (s ^ 2 + ω ^ 2)⁻¹ := by
      intro ω
      have h1 : lam ^ 2 + ω ^ 2 ≠ 0 := by positivity
      have h2 : ω ^ 2 + s ^ 2 ≠ 0 := by positivity
      have h3 : s ^ 2 + ω ^ 2 ≠ 0 := by positivity
      field_simp [hne, h1, h2, h3]
      ring
    simp_rw [hpf]
    rw [integral_sub
      ((integrableOn_Ioi_zero_inv_sq_add_sq hlam).const_mul _)
      ((integrableOn_Ioi_zero_inv_sq_add_sq hs).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_Ioi_zero_inv_sq_add_sq hlam, integral_Ioi_zero_inv_sq_add_sq hs]
    have hpi : π ≠ 0 := ne_of_gt pi_pos
    have hlam0 : lam ≠ 0 := ne_of_gt hlam
    have hs0 : s ≠ 0 := ne_of_gt hs
    have hsum : lam + s ≠ 0 := by positivity
    field_simp [hpi, hlam0, hs0, hne, hsum]
    ring

/-- **Poisson Bridge (Spherical Kernel, Master Lemma 0(A)):**
`(2 s / π) ∫_0^∞ (ω² τ²) / ((1 + ω² τ²)(ω² + s²)) dω = (s τ) / (1 + s τ)` for `τ > 0, s > 0`. -/
theorem integral_poisson_spherical {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s) :
    (2 * s / π) * ∫ ω in Ioi (0 : ℝ), (ω ^ 2 * τ ^ 2) / ((1 + ω ^ 2 * τ ^ 2) * (ω ^ 2 + s ^ 2)) =
      (s * τ) / (1 + s * τ) := by
  -- Write ω² τ² / ((1 + ω² τ²)(ω² + s²)) = (ω² + s²)⁻¹ - τ⁻¹ * (τ⁻¹ / ((τ⁻¹² + ω²)(ω² + s²)))
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  have hsplit : ∀ ω : ℝ,
      (ω ^ 2 * τ ^ 2) / ((1 + ω ^ 2 * τ ^ 2) * (ω ^ 2 + s ^ 2)) =
      (ω ^ 2 + s ^ 2)⁻¹ - τ⁻¹ * (τ⁻¹ / (((τ⁻¹) ^ 2 + ω ^ 2) * (ω ^ 2 + s ^ 2))) := by
    intro ω
    have h1 : 1 + ω ^ 2 * τ ^ 2 ≠ 0 := by positivity
    have h2 : ω ^ 2 + s ^ 2 ≠ 0 := by positivity
    have h3 : (τ⁻¹) ^ 2 + ω ^ 2 ≠ 0 := by positivity
    field_simp [hτ0, h1, h2, h3]
    ring
  simp_rw [hsplit]
  have hint1 : IntegrableOn (fun ω : ℝ => (ω ^ 2 + s ^ 2)⁻¹) (Ioi 0) := by
    convert integrableOn_Ioi_zero_inv_sq_add_sq hs using 1; ext ω; ring_nf
  have hint2 : IntegrableOn
      (fun ω : ℝ => τ⁻¹ / (((τ⁻¹) ^ 2 + ω ^ 2) * (ω ^ 2 + s ^ 2))) (Ioi 0) := by
    refine (hint1.const_mul τ).mono' ?_ ?_
    · exact (Continuous.aestronglyMeasurable
        (continuous_const.div
          ((continuous_const.add (continuous_pow 2)).mul ((continuous_pow 2).add continuous_const))
          (fun ω => by positivity)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hge : (τ⁻¹) ^ 2 ≤ (τ⁻¹) ^ 2 + ω ^ 2 := by nlinarith
      have h1 : ((τ⁻¹) ^ 2 + ω ^ 2)⁻¹ ≤ ((τ⁻¹) ^ 2)⁻¹ := inv_anti₀ (by positivity) hge
      have h2 : τ⁻¹ / (((τ⁻¹) ^ 2 + ω ^ 2) * (ω ^ 2 + s ^ 2)) =
          τ⁻¹ * ((τ⁻¹) ^ 2 + ω ^ 2)⁻¹ * (ω ^ 2 + s ^ 2)⁻¹ := by
        rw [div_eq_mul_inv, mul_inv, mul_assoc]
      rw [h2]
      calc τ⁻¹ * ((τ⁻¹) ^ 2 + ω ^ 2)⁻¹ * (ω ^ 2 + s ^ 2)⁻¹
          ≤ τ⁻¹ * ((τ⁻¹) ^ 2)⁻¹ * (ω ^ 2 + s ^ 2)⁻¹ := by gcongr
        _ = τ * (ω ^ 2 + s ^ 2)⁻¹ := by field_simp [hτ0]
  rw [integral_sub hint1 (hint2.const_mul τ⁻¹), mul_sub, integral_const_mul]
  have hterm1 := integral_poisson_const hs
  have hterm2 := integral_poisson_mt (inv_pos.mpr hτ) hs
  have heq2 : (2 * s / π) * (τ⁻¹ * ∫ ω in Ioi (0 : ℝ),
      τ⁻¹ / (((τ⁻¹) ^ 2 + ω ^ 2) * (ω ^ 2 + s ^ 2))) = τ⁻¹ * (τ⁻¹ + s)⁻¹ := by
    rw [← mul_assoc, mul_comm (2 * s / π) τ⁻¹, mul_assoc, hterm2]
  rw [hterm1, heq2]
  have h1st : 1 + s * τ ≠ 0 := by positivity
  have hts : τ⁻¹ + s ≠ 0 := by positivity
  field_simp [hτ0, h1st, hts]
  ring

end PlanetaryInduction
