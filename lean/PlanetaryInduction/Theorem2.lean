-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanetaryInduction.Defs
public import PlanetaryInduction.LinearAlgebra
public import PlanetaryInduction.MasterLemma0
public import PlanetaryInduction.Theorem1

/-!
# Theorem 2: Exact 3D Multi-Mode Burial-Depth Ceiling and Global Tangential-Conductance Floor

Proves all parts of Theorem 2(a), 2(b), and 2(c) of
*Magnetic Soundings Cap How Deep a Planet Can Hide Its Conductors, Even in Fully 3D Interiors*
(version 1), including Albert's Moore–Penrose Schur bounds, the scalar/Europa phase-free law,
strict block-Schur elimination, single-mode saturation, and periodic MT depth/conductance bounds.
-/

public section

namespace PlanetaryInduction

open Matrix Complex Real
open scoped ComplexOrder

/-! ## Theorem 2(a): 3D Spherical Multi-Mode Burial-Depth Ceiling -/

section Theorem2a

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Helper: augmented block matrix `[[M, qᴴ], [q, G]]` for a single rank-1 mode `(τ, M)`
with kernel `φ : Fin N → ℂ` is positive semidefinite whenever `M ⪰ 0`. -/
lemma posSemidef_augmented_gram {N : ℕ} (φ : Fin N → ℂ) {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    let q : Matrix (Fin N × ι) ι ℂ := fun p β => φ p.1 * (M p.2 β : ℂ)
    let G : Matrix (Fin N × ι) (Fin N × ι) ℂ :=
      fun p r => φ p.1 * star (φ r.1) * (M p.2 r.2 : ℂ)
    (fromBlocks (ofRealMat M) qᴴ q G).PosSemidef := by
  intro q G
  have hM_sym : ∀ α β, M β α = M α β := fun α β => by
    have := congr_fun (congr_fun hM.1 α) β; simpa [conjTranspose_apply] using this
  have hMC : (ofRealMat M).PosSemidef := posSemidef_ofRealMat hM
  -- Factor as Cᴴ * (ofRealMat M) * C where C = [I_M | diag(φ₁*) ... diag(φ_N*)]
  let C : Matrix ι (ι ⊕ (Fin N × ι)) ℂ := fun α =>
    Sum.elim (fun β => if α = β then 1 else 0) (fun p => if α = p.2 then star (φ p.1) else 0)
  have heq : fromBlocks (ofRealMat M) qᴴ q G = Cᴴ * ofRealMat M * C := by
    ext (α | ⟨j, α⟩) (β | ⟨k, β⟩)
    · change (M α β : ℂ) = ∑ γ : ι, (∑ δ : ι, star (C δ (Sum.inl α)) * ofRealMat M δ γ) * C γ (Sum.inl β)
      simp only [C, Sum.elim_inl, ofRealMat, star_ite, star_one, star_zero, ite_mul, one_mul,
        zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · change star (φ k * (M β α : ℂ)) =
        ∑ γ : ι, (∑ δ : ι, star (C δ (Sum.inl α)) * ofRealMat M δ γ) * C γ (Sum.inr (k, β))
      simp only [C, Sum.elim_inl, Sum.elim_inr, ofRealMat, star_ite, star_one, star_zero,
        ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal, hM_sym α β]
      ring
    · change φ j * (M α β : ℂ) =
        ∑ γ : ι, (∑ δ : ι, star (C δ (Sum.inr (j, α))) * ofRealMat M δ γ) * C γ (Sum.inl β)
      simp only [C, Sum.elim_inl, Sum.elim_inr, ofRealMat, star_ite, star_zero, star_star,
        ite_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    · change φ j * star (φ k) * (M α β : ℂ) =
        ∑ γ : ι, (∑ δ : ι, star (C δ (Sum.inr (j, α))) * ofRealMat M δ γ) * C γ (Sum.inr (k, β))
      simp only [C, Sum.elim_inr, ofRealMat, star_ite, star_zero, star_star, ite_mul, zero_mul,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
  rw [heq]
  exact hMC.conjTranspose_mul_mul_same C

/-- **Theorem 2(a) — Augmented PSD Block & Moore–Penrose Burial-Depth Ceiling (`eq:thm2_depth_block`):**
For any finite spherical spectral measure `(τ, M)` (`τ_k > 0`, `M_k ⪰ 0`) with
`M_tot = ∑_k M_k ⪯ Q_∞(r_max)` and any `N` positive frequencies `ω_1, ..., ω_N > 0`:
1. `fromBlocks M_tot qᴴ q G ⪰ 0` and `fromBlocks Q_∞(r_max) qᴴ q G ⪰ 0`,
2. `qᴴ * (1 - G * G⁺) = 0` (`ran q ⊆ ran G`), and
3. `Q_∞(r_max) ⪰ M_tot ⪰ qᴴ * G⁺ * q`. -/
theorem theorem2a_depth_block_and_pinv {K : Type*} [Fintype K] {N : ℕ}
    (τ : K → ℝ) (hτ : ∀ k, 0 < τ k)
    (M : K → Matrix ι ι ℝ) (hM : ∀ k, (M k).PosSemidef)
    (Qinf : Matrix ι ι ℝ)
    (hM_le : LoewnerLE (∑ k : K, M k) Qinf)
    (ω : Fin N → ℝ) (hω : ∀ j, 0 < ω j) :
    let Q : Fin N → Matrix ι ι ℂ := fun j α β =>
      ∑ k : K, ((Complex.I * (ω j : ℂ) * (τ k : ℂ)) /
        (1 + Complex.I * (ω j : ℂ) * (τ k : ℂ))) * (M k α β : ℂ)
    let Mtot : Matrix ι ι ℝ := ∑ k : K, M k
    let q : Matrix (Fin N × ι) ι ℂ := qStack Q
    let G : Matrix (Fin N × ι) (Fin N × ι) ℂ := GBlock Q ω
    (fromBlocks (ofRealMat Mtot) qᴴ q G).PosSemidef ∧
    (fromBlocks (ofRealMat Qinf) qᴴ q G).PosSemidef ∧
    qᴴ * (1 - G * hermPinv G) = 0 ∧
    LoewnerLE (qᴴ * hermPinv G * q) (ofRealMat Mtot) ∧
    LoewnerLE (ofRealMat Mtot) (ofRealMat Qinf) := by
  intro Q Mtot q G
  have _ := hτ
  have hM_sym : ∀ k α β, M k β α = M k α β := fun k α β => by
    have := congr_fun (congr_fun (hM k).1 α) β; simpa [conjTranspose_apply] using this
  let φ : K → Fin N → ℂ := fun k j =>
    (Complex.I * (ω j : ℂ) * (τ k : ℂ)) / (1 + Complex.I * (ω j : ℂ) * (τ k : ℂ))
  have hblock_sum : fromBlocks (ofRealMat Mtot) qᴴ q G =
      ∑ k : K, fromBlocks (ofRealMat (M k))
        ((fun (p : Fin N × ι) (β : ι) => φ k p.1 * (M k p.2 β : ℂ)) : Matrix (Fin N × ι) ι ℂ)ᴴ
        (fun (p : Fin N × ι) (β : ι) => φ k p.1 * (M k p.2 β : ℂ))
        (fun (p r : Fin N × ι) => φ k p.1 * star (φ k r.1) * (M k p.2 r.2 : ℂ)) := by
    ext (α | ⟨j, α⟩) (β | ⟨l, β⟩)
    · rw [Matrix.sum_apply]
      change ((∑ k : K, M k) α β : ℂ) = ∑ k : K, (M k α β : ℂ)
      simp [Matrix.sum_apply]
    · rw [Matrix.sum_apply]
      change star (Q l β α) = ∑ k : K, star (φ k l * (M k β α : ℂ))
      simp only [Q, φ, star_sum, star_mul']
    · rw [Matrix.sum_apply]
      change Q j α β = ∑ k : K, φ k j * (M k α β : ℂ)
      rfl
    · rw [Matrix.sum_apply]
      change ((ω l : ℂ) * Q j α β + (ω j : ℂ) * star (Q l β α)) / ((ω j + ω l : ℝ) : ℂ) =
        ∑ k : K, φ k j * star (φ k l) * (M k α β : ℂ)
      simp only [Q, φ, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hms : M k β α = M k α β := hM_sym k α β
      rw [hms]
      have hid := stieltjes_G_kernel_identity (τ := τ k) (hω j) (hω l)
      simp only [Complex.star_def] at hid
      have hfac : ((ω l : ℂ) * (Complex.I * (ω j : ℂ) * (τ k : ℂ) / (1 + Complex.I * (ω j : ℂ) * (τ k : ℂ)) * (M k α β : ℂ)) +
            (ω j : ℂ) * ((starRingEnd ℂ) (Complex.I * (ω l : ℂ) * (τ k : ℂ) / (1 + Complex.I * (ω l : ℂ) * (τ k : ℂ))) * (M k α β : ℂ))) /
            ((ω j + ω l : ℝ) : ℂ) =
          (((ω l : ℂ) * (Complex.I * (ω j : ℂ) * (τ k : ℂ) / (1 + Complex.I * (ω j : ℂ) * (τ k : ℂ))) +
              (ω j : ℂ) * ((starRingEnd ℂ) (Complex.I * (ω l : ℂ) * (τ k : ℂ) / (1 + Complex.I * (ω l : ℂ) * (τ k : ℂ))))) /
              ((ω j + ω l : ℝ) : ℂ)) * (M k α β : ℂ) := by ring
      rw [hfac, hid]
  have haug_M : (fromBlocks (ofRealMat Mtot) qᴴ q G).PosSemidef := by
    rw [hblock_sum]
    exact Matrix.posSemidef_sum Finset.univ fun k _ =>
      posSemidef_augmented_gram (φ k) (hM k)
  have hM_leC : LoewnerLE (ofRealMat Mtot) (ofRealMat Qinf) := loewnerLE_ofRealMat hM_le
  have haug_Q : (fromBlocks (ofRealMat Qinf) qᴴ q G).PosSemidef := by
    have hdiff : fromBlocks (ofRealMat Qinf) qᴴ q G =
        fromBlocks (ofRealMat Mtot) qᴴ q G +
        fromBlocks (ofRealMat Qinf - ofRealMat Mtot) 0 0 0 := by
      ext (α | p) (β | r) <;> simp
    rw [hdiff]
    exact haug_M.add (posSemidef_fromBlocks_zero hM_leC Matrix.PosSemidef.zero)
  have haug_M' : (fromBlocks (ofRealMat Mtot) qᴴ (qᴴ)ᴴ G).PosSemidef := by
    rwa [conjTranspose_conjTranspose]
  have halbert := posSemidef_fromBlocks_iff_hermPinv₂₂.mp haug_M'
  refine ⟨haug_M, haug_Q, halbert.2.1, ?_, hM_leC⟩
  simpa [LoewnerLE, conjTranspose_conjTranspose] using halbert.2.2

/-- **Theorem 2(a) — Single-Frequency Single-Mode Burial-Depth Ceiling (`eq:thm2_depth_scalar`):**
If `Q_∞,αα(r_max) = (ℓ / (ℓ + 1)) (r_max / a)^(2ℓ + 1) ≥ |q|² / Re(q)` with `Re(q) > 0`, `a > 0`,
`0 ≤ r_max`, and `ℓ ≥ 1`, then
`a - r_max ≤ a * (1 - (((ℓ + 1) / ℓ) * (‖q‖² / q.re)) ^ (1 / (2ℓ + 1)))`. -/
theorem theorem2a_scalar_depth_ceiling {a r_max : ℝ} {ℓ : ℕ} {q : ℂ}
    (ha : 0 < a) (hr : 0 ≤ r_max) (hℓ : 1 ≤ ℓ) (hre : 0 < q.re)
    (hbound : ‖q‖ ^ 2 / q.re ≤ ((ℓ : ℝ) / ((ℓ : ℝ) + 1)) * (r_max / a) ^ (2 * ℓ + 1)) :
    a - r_max ≤ a * (1 - ((((ℓ : ℝ) + 1) / (ℓ : ℝ)) * (‖q‖ ^ 2 / q.re)) ^ ((1 : ℝ) / (2 * (ℓ : ℝ) + 1))) := by
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) + 1 := by linarith
  have hexp_pos : (0 : ℝ) < 2 * (ℓ : ℝ) + 1 := by positivity
  have hratio_le : (((ℓ : ℝ) + 1) / (ℓ : ℝ)) * (‖q‖ ^ 2 / q.re) ≤ (r_max / a) ^ (2 * ℓ + 1) := by
    have hmul := mul_le_mul_of_nonneg_left hbound (div_nonneg (le_of_lt hℓ1_pos) (le_of_lt hℓ_pos))
    have hcancel : (((ℓ : ℝ) + 1) / (ℓ : ℝ)) * (((ℓ : ℝ) / ((ℓ : ℝ) + 1)) * (r_max / a) ^ (2 * ℓ + 1)) =
        (r_max / a) ^ (2 * ℓ + 1) := by
      field_simp [ne_of_gt hℓ_pos, ne_of_gt hℓ1_pos]
    linarith
  have hnn_lhs : 0 ≤ (((ℓ : ℝ) + 1) / (ℓ : ℝ)) * (‖q‖ ^ 2 / q.re) := by positivity
  have hrpow : ((((ℓ : ℝ) + 1) / (ℓ : ℝ)) * (‖q‖ ^ 2 / q.re)) ^ ((1 : ℝ) / (2 * (ℓ : ℝ) + 1)) ≤
      r_max / a := by
    have h1 := Real.rpow_le_rpow hnn_lhs hratio_le (div_nonneg zero_le_one (le_of_lt hexp_pos))
    have h2 : ((r_max / a) ^ (2 * ℓ + 1)) ^ ((1 : ℝ) / (2 * (ℓ : ℝ) + 1)) = r_max / a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hr (le_of_lt ha))]
      have hcast : ((2 * ℓ + 1 : ℕ) : ℝ) * (1 / (2 * (ℓ : ℝ) + 1)) = 1 := by
        push_cast; field_simp [ne_of_gt hexp_pos]
      rw [hcast, Real.rpow_one]
    linarith
  have hrmax_ge : a * ((((ℓ : ℝ) + 1) / (ℓ : ℝ)) * (‖q‖ ^ 2 / q.re)) ^ ((1 : ℝ) / (2 * (ℓ : ℝ) + 1)) ≤
      r_max := by
    have := mul_le_mul_of_nonneg_left hrpow (le_of_lt ha)
    rwa [mul_div_cancel₀ _ (ne_of_gt ha)] at this
  linarith

/-- **Introduction Law (`eq:intro_law`) & Europa Phase-Free Burial-Depth Ceiling:**
For dipole response `Q₁₀ = (1/2) A e^{i φ}` (`0 < A < 1`, `φ ∈ (0, π/2)`) with `r_max ≤ a`
and `|Q₁₀|² / Re(Q₁₀) ≤ (1/2) (r_max / a)³`:
1. `A ≤ cos φ`,
2. `a - r_max ≤ a * (1 - (A / cos φ)^(1/3)) ≤ a * (1 - A^(1/3))`. -/
theorem theorem2a_dipole_phase_free_ceiling {a r_max A φ : ℝ}
    (ha : 0 < a) (hr0 : 0 ≤ r_max) (hra : r_max ≤ a)
    (hA0 : 0 < A) (hA1 : A < 1) (hφ0 : 0 < φ) (hφ2 : φ < π / 2)
    (hbound : (A / 2) ^ 2 / ((A / 2) * Real.cos φ) ≤ (1 / 2 : ℝ) * (r_max / a) ^ 3) :
    A ≤ Real.cos φ ∧
    a - r_max ≤ a * (1 - (A / Real.cos φ) ^ ((1 : ℝ) / 3)) ∧
    a * (1 - (A / Real.cos φ) ^ ((1 : ℝ) / 3)) ≤ a * (1 - A ^ ((1 : ℝ) / 3)) := by
  have _ := hA1
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have hcos_le1 : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have hsimp : (A / 2) ^ 2 / ((A / 2) * Real.cos φ) = (1 / 2 : ℝ) * (A / Real.cos φ) := by
    field_simp [ne_of_gt hA0, ne_of_gt hcos_pos]
  rw [hsimp] at hbound
  have hratio : A / Real.cos φ ≤ (r_max / a) ^ 3 := by linarith
  have hcube_le1 : (r_max / a) ^ 3 ≤ 1 := by
    have hle1 : r_max / a ≤ 1 := (div_le_one ha).mpr hra
    have hnn : 0 ≤ r_max / a := div_nonneg hr0 (le_of_lt ha)
    exact pow_le_one₀ hnn hle1
  have hA_le_cos : A ≤ Real.cos φ := by
    have : A / Real.cos φ ≤ 1 := le_trans hratio hcube_le1
    rwa [div_le_one hcos_pos] at this
  have h13 : (A / Real.cos φ) ^ ((1 : ℝ) / 3) ≤ r_max / a := by
    have h1 := Real.rpow_le_rpow (div_nonneg (le_of_lt hA0) (le_of_lt hcos_pos)) hratio
      (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
    have h2 : ((r_max / a) ^ 3) ^ ((1 : ℝ) / 3) = r_max / a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hr0 (le_of_lt ha))]
      norm_num
    linarith
  have hA_le_div : A ≤ A / Real.cos φ := by
    rw [le_div_iff₀ hcos_pos]; nlinarith
  have h13_mono : A ^ ((1 : ℝ) / 3) ≤ (A / Real.cos φ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (le_of_lt hA0) hA_le_div (by norm_num)
  refine ⟨hA_le_cos, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left h13 (le_of_lt ha)
    rw [mul_div_cancel₀ _ (ne_of_gt ha)] at this
    linarith
  · nlinarith

/-- **Theorem 2(a) — Strict Block-Schur Elimination Identity (`eq:thm2_strict_schur`):**
For a strictly positive-definite block matrix `G = fromBlocks G₁₁ G₁₂ G₁₂ᴴ G₂₂ ≻ 0` and
partitioned vector `q = Sum.elim q₁ q₂`, setting `S = G₂₂ - G₁₂ᴴ G₁₁⁻¹ G₁₂` and
`r = q₂ - G₁₂ᴴ G₁₁⁻¹ q₁`, we have `G₁₁ ≻ 0`, `S ≻ 0`, and
`qᴴ G⁻¹ q = q₁ᴴ G₁₁⁻¹ q₁ + rᴴ S⁻¹ r`. -/
theorem theorem2a_strict_block_schur {p q_idx : Type*}
    [Fintype p] [DecidableEq p] [Fintype q_idx] [DecidableEq q_idx]
    {G11 : Matrix p p ℂ} {G12 : Matrix p q_idx ℂ} {G22 : Matrix q_idx q_idx ℂ}
    (hG : (fromBlocks G11 G12 G12ᴴ G22).PosDef)
    (q1 : p → ℂ) (q2 : q_idx → ℂ) :
    let S : Matrix q_idx q_idx ℂ := G22 - G12ᴴ * G11⁻¹ * G12
    let r : q_idx → ℂ := q2 - G12ᴴ.mulVec (G11⁻¹.mulVec q1)
    G11.PosDef ∧ S.PosDef ∧
    star (Sum.elim q1 q2) ⬝ᵥ (fromBlocks G11 G12 G12ᴴ G22)⁻¹.mulVec (Sum.elim q1 q2) =
      star q1 ⬝ᵥ G11⁻¹.mulVec q1 + star r ⬝ᵥ S⁻¹.mulVec r := by
  intro S r
  have hG11 : G11.PosDef := by
    have hsub := hG.submatrix (e := Sum.inl) Sum.inl_injective
    convert hsub using 1; ext i j; simp
  have hG11_det : IsUnit G11.det := (Matrix.isUnit_iff_isUnit_det G11).mp hG11.isUnit
  have hG11_inv : G11 * G11⁻¹ = 1 := Matrix.mul_nonsing_inv _ hG11_det
  have hG11_inv' : G11⁻¹ * G11 = 1 := Matrix.nonsing_inv_mul _ hG11_det
  have hG11_inv_herm : (G11⁻¹).IsHermitian := hG11.inv.1
  -- U = fromBlocks 1 (-G11⁻¹ * G12) 0 1 diagonalizes G: Uᴴ G U = fromBlocks G11 0 0 S
  let U : Matrix (p ⊕ q_idx) (p ⊕ q_idx) ℂ := fromBlocks 1 (-(G11⁻¹ * G12)) 0 1
  have hU_det : IsUnit U.det := by
    simp [U]
  have hdiag : Uᴴ * fromBlocks G11 G12 G12ᴴ G22 * U = fromBlocks G11 0 0 S := by
    simp only [U, S, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
      conjTranspose_neg, conjTranspose_mul, hG11_inv_herm.eq, fromBlocks_multiply,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, hG11_inv',
      neg_add_cancel, sub_eq_add_neg]
    congr 1
    · rw [← Matrix.mul_assoc, hG11_inv, Matrix.one_mul, neg_add_cancel]
    · simp [add_comm]
  have hS_pd : S.PosDef := by
    have hUinj : Function.Injective U.mulVec := by
      intro x y hxy
      have := congr_arg U⁻¹.mulVec hxy
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU_det] using this
    have hblock_pd : (fromBlocks G11 0 0 S).PosDef := by
      rw [← hdiag]; exact hG.conjTranspose_mul_mul_same hUinj
    have hsub := hblock_pd.submatrix (e := Sum.inr) Sum.inr_injective
    convert hsub using 1; ext i j; simp
  refine ⟨hG11, hS_pd, ?_⟩
  -- G⁻¹ = U * fromBlocks G11⁻¹ 0 0 S⁻¹ * Uᴴ
  have hGinv : (fromBlocks G11 G12 G12ᴴ G22)⁻¹ = U * fromBlocks G11⁻¹ 0 0 S⁻¹ * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    have h1 : fromBlocks G11 G12 G12ᴴ G22 * U = (Uᴴ)⁻¹ * fromBlocks G11 0 0 S := by
      have hUh_det : IsUnit Uᴴ.det := by
        rw [Matrix.det_conjTranspose]; exact hU_det.map (starRingEnd ℂ)
      rw [← hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hUh_det, Matrix.one_mul]
    calc fromBlocks G11 G12 G12ᴴ G22 * (U * fromBlocks G11⁻¹ 0 0 S⁻¹ * Uᴴ)
        = (fromBlocks G11 G12 G12ᴴ G22 * U) * fromBlocks G11⁻¹ 0 0 S⁻¹ * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (Uᴴ)⁻¹ * (fromBlocks G11 0 0 S * fromBlocks G11⁻¹ 0 0 S⁻¹) * Uᴴ := by
          rw [h1]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ)⁻¹ * 1 * Uᴴ := by
          congr 2
          simp [fromBlocks_multiply, hG11_inv,
            Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S).mp hS_pd.isUnit),
            fromBlocks_one]
      _ = 1 := by
          rw [Matrix.mul_one]
          have hUh_det : IsUnit Uᴴ.det := by
            rw [Matrix.det_conjTranspose]; exact hU_det.map (starRingEnd ℂ)
          exact Matrix.nonsing_inv_mul _ hUh_det
  rw [hGinv]
  have hUh_q : Uᴴ.mulVec (Sum.elim q1 q2) = Sum.elim q1 r := by
    ext (i | j)
    · simp [U, fromBlocks_conjTranspose, fromBlocks_mulVec]
    · simp [U, r, fromBlocks_conjTranspose, fromBlocks_mulVec, conjTranspose_mul,
        hG11_inv_herm.eq, Matrix.mulVec_mulVec, Matrix.neg_mulVec, sub_eq_add_neg, add_comm]
  calc star (Sum.elim q1 q2) ⬝ᵥ (U * fromBlocks G11⁻¹ 0 0 S⁻¹ * Uᴴ).mulVec (Sum.elim q1 q2)
      = star (Sum.elim q1 q2) ⬝ᵥ
          U.mulVec ((fromBlocks G11⁻¹ 0 0 S⁻¹).mulVec (Uᴴ.mulVec (Sum.elim q1 q2))) := by
        simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    _ = (star (Sum.elim q1 q2) ᵥ* U) ⬝ᵥ
          (fromBlocks G11⁻¹ 0 0 S⁻¹).mulVec (Uᴴ.mulVec (Sum.elim q1 q2)) := by
        rw [dotProduct_mulVec]
    _ = star (Uᴴ.mulVec (Sum.elim q1 q2)) ⬝ᵥ
          (fromBlocks G11⁻¹ 0 0 S⁻¹).mulVec (Uᴴ.mulVec (Sum.elim q1 q2)) := by
        congr 1
        ext i
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, conjTranspose_apply, mul_comm]
    _ = star (Sum.elim q1 r) ⬝ᵥ (fromBlocks G11⁻¹ 0 0 S⁻¹).mulVec (Sum.elim q1 r) := by
        rw [hUh_q]
    _ = star q1 ⬝ᵥ G11⁻¹.mulVec q1 + star r ⬝ᵥ S⁻¹.mulVec r := by
        simp [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]

end Theorem2a

/-! ## Theorem 2(b): Global Tangential-Conductance Floor and Zonal Dipole Chain -/

section Theorem2b

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem 2(b) — Augmented `L₁` Block PSD & Moore–Penrose Floor (`eq:thm2_L1`):**
For any finite spherical spectral measure `(τ, M)` (`τ_k > 0`, `M_k ⪰ 0`) and `N` positive
frequencies `ω_1, ..., ω_N > 0`:
1. `fromBlocks L₁ fᴴ f H ⪰ 0`,
2. `fᴴ * (1 - H * H⁺) = 0`, and
3. `L₁ ⪰ fᴴ * H⁺ * f`. -/
theorem theorem2b_L1_block_and_pinv {K : Type*} [Fintype K] {N : ℕ}
    (τ : K → ℝ) (hτ : ∀ k, 0 < τ k)
    (M : K → Matrix ι ι ℝ) (hM : ∀ k, (M k).PosSemidef)
    (ω : Fin N → ℝ) (hω : ∀ j, 0 < ω j) :
    let F : Fin N → Matrix ι ι ℂ := fun j α β =>
      ∑ k : K, ((τ k : ℂ) / (1 + Complex.I * (ω j : ℂ) * (τ k : ℂ))) * (M k α β : ℂ)
    let L1 : Matrix ι ι ℝ := ∑ k : K, τ k • M k
    let f : Matrix (Fin N × ι) ι ℂ := fStack F
    let H : Matrix (Fin N × ι) (Fin N × ι) ℂ := HBlock F ω
    (fromBlocks (ofRealMat L1) fᴴ f H).PosSemidef ∧
    fᴴ * (1 - H * hermPinv H) = 0 ∧
    LoewnerLE (fᴴ * hermPinv H * f) (ofRealMat L1) := by
  intro F L1 f H
  have hM_sym : ∀ k α β, M k β α = M k α β := fun k α β => by
    have := congr_fun (congr_fun (hM k).1 α) β; simpa [conjTranspose_apply] using this
  let ψ : K → Fin N → ℂ := fun k j => 1 / (1 + Complex.I * (ω j : ℂ) * (τ k : ℂ))
  have hblock_sum : fromBlocks (ofRealMat L1) fᴴ f H =
      ∑ k : K, fromBlocks (ofRealMat (τ k • M k))
        ((fun (p : Fin N × ι) (β : ι) => ψ k p.1 * ((τ k • M k) p.2 β : ℂ)) : Matrix (Fin N × ι) ι ℂ)ᴴ
        (fun (p : Fin N × ι) (β : ι) => ψ k p.1 * ((τ k • M k) p.2 β : ℂ))
        (fun (p r : Fin N × ι) => ψ k p.1 * star (ψ k r.1) * ((τ k • M k) p.2 r.2 : ℂ)) := by
    ext (α | ⟨j, α⟩) (β | ⟨l, β⟩)
    · rw [Matrix.sum_apply]
      change ((∑ k : K, τ k • M k) α β : ℂ) = ∑ k : K, ((τ k • M k) α β : ℂ)
      simp [Matrix.sum_apply]
    · rw [Matrix.sum_apply]
      change star (F l β α) = ∑ k : K, star (ψ k l * ((τ k • M k) β α : ℂ))
      simp only [F, ψ, star_sum, star_mul', Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_div₀, star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]
      ring
    · rw [Matrix.sum_apply]
      change F j α β = ∑ k : K, ψ k j * ((τ k • M k) α β : ℂ)
      simp only [F, ψ, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    · rw [Matrix.sum_apply]
      change ((ω j : ℂ) * F j α β + (ω l : ℂ) * star (F l β α)) / ((ω j + ω l : ℝ) : ℂ) =
        ∑ k : K, ψ k j * star (ψ k l) * ((τ k • M k) α β : ℂ)
      simp only [F, ψ, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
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
      rw [hfac, hid]; ring
  have haug : (fromBlocks (ofRealMat L1) fᴴ f H).PosSemidef := by
    rw [hblock_sum]
    exact Matrix.posSemidef_sum Finset.univ fun k _ =>
      posSemidef_augmented_gram (ψ k) ((hM k).smul (le_of_lt (hτ k)))
  have haug' : (fromBlocks (ofRealMat L1) fᴴ (fᴴ)ᴴ H).PosSemidef := by
    rwa [conjTranspose_conjTranspose]
  have halbert := posSemidef_fromBlocks_iff_hermPinv₂₂.mp haug'
  refine ⟨haug, halbert.2.1, ?_⟩
  simpa [LoewnerLE, conjTranspose_conjTranspose] using halbert.2.2

/-- **Theorem 2(b) — Zonal Dipole Conductance & Phase-Free Conductance Floor (`eq:thm2_zonal`):**
Given `Q₁₀(ω) = (1/2) A e^{i φ}` (`0 < A < 1`, `0 < φ < π/2`, `cos φ ≥ A`),
`a > 0, μ₀ > 0, ω > 0`, and `L₁,10 ≥ |F(ω)|² / Re(F(ω)) = |Q₁₀|² / (ω Im Q₁₀)` with
`(a³ / μ₀) L₁,10 ≤ (a⁴ / 6) S₁₀`:
`S₁₀ ≥ (6 / (μ₀ a)) (|Q₁₀|² / (ω Im Q₁₀)) = 3 A / (μ₀ a ω sin φ) ≥ 3 A / (μ₀ a ω √(1 - A²))`. -/
theorem theorem2b_zonal_dipole_conductance_floor {a μ0 ω A φ L1_10 S10 : ℝ}
    (ha : 0 < a) (hμ : 0 < μ0) (hω : 0 < ω)
    (hA0 : 0 < A) (hA1 : A < 1) (hφ0 : 0 < φ) (hφ2 : φ < π / 2)
    (hcos_ge : A ≤ Real.cos φ)
    (hL1_lower : (A / 2) ^ 2 / (ω * ((A / 2) * Real.sin φ)) ≤ L1_10)
    (hL1_upper : (a ^ 3 / μ0) * L1_10 ≤ (a ^ 4 / 6) * S10) :
    (6 / (μ0 * a)) * ((A / 2) ^ 2 / (ω * ((A / 2) * Real.sin φ))) ≤ S10 ∧
    (6 / (μ0 * a)) * ((A / 2) ^ 2 / (ω * ((A / 2) * Real.sin φ))) =
      3 * A / (μ0 * a * ω * Real.sin φ) ∧
    3 * A / (μ0 * a * ω * Real.sqrt (1 - A ^ 2)) ≤ 3 * A / (μ0 * a * ω * Real.sin φ) := by
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have h1 : (6 / (μ0 * a)) * L1_10 ≤ S10 := by
    have hmul := mul_le_mul_of_nonneg_left hL1_upper (by positivity : (0 : ℝ) ≤ 6 / a ^ 4)
    have hl : (6 / a ^ 4) * ((a ^ 3 / μ0) * L1_10) = (6 / (μ0 * a)) * L1_10 := by
      field_simp [ne_of_gt ha, ne_of_gt hμ]
    have hr : (6 / a ^ 4) * ((a ^ 4 / 6) * S10) = S10 := by
      field_simp [ne_of_gt ha]
    linarith
  have hstep1 : (6 / (μ0 * a)) * ((A / 2) ^ 2 / (ω * ((A / 2) * Real.sin φ))) ≤ S10 :=
    le_trans (mul_le_mul_of_nonneg_left hL1_lower (by positivity)) h1
  have hstep2 : (6 / (μ0 * a)) * ((A / 2) ^ 2 / (ω * ((A / 2) * Real.sin φ))) =
      3 * A / (μ0 * a * ω * Real.sin φ) := by
    field_simp [ne_of_gt ha, ne_of_gt hμ, ne_of_gt hω, ne_of_gt hA0, ne_of_gt hsin_pos]
    ring
  have hsin_le : Real.sin φ ≤ Real.sqrt (1 - A ^ 2) := by
    have hsq : Real.sin φ ^ 2 ≤ 1 - A ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq φ
      nlinarith
    rw [← Real.sqrt_sq (le_of_lt hsin_pos)]
    exact Real.sqrt_le_sqrt hsq
  have hstep3 : 3 * A / (μ0 * a * ω * Real.sqrt (1 - A ^ 2)) ≤
      3 * A / (μ0 * a * ω * Real.sin φ) := by
    have hsr_pos : 0 < Real.sqrt (1 - A ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hsin_le (by positivity))
  exact ⟨hstep1, hstep2, hstep3⟩

end Theorem2b

/-! ## Theorem 2(c): Periodic MT Matrix Depth Ceiling and Conductance Floor -/

section Theorem2c

/-- **Theorem 2(c) — Periodic MT Multi-Frequency Depth Ceiling (`eq:thm2_mt_depth`):**
Whenever `K⁽¹⁾ ≻ 0` and `K⁽¹⁾ ⪰ (1 ⊗ I₂) A₀ (1 ⊗ I₂)ᴴ` with `A₀ ⪰ h₀ I₂` (`A₀ ≻ 0` or `h₀ ≥ 0`),
the block matrix `[[ (1ᵀ (K⁽¹⁾)⁻¹ 1)⁻¹, I₂ ], [ I₂, A₀⁻¹ ]]` yields
`A₀ ⪯ (onesBlockᴴ * (K⁽¹⁾)⁻¹ * onesBlock)⁻¹` (equivalently `onesBlockᴴ * (K⁽¹⁾)⁻¹ * onesBlock ⪯ A₀⁻¹`
when `A₀ ≻ 0`, and unconditionally `A₀ ⪯ (onesBlockᴴ * (K⁽¹⁾)⁻¹ * onesBlock)⁻¹` via Schur complement
when `onesBlockᴴ * (K⁽¹⁾)⁻¹ * onesBlock ≻ 0`). -/
theorem theorem2c_mt_depth_bound {N : ℕ} (hN : 0 < N)
    {A0 : Matrix (Fin 2) (Fin 2) ℝ} (hA0 : A0.PosSemidef)
    {K1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ} (hK1 : K1.PosDef)
    (hK1_ge : LoewnerLE (onesBlock * ofRealMat A0 * (onesBlock (N := N))ᴴ) K1) :
    let S : Matrix (Fin 2) (Fin 2) ℂ := (onesBlock (N := N))ᴴ * K1⁻¹ * onesBlock
    S.PosDef ∧ LoewnerLE (ofRealMat A0) S⁻¹ := by
  intro S
  -- First prove S = 1ᴴ K1⁻¹ 1 is strictly PosDef (since N > 0, onesBlock has injective mulVec)
  have hinj : Function.Injective (onesBlock (N := N)).mulVec := by
    intro x y hxy
    let j0 : Fin N := ⟨0, hN⟩
    ext a
    have h := congr_fun hxy (j0, a)
    simpa [Matrix.mulVec, dotProduct, onesBlock] using h
  have hS_pd : S.PosDef := hK1.inv.conjTranspose_mul_mul_same hinj
  refine ⟨hS_pd, ?_⟩
  -- Form block matrix M = fromBlocks K1 (onesBlock * A0) (A0 * onesBlockᴴ) A0
  -- Wait: use M = fromBlocks S⁻¹ 1 1 A0? Even simpler:
  -- Show (S⁻¹ - A0) ⪰ 0 via block PSD [[K1, onesBlock * A0], [A0 * onesBlockᴴ, A0]]?
  -- Better: since A0 ⪰ 0, factor A0 = Bᴴ B where B = hermSqrt (ofRealMat A0)!
  -- Then K1 ⪰ onesBlock * Bᴴ * B * onesBlockᴴ
  -- ⇔ [[1, B * onesBlockᴴ], [onesBlock * Bᴴ, K1]] ⪰ 0 (by Albert's (1,1) pivot on I₂!)
  -- ⇔ 1 - B * onesBlockᴴ * K1⁻¹ * onesBlock * Bᴴ = 1 - B * S * Bᴴ ⪰ 0 (by Albert's (2,2) pivot on K1!)
  -- ⇔ [[S⁻¹, Bᴴ], [B, 1]] ⪰ 0 ⇒ S⁻¹ - Bᴴ * 1 * B = S⁻¹ - A0 ⪰ 0!
  have hA0C : (ofRealMat A0).PosSemidef := posSemidef_ofRealMat hA0
  set B : Matrix (Fin 2) (Fin 2) ℂ := hermSqrt (ofRealMat A0)
  have hB_herm : B.IsHermitian := isHermitian_hermSqrt (ofRealMat A0)
  have hB_sq : B * B = ofRealMat A0 := hermSqrt_mul_self hA0C
  have hB_sq' : Bᴴ * B = ofRealMat A0 := by rw [hB_herm.eq, hB_sq]
  have h1inv : (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  have hM1 : (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) (B * (onesBlock (N := N))ᴴ)
      (B * (onesBlock (N := N))ᴴ)ᴴ K1).PosSemidef := by
    rw [posSemidef_fromBlocks_iff_hermPinv₁₁]
    refine ⟨Matrix.PosSemidef.one, ?_, ?_⟩
    · rw [hermPinv_eq_inv_of_posDef Matrix.PosDef.one, h1inv, Matrix.mul_one, sub_self,
        Matrix.zero_mul]
    · rw [hermPinv_eq_inv_of_posDef Matrix.PosDef.one, h1inv, Matrix.mul_one]
      have hct : (B * (onesBlock (N := N))ᴴ)ᴴ = onesBlock * Bᴴ := by
        simp [Matrix.conjTranspose_mul]
      rw [hct, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ B, hB_sq']
      simpa [LoewnerLE, Matrix.mul_assoc] using hK1_ge
  have hM2 : (1 - B * S * Bᴴ).PosSemidef := by
    have h22 := (posSemidef_fromBlocks_iff_hermPinv₂₂.mp hM1).2.2
    have hct : (B * (onesBlock (N := N))ᴴ)ᴴ = onesBlock * Bᴴ := by
      simp [Matrix.conjTranspose_mul]
    rw [hermPinv_eq_inv_of_posDef hK1, hct] at h22
    simpa [S, Matrix.mul_assoc] using h22
  have hM3 : (fromBlocks S⁻¹ Bᴴ (Bᴴ)ᴴ (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
    have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_pd.isUnit
    have hSinv_det : IsUnit S⁻¹.det := (Matrix.isUnit_iff_isUnit_det S⁻¹).mp hS_pd.inv.isUnit
    rw [posSemidef_fromBlocks_iff_hermPinv₁₁]
    refine ⟨hS_pd.inv.posSemidef, ?_, ?_⟩
    · rw [hermPinv_eq_inv_of_posDef hS_pd.inv, Matrix.mul_nonsing_inv _ hSinv_det,
        sub_self, Matrix.zero_mul]
    · rw [hermPinv_eq_inv_of_posDef hS_pd.inv, inv_inv_of_isUnit_det hSdet,
        conjTranspose_conjTranspose]
      simpa [Matrix.mul_assoc] using hM2
  have h3_22 := (posSemidef_fromBlocks_iff_hermPinv₂₂.mp hM3).2.2
  rw [hermPinv_eq_inv_of_posDef Matrix.PosDef.one, h1inv, Matrix.mul_one,
    conjTranspose_conjTranspose, hB_sq'] at h3_22
  exact h3_22

/-- **Theorem 2(c) — Periodic MT Regime (II) DC Conductance Floor (`eq:thm2_mt_cond`):**
Given `S_eff^DC ≻ 0`, `M₀ = (μ₀ R S_eff^DC Rᵀ)⁻¹`, `μ₀ > 0`, and `K⁽⁰⁾ ⪰ e₀ M₀ e₀ᴴ`
(proved in Theorem 1(a)), we have
`S_eff^DC ⪰ μ₀⁻¹ Rᵀ (e₀ᴴ (K⁽⁰⁾)⁺ e₀) R` (for `K⁽⁰⁾ ≻ 0`, `(K⁽⁰⁾)⁺ = (K⁽⁰⁾)⁻¹`). -/
theorem theorem2c_mt_conductance_floor {N : ℕ} {μ0 : ℝ} (hμ : 0 < μ0)
    {Seff : Matrix (Fin 2) (Fin 2) ℝ} (hSeff : Seff.PosDef)
    {K0 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ} (hK0 : K0.PosDef)
    (ω : Fin N → ℝ)
    (hK0_ge : LoewnerLE
      (e0Stack ω * ofRealMat ((μ0 • (rot90 * Seff * rot90ᵀ))⁻¹) * (e0Stack ω)ᴴ) K0) :
    LoewnerLE
      (((μ0⁻¹ : ℝ) : ℂ) • (rot90Cᵀ * ((e0Stack ω)ᴴ * K0⁻¹ * e0Stack ω) * rot90C))
      (ofRealMat Seff) := by
  -- Set M₀ = (μ₀ R S_eff Rᵀ)⁻¹ ≻ 0.
  -- From K₀ ⪰ e₀ M₀ e₀ᴴ, form [[M₀⁻¹, e₀ᴴ], [e₀, K₀]] ⪰ 0 (pivot on M₀⁻¹ ⇒ K₀ - e₀ M₀ e₀ᴴ ⪰ 0),
  -- then pivot on K₀ ≻ 0 ⇒ M₀⁻¹ - e₀ᴴ K₀⁻¹ e₀ ⪰ 0, i.e. μ₀ R S_eff Rᵀ ⪰ e₀ᴴ K₀⁻¹ e₀!
  -- Multiply by μ₀⁻¹ and conjugate by Rᵀ (·) R to get S_eff ⪰ μ₀⁻¹ Rᵀ (e₀ᴴ K₀⁻¹ e₀) R!
  have hR_inj : Function.Injective rot90ᵀ.mulVec := by
    intro x y hxy
    have := congr_arg rot90.mulVec hxy
    simpa [Matrix.mulVec_mulVec, rot90_mul_transpose_self] using this
  have hRSR_pd : (μ0 • (rot90 * Seff * rot90ᵀ)).PosDef := by
    have h1 : (rot90 * Seff * rot90ᵀ).PosDef := by
      have := hSeff.conjTranspose_mul_mul_same hR_inj
      simpa [Matrix.mul_assoc] using this
    exact h1.smul hμ
  set M0 : Matrix (Fin 2) (Fin 2) ℝ := (μ0 • (rot90 * Seff * rot90ᵀ))⁻¹
  have hM0_pd : M0.PosDef := hRSR_pd.inv
  have hM0C_pd : (ofRealMat M0).PosDef := by
    have hpsd' : (ofRealMat M0).PosSemidef := posSemidef_ofRealMat hM0_pd.posSemidef
    rw [Matrix.PosSemidef.posDef_iff_det_ne_zero hpsd']
    have hdet : (ofRealMat M0).det = (M0.det : ℂ) := by
      change (M0.map (algebraMap ℝ ℂ)).det = algebraMap ℝ ℂ M0.det
      exact (RingHom.map_det (algebraMap ℝ ℂ) M0).symm
    rw [hdet]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hM0_pd.det_pos)
  have hM0inv : (ofRealMat M0)⁻¹ = ofRealMat (μ0 • (rot90 * Seff * rot90ᵀ)) := by
    refine Matrix.inv_eq_right_inv ?_
    have hprod : ofRealMat M0 * ofRealMat (μ0 • (rot90 * Seff * rot90ᵀ)) =
        ofRealMat (M0 * (μ0 • (rot90 * Seff * rot90ᵀ))) := by
      ext i j; simp [ofRealMat, Matrix.mul_apply]
    have hRSR_det : IsUnit (μ0 • (rot90 * Seff * rot90ᵀ)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hRSR_pd.isUnit
    rw [hprod, Matrix.nonsing_inv_mul _ hRSR_det]
    ext i j; by_cases hij : i = j <;> simp [ofRealMat, Matrix.one_apply, hij]
  have hblock : (fromBlocks (ofRealMat M0)⁻¹ (e0Stack ω)ᴴ ((e0Stack ω)ᴴ)ᴴ K0).PosSemidef := by
    have hM0C_det : IsUnit (ofRealMat M0).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hM0C_pd.isUnit
    have hM0Cinv_det : IsUnit (ofRealMat M0)⁻¹.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hM0C_pd.inv.isUnit
    rw [posSemidef_fromBlocks_iff_hermPinv₁₁]
    refine ⟨hM0C_pd.inv.posSemidef, ?_, ?_⟩
    · rw [hermPinv_eq_inv_of_posDef hM0C_pd.inv,
        Matrix.mul_nonsing_inv _ hM0Cinv_det, sub_self, Matrix.zero_mul]
    · rw [hermPinv_eq_inv_of_posDef hM0C_pd.inv, inv_inv_of_isUnit_det hM0C_det,
        conjTranspose_conjTranspose]
      exact hK0_ge
  have h22 := (posSemidef_fromBlocks_iff_hermPinv₂₂.mp hblock).2.2
  rw [hermPinv_eq_inv_of_posDef hK0, hM0inv, conjTranspose_conjTranspose] at h22
  -- Now h22 : (ofRealMat (μ0 • (rot90 * Seff * rot90ᵀ)) - e0ᴴ * K0⁻¹ * e0).PosSemidef
  have hstep1 : LoewnerLE ((e0Stack ω)ᴴ * K0⁻¹ * e0Stack ω)
      (((μ0 : ℝ) : ℂ) • (rot90C * ofRealMat Seff * rot90Cᵀ)) := by
    have heq : ofRealMat (μ0 • (rot90 * Seff * rot90ᵀ)) =
        ((μ0 : ℝ) : ℂ) • (rot90C * ofRealMat Seff * rot90Cᵀ) := by
      have hmul : ∀ (A B : Matrix (Fin 2) (Fin 2) ℝ),
          ofRealMat (A * B) = ofRealMat A * ofRealMat B := fun A B => by
        ext i j; simp [ofRealMat, Matrix.mul_apply]
      have hR : ofRealMat rot90 = rot90C := by ext i j; rfl
      have hRT : ofRealMat rot90ᵀ = rot90Cᵀ := by ext i j; rfl
      ext i j
      calc ofRealMat (μ0 • (rot90 * Seff * rot90ᵀ)) i j
          = ((μ0 : ℝ) : ℂ) * ofRealMat (rot90 * Seff * rot90ᵀ) i j := by
            simp [ofRealMat, Matrix.smul_apply]
        _ = ((μ0 : ℝ) : ℂ) * (rot90C * ofRealMat Seff * rot90Cᵀ) i j := by
            rw [hmul, hmul, hR, hRT]
        _ = (((μ0 : ℝ) : ℂ) • (rot90C * ofRealMat Seff * rot90Cᵀ)) i j := rfl
    rwa [← heq]
  have hconj := loewnerLE_conjTranspose_mul_mul_same hstep1 rot90C
  have hrot_conj : rot90Cᴴ = rot90Cᵀ := by
    ext i j; simp [rot90C, rot90, conjTranspose_apply]
  rw [hrot_conj] at hconj
  have hsmul : LoewnerLE
      (((μ0⁻¹ : ℝ) : ℂ) • (rot90Cᵀ * ((e0Stack ω)ᴴ * K0⁻¹ * e0Stack ω) * rot90C))
      (((μ0⁻¹ : ℝ) : ℂ) • (rot90Cᵀ * (((μ0 : ℝ) : ℂ) • (rot90C * ofRealMat Seff * rot90Cᵀ)) * rot90C)) := by
    unfold LoewnerLE at *
    rw [← smul_sub]
    have hnn : (0 : ℝ) ≤ μ0⁻¹ := inv_nonneg.mpr (le_of_lt hμ)
    have hreal : (((μ0⁻¹ : ℝ) : ℂ) •
        (rot90Cᵀ * (((μ0 : ℝ) : ℂ) • (rot90C * ofRealMat Seff * rot90Cᵀ)) * rot90C -
          rot90Cᵀ * ((e0Stack ω)ᴴ * K0⁻¹ * e0Stack ω) * rot90C)) =
        (μ0⁻¹ : ℝ) •
        (rot90Cᵀ * (((μ0 : ℝ) : ℂ) • (rot90C * ofRealMat Seff * rot90Cᵀ)) * rot90C -
          rot90Cᵀ * ((e0Stack ω)ᴴ * K0⁻¹ * e0Stack ω) * rot90C) := by
      ext i j; simp [Complex.real_smul]
    rw [hreal]
    exact hconj.smul hnn
  have hrhs_eq : (((μ0⁻¹ : ℝ) : ℂ) •
      (rot90Cᵀ * (((μ0 : ℝ) : ℂ) • (rot90C * ofRealMat Seff * rot90Cᵀ)) * rot90C)) =
      ofRealMat Seff := by
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (ne_of_gt hμ), Complex.ofReal_one, one_smul]
    calc rot90Cᵀ * (rot90C * ofRealMat Seff * rot90Cᵀ) * rot90C
        = (rot90Cᵀ * rot90C) * ofRealMat Seff * (rot90Cᵀ * rot90C) := by
          simp only [Matrix.mul_assoc]
      _ = ofRealMat Seff := by rw [rot90C_transpose_mul_self, Matrix.one_mul, Matrix.mul_one]
  rwa [hrhs_eq] at hsmul

end Theorem2c

end PlanetaryInduction
