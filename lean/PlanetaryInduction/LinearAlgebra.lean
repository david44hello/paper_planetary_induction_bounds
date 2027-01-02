-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PlanetaryInduction.Defs

/-!
# Linear Algebra Core: Spectral Moore–Penrose Pseudoinverse, Albert's Generalized Schur Complement,
Strict Block-Schur Elimination, and Loewner Inversion Monotonicity

Self-contained proofs on Mathlib v4.37.1.
-/

public section

namespace PlanetaryInduction

open Matrix Complex
open scoped ComplexOrder

/-! ## 1. Loewner Order Basic Properties -/

theorem loewnerLE_refl {n R : Type*} [Fintype n] [CommRing R] [PartialOrder R] [StarRing R]
    (A : Matrix n n R) : LoewnerLE A A := by
  simp [LoewnerLE, PosSemidef.zero]

theorem loewnerLE_trans {n R : Type*} [Fintype n] [CommRing R] [PartialOrder R] [StarRing R]
    [IsOrderedAddMonoid R] {A B C : Matrix n n R}
    (h1 : LoewnerLE A B) (h2 : LoewnerLE B C) : LoewnerLE A C := by
  unfold LoewnerLE at *
  have h : C - A = (C - B) + (B - A) := by abel
  rw [h]
  exact h2.add h1

theorem loewnerLE_iff_posSemidef_sub {n R : Type*} [Fintype n] [CommRing R] [PartialOrder R]
    [StarRing R] (A B : Matrix n n R) : LoewnerLE A B ↔ (B - A).PosSemidef :=
  Iff.rfl

theorem loewnerLE_conjTranspose_mul_mul_same {n m R : Type*} [Fintype n] [Fintype m]
    [CommRing R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    {A B : Matrix n n R} (h : LoewnerLE A B) (C : Matrix n m R) :
    LoewnerLE (Cᴴ * A * C) (Cᴴ * B * C) := by
  unfold LoewnerLE at *
  have heq : Cᴴ * B * C - Cᴴ * A * C = Cᴴ * (B - A) * C := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [heq]
  exact h.conjTranspose_mul_mul_same C

theorem loewnerLE_smul {n : Type*} [Fintype n] {c : ℝ} (hc : 0 ≤ c)
    {A B : Matrix n n ℝ} (h : LoewnerLE A B) : LoewnerLE (c • A) (c • B) := by
  unfold LoewnerLE at *
  rw [← smul_sub]
  exact h.smul hc

theorem loewnerLE_add {n R : Type*} [Fintype n] [CommRing R] [PartialOrder R] [StarRing R]
    [IsOrderedAddMonoid R] {A₁ B₁ A₂ B₂ : Matrix n n R}
    (h1 : LoewnerLE A₁ B₁) (h2 : LoewnerLE A₂ B₂) : LoewnerLE (A₁ + A₂) (B₁ + B₂) := by
  unfold LoewnerLE at *
  have heq : (B₁ + B₂) - (A₁ + A₂) = (B₁ - A₁) + (B₂ - A₂) := by abel
  rw [heq]
  exact h1.add h2

theorem loewnerLE_diag_le {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (h : LoewnerLE A B) (i : n) : A i i ≤ B i i := by
  have hd := h.diag_nonneg (i := i)
  have hsub : (B - A) i i = B i i - A i i := rfl
  linarith

theorem loewnerLE_trace_le {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (h : LoewnerLE A B) : A.trace ≤ B.trace := by
  have ht := h.trace_nonneg
  rw [Matrix.trace_sub] at ht
  linarith

theorem posSemidef_fromBlocks_zero {n m 𝕜 : Type*} [Fintype n] [Fintype m] [RCLike 𝕜]
    {A : Matrix n n 𝕜} {D : Matrix m m 𝕜} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (fromBlocks A 0 0 D).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext (i | i) (j | j)
    · simpa [conjTranspose_apply] using congr_fun (congr_fun hA.1 i) j
    · simp [conjTranspose_apply]
    · simp [conjTranspose_apply]
    · simpa [conjTranspose_apply] using congr_fun (congr_fun hD.1 i) j
  · intro x
    have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | j) <;> rfl
    rw [hx]
    have hsum : star (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)) ⬝ᵥ
        (fromBlocks A 0 0 D).mulVec (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)) =
        star (x ∘ Sum.inl) ⬝ᵥ A.mulVec (x ∘ Sum.inl) +
        star (x ∘ Sum.inr) ⬝ᵥ D.mulVec (x ∘ Sum.inr) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    rw [hsum]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

theorem posSemidef_ofRealMat {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    (ofRealMat M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hsym : ∀ i j, M j i = M i j := fun i j => by
    have hH := congr_fun (congr_fun hM.1 i) j
    simpa [conjTranspose_apply] using hH
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [conjTranspose_apply, ofRealMat, Complex.star_def, Complex.conj_ofReal, hsym j i]
  · intro x
    have hre : (star x ⬝ᵥ (ofRealMat M).mulVec x) =
        (((fun i => (x i).re) ⬝ᵥ M.mulVec (fun i => (x i).re) +
          (fun i => (x i).im) ⬝ᵥ M.mulVec (fun i => (x i).im) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [dotProduct, Matrix.mulVec, ofRealMat, Pi.star_apply, Complex.star_def,
          Complex.re_sum, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero, neg_mul, sub_neg_eq_add,
          Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
      · simp only [dotProduct, Matrix.mulVec, ofRealMat, Pi.star_apply, Complex.star_def,
          Complex.im_sum, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero, neg_mul, Finset.mul_sum]
        have hpair : ∑ i : n, ∑ j : n,
            ((x i).re * (M i j * (x j).im) + -((x i).im * (M i j * (x j).re))) =
            (∑ i : n, ∑ j : n, (x i).re * M i j * (x j).im) -
            (∑ i : n, ∑ j : n, (x i).im * M i j * (x j).re) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        have hswap : (∑ i : n, ∑ j : n, (x i).im * M i j * (x j).re) =
            ∑ i : n, ∑ j : n, (x i).re * M i j * (x j).im := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hsym j i]; ring
        linarith [hpair, hswap]
    rw [hre]
    have h1 := hM.dotProduct_mulVec_nonneg (fun i => (x i).re)
    have h2 := hM.dotProduct_mulVec_nonneg (fun i => (x i).im)
    simp only [star_trivial] at h1 h2
    exact RCLike.ofReal_nonneg.mpr (add_nonneg h1 h2)

theorem loewnerLE_ofRealMat {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (h : LoewnerLE A B) : LoewnerLE (ofRealMat A) (ofRealMat B) := by
  unfold LoewnerLE at *
  have hsub : ofRealMat B - ofRealMat A = ofRealMat (B - A) := by
    ext i j; simp [ofRealMat]
  rw [hsub]
  exact posSemidef_ofRealMat h

/-! ## 2. Spectral Hermitian Moore–Penrose Pseudoinverse and Albert's Theorem -/

section SpectralPinv

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

lemma isHermitian_hermPinv (A : Matrix n n 𝕜) : (hermPinv A).IsHermitian := by
  unfold hermPinv
  split_ifs with hA
  · set U : Matrix n n 𝕜 := ↑hA.eigenvectorUnitary
    set D : Matrix n n 𝕜 := diagonal (fun i => ((hA.eigenvalues i)⁻¹ : 𝕜))
    have hD : D.IsHermitian := by
      rw [Matrix.isHermitian_diagonal_iff]
      intro i
      change star (((hA.eigenvalues i : 𝕜))⁻¹) = ((hA.eigenvalues i : 𝕜))⁻¹
      rw [star_inv₀, RCLike.star_def, RCLike.conj_ofReal]
    change (U * D * Uᴴ)ᴴ = U * D * Uᴴ
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hD.eq]
  · exact Matrix.isHermitian_zero

lemma hermPinv_eq_of_isHermitian {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hermPinv A = (↑hA.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i => ((hA.eigenvalues i)⁻¹ : 𝕜)) *
      (star (↑hA.eigenvectorUnitary : Matrix n n 𝕜)) := by
  simp [hermPinv, hA]

private lemma unitary_star_mul_self {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    (star (↑hA.eigenvectorUnitary : Matrix n n 𝕜)) * (↑hA.eigenvectorUnitary : Matrix n n 𝕜) = 1 :=
  Unitary.coe_star_mul_self hA.eigenvectorUnitary

private lemma unitary_mul_star_self {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    (↑hA.eigenvectorUnitary : Matrix n n 𝕜) * (star (↑hA.eigenvectorUnitary : Matrix n n 𝕜)) = 1 :=
  Unitary.coe_mul_star_self hA.eigenvectorUnitary

lemma spectral_decomp_mul {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A = (↑hA.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i => (hA.eigenvalues i : 𝕜)) *
      (star (↑hA.eigenvectorUnitary : Matrix n n 𝕜)) := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

lemma mul_hermPinv_eq {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A * hermPinv A = (↑hA.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i => if hA.eigenvalues i = 0 then (0 : 𝕜) else 1) *
      (star (↑hA.eigenvectorUnitary : Matrix n n 𝕜)) := by
  rw [hermPinv_eq_of_isHermitian hA]
  set U : Matrix n n 𝕜 := ↑hA.eigenvectorUnitary
  have hUU : star U * U = 1 := unitary_star_mul_self hA
  have hspec : A = U * diagonal (fun i => (hA.eigenvalues i : 𝕜)) * star U :=
    spectral_decomp_mul hA
  calc A * (U * diagonal (fun i => ((hA.eigenvalues i)⁻¹ : 𝕜)) * star U)
      = (U * diagonal (fun i => (hA.eigenvalues i : 𝕜)) * star U) *
        (U * diagonal (fun i => ((hA.eigenvalues i)⁻¹ : 𝕜)) * star U) :=
          congr_arg (· * _) hspec
    _ = U * (diagonal (fun i => (hA.eigenvalues i : 𝕜)) * ((star U * U) *
          diagonal (fun i => ((hA.eigenvalues i)⁻¹ : 𝕜)))) * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => (hA.eigenvalues i : 𝕜) * ((hA.eigenvalues i)⁻¹ : 𝕜)) * star U := by
        rw [hUU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    _ = U * diagonal (fun i => if hA.eigenvalues i = 0 then (0 : 𝕜) else 1) * star U := by
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp only [diagonal_apply_eq]
          by_cases h0 : hA.eigenvalues i = 0
          · simp [h0]
          · simp only [h0, ↓reduceIte]
            exact_mod_cast mul_inv_cancel₀ h0
        · simp [diagonal_apply_ne _ hij]

lemma hermPinv_mul_eq {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hermPinv A * A = A * hermPinv A := by
  rw [mul_hermPinv_eq hA, hermPinv_eq_of_isHermitian hA]
  set U : Matrix n n 𝕜 := ↑hA.eigenvectorUnitary
  have hUU : star U * U = 1 := unitary_star_mul_self hA
  have hspec : A = U * diagonal (fun i => (hA.eigenvalues i : 𝕜)) * star U :=
    spectral_decomp_mul hA
  calc (U * diagonal (fun i => ((hA.eigenvalues i)⁻¹ : 𝕜)) * star U) * A
      = (U * diagonal (fun i => ((hA.eigenvalues i)⁻¹ : 𝕜)) * star U) *
        (U * diagonal (fun i => (hA.eigenvalues i : 𝕜)) * star U) :=
          congr_arg (_ * ·) hspec
    _ = U * (diagonal (fun i => ((hA.eigenvalues i)⁻¹ : 𝕜)) * ((star U * U) *
          diagonal (fun i => (hA.eigenvalues i : 𝕜)))) * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => ((hA.eigenvalues i)⁻¹ : 𝕜) * (hA.eigenvalues i : 𝕜)) * star U := by
        rw [hUU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    _ = U * diagonal (fun i => if hA.eigenvalues i = 0 then (0 : 𝕜) else 1) * star U := by
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp only [diagonal_apply_eq]
          by_cases h0 : hA.eigenvalues i = 0
          · simp [h0]
          · simp only [h0, ↓reduceIte]
            exact_mod_cast inv_mul_cancel₀ h0
        · simp [diagonal_apply_ne _ hij]

lemma mul_hermPinv_mul {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A * hermPinv A * A = A := by
  rw [mul_hermPinv_eq hA]
  set U : Matrix n n 𝕜 := ↑hA.eigenvectorUnitary
  have hUU : star U * U = 1 := unitary_star_mul_self hA
  have hspec : A = U * diagonal (fun i => (hA.eigenvalues i : 𝕜)) * star U :=
    spectral_decomp_mul hA
  calc (U * diagonal (fun i => if hA.eigenvalues i = 0 then (0 : 𝕜) else 1) * star U) * A
      = (U * diagonal (fun i => if hA.eigenvalues i = 0 then (0 : 𝕜) else 1) * star U) *
        (U * diagonal (fun i => (hA.eigenvalues i : 𝕜)) * star U) :=
          congr_arg (_ * ·) hspec
    _ = U * (diagonal (fun i => if hA.eigenvalues i = 0 then (0 : 𝕜) else 1) * ((star U * U) *
          diagonal (fun i => (hA.eigenvalues i : 𝕜)))) * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => (if hA.eigenvalues i = 0 then (0 : 𝕜) else 1) *
          (hA.eigenvalues i : 𝕜)) * star U := by
        rw [hUU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    _ = U * diagonal (fun i => (hA.eigenvalues i : 𝕜)) * star U := by
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp only [diagonal_apply_eq]
          by_cases h0 : hA.eigenvalues i = 0 <;> simp [h0]
        · simp [diagonal_apply_ne _ hij]
    _ = A := hspec.symm

lemma hermPinv_mul_hermPinv {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hermPinv A * A * hermPinv A = hermPinv A := by
  rw [hermPinv_mul_eq hA, mul_hermPinv_eq hA, hermPinv_eq_of_isHermitian hA]
  set U : Matrix n n 𝕜 := ↑hA.eigenvectorUnitary
  have hUU : star U * U = 1 := unitary_star_mul_self hA
  calc U * diagonal (fun i => if hA.eigenvalues i = 0 then (0 : 𝕜) else 1) * star U *
        (U * diagonal (fun i => ((hA.eigenvalues i)⁻¹ : 𝕜)) * star U)
      = U * (diagonal (fun i => if hA.eigenvalues i = 0 then (0 : 𝕜) else 1) * ((star U * U) *
          diagonal (fun i => ((hA.eigenvalues i)⁻¹ : 𝕜)))) * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => (if hA.eigenvalues i = 0 then (0 : 𝕜) else 1) *
          ((hA.eigenvalues i)⁻¹ : 𝕜)) * star U := by
        rw [hUU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    _ = U * diagonal (fun i => ((hA.eigenvalues i)⁻¹ : 𝕜)) * star U := by
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp only [diagonal_apply_eq]
          by_cases h0 : hA.eigenvalues i = 0 <;> simp [h0]
        · simp [diagonal_apply_ne _ hij]

lemma isHermitian_mul_hermPinv {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    (A * hermPinv A).IsHermitian := by
  change (A * hermPinv A)ᴴ = A * hermPinv A
  rw [Matrix.conjTranspose_mul, (isHermitian_hermPinv A).eq, hA.eq, hermPinv_mul_eq hA]

lemma hermPinv_eq_inv_of_posDef {A : Matrix n n 𝕜} (hA : A.PosDef) :
    hermPinv A = A⁻¹ := by
  have hmul : A * hermPinv A = 1 := by
    rw [mul_hermPinv_eq hA.1]
    have hne : ∀ i, hA.1.eigenvalues i ≠ 0 := fun i => ne_of_gt (hA.eigenvalues_pos i)
    simp only [hne, ↓reduceIte]
    rw [Matrix.diagonal_one, Matrix.mul_one, unitary_mul_star_self hA.1]
  exact (Matrix.inv_eq_right_inv hmul).symm

lemma posSemidef_hermPinv {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    (hermPinv A).PosSemidef := by
  rw [hermPinv_eq_of_isHermitian hA.1]
  have hD : (diagonal (fun i => ((hA.1.eigenvalues i)⁻¹ : 𝕜))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    have hnn : (0 : 𝕜) ≤ (((hA.1.eigenvalues i)⁻¹ : ℝ) : 𝕜) :=
      (RCLike.ofReal_nonneg (K := 𝕜)).mpr (inv_nonneg.mpr (hA.eigenvalues_nonneg i))
    simpa [map_inv₀] using hnn
  set U : Matrix n n 𝕜 := ↑hA.1.eigenvectorUnitary
  have hU := hD.mul_mul_conjTranspose_same U
  change (U * diagonal (fun i => ((hA.1.eigenvalues i)⁻¹ : 𝕜)) * Uᴴ).PosSemidef
  simpa [Matrix.mul_assoc] using hU

/-- **Albert's Generalized Schur Complement Theorem** (`(1,1)` pivot, OT-7):
`(fromBlocks A B Bᴴ D).PosSemidef` iff `A.PosSemidef`, `(1 - A * A⁺) * B = 0`, and
`(D - Bᴴ * A⁺ * B).PosSemidef`. -/
theorem posSemidef_fromBlocks_iff_hermPinv₁₁ {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} {D : Matrix m m 𝕜} :
    (fromBlocks A B Bᴴ D).PosSemidef ↔
      A.PosSemidef ∧ (1 - A * hermPinv A) * B = 0 ∧
        (D - Bᴴ * hermPinv A * B).PosSemidef := by
  constructor
  · intro h
    have hA : A.PosSemidef := by
      have hsub := h.submatrix Sum.inl
      convert hsub using 1
      ext i j; simp [fromBlocks]
    have hker : (1 - A * hermPinv A) * B = 0 := by
      set P : Matrix n n 𝕜 := 1 - A * hermPinv A
      have hP_herm : P.IsHermitian :=
        Matrix.isHermitian_one.sub (isHermitian_mul_hermPinv hA.1)
      have hAP : A * P = 0 := by
        dsimp [P]
        rw [← hermPinv_mul_eq hA.1, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
          mul_hermPinv_mul hA.1, sub_self]
      have hPB_zero : ∀ (v : n → 𝕜) (w : m → 𝕜), star v ⬝ᵥ (P * B).mulVec w = 0 := by
        intro v w
        by_contra hne
        set c : 𝕜 := star v ⬝ᵥ (P * B).mulVec w
        have hPvA : star (P.mulVec v) ⬝ᵥ A.mulVec (P.mulVec v) = 0 := by
          rw [Matrix.mulVec_mulVec, hAP, Matrix.zero_mulVec, dotProduct_zero]
        have hquad : ∀ α : 𝕜,
            0 ≤ RCLike.re (star (Sum.elim (α • P.mulVec v) w) ⬝ᵥ
              (fromBlocks A B Bᴴ D).mulVec (Sum.elim (α • P.mulVec v) w)) := fun α =>
          h.re_dotProduct_nonneg (Sum.elim (α • P.mulVec v) w)
        have hPdot : star (P.mulVec v) ⬝ᵥ B.mulVec w = c := by
          dsimp [c]
          rw [← Matrix.mulVec_mulVec]
          set u : n → 𝕜 := B.mulVec w
          have hP_ent : ∀ i j, star (P j i) = P i j := fun i j => by
            have := congr_fun (congr_fun hP_herm i) j
            simpa [conjTranspose_apply] using this
          change (∑ j : n, star (∑ i : n, P j i * v i) * u j) =
            ∑ i : n, star (v i) * ∑ j : n, P i j * u j
          simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hP_ent i j]; ring
        have hBdot : star w ⬝ᵥ Bᴴ.mulVec (P.mulVec v) = star c := by
          have h1 : star (star (P.mulVec v) ⬝ᵥ B.mulVec w) = star c := congr_arg star hPdot
          rw [← h1]
          set y : n → 𝕜 := P.mulVec v
          change (∑ j : m, star (w j) * ∑ i : n, star (B i j) * y i) =
            star (∑ i : n, star (y i) * ∑ j : m, B i j * w j)
          simp only [star_sum, star_mul', star_star, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        have hexp : ∀ α : 𝕜,
            star (Sum.elim (α • P.mulVec v) w) ⬝ᵥ
              (fromBlocks A B Bᴴ D).mulVec (Sum.elim (α • P.mulVec v) w) =
            star α * c + α * star c + star w ⬝ᵥ D.mulVec w := by
          intro α
          have hsum_elim : ∀ (u1 u2 : n → 𝕜) (w1 w2 : m → 𝕜),
              Sum.elim u1 w1 ⬝ᵥ Sum.elim u2 w2 = u1 ⬝ᵥ u2 + w1 ⬝ᵥ w2 := by
            intro u1 u2 w1 w2
            simp [dotProduct, Fintype.sum_sum_type]
          have hstar_elim : star (Sum.elim (α • P.mulVec v) w) =
              Sum.elim (star (α • P.mulVec v)) (star w) := by
            ext (i | j) <;> simp
          rw [hstar_elim, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
            hsum_elim, dotProduct_add, dotProduct_add]
          have t1 : star (α • P.mulVec v) ⬝ᵥ A.mulVec (α • P.mulVec v) = 0 := by
            rw [Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, hPvA,
              smul_zero, smul_zero]
          have t2 : star (α • P.mulVec v) ⬝ᵥ B.mulVec w = star α * c := by
            rw [star_smul, smul_dotProduct, smul_eq_mul, hPdot]
          have t3 : star w ⬝ᵥ Bᴴ.mulVec (α • P.mulVec v) = α * star c := by
            rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hBdot]
          rw [t1, t2, t3, zero_add]
          ring
        set d : ℝ := RCLike.re (star w ⬝ᵥ D.mulVec w)
        set t : ℝ := -(|d| + 1) / (2 * ‖c‖ ^ 2)
        have hcnorm : 0 < ‖c‖ ^ 2 := by positivity
        have hre_val : RCLike.re (star ((t : 𝕜) * c) * c + ((t : 𝕜) * c) * star c +
            star w ⬝ᵥ D.mulVec w) = 2 * t * ‖c‖ ^ 2 + d := by
          have h1 : star ((t : 𝕜) * c) * c = ((t * ‖c‖ ^ 2 : ℝ) : 𝕜) := by
            rw [star_mul', RCLike.star_def, RCLike.conj_ofReal, mul_assoc, RCLike.conj_mul]
            push_cast; ring
          have h2 : ((t : 𝕜) * c) * star c = ((t * ‖c‖ ^ 2 : ℝ) : 𝕜) := by
            rw [mul_assoc, RCLike.star_def, RCLike.mul_conj]
            push_cast; ring
          rw [h1, h2, map_add, map_add, RCLike.ofReal_re]
          dsimp [d]; ring
        have hge := hquad ((t : 𝕜) * c)
        rw [hexp ((t : 𝕜) * c), hre_val] at hge
        have hcalc : 2 * t * ‖c‖ ^ 2 = -(|d| + 1) := by
          dsimp [t]; field_simp [ne_of_gt hcnorm]
        linarith [le_abs_self d]
      ext i j
      have h0 := hPB_zero (Pi.single i 1) (Pi.single j 1)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h0
    have hS : (D - Bᴴ * hermPinv A * B).PosSemidef := by
      let V : Matrix (n ⊕ m) m 𝕜 := Matrix.of (Sum.elim (-(hermPinv A * B)) (1 : Matrix m m 𝕜))
      have hV := h.conjTranspose_mul_mul_same V
      have hA_eq : (-(hermPinv A * B))ᴴ * A * (-(hermPinv A * B)) = Bᴴ * hermPinv A * B := by
        simp only [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          Matrix.conjTranspose_mul, (isHermitian_hermPinv A).eq]
        calc Bᴴ * hermPinv A * A * (hermPinv A * B)
            = Bᴴ * (hermPinv A * A * hermPinv A) * B := by simp only [Matrix.mul_assoc]
          _ = Bᴴ * hermPinv A * B := by rw [hermPinv_mul_hermPinv hA.1]
      have hB_eq : (-(hermPinv A * B))ᴴ * B = -(Bᴴ * hermPinv A * B) := by
        simp [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, (isHermitian_hermPinv A).eq,
          Matrix.mul_assoc]
      have hC_eq : Bᴴ * (-(hermPinv A * B)) = -(Bᴴ * hermPinv A * B) := by
        simp [Matrix.mul_neg, Matrix.mul_assoc]
      have hMV : Vᴴ * fromBlocks A B Bᴴ D * V =
          (-(hermPinv A * B))ᴴ * A * (-(hermPinv A * B)) +
          (-(hermPinv A * B))ᴴ * B + Bᴴ * (-(hermPinv A * B)) + D := by
        set X : Matrix n m 𝕜 := -(hermPinv A * B)
        ext a b
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type, V,
          Matrix.of_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.add_apply]
        have h1 : ∀ k : n,
            (∑ i : n, star (X i a) * A i k + ∑ i : m, star ((1 : Matrix m m 𝕜) i a) * Bᴴ i k) * X k b =
            (∑ i : n, star (X i a) * A i k) * X k b + Bᴴ a k * X k b := by
          intro k
          have hkr : ∑ i : m, star ((1 : Matrix m m 𝕜) i a) * Bᴴ i k = Bᴴ a k := by
            simp [Matrix.one_apply]
          rw [hkr, add_mul]
        have h2 : ∑ k : m,
            (∑ i : n, star (X i a) * B i k + ∑ i : m, star ((1 : Matrix m m 𝕜) i a) * D i k) *
              (1 : Matrix m m 𝕜) k b =
            ∑ i : n, star (X i a) * B i b + D a b := by
          have hkr : ∀ k : m, ∑ i : m, star ((1 : Matrix m m 𝕜) i a) * D i k = D a k := by
            intro k; simp [Matrix.one_apply]
          simp_rw [hkr]
          simp [Matrix.one_apply]
        change (∑ k : n, (∑ i : n, star (X i a) * A i k + ∑ i : m, star ((1 : Matrix m m 𝕜) i a) * Bᴴ i k) * X k b) +
          (∑ k : m, (∑ i : n, star (X i a) * B i k + ∑ i : m, star ((1 : Matrix m m 𝕜) i a) * D i k) * (1 : Matrix m m 𝕜) k b) =
          (∑ k : n, (∑ i : n, star (X i a) * A i k) * X k b) +
          (∑ i : n, star (X i a) * B i b) + (∑ k : n, Bᴴ a k * X k b) + D a b
        simp_rw [h1]
        rw [Finset.sum_add_distrib, h2]
        abel
      rw [hMV, hA_eq, hB_eq, hC_eq] at hV
      have hsimp : Bᴴ * hermPinv A * B + -(Bᴴ * hermPinv A * B) + -(Bᴴ * hermPinv A * B) + D =
          D - Bᴴ * hermPinv A * B := by abel
      rwa [hsimp] at hV
    exact ⟨hA, hker, hS⟩
  · rintro ⟨hA, hker, hS⟩
    have habs : A * hermPinv A * B = B := by
      have := sub_eq_zero.mp (by simpa [Matrix.sub_mul, Matrix.one_mul] using hker)
      exact this.symm
    have habs' : Bᴴ * hermPinv A * A = Bᴴ := by
      have := congr_arg conjTranspose habs
      simpa [Matrix.conjTranspose_mul, (isHermitian_hermPinv A).eq, hA.1.eq, Matrix.mul_assoc]
        using this
    let U : Matrix (n ⊕ m) (n ⊕ m) 𝕜 := fromBlocks 1 (hermPinv A * B) 0 1
    have hdiag : (fromBlocks A 0 0 (D - Bᴴ * hermPinv A * B)).PosSemidef :=
      posSemidef_fromBlocks_zero hA hS
    have hcong : Uᴴ * fromBlocks A 0 0 (D - Bᴴ * hermPinv A * B) * U =
        fromBlocks A B Bᴴ D := by
      simp only [U, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
        conjTranspose_mul, (isHermitian_hermPinv A).eq, fromBlocks_multiply,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        ← Matrix.mul_assoc, habs, habs']
      congr 1
      rw [add_sub_cancel]
    rw [← hcong]
    exact hdiag.conjTranspose_mul_mul_same U

/-- **Albert's Generalized Schur Complement Theorem** (`(2,2)` pivot, OT-7):
`(fromBlocks A B Bᴴ D).PosSemidef` iff `D.PosSemidef`, `B * (1 - D * D⁺) = 0`, and
`(A - B * D⁺ * Bᴴ).PosSemidef`. -/
theorem posSemidef_fromBlocks_iff_hermPinv₂₂ {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {D : Matrix n n 𝕜} :
    (fromBlocks A B Bᴴ D).PosSemidef ↔
      D.PosSemidef ∧ B * (1 - D * hermPinv D) = 0 ∧
        (A - B * hermPinv D * Bᴴ).PosSemidef := by
  have hswap : (fromBlocks A B Bᴴ D).PosSemidef ↔ (fromBlocks D Bᴴ B A).PosSemidef := by
    constructor
    · intro h
      convert h.submatrix (Equiv.sumComm n m) using 1
      ext (i | i) (j | j) <;> simp [fromBlocks]
    · intro h
      convert h.submatrix (Equiv.sumComm m n) using 1
      ext (i | i) (j | j) <;> simp [fromBlocks]
  rw [hswap]
  have h11 := posSemidef_fromBlocks_iff_hermPinv₁₁ (A := D) (B := Bᴴ) (D := A)
  simp only [conjTranspose_conjTranspose] at h11
  rw [h11]
  refine and_congr_right fun hD => and_congr ?_ Iff.rfl
  constructor
  · intro h
    have := congr_arg conjTranspose h
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      (isHermitian_mul_hermPinv hD.1).eq] using this
  · intro h
    have := congr_arg conjTranspose h
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      (isHermitian_mul_hermPinv hD.1).eq] using this

end SpectralPinv

/-! ## 3. Loewner Order Reversal Under Matrix Inversion and Hermitian Square Root -/

/-- Helper: for any invertible matrix `A` (`IsUnit A.det`), `A⁻¹⁻¹ = A`. -/
lemma inv_inv_of_isUnit_det {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A.det) : A⁻¹⁻¹ = A :=
  Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul A hA)

/-- If `0 ≺ A ⪯ B` (both Hermitian PD), then `B⁻¹ ⪯ A⁻¹`. -/
theorem loewnerLE_inv_antitone {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) (hAB : LoewnerLE A B) :
    LoewnerLE B⁻¹ A⁻¹ := by
  have hAinv : A⁻¹.PosDef := hA.inv
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAinv_det : IsUnit A⁻¹.det := (Matrix.isUnit_iff_isUnit_det A⁻¹).mp hAinv.isUnit
  have h1 : (fromBlocks B (1 : Matrix n n 𝕜) (1 : Matrix n n 𝕜)ᴴ A⁻¹).PosSemidef := by
    rw [posSemidef_fromBlocks_iff_hermPinv₂₂]
    refine ⟨hAinv.posSemidef, ?_, ?_⟩
    · rw [hermPinv_eq_inv_of_posDef hAinv, Matrix.mul_nonsing_inv _ hAinv_det, sub_self,
        Matrix.mul_zero]
    · rw [hermPinv_eq_inv_of_posDef hAinv, inv_inv_of_isUnit_det hAdet,
        Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
      exact hAB
  have h2 := (posSemidef_fromBlocks_iff_hermPinv₁₁.mp h1).2.2
  rw [hermPinv_eq_inv_of_posDef hB, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h2
  exact h2

/-- Positive-definite square root `A^{1/2}` of a real or complex Hermitian PSD matrix via
spectral decomposition. -/
noncomputable def hermSqrt {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (A : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  if hA : A.IsHermitian then
    (↑hA.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i => (Real.sqrt (hA.eigenvalues i) : 𝕜)) *
      (star (↑hA.eigenvectorUnitary : Matrix n n 𝕜))
  else 0

lemma isHermitian_hermSqrt {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (A : Matrix n n 𝕜) : (hermSqrt A).IsHermitian := by
  unfold hermSqrt
  split_ifs with hA
  · set U : Matrix n n 𝕜 := ↑hA.eigenvectorUnitary
    set D : Matrix n n 𝕜 := diagonal (fun i => (Real.sqrt (hA.eigenvalues i) : 𝕜))
    have hD : D.IsHermitian := by
      rw [Matrix.isHermitian_diagonal_iff]; intro i; exact RCLike.conj_ofReal (K := 𝕜) _
    change (U * D * Uᴴ)ᴴ = U * D * Uᴴ
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, hD.eq]
  · exact Matrix.isHermitian_zero

lemma hermSqrt_mul_self {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    hermSqrt A * hermSqrt A = A := by
  simp only [hermSqrt, hA.1, ↓reduceDIte]
  set U : Matrix n n 𝕜 := ↑hA.1.eigenvectorUnitary
  have hUU : star U * U = 1 := unitary_star_mul_self hA.1
  have hspec : A = U * diagonal (fun i => (hA.1.eigenvalues i : 𝕜)) * star U :=
    spectral_decomp_mul hA.1
  calc U * diagonal (fun i => (Real.sqrt (hA.1.eigenvalues i) : 𝕜)) * star U *
        (U * diagonal (fun i => (Real.sqrt (hA.1.eigenvalues i) : 𝕜)) * star U)
      = U * (diagonal (fun i => (Real.sqrt (hA.1.eigenvalues i) : 𝕜)) * ((star U * U) *
          diagonal (fun i => (Real.sqrt (hA.1.eigenvalues i) : 𝕜)))) * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => (Real.sqrt (hA.1.eigenvalues i) : 𝕜) *
          (Real.sqrt (hA.1.eigenvalues i) : 𝕜)) * star U := by
        rw [hUU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    _ = U * diagonal (fun i => (hA.1.eigenvalues i : 𝕜)) * star U := by
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij
          simp only [diagonal_apply_eq, ← map_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
        · simp [diagonal_apply_ne _ hij]
    _ = A := hspec.symm

lemma posDef_hermSqrt {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosDef) : (hermSqrt A).PosDef := by
  simp only [hermSqrt, hA.1, ↓reduceDIte]
  have hD : (diagonal (fun i => (Real.sqrt (hA.1.eigenvalues i) : 𝕜))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    exact RCLike.ofReal_pos.mpr (Real.sqrt_pos.mpr (hA.eigenvalues_pos i))
  set U : Matrix n n 𝕜 := ↑hA.1.eigenvectorUnitary
  have hUU' : U * star U = 1 := unitary_mul_star_self hA.1
  have hinj : Function.Injective (star U).mulVec := by
    intro x y hxy
    have h1 := congr_arg U.mulVec hxy
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec, Matrix.one_mulVec] at h1
    exact h1
  have h := hD.conjTranspose_mul_mul_same hinj
  have hUeq : (star U)ᴴ = U := Matrix.conjTranspose_conjTranspose U
  rw [hUeq] at h
  exact h

end PlanetaryInduction
