module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hüseyin Talha Şenyaşa and Gökhan Torun, "Golden states in resource theory of superposition",
arXiv:2111.05690 (v2), https://arxiv.org/abs/2111.05690, Phys. Rev. A 105, 042410 (2022),
DOI: 10.1103/PhysRevA.105.042410. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2111_05690.QutritMaximal

/-!
# Uniform-Protocol Characterization and Qutrit Eigenvalue Degeneracy

Establishes the exact characterization of uniform-protocol maximal superposition states in
arbitrary finite dimension $d \ge 2$ via equiangular phase-modulated Gram matrices, and develops
the three-dimensional eigenvalue-degeneracy and spectral parametrization theory together with
complex-eigenbasis and non-unit-diagonal sharpness counterexamples.

## Main declarations

- General $d \ge 2$ characterization: `isUniformProtocolMaximal_iff_equiangularPhaseGram`.
- Canonical qutrit eigenbasis diagonal formulas: `qutrit_canonical_eigenbasis_diag`.
- Sharpness counterexamples: `qutrit_dft_nondegenerate_counterexample`,
  `qutrit_eq47_non_unit_diag_counterexample`.
- Qutrit eigenvalue degeneracy and Gram spectral parametrization:
  `qutrit_uniformProtocolMaximal_degeneracy`, `qutrit_gram_spectral_parametrization`.

## Source correspondence

Formalizes the three-dimensional eigenvalue-degeneracy and Gram-matrix spectral parametrization
analysis of Section IV.B (lines 558–575 and Eqs. (45), (46), and (47)) of
`arXiv:2111.05690v2`, together with the general $d \ge 2$ uniform-protocol characterization
underlying the qutrit degeneracy proof.

## Formalization Notes

Documents two statement refinements for lines 558–575 of `arXiv:2111.05690v2` (see
`README.md#formalization-notes`):
1. Over `ℂ`, a qutrit Gram matrix with distinct eigenvalues `(1/2, 1, 3/2)` along the discrete
   Fourier eigenbasis has unit diagonal entries without satisfying Eq. (46) and admits no
   uniform-protocol maximal state, yet `ψ = √(2/3) • (1, 1, 1)` is both a pure-state and a
   mixed-state maximal superposition state under general superposition-free channels via cyclic
   permutation Kraus operators (`qutrit_dft_nondegenerate_counterexample`). Requiring
   uniform-protocol maximality forces `G = equiangularPhaseGram u r` and hence the two-fold
   degenerate spectrum `(lam₁, (3 - lam₁) / 2, (3 - lam₁) / 2)`
   (`qutrit_uniformProtocolMaximal_degeneracy`).
2. In the spectral set parametrization of Eq. (47), an arbitrary orthonormal eigenbasis need not
   yield unit diagonal entries (`qutrit_eq47_non_unit_diag_counterexample`); including the
   equal-modulus condition `∀ k, ‖(x 0).ofLp k‖ = 1 / √3` on the minimum-eigenvalue unit
   eigenvector characterizes the nontrivial qutrit Gram matrices admitting a uniform-protocol
   maximal state (`qutrit_gram_spectral_parametrization`).
-/

public section

open Module
open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2111_05690

/-! ### Private Algebraic and Spectral Helpers -/

private lemma star_mul_self_eq_ofReal_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change starRingEnd ℂ z * z = _; rw [RCLike.conj_mul, ← RCLike.ofReal_pow]; rfl

private lemma mul_star_self_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_self_eq_ofReal_norm_sq]

private lemma forall_fin_three {P : Fin 3 → Prop} :
    (∀ k : Fin 3, P k) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ k ↦ by fin_cases k; exacts [h0, h1, h2]⟩

private lemma vecMulVec_star_mulVec {d : ℕ} (u v w : Fin d → ℂ) :
    Matrix.vecMulVec u (star v) *ᵥ w = (star v ⬝ᵥ w) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecMulVec_smul_ofReal_diag (a : ℝ) (v : Fin 3 → ℂ) (k : Fin 3) :
    Matrix.vecMulVec ((a : ℂ) • v) (star ((a : ℂ) • v)) k k =
      ((a ^ 2 : ℝ) : ℂ) * (v k * star (v k)) := by
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]; ring

private lemma inner_toLp_smul_ofReal (a b : ℝ) (v w : Fin 3 → ℂ) :
    ⟪(WithLp.toLp 2 ((a : ℂ) • v) : EuclideanSpace ℂ (Fin 3)),
      WithLp.toLp 2 ((b : ℂ) • w)⟫_ℂ =
      ((a * b : ℝ) : ℂ) * (star (v 0) * w 0 + star (v 1) * w 1 + star (v 2) * w 2) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
    Complex.star_def, Complex.ofReal_mul]; ring

private lemma equiangularPhaseGram_eq_add_vecMulVec {d : ℕ} {u : Fin d → ℂ}
    (hu : ∀ i, ‖u i‖ = 1) (r : ℝ) :
    equiangularPhaseGram u r =
      ((1 - r : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
        (r : ℂ) • Matrix.vecMulVec u (star u) := by
  ext i j
  simp only [equiangularPhaseGram_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij
    rw [mul_one, mul_star_self_eq_ofReal_norm_sq, hu i, one_pow, Complex.ofReal_one,
      Complex.ofReal_sub, Complex.ofReal_one]; ring
  · rw [mul_zero, zero_add, mul_assoc]

private lemma equiangularPhaseGram_quad_le {d : ℕ} {u : Fin d → ℂ} (hu : ∀ i, ‖u i‖ = 1)
    {r : ℝ} (hr_le : r ≤ 0) (v : Fin d → ℂ) :
    RCLike.re (star v ⬝ᵥ (equiangularPhaseGram u r *ᵥ v)) ≤
      (1 - r) * ∑ i : Fin d, ‖v i‖ ^ 2 := by
  have hmat : star v ⬝ᵥ (equiangularPhaseGram u r *ᵥ v) =
      ((1 - r : ℝ) : ℂ) * ((∑ i : Fin d, ‖v i‖ ^ 2 : ℝ) : ℂ) +
        ((r * ‖star u ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
    rw [equiangularPhaseGram_eq_add_vecMulVec hu r, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, vecMulVec_star_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have h1 : star v ⬝ᵥ v = ((∑ i : Fin d, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, star_mul_self_eq_ofReal_norm_sq, Complex.ofReal_sum]
    have hconj : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
    rw [h1, hconj, mul_star_self_eq_ofReal_norm_sq, Complex.ofReal_mul]
  rw [hmat, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  linarith [mul_nonpos_of_nonpos_of_nonneg hr_le (sq_nonneg ‖star u ⬝ᵥ v‖)]

private lemma sum_vecMulVec_of_orthonormal {d : ℕ} {x : Fin d → EuclideanSpace ℂ (Fin d)}
    (hx : Orthonormal ℂ x) :
    ∑ m : Fin d, Matrix.vecMulVec (x m).ofLp (star (x m).ofLp) = 1 := by
  let V : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i m ↦ (x m).ofLp i
  have hVHV : Vᴴ * V = 1 := by
    ext m n
    rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.mp hx m n, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [V, RCLike.inner_apply, mul_comm]
  ext i j; rw [Matrix.sum_apply, ← mul_eq_one_comm.mp hVHV, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [V, Matrix.vecMulVec_apply]

private lemma eigenvectorBasis_quad_eq {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsHermitian)
    (k : Fin 3) :
    let v : Fin 3 → ℂ := hA.eigenvectorBasis k
    (∑ i : Fin 3, ‖v i‖ ^ 2 = 1) ∧ RCLike.re (star v ⬝ᵥ (A *ᵥ v)) = hA.eigenvalues k := by
  intro v
  have hv_norm : ∑ i : Fin 3, ‖v i‖ ^ 2 = 1 := by
    have h1 : ‖hA.eigenvectorBasis k‖ ^ 2 = 1 := by
      rw [hA.eigenvectorBasis.orthonormal.norm_eq_one k, one_pow]
    rwa [EuclideanSpace.norm_sq_eq] at h1
  have hdot : star v ⬝ᵥ v = 1 := by
    simp only [dotProduct, Pi.star_apply, star_mul_self_eq_ofReal_norm_sq, ← Complex.ofReal_sum,
      hv_norm, Complex.ofReal_one]
  refine ⟨hv_norm, ?_⟩
  rw [show A *ᵥ v = (hA.eigenvalues k : ℂ) • v from hA.mulVec_eigenvectorBasis k,
    dotProduct_smul, smul_eq_mul, hdot, mul_one]
  exact Complex.ofReal_re _

private lemma minEigenvalue_eq_of_eig_and_ge {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsHermitian)
    {μ : ℝ} {y : Fin 3 → ℂ} (hy : star y ⬝ᵥ y = 1) (heig : A *ᵥ y = (μ : ℂ) • y)
    (hge : ∀ v : Fin 3 → ℂ, μ * (∑ i : Fin 3, ‖v i‖ ^ 2) ≤ RCLike.re (star v ⬝ᵥ (A *ᵥ v))) :
    hA.minEigenvalue = μ := by
  apply le_antisymm
  · have hy_ne : y ≠ 0 := fun h0 ↦ by
      rw [h0, star_zero, zero_dotProduct] at hy; exact zero_ne_one hy
    have hray := minEigenvalue_le_rayleighQuotient hA hy_ne
    have hy_norm : ∑ i : Fin 3, ‖y i‖ ^ 2 = 1 := Complex.ofReal_injective (by
      simpa only [dotProduct, Pi.star_apply, star_mul_self_eq_ofReal_norm_sq, Complex.ofReal_sum,
        Complex.ofReal_one] using hy)
    rw [rayleighQuotient_def, heig, dotProduct_smul, hy, smul_eq_mul, mul_one, hy_norm,
      div_one] at hray
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hray
  · obtain ⟨k, hk⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
    obtain ⟨hv_norm, hquad⟩ := eigenvectorBasis_quad_eq hA k
    have hq := hge (hA.eigenvectorBasis k)
    rw [hv_norm, mul_one, hquad, hk] at hq
    exact hq

/-! ### Exact Characterization of Uniform-Protocol Maximal States in Dimension $d \ge 2$ -/

/-- In any finite-dimensional complex Hilbert space of dimension `2 ≤ d` with a normalized
linearly independent spanning family `c : Fin d → H`, a coordinate vector `ψ : Fin d → ℂ` is
uniform-protocol maximal if and only if there exist a unit-modulus phase vector `u : Fin d → ℂ`
and a real overlap parameter `r ∈ (1 / (1 - d), 0]` such that `superpositionGramMatrix c =
equiangularPhaseGram u r` and `ψ = equiangularPhaseMaximalVec d u r`. -/
theorem isUniformProtocolMaximal_iff_equiangularPhaseGram
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) (c : Fin d → H) (hc : ∀ i, ‖c i‖ = 1)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    (ψ : Fin d → ℂ) :
    IsUniformProtocolMaximal c ψ ↔
      ∃ (u : Fin d → ℂ) (r : ℝ),
        (∀ i : Fin d, ‖u i‖ = 1) ∧
        1 / (1 - (d : ℝ)) < r ∧ r ≤ 0 ∧
        superpositionGramMatrix c = equiangularPhaseGram u r ∧
        ψ = equiangularPhaseMaximalVec d u r := by
  constructor
  · intro hmax
    obtain ⟨heig, hmaj⟩ := proposition1_necessary_condition hc hc_li hmax
    set G := superpositionGramMatrix c
    set hG := isHermitian_superpositionGramMatrix c
    set lam₁ : ℝ := hG.minEigenvalue
    have hlam_pos : 0 < lam₁ := (posDef_superpositionGramMatrix c hc_li).minEigenvalue_pos
    have hlam_le : lam₁ ≤ 1 := by
      let e₀ : Fin d → ℂ := Pi.single 0 1
      have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀] using congrFun h0 0
      have hray := minEigenvalue_le_rayleighQuotient hG he₀_ne
      have hquad : star e₀ ⬝ᵥ (G *ᵥ e₀) = 1 := by
        simp [e₀, G, dotProduct, Matrix.mulVec, Pi.single_apply, hc]
      have hnorm_e₀ : ∑ i : Fin d, ‖e₀ i‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [e₀, hi])
          (fun h0 ↦ absurd (Finset.mem_univ 0) h0)]; simp [e₀]
      rw [rayleighQuotient_def, hquad, RCLike.one_re, hnorm_e₀, div_one] at hray
      exact hray
    have hnorm_sq : ∀ i : Fin d, ‖ψ i‖ ^ 2 = 1 / ((d : ℝ) * lam₁) :=
      corollary1_norm_sq_eq hc_li heig hmaj
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      linarith [show (1 : ℝ) < d by exact_mod_cast (by omega : 1 < d)]
    set α : ℝ := Real.sqrt (1 / ((d : ℝ) * lam₁))
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (one_div_pos.mpr (mul_pos hd_pos hlam_pos))
    have hψ_norm_eq : ∀ i : Fin d, ‖ψ i‖ = α := fun i ↦ by
      rw [← Real.sqrt_sq (norm_nonneg (ψ i)), hnorm_sq i]
    have hsum_sq : ∑ j : Fin d, ‖ψ j‖ ^ 2 = 1 / lam₁ := by
      simp_rw [hnorm_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      have hlam_ne : lam₁ ≠ 0 := hlam_pos.ne'
      field_simp
    let u : Fin d → ℂ := fun i ↦ ψ i / ((‖ψ i‖ : ℝ) : ℂ)
    let r : ℝ := (lam₁ - 1) / ((d : ℝ) - 1)
    have hu : ∀ i : Fin d, ‖u i‖ = 1 := fun i ↦ by
      dsimp [u]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg (ψ i)), hψ_norm_eq i,
        div_self hα_pos.ne']
    have hr_gt : 1 / (1 - (d : ℝ)) < r := by
      have hdiff : r - 1 / (1 - (d : ℝ)) = lam₁ / ((d : ℝ) - 1) := by
        dsimp [r]
        have hd1_ne : (d : ℝ) - 1 ≠ 0 := hd1_pos.ne'
        have h1d_ne : 1 - (d : ℝ) ≠ 0 := by linarith
        field_simp; ring
      linarith [div_pos hlam_pos hd1_pos]
    have hr_le : r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd1_pos.le
    have h1dr : 1 + ((d : ℝ) - 1) * r = lam₁ := by
      dsimp [r]; have hd1_ne : (d : ℝ) - 1 ≠ 0 := hd1_pos.ne'; field_simp; ring
    have hψ_vec : ψ = equiangularPhaseMaximalVec d u r := by
      ext i; rw [equiangularPhaseMaximalVec_apply, h1dr]
      change ψ i = (α : ℂ) * (ψ i / ((‖ψ i‖ : ℝ) : ℂ))
      rw [hψ_norm_eq i, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hα_pos.ne')]
    obtain ⟨F, hF_supp, _, htp⟩ :=
      (isUniformProtocolConvertible_iff c ψ ψ).mp (hmax.2.2 ψ hmax.1)
    have hs2_res : ∑ m : Fin d, (F m)ᴴ * G * F m = G - uniformS1GramSum c ψ ψ :=
      eq_sub_of_add_eq' htp
    have hF_entry_zero : ∀ m i : Fin d, F m m i = 0 := fun m i ↦ by
      have hdiag := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M i i) hs2_res
      rw [sum_s2_conjTranspose_mul_gram_mul hc hF_supp i i,
        residual_diag_eq hc heig hmaj ψ i] at hdiag
      have hlhs : (∑ k : Fin d, star (F k k i) * F k k i) =
          ((∑ k : Fin d, ‖F k k i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [star_mul_self_eq_ofReal_norm_sq, Complex.ofReal_sum]
      have hrhs : 1 - lam₁ * ∑ j : Fin d, ‖ψ j‖ ^ 2 = 0 := by
        rw [hsum_sq, mul_one_div_cancel hlam_pos.ne', sub_self]
      rw [hlhs] at hdiag
      change ((∑ k : Fin d, ‖F k k i‖ ^ 2 : ℝ) : ℂ) =
        ((1 - lam₁ * ∑ j : Fin d, ‖ψ j‖ ^ 2 : ℝ) : ℂ) at hdiag
      rw [hrhs, Complex.ofReal_zero] at hdiag
      have hsum0 : ∑ k : Fin d, ‖F k k i‖ ^ 2 = 0 := Complex.ofReal_injective hdiag
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsum0 m (Finset.mem_univ m)))
    have hgram : G = equiangularPhaseGram u r := by
      ext i l; rw [equiangularPhaseGram_apply]
      split_ifs with hil
      · subst hil; exact superpositionGramMatrix_diag_eq_one c hc i
      · have hoff := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M i l) hs2_res
        rw [sum_s2_conjTranspose_mul_gram_mul hc hF_supp i l,
          residual_offDiag_eq hd hc heig hmaj hmax.1 hil] at hoff
        have hlhs0 : (∑ m : Fin d, star (F m m i) * F m m l) = 0 := by simp [hF_entry_zero]
        rw [hlhs0] at hoff
        have hcoeff : lam₁ / ((d : ℝ) - 1) * (1 - ∑ j : Fin d, ‖ψ j‖ ^ 2) = r := by
          rw [hsum_sq]; dsimp [r]
          have hlam_ne : lam₁ ≠ 0 := hlam_pos.ne'
          have hd1_ne : (d : ℝ) - 1 ≠ 0 := hd1_pos.ne'
          field_simp
        change (0 : ℂ) = G i l -
          (((lam₁ / ((d : ℝ) - 1) * (1 - ∑ j : Fin d, ‖ψ j‖ ^ 2) : ℝ) : ℂ) *
            u i * star (u l)) at hoff
        rw [hcoeff] at hoff; exact sub_eq_zero.mp hoff.symm
    exact ⟨u, r, hu, hr_gt, hr_le, hgram, hψ_vec⟩
  · rintro ⟨u, r, hu, hr_gt, hr_le, hgram, rfl⟩
    exact (equiangular_phase_maximal_state hd c hc hc_span hu hr_gt hr_le hgram).2.2.1

/-! ### Canonical Qutrit Eigenbasis Diagonal Formulas -/

/-- For any unit-modulus vector `u : Fin 3 → ℂ` and real scalars `lam₁, lam₂, lam₃`, the canonical
phase-modulated vectors `x₀ = (1/√3) • (u 0, u 1, u 2)`, `x₁ = (1/√2) • (u 0, -u 1, 0)`, and
`x₂ = (1/√6) • (u 0, u 1, -2 u 2)` form an orthonormal family in `EuclideanSpace ℂ (Fin 3)`, and
the spectral combination `G = lam₁ x₀ x₀ᴴ + lam₂ x₁ x₁ᴴ + lam₃ x₂ x₂ᴴ` has diagonal entries
`G 0 0 = G 1 1 = (2 lam₁ + 3 lam₂ + lam₃) / 6` and `G 2 2 = (lam₁ + 2 lam₃) / 3`, which all equal
`1` if and only if `lam₂ = lam₃ = (3 - lam₁) / 2`. -/
theorem qutrit_canonical_eigenbasis_diag {u : Fin 3 → ℂ} (hu : ∀ k : Fin 3, ‖u k‖ = 1)
    (lam₁ lam₂ lam₃ : ℝ) :
    let x₀ : Fin 3 → ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![u 0, u 1, u 2]
    let x₁ : Fin 3 → ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) • ![u 0, -u 1, 0]
    let x₂ : Fin 3 → ℂ := ((1 / Real.sqrt 6 : ℝ) : ℂ) • ![u 0, u 1, -2 * u 2]
    let G : Matrix (Fin 3) (Fin 3) ℂ :=
      (lam₁ : ℂ) • Matrix.vecMulVec x₀ (star x₀) +
      (lam₂ : ℂ) • Matrix.vecMulVec x₁ (star x₁) +
      (lam₃ : ℂ) • Matrix.vecMulVec x₂ (star x₂)
    Orthonormal ℂ
        (![WithLp.toLp 2 x₀, WithLp.toLp 2 x₁, WithLp.toLp 2 x₂] :
          Fin 3 → EuclideanSpace ℂ (Fin 3)) ∧
      G 0 0 = (((2 * lam₁ + 3 * lam₂ + lam₃) / 6 : ℝ) : ℂ) ∧
      G 1 1 = (((2 * lam₁ + 3 * lam₂ + lam₃) / 6 : ℝ) : ℂ) ∧
      G 2 2 = (((lam₁ + 2 * lam₃) / 3 : ℝ) : ℂ) ∧
      ((∀ k : Fin 3, G k k = 1) ↔ (lam₂ = (3 - lam₁) / 2 ∧ lam₃ = (3 - lam₁) / 2)) := by
  intro x₀ x₁ x₂ G
  have hu_conj : ∀ k : Fin 3, star (u k) * u k = 1 := fun k ↦ by
    rw [star_mul_self_eq_ofReal_norm_sq, hu k]; norm_num
  have hu_mul : ∀ k : Fin 3, u k * star (u k) = 1 := fun k ↦ by rw [mul_comm, hu_conj k]
  have hs3_sq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hs2_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hs6_sq : (1 / Real.sqrt 6) ^ 2 = 1 / 6 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hs3 : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = 1 / 3 := by rwa [← sq]
  have hs2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by rwa [← sq]
  have hs6 : (1 / Real.sqrt 6) * (1 / Real.sqrt 6) = 1 / 6 := by rwa [← sq]
  have hortho : Orthonormal ℂ
      (![WithLp.toLp 2 x₀, WithLp.toLp 2 x₁, WithLp.toLp 2 x₂] :
        Fin 3 → EuclideanSpace ℂ (Fin 3)) := by
    rw [orthonormal_iff_ite, forall_fin_three]
    simp only [forall_fin_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, ↓reduceIte,
      x₀, x₁, x₂, inner_toLp_smul_ofReal]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · rw [hs3, hu_conj 0, hu_conj 1, hu_conj 2]; push_cast; ring
    · rw [hu_conj 0, mul_neg, hu_conj 1, mul_zero]; ring
    · rw [hu_conj 0, hu_conj 1]
      linear_combination ((1 / Real.sqrt 3 * (1 / Real.sqrt 6) : ℝ) : ℂ) * (-2 * hu_conj 2)
    · rw [hu_conj 0, star_neg, neg_mul, hu_conj 1, star_zero, zero_mul]; ring
    · rw [hs2, hu_conj 0, star_neg, neg_mul_neg, hu_conj 1, star_zero, zero_mul]; push_cast; ring
    · rw [hu_conj 0, star_neg, neg_mul, hu_conj 1, star_zero, zero_mul]; ring
    · rw [hu_conj 0, hu_conj 1, star_mul, star_neg, star_ofNat]
      linear_combination ((1 / Real.sqrt 6 * (1 / Real.sqrt 3) : ℝ) : ℂ) * (-2 * hu_conj 2)
    · rw [hu_conj 0, mul_neg, hu_conj 1, mul_zero]; ring
    · rw [hs6, hu_conj 0, hu_conj 1, star_mul, star_neg, star_ofNat]
      have h4 : star (u 2) * -2 * (-2 * u 2) = 4 * (star (u 2) * u 2) := by ring
      rw [h4, hu_conj 2]; push_cast; ring
  have hG00 : G 0 0 = (((2 * lam₁ + 3 * lam₂ + lam₃) / 6 : ℝ) : ℂ) := by
    simp only [G, x₀, x₁, x₂, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_smul_ofReal_diag, hs3_sq, hs2_sq, hs6_sq, Fin.isValue, Matrix.cons_val_zero,
      hu_mul 0]; push_cast; ring
  have hG11 : G 1 1 = (((2 * lam₁ + 3 * lam₂ + lam₃) / 6 : ℝ) : ℂ) := by
    simp only [G, x₀, x₁, x₂, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_smul_ofReal_diag, hs3_sq, hs2_sq, hs6_sq, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero, star_neg, neg_mul_neg, hu_mul 1]; push_cast; ring
  have hG22 : G 2 2 = (((lam₁ + 2 * lam₃) / 3 : ℝ) : ℂ) := by
    simp only [G, x₀, x₁, x₂, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_smul_ofReal_diag, hs3_sq, hs2_sq, hs6_sq, Fin.isValue, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, star_zero, mul_zero, star_neg, star_mul, star_ofNat]
    have h4 : -2 * u 2 * (star (u 2) * -2) = 4 * (u 2 * star (u 2)) := by ring
    rw [h4, hu_mul 2]; push_cast; ring
  have hiff : (∀ k : Fin 3, G k k = 1) ↔ (lam₂ = (3 - lam₁) / 2 ∧ lam₃ = (3 - lam₁) / 2) := by
    rw [forall_fin_three, hG00, hG11, hG22]
    refine ⟨fun ⟨h0, _, h2⟩ ↦ ?_, ?_⟩
    · have hr0 : (2 * lam₁ + 3 * lam₂ + lam₃) / 6 = 1 :=
        Complex.ofReal_injective (by simpa using h0)
      have hr2 : (lam₁ + 2 * lam₃) / 3 = 1 := Complex.ofReal_injective (by simpa using h2)
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩; refine ⟨?_, ?_, ?_⟩ <;> { push_cast; ring }
  exact ⟨hortho, hG00, hG11, hG22, hiff⟩

/-! ### Complex-Eigenbasis and Non-Unit-Diagonal Counterexamples -/

private noncomputable abbrev ketBra {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : H →ₗ[ℂ] H := InnerProductSpace.rankOne ℂ x y

private lemma ketBra_smul_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : ℂ) (v : H) : ketBra (a • v) (a • v) = ((‖a‖ ^ 2 : ℝ) : ℂ) • ketBra v v := by
  ext z
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_left,
    LinearMap.smul_apply, smul_smul, Complex.ofReal_pow]
  rw [mul_right_comm, RCLike.conj_mul]; rfl

private lemma s2_eq_freeKrausMatrix {F : Matrix (Fin 3) (Fin 3) ℂ} {m : Fin 3}
    (hF : IsS2RowSupportedMatrix F m) :
    F = freeKrausMatrix (fun _ ↦ m) (fun j ↦ F m j) := by
  ext i j; rw [freeKrausMatrix_apply]; split_ifs with h
  · subst h; rfl
  · exact hF i j (Ne.symm h)

private lemma cyclicKrausMatrix_mulVec (φ : Fin 3 → ℂ) (k : Fin 3) (x : Fin 3 → ℂ) :
    ∀ i : Fin 3,
      (freeKrausMatrix (fun j : Fin 3 ↦ j + k)
        (fun j : Fin 3 ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * φ (j + k)) *ᵥ x) i =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * φ i * x (i - k) := by
  revert k
  rw [forall_fin_three]
  refine ⟨?_, ?_, ?_⟩ <;> rw [forall_fin_three] <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, freeKrausMatrix_apply,
      show (0 : Fin 3) - 1 = 2 from rfl, show (2 : Fin 3) - 1 = 1 from rfl,
      show (0 : Fin 3) - 2 = 1 from rfl, show (1 : Fin 3) - 2 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl]

private lemma dft_orbit_quad_sum {B : Matrix (Fin 3) (Fin 3) ℂ} {ω : ℂ}
    (hω_norm : star ω * ω = 1) (hω_sq : ω * ω = star ω) (hstarω_sq : star ω * star ω = ω)
    (hω_sum : 1 + ω + star ω = 0) (w₀ w₁ w₂ : Fin 3 → ℂ) :
    star (w₀ + w₁ + w₂) ⬝ᵥ (B *ᵥ (w₀ + w₁ + w₂)) +
      star (w₀ + star ω • w₁ + ω • w₂) ⬝ᵥ (B *ᵥ (w₀ + star ω • w₁ + ω • w₂)) +
      star (w₀ + ω • w₁ + star ω • w₂) ⬝ᵥ (B *ᵥ (w₀ + ω • w₁ + star ω • w₂)) =
    3 * (star w₀ ⬝ᵥ (B *ᵥ w₀)) + 3 * (star w₁ ⬝ᵥ (B *ᵥ w₁)) +
      3 * (star w₂ ⬝ᵥ (B *ᵥ w₂)) := by
  have hω_mul_star : ω * star ω = 1 := by rw [mul_comm, hω_norm]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul, star_star,
    dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  set b00 := star w₀ ⬝ᵥ (B *ᵥ w₀)
  set b01 := star w₀ ⬝ᵥ (B *ᵥ w₁)
  set b02 := star w₀ ⬝ᵥ (B *ᵥ w₂)
  set b10 := star w₁ ⬝ᵥ (B *ᵥ w₀)
  set b11 := star w₁ ⬝ᵥ (B *ᵥ w₁)
  set b12 := star w₁ ⬝ᵥ (B *ᵥ w₂)
  set b20 := star w₂ ⬝ᵥ (B *ᵥ w₀)
  set b21 := star w₂ ⬝ᵥ (B *ᵥ w₁)
  set b22 := star w₂ ⬝ᵥ (B *ᵥ w₂)
  linear_combination
    (b11 + b22) * hω_norm + (b11 + b22) * hω_mul_star +
    (b12 + b21) * hω_sq + (b12 + b21) * hstarω_sq +
    (b01 + b02 + b10 + b20 + b12 + b21) * hω_sum

private lemma dft_cyclic_superpositionConvertible
    {c : Fin 3 → EuclideanSpace ℂ (Fin 3)} (hc_norm : ∀ i, ‖c i‖ = 1)
    (hc_li : LinearIndependent ℂ c) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    {ω : ℂ} (hω_norm : star ω * ω = 1) (hω_sq : ω * ω = star ω)
    (hstarω_sq : star ω * star ω = ω) (hω_sum : 1 + ω + star ω = 0)
    {y₀ y₁ y₂ ψ : Fin 3 → ℂ}
    (hy₀_def : y₀ = ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, 1, 1])
    (hy₁_def : y₁ = ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, ω, star ω])
    (hy₂_def : y₂ = ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, star ω, ω])
    (hψ_def : ψ = ((Real.sqrt (2 / 3) : ℝ) : ℂ) • ![1, 1, 1])
    (hsum_y : Matrix.vecMulVec y₀ (star y₀) + Matrix.vecMulVec y₁ (star y₁) +
      Matrix.vecMulVec y₂ (star y₂) = 1)
    (hG_quad : ∀ v : Fin 3 → ℂ,
      star v ⬝ᵥ (superpositionGramMatrix c *ᵥ v) =
        (((1 / 2 : ℝ) * ‖star y₀ ⬝ᵥ v‖ ^ 2 + ‖star y₁ ⬝ᵥ v‖ ^ 2 +
          (3 / 2 : ℝ) * ‖star y₂ ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ))
    (hnorm_ψ : ‖ketVec c ψ‖ = 1) {φ : Fin 3 → ℂ} (hφ : ‖ketVec c φ‖ = 1) :
    SuperpositionConvertible c
      (InnerProductSpace.rankOne ℂ (ketVec c ψ) (ketVec c ψ))
      (InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ)) := by
  set G := superpositionGramMatrix c
  have hω_mul_star : ω * star ω = 1 := by rw [mul_comm, hω_norm]
  have hstar_s3 : star ((1 / Real.sqrt 3 : ℝ) : ℂ) = ((1 / Real.sqrt 3 : ℝ) : ℂ) := by simp
  have hφ_quad : (1 / 2 : ℝ) * ‖star y₀ ⬝ᵥ φ‖ ^ 2 + ‖star y₁ ⬝ᵥ φ‖ ^ 2 +
      (3 / 2 : ℝ) * ‖star y₂ ⬝ᵥ φ‖ ^ 2 = 1 := by
    have h1 := (norm_ketVec_eq_one_iff c φ).mp hφ
    rw [hG_quad φ] at h1
    exact Complex.ofReal_injective (by simpa using h1)
  let f₁ : Fin 3 → Fin 3 → Fin 3 := fun k j ↦ j + k
  let α₁ : Fin 3 → Fin 3 → ℂ := fun k j ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * φ (j + k)
  let M₁ : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun k ↦ freeKrausMatrix (f₁ k) (α₁ k)
  let H_sum : Matrix (Fin 3) (Fin 3) ℂ := ∑ k : Fin 3, (M₁ k)ᴴ * G * M₁ k
  let R : Matrix (Fin 3) (Fin 3) ℂ := G - H_sum
  have hM₁_ψ : ∀ k : Fin 3, M₁ k *ᵥ ψ = ((1 / Real.sqrt 3 : ℝ) : ℂ) • φ := fun k ↦ by
    have h23 : (1 / Real.sqrt 2) * Real.sqrt (2 / 3) = 1 / Real.sqrt 3 := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
      have hs2_ne : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
      field_simp
    ext i
    rw [cyclicKrausMatrix_mulVec, hψ_def]
    have hψ_val : ∀ m : Fin 3,
        (((Real.sqrt (2 / 3) : ℝ) : ℂ) • (![1, 1, 1] : Fin 3 → ℂ)) m =
          ((Real.sqrt (2 / 3) : ℝ) : ℂ) := by
      rw [forall_fin_three]; simp
    rw [hψ_val (i - k), Pi.smul_apply, smul_eq_mul]
    calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * φ i * ((Real.sqrt (2 / 3) : ℝ) : ℂ)
        = (((1 / Real.sqrt 2) * Real.sqrt (2 / 3) : ℝ) : ℂ) * φ i := by push_cast; ring
      _ = ((1 / Real.sqrt 3 : ℝ) : ℂ) * φ i := by rw [h23]
  have hH_quad : ∀ v : Fin 3 → ℂ,
      star v ⬝ᵥ (H_sum *ᵥ v) = ∑ k : Fin 3, star (M₁ k *ᵥ v) ⬝ᵥ (G *ᵥ (M₁ k *ᵥ v)) := fun v ↦ by
    simp only [H_sum, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_conjTranspose, star_star]
  let z₀ : Fin 3 → ℂ := fun i ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * φ i * y₀ i
  let z₁ : Fin 3 → ℂ := fun i ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * φ i * y₁ i
  let z₂ : Fin 3 → ℂ := fun i ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * φ i * y₂ i
  have hy₀_const : ∀ m : Fin 3, y₀ m = ((1 / Real.sqrt 3 : ℝ) : ℂ) := by
    rw [forall_fin_three]; simp [hy₀_def]
  have hMy₀ : ∀ k : Fin 3, M₁ k *ᵥ y₀ = z₀ := fun k ↦ by
    ext i; rw [cyclicKrausMatrix_mulVec, hy₀_const (i - k), ← hy₀_const i]
  have hMy₁0 : M₁ 0 *ᵥ y₁ = z₁ := by
    ext i; rw [cyclicKrausMatrix_mulVec, sub_zero]
  have hMy₁1 : M₁ 1 *ᵥ y₁ = star ω • z₁ := by
    rw [funext_iff, forall_fin_three]
    simp only [M₁, f₁, α₁, cyclicKrausMatrix_mulVec, z₁, hy₁_def, Pi.smul_apply, smul_eq_mul,
      show (0 : Fin 3) - 1 = 2 from rfl, sub_self, show (2 : Fin 3) - 1 = 1 from rfl,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    refine ⟨by ring, ?_, ?_⟩
    · linear_combination -((1 / Real.sqrt 2 : ℝ) : ℂ) * φ 1 * ((1 / Real.sqrt 3 : ℝ) : ℂ) * hω_norm
    · linear_combination -((1 / Real.sqrt 2 : ℝ) : ℂ) * φ 2 *
        ((1 / Real.sqrt 3 : ℝ) : ℂ) * hstarω_sq
  have hMy₁2 : M₁ 2 *ᵥ y₁ = ω • z₁ := by
    rw [funext_iff, forall_fin_three]
    simp only [M₁, f₁, α₁, cyclicKrausMatrix_mulVec, z₁, hy₁_def, Pi.smul_apply, smul_eq_mul,
      show (0 : Fin 3) - 2 = 1 from rfl, show (1 : Fin 3) - 2 = 2 from rfl, sub_self,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    refine ⟨by ring, ?_, ?_⟩
    · linear_combination -((1 / Real.sqrt 2 : ℝ) : ℂ) * φ 1 * ((1 / Real.sqrt 3 : ℝ) : ℂ) * hω_sq
    · linear_combination -((1 / Real.sqrt 2 : ℝ) : ℂ) * φ 2 *
        ((1 / Real.sqrt 3 : ℝ) : ℂ) * hω_mul_star
  have hMy₂0 : M₁ 0 *ᵥ y₂ = z₂ := by
    ext i; rw [cyclicKrausMatrix_mulVec, sub_zero]
  have hMy₂1 : M₁ 1 *ᵥ y₂ = ω • z₂ := by
    rw [funext_iff, forall_fin_three]
    simp only [M₁, f₁, α₁, cyclicKrausMatrix_mulVec, z₂, hy₂_def, Pi.smul_apply, smul_eq_mul,
      show (0 : Fin 3) - 1 = 2 from rfl, sub_self, show (2 : Fin 3) - 1 = 1 from rfl,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    refine ⟨by ring, ?_, ?_⟩
    · linear_combination -((1 / Real.sqrt 2 : ℝ) : ℂ) * φ 1 *
        ((1 / Real.sqrt 3 : ℝ) : ℂ) * hω_mul_star
    · linear_combination -((1 / Real.sqrt 2 : ℝ) : ℂ) * φ 2 * ((1 / Real.sqrt 3 : ℝ) : ℂ) * hω_sq
  have hMy₂2 : M₁ 2 *ᵥ y₂ = star ω • z₂ := by
    rw [funext_iff, forall_fin_three]
    simp only [M₁, f₁, α₁, cyclicKrausMatrix_mulVec, z₂, hy₂_def, Pi.smul_apply, smul_eq_mul,
      show (0 : Fin 3) - 2 = 1 from rfl, show (1 : Fin 3) - 2 = 2 from rfl, sub_self,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    refine ⟨by ring, ?_, ?_⟩
    · linear_combination -((1 / Real.sqrt 2 : ℝ) : ℂ) * φ 1 *
        ((1 / Real.sqrt 3 : ℝ) : ℂ) * hstarω_sq
    · linear_combination -((1 / Real.sqrt 2 : ℝ) : ℂ) * φ 2 * ((1 / Real.sqrt 3 : ℝ) : ℂ) * hω_norm
  have h16 : (1 / Real.sqrt 2) ^ 2 * (1 / Real.sqrt 3) ^ 2 = 1 / 6 := by
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hdot_scale : ∀ (y u z : Fin 3 → ℂ),
      (∀ i, z i = ((1 / Real.sqrt 2 : ℝ) : ℂ) * φ i * (((1 / Real.sqrt 3 : ℝ) : ℂ) * u i)) →
      (‖star y ⬝ᵥ z‖ ^ 2 : ℝ) = (1 / 6 : ℝ) * ‖∑ i : Fin 3, star (y i) * u i * φ i‖ ^ 2 :=
    fun y u z hz ↦ by
      have hfactor : star y ⬝ᵥ z = (((1 / Real.sqrt 2) * (1 / Real.sqrt 3) : ℝ) : ℂ) *
          ∑ i : Fin 3, star (y i) * u i * φ i := by
        simp only [dotProduct, Pi.star_apply, hz, Finset.mul_sum, Complex.ofReal_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfactor, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, h16]
  have hz₁_def : ∀ i, z₁ i =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * φ i * (((1 / Real.sqrt 3 : ℝ) : ℂ) * ![1, ω, star ω] i) :=
    fun i ↦ by simp only [z₁, hy₁_def, Pi.smul_apply, smul_eq_mul]
  have hz₂_def : ∀ i, z₂ i =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * φ i * (((1 / Real.sqrt 3 : ℝ) : ℂ) * ![1, star ω, ω] i) :=
    fun i ↦ by simp only [z₂, hy₂_def, Pi.smul_apply, smul_eq_mul]
  have hz₀_quad : star z₀ ⬝ᵥ (G *ᵥ z₀) = (1 / 6 : ℂ) := by
    have hz₀_eq : z₀ = (((1 / Real.sqrt 2) * (1 / Real.sqrt 3) : ℝ) : ℂ) • φ := by
      ext i; simp only [z₀, hy₀_const, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring
    rw [hz₀_eq, Matrix.mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, (norm_ketVec_eq_one_iff c φ).mp hφ, mul_one, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, mul_pow, h16]
    push_cast; rfl
  have hz₁_quad : RCLike.re (3 * (star z₁ ⬝ᵥ (G *ᵥ z₁))) ≤ 1 := by
    have h0 : ‖star y₀ ⬝ᵥ z₁‖ ^ 2 = (1 / 6 : ℝ) * ‖star y₂ ⬝ᵥ φ‖ ^ 2 := by
      rw [hdot_scale y₀ ![1, ω, star ω] z₁ hz₁_def]
      congr 3
      simp only [hy₀_def, hy₂_def, dotProduct, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, star_one,
        star_star, hstar_s3]
      ring
    have h1 : ‖star y₁ ⬝ᵥ z₁‖ ^ 2 = (1 / 6 : ℝ) * ‖star y₀ ⬝ᵥ φ‖ ^ 2 := by
      rw [hdot_scale y₁ ![1, ω, star ω] z₁ hz₁_def]
      congr 3
      simp only [hy₁_def, hy₀_def, dotProduct, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, star_one,
        star_star, hstar_s3]
      linear_combination ((1 / Real.sqrt 3 : ℝ) : ℂ) * (φ 1 * hω_norm + φ 2 * hω_mul_star)
    have h2 : ‖star y₂ ⬝ᵥ z₁‖ ^ 2 = (1 / 6 : ℝ) * ‖star y₁ ⬝ᵥ φ‖ ^ 2 := by
      rw [hdot_scale y₂ ![1, ω, star ω] z₁ hz₁_def]
      congr 3
      simp only [hy₂_def, hy₁_def, dotProduct, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, star_one,
        star_star, hstar_s3]
      linear_combination ((1 / Real.sqrt 3 : ℝ) : ℂ) * (φ 1 * hω_sq + φ 2 * hstarω_sq)
    rw [hG_quad z₁, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul]
    simp only [RCLike.re_to_complex, Complex.ofReal_re, h0, h1, h2]
    linarith [sq_nonneg ‖star y₁ ⬝ᵥ φ‖, sq_nonneg ‖star y₂ ⬝ᵥ φ‖]
  have hz₂_quad : RCLike.re (3 * (star z₂ ⬝ᵥ (G *ᵥ z₂))) ≤ 3 / 2 := by
    have h0 : ‖star y₀ ⬝ᵥ z₂‖ ^ 2 = (1 / 6 : ℝ) * ‖star y₁ ⬝ᵥ φ‖ ^ 2 := by
      rw [hdot_scale y₀ ![1, star ω, ω] z₂ hz₂_def]
      congr 3
      simp only [hy₀_def, hy₁_def, dotProduct, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, star_one,
        star_star, hstar_s3]
      ring
    have h1 : ‖star y₁ ⬝ᵥ z₂‖ ^ 2 = (1 / 6 : ℝ) * ‖star y₂ ⬝ᵥ φ‖ ^ 2 := by
      rw [hdot_scale y₁ ![1, star ω, ω] z₂ hz₂_def]
      congr 3
      simp only [hy₁_def, hy₂_def, dotProduct, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, star_one,
        star_star, hstar_s3]
      linear_combination ((1 / Real.sqrt 3 : ℝ) : ℂ) * (φ 1 * hstarω_sq + φ 2 * hω_sq)
    have h2 : ‖star y₂ ⬝ᵥ z₂‖ ^ 2 = (1 / 6 : ℝ) * ‖star y₀ ⬝ᵥ φ‖ ^ 2 := by
      rw [hdot_scale y₂ ![1, star ω, ω] z₂ hz₂_def]
      congr 3
      simp only [hy₂_def, hy₀_def, dotProduct, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, star_one,
        star_star, hstar_s3]
      linear_combination ((1 / Real.sqrt 3 : ℝ) : ℂ) * (φ 1 * hω_mul_star + φ 2 * hω_norm)
    rw [hG_quad z₂, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul]
    simp only [RCLike.re_to_complex, Complex.ofReal_re, h0, h1, h2]
    linarith [sq_nonneg ‖star y₁ ⬝ᵥ φ‖, sq_nonneg ‖star y₂ ⬝ᵥ φ‖]
  have hRH : R.IsHermitian := by
    refine (isHermitian_superpositionGramMatrix c).sub ?_
    change H_sumᴴ = H_sum
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (isHermitian_superpositionGramMatrix c).eq, Matrix.mul_assoc]
  have hRpsd : R.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hRH fun v ↦ ?_
    have hv_decomp : v = (star y₀ ⬝ᵥ v) • y₀ + (star y₁ ⬝ᵥ v) • y₁ + (star y₂ ⬝ᵥ v) • y₂ := by
      have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M *ᵥ v) hsum_y
      simpa only [Matrix.add_mulVec, Matrix.one_mulVec, vecMulVec_star_mulVec] using h1.symm
    set a₀ := star y₀ ⬝ᵥ v
    set a₁ := star y₁ ⬝ᵥ v
    set a₂ := star y₂ ⬝ᵥ v
    have hM0v : M₁ 0 *ᵥ v = a₀ • z₀ + a₁ • z₁ + a₂ • z₂ := by
      conv_lhs => rw [hv_decomp]
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hMy₀ 0, hMy₁0, hMy₂0]
    have hM1v : M₁ 1 *ᵥ v = a₀ • z₀ + star ω • (a₁ • z₁) + ω • (a₂ • z₂) := by
      conv_lhs => rw [hv_decomp]
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hMy₀ 1, hMy₁1, hMy₂1, smul_comm a₁ (star ω) z₁, smul_comm a₂ ω z₂]
    have hM2v : M₁ 2 *ᵥ v = a₀ • z₀ + ω • (a₁ • z₁) + star ω • (a₂ • z₂) := by
      conv_lhs => rw [hv_decomp]
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hMy₀ 2, hMy₁2, hMy₂2, smul_comm a₁ ω z₁, smul_comm a₂ (star ω) z₂]
    have hsmul_quad : ∀ (a : ℂ) (z : Fin 3 → ℂ),
        star (a • z) ⬝ᵥ (G *ᵥ (a • z)) = ((‖a‖ ^ 2 : ℝ) : ℂ) * (star z ⬝ᵥ (G *ᵥ z)) := fun a z ↦ by
      rw [Matrix.mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, mul_star_self_eq_ofReal_norm_sq]
    have hH_v : star v ⬝ᵥ (H_sum *ᵥ v) =
        (1 / 2 : ℂ) * ((‖a₀‖ ^ 2 : ℝ) : ℂ) +
          ((‖a₁‖ ^ 2 : ℝ) : ℂ) * (3 * (star z₁ ⬝ᵥ (G *ᵥ z₁))) +
          ((‖a₂‖ ^ 2 : ℝ) : ℂ) * (3 * (star z₂ ⬝ᵥ (G *ᵥ z₂))) := by
      rw [hH_quad v, Fin.sum_univ_three, hM0v, hM1v, hM2v,
        dft_orbit_quad_sum hω_norm hω_sq hstarω_sq hω_sum,
        hsmul_quad, hsmul_quad, hsmul_quad, hz₀_quad]
      ring
    have hR_re : 0 ≤ RCLike.re (star v ⬝ᵥ (R *ᵥ v)) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, hG_quad v, hH_v,
        show (1 / 2 : ℂ) * ((‖a₀‖ ^ 2 : ℝ) : ℂ) = (((1 / 2 : ℝ) * ‖a₀‖ ^ 2 : ℝ) : ℂ) by
          push_cast; ring]
      simp only [RCLike.re_to_complex, Complex.ofReal_re, Complex.add_re, Complex.re_ofReal_mul]
      have hre_z1 : (3 * (star z₁ ⬝ᵥ (G *ᵥ z₁))).re ≤ 1 := hz₁_quad
      have hre_z2 : (3 * (star z₂ ⬝ᵥ (G *ᵥ z₂))).re ≤ 3 / 2 := hz₂_quad
      nlinarith [sq_nonneg ‖a₁‖, sq_nonneg ‖a₂‖]
    exact Complex.nonneg_iff.mpr ⟨hR_re, (hRH.im_star_dotProduct_mulVec_self v).symm⟩
  have hR_ψ : R *ᵥ ψ = 0 := by
    refine hRpsd.mulVec_eq_zero_of_re_dotProduct_eq_zero ?_
    rw [Matrix.sub_mulVec, dotProduct_sub, (norm_ketVec_eq_one_iff c ψ).mp hnorm_ψ, hH_quad ψ]
    have hterm : ∀ k : Fin 3, star (M₁ k *ᵥ ψ) ⬝ᵥ (G *ᵥ (M₁ k *ᵥ ψ)) = (1 / 3 : ℂ) := fun k ↦ by
      rw [hM₁_ψ k, Matrix.mulVec_smul, star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, (norm_ketVec_eq_one_iff c φ).mp hφ, mul_one, Complex.star_def,
        Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, div_pow, one_pow,
        Real.sq_sqrt (by norm_num)]
      push_cast; rfl
    simp_rw [hterm, Fin.sum_univ_three]
    norm_num
  obtain ⟨F, hF_supp, hF_zero, hF_sum⟩ :=
    exists_s2_matrices_of_posSemidef_mulVec_zero hc_norm hRpsd hR_ψ
  let ι := Fin 3 ⊕ Fin 3
  let f : ι → Fin 3 → Fin 3 := Sum.elim f₁ (fun m _ ↦ m)
  let α : ι → Fin 3 → ℂ := Sum.elim α₁ (fun m j ↦ F m m j)
  let K₀ : ι → (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) := fun idx ↦
    ∑ k : Fin 3, α idx k •
      (InnerProductSpace.rankOne ℂ (c (f idx k)) (dualBasis c hc_li hc_span k) :
        EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))
  have hK₀_basis : ∀ idx j, K₀ idx (c j) = α idx j • c (f idx j) := fun idx j ↦ by simp [K₀]
  have hM_inr : ∀ m : Fin 3, freeKrausMatrix (f (Sum.inr m)) (α (Sum.inr m)) = F m := fun m ↦
    (s2_eq_freeKrausMatrix (hF_supp m)).symm
  have htp₀ : QuantumInformation.IsTracePreservingKraus K₀ := by
    rw [isTracePreservingKraus_iff_matrix c hc_span K₀ f α hK₀_basis, Fintype.sum_sum_type]
    simp_rw [hM_inr]
    change H_sum + ∑ x : Fin 3, (F x)ᴴ * G * F x = G
    rw [hF_sum, add_sub_cancel]
  refine superpositionConvertible_of_fintype K₀ ⟨htp₀, fun idx ↦ ⟨f idx, α idx, hK₀_basis idx⟩⟩ ?_
  rw [QuantumInformation.krausApply_rankOne, Fintype.sum_sum_type]
  have hsum_inr :
      (∑ m : Fin 3, ketBra (K₀ (Sum.inr m) (ketVec c ψ)) (K₀ (Sum.inr m) (ketVec c ψ))) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      rw [ketVec_freeKrausMatrix_mulVec c (K₀ (Sum.inr m)) _ _ (hK₀_basis (Sum.inr m)),
        hM_inr m, hF_zero m, ketVec_zero]
      ext z; simp [ketBra]
  rw [hsum_inr, add_zero]
  have hterm : ∀ k : Fin 3,
      ketBra (K₀ (Sum.inl k) (ketVec c ψ)) (K₀ (Sum.inl k) (ketVec c ψ)) =
        ((1 / 3 : ℝ) : ℂ) • ketBra (ketVec c φ) (ketVec c φ) := fun k ↦ by
    rw [ketVec_freeKrausMatrix_mulVec c (K₀ (Sum.inl k)) _ _ (hK₀_basis (Sum.inl k))]
    change ketBra (ketVec c (M₁ k *ᵥ ψ)) (ketVec c (M₁ k *ᵥ ψ)) = _
    rw [hM₁_ψ k, ketVec_smul, ketBra_smul_self, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  simp_rw [hterm, Fin.sum_univ_three, ← add_smul]
  norm_num

/-- Discrete-Fourier-eigenbasis qutrit counterexample: there exists a normalized linearly
independent spanning basis `c : Fin 3 → EuclideanSpace ℂ (Fin 3)` whose Gram matrix has distinct
eigenvalues `1 / 2`, `1`, and `3 / 2` along the discrete Fourier eigenvectors `y₀, y₁, y₂` such
that `ψ = √(2 / 3) • (1, 1, 1)` is a normalized minimum-eigenvalue eigenvector with uniform
majorization vector `1 / 3`; `c` admits no uniform-protocol maximal state, yet `ψ` is both a
pure-state and a mixed-state maximal superposition state under general superposition-free channels.
-/
theorem qutrit_dft_nondegenerate_counterexample :
    let ω : ℂ := (-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
    let y₀ : Fin 3 → ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, 1, 1]
    let y₁ : Fin 3 → ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, ω, star ω]
    let y₂ : Fin 3 → ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, star ω, ω]
    let ψ : Fin 3 → ℂ := ((Real.sqrt (2 / 3) : ℝ) : ℂ) • ![1, 1, 1]
    ∃ c : Fin 3 → EuclideanSpace ℂ (Fin 3),
      (∀ i, ‖c i‖ = 1) ∧ LinearIndependent ℂ c ∧ Submodule.span ℂ (Set.range c) = ⊤ ∧
      ‖ketVec c ψ‖ = 1 ∧ (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 / 2 ∧
      superpositionGramMatrix c *ᵥ ψ =
        ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ ∧
      (∀ i : Fin 3, majorizationVec (superpositionGramMatrix c) ψ i = (1 / 3 : ℂ)) ∧
      superpositionGramMatrix c *ᵥ y₀ = (1 / 2 : ℂ) • y₀ ∧
      superpositionGramMatrix c *ᵥ y₁ = (1 : ℂ) • y₁ ∧
      superpositionGramMatrix c *ᵥ y₂ = (3 / 2 : ℂ) • y₂ ∧
      (∀ φ : Fin 3 → ℂ, ¬ IsUniformProtocolMaximal c φ) ∧
      IsMaximalSuperpositionState c ψ ∧
      IsMixedMaximalSuperpositionState c ψ := by
  intro ω y₀ y₁ y₂ ψ
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs3_sq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hs3_mul : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = 1 / 3 := by rwa [← sq]
  have hω_star : star ω = (-1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    simp only [ω, Complex.star_def, map_add, map_neg, map_div₀, map_one, map_ofNat, map_mul,
      Complex.conj_ofReal, Complex.conj_I]; ring
  have hω_norm : star ω * ω = 1 := by
    rw [hω_star]; dsimp [ω]; push_cast
    calc ((-1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I) *
          ((-1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I)
        = 1 / 4 - (Real.sqrt 3 : ℂ) ^ 2 / 4 * Complex.I ^ 2 := by ring
      _ = 1 := by rw [hs3, Complex.I_sq]; ring
  have hω_mul_star : ω * star ω = 1 := by rw [mul_comm, hω_norm]
  have hω_sum : 1 + ω + star ω = 0 := by rw [hω_star]; dsimp [ω]; ring
  have hω_sq : ω * ω = star ω := by
    rw [hω_star]; dsimp [ω]; push_cast
    calc ((-1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I) *
          ((-1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I)
        = 1 / 4 + (Real.sqrt 3 : ℂ) ^ 2 / 4 * Complex.I ^ 2 -
            (Real.sqrt 3 : ℂ) / 2 * Complex.I := by ring
      _ = (-1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I := by rw [hs3, Complex.I_sq]; ring
  have hstarω_sq : star ω * star ω = ω := by
    simpa only [star_mul, star_star] using congrArg star hω_sq
  have hy_ortho : Orthonormal ℂ
      (![WithLp.toLp 2 y₀, WithLp.toLp 2 y₁, WithLp.toLp 2 y₂] :
        Fin 3 → EuclideanSpace ℂ (Fin 3)) := by
    rw [orthonormal_iff_ite, forall_fin_three]
    simp only [forall_fin_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, ↓reduceIte,
      y₀, y₁, y₂, inner_toLp_smul_ofReal, hs3_mul]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · rw [star_one]; push_cast; ring
    · rw [star_one]; linear_combination ((1 / 3 : ℝ) : ℂ) * hω_sum
    · rw [star_one]; linear_combination ((1 / 3 : ℝ) : ℂ) * hω_sum
    · rw [star_one, star_star]; linear_combination ((1 / 3 : ℝ) : ℂ) * hω_sum
    · rw [star_one, star_star, one_mul, hω_norm, hω_mul_star]; push_cast; ring
    · rw [star_one, star_star, one_mul, hstarω_sq, hω_sq]
      linear_combination ((1 / 3 : ℝ) : ℂ) * hω_sum
    · rw [star_one, star_star]; linear_combination ((1 / 3 : ℝ) : ℂ) * hω_sum
    · rw [star_one, star_star, one_mul, hω_sq, hstarω_sq]
      linear_combination ((1 / 3 : ℝ) : ℂ) * hω_sum
    · rw [star_one, star_star, one_mul, hω_mul_star, hω_norm]; push_cast; ring
  have hy_lp : ∀ k : Fin 3, WithLp.toLp 2 (![y₀, y₁, y₂] k) =
      ![WithLp.toLp 2 y₀, WithLp.toLp 2 y₁, WithLp.toLp 2 y₂] k := fun k ↦ by fin_cases k <;> rfl
  have hy_dot : ∀ i j : Fin 3,
      star (![y₀, y₁, y₂] i) ⬝ᵥ (![y₀, y₁, y₂] j) = if i = j then 1 else 0 := fun i j ↦ by
    have hdot_eq : star (![y₀, y₁, y₂] i) ⬝ᵥ (![y₀, y₁, y₂] j) =
        ⟪(WithLp.toLp 2 (![y₀, y₁, y₂] i) : EuclideanSpace ℂ (Fin 3)),
          WithLp.toLp 2 (![y₀, y₁, y₂] j)⟫_ℂ := by
      simp [PiLp.inner_apply, dotProduct, RCLike.inner_apply, mul_comm]
    rw [hdot_eq, hy_lp i, hy_lp j, orthonormal_iff_ite.mp hy_ortho i j]
  have hy00 : star y₀ ⬝ᵥ y₀ = 1 := hy_dot 0 0
  have hy11 : star y₁ ⬝ᵥ y₁ = 1 := hy_dot 1 1
  have hy22 : star y₂ ⬝ᵥ y₂ = 1 := hy_dot 2 2
  have hy10 : star y₁ ⬝ᵥ y₀ = 0 := hy_dot 1 0
  have hy20 : star y₂ ⬝ᵥ y₀ = 0 := hy_dot 2 0
  have hy01 : star y₀ ⬝ᵥ y₁ = 0 := hy_dot 0 1
  have hy21 : star y₂ ⬝ᵥ y₁ = 0 := hy_dot 2 1
  have hy02 : star y₀ ⬝ᵥ y₂ = 0 := hy_dot 0 2
  have hy12 : star y₁ ⬝ᵥ y₂ = 0 := hy_dot 1 2
  have hsum_y : Matrix.vecMulVec y₀ (star y₀) + Matrix.vecMulVec y₁ (star y₁) +
      Matrix.vecMulVec y₂ (star y₂) = 1 := by
    simpa only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, WithLp.ofLp_toLp] using
      sum_vecMulVec_of_orthonormal hy_ortho
  let G : Matrix (Fin 3) (Fin 3) ℂ :=
    (1 / 2 : ℂ) • Matrix.vecMulVec y₀ (star y₀) +
    (1 : ℂ) • Matrix.vecMulVec y₁ (star y₁) +
    (3 / 2 : ℂ) • Matrix.vecMulVec y₂ (star y₂)
  have hGy₀ : G *ᵥ y₀ = (1 / 2 : ℂ) • y₀ := by
    simp [G, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_star_mulVec, hy00, hy10, hy20]
  have hGy₁ : G *ᵥ y₁ = (1 : ℂ) • y₁ := by
    simp [G, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_star_mulVec, hy01, hy11, hy21]
  have hGy₂ : G *ᵥ y₂ = (3 / 2 : ℂ) • y₂ := by
    simp [G, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_star_mulVec, hy02, hy12, hy22]
  have hGH : G.IsHermitian := by
    ext i j
    simp only [G, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, star_add, star_mul, star_div₀, star_one,
      star_ofNat, star_star]; ring
  have hproj : ∀ (v y : Fin 3 → ℂ),
      star v ⬝ᵥ (Matrix.vecMulVec y (star y) *ᵥ v) = ((‖star y ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := fun v y ↦ by
    rw [vecMulVec_star_mulVec, dotProduct_smul, smul_eq_mul]
    have hconj : star v ⬝ᵥ y = star (star y ⬝ᵥ v) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
    rw [hconj, mul_star_self_eq_ofReal_norm_sq]
  have hG_quad : ∀ v : Fin 3 → ℂ,
      star v ⬝ᵥ (G *ᵥ v) =
        (((1 / 2 : ℝ) * ‖star y₀ ⬝ᵥ v‖ ^ 2 + ‖star y₁ ⬝ᵥ v‖ ^ 2 +
          (3 / 2 : ℝ) * ‖star y₂ ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := fun v ↦ by
    simp only [G, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hproj]; push_cast; ring
  have hG_ge : ∀ v : Fin 3 → ℂ,
      (1 / 2 : ℝ) * (∑ i : Fin 3, ‖v i‖ ^ 2) ≤ RCLike.re (star v ⬝ᵥ (G *ᵥ v)) := fun v ↦ by
    have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ star v ⬝ᵥ (M *ᵥ v)) hsum_y
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, hproj] at h1
    have hv_dot : star v ⬝ᵥ v = ((∑ i : Fin 3, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, star_mul_self_eq_ofReal_norm_sq, Complex.ofReal_sum]
    rw [hv_dot, ← Complex.ofReal_add, ← Complex.ofReal_add] at h1
    have hsum_proj : ‖star y₀ ⬝ᵥ v‖ ^ 2 + ‖star y₁ ⬝ᵥ v‖ ^ 2 + ‖star y₂ ⬝ᵥ v‖ ^ 2 =
        ∑ i : Fin 3, ‖v i‖ ^ 2 := Complex.ofReal_injective h1
    rw [hG_quad v]; simp only [RCLike.re_to_complex, Complex.ofReal_re, ← hsum_proj]
    nlinarith [sq_nonneg ‖star y₀ ⬝ᵥ v‖, sq_nonneg ‖star y₁ ⬝ᵥ v‖, sq_nonneg ‖star y₂ ⬝ᵥ v‖]
  have hGpd : G.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hGH fun v hv ↦ ?_
    have hv_pos : 0 < ∑ i : Fin 3, ‖v i‖ ^ 2 := by
      by_contra hle; push Not at hle
      exact hv (funext fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp
          (le_antisymm hle (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)) i (Finset.mem_univ i))))
    exact Complex.pos_iff.mpr ⟨(mul_pos (by norm_num) hv_pos).trans_le (hG_ge v),
      (hGH.im_star_dotProduct_mulVec_self v).symm⟩
  have hG_diag : ∀ k : Fin 3, G k k = 1 := by
    rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
      simp only [G, y₀, y₁, y₂, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        vecMulVec_smul_ofReal_diag, hs3_sq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, star_one, star_star, mul_one,
        hω_mul_star, hω_norm] <;> { push_cast; ring }
  obtain ⟨c, hc_norm, hc_li, hc_span, hgram⟩ := exists_basis_of_posDef_diag_eq_one hGpd hG_diag
  have hmin : (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 / 2 := by
    rw [(isHermitian_superpositionGramMatrix c).minEigenvalue_congr hgram hGH]
    exact minEigenvalue_eq_of_eig_and_ge hGH hy00 (by simpa using hGy₀) hG_ge
  have hψ_y₀ : ψ = ((Real.sqrt 2 : ℝ) : ℂ) • y₀ := by
    ext i; simp only [ψ, y₀, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
    congr 1; rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_one_div]
  have heig_ψ : superpositionGramMatrix c *ᵥ ψ =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • ψ := by
    rw [hmin, hgram, hψ_y₀, Matrix.mulVec_smul, hGy₀, smul_comm]; push_cast; rfl
  have hψ_apply : ∀ i : Fin 3, ψ i = ((Real.sqrt (2 / 3) : ℝ) : ℂ) := by
    rw [forall_fin_three]; simp [ψ]
  have hmaj_ψ : ∀ i : Fin 3, majorizationVec (superpositionGramMatrix c) ψ i = (1 / 3 : ℂ) :=
    fun i ↦ by
      rw [majorizationVec_apply, heig_ψ, hmin, Pi.smul_apply, smul_eq_mul, hψ_apply i,
        Complex.star_def, Complex.conj_ofReal]
      have hsq23 : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 :=
        Real.mul_self_sqrt (by norm_num)
      rw [show (((1 / 2 : ℝ) : ℂ) * ((Real.sqrt (2 / 3) : ℝ) : ℂ)) =
            ((1 / 2 * Real.sqrt (2 / 3) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_mul,
          show Real.sqrt (2 / 3) * (1 / 2 * Real.sqrt (2 / 3)) = 1 / 3 by nlinarith [hsq23]]
      push_cast; ring
  have hnorm_ψ : ‖ketVec c ψ‖ = 1 := by
    rw [norm_ketVec_eq_one_iff, ← sum_majorizationVec_eq_dotProduct, Fin.sum_univ_three,
      hmaj_ψ 0, hmaj_ψ 1, hmaj_ψ 2]; norm_num
  have hno_max : ∀ φ : Fin 3 → ℂ, ¬ IsUniformProtocolMaximal c φ := fun φ hmax ↦ by
    obtain ⟨u, r, hu, _, hr_le, hgram_eq, _⟩ :=
      (isUniformProtocolMaximal_iff_equiangularPhaseGram (by norm_num : 2 ≤ 3) c hc_norm hc_li
        hc_span φ).mp hmax
    have hG_eq : G = equiangularPhaseGram u r := hgram.symm.trans hgram_eq
    have hr_val : 1 + 2 * r = 1 / 2 := by
      have h1 := (isHermitian_superpositionGramMatrix c).minEigenvalue_congr hgram_eq
        (equiangularPhaseGram_isHermitian u r)
      rw [hmin, equiangularPhaseGram_minEigenvalue hu hr_le] at h1; linarith
    have hy2_norm : ∑ i : Fin 3, ‖y₂ i‖ ^ 2 = 1 := Complex.ofReal_injective (by
      simpa only [dotProduct, Pi.star_apply, star_mul_self_eq_ofReal_norm_sq, Complex.ofReal_sum,
        Complex.ofReal_one] using hy22)
    have hquad_le := equiangularPhaseGram_quad_le hu hr_le y₂
    rw [← hG_eq, hGy₂, dotProduct_smul, hy22, smul_eq_mul, mul_one, hy2_norm, mul_one] at hquad_le
    have hre32 : RCLike.re (3 / 2 : ℂ) = (3 / 2 : ℝ) := by norm_num
    linarith
  have hpmax_ψ : IsMaximalSuperpositionState c ψ :=
    ⟨hnorm_ψ, fun φ hφ ↦ dft_cyclic_superpositionConvertible hc_norm hc_li hc_span hω_norm hω_sq
      hstarω_sq hω_sum rfl rfl rfl rfl hsum_y (fun v ↦ hgram ▸ hG_quad v) hnorm_ψ hφ⟩
  exact ⟨c, hc_norm, hc_li, hc_span, hnorm_ψ, hmin, heig_ψ, hmaj_ψ,
    hgram ▸ hGy₀, hgram ▸ hGy₁, hgram ▸ hGy₂, hno_max, hpmax_ψ,
    hpmax_ψ.isMixedMaximalSuperpositionState hc_span⟩

/-- Non-unit-diagonal spectral counterexample: for the standard orthonormal basis `x` of
`EuclideanSpace ℂ (Fin 3)` and `lam₁ = 1 / 2 ∈ (0, 1)` with `lam₂ = lam₃ = (3 - lam₁) / 2 = 5 / 4`,
the spectral matrix `G = lam₁ x₀ x₀ᴴ + lam₂ x₁ x₁ᴴ + lam₃ x₂ x₂ᴴ` has diagonal entry
`G 0 0 = 1 / 2 ≠ 1` and therefore is not the Gram matrix of any normalized qutrit family. -/
theorem qutrit_eq47_non_unit_diag_counterexample :
    let x : Fin 3 → EuclideanSpace ℂ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℂ
    let lam₁ : ℝ := 1 / 2
    let lam₂ : ℝ := (3 - lam₁) / 2
    let lam₃ : ℝ := (3 - lam₁) / 2
    let G : Matrix (Fin 3) (Fin 3) ℂ :=
      (lam₁ : ℂ) • Matrix.vecMulVec (x 0).ofLp (star (x 0).ofLp) +
      (lam₂ : ℂ) • Matrix.vecMulVec (x 1).ofLp (star (x 1).ofLp) +
      (lam₃ : ℂ) • Matrix.vecMulVec (x 2).ofLp (star (x 2).ofLp)
    Orthonormal ℂ x ∧ 0 < lam₁ ∧ lam₁ < 1 ∧ G 0 0 = (1 / 2 : ℂ) ∧ G 0 0 ≠ 1 ∧
      ¬ ∃ c : Fin 3 → EuclideanSpace ℂ (Fin 3),
        (∀ i, ‖c i‖ = 1) ∧ superpositionGramMatrix c = G := by
  intro x lam₁ lam₂ lam₃ G
  have hG00 : G 0 0 = (1 / 2 : ℂ) := by
    simp [G, x, lam₁, lam₂, lam₃, EuclideanSpace.basisFun_apply, Matrix.vecMulVec_apply]
  refine ⟨(EuclideanSpace.basisFun (Fin 3) ℂ).orthonormal, by norm_num, by norm_num, hG00,
    by rw [hG00]; norm_num, ?_⟩
  rintro ⟨c, hc, hgram⟩
  have h1 : G 0 0 = 1 := by rw [← hgram, superpositionGramMatrix_diag_eq_one c hc 0]
  rw [hG00] at h1; norm_num at h1

/-! ### Qutrit Eigenvalue Degeneracy and Gram Spectral Parametrization -/

/-- Any normalized linearly independent spanning qutrit basis `c : Fin 3 → H` that admits a
uniform-protocol maximal state has minimum Gram eigenvalue `lam₁ ∈ (0, 1]`, maximum Gram eigenvalue
`(3 - lam₁) / 2`, and two-fold degenerate eigenvalue spectrum
`(lam₁, (3 - lam₁) / 2, (3 - lam₁) / 2)` up to a permutation of `Fin 3`. -/
theorem qutrit_uniformProtocolMaximal_degeneracy
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (c : Fin 3 → H) (hc : ∀ i, ‖c i‖ = 1) (hc_li : LinearIndependent ℂ c)
    (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    (hmax : ∃ ψ : Fin 3 → ℂ, IsUniformProtocolMaximal c ψ) :
    let hG := isHermitian_superpositionGramMatrix c
    let lam₁ := hG.minEigenvalue
    (0 < lam₁ ∧ lam₁ ≤ 1) ∧ hG.maxEigenvalue = (3 - lam₁) / 2 ∧
      ∃ σ : Equiv.Perm (Fin 3), hG.eigenvalues ∘ σ = ![lam₁, (3 - lam₁) / 2, (3 - lam₁) / 2] := by
  intro hG lam₁
  obtain ⟨ψ, hψ⟩ := hmax
  obtain ⟨u, r, hu, hr_gt, hr_le, hgram, _⟩ :=
    (isUniformProtocolMaximal_iff_equiangularPhaseGram (by norm_num : 2 ≤ 3) c hc hc_li hc_span
      ψ).mp hψ
  set G := superpositionGramMatrix c
  have hlam_eq : lam₁ = 1 + 2 * r := by
    change hG.minEigenvalue = 1 + 2 * r
    rw [hG.minEigenvalue_congr hgram (equiangularPhaseGram_isHermitian u r),
      equiangularPhaseGram_minEigenvalue hu hr_le]; ring
  have hr_gt' : -1 / 2 < r := by linarith
  have hlam_bounds : 0 < lam₁ ∧ lam₁ ≤ 1 := ⟨by linarith, by linarith⟩
  have hmax_le : hG.maxEigenvalue ≤ (3 - lam₁) / 2 := by
    obtain ⟨k, hk⟩ := hG.isGreatest_range_eigenvalues_maxEigenvalue.1
    obtain ⟨hv_norm, hquad⟩ := eigenvectorBasis_quad_eq hG k
    have hq := equiangularPhaseGram_quad_le hu hr_le (hG.eigenvectorBasis k)
    rw [← hgram, hv_norm, mul_one, hquad, hk] at hq; linarith
  have htr : ∑ k : Fin 3, hG.eigenvalues k = 3 := by
    have htr_c : G.trace = ∑ k : Fin 3, (hG.eigenvalues k : ℂ) := hG.trace_eq_sum_eigenvalues
    have htr_3 : G.trace = 3 := by
      rw [Matrix.trace, Fin.sum_univ_three]
      simp only [Matrix.diag_apply, G, superpositionGramMatrix_diag_eq_one c hc]; norm_num
    rw [htr_3, ← Complex.ofReal_sum] at htr_c
    exact Complex.ofReal_injective (by simpa using htr_c.symm)
  obtain ⟨k₀, hk₀⟩ := hG.isLeast_range_eigenvalues_minEigenvalue.1
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 k₀
  have hsum_σ : ∑ m : Fin 3, hG.eigenvalues (σ m) = 3 :=
    (Equiv.sum_comp σ hG.eigenvalues).trans htr
  rw [Fin.sum_univ_three] at hsum_σ
  have hσ0 : hG.eigenvalues (σ 0) = lam₁ := by simp [σ, lam₁, hk₀]
  have hσ1_le : hG.eigenvalues (σ 1) ≤ hG.maxEigenvalue := hG.eigenvalues_le_maxEigenvalue (σ 1)
  have hσ2_le : hG.eigenvalues (σ 2) ≤ hG.maxEigenvalue := hG.eigenvalues_le_maxEigenvalue (σ 2)
  have hmax_eq : hG.maxEigenvalue = (3 - lam₁) / 2 := by linarith
  have hσ1_eq : hG.eigenvalues (σ 1) = (3 - lam₁) / 2 := by linarith
  have hσ2_eq : hG.eigenvalues (σ 2) = (3 - lam₁) / 2 := by linarith
  refine ⟨hlam_bounds, hmax_eq, σ, ?_⟩
  ext m; fin_cases m <;> simp [Function.comp_apply, hσ0, hσ1_eq, hσ2_eq]

private lemma spectral_sum_eq_equiangularPhaseGram {u : Fin 3 → ℂ} (hu : ∀ i, ‖u i‖ = 1)
    (lam₁ : ℝ) :
    let v : Fin 3 → ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ) • u
    (lam₁ : ℂ) • Matrix.vecMulVec v (star v) +
        (((3 - lam₁) / 2 : ℝ) : ℂ) • (1 - Matrix.vecMulVec v (star v)) =
      equiangularPhaseGram u ((lam₁ - 1) / 2) := by
  intro v
  have hs3_sq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hv_outer : Matrix.vecMulVec v (star v) =
      ((1 / 3 : ℝ) : ℂ) • Matrix.vecMulVec u (star u) := by
    ext i j
    simp only [v, Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.star_apply, Pi.smul_apply,
      smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal, ← hs3_sq, Complex.ofReal_pow]
    ring
  rw [hv_outer, equiangularPhaseGram_eq_add_vecMulVec hu ((lam₁ - 1) / 2)]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast; ring

/-- Exact spectral parametrization of nontrivial qutrit Gram matrices admitting a uniform-protocol
maximal state: a matrix `G : Matrix (Fin 3) (Fin 3) ℂ` is the Gram matrix `G ≠ 1` of a normalized
linearly independent spanning qutrit basis `c : Fin 3 → EuclideanSpace ℂ (Fin 3)` admitting a
uniform-protocol maximal state if and only if `G = lam₁ x₀ x₀ᴴ + ((3 - lam₁) / 2) (x₁ x₁ᴴ + x₂ x₂ᴴ)`
for some orthonormal family `x : Fin 3 → EuclideanSpace ℂ (Fin 3)` whose first vector has uniform
entrywise modulus `‖(x 0).ofLp k‖ = 1 / √3` and some minimum eigenvalue `lam₁ ∈ (0, 1)`. -/
theorem qutrit_gram_spectral_parametrization (G : Matrix (Fin 3) (Fin 3) ℂ) :
    (∃ (c : Fin 3 → EuclideanSpace ℂ (Fin 3)) (ψ : Fin 3 → ℂ),
      (∀ i, ‖c i‖ = 1) ∧ LinearIndependent ℂ c ∧ Submodule.span ℂ (Set.range c) = ⊤ ∧
      superpositionGramMatrix c = G ∧ G ≠ 1 ∧ IsUniformProtocolMaximal c ψ) ↔
    ∃ (x : Fin 3 → EuclideanSpace ℂ (Fin 3)) (lam₁ : ℝ),
      Orthonormal ℂ x ∧ (∀ k : Fin 3, ‖(x 0).ofLp k‖ = 1 / Real.sqrt 3) ∧
      0 < lam₁ ∧ lam₁ < 1 ∧
      G = (lam₁ : ℂ) • Matrix.vecMulVec (x 0).ofLp (star (x 0).ofLp) +
        (((3 - lam₁) / 2 : ℝ) : ℂ) •
          (Matrix.vecMulVec (x 1).ofLp (star (x 1).ofLp) +
           Matrix.vecMulVec (x 2).ofLp (star (x 2).ofLp)) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := by positivity
  constructor
  · rintro ⟨c, ψ, hc, hc_li, hc_span, hgram_c, hG_ne1, hmax⟩
    obtain ⟨u, r, hu, hr_gt, hr_le, hgram_eq, _⟩ :=
      (isUniformProtocolMaximal_iff_equiangularPhaseGram (by norm_num : 2 ≤ 3) c hc hc_li hc_span
        ψ).mp hmax
    have hG_phase : G = equiangularPhaseGram u r := hgram_c.symm.trans hgram_eq
    have hr_lt : r < 0 := lt_of_le_of_ne hr_le fun hr0 ↦ hG_ne1 (by
      rw [hG_phase, hr0]; ext i j; simp [equiangularPhaseGram_apply, Matrix.one_apply])
    have hr_gt' : -1 / 2 < r := by linarith
    let lam₁ : ℝ := 1 + 2 * r
    let x₀ : Fin 3 → ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![u 0, u 1, u 2]
    let x₁ : Fin 3 → ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ) • ![u 0, -u 1, 0]
    let x₂ : Fin 3 → ℂ := ((1 / Real.sqrt 6 : ℝ) : ℂ) • ![u 0, u 1, -2 * u 2]
    let x : Fin 3 → EuclideanSpace ℂ (Fin 3) :=
      ![WithLp.toLp 2 x₀, WithLp.toLp 2 x₁, WithLp.toLp 2 x₂]
    have hx_ortho : Orthonormal ℂ x :=
      (qutrit_canonical_eigenbasis_diag hu lam₁ ((3 - lam₁) / 2) ((3 - lam₁) / 2)).1
    have hx0_eq : x₀ = ((1 / Real.sqrt 3 : ℝ) : ℂ) • u := by ext k; fin_cases k <;> rfl
    have hx0_norm : ∀ k : Fin 3, ‖(x 0).ofLp k‖ = 1 / Real.sqrt 3 := fun k ↦ by
      have hc_nn : 0 ≤ 1 / Real.sqrt 3 := by positivity
      change ‖x₀ k‖ = 1 / Real.sqrt 3
      rw [hx0_eq, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hc_nn, hu k, mul_one]
    have hx_sum : Matrix.vecMulVec x₁ (star x₁) + Matrix.vecMulVec x₂ (star x₂) =
        1 - Matrix.vecMulVec x₀ (star x₀) := by
      have h1 := sum_vecMulVec_of_orthonormal hx_ortho
      rw [Fin.sum_univ_three] at h1
      simp only [x, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, WithLp.ofLp_toLp] at h1
      exact eq_sub_of_add_eq' (by rwa [add_assoc] at h1)
    refine ⟨x, lam₁, hx_ortho, hx0_norm, by linarith, by linarith, ?_⟩
    simp only [x, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, WithLp.ofLp_toLp]
    rw [hx_sum, hx0_eq, spectral_sum_eq_equiangularPhaseGram hu lam₁,
      show (lam₁ - 1) / 2 = r by dsimp [lam₁]; ring]
    exact hG_phase
  · rintro ⟨x, lam₁, hx_ortho, hx0_norm, hlam_pos, hlam_lt, hG_eq⟩
    let u : Fin 3 → ℂ := fun k ↦ ((Real.sqrt 3 : ℝ) : ℂ) * (x 0).ofLp k
    let r : ℝ := (lam₁ - 1) / 2
    have hu : ∀ k : Fin 3, ‖u k‖ = 1 := fun k ↦ by
      dsimp [u]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs3_pos.le, hx0_norm k,
        mul_one_div_cancel hs3_pos.ne']
    have hr_gt : 1 / (1 - (3 : ℝ)) < r := by dsimp [r]; linarith
    have hr_lt : r < 0 := by dsimp [r]; linarith
    have hx0_eq : (x 0).ofLp = ((1 / Real.sqrt 3 : ℝ) : ℂ) • u := by
      ext k; rw [Pi.smul_apply, smul_eq_mul]; dsimp [u]
      have hs3c_ne : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs3_pos.ne'
      simp only [Complex.ofReal_div, Complex.ofReal_one]; field_simp
    have hx_sum : Matrix.vecMulVec (x 1).ofLp (star (x 1).ofLp) +
        Matrix.vecMulVec (x 2).ofLp (star (x 2).ofLp) =
        1 - Matrix.vecMulVec (x 0).ofLp (star (x 0).ofLp) := by
      have h1 := sum_vecMulVec_of_orthonormal hx_ortho
      rw [Fin.sum_univ_three, add_assoc] at h1
      exact eq_sub_of_add_eq' h1
    have hG_phase : G = equiangularPhaseGram u r := by
      rw [hG_eq, hx_sum, hx0_eq]; exact spectral_sum_eq_equiangularPhaseGram hu lam₁
    have hG_ne1 : G ≠ 1 := fun h1 ↦ by
      have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ ‖M 0 1‖) h1
      rw [hG_phase, equiangularPhaseGram_apply] at h01
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.one_apply, norm_zero, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, norm_star, hu 0, hu 1, mul_one] at h01
      linarith [abs_of_neg hr_lt]
    have hpd : G.PosDef :=
      hG_phase ▸ equiangularPhaseGram_posDef (by norm_num : 2 ≤ 3) hu hr_gt hr_lt.le
    obtain ⟨c, hc, hc_li, hc_span, hgram_c⟩ :=
      exists_basis_of_posDef_diag_eq_one hpd (fun i ↦ by rw [hG_phase]; simp)
    refine ⟨c, equiangularPhaseMaximalVec 3 u r, hc, hc_li, hc_span, hgram_c, hG_ne1, ?_⟩
    exact (equiangular_phase_maximal_state (by norm_num : 2 ≤ 3) c hc hc_span hu hr_gt hr_lt.le
      (hgram_c.trans hG_phase)).2.2.1

end Papers.arxiv_2111_05690
