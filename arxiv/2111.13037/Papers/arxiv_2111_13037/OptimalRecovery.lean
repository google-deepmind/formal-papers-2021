module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonghyeon Lee, Edward De Brouwer,
   Boumediene Hamzi, Houman Owhadi, "Learning dynamical systems from data: A simple
   cross-validation perspective, part III: Irregularly-Sampled Time Series", arXiv:2111.13037
   (v2), https://arxiv.org/abs/2111.13037, DOI: https://doi.org/10.1016/j.physd.2023.133853.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_13037.ReproducingKernel
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.InnerProductSpace.Gram.PosSemidef
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Algebra.Order.Star.Real

/-!
# Optimal Recovery in Banach and Hilbert Spaces, Representer Theorem, and Kriging Bounds

Formalization of Appendix 5.2 of *Learning dynamical systems from data: A simple cross-validation
perspective, part III: Irregularly-Sampled Time Series* (J. Lee, E. De Brouwer, B. Hamzi,
H. Owhadi, `arXiv:2111.13037v2`, `submitted2.tex`) under standard Lean axioms.

## Main declarations

* `sampleGramMatrix`, `sampleCrossVec`, `posSemidef_sampleGramMatrix`: empirical kernel Gram
  matrix $K(X, X)$ and cross-evaluation vector $K(z, X)$.
* `dualQuadInner`, `dualQuadNormSq`, `dualQuadNormSq_eq_sSup`, `dualOptimalRecoveryGram`,
  `dualOptimalRecoverySol`, `dualOptimalRecoverySol_apply`,
  `dualQuadNormSq_eq_add_optimalRecovery`, `dualQuadNormSq_optimalRecoverySol`,
  `dualOptimalRecoveryFixedDataRisk`, `dualOptimalRecoveryFixedDataRisk_vStar_le`,
  `dualOptimalRecoveryFixedDataRisk_vStar_lt_of_ne`, `dualOptimalRecoveryGamePayoff`,
  `dualOptimalRecoveryGamePayoff_optimalRecoverySol_le`,
  `exists_banach_Q_optimalRecovery_witness`: Banach-space quadratic norm via
  $Q : \mathcal{B}^* \simeq \mathcal{B}$, dual variational norm identity, explicit optimal
  recovery solution, exact `sSup` minimax optimality and uniqueness directly in the $Q$-norm,
  and joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.
* `optimalRecoveryGram`, `optimalRecoverySol`, `minimax_reflect_optimalRecoverySol`,
  `optimalRecoveryFixedDataRisk`, `optimalRecoveryFixedDataRisk_vStar_le`,
  `optimalRecoveryFixedDataRisk_vStar_lt_of_ne`, `optimalRecoveryGamePayoff`,
  `optimalRecoveryGamePayoff_optimalRecoverySol_le`: Hilbert-space optimal recovery, exact `sSup`
  minimax optimality, and strict uniqueness.
* `rkhsOptimalRecovery`, `rkhsOptimalRecovery_apply`,
  `rkhsOptimalRecovery_apply_eq_dotProduct_left`, `sqrt_quadForm_le_norm_of_rkhs_interpolates`,
  `krigingCondVar`, `krigingCondStd`, `abs_eval_sub_rkhsOptimalRecovery_le_norm`: classical RKHS
  representer theorem, RKHS norm lower bound, and Kriging pointwise error bound.

## Source correspondence

* Appendix 5.2 (Eqs. (13)--(14), `submitted2.tex`): `dualOptimalRecoveryFixedDataRisk*`,
  `dualOptimalRecoveryGamePayoff*`, `optimalRecoveryFixedDataRisk*`,
  `exists_relError_gt_one_of_ne_optimalRecoverySol`, `optimalRecoveryGamePayoff*`.
* Appendix 5.2 (Eq. (15), `submitted2.tex`): `dualQuadInner*`, `dualQuadNormSq*`,
  `dualOptimalRecoveryGram*`, `dualOptimalRecoverySol*`, `exists_banach_Q_optimalRecovery_witness`.
* Appendix 5.2 (Eqs. (16) and (18), `submitted2.tex`): `sampleGramMatrix`, `sampleCrossVec`,
  `rkhsOptimalRecovery*`, `norm_rkhsOptimalRecovery_sq`,
  `sqrt_quadForm_le_norm_of_rkhs_interpolates`, `krigingCondVar*`, `krigingCondStd*`,
  `abs_eval_sub_rkhsOptimalRecovery_le_norm*`.
-/

namespace Papers.arxiv_2111_13037

open Matrix InnerProductSpace
open scoped Matrix InnerProductSpace

public noncomputable section

/-! ## Sample Gram Matrix and Cross Vector -/

section SampleGramAndCrossVec

variable {X : Type*} {N : ℕ}

/-- Empirical sample Gram matrix $K(X, X)$ with entries $K(x_i, x_j)$. -/
def sampleGramMatrix (K : X → X → ℝ) (x : Fin N → X) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ K (x i) (x j)

/-- Unfolding equation for `sampleGramMatrix`. -/
lemma sampleGramMatrix_def (K : X → X → ℝ) (x : Fin N → X) :
    sampleGramMatrix K x = Matrix.of fun i j ↦ K (x i) (x j) := by rfl

/-- Entrywise evaluation of `sampleGramMatrix`. -/
@[simp, grind =]
lemma sampleGramMatrix_apply (K : X → X → ℝ) (x : Fin N → X) (i j : Fin N) :
    sampleGramMatrix K x i j = K (x i) (x j) := by rfl

/-- The empirical sample Gram matrix equals the principal submatrix of $K$ along $x$. -/
lemma sampleGramMatrix_eq_submatrix (K : X → X → ℝ) (x : Fin N → X) :
    sampleGramMatrix K x = (Matrix.of K).submatrix x x := by rfl

/-- Positive semidefiniteness of `sampleGramMatrix` for any positive-semidefinite kernel $K$. -/
theorem posSemidef_sampleGramMatrix {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    (x : Fin N → X) : (sampleGramMatrix K x).PosSemidef := by
  rw [sampleGramMatrix_eq_submatrix]; exact hK.submatrix x

/-- Cross-evaluation vector $K(z, X) \in \mathbb{R}^N$ with entries $K(z, x_i)$. -/
def sampleCrossVec (K : X → X → ℝ) (x : Fin N → X) (z : X) : Fin N → ℝ :=
  fun i ↦ K z (x i)

/-- Unfolding equation for `sampleCrossVec`. -/
lemma sampleCrossVec_def (K : X → X → ℝ) (x : Fin N → X) (z : X) :
    sampleCrossVec K x z = fun i ↦ K z (x i) := by rfl

/-- Coordinatewise evaluation of `sampleCrossVec`. -/
@[simp, grind =]
lemma sampleCrossVec_apply (K : X → X → ℝ) (x : Fin N → X) (z : X) (i : Fin N) :
    sampleCrossVec K x z i = K z (x i) := by rfl

end SampleGramAndCrossVec

/-! ## Section 1: Banach-Space Quadratic Norm via $Q : \mathcal{B}^* \simeq \mathcal{B}$ -/

section BanachSpaceQuadraticNorm

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {N : ℕ}

/-- Quadratic bilinear pairing $[Q^{-1} u, v]$ induced by $Q : B^* \simeq_{\mathbb{R}} B$. -/
def dualQuadInner (Q : StrongDual ℝ B ≃ₗ[ℝ] B) (u v : B) : ℝ := (Q.symm u) v

/-- Unfolding equation for `dualQuadInner`. -/
lemma dualQuadInner_def (Q : StrongDual ℝ B ≃ₗ[ℝ] B) :
    dualQuadInner Q = fun u v ↦ (Q.symm u) v := by rfl

/-- Pointwise evaluation of `dualQuadInner`. -/
@[simp, grind =]
lemma dualQuadInner_apply (Q : StrongDual ℝ B ≃ₗ[ℝ] B) (u v : B) :
    dualQuadInner Q u v = (Q.symm u) v := by rfl

/-- Evaluating `dualQuadInner Q` at $Q \phi$ on the left recovers $[\phi, u]$. -/
@[grind =]
lemma dualQuadInner_Q_left (Q : StrongDual ℝ B ≃ₗ[ℝ] B) (φ : StrongDual ℝ B) (u : B) :
    dualQuadInner Q (Q φ) u = φ u := by simp [dualQuadInner_apply]

/-- Symmetry of `dualQuadInner Q` whenever $Q$ is symmetric on $B^*$. -/
theorem dualQuadInner_comm {Q : StrongDual ℝ B ≃ₗ[ℝ] B}
    (hSymm : ∀ φ ψ : StrongDual ℝ B, φ (Q ψ) = ψ (Q φ)) (u v : B) :
    dualQuadInner Q u v = dualQuadInner Q v u := by
  rw [dualQuadInner_apply, dualQuadInner_apply]
  conv_lhs => rw [← Q.apply_symm_apply v]
  rw [hSymm, Q.apply_symm_apply]

/-- Evaluating `dualQuadInner Q` at $Q \phi$ on the right recovers $[\phi, u]$. -/
lemma dualQuadInner_Q_right {Q : StrongDual ℝ B ≃ₗ[ℝ] B}
    (hSymm : ∀ φ ψ : StrongDual ℝ B, φ (Q ψ) = ψ (Q φ)) (u : B) (φ : StrongDual ℝ B) :
    dualQuadInner Q u (Q φ) = φ u := by
  rw [dualQuadInner_comm hSymm, dualQuadInner_Q_left]

/-- Squared quadratic norm $\|u\|_Q^2 = [Q^{-1} u, u]$ induced by $Q$. -/
def dualQuadNormSq (Q : StrongDual ℝ B ≃ₗ[ℝ] B) (u : B) : ℝ := dualQuadInner Q u u

/-- Unfolding equation for `dualQuadNormSq`. -/
lemma dualQuadNormSq_def (Q : StrongDual ℝ B ≃ₗ[ℝ] B) (u : B) :
    dualQuadNormSq Q u = dualQuadInner Q u u := by rfl

/-- Nonnegativity of `dualQuadNormSq` when $Q$ is strictly positive on $B^* \setminus \{0\}$. -/
theorem dualQuadNormSq_nonneg {Q : StrongDual ℝ B ≃ₗ[ℝ] B}
    (hPos : ∀ φ : StrongDual ℝ B, φ ≠ 0 → 0 < φ (Q φ)) (u : B) : 0 ≤ dualQuadNormSq Q u := by
  by_cases hu : Q.symm u = 0
  · simp [dualQuadNormSq_def, dualQuadInner_apply, hu]
  · have hlt := hPos (Q.symm u) hu; rw [Q.apply_symm_apply] at hlt; exact le_of_lt hlt

/-- Definiteness of `dualQuadNormSq`: $\|u\|_Q^2 = 0$ if and only if $u = 0$. -/
theorem dualQuadNormSq_eq_zero_iff {Q : StrongDual ℝ B ≃ₗ[ℝ] B}
    (hPos : ∀ φ : StrongDual ℝ B, φ ≠ 0 → 0 < φ (Q φ)) (u : B) :
    dualQuadNormSq Q u = 0 ↔ u = 0 := by
  refine ⟨fun hzero ↦ ?_, fun hu ↦ by simp [hu, dualQuadNormSq_def, dualQuadInner_apply]⟩
  by_contra hu
  have hlt := hPos (Q.symm u) fun h0 ↦ hu (by simpa using congr_arg Q h0)
  rw [Q.apply_symm_apply] at hlt; exact (ne_of_gt hlt) hzero

private lemma dualQuadNormSq_add {Q : StrongDual ℝ B ≃ₗ[ℝ] B}
    (hSymm : ∀ φ ψ : StrongDual ℝ B, φ (Q ψ) = ψ (Q φ)) (u v : B) :
    dualQuadNormSq Q (u + v) =
      dualQuadNormSq Q u + 2 * dualQuadInner Q u v + dualQuadNormSq Q v := by
  have hvu : (Q.symm v) u = (Q.symm u) v := dualQuadInner_comm hSymm v u
  simp only [dualQuadNormSq_def, dualQuadInner_apply, map_add, add_apply, hvu]; ring

/-- Cauchy--Schwarz inequality for `dualQuadInner`:
$\langle u, v \rangle_Q^2 \le \|u\|_Q^2 \|v\|_Q^2$. -/
theorem dualQuadInner_sq_le {Q : StrongDual ℝ B ≃ₗ[ℝ] B}
    (hSymm : ∀ φ ψ : StrongDual ℝ B, φ (Q ψ) = ψ (Q φ))
    (hPos : ∀ φ : StrongDual ℝ B, φ ≠ 0 → 0 < φ (Q φ)) (u v : B) :
    dualQuadInner Q u v ^ 2 ≤ dualQuadNormSq Q u * dualQuadNormSq Q v := by
  by_cases hv : v = 0
  · subst hv; simp [dualQuadNormSq_def, dualQuadInner_apply]
  · have hv_pos : 0 < dualQuadNormSq Q v :=
      lt_of_le_of_ne (dualQuadNormSq_nonneg hPos v)
        (Ne.symm (mt (dualQuadNormSq_eq_zero_iff hPos v).mp hv))
    set t : ℝ := -dualQuadInner Q u v / dualQuadNormSq Q v
    have hnn := dualQuadNormSq_nonneg hPos (u + t • v)
    rw [dualQuadNormSq_add hSymm] at hnn
    simp only [dualQuadNormSq_def, dualQuadInner_apply, map_smul, smul_apply, smul_eq_mul]
      at hv_pos hnn ⊢
    have hkey :
        (Q.symm u) u * (Q.symm v) v - (Q.symm u) v ^ 2 =
          ((Q.symm u) u + 2 * (t * (Q.symm u) v) + t * (t * (Q.symm v) v)) * (Q.symm v) v := by
      simp only [t, dualQuadNormSq_def, dualQuadInner_apply]
      field_simp [ne_of_gt hv_pos]; ring
    linarith [mul_nonneg hnn (le_of_lt hv_pos)]

/-- Dual variational norm identity:
$\|u\|_Q^2 = \sup_{\phi \in B^*,\, [\phi, Q\phi] > 0} [\phi, u]^2 / [\phi, Q\phi]$. -/
theorem dualQuadNormSq_eq_sSup {Q : StrongDual ℝ B ≃ₗ[ℝ] B}
    (hSymm : ∀ φ ψ : StrongDual ℝ B, φ (Q ψ) = ψ (Q φ))
    (hPos : ∀ φ : StrongDual ℝ B, φ ≠ 0 → 0 < φ (Q φ)) (u : B) :
    dualQuadNormSq Q u =
      sSup ({(0 : ℝ)} ∪
        {r : ℝ | ∃ φ : StrongDual ℝ B, 0 < φ (Q φ) ∧ r = (φ u) ^ 2 / φ (Q φ)}) := by
  set S : Set ℝ :=
    {(0 : ℝ)} ∪ {r : ℝ | ∃ φ : StrongDual ℝ B, 0 < φ (Q φ) ∧ r = (φ u) ^ 2 / φ (Q φ)}
  have hle : ∀ r ∈ S, r ≤ dualQuadNormSq Q u := by
    rintro r (rfl | ⟨φ, hφ, rfl⟩)
    · exact dualQuadNormSq_nonneg hPos u
    · rw [div_le_iff₀ hφ]
      have hcs := dualQuadInner_sq_le hSymm hPos (Q φ) u
      rw [dualQuadInner_Q_left, dualQuadNormSq_def, dualQuadInner_Q_left] at hcs; linarith
  have hbdd : BddAbove S := ⟨dualQuadNormSq Q u, hle⟩
  refine le_antisymm ?_ (csSup_le ⟨0, Or.inl rfl⟩ hle)
  by_cases hu : u = 0
  · subst hu; rw [(dualQuadNormSq_eq_zero_iff hPos 0).2 rfl]; exact le_csSup hbdd (Or.inl rfl)
  · set φ : StrongDual ℝ B := Q.symm u
    have hφ_pos : 0 < φ (Q φ) := hPos φ fun h0 ↦ hu (by simpa [φ] using congr_arg Q h0)
    have hq : φ (Q φ) = dualQuadNormSq Q u := by simp [φ, dualQuadNormSq_def, dualQuadInner_apply]
    have hval : (φ u) ^ 2 / φ (Q φ) = dualQuadNormSq Q u := by
      have hfu : φ u = dualQuadNormSq Q u := by rfl
      rw [hq, hfu]; field_simp [ne_of_gt (hq ▸ hφ_pos)]
    exact le_csSup hbdd (Or.inr ⟨φ, hφ_pos, hval.symm⟩)

/-- Dual-space Gram matrix $\Theta_{i, j} = [\phi_i, Q \phi_j]$. -/
def dualOptimalRecoveryGram (Q : StrongDual ℝ B ≃ₗ[ℝ] B) (φ : Fin N → StrongDual ℝ B) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ φ i (Q (φ j))

/-- Unfolding equation for `dualOptimalRecoveryGram`. -/
lemma dualOptimalRecoveryGram_def (Q : StrongDual ℝ B ≃ₗ[ℝ] B) (φ : Fin N → StrongDual ℝ B) :
    dualOptimalRecoveryGram Q φ = Matrix.of fun i j ↦ φ i (Q (φ j)) := by rfl

/-- Entrywise evaluation of `dualOptimalRecoveryGram`. -/
@[simp, grind =]
lemma dualOptimalRecoveryGram_apply (Q : StrongDual ℝ B ≃ₗ[ℝ] B) (φ : Fin N → StrongDual ℝ B)
    (i j : Fin N) : dualOptimalRecoveryGram Q φ i j = φ i (Q (φ j)) := by rfl

/-- Symmetry of `dualOptimalRecoveryGram` when $Q$ is symmetric. -/
theorem isSymm_dualOptimalRecoveryGram {Q : StrongDual ℝ B ≃ₗ[ℝ] B}
    (hSymm : ∀ φ ψ : StrongDual ℝ B, φ (Q ψ) = ψ (Q φ)) (φ : Fin N → StrongDual ℝ B) :
    (dualOptimalRecoveryGram Q φ).IsSymm := by
  ext i j; simp [dualOptimalRecoveryGram_apply, hSymm]

/-- Explicit Banach-space optimal recovery solution
$v^* = \sum_{i, j = 1}^N y_i \Theta^{-1}_{i, j} Q \phi_j \in B$. -/
def dualOptimalRecoverySol (Q : StrongDual ℝ B ≃ₗ[ℝ] B) (φ : Fin N → StrongDual ℝ B)
    (y : Fin N → ℝ) : B :=
  ∑ i : Fin N, ∑ j : Fin N, (y i * (dualOptimalRecoveryGram Q φ)⁻¹ i j) • Q (φ j)

/-- Unfolding equation for `dualOptimalRecoverySol`. -/
lemma dualOptimalRecoverySol_def (Q : StrongDual ℝ B ≃ₗ[ℝ] B) (φ : Fin N → StrongDual ℝ B)
    (y : Fin N → ℝ) :
    dualOptimalRecoverySol Q φ y =
      ∑ i : Fin N, ∑ j : Fin N, (y i * (dualOptimalRecoveryGram Q φ)⁻¹ i j) • Q (φ j) := by rfl

/-- Single-sum representation $v^* = \sum_{j=1}^N (\Theta^{-1} y)_j Q \phi_j$. -/
theorem dualOptimalRecoverySol_eq_sum_mulVec {Q : StrongDual ℝ B ≃ₗ[ℝ] B}
    (hSymm : ∀ φ ψ : StrongDual ℝ B, φ (Q ψ) = ψ (Q φ)) (φ : Fin N → StrongDual ℝ B)
    (y : Fin N → ℝ) :
    dualOptimalRecoverySol Q φ y =
      ∑ j : Fin N, ((dualOptimalRecoveryGram Q φ)⁻¹ *ᵥ y) j • Q (φ j) := by
  have hsymm := (isSymm_dualOptimalRecoveryGram hSymm φ).inv.eq
  rw [dualOptimalRecoverySol_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]; congr 1
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (dualOptimalRecoveryGram Q φ)⁻¹ i j = (dualOptimalRecoveryGram Q φ)⁻¹ j i from by
    simpa using congr_fun (congr_fun hsymm j) i, mul_comm]

/-- Measurement consistency of `dualOptimalRecoverySol`: $\phi_k(v^*) = y_k$. -/
theorem dualOptimalRecoverySol_apply {Q : StrongDual ℝ B ≃ₗ[ℝ] B}
    (hSymm : ∀ φ ψ : StrongDual ℝ B, φ (Q ψ) = ψ (Q φ)) {φ : Fin N → StrongDual ℝ B}
    (hΘ : (dualOptimalRecoveryGram Q φ).PosDef) (y : Fin N → ℝ) (k : Fin N) :
    φ k (dualOptimalRecoverySol Q φ y) = y k := by
  rw [dualOptimalRecoverySol_eq_sum_mulVec hSymm, map_sum]
  have hmul :
      (dualOptimalRecoveryGram Q φ *ᵥ ((dualOptimalRecoveryGram Q φ)⁻¹ *ᵥ y)) k = y k := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hΘ.det_pos.ne'.isUnit, Matrix.one_mulVec]
  rw [← hmul]
  simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, dualOptimalRecoveryGram_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Pythagorean decomposition $\|u\|_Q^2 = \|v^*\|_Q^2 + \|u - v^*\|_Q^2$. -/
theorem dualQuadNormSq_eq_add_optimalRecovery {Q : StrongDual ℝ B ≃ₗ[ℝ] B}
    (hSymm : ∀ φ ψ : StrongDual ℝ B, φ (Q ψ) = ψ (Q φ)) {φ : Fin N → StrongDual ℝ B}
    (hΘ : (dualOptimalRecoveryGram Q φ).PosDef) {y : Fin N → ℝ} {u : B}
    (hu : ∀ i : Fin N, φ i u = y i) :
    dualQuadNormSq Q u =
      dualQuadNormSq Q (dualOptimalRecoverySol Q φ y) +
        dualQuadNormSq Q (u - dualOptimalRecoverySol Q φ y) := by
  set vStar : B := dualOptimalRecoverySol Q φ y
  have horth : dualQuadInner Q (u - vStar) vStar = 0 := by
    calc
      dualQuadInner Q (u - vStar) vStar =
          dualQuadInner Q (u - vStar)
            (∑ j : Fin N, ((dualOptimalRecoveryGram Q φ)⁻¹ *ᵥ y) j • Q (φ j)) := by
        rw [show vStar = _ from dualOptimalRecoverySol_eq_sum_mulVec hSymm φ y]
      _ = ∑ j : Fin N, ((dualOptimalRecoveryGram Q φ)⁻¹ *ᵥ y) j *
            dualQuadInner Q (u - vStar) (Q (φ j)) := by
        simp [dualQuadInner_apply, map_sum, map_smul, smul_eq_mul]
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by
        rw [dualQuadInner_Q_right hSymm, map_sub, hu j,
          dualOptimalRecoverySol_apply hSymm hΘ y j, sub_self, mul_zero]
  conv_lhs => rw [show u = vStar + (u - vStar) from (add_sub_cancel _ _).symm]
  rw [dualQuadNormSq_add hSymm, dualQuadInner_comm hSymm vStar (u - vStar), horth]; ring

/-- Quadratic-form norm formula $\|v^*\|_Q^2 = y^\top \Theta^{-1} y$. -/
theorem dualQuadNormSq_optimalRecoverySol {Q : StrongDual ℝ B ≃ₗ[ℝ] B}
    (hSymm : ∀ φ ψ : StrongDual ℝ B, φ (Q ψ) = ψ (Q φ)) {φ : Fin N → StrongDual ℝ B}
    (hΘ : (dualOptimalRecoveryGram Q φ).PosDef) (y : Fin N → ℝ) :
    dualQuadNormSq Q (dualOptimalRecoverySol Q φ y) =
      dotProduct y ((dualOptimalRecoveryGram Q φ)⁻¹ *ᵥ y) := by
  set vStar : B := dualOptimalRecoverySol Q φ y
  calc
    dualQuadNormSq Q vStar =
        dualQuadInner Q vStar
          (∑ j : Fin N, ((dualOptimalRecoveryGram Q φ)⁻¹ *ᵥ y) j • Q (φ j)) := by
      rw [dualQuadNormSq_def]; congr 1; exact dualOptimalRecoverySol_eq_sum_mulVec hSymm φ y
    _ = ∑ j : Fin N, ((dualOptimalRecoveryGram Q φ)⁻¹ *ᵥ y) j *
          dualQuadInner Q vStar (Q (φ j)) := by
      simp [dualQuadInner_apply, map_sum, map_smul, smul_eq_mul]
    _ = dotProduct y ((dualOptimalRecoveryGram Q φ)⁻¹ *ᵥ y) := by
      simp only [dualQuadInner_Q_right hSymm, vStar, dualOptimalRecoverySol_apply hSymm hΘ y,
        dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma dualQuadInner_sub_optimalRecoverySol_eq_zero {Q : StrongDual ℝ B ≃ₗ[ℝ] B}
    (hSymm : ∀ φ ψ : StrongDual ℝ B, φ (Q ψ) = ψ (Q φ)) {φ : Fin N → StrongDual ℝ B}
    (hΘ : (dualOptimalRecoveryGram Q φ).PosDef) {y : Fin N → ℝ} {u : B}
    (hu : ∀ i : Fin N, φ i u = y i) :
    dualQuadInner Q (u - dualOptimalRecoverySol Q φ y) (dualOptimalRecoverySol Q φ y) = 0 := by
  conv_lhs => rhs; rw [dualOptimalRecoverySol_eq_sum_mulVec hSymm φ y]
  simp only [dualQuadInner_apply, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [← dualQuadInner_apply, dualQuadInner_Q_right hSymm, map_sub, hu j,
      dualOptimalRecoverySol_apply hSymm hΘ y j, sub_self, mul_zero]

/-- Minimax reflection bound in the Banach-space $Q$-norm for
$v^* = \sum_{i,j} y_i \Theta^{-1}_{ij} Q \phi_j$ against any candidate $v \in B$ via
$u' = 2 v^* - u$. -/
theorem dualOptimalRecoverySol_minimax_reflect {Q : StrongDual ℝ B ≃ₗ[ℝ] B}
    (hSymm : ∀ φ ψ : StrongDual ℝ B, φ (Q ψ) = ψ (Q φ))
    (hPos : ∀ φ : StrongDual ℝ B, φ ≠ 0 → 0 < φ (Q φ)) {φ : Fin N → StrongDual ℝ B}
    (hΘ : (dualOptimalRecoveryGram Q φ).PosDef) {y : Fin N → ℝ} {u : B}
    (hu : ∀ i : Fin N, φ i u = y i) (v : B) :
    let vStar := dualOptimalRecoverySol Q φ y
    let uReflect := (2 : ℝ) • vStar - u
    (∀ i : Fin N, φ i uReflect = y i) ∧
      dualQuadNormSq Q uReflect = dualQuadNormSq Q u ∧
      dualQuadNormSq Q (u - vStar) + dualQuadNormSq Q (vStar - v) ≤
        max (dualQuadNormSq Q (u - v)) (dualQuadNormSq Q (uReflect - v)) ∧
      dualQuadNormSq Q (u - vStar) / dualQuadNormSq Q u ≤
        max (dualQuadNormSq Q (u - v) / dualQuadNormSq Q u)
          (dualQuadNormSq Q (uReflect - v) / dualQuadNormSq Q uReflect) := by
  intro vStar uReflect
  have huR (i : Fin N) : φ i uReflect = y i := by
    simp only [uReflect, vStar, map_sub, map_smul, smul_eq_mul,
      dualOptimalRecoverySol_apply hSymm hΘ y i, hu i]
    ring
  have horth : dualQuadInner Q vStar (u - vStar) = 0 := by
    rw [dualQuadInner_comm hSymm]
    exact dualQuadInner_sub_optimalRecoverySol_eq_zero hSymm hΘ hu
  have hnormR : dualQuadNormSq Q uReflect = dualQuadNormSq Q u := by
    have hr1 : uReflect = vStar + (-(u - vStar)) := by simp only [uReflect, two_smul]; abel
    have hr2 : u = vStar + (u - vStar) := (add_sub_cancel _ _).symm
    rw [hr1, dualQuadNormSq_add hSymm]
    conv_rhs => rw [hr2, dualQuadNormSq_add hSymm]
    simp only [dualQuadInner_apply, dualQuadNormSq_def, map_neg, neg_apply, neg_neg] at horth ⊢
    rw [horth]
    ring
  have hpara :
      2 * (dualQuadNormSq Q (u - vStar) + dualQuadNormSq Q (vStar - v)) =
        dualQuadNormSq Q (u - v) + dualQuadNormSq Q (uReflect - v) := by
    have e1 : dualQuadNormSq Q (u - v) =
        dualQuadNormSq Q (vStar - v) + 2 * dualQuadInner Q (vStar - v) (u - vStar) +
          dualQuadNormSq Q (u - vStar) := by
      rw [show u - v = (vStar - v) + (u - vStar) by abel, dualQuadNormSq_add hSymm]
    have e2 : dualQuadNormSq Q (uReflect - v) =
        dualQuadNormSq Q (vStar - v) + 2 * dualQuadInner Q (vStar - v) (-(u - vStar)) +
          dualQuadNormSq Q (-(u - vStar)) := by
      rw [show uReflect - v = (vStar - v) + (-(u - vStar)) by
        simp only [uReflect, two_smul]; abel, dualQuadNormSq_add hSymm]
    have hneg1 : dualQuadInner Q (vStar - v) (-(u - vStar)) =
        -dualQuadInner Q (vStar - v) (u - vStar) := by
      simp only [dualQuadInner_apply, map_neg]
    have hneg2 : dualQuadNormSq Q (-(u - vStar)) = dualQuadNormSq Q (u - vStar) := by
      simp only [dualQuadNormSq_def, dualQuadInner_apply, map_neg, neg_apply, neg_neg]
    linarith
  have hmax : dualQuadNormSq Q (u - vStar) + dualQuadNormSq Q (vStar - v) ≤
      max (dualQuadNormSq Q (u - v)) (dualQuadNormSq Q (uReflect - v)) := by
    linarith [le_max_left (dualQuadNormSq Q (u - v)) (dualQuadNormSq Q (uReflect - v)),
      le_max_right (dualQuadNormSq Q (u - v)) (dualQuadNormSq Q (uReflect - v))]
  refine ⟨huR, hnormR, hmax, ?_⟩
  rw [hnormR]
  have hle : dualQuadNormSq Q (u - vStar) ≤
      max (dualQuadNormSq Q (u - v)) (dualQuadNormSq Q (uReflect - v)) := by
    linarith [dualQuadNormSq_nonneg hPos (vStar - v)]
  have hunn : 0 ≤ dualQuadNormSq Q u := dualQuadNormSq_nonneg hPos u
  rcases max_cases (dualQuadNormSq Q (u - v)) (dualQuadNormSq Q (uReflect - v)) with
    ⟨hEq, _⟩ | ⟨hEq, _⟩
  · rw [hEq] at hle
    exact le_trans (div_le_div_of_nonneg_right hle hunn) (le_max_left _ _)
  · rw [hEq] at hle
    exact le_trans (div_le_div_of_nonneg_right hle hunn) (le_max_right _ _)

/-- Worst-case squared relative error in the Banach-space $Q$-norm of $v \in B$ over nonzero
$u \in B$ matching $\phi_i(u) = y_i$. -/
def dualOptimalRecoveryFixedDataRisk (Q : StrongDual ℝ B ≃ₗ[ℝ] B) (φ : Fin N → StrongDual ℝ B)
    (y : Fin N → ℝ) (v : B) : ℝ :=
  sSup ({(0 : ℝ)} ∪
    {r : ℝ | ∃ u : B, (∀ i, φ i u = y i) ∧ u ≠ 0 ∧
      r = dualQuadNormSq Q (u - v) / dualQuadNormSq Q u})

/-- Unfolding equation for `dualOptimalRecoveryFixedDataRisk`. -/
lemma dualOptimalRecoveryFixedDataRisk_def (Q : StrongDual ℝ B ≃ₗ[ℝ] B)
    (φ : Fin N → StrongDual ℝ B) (y : Fin N → ℝ) (v : B) :
    dualOptimalRecoveryFixedDataRisk Q φ y v =
      sSup ({(0 : ℝ)} ∪
        {r : ℝ | ∃ u : B, (∀ i, φ i u = y i) ∧ u ≠ 0 ∧
          r = dualQuadNormSq Q (u - v) / dualQuadNormSq Q u}) := by rfl

/-- In the Banach-space $Q$-norm, the worst-case squared relative error of $v^*$ is at most $1$.
-/
theorem dualOptimalRecoveryFixedDataRisk_vStar_le_one {Q : StrongDual ℝ B ≃ₗ[ℝ] B}
    (hSymm : ∀ φ ψ : StrongDual ℝ B, φ (Q ψ) = ψ (Q φ))
    (hPos : ∀ φ : StrongDual ℝ B, φ ≠ 0 → 0 < φ (Q φ)) {φ : Fin N → StrongDual ℝ B}
    (hΘ : (dualOptimalRecoveryGram Q φ).PosDef) (y : Fin N → ℝ) :
    dualOptimalRecoveryFixedDataRisk Q φ y (dualOptimalRecoverySol Q φ y) ≤ 1 := by
  rw [dualOptimalRecoveryFixedDataRisk_def]
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro r (rfl | ⟨u, hu, hu0, rfl⟩)
  · norm_num
  · have hu_pos : 0 < dualQuadNormSq Q u :=
      lt_of_le_of_ne (dualQuadNormSq_nonneg hPos u)
        (Ne.symm (mt (dualQuadNormSq_eq_zero_iff hPos u).mp hu0))
    rw [div_le_one hu_pos]
    linarith [dualQuadNormSq_eq_add_optimalRecovery hSymm hΘ hu,
      dualQuadNormSq_nonneg hPos (dualOptimalRecoverySol Q φ y)]

/-- Exact `sSup` minimax optimality of $v^* = \sum_{i,j} y_i \Theta^{-1}_{ij} Q \phi_j$ in the
Banach-space $Q$-norm for the fixed-data relative-error game. -/
theorem dualOptimalRecoveryFixedDataRisk_vStar_le {Q : StrongDual ℝ B ≃ₗ[ℝ] B}
    (hSymm : ∀ φ ψ : StrongDual ℝ B, φ (Q ψ) = ψ (Q φ))
    (hPos : ∀ φ : StrongDual ℝ B, φ ≠ 0 → 0 < φ (Q φ)) {φ : Fin N → StrongDual ℝ B}
    (hΘ : (dualOptimalRecoveryGram Q φ).PosDef) (y : Fin N → ℝ) (v : B)
    (hbdd : BddAbove ({(0 : ℝ)} ∪
      {r : ℝ | ∃ u : B, (∀ i, φ i u = y i) ∧ u ≠ 0 ∧
        r = dualQuadNormSq Q (u - v) / dualQuadNormSq Q u})) :
    dualOptimalRecoveryFixedDataRisk Q φ y (dualOptimalRecoverySol Q φ y) ≤
      dualOptimalRecoveryFixedDataRisk Q φ y v := by
  rw [dualOptimalRecoveryFixedDataRisk_def, dualOptimalRecoveryFixedDataRisk_def]
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro r (rfl | ⟨u, hu, hu0, rfl⟩)
  · exact le_csSup hbdd (Or.inl rfl)
  · rcases dualOptimalRecoverySol_minimax_reflect hSymm hPos hΘ hu v with
      ⟨huR, hnormR, _, hdiv⟩
    set uR := (2 : ℝ) • dualOptimalRecoverySol Q φ y - u
    have huR0 : uR ≠ 0 := fun h0 ↦ by
      have hu_pos : 0 < dualQuadNormSq Q u :=
        lt_of_le_of_ne (dualQuadNormSq_nonneg hPos u)
          (Ne.symm (mt (dualQuadNormSq_eq_zero_iff hPos u).mp hu0))
      rw [h0, dualQuadNormSq_def, dualQuadInner_apply, map_zero] at hnormR
      linarith
    exact le_trans hdiv (max_le (le_csSup hbdd (Or.inr ⟨u, hu, hu0, rfl⟩))
      (le_csSup hbdd (Or.inr ⟨uR, huR, huR0, rfl⟩)))

/-- Every interpolating $v \neq v^*$ incurs squared $Q$-norm relative error strictly exceeding $1$.
-/
theorem exists_dualRelError_gt_one_of_ne_dualOptimalRecoverySol {Q : StrongDual ℝ B ≃ₗ[ℝ] B}
    (hSymm : ∀ φ ψ : StrongDual ℝ B, φ (Q ψ) = ψ (Q φ))
    (hPos : ∀ φ : StrongDual ℝ B, φ ≠ 0 → 0 < φ (Q φ)) {φ : Fin N → StrongDual ℝ B}
    (hΘ : (dualOptimalRecoveryGram Q φ).PosDef) {y : Fin N → ℝ} {v : B}
    (hv : ∀ i : Fin N, φ i v = y i) (hne : v ≠ dualOptimalRecoverySol Q φ y) :
    ∃ u : B, (∀ i : Fin N, φ i u = y i) ∧ u ≠ 0 ∧
      1 < dualQuadNormSq Q (u - v) / dualQuadNormSq Q u := by
  set vStar := dualOptimalRecoverySol Q φ y
  set w := v - vStar
  have hw0 : w ≠ 0 := sub_ne_zero.mpr hne
  have hw_pos : 0 < dualQuadNormSq Q w :=
    lt_of_le_of_ne (dualQuadNormSq_nonneg hPos w)
      (Ne.symm (mt (dualQuadNormSq_eq_zero_iff hPos w).mp hw0))
  have hw_meas (i : Fin N) : φ i w = 0 := by
    simp only [w, map_sub, hv i, vStar]
    rw [dualOptimalRecoverySol_apply hSymm hΘ y i, sub_self]
  have hw_orth : dualQuadInner Q vStar w = 0 := by
    rw [dualQuadInner_comm hSymm]
    exact dualQuadInner_sub_optimalRecoverySol_eq_zero hSymm hΘ hv
  set t : ℝ := dualQuadNormSq Q vStar / dualQuadNormSq Q w + 1
  have ht_pos : 0 < t := by positivity [dualQuadNormSq_nonneg hPos vStar]
  set u := vStar + (-t) • w
  have hu_meas (i : Fin N) : φ i u = y i := by
    simp only [u, map_add, map_smul, smul_eq_mul, hw_meas i, mul_zero, add_zero]
    exact dualOptimalRecoverySol_apply hSymm hΘ y i
  have hu_norm_sq : dualQuadNormSq Q u = dualQuadNormSq Q vStar + t ^ 2 * dualQuadNormSq Q w := by
    rw [show u = vStar + (-t) • w from rfl, dualQuadNormSq_add hSymm]
    simp only [dualQuadInner_apply, dualQuadNormSq_def, map_smul, smul_apply, smul_eq_mul]
      at hw_orth ⊢
    rw [hw_orth]
    ring
  have hu_pos : 0 < dualQuadNormSq Q u := by
    rw [hu_norm_sq]
    linarith [mul_pos (sq_pos_of_pos ht_pos) hw_pos, dualQuadNormSq_nonneg hPos vStar]
  have hu0 : u ≠ 0 := fun h0 ↦ by
    rw [h0, dualQuadNormSq_def, dualQuadInner_apply, map_zero] at hu_pos
    exact lt_irrefl _ hu_pos
  have huv_norm_sq : dualQuadNormSq Q (u - v) = (t + 1) ^ 2 * dualQuadNormSq Q w := by
    have huv : u - v = (-(t + 1)) • w := by
      simp only [u, w, neg_smul, add_smul, one_smul]; abel
    simp only [huv, dualQuadNormSq_def, dualQuadInner_apply, map_smul, smul_apply, smul_eq_mul]
    ring
  have hgt : dualQuadNormSq Q u < dualQuadNormSq Q (u - v) := by
    rw [hu_norm_sq, huv_norm_sq]
    have htw_eq : t * dualQuadNormSq Q w = dualQuadNormSq Q vStar + dualQuadNormSq Q w := by
      simp only [t, add_mul, div_mul_cancel₀ _ (ne_of_gt hw_pos), one_mul]
    nlinarith [dualQuadNormSq_nonneg hPos vStar]
  exact ⟨u, hu_meas, hu0, (one_lt_div hu_pos).2 hgt⟩

/-- Strict minimax uniqueness of $v^*$ among interpolating candidates in the Banach-space
$Q$-norm fixed-data game. -/
theorem dualOptimalRecoveryFixedDataRisk_vStar_lt_of_ne {Q : StrongDual ℝ B ≃ₗ[ℝ] B}
    (hSymm : ∀ φ ψ : StrongDual ℝ B, φ (Q ψ) = ψ (Q φ))
    (hPos : ∀ φ : StrongDual ℝ B, φ ≠ 0 → 0 < φ (Q φ)) {φ : Fin N → StrongDual ℝ B}
    (hΘ : (dualOptimalRecoveryGram Q φ).PosDef) {y : Fin N → ℝ} {v : B}
    (hv : ∀ i : Fin N, φ i v = y i) (hne : v ≠ dualOptimalRecoverySol Q φ y)
    (hbdd : BddAbove ({(0 : ℝ)} ∪
      {r : ℝ | ∃ u : B, (∀ i, φ i u = y i) ∧ u ≠ 0 ∧
        r = dualQuadNormSq Q (u - v) / dualQuadNormSq Q u})) :
    dualOptimalRecoveryFixedDataRisk Q φ y (dualOptimalRecoverySol Q φ y) <
      dualOptimalRecoveryFixedDataRisk Q φ y v := by
  rcases exists_dualRelError_gt_one_of_ne_dualOptimalRecoverySol hSymm hPos hΘ hv hne with
    ⟨u, hu, hu0, hgt⟩
  exact lt_of_le_of_lt (dualOptimalRecoveryFixedDataRisk_vStar_le_one hSymm hPos hΘ y)
    (lt_of_lt_of_le hgt (le_csSup hbdd (Or.inr ⟨u, hu, hu0, rfl⟩)))

/-- Worst-case relative-error payoff $\sup_{u \neq 0} \|u - R(\Phi u)\|_Q / \|u\|_Q$ in the
Banach-space $Q$-norm of a recovery strategy $R : \mathbb{R}^N \to B$. -/
def dualOptimalRecoveryGamePayoff (Q : StrongDual ℝ B ≃ₗ[ℝ] B) (φ : Fin N → StrongDual ℝ B)
    (R : (Fin N → ℝ) → B) : ℝ :=
  sSup ({(0 : ℝ)} ∪
    {r : ℝ | ∃ u : B, u ≠ 0 ∧
      r = Real.sqrt (dualQuadNormSq Q (u - R (fun i ↦ φ i u))) /
        Real.sqrt (dualQuadNormSq Q u)})

/-- Unfolding equation for `dualOptimalRecoveryGamePayoff`. -/
lemma dualOptimalRecoveryGamePayoff_def (Q : StrongDual ℝ B ≃ₗ[ℝ] B)
    (φ : Fin N → StrongDual ℝ B) (R : (Fin N → ℝ) → B) :
    dualOptimalRecoveryGamePayoff Q φ R =
      sSup ({(0 : ℝ)} ∪
        {r : ℝ | ∃ u : B, u ≠ 0 ∧
          r = Real.sqrt (dualQuadNormSq Q (u - R (fun i ↦ φ i u))) /
            Real.sqrt (dualQuadNormSq Q u)}) := by rfl

/-- Exact `sSup` minimax optimality of `dualOptimalRecoverySol Q φ` in the Banach-space
$Q$-norm for the two-player recovery game. -/
theorem dualOptimalRecoveryGamePayoff_optimalRecoverySol_le {Q : StrongDual ℝ B ≃ₗ[ℝ] B}
    (hSymm : ∀ φ ψ : StrongDual ℝ B, φ (Q ψ) = ψ (Q φ))
    (hPos : ∀ φ : StrongDual ℝ B, φ ≠ 0 → 0 < φ (Q φ)) {φ : Fin N → StrongDual ℝ B}
    (hΘ : (dualOptimalRecoveryGram Q φ).PosDef) (R : (Fin N → ℝ) → B)
    (hbdd : BddAbove ({(0 : ℝ)} ∪
      {r : ℝ | ∃ u : B, u ≠ 0 ∧
        r = Real.sqrt (dualQuadNormSq Q (u - R (fun i ↦ φ i u))) /
          Real.sqrt (dualQuadNormSq Q u)})) :
    dualOptimalRecoveryGamePayoff Q φ (dualOptimalRecoverySol Q φ) ≤
      dualOptimalRecoveryGamePayoff Q φ R := by
  rw [dualOptimalRecoveryGamePayoff_def, dualOptimalRecoveryGamePayoff_def]
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro r (rfl | ⟨u, hu0, rfl⟩)
  · exact le_csSup hbdd (Or.inl rfl)
  · set y : Fin N → ℝ := fun i ↦ φ i u
    rcases dualOptimalRecoverySol_minimax_reflect hSymm hPos hΘ (fun _ ↦ rfl) (R y) with
      ⟨huR, hnormR, _, hdiv⟩
    set uR := (2 : ℝ) • dualOptimalRecoverySol Q φ y - u
    have huR0 : uR ≠ 0 := fun h0 ↦ by
      have hu_pos : 0 < dualQuadNormSq Q u :=
        lt_of_le_of_ne (dualQuadNormSq_nonneg hPos u)
          (Ne.symm (mt (dualQuadNormSq_eq_zero_iff hPos u).mp hu0))
      rw [h0, dualQuadNormSq_def, dualQuadInner_apply, map_zero] at hnormR
      linarith
    have hmax_nonneg :
        Real.sqrt (dualQuadNormSq Q (u - dualOptimalRecoverySol Q φ y)) /
            Real.sqrt (dualQuadNormSq Q u) ≤
          max
            (Real.sqrt (dualQuadNormSq Q (u - R y)) / Real.sqrt (dualQuadNormSq Q u))
            (Real.sqrt (dualQuadNormSq Q (uR - R y)) / Real.sqrt (dualQuadNormSq Q uR)) := by
      have hsq :
          (Real.sqrt (dualQuadNormSq Q (u - dualOptimalRecoverySol Q φ y)) /
              Real.sqrt (dualQuadNormSq Q u)) ^ 2 ≤
            max
              ((Real.sqrt (dualQuadNormSq Q (u - R y)) / Real.sqrt (dualQuadNormSq Q u)) ^ 2)
              ((Real.sqrt (dualQuadNormSq Q (uR - R y)) /
                Real.sqrt (dualQuadNormSq Q uR)) ^ 2) := by
        simpa [div_pow, Real.sq_sqrt (dualQuadNormSq_nonneg hPos _)] using hdiv
      have hnn0 : 0 ≤ Real.sqrt (dualQuadNormSq Q (u - dualOptimalRecoverySol Q φ y)) /
          Real.sqrt (dualQuadNormSq Q u) := by positivity
      rcases max_cases
        ((Real.sqrt (dualQuadNormSq Q (u - R y)) / Real.sqrt (dualQuadNormSq Q u)) ^ 2)
        ((Real.sqrt (dualQuadNormSq Q (uR - R y)) / Real.sqrt (dualQuadNormSq Q uR)) ^ 2) with
          ⟨hEq, _⟩ | ⟨hEq, _⟩
      · rw [hEq] at hsq
        have hnn1 : 0 ≤ Real.sqrt (dualQuadNormSq Q (u - R y)) /
            Real.sqrt (dualQuadNormSq Q u) := by positivity
        exact le_trans (by nlinarith) (le_max_left _ _)
      · rw [hEq] at hsq
        have hnn2 : 0 ≤ Real.sqrt (dualQuadNormSq Q (uR - R y)) /
            Real.sqrt (dualQuadNormSq Q uR) := by positivity
        exact le_trans (by nlinarith) (le_max_right _ _)
    exact le_trans hmax_nonneg (max_le (le_csSup hbdd (Or.inr ⟨u, hu0, rfl⟩))
      (le_csSup hbdd (Or.inr ⟨uR, huR0, by rw [funext huR]⟩)))

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with a non-identity symmetric
positive-definite operator $Q$ scaling coordinates by $2$ and $3$. -/
theorem exists_banach_Q_optimalRecovery_witness :
    ∃ (Q : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (φ : Fin 1 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      (∀ ψ₁ ψ₂ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)), ψ₁ (Q ψ₂) = ψ₂ (Q ψ₁)) ∧
      (∀ ψ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)), ψ ≠ 0 → 0 < ψ (Q ψ)) ∧
      (dualOptimalRecoveryGram Q φ).PosDef ∧
      dualOptimalRecoveryGram Q φ 0 0 = 2 ∧
      ∀ u : EuclideanSpace ℝ (Fin 2),
        dualQuadNormSq Q u =
          sSup ({(0 : ℝ)} ∪
            {r : ℝ | ∃ ψ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)),
              0 < ψ (Q ψ) ∧ r = (ψ u) ^ 2 / ψ (Q ψ)}) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let D : E ≃ₗ[ℝ] E :=
    { toFun := fun v ↦ WithLp.toLp 2 ![2 * v 0, 3 * v 1]
      invFun := fun v ↦ WithLp.toLp 2 ![(2 : ℝ)⁻¹ * v 0, (3 : ℝ)⁻¹ * v 1]
      map_add' := fun u v ↦ by
        ext i; fin_cases i
        · change 2 * (u 0 + v 0) = 2 * u 0 + 2 * v 0; ring
        · change 3 * (u 1 + v 1) = 3 * u 1 + 3 * v 1; ring
      map_smul' := fun c v ↦ by
        ext i; fin_cases i
        · change 2 * (c * v 0) = c * (2 * v 0); ring
        · change 3 * (c * v 1) = c * (3 * v 1); ring
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp }
  let Q : StrongDual ℝ E ≃ₗ[ℝ] E := (InnerProductSpace.toDual ℝ E).symm.toLinearEquiv.trans D
  have hQ_eval (ψ₁ ψ₂ : StrongDual ℝ E) :
      ψ₁ (Q ψ₂) = 2 * ((InnerProductSpace.toDual ℝ E).symm ψ₁ 0) *
          ((InnerProductSpace.toDual ℝ E).symm ψ₂ 0) +
        3 * ((InnerProductSpace.toDual ℝ E).symm ψ₁ 1) *
          ((InnerProductSpace.toDual ℝ E).symm ψ₂ 1) := by
    set x := (InnerProductSpace.toDual ℝ E).symm ψ₁
    set y := (InnerProductSpace.toDual ℝ E).symm ψ₂
    conv_lhs => rw [← (InnerProductSpace.toDual ℝ E).apply_symm_apply ψ₁]
    change ⟪x, D y⟫_ℝ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, D]; ring
  have hSymm : ∀ ψ₁ ψ₂ : StrongDual ℝ E, ψ₁ (Q ψ₂) = ψ₂ (Q ψ₁) := fun ψ₁ ψ₂ ↦ by
    rw [hQ_eval ψ₁ ψ₂, hQ_eval ψ₂ ψ₁]; ring
  have hPos : ∀ ψ : StrongDual ℝ E, ψ ≠ 0 → 0 < ψ (Q ψ) := by
    intro ψ hψ; rw [hQ_eval ψ ψ]
    set x := (InnerProductSpace.toDual ℝ E).symm ψ
    have hx : x ≠ 0 := fun h0 ↦ hψ (by simpa [x] using congr_arg (InnerProductSpace.toDual ℝ E) h0)
    have hcoord : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; exact hx (by ext i; fin_cases i <;> [exact h.1; exact h.2])
    rcases hcoord with h0 | h1
    · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (x 1)]
    · nlinarith [mul_self_nonneg (x 0), mul_self_pos.mpr h1]
  let φ : Fin 1 → StrongDual ℝ E := fun _ ↦ InnerProductSpace.toDual ℝ E (WithLp.toLp 2 ![1, 0])
  have hgram00 : dualOptimalRecoveryGram Q φ 0 0 = 2 := by
    have h0 := hQ_eval (φ 0) (φ 0)
    simp only [φ, LinearIsometryEquiv.symm_apply_apply] at h0; norm_num at h0; exact h0
  have hPosDef : (dualOptimalRecoveryGram Q φ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
               exact (isSymm_dualOptimalRecoveryGram hSymm φ).eq, fun z hz ↦ ?_⟩
    have hz0 : z 0 ≠ 0 := fun h0 ↦ hz (by ext i; fin_cases i; exact h0)
    have hquad : star z ⬝ᵥ (dualOptimalRecoveryGram Q φ *ᵥ z) = 2 * (z 0 * z 0) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply, star_trivial, hgram00]
      ring
    rw [hquad]; linarith [mul_self_pos.mpr hz0]
  exact ⟨Q, φ, hSymm, hPos, hPosDef, hgram00, fun u ↦ dualQuadNormSq_eq_sSup hSymm hPos u⟩

end BanachSpaceQuadraticNorm

/-! ## Section 2: Hilbert-Space Optimal Recovery and Exact `sSup` Minimax Optimality -/

section OptimalRecoveryHilbertSpace

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] {N : ℕ}

/-- Gram matrix $\Theta_{i, j} = \langle q_i, q_j \rangle_B$ of measurement Riesz representatives
$q : \mathrm{Fin}\,N \to B$. -/
def optimalRecoveryGram (q : Fin N → B) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ⟪q i, q j⟫_ℝ

/-- Unfolding equation for `optimalRecoveryGram`. -/
lemma optimalRecoveryGram_def (q : Fin N → B) :
    optimalRecoveryGram q = Matrix.of fun i j ↦ ⟪q i, q j⟫_ℝ := by rfl

/-- Entrywise evaluation of `optimalRecoveryGram`. -/
@[simp, grind =]
lemma optimalRecoveryGram_apply (q : Fin N → B) (i j : Fin N) :
    optimalRecoveryGram q i j = ⟪q i, q j⟫_ℝ := by rfl

/-- Symmetry of `optimalRecoveryGram`. -/
theorem isSymm_optimalRecoveryGram (q : Fin N → B) : (optimalRecoveryGram q).IsSymm := by
  ext i j; simp [optimalRecoveryGram_apply, real_inner_comm]

/-- Positive semidefiniteness of `optimalRecoveryGram`. -/
theorem posSemidef_optimalRecoveryGram (q : Fin N → B) : (optimalRecoveryGram q).PosSemidef := by
  rw [optimalRecoveryGram_def]; exact Matrix.posSemidef_gram ℝ q

/-- Optimal recovery solution $v^* = \sum_{i, j = 1}^N y_i \Theta^{-1}_{i, j} q_j \in B$. -/
def optimalRecoverySol (q : Fin N → B) (y : Fin N → ℝ) : B :=
  ∑ i : Fin N, ∑ j : Fin N, (y i * (optimalRecoveryGram q)⁻¹ i j) • q j

/-- Unfolding equation for `optimalRecoverySol`. -/
lemma optimalRecoverySol_def (q : Fin N → B) (y : Fin N → ℝ) :
    optimalRecoverySol q y =
      ∑ i : Fin N, ∑ j : Fin N, (y i * (optimalRecoveryGram q)⁻¹ i j) • q j := by rfl

/-- Single-sum representation $v^* = \sum_{j=1}^N (\Theta^{-1} y)_j q_j$. -/
theorem optimalRecoverySol_eq_sum_mulVec (q : Fin N → B) (y : Fin N → ℝ) :
    optimalRecoverySol q y = ∑ j : Fin N, ((optimalRecoveryGram q)⁻¹ *ᵥ y) j • q j := by
  have hsymm := (isSymm_optimalRecoveryGram q).inv.eq
  rw [optimalRecoverySol_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]; congr 1
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (optimalRecoveryGram q)⁻¹ i j = (optimalRecoveryGram q)⁻¹ j i from by
    simpa using congr_fun (congr_fun hsymm j) i, mul_comm]

/-- Membership $v^* \in \mathrm{span}\{q_1, \dots, q_N\}$. -/
theorem optimalRecoverySol_mem_span (q : Fin N → B) (y : Fin N → ℝ) :
    optimalRecoverySol q y ∈ Submodule.span ℝ (Set.range q) := by
  rw [optimalRecoverySol_eq_sum_mulVec]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Measurement consistency $\langle v^*, q_k \rangle_B = y_k$. -/
theorem inner_optimalRecoverySol {q : Fin N → B} (hΘ : (optimalRecoveryGram q).PosDef)
    (y : Fin N → ℝ) (k : Fin N) : ⟪optimalRecoverySol q y, q k⟫_ℝ = y k := by
  rw [optimalRecoverySol_eq_sum_mulVec, sum_inner]
  have hmul : (optimalRecoveryGram q *ᵥ ((optimalRecoveryGram q)⁻¹ *ᵥ y)) k = y k := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hΘ.det_pos.ne'.isUnit, Matrix.one_mulVec]
  rw [← hmul]
  simp only [real_inner_smul_left, Matrix.mulVec, dotProduct, optimalRecoveryGram_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (q j) (q k), mul_comm]

/-- Orthogonality of $u - v^*$ to each $q_k$. -/
theorem inner_sub_optimalRecoverySol_right_eq_zero {q : Fin N → B}
    (hΘ : (optimalRecoveryGram q).PosDef) {y : Fin N → ℝ} {u : B}
    (hu : ∀ i : Fin N, ⟪u, q i⟫_ℝ = y i) (k : Fin N) :
    ⟪u - optimalRecoverySol q y, q k⟫_ℝ = 0 := by
  rw [inner_sub_left, hu k, inner_optimalRecoverySol hΘ y k, sub_self]

/-- Orthogonality of $u - v^*$ to $\mathrm{span}\{q_1, \dots, q_N\}$. -/
theorem inner_sub_optimalRecoverySol_of_mem_span {q : Fin N → B}
    (hΘ : (optimalRecoveryGram q).PosDef) {y : Fin N → ℝ} {u : B}
    (hu : ∀ i : Fin N, ⟪u, q i⟫_ℝ = y i) {w : B}
    (hw : w ∈ Submodule.span ℝ (Set.range q)) :
    ⟪u - optimalRecoverySol q y, w⟫_ℝ = 0 := by
  induction hw using Submodule.span_induction with
  | mem x hx => rcases hx with ⟨k, rfl⟩; exact inner_sub_optimalRecoverySol_right_eq_zero hΘ hu k
  | zero => exact inner_zero_right _
  | add _ _ _ _ hx hz => rw [inner_add_right, hx, hz, add_zero]
  | smul _ _ _ hx => rw [real_inner_smul_right, hx, mul_zero]

/-- Orthogonality of $u - v^*$ to $v^*$. -/
theorem inner_sub_optimalRecoverySol_eq_zero {q : Fin N → B}
    (hΘ : (optimalRecoveryGram q).PosDef) {y : Fin N → ℝ} {u : B}
    (hu : ∀ i : Fin N, ⟪u, q i⟫_ℝ = y i) :
    ⟪u - optimalRecoverySol q y, optimalRecoverySol q y⟫_ℝ = 0 :=
  inner_sub_optimalRecoverySol_of_mem_span hΘ hu (optimalRecoverySol_mem_span q y)

/-- Orthogonality of $u - v^*$ and $v^* - v$ for $v \in \mathrm{span}\{q_1, \dots, q_N\}$. -/
theorem inner_sub_optimalRecoverySol_sub_eq_zero {q : Fin N → B}
    (hΘ : (optimalRecoveryGram q).PosDef) {y : Fin N → ℝ} {u v : B}
    (hu : ∀ i : Fin N, ⟪u, q i⟫_ℝ = y i) (hv : v ∈ Submodule.span ℝ (Set.range q)) :
    ⟪u - optimalRecoverySol q y, optimalRecoverySol q y - v⟫_ℝ = 0 :=
  inner_sub_optimalRecoverySol_of_mem_span hΘ hu
    (Submodule.sub_mem _ (optimalRecoverySol_mem_span q y) hv)

/-- Pythagorean identity $\|u\|_B^2 = \|v^*\|_B^2 + \|u - v^*\|_B^2$. -/
theorem norm_sq_eq_optimalRecoverySol_add {q : Fin N → B}
    (hΘ : (optimalRecoveryGram q).PosDef) {y : Fin N → ℝ} {u : B}
    (hu : ∀ i : Fin N, ⟪u, q i⟫_ℝ = y i) :
    ‖u‖ ^ 2 = ‖optimalRecoverySol q y‖ ^ 2 + ‖u - optimalRecoverySol q y‖ ^ 2 := by
  conv_lhs => rw [show u = optimalRecoverySol q y + (u - optimalRecoverySol q y) from
    (add_sub_cancel _ _).symm]
  rw [norm_add_sq_real, real_inner_comm, inner_sub_optimalRecoverySol_eq_zero hΘ hu]; ring

/-- General Pythagorean identity $\|u - v\|_B^2 = \|u - v^*\|_B^2 + \|v^* - v\|_B^2$. -/
theorem norm_sub_sq_eq_optimalRecoverySol_add {q : Fin N → B}
    (hΘ : (optimalRecoveryGram q).PosDef) {y : Fin N → ℝ} {u v : B}
    (hu : ∀ i : Fin N, ⟪u, q i⟫_ℝ = y i) (hv : v ∈ Submodule.span ℝ (Set.range q)) :
    ‖u - v‖ ^ 2 = ‖u - optimalRecoverySol q y‖ ^ 2 + ‖optimalRecoverySol q y - v‖ ^ 2 := by
  rw [show u - v = (u - optimalRecoverySol q y) + (optimalRecoverySol q y - v) by abel,
    norm_add_sq_real, inner_sub_optimalRecoverySol_sub_eq_zero hΘ hu hv]; ring

/-- Quadratic-form norm formula $\|v^*\|_B^2 = y^\top \Theta^{-1} y$. -/
theorem norm_optimalRecoverySol_sq {q : Fin N → B} (hΘ : (optimalRecoveryGram q).PosDef)
    (y : Fin N → ℝ) :
    ‖optimalRecoverySol q y‖ ^ 2 = dotProduct y ((optimalRecoveryGram q)⁻¹ *ᵥ y) := by
  calc
    ‖optimalRecoverySol q y‖ ^ 2 =
        ⟪optimalRecoverySol q y, ∑ j : Fin N, ((optimalRecoveryGram q)⁻¹ *ᵥ y) j • q j⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← optimalRecoverySol_eq_sum_mulVec]
    _ = dotProduct y ((optimalRecoveryGram q)⁻¹ *ᵥ y) := by
      rw [inner_sum]
      simp [real_inner_smul_right, inner_optimalRecoverySol hΘ y, dotProduct, mul_comm]

/-- Minimum-norm property $\|v^*\|_B \le \|u\|_B$. -/
theorem norm_optimalRecoverySol_le {q : Fin N → B} (hΘ : (optimalRecoveryGram q).PosDef)
    {y : Fin N → ℝ} {u : B} (hu : ∀ i : Fin N, ⟪u, q i⟫_ℝ = y i) :
    ‖optimalRecoverySol q y‖ ≤ ‖u‖ := by
  have hsq : ‖optimalRecoverySol q y‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq_optimalRecoverySol_add hΘ hu]; linarith [sq_nonneg ‖u - optimalRecoverySol q y‖]
  nlinarith [norm_nonneg (optimalRecoverySol q y), norm_nonneg u]

/-- Pointwise optimality over $\mathrm{span}\{q_1, \dots, q_N\}$. -/
theorem norm_sub_optimalRecoverySol_sq_le {q : Fin N → B} (hΘ : (optimalRecoveryGram q).PosDef)
    {y : Fin N → ℝ} {u v : B} (hu : ∀ i : Fin N, ⟪u, q i⟫_ℝ = y i)
    (hv : v ∈ Submodule.span ℝ (Set.range q)) :
    ‖u - optimalRecoverySol q y‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
  rw [norm_sub_sq_eq_optimalRecoverySol_add hΘ hu hv]
  linarith [sq_nonneg ‖optimalRecoverySol q y - v‖]

/-- Pointwise relative-error optimality over $\mathrm{span}\{q_1, \dots, q_N\}$. -/
theorem div_norm_sub_optimalRecoverySol_sq_le {q : Fin N → B} (hΘ : (optimalRecoveryGram q).PosDef)
    {y : Fin N → ℝ} {u v : B} (hu : ∀ i : Fin N, ⟪u, q i⟫_ℝ = y i)
    (hv : v ∈ Submodule.span ℝ (Set.range q)) :
    ‖u - optimalRecoverySol q y‖ ^ 2 / ‖u‖ ^ 2 ≤ ‖u - v‖ ^ 2 / ‖u‖ ^ 2 :=
  div_le_div_of_nonneg_right (norm_sub_optimalRecoverySol_sq_le hΘ hu hv) (sq_nonneg _)

/-- Minimax reflection bound for $v^*$ against any candidate $v \in B$ via $u' = 2 v^* - u$. -/
theorem minimax_reflect_optimalRecoverySol {q : Fin N → B} (hΘ : (optimalRecoveryGram q).PosDef)
    {y : Fin N → ℝ} {u : B} (hu : ∀ i : Fin N, ⟪u, q i⟫_ℝ = y i) (v : B) :
    let vStar := optimalRecoverySol q y
    let uReflect := (2 : ℝ) • vStar - u
    (∀ i : Fin N, ⟪uReflect, q i⟫_ℝ = y i) ∧
      ‖uReflect‖ ^ 2 = ‖u‖ ^ 2 ∧
      ‖u - vStar‖ ^ 2 + ‖vStar - v‖ ^ 2 ≤ max (‖u - v‖ ^ 2) (‖uReflect - v‖ ^ 2) ∧
      ‖u - vStar‖ ^ 2 / ‖u‖ ^ 2 ≤
        max (‖u - v‖ ^ 2 / ‖u‖ ^ 2) (‖uReflect - v‖ ^ 2 / ‖uReflect‖ ^ 2) := by
  intro vStar uReflect
  have huR (i : Fin N) : ⟪uReflect, q i⟫_ℝ = y i := by
    simp only [uReflect, vStar, inner_sub_left, real_inner_smul_left,
      inner_optimalRecoverySol hΘ y i, hu i]; ring
  have horth : ⟪vStar, u - vStar⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact inner_sub_optimalRecoverySol_eq_zero hΘ hu
  have hnormR : ‖uReflect‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [show uReflect = vStar - (u - vStar) by simp only [uReflect, two_smul]; abel,
      norm_sub_sq_real, horth]
    conv_rhs => rw [show u = vStar + (u - vStar) from (add_sub_cancel _ _).symm,
      norm_add_sq_real, horth]
    ring
  have hpara : 2 * (‖u - vStar‖ ^ 2 + ‖vStar - v‖ ^ 2) = ‖u - v‖ ^ 2 + ‖uReflect - v‖ ^ 2 := by
    have e1 : ‖u - v‖ ^ 2 =
        ‖vStar - v‖ ^ 2 + 2 * ⟪vStar - v, u - vStar⟫_ℝ + ‖u - vStar‖ ^ 2 := by
      rw [show u - v = (vStar - v) + (u - vStar) by abel, norm_add_sq_real]
    have e2 : ‖uReflect - v‖ ^ 2 =
        ‖vStar - v‖ ^ 2 - 2 * ⟪vStar - v, u - vStar⟫_ℝ + ‖u - vStar‖ ^ 2 := by
      rw [show uReflect - v = (vStar - v) - (u - vStar) by simp only [uReflect, two_smul]; abel,
        norm_sub_sq_real]
    linarith
  have hmax : ‖u - vStar‖ ^ 2 + ‖vStar - v‖ ^ 2 ≤ max (‖u - v‖ ^ 2) (‖uReflect - v‖ ^ 2) := by
    linarith [le_max_left (‖u - v‖ ^ 2) (‖uReflect - v‖ ^ 2),
      le_max_right (‖u - v‖ ^ 2) (‖uReflect - v‖ ^ 2)]
  have hdiv : ‖u - vStar‖ ^ 2 / ‖u‖ ^ 2 ≤
      max (‖u - v‖ ^ 2 / ‖u‖ ^ 2) (‖uReflect - v‖ ^ 2 / ‖uReflect‖ ^ 2) := by
    rw [hnormR]
    have hle : ‖u - vStar‖ ^ 2 ≤ max (‖u - v‖ ^ 2) (‖uReflect - v‖ ^ 2) := by
      linarith [sq_nonneg ‖vStar - v‖]
    rcases max_cases (‖u - v‖ ^ 2) (‖uReflect - v‖ ^ 2) with ⟨hEq, _⟩ | ⟨hEq, _⟩
    · rw [hEq] at hle
      exact le_trans (div_le_div_of_nonneg_right hle (sq_nonneg _)) (le_max_left _ _)
    · rw [hEq] at hle
      exact le_trans (div_le_div_of_nonneg_right hle (sq_nonneg _)) (le_max_right _ _)
  exact ⟨huR, hnormR, hmax, hdiv⟩

/-- Worst-case squared relative error of $v \in B$ over nonzero $u \in B$ matching
$\langle u, q_i \rangle_B = y_i$. -/
def optimalRecoveryFixedDataRisk (q : Fin N → B) (y : Fin N → ℝ) (v : B) : ℝ :=
  sSup ({(0 : ℝ)} ∪
    {r : ℝ | ∃ u : B, (∀ i, ⟪u, q i⟫_ℝ = y i) ∧ u ≠ 0 ∧ r = ‖u - v‖ ^ 2 / ‖u‖ ^ 2})

/-- Unfolding equation for `optimalRecoveryFixedDataRisk`. -/
lemma optimalRecoveryFixedDataRisk_def (q : Fin N → B) (y : Fin N → ℝ) (v : B) :
    optimalRecoveryFixedDataRisk q y v =
      sSup ({(0 : ℝ)} ∪
        {r : ℝ | ∃ u : B, (∀ i, ⟪u, q i⟫_ℝ = y i) ∧ u ≠ 0 ∧ r = ‖u - v‖ ^ 2 / ‖u‖ ^ 2}) := by rfl

/-- The worst-case squared relative error of $v^*$ is bounded above by $1$. -/
theorem optimalRecoveryFixedDataRisk_vStar_le_one {q : Fin N → B}
    (hΘ : (optimalRecoveryGram q).PosDef) (y : Fin N → ℝ) :
    optimalRecoveryFixedDataRisk q y (optimalRecoverySol q y) ≤ 1 := by
  rw [optimalRecoveryFixedDataRisk_def]
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro r (rfl | ⟨u, hu, hu0, rfl⟩)
  · norm_num
  · rw [div_le_one (sq_pos_of_pos (norm_pos_iff.mpr hu0))]
    linarith [norm_sq_eq_optimalRecoverySol_add hΘ hu, sq_nonneg ‖optimalRecoverySol q y‖]

/-- Exact `sSup` minimax optimality of $v^*$ for the fixed-data relative-error game. -/
theorem optimalRecoveryFixedDataRisk_vStar_le {q : Fin N → B}
    (hΘ : (optimalRecoveryGram q).PosDef) (y : Fin N → ℝ) (v : B)
    (hbdd : BddAbove ({(0 : ℝ)} ∪
      {r : ℝ | ∃ u : B, (∀ i, ⟪u, q i⟫_ℝ = y i) ∧ u ≠ 0 ∧ r = ‖u - v‖ ^ 2 / ‖u‖ ^ 2})) :
    optimalRecoveryFixedDataRisk q y (optimalRecoverySol q y) ≤
      optimalRecoveryFixedDataRisk q y v := by
  rw [optimalRecoveryFixedDataRisk_def, optimalRecoveryFixedDataRisk_def]
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro r (rfl | ⟨u, hu, hu0, rfl⟩)
  · exact le_csSup hbdd (Or.inl rfl)
  · rcases minimax_reflect_optimalRecoverySol hΘ hu v with ⟨huR, hnormR, _, hdiv⟩
    set uR := (2 : ℝ) • optimalRecoverySol q y - u
    have huR0 : uR ≠ 0 := fun h0 ↦ by
      have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
      rw [h0, norm_zero, zero_pow two_ne_zero] at hnormR; linarith
    exact le_trans hdiv (max_le (le_csSup hbdd (Or.inr ⟨u, hu, hu0, rfl⟩))
      (le_csSup hbdd (Or.inr ⟨uR, huR, huR0, rfl⟩)))

/-- Every interpolating $v \neq v^*$ incurs squared relative error strictly exceeding $1$. -/
theorem exists_relError_gt_one_of_ne_optimalRecoverySol {q : Fin N → B}
    (hΘ : (optimalRecoveryGram q).PosDef) {y : Fin N → ℝ} {v : B}
    (hv : ∀ i : Fin N, ⟪v, q i⟫_ℝ = y i) (hne : v ≠ optimalRecoverySol q y) :
    ∃ u : B, (∀ i : Fin N, ⟪u, q i⟫_ℝ = y i) ∧ u ≠ 0 ∧ 1 < ‖u - v‖ ^ 2 / ‖u‖ ^ 2 := by
  set vStar := optimalRecoverySol q y
  set w := v - vStar
  have hwpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hw_meas (i : Fin N) : ⟪w, q i⟫_ℝ = 0 := inner_sub_optimalRecoverySol_right_eq_zero hΘ hv i
  have hw_orth : ⟪vStar, w⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact inner_sub_optimalRecoverySol_eq_zero hΘ hv
  set t : ℝ := ‖vStar‖ ^ 2 / ‖w‖ ^ 2 + 1
  have ht_pos : 0 < t := by positivity
  set u := vStar - t • w
  have hu_meas (i : Fin N) : ⟪u, q i⟫_ℝ = y i := by
    simp only [u, inner_sub_left, real_inner_smul_left, hw_meas i, mul_zero, sub_zero]
    exact inner_optimalRecoverySol hΘ y i
  have hu_norm_sq : ‖u‖ ^ 2 = ‖vStar‖ ^ 2 + t ^ 2 * ‖w‖ ^ 2 := by
    rw [show u = vStar - t • w from rfl, norm_sub_sq_real, real_inner_smul_right, hw_orth,
      norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos), mul_pow]; ring
  have hu_pos : 0 < ‖u‖ ^ 2 := by
    rw [hu_norm_sq]; linarith [mul_pos (sq_pos_of_pos ht_pos) hwpos, sq_nonneg ‖vStar‖]
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by nlinarith [norm_nonneg u])
  have huv_norm_sq : ‖u - v‖ ^ 2 = (t + 1) ^ 2 * ‖w‖ ^ 2 := by
    have huv : u - v = -(t + 1) • w := by simp only [u, w, neg_smul, add_smul, one_smul]; abel
    rw [huv, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith), mul_pow]
  have hgt : ‖u‖ ^ 2 < ‖u - v‖ ^ 2 := by
    rw [hu_norm_sq, huv_norm_sq]
    have htw_eq : t * ‖w‖ ^ 2 = ‖vStar‖ ^ 2 + ‖w‖ ^ 2 := by
      simp only [t, add_mul, div_mul_cancel₀ _ (ne_of_gt hwpos), one_mul]
    nlinarith [sq_nonneg ‖vStar‖]
  exact ⟨u, hu_meas, hu0, (one_lt_div hu_pos).2 hgt⟩

/-- Strict minimax uniqueness of $v^*$ among interpolating candidates in the fixed-data game. -/
theorem optimalRecoveryFixedDataRisk_vStar_lt_of_ne {q : Fin N → B}
    (hΘ : (optimalRecoveryGram q).PosDef) {y : Fin N → ℝ} {v : B}
    (hv : ∀ i : Fin N, ⟪v, q i⟫_ℝ = y i) (hne : v ≠ optimalRecoverySol q y)
    (hbdd : BddAbove ({(0 : ℝ)} ∪
      {r : ℝ | ∃ u : B, (∀ i, ⟪u, q i⟫_ℝ = y i) ∧ u ≠ 0 ∧ r = ‖u - v‖ ^ 2 / ‖u‖ ^ 2})) :
    optimalRecoveryFixedDataRisk q y (optimalRecoverySol q y) <
      optimalRecoveryFixedDataRisk q y v := by
  rcases exists_relError_gt_one_of_ne_optimalRecoverySol hΘ hv hne with ⟨u, hu, hu0, hgt⟩
  exact lt_of_le_of_lt (optimalRecoveryFixedDataRisk_vStar_le_one hΘ y)
    (lt_of_lt_of_le hgt (le_csSup hbdd (Or.inr ⟨u, hu, hu0, rfl⟩)))

/-- Worst-case relative-error payoff $\sup_{u \neq 0} \|u - R(\Phi u)\| / \|u\|$ of a recovery
strategy $R : \mathbb{R}^N \to B$. -/
def optimalRecoveryGamePayoff (q : Fin N → B) (R : (Fin N → ℝ) → B) : ℝ :=
  sSup ({(0 : ℝ)} ∪
    {r : ℝ | ∃ u : B, u ≠ 0 ∧ r = ‖u - R (fun i ↦ ⟪u, q i⟫_ℝ)‖ / ‖u‖})

/-- Unfolding equation for `optimalRecoveryGamePayoff`. -/
lemma optimalRecoveryGamePayoff_def (q : Fin N → B) (R : (Fin N → ℝ) → B) :
    optimalRecoveryGamePayoff q R =
      sSup ({(0 : ℝ)} ∪
        {r : ℝ | ∃ u : B, u ≠ 0 ∧ r = ‖u - R (fun i ↦ ⟪u, q i⟫_ℝ)‖ / ‖u‖}) := by rfl

/-- Exact `sSup` minimax optimality of `optimalRecoverySol q` for the two-player recovery game. -/
theorem optimalRecoveryGamePayoff_optimalRecoverySol_le {q : Fin N → B}
    (hΘ : (optimalRecoveryGram q).PosDef) (R : (Fin N → ℝ) → B)
    (hbdd : BddAbove ({(0 : ℝ)} ∪
      {r : ℝ | ∃ u : B, u ≠ 0 ∧ r = ‖u - R (fun i ↦ ⟪u, q i⟫_ℝ)‖ / ‖u‖})) :
    optimalRecoveryGamePayoff q (optimalRecoverySol q) ≤ optimalRecoveryGamePayoff q R := by
  rw [optimalRecoveryGamePayoff_def, optimalRecoveryGamePayoff_def]
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro r (rfl | ⟨u, hu0, rfl⟩)
  · exact le_csSup hbdd (Or.inl rfl)
  · set y : Fin N → ℝ := fun i ↦ ⟪u, q i⟫_ℝ
    rcases minimax_reflect_optimalRecoverySol hΘ (fun _ ↦ rfl) (R y) with ⟨huR, hnormR, _, hdiv⟩
    set uR := (2 : ℝ) • optimalRecoverySol q y - u
    have huR0 : uR ≠ 0 := fun h0 ↦ by
      have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
      rw [h0, norm_zero, zero_pow two_ne_zero] at hnormR; linarith
    have hmax_nonneg :
        ‖u - optimalRecoverySol q y‖ / ‖u‖ ≤ max (‖u - R y‖ / ‖u‖) (‖uR - R y‖ / ‖uR‖) := by
      have hsq : (‖u - optimalRecoverySol q y‖ / ‖u‖) ^ 2 ≤
          max ((‖u - R y‖ / ‖u‖) ^ 2) ((‖uR - R y‖ / ‖uR‖) ^ 2) := by simpa [div_pow] using hdiv
      have hnn0 : 0 ≤ ‖u - optimalRecoverySol q y‖ / ‖u‖ := by positivity
      rcases max_cases ((‖u - R y‖ / ‖u‖) ^ 2) ((‖uR - R y‖ / ‖uR‖) ^ 2) with
        ⟨hEq, _⟩ | ⟨hEq, _⟩
      · rw [hEq] at hsq
        exact le_trans (by nlinarith [show 0 ≤ ‖u - R y‖ / ‖u‖ by positivity]) (le_max_left _ _)
      · rw [hEq] at hsq
        exact le_trans (by nlinarith [show 0 ≤ ‖uR - R y‖ / ‖uR‖ by positivity]) (le_max_right _ _)
    exact le_trans hmax_nonneg (max_le (le_csSup hbdd (Or.inr ⟨u, hu0, rfl⟩))
      (le_csSup hbdd (Or.inr ⟨uR, huR0, by rw [funext huR]⟩)))

end OptimalRecoveryHilbertSpace

/-! ## Section 3: Classical RKHS Representer Theorem and Kriging Pointwise Error Bound -/

section ClassicalRepresenterAndKrigingBound

variable {X : Type*} {N : ℕ}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Classical RKHS optimal recovery interpolant
$v^* = \sum_{i, j = 1}^N y_i K(X, X)^{-1}_{i, j} K_{x_j} \in H$. -/
def rkhsOptimalRecovery (x : Fin N → X) (y : Fin N → ℝ) : H :=
  optimalRecoverySol (fun j : Fin N ↦ rkhsKernelSection H (x j)) y

/-- Unfolding equation for `rkhsOptimalRecovery`. -/
lemma rkhsOptimalRecovery_def (x : Fin N → X) (y : Fin N → ℝ) :
    rkhsOptimalRecovery H x y =
      optimalRecoverySol (fun j : Fin N ↦ rkhsKernelSection H (x j)) y := by rfl

/-- The Gram matrix of `rkhsKernelSection H (x j)` equals $K(X, X)$. -/
lemma optimalRecoveryGram_rkhsKernelSection (x : Fin N → X) :
    optimalRecoveryGram (fun j : Fin N ↦ rkhsKernelSection H (x j)) =
      sampleGramMatrix (rkhsScalarKernel H) x := by
  ext i j; exact inner_rkhsKernelSection H (x i) (x j)

/-- Classical representer theorem: $v^*(z) = K(z, X) K(X, X)^{-1} y$. -/
@[simp, grind =]
theorem rkhsOptimalRecovery_apply (x : Fin N → X) (y : Fin N → ℝ) (z : X) :
    rkhsOptimalRecovery H x y z =
      dotProduct (sampleCrossVec (rkhsScalarKernel H) x z)
        ((sampleGramMatrix (rkhsScalarKernel H) x)⁻¹ *ᵥ y) := by
  rw [rkhsOptimalRecovery_def, optimalRecoverySol_eq_sum_mulVec,
    ← inner_rkhsKernelSection_right H _ z, sum_inner, optimalRecoveryGram_rkhsKernelSection]
  simp only [real_inner_smul_left, inner_rkhsKernelSection, dotProduct, sampleCrossVec_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [rkhsScalarKernel_symm H (x j) z, mul_comm]

/-- Symmetric representer formula: $v^*(z) = y^\top K(X, X)^{-1} K(X, z)$. -/
theorem rkhsOptimalRecovery_apply_eq_dotProduct_left (x : Fin N → X) (y : Fin N → ℝ) (z : X) :
    rkhsOptimalRecovery H x y z =
      dotProduct y
        ((sampleGramMatrix (rkhsScalarKernel H) x)⁻¹ *ᵥ
          sampleCrossVec (rkhsScalarKernel H) x z) := by
  rw [rkhsOptimalRecovery_apply]
  have hsymm_inv : ((sampleGramMatrix (rkhsScalarKernel H) x)⁻¹)ᵀ =
      (sampleGramMatrix (rkhsScalarKernel H) x)⁻¹ :=
    (optimalRecoveryGram_rkhsKernelSection H x ▸ isSymm_optimalRecoveryGram _).inv.eq
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (sampleGramMatrix (rkhsScalarKernel H) x)⁻¹ j i =
      (sampleGramMatrix (rkhsScalarKernel H) x)⁻¹ i j from by
    simpa using congr_fun (congr_fun hsymm_inv i) j]; ring

/-- Exact interpolation property $v^*(x_k) = y_k$. -/
theorem rkhsOptimalRecovery_eval {x : Fin N → X}
    (hΘ : (sampleGramMatrix (rkhsScalarKernel H) x).PosDef) (y : Fin N → ℝ) (k : Fin N) :
    rkhsOptimalRecovery H x y (x k) = y k := by
  rw [← inner_rkhsKernelSection_right H (rkhsOptimalRecovery H x y) (x k), rkhsOptimalRecovery_def]
  exact inner_optimalRecoverySol (optimalRecoveryGram_rkhsKernelSection H x ▸ hΘ) y k

/-- Quadratic-form norm identity $\|v^*\|_H^2 = y^\top K(X, X)^{-1} y$. -/
theorem norm_rkhsOptimalRecovery_sq {x : Fin N → X}
    (hΘ : (sampleGramMatrix (rkhsScalarKernel H) x).PosDef) (y : Fin N → ℝ) :
    ‖rkhsOptimalRecovery H x y‖ ^ 2 =
      dotProduct y ((sampleGramMatrix (rkhsScalarKernel H) x)⁻¹ *ᵥ y) := by
  have h := norm_optimalRecoverySol_sq (optimalRecoveryGram_rkhsKernelSection H x ▸ hΘ) y
  rw [optimalRecoveryGram_rkhsKernelSection] at h
  exact h

/-- RKHS norm lower bound $\sqrt{y^\top K(X, X)^{-1} y} \le \|u\|_H$ for interpolating $u$. -/
theorem sqrt_quadForm_le_norm_of_rkhs_interpolates {x : Fin N → X}
    (hΘ : (sampleGramMatrix (rkhsScalarKernel H) x).PosDef)
    {y : Fin N → ℝ} {u : H} (hu : ∀ i : Fin N, u (x i) = y i) :
    Real.sqrt (dotProduct y ((sampleGramMatrix (rkhsScalarKernel H) x)⁻¹ *ᵥ y)) ≤ ‖u‖ := by
  rw [← norm_rkhsOptimalRecovery_sq H hΘ y, Real.sqrt_sq (norm_nonneg _), rkhsOptimalRecovery_def]
  exact norm_optimalRecoverySol_le (optimalRecoveryGram_rkhsKernelSection H x ▸ hΘ)
    fun i ↦ by rw [inner_rkhsKernelSection_right, hu i]

/-- Kriging conditional variance $\sigma^2(z) = K(z, z) - K(z, X) K(X, X)^{-1} K(X, z)$. -/
def krigingCondVar (K : X → X → ℝ) (x : Fin N → X) (z : X) : ℝ :=
  K z z - dotProduct (sampleCrossVec K x z) ((sampleGramMatrix K x)⁻¹ *ᵥ sampleCrossVec K x z)

/-- Unfolding equation for `krigingCondVar`. -/
lemma krigingCondVar_def (K : X → X → ℝ) (x : Fin N → X) (z : X) :
    krigingCondVar K x z = K z z -
      dotProduct (sampleCrossVec K x z) ((sampleGramMatrix K x)⁻¹ *ᵥ sampleCrossVec K x z) := by rfl

/-- Kriging conditional standard deviation $\sigma(z) = \sqrt{\sigma^2(z)}$. -/
def krigingCondStd (K : X → X → ℝ) (x : Fin N → X) (z : X) : ℝ :=
  Real.sqrt (krigingCondVar K x z)

/-- Unfolding equation for `krigingCondStd`. -/
lemma krigingCondStd_def (K : X → X → ℝ) (x : Fin N → X) (z : X) :
    krigingCondStd K x z = Real.sqrt (krigingCondVar K x z) := by rfl

/-- Exact RKHS residual-norm identity $\sigma^2(z) = \|K_z - \hat{K}_z\|_H^2$. -/
theorem krigingCondVar_eq_norm_sub_sq {x : Fin N → X}
    (hΘ : (sampleGramMatrix (rkhsScalarKernel H) x).PosDef) (z : X) :
    krigingCondVar (rkhsScalarKernel H) x z =
      ‖rkhsKernelSection H z -
        rkhsOptimalRecovery H x (sampleCrossVec (rkhsScalarKernel H) x z)‖ ^ 2 := by
  have hpyth := norm_sq_eq_optimalRecoverySol_add (optimalRecoveryGram_rkhsKernelSection H x ▸ hΘ)
    (fun i ↦ inner_rkhsKernelSection H z (x i))
  have hnorm_kz := (rkhsScalarKernel_self_eq_norm_sq H z).symm
  have hnorm_rec := norm_rkhsOptimalRecovery_sq H hΘ (sampleCrossVec (rkhsScalarKernel H) x z)
  rw [krigingCondVar_def, ← hnorm_kz, ← hnorm_rec, rkhsOptimalRecovery_def, sampleCrossVec_def] at *
  linarith

/-- Nonnegativity of the Kriging conditional variance $\sigma^2(z) \ge 0$. -/
theorem krigingCondVar_nonneg {x : Fin N → X}
    (hΘ : (sampleGramMatrix (rkhsScalarKernel H) x).PosDef) (z : X) :
    0 ≤ krigingCondVar (rkhsScalarKernel H) x z := by
  rw [krigingCondVar_eq_norm_sub_sq H hΘ z]; exact sq_nonneg _

/-- Exact RKHS norm representation of the Kriging conditional standard deviation $\sigma(z)$. -/
theorem krigingCondStd_eq_norm_sub {x : Fin N → X}
    (hΘ : (sampleGramMatrix (rkhsScalarKernel H) x).PosDef) (z : X) :
    krigingCondStd (rkhsScalarKernel H) x z =
      ‖rkhsKernelSection H z -
        rkhsOptimalRecovery H x (sampleCrossVec (rkhsScalarKernel H) x z)‖ := by
  rw [krigingCondStd_def, krigingCondVar_eq_norm_sub_sq H hΘ z, Real.sqrt_sq (norm_nonneg _)]

/-- Residual-norm Kriging pointwise error bound $|u(z) - v^*(z)| \le \sigma(z) \|u - v^*\|_H$. -/
theorem abs_eval_sub_rkhsOptimalRecovery_le_norm_sub {x : Fin N → X}
    (hΘ : (sampleGramMatrix (rkhsScalarKernel H) x).PosDef) (u : H) (z : X) :
    let vStar := rkhsOptimalRecovery H x (fun i ↦ u (x i))
    |u z - vStar z| ≤ krigingCondStd (rkhsScalarKernel H) x z * ‖u - vStar‖ := by
  intro vStar
  set q : Fin N → H := fun j ↦ rkhsKernelSection H (x j)
  set kz : H := rkhsKernelSection H z
  set wz : H := rkhsOptimalRecovery H x (sampleCrossVec (rkhsScalarKernel H) x z)
  have horth1 : ⟪u - vStar, wz⟫_ℝ = 0 :=
    inner_sub_optimalRecoverySol_of_mem_span (optimalRecoveryGram_rkhsKernelSection H x ▸ hΘ)
      (fun i ↦ inner_rkhsKernelSection_right H u (x i))
      (optimalRecoverySol_mem_span q (sampleCrossVec (rkhsScalarKernel H) x z))
  have hdiff : u z - vStar z = ⟪u - vStar, kz - wz⟫_ℝ := by
    rw [← inner_rkhsKernelSection_right H u z, ← inner_rkhsKernelSection_right H vStar z,
      ← inner_sub_left, inner_sub_right, horth1, sub_zero]
  rw [hdiff, krigingCondStd_eq_norm_sub H hΘ z, mul_comm]
  exact abs_real_inner_le_norm (u - vStar) (kz - wz)

/-- Classical Kriging pointwise error bound $|u(z) - v^*(z)| \le \sigma(z) \|u\|_H$. -/
theorem abs_eval_sub_rkhsOptimalRecovery_le_norm {x : Fin N → X}
    (hΘ : (sampleGramMatrix (rkhsScalarKernel H) x).PosDef) (u : H) (z : X) :
    let vStar := rkhsOptimalRecovery H x (fun i ↦ u (x i))
    |u z - vStar z| ≤ krigingCondStd (rkhsScalarKernel H) x z * ‖u‖ := by
  intro vStar
  have h1 := abs_eval_sub_rkhsOptimalRecovery_le_norm_sub H hΘ u z
  have hpyth := norm_sq_eq_optimalRecoverySol_add (optimalRecoveryGram_rkhsKernelSection H x ▸ hΘ)
    (fun i ↦ inner_rkhsKernelSection_right H u (x i))
  rw [← rkhsOptimalRecovery_def] at hpyth
  have hnorm_le : ‖u - vStar‖ ≤ ‖u‖ := by
    nlinarith [sq_nonneg ‖vStar‖, norm_nonneg (u - vStar), norm_nonneg u]
  exact le_trans h1 (mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg _))

end ClassicalRepresenterAndKrigingBound

end

end Papers.arxiv_2111_13037
