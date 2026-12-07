module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pourya Habib Zadeh, Suvrit Sra,
   "Introducing discrepancy values of matrices with application to bounding norms of
   commutators", arXiv:2111.11855v3, https://arxiv.org/abs/2111.11855v3, DOI:
   https://doi.org/10.1016/j.laa.2022.06.026. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11855.BlockMajorization
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Principal Angles Under Unitary Evolution

Formalization of Theorem 4.22 (`properties.tex`, lines 556--575) of
*Introducing Discrepancy Values of Matrices and their Application to Bounding Norms of
Commutators* by Pourya Habib Zadeh and Suvrit Sra (`arXiv:2111.11855v3`), together with the
zero-tail rank bound on principal angles and a non-diagonal $3 \times 3$ joint non-vacuity
witness, all proved under standard Lean axioms.

## Main declarations

* `principalAngles_eq_zero_of_min_finrank_le`: vanishing of `U.principalAngles V i` for
  `min (Module.finrank ℂ U) (Module.finrank ℂ Vᗮ) ≤ i`.
* `isWeaklyMajorizedBy_principalAngles_restrict_exp_I_smul`: Theorem 4.22,
  $\Theta(\mathcal{S}, e^{iX}\mathcal{S})|_{\min(k, n-k)} \prec_w
  \boldsymbol{\delta}(X)|_{\min(k, n-k)}$ for Hermitian $X$ and a $k$-dimensional subspace
  $\mathcal{S} \subset \mathbb{C}^n$.
* `principalAngles_exp_I_smul_eq_zero_of_min_le`: vanishing of the principal-angle tail beyond
  $\min(k, n - k)$.
* `witness_principalAngles_three`: explicit non-diagonal $3 \times 3$ Hermitian matrix and
  non-coordinate $1$-dimensional subspace witnessing a strictly positive principal angle and the
  Theorem 4.22 majorization.
-/

public section
noncomputable section

open scoped Matrix BigOperators

namespace Papers.arxiv_2111_11855

open Matrix

section PrincipalAngles

/-- Any principal angle of `U` and `V` at index `i ≥ min (dim U) (dim Vᗮ)` vanishes. -/
theorem principalAngles_eq_zero_of_min_finrank_le {n : ℕ}
    (U V : Submodule ℂ (EuclideanSpace ℂ (Fin n))) {i : ℕ}
    (hi : min (Module.finrank ℂ U) (Module.finrank ℂ Vᗮ) ≤ i) :
    U.principalAngles V i = 0 := by
  rcases min_le_iff.mp hi with hiU | hiVp
  · exact Submodule.principalAngles_of_finrank_le U V hiU
  · rw [Submodule.principalAngles_apply, Submodule.principalSines_def,
      (LinearMap.singularValues_eq_zero_iff_le_finrank_range _).mpr ?_, Real.arcsin_zero]
    have hrange : LinearMap.range (U.sinThetaMap V :
        EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) ≤ Vᗮ := by
      rintro _ ⟨x, rfl⟩
      simp [Submodule.sinThetaMap_apply]
    exact (Submodule.finrank_mono hrange).trans hiVp

private lemma toEuclideanLin_map_exp_injective {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Function.Injective (toEuclideanLin (NormedSpace.exp A)) := by
  intro x y hxy
  have hinv : NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
    rw [← Matrix.exp_add_of_commute (-A) A (Commute.neg_left rfl), neg_add_cancel,
      NormedSpace.exp_zero]
  have hx := congrArg (toEuclideanLin (NormedSpace.exp (-A))) hxy
  simpa only [← toEuclideanLin_mul_apply, hinv, toLpLin_one, LinearMap.id_apply] using hx

/-- Beyond `min k (n - k)`, all principal angles between a `k`-dimensional subspace `S` and
`exp (Complex.I • X) S` vanish. -/
theorem principalAngles_exp_I_smul_eq_zero_of_min_le {n k : ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ) (S : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (hk : Module.finrank ℂ S = k) {i : ℕ} (hi : min k (n - k) ≤ i) :
    S.principalAngles (S.map (toEuclideanLin (NormedSpace.exp (Complex.I • X)))) i = 0 := by
  let T := S.map (toEuclideanLin (NormedSpace.exp (Complex.I • X)))
  have hT : Module.finrank ℂ T = k := by
    rw [← hk]
    exact (Submodule.equivMapOfInjective (toEuclideanLin (NormedSpace.exp (Complex.I • X)))
      (toEuclideanLin_map_exp_injective (Complex.I • X)) S).finrank_eq.symm
  have hTp : Module.finrank ℂ Tᗮ = n - k := by
    have hsum := Submodule.finrank_add_finrank_orthogonal T
    rw [finrank_euclideanSpace_fin, hT] at hsum
    omega
  exact principalAngles_eq_zero_of_min_finrank_le S T (by simpa [hk, hTp] using hi)

private lemma hasDerivAt_exp_I_smul_entry {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (t₀ : ℝ)
    (i j : Fin n) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • (Complex.I • X)) i j)
      ((Complex.I • X * NormedSpace.exp ((t₀ : ℂ) • (Complex.I • X))) i j) t₀ := by
  have hsmul (t : ℝ) : t • (Complex.I • X) = (t : ℂ) • (Complex.I • X) := by
    rw [← smul_one_smul ℂ t (Complex.I • X), Complex.real_smul, mul_one]
  rw [hasDerivAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff]
  open scoped Matrix.Norms.Operator in
  have hlim : Filter.Tendsto
      (fun t : ℝ ↦ slope (fun u : ℝ ↦ NormedSpace.exp (u • (Complex.I • X)) i j) t₀ t -
        (Complex.I • X * NormedSpace.exp (t₀ • (Complex.I • X))) i j)
      (nhdsWithin t₀ {t₀}ᶜ) (nhds 0) := by
    have h0 := tendsto_iff_norm_sub_tendsto_zero.mp
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • X) t₀).tendsto_slope
    refine squeeze_zero_norm (fun t ↦ ?_) h0
    have heq :
        slope (fun u : ℝ ↦ NormedSpace.exp (u • (Complex.I • X)) i j) t₀ t -
          (Complex.I • X * NormedSpace.exp (t₀ • (Complex.I • X))) i j =
        (slope (fun u : ℝ ↦ NormedSpace.exp (u • (Complex.I • X))) t₀ t -
          Complex.I • X * NormedSpace.exp (t₀ • (Complex.I • X))) i j := by
      simp only [slope_def_module]
      rfl
    rw [heq]
    exact Matrix.norm_apply_le_linfty_opNorm _ i j
  exact hlim.congr fun t ↦ by simp only [hsmul]

private lemma hasDerivAt_of_entry {p q : ℕ} {f : ℝ → Matrix (Fin p) (Fin q) ℂ}
    {f' : Matrix (Fin p) (Fin q) ℂ} {t₀ : ℝ}
    (h : ∀ i j, HasDerivAt (fun t ↦ f t i j) (f' i j) t₀) :
    HasDerivAt f f' t₀ := by
  refine HasFDerivAt.of_isLittleOTVS (Asymptotics.isLittleOTVS_pi.mpr fun i ↦
    Asymptotics.isLittleOTVS_pi.mpr fun j ↦ ?_)
  simpa only [Matrix.sub_apply, Matrix.smul_apply, ContinuousLinearMap.toSpanSingleton_apply]
    using (h i j).hasFDerivAt.isLittleOTVS

private def basisMatrix {n m : ℕ} {K : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (b : OrthonormalBasis (Fin m) ℂ K) : Matrix (Fin n) (Fin m) ℂ :=
  Matrix.of fun i j ↦ (b j : EuclideanSpace ℂ (Fin n)).ofLp i

private lemma toEuclideanLin_basisMatrix {n m : ℕ} {K : Submodule ℂ (EuclideanSpace ℂ (Fin n))}
    (b : OrthonormalBasis (Fin m) ℂ K) (y : EuclideanSpace ℂ (Fin m)) :
    toEuclideanLin (basisMatrix b) y =
      ∑ j : Fin m, y j • (b j : EuclideanSpace ℂ (Fin n)) := by
  ext i
  simp [basisMatrix, toLpLin_apply, mulVec, dotProduct, mul_comm]

private lemma basisMatrix_conjTranspose_mul_self {n m : ℕ}
    {K : Submodule ℂ (EuclideanSpace ℂ (Fin n))} (b : OrthonormalBasis (Fin m) ℂ K) :
    (basisMatrix b)ᴴ * basisMatrix b = 1 := by
  ext i j
  have hinner : inner ℂ (b i) (b j) = if i = j then (1 : ℂ) else 0 :=
    orthonormal_iff_ite.mp b.orthonormal i j
  rw [Submodule.coe_inner] at hinner
  simpa [basisMatrix, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, PiLp.inner_apply,
    RCLike.inner_apply, mul_comm] using hinner

private lemma range_toEuclideanLin_basisMatrix {n m : ℕ}
    {K : Submodule ℂ (EuclideanSpace ℂ (Fin n))} (b : OrthonormalBasis (Fin m) ℂ K) :
    LinearMap.range (toEuclideanLin (basisMatrix b)) = K := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    rw [toEuclideanLin_basisMatrix]
    exact K.sum_mem fun j _ ↦ K.smul_mem _ (b j).2
  · intro x hx
    refine ⟨WithLp.toLp 2 (fun j ↦ inner ℂ (b j) ⟨x, hx⟩), ?_⟩
    rw [toEuclideanLin_basisMatrix]
    have hrepr := congrArg Subtype.val (b.sum_repr' ⟨x, hx⟩)
    simpa using hrepr

private lemma toEuclideanLin_basisMatrix_mul_conjTranspose {n m : ℕ}
    {K : Submodule ℂ (EuclideanSpace ℂ (Fin n))} (b : OrthonormalBasis (Fin m) ℂ K)
    (x : EuclideanSpace ℂ (Fin n)) :
    toEuclideanLin (basisMatrix b * (basisMatrix b)ᴴ) x = K.starProjection x := by
  let y := toEuclideanLin (basisMatrix b * (basisMatrix b)ᴴ) x
  have hcoord (j : Fin m) : (toEuclideanLin (basisMatrix b)ᴴ x) j =
      inner ℂ (b j : EuclideanSpace ℂ (Fin n)) x := by
    simp [basisMatrix, toLpLin_apply, mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply,
      mul_comm]
  have hy_eq : y = ∑ j : Fin m,
      inner ℂ (b j : EuclideanSpace ℂ (Fin n)) x • (b j : EuclideanSpace ℂ (Fin n)) := by
    dsimp [y]
    rw [toEuclideanLin_mul_apply, toEuclideanLin_basisMatrix]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoord j]
  have hy_mem : y ∈ K := by
    rw [hy_eq]
    exact K.sum_mem fun j _ ↦ K.smul_mem _ (b j).2
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hy_mem fun w hw ↦ ?_).symm
  have hbasis (i : Fin m) :
      inner ℂ (x - y) (b i : EuclideanSpace ℂ (Fin n)) = 0 := by
    rw [inner_sub_left, hy_eq, sum_inner]
    have horth : ∀ j : Fin m,
        inner ℂ (inner ℂ (b j : EuclideanSpace ℂ (Fin n)) x •
          (b j : EuclideanSpace ℂ (Fin n))) (b i : EuclideanSpace ℂ (Fin n)) =
          if j = i then inner ℂ x (b i : EuclideanSpace ℂ (Fin n)) else 0 := by
      intro j
      rw [inner_smul_left]
      have hij : inner ℂ (b j : EuclideanSpace ℂ (Fin n)) (b i : EuclideanSpace ℂ (Fin n)) =
          if j = i then (1 : ℂ) else 0 := by
        simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp b.orthonormal j i
      rw [hij]
      split_ifs with h
      · subst h; simp [inner_conj_symm]
      · simp
    simp_rw [horth, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
  have hw_eq : w = ∑ i : Fin m, inner ℂ (b i) ⟨w, hw⟩ • (b i : EuclideanSpace ℂ (Fin n)) := by
    simpa using (congrArg Subtype.val (b.sum_repr' ⟨w, hw⟩)).symm
  rw [hw_eq, inner_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [inner_smul_right, hbasis i, mul_zero]

private lemma toEuclideanLinearIsometry_of_conjTranspose_mul_self {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) ℂ) (hA : Aᴴ * A = 1) (x : EuclideanSpace ℂ (Fin q)) :
    ‖toEuclideanLin A x‖ = ‖x‖ := by
  have h : inner ℂ (toEuclideanLin A x) (toEuclideanLin A x) = inner ℂ x x := by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← toEuclideanLin_mul_apply, hA, toLpLin_one, LinearMap.id_apply]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), h]

private lemma re_inner_I_smul_isHermitian_self {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X.IsHermitian) (v : EuclideanSpace ℂ (Fin n)) :
    (inner ℂ v (toEuclideanLin (Complex.I • X) v)).re = 0 := by
  have hreal : (inner ℂ v (toEuclideanLin X v)).im = 0 := by
    have hconj : starRingEnd ℂ (inner ℂ v (toEuclideanLin X v)) =
        inner ℂ v (toEuclideanLin X v) := by
      rw [inner_conj_symm, ← LinearMap.adjoint_inner_right,
        ← toEuclideanLin_conjTranspose_eq_adjoint, hX.eq]
    have him := congrArg Complex.im hconj
    simp only [Complex.conj_im] at him
    linarith
  rw [map_smul, LinearMap.smul_apply, inner_smul_right]
  simp [hreal]

/-- **Theorem 4.22** (`properties.tex`, lines 556--575):
for any Hermitian matrix $X \in M_n(\mathbb{C})$ and $k$-dimensional subspace
$\mathcal{S} \subset \mathbb{C}^n$, the principal angles between $\mathcal{S}$ and
$e^{iX}\mathcal{S}$ restricted to the first $\min(k, n - k)$ entries are weakly majorized by the
corresponding prefix of $\boldsymbol{\delta}(X)$. -/
theorem isWeaklyMajorizedBy_principalAngles_restrict_exp_I_smul {n k : ℕ}
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian)
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (hk : Module.finrank ℂ S = k) :
    TauCeti.IsWeaklyMajorizedBy
      (fun i : Fin (min k (n - k)) ↦
        S.principalAngles (S.map (toEuclideanLin (NormedSpace.exp (Complex.I • X)))) i)
      (fun i : Fin (min k (n - k)) ↦ discrepancyValues X ⟨i, by omega⟩) := by
  have hSp_rank : Module.finrank ℂ Sᗮ = n - k := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    rw [finrank_euclideanSpace_fin, hk] at hsum
    omega
  let bS : OrthonormalBasis (Fin k) ℂ S := (stdOrthonormalBasis ℂ S).reindex (finCongr hk)
  let bSp : OrthonormalBasis (Fin (n - k)) ℂ Sᗮ :=
    (stdOrthonormalBasis ℂ Sᗮ).reindex (finCongr hSp_rank)
  let Smat : Matrix (Fin n) (Fin k) ℂ := basisMatrix bS
  let Spmat : Matrix (Fin n) (Fin (n - k)) ℂ := basisMatrix bSp
  have hSmat_iso : Smatᴴ * Smat = 1 := basisMatrix_conjTranspose_mul_self bS
  have hSpmat_iso : Spmatᴴ * Spmat = 1 := basisMatrix_conjTranspose_mul_self bSp
  have hSmat_Spmat : Smatᴴ * Spmat = 0 := by
    ext i j
    have h0 : inner ℂ (bS i : EuclideanSpace ℂ (Fin n)) (bSp j : EuclideanSpace ℂ (Fin n)) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (bS i).2 (bSp j).2
    simpa [Smat, Spmat, basisMatrix, Matrix.mul_apply, conjTranspose_apply, PiLp.inner_apply,
      RCLike.inner_apply, mul_comm] using h0
  have hSpmat_Smat : Spmatᴴ * Smat = 0 := by
    calc Spmatᴴ * Smat = (Smatᴴ * Spmat)ᴴ := by simp [conjTranspose_mul]
      _ = 0 := by rw [hSmat_Spmat, conjTranspose_zero]
  have hprojS (x : EuclideanSpace ℂ (Fin n)) :
      toEuclideanLin (Smat * Smatᴴ) x = S.starProjection x :=
    toEuclideanLin_basisMatrix_mul_conjTranspose bS x
  have hprojSp (x : EuclideanSpace ℂ (Fin n)) :
      toEuclideanLin (Spmat * Spmatᴴ) x = Sᗮ.starProjection x :=
    toEuclideanLin_basisMatrix_mul_conjTranspose bSp x
  have hpart : Smat * Smatᴴ + Spmat * Spmatᴴ = 1 := by
    apply toEuclideanLin.injective
    ext1 x
    rw [map_add, LinearMap.add_apply, hprojS, hprojSp,
      Submodule.starProjection_add_starProjection_orthogonal, toLpLin_one, LinearMap.id_apply]
  let U : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ NormedSpace.exp ((t : ℂ) • (Complex.I • X))
  let T : ℝ → Submodule ℂ (EuclideanSpace ℂ (Fin n)) := fun t ↦ S.map (toEuclideanLin (U t))
  have hU_mem (t : ℝ) : U t ∈ unitaryGroup (Fin n) ℂ := by
    refine exp_mem_unitaryGroup_of_conjTranspose_eq_neg ?_
    rw [conjTranspose_smul, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      Complex.conj_I, hX.eq, neg_smul, smul_neg]
  have hT_rank (t : ℝ) : Module.finrank ℂ (T t) = k := by
    rw [← hk]
    exact (Submodule.equivMapOfInjective (toEuclideanLin (U t))
      (toEuclideanLin_map_exp_injective ((t : ℂ) • (Complex.I • X))) S).finrank_eq.symm
  let M : ℝ → Matrix (Fin (n - k)) (Fin k) ℂ := fun t ↦ Spmatᴴ * U t * Smat
  have hsin_eq (t : ℝ) :
      (T t).principalSines S = (toEuclideanLin (M t)).singularValues := by
    let Xt : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
      (toEuclideanLin (U t * Smat)).toContinuousLinearMap
    have hXt_iso : Isometry Xt := by
      refine (AddMonoidHomClass.isometry_iff_norm _).mpr fun y ↦ ?_
      change ‖toEuclideanLin (U t * Smat) y‖ = ‖y‖
      refine toEuclideanLinearIsometry_of_conjTranspose_mul_self (U t * Smat) ?_ y
      have hUt : (U t)ᴴ * U t = 1 := by simpa [star_eq_conjTranspose] using (hU_mem t).1
      calc (U t * Smat)ᴴ * (U t * Smat) = Smatᴴ * ((U t)ᴴ * U t) * Smat := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hUt, Matrix.mul_one, hSmat_iso]
    have hXt_range : LinearMap.range (Xt : EuclideanSpace ℂ (Fin k) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin n)) = T t := by
      have h1 : toEuclideanLin (U t * Smat) = toEuclideanLin (U t) ∘ₗ toEuclideanLin Smat := by
        ext1 y
        exact toEuclideanLin_mul_apply (U t) Smat y
      change LinearMap.range (toEuclideanLin (U t * Smat)) = S.map (toEuclideanLin (U t))
      rw [h1, LinearMap.range_comp, range_toEuclideanLin_basisMatrix bS]
    have hps := Submodule.principalSines_range_eq_singularValues S (X := Xt) hXt_iso
    have hrange_eq : Xt.range = T t := hXt_range
    rw [hrange_eq] at hps
    rw [hps]
    let LSp : EuclideanSpace ℂ (Fin (n - k)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
      { toLinearMap := toEuclideanLin Spmat
        norm_map' := toEuclideanLinearIsometry_of_conjTranspose_mul_self Spmat hSpmat_iso }
    have hcomp : ((Sᗮ.starProjection ∘L Xt : EuclideanSpace ℂ (Fin k) →L[ℂ]
        EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin k) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) =
        LSp.toLinearMap ∘ₗ toEuclideanLin (M t) := by
      ext1 y
      change Sᗮ.starProjection (toEuclideanLin (U t * Smat) y) =
        toEuclideanLin Spmat (toEuclideanLin (Spmatᴴ * U t * Smat) y)
      rw [← hprojSp, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
      congr 1
      simp only [Matrix.mul_assoc]
    rw [hcomp, LinearMap.singularValues_linearIsometry_comp]
  have hT1 : T 1 = S.map (toEuclideanLin (NormedSpace.exp (Complex.I • X))) := by
    simp [T, U]
  have hcomm1 : S.principalAngles (T 1) = (T 1).principalAngles S :=
    Submodule.principalAngles_comm S (T 1) (hk.trans (hT_rank 1).symm)
  refine ⟨fun _ _ hxy ↦ Submodule.principalAngles_antitone S _ hxy,
    fun _ _ hxy ↦ antitone_discrepancyValues X (Fin.mk_le_mk.mpr hxy),
    fun i ↦ Submodule.principalAngles_nonneg S _ _,
    fun _ ↦ discrepancyValues_nonneg X _, fun m ↦ ?_⟩
  let r := min m (min k (n - k))
  let f : ℝ → ℝ := fun t ↦ ∑ i : Fin r, Real.arcsin ((toEuclideanLin (M t)).singularValues i)
  have hL : TauCeti.prefixSum m (fun i : Fin (min k (n - k)) ↦
      S.principalAngles (S.map (toEuclideanLin (NormedSpace.exp (Complex.I • X)))) i) = f 1 := by
    have hsum_eq : TauCeti.prefixSum m (fun i : Fin (min k (n - k)) ↦
        S.principalAngles (S.map (toEuclideanLin (NormedSpace.exp (Complex.I • X)))) i) =
        ∑ i : Fin r, S.principalAngles (T 1) i := by
      rw [← TauCeti.prefixSum_min m, TauCeti.prefixSum_def,
        filter_lt_eq_map_castLE (min_le_right m (min k (n - k))), Finset.sum_map,
        ← hT1]
      rfl
    rw [hsum_eq, hcomm1]
    dsimp [f]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Submodule.principalAngles_apply, hsin_eq 1]
  have hR : TauCeti.prefixSum m
      (fun i : Fin (min k (n - k)) ↦ discrepancyValues X ⟨i, by omega⟩) =
      discrepancyNorm X r := by
    rw [← prefixSum_discrepancyValues_eq X r, ← TauCeti.prefixSum_min m, TauCeti.prefixSum_def,
      TauCeti.prefixSum_def, filter_lt_eq_map_castLE (min_le_right m (min k (n - k))),
      filter_lt_eq_map_castLE (by omega : r ≤ n), Finset.sum_map, Finset.sum_map]
    rfl
  rw [hL, hR]
  have hf0 : f 0 = 0 := by
    have hM0 : M 0 = 0 := by
      simp [M, U, hSpmat_Smat]
    simp [f, hM0]
  rw [← sub_zero (f 1), ← hf0]
  have hU_cont : Continuous U :=
    continuous_matrix fun i j ↦ continuous_iff_continuousAt.mpr fun t₀ ↦
      (hasDerivAt_exp_I_smul_entry X t₀ i j).continuousAt
  have hM_cont : Continuous M :=
    (continuous_const.matrix_mul hU_cont).matrix_mul continuous_const
  have hf_cont : Continuous f := continuous_sum Finset.univ _ fun i _ ↦
    Real.continuous_arcsin.comp ((continuous_singularValues_rect (i : ℕ)).comp hM_cont)
  refine sub_le_of_forall_exists_step hf_cont.continuousOn fun t₀ ht₀ B hB ↦ ?_
  by_contra! hno
  let hseq : ℕ → ℝ := fun l ↦ (1 - t₀) / ((l : ℝ) + 2)
  have hh_pos (l : ℕ) : 0 < hseq l := div_pos (by linarith [ht₀.2]) (by positivity)
  have hh_le (l : ℕ) : t₀ + hseq l ≤ 1 := by
    linarith [div_le_self (by linarith [ht₀.2] : 0 ≤ 1 - t₀) (by linarith : (1 : ℝ) ≤ l + 2)]
  have hh_lim : Filter.Tendsto hseq Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
  let M' : Matrix (Fin (n - k)) (Fin k) ℂ := Spmatᴴ * (Complex.I • X * U t₀) * Smat
  have hM_entry (i : Fin (n - k)) (j : Fin k) :
      HasDerivAt (fun t ↦ M t i j) (M' i j) t₀ := by
    have hterm :
        HasDerivAt
          (fun t ↦ ∑ a : Fin n, ∑ b : Fin n, Spmatᴴ i a * (U t a b * Smat b j))
          (∑ a : Fin n, ∑ b : Fin n,
            Spmatᴴ i a * ((Complex.I • X * U t₀) a b * Smat b j)) t₀ := by
      refine HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦ ?_
      exact ((hasDerivAt_exp_I_smul_entry X t₀ a b).mul_const (Smat b j)).const_mul (Spmatᴴ i a)
    have hMeq : (fun t ↦ M t i j) =
        fun t ↦ ∑ a : Fin n, ∑ b : Fin n, Spmatᴴ i a * (U t a b * Smat b j) := by
      ext t
      simp only [M, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    have hM'eq : M' i j =
        ∑ a : Fin n, ∑ b : Fin n, Spmatᴴ i a * ((Complex.I • X * U t₀) a b * Smat b j) := by
      simp only [M', Matrix.mul_apply, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [hMeq, hM'eq]
    exact hterm
  have hM_deriv : HasDerivAt M M' t₀ := hasDerivAt_of_entry hM_entry
  obtain ⟨u₀, w₀, φ, hφ, hu₀, hw₀, hMu, _, hq⟩ :=
    tendsto_subseq_singularValues_deriv (m := r) (by omega) hM_deriv hh_pos hh_lim
  let s : ℝ → Fin r → ℝ := fun t i ↦ (toEuclideanLin (M t)).singularValues i
  have hs_nonneg (t : ℝ) (i : Fin r) : 0 ≤ s t i :=
    (toEuclideanLin (M t)).singularValues_nonneg i
  have hs_le_one (t : ℝ) (i : Fin r) : s t i ≤ 1 := by
    dsimp [s]
    rw [← hsin_eq t]
    exact Submodule.principalSines_le_one (T t) S i
  let I1 : Finset (Fin r) := Finset.univ.filter fun i ↦ s t₀ i = 1
  let Ilt : Finset (Fin r) := Finset.univ.filter fun i ↦ s t₀ i < 1
  have hsplit (l : ℕ) :
      (f (t₀ + hseq (φ l)) - f t₀) / hseq (φ l) =
        (∑ i ∈ I1, (Real.arcsin (s (t₀ + hseq (φ l)) i) - Real.arcsin (s t₀ i)) / hseq (φ l)) +
        (∑ i ∈ Ilt, (Real.arcsin (s (t₀ + hseq (φ l)) i) - Real.arcsin (s t₀ i)) /
          hseq (φ l)) := by
    dsimp [f, s]
    rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_union]
    · congr 1
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, I1,
        Ilt]
      exact eq_or_lt_of_le (hs_le_one t₀ i)
    · rw [Finset.disjoint_filter]
      intro i _ h1 h2
      linarith
  have hI1_nonpos (l : ℕ) :
      ∑ i ∈ I1, (Real.arcsin (s (t₀ + hseq (φ l)) i) - Real.arcsin (s t₀ i)) /
        hseq (φ l) ≤ 0 := by
    refine Finset.sum_nonpos fun i hi ↦ div_nonpos_of_nonpos_of_nonneg ?_ (hh_pos (φ l)).le
    have hi1 : s t₀ i = 1 := (Finset.mem_filter.mp hi).2
    have hle : Real.arcsin (s (t₀ + hseq (φ l)) i) ≤ Real.arcsin (s t₀ i) := by
      rw [hi1]
      exact Real.arcsin_le_arcsin (hs_le_one _ i)
    linarith
  have hlt_low (l : ℕ) :
      B ≤ ∑ i ∈ Ilt, (Real.arcsin (s (t₀ + hseq (φ l)) i) - Real.arcsin (s t₀ i)) /
        hseq (φ l) := by
    have hgt := hno (hseq (φ l)) (hh_pos (φ l)) (hh_le (φ l))
    have hdiv : B < (f (t₀ + hseq (φ l)) - f t₀) / hseq (φ l) :=
      (lt_div_iff₀ (hh_pos (φ l))).mpr hgt
    rw [hsplit l] at hdiv
    linarith [hI1_nonpos l]
  have hs_lim (i : Fin r) :
      Filter.Tendsto (fun l ↦ s (t₀ + hseq (φ l)) i) Filter.atTop (nhds (s t₀ i)) := by
    have ht_lim : Filter.Tendsto (fun l ↦ t₀ + hseq (φ l)) Filter.atTop (nhds t₀) := by
      simpa using (tendsto_const_nhds (x := t₀)).add (hh_lim.comp hφ.tendsto_atTop)
    have hcont : Continuous (fun t ↦ s t i) :=
      (continuous_singularValues_rect (i : ℕ)).comp hM_cont
    exact (hcont.tendsto t₀).comp ht_lim
  have hterm_lim (i : Fin r) (hi : i ∈ Ilt) :
      Filter.Tendsto
        (fun l ↦ (Real.arcsin (s (t₀ + hseq (φ l)) i) - Real.arcsin (s t₀ i)) / hseq (φ l))
        Filter.atTop
        (nhds ((Real.sqrt (1 - s t₀ i ^ 2))⁻¹ *
          (inner ℂ (w₀ i) (toEuclideanLin M' (u₀ i))).re)) := by
    have his_lt : s t₀ i < 1 := (Finset.mem_filter.mp hi).2
    have his_nn : 0 ≤ s t₀ i := hs_nonneg t₀ i
    have harc := Real.hasDerivAt_arcsin (by linarith : s t₀ i ≠ -1) his_lt.ne
    have hcont_dslope : ContinuousAt (dslope Real.arcsin (s t₀ i)) (s t₀ i) :=
      continuousAt_dslope_same.mpr harc.differentiableAt
    have hdslope_val : dslope Real.arcsin (s t₀ i) (s t₀ i) = (Real.sqrt (1 - s t₀ i ^ 2))⁻¹ := by
      rw [dslope_same, harc.deriv, one_div]
    have hslope_lim :
        Filter.Tendsto (fun l ↦ dslope Real.arcsin (s t₀ i) (s (t₀ + hseq (φ l)) i))
          Filter.atTop (nhds (Real.sqrt (1 - s t₀ i ^ 2))⁻¹) :=
      (hdslope_val ▸ hcont_dslope.tendsto).comp (hs_lim i)
    refine (hslope_lim.mul (hq i)).congr fun l ↦ ?_
    rw [mul_comm (dslope Real.arcsin (s t₀ i) _), div_mul_eq_mul_div, ← smul_eq_mul,
      sub_smul_dslope]
  have hIlt_lim := tendsto_sum Ilt hterm_lim
  have hB_le : B ≤ ∑ i ∈ Ilt,
      (Real.sqrt (1 - s t₀ i ^ 2))⁻¹ * (inner ℂ (w₀ i) (toEuclideanLin M' (u₀ i))).re :=
    ge_of_tendsto hIlt_lim (Filter.Eventually.of_forall hlt_low)
  let c : Fin r → ℝ := fun i ↦ Real.sqrt (1 - s t₀ i ^ 2)
  let a : Fin r → EuclideanSpace ℂ (Fin n) := fun i ↦ toEuclideanLin (U t₀ * Smat) (u₀ i)
  let b : Fin r → EuclideanSpace ℂ (Fin n) := fun i ↦ toEuclideanLin Spmat (w₀ i)
  let q : Fin r → EuclideanSpace ℂ (Fin n) :=
    fun i ↦ ((c i)⁻¹ : ℂ) • toEuclideanLin Smat (toEuclideanLin Smatᴴ (a i))
  have hc_pos (i : Fin r) (hi : i ∈ Ilt) : 0 < c i := by
    have his_lt : s t₀ i < 1 := (Finset.mem_filter.mp hi).2
    have his_nn : 0 ≤ s t₀ i := hs_nonneg t₀ i
    exact Real.sqrt_pos.mpr (by nlinarith)
  have hc_sq (i : Fin r) (hi : i ∈ Ilt) : c i ^ 2 = 1 - s t₀ i ^ 2 := by
    have his_lt : s t₀ i < 1 := (Finset.mem_filter.mp hi).2
    have his_nn : 0 ≤ s t₀ i := hs_nonneg t₀ i
    exact Real.sq_sqrt (by nlinarith)
  have ha_inner (i j : Fin r) : inner ℂ (a i) (a j) = if i = j then 1 else 0 := by
    have hUt : (U t₀)ᴴ * U t₀ = 1 := by simpa [star_eq_conjTranspose] using (hU_mem t₀).1
    have hUS : (U t₀ * Smat)ᴴ * (U t₀ * Smat) = 1 := by
      calc (U t₀ * Smat)ᴴ * (U t₀ * Smat) = Smatᴴ * ((U t₀)ᴴ * U t₀) * Smat := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hUt, Matrix.mul_one, hSmat_iso]
    dsimp [a]
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← toEuclideanLin_mul_apply, hUS, toLpLin_one, LinearMap.id_apply,
      orthonormal_iff_ite.mp hu₀ i j]
  have hb_inner (i j : Fin r) : inner ℂ (b i) (b j) = if i = j then 1 else 0 := by
    dsimp [b]
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← toEuclideanLin_mul_apply, hSpmat_iso, toLpLin_one, LinearMap.id_apply,
      orthonormal_iff_ite.mp hw₀ i j]
  have hbq_inner (i j : Fin r) : inner ℂ (b i) (q j) = 0 := by
    dsimp [b, q]
    rw [inner_smul_right, ← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_mul_apply, hSpmat_Smat,
      map_zero, LinearMap.zero_apply, inner_zero_right, mul_zero]
  have hqb_inner (i j : Fin r) : inner ℂ (q i) (b j) = 0 := by
    rw [← inner_conj_symm, hbq_inner j i, map_zero]
  have ha_decomp (i : Fin r) (hi : i ∈ Ilt) :
      a i = (c i : ℂ) • q i + (s t₀ i : ℂ) • b i := by
    have h1 : toEuclideanLin (Smat * Smatᴴ) (a i) = (c i : ℂ) • q i := by
      rw [toEuclideanLin_mul_apply]
      change toEuclideanLin Smat (toEuclideanLin Smatᴴ (a i)) =
        (c i : ℂ) • ((c i : ℂ)⁻¹ • toEuclideanLin Smat (toEuclideanLin Smatᴴ (a i)))
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hc_pos i hi).ne'), one_smul]
    have h2 : toEuclideanLin (Spmat * Spmatᴴ) (a i) = (s t₀ i : ℂ) • b i := by
      have hMa : toEuclideanLin Spmatᴴ (a i) = toEuclideanLin (M t₀) (u₀ i) := by
        dsimp only [a, M]
        rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc Spmatᴴ (U t₀) Smat]
      dsimp only [b, s]
      rw [toEuclideanLin_mul_apply, hMa, hMu i, map_smul]
    calc a i = toEuclideanLin 1 (a i) := by simp
      _ = toEuclideanLin (Smat * Smatᴴ + Spmat * Spmatᴴ) (a i) := by rw [hpart]
      _ = toEuclideanLin (Smat * Smatᴴ) (a i) + toEuclideanLin (Spmat * Spmatᴴ) (a i) := by
          rw [map_add, LinearMap.add_apply]
      _ = (c i : ℂ) • q i + (s t₀ i : ℂ) • b i := by rw [h1, h2]
  have hq_inner (i j : Fin r) (hi : i ∈ Ilt) (hj : j ∈ Ilt) :
      inner ℂ (q i) (q j) = if i = j then 1 else 0 := by
    have hrel : inner ℂ (a i) (a j) =
        (c i : ℂ) * (c j : ℂ) * inner ℂ (q i) (q j) +
        (s t₀ i : ℂ) * (s t₀ j : ℂ) * inner ℂ (b i) (b j) := by
      conv_lhs => rw [ha_decomp i hi, ha_decomp j hj]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, hqb_inner, hbq_inner, mul_zero, add_zero, zero_add]
      ring
    rw [ha_inner i j, hb_inner i j] at hrel
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte] at hrel ⊢
      have hcsqC : (c i : ℂ) * (c i : ℂ) = 1 - (s t₀ i : ℂ) * (s t₀ i : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, hc_sq i hi]
        push_cast
        ring
      have hne : (c i : ℂ) * (c i : ℂ) ≠ 0 := by
        have hpos : (c i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc_pos i hi).ne'
        exact mul_ne_zero hpos hpos
      apply mul_left_cancel₀ hne
      have hrel' : (c i : ℂ) * (c i : ℂ) * inner ℂ (q i) (q i) =
          1 - (s t₀ i : ℂ) * (s t₀ i : ℂ) :=
        eq_sub_of_add_eq (by simpa [mul_one] using hrel.symm)
      rw [hrel', hcsqC, mul_one]
    · simp only [hij, ↓reduceIte, mul_zero, add_zero] at hrel ⊢
      have hne : (c i : ℂ) * (c j : ℂ) ≠ 0 := mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (hc_pos i hi).ne')
        (Complex.ofReal_ne_zero.mpr (hc_pos j hj).ne')
      exact mul_eq_zero.mp hrel.symm |>.resolve_left hne
  have hterm_id (i : Fin r) (hi : i ∈ Ilt) :
      (c i)⁻¹ * (inner ℂ (w₀ i) (toEuclideanLin M' (u₀ i))).re =
        (inner ℂ (b i) (toEuclideanLin (Complex.I • X) (q i))).re := by
    have hM'a : toEuclideanLin M' (u₀ i) =
        toEuclideanLin Spmatᴴ (toEuclideanLin (Complex.I • X) (a i)) := by
      dsimp [M', a]
      rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
      congr 1
      simp only [Matrix.mul_assoc]
    have hinner_eq : inner ℂ (w₀ i) (toEuclideanLin M' (u₀ i)) =
        (c i : ℂ) * inner ℂ (b i) (toEuclideanLin (Complex.I • X) (q i)) +
        (s t₀ i : ℂ) * inner ℂ (b i) (toEuclideanLin (Complex.I • X) (b i)) := by
      rw [hM'a, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
      change inner ℂ (b i) (toEuclideanLin (Complex.I • X) (a i)) = _
      rw [ha_decomp i hi]
      simp only [map_add, map_smul, inner_add_right, inner_smul_right]
    have hre_eq : (inner ℂ (w₀ i) (toEuclideanLin M' (u₀ i))).re =
        c i * (inner ℂ (b i) (toEuclideanLin (Complex.I • X) (q i))).re := by
      rw [hinner_eq, Complex.add_re]
      have h1 : ((c i : ℂ) * inner ℂ (b i) (toEuclideanLin (Complex.I • X) (q i))).re =
          c i * (inner ℂ (b i) (toEuclideanLin (Complex.I • X) (q i))).re := by
        simp [Complex.mul_re]
      have hbi : (inner ℂ (b i) (toEuclideanLin (Complex.I • X) (b i))).re = 0 :=
        re_inner_I_smul_isHermitian_self hX (b i)
      have h2 : ((s t₀ i : ℂ) * inner ℂ (b i) (toEuclideanLin (Complex.I • X) (b i))).re = 0 := by
        rw [Complex.mul_re, hbi]
        simp
      rw [h1, h2, add_zero]
    rw [hre_eq, ← mul_assoc, inv_mul_cancel₀ (hc_pos i hi).ne', one_mul]
  let iso := Ilt.orderIsoOfFin rfl
  let uI : Fin Ilt.card → EuclideanSpace ℂ (Fin n) := fun j ↦ b (iso j).1
  let vI : Fin Ilt.card → EuclideanSpace ℂ (Fin n) := fun j ↦ q (iso j).1
  have huI : Orthonormal ℂ uI := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    dsimp [uI]
    simp only [hb_inner, Subtype.coe_inj, iso.injective.eq_iff]
  have hvI : Orthonormal ℂ vI := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    dsimp [vI]
    simp only [hq_inner _ _ (iso j₁).2 (iso j₂).2, Subtype.coe_inj, iso.injective.eq_iff]
  have htrI : ∑ j : Fin Ilt.card, inner ℂ (uI j) (vI j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hbq_inner (iso j).1 (iso j).1
  have hdisc := sum_re_inner_le_discrepancyNorm (Complex.I • X) huI hvI htrI
  rw [discrepancyNorm_smul, Complex.norm_I, one_mul] at hdisc
  have hcard_le : Ilt.card ≤ r := by simpa using Ilt.card_le_univ
  have hdisc' := hdisc.trans (monotone_discrepancyNorm X hcard_le)
  have hsum_eq : ∑ i ∈ Ilt, (c i)⁻¹ * (inner ℂ (w₀ i) (toEuclideanLin M' (u₀ i))).re =
      ∑ j : Fin Ilt.card, (inner ℂ (uI j) (toEuclideanLin (Complex.I • X) (vI j))).re := by
    rw [← Finset.sum_attach Ilt]
    calc ∑ x : Ilt, (c x.1)⁻¹ * (inner ℂ (w₀ x.1) (toEuclideanLin M' (u₀ x.1))).re
        = ∑ x : Ilt, (inner ℂ (b x.1) (toEuclideanLin (Complex.I • X) (q x.1))).re :=
          Finset.sum_congr rfl fun x _ ↦ hterm_id x.1 x.2
      _ = ∑ j : Fin Ilt.card, (inner ℂ (uI j) (toEuclideanLin (Complex.I • X) (vI j))).re :=
          (Equiv.sum_comp iso.toEquiv
            (fun x : Ilt ↦ (inner ℂ (b x.1) (toEuclideanLin (Complex.I • X) (q x.1))).re)).symm
  have hsum_le : ∑ i ∈ Ilt,
      (Real.sqrt (1 - s t₀ i ^ 2))⁻¹ * (inner ℂ (w₀ i) (toEuclideanLin M' (u₀ i))).re ≤
      discrepancyNorm X r := by
    simpa [c, hsum_eq] using hdisc'
  linarith

open scoped Matrix.Norms.Operator in
private lemma exp_I_pi_smul_proj {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hP : P * P = P) :
    NormedSpace.exp ((Complex.I * Real.pi) • P) = 1 + (-2 : ℂ) • P := by
  have hpow : ∀ m : ℕ, ((Complex.I * Real.pi) • P) ^ (m + 1) =
      ((Complex.I * Real.pi) ^ (m + 1)) • P := by
    intro m
    induction m with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, ih, smul_mul_smul_comm, hP, ← pow_succ]
  have hsum : (∑' k : ℕ, (((k + 1).factorial : ℂ)⁻¹ * (Complex.I * Real.pi) ^ (k + 1))) = -2 := by
    have hexp : Complex.exp (Complex.I * Real.pi) =
        ∑' m : ℕ, (m.factorial : ℂ)⁻¹ * (Complex.I * Real.pi) ^ m := by
      rw [Complex.exp_eq_exp_ℂ, congrFun (NormedSpace.exp_eq_tsum ℂ) (Complex.I * Real.pi)]
      simp [smul_eq_mul]
    have hsummC : Summable (fun m : ℕ ↦ (m.factorial : ℂ)⁻¹ * (Complex.I * Real.pi) ^ m) := by
      simpa [smul_eq_mul] using NormedSpace.expSeries_summable' (𝕂 := ℂ) (Complex.I * Real.pi)
    have hsplit := hsummC.tsum_eq_zero_add
    have hexp_val : Complex.exp (Complex.I * Real.pi) = -1 := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    rw [← hexp, hexp_val] at hsplit
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one] at hsplit
    linear_combination -hsplit
  have hexp_mat : NormedSpace.exp ((Complex.I * Real.pi) • P) =
      ∑' m : ℕ, ((m.factorial : ℂ)⁻¹) • ((Complex.I * Real.pi) • P) ^ m :=
    congrFun (NormedSpace.exp_eq_tsum ℂ) ((Complex.I * Real.pi) • P)
  have hsummable :
      Summable (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹) • ((Complex.I * Real.pi) • P) ^ m) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) ((Complex.I * Real.pi) • P)
  have hsplit_mat := hsummable.tsum_eq_zero_add
  rw [← hexp_mat] at hsplit_mat
  have htail :
      (∑' k : ℕ, (((k + 1).factorial : ℂ)⁻¹) • ((Complex.I * Real.pi) • P) ^ (k + 1)) =
        (-2 : ℂ) • P := by
    have hterm (k : ℕ) :
        (((k + 1).factorial : ℂ)⁻¹) • ((Complex.I * Real.pi) • P) ^ (k + 1) =
          (((k + 1).factorial : ℂ)⁻¹ * (Complex.I * Real.pi) ^ (k + 1)) • P := by
      rw [hpow k, smul_smul]
    simp_rw [hterm]
    let sm : ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
      (ContinuousLinearMap.id ℂ ℂ).smulRight P
    have hsumm :
        Summable (fun k : ℕ ↦ ((k + 1).factorial : ℂ)⁻¹ * (Complex.I * Real.pi) ^ (k + 1)) := by
      have h0 : Summable (fun m : ℕ ↦ (m.factorial : ℂ)⁻¹ * (Complex.I * Real.pi) ^ m) := by
        simpa [smul_eq_mul] using NormedSpace.expSeries_summable' (𝕂 := ℂ) (Complex.I * Real.pi)
      exact h0.comp_injective Nat.succ_injective
    have hmap := sm.map_tsum hsumm
    simpa [sm, hsum] using hmap.symm
  simpa [htail] using hsplit_mat

/-- Concrete non-diagonal $3 \times 3$ Hermitian matrix and non-coordinate $1$-dimensional
subspace demonstrating `hX`, `hk`, strictly positive principal angle, and Theorem 4.22
joint non-vacuity. -/
theorem witness_principalAngles_three :
    ∃ (X : Matrix (Fin 3) (Fin 3) ℂ) (S : Submodule ℂ (EuclideanSpace ℂ (Fin 3))),
      X.IsHermitian ∧ X 0 1 ≠ 0 ∧ Module.finrank ℂ S = 1 ∧
      (∀ i : Fin 3, S ≠ Submodule.span ℂ {EuclideanSpace.single i (1 : ℂ)}) ∧
      0 < S.principalAngles (S.map (toEuclideanLin (NormedSpace.exp (Complex.I • X)))) 0 ∧
      TauCeti.IsWeaklyMajorizedBy
        (fun i : Fin (min 1 (3 - 1)) ↦
          S.principalAngles (S.map (toEuclideanLin (NormedSpace.exp (Complex.I • X)))) i)
        (fun i : Fin (min 1 (3 - 1)) ↦ discrepancyValues X ⟨i, by omega⟩) := by
  let P : Matrix (Fin 3) (Fin 3) ℂ := !![(1 / 2 : ℂ), 1 / 2, 0; 1 / 2, 1 / 2, 0; 0, 0, 0]
  let X : Matrix (Fin 3) (Fin 3) ℂ := (Real.pi : ℂ) • P
  let v : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := Submodule.span ℂ {v}
  have hX : X.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, P, RCLike.star_def]
  have hX01 : X 0 1 ≠ 0 := by
    simp [X, P, Real.pi_ne_zero]
  have hv0 : v ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x 0) h
    simp [v] at h0
  have hk : Module.finrank ℂ S = 1 := finrank_span_singleton hv0
  have hnoncoord : ∀ i : Fin 3, S ≠ Submodule.span ℂ {EuclideanSpace.single i (1 : ℂ)} := by
    intro i hi
    have hvmem : v ∈ Submodule.span ℂ {EuclideanSpace.single i (1 : ℂ)} := by
      rw [← hi]
      exact Submodule.subset_span (Set.mem_singleton v)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvmem
    fin_cases i
    · have h2 := congrArg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x 2) hc
      simp [v, EuclideanSpace.single] at h2
    · have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x 0) hc
      simp [v, EuclideanSpace.single] at h0
    · have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x 0) hc
      simp [v, EuclideanSpace.single] at h0
  have hPP : P * P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hexp : NormedSpace.exp (Complex.I • X) = 1 + (-2 : ℂ) • P := by
    rw [show Complex.I • X = (Complex.I * Real.pi) • P from smul_smul Complex.I (Real.pi : ℂ) P]
    exact exp_I_pi_smul_proj P hPP
  let T := S.map (toEuclideanLin (NormedSpace.exp (Complex.I • X)))
  have hT_rank : Module.finrank ℂ T = 1 := by
    rw [← hk]
    exact (Submodule.equivMapOfInjective (toEuclideanLin (NormedSpace.exp (Complex.I • X)))
      (toEuclideanLin_map_exp_injective (Complex.I • X)) S).finrank_eq.symm
  have hpos : 0 < S.principalAngles T 0 := by
    refine lt_of_le_of_ne (Submodule.principalAngles_nonneg S T 0) (fun h0 ↦ ?_)
    have hall : S.principalAngles T = 0 := by
      ext i
      refine le_antisymm ?_ (Submodule.principalAngles_nonneg S T i)
      simpa [← h0] using Submodule.principalAngles_antitone S T (Nat.zero_le i)
    have hle : S ≤ T := (Submodule.principalAngles_eq_zero_iff S T).mp hall
    have heq : S = T := Submodule.eq_of_le_of_finrank_eq hle (hk.trans hT_rank.symm)
    have himg : toEuclideanLin (NormedSpace.exp (Complex.I • X)) v ∈ S := by
      rw [heq]
      exact Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_singleton v))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp himg
    rw [hexp] at hc
    have hc0 := congrArg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x 0) hc
    have hc2 := congrArg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x 2) hc
    simp only [PiLp.smul_apply, smul_eq_mul, toLpLin_apply, mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, P, v] at hc0 hc2
    norm_num at hc0 hc2
    have hc_zero : c = 0 := by linear_combination hc0
    rw [hc_zero] at hc2
    norm_num at hc2
  exact ⟨X, S, hX, hX01, hk, hnoncoord, hpos,
    isWeaklyMajorizedBy_principalAngles_restrict_exp_I_smul hX S hk⟩

end PrincipalAngles

end Papers.arxiv_2111_11855
