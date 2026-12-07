module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Yaskov, "Marchenko-Pastur law for a
   random tensor model", arXiv:2111.04296, https://arxiv.org/abs/2111.04296, DOI:
   https://doi.org/10.1214/23-ecp527. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.QuadraticMarchenkoPastur
public import Mathlib.Data.Finset.Powerset
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Core Definitions and General Marchenko–Pastur Criterion (`arXiv:2111.04296`)

This module defines the symmetric random tensor model, sample covariance empirical spectral
convergence, quadratic-form weak concentration Condition `(A)`, elementary symmetric random
polynomials, and establishes Theorem 2.1 of Yaskov (*Electron. Commun. Probab.* **28**, 2023,
`arXiv:2111.04296`) together with a Rademacher non-vacuity witness.

## Main declarations

* `Papers.arxiv_2111_04296.tensorProductIndex`: the index type `[n]_d` of `d`-element subsets of
  `Fin n`, of cardinality `n.choose d`.
* `Papers.arxiv_2111_04296.symmetricTensorVector`: vectorization of the symmetric tensor
  `X^{\otimes d}` indexed by `[n]_d` with entries `∏ α ∈ i, X α`.
* `Papers.arxiv_2111_04296.IsRandomTensorModel`: Definition 1.1.
* `Papers.arxiv_2111_04296.IsIIDSampleMatrix`: i.i.d. sample columns for equation (1).
* `Papers.arxiv_2111_04296.HasEmpiricalMPConvergence`: almost-sure weak convergence of the
  empirical spectral distribution of `N⁻¹ ∑_{k=1}^N x_{pk} x_{pk}ᵀ` to `μ_ρ` (equation (2)).
* `Papers.arxiv_2111_04296.ConditionA`: quadratic-form concentration condition `(A)`.
* `Papers.arxiv_2111_04296.elemSymmRV`: elementary symmetric polynomial `S_n^{(d)}`.
* `Papers.arxiv_2111_04296.theorem_2_1_part1`, `Papers.arxiv_2111_04296.theorem_2_1_part2`:
  Theorem 2.1.
* `Papers.arxiv_2111_04296.rademacherTensorModel_nonvacuous`: non-vacuity witness for the
  symmetric random tensor model.

## Source correspondence

* `main.tex`:
  * Equation (1) (lines 85–88): `IsIIDSampleMatrix` and `Matrix.sampleCovariance`.
  * Definition 1.1 (lines 91–93): `IsRandomTensorModel`.
  * Condition `(A)` (line 115): `ConditionA`.
  * Theorem 2.1 (equation (2), lines 117–123):
    `HasEmpiricalMPConvergence`, `theorem_2_1_part1`, `theorem_2_1_part2`.
  * Display equation on line 150: `elemSymmRV`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Matrix ProbabilityTheory Set Topology
open scoped ComplexOrder ENNReal NNReal

namespace Papers.arxiv_2111_04296

/-- The index set `[n]_d = {i ⊆ {1, …, n} : |i| = d}` of `d`-element subsets of `Fin n`. -/
abbrev tensorProductIndex (n d : ℕ) : Type :=
  {s : Finset (Fin n) // s.card = d}

/-- Equivalence between `tensorProductIndex n d` and
`(Finset.univ : Finset (Fin n)).powersetCard d`. -/
def tensorProductIndexEquivPowersetCard (n d : ℕ) :
    tensorProductIndex n d ≃ (Finset.univ : Finset (Fin n)).powersetCard d where
  toFun i := ⟨i.1, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, i.2⟩⟩
  invFun s := ⟨s.1, (Finset.mem_powersetCard.1 s.2).2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

lemma card_tensorProductIndex (n d : ℕ) :
    Fintype.card (tensorProductIndex n d) = n.choose d := by
  rw [Fintype.card_congr (tensorProductIndexEquivPowersetCard n d), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma nonempty_tensorProductIndex {n d : ℕ} (hd : d ≤ n) :
    Nonempty (tensorProductIndex n d) := by
  rw [← Fintype.card_pos_iff, card_tensorProductIndex]
  exact Nat.choose_pos hd

/-- Vectorization of the symmetric tensor `X^{\otimes d}` indexed by `[n]_d`: the entry at
`i ∈ [n]_d` is `∏ α ∈ i, X α`. -/
@[expose]
def symmetricTensorVector {n d : ℕ} (X : Fin n → ℝ) (i : tensorProductIndex n d) : ℝ :=
  ∏ α ∈ i.1, X α

@[simp]
lemma symmetricTensorVector_apply {n d : ℕ} (X : Fin n → ℝ) (i : tensorProductIndex n d) :
    symmetricTensorVector X i = ∏ α ∈ i.1, X α :=
  rfl

lemma measurable_symmetricTensorVector {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ α, Measurable (X α)) :
    Measurable (fun ω ↦ symmetricTensorVector (d := d) (fun α ↦ X α ω)) := by
  rw [measurable_pi_iff]
  intro i
  simp only [symmetricTensorVector_apply]
  exact Finset.measurable_prod i.1 fun α _ ↦ hX α

/-- **Definition 1.1**: a random vector `x` in `ℝ^{[n]_d}` follows the random tensor
model with parameters `d ≤ n` if there exist independent centered unit-variance random variables
`X_1, …, X_n` such that `x_i = ∏_{α ∈ i} X_α` for every `d`-element subset `i ⊆ {1, …, n}`. -/
@[expose]
def IsRandomTensorModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (n d : ℕ) (x : Ω → tensorProductIndex n d → ℝ) : Prop :=
  d ≤ n ∧
  ∃ X : Fin n → Ω → ℝ,
    (∀ α, Measurable (X α)) ∧
    iIndepFun X P ∧
    (∀ α, Integrable (X α) P) ∧
    (∀ α, ∫ ω, X α ω ∂P = 0) ∧
    (∀ α, Integrable (fun ω ↦ X α ω ^ 2) P) ∧
    (∀ α, ∫ ω, X α ω ^ 2 ∂P = 1) ∧
    (∀ ω i, x ω i = ∏ α ∈ i.1, X α ω)

lemma IsRandomTensorModel.le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ}
    {x : Ω → tensorProductIndex n d → ℝ} (h : IsRandomTensorModel P n d x) : d ≤ n :=
  h.1

lemma IsRandomTensorModel.measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n d : ℕ}
    {x : Ω → tensorProductIndex n d → ℝ} (h : IsRandomTensorModel P n d x) : Measurable x := by
  obtain ⟨_, X, hX_meas, _, _, _, _, _, hx_eq⟩ := h
  have hfun : x = fun ω ↦ symmetricTensorVector (d := d) (fun α ↦ X α ω) := by
    ext ω i
    exact hx_eq ω i
  rw [hfun]
  exact measurable_symmetricTensorVector hX_meas

/-- Independent and identically distributed sample columns `x_{p,1}, …, x_{p,N}` distributed as `x`
forming the `ι × Fin N` data matrix whose sample covariance is `\widehat{\Sigma}_N` (equation (1)).
-/
@[expose]
def IsIIDSampleMatrix {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} (P : Measure Ω)
    (N : ℕ) (x : Ω → ι → ℝ) (X : Ω → Matrix ι (Fin N) ℝ) : Prop :=
  iIndepFun (fun (k : Fin N) (ω : Ω) (i : ι) ↦ X ω i k) P ∧
  ∀ k : Fin N, IdentDistrib (fun (ω : Ω) (i : ι) ↦ X ω i k) x P P

/-- Almost-sure weak convergence of the empirical spectral distribution `\mu_{\widehat{\Sigma}_N}`
of the sample covariance matrix `Matrix.sampleCovariance (X N ω)` to the Marchenko–Pastur law
`\mu_\rho` (equation (2)). -/
@[expose]
def HasEmpiricalMPConvergence {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, DecidableEq (ι N)] [∀ N, Nonempty (ι N)]
    (X : ∀ N, Ω → Matrix (ι N) (Fin N) ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ) : Prop :=
  ∀ᵐ ω ∂P, Tendsto
    (fun N ↦ (Matrix.sampleCovariance (X N ω)).spectralMeasure
      (Matrix.isHermitian_sampleCovariance (X N ω)))
    atTop
    (𝓝 ⟨TauCeti.Probability.marchenkoPastur ⟨ρ, hρ⟩,
      TauCeti.Probability.isProbabilityMeasure_marchenkoPastur _⟩)

/-- **Condition `(A)`** (line 115): `(x_pᵀ A_p x_p - tr A_p) / p → 0` in probability for every
deterministic sequence of symmetric positive semidefinite matrices `A_p` with `‖A_p‖ ≤ 1`. -/
@[expose]
def ConditionA {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, DecidableEq (ι N)]
    (x : ∀ N, Ω → ι N → ℝ) : Prop :=
  open scoped Matrix.Norms.L2Operator in
  ∀ A : ∀ N, Matrix (ι N) (ι N) ℝ,
    (∀ N, (A N).PosSemidef) →
    (∀ N, ‖A N‖ ≤ 1) →
    TendstoInMeasure P
      (fun N ω ↦ ((x N ω ⬝ᵥ (A N *ᵥ x N ω)) - (A N).trace) / (Fintype.card (ι N) : ℝ)) atTop 0

/-- Elementary symmetric polynomial
`S_n^{(d)} = \sum_{1 \le i_1 < \dots < i_d \le n} Z_{i_1} \cdots Z_{i_d}` evaluated on the first
`n` variables `Z 0, …, Z (n - 1)`. -/
@[expose]
def elemSymmRV {Ω : Type*} (n d : ℕ) (Z : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  Multiset.esymm ((Finset.univ : Finset (Fin n)).val.map fun k ↦ Z k.1 ω) d

@[simp]
lemma elemSymmRV_apply {Ω : Type*} (n d : ℕ) (Z : ℕ → Ω → ℝ) (ω : Ω) :
    elemSymmRV n d Z ω =
      Multiset.esymm ((Finset.univ : Finset (Fin n)).val.map fun k ↦ Z k.1 ω) d :=
  rfl

lemma elemSymmRV_eq_sum_tensorProductIndex {Ω : Type*} (n d : ℕ) (Z : ℕ → Ω → ℝ) (ω : Ω) :
    elemSymmRV n d Z ω = ∑ i : tensorProductIndex n d, ∏ α ∈ i.1, Z α.1 ω := by
  rw [elemSymmRV_apply, Finset.esymm_map_val]
  refine Finset.sum_bij
    (fun s (hs : s ∈ (Finset.univ : Finset (Fin n)).powersetCard d) ↦
      (⟨s, (Finset.mem_powersetCard.1 hs).2⟩ : tensorProductIndex n d))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun i _ ↦ ⟨i.1, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, i.2⟩, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma reindex_posSemidef {ι κ : Type*} (e : ι ≃ κ) {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) :
    (A.submatrix e.symm e.symm).PosSemidef := by
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using
      congrFun (congrFun hA.1 (e.symm i)) (e.symm j)
  · have hsum : (v.sum fun i xi ↦ v.sum fun j xj ↦
        star xi * A.submatrix e.symm e.symm i j * xj) =
      ((v.equivMapDomain e.symm).sum fun i xi ↦ (v.equivMapDomain e.symm).sum fun j xj ↦
        star xi * A i j * xj) := by
      rw [Finsupp.sum_equivMapDomain]
      refine Finsupp.sum_congr fun i _ ↦ ?_
      rw [Finsupp.sum_equivMapDomain]
      simp
    rw [hsum]
    exact hA.2 (v.equivMapDomain e.symm)

private lemma reindex_l2_opNorm_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    open scoped Matrix.Norms.L2Operator in
    ‖A.submatrix e.symm e.symm‖ ≤ ‖A‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  let leq : EuclideanSpace ℝ κ ≃ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x.ofLp (e i))
      invFun := fun y ↦ WithLp.toLp 2 (fun j ↦ y.ofLp (e.symm j))
      left_inv := fun x ↦ by ext j; simp
      right_inv := fun y ↦ by ext i; simp
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
  let iso : EuclideanSpace ℝ κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
    leq.isometryOfInner fun x y ↦ by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, leq,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mul_comm]
      exact e.sum_comp fun j ↦ x.ofLp j * y.ofLp j
  let T := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
  have heq :
      ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
        (A.submatrix e.symm e.symm)) v = iso.symm (T (iso v)) := by
    ext j
    simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', T,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.submatrix_apply]
    change (fun k ↦ A (e.symm j) (e.symm k)) ⬝ᵥ v.ofLp = ∑ i, A (e.symm j) i * v.ofLp (e i)
    rw [dotProduct]
    simpa using (e.sum_comp fun k ↦ A (e.symm j) (e.symm k) * v.ofLp k).symm
  rw [heq, iso.symm.norm_map]
  exact (T.le_opNorm (iso v)).trans_eq (by rw [iso.norm_map])

private lemma reindex_l2_opNorm {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    open scoped Matrix.Norms.L2Operator in
    ‖A.submatrix e.symm e.symm‖ = ‖A‖ := by
  open scoped Matrix.Norms.L2Operator in
  refine le_antisymm (reindex_l2_opNorm_le e A) ?_
  have hback : (A.submatrix e.symm e.symm).submatrix e e = A := by
    ext i j
    simp
  conv_rhs => rw [← hback]
  simpa using reindex_l2_opNorm_le e.symm (A.submatrix e.symm e.symm)

private lemma reindex_sampleCovariance {ι κ : Type*} (e : ι ≃ κ) {N : ℕ}
    (X : Matrix ι (Fin N) ℝ) :
    Matrix.sampleCovariance (X.submatrix e.symm id) =
      (Matrix.sampleCovariance X).submatrix e.symm e.symm := by
  ext i j
  simp [Matrix.sampleCovariance_apply]

private lemma reindex_spectralMeasure {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] (e : ι ≃ κ) (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (hAe : (A.submatrix e.symm e.symm).IsHermitian) :
    (A.submatrix e.symm e.symm).spectralMeasure hAe = A.spectralMeasure hA := by
  apply Subtype.ext
  have hchar : (A.submatrix e.symm e.symm).charpoly = Polynomial.X ^ 0 * A.charpoly := by
    rw [pow_zero, one_mul]
    exact Matrix.charpoly_reindex e A
  have hmeas := Matrix.spectralMeasure_toMeasure_of_charpoly_eq_X_pow_mul hAe hA hchar
  have hcard : (Fintype.card ι : ℝ≥0∞) / (Fintype.card κ : ℝ≥0∞) = 1 := by
    rw [Fintype.card_congr e]
    exact ENNReal.div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  simpa [hcard] using hmeas

/-- **Theorem 2.1 (sufficiency)**: if `p(N)/N → ρ > 0`, `{x_{p,k}}_{k=1}^N` are
i.i.d. copies of `x_p`, and Condition `(A)` holds, then almost surely the empirical spectral
distribution of `\widehat{\Sigma}_N` converges weakly to the Marchenko–Pastur law `\mu_\rho`. -/
theorem theorem_2_1_part1
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, DecidableEq (ι N)] [∀ N, Nonempty (ι N)]
    {ρ : ℝ} (hρ : 0 < ρ)
    (hlim : Tendsto (fun N ↦ (Fintype.card (ι N) : ℝ) / (N : ℝ)) atTop (𝓝 ρ))
    {x : ∀ N, Ω → ι N → ℝ} (hx_meas : ∀ N, Measurable (x N))
    (hA : ConditionA P x)
    {X : ∀ N, Ω → Matrix (ι N) (Fin N) ℝ}
    (hX_iid : ∀ N, IsIIDSampleMatrix P N (x N) (X N)) :
    HasEmpiricalMPConvergence P X ρ hρ.le := by
  let p : ℕ → ℕ := fun N ↦ Fintype.card (ι N)
  let e : ∀ N, ι N ≃ Fin (p N) := fun N ↦ Fintype.equivFin (ι N)
  have : ∀ N, Nonempty (Fin (p N)) := fun N ↦ (e N).symm.nonempty
  let x' : ∀ N, Ω → Fin (p N) → ℝ := fun N ω j ↦ x N ω ((e N).symm j)
  let X' : ∀ N, Ω → Matrix (Fin (p N)) (Fin N) ℝ := fun N ω ↦ (X N ω).submatrix (e N).symm id
  have hx'_meas : ∀ N, Measurable (x' N) := fun N ↦
    Measurable.of_eval fun j ↦ (measurable_pi_apply _).comp (hx_meas N)
  have hA' : HasQuadFormConcentration P x' := by
    intro B hB_psd hB_norm
    let A : ∀ N, Matrix (ι N) (ι N) ℝ := fun N ↦ (B N).submatrix (e N) (e N)
    have hA_psd : ∀ N, (A N).PosSemidef := fun N ↦ by
      simpa [A] using reindex_posSemidef (e N).symm (hB_psd N)
    have hA_norm : ∀ N, open scoped Matrix.Norms.L2Operator in ‖A N‖ ≤ 1 := fun N ↦ by
      open scoped Matrix.Norms.L2Operator in
      have hnorm_eq : ‖A N‖ = ‖B N‖ := by
        simpa [A] using reindex_l2_opNorm (e N).symm (B N)
      rw [hnorm_eq]
      exact hB_norm N
    have hconc := hA A hA_psd hA_norm
    have hfun_eq :
        (fun N ω ↦ ((x' N ω ⬝ᵥ (B N *ᵥ x' N ω)) - (B N).trace) / (p N : ℝ)) =
        (fun N ω ↦ ((x N ω ⬝ᵥ (A N *ᵥ x N ω)) - (A N).trace) / (Fintype.card (ι N) : ℝ)) := by
      ext N ω
      have hquad : x' N ω ⬝ᵥ (B N *ᵥ x' N ω) = x N ω ⬝ᵥ (A N *ᵥ x N ω) := by
        simp only [x', A, dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
        rw [← (e N).sum_comp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Equiv.symm_apply_apply]
        congr 1
        rw [← (e N).sum_comp]
        simp
      have htr : (B N).trace = (A N).trace := by
        simp only [A, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
        rw [← (e N).sum_comp]
      rw [hquad, htr]
    rw [hfun_eq]
    exact hconc
  have hX'_indep : ∀ N, iIndepFun (fun (k : Fin N) (ω : Ω) (j : Fin (p N)) ↦ X' N ω j k) P := by
    intro N
    let φ : Fin N → (ι N → ℝ) → (Fin (p N) → ℝ) := fun _ v j ↦ v ((e N).symm j)
    have hφ : ∀ k, Measurable (φ k) := fun _ ↦ Measurable.of_eval fun j ↦ measurable_pi_apply _
    exact (hX_iid N).1.comp φ hφ
  have hX'_ident : ∀ N (k : Fin N),
      IdentDistrib (fun (ω : Ω) (j : Fin (p N)) ↦ X' N ω j k) (x' N) P P := by
    intro N k
    let φ : (ι N → ℝ) → (Fin (p N) → ℝ) := fun v j ↦ v ((e N).symm j)
    have hφ : Measurable φ := Measurable.of_eval fun j ↦ measurable_pi_apply _
    exact ((hX_iid N).2 k).comp hφ
  have hmp' := yaskov_marchenkoPastur_of_quadFormConcentration
    hρ hlim hx'_meas hA' hX'_indep hX'_ident
  filter_upwards [hmp'] with ω hω
  have hmeas_eq :
      (fun N ↦ (Matrix.sampleCovariance (X' N ω)).spectralMeasure
        (Matrix.isHermitian_sampleCovariance (X' N ω))) =
      (fun N ↦ (Matrix.sampleCovariance (X N ω)).spectralMeasure
        (Matrix.isHermitian_sampleCovariance (X N ω))) := by
    ext N
    have hcov_eq : Matrix.sampleCovariance (X' N ω) =
        (Matrix.sampleCovariance (X N ω)).submatrix (e N).symm (e N).symm :=
      reindex_sampleCovariance (e N) (X N ω)
    have hherm :
        ((Matrix.sampleCovariance (X N ω)).submatrix (e N).symm (e N).symm).IsHermitian := by
      rw [← hcov_eq]
      exact Matrix.isHermitian_sampleCovariance (X' N ω)
    rw [← reindex_spectralMeasure (e N) (Matrix.sampleCovariance (X N ω))
      (Matrix.isHermitian_sampleCovariance (X N ω)) hherm]
    simp only [hcov_eq]
  rwa [← hmeas_eq]

/-- **Theorem 2.1 (necessity)**: if `p(N)/N → ρ > 0`, `{x_{p,k}}_{k=1}^N` are
i.i.d. copies of an isotropic random vector `x_p` (`𝔼[x_p x_pᵀ] = I_p`), and
`\mu_{\widehat{\Sigma}_N} \to \mu_\rho` weakly almost surely, then `x_pᵀ x_p / p → 1` in
probability. -/
theorem theorem_2_1_part2
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, DecidableEq (ι N)] [∀ N, Nonempty (ι N)]
    {ρ : ℝ} (hρ : 0 < ρ)
    (hlim : Tendsto (fun N ↦ (Fintype.card (ι N) : ℝ) / (N : ℝ)) atTop (𝓝 ρ))
    {x : ∀ N, Ω → ι N → ℝ} (hx_meas : ∀ N, Measurable (x N))
    (hx_sq_int : ∀ N i, Integrable (fun ω ↦ x N ω i ^ 2) P)
    (hx_cov : ∀ N i j, ∫ ω, x N ω i * x N ω j ∂P = if i = j then 1 else 0)
    {X : ∀ N, Ω → Matrix (ι N) (Fin N) ℝ}
    (hX_iid : ∀ N, IsIIDSampleMatrix P N (x N) (X N))
    (hmp : HasEmpiricalMPConvergence P X ρ hρ.le) :
    TendstoInMeasure P
      (fun N ω ↦ (∑ i : ι N, x N ω i ^ 2) / (Fintype.card (ι N) : ℝ)) atTop 1 := by
  let p : ℕ → ℕ := fun N ↦ Fintype.card (ι N)
  let e : ∀ N, ι N ≃ Fin (p N) := fun N ↦ Fintype.equivFin (ι N)
  have : ∀ N, Nonempty (Fin (p N)) := fun N ↦ (e N).symm.nonempty
  let x' : ∀ N, Ω → Fin (p N) → ℝ := fun N ω j ↦ x N ω ((e N).symm j)
  let X' : ∀ N, Ω → Matrix (Fin (p N)) (Fin N) ℝ := fun N ω ↦ (X N ω).submatrix (e N).symm id
  have hx'_meas : ∀ N, Measurable (x' N) := fun N ↦
    Measurable.of_eval fun j ↦ (measurable_pi_apply _).comp (hx_meas N)
  have hx'_sq_int : ∀ N j, Integrable (fun ω ↦ x' N ω j ^ 2) P := fun N j ↦ hx_sq_int N _
  have hx'_cov : ∀ N j₁ j₂, ∫ ω, x' N ω j₁ * x' N ω j₂ ∂P = if j₁ = j₂ then 1 else 0 := by
    intro N j₁ j₂
    rw [hx_cov]
    simp [(e N).symm.injective.eq_iff]
  have hX'_indep : ∀ N, iIndepFun (fun (k : Fin N) (ω : Ω) (j : Fin (p N)) ↦ X' N ω j k) P := by
    intro N
    let φ : Fin N → (ι N → ℝ) → (Fin (p N) → ℝ) := fun _ v j ↦ v ((e N).symm j)
    have hφ : ∀ k, Measurable (φ k) := fun _ ↦ Measurable.of_eval fun j ↦ measurable_pi_apply _
    exact (hX_iid N).1.comp φ hφ
  have hX'_ident : ∀ N (k : Fin N),
      IdentDistrib (fun (ω : Ω) (j : Fin (p N)) ↦ X' N ω j k) (x' N) P P := by
    intro N k
    let φ : (ι N → ℝ) → (Fin (p N) → ℝ) := fun v j ↦ v ((e N).symm j)
    have hφ : Measurable φ := Measurable.of_eval fun j ↦ measurable_pi_apply _
    exact ((hX_iid N).2 k).comp hφ
  have hmp' : ∀ᵐ ω ∂P, Tendsto
      (fun N ↦ (Matrix.sampleCovariance (X' N ω)).spectralMeasure
        (Matrix.isHermitian_sampleCovariance (X' N ω)))
      atTop
      (𝓝 ⟨TauCeti.Probability.marchenkoPastur ⟨ρ, hρ.le⟩,
        TauCeti.Probability.isProbabilityMeasure_marchenkoPastur _⟩) := by
    filter_upwards [hmp] with ω hω
    have hmeas_eq :
        (fun N ↦ (Matrix.sampleCovariance (X' N ω)).spectralMeasure
          (Matrix.isHermitian_sampleCovariance (X' N ω))) =
        (fun N ↦ (Matrix.sampleCovariance (X N ω)).spectralMeasure
          (Matrix.isHermitian_sampleCovariance (X N ω))) := by
      ext N
      have hcov_eq : Matrix.sampleCovariance (X' N ω) =
          (Matrix.sampleCovariance (X N ω)).submatrix (e N).symm (e N).symm :=
        reindex_sampleCovariance (e N) (X N ω)
      have hherm :
          ((Matrix.sampleCovariance (X N ω)).submatrix (e N).symm (e N).symm).IsHermitian := by
        rw [← hcov_eq]
        exact Matrix.isHermitian_sampleCovariance (X' N ω)
      rw [← reindex_spectralMeasure (e N) (Matrix.sampleCovariance (X N ω))
        (Matrix.isHermitian_sampleCovariance (X N ω)) hherm]
      simp only [hcov_eq]
    rwa [hmeas_eq]
  have hnorm' := yaskov_normSq_tendstoInMeasure_of_marchenkoPastur hρ hlim hx'_meas hx'_sq_int
    hx'_cov hX'_indep hX'_ident hmp'
  have hsum_eq :
      (fun N ω ↦ (∑ j : Fin (p N), x' N ω j ^ 2) / (p N : ℝ)) =
      (fun N ω ↦ (∑ i : ι N, x N ω i ^ 2) / (Fintype.card (ι N) : ℝ)) := by
    ext N ω
    congr 1
    simpa [x'] using ((e N).sum_comp fun j : Fin (p N) ↦ x N ω ((e N).symm j) ^ 2).symm
  rwa [← hsum_eq]

/-- Non-vacuity witness for Definition 1.1: on `(Fin n → Bool)` equipped with the uniform product
probability measure, the symmetric tensor of i.i.d. Rademacher variables satisfies
`IsRandomTensorModel` and has constant squared Euclidean norm `n.choose d`. -/
theorem rademacherTensorModel_nonvacuous {n d : ℕ} (hd : d ≤ n) :
    ∃ (P : Measure (Fin n → Bool)) (_ : IsProbabilityMeasure P)
      (x : (Fin n → Bool) → tensorProductIndex n d → ℝ),
      IsRandomTensorModel P n d x ∧
      ∀ ω, ∑ i : tensorProductIndex n d, x ω i ^ 2 = (n.choose d : ℝ) := by
  let μ₁ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true
  let μ₂ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩
  have : IsFiniteMeasure μ₂ := ⟨by simp [μ₂]⟩
  let μ₀ : Measure Bool := μ₁ + μ₂
  have hμ₀ : IsProbabilityMeasure μ₀ := by
    constructor
    simp only [μ₀, μ₁, μ₂, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  let P : Measure (Fin n → Bool) := Measure.pi fun _ ↦ μ₀
  let X : Fin n → (Fin n → Bool) → ℝ := fun α ω ↦ if ω α then 1 else -1
  let x : (Fin n → Bool) → tensorProductIndex n d → ℝ :=
    fun ω ↦ symmetricTensorVector (d := d) (fun α ↦ X α ω)
  have hX_meas : ∀ α, Measurable (X α) := fun α ↦ measurable_of_finite _
  have hX_indep : iIndepFun X P := by
    have hid : iIndepFun (fun (α : Fin n) (ω : Fin n → Bool) ↦ ω α) P :=
      iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    exact hid.comp (fun _ b ↦ if b then (1 : ℝ) else -1) (fun _ ↦ measurable_of_finite _)
  have hX_mean : ∀ α, ∫ ω, X α ω ∂P = 0 := by
    intro α
    have hmap : Measure.map (fun ω : Fin n → Bool ↦ ω α) P = μ₀ :=
      (measurePreserving_eval (fun _ : Fin n ↦ μ₀) α).map_eq
    have hchange : ∫ ω, X α ω ∂P = ∫ b : Bool, (if b then (1 : ℝ) else -1) ∂μ₀ := by
      rw [← hmap, integral_map (measurable_pi_apply α).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable]
    rw [hchange]
    simp only [μ₀]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
    simp [μ₁, μ₂]
  have hX_sq : ∀ α, ∫ ω, X α ω ^ 2 ∂P = 1 := by
    intro α
    have hsq1 : (fun ω ↦ X α ω ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω
      cases ω α <;> simp [X]
    simp [hsq1]
  refine ⟨P, inferInstance, x, ⟨hd, X, hX_meas, hX_indep, fun _ ↦ Integrable.of_finite, hX_mean,
    fun _ ↦ Integrable.of_finite, hX_sq, fun _ _ ↦ rfl⟩, fun ω ↦ ?_⟩
  have hterm : ∀ i : tensorProductIndex n d, x ω i ^ 2 = 1 := by
    intro i
    simp only [x, symmetricTensorVector_apply, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun α _ ↦ ?_
    cases ω α <;> simp [X]
  simp [hterm]

end Papers.arxiv_2111_04296
