module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Giuliani, "A two-dimensional
   stabilized discontinuous Galerkin method on curvilinear embedded boundary grids",
   arXiv:2102.01857 (v2), https://arxiv.org/abs/2102.01857. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01857.ConservationExactness

/-!
# Cut-Cell and Merging-Neighborhood QR Basis Generation for State Redistribution

Formalization of the modal discontinuous Galerkin (DG) polynomial basis spaces, volume-normalized
cut-cell Vandermonde–QR basis generation, merging-neighborhood weighted Vandermonde–QR basis
generation, and end-to-end 2D cut-cell witness for two-dimensional cut-cell state redistribution
(`arXiv:2102.01857v2`, `main.tex` §2.2 and §§4.2–4.3).

## Main declarations

* **§2.2 Bivariate modal spaces, volume normalization, and affine $P_1$-invariance**:
  `bivariate_modal_finrank_summary`, `unnormalized_const_mode_blowup`,
  `tendsto_unnormalized_const_mode_atTop`, `evalMvProd`, `evalMvProdLinearMap`,
  `span_unitSqBasis_bboxMap_eq_restrictTotalDegree_one`,
  `evalMvProd_mem_span_unitSqBasis_bboxMap`.
* **§4.2 Cut-cell QR basis generation and volume-weight normalization**:
  `cellNormWeights`, `cellNormWeights_pos`, `sum_cellNormWeights`, `cutCellQrBasis`,
  `qrModalBasis_const_mode_everywhere`, `span_qrModalBasis_eq`, `exists_cutCell_qrBasis`,
  `literal_unnormalized_qr_norm_eq_inv_vol`, `literal_ccbasis_unnormalized_W_counterexample`.
* **§4.3 Merging-neighborhood QR basis generation**:
  `nghdNormWeights`, `nghdNormWeights_pos`, `sum_nghdNormWeights`,
  `sum_nghdNormWeights_eq_discreteWeightedNghdInner`, `exists_nghd_qrBasis`,
  `exists_global_nghd_qrBasis`.
* **End-to-end joint 2D cut-cell witness**:
  `joint_2d_cutCell_srd_witness`.

## Source correspondence

* `main.tex`:
  - §2.2 (lines 171–188, Eq. (2.3)): `bivariate_modal_finrank_summary`,
    `unnormalized_const_mode_blowup`, `tendsto_unnormalized_const_mode_atTop`,
    `span_unitSqBasis_bboxMap_eq_restrictTotalDegree_one`.
  - §4.2 (lines 533–613, Eqs. (4.2)–(4.4)): `cellNormWeights`, `cutCellQrBasis`,
    `exists_cutCell_qrBasis`, `literal_unnormalized_qr_norm_eq_inv_vol`,
    `literal_ccbasis_unnormalized_W_counterexample`.
  - §4.3 (lines 644–670, Eqs. (4.5)–(4.7)): `nghdNormWeights`,
    `sum_nghdNormWeights_eq_discreteWeightedNghdInner`, `exists_nghd_qrBasis`,
    `exists_global_nghd_qrBasis`.
  - Joint intended-domain witness combining §§4.1–4.3, §5 Claims 1–2, and Supp. §S3 Algorithm S3.1:
    `joint_2d_cutCell_srd_witness`.

## Normalization note

In `main.tex` §4.2 (lines 589–604), the discrete cell inner product Eq. (4.2) includes the volume
normalization $|K_{i,j}|^{-1}$, so that $\langle 1, 1 \rangle_{K_{i,j}} = 1$ and
$\varphi_{i,j,0} = 1$, whereas Step 2 of §4.2 factorizes $W_{i,j}^{1/2} V_{i,j} = Q_{i,j} R_{i,j}$
using unnormalized weights $W_{i,j} = \mathrm{diag}(w_{i,j,q})$ ($\sum_q w_{i,j,q} = |K_{i,j}|$).
As proved generally in `literal_unnormalized_qr_norm_eq_inv_vol` and witnessed on a genuine 2D
cut-cell triangle of area $1/4$ in `literal_ccbasis_unnormalized_W_counterexample`, the
unnormalized factorization yields
$\langle \varphi_k, \varphi_l \rangle_{K_{i,j}} = |K_{i,j}|^{-1} \delta_{k,l} \neq \delta_{k,l}$
and $\varphi_{i,j,0} = |K_{i,j}|^{-1/2} \neq 1$ whenever $|K_{i,j}| \neq 1$. Replacing $W_{i,j}$
with the volume-normalized weight matrix $\tilde{W}_{i,j} = |K_{i,j}|^{-1} W_{i,j}$
(`cellNormWeights`) restores exact discrete $L^2$-orthonormality and $\varphi_{i,j,0} = 1$
everywhere (`exists_cutCell_qrBasis`).
-/

public section

namespace Papers.arxiv_2102_01857

open MeasureTheory Set
open scoped Matrix
open NumericalAnalysis.DiscontinuousGalerkin

/-! ### 1. §2.2 Bivariate Modal Spaces, Volume Normalization, and Affine $P_1$-Invariance -/

section BivariateModalBridge

/-- **§2.2 Bivariate polynomial space dimensions**: the total-degree space $P_p$ has dimension
`(p + 1) * (p + 2) / 2`, the tensor-product space $Q_p$ has dimension `(p + 1) ^ 2`, and
`dim P_p < dim Q_p` whenever `1 ≤ p`. -/
theorem bivariate_modal_finrank_summary (p : ℕ) :
    Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ p) = (p + 1) * (p + 2) / 2 ∧
      Module.finrank ℝ (MvPolynomial.restrictDegree (Fin 2) ℝ p) = (p + 1) ^ 2 ∧
      (1 ≤ p → Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ p) <
        Module.finrank ℝ (MvPolynomial.restrictDegree (Fin 2) ℝ p)) :=
  ⟨finrank_restrictTotalDegree_fin2 p, finrank_restrictDegree_fin2 p,
    fun hp ↦ finrank_restrictTotalDegree_fin2_lt_restrictDegree_fin2 hp⟩

/-- **§2.2 Volume normalization vs. unnormalized blowup** (`main.tex` lines 182–188): on any cell
`K` with `0 < μ.real K`, the constant function `1` has unit volume-normalized $L^2$ norm, whereas
an unnormalized unit-norm constant `c` satisfies `|c| = (Real.sqrt (μ.real K))⁻¹` (blowing up as
`μ.real K → 0⁺`). -/
theorem unnormalized_const_mode_blowup {X : Type*} [MeasurableSpace X] {μ : Measure X} {K : Set X}
    (hK : 0 < μ.real K) (c : ℝ) :
    normalizedL2Inner μ K (fun _ ↦ 1) (fun _ ↦ 1) = 1 ∧
      ((∫ _ in K, c ^ 2 ∂μ = 1) ↔ |c| = (Real.sqrt (μ.real K))⁻¹) :=
  ⟨normalizedL2Inner_const_one hK, abs_eq_inv_sqrt_of_unnormalized_unit hK c⟩

/-- **§2.2 Small-cell blowup limit** (`main.tex` line 187): the unnormalized constant basis
function amplitude `1 / √v` diverges to `+∞` as cell volume `v → 0⁺`. -/
theorem tendsto_unnormalized_const_mode_atTop :
    Filter.Tendsto (fun v : ℝ ↦ (Real.sqrt v)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hsqrt : Filter.Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hv ↦ Real.sqrt_pos.mpr hv)
  exact hsqrt.inv_tendsto_nhdsGT_zero

/-- Evaluates a bivariate `MvPolynomial (Fin 2) ℝ` as a function on `ℝ × ℝ` via `![p.1, p.2]`. -/
noncomputable def evalMvProd (q : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ :=
  MvPolynomial.eval ![p.1, p.2] q
theorem evalMvProd_def (q : MvPolynomial (Fin 2) ℝ) :
    evalMvProd q = fun p : ℝ × ℝ ↦ MvPolynomial.eval ![p.1, p.2] q := by rfl
@[simp, grind =] theorem evalMvProd_apply (q : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) :
    evalMvProd q p = MvPolynomial.eval ![p.1, p.2] q := by rfl

/-- Bundled `ℝ`-linear evaluation map sending `q ∈ MvPolynomial (Fin 2) ℝ` to `evalMvProd q`. -/
noncomputable def evalMvProdLinearMap : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ((ℝ × ℝ) → ℝ) where
  toFun := evalMvProd
  map_add' q₁ q₂ := by ext p; simp [evalMvProd_apply]
  map_smul' a q := by ext p; simp [evalMvProd_apply]
theorem evalMvProdLinearMap_def :
    evalMvProdLinearMap = LinearMap.mk ⟨evalMvProd, fun q₁ q₂ ↦ by ext p; simp⟩
      (fun a q ↦ by ext p; simp) := by rfl
@[simp, grind =] theorem evalMvProdLinearMap_apply (q : MvPolynomial (Fin 2) ℝ) :
    evalMvProdLinearMap q = evalMvProd q := by rfl

/-- **Affine invariance of the bivariate $P_1$ span**: for any nondegenerate bounding box
`(xMin, yMin, dx, dy)` (`dx ≠ 0`, `dy ≠ 0`), pulling back `unitSqBasis` along `bboxMap` spans
the exact same subspace of `(ℝ × ℝ) → ℝ` as the evaluation of
`MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1`. -/
theorem span_unitSqBasis_bboxMap_eq_restrictTotalDegree_one {xMin yMin dx dy : ℝ}
    (hdx : dx ≠ 0) (hdy : dy ≠ 0) :
    Submodule.span ℝ (Set.range (fun k : Fin 3 ↦ fun p : ℝ × ℝ ↦
        unitSqBasis k (bboxMap xMin yMin dx dy p))) =
      (MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1).map evalMvProdLinearMap := by
  have hs3 : (2 * Real.sqrt 3 : ℝ) ≠ 0 := by positivity
  let ψ : Fin 3 → (ℝ × ℝ) → ℝ := fun k p ↦ unitSqBasis k (bboxMap xMin yMin dx dy p)
  have hmem_poly : ∀ (a b c : ℝ),
      (fun p : ℝ × ℝ ↦ a + b * p.1 + c * p.2) ∈
        (MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1).map evalMvProdLinearMap := by
    intro a b c
    refine ⟨MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 +
      MvPolynomial.C c * MvPolynomial.X 1, ?_, ?_⟩
    · have hC : ∀ r : ℝ, MvPolynomial.C r ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 :=
        fun r ↦ (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp)
      have hX : ∀ i : Fin 2, MvPolynomial.X i ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 :=
        fun i ↦ (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp)
      refine Submodule.add_mem _ (Submodule.add_mem _ (hC a) ?_) ?_
      · rw [← MvPolynomial.smul_eq_C_mul]; exact Submodule.smul_mem _ _ (hX 0)
      · rw [← MvPolynomial.smul_eq_C_mul]; exact Submodule.smul_mem _ _ (hX 1)
    · ext p; simp [evalMvProdLinearMap_apply, evalMvProd_apply]
  have hmem_span : ∀ (a b c : ℝ),
      (fun p : ℝ × ℝ ↦ a + b * p.1 + c * p.2) ∈ Submodule.span ℝ (Set.range ψ) := by
    intro a b c
    rw [Submodule.mem_span_range_iff_exists_fun]
    let α : Fin 3 → ℝ :=
      ![a + b * (xMin + dx / 2) + c * (yMin + dy / 2),
        b * dx / (2 * Real.sqrt 3), c * dy / (2 * Real.sqrt 3)]
    refine ⟨α, funext fun p ↦ ?_⟩
    simp only [Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, α, ψ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, unitSqBasis_zero, unitSqBasis_one, unitSqBasis_two, bboxMap_apply]
    field_simp [hdx, hdy, hs3]; ring
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    change ψ k ∈ _
    match k with
    | 0 => simpa [ψ] using hmem_poly 1 0 0
    | 1 =>
      have h1 : ψ 1 = fun p : ℝ × ℝ ↦
          (-(2 * Real.sqrt 3) * (xMin / dx + 1 / 2)) + (2 * Real.sqrt 3 / dx) * p.1 + 0 * p.2 := by
        ext p; simp only [ψ, unitSqBasis_one, bboxMap_apply, Matrix.cons_val_zero]; field_simp [hdx]
        ring
      rw [h1]; exact hmem_poly _ _ _
    | 2 =>
      have h2 : ψ 2 = fun p : ℝ × ℝ ↦
          (-(2 * Real.sqrt 3) * (yMin / dy + 1 / 2)) + 0 * p.1 + (2 * Real.sqrt 3 / dy) * p.2 := by
        ext p
        simp only [ψ, unitSqBasis_two, bboxMap_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp [hdy]; ring
      rw [h2]; exact hmem_poly _ _ _
  · rintro _ ⟨q, hq, rfl⟩
    let c : Fin 3 → ℝ := fun k ↦ unitSqRestrictTotalDegreeBasis.repr ⟨q, hq⟩ k
    have hq_eq : q = ∑ k : Fin 3, c k • unitSqMvBasis k := by
      have hsum := congrArg Subtype.val (unitSqRestrictTotalDegreeBasis.sum_repr ⟨q, hq⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul,
        coe_unitSqRestrictTotalDegreeBasis_apply] at hsum
      exact hsum.symm
    have heval : evalMvProdLinearMap q = fun p : ℝ × ℝ ↦
        (c 0 - c 1 * Real.sqrt 3 - c 2 * Real.sqrt 3) +
          (c 1 * (2 * Real.sqrt 3)) * p.1 + (c 2 * (2 * Real.sqrt 3)) * p.2 := by
      ext p
      rw [evalMvProdLinearMap_apply, evalMvProd_apply, hq_eq, map_sum, Fin.sum_univ_three]
      simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, eval_unitSqMvBasis,
        unitSqBasis_zero, unitSqBasis_one, unitSqBasis_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    rw [heval]; exact hmem_span _ _ _

/-- Every polynomial in `MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1`, evaluated on `ℝ × ℝ`,
belongs to the span of `unitSqBasis ∘ bboxMap xMin yMin dx dy` (`dx ≠ 0`, `dy ≠ 0`). -/
theorem evalMvProd_mem_span_unitSqBasis_bboxMap {xMin yMin dx dy : ℝ}
    (hdx : dx ≠ 0) (hdy : dy ≠ 0) {q : MvPolynomial (Fin 2) ℝ}
    (hq : q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1) :
    evalMvProd q ∈ Submodule.span ℝ (Set.range (fun k : Fin 3 ↦ fun p : ℝ × ℝ ↦
      unitSqBasis k (bboxMap xMin yMin dx dy p))) := by
  rw [span_unitSqBasis_bboxMap_eq_restrictTotalDegree_one hdx hdy]
  exact ⟨q, hq, rfl⟩

end BivariateModalBridge

/-! ### 2. §4.2 Cut-Cell QR Basis Generation and Volume-Weight Normalization -/

section CutCellQR

/-- Volume-normalized cell quadrature weights `w q / vol` summing to `1` when `∑ q, w q = vol`. -/
noncomputable def cellNormWeights {Q : Type*} (vol : ℝ) (w : Q → ℝ) (q : Q) : ℝ := w q / vol
theorem cellNormWeights_def {Q : Type*} (vol : ℝ) (w : Q → ℝ) :
    cellNormWeights vol w = fun q ↦ w q / vol := by rfl
@[simp, grind =] theorem cellNormWeights_apply {Q : Type*} (vol : ℝ) (w : Q → ℝ) (q : Q) :
    cellNormWeights vol w q = w q / vol := by rfl

/-- Volume-normalized weights are strictly positive when `0 < vol` and `0 < w q`. -/
theorem cellNormWeights_pos {Q : Type*} {vol : ℝ} {w : Q → ℝ} (hvol : 0 < vol)
    (hw : ∀ q, 0 < w q) (q : Q) : 0 < cellNormWeights vol w q :=
  div_pos (hw q) hvol

/-- Volume-normalized weights sum to `1` when `0 < vol` and `∑ q, w q = vol`. -/
theorem sum_cellNormWeights {Q : Type*} [Fintype Q] {vol : ℝ} {w : Q → ℝ} (hvol : 0 < vol)
    (hsum : ∑ q, w q = vol) : ∑ q, cellNormWeights vol w q = 1 := by
  simp only [cellNormWeights_apply, ← Finset.sum_div, hsum, div_self hvol.ne']

/-- Cut-cell QR-orthonormalized physical-coordinate modal basis
`p ↦ qrModalBasis P Rmat k (bboxMap xMin yMin dx dy p)`. -/
noncomputable def cutCellQrBasis {B : Type*} [Fintype B] [DecidableEq B]
    (P : B → (Fin 2 → ℝ) → ℝ) (Rmat : Matrix B B ℝ) (xMin yMin dx dy : ℝ)
    (k : B) (p : ℝ × ℝ) : ℝ :=
  qrModalBasis P Rmat k (bboxMap xMin yMin dx dy p)
theorem cutCellQrBasis_def {B : Type*} [Fintype B] [DecidableEq B]
    (P : B → (Fin 2 → ℝ) → ℝ) (Rmat : Matrix B B ℝ) (xMin yMin dx dy : ℝ) (k : B) :
    cutCellQrBasis P Rmat xMin yMin dx dy k =
      fun p ↦ qrModalBasis P Rmat k (bboxMap xMin yMin dx dy p) := by rfl
@[simp, grind =] theorem cutCellQrBasis_apply {B : Type*} [Fintype B] [DecidableEq B]
    (P : B → (Fin 2 → ℝ) → ℝ) (Rmat : Matrix B B ℝ) (xMin yMin dx dy : ℝ) (k : B) (p : ℝ × ℝ) :
    cutCellQrBasis P Rmat xMin yMin dx dy k p =
      qrModalBasis P Rmat k (bboxMap xMin yMin dx dy p) := by rfl

/-- Column `0` of `Rmat⁻¹` is `e_0` when `Rmat` is upper triangular with `Rmat 0 0 = 1` and
invertible determinant. -/
private lemma inv_col_zero_of_isUpperTriangular_diag_zero_one {n : ℕ} [NeZero n]
    {Rmat : Matrix (Fin n) (Fin n) ℝ} (hR_tri : Rmat.IsUpperTriangular)
    (hR00 : Rmat 0 0 = 1) (hR_unit : IsUnit Rmat.det) (j : Fin n) :
    Rmat⁻¹ j 0 = if j = 0 then 1 else 0 := by
  let e0 : Fin n → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hmul : Rmat *ᵥ e0 = e0 := by
    ext i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : Fin n)]
    · by_cases hi : i = 0
      · subst hi; simp [e0, hR00]
      · have hgt : (0 : Fin n) < i := Fin.pos_iff_ne_zero.mpr hi
        simp [e0, hi, hR_tri hgt]
    · intro k _ hk; simp [e0, hk]
    · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
  have hinv : Rmat⁻¹ *ᵥ e0 = e0 := by
    calc Rmat⁻¹ *ᵥ e0 = Rmat⁻¹ *ᵥ (Rmat *ᵥ e0) := by rw [hmul]
      _ = (Rmat⁻¹ * Rmat) *ᵥ e0 := by rw [Matrix.mulVec_mulVec]
      _ = e0 := by rw [Matrix.nonsing_inv_mul Rmat hR_unit, Matrix.one_mulVec]
  have hj := congrFun hinv j
  simpa [Matrix.mulVec, dotProduct, e0] using hj

/-- **Global constant-mode preservation for `qrModalBasis`**: if `Rmat` is upper triangular with
`Rmat 0 0 = 1`, `IsUnit Rmat.det`, and `∀ y, P 0 y = 1`, then `qrModalBasis P Rmat 0 y = 1` for
every `y` (not only at quadrature nodes). -/
theorem qrModalBasis_const_mode_everywhere {n : ℕ} [NeZero n] {Y : Type*}
    {P : Fin n → Y → ℝ} {Rmat : Matrix (Fin n) (Fin n) ℝ}
    (hP0 : ∀ y, P 0 y = 1) (hR_tri : Rmat.IsUpperTriangular)
    (hR00 : Rmat 0 0 = 1) (hR_unit : IsUnit Rmat.det) (y : Y) :
    qrModalBasis P Rmat 0 y = 1 := by
  rw [qrModalBasis_apply, Finset.sum_eq_single (0 : Fin n)]
  · rw [hP0 y, inv_col_zero_of_isUpperTriangular_diag_zero_one hR_tri hR00 hR_unit 0]; simp
  · intro j _ hj
    simp [inv_col_zero_of_isUpperTriangular_diag_zero_one hR_tri hR00 hR_unit j, hj]
  · intro h0; exact False.elim (h0 (Finset.mem_univ 0))

/-- **Span preservation under invertible modal transformation**: whenever `IsUnit Rmat.det`,
`qrModalBasis P Rmat` spans the exact same subspace of `Y → ℝ` as `P`. -/
theorem span_qrModalBasis_eq {B Y : Type*} [Fintype B] [DecidableEq B]
    {P : B → Y → ℝ} {Rmat : Matrix B B ℝ} (hR_unit : IsUnit Rmat.det) :
    Submodule.span ℝ (Set.range (qrModalBasis P Rmat)) = Submodule.span ℝ (Set.range P) := by
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun j ↦ Rmat⁻¹ j k, funext fun y ↦ ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, qrModalBasis_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun k ↦ Rmat k j, funext fun y ↦ ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, qrModalBasis_apply]
    have hmul : ∑ k, Rmat k j * ∑ l, P l y * Rmat⁻¹ l k =
        ∑ l, P l y * ∑ k, Rmat⁻¹ l k * Rmat k j := by
      calc ∑ k, Rmat k j * ∑ l, P l y * Rmat⁻¹ l k
          = ∑ k, ∑ l, P l y * (Rmat⁻¹ l k * Rmat k j) := Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
        _ = ∑ l, ∑ k, P l y * (Rmat⁻¹ l k * Rmat k j) := Finset.sum_comm
        _ = ∑ l, P l y * ∑ k, Rmat⁻¹ l k * Rmat k j :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hmul]
    have hinv : ∀ l, ∑ k, Rmat⁻¹ l k * Rmat k j = if l = j then 1 else 0 := fun l ↦ by
      have h := congrFun (congrFun (Matrix.nonsing_inv_mul Rmat hR_unit) l) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    simp [hinv]

/-- **§4.2 Cut-cell QR basis existence & full specification**: given `n ≤ m` (`NeZero n`), positive
cell volume `vol`, positive weights `w` summing to `vol`, volume nodes `pts`, bounding box
`(xMin, yMin, dx, dy)`, an initial basis `P` with `P 0 = 1`, and full-column-rank Vandermonde matrix
`V`, the repaired volume-normalized weighted Vandermonde–QR factorization produces `Qmat, Rmat` such
that `cutCellQrBasis P Rmat xMin yMin dx dy` is:
1. orthonormal in `discreteNormalizedInner vol w pts`,
2. identically `1` in mode `0` everywhere on `ℝ × ℝ`,
3. evaluated on any surface node family `surfPts` as `V_surf * Rmat⁻¹`,
4. differentiated at volume nodes via `(dx⁻¹ • dVdξ) * Rmat⁻¹` and `(dy⁻¹ • dVdη) * Rmat⁻¹`, and
5. span-preserving relative to `P ∘ bboxMap xMin yMin dx dy`. -/
theorem exists_cutCell_qrBasis {m n : ℕ} [NeZero n] (hmn : n ≤ m)
    {vol : ℝ} (hvol : 0 < vol) {w : Fin m → ℝ} (hw : ∀ q, 0 < w q) (hsum : ∑ q, w q = vol)
    (pts : Fin m → ℝ × ℝ) (xMin yMin dx dy : ℝ)
    (P : Fin n → (Fin 2 → ℝ) → ℝ) (hP0 : ∀ y, P 0 y = 1)
    (hrank : (vandermondeMatrix P (bboxMap xMin yMin dx dy ∘ pts)).rank = n) :
    ∃ (Qmat : Matrix (Fin m) (Fin n) ℝ) (Rmat : Matrix (Fin n) (Fin n) ℝ),
      Qmat.IsUnitaryCols ∧ Rmat.IsUpperTriangular ∧ (∀ j : Fin n, 0 < Rmat j j) ∧
      IsUnit Rmat.det ∧
      sqrtWeightDiag (cellNormWeights vol w) *
          vandermondeMatrix P (bboxMap xMin yMin dx dy ∘ pts) = Qmat * Rmat ∧
      (∀ k l : Fin n, discreteNormalizedInner vol w pts
        (cutCellQrBasis P Rmat xMin yMin dx dy k)
        (cutCellQrBasis P Rmat xMin yMin dx dy l) = if k = l then 1 else 0) ∧
      (∀ p : ℝ × ℝ, cutCellQrBasis P Rmat xMin yMin dx dy 0 p = 1) ∧
      (∀ (s : ℕ) (surfPts : Fin s → ℝ × ℝ),
        vandermondeMatrix (cutCellQrBasis P Rmat xMin yMin dx dy) surfPts =
          vandermondeMatrix P (bboxMap xMin yMin dx dy ∘ surfPts) * Rmat⁻¹) ∧
      (∀ (dVdξ : Matrix (Fin m) (Fin n) ℝ),
        (∀ q j, HasDerivAt (fun ξ ↦ P j ![ξ, bboxMap xMin yMin dx dy (pts q) 1])
          (dVdξ q j) (bboxMap xMin yMin dx dy (pts q) 0)) →
        Matrix.of (fun q k ↦ deriv
          (fun x' ↦ cutCellQrBasis P Rmat xMin yMin dx dy k (x', (pts q).2)) (pts q).1) =
          (dx⁻¹ • dVdξ) * Rmat⁻¹) ∧
      (∀ (dVdη : Matrix (Fin m) (Fin n) ℝ),
        (∀ q j, HasDerivAt (fun η ↦ P j ![bboxMap xMin yMin dx dy (pts q) 0, η])
          (dVdη q j) (bboxMap xMin yMin dx dy (pts q) 1)) →
        Matrix.of (fun q k ↦ deriv
          (fun y' ↦ cutCellQrBasis P Rmat xMin yMin dx dy k ((pts q).1, y')) (pts q).2) =
          (dy⁻¹ • dVdη) * Rmat⁻¹) ∧
      Submodule.span ℝ (Set.range (cutCellQrBasis P Rmat xMin yMin dx dy)) =
        Submodule.span ℝ (Set.range (fun k p ↦ P k (bboxMap xMin yMin dx dy p))) := by
  let ω := cellNormWeights vol w
  let ξ := bboxMap xMin yMin dx dy ∘ pts
  have hω_pos : ∀ q, 0 < ω q := cellNormWeights_pos hvol hw
  have hω_sum : ∑ q, ω q = 1 := sum_cellNormWeights hvol hsum
  obtain ⟨Qmat, Rmat, hQ, hR_tri, _, hQR, hfull⟩ := exists_weighted_vandermonde_qr hmn ω P ξ
  obtain ⟨hR_pos, hR_unit⟩ := hfull hω_pos hrank
  have hnodal : vandermondeMatrix (qrModalBasis P Rmat) ξ = invSqrtWeightDiag ω * Qmat :=
    vandermondeMatrix_qrModalBasis_eq_nodal hω_pos hQR hR_unit
  have hortho : ∀ k l : Fin n, discreteNormalizedInner vol w pts
      (cutCellQrBasis P Rmat xMin yMin dx dy k)
      (cutCellQrBasis P Rmat xMin yMin dx dy l) = if k = l then 1 else 0 := fun k l ↦ by
    have hsum_eq := sum_weight_mul_nodalModal_eq_ite hω_pos hQ k l
    rw [← hnodal] at hsum_eq
    rw [discreteNormalizedInner_apply, Finset.mul_sum]
    calc ∑ q, vol⁻¹ * (w q * cutCellQrBasis P Rmat xMin yMin dx dy k (pts q) *
            cutCellQrBasis P Rmat xMin yMin dx dy l (pts q))
        = ∑ q, ω q * vandermondeMatrix (qrModalBasis P Rmat) ξ q k *
            vandermondeMatrix (qrModalBasis P Rmat) ξ q l :=
          Finset.sum_congr rfl fun q _ ↦ by
            simp only [ω, cellNormWeights_apply, cutCellQrBasis_apply, vandermondeMatrix_apply,
              ξ, Function.comp_apply, div_eq_inv_mul]; ring
      _ = if k = l then 1 else 0 := hsum_eq
  have hR00 : Rmat 0 0 = 1 :=
    vandermonde_qr_diag_const_eq_one hω_pos hω_sum hQR hQ (fun q ↦ hP0 (ξ q))
      (fun j hj ↦ hR_tri (Fin.pos_iff_ne_zero.mpr hj)) (hR_pos 0)
  refine ⟨Qmat, Rmat, hQ, hR_tri, hR_pos, hR_unit, hQR, hortho, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [cutCellQrBasis_apply]
    exact qrModalBasis_const_mode_everywhere hP0 hR_tri hR00 hR_unit _
  · intro S surfPts
    exact vandermondeMatrix_qrModalBasis P Rmat (bboxMap xMin yMin dx dy ∘ surfPts)
  · intro dVdξ hdξ
    simpa only [cutCellQrBasis_apply] using
      derivX_qrModalBasis_bboxMap P Rmat xMin yMin dx dy pts dVdξ hdξ
  · intro dVdη hdη
    simpa only [cutCellQrBasis_apply] using
      derivY_qrModalBasis_bboxMap P Rmat xMin yMin dx dy pts dVdη hdη
  · have hcomp : cutCellQrBasis P Rmat xMin yMin dx dy =
        qrModalBasis (fun k p ↦ P k (bboxMap xMin yMin dx dy p)) Rmat := by
      ext k p; simp [cutCellQrBasis_apply, qrModalBasis_apply]
    rw [hcomp]
    exact span_qrModalBasis_eq hR_unit

/-- **Unnormalized $W_{i,j}$ normalization defect (§4.2, lines 589–604)**:
if `sqrtWeightDiag w * V = Qmat * Rmat` is computed with unnormalized quadrature weights `w`
(`0 < w q`, `∑ q, w q = vol`), then `Φ_lit := invSqrtWeightDiag w * Qmat` has volume-normalized
discrete inner products equal to `vol⁻¹ * δ_{k,l}` (failing unit normalization whenever `vol ≠ 1`),
`Rmat k₀ k₀ = Real.sqrt vol`, and `Φ_lit q k₀ = (Real.sqrt vol)⁻¹` (failing `φ_{k₀} = 1` whenever
`vol ≠ 1`). -/
theorem literal_unnormalized_qr_norm_eq_inv_vol {Q B : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype B] [DecidableEq B] {vol : ℝ} (hvol : 0 < vol) {w : Q → ℝ} (hw : ∀ q, 0 < w q)
    (hsum : ∑ q, w q = vol) {V Qmat : Matrix Q B ℝ} {Rmat : Matrix B B ℝ} {k₀ : B}
    (hQR : sqrtWeightDiag w * V = Qmat * Rmat) (hQ : Qmat.IsUnitaryCols)
    (hV₀ : ∀ q, V q k₀ = 1) (hR_off : ∀ j, j ≠ k₀ → Rmat j k₀ = 0)
    (hR_pos : 0 < Rmat k₀ k₀) :
    let Φ_lit := invSqrtWeightDiag w * Qmat
    (∀ k l : B, vol⁻¹ * ∑ q, w q * (Φ_lit q k * Φ_lit q l) = vol⁻¹ * if k = l then 1 else 0) ∧
      Rmat k₀ k₀ = Real.sqrt vol ∧
      (∀ q : Q, Φ_lit q k₀ = (Real.sqrt vol)⁻¹) ∧
      (vol ≠ 1 →
        vol⁻¹ * ∑ q, w q * (Φ_lit q k₀ * Φ_lit q k₀) ≠ 1 ∧
        ∀ q : Q, Φ_lit q k₀ ≠ 1) := by
  intro Φ_lit
  have hinner : ∀ k l : B,
      vol⁻¹ * ∑ q, w q * (Φ_lit q k * Φ_lit q l) = vol⁻¹ * if k = l then 1 else 0 := fun k l ↦ by
    have h := sum_weight_mul_nodalModal_eq_ite hw hQ k l
    rw [← h]
    exact congrArg (vol⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hcol : ∀ q, Real.sqrt (w q) = Qmat q k₀ * Rmat k₀ k₀ := fun q ↦ by
    have hq := congrFun (congrFun hQR q) k₀
    have hlhs : (sqrtWeightDiag w * V) q k₀ = Real.sqrt (w q) := by
      rw [sqrtWeightDiag_def, Matrix.diagonal_mul, hV₀ q, mul_one]
    have hrhs : (Qmat * Rmat) q k₀ = Qmat q k₀ * Rmat k₀ k₀ := by
      rw [Matrix.mul_apply, Finset.sum_eq_single k₀]
      · intro j _ hj; rw [hR_off j hj, mul_zero]
      · intro hk; exact False.elim (hk (Finset.mem_univ k₀))
    exact hlhs.symm.trans (hq.trans hrhs)
  have hQtQ : ∑ q, Qmat q k₀ * Qmat q k₀ = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrFun (congrFun (Matrix.isUnitaryCols_iff.mp hQ) k₀) k₀
  have hR_sq : Rmat k₀ k₀ ^ 2 = vol := by
    calc Rmat k₀ k₀ ^ 2 = (∑ q, Qmat q k₀ * Qmat q k₀) * Rmat k₀ k₀ ^ 2 := by rw [hQtQ, one_mul]
      _ = ∑ q, (Qmat q k₀ * Rmat k₀ k₀) ^ 2 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ q, w q := Finset.sum_congr rfl fun q _ ↦ by rw [← hcol q, Real.sq_sqrt (hw q).le]
      _ = vol := hsum
  have hR_eq : Rmat k₀ k₀ = Real.sqrt vol := by
    rw [← Real.sqrt_sq hR_pos.le, hR_sq]
  have hPhi0 : ∀ q : Q, Φ_lit q k₀ = (Real.sqrt vol)⁻¹ := fun q ↦ by
    have hs : Real.sqrt (w q) ≠ 0 := (Real.sqrt_pos.mpr (hw q)).ne'
    have hQ0 : Qmat q k₀ = Real.sqrt (w q) * (Real.sqrt vol)⁻¹ := by
      have hc := hcol q
      rw [hR_eq] at hc
      have hsv : Real.sqrt vol ≠ 0 := (Real.sqrt_pos.mpr hvol).ne'
      calc Qmat q k₀ = (Qmat q k₀ * Real.sqrt vol) * (Real.sqrt vol)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hsv, mul_one]
        _ = Real.sqrt (w q) * (Real.sqrt vol)⁻¹ := by rw [← hc]
    rw [show Φ_lit q k₀ = (Real.sqrt (w q))⁻¹ * Qmat q k₀ by
      simp [Φ_lit, invSqrtWeightDiag_def, Matrix.diagonal_mul], hQ0, ← mul_assoc,
      inv_mul_cancel₀ hs, one_mul]
  refine ⟨hinner, hR_eq, hPhi0, fun hne ↦ ⟨?_, fun q ↦ ?_⟩⟩
  · rw [hinner k₀ k₀]; simp only [↓reduceIte, mul_one]
    intro hinv
    have h1 : vol = 1 := by
      have := congrArg (vol * ·) hinv
      rw [mul_inv_cancel₀ hvol.ne', mul_one] at this
      exact this.symm
    exact hne h1
  · rw [hPhi0 q]
    intro hinv
    have hsv : Real.sqrt vol = 1 := by
      have := congrArg (Real.sqrt vol * ·) hinv
      rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hvol).ne', mul_one] at this
      exact this.symm
    have h1 : vol = 1 := by
      rw [← Real.sq_sqrt hvol.le, hsv, one_pow]
    exact hne h1

/-- Helper: a square matrix `A : Matrix (Fin n) (Fin n) ℝ` with `A.det ≠ 0` has rank `n`. -/
private lemma rank_eq_of_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hdet : A.det ≠ 0) :
    A.rank = n := by
  have hle : A.rank ≤ n := by simpa using A.rank_le_width
  have hge : n ≤ A.rank := by
    have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).rank = n := by
      rw [Matrix.rank_one, Fintype.card_fin]
    have hmul : (1 : Matrix (Fin n) (Fin n) ℝ).rank ≤ A.rank := by
      rw [← Matrix.nonsing_inv_mul A hunit]
      exact Matrix.rank_mul_le_right A⁻¹ A
    omega
  omega

/-- **Concrete 2D cut-cell counterexample for unnormalized $W_{i,j}$**: on a genuine cut-cell
triangle of area `vol = 1 / 4 ≠ 1` inside `[0, 1]^2` with 3 non-collinear interior nodes
`(1/6, 1/6), (2/3, 1/6), (1/6, 2/3)`, equal positive weights `1/12` summing to `1/4`, and
`unitSqBasis` ($P_1$):
- all §4.2 hypotheses hold (including full column rank `3`),
- the literal unnormalized factorization `W^{1/2} V = Q_lit R_lit` yields
  `⟨φ_0, φ_0⟩_K = 4 ≠ 1` and `φ_0(q) = 2 ≠ 1`,
- the repaired volume-normalized factorization `(vol⁻¹ W)^{1/2} V = Q_rep R_rep` yields exact
  orthonormality `⟨φ_k, φ_l⟩_K = δ_{k,l}` and `∀ p, φ_0(p) = 1`. -/
theorem literal_ccbasis_unnormalized_W_counterexample :
    let vol : ℝ := 1 / 4
    let w : Fin 3 → ℝ := fun _ ↦ 1 / 12
    let pts : Fin 3 → ℝ × ℝ := ![(1 / 6, 1 / 6), (2 / 3, 1 / 6), (1 / 6, 2 / 3)]
    let ξ : Fin 3 → Fin 2 → ℝ := bboxMap 0 0 1 1 ∘ pts
    let V : Matrix (Fin 3) (Fin 3) ℝ := vandermondeMatrix unitSqBasis ξ
    (0 < vol ∧ vol ≠ 1 ∧ (∀ q, 0 < w q) ∧ ∑ q, w q = vol ∧ V.rank = 3) ∧
      (∃ (Qlit : Matrix (Fin 3) (Fin 3) ℝ) (Rlit : Matrix (Fin 3) (Fin 3) ℝ),
        Qlit.IsUnitaryCols ∧ Rlit.IsUpperTriangular ∧ (∀ j, 0 < Rlit j j) ∧
        sqrtWeightDiag w * V = Qlit * Rlit ∧
        let Φ_lit := invSqrtWeightDiag w * Qlit
        (vol⁻¹ * ∑ q, w q * (Φ_lit q 0 * Φ_lit q 0) = 4) ∧
        (vol⁻¹ * ∑ q, w q * (Φ_lit q 0 * Φ_lit q 0) ≠ 1) ∧
        (∀ q, Φ_lit q 0 = 2) ∧ (∀ q, Φ_lit q 0 ≠ 1)) ∧
      (∃ (Qrep : Matrix (Fin 3) (Fin 3) ℝ) (Rrep : Matrix (Fin 3) (Fin 3) ℝ),
        Qrep.IsUnitaryCols ∧ Rrep.IsUpperTriangular ∧ (∀ j, 0 < Rrep j j) ∧
        IsUnit Rrep.det ∧
        sqrtWeightDiag (cellNormWeights vol w) * V = Qrep * Rrep ∧
        (∀ k l : Fin 3, discreteNormalizedInner vol w pts
          (cutCellQrBasis unitSqBasis Rrep 0 0 1 1 k)
          (cutCellQrBasis unitSqBasis Rrep 0 0 1 1 l) = if k = l then 1 else 0) ∧
        (∀ p : ℝ × ℝ, cutCellQrBasis unitSqBasis Rrep 0 0 1 1 0 p = 1)) := by
  intro vol w pts ξ V
  have hvol : 0 < vol := by norm_num [vol]
  have hw : ∀ q, 0 < w q := fun _ ↦ by norm_num [w]
  have hsum : ∑ q, w q = vol := by norm_num [Fin.sum_univ_three, w, vol]
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    have hcalc : V 0 0 * V 1 1 * V 2 2 - V 0 0 * V 1 2 * V 2 1 - V 0 1 * V 1 0 * V 2 2 +
        V 0 1 * V 1 2 * V 2 0 + V 0 2 * V 1 0 * V 2 1 - V 0 2 * V 1 1 * V 2 0 =
        Real.sqrt 3 ^ 2 := by
      simp only [V, vandermondeMatrix_apply, ξ, Function.comp_apply, pts, bboxMap_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, unitSqBasis_zero, unitSqBasis_one, unitSqBasis_two]; ring
    rw [hcalc, Real.sq_sqrt (by norm_num)]; norm_num
  have hrank : V.rank = 3 := rank_eq_of_det_ne_zero hdet
  obtain ⟨Qlit, Rlit, hQlit, hRlit_tri, _, hQRlit, hfulllit⟩ :=
    exists_weighted_vandermonde_qr (le_refl 3) w unitSqBasis ξ
  obtain ⟨hRlit_pos, _⟩ := hfulllit hw hrank
  have hlit := literal_unnormalized_qr_norm_eq_inv_vol (k₀ := (0 : Fin 3)) hvol hw hsum hQRlit hQlit
    (fun q ↦ unitSqBasis_zero (ξ q)) (fun j hj ↦ hRlit_tri (Fin.pos_iff_ne_zero.mpr hj))
    (hRlit_pos 0)
  have hsqrt_quarter : Real.sqrt vol = 1 / 2 := by
    rw [show vol = (1 / 2 : ℝ) ^ 2 by norm_num [vol], Real.sqrt_sq (by norm_num)]
  obtain ⟨Qrep, Rrep, hQrep, hRrep_tri, hRrep_pos, hRrep_unit, hQRrep, hortho, hconst, _, _, _,
    _⟩ := exists_cutCell_qrBasis (le_refl 3) hvol hw hsum pts 0 0 1 1 unitSqBasis
      unitSqBasis_zero hrank
  refine ⟨⟨hvol, by norm_num [vol], hw, hsum, hrank⟩,
    ⟨Qlit, Rlit, hQlit, hRlit_tri, hRlit_pos, hQRlit, ?_, ?_, ?_, ?_⟩,
    ⟨Qrep, Rrep, hQrep, hRrep_tri, hRrep_pos, hRrep_unit, hQRrep, hortho, hconst⟩⟩
  · have h := hlit.1 0 0; simp only [↓reduceIte, mul_one] at h; rw [h]; norm_num [vol]
  · exact (hlit.2.2.2 (by norm_num [vol])).1
  · intro q; rw [hlit.2.2.1 q, hsqrt_quarter]; norm_num
  · exact (hlit.2.2.2 (by norm_num [vol])).2
end CutCellQR

/-! ### 3. §4.3 Merging-Neighborhood QR Basis Generation -/

section NghdQR

section NghdWeights
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ι → Type*}

/-- Flattened normalized quadrature weights on merging neighborhood `M i`, indexed over
`Σ r : M i, Q r.1`: `ω_{i,(r,q)} = (w r q / overlapCount M r) / weightedNghdVol M vol i`. -/
noncomputable def nghdNormWeights (M : ι → Finset ι) (vol : ι → ℝ) (w : (r : ι) → Q r → ℝ)
    (i : ι) (rq : Σ r : M i, Q r.1) : ℝ :=
  (w rq.1.1 rq.2 / (overlapCount M rq.1.1 : ℝ)) / weightedNghdVol M vol i
theorem nghdNormWeights_def (M : ι → Finset ι) (vol : ι → ℝ) (w : (r : ι) → Q r → ℝ) (i : ι) :
    nghdNormWeights M vol w i = fun rq : Σ r : M i, Q r.1 ↦
      (w rq.1.1 rq.2 / (overlapCount M rq.1.1 : ℝ)) / weightedNghdVol M vol i := by rfl
@[simp, grind =] theorem nghdNormWeights_apply (M : ι → Finset ι) (vol : ι → ℝ)
    (w : (r : ι) → Q r → ℝ) (i : ι) (rq : Σ r : M i, Q r.1) :
    nghdNormWeights M vol w i rq =
      (w rq.1.1 rq.2 / (overlapCount M rq.1.1 : ℝ)) / weightedNghdVol M vol i := by rfl

/-- Neighborhood quadrature weights `nghdNormWeights` are strictly positive. -/
theorem nghdNormWeights_pos {M : ι → Finset ι} (hM : IsMergingCover M) {vol : ι → ℝ}
    (hvol : ∀ r, 0 < vol r) {w : (r : ι) → Q r → ℝ} (hw : ∀ r q, 0 < w r q)
    (i : ι) (rq : Σ r : M i, Q r.1) : 0 < nghdNormWeights M vol w i rq :=
  div_pos (div_pos (hw rq.1.1 rq.2) (overlapCount_cast_pos hM rq.1.1))
    (weightedNghdVol_pos hM hvol i)

/-- Flattened neighborhood weights sum to `1` over `Σ r : M i, Q r.1`. -/
theorem sum_nghdNormWeights [∀ r, Fintype (Q r)] {M : ι → Finset ι} (hM : IsMergingCover M)
    {vol : ι → ℝ} (hvol : ∀ r, 0 < vol r) {w : (r : ι) → Q r → ℝ}
    (hw_sum : ∀ r, ∑ q, w r q = vol r) (i : ι) :
    ∑ rq : Σ r : M i, Q r.1, nghdNormWeights M vol w i rq = 1 := by
  rw [Fintype.sum_sigma]
  have hinner : ∀ r : M i,
      ∑ q : Q r.1, nghdNormWeights M vol w i ⟨r, q⟩ =
        (vol r.1 / (overlapCount M r.1 : ℝ)) / weightedNghdVol M vol i := fun r ↦ by
    simp only [nghdNormWeights_apply, ← Finset.sum_div, hw_sum r.1]
  simp_rw [hinner, ← Finset.sum_div]
  rw [Finset.sum_coe_sort (M i) (fun r ↦ vol r / (overlapCount M r : ℝ)),
    ← weightedNghdVol_apply, div_self (weightedNghdVol_ne_zero hM hvol i)]

/-- **Exact weighted-inner-product bridge**: summing `nghdNormWeights M vol w i rq * f * g` over
`rq : Σ r : M i, Q r.1` equals `discreteWeightedNghdInner M vol w pts i f g` (and
`nghdInner (fun r ↦ discreteCellInt w pts r) M vol i f g`). -/
theorem sum_nghdNormWeights_eq_discreteWeightedNghdInner {X : Type*} [∀ r, Fintype (Q r)]
    (M : ι → Finset ι) (vol : ι → ℝ) (w : (r : ι) → Q r → ℝ) (pts : (r : ι) → Q r → X)
    (i : ι) (f g : X → ℝ) :
    ∑ rq : Σ r : M i, Q r.1,
        nghdNormWeights M vol w i rq * f (pts rq.1.1 rq.2) * g (pts rq.1.1 rq.2) =
      discreteWeightedNghdInner M vol w pts i f g := by
  rw [Fintype.sum_sigma, discreteWeightedNghdInner_apply, Finset.mul_sum,
    ← Finset.sum_coe_sort (M i)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [nghdNormWeights_apply, div_eq_inv_mul]; ring

end NghdWeights

/-- **§4.3 Merging-neighborhood QR basis existence & full specification**: for a fixed neighborhood
`i` of a merging cover `M`, given `n ≤ Fintype.card (Σ r : M i, Q r.1)` (`NeZero n`), positive
volumes `vol`, positive per-cell weights `w` summing to `vol`, neighborhood bounding box
`(xHatMin, yHatMin, dxHat, dyHat)`, initial basis `P` with `P 0 = 1`, and full-column-rank
neighborhood Vandermonde matrix, there exist `Qmat, Rmat` such that
`φHat_i := cutCellQrBasis P Rmat xHatMin yHatMin dxHat dyHat` is:
1. orthonormal in `discreteWeightedNghdInner M vol w pts i`,
2. identically `1` in mode `0` everywhere on `ℝ × ℝ`, and
3. span-preserving relative to `P ∘ bboxMap xHatMin yHatMin dxHat dyHat`. -/
theorem exists_nghd_qrBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ι → Type*} [∀ r, Fintype (Q r)] {n : ℕ} [NeZero n]
    {M : ι → Finset ι} (hM : IsMergingCover M) {vol : ι → ℝ} (hvol : ∀ r, 0 < vol r)
    {w : (r : ι) → Q r → ℝ} (hw : ∀ r q, 0 < w r q) (hw_sum : ∀ r, ∑ q, w r q = vol r)
    (pts : (r : ι) → Q r → ℝ × ℝ) (i : ι) (xHatMin yHatMin dxHat dyHat : ℝ)
    (P : Fin n → (Fin 2 → ℝ) → ℝ) (hP0 : ∀ y, P 0 y = 1)
    (hcard : n ≤ Fintype.card (Σ r : M i, Q r.1))
    (hrank : (vandermondeMatrix P (fun rq : Σ r : M i, Q r.1 ↦
      bboxMap xHatMin yHatMin dxHat dyHat (pts rq.1.1 rq.2))).rank = n) :
    ∃ (Qmat : Matrix (Fin (Fintype.card (Σ r : M i, Q r.1))) (Fin n) ℝ)
      (Rmat : Matrix (Fin n) (Fin n) ℝ),
      Qmat.IsUnitaryCols ∧ Rmat.IsUpperTriangular ∧ (∀ j : Fin n, 0 < Rmat j j) ∧
      IsUnit Rmat.det ∧
      (∀ k l : Fin n, discreteWeightedNghdInner M vol w pts i
        (cutCellQrBasis P Rmat xHatMin yHatMin dxHat dyHat k)
        (cutCellQrBasis P Rmat xHatMin yHatMin dxHat dyHat l) = if k = l then 1 else 0) ∧
      (∀ p : ℝ × ℝ, cutCellQrBasis P Rmat xHatMin yHatMin dxHat dyHat 0 p = 1) ∧
      Submodule.span ℝ (Set.range (cutCellQrBasis P Rmat xHatMin yHatMin dxHat dyHat)) =
        Submodule.span ℝ (Set.range (fun k p ↦ P k (bboxMap xHatMin yHatMin dxHat dyHat p))) := by
  classical
  let e : Fin (Fintype.card (Σ r : M i, Q r.1)) ≃ Σ r : M i, Q r.1 :=
    (Fintype.equivFin _).symm
  let ω : Fin (Fintype.card (Σ r : M i, Q r.1)) → ℝ :=
    fun t ↦ nghdNormWeights M vol w i (e t)
  let ptsFlat : Fin (Fintype.card (Σ r : M i, Q r.1)) → ℝ × ℝ :=
    fun t ↦ pts (e t).1.1 (e t).2
  let ξ : Fin (Fintype.card (Σ r : M i, Q r.1)) → Fin 2 → ℝ :=
    bboxMap xHatMin yHatMin dxHat dyHat ∘ ptsFlat
  have hω_pos : ∀ t, 0 < ω t := fun t ↦ nghdNormWeights_pos hM hvol hw i (e t)
  have hω_sum : ∑ t, ω t = 1 := by
    rw [Equiv.sum_comp e (nghdNormWeights M vol w i)]
    exact sum_nghdNormWeights hM hvol hw_sum i
  have hrank_flat : (vandermondeMatrix P ξ).rank = n := by
    have hsub : vandermondeMatrix P ξ =
        (vandermondeMatrix P (fun rq : Σ r : M i, Q r.1 ↦
          bboxMap xHatMin yHatMin dxHat dyHat (pts rq.1.1 rq.2))).submatrix e (Equiv.refl _) := by
      ext t k; rfl
    rw [hsub, Matrix.rank_submatrix, hrank]
  obtain ⟨Qmat, Rmat, hQ, hR_tri, _, hQR, hfull⟩ := exists_weighted_vandermonde_qr hcard ω P ξ
  obtain ⟨hR_pos, hR_unit⟩ := hfull hω_pos hrank_flat
  have hnodal : vandermondeMatrix (qrModalBasis P Rmat) ξ = invSqrtWeightDiag ω * Qmat :=
    vandermondeMatrix_qrModalBasis_eq_nodal hω_pos hQR hR_unit
  have hR00 : Rmat 0 0 = 1 :=
    vandermonde_qr_diag_const_eq_one hω_pos hω_sum hQR hQ (fun t ↦ hP0 (ξ t))
      (fun j hj ↦ hR_tri (Fin.pos_iff_ne_zero.mpr hj)) (hR_pos 0)
  refine ⟨Qmat, Rmat, hQ, hR_tri, hR_pos, hR_unit, ?_, ?_, ?_⟩
  · intro k l
    rw [← sum_nghdNormWeights_eq_discreteWeightedNghdInner]
    rw [← Equiv.sum_comp e (fun rq ↦ nghdNormWeights M vol w i rq *
      cutCellQrBasis P Rmat xHatMin yHatMin dxHat dyHat k (pts rq.1.1 rq.2) *
      cutCellQrBasis P Rmat xHatMin yHatMin dxHat dyHat l (pts rq.1.1 rq.2))]
    have hsum_eq := sum_weight_mul_nodalModal_eq_ite hω_pos hQ k l
    rw [← hnodal] at hsum_eq
    refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans hsum_eq
    simp only [ω, ξ, ptsFlat, Function.comp_apply, cutCellQrBasis_apply, vandermondeMatrix_apply]
  · intro p
    rw [cutCellQrBasis_apply]
    exact qrModalBasis_const_mode_everywhere hP0 hR_tri hR00 hR_unit _
  · have hcomp : cutCellQrBasis P Rmat xHatMin yHatMin dxHat dyHat =
        qrModalBasis (fun k p ↦ P k (bboxMap xHatMin yHatMin dxHat dyHat p)) Rmat := by
      ext k p; simp [cutCellQrBasis_apply, qrModalBasis_apply]
    rw [hcomp]
    exact span_qrModalBasis_eq hR_unit

/-- **Global §4.3 neighborhood QR family**: if every neighborhood `M i` satisfies the rank and
quadrature-count hypotheses of `exists_nghd_qrBasis`, then there exists a global modal basis family
`φHat : ι → Fin n → (ℝ × ℝ) → ℝ` satisfying `IsOrthonormalNghdBasis`, constant mode `1` everywhere,
and per-neighborhood span preservation. -/
theorem exists_global_nghd_qrBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ι → Type*} [∀ r, Fintype (Q r)] {n : ℕ} [NeZero n]
    {M : ι → Finset ι} (hM : IsMergingCover M) {vol : ι → ℝ} (hvol : ∀ r, 0 < vol r)
    {w : (r : ι) → Q r → ℝ} (hw : ∀ r q, 0 < w r q) (hw_sum : ∀ r, ∑ q, w r q = vol r)
    (pts : (r : ι) → Q r → ℝ × ℝ)
    (xHatMin yHatMin dxHat dyHat : ι → ℝ)
    (P : Fin n → (Fin 2 → ℝ) → ℝ) (hP0 : ∀ y, P 0 y = 1)
    (hcard : ∀ i, n ≤ Fintype.card (Σ r : M i, Q r.1))
    (hrank : ∀ i, (vandermondeMatrix P (fun rq : Σ r : M i, Q r.1 ↦
      bboxMap (xHatMin i) (yHatMin i) (dxHat i) (dyHat i) (pts rq.1.1 rq.2))).rank = n) :
    ∃ (φHat : ι → Fin n → (ℝ × ℝ) → ℝ),
      IsOrthonormalNghdBasis (fun r ↦ discreteCellInt w pts r) M vol φHat ∧
      (∀ i p, φHat i 0 p = 1) ∧
      (∀ i, Submodule.span ℝ (Set.range (φHat i)) =
        Submodule.span ℝ (Set.range (fun k p ↦
          P k (bboxMap (xHatMin i) (yHatMin i) (dxHat i) (dyHat i) p)))) := by
  have hEx : ∀ i, ∃ (Rmat : Matrix (Fin n) (Fin n) ℝ),
      (∀ k l : Fin n, discreteWeightedNghdInner M vol w pts i
        (cutCellQrBasis P Rmat (xHatMin i) (yHatMin i) (dxHat i) (dyHat i) k)
        (cutCellQrBasis P Rmat (xHatMin i) (yHatMin i) (dxHat i) (dyHat i) l) =
        if k = l then 1 else 0) ∧
      (∀ p : ℝ × ℝ, cutCellQrBasis P Rmat (xHatMin i) (yHatMin i) (dxHat i) (dyHat i) 0 p = 1) ∧
      Submodule.span ℝ
          (Set.range (cutCellQrBasis P Rmat (xHatMin i) (yHatMin i) (dxHat i) (dyHat i))) =
        Submodule.span ℝ (Set.range (fun k p ↦
          P k (bboxMap (xHatMin i) (yHatMin i) (dxHat i) (dyHat i) p))) := fun i ↦ by
    obtain ⟨_, Rmat, _, _, _, _, hortho, hconst, hspan⟩ :=
      exists_nghd_qrBasis hM hvol hw hw_sum pts i (xHatMin i) (yHatMin i) (dxHat i) (dyHat i)
        P hP0 (hcard i) (hrank i)
    exact ⟨Rmat, hortho, hconst, hspan⟩
  choose Rmat hOrtho hConst hSpan using hEx
  refine ⟨fun i ↦ cutCellQrBasis P (Rmat i) (xHatMin i) (yHatMin i) (dxHat i) (dyHat i),
    fun i k l ↦ ?_, hConst, hSpan⟩
  simpa only [nghdInner_apply, discreteCellInt_apply, discreteWeightedNghdInner_apply] using
    hOrtho i k l

end NghdQR

/-! ### 4. Joint 2D Cut-Cell Intended-Domain Witness -/

section Joint2DWitness

private def w2DM : Fin 2 → Finset (Fin 2) := ![{0, 1}, {1}]
private noncomputable def w2DVol : Fin 2 → ℝ := ![1 / 4, 1]
private noncomputable def w2DW : Fin 2 → Fin 3 → ℝ :=
  ![fun _ ↦ 1 / 12, fun _ ↦ 1 / 3]
private noncomputable def w2DPts : Fin 2 → Fin 3 → ℝ × ℝ :=
  ![![(1 / 6, 1 / 12), (2 / 3, 1 / 12), (1 / 6, 1 / 3)],
    ![(1 / 4, 3 / 4), (3 / 4, 3 / 4), (1 / 2, 5 / 4)]]
private noncomputable def w2DXMin : Fin 2 → ℝ := ![0, 0]
private noncomputable def w2DYMin : Fin 2 → ℝ := ![0, 1 / 2]
private noncomputable def w2DDx : Fin 2 → ℝ := ![1, 1]
private noncomputable def w2DDy : Fin 2 → ℝ := ![1 / 2, 1]
private noncomputable def w2DXHatMin : Fin 2 → ℝ := ![0, 0]
private noncomputable def w2DYHatMin : Fin 2 → ℝ := ![0, 1 / 2]
private noncomputable def w2DDxHat : Fin 2 → ℝ := ![1, 1]
private noncomputable def w2DDyHat : Fin 2 → ℝ := ![3 / 2, 1]

private lemma det_vandermonde_unitSqBasis_ne_zero {xMin yMin dx dy c : ℝ}
    {pts : Fin 3 → ℝ × ℝ} (hc : c ≠ 0)
    (hcalc :
      let V := vandermondeMatrix unitSqBasis (bboxMap xMin yMin dx dy ∘ pts)
      V 0 0 * V 1 1 * V 2 2 - V 0 0 * V 1 2 * V 2 1 - V 0 1 * V 1 0 * V 2 2 +
        V 0 1 * V 1 2 * V 2 0 + V 0 2 * V 1 0 * V 2 1 - V 0 2 * V 1 1 * V 2 0 =
      c * Real.sqrt 3 ^ 2) :
    (vandermondeMatrix unitSqBasis (bboxMap xMin yMin dx dy ∘ pts)).det ≠ 0 := by
  rw [Matrix.det_fin_three, hcalc, Real.sq_sqrt (by norm_num)]
  exact mul_ne_zero hc (by norm_num)

private lemma w2D_cell0_det_ne_zero :
    (vandermondeMatrix unitSqBasis (bboxMap 0 0 1 (1 / 2) ∘ w2DPts 0)).det ≠ 0 :=
  det_vandermonde_unitSqBasis_ne_zero (c := 1) one_ne_zero <| by
    simp only [vandermondeMatrix_apply, Function.comp_apply, w2DPts, bboxMap_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, unitSqBasis_zero, unitSqBasis_one, unitSqBasis_two]; ring

private lemma w2D_cell1_det_ne_zero :
    (vandermondeMatrix unitSqBasis (bboxMap 0 (1 / 2) 1 1 ∘ w2DPts 1)).det ≠ 0 :=
  det_vandermonde_unitSqBasis_ne_zero (c := 1) one_ne_zero <| by
    simp only [vandermondeMatrix_apply, Function.comp_apply, w2DPts, bboxMap_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, unitSqBasis_zero, unitSqBasis_one, unitSqBasis_two]; ring

private lemma w2D_nghd0_sub_det_ne_zero :
    (vandermondeMatrix unitSqBasis (bboxMap 0 0 1 (3 / 2) ∘ w2DPts 0)).det ≠ 0 :=
  det_vandermonde_unitSqBasis_ne_zero (c := 1 / 3) (by norm_num) <| by
    simp only [vandermondeMatrix_apply, Function.comp_apply, w2DPts, bboxMap_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, unitSqBasis_zero, unitSqBasis_one, unitSqBasis_two]; ring

private lemma w2D_nghd_rank (i : Fin 2) :
    (vandermondeMatrix unitSqBasis (fun rq : Σ _ : w2DM i, Fin 3 ↦
      bboxMap (w2DXHatMin i) (w2DYHatMin i) (w2DDxHat i) (w2DDyHat i) (w2DPts rq.1.1 rq.2))).rank =
      3 := by
  have haux : ∀ {S : Type} [Fintype S] (V : Matrix S (Fin 3) ℝ) (emb : Fin 3 → S),
      (V.submatrix emb id).det ≠ 0 → V.rank = 3 := fun V emb hdet ↦
    le_antisymm (by simpa using V.rank_le_card_width)
      ((rank_eq_of_det_ne_zero hdet).symm.trans_le (Matrix.rank_submatrix_le V emb id))
  match i with
  | 0 =>
    exact haux _ (fun q ↦ ⟨⟨0, by decide⟩, q⟩) w2D_nghd0_sub_det_ne_zero
  | 1 =>
    exact haux _ (fun q ↦ ⟨⟨1, by decide⟩, q⟩) w2D_cell1_det_ne_zero

/-- **Flagship joint 2D cut-cell intended-domain witness**: on a concrete 2D cut-cell mesh with a
small cut triangle `vol 0 = 1/4 < 1/2` (`[0, 1] × [0, 1/2]`) merged with a full Cartesian unit
square `vol 1 = 1` (`[0, 1] × [1/2, 3/2]`) via `M = ![{0, 1}, {1}]`, positive 3-node cell
quadratures, and QR-generated $P_1$ modal bases (`§4.2`, `§4.3`), ALL main properties hold
simultaneously:
1. merging-cover, volume-threshold, overlap-count (`![1, 2]`), and weighted-volume (`3/4`, `1/2`)
   invariants;
2. orthonormal cell basis `φ` and neighborhood basis `φHat` with exact constant mode `1` everywhere
   and both spanning the exact 2D affine space `MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1`;
3. **Claim 1 ($p = 1$-exactness)** for EVERY `q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1`;
4. **Claim 2 (conservation)** of `totalMass` and `∑ i, vol i * c i 0` for EVERY `cHat`;
5. **Algorithm S3.1** exact agreement `srdStepAlgorithmS31 = srdStepCoeff` for EVERY `cHat`; and
6. **Weighted Pythagoras best-$L^2$ optimality** (`srdNghdPoly_best_approx`) for EVERY `uHat`, `a`.
-/
theorem joint_2d_cutCell_srd_witness :
    ∃ (M : Fin 2 → Finset (Fin 2)) (vol : Fin 2 → ℝ) (w : Fin 2 → Fin 3 → ℝ)
      (pts : Fin 2 → Fin 3 → ℝ × ℝ) (φ φHat : Fin 2 → Fin 3 → (ℝ × ℝ) → ℝ),
      let cellInt := discreteCellInt w pts
      -- (1) Geometry, merging cover, volume threshold, overlap counts, weighted volumes
      IsMergingCover M ∧ (∀ r, 0 < vol r) ∧ vol 0 < 1 / 2 ∧
      SatisfiesVolumeThreshold M vol 1 1 ∧
      overlapCount M = ![1, 2] ∧
      weightedNghdVol M vol 0 = 3 / 4 ∧ weightedNghdVol M vol 1 = 1 / 2 ∧
      (∀ r q, 0 < w r q) ∧ (∀ r, ∑ q, w r q = vol r) ∧
      -- (2) QR-generated orthonormal cell & neighborhood bases with mode 0 = 1 and exact P₁ span
      IsOrthonormalCellBasis (fun r ↦ cellInt r) vol φ ∧
      IsOrthonormalNghdBasis (fun r ↦ cellInt r) M vol φHat ∧
      (∀ i p, φ i 0 p = 1) ∧ (∀ i p, φHat i 0 p = 1) ∧
      (∀ i, Submodule.span ℝ (Set.range (φ i)) =
        (MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1).map evalMvProdLinearMap) ∧
      (∀ i, Submodule.span ℝ (Set.range (φHat i)) =
        (MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1).map evalMvProdLinearMap) ∧
      -- (3) Claim 1: p = 1 exactness for every bivariate total-degree ≤ 1 polynomial
      (∀ q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1,
        let f := evalMvProd q
        let cHat : Fin 2 → Fin 3 → ℝ := fun i k ↦ cellInner (fun r ↦ cellInt r) vol i f (φ i k)
        (∀ r, modalExpansion (φ r) (cHat r) = f) ∧
        (∀ i, modalExpansion (φ i)
          (srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i) = f) ∧
        (∀ i k, srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i k = cHat i k)) ∧
      -- (4) Claim 2: conservation for every modal state cHat
      (∀ cHat : Fin 2 → Fin 3 → ℝ,
        totalMass (fun r ↦ cellInt r) (fun i ↦ modalExpansion (φ i)
            (srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i)) =
          totalMass (fun r ↦ cellInt r) (fun r ↦ modalExpansion (φ r) (cHat r)) ∧
        ∑ i, vol i * srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat i 0 =
          ∑ i, vol i * cHat i 0) ∧
      -- (5) Algorithm S3.1 exact equivalence for every cHat
      (∀ cHat : Fin 2 → Fin 3 → ℝ,
        srdStepAlgorithmS31 (fun r ↦ cellInt r) M vol φ φHat cHat =
          srdStepCoeff (fun r ↦ cellInt r) M vol φ φHat cHat) ∧
      -- (6) Weighted Pythagoras optimality for every uHat and coefficient vector a
      (∀ (uHat : Fin 2 → (ℝ × ℝ) → ℝ) (i : Fin 2) (a : Fin 3 → ℝ),
        srdNghdErrSq (fun r ↦ cellInt r) M vol i uHat
            (srdNghdPoly (fun r ↦ cellInt r) M vol φHat uHat i) ≤
          srdNghdErrSq (fun r ↦ cellInt r) M vol i uHat (modalExpansion (φHat i) a)) := by
  have hM : IsMergingCover w2DM := by
    rw [isMergingCover_iff]; intro i; fin_cases i <;> decide
  have hvol : ∀ r, 0 < w2DVol r := fun r ↦ by fin_cases r <;> norm_num [w2DVol]
  have hw : ∀ r q, 0 < w2DW r q := fun r _ ↦ by fin_cases r <;> norm_num [w2DW]
  have hw_sum : ∀ r, ∑ q, w2DW r q = w2DVol r := fun r ↦ by
    fin_cases r <;> norm_num [Fin.sum_univ_three, w2DW, w2DVol]
  have hN0 : overlapCount w2DM 0 = 1 := by decide
  have hN1 : overlapCount w2DM 1 = 2 := by decide
  have hN : overlapCount w2DM = ![1, 2] := by
    ext i; fin_cases i <;> simp [hN0, hN1]
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have hWVol0 : weightedNghdVol w2DM w2DVol 0 = 3 / 4 := by
    rw [weightedNghdVol_apply, show w2DM 0 = {0, 1} from rfl,
      Finset.sum_insert h01, Finset.sum_singleton, hN0, hN1]
    norm_num [w2DVol]
  have hWVol1 : weightedNghdVol w2DM w2DVol 1 = 1 / 2 := by
    rw [weightedNghdVol_singleton w2DVol (rfl : w2DM 1 = {1}), hN1]
    norm_num [w2DVol]
  have hThresh : SatisfiesVolumeThreshold w2DM w2DVol 1 1 := by
    rw [satisfiesVolumeThreshold_iff]; intro i
    match i with
    | 0 =>
      rw [show w2DM 0 = {0, 1} from rfl, Finset.sum_insert h01, Finset.sum_singleton]
      norm_num [w2DVol]
    | 1 =>
      rw [show w2DM 1 = {1} from rfl, Finset.sum_singleton]; norm_num [w2DVol]
  -- Cell bases via §4.2 QR factorization
  have hCellEx : ∀ i : Fin 2, ∃ (Rmat : Matrix (Fin 3) (Fin 3) ℝ),
      (∀ k l : Fin 3, cellInner (fun r ↦ discreteCellInt w2DW w2DPts r) w2DVol i
        (cutCellQrBasis unitSqBasis Rmat (w2DXMin i) (w2DYMin i) (w2DDx i) (w2DDy i) k)
        (cutCellQrBasis unitSqBasis Rmat (w2DXMin i) (w2DYMin i) (w2DDx i) (w2DDy i) l) =
        if k = l then 1 else 0) ∧
      (∀ p : ℝ × ℝ, cutCellQrBasis unitSqBasis Rmat
        (w2DXMin i) (w2DYMin i) (w2DDx i) (w2DDy i) 0 p = 1) ∧
      Submodule.span ℝ (Set.range (cutCellQrBasis unitSqBasis Rmat
        (w2DXMin i) (w2DYMin i) (w2DDx i) (w2DDy i))) =
        (MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1).map evalMvProdLinearMap := fun i ↦ by
    have hrank_i : (vandermondeMatrix unitSqBasis
        (bboxMap (w2DXMin i) (w2DYMin i) (w2DDx i) (w2DDy i) ∘ w2DPts i)).rank = 3 := by
      fin_cases i
      · exact rank_eq_of_det_ne_zero w2D_cell0_det_ne_zero
      · exact rank_eq_of_det_ne_zero w2D_cell1_det_ne_zero
    obtain ⟨_, Rmat, _, _, _, _, _, hortho, hconst, _, _, _, hspan⟩ :=
      exists_cutCell_qrBasis (le_refl 3) (hvol i) (hw i) (hw_sum i) (w2DPts i)
        (w2DXMin i) (w2DYMin i) (w2DDx i) (w2DDy i) unitSqBasis unitSqBasis_zero hrank_i
    refine ⟨Rmat, fun k l ↦ ?_, hconst, ?_⟩
    · rw [cellInner_discreteCellInt_eq_discreteNormalizedInner]
      exact hortho k l
    · rw [hspan]
      have hdx : w2DDx i ≠ 0 := by fin_cases i <;> norm_num [w2DDx]
      have hdy : w2DDy i ≠ 0 := by fin_cases i <;> norm_num [w2DDy]
      exact span_unitSqBasis_bboxMap_eq_restrictTotalDegree_one hdx hdy
  choose Rcell hCellOrtho hCellConst hCellSpan using hCellEx
  let φ : Fin 2 → Fin 3 → (ℝ × ℝ) → ℝ :=
    fun i ↦ cutCellQrBasis unitSqBasis (Rcell i) (w2DXMin i) (w2DYMin i) (w2DDx i) (w2DDy i)
  -- Neighborhood bases via §4.3 QR factorization
  have hcard : ∀ i : Fin 2, 3 ≤ Fintype.card (Σ _r : w2DM i, Fin 3) := fun i ↦ by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin, Finset.sum_const, smul_eq_mul]
    fin_cases i
    · have hc : (w2DM 0).card = 2 := by decide
      simp [hc]
    · have hc : (w2DM 1).card = 1 := by decide
      simp [hc]
  obtain ⟨φHat, hNghdOrtho, hNghdConst, hNghdSpan_raw⟩ :=
    exists_global_nghd_qrBasis hM hvol hw hw_sum w2DPts w2DXHatMin w2DYHatMin w2DDxHat w2DDyHat
      unitSqBasis unitSqBasis_zero hcard w2D_nghd_rank
  have hNghdSpan : ∀ i, Submodule.span ℝ (Set.range (φHat i)) =
      (MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1).map evalMvProdLinearMap := fun i ↦ by
    rw [hNghdSpan_raw i]
    have hdx : w2DDxHat i ≠ 0 := by fin_cases i <;> norm_num [w2DDxHat]
    have hdy : w2DDyHat i ≠ 0 := by fin_cases i <;> norm_num [w2DDyHat]
    exact span_unitSqBasis_bboxMap_eq_restrictTotalDegree_one hdx hdy
  have hφ0_eq : ∀ i, φ i 0 = 1 := fun i ↦ funext (hCellConst i)
  have hφHat0_eq : ∀ i, φHat i 0 = 1 := fun i ↦ funext (hNghdConst i)
  refine ⟨w2DM, w2DVol, w2DW, w2DPts, φ, φHat, hM, hvol, by norm_num [w2DVol], hThresh, hN,
    hWVol0, hWVol1, hw, hw_sum, hCellOrtho, hNghdOrtho, hCellConst, hNghdConst, hCellSpan,
    hNghdSpan, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact srd_p_exact_of_mem_span (discreteCellInt w2DW w2DPts) hM w2DVol hCellOrtho hNghdOrtho
      (fun i ↦ by rw [hCellSpan i]; exact ⟨q, hq, rfl⟩)
      (fun j ↦ by rw [hNghdSpan j]; exact ⟨q, hq, rfl⟩)
  · intro cHat
    exact srd_conservation_discrete hM hvol w2DW w2DPts 0 hφ0_eq hφHat0_eq hCellOrtho hNghdOrtho
      cHat
  · intro cHat
    exact srdStepAlgorithmS31_eq_srdStepCoeff (fun r ↦ discreteCellInt w2DW w2DPts r) w2DM w2DVol
      φ φHat cHat
  · intro uHat i a
    exact srdNghdPoly_best_approx (discreteCellInt w2DW w2DPts) w2DM w2DVol hNghdOrtho uHat i a

end Joint2DWitness

end Papers.arxiv_2102_01857
