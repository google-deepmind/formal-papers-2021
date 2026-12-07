module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, Chengyuan Wu, "Weighted
   Simplicial Complexes and Weighted Analytic Torsions", arXiv:2103.04252,
   https://arxiv.org/abs/2103.04252. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04252.Defs
public import Papers.arxiv_2103_04252.QuadraticQuotient
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Weight-Scaling Isomorphisms for Weighted Simplicial Homology

Formalization of the second half of Section 3 (``) of Shiquan Ren and Chengyuan Wu,
*Weighted Simplicial Complexes and Weighted Analytic Torsions* (`arXiv:2103.04252v2`), proved
under standard Lean axioms.

Given a simplicial complex `K` on a vertex type `V`, real vertex weights `f g : V → ℝ`, and a
nowhere-vanishing vertex weight `h : V → ℝ`, we establish:
- the canonical chain isomorphism `weightScaleChainEquiv` (``, ``,
  ``) mapping `x_σ σ` to `(x_σ / h(σ)) σ`, commuting with `∂^f` and preserving
  `⟨·, ·⟩_g` into `⟨·, ·⟩_{gh}`,
- the isometric chain isomorphism on the nonvanishing subcomplex `K_g^×` (``,
  ``),
- the induced homology isomorphism `weightScaleHomologyEquiv` (``,
  ``), its preservation of `weightedHomologyForm`, and its agreement with
  categorical `HomologicalComplex.homologyMapIso`,
- dependence of `(f, g)`-weighted homology on the ratio `f / g` when `g` is non-vanishing
  (Section 3 Remark), and
- the isometric homology isomorphism on `K_g^×` (``), including the specialization
  `f = g` and `h = 1 / f` identifying `H_n(K_f^×, f, f; ℝ)` isometrically with the unweighted
  homology `H_n(K_{ε(f)}^×; ℝ)`.

## Main declarations

- `Papers.arxiv_2103_04252.weightScaleChainEquiv`,
  `Papers.arxiv_2103_04252.weightedBoundary_comp_weightScaleChainEquiv`,
  `Papers.arxiv_2103_04252.weightScaleChainComplexIso`,
  `Papers.arxiv_2103_04252.weightedChainForm_weightScaleChainEquiv`
- `Papers.arxiv_2103_04252.weightScaleSubcomplexChainIso`,
  `Papers.arxiv_2103_04252.weightScaleSubcomplexChainEquivSame`,
  `Papers.arxiv_2103_04252.weightScaleSubcomplexChainIsometry`
- `Papers.arxiv_2103_04252.weightScaleHomologyEquiv`,
  `Papers.arxiv_2103_04252.weightedHomologyForm_weightScaleHomologyEquiv`,
  `Papers.arxiv_2103_04252.categoricalWeightedHomologyEquiv`,
  `Papers.arxiv_2103_04252.weightScaleHomologyEquiv_eq_homologyMapIso`
- `Papers.arxiv_2103_04252.weightedHomologyRatioEquiv`,
  `Papers.arxiv_2103_04252.weightedHomologyEquivOfRatioEq`,
  `Papers.arxiv_2103_04252.weightedHomologyIsometryOfRatioEq`
- `Papers.arxiv_2103_04252.weightScaleSubcomplexHomologyIsometry`,
  `Papers.arxiv_2103_04252.weightedHomologySelfWeightIsoIndicator`,
  `Papers.arxiv_2103_04252.weightedHomologySelfWeightIsoUnweighted`,
  `Papers.arxiv_2103_04252.weightedHomologySelfWeightIsoUnweightedSubcomplex`

## Source correspondence

- `main.tex` lines 520–630:
  - Lemma `` (``, ``, lines 523–579):
    `weightScaleChainEquiv`, `weightedBoundary_comp_weightScaleChainEquiv`,
    `weightScaleChainComplexIso`, `weightedChainForm_weightScaleChainEquiv`.
  - Corollary `` (``, lines 583–593):
    `weightScaleSubcomplexChainIso`, `weightScaleSubcomplexChainEquivSame`,
    `weightScaleSubcomplexChainIsometry`.
  - Theorem `` (``, lines 598–611):
    `weightScaleHomologyEquiv`, `weightedHomologyForm_weightScaleHomologyEquiv`,
    `weightScaleHomologyEquiv_eq_homologyMapIso`.
  - Remark (lines 613–615): `weightedHomologyRatioEquiv`, `weightedHomologyEquivOfRatioEq`,
    `weightedHomologyIsometryOfRatioEq`.
  - Corollary `` (lines 619–630): `weightScaleSubcomplexHomologyIsometry`,
    `weightedHomologySelfWeightIsoIndicator`, `weightedHomologySelfWeightIsoUnweighted`,
    `weightedHomologySelfWeightIsoUnweightedSubcomplex`.

## Formalization Notes

- None in these statements; in `` (line 624), `h = 1 / f` is applied via
  `h(v) = 1` when `f(v) = 0` and `f(v)⁻¹` when `f(v) ≠ 0`, which is globally non-vanishing on `V`
  and agrees with `1 / f` on `K_f^×`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_04252

open CategoryTheory Finsupp

universe u

/-! ### 1. Weight-scaling chain isomorphism (``) -/

section ChainScaling

variable {V : Type u}

/-- A nowhere-vanishing vertex weight `h : V → ℝ` induces nonzero simplex weights `h(σ) ≠ 0`
for all finite vertex subsets `σ`. -/
theorem simplexWeight_ne_zero_of_forall_ne_zero {h : V → ℝ} (hh : ∀ v : V, h v ≠ 0)
    (σ : Finset V) : simplexWeight h σ ≠ 0 :=
  simplexWeight_ne_zero_iff.mpr fun v _ ↦ hh v

/-- Canonical chain isomorphism `φ : C_n(K; ℝ) ≃ₗ[ℝ] C_n(K; ℝ)` scaling the `σ`-coordinate by
`1 / h(σ)` when `h : V → ℝ` is nowhere vanishing (``, ``). -/
def weightScaleChainEquiv (K : PreAbstractSimplicialComplex V) (h : V → ℝ)
    (hh : ∀ v : V, h v ≠ 0) (n : ℕ) : SimplicialChain K n ≃ₗ[ℝ] SimplicialChain K n where
  toFun a :=
    { support := a.support
      toFun := fun σ ↦ a σ / simplexWeight h σ.1.1
      mem_support_toFun := fun σ ↦ by
        have hne := simplexWeight_ne_zero_of_forall_ne_zero hh σ.1.1
        simp [div_eq_zero_iff, hne] }
  invFun b :=
    { support := b.support
      toFun := fun σ ↦ b σ * simplexWeight h σ.1.1
      mem_support_toFun := fun σ ↦ by
        have hne := simplexWeight_ne_zero_of_forall_ne_zero hh σ.1.1
        simp [hne] }
  left_inv a := by
    ext σ
    exact div_mul_cancel₀ (a σ) (simplexWeight_ne_zero_of_forall_ne_zero hh σ.1.1)
  right_inv b := by
    ext σ
    exact mul_div_cancel_right₀ (b σ) (simplexWeight_ne_zero_of_forall_ne_zero hh σ.1.1)
  map_add' a₁ a₂ := by
    ext σ
    exact add_div (a₁ σ) (a₂ σ) (simplexWeight h σ.1.1)
  map_smul' r a := by
    ext σ
    exact mul_div_assoc r (a σ) (simplexWeight h σ.1.1)

@[simp]
theorem weightScaleChainEquiv_apply (K : PreAbstractSimplicialComplex V) (h : V → ℝ)
    (hh : ∀ v : V, h v ≠ 0) (n : ℕ) (a : SimplicialChain K n) (σ : Simplex K n) :
    weightScaleChainEquiv K h hh n a σ = a σ / simplexWeight h σ.1.1 := by
  rfl

theorem weightScaleChainEquiv_symm_apply (K : PreAbstractSimplicialComplex V) (h : V → ℝ)
    (hh : ∀ v : V, h v ≠ 0) (n : ℕ) (b : SimplicialChain K n) (σ : Simplex K n) :
    (weightScaleChainEquiv K h hh n).symm b σ = b σ * simplexWeight h σ.1.1 := by
  rfl

@[simp]
theorem weightScaleChainEquiv_single (K : PreAbstractSimplicialComplex V) (h : V → ℝ)
    (hh : ∀ v : V, h v ≠ 0) (n : ℕ) (σ : Simplex K n) (x : ℝ) :
    weightScaleChainEquiv K h hh n (single σ x) =
      (simplexWeight h σ.1.1)⁻¹ • single σ x := by
  classical
  ext τ
  rw [weightScaleChainEquiv_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hστ : σ = τ
  · subst hστ
    simp [div_eq_inv_mul]
  · simp [hστ]

@[simp]
theorem weightScaleChainEquiv_symm_single (K : PreAbstractSimplicialComplex V) (h : V → ℝ)
    (hh : ∀ v : V, h v ≠ 0) (n : ℕ) (σ : Simplex K n) (x : ℝ) :
    (weightScaleChainEquiv K h hh n).symm (single σ x) =
      simplexWeight h σ.1.1 • single σ x := by
  classical
  ext τ
  rw [weightScaleChainEquiv_symm_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hστ : σ = τ
  · subst hστ
    simp [mul_comm]
  · simp [hστ]

@[simp]
theorem weightScaleChainEquiv_support (K : PreAbstractSimplicialComplex V) (h : V → ℝ)
    (hh : ∀ v : V, h v ≠ 0) (n : ℕ) (a : SimplicialChain K n) :
    (weightScaleChainEquiv K h hh n a).support = a.support := by
  ext σ
  have hne := simplexWeight_ne_zero_of_forall_ne_zero hh σ.1.1
  simp [Finsupp.mem_support_iff, div_eq_zero_iff, hne]

/-- The weight-scaling chain isomorphism preserves the `g`-weighted bilinear form into the
`(g * h)`-weighted bilinear form (``). -/
theorem weightedChainForm_weightScaleChainEquiv (K : PreAbstractSimplicialComplex V) (g h : V → ℝ)
    (hh : ∀ v : V, h v ≠ 0) (n : ℕ) (a b : SimplicialChain K n) :
    weightedChainForm K (g * h) n
      (weightScaleChainEquiv K h hh n a) (weightScaleChainEquiv K h hh n b) =
      weightedChainForm K g n a b := by
  classical
  rw [weightedChainForm_sum_support, weightedChainForm_sum_support,
    weightScaleChainEquiv_support, weightScaleChainEquiv_support]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hne := simplexWeight_ne_zero_of_forall_ne_zero hh σ.1.1
  rw [weightScaleChainEquiv_apply, weightScaleChainEquiv_apply, simplexWeight_mul]
  field_simp

/-- Degree-indexed scaling equivalence on `PrevSimplicialChain K n`. -/
def weightScalePrevChainEquiv (K : PreAbstractSimplicialComplex V) (h : V → ℝ)
    (hh : ∀ v : V, h v ≠ 0) : (n : ℕ) → PrevSimplicialChain K n ≃ₗ[ℝ] PrevSimplicialChain K n
  | 0 => LinearEquiv.refl ℝ (PrevSimplicialChain K 0)
  | n + 1 => weightScaleChainEquiv K h hh n

@[simp]
theorem weightScalePrevChainEquiv_zero (K : PreAbstractSimplicialComplex V) (h : V → ℝ)
    (hh : ∀ v : V, h v ≠ 0) :
    weightScalePrevChainEquiv K h hh 0 = LinearEquiv.refl ℝ (PrevSimplicialChain K 0) := by
  rfl

@[simp]
theorem weightScalePrevChainEquiv_succ (K : PreAbstractSimplicialComplex V) (h : V → ℝ)
    (hh : ∀ v : V, h v ≠ 0) (n : ℕ) :
    weightScalePrevChainEquiv K h hh (n + 1) = weightScaleChainEquiv K h hh n := by
  rfl

/-- Canonical chain equivalence `C_n(K₁; ℝ) ≃ₗ[ℝ] C_n(K₂; ℝ)` induced by an equality
`K₁ = K₂` of simplicial complexes, avoiding dependent casts. -/
def subcomplexChainEquivOfEq {K₁ K₂ : PreAbstractSimplicialComplex V} (hK : K₁ = K₂) (n : ℕ) :
    SimplicialChain K₁ n ≃ₗ[ℝ] SimplicialChain K₂ n where
  toLinearMap := subcomplexChainMap hK.le n
  invFun := subcomplexChainMap hK.symm.le n
  left_inv a := by
    ext σ
    have hσ : Simplex.mapLe hK.symm.le (Simplex.mapLe hK.le σ) = σ := Simplex.ext (by simp)
    conv_lhs => rw [← hσ]
    exact (subcomplexChainMap_apply_mapLe hK.symm.le n (subcomplexChainMap hK.le n a)
      (Simplex.mapLe hK.le σ)).trans (subcomplexChainMap_apply_mapLe hK.le n a σ)
  right_inv b := by
    ext τ
    have hτ : Simplex.mapLe hK.le (Simplex.mapLe hK.symm.le τ) = τ := Simplex.ext (by simp)
    conv_lhs => rw [← hτ]
    exact (subcomplexChainMap_apply_mapLe hK.le n (subcomplexChainMap hK.symm.le n b)
      (Simplex.mapLe hK.symm.le τ)).trans (subcomplexChainMap_apply_mapLe hK.symm.le n b τ)

@[simp]
theorem subcomplexChainEquivOfEq_apply {K₁ K₂ : PreAbstractSimplicialComplex V} (hK : K₁ = K₂)
    (n : ℕ) (a : SimplicialChain K₁ n) :
    subcomplexChainEquivOfEq hK n a = subcomplexChainMap hK.le n a := by
  rfl

@[simp]
theorem subcomplexChainEquivOfEq_symm_apply {K₁ K₂ : PreAbstractSimplicialComplex V}
    (hK : K₁ = K₂) (n : ℕ) (b : SimplicialChain K₂ n) :
    (subcomplexChainEquivOfEq hK n).symm b = subcomplexChainMap hK.symm.le n b := by
  rfl

section Boundary

variable [LinearOrder V]

/-- Commutation of `weightScaleChainEquiv` with the weighted boundary `∂_{n+1}`:
`∂^{fh}_{n+1} ∘ φ = φ ∘ ∂^f_{n+1}` (``). -/
theorem weightedBoundary_comp_weightScaleChainEquiv (K : PreAbstractSimplicialComplex V)
    (f h : V → ℝ) (hh : ∀ v : V, h v ≠ 0) (n : ℕ) :
    (weightedBoundary K (f * h) n).comp (weightScaleChainEquiv K h hh (n + 1)).toLinearMap =
      (weightScaleChainEquiv K h hh n).toLinearMap.comp (weightedBoundary K f n) := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, lsingle_apply,
    weightScaleChainEquiv_single, map_smul, weightedBoundary_single, one_mul, Pi.mul_apply,
    Finset.smul_sum, map_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod : simplexWeight h (c.face i).1.1 * h (c.vertexEmbedding i) =
      simplexWeight h c.1.1 := by
    rw [Simplex.face_val]
    exact simplexWeight_erase_mul h (c.vertexEmbedding_mem i)
  have hne1 := simplexWeight_ne_zero_of_forall_ne_zero hh (c.face i).1.1
  have hne2 := hh (c.vertexEmbedding i)
  congr 1
  rw [← hprod]
  field_simp

theorem weightedBoundary_weightScaleChainEquiv_apply (K : PreAbstractSimplicialComplex V)
    (f h : V → ℝ) (hh : ∀ v : V, h v ≠ 0) (n : ℕ) (a : SimplicialChain K (n + 1)) :
    weightedBoundary K (f * h) n (weightScaleChainEquiv K h hh (n + 1) a) =
      weightScaleChainEquiv K h hh n (weightedBoundary K f n a) :=
  LinearMap.congr_fun (weightedBoundary_comp_weightScaleChainEquiv K f h hh n) a

/-- Commutation of `weightScaleChainEquiv` with the outgoing weighted boundary `∂_n`. -/
theorem weightedOutBoundary_comp_weightScaleChainEquiv (K : PreAbstractSimplicialComplex V)
    (f h : V → ℝ) (hh : ∀ v : V, h v ≠ 0) :
    (n : ℕ) →
      (weightedOutBoundary K (f * h) n).comp (weightScaleChainEquiv K h hh n).toLinearMap =
        (weightScalePrevChainEquiv K h hh n).toLinearMap.comp (weightedOutBoundary K f n)
  | 0 => by
    ext
    simp
  | n + 1 => by
    rw [weightedOutBoundary_succ, weightedOutBoundary_succ, weightScalePrevChainEquiv_succ]
    exact weightedBoundary_comp_weightScaleChainEquiv K f h hh n

theorem weightedOutBoundary_weightScaleChainEquiv_apply (K : PreAbstractSimplicialComplex V)
    (f h : V → ℝ) (hh : ∀ v : V, h v ≠ 0) (n : ℕ) (a : SimplicialChain K n) :
    weightedOutBoundary K (f * h) n (weightScaleChainEquiv K h hh n a) =
      weightScalePrevChainEquiv K h hh n (weightedOutBoundary K f n a) :=
  LinearMap.congr_fun (weightedOutBoundary_comp_weightScaleChainEquiv K f h hh n) a

/-- Categorical chain isomorphism `weightedChainComplex K f ≅ weightedChainComplex K (f * h)`
induced by `weightScaleChainEquiv` (``). -/
def weightScaleChainComplexIso (K : PreAbstractSimplicialComplex V) (f h : V → ℝ)
    (hh : ∀ v : V, h v ≠ 0) :
    weightedChainComplex K f ≅ weightedChainComplex K (f * h) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      eqToIso (weightedChainComplex_X K f n) ≪≫
        (weightScaleChainEquiv K h hh n).toModuleIso ≪≫
          eqToIso (weightedChainComplex_X K (f * h) n).symm)
    (fun i j hij ↦ by
      obtain rfl : i = j + 1 := (by simpa [ComplexShape.down] using hij : j + 1 = i).symm
      simp only [Iso.trans_hom, eqToIso.hom, weightedChainComplex_d, Category.assoc]
      have hcomm :
          ModuleCat.ofHom (weightScaleChainEquiv K h hh (j + 1)).toLinearMap ≫
            ModuleCat.ofHom (weightedBoundary K (f * h) j) =
          ModuleCat.ofHom (weightedBoundary K f j) ≫
            ModuleCat.ofHom (weightScaleChainEquiv K h hh j).toLinearMap := by
        rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp,
          weightedBoundary_comp_weightScaleChainEquiv]
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      calc
        eqToHom (weightedChainComplex_X K f (j + 1)) ≫
            ModuleCat.ofHom (weightScaleChainEquiv K h hh (j + 1)).toLinearMap ≫
            ModuleCat.ofHom (weightedBoundary K (f * h) j) ≫
            eqToHom (weightedChainComplex_X K (f * h) j).symm
          = eqToHom (weightedChainComplex_X K f (j + 1)) ≫
              (ModuleCat.ofHom (weightScaleChainEquiv K h hh (j + 1)).toLinearMap ≫
                ModuleCat.ofHom (weightedBoundary K (f * h) j)) ≫
              eqToHom (weightedChainComplex_X K (f * h) j).symm := by
            simp only [Category.assoc]
        _ = eqToHom (weightedChainComplex_X K f (j + 1)) ≫
              (ModuleCat.ofHom (weightedBoundary K f j) ≫
                ModuleCat.ofHom (weightScaleChainEquiv K h hh j).toLinearMap) ≫
              eqToHom (weightedChainComplex_X K (f * h) j).symm := by
            rw [hcomm]
        _ = eqToHom (weightedChainComplex_X K f (j + 1)) ≫
              ModuleCat.ofHom (weightedBoundary K f j) ≫
              eqToHom (weightedChainComplex_X K f j).symm ≫
              eqToHom (weightedChainComplex_X K f j) ≫
              ModuleCat.ofHom (weightScaleChainEquiv K h hh j).toLinearMap ≫
              eqToHom (weightedChainComplex_X K (f * h) j).symm := by
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])

@[simp]
theorem weightScaleChainComplexIso_hom_f (K : PreAbstractSimplicialComplex V) (f h : V → ℝ)
    (hh : ∀ v : V, h v ≠ 0) (n : ℕ) :
    (weightScaleChainComplexIso K f h hh).hom.f n =
      eqToHom (weightedChainComplex_X K f n) ≫
        ModuleCat.ofHom (weightScaleChainEquiv K h hh n).toLinearMap ≫
          eqToHom (weightedChainComplex_X K (f * h) n).symm := by
  rfl

end Boundary

end ChainScaling

/-! ### 2. Isometric chain scaling on `K_g^×` (``) -/

section SubcomplexChainScaling

variable {V : Type u}

/-- Strict positive-definiteness of `weightedChainForm` on `K_g^×` with respect to `g * h`
when `h` is nowhere vanishing (``). -/
theorem isPosDef_weightedChainForm_nonvanishingSubcomplex_mul (K : PreAbstractSimplicialComplex V)
    (g : V → ℝ) {h : V → ℝ} (hh : ∀ v : V, h v ≠ 0) (n : ℕ) :
    (weightedChainForm (nonvanishingSubcomplex K g) (g * h) n).IsPosDef := by
  refine isPosDef_weightedChainForm_of_forall_ne_zero _ (g * h) n fun σ ↦ ?_
  rw [simplexWeight_mul]
  exact mul_ne_zero (mem_nonvanishingSubcomplex_iff.mp σ.1.2).2
    (simplexWeight_ne_zero_of_forall_ne_zero hh σ.1.1)

/-- Linear isometry equivalence from `WeightedChainInnerSpace K g n` to
`WithFormInner (weightedChainForm (nonvanishingSubcomplex K g) (g * h) n) _` induced by
`weightScaleChainEquiv` on the fixed subcomplex `K_g^×` (``). -/
def weightScaleSubcomplexChainEquivSame (K : PreAbstractSimplicialComplex V) (g h : V → ℝ)
    (hh : ∀ v : V, h v ≠ 0) (n : ℕ) :
    WeightedChainInnerSpace K g n ≃ₗᵢ[ℝ]
      WithFormInner (weightedChainForm (nonvanishingSubcomplex K g) (g * h) n)
        (isPosDef_weightedChainForm_nonvanishingSubcomplex_mul K g hh n) :=
  WithFormInner.linearIsometryEquivOfFormEq
    (isPosDef_weightedChainForm_nonvanishingSubcomplex K g n)
    (isPosDef_weightedChainForm_nonvanishingSubcomplex_mul K g hh n)
    (weightScaleChainEquiv (nonvanishingSubcomplex K g) h hh n)
    (fun a b ↦ weightedChainForm_weightScaleChainEquiv (nonvanishingSubcomplex K g) g h hh n a b)

@[simp]
theorem toLinear_weightScaleSubcomplexChainEquivSame_apply
    (K : PreAbstractSimplicialComplex V) (g h : V → ℝ) (hh : ∀ v : V, h v ≠ 0) (n : ℕ)
    (x : WeightedChainInnerSpace K g n) :
    WithFormInner.toLinear _ _ (weightScaleSubcomplexChainEquivSame K g h hh n x) =
      weightScaleChainEquiv (nonvanishingSubcomplex K g) h hh n
        (WithFormInner.toLinear _ _ x) := by
  simp [weightScaleSubcomplexChainEquivSame]

@[simp]
theorem toLinear_weightScaleSubcomplexChainEquivSame_symm_apply
    (K : PreAbstractSimplicialComplex V) (g h : V → ℝ) (hh : ∀ v : V, h v ≠ 0) (n : ℕ)
    (y : WithFormInner (weightedChainForm (nonvanishingSubcomplex K g) (g * h) n)
      (isPosDef_weightedChainForm_nonvanishingSubcomplex_mul K g hh n)) :
    WithFormInner.toLinear _ _ ((weightScaleSubcomplexChainEquivSame K g h hh n).symm y) =
      (weightScaleChainEquiv (nonvanishingSubcomplex K g) h hh n).symm
        (WithFormInner.toLinear _ _ y) := by
  simp [weightScaleSubcomplexChainEquivSame]

/-- Linear isometry equivalence `WeightedChainInnerSpace K g n ≃ₗᵢ[ℝ] WeightedChainInnerSpace K
(g * h) n` identifying `C_n(K_g^×; ℝ)` and `C_n(K_{gh}^×; ℝ)` (``). -/
def weightScaleSubcomplexChainIsometry (K : PreAbstractSimplicialComplex V) (g h : V → ℝ)
    (hh : ∀ v : V, h v ≠ 0) (n : ℕ) :
    WeightedChainInnerSpace K g n ≃ₗᵢ[ℝ] WeightedChainInnerSpace K (g * h) n :=
  WithFormInner.linearIsometryEquivOfFormEq
    (isPosDef_weightedChainForm_nonvanishingSubcomplex K g n)
    (isPosDef_weightedChainForm_nonvanishingSubcomplex K (g * h) n)
    ((weightScaleChainEquiv (nonvanishingSubcomplex K g) h hh n).trans
      (subcomplexChainEquivOfEq (nonvanishingSubcomplex_mul_of_nonvanishing K g hh).symm n))
    (fun a b ↦ by
      simp only [LinearEquiv.trans_apply, subcomplexChainEquivOfEq_apply]
      rw [weightedChainForm_subcomplexChainMap, weightedChainForm_weightScaleChainEquiv])

@[simp]
theorem toLinear_weightScaleSubcomplexChainIsometry_apply
    (K : PreAbstractSimplicialComplex V) (g h : V → ℝ) (hh : ∀ v : V, h v ≠ 0) (n : ℕ)
    (x : WeightedChainInnerSpace K g n) :
    WithFormInner.toLinear _ _ (weightScaleSubcomplexChainIsometry K g h hh n x) =
      subcomplexChainEquivOfEq (nonvanishingSubcomplex_mul_of_nonvanishing K g hh).symm n
        (weightScaleChainEquiv (nonvanishingSubcomplex K g) h hh n
          (WithFormInner.toLinear _ _ x)) := by
  simp [weightScaleSubcomplexChainIsometry]

section Complex

variable [LinearOrder V]

/-- Categorical chain isomorphism on `K_g^×` (``). -/
def weightScaleSubcomplexChainIso (K : PreAbstractSimplicialComplex V) (f g h : V → ℝ)
    (hh : ∀ v : V, h v ≠ 0) :
    weightedChainComplex (nonvanishingSubcomplex K g) f ≅
      weightedChainComplex (nonvanishingSubcomplex K g) (f * h) :=
  weightScaleChainComplexIso (nonvanishingSubcomplex K g) f h hh

end Complex

end SubcomplexChainScaling

/-! ### 3. Weight-scaling isomorphism on weighted homology (``) -/

section HomologyScaling

variable {V : Type u} [LinearOrder V]

/-- Linear equivalence on cycle subspaces `ker ∂^f_n ≃ₗ[ℝ] ker ∂^{fh}_n` induced by
`weightScaleChainEquiv`. -/
def weightScaleCyclesEquiv (K : PreAbstractSimplicialComplex V) (f h : V → ℝ)
    (hh : ∀ v : V, h v ≠ 0) (n : ℕ) :
    LinearMap.ker (weightedOutBoundary K f n) ≃ₗ[ℝ]
      LinearMap.ker (weightedOutBoundary K (f * h) n) where
  toFun x := ⟨weightScaleChainEquiv K h hh n x.1, by
    rw [LinearMap.mem_ker, weightedOutBoundary_weightScaleChainEquiv_apply,
      LinearMap.mem_ker.mp x.2, map_zero]⟩
  invFun y := ⟨(weightScaleChainEquiv K h hh n).symm y.1, by
    have h0 := LinearMap.mem_ker.mp y.2
    rw [← (weightScaleChainEquiv K h hh n).apply_symm_apply y.1,
      weightedOutBoundary_weightScaleChainEquiv_apply,
      (weightScalePrevChainEquiv K h hh n).map_eq_zero_iff] at h0
    exact LinearMap.mem_ker.mpr h0⟩
  left_inv x := Subtype.ext ((weightScaleChainEquiv K h hh n).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((weightScaleChainEquiv K h hh n).apply_symm_apply y.1)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

@[simp]
theorem weightScaleCyclesEquiv_coe (K : PreAbstractSimplicialComplex V) (f h : V → ℝ)
    (hh : ∀ v : V, h v ≠ 0) (n : ℕ) (x : LinearMap.ker (weightedOutBoundary K f n)) :
    (weightScaleCyclesEquiv K f h hh n x).1 = weightScaleChainEquiv K h hh n x.1 := by
  rfl

@[simp]
theorem weightScaleCyclesEquiv_symm_coe (K : PreAbstractSimplicialComplex V) (f h : V → ℝ)
    (hh : ∀ v : V, h v ≠ 0) (n : ℕ) (y : LinearMap.ker (weightedOutBoundary K (f * h) n)) :
    ((weightScaleCyclesEquiv K f h hh n).symm y).1 =
      (weightScaleChainEquiv K h hh n).symm y.1 := by
  rfl

/-- `weightScaleCyclesEquiv` maps `im ∂^f_{n+1}` onto `im ∂^{fh}_{n+1}`. -/
theorem map_weightedBoundariesInCycles_weightScaleCyclesEquiv
    (K : PreAbstractSimplicialComplex V) (f h : V → ℝ) (hh : ∀ v : V, h v ≠ 0) (n : ℕ) :
    (weightedBoundariesInCycles K f n).map (weightScaleCyclesEquiv K f h hh n).toLinearMap =
      weightedBoundariesInCycles K (f * h) n := by
  ext ⟨y, hy⟩
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, Submodule.mem_comap,
    Submodule.coe_subtype, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨b, hb⟩, hxy⟩
    refine ⟨weightScaleChainEquiv K h hh (n + 1) b, ?_⟩
    rw [weightedBoundary_weightScaleChainEquiv_apply, hb]
    exact congrArg Subtype.val hxy
  · rintro ⟨b', hb'⟩
    let b := (weightScaleChainEquiv K h hh (n + 1)).symm b'
    have hx : weightedBoundary K f n b ∈ LinearMap.ker (weightedOutBoundary K f n) :=
      range_weightedBoundary_le_ker_weightedOutBoundary K f n ⟨b, rfl⟩
    refine ⟨⟨weightedBoundary K f n b, hx⟩, ⟨b, rfl⟩, Subtype.ext ?_⟩
    change weightScaleChainEquiv K h hh n (weightedBoundary K f n b) = y
    rw [← weightedBoundary_weightScaleChainEquiv_apply,
      (weightScaleChainEquiv K h hh (n + 1)).apply_symm_apply, hb']

/-- Linear isomorphism `φ_* : H_n(K, f, g; ℝ) ≃ₗ[ℝ] H_n(K, fh, gh; ℝ)` induced on concrete
weighted homology by `weightScaleChainEquiv` (``, ``). -/
def weightScaleHomologyEquiv (K : PreAbstractSimplicialComplex V) (f h : V → ℝ)
    (hh : ∀ v : V, h v ≠ 0) (n : ℕ) :
    WeightedHomology K f n ≃ₗ[ℝ] WeightedHomology K (f * h) n :=
  Submodule.Quotient.equiv (weightedBoundariesInCycles K f n)
    (weightedBoundariesInCycles K (f * h) n) (weightScaleCyclesEquiv K f h hh n)
    (map_weightedBoundariesInCycles_weightScaleCyclesEquiv K f h hh n)

@[simp]
theorem weightScaleHomologyEquiv_mk (K : PreAbstractSimplicialComplex V) (f h : V → ℝ)
    (hh : ∀ v : V, h v ≠ 0) (n : ℕ) (x : LinearMap.ker (weightedOutBoundary K f n)) :
    weightScaleHomologyEquiv K f h hh n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (weightScaleCyclesEquiv K f h hh n x) := by
  rfl

@[simp]
theorem weightScaleHomologyEquiv_symm_mk (K : PreAbstractSimplicialComplex V) (f h : V → ℝ)
    (hh : ∀ v : V, h v ≠ 0) (n : ℕ) (y : LinearMap.ker (weightedOutBoundary K (f * h) n)) :
    (weightScaleHomologyEquiv K f h hh n).symm (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ((weightScaleCyclesEquiv K f h hh n).symm y) := by
  rfl

/-- `weightScaleHomologyEquiv` preserves the induced bilinear forms `weightedHomologyForm K f g n`
and `weightedHomologyForm K (f * h) (g * h) n` (``). -/
theorem weightedHomologyForm_weightScaleHomologyEquiv [Finite V]
    (K : PreAbstractSimplicialComplex V) (f g h : V → ℝ) (hh : ∀ v : V, h v ≠ 0) (n : ℕ)
    (x y : WeightedHomology K f n) :
    weightedHomologyForm K (f * h) (g * h) n
      (weightScaleHomologyEquiv K f h hh n x) (weightScaleHomologyEquiv K f h hh n y) =
      weightedHomologyForm K f g n x y := by
  rw [weightedHomologyForm_def, weightedHomologyForm_def]
  exact quotientSubspaceForm_equiv
    ((isPosSemidef_weightedChainForm K g n).restrict _)
    ((isPosSemidef_weightedChainForm K (g * h) n).restrict _)
    (weightScaleCyclesEquiv K f h hh n)
    (fun a b ↦ weightedChainForm_weightScaleChainEquiv K g h hh n a.1 b.1)
    (weightedBoundariesInCycles K f n) (weightedBoundariesInCycles K (f * h) n)
    (map_weightedBoundariesInCycles_weightScaleCyclesEquiv K f h hh n) x y

private theorem mem_ker_weightedOutBoundary_succ {K : PreAbstractSimplicialComplex V}
    {f : V → ℝ} {n : ℕ} {x : SimplicialChain K (n + 1)} :
    x ∈ LinearMap.ker (weightedOutBoundary K f (n + 1)) ↔
      weightedBoundary K f n x = 0 := by
  rw [LinearMap.mem_ker, weightedOutBoundary_succ]
  rfl

private noncomputable def cycleToCategoricalCycles (K : PreAbstractSimplicialComplex V)
    (f : V → ℝ) (n : ℕ) :
    ModuleCat.of ℝ (LinearMap.ker (weightedOutBoundary K f n)) ⟶
      (weightedChainComplex K f).cycles n :=
  let C := weightedChainComplex K f
  let k : ModuleCat.of ℝ (LinearMap.ker (weightedOutBoundary K f n)) ⟶ C.X n :=
    ModuleCat.ofHom (LinearMap.ker (weightedOutBoundary K f n)).subtype ≫
      eqToHom (weightedChainComplex_X K f n).symm
  C.liftCycles k ((ComplexShape.down ℕ).next n) rfl (by
    cases n with
    | zero =>
      rw [show (ComplexShape.down ℕ).next 0 = 0 by simp, C.shape 0 0 (by simp),
        Limits.comp_zero]
    | succ m =>
      rw [show (ComplexShape.down ℕ).next (m + 1) = m by simp, weightedChainComplex_d]
      dsimp only [k]
      rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        ← Category.assoc, ← ModuleCat.ofHom_comp]
      have hcomp : (weightedBoundary K f m).comp
          (LinearMap.ker (weightedOutBoundary K f (m + 1))).subtype = 0 :=
        LinearMap.ext fun ⟨_, hx⟩ ↦ mem_ker_weightedOutBoundary_succ.mp hx
      rw [hcomp, ModuleCat.ofHom_zero, Limits.zero_comp])

private theorem cycleToCategoricalCycles_iCycles (K : PreAbstractSimplicialComplex V)
    (f : V → ℝ) (n : ℕ) :
    cycleToCategoricalCycles K f n ≫ (weightedChainComplex K f).iCycles n =
      ModuleCat.ofHom (LinearMap.ker (weightedOutBoundary K f n)).subtype ≫
        eqToHom (weightedChainComplex_X K f n).symm := by
  dsimp [cycleToCategoricalCycles]
  exact HomologicalComplex.liftCycles_i _ _ _ rfl _

private noncomputable def cycleToCategoricalHomology (K : PreAbstractSimplicialComplex V)
    (f : V → ℝ) (n : ℕ) :
    ModuleCat.of ℝ (LinearMap.ker (weightedOutBoundary K f n)) ⟶
      (weightedChainComplex K f).homology n :=
  cycleToCategoricalCycles K f n ≫ (weightedChainComplex K f).homologyπ n

private theorem cycleToCategoricalCycles_comp_cyclesMap (K : PreAbstractSimplicialComplex V)
    (f h : V → ℝ) (hh : ∀ v : V, h v ≠ 0) (n : ℕ) :
    cycleToCategoricalCycles K f n ≫
      HomologicalComplex.cyclesMap (weightScaleChainComplexIso K f h hh).hom n =
    ModuleCat.ofHom (weightScaleCyclesEquiv K f h hh n).toLinearMap ≫
      cycleToCategoricalCycles K (f * h) n := by
  rw [← cancel_mono ((weightedChainComplex K (f * h)).iCycles n), Category.assoc,
    Category.assoc, HomologicalComplex.cyclesMap_i]
  dsimp [cycleToCategoricalCycles]
  rw [HomologicalComplex.liftCycles_i_assoc, HomologicalComplex.liftCycles_i,
    weightScaleChainComplexIso_hom_f]
  ext x
  simp only [Category.assoc, ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.coe_coe,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ModuleCat.hom_ofHom,
    Submodule.coe_subtype, weightScaleCyclesEquiv_coe]

private noncomputable def categoricalHomologyAuxEquiv (K : PreAbstractSimplicialComplex V)
    (f : V → ℝ) (n prev next : ℕ) (hprev : (ComplexShape.down ℕ).prev n = prev)
    (hnext : (ComplexShape.down ℕ).next n = next)
    (fK : ((weightedChainComplex K f).sc' prev n next).g.hom.ker ≃ₗ[ℝ]
      LinearMap.ker (weightedOutBoundary K f n))
    (hmap :
      (LinearMap.range
        ((weightedChainComplex K f).sc' prev n next).moduleCatToCycles).map
          fK.toLinearMap =
      weightedBoundariesInCycles K f n) :
    ((weightedChainComplex K f).homology n : Type u) ≃ₗ[ℝ] WeightedHomology K f n :=
  let C := weightedChainComplex K f
  let S' := C.sc' prev n next
  let e0 : C.homology n ≅ S'.moduleCatLeftHomologyData.H :=
    ShortComplex.homologyMapIso (C.isoSc' prev n next hprev hnext) ≪≫ S'.moduleCatHomologyIso
  e0.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ fK hmap)

private theorem categoricalHomologyAuxEquiv_cycle (K : PreAbstractSimplicialComplex V)
    (f : V → ℝ) (n prev next : ℕ) (hprev : (ComplexShape.down ℕ).prev n = prev)
    (hnext : (ComplexShape.down ℕ).next n = next)
    (fK : ((weightedChainComplex K f).sc' prev n next).g.hom.ker ≃ₗ[ℝ]
      LinearMap.ker (weightedOutBoundary K f n))
    (hfK : ∀ z, (fK z).1 =
      (eqToIso (weightedChainComplex_X K f n)).toLinearEquiv z.1)
    (hmap :
      (LinearMap.range
        ((weightedChainComplex K f).sc' prev n next).moduleCatToCycles).map
          fK.toLinearMap =
      weightedBoundariesInCycles K f n)
    (x : LinearMap.ker (weightedOutBoundary K f n)) :
    categoricalHomologyAuxEquiv K f n prev next hprev hnext fK hmap
      ((cycleToCategoricalHomology K f n).hom x) = Submodule.Quotient.mk x := by
  let C := weightedChainComplex K f
  let scIso := C.isoSc' prev n next hprev hnext
  have h1_step : (C.sc n).homologyπ ≫ (ShortComplex.homologyMapIso scIso).hom ≫
      (C.sc' prev n next).moduleCatHomologyIso.hom =
      ShortComplex.cyclesMap scIso.hom ≫ (C.sc' prev n next).moduleCatCyclesIso.hom ≫
        (C.sc' prev n next).moduleCatLeftHomologyData.π := by
    rw [ShortComplex.homologyMapIso_hom, ShortComplex.homologyπ_naturality_assoc,
      ShortComplex.π_moduleCatCyclesIso_hom]
  have h1 : (cycleToCategoricalHomology K f n : _ ⟶ (C.sc n).homology) ≫
      (ShortComplex.homologyMapIso scIso).hom ≫
      (C.sc' prev n next).moduleCatHomologyIso.hom =
      (cycleToCategoricalCycles K f n : _ ⟶ (C.sc n).cycles) ≫
        ShortComplex.cyclesMap scIso.hom ≫ (C.sc' prev n next).moduleCatCyclesIso.hom ≫
        (C.sc' prev n next).moduleCatLeftHomologyData.π := by
    dsimp only [cycleToCategoricalHomology]
    rw [Category.assoc]
    exact congrArg (fun m ↦ (cycleToCategoricalCycles K f n : _ ⟶ (C.sc n).cycles) ≫ m) h1_step
  let yKer : (C.sc' prev n next).g.hom.ker :=
    ((cycleToCategoricalCycles K f n : _ ⟶ (C.sc n).cycles) ≫
      ShortComplex.cyclesMap scIso.hom ≫ (C.sc' prev n next).moduleCatCyclesIso.hom).hom x
  have hmem : yKer = fK.symm x := by
    apply fK.injective
    rw [fK.apply_symm_apply]
    apply Subtype.ext
    rw [hfK]
    have hi_step : ShortComplex.cyclesMap scIso.hom ≫
        (C.sc' prev n next).moduleCatCyclesIso.hom ≫
        (C.sc' prev n next).moduleCatLeftHomologyData.i = (C.sc n).iCycles := by
      rw [ShortComplex.moduleCatCyclesIso_hom_i, ShortComplex.cyclesMap_i]
      dsimp only [scIso, HomologicalComplex.sc, HomologicalComplex.shortComplexFunctor,
        HomologicalComplex.shortComplexFunctor']
      simp
    have hi_aux : (cycleToCategoricalCycles K f n : _ ⟶ (C.sc n).cycles) ≫
        ShortComplex.cyclesMap scIso.hom ≫ (C.sc' prev n next).moduleCatCyclesIso.hom ≫
        (C.sc' prev n next).moduleCatLeftHomologyData.i =
        ModuleCat.ofHom (LinearMap.ker (weightedOutBoundary K f n)).subtype ≫
          eqToHom (weightedChainComplex_X K f n).symm :=
      (congrArg (fun m ↦ (cycleToCategoricalCycles K f n : _ ⟶ (C.sc n).cycles) ≫ m)
        hi_step).trans (cycleToCategoricalCycles_iCycles K f n)
    have hsub : yKer.1 = (eqToIso (weightedChainComplex_X K f n)).symm.toLinearEquiv x.1 :=
      congrArg (fun (m : ModuleCat.of ℝ (LinearMap.ker (weightedOutBoundary K f n)) ⟶
        (C.sc' prev n next).X₂) ↦ m.hom x) hi_aux
    rw [hsub]
    exact (eqToIso (weightedChainComplex_X K f n)).toLinearEquiv.apply_symm_apply x.1
  change (Submodule.Quotient.equiv _ _ fK hmap)
    ((ShortComplex.homologyMapIso scIso ≪≫
      (C.sc' prev n next).moduleCatHomologyIso).toLinearEquiv
      ((cycleToCategoricalHomology K f n).hom x)) =
    Submodule.Quotient.mk x
  have hcomp : (ShortComplex.homologyMapIso scIso ≪≫
      (C.sc' prev n next).moduleCatHomologyIso).toLinearEquiv
      ((cycleToCategoricalHomology K f n).hom x) =
      (C.sc' prev n next).moduleCatLeftHomologyData.π.hom (fK.symm x) := by
    rw [← hmem]
    exact congrArg (fun m ↦ ModuleCat.Hom.hom m x) h1
  rw [hcomp]
  change (Submodule.Quotient.equiv _ _ fK hmap) (Submodule.Quotient.mk (fK.symm x)) = _
  simp

private theorem d_apply_eq_weightedBoundary' (K : PreAbstractSimplicialComplex V) (f : V → ℝ)
    (n : ℕ) (w : (weightedChainComplex K f).X (n + 1)) :
    (eqToIso (weightedChainComplex_X K f n)).toLinearEquiv
      (((weightedChainComplex K f).d (n + 1) n).hom w) =
    weightedBoundary K f n
      ((eqToIso (weightedChainComplex_X K f (n + 1))).toLinearEquiv w) := by
  have hd : (weightedChainComplex K f).d (n + 1) n ≫ eqToHom (weightedChainComplex_X K f n) =
      eqToHom (weightedChainComplex_X K f (n + 1)) ≫
        ModuleCat.ofHom (weightedBoundary K f n) := by
    simp [weightedChainComplex_d]
  exact congr(($hd).hom w)

private noncomputable def cyclesKerEquivZero (K : PreAbstractSimplicialComplex V) (f : V → ℝ) :
    ((weightedChainComplex K f).sc' 1 0 0).g.hom.ker ≃ₗ[ℝ]
      LinearMap.ker (weightedOutBoundary K f 0) :=
  let C := weightedChainComplex K f
  let eX0 := (eqToIso (weightedChainComplex_X K f 0)).toLinearEquiv
  { toFun := fun x ↦ ⟨eX0 x.1, by simp⟩
    invFun := fun y ↦ ⟨eX0.symm y.1, LinearMap.mem_ker.mpr (by
      have hd0 : C.d 0 0 = 0 := C.shape 0 0 (by simp)
      change (C.d 0 0).hom (eX0.symm y.1) = 0
      rw [hd0]; rfl)⟩
    left_inv := fun x ↦ Subtype.ext (eX0.symm_apply_apply x.1)
    right_inv := fun y ↦ Subtype.ext (eX0.apply_symm_apply y.1)
    map_add' := fun _ _ ↦ Subtype.ext (map_add eX0 _ _)
    map_smul' := fun _ _ ↦ Subtype.ext (map_smul eX0 _ _) }

private theorem map_boundaries_zero (K : PreAbstractSimplicialComplex V) (f : V → ℝ) :
    (LinearMap.range ((weightedChainComplex K f).sc' 1 0 0).moduleCatToCycles).map
        (cyclesKerEquivZero K f).toLinearMap =
      weightedBoundariesInCycles K f 0 := by
  let C := weightedChainComplex K f
  let eX0 := (eqToIso (weightedChainComplex_X K f 0)).toLinearEquiv
  let eX1 := (eqToIso (weightedChainComplex_X K f 1)).toLinearEquiv
  ext ⟨y, hy⟩
  simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
    Submodule.coe_subtype, cyclesKerEquivZero, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
    refine ⟨eX1 w, ?_⟩
    have hw' : (C.d 1 0).hom w = x := congrArg Subtype.val hw
    have hy' : eX0 x = y := congrArg Subtype.val hxy
    rw [← d_apply_eq_weightedBoundary' K f 0 w, hw', hy']
  · rintro ⟨u, hu⟩
    refine ⟨⟨eX0.symm y, LinearMap.mem_ker.mpr (by
      have hd0 : C.d 0 0 = 0 := C.shape 0 0 (by simp)
      change (C.d 0 0).hom (eX0.symm y) = 0
      rw [hd0]; rfl)⟩, ⟨eX1.symm u, Subtype.ext ?_⟩, Subtype.ext (eX0.apply_symm_apply y)⟩
    apply eX0.injective
    change eX0 ((C.d 1 0).hom (eX1.symm u)) = eX0 (eX0.symm y)
    rw [d_apply_eq_weightedBoundary' K f 0 (eX1.symm u), eX1.apply_symm_apply,
      eX0.apply_symm_apply, hu]

private noncomputable def cyclesKerEquivSucc (K : PreAbstractSimplicialComplex V) (f : V → ℝ)
    (n : ℕ) :
    ((weightedChainComplex K f).sc' (n + 2) (n + 1) n).g.hom.ker ≃ₗ[ℝ]
      LinearMap.ker (weightedOutBoundary K f (n + 1)) :=
  let C := weightedChainComplex K f
  let eX0 := (eqToIso (weightedChainComplex_X K f n)).toLinearEquiv
  let eX1 := (eqToIso (weightedChainComplex_X K f (n + 1))).toLinearEquiv
  { toFun := fun x ↦ ⟨eX1 x.1, mem_ker_weightedOutBoundary_succ.mpr (by
      dsimp only [eX1]
      rw [← d_apply_eq_weightedBoundary' K f n x.1]
      have hx : (C.d (n + 1) n).hom x.1 = 0 := LinearMap.mem_ker.mp x.2
      rw [hx, map_zero])⟩
    invFun := fun y ↦ ⟨eX1.symm y.1, LinearMap.mem_ker.mpr (by
      apply eX0.injective
      change eX0 ((C.d (n + 1) n).hom (eX1.symm y.1)) = eX0 0
      rw [d_apply_eq_weightedBoundary' K f n (eX1.symm y.1), eX1.apply_symm_apply, map_zero]
      exact mem_ker_weightedOutBoundary_succ.mp y.2)⟩
    left_inv := fun x ↦ Subtype.ext (eX1.symm_apply_apply x.1)
    right_inv := fun y ↦ Subtype.ext (eX1.apply_symm_apply y.1)
    map_add' := fun _ _ ↦ Subtype.ext (map_add eX1 _ _)
    map_smul' := fun _ _ ↦ Subtype.ext (map_smul eX1 _ _) }

private theorem map_boundaries_succ (K : PreAbstractSimplicialComplex V) (f : V → ℝ) (n : ℕ) :
    (LinearMap.range
        ((weightedChainComplex K f).sc' (n + 2) (n + 1) n).moduleCatToCycles).map
        (cyclesKerEquivSucc K f n).toLinearMap =
      weightedBoundariesInCycles K f (n + 1) := by
  let C := weightedChainComplex K f
  let eX0 := (eqToIso (weightedChainComplex_X K f n)).toLinearEquiv
  let eX1 := (eqToIso (weightedChainComplex_X K f (n + 1))).toLinearEquiv
  let eX2 := (eqToIso (weightedChainComplex_X K f (n + 2))).toLinearEquiv
  ext ⟨y, hy⟩
  simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
    Submodule.coe_subtype, cyclesKerEquivSucc, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
    refine ⟨eX2 w, ?_⟩
    have hw' : (C.d (n + 2) (n + 1)).hom w = x := congrArg Subtype.val hw
    have hy' : eX1 x = y := congrArg Subtype.val hxy
    rw [← d_apply_eq_weightedBoundary' K f (n + 1) w, hw', hy']
  · rintro ⟨u, hu⟩
    refine ⟨⟨eX1.symm y, LinearMap.mem_ker.mpr (by
      apply eX0.injective
      change eX0 ((C.d (n + 1) n).hom (eX1.symm y)) = eX0 0
      rw [d_apply_eq_weightedBoundary' K f n (eX1.symm y), eX1.apply_symm_apply, map_zero]
      exact mem_ker_weightedOutBoundary_succ.mp hy)⟩,
      ⟨eX2.symm u, Subtype.ext ?_⟩, Subtype.ext (eX1.apply_symm_apply y)⟩
    apply eX1.injective
    change eX1 ((C.d (n + 2) (n + 1)).hom (eX2.symm u)) = eX1 (eX1.symm y)
    rw [d_apply_eq_weightedBoundary' K f (n + 1) (eX2.symm u), eX2.apply_symm_apply,
      eX1.apply_symm_apply, hu]

/-- Canonical `ℝ`-linear equivalence between categorical homology
`(weightedChainComplex K f).homology n` and concrete `WeightedHomology K f n`, equipped with
an explicit cycle characterization. -/
def categoricalWeightedHomologyEquiv (K : PreAbstractSimplicialComplex V) (f : V → ℝ) :
    (n : ℕ) → ((weightedChainComplex K f).homology n : Type u) ≃ₗ[ℝ] WeightedHomology K f n
  | 0 =>
    categoricalHomologyAuxEquiv K f 0 1 0 (by simp) (by simp)
      (cyclesKerEquivZero K f) (map_boundaries_zero K f)
  | n + 1 =>
    categoricalHomologyAuxEquiv K f (n + 1) (n + 2) n (by simp) (by simp)
      (cyclesKerEquivSucc K f n) (map_boundaries_succ K f n)

private theorem categoricalWeightedHomologyEquiv_cycle (K : PreAbstractSimplicialComplex V)
    (f : V → ℝ) :
    (n : ℕ) → (x : LinearMap.ker (weightedOutBoundary K f n)) →
      categoricalWeightedHomologyEquiv K f n ((cycleToCategoricalHomology K f n).hom x) =
        Submodule.Quotient.mk x
  | 0, x =>
    categoricalHomologyAuxEquiv_cycle K f 0 1 0 (by simp) (by simp)
      (cyclesKerEquivZero K f) (fun _ ↦ rfl) (map_boundaries_zero K f) x
  | n + 1, x =>
    categoricalHomologyAuxEquiv_cycle K f (n + 1) (n + 2) n (by simp) (by simp)
      (cyclesKerEquivSucc K f n) (fun _ ↦ rfl) (map_boundaries_succ K f n) x

/-- Agreement of the concrete homology isomorphism `weightScaleHomologyEquiv` with the
categorical homology isomorphism `HomologicalComplex.homologyMapIso` along
`weightScaleChainComplexIso`. -/
theorem weightScaleHomologyEquiv_eq_homologyMapIso (K : PreAbstractSimplicialComplex V)
    (f h : V → ℝ) (hh : ∀ v : V, h v ≠ 0) (n : ℕ)
    (z : ((weightedChainComplex K f).homology n : Type u)) :
    categoricalWeightedHomologyEquiv K (f * h) n
      ((HomologicalComplex.homologyMapIso (weightScaleChainComplexIso K f h hh) n).hom.hom z) =
      weightScaleHomologyEquiv K f h hh n (categoricalWeightedHomologyEquiv K f n z) := by
  obtain ⟨q, rfl⟩ := (categoricalWeightedHomologyEquiv K f n).symm.surjective z
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hsymm : (categoricalWeightedHomologyEquiv K f n).symm (Submodule.Quotient.mk x) =
      (cycleToCategoricalHomology K f n).hom x := by
    apply (categoricalWeightedHomologyEquiv K f n).injective
    rw [LinearEquiv.apply_symm_apply, categoricalWeightedHomologyEquiv_cycle]
  rw [hsymm]
  have hcomm : cycleToCategoricalHomology K f n ≫
      (HomologicalComplex.homologyMapIso (weightScaleChainComplexIso K f h hh) n).hom =
      ModuleCat.ofHom (weightScaleCyclesEquiv K f h hh n).toLinearMap ≫
        cycleToCategoricalHomology K (f * h) n := by
    dsimp [cycleToCategoricalHomology]
    rw [HomologicalComplex.homologyMapIso_hom, Category.assoc,
      HomologicalComplex.homologyπ_naturality,
      ← Category.assoc, cycleToCategoricalCycles_comp_cyclesMap, Category.assoc]
  have happly := congrArg (fun m ↦ ModuleCat.Hom.hom m x) hcomm
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    LinearEquiv.coe_coe] at happly
  rw [happly, categoricalWeightedHomologyEquiv_cycle,
    categoricalWeightedHomologyEquiv_cycle, weightScaleHomologyEquiv_mk]

end HomologyScaling

/-! ### 4. Ratio invariance and isometric homology on `K_g^×` (``) -/

section RatioAndSubcomplexHomology

variable {V : Type u}

private def invOrOne (f : V → ℝ) (v : V) : ℝ :=
  by classical exact if f v = 0 then 1 else (f v)⁻¹

private theorem invOrOne_ne_zero (f : V → ℝ) (v : V) : invOrOne f v ≠ 0 := by
  classical
  dsimp [invOrOne]
  split_ifs with hv
  · exact one_ne_zero
  · exact inv_ne_zero hv

private theorem mul_invOrOne (f : V → ℝ) : f * invOrOne f = weightIndicator f := by
  classical
  ext v
  rw [Pi.mul_apply, weightIndicator_apply]
  dsimp [invOrOne]
  split_ifs with hv
  · simp [hv]
  · simp [hv]

variable [LinearOrder V]

/-- If `f₁` and `f₂` agree on every vertex of every simplex of `K`, their `m`-th weighted
boundary operators coincide. -/
theorem weightedBoundary_eq_of_eqOn (K : PreAbstractSimplicialComplex V) {f₁ f₂ : V → ℝ}
    (hf : ∀ σ ∈ K, ∀ v ∈ σ, f₁ v = f₂ v) (m : ℕ) :
    weightedBoundary K f₁ m = weightedBoundary K f₂ m := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply, weightedBoundary_single,
    one_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hf c.1.1 c.1.2 (c.vertexEmbedding i) (c.vertexEmbedding_mem i)]

/-- If `f₁` and `f₂` agree on every vertex of every simplex of `K`, their `n`-th outgoing
weighted boundary operators coincide. -/
theorem weightedOutBoundary_eq_of_eqOn (K : PreAbstractSimplicialComplex V) {f₁ f₂ : V → ℝ}
    (hf : ∀ σ ∈ K, ∀ v ∈ σ, f₁ v = f₂ v) :
    (n : ℕ) → weightedOutBoundary K f₁ n = weightedOutBoundary K f₂ n
  | 0 => by simp
  | m + 1 => by
    rw [weightedOutBoundary_succ, weightedOutBoundary_succ]
    exact weightedBoundary_eq_of_eqOn K hf m

private noncomputable def kerEquivOfEqOn (K : PreAbstractSimplicialComplex V) {f₁ f₂ : V → ℝ}
    (hf : ∀ σ ∈ K, ∀ v ∈ σ, f₁ v = f₂ v) (n : ℕ) :
    LinearMap.ker (weightedOutBoundary K f₁ n) ≃ₗ[ℝ]
      LinearMap.ker (weightedOutBoundary K f₂ n) :=
  have hout := weightedOutBoundary_eq_of_eqOn K hf n
  { toFun := fun x ↦ ⟨x.1, hout ▸ x.2⟩
    invFun := fun y ↦ ⟨y.1, hout.symm ▸ y.2⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ Subtype.ext rfl
    map_add' := fun _ _ ↦ Subtype.ext rfl
    map_smul' := fun _ _ ↦ Subtype.ext rfl }

private theorem map_weightedBoundariesInCycles_eqOn (K : PreAbstractSimplicialComplex V)
    {f₁ f₂ : V → ℝ} (hf : ∀ σ ∈ K, ∀ v ∈ σ, f₁ v = f₂ v) (n : ℕ) :
    (weightedBoundariesInCycles K f₁ n).map (kerEquivOfEqOn K hf n).toLinearMap =
      weightedBoundariesInCycles K f₂ n := by
  have hbdy := weightedBoundary_eq_of_eqOn K hf n
  ext ⟨y, hy⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
    LinearMap.mem_range, kerEquivOfEqOn, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨⟨x, _⟩, ⟨b, hb⟩, hxy⟩
    refine ⟨b, ?_⟩
    have hbx : weightedBoundary K f₁ n b = y := hb.trans (congrArg Subtype.val hxy)
    rw [← hbdy, hbx]
  · rintro ⟨b, hb⟩
    have hx : weightedBoundary K f₁ n b ∈ LinearMap.ker (weightedOutBoundary K f₁ n) :=
      range_weightedBoundary_le_ker_weightedOutBoundary K f₁ n ⟨b, rfl⟩
    refine ⟨⟨weightedBoundary K f₁ n b, hx⟩, ⟨b, rfl⟩, Subtype.ext ?_⟩
    change weightedBoundary K f₁ n b = y
    rw [hbdy, hb]

/-- Canonical linear equivalence `WeightedHomology K f₁ n ≃ₗ[ℝ] WeightedHomology K f₂ n` when
`f₁` and `f₂` agree on all vertices of simplices of `K`, avoiding dependent casts. -/
def weightedHomologyEquivOfEqOn (K : PreAbstractSimplicialComplex V) {f₁ f₂ : V → ℝ}
    (hf : ∀ σ ∈ K, ∀ v ∈ σ, f₁ v = f₂ v) (n : ℕ) :
    WeightedHomology K f₁ n ≃ₗ[ℝ] WeightedHomology K f₂ n :=
  Submodule.Quotient.equiv (weightedBoundariesInCycles K f₁ n)
    (weightedBoundariesInCycles K f₂ n) (kerEquivOfEqOn K hf n)
    (map_weightedBoundariesInCycles_eqOn K hf n)

@[simp]
theorem weightedHomologyEquivOfEqOn_mk (K : PreAbstractSimplicialComplex V) {f₁ f₂ : V → ℝ}
    (hf : ∀ σ ∈ K, ∀ v ∈ σ, f₁ v = f₂ v) (n : ℕ)
    (x : LinearMap.ker (weightedOutBoundary K f₁ n)) :
    weightedHomologyEquivOfEqOn K hf n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x.1, weightedOutBoundary_eq_of_eqOn K hf n ▸ x.2⟩ := by
  rfl

/-- `weightedHomologyEquivOfEqOn` preserves `weightedHomologyForm` whenever `g₁` and `g₂` agree on
all vertices of simplices of `K`. -/
theorem weightedHomologyForm_weightedHomologyEquivOfEqOn [Finite V]
    (K : PreAbstractSimplicialComplex V) {f₁ f₂ g₁ g₂ : V → ℝ}
    (hf : ∀ σ ∈ K, ∀ v ∈ σ, f₁ v = f₂ v) (hg : ∀ σ ∈ K, ∀ v ∈ σ, g₁ v = g₂ v) (n : ℕ)
    (x y : WeightedHomology K f₁ n) :
    weightedHomologyForm K f₂ g₂ n
      (weightedHomologyEquivOfEqOn K hf n x) (weightedHomologyEquivOfEqOn K hf n y) =
      weightedHomologyForm K f₁ g₁ n x y := by
  have hform : weightedChainForm K g₂ n = weightedChainForm K g₁ n := by
    refine LinearMap.ext₂ fun a b ↦ ?_
    classical
    rw [weightedChainForm_sum_support, weightedChainForm_sum_support]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [simplexWeight_congr fun v hv ↦ (hg σ.1.1 σ.1.2 v hv).symm]
  rw [weightedHomologyForm_def, weightedHomologyForm_def]
  exact quotientSubspaceForm_equiv _ _ (kerEquivOfEqOn K hf n)
    (fun a b ↦ by
      change weightedChainForm K g₂ n a.1 b.1 = weightedChainForm K g₁ n a.1 b.1
      rw [hform])
    _ _ (map_weightedBoundariesInCycles_eqOn K hf n) x y

private noncomputable def subcomplexKerEquivOfEq {K₁ K₂ : PreAbstractSimplicialComplex V}
    (hK : K₁ = K₂) (f : V → ℝ) (n : ℕ) :
    LinearMap.ker (weightedOutBoundary K₁ f n) ≃ₗ[ℝ]
      LinearMap.ker (weightedOutBoundary K₂ f n) where
  toFun x := ⟨subcomplexChainEquivOfEq hK n x.1, by
    cases n with
    | zero => simp
    | succ m =>
      refine mem_ker_weightedOutBoundary_succ.mpr ?_
      have hx : weightedBoundary K₁ f m x.1 = 0 := mem_ker_weightedOutBoundary_succ.mp x.2
      have h := LinearMap.congr_fun (subcomplexChainMap_comp_weightedBoundary hK.le f m) x.1
      simp only [LinearMap.coe_comp, Function.comp_apply, hx, map_zero] at h
      exact h.symm⟩
  invFun y := ⟨(subcomplexChainEquivOfEq hK n).symm y.1, by
    cases n with
    | zero => simp
    | succ m =>
      refine mem_ker_weightedOutBoundary_succ.mpr ?_
      have hy : weightedBoundary K₂ f m y.1 = 0 := mem_ker_weightedOutBoundary_succ.mp y.2
      have h := LinearMap.congr_fun
        (subcomplexChainMap_comp_weightedBoundary hK.symm.le f m) y.1
      simp only [LinearMap.coe_comp, Function.comp_apply, hy, map_zero] at h
      exact h.symm⟩
  left_inv x := Subtype.ext ((subcomplexChainEquivOfEq hK n).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((subcomplexChainEquivOfEq hK n).apply_symm_apply y.1)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private theorem map_weightedBoundariesInCycles_subcomplexOfEq
    {K₁ K₂ : PreAbstractSimplicialComplex V} (hK : K₁ = K₂) (f : V → ℝ) (n : ℕ) :
    (weightedBoundariesInCycles K₁ f n).map (subcomplexKerEquivOfEq hK f n).toLinearMap =
      weightedBoundariesInCycles K₂ f n := by
  ext ⟨y, hy⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
    LinearMap.mem_range, subcomplexKerEquivOfEq, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨⟨x, _⟩, ⟨b, hb⟩, hxy⟩
    refine ⟨subcomplexChainEquivOfEq hK (n + 1) b, ?_⟩
    have h := LinearMap.congr_fun (subcomplexChainMap_comp_weightedBoundary hK.le f n) b
    simp only [LinearMap.coe_comp, Function.comp_apply, hb] at h
    change weightedBoundary K₂ f n (subcomplexChainMap hK.le (n + 1) b) = y
    rw [← h]
    exact congrArg Subtype.val hxy
  · rintro ⟨b', hb'⟩
    let b := (subcomplexChainEquivOfEq hK (n + 1)).symm b'
    have hx : weightedBoundary K₁ f n b ∈ LinearMap.ker (weightedOutBoundary K₁ f n) :=
      range_weightedBoundary_le_ker_weightedOutBoundary K₁ f n ⟨b, rfl⟩
    refine ⟨⟨weightedBoundary K₁ f n b, hx⟩, ⟨b, rfl⟩, Subtype.ext ?_⟩
    have h := LinearMap.congr_fun (subcomplexChainMap_comp_weightedBoundary hK.le f n) b
    simp only [LinearMap.coe_comp, Function.comp_apply] at h
    change subcomplexChainMap hK.le n (weightedBoundary K₁ f n b) = y
    rw [h]
    change weightedBoundary K₂ f n ((subcomplexChainEquivOfEq hK (n + 1)) b) = y
    rw [LinearEquiv.apply_symm_apply, hb']

/-- Canonical linear equivalence `WeightedHomology K₁ f n ≃ₗ[ℝ] WeightedHomology K₂ f n` induced
by an equality `K₁ = K₂` of simplicial complexes. -/
def subcomplexHomologyEquivOfEq {K₁ K₂ : PreAbstractSimplicialComplex V} (hK : K₁ = K₂)
    (f : V → ℝ) (n : ℕ) : WeightedHomology K₁ f n ≃ₗ[ℝ] WeightedHomology K₂ f n :=
  Submodule.Quotient.equiv (weightedBoundariesInCycles K₁ f n)
    (weightedBoundariesInCycles K₂ f n) (subcomplexKerEquivOfEq hK f n)
    (map_weightedBoundariesInCycles_subcomplexOfEq hK f n)

/-- `subcomplexHomologyEquivOfEq` preserves `weightedHomologyForm`. -/
theorem weightedHomologyForm_subcomplexHomologyEquivOfEq [Finite V]
    {K₁ K₂ : PreAbstractSimplicialComplex V} (hK : K₁ = K₂) (f g : V → ℝ) (n : ℕ)
    (x y : WeightedHomology K₁ f n) :
    weightedHomologyForm K₂ f g n
      (subcomplexHomologyEquivOfEq hK f n x) (subcomplexHomologyEquivOfEq hK f n y) =
      weightedHomologyForm K₁ f g n x y := by
  rw [weightedHomologyForm_def, weightedHomologyForm_def]
  exact quotientSubspaceForm_equiv _ _ (subcomplexKerEquivOfEq hK f n)
    (fun a b ↦ by
      change weightedChainForm K₂ g n (subcomplexChainMap hK.le n a.1)
          (subcomplexChainMap hK.le n b.1) = weightedChainForm K₁ g n a.1 b.1
      exact weightedChainForm_subcomplexChainMap hK.le g n a.1 b.1)
    _ _ (map_weightedBoundariesInCycles_subcomplexOfEq hK f n) x y

/-- When `g` is nowhere vanishing on `V`, `H_n(K, f, g; ℝ)` is canonically isomorphic to
`H_n(K, f / g, 1; ℝ)` preserving the induced quadratic forms (Section 3 Remark). -/
def weightedHomologyRatioEquiv (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (hg : ∀ v : V, g v ≠ 0) (n : ℕ) :
    WeightedHomology K f n ≃ₗ[ℝ] WeightedHomology K (f / g) n :=
  let hh : ∀ v : V, g⁻¹ v ≠ 0 := fun v ↦ inv_ne_zero (hg v)
  have hdiv : ∀ σ ∈ K, ∀ v ∈ σ, (f * g⁻¹) v = (f / g) v :=
    fun _ _ v _ ↦ (div_eq_mul_inv (f v) (g v)).symm
  (weightScaleHomologyEquiv K f g⁻¹ hh n).trans (weightedHomologyEquivOfEqOn K hdiv n)

/-- `weightedHomologyRatioEquiv` preserves `weightedHomologyForm K f g n` into
`weightedHomologyForm K (f / g) 1 n`. -/
theorem weightedHomologyForm_weightedHomologyRatioEquiv [Finite V]
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (hg : ∀ v : V, g v ≠ 0) (n : ℕ)
    (x y : WeightedHomology K f n) :
    weightedHomologyForm K (f / g) 1 n
      (weightedHomologyRatioEquiv K f g hg n x) (weightedHomologyRatioEquiv K f g hg n y) =
      weightedHomologyForm K f g n x y := by
  have hone : ∀ σ ∈ K, ∀ v ∈ σ, (g * g⁻¹) v = (1 : V → ℝ) v :=
    fun _ _ v _ ↦ mul_inv_cancel₀ (hg v)
  dsimp [weightedHomologyRatioEquiv]
  rw [weightedHomologyForm_weightedHomologyEquivOfEqOn K _ hone n,
    weightedHomologyForm_weightScaleHomologyEquiv]

/-- Linear isometry equivalence between the Euclidean spaces `(H_n(K, f, g; ℝ), ⟨·, ·⟩_g)` and
`(H_n(K, f / g, 1; ℝ), ⟨·, ·⟩_1)` when `V` is finite and `g` is nowhere vanishing. -/
def weightedHomologyRatioIsometry [Finite V] (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (hg : ∀ v : V, g v ≠ 0) (n : ℕ) :
    WithFormInner (weightedHomologyForm K f g n)
        (isPosDef_weightedHomologyForm_of_forall_ne_zero K f g n
          fun σ ↦ simplexWeight_ne_zero_of_forall_ne_zero hg σ.1.1) ≃ₗᵢ[ℝ]
      WithFormInner (weightedHomologyForm K (f / g) 1 n)
        (isPosDef_weightedHomologyForm_of_forall_ne_zero K (f / g) 1 n
          fun σ ↦ by simp) :=
  WithFormInner.linearIsometryEquivOfFormEq _ _ (weightedHomologyRatioEquiv K f g hg n)
    (weightedHomologyForm_weightedHomologyRatioEquiv K f g hg n)

/-- When `g₁, g₂` are nowhere vanishing on `V` and `f₁ / g₁ = f₂ / g₂`, there is a canonical
form-preserving linear isomorphism `H_n(K, f₁, g₁; ℝ) ≃ₗ[ℝ] H_n(K, f₂, g₂; ℝ)`
(Section 3 Remark). -/
def weightedHomologyEquivOfRatioEq (K : PreAbstractSimplicialComplex V) {f₁ g₁ f₂ g₂ : V → ℝ}
    (hg₁ : ∀ v : V, g₁ v ≠ 0) (hg₂ : ∀ v : V, g₂ v ≠ 0) (hratio : f₁ / g₁ = f₂ / g₂) (n : ℕ) :
    WeightedHomology K f₁ n ≃ₗ[ℝ] WeightedHomology K f₂ n :=
  let h : V → ℝ := g₂ / g₁
  let hh : ∀ v : V, h v ≠ 0 := fun v ↦ div_ne_zero (hg₂ v) (hg₁ v)
  have hf : ∀ σ ∈ K, ∀ v ∈ σ, (f₁ * h) v = f₂ v := by
    intro _ _ v _
    have hrv := congrFun hratio v
    simp only [Pi.div_apply] at hrv
    calc
      (f₁ * h) v = (f₁ v / g₁ v) * g₂ v := by
        simp only [h, Pi.mul_apply, Pi.div_apply]
        field_simp [hg₁ v]
      _ = (f₂ v / g₂ v) * g₂ v := by rw [hrv]
      _ = f₂ v := div_mul_cancel₀ (f₂ v) (hg₂ v)
  (weightScaleHomologyEquiv K f₁ h hh n).trans (weightedHomologyEquivOfEqOn K hf n)

/-- `weightedHomologyEquivOfRatioEq` preserves `weightedHomologyForm`. -/
theorem weightedHomologyForm_weightedHomologyEquivOfRatioEq [Finite V]
    (K : PreAbstractSimplicialComplex V) {f₁ g₁ f₂ g₂ : V → ℝ}
    (hg₁ : ∀ v : V, g₁ v ≠ 0) (hg₂ : ∀ v : V, g₂ v ≠ 0) (hratio : f₁ / g₁ = f₂ / g₂) (n : ℕ)
    (x y : WeightedHomology K f₁ n) :
    weightedHomologyForm K f₂ g₂ n
      (weightedHomologyEquivOfRatioEq K hg₁ hg₂ hratio n x)
      (weightedHomologyEquivOfRatioEq K hg₁ hg₂ hratio n y) =
      weightedHomologyForm K f₁ g₁ n x y := by
  have hg : ∀ σ ∈ K, ∀ v ∈ σ, (g₁ * (g₂ / g₁)) v = g₂ v := by
    intro _ _ v _
    simp only [Pi.mul_apply, Pi.div_apply]
    exact mul_div_cancel₀ (g₂ v) (hg₁ v)
  dsimp [weightedHomologyEquivOfRatioEq]
  rw [weightedHomologyForm_weightedHomologyEquivOfEqOn K _ hg n,
    weightedHomologyForm_weightScaleHomologyEquiv]

/-- Linear isometry equivalence between `(H_n(K, f₁, g₁; ℝ), ⟨·, ·⟩_{g₁})` and
`(H_n(K, f₂, g₂; ℝ), ⟨·, ·⟩_{g₂})` when `V` is finite, `g₁, g₂` are nowhere vanishing, and
`f₁ / g₁ = f₂ / g₂` (Section 3 Remark). -/
def weightedHomologyIsometryOfRatioEq [Finite V] (K : PreAbstractSimplicialComplex V)
    {f₁ g₁ f₂ g₂ : V → ℝ} (hg₁ : ∀ v : V, g₁ v ≠ 0) (hg₂ : ∀ v : V, g₂ v ≠ 0)
    (hratio : f₁ / g₁ = f₂ / g₂) (n : ℕ) :
    WithFormInner (weightedHomologyForm K f₁ g₁ n)
        (isPosDef_weightedHomologyForm_of_forall_ne_zero K f₁ g₁ n
          fun σ ↦ simplexWeight_ne_zero_of_forall_ne_zero hg₁ σ.1.1) ≃ₗᵢ[ℝ]
      WithFormInner (weightedHomologyForm K f₂ g₂ n)
        (isPosDef_weightedHomologyForm_of_forall_ne_zero K f₂ g₂ n
          fun σ ↦ simplexWeight_ne_zero_of_forall_ne_zero hg₂ σ.1.1) :=
  WithFormInner.linearIsometryEquivOfFormEq _ _
    (weightedHomologyEquivOfRatioEq K hg₁ hg₂ hratio n)
    (weightedHomologyForm_weightedHomologyEquivOfRatioEq K hg₁ hg₂ hratio n)

/-- Strict positive-definiteness of `weightedHomologyForm` on `K_g^×` with respect to
`(f * h, g * h)` when `h` is nowhere vanishing. -/
theorem isPosDef_weightedHomologyForm_nonvanishingSubcomplex_mul [Finite V]
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) {h : V → ℝ} (hh : ∀ v : V, h v ≠ 0)
    (n : ℕ) :
    (weightedHomologyForm (nonvanishingSubcomplex K g) (f * h) (g * h) n).IsPosDef := by
  refine isPosDef_weightedHomologyForm_of_forall_ne_zero _ (f * h) (g * h) n fun σ ↦ ?_
  rw [simplexWeight_mul]
  exact mul_ne_zero (mem_nonvanishingSubcomplex_iff.mp σ.1.2).2
    (simplexWeight_ne_zero_of_forall_ne_zero hh σ.1.1)

/-- Linear isometry equivalence `WeightedHomologyInnerSpace K f g n ≃ₗᵢ[ℝ]
WeightedHomologyInnerSpace K (f * h) (g * h) n` (``, first assertion). -/
def weightScaleSubcomplexHomologyIsometry [Finite V] (K : PreAbstractSimplicialComplex V)
    (f g h : V → ℝ) (hh : ∀ v : V, h v ≠ 0) (n : ℕ) :
    WeightedHomologyInnerSpace K f g n ≃ₗᵢ[ℝ] WeightedHomologyInnerSpace K (f * h) (g * h) n :=
  WithFormInner.linearIsometryEquivOfFormEq
    (isPosDef_weightedHomologyForm_nonvanishingSubcomplex K f g n)
    (isPosDef_weightedHomologyForm_nonvanishingSubcomplex K (f * h) (g * h) n)
    ((weightScaleHomologyEquiv (nonvanishingSubcomplex K g) f h hh n).trans
      (subcomplexHomologyEquivOfEq (nonvanishingSubcomplex_mul_of_nonvanishing K g hh).symm
        (f * h) n))
    (fun a b ↦ by
      simp only [LinearEquiv.trans_apply]
      rw [weightedHomologyForm_subcomplexHomologyEquivOfEq,
        weightedHomologyForm_weightScaleHomologyEquiv])

/-- First specialization of `` (`g = f` and `h = 1 / f` on `K_f^×`): linear
isometry equivalence `WeightedHomologyInnerSpace K f f n ≃ₗᵢ[ℝ]
WeightedHomologyInnerSpace K (weightIndicator f) (weightIndicator f) n`. -/
def weightedHomologySelfWeightIsoIndicator [Finite V] (K : PreAbstractSimplicialComplex V)
    (f : V → ℝ) (n : ℕ) :
    WeightedHomologyInnerSpace K f f n ≃ₗᵢ[ℝ]
      WeightedHomologyInnerSpace K (weightIndicator f) (weightIndicator f) n :=
  let iso := weightScaleSubcomplexHomologyIsometry K f f (invOrOne f) (invOrOne_ne_zero f) n
  let hsub : nonvanishingSubcomplex K (f * invOrOne f) =
      nonvanishingSubcomplex K (weightIndicator f) := by
    rw [mul_invOrOne]
  let e : WeightedHomology (nonvanishingSubcomplex K (f * invOrOne f)) (f * invOrOne f) n ≃ₗ[ℝ]
      WeightedHomology (nonvanishingSubcomplex K (weightIndicator f)) (weightIndicator f) n :=
    (subcomplexHomologyEquivOfEq hsub (f * invOrOne f) n).trans
      (weightedHomologyEquivOfEqOn (nonvanishingSubcomplex K (weightIndicator f))
        (fun _ _ v _ ↦ congrFun (mul_invOrOne f) v) n)
  let iso2 : WeightedHomologyInnerSpace K (f * invOrOne f) (f * invOrOne f) n ≃ₗᵢ[ℝ]
      WeightedHomologyInnerSpace K (weightIndicator f) (weightIndicator f) n :=
    WithFormInner.linearIsometryEquivOfFormEq
      (isPosDef_weightedHomologyForm_nonvanishingSubcomplex K (f * invOrOne f) (f * invOrOne f) n)
      (isPosDef_weightedHomologyForm_nonvanishingSubcomplex K
        (weightIndicator f) (weightIndicator f) n)
      e
      (fun a b ↦ by
        simp only [e, LinearEquiv.trans_apply]
        rw [weightedHomologyForm_weightedHomologyEquivOfEqOn _ _
          (fun _ _ v _ ↦ congrFun (mul_invOrOne f) v),
          weightedHomologyForm_subcomplexHomologyEquivOfEq])
  iso.trans iso2

/-- Linear isometry equivalence `WeightedHomologyInnerSpace K f f n ≃ₗᵢ[ℝ]
WeightedHomologyInnerSpace K 1 (weightIndicator f) n`, identifying `(f, f)`-weighted homology on
`K_f^×` with unweighted homology on `K_{ε(f)}^×` (``). -/
def weightedHomologySelfWeightIsoUnweighted [Finite V] (K : PreAbstractSimplicialComplex V)
    (f : V → ℝ) (n : ℕ) :
    WeightedHomologyInnerSpace K f f n ≃ₗᵢ[ℝ]
      WeightedHomologyInnerSpace K 1 (weightIndicator f) n :=
  have hagree : ∀ σ ∈ nonvanishingSubcomplex K (weightIndicator f), ∀ v ∈ σ,
      weightIndicator f v = (1 : V → ℝ) v := by
    intro σ hσ v hv
    have hne := (mem_nonvanishingSubcomplex_iff_forall.mp hσ).2 v hv
    rw [weightIndicator_apply] at hne ⊢
    exact supportIndicator_of_ne_zero (supportIndicator_ne_zero_iff.mp hne)
  let iso2 : WeightedHomologyInnerSpace K (weightIndicator f) (weightIndicator f) n ≃ₗᵢ[ℝ]
      WeightedHomologyInnerSpace K 1 (weightIndicator f) n :=
    WithFormInner.linearIsometryEquivOfFormEq
      (isPosDef_weightedHomologyForm_nonvanishingSubcomplex K
        (weightIndicator f) (weightIndicator f) n)
      (isPosDef_weightedHomologyForm_nonvanishingSubcomplex K 1 (weightIndicator f) n)
      (weightedHomologyEquivOfEqOn (nonvanishingSubcomplex K (weightIndicator f)) hagree n)
      (fun a b ↦ weightedHomologyForm_weightedHomologyEquivOfEqOn _ hagree
        (fun _ _ _ _ ↦ rfl) n a b)
  (weightedHomologySelfWeightIsoIndicator K f n).trans iso2

/-- Identification of the `(1, ε(f))`-weighted form on `K_{ε(f)}^×` with the unweighted
`(1, 1)`-form on `K_{ε(f)}^×`. -/
theorem weightedHomologyForm_one_weightIndicator_eq_one_one [Finite V]
    (K : PreAbstractSimplicialComplex V) (f : V → ℝ) (n : ℕ) :
    weightedHomologyForm (nonvanishingSubcomplex K (weightIndicator f)) 1 (weightIndicator f) n =
      weightedHomologyForm (nonvanishingSubcomplex K (weightIndicator f)) 1 1 n := by
  have hchain : weightedChainForm (nonvanishingSubcomplex K (weightIndicator f))
      (weightIndicator f) n =
      weightedChainForm (nonvanishingSubcomplex K (weightIndicator f)) 1 n := by
    refine LinearMap.ext₂ fun a b ↦ ?_
    classical
    rw [weightedChainForm_sum_support, weightedChainForm_sum_support]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hσ : ∀ v ∈ σ.1.1, weightIndicator f v = (1 : V → ℝ) v := by
      intro v hv
      have hne := (mem_nonvanishingSubcomplex_iff_forall.mp σ.1.2).2 v hv
      rw [weightIndicator_apply] at hne ⊢
      exact supportIndicator_of_ne_zero (supportIndicator_ne_zero_iff.mp hne)
    rw [simplexWeight_congr hσ]
  refine LinearMap.ext₂ fun x y ↦ ?_
  let K' := nonvanishingSubcomplex K (weightIndicator f)
  let U := weightedBoundariesInCycles K' 1 n
  have hU : U.map (LinearEquiv.refl ℝ (LinearMap.ker (weightedOutBoundary K' 1 n))).toLinearMap =
      U := Submodule.map_id U
  have hq : ∀ z : WeightedHomology K' 1 n,
      Submodule.Quotient.equiv U U
        (LinearEquiv.refl ℝ (LinearMap.ker (weightedOutBoundary K' 1 n))) hU z = z :=
    fun z ↦ Submodule.Quotient.induction_on _ z fun _ ↦ rfl
  rw [weightedHomologyForm_def, weightedHomologyForm_def]
  have heq := quotientSubspaceForm_equiv
    ((isPosSemidef_weightedChainForm K' (weightIndicator f) n).restrict _)
    ((isPosSemidef_weightedChainForm K' 1 n).restrict _)
    (LinearEquiv.refl ℝ _)
    (fun a b ↦ by
      change weightedChainForm K' 1 n a.1 b.1 =
        weightedChainForm K' (weightIndicator f) n a.1 b.1
      rw [hchain])
    U U hU x y
  rw [hq x, hq y] at heq
  exact heq.symm

/-- Second specialization of `` (`H_n(K_f^×, f, f; ℝ) ≅ H_n(K_{ε(f)}^×; ℝ)` as
Euclidean spaces), targeting `WeightedHomologyInnerSpace (nonvanishingSubcomplex K
(weightIndicator f)) 1 1 n` directly. -/
def weightedHomologySelfWeightIsoUnweightedSubcomplex [Finite V]
    (K : PreAbstractSimplicialComplex V) (f : V → ℝ) (n : ℕ) :
    WeightedHomologyInnerSpace K f f n ≃ₗᵢ[ℝ]
      WeightedHomologyInnerSpace (nonvanishingSubcomplex K (weightIndicator f)) 1 1 n :=
  let K' := nonvanishingSubcomplex K (weightIndicator f)
  have hsub : K' = nonvanishingSubcomplex K' 1 :=
    (nonvanishingSubcomplex_eq_self_of_nonvanishing K' (fun _ ↦ one_ne_zero)).symm
  let iso2 : WeightedHomologyInnerSpace K 1 (weightIndicator f) n ≃ₗᵢ[ℝ]
      WeightedHomologyInnerSpace K' 1 1 n :=
    WithFormInner.linearIsometryEquivOfFormEq
      (isPosDef_weightedHomologyForm_nonvanishingSubcomplex K 1 (weightIndicator f) n)
      (isPosDef_weightedHomologyForm_nonvanishingSubcomplex K' 1 1 n)
      (subcomplexHomologyEquivOfEq hsub 1 n)
      (fun a b ↦ by
        rw [weightedHomologyForm_subcomplexHomologyEquivOfEq,
          weightedHomologyForm_one_weightIndicator_eq_one_one])
  (weightedHomologySelfWeightIsoUnweighted K f n).trans iso2

end RatioAndSubcomplexHomology

end Papers.arxiv_2103_04252
