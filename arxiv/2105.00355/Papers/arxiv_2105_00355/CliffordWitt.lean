module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Faustino, "On fractional
   semidiscrete Dirac operators of L\'evy-Leblond type", arXiv:2105.00355,
   https://arxiv.org/abs/2105.00355, DOI: https://doi.org/10.1002/mana.202100234. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import TauCeti.LinearAlgebra.CliffordAlgebra.Complexification
public import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.ScalarTrace.Positivity

/-!
# Clifford-Witt Algebra and Dagger Hilbert Structure

This module formalizes the complexified Clifford algebra $\mathbb{C} \otimes \mathcal{C}\ell_{p,q}$,
its numbered generators and Witt nilpotent basis for signature $(n + 1, n + 1)$, the four-component
$\mathcal{C}\ell_{1,1} \otimes \mathcal{C}\ell_{n,n}$ ansatz decomposition, and the $\dagger$-norm
Hilbert space structure from Section 2.1 of Nelson Faustino, *On fractional semidiscrete Dirac
operators of Lévy-Leblond type* (`arXiv:2105.00355v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_00355.ClComplex`: complexified Clifford algebra
  $\mathbb{C} \otimes \mathcal{C}\ell_{p,q}$ over `TauCeti.realCliffordForm p q`.
* `Papers.arxiv_2105_00355.eGen`, `eSpatialNeg`, `eSpatialPos`, `embedSpatial`: numbered Clifford
  generators $\mathbf{e}_0, \ldots, \mathbf{e}_{2n+1}$ and isometric spatial subalgebra embedding
  $\mathbb{C} \otimes \mathcal{C}\ell_{n,n} \hookrightarrow
  \mathbb{C} \otimes \mathcal{C}\ell_{n+1,n+1}$.
* `Papers.arxiv_2105_00355.wittF`, `wittFDag`, `wittEquiv`, `wittComp`: Witt nilpotents
  $\mathfrak{f}, \mathfrak{f}^\dagger$ and four-component ansatz linear equivalence.
* `Papers.arxiv_2105_00355.dagConj`, `scalarPart`, `clComplexInnerCore`: $\dagger$-conjugation,
  scalar-part functional $[\mathbf{a}]_0$, and canonical complex Hilbert space structure.
* `Papers.arxiv_2105_00355.dagConj_mul_self_counterexample`: counterexample showing that for
  $\mathbf{a} = \mathbf{e}_0 + \mathbf{e}_{n+1}$, $\mathbf{a}^\dagger \mathbf{a} \neq
  \mathbf{a}\mathbf{a}^\dagger$ and $\mathbf{a}^\dagger \mathbf{a} \notin \mathbb{R} \cdot 1$.

## Source correspondence

* Section 2.1, eq. `CliffordBasis` (`LevyLeblond_Preprint.tex:258-267`): `eGen`,
  `eGen_anticomm_neg`, `eGen_anticomm_mixed`, `eGen_anticomm_pos`, `finrank_clComplex_succ_succ`.
* Section 2.1, eqs. `WittBasis` & `CliffordWittBasis` (`LevyLeblond_Preprint.tex:287-307`):
  `wittF`, `wittFDag`, `eGen_spatial_mul_wittF_add`, `eGen_spatial_mul_wittFDag_add`, `wittF_sq`,
  `wittFDag_sq`, `wittF_mul_wittFDag_add`, `wittEquiv`, `wittAnsatz_eq`.
* Section 2.1, eq. `dagconjugation` (`LevyLeblond_Preprint.tex:312-328`): `dagConj`,
  `dagConj_mul`, `dagConj_smul_prod_eGen`, `dagConj_wittFDag`, `dagConj_wittF_mul_wittFDag`,
  `norm_clComplex_eq`, `norm_sum_smul_eGen`.

## Formalization Notes

* Section 2.1 (`LevyLeblond_Preprint.tex:326-327`, `arXiv:2105.00355v2`) writes that
  $\mathbf{a}^\dagger \mathbf{a} = \mathbf{a}\mathbf{a}^\dagger$ is a non-negative real number and
  sets $\|\mathbf{a}\| := \sqrt{\mathbf{a}^\dagger \mathbf{a}}$. For the 1-vector
  $\mathbf{a} = \mathbf{e}_0 + \mathbf{e}_{n+1}$, `dagConj_mul_self_counterexample` shows
  $\mathbf{a}^\dagger \mathbf{a} = 2 + 2\mathbf{e}_{n+1}\mathbf{e}_0 \neq 2 -
  2\mathbf{e}_{n+1}\mathbf{e}_0 = \mathbf{a}\mathbf{a}^\dagger$ and
  $\mathbf{a}^\dagger \mathbf{a} \notin \mathbb{R} \cdot 1$. Taking the scalar part
  $[\mathbf{a}^\dagger \mathbf{a}]_0 = [\mathbf{a}\mathbf{a}^\dagger]_0 \ge 0$ (`scalarPart`)
  recovers the intended Hilbert norm (`norm_clComplex_eq`, `norm_sum_smul_eGen`).
-/

public section
open scoped TensorProduct ComplexConjugate
namespace Papers.arxiv_2105_00355

/-! ### Complexified Clifford Algebra Carrier and Blade Basis -/

/-- Complexified Clifford algebra $\mathbb{C} \otimes \mathcal{C}\ell_{p,q}$. -/
abbrev ClComplex (p q : ℕ) : Type := CliffordAlgebra ((TauCeti.realCliffordForm p q).baseChange ℂ)

/-- Canonical ordered-blade basis of `ClComplex p q` indexed by `Finset (Fin (p + q))`. -/
noncomputable def clBladeBasis (p q : ℕ) : Module.Basis (Finset (Fin (p + q))) ℂ (ClComplex p q) :=
  CliffordAlgebra.basis ((TauCeti.realCliffordForm p q).baseChange ℂ)
    ((Pi.basisFun ℝ (Fin (p + q))).baseChange ℂ)

/-- Complex dimension of `ClComplex p q`. -/
theorem finrank_clComplex (p q : ℕ) : Module.finrank ℂ (ClComplex p q) = 2 ^ (p + q) := by
  rw [Module.finrank_eq_card_basis (clBladeBasis p q), Fintype.card_finset, Fintype.card_fin]

/-- Complex dimension $2^{2n+2}$ of `ClComplex (n + 1) (n + 1)`. -/
theorem finrank_clComplex_succ_succ (n : ℕ) :
    Module.finrank ℂ (ClComplex (n + 1) (n + 1)) = 2 ^ (2 * n + 2) := by
  rw [finrank_clComplex]; ring_nf

private noncomputable def clRealGen {p q : ℕ} (i : Fin (p + q)) : ClComplex p q :=
  CliffordAlgebra.ι ((TauCeti.realCliffordForm p q).baseChange ℂ) (1 ⊗ₜ[ℝ] Pi.single i 1)

private theorem clComplex_induction {p q : ℕ} {P : ClComplex p q → Prop}
    (halg : ∀ z : ℂ, P (algebraMap ℂ (ClComplex p q) z)) (hgen : ∀ i : Fin (p + q), P (clRealGen i))
    (hadd : ∀ x y, P x → P y → P (x + y)) (hmul : ∀ x y, P x → P y → P (x * y))
    (a : ClComplex p q) : P a := by
  have hsmul : ∀ (z : ℂ) {x}, P x → P (z • x) := fun z {_} hx => by
    rw [Algebra.smul_def]; exact hmul _ _ (halg z) hx
  induction a using CliffordAlgebra.induction with
  | algebraMap z => exact halg z
  | ι w =>
    induction w using TensorProduct.inductionOn with
    | tmul z v =>
      rw [show v = ∑ i : Fin (p + q), v i • Pi.single i (1 : ℝ) by ext i; simp [Pi.single_apply],
        TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_induction _ P hadd (by simpa using halg 0) fun i _ => ?_
      rw [show z ⊗ₜ[ℝ] (v i • Pi.single i (1 : ℝ)) =
          (z * v i) • ((1 : ℂ) ⊗ₜ[ℝ] Pi.single i (1 : ℝ)) by
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          Complex.real_smul]; simp [mul_comm], map_smul]; exact hsmul _ (hgen i)
    | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy
  | add x y hx hy => exact hadd _ _ hx hy
  | mul x y hx hy => exact hmul _ _ hx hy

private theorem isOrtho_baseChange_single {p q : ℕ} {i j : Fin (p + q)} (hij : i ≠ j) :
    ((TauCeti.realCliffordForm p q).baseChange ℂ).IsOrtho
      ((1 : ℂ) ⊗ₜ[ℝ] Pi.single i (1 : ℝ)) ((1 : ℂ) ⊗ₜ[ℝ] Pi.single j (1 : ℝ)) := by
  rw [QuadraticMap.isOrtho_def, ← TensorProduct.tmul_add]
  simp [QuadraticMap.isOrtho_def.mp (TauCeti.isOrtho_realCliffordForm_single hij 1 1)]

private theorem clRealGen_mul_self {p q : ℕ} (i : Fin (p + q)) :
    clRealGen i * clRealGen i =
      algebraMap ℝ (ClComplex p q) (TauCeti.realCliffordWeight p q i) := by
  rw [clRealGen, CliffordAlgebra.ι_sq_scalar, QuadraticForm.baseChange_tmul, one_mul,
    TauCeti.realCliffordForm_apply_single, one_pow, mul_one, ← Algebra.algebraMap_eq_smul_one,
    ← IsScalarTower.algebraMap_apply]

private theorem clRealGen_anticomm {p q : ℕ} {i j : Fin (p + q)} (hij : i ≠ j) :
    clRealGen (p := p) (q := q) i * clRealGen j + clRealGen j * clRealGen i = 0 :=
  CliffordAlgebra.ι_mul_ι_add_swap_of_isOrtho (isOrtho_baseChange_single hij)

/-! ### Numbered Clifford Generators and Spatial Subalgebra Embedding -/

private def eGenIndexEquiv (n : ℕ) : Fin (2 * n + 2) ≃ Fin ((n + 1) + (n + 1)) where
  toFun j := ⟨if (j : ℕ) < n + 1 then (n + 1) + j else j - (n + 1), by split_ifs <;> omega⟩
  invFun i := ⟨if (i : ℕ) < n + 1 then (n + 1) + i else i - (n + 1), by split_ifs <;> omega⟩
  left_inv j := by ext; dsimp; split_ifs <;> omega
  right_inv i := by ext; dsimp; split_ifs <;> omega
@[simp] private theorem eGenIndexEquiv_val (n : ℕ) (j : Fin (2 * n + 2)) :
    (eGenIndexEquiv n j : ℕ) = if (j : ℕ) < n + 1 then (n + 1) + j else j - (n + 1) := rfl
@[simp] private theorem eGenIndexEquiv_symm_val (n : ℕ) (i : Fin ((n + 1) + (n + 1))) :
    ((eGenIndexEquiv n).symm i : ℕ) = if (i : ℕ) < n + 1 then (n + 1) + i else i - (n + 1) := rfl

/-- Numbered Clifford generators $\mathbf{e}_0, \ldots, \mathbf{e}_{2n+1}$ of
`ClComplex (n + 1) (n + 1)` ($0 \le j \le n$ square to $-1$; $n + 1 \le j \le 2n + 1$ to $+1$). -/
noncomputable def eGen (n : ℕ) (j : Fin (2 * n + 2)) : ClComplex (n + 1) (n + 1) :=
  clRealGen (eGenIndexEquiv n j)

theorem eGen_mul_self_of_le {n : ℕ} {j : Fin (2 * n + 2)} (hj : (j : ℕ) ≤ n) :
    eGen n j * eGen n j = -1 := by
  rw [eGen, clRealGen_mul_self,
    TauCeti.realCliffordWeight_of_le (by simp; split_ifs <;> omega)]; simp
theorem eGen_sq_of_le {n : ℕ} {j : Fin (2 * n + 2)} (hj : (j : ℕ) ≤ n) : eGen n j ^ 2 = -1 := by
  rw [sq, eGen_mul_self_of_le hj]
theorem eGen_mul_self_of_ge {n : ℕ} {j : Fin (2 * n + 2)} (hj : n + 1 ≤ (j : ℕ)) :
    eGen n j * eGen n j = 1 := by
  rw [eGen, clRealGen_mul_self,
    TauCeti.realCliffordWeight_of_lt (by simp; split_ifs <;> omega)]; simp
theorem eGen_sq_of_ge {n : ℕ} {j : Fin (2 * n + 2)} (hj : n + 1 ≤ (j : ℕ)) : eGen n j ^ 2 = 1 := by
  rw [sq, eGen_mul_self_of_ge hj]
theorem eGen_mul_add_mul_of_ne {n : ℕ} {j k : Fin (2 * n + 2)} (hjk : j ≠ k) :
    eGen n j * eGen n k + eGen n k * eGen n j = 0 :=
  clRealGen_anticomm ((eGenIndexEquiv n).injective.ne hjk)

/-- Anticommutation relation $\mathbf{e}_j \mathbf{e}_k + \mathbf{e}_k \mathbf{e}_j = -2\delta_{jk}$
for $0 \le j, k \le n$. -/
theorem eGen_anticomm_neg {n : ℕ} {j k : Fin (2 * n + 2)} (hj : (j : ℕ) ≤ n) (hk : (k : ℕ) ≤ n) :
    eGen n j * eGen n k + eGen n k * eGen n j = if j = k then -2 else 0 := by
  split_ifs with hjk; · subst hjk; rw [eGen_mul_self_of_le hj]; norm_num
  · exact eGen_mul_add_mul_of_ne hjk

/-- Anticommutation between negative-square and positive-square generators. -/
theorem eGen_anticomm_mixed {n : ℕ} {j k : Fin (2 * n + 2)}
    (hj : (j : ℕ) ≤ n) (hk : n + 1 ≤ (k : ℕ)) : eGen n j * eGen n k + eGen n k * eGen n j = 0 :=
  eGen_mul_add_mul_of_ne (fun h => by subst h; omega)

/-- Anticommutation relation $\mathbf{e}_j \mathbf{e}_k + \mathbf{e}_k \mathbf{e}_j = 2\delta_{jk}$
for $n + 1 \le j, k \le 2n + 1$. -/
theorem eGen_anticomm_pos {n : ℕ} {j k : Fin (2 * n + 2)}
    (hj : n + 1 ≤ (j : ℕ)) (hk : n + 1 ≤ (k : ℕ)) :
    eGen n j * eGen n k + eGen n k * eGen n j = if j = k then 2 else 0 := by
  split_ifs with hjk; · subst hjk; rw [eGen_mul_self_of_ge hj]; norm_num
  · exact eGen_mul_add_mul_of_ne hjk

/-- Spatial negative-square generators $\mathbf{e}_1, \ldots, \mathbf{e}_n$ in `ClComplex n n`. -/
noncomputable def eSpatialNeg (n : ℕ) (j : Fin n) : ClComplex n n := clRealGen (Fin.natAdd n j)
/-- Spatial positive-square generators $\mathbf{e}_{n+1}, \ldots, \mathbf{e}_{2n}$. -/
noncomputable def eSpatialPos (n : ℕ) (j : Fin n) : ClComplex n n := clRealGen (Fin.castAdd n j)

theorem eSpatialNeg_anticomm {n : ℕ} (j k : Fin n) :
    eSpatialNeg n j * eSpatialNeg n k + eSpatialNeg n k * eSpatialNeg n j =
      if j = k then -2 else 0 := by
  split_ifs with hjk
  · subst hjk; rw [eSpatialNeg, clRealGen_mul_self, TauCeti.realCliffordWeight_of_le (by simp)]
    norm_num
  · exact clRealGen_anticomm (fun h => hjk (Fin.natAdd_injective n n h))
theorem eSpatialPos_anticomm {n : ℕ} (j k : Fin n) :
    eSpatialPos n j * eSpatialPos n k + eSpatialPos n k * eSpatialPos n j =
      if j = k then 2 else 0 := by
  split_ifs with hjk
  · subst hjk; rw [eSpatialPos, clRealGen_mul_self, TauCeti.realCliffordWeight_of_lt (by simp)]
    norm_num
  · exact clRealGen_anticomm (fun h => hjk (Fin.castAdd_injective n n h))
theorem eSpatialNeg_mul_eSpatialPos_add {n : ℕ} (j k : Fin n) :
    eSpatialNeg n j * eSpatialPos n k + eSpatialPos n k * eSpatialNeg n j = 0 :=
  clRealGen_anticomm (fun h => by have hv := congrArg Fin.val h; simp at hv; omega)

private def spatialCoordEmbed (n : ℕ) : Fin (n + n) ↪ Fin ((n + 1) + (n + 1)) where
  toFun k := ⟨if (k : ℕ) < n then (k : ℕ) else (k : ℕ) + 2, by split_ifs <;> omega⟩
  inj' a b h := by have hv := congrArg Fin.val h; dsimp at hv; ext; split_ifs at hv <;> omega
@[simp] private theorem spatialCoordEmbed_val (n : ℕ) (k : Fin (n + n)) :
    (spatialCoordEmbed n k : ℕ) = if (k : ℕ) < n then (k : ℕ) else (k : ℕ) + 2 := rfl

private def spatialLinearEmbed (n : ℕ) : (Fin (n + n) → ℝ) →ₗ[ℝ] (Fin ((n + 1) + (n + 1)) → ℝ) where
  toFun u := ∑ k : Fin (n + n), u k • Pi.single (spatialCoordEmbed n k) 1
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r u := by simp [Finset.smul_sum, mul_smul]
private theorem spatialLinearEmbed_single (n : ℕ) (k : Fin (n + n)) (r : ℝ) :
    spatialLinearEmbed n (Pi.single k r) = Pi.single (spatialCoordEmbed n k) r := by
  ext i; simp only [spatialLinearEmbed, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k (fun m _ hm => by simp [Pi.single_apply, hm]) (by simp)]
  simp [Pi.single_apply]

private def spatialFormIsometry (n : ℕ) :
    TauCeti.realCliffordForm n n →qᵢ TauCeti.realCliffordForm (n + 1) (n + 1) where
  toLinearMap := spatialLinearEmbed n
  map_app' u := by
    change TauCeti.realCliffordForm (n + 1) (n + 1) (spatialLinearEmbed n u) =
      TauCeti.realCliffordForm n n u
    rw [TauCeti.realCliffordForm_apply, TauCeti.realCliffordForm_apply]
    have happ (k : Fin (n + n)) : spatialLinearEmbed n u (spatialCoordEmbed n k) = u k := by
      simp only [spatialLinearEmbed, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k (fun m _ hm => by
        simp [(spatialCoordEmbed n).injective.ne hm]) (by simp)]; simp
    have hzero (i : Fin ((n + 1) + (n + 1))) (hi : i ∉ Finset.map (spatialCoordEmbed n) .univ) :
        spatialLinearEmbed n u i = 0 := by
      rw [Finset.mem_map] at hi; push Not at hi
      simp only [spatialLinearEmbed, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun k _ => by simp [(hi k (Finset.mem_univ k)).symm]
    symm; refine (Finset.sum_congr rfl fun k _ => ?_).trans
      ((Finset.sum_map Finset.univ (spatialCoordEmbed n)
        (fun i => TauCeti.realCliffordWeight (n + 1) (n + 1) i *
          (spatialLinearEmbed n u i * spatialLinearEmbed n u i))).symm.trans
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [hzero i hi]; ring))
    rw [happ k]; congr 1; by_cases hk : (k : ℕ) < n
    · rw [TauCeti.realCliffordWeight_of_lt hk,
        TauCeti.realCliffordWeight_of_lt (by simp [hk]; omega)]
    · rw [TauCeti.realCliffordWeight_of_le (not_lt.mp hk),
        TauCeti.realCliffordWeight_of_le (by simp [hk]; omega)]

/-- Canonical $\mathbb{C}$-algebra embedding of $\mathbb{C} \otimes \mathcal{C}\ell_{n,n}$ into
$\mathbb{C} \otimes \mathcal{C}\ell_{n+1,n+1}$ on $\mathbf{e}_1, \ldots, \mathbf{e}_{2n}$. -/
noncomputable def embedSpatial (n : ℕ) : ClComplex n n →ₐ[ℂ] ClComplex (n + 1) (n + 1) :=
  CliffordAlgebra.map ((spatialFormIsometry n).baseChange ℂ)

private theorem embedSpatial_clRealGen (n : ℕ) (k : Fin (n + n)) :
    embedSpatial n (clRealGen k) = clRealGen (spatialCoordEmbed n k) := by
  simp only [embedSpatial, clRealGen, CliffordAlgebra.map_apply_ι,
    QuadraticMap.Isometry.baseChange_tmul]
  change CliffordAlgebra.ι _ (1 ⊗ₜ[ℝ] spatialLinearEmbed n (Pi.single k 1)) = _
  rw [spatialLinearEmbed_single]

@[simp] theorem embedSpatial_eSpatialNeg (n : ℕ) (j : Fin n) :
    embedSpatial n (eSpatialNeg n j) = eGen n ⟨(j : ℕ) + 1, by omega⟩ := by
  rw [eSpatialNeg, embedSpatial_clRealGen, eGen]; congr 1; ext; simp; omega
@[simp] theorem embedSpatial_eSpatialPos (n : ℕ) (j : Fin n) :
    embedSpatial n (eSpatialPos n j) = eGen n ⟨n + 1 + (j : ℕ), by omega⟩ := by
  rw [eSpatialPos, embedSpatial_clRealGen, eGen]; congr 1; ext; simp; omega

/-! ### Witt Nilpotents and Four-Component Ansatz Decomposition -/

/-- Witt nilpotent generator $\mathfrak{f} = \frac{1}{2}(\mathbf{e}_{2n+1} + \mathbf{e}_0)$. -/
noncomputable def wittF (n : ℕ) : ClComplex (n + 1) (n + 1) :=
  (2 : ℂ)⁻¹ • (eGen n ⟨2 * n + 1, by omega⟩ + eGen n ⟨0, by omega⟩)
/-- Conjugate nilpotent $\mathfrak{f}^\dagger = \frac{1}{2}(\mathbf{e}_{2n+1} - \mathbf{e}_0)$. -/
noncomputable def wittFDag (n : ℕ) : ClComplex (n + 1) (n + 1) :=
  (2 : ℂ)⁻¹ • (eGen n ⟨2 * n + 1, by omega⟩ - eGen n ⟨0, by omega⟩)

theorem wittF_add_wittFDag (n : ℕ) : wittF n + wittFDag n = eGen n ⟨2 * n + 1, by omega⟩ := by
  rw [wittF, wittFDag, ← smul_add, add_add_sub_cancel,
    ← two_smul ℂ (eGen n ⟨2 * n + 1, by omega⟩), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
theorem wittF_sub_wittFDag (n : ℕ) : wittF n - wittFDag n = eGen n ⟨0, by omega⟩ := by
  rw [wittF, wittFDag, ← smul_sub, add_sub_sub_cancel, ← two_smul ℂ (eGen n ⟨0, by omega⟩),
    smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- Spatial generators ($1 \le j \le 2n$) anticommute with $\mathfrak{f}$. -/
theorem eGen_spatial_mul_wittF_add {n : ℕ} {j : Fin (2 * n + 2)}
    (hj₀ : 1 ≤ (j : ℕ)) (hj₁ : (j : ℕ) ≤ 2 * n) : eGen n j * wittF n + wittF n * eGen n j = 0 := by
  rw [wittF, mul_smul_comm, smul_mul_assoc, ← smul_add, mul_add, add_mul,
    eq_neg_of_add_eq_zero_left (eGen_mul_add_mul_of_ne (j := j) (k := ⟨2 * n + 1, by omega⟩)
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)),
    eq_neg_of_add_eq_zero_left (eGen_mul_add_mul_of_ne (j := j) (k := ⟨0, by omega⟩)
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)),
    show (-(eGen n ⟨2 * n + 1, by omega⟩ * eGen n j) + -(eGen n ⟨0, by omega⟩ * eGen n j)) +
      (eGen n ⟨2 * n + 1, by omega⟩ * eGen n j + eGen n ⟨0, by omega⟩ * eGen n j) = 0 by abel,
    smul_zero]

/-- Spatial generators ($1 \le j \le 2n$) anticommute with $\mathfrak{f}^\dagger$. -/
theorem eGen_spatial_mul_wittFDag_add {n : ℕ} {j : Fin (2 * n + 2)}
    (hj₀ : 1 ≤ (j : ℕ)) (hj₁ : (j : ℕ) ≤ 2 * n) :
    eGen n j * wittFDag n + wittFDag n * eGen n j = 0 := by
  rw [wittFDag, mul_smul_comm, smul_mul_assoc, ← smul_add, mul_sub, sub_mul,
    eq_neg_of_add_eq_zero_left (eGen_mul_add_mul_of_ne (j := j) (k := ⟨2 * n + 1, by omega⟩)
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)),
    eq_neg_of_add_eq_zero_left (eGen_mul_add_mul_of_ne (j := j) (k := ⟨0, by omega⟩)
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)),
    show (-(eGen n ⟨2 * n + 1, by omega⟩ * eGen n j) - -(eGen n ⟨0, by omega⟩ * eGen n j)) +
      (eGen n ⟨2 * n + 1, by omega⟩ * eGen n j - eGen n ⟨0, by omega⟩ * eGen n j) = 0 by abel,
    smul_zero]

theorem embedSpatial_eSpatialNeg_mul_wittF (n : ℕ) (j : Fin n) :
    embedSpatial n (eSpatialNeg n j) * wittF n + wittF n * embedSpatial n (eSpatialNeg n j) = 0 :=
  embedSpatial_eSpatialNeg n j ▸ eGen_spatial_mul_wittF_add (by dsimp; omega) (by dsimp; omega)
theorem embedSpatial_eSpatialPos_mul_wittF (n : ℕ) (j : Fin n) :
    embedSpatial n (eSpatialPos n j) * wittF n + wittF n * embedSpatial n (eSpatialPos n j) = 0 :=
  embedSpatial_eSpatialPos n j ▸ eGen_spatial_mul_wittF_add (by dsimp; omega) (by dsimp; omega)
theorem embedSpatial_eSpatialNeg_mul_wittFDag (n : ℕ) (j : Fin n) :
    embedSpatial n (eSpatialNeg n j) * wittFDag n +
      wittFDag n * embedSpatial n (eSpatialNeg n j) = 0 :=
  embedSpatial_eSpatialNeg n j ▸ eGen_spatial_mul_wittFDag_add (by dsimp; omega) (by dsimp; omega)
theorem embedSpatial_eSpatialPos_mul_wittFDag (n : ℕ) (j : Fin n) :
    embedSpatial n (eSpatialPos n j) * wittFDag n +
      wittFDag n * embedSpatial n (eSpatialPos n j) = 0 :=
  embedSpatial_eSpatialPos n j ▸ eGen_spatial_mul_wittFDag_add (by dsimp; omega) (by dsimp; omega)

private theorem eZero_mul_eLast (n : ℕ) :
    eGen n ⟨0, by omega⟩ * eGen n ⟨2 * n + 1, by omega⟩ =
      -(eGen n ⟨2 * n + 1, by omega⟩ * eGen n ⟨0, by omega⟩) :=
  eq_neg_of_add_eq_zero_right (eGen_mul_add_mul_of_ne
    (fun h => by have := congrArg Fin.val h; dsimp at this; omega))

@[simp] theorem wittF_sq (n : ℕ) : wittF n * wittF n = 0 := by
  rw [wittF, smul_mul_smul_comm, add_mul, mul_add, mul_add, eGen_mul_self_of_ge (by dsimp; omega),
    eGen_mul_self_of_le (by dsimp; omega), eZero_mul_eLast,
    show (1 + eGen n ⟨2 * n + 1, by omega⟩ * eGen n ⟨0, by omega⟩) +
      (-(eGen n ⟨2 * n + 1, by omega⟩ * eGen n ⟨0, by omega⟩) + -1) = 0 by abel, smul_zero]
@[simp] theorem wittF_pow_two (n : ℕ) : wittF n ^ 2 = 0 := by rw [sq, wittF_sq]
@[simp] theorem wittFDag_sq (n : ℕ) : wittFDag n * wittFDag n = 0 := by
  rw [wittFDag, smul_mul_smul_comm, sub_mul, mul_sub, mul_sub,
    eGen_mul_self_of_ge (by dsimp; omega), eGen_mul_self_of_le (by dsimp; omega), eZero_mul_eLast,
    show (1 - eGen n ⟨2 * n + 1, by omega⟩ * eGen n ⟨0, by omega⟩) -
      (-(eGen n ⟨2 * n + 1, by omega⟩ * eGen n ⟨0, by omega⟩) - -1) = 0 by abel, smul_zero]
@[simp] theorem wittFDag_pow_two (n : ℕ) : wittFDag n ^ 2 = 0 := by rw [sq, wittFDag_sq]

/-- Partition of unity $\mathfrak{f}\mathfrak{f}^\dagger + \mathfrak{f}^\dagger\mathfrak{f} = 1$. -/
theorem wittF_mul_wittFDag_add (n : ℕ) : wittF n * wittFDag n + wittFDag n * wittF n = 1 := by
  have h := eGen_mul_self_of_ge (n := n) (j := ⟨2 * n + 1, by omega⟩) (by dsimp; omega)
  rwa [← wittF_add_wittFDag, add_mul, mul_add, mul_add, wittF_sq, wittFDag_sq, zero_add,
    add_zero] at h

@[simp] theorem wittF_mul_wittFDag_mul_wittF (n : ℕ) :
    wittF n * (wittFDag n * wittF n) = wittF n := by
  have h := congrArg (wittF n * ·) (wittF_mul_wittFDag_add n)
  rwa [mul_add, ← mul_assoc, wittF_sq, zero_mul, zero_add, mul_one] at h
@[simp] theorem wittF_mul_wittFDag_mul_wittF_assoc (n : ℕ) :
    wittF n * wittFDag n * wittF n = wittF n := by rw [mul_assoc, wittF_mul_wittFDag_mul_wittF]
@[simp] theorem wittFDag_mul_wittF_mul_wittF (n : ℕ) : (wittFDag n * wittF n) * wittF n = 0 := by
  rw [mul_assoc, wittF_sq, mul_zero]
@[simp] theorem wittFDag_mul_wittF_mul_wittFDag (n : ℕ) :
    wittFDag n * (wittF n * wittFDag n) = wittFDag n := by
  have h := congrArg (wittFDag n * ·) (wittF_mul_wittFDag_add n)
  rwa [mul_add, ← mul_assoc (wittFDag n) (wittFDag n), wittFDag_sq, zero_mul, add_zero,
    mul_one] at h
@[simp] theorem wittFDag_mul_wittF_mul_wittFDag_assoc (n : ℕ) :
    wittFDag n * wittF n * wittFDag n = wittFDag n := by
  rw [mul_assoc, wittFDag_mul_wittF_mul_wittFDag]
@[simp] theorem wittF_mul_wittFDag_mul_wittFDag (n : ℕ) :
    (wittF n * wittFDag n) * wittFDag n = 0 := by rw [mul_assoc, wittFDag_sq, mul_zero]

private theorem embedSpatial_mul_witt (n : ℕ) {w : ClComplex (n + 1) (n + 1)}
    (hw : ∀ {j : Fin (2 * n + 2)}, 1 ≤ (j : ℕ) → (j : ℕ) ≤ 2 * n → eGen n j * w + w * eGen n j = 0)
    (u : ClComplex n n) :
    embedSpatial n u * w = w * embedSpatial n (CliffordAlgebra.involute u) :=
  clComplex_induction (P := fun u =>
      embedSpatial n u * w = w * embedSpatial n (CliffordAlgebra.involute u))
    (fun z => by simp [AlgHom.commutes, Algebra.commutes])
    (fun k => by
      rw [show CliffordAlgebra.involute (clRealGen k) = -clRealGen k by simp [clRealGen], map_neg,
        mul_neg, embedSpatial_clRealGen, show clRealGen (spatialCoordEmbed n k) =
          eGen n ((eGenIndexEquiv n).symm (spatialCoordEmbed n k)) by simp [eGen]]
      refine eq_neg_of_add_eq_zero_left (hw ?_ ?_) <;> (simp; split_ifs <;> omega))
    (fun x y hx hy => by simp [add_mul, mul_add, hx, hy])
    (fun x y hx hy => by rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc, ← map_mul,
      ← map_mul]) u
private theorem embedSpatial_mul_wittF (n : ℕ) (u : ClComplex n n) :
    embedSpatial n u * wittF n = wittF n * embedSpatial n (CliffordAlgebra.involute u) :=
  embedSpatial_mul_witt n eGen_spatial_mul_wittF_add u
private theorem embedSpatial_mul_wittFDag (n : ℕ) (u : ClComplex n n) :
    embedSpatial n u * wittFDag n = wittFDag n * embedSpatial n (CliffordAlgebra.involute u) :=
  embedSpatial_mul_witt n eGen_spatial_mul_wittFDag_add u
private theorem embedSpatial_mul_wittF_mul_wittFDag (n : ℕ) (u : ClComplex n n) :
    embedSpatial n u * (wittF n * wittFDag n) = (wittF n * wittFDag n) * embedSpatial n u := by
  rw [← mul_assoc, embedSpatial_mul_wittF, mul_assoc, embedSpatial_mul_wittFDag,
    CliffordAlgebra.involute_involute, mul_assoc]

private noncomputable def wittLinearMap (n : ℕ) :
    (Fin 4 → ClComplex n n) →ₗ[ℂ] ClComplex (n + 1) (n + 1) where
  toFun c := embedSpatial n (c 0) + wittF n * embedSpatial n (c 1) +
    wittFDag n * embedSpatial n (c 2) + (wittF n * wittFDag n) * embedSpatial n (c 3)
  map_add' c d := by simp only [Pi.add_apply, map_add, mul_add]; abel
  map_smul' z c := by simp only [Pi.smul_apply, map_smul, mul_smul_comm, RingHom.id_apply, smul_add]

private theorem wittLinearMap_surjective (n : ℕ) : Function.Surjective (wittLinearMap n) := by
  set R := LinearMap.range (wittLinearMap n)
  have hone : (1 : ClComplex (n + 1) (n + 1)) ∈ R := ⟨![1, 0, 0, 0], by simp [wittLinearMap]⟩
  have hF : ∀ x ∈ R, wittF n * x ∈ R := by
    rintro _ ⟨c, rfl⟩; refine ⟨![0, c 0, 0, c 2], ?_⟩; dsimp [wittLinearMap]
    simp only [map_zero, mul_zero, zero_add, add_zero, mul_add]
    rw [show wittF n * (wittF n * embedSpatial n (c 1)) = 0 by
          rw [← mul_assoc, wittF_sq, zero_mul],
      show wittF n * (wittF n * wittFDag n * embedSpatial n (c 3)) = 0 by
        rw [← mul_assoc, ← mul_assoc, wittF_sq, zero_mul, zero_mul],
      add_zero, add_zero, ← mul_assoc]
  have hFDag : ∀ x ∈ R, wittFDag n * x ∈ R := by
    rintro _ ⟨c, rfl⟩; refine ⟨![c 1, 0, c 0 + c 3, -c 1], ?_⟩; dsimp [wittLinearMap]
    simp only [map_zero, map_add, map_neg, mul_zero, mul_add, mul_neg, add_zero]
    have hp := congrArg (· * embedSpatial n (c 1)) (wittF_mul_wittFDag_add n)
    rw [add_mul, one_mul, mul_assoc (wittFDag n) (wittF n)] at hp
    rw [eq_sub_of_add_eq' hp, show wittFDag n * (wittFDag n * embedSpatial n (c 2)) = 0 by
        rw [← mul_assoc, wittFDag_sq, zero_mul],
      show wittFDag n * (wittF n * wittFDag n * embedSpatial n (c 3)) =
        wittFDag n * embedSpatial n (c 3) by rw [← mul_assoc, wittFDag_mul_wittF_mul_wittFDag]]
    abel_nf
  have hSp : ∀ (u : ClComplex n n), ∀ x ∈ R, embedSpatial n u * x ∈ R := by
    rintro u _ ⟨c, rfl⟩
    refine ⟨![u * c 0, CliffordAlgebra.involute u * c 1,
      CliffordAlgebra.involute u * c 2, u * c 3], ?_⟩
    dsimp [wittLinearMap]; simp only [map_mul, mul_add]
    rw [← mul_assoc (embedSpatial n u) (wittF n), embedSpatial_mul_wittF, mul_assoc,
      ← mul_assoc (embedSpatial n u) (wittFDag n), embedSpatial_mul_wittFDag, mul_assoc,
      ← mul_assoc (embedSpatial n u) (wittF n * wittFDag n), embedSpatial_mul_wittF_mul_wittFDag]
    simp only [mul_assoc]
  have hReal : ∀ (i : Fin ((n + 1) + (n + 1))), ∀ x ∈ R, clRealGen i * x ∈ R := by
    intro i x hx; set j := (eGenIndexEquiv n).symm i
    rw [show clRealGen i = eGen n j by simp [eGen, j]]
    by_cases hj0 : (j : ℕ) = 0
    · rw [Fin.ext hj0 (b := ⟨0, by omega⟩), ← wittF_sub_wittFDag, sub_mul]
      exact R.sub_mem (hF x hx) (hFDag x hx)
    · by_cases hjlast : (j : ℕ) = 2 * n + 1
      · rw [Fin.ext hjlast (b := ⟨2 * n + 1, by omega⟩), ← wittF_add_wittFDag, add_mul]
        exact R.add_mem (hF x hx) (hFDag x hx)
      · by_cases hjn : (j : ℕ) ≤ n
        · rw [show eGen n j = embedSpatial n (eSpatialNeg n ⟨(j : ℕ) - 1, by omega⟩) by
            rw [embedSpatial_eSpatialNeg]; congr 1; ext; dsimp; omega]; exact hSp _ x hx
        · rw [show eGen n j = embedSpatial n (eSpatialPos n ⟨(j : ℕ) - (n + 1), by omega⟩) by
            rw [embedSpatial_eSpatialPos]; congr 1; ext; dsimp; omega]; exact hSp _ x hx
  have hmul : ∀ a : ClComplex (n + 1) (n + 1), ∀ x ∈ R, a * x ∈ R :=
    clComplex_induction (P := fun a => ∀ x ∈ R, a * x ∈ R)
      (fun z x hx => by rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
                        exact R.smul_mem z hx)
      hReal (fun a b ha hb x hx => by rw [add_mul]; exact R.add_mem (ha x hx) (hb x hx))
      (fun a b ha hb x hx => by rw [mul_assoc]; exact ha _ (hb x hx))
  exact fun a => LinearMap.mem_range.mp (mul_one a ▸ hmul a 1 hone)

/-- Four-component Witt ansatz linear equivalence. -/
noncomputable def wittEquiv (n : ℕ) : (Fin 4 → ClComplex n n) ≃ₗ[ℂ] ClComplex (n + 1) (n + 1) :=
  LinearEquiv.ofBijective (wittLinearMap n) <|
    OrzechProperty.bijective_of_surjective_of_finrank_le (wittLinearMap n)
      (wittLinearMap_surjective n) <| by
        rw [Module.finrank_pi_fintype, finrank_clComplex_succ_succ]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          finrank_clComplex]
        have h : 4 * 2 ^ (n + n) = 2 ^ (2 * n + 2) := by ring
        omega
theorem wittEquiv_apply (n : ℕ) (c : Fin 4 → ClComplex n n) :
    wittEquiv n c = embedSpatial n (c 0) + wittF n * embedSpatial n (c 1) +
      wittFDag n * embedSpatial n (c 2) + (wittF n * wittFDag n) * embedSpatial n (c 3) := (rfl)

/-- Coordinate projection $\Psi \mapsto \Psi^{[m]}$ onto the $m$-th Witt ansatz component. -/
noncomputable def wittComp (n : ℕ) (m : Fin 4) : ClComplex (n + 1) (n + 1) →ₗ[ℂ] ClComplex n n :=
  (LinearMap.proj m).comp (wittEquiv n).symm.toLinearMap

theorem wittComp_wittEquiv (n : ℕ) (c : Fin 4 → ClComplex n n) (m : Fin 4) :
    wittComp n m (wittEquiv n c) = c m := by simp [wittComp]
@[simp] theorem wittEquiv_wittComp (n : ℕ) (Ψ : ClComplex (n + 1) (n + 1)) :
    wittEquiv n (fun m => wittComp n m Ψ) = Ψ := (wittEquiv n).apply_symm_apply Ψ
theorem wittAnsatz_eq (n : ℕ) (Ψ : ClComplex (n + 1) (n + 1)) :
    Ψ = embedSpatial n (wittComp n 0 Ψ) + wittF n * embedSpatial n (wittComp n 1 Ψ) +
      wittFDag n * embedSpatial n (wittComp n 2 Ψ) +
      (wittF n * wittFDag n) * embedSpatial n (wittComp n 3 Ψ) := by
  conv_lhs => rw [← wittEquiv_wittComp n Ψ]
  exact wittEquiv_apply n (fun m => wittComp n m Ψ)

@[simp] theorem wittComp_embedSpatial (n : ℕ) (m : Fin 4) (a : ClComplex n n) :
    wittComp n m (embedSpatial n a) = if m = 0 then a else 0 := by
  rw [show embedSpatial n a = wittEquiv n (fun k => if k = 0 then a else 0) by
    simp [wittEquiv_apply], wittComp_wittEquiv]
@[simp] theorem wittComp_wittF_mul_embedSpatial (n : ℕ) (m : Fin 4) (a : ClComplex n n) :
    wittComp n m (wittF n * embedSpatial n a) = if m = 1 then a else 0 := by
  rw [show wittF n * embedSpatial n a = wittEquiv n (fun k => if k = 1 then a else 0) by
    simp [wittEquiv_apply], wittComp_wittEquiv]
@[simp] theorem wittComp_wittFDag_mul_embedSpatial (n : ℕ) (m : Fin 4) (a : ClComplex n n) :
    wittComp n m (wittFDag n * embedSpatial n a) = if m = 2 then a else 0 := by
  rw [show wittFDag n * embedSpatial n a = wittEquiv n (fun k => if k = 2 then a else 0) by
    simp [wittEquiv_apply], wittComp_wittEquiv]
@[simp] theorem wittComp_wittF_mul_wittFDag_mul_embedSpatial
    (n : ℕ) (m : Fin 4) (a : ClComplex n n) :
    wittComp n m (wittF n * wittFDag n * embedSpatial n a) = if m = 3 then a else 0 := by
  rw [show wittF n * wittFDag n * embedSpatial n a =
    wittEquiv n (fun k => if k = 3 then a else 0) by simp [wittEquiv_apply], wittComp_wittEquiv]

theorem eq_iff_forall_wittComp_eq {n : ℕ} {Ψ Φ : ClComplex (n + 1) (n + 1)} :
    Ψ = Φ ↔ ∀ m : Fin 4, wittComp n m Ψ = wittComp n m Φ :=
  ⟨fun h _ => h ▸ rfl, fun h => by
    rw [← wittEquiv_wittComp n Ψ, ← wittEquiv_wittComp n Φ, funext h]⟩
theorem eq_zero_iff_forall_wittComp_eq_zero {n : ℕ} {Ψ : ClComplex (n + 1) (n + 1)} :
    Ψ = 0 ↔ ∀ m : Fin 4, wittComp n m Ψ = 0 := by rw [eq_iff_forall_wittComp_eq]; simp

/-- The spatial subalgebra embedding `embedSpatial n` is injective. -/
theorem embedSpatial_injective (n : ℕ) : Function.Injective (embedSpatial n) :=
  fun _ _ h => by simpa using congrArg (wittComp n 0) h

/-! ### Dagger Conjugation, Scalar Part, and Canonical Hilbert Space Norm -/

/-- Scalar-part linear functional $[\mathbf{a}]_0$ on `ClComplex p q`. -/
noncomputable def scalarPart {p q : ℕ} : ClComplex p q →ₗ[ℂ] ℂ := (clBladeBasis p q).coord ∅
private theorem scalarPart_eq_scalarTrace {p q : ℕ} (a : ClComplex p q) :
    scalarPart a = CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ) a := by
  rw [scalarPart, clBladeBasis, Module.Basis.coord_apply, CliffordAlgebra.basis_repr_empty]
@[simp] theorem scalarPart_one {p q : ℕ} : scalarPart (1 : ClComplex p q) = 1 := by
  rw [scalarPart_eq_scalarTrace, CliffordAlgebra.scalarTrace_one]
@[simp] theorem scalarPart_algebraMap {p q : ℕ} (z : ℂ) :
    scalarPart (algebraMap ℂ (ClComplex p q) z) = z := by
  rw [scalarPart_eq_scalarTrace, CliffordAlgebra.scalarTrace_algebraMap]
theorem scalarPart_mul_comm {p q : ℕ} (a b : ClComplex p q) :
    scalarPart (a * b) = scalarPart (b * a) := by
  rw [scalarPart_eq_scalarTrace, scalarPart_eq_scalarTrace, CliffordAlgebra.scalarTrace_mul_comm]

private def realCliffordSignIsometry (p q : ℕ) :
    TauCeti.realCliffordForm p q →qᵢ TauCeti.realCliffordForm p q where
  toLinearMap :=
    { toFun := fun v i => TauCeti.realCliffordWeight p q i * v i
      map_add' := fun u v => by ext i; simp [mul_add]
      map_smul' := fun r v => by ext i; simp [mul_left_comm] }
  map_app' v := by
    change TauCeti.realCliffordForm p q (fun i => TauCeti.realCliffordWeight p q i * v i) = _
    simp only [TauCeti.realCliffordForm_apply]; refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (TauCeti.realCliffordWeight p q i * v i * v i) *
      TauCeti.realCliffordWeight_mul_self p q i

private noncomputable def signAut {p q : ℕ} : ClComplex p q →ₐ[ℂ] ClComplex p q :=
  CliffordAlgebra.map ((realCliffordSignIsometry p q).baseChange ℂ)
private theorem signAut_clRealGen {p q : ℕ} (i : Fin (p + q)) :
    signAut (clRealGen (p := p) (q := q) i) =
      (TauCeti.realCliffordWeight p q i : ℂ) • clRealGen i := by
  let ei : Fin (p + q) → ℝ := Pi.single i 1
  have hsingle : realCliffordSignIsometry p q ei = TauCeti.realCliffordWeight p q i • ei := by
    ext k; change TauCeti.realCliffordWeight p q k * ei k = _
    simp only [ei, Pi.smul_apply, smul_eq_mul, Pi.single_apply]; split_ifs with hki <;> simp [hki]
  rw [signAut, clRealGen, show (Pi.single i 1 : Fin (p + q) → ℝ) = ei from rfl,
    CliffordAlgebra.map_apply_ι, QuadraticMap.Isometry.baseChange_tmul, hsingle,
    ← TensorProduct.smul_tmul, Complex.real_smul, ← smul_eq_mul, ← TensorProduct.smul_tmul',
    map_smul]
private theorem signAut_signAut {p q : ℕ} (a : ClComplex p q) : signAut (signAut a) = a :=
  clComplex_induction (P := fun a => signAut (signAut a) = a) (fun z => by simp [AlgHom.commutes])
    (fun i => by rw [signAut_clRealGen, map_smul, signAut_clRealGen, smul_smul,
      ← Complex.ofReal_mul, TauCeti.realCliffordWeight_mul_self, Complex.ofReal_one, one_smul])
    (fun x y hx hy => by rw [map_add, map_add, hx, hy])
    (fun x y hx hy => by rw [map_mul, map_mul, hx, hy]) a
private theorem signAut_complexConj {p q : ℕ} (a : ClComplex p q) :
    signAut (CliffordAlgebra.complexConj (TauCeti.realCliffordForm p q) a) =
      CliffordAlgebra.complexConj (TauCeti.realCliffordForm p q) (signAut a) :=
  clComplex_induction (P := fun a =>
      signAut (CliffordAlgebra.complexConj (TauCeti.realCliffordForm p q) a) =
        CliffordAlgebra.complexConj (TauCeti.realCliffordForm p q) (signAut a))
    (fun z => by simp [AlgHom.commutes])
    (fun i => by
      rw [clRealGen, CliffordAlgebra.complexConj_ι_tmul, map_one, ← clRealGen, signAut_clRealGen,
        CliffordAlgebra.complexConj_smul, Complex.conj_ofReal, clRealGen,
        CliffordAlgebra.complexConj_ι_tmul, map_one, ← clRealGen])
    (fun x y hx hy => by rw [map_add, map_add, map_add, map_add, hx, hy])
    (fun x y hx hy => by rw [map_mul, map_mul, map_mul, map_mul, hx, hy]) a

/-- Conjugate-linear involutive anti-automorphism $\mathbf{a} \mapsto \mathbf{a}^\dagger$. -/
noncomputable def dagConj {p q : ℕ} : ClComplex p q →ₗ⋆[ℂ] ClComplex p q where
  toFun a := CliffordAlgebra.complexConj (TauCeti.realCliffordForm p q)
    (CliffordAlgebra.reverse (signAut a))
  map_add' a b := by simp
  map_smul' z a := by simp

theorem dagConj_mul {p q : ℕ} (a b : ClComplex p q) :
    dagConj (a * b) = dagConj b * dagConj a := by simp [dagConj]
@[simp] theorem dagConj_one {p q : ℕ} : dagConj (1 : ClComplex p q) = 1 := by simp [dagConj]
@[simp] theorem dagConj_algebraMap {p q : ℕ} (z : ℂ) :
    dagConj (algebraMap ℂ (ClComplex p q) z) = algebraMap ℂ (ClComplex p q) (starRingEnd ℂ z) := by
  simp [dagConj]
@[simp] theorem dagConj_dagConj {p q : ℕ} (a : ClComplex p q) : dagConj (dagConj a) = a := by
  change CliffordAlgebra.complexConj _ (CliffordAlgebra.reverse
    (signAut (CliffordAlgebra.complexConj _ (CliffordAlgebra.reverse (signAut a))))) = a
  rw [signAut_complexConj, CliffordAlgebra.complexConj_reverse,
    CliffordAlgebra.complexConj_complexConj, signAut, CliffordAlgebra.map_reverse,
    CliffordAlgebra.reverse_reverse]; exact signAut_signAut a

private theorem dagConj_clRealGen {p q : ℕ} (i : Fin (p + q)) :
    dagConj (clRealGen (p := p) (q := q) i) =
      (TauCeti.realCliffordWeight p q i : ℂ) • clRealGen i := by
  change CliffordAlgebra.complexConj _ (CliffordAlgebra.reverse (signAut (clRealGen i))) = _
  rw [signAut_clRealGen, map_smul, clRealGen, CliffordAlgebra.reverse_ι,
    CliffordAlgebra.complexConj_smul, Complex.conj_ofReal, CliffordAlgebra.complexConj_ι_tmul,
    map_one]
private theorem dagConj_clRealGen_mul_self {p q : ℕ} (i : Fin (p + q)) :
    dagConj (clRealGen (p := p) (q := q) i) * clRealGen i = 1 := by
  rw [dagConj_clRealGen, smul_mul_assoc, clRealGen_mul_self,
    IsScalarTower.algebraMap_apply ℝ ℂ, Algebra.algebraMap_eq_smul_one, Complex.coe_algebraMap,
    smul_smul, ← Complex.ofReal_mul, TauCeti.realCliffordWeight_mul_self, Complex.ofReal_one,
    one_smul]

theorem dagConj_eGen_neg {n : ℕ} {j : Fin (2 * n + 2)} (hj : (j : ℕ) ≤ n) :
    dagConj (eGen n j) = -eGen n j := by
  rw [eGen, dagConj_clRealGen, TauCeti.realCliffordWeight_of_le (by simp; split_ifs <;> omega)]
  simp
theorem dagConj_eGen_pos {n : ℕ} {j : Fin (2 * n + 2)} (hj : n + 1 ≤ (j : ℕ)) :
    dagConj (eGen n j) = eGen n j := by
  rw [eGen, dagConj_clRealGen, TauCeti.realCliffordWeight_of_lt (by simp; split_ifs <;> omega)]
  simp

/-- Recursive blade formula for $\dagger$-conjugation on any product of generators. -/
theorem dagConj_smul_prod_eGen (n : ℕ) (a : ℂ) (l : List (Fin (2 * n + 2))) :
    dagConj (a • (l.map (eGen n)).prod) =
      starRingEnd ℂ a • (l.reverse.map (fun j => dagConj (eGen n j))).prod := by
  rw [dagConj.map_smulₛₗ]; congr 1; induction l with
  | nil => simp
  | cons j tl ih =>
    rw [List.map_cons, List.prod_cons, dagConj_mul, ih, List.reverse_cons, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton]

@[simp] theorem dagConj_wittF (n : ℕ) : dagConj (wittF n) = wittFDag n := by
  rw [wittF, wittFDag, dagConj.map_smulₛₗ, map_add, dagConj_eGen_pos (by dsimp; omega),
    dagConj_eGen_neg (by dsimp; omega), ← sub_eq_add_neg, map_inv₀, map_ofNat]
@[simp] theorem dagConj_wittFDag (n : ℕ) : dagConj (wittFDag n) = wittF n := by
  rw [← dagConj_wittF, dagConj_dagConj]
@[simp] theorem dagConj_wittF_mul_wittFDag (n : ℕ) :
    dagConj (wittF n * wittFDag n) = wittF n * wittFDag n := by
  rw [dagConj_mul, dagConj_wittFDag, dagConj_wittF]
@[simp] theorem dagConj_wittFDag_mul_wittF (n : ℕ) :
    dagConj (wittFDag n * wittF n) = wittFDag n * wittF n := by
  rw [dagConj_mul, dagConj_wittF, dagConj_wittFDag]

/-- The spatial subalgebra embedding intertwines $\dagger$-conjugation. -/
theorem dagConj_embedSpatial (n : ℕ) (a : ClComplex n n) :
    dagConj (embedSpatial n a) = embedSpatial n (dagConj a) :=
  clComplex_induction (P := fun a => dagConj (embedSpatial n a) = embedSpatial n (dagConj a))
    (fun z => by rw [AlgHom.commutes, dagConj_algebraMap, dagConj_algebraMap, AlgHom.commutes])
    (fun k => by
      rw [embedSpatial_clRealGen, dagConj_clRealGen, dagConj_clRealGen, map_smul,
        embedSpatial_clRealGen]; congr 2; by_cases hk : (k : ℕ) < n
      · rw [TauCeti.realCliffordWeight_of_lt hk,
          TauCeti.realCliffordWeight_of_lt (by simp [hk]; omega)]
      · rw [TauCeti.realCliffordWeight_of_le (not_lt.mp hk),
          TauCeti.realCliffordWeight_of_le (by simp [hk]; omega)])
    (fun x y hx hy => by rw [map_add, map_add, map_add, map_add, hx, hy])
    (fun x y hx hy => by rw [map_mul, dagConj_mul, dagConj_mul, map_mul, hx, hy]) a

private theorem clBladeBasis_eq_prod (p q : ℕ) (J : Finset (Fin (p + q))) :
    clBladeBasis p q J = ((J.sort (· ≤ ·)).map (clRealGen (p := p) (q := q))).prod := by
  have hb := QuadraticForm.isOrthoᵢ_associated_baseChange (A := ℂ)
    (TauCeti.isOrthoᵢ_associated_realCliffordForm p q)
  rw [clBladeBasis, CliffordAlgebra.basis_eq_prod_map_sort hb, List.map_map]
  congr 2; ext i; simp [clRealGen, Module.Basis.baseChange_apply, Pi.basisFun_apply]

private theorem repr_signAut_clBladeBasis {p q : ℕ} (a : ClComplex p q)
    (J : Finset (Fin (p + q))) :
    (clBladeBasis p q).repr (signAut a) J =
      (∏ i ∈ J, (TauCeti.realCliffordWeight p q i : ℂ)) * (clBladeBasis p q).repr a J := by
  have hblade (K : Finset (Fin (p + q))) : signAut (clBladeBasis p q K) =
      (∏ i ∈ K, (TauCeti.realCliffordWeight p q i : ℂ)) • clBladeBasis p q K := by
    rw [clBladeBasis_eq_prod, map_list_prod]
    have hmap (l : List (Fin (p + q))) :
        ((l.map (clRealGen (p := p) (q := q))).map signAut).prod =
          ((l.map fun i => (TauCeti.realCliffordWeight p q i : ℂ)).prod) •
            (l.map (clRealGen (p := p) (q := q))).prod := by
      induction l with
      | nil => simp
      | cons i tl ih =>
        simp only [List.map_cons, List.prod_cons, signAut_clRealGen, ih, smul_mul_smul_comm]
    rw [hmap, ← List.prod_toFinset _ (K.sort_nodup _), Finset.sort_toFinset]
  rw [← Module.Basis.coord_apply]; conv_lhs => rw [← (clBladeBasis p q).sum_repr a]
  rw [map_sum, map_sum]; simp only [map_smul, hblade, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single J (fun K _ hK => by simp [hK]) (by simp)]; simp [mul_comm]

/-- Coordinate expansion of $[\mathbf{a}^\dagger \mathbf{b}]_0$ on `clBladeBasis p q`. -/
theorem scalarPart_dagConj_mul {p q : ℕ} (a b : ClComplex p q) :
    scalarPart (dagConj a * b) =
      ∑ J : Finset (Fin (p + q)),
        starRingEnd ℂ ((clBladeBasis p q).repr a J) * (clBladeBasis p q).repr b J := by
  rw [scalarPart_eq_scalarTrace]
  change CliffordAlgebra.scalarTrace _
    (CliffordAlgebra.complexConj (TauCeti.realCliffordForm p q)
      (CliffordAlgebra.reverse (signAut a)) * b) = _
  rw [CliffordAlgebra.scalarTrace_complexConj_reverse_mul
    (TauCeti.isOrthoᵢ_associated_realCliffordForm p q) (signAut a) b]
  change ((clBladeBasis p q).repr (signAut a)).sum
    (fun J z => conj z * (((∏ i ∈ J, TauCeti.realCliffordForm p q (Pi.basisFun ℝ _ i) : ℝ) : ℂ) *
      (clBladeBasis p q).repr b J)) = _
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]; refine Finset.sum_congr rfl fun J _ => ?_
  rw [repr_signAut_clBladeBasis,
    show (∏ i ∈ J, TauCeti.realCliffordForm p q (Pi.basisFun ℝ (Fin (p + q)) i) : ℝ) =
      ∏ i ∈ J, TauCeti.realCliffordWeight p q i from
      Finset.prod_congr rfl fun i _ => by simp [Pi.basisFun_apply], map_mul, map_prod]
  have hsq : (∏ i ∈ J, (TauCeti.realCliffordWeight p q i : ℂ)) *
      (∏ i ∈ J, (TauCeti.realCliffordWeight p q i : ℂ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by exact_mod_cast TauCeti.realCliffordWeight_mul_self p q i
  simp only [Complex.conj_ofReal, Complex.ofReal_prod]
  linear_combination conj ((clBladeBasis p q).repr a J) * (clBladeBasis p q).repr b J * hsq

theorem scalarPart_dagConj_mul_self_eq_sum_normSq {p q : ℕ} (a : ClComplex p q) :
    scalarPart (dagConj a * a) =
      ((∑ J : Finset (Fin (p + q)), Complex.normSq ((clBladeBasis p q).repr a J) : ℝ) : ℂ) := by
  rw [scalarPart_dagConj_mul, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun J _ => by rw [mul_comm, Complex.mul_conj]
theorem scalarPart_dagConj_mul_self_comm {p q : ℕ} (a : ClComplex p q) :
    scalarPart (dagConj a * a) = scalarPart (a * dagConj a) := scalarPart_mul_comm (dagConj a) a
@[simp] theorem scalarPart_dagConj_mul_self_im {p q : ℕ} (a : ClComplex p q) :
    (scalarPart (dagConj a * a)).im = 0 := by
  rw [scalarPart_dagConj_mul_self_eq_sum_normSq, Complex.ofReal_im]
theorem scalarPart_dagConj_mul_self_re_nonneg {p q : ℕ} (a : ClComplex p q) :
    0 ≤ (scalarPart (dagConj a * a)).re := by
  rw [scalarPart_dagConj_mul_self_eq_sum_normSq, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
@[simp] theorem scalarPart_dagConj_mul_self_eq_zero {p q : ℕ} {a : ClComplex p q} :
    scalarPart (dagConj a * a) = 0 ↔ a = 0 := by
  rw [scalarPart_dagConj_mul_self_eq_sum_normSq, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, Complex.normSq_eq_zero]
  exact ⟨fun h => (clBladeBasis p q).repr.injective (by ext J; simp [h J]), fun h _ => by simp [h]⟩

/-- Complex inner-product-space core on `ClComplex p q` from $[\mathbf{a}^\dagger \mathbf{b}]_0$. -/
@[instance_reducible]
noncomputable def clComplexInnerCore (p q : ℕ) : InnerProductSpace.Core ℂ (ClComplex p q) where
  inner a b := scalarPart (dagConj a * b)
  conj_inner_symm a b := by
    rw [scalarPart_dagConj_mul, scalarPart_dagConj_mul, map_sum]
    exact Finset.sum_congr rfl fun J _ => by
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  re_inner_nonneg := scalarPart_dagConj_mul_self_re_nonneg
  add_left _ _ _ := by simp [add_mul]
  smul_left a b z := by rw [dagConj.map_smulₛₗ, smul_mul_assoc, map_smul, smul_eq_mul]
  definite _ ha := scalarPart_dagConj_mul_self_eq_zero.mp ha

/-- Scoped `NormedAddCommGroup` structure on `ClComplex p q`. -/
noncomputable scoped instance instNormedAddCommGroupClComplex (p q : ℕ) :
    NormedAddCommGroup (ClComplex p q) := (clComplexInnerCore p q).toNormedAddCommGroup
/-- Scoped complex `InnerProductSpace` structure on `ClComplex p q`. -/
noncomputable scoped instance instInnerProductSpaceClComplex (p q : ℕ) :
    InnerProductSpace ℂ (ClComplex p q) := InnerProductSpace.ofCore (clComplexInnerCore p q).toCore
/-- Scoped real `NormedSpace` structure on `ClComplex p q`. -/
noncomputable scoped instance instNormedSpaceRealClComplex (p q : ℕ) :
    NormedSpace ℝ (ClComplex p q) where
  norm_smul_le r a := by
    rw [Algebra.smul_def' r a, IsScalarTower.algebraMap_apply ℝ ℂ (ClComplex p q) r,
      ← Algebra.smul_def' (algebraMap ℝ ℂ r) a, norm_smul, Complex.coe_algebraMap,
      Complex.norm_real]
/-- Scoped multiplicative norm for the real scalar action on `ClComplex p q`. -/
scoped instance instNormSMulClassRealClComplex (p q : ℕ) : NormSMulClass ℝ (ClComplex p q) where
  norm_smul r a := by
    have h : (r • (1 : ℂ)) • a = r • a := by rw [smul_assoc, one_smul]
    rw [← h, Complex.real_smul, mul_one, norm_smul, Complex.norm_real]
/-- Scoped bounded real scalar action on `ClComplex p q`. -/
scoped instance instIsBoundedSMulRealClComplex (p q : ℕ) : IsBoundedSMul ℝ (ClComplex p q) where
  dist_smul_pair' r x y := by
    have hx : (r : ℂ) • x = r • x := by simpa [Complex.real_smul] using smul_assoc r (1 : ℂ) x
    have hy : (r : ℂ) • y = r • y := by simpa [Complex.real_smul] using smul_assoc r (1 : ℂ) y
    rw [← hx, ← hy]
    exact (dist_smul_pair (r : ℂ) x y).trans_eq (by simp [dist_zero_right, Complex.norm_real])
  dist_pair_smul' r₁ r₂ x := by
    have h1 : (r₁ : ℂ) • x = r₁ • x := by simpa [Complex.real_smul] using smul_assoc r₁ (1 : ℂ) x
    have h2 : (r₂ : ℂ) • x = r₂ • x := by simpa [Complex.real_smul] using smul_assoc r₂ (1 : ℂ) x
    rw [← h1, ← h2]
    exact (dist_pair_smul (r₁ : ℂ) (r₂ : ℂ) x).trans_eq
      (by simp [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real])
/-- Scoped completeness of finite-dimensional `ClComplex p q`. -/
scoped instance instCompleteSpaceClComplex (p q : ℕ) : CompleteSpace (ClComplex p q) :=
  FiniteDimensional.completeSpace ℂ (ClComplex p q)

theorem norm_clComplex_eq {p q : ℕ} (a : ClComplex p q) :
    ‖a‖ = Real.sqrt (scalarPart (dagConj a * a)).re := (rfl)
theorem inner_clComplex_eq {p q : ℕ} (a b : ClComplex p q) :
    @inner ℂ (ClComplex p q) _ a b = scalarPart (dagConj a * b) := (rfl)
theorem norm_sq_clComplex_eq {p q : ℕ} (a : ClComplex p q) :
    ‖a‖ ^ 2 = ∑ J : Finset (Fin (p + q)), ‖(clBladeBasis p q).repr a J‖ ^ 2 := by
  rw [norm_clComplex_eq, Real.sq_sqrt (scalarPart_dagConj_mul_self_re_nonneg a),
    scalarPart_dagConj_mul_self_eq_sum_normSq, Complex.ofReal_re]
  exact Finset.sum_congr rfl fun J _ => Complex.normSq_eq_norm_sq _
@[simp] theorem norm_dagConj {p q : ℕ} (a : ClComplex p q) : ‖dagConj a‖ = ‖a‖ := by
  rw [norm_clComplex_eq, norm_clComplex_eq, dagConj_dagConj, scalarPart_mul_comm]

private theorem norm_clBladeBasis_mul {p q : ℕ} (J : Finset (Fin (p + q))) (b : ClComplex p q) :
    ‖clBladeBasis p q J * b‖ = ‖b‖ := by
  have h1 : dagConj (clBladeBasis p q J) * clBladeBasis p q J = 1 := by
    rw [clBladeBasis_eq_prod]; generalize J.sort (· ≤ ·) = l; induction l with
    | nil => simp
    | cons i tl ih =>
      rw [List.map_cons, List.prod_cons, dagConj_mul, mul_assoc,
        ← mul_assoc (dagConj (clRealGen i)), dagConj_clRealGen_mul_self, one_mul, ih]
  rw [norm_clComplex_eq, norm_clComplex_eq, dagConj_mul, mul_assoc,
    ← mul_assoc (dagConj (clBladeBasis p q J)), h1, one_mul]
@[simp] theorem norm_eGen (n : ℕ) (j : Fin (2 * n + 2)) : ‖eGen n j‖ = 1 := by
  rw [norm_clComplex_eq, eGen, dagConj_clRealGen_mul_self, scalarPart_one, Complex.one_re,
    Real.sqrt_one]

/-- Submultiplicative bound on Clifford multiplication in `ClComplex p q`. -/
theorem norm_mul_le {p q : ℕ} (a b : ClComplex p q) :
    ‖a * b‖ ≤ Real.sqrt (2 ^ (p + q)) * ‖a‖ * ‖b‖ := by
  conv_lhs => rw [← (clBladeBasis p q).sum_repr a]
  rw [Finset.sum_mul]; refine (norm_sum_le (Finset.univ : Finset (Finset (Fin (p + q)))) _).trans ?_
  rw [show ∑ J : Finset (Fin (p + q)), ‖(clBladeBasis p q).repr a J • clBladeBasis p q J * b‖ =
      (∑ J : Finset (Fin (p + q)), ‖(clBladeBasis p q).repr a J‖) * ‖b‖ by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun J _ => by rw [smul_mul_assoc, norm_smul, norm_clBladeBasis_mul]]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg b)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Finset (Fin (p + q))))
    (fun J => ‖(clBladeBasis p q).repr a J‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin, nsmul_eq_mul, ← norm_sq_clComplex_eq a] at hcs
  rw [Real.sqrt_sq (norm_nonneg a), mul_comm] at hcs; exact_mod_cast hcs

/-- Multiplication on `ClComplex p q` is a bounded $\mathbb{C}$-bilinear map. -/
theorem isBoundedBilinearMap_clComplex_mul (p q : ℕ) :
    IsBoundedBilinearMap ℂ (fun x : ClComplex p q × ClComplex p q => x.1 * x.2) where
  add_left := add_mul; smul_left := smul_mul_assoc; add_right := mul_add
  smul_right := mul_smul_comm
  bound := ⟨max 1 (Real.sqrt (2 ^ (p + q))), by positivity, fun x y => by
    nlinarith [norm_mul_le x y, le_max_right 1 (Real.sqrt (2 ^ (p + q))),
      mul_nonneg (norm_nonneg x) (norm_nonneg y)]⟩

/-- Scoped continuity of Clifford multiplication on `ClComplex p q`. -/
scoped instance instContinuousMulClComplex (p q : ℕ) : ContinuousMul (ClComplex p q) :=
  ⟨(isBoundedBilinearMap_clComplex_mul p q).continuous⟩

private theorem scalarPart_prod_clRealGen_cons {p q : ℕ} (i : Fin (p + q)) (tl : List (Fin (p + q)))
    (hi : i ∉ tl) : scalarPart (((i :: tl).map (clRealGen (p := p) (q := q))).prod) = 0 := by
  rw [scalarPart_eq_scalarTrace, show ((i :: tl).map (clRealGen (p := p) (q := q))) =
    (([] ++ ((1 : ℂ) ⊗ₜ[ℝ] Pi.single i (1 : ℝ)) ::
      tl.map (fun m => (1 : ℂ) ⊗ₜ[ℝ] Pi.single m (1 : ℝ))).map
      (CliffordAlgebra.ι ((TauCeti.realCliffordForm p q).baseChange ℂ))) by
    simp [clRealGen, List.map_map, Function.comp_def]]
  refine CliffordAlgebra.scalarTrace_prod_map_ι_append_cons_eq_zero fun x hx => ?_
  simp only [List.nil_append, List.mem_map] at hx
  obtain ⟨m, hm, rfl⟩ := hx; exact isOrtho_baseChange_single (fun h => hi (h ▸ hm))

private theorem scalarPart_embedSpatial (n : ℕ) (a : ClComplex n n) :
    scalarPart (embedSpatial n a) = scalarPart a := by
  conv_lhs => rw [← (clBladeBasis n n).sum_repr a]
  conv_rhs => rw [← (clBladeBasis n n).sum_repr a]
  rw [map_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, map_smul, map_smul]; congr 1
  rw [clBladeBasis_eq_prod, map_list_prod, List.map_map,
    show (embedSpatial n ∘ clRealGen (p := n) (q := n)) =
      (clRealGen (p := n + 1) (q := n + 1)) ∘ spatialCoordEmbed n from
      funext (embedSpatial_clRealGen n), ← List.map_map]
  have hnd := J.sort_nodup (· ≤ ·); revert hnd; generalize J.sort (· ≤ ·) = l; intro hnd
  cases l with
  | nil => simp
  | cons k tl =>
    obtain ⟨hk, _⟩ := List.nodup_cons.mp hnd
    have hk' : spatialCoordEmbed n k ∉ tl.map (spatialCoordEmbed n) := by
      rw [List.mem_map]; rintro ⟨m, hm, heq⟩; exact hk ((spatialCoordEmbed n).injective heq ▸ hm)
    rw [List.map_cons, scalarPart_prod_clRealGen_cons _ _ hk',
      scalarPart_prod_clRealGen_cons _ _ hk]

/-- The spatial subalgebra embedding `embedSpatial n` is an isometry. -/
@[simp] theorem norm_embedSpatial (n : ℕ) (a : ClComplex n n) : ‖embedSpatial n a‖ = ‖a‖ := by
  rw [norm_clComplex_eq, norm_clComplex_eq, dagConj_embedSpatial, ← map_mul,
    scalarPart_embedSpatial]

private theorem scalarPart_wittF_mul_embedSpatial (n : ℕ) (a : ClComplex n n) :
    scalarPart (wittF n * embedSpatial n a) = 0 := by
  calc scalarPart (wittF n * embedSpatial n a)
      = scalarPart ((wittF n * wittFDag n * wittF n) * embedSpatial n a) := by
        rw [wittF_mul_wittFDag_mul_wittF_assoc]
    _ = scalarPart ((wittF n * embedSpatial n a) * (wittF n * wittFDag n)) := by
        rw [mul_assoc (wittF n * wittFDag n), scalarPart_mul_comm]
    _ = scalarPart (wittF n * (wittF n * (wittFDag n * embedSpatial n a))) := by
        rw [mul_assoc (wittF n), embedSpatial_mul_wittF_mul_wittFDag]; simp only [mul_assoc]
    _ = 0 := by rw [← mul_assoc (wittF n), wittF_sq, zero_mul, map_zero]

private theorem scalarPart_wittFDag_mul_embedSpatial (n : ℕ) (a : ClComplex n n) :
    scalarPart (wittFDag n * embedSpatial n a) = 0 := by
  calc scalarPart (wittFDag n * embedSpatial n a)
      = scalarPart ((wittFDag n * (wittF n * wittFDag n)) * embedSpatial n a) := by
        rw [wittFDag_mul_wittF_mul_wittFDag]
    _ = scalarPart ((wittF n * wittFDag n) * (wittFDag n * embedSpatial n a)) := by
        rw [mul_assoc (wittFDag n) (wittF n * wittFDag n), ← embedSpatial_mul_wittF_mul_wittFDag,
          ← mul_assoc (wittFDag n), scalarPart_mul_comm]
    _ = scalarPart (wittF n * ((wittFDag n * wittFDag n) * embedSpatial n a)) := by
        simp only [mul_assoc]
    _ = 0 := by rw [wittFDag_sq, zero_mul, mul_zero, map_zero]

private theorem involute_clRealGen {p q : ℕ} (i : Fin (p + q)) :
    CliffordAlgebra.involute (clRealGen (p := p) (q := q) i) = -clRealGen i :=
  CliffordAlgebra.involute_ι _

private theorem scalarPart_wittProj_mul_embedSpatial (n : ℕ) (a : ClComplex n n) :
    scalarPart (wittF n * wittFDag n * embedSpatial n a) = (2 : ℂ)⁻¹ * scalarPart a ∧
      scalarPart (wittFDag n * wittF n * embedSpatial n a) = (2 : ℂ)⁻¹ * scalarPart a := by
  have hinv_map (u : ClComplex n n) :
      CliffordAlgebra.involute (embedSpatial n u) = embedSpatial n (CliffordAlgebra.involute u) :=
    clComplex_induction (P := fun u => CliffordAlgebra.involute (embedSpatial n u) =
        embedSpatial n (CliffordAlgebra.involute u)) (fun z => by simp [AlgHom.commutes])
      (fun k => by rw [embedSpatial_clRealGen, involute_clRealGen, involute_clRealGen, map_neg,
        embedSpatial_clRealGen])
      (fun x y hx hy => by rw [map_add, map_add, map_add, map_add, hx, hy])
      (fun x y hx hy => by rw [map_mul, map_mul, map_mul, map_mul, hx, hy]) u
  have heq : scalarPart (wittF n * wittFDag n * embedSpatial n a) =
      scalarPart (wittFDag n * wittF n * embedSpatial n a) := by
    calc scalarPart (wittF n * wittFDag n * embedSpatial n a)
        = scalarPart ((wittFDag n * embedSpatial n a) * wittF n) := by
          rw [mul_assoc (wittF n), scalarPart_mul_comm]
      _ = scalarPart (wittFDag n * wittF n * embedSpatial n (CliffordAlgebra.involute a)) := by
          rw [mul_assoc (wittFDag n), embedSpatial_mul_wittF, ← mul_assoc]
      _ = scalarPart (CliffordAlgebra.involute
            (wittFDag n * wittF n * embedSpatial n (CliffordAlgebra.involute a))) := by
          rw [scalarPart_eq_scalarTrace, ← CliffordAlgebra.scalarTrace_involute,
            ← scalarPart_eq_scalarTrace]
      _ = scalarPart (wittFDag n * wittF n * embedSpatial n a) := by
          have hf : CliffordAlgebra.involute (wittF n) = -wittF n := by
            rw [wittF, map_smul, map_add, eGen, eGen, involute_clRealGen, involute_clRealGen,
              ← neg_add, smul_neg]
          have hfd : CliffordAlgebra.involute (wittFDag n) = -wittFDag n := by
            rw [wittFDag, map_smul, map_sub, eGen, eGen, involute_clRealGen, involute_clRealGen,
              neg_sub_neg, ← neg_sub, smul_neg]
          congr 1
          rw [map_mul, map_mul, hfd, hf, neg_mul_neg, hinv_map, CliffordAlgebra.involute_involute]
  have hsum := congrArg (fun x => scalarPart (x * embedSpatial n a)) (wittF_mul_wittFDag_add n)
  rw [add_mul, one_mul, map_add, heq, scalarPart_embedSpatial] at hsum
  exact ⟨by rw [heq]; linear_combination (2 : ℂ)⁻¹ * hsum,
    by linear_combination (2 : ℂ)⁻¹ * hsum⟩

/-- Exact squared-norm Parseval identity for the four-component Witt ansatz decomposition. -/
theorem norm_sq_wittComp (n : ℕ) (Ψ : ClComplex (n + 1) (n + 1)) :
    ‖Ψ‖ ^ 2 = 2⁻¹ * (‖wittComp n 0 Ψ‖ ^ 2 + ‖wittComp n 1 Ψ‖ ^ 2 +
      ‖wittComp n 2 Ψ‖ ^ 2 + ‖wittComp n 0 Ψ + wittComp n 3 Ψ‖ ^ 2) := by
  set c0 := wittComp n 0 Ψ; set c1 := wittComp n 1 Ψ
  set c2 := wittComp n 2 Ψ; set c3 := wittComp n 3 Ψ
  set p := wittFDag n * wittF n; set q := wittF n * wittFDag n
  have hpq : q + p = 1 := wittF_mul_wittFDag_add n
  have hpq0 : p * q = 0 := by dsimp [p, q]; rw [← mul_assoc, wittFDag_mul_wittF_mul_wittF, zero_mul]
  have hqp0 : q * p = 0 := by
    dsimp [p, q]; rw [← mul_assoc, wittF_mul_wittFDag_mul_wittFDag, zero_mul]
  have hp2 : p * p = p := by
    have h := congrArg (p * ·) hpq; rwa [mul_add, mul_one, hpq0, zero_add] at h
  have hq2 : q * q = q := by
    have h := congrArg (q * ·) hpq; rwa [mul_add, mul_one, hqp0, add_zero] at h
  have hp_comm (u : ClComplex n n) : embedSpatial n u * p = p * embedSpatial n u :=
    add_left_cancel (a := q * embedSpatial n u) <| by
      calc q * embedSpatial n u + embedSpatial n u * p
          = embedSpatial n u * (q + p) := by rw [mul_add, embedSpatial_mul_wittF_mul_wittFDag]
        _ = (q + p) * embedSpatial n u := by rw [hpq, mul_one, one_mul]
        _ = q * embedSpatial n u + p * embedSpatial n u := add_mul q p _
  set t0 := p * embedSpatial n c0; set t1 := wittF n * embedSpatial n c1
  set t2 := wittFDag n * embedSpatial n c2; set t3 := q * embedSpatial n (c0 + c3)
  have hdecomp : Ψ = (t0 + t3) + (t1 + t2) := by
    conv_lhs => rw [wittAnsatz_eq n Ψ]
    nth_rewrite 1 [show embedSpatial n c0 = (q + p) * embedSpatial n c0 by rw [hpq, one_mul]]
    dsimp [t0, t1, t2, t3]; rw [add_mul, map_add, mul_add]; abel
  have horth {x y : ClComplex (n + 1) (n + 1)} (h : scalarPart (dagConj x * y) = 0) :
      ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), inner_clComplex_eq, h, map_zero, mul_zero, add_zero]
  have o03 : scalarPart (dagConj t0 * t3) = 0 := by
    dsimp [t0, t3]; rw [dagConj_mul, show dagConj p = p from dagConj_wittFDag_mul_wittF n,
      mul_assoc, ← mul_assoc p q, hpq0, zero_mul, mul_zero, map_zero]
  have o12 : scalarPart (dagConj t1 * t2) = 0 := by
    dsimp [t1, t2]; rw [dagConj_mul, dagConj_wittF, mul_assoc, ← mul_assoc (wittFDag n),
      wittFDag_sq, zero_mul, mul_zero, map_zero]
  have o_eo : scalarPart (dagConj (t0 + t3) * (t1 + t2)) = 0 := by
    rw [map_add, add_mul, mul_add, mul_add, map_add, map_add, map_add]
    have z01 : scalarPart (dagConj t0 * t1) = 0 := by
      dsimp [t0, t1, p]; rw [dagConj_mul, dagConj_wittFDag_mul_wittF, mul_assoc,
        ← mul_assoc (wittFDag n * wittF n), wittFDag_mul_wittF_mul_wittF, zero_mul, mul_zero,
        map_zero]
    have z02 : scalarPart (dagConj t0 * t2) = 0 := by
      dsimp [t0, t2, p]; rw [dagConj_mul, dagConj_embedSpatial, dagConj_wittFDag_mul_wittF,
        mul_assoc, ← mul_assoc (wittFDag n * wittF n),
        mul_assoc (wittFDag n) (wittF n) (wittFDag n), wittFDag_mul_wittF_mul_wittFDag,
        ← mul_assoc, embedSpatial_mul_wittFDag, mul_assoc, ← map_mul,
        scalarPart_wittFDag_mul_embedSpatial]
    have z31 : scalarPart (dagConj t3 * t1) = 0 := by
      dsimp [t3, t1, q]; rw [dagConj_mul, dagConj_embedSpatial, dagConj_wittF_mul_wittFDag,
        mul_assoc, ← mul_assoc (wittF n * wittFDag n), mul_assoc (wittF n) (wittFDag n) (wittF n),
        wittF_mul_wittFDag_mul_wittF, ← mul_assoc, embedSpatial_mul_wittF, mul_assoc, ← map_mul,
        scalarPart_wittF_mul_embedSpatial]
    have z32 : scalarPart (dagConj t3 * t2) = 0 := by
      dsimp [t3, t2, q]; rw [dagConj_mul, dagConj_wittF_mul_wittFDag, mul_assoc,
        ← mul_assoc (wittF n * wittFDag n), wittF_mul_wittFDag_mul_wittFDag, zero_mul, mul_zero,
        map_zero]
    rw [z01, z02, z31, z32]; norm_num
  have hsq_eq {x : ClComplex (n + 1) (n + 1)} {u : ClComplex n n}
      (h : scalarPart (dagConj x * x) = (2 : ℂ)⁻¹ * scalarPart (dagConj u * u)) :
      ‖x‖ ^ 2 = 2⁻¹ * ‖u‖ ^ 2 := by
    rw [norm_clComplex_eq, Real.sq_sqrt (scalarPart_dagConj_mul_self_re_nonneg _),
      norm_clComplex_eq (a := u), Real.sq_sqrt (scalarPart_dagConj_mul_self_re_nonneg _), h]; simp
  have hnorm_p (u : ClComplex n n) : ‖p * embedSpatial n u‖ ^ 2 = 2⁻¹ * ‖u‖ ^ 2 := hsq_eq <| by
    rw [dagConj_mul, dagConj_embedSpatial, show dagConj p = p from dagConj_wittFDag_mul_wittF n,
      mul_assoc (embedSpatial n (dagConj u)) p, ← mul_assoc p p, hp2, ← mul_assoc, hp_comm,
      mul_assoc, ← map_mul, (scalarPart_wittProj_mul_embedSpatial n _).2]
  have hnorm_q (u : ClComplex n n) : ‖q * embedSpatial n u‖ ^ 2 = 2⁻¹ * ‖u‖ ^ 2 := hsq_eq <| by
    rw [dagConj_mul, dagConj_embedSpatial, show dagConj q = q from dagConj_wittF_mul_wittFDag n,
      mul_assoc (embedSpatial n (dagConj u)) q, ← mul_assoc q q, hq2, ← mul_assoc,
      embedSpatial_mul_wittF_mul_wittFDag, mul_assoc, ← map_mul,
      (scalarPart_wittProj_mul_embedSpatial n _).1]
  have hn1 : ‖t1‖ ^ 2 = 2⁻¹ * ‖c1‖ ^ 2 := hsq_eq <| by
    dsimp [t1]; rw [dagConj_mul, dagConj_embedSpatial, dagConj_wittF, mul_assoc,
      ← mul_assoc (wittFDag n) (wittF n), show wittFDag n * wittF n = p from rfl, ← mul_assoc,
      hp_comm, mul_assoc, ← map_mul, (scalarPart_wittProj_mul_embedSpatial n _).2]
  have hn2 : ‖t2‖ ^ 2 = 2⁻¹ * ‖c2‖ ^ 2 := hsq_eq <| by
    dsimp [t2]; rw [dagConj_mul, dagConj_embedSpatial, dagConj_wittFDag, mul_assoc,
      ← mul_assoc (wittF n) (wittFDag n), ← mul_assoc, embedSpatial_mul_wittF_mul_wittFDag,
      mul_assoc, ← map_mul, (scalarPart_wittProj_mul_embedSpatial n _).1]
  rw [hdecomp, horth o_eo, horth o03, horth o12, hnorm_p c0, hnorm_q (c0 + c3), hn1, hn2]; ring

/-- Each Witt ansatz component is bounded in norm by $2 \|\Psi\|$. -/
theorem norm_wittComp_le (n : ℕ) (m : Fin 4) (Ψ : ClComplex (n + 1) (n + 1)) :
    ‖wittComp n m Ψ‖ ≤ 2 * ‖Ψ‖ := by
  have hsq := norm_sq_wittComp n Ψ; refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  fin_cases m <;> dsimp
  · nlinarith [sq_nonneg ‖wittComp n 1 Ψ‖, sq_nonneg ‖wittComp n 2 Ψ‖,
      sq_nonneg ‖wittComp n 0 Ψ + wittComp n 3 Ψ‖]
  · nlinarith [sq_nonneg ‖wittComp n 0 Ψ‖, sq_nonneg ‖wittComp n 2 Ψ‖,
      sq_nonneg ‖wittComp n 0 Ψ + wittComp n 3 Ψ‖]
  · nlinarith [sq_nonneg ‖wittComp n 0 Ψ‖, sq_nonneg ‖wittComp n 1 Ψ‖,
      sq_nonneg ‖wittComp n 0 Ψ + wittComp n 3 Ψ‖]
  · have htri : ‖wittComp n 3 Ψ‖ ≤ ‖wittComp n 0 Ψ + wittComp n 3 Ψ‖ + ‖wittComp n 0 Ψ‖ := by
      simpa using norm_sub_le (wittComp n 0 Ψ + wittComp n 3 Ψ) (wittComp n 0 Ψ)
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖wittComp n 0 Ψ + wittComp n 3 Ψ‖ - ‖wittComp n 0 Ψ‖),
      sq_nonneg ‖wittComp n 1 Ψ‖, sq_nonneg ‖wittComp n 2 Ψ‖]

/-- The Hilbert norm $\|\Psi\|$ is bounded by the sum of the norms of its four Witt components. -/
theorem norm_le_sum_norm_wittComp (n : ℕ) (Ψ : ClComplex (n + 1) (n + 1)) :
    ‖Ψ‖ ≤ ∑ m : Fin 4, ‖wittComp n m Ψ‖ := by
  rw [Fin.sum_univ_four]; refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hsq := norm_sq_wittComp n Ψ
  have hb := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (wittComp n 0 Ψ) (wittComp n 3 Ψ)) 2
  nlinarith [norm_nonneg (wittComp n 0 Ψ), norm_nonneg (wittComp n 1 Ψ),
    norm_nonneg (wittComp n 2 Ψ), norm_nonneg (wittComp n 3 Ψ), sq_nonneg ‖wittComp n 1 Ψ‖,
    sq_nonneg ‖wittComp n 2 Ψ‖, sq_nonneg ‖wittComp n 3 Ψ‖]

/-- The 1-vector generators $\mathbf{e}_0, \ldots, \mathbf{e}_{2n+1}$ are orthonormal. -/
theorem orthonormal_eGen (n : ℕ) : Orthonormal ℂ (eGen n) := by
  rw [orthonormal_iff_ite]; intro j k; rw [inner_clComplex_eq]; split_ifs with hjk
  · subst hjk; rw [eGen, dagConj_clRealGen_mul_self, scalarPart_one]
  · rw [eGen, eGen, dagConj_clRealGen, smul_mul_assoc, map_smul, scalarPart_eq_scalarTrace,
      clRealGen, clRealGen, CliffordAlgebra.scalarTrace_ι_mul_ι,
      QuadraticMap.associated_isOrtho.mpr
        (isOrtho_baseChange_single ((eGenIndexEquiv n).injective.ne hjk)), smul_zero]

/-- On complex 1-vectors $\sum_j c_j \mathbf{e}_j$, the $\dagger$-norm agrees with $\ell^2$. -/
theorem norm_sum_smul_eGen (n : ℕ) (c : Fin (2 * n + 2) → ℂ) :
    ‖∑ j : Fin (2 * n + 2), c j • eGen n j‖ = Real.sqrt (∑ j : Fin (2 * n + 2), ‖c j‖ ^ 2) := by
  have hsq : ‖∑ j : Fin (2 * n + 2), c j • eGen n j‖ ^ 2 = ∑ j : Fin (2 * n + 2), ‖c j‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), (orthonormal_eGen n).inner_sum c c Finset.univ]
    simp only [RCLike.re_to_complex, mul_comm (conj _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-! ### Non-Commutativity and Non-Scalar Counterexample for $\mathbf{a}^\dagger \mathbf{a}$ -/

/-- For $\mathbf{a} = \mathbf{e}_0 + \mathbf{e}_{n+1}$, $\mathbf{a}^\dagger \mathbf{a}$ neither
equals $\mathbf{a}\mathbf{a}^\dagger$ nor lies in $\mathbb{R} \cdot 1$. -/
theorem dagConj_mul_self_counterexample (n : ℕ) :
    let a : ClComplex (n + 1) (n + 1) := eGen n ⟨0, by omega⟩ + eGen n ⟨n + 1, by omega⟩
    dagConj a * a ≠ a * dagConj a ∧
      dagConj a * a ∉ Set.range (algebraMap ℝ (ClComplex (n + 1) (n + 1))) := by
  intro a; set e0 := eGen n ⟨0, by omega⟩; set ep := eGen n ⟨n + 1, by omega⟩
  have he0_sq : e0 * e0 = -1 := eGen_mul_self_of_le (by dsimp; omega)
  have hep_sq : ep * ep = 1 := eGen_mul_self_of_ge (by dsimp; omega)
  have hac : e0 * ep = -(ep * e0) := eq_neg_of_add_eq_zero_left
    (eGen_mul_add_mul_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega))
  have ha_def : a = e0 + ep := rfl
  have hdag : dagConj a = ep - e0 := by
    rw [ha_def, map_add, dagConj_eGen_neg (by dsimp; omega), dagConj_eGen_pos (by dsimp; omega)]
    abel
  have hprod1 : dagConj a * a = 2 + (2 : ℂ) • (ep * e0) := by
    rw [hdag, ha_def, sub_mul, mul_add, mul_add, he0_sq, hep_sq, hac, two_smul,
      ← one_add_one_eq_two]; abel
  have hprod2 : a * dagConj a = 2 - (2 : ℂ) • (ep * e0) := by
    rw [hdag, ha_def, add_mul, mul_sub, mul_sub, he0_sq, hep_sq, hac, two_smul,
      ← one_add_one_eq_two]; abel
  have hne0 : ep * e0 ≠ 0 := fun h0 => by
    have hn : ‖e0‖ = 1 := norm_eGen n ⟨0, by omega⟩
    rw [show e0 = 0 by rw [← one_mul e0, ← hep_sq, mul_assoc, h0, mul_zero], norm_zero] at hn
    norm_num at hn
  refine ⟨fun heq => ?_, fun ⟨r, hr⟩ => ?_⟩
  · rw [hprod1, hprod2] at heq
    have h4 : (4 : ℂ) • (ep * e0) = 0 := by
      calc (4 : ℂ) • (ep * e0)
          = (2 + (2 : ℂ) • (ep * e0)) - (2 - (2 : ℂ) • (ep * e0)) := by
            rw [show (4 : ℂ) = 2 + 2 by norm_num, add_smul]; abel
        _ = 0 := sub_eq_zero.mpr heq
    exact hne0 ((smul_eq_zero.mp h4).resolve_left (by norm_num))
  · have hsp_ep_e0 : scalarPart (ep * e0) = 0 := by
      have ho := orthonormal_iff_ite.mp (orthonormal_eGen n) ⟨n + 1, by omega⟩ ⟨0, by omega⟩
      rwa [ite_eq_right_iff.mpr (fun h => absurd h
        (fun h' => by have := congrArg Fin.val h'; dsimp at this; omega)),
        inner_clComplex_eq, dagConj_eGen_pos (by dsimp; omega)] at ho
    have hr_eq : (r : ℂ) = 2 := by
      have hs := congrArg scalarPart (hr.trans hprod1)
      rwa [IsScalarTower.algebraMap_apply ℝ ℂ, Complex.coe_algebraMap, scalarPart_algebraMap,
        map_add, ← map_ofNat (algebraMap ℂ (ClComplex (n + 1) (n + 1))) 2,
        scalarPart_algebraMap, map_smul, hsp_ep_e0, smul_zero, add_zero] at hs
    have h2 : (2 : ℂ) • (ep * e0) = 0 := by
      have h := hr.trans hprod1
      rw [IsScalarTower.algebraMap_apply ℝ ℂ, Complex.coe_algebraMap, hr_eq, map_ofNat] at h
      exact add_left_cancel (h.symm.trans (add_zero 2).symm)
    exact hne0 ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

end Papers.arxiv_2105_00355
