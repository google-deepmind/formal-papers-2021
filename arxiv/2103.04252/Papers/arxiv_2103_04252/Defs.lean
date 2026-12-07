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

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Papers.arxiv_2103_04252.QuadraticQuotient
public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic
import TauCeti.Algebra.BigOperators.AlternatingSum

/-!
# Vertex-Weighted Simplicial Complexes, Weighted Chain Complexes, and Quadratic Forms

Core definitions and foundational API for vertex-weighted simplicial complexes `(K, f, g)` from
Sections 1 and 3 (``) of Shiquan Ren and Chengyuan Wu, *Weighted Simplicial Complexes and
Weighted Analytic Torsions* (`arXiv:2103.04252v2`), proved under standard Lean axioms.

An abstract simplicial complex on a linearly ordered vertex type `V` is represented by its
canonical Mathlib carrier `PreAbstractSimplicialComplex V` (closed under nonempty subsets, without
forcing every ambient element of `V` to appear as a `0`-simplex so subcomplexes such as `K_g^×` and
`⊥` live on the same vertex type `V`). Given vertex weights `f g : V → ℝ`, we define:
- the support indicator `supportIndicator` (`ε : ℝ → ℝ`) and `weightIndicator` (`ε(f)`),
- the multiplicative simplex weight `simplexWeight f σ = ∏ v ∈ σ, f v`,
- the open star `openStar K v` and maximal `g`-nonvanishing subcomplex `nonvanishingSubcomplex K g`
  (`K_g^×`),
- ordered `n`-simplices `Simplex K n`, formal real `n`-chains `SimplicialChain K n`, the
  `f`-weighted boundary operator `weightedBoundary K f n` (`∂^f_{n+1}`), outgoing boundary
  `weightedOutBoundary K f n` (`∂^f_n`), and categorical chain complex `weightedChainComplex K f`,
- the `g`-weighted symmetric positive-semidefinite bilinear form `weightedChainForm K g n`
  (`⟨·, ·⟩_g`), its null subspace `chainNullSubspace K g n` (`N_n(K, g; ℝ)`), and the concrete
  `(f, g)`-weighted homology `WeightedHomology K f n` (`ker ∂^f_n ⧸ im ∂^f_{n+1}`) together with
  its categorical homology equivalence and inherited bilinear form `weightedHomologyForm K f g n`.

## Main declarations

- `Papers.arxiv_2103_04252.supportIndicator`, `Papers.arxiv_2103_04252.weightIndicator`
- `Papers.arxiv_2103_04252.simplexWeight`, `Papers.arxiv_2103_04252.openStar`,
  `Papers.arxiv_2103_04252.nonvanishingSubcomplex`
- `Papers.arxiv_2103_04252.Simplex`, `Papers.arxiv_2103_04252.SimplicialChain`
- `Papers.arxiv_2103_04252.weightedBoundary`, `Papers.arxiv_2103_04252.weightedOutBoundary`,
  `Papers.arxiv_2103_04252.weightedChainComplex`
- `Papers.arxiv_2103_04252.weightedChainForm`,
  `Papers.arxiv_2103_04252.isPosSemidef_weightedChainForm`,
  `Papers.arxiv_2103_04252.chainNullSubspace`
- `Papers.arxiv_2103_04252.WeightedHomology`,
  `Papers.arxiv_2103_04252.weightedChainComplexHomologyEquiv`,
  `Papers.arxiv_2103_04252.weightedHomologyForm`,
  `Papers.arxiv_2103_04252.isPosSemidef_weightedHomologyForm`,
  `Papers.arxiv_2103_04252.WeightedChainInnerSpace`,
  `Papers.arxiv_2103_04252.WeightedHomologyInnerSpace`

## Source correspondence

- `main.tex`:
  - Support indicator `ε` and `K^×_f` (line 142): `supportIndicator`, `weightIndicator`,
    `nonvanishingSubcomplex`.
  - Simplex weight `f(σ)` (lines 330–334): `simplexWeight`.
  - `f`-weighted boundary `∂^f_n`, ratio formula (``, ``), and
    `∂^f_n ∘ ∂^f_{n+1} = 0` (``, lines 338–362): `weightedBoundary`,
    `weightedBoundary_single_eq_sum_div`, `weightedBoundary_comp_weightedBoundary`,
    `weightedChainComplex`.
  - `g`-weighted quadratic form `⟨·, ·⟩_g` (``, lines 366–387), null subspace
    `N_n(K, g; ℝ)` (lines 401–406), and open star (lines 419–422): `weightedChainForm`,
    `chainNullSubspace`, `openStar`.
  - `(f, g)`-weighted homology `H_n(K, f, g; ℝ)` and its induced form (``,
    lines 384–397): `WeightedHomology`, `weightedHomologyForm`,
    `isPosSemidef_weightedHomologyForm`.

## Formalization Notes

None in these foundational definitions.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_04252

open CategoryTheory Finsupp

universe u

/-! ### 1. Support indicators and multiplicative simplex weights -/

section Weights

/-- Real support indicator `ε(r)`, equal to `0` at `r = 0` and `1` for `r ≠ 0`. -/
def supportIndicator (r : ℝ) : ℝ :=
  by classical exact if r = 0 then 0 else 1

theorem supportIndicator_def (r : ℝ) :
    supportIndicator r = (by classical exact if r = 0 then 0 else 1) := by
  rw [supportIndicator]

@[simp, grind =]
theorem supportIndicator_zero : supportIndicator 0 = 0 := by
  simp [supportIndicator_def]

@[simp, grind =]
theorem supportIndicator_of_ne_zero {r : ℝ} (hr : r ≠ 0) : supportIndicator r = 1 := by
  rw [supportIndicator_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hr h)

@[simp, grind =]
theorem supportIndicator_eq_zero_iff {r : ℝ} : supportIndicator r = 0 ↔ r = 0 := by
  by_cases hr : r = 0 <;> simp [hr]

theorem supportIndicator_ne_zero_iff {r : ℝ} : supportIndicator r ≠ 0 ↔ r ≠ 0 :=
  not_congr supportIndicator_eq_zero_iff

@[simp, grind =]
theorem supportIndicator_mul (r s : ℝ) :
    supportIndicator (r * s) = supportIndicator r * supportIndicator s := by
  by_cases hr : r = 0 <;> by_cases hs : s = 0 <;> simp [hr, hs]

@[simp, grind =]
theorem supportIndicator_idem (r : ℝ) :
    supportIndicator (supportIndicator r) = supportIndicator r := by
  by_cases hr : r = 0 <;> simp [hr]

@[simp, grind =]
theorem supportIndicator_mul_self (r : ℝ) : supportIndicator r * r = r := by
  by_cases hr : r = 0 <;> simp [hr]

/-- Vertex-wise support indicator `ε(f)(v) = ε(f(v))` of a real-valued vertex function `f`. -/
def weightIndicator {V : Type u} (f : V → ℝ) : V → ℝ :=
  fun v ↦ supportIndicator (f v)

theorem weightIndicator_def {V : Type u} (f : V → ℝ) :
    weightIndicator f = fun v ↦ supportIndicator (f v) := by
  rfl

@[simp, grind =]
theorem weightIndicator_apply {V : Type u} (f : V → ℝ) (v : V) :
    weightIndicator f v = supportIndicator (f v) := by
  rfl

@[simp, grind =]
theorem weightIndicator_mul {V : Type u} (f g : V → ℝ) :
    weightIndicator (f * g) = weightIndicator f * weightIndicator g := by
  ext v
  simp

@[simp, grind =]
theorem weightIndicator_idem {V : Type u} (f : V → ℝ) :
    weightIndicator (weightIndicator f) = weightIndicator f := by
  ext v
  simp

@[simp]
theorem weightIndicator_smul_of_ne_zero {V : Type u} {c : ℝ} (hc : c ≠ 0) (f : V → ℝ) :
    weightIndicator (c • f) = weightIndicator f := by
  ext v
  simp [Pi.smul_apply, smul_eq_mul, hc]

/-- Multiplicative weight `f(σ) = ∏ v ∈ σ, f(v)` induced on a finite vertex subset `σ` by `f`. -/
def simplexWeight {V : Type u} (f : V → ℝ) (σ : Finset V) : ℝ :=
  ∏ v ∈ σ, f v

theorem simplexWeight_def {V : Type u} (f : V → ℝ) (σ : Finset V) :
    simplexWeight f σ = ∏ v ∈ σ, f v := by
  rw [simplexWeight]

@[simp, grind =]
theorem simplexWeight_empty {V : Type u} (f : V → ℝ) :
    simplexWeight f ∅ = 1 := by
  simp [simplexWeight_def]

@[simp, grind =]
theorem simplexWeight_singleton {V : Type u} (f : V → ℝ) (v : V) :
    simplexWeight f {v} = f v := by
  simp [simplexWeight_def]

@[simp, grind =]
theorem simplexWeight_one {V : Type u} (σ : Finset V) :
    simplexWeight 1 σ = 1 := by
  simp [simplexWeight_def]

theorem simplexWeight_mul {V : Type u} (f g : V → ℝ) (σ : Finset V) :
    simplexWeight (f * g) σ = simplexWeight f σ * simplexWeight g σ := by
  simp [simplexWeight_def, Finset.prod_mul_distrib]

theorem simplexWeight_smul {V : Type u} (c : ℝ) (f : V → ℝ) (σ : Finset V) :
    simplexWeight (c • f) σ = c ^ σ.card * simplexWeight f σ := by
  simp [simplexWeight_def, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

@[simp, grind =]
theorem simplexWeight_eq_zero_iff {V : Type u} {f : V → ℝ} {σ : Finset V} :
    simplexWeight f σ = 0 ↔ ∃ v ∈ σ, f v = 0 := by
  rw [simplexWeight_def, Finset.prod_eq_zero_iff]

theorem simplexWeight_ne_zero_iff {V : Type u} {f : V → ℝ} {σ : Finset V} :
    simplexWeight f σ ≠ 0 ↔ ∀ v ∈ σ, f v ≠ 0 := by
  simp [simplexWeight_eq_zero_iff]

theorem simplexWeight_erase_mul {V : Type u} [DecidableEq V] (f : V → ℝ) {σ : Finset V} {v : V}
    (hv : v ∈ σ) : simplexWeight f (σ.erase v) * f v = simplexWeight f σ := by
  rw [simplexWeight_def, simplexWeight_def, Finset.prod_erase_mul _ _ hv]

theorem simplexWeight_congr {V : Type u} {f₁ f₂ : V → ℝ} {σ : Finset V}
    (h : ∀ v ∈ σ, f₁ v = f₂ v) : simplexWeight f₁ σ = simplexWeight f₂ σ := by
  rw [simplexWeight_def, simplexWeight_def]
  exact Finset.prod_congr rfl h

end Weights

/-! ### 2. Open stars and the maximal non-vanishing subcomplex `K_g^×` -/

section NonvanishingSubcomplex

variable {V : Type u}

/-- The open star `star_K(v) = {σ ∈ K | v ∈ σ}` of a vertex `v` in a simplicial complex `K`. -/
def openStar (K : PreAbstractSimplicialComplex V) (v : V) : Set (Finset V) :=
  {σ : Finset V | σ ∈ K ∧ v ∈ σ}

theorem openStar_def (K : PreAbstractSimplicialComplex V) (v : V) :
    openStar K v = {σ : Finset V | σ ∈ K ∧ v ∈ σ} := by
  rw [openStar]

@[simp, grind =]
theorem mem_openStar_iff {K : PreAbstractSimplicialComplex V} {v : V} {σ : Finset V} :
    σ ∈ openStar K v ↔ σ ∈ K ∧ v ∈ σ := by
  rw [openStar_def]
  rfl

/-- The sub-simplicial complex `K_g^× = {σ ∈ K | g(σ) ≠ 0}` of simplices on whose vertices `g` is
everywhere non-vanishing. -/
def nonvanishingSubcomplex (K : PreAbstractSimplicialComplex V) (g : V → ℝ) :
    PreAbstractSimplicialComplex V where
  faces := {σ : Finset V | σ ∈ K ∧ simplexWeight g σ ≠ 0}
  isRelLowerSet_faces _ hσ :=
    ⟨(K.isRelLowerSet_faces hσ.1).1, fun _ hτσ hτne ↦
      ⟨(K.isRelLowerSet_faces hσ.1).2 hτσ hτne,
        simplexWeight_ne_zero_iff.mpr fun v hv ↦
          (simplexWeight_ne_zero_iff.mp hσ.2) v (hτσ hv)⟩⟩

@[simp, grind =]
theorem mem_nonvanishingSubcomplex_iff {K : PreAbstractSimplicialComplex V} {g : V → ℝ}
    {σ : Finset V} :
    σ ∈ nonvanishingSubcomplex K g ↔ σ ∈ K ∧ simplexWeight g σ ≠ 0 := by
  rfl

theorem mem_nonvanishingSubcomplex_iff_forall {K : PreAbstractSimplicialComplex V} {g : V → ℝ}
    {σ : Finset V} :
    σ ∈ nonvanishingSubcomplex K g ↔ σ ∈ K ∧ ∀ v ∈ σ, g v ≠ 0 := by
  rw [mem_nonvanishingSubcomplex_iff, simplexWeight_ne_zero_iff]

theorem nonvanishingSubcomplex_le (K : PreAbstractSimplicialComplex V) (g : V → ℝ) :
    nonvanishingSubcomplex K g ≤ K :=
  fun _ hσ ↦ (mem_nonvanishingSubcomplex_iff.mp hσ).1

@[simp]
theorem nonvanishingSubcomplex_weightIndicator (K : PreAbstractSimplicialComplex V) (g : V → ℝ) :
    nonvanishingSubcomplex K (weightIndicator g) = nonvanishingSubcomplex K g :=
  SetLike.ext fun σ ↦ by simp

theorem nonvanishingSubcomplex_eq_of_iff (K : PreAbstractSimplicialComplex V) {g₁ g₂ : V → ℝ}
    (h : ∀ v : V, g₁ v ≠ 0 ↔ g₂ v ≠ 0) :
    nonvanishingSubcomplex K g₁ = nonvanishingSubcomplex K g₂ :=
  SetLike.ext fun σ ↦ by simp [h]

theorem nonvanishingSubcomplex_mul_of_nonvanishing (K : PreAbstractSimplicialComplex V)
    (g : V → ℝ) {h : V → ℝ} (hh : ∀ v : V, h v ≠ 0) :
    nonvanishingSubcomplex K (g * h) = nonvanishingSubcomplex K g :=
  nonvanishingSubcomplex_eq_of_iff K fun v ↦ by simp [hh v]

theorem nonvanishingSubcomplex_mul_left_of_nonvanishing (K : PreAbstractSimplicialComplex V)
    {h : V → ℝ} (hh : ∀ v : V, h v ≠ 0) (g : V → ℝ) :
    nonvanishingSubcomplex K (h * g) = nonvanishingSubcomplex K g :=
  nonvanishingSubcomplex_eq_of_iff K fun v ↦ by simp [hh v]

theorem nonvanishingSubcomplex_smul_of_ne_zero (K : PreAbstractSimplicialComplex V) {c : ℝ}
    (hc : c ≠ 0) (g : V → ℝ) :
    nonvanishingSubcomplex K (c • g) = nonvanishingSubcomplex K g :=
  nonvanishingSubcomplex_eq_of_iff K fun v ↦ by simp [Pi.smul_apply, smul_eq_mul, hc]

theorem nonvanishingSubcomplex_eq_self_of_nonvanishing (K : PreAbstractSimplicialComplex V)
    {g : V → ℝ} (hg : ∀ v : V, g v ≠ 0) :
    nonvanishingSubcomplex K g = K :=
  SetLike.ext fun σ ↦ by simp [hg]

end NonvanishingSubcomplex

/-! ### 3. Ordered `n`-simplices and formal real `n`-chains -/

section Simplices

variable {V : Type u}

/-- The type of `n`-simplices `{v₀, ..., vₙ} ∈ K` of a simplicial complex `K` (simplices of
cardinality `n + 1`). -/
abbrev Simplex (K : PreAbstractSimplicialComplex V) (n : ℕ) : Type u :=
  {σ : TauCeti.SetLike.Face K // σ.1.card = n + 1}

namespace Simplex

theorem ext {K : PreAbstractSimplicialComplex V} {n : ℕ} {c d : Simplex K n}
    (h : c.1.1 = d.1.1) : c = d :=
  Subtype.ext (Subtype.ext h)

/-- Inclusion of `n`-simplices induced by a subcomplex inclusion `hKL : K' ≤ K`. -/
def mapLe {K' K : PreAbstractSimplicialComplex V} (hKL : K' ≤ K) {n : ℕ}
    (c : Simplex K' n) : Simplex K n :=
  ⟨⟨c.1.1, hKL c.1.2⟩, c.2⟩

@[simp, grind =]
theorem mapLe_val {K' K : PreAbstractSimplicialComplex V} (hKL : K' ≤ K) {n : ℕ}
    (c : Simplex K' n) : (mapLe hKL c).1.1 = c.1.1 := by
  rfl

theorem mapLe_injective {K' K : PreAbstractSimplicialComplex V} (hKL : K' ≤ K) (n : ℕ) :
    Function.Injective (mapLe hKL (n := n)) :=
  fun _ _ h ↦ ext (congrArg (fun x ↦ x.1.1) h)

section LinearOrder

variable [LinearOrder V] {K : PreAbstractSimplicialComplex V} {n : ℕ}

/-- Canonical strictly increasing enumeration `Fin (n + 1) ↪ V` of the vertices of an `n`-simplex
with respect to the linear order on `V`. -/
def vertexEmbedding (c : Simplex K n) : Fin (n + 1) ↪ V :=
  (c.1.1.orderEmbOfFin c.2).toEmbedding

theorem strictMono_vertexEmbedding (c : Simplex K n) : StrictMono c.vertexEmbedding :=
  (c.1.1.orderEmbOfFin c.2).strictMono

@[simp]
theorem vertexEmbedding_mem (c : Simplex K n) (i : Fin (n + 1)) :
    c.vertexEmbedding i ∈ c.1.1 :=
  Finset.orderEmbOfFin_mem c.1.1 c.2 i

@[simp]
theorem image_vertexEmbedding (c : Simplex K n) :
    Finset.univ.image c.vertexEmbedding = c.1.1 :=
  Finset.image_orderEmbOfFin_univ c.1.1 c.2

@[simp]
theorem vertexEmbedding_mapLe {K' : PreAbstractSimplicialComplex V} (hKL : K' ≤ K)
    (c : Simplex K' n) : (mapLe hKL c).vertexEmbedding = c.vertexEmbedding := by
  rfl

/-- The `j`-th `(n - 1)`-face `d_j σ` obtained by deleting the `j`-th ordered vertex of an
`(n + 1)`-simplex `c`. -/
def face (c : Simplex K (n + 1)) (j : Fin (n + 2)) : Simplex K n :=
  let σ := c.1.1.erase (c.vertexEmbedding j)
  have hcard : σ.card = n + 1 := by
    dsimp only [σ]
    rw [Finset.card_erase_of_mem (c.vertexEmbedding_mem j), c.2]
    omega
  ⟨⟨σ, K.isRelLowerSet_faces.mem_of_le c.1.2 (Finset.erase_subset _ _)
      (Finset.card_pos.mp (hcard.trans_gt (Nat.zero_lt_succ n)))⟩, hcard⟩

@[simp]
theorem face_val (c : Simplex K (n + 1)) (j : Fin (n + 2)) :
    (c.face j).1.1 = c.1.1.erase (c.vertexEmbedding j) := by
  rfl

theorem face_injective (c : Simplex K (n + 1)) : Function.Injective c.face := by
  intro i j hij
  have herase : c.1.1.erase (c.vertexEmbedding i) = c.1.1.erase (c.vertexEmbedding j) := by
    simpa only [face_val] using congrArg (fun d ↦ d.1.1) hij
  exact c.vertexEmbedding.injective ((Finset.erase_inj c.1.1 (c.vertexEmbedding_mem i)).mp herase)

@[simp]
theorem mapLe_face {K' : PreAbstractSimplicialComplex V} (hKL : K' ≤ K)
    (c : Simplex K' (n + 1)) (j : Fin (n + 2)) :
    mapLe hKL (c.face j) = (mapLe hKL c).face j := by
  apply ext
  rfl

@[simp]
theorem vertexEmbedding_face (c : Simplex K (n + 1)) (j : Fin (n + 2)) :
    ⇑(c.face j).vertexEmbedding = c.vertexEmbedding ∘ j.succAbove := by
  symm
  apply Finset.orderEmbOfFin_unique (c.face j).2
  · intro i
    rw [face_val, Finset.mem_erase]
    exact ⟨fun h ↦ j.succAbove_ne i (c.vertexEmbedding.injective h),
      c.vertexEmbedding_mem (j.succAbove i)⟩
  · exact c.strictMono_vertexEmbedding.comp (Fin.strictMono_succAbove j)

/-- Semisimplicial face identity `d_j(d_i c) = d_{j.predAbove i}(d_{i.succAbove j} c)`. -/
theorem face_face (c : Simplex K (n + 2)) (i : Fin (n + 3)) (j : Fin (n + 2)) :
    (c.face i).face j = (c.face (i.succAbove j)).face (j.predAbove i) := by
  apply ext
  rw [face_val, face_val, face_val, face_val, congrFun (vertexEmbedding_face c i) j,
    congrFun (vertexEmbedding_face c (i.succAbove j)) (j.predAbove i)]
  simp only [Function.comp_apply, Fin.succAbove_succAbove_predAbove]
  exact Finset.erase_right_comm

end LinearOrder

end Simplex

/-- Target index type for the outgoing boundary in degree `n`: empty in degree `0` and
`Simplex K (n - 1)` in positive degrees. -/
@[expose]
def PrevSimplex (K : PreAbstractSimplicialComplex V) : ℕ → Type u
  | 0 => PEmpty.{u + 1}
  | n + 1 => Simplex K n

/-- Finiteness of `PrevSimplex K n` whenever `V` is finite. -/
instance instFinitePrevSimplex [Finite V] (K : PreAbstractSimplicialComplex V) :
    (n : ℕ) → Finite (PrevSimplex K n)
  | 0 => inferInstanceAs (Finite PEmpty.{u + 1})
  | n + 1 => inferInstanceAs (Finite (Simplex K n))

/-- Real `n`-chain space `C_n(K; ℝ)` of formal `ℝ`-linear combinations of `n`-simplices of `K`. -/
abbrev SimplicialChain (K : PreAbstractSimplicialComplex V) (n : ℕ) : Type u :=
  Simplex K n →₀ ℝ

/-- Target chain space `C_{n-1}(K; ℝ)` (`0` at `n = 0`) of the outgoing boundary in degree `n`. -/
abbrev PrevSimplicialChain (K : PreAbstractSimplicialComplex V) (n : ℕ) : Type u :=
  PrevSimplex K n →₀ ℝ

/-- Inclusion of `n`-chains `C_n(K'; ℝ) →ₗ[ℝ] C_n(K; ℝ)` induced by `hKL : K' ≤ K`. -/
def subcomplexChainMap {K' K : PreAbstractSimplicialComplex V} (hKL : K' ≤ K) (n : ℕ) :
    SimplicialChain K' n →ₗ[ℝ] SimplicialChain K n :=
  Finsupp.lmapDomain ℝ ℝ (Simplex.mapLe hKL (n := n))

@[simp]
theorem subcomplexChainMap_single {K' K : PreAbstractSimplicialComplex V} (hKL : K' ≤ K) (n : ℕ)
    (c : Simplex K' n) (a : ℝ) :
    subcomplexChainMap hKL n (single c a) = single (Simplex.mapLe hKL c) a :=
  Finsupp.mapDomain_single

theorem subcomplexChainMap_injective {K' K : PreAbstractSimplicialComplex V} (hKL : K' ≤ K)
    (n : ℕ) : Function.Injective (subcomplexChainMap hKL n) :=
  Finsupp.mapDomain_injective (Simplex.mapLe_injective hKL n)

@[simp]
theorem subcomplexChainMap_apply_mapLe {K' K : PreAbstractSimplicialComplex V} (hKL : K' ≤ K)
    (n : ℕ) (a : SimplicialChain K' n) (c : Simplex K' n) :
    subcomplexChainMap hKL n a (Simplex.mapLe hKL c) = a c :=
  Finsupp.mapDomain_apply_of_injective (Simplex.mapLe_injective hKL n) a c

end Simplices

/-! ### 4. Weighted boundary operators and the weighted chain complex -/

section WeightedChainComplex

variable {V : Type u} [LinearOrder V]

/-- Action of the `f`-weighted boundary operator on a single `(n + 1)`-simplex `c`:
`∑ i : Fin (n + 2), (-1)^i f(v_i) d_i c`. -/
def weightedBoundarySimplex (K : PreAbstractSimplicialComplex V) (f : V → ℝ) {n : ℕ}
    (c : Simplex K (n + 1)) : SimplicialChain K n :=
  ∑ i : Fin (n + 2), ((-1 : ℝ) ^ (i : ℕ) * f (c.vertexEmbedding i)) • single (c.face i) (1 : ℝ)

theorem weightedBoundarySimplex_def (K : PreAbstractSimplicialComplex V) (f : V → ℝ) {n : ℕ}
    (c : Simplex K (n + 1)) :
    weightedBoundarySimplex K f c =
      ∑ i : Fin (n + 2),
        ((-1 : ℝ) ^ (i : ℕ) * f (c.vertexEmbedding i)) • single (c.face i) (1 : ℝ) := by
  rw [weightedBoundarySimplex]

@[simp]
theorem weightedBoundarySimplex_apply_face (K : PreAbstractSimplicialComplex V) (f : V → ℝ)
    {n : ℕ} (c : Simplex K (n + 1)) (j : Fin (n + 2)) :
    weightedBoundarySimplex K f c (c.face j) = (-1 : ℝ) ^ (j : ℕ) * f (c.vertexEmbedding j) := by
  classical
  rw [weightedBoundarySimplex_def, Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hne : c.face i ≠ c.face j := fun h ↦ hij (c.face_injective h)
    simp [hne]
  · simp

/-- The `f`-weighted boundary operator `∂^f_{n+1} : C_{n+1}(K; ℝ) →ₗ[ℝ] C_n(K; ℝ)`. -/
def weightedBoundary (K : PreAbstractSimplicialComplex V) (f : V → ℝ) (n : ℕ) :
    SimplicialChain K (n + 1) →ₗ[ℝ] SimplicialChain K n :=
  Finsupp.linearCombination ℝ (weightedBoundarySimplex K f)

theorem weightedBoundary_def (K : PreAbstractSimplicialComplex V) (f : V → ℝ) (n : ℕ) :
    weightedBoundary K f n = Finsupp.linearCombination ℝ (weightedBoundarySimplex K f) := by
  rw [weightedBoundary]

@[simp, grind =]
theorem weightedBoundary_single (K : PreAbstractSimplicialComplex V) (f : V → ℝ) (n : ℕ)
    (c : Simplex K (n + 1)) (a : ℝ) :
    weightedBoundary K f n (single c a) =
      ∑ i : Fin (n + 2),
        (a * ((-1 : ℝ) ^ (i : ℕ) * f (c.vertexEmbedding i))) • single (c.face i) (1 : ℝ) := by
  simp [weightedBoundary_def, weightedBoundarySimplex_def, Finset.smul_sum]

/-- Ratio expression `∂^f_{n+1} σ = ∑ i, (-1)^i (f(σ) / f(d_i σ)) d_i σ` valid whenever
`f(σ) ≠ 0`. -/
theorem weightedBoundary_single_eq_sum_div (K : PreAbstractSimplicialComplex V) (f : V → ℝ)
    {n : ℕ} (c : Simplex K (n + 1)) (hfc : simplexWeight f c.1.1 ≠ 0) :
    weightedBoundary K f n (single c 1) =
      ∑ i : Fin (n + 2),
        ((-1 : ℝ) ^ (i : ℕ) * (simplexWeight f c.1.1 / simplexWeight f (c.face i).1.1)) •
          single (c.face i) (1 : ℝ) ∧
      ∀ i : Fin (n + 2), simplexWeight f (c.face i).1.1 ≠ 0 := by
  classical
  have hface_ne : ∀ i : Fin (n + 2), simplexWeight f (c.face i).1.1 ≠ 0 := by
    intro i
    rw [Simplex.face_val]
    exact simplexWeight_ne_zero_iff.mpr fun v hv ↦
      (simplexWeight_ne_zero_iff.mp hfc) v (Finset.erase_subset _ _ hv)
  refine ⟨?_, hface_ne⟩
  rw [weightedBoundary_single]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod : simplexWeight f (c.face i).1.1 * f (c.vertexEmbedding i) =
      simplexWeight f c.1.1 := by
    rw [Simplex.face_val]
    exact simplexWeight_erase_mul f (c.vertexEmbedding_mem i)
  have hdiv : simplexWeight f c.1.1 / simplexWeight f (c.face i).1.1 = f (c.vertexEmbedding i) := by
    rw [← hprod, mul_comm, mul_div_cancel_right₀ _ (hface_ne i)]
  rw [hdiv, one_mul]

theorem weightedBoundary_smul (K : PreAbstractSimplicialComplex V) (c : ℝ) (f : V → ℝ) (n : ℕ) :
    weightedBoundary K (c • f) n = c • weightedBoundary K f n := by
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply, LinearMap.smul_apply,
    weightedBoundary_single, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring_nf

/-- Square-zero identity `∂^f_{n+1} ∘ ∂^f_{n+2} = 0` for the `f`-weighted boundary operators. -/
@[simp, grind =]
theorem weightedBoundary_comp_weightedBoundary (K : PreAbstractSimplicialComplex V) (f : V → ℝ)
    (n : ℕ) :
    (weightedBoundary K f n).comp (weightedBoundary K f (n + 1)) = 0 := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply, LinearMap.zero_apply,
    weightedBoundary_single, one_mul, map_sum, map_smul]
  have h := TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun (i : Fin (n + 3)) (j : Fin (n + 2)) ↦
      (f (c.vertexEmbedding i) * f ((c.face i).vertexEmbedding j)) •
        single ((c.face i).face j) (1 : ℝ))
    (fun i j hij ↦ by
      have hv1 : (c.face j.succ).vertexEmbedding i = c.vertexEmbedding i.castSucc := by
        rw [congrFun (Simplex.vertexEmbedding_face c j.succ) i, Function.comp_apply,
          Fin.succAbove_of_castSucc_lt j.succ i (Fin.castSucc_lt_succ_iff.mpr hij)]
      have hv2 : (c.face i.castSucc).vertexEmbedding j = c.vertexEmbedding j.succ := by
        rw [congrFun (Simplex.vertexEmbedding_face c i.castSucc) j, Function.comp_apply,
          Fin.succAbove_castSucc_of_le i j hij]
      have hff : (c.face j.succ).face i = (c.face i.castSucc).face j := by
        simpa [Fin.succAbove_castSucc_of_le i j hij, Fin.predAbove_castSucc_of_le j i hij] using
          (Simplex.face_face c i.castSucc j).symm
      rw [hv1, hv2, hff, mul_comm])
  simp_rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Finset.smul_sum] at h
  convert h using 2 with i
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_smul]
  congr 1
  ring

/-- Degree-indexed outgoing `f`-weighted boundary `∂^f_n : C_n(K; ℝ) →ₗ[ℝ] PrevSimplicialChain K n`
(`0` in degree `0` and `weightedBoundary K f m` in degree `m + 1`). -/
def weightedOutBoundary (K : PreAbstractSimplicialComplex V) (f : V → ℝ) :
    (n : ℕ) → SimplicialChain K n →ₗ[ℝ] PrevSimplicialChain K n
  | 0 => 0
  | n + 1 => weightedBoundary K f n

@[simp, grind =]
theorem weightedOutBoundary_zero (K : PreAbstractSimplicialComplex V) (f : V → ℝ) :
    weightedOutBoundary K f 0 = 0 := by
  rfl

@[simp, grind =]
theorem weightedOutBoundary_succ (K : PreAbstractSimplicialComplex V) (f : V → ℝ) (n : ℕ) :
    weightedOutBoundary K f (n + 1) = weightedBoundary K f n := by
  rfl

theorem weightedOutBoundary_smul (K : PreAbstractSimplicialComplex V) (c : ℝ) (f : V → ℝ) :
    (n : ℕ) → weightedOutBoundary K (c • f) n = c • weightedOutBoundary K f n
  | 0 => by simp
  | n + 1 => weightedBoundary_smul K c f n

@[simp, grind =]
theorem weightedOutBoundary_comp_weightedBoundary (K : PreAbstractSimplicialComplex V)
    (f : V → ℝ) :
    (n : ℕ) → (weightedOutBoundary K f n).comp (weightedBoundary K f n) = 0
  | 0 => by ext; simp
  | n + 1 => weightedBoundary_comp_weightedBoundary K f n

theorem range_weightedBoundary_le_ker_weightedOutBoundary (K : PreAbstractSimplicialComplex V)
    (f : V → ℝ) (n : ℕ) :
    LinearMap.range (weightedBoundary K f n) ≤ LinearMap.ker (weightedOutBoundary K f n) :=
  LinearMap.range_le_ker_iff.mpr (weightedOutBoundary_comp_weightedBoundary K f n)

/-- The `f`-weighted boundary of a subcomplex `K' ≤ K` is the restriction of `∂^f` on `K` along
`subcomplexChainMap hKL`. -/
theorem subcomplexChainMap_comp_weightedBoundary {K' K : PreAbstractSimplicialComplex V}
    (hKL : K' ≤ K) (f : V → ℝ) (n : ℕ) :
    (subcomplexChainMap hKL n).comp (weightedBoundary K' f n) =
      (weightedBoundary K f n).comp (subcomplexChainMap hKL (n + 1)) := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp [map_sum]

/-- Categorical `f`-weighted chain complex `{C_n(K; ℝ), ∂^f_n}_{n ≥ 0}` in
`ChainComplex (ModuleCat ℝ) ℕ`. -/
def weightedChainComplex (K : PreAbstractSimplicialComplex V) (f : V → ℝ) :
    ChainComplex (ModuleCat.{u} ℝ) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of ℝ (SimplicialChain K n))
    (fun n ↦ ModuleCat.ofHom (weightedBoundary K f n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, weightedBoundary_comp_weightedBoundary]
      rfl

@[simp]
theorem weightedChainComplex_X (K : PreAbstractSimplicialComplex V) (f : V → ℝ) (n : ℕ) :
    (weightedChainComplex K f).X n = ModuleCat.of ℝ (SimplicialChain K n) := by
  rfl

@[simp]
theorem weightedChainComplex_d (K : PreAbstractSimplicialComplex V) (f : V → ℝ) (n : ℕ) :
    (weightedChainComplex K f).d (n + 1) n =
      eqToHom (weightedChainComplex_X K f (n + 1)) ≫
        ModuleCat.ofHom (weightedBoundary K f n) ≫
          eqToHom (weightedChainComplex_X K f n).symm := by
  erw [Category.id_comp, Category.comp_id]
  exact ChainComplex.of_d (fun m ↦ ModuleCat.of ℝ (SimplicialChain K m))
    (fun m ↦ ModuleCat.ofHom (weightedBoundary K f m)) n

end WeightedChainComplex

/-! ### 5. The `g`-weighted bilinear form and null subspace on chains -/

section WeightedChainForm

variable {V : Type u}

/-- The `g`-weighted symmetric bilinear form `⟨a, b⟩_g = ∑ σ, a_σ b_σ g(σ)^2` on
`C_n(K; ℝ)`. -/
def weightedChainForm (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ) :
    LinearMap.BilinForm ℝ (SimplicialChain K n) :=
  LinearMap.mk₂ ℝ
    (fun a b ↦ a.sum fun σ x ↦ x * b σ * simplexWeight g σ.1.1 * simplexWeight g σ.1.1)
    (fun a₁ a₂ b ↦ Finsupp.sum_add_index' (fun _ ↦ by ring) (fun _ _ _ ↦ by ring))
    (fun r a b ↦ by
      rw [Finsupp.sum_smul_index' (fun _ ↦ by ring), smul_eq_mul, Finsupp.mul_sum]
      exact Finsupp.sum_congr fun _ _ ↦ by ring)
    (fun a b₁ b₂ ↦ by
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun σ _ ↦ by
        simp only [Finsupp.coe_add, Pi.add_apply]
        ring)
    (fun r a b ↦ by
      rw [smul_eq_mul, Finsupp.mul_sum]
      exact Finsupp.sum_congr fun σ _ ↦ by
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring)

theorem weightedChainForm_apply (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ)
    (a b : SimplicialChain K n) :
    weightedChainForm K g n a b =
      a.sum fun σ x ↦ x * b σ * simplexWeight g σ.1.1 * simplexWeight g σ.1.1 := by
  rfl

@[simp]
theorem weightedChainForm_single_left (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ)
    (σ : Simplex K n) (x : ℝ) (b : SimplicialChain K n) :
    weightedChainForm K g n (single σ x) b =
      x * b σ * simplexWeight g σ.1.1 * simplexWeight g σ.1.1 := by
  rw [weightedChainForm_apply, Finsupp.sum_single_index (by ring)]

theorem weightedChainForm_single (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ)
    (σ τ : Simplex K n) (x y : ℝ) :
    weightedChainForm K g n (single σ x) (single τ y) =
      by classical exact
        if σ = τ then x * y * simplexWeight g σ.1.1 * simplexWeight g τ.1.1 else 0 := by
  classical
  rw [weightedChainForm_single_left]
  by_cases h : σ = τ
  · subst h
    simp
  · simp [h]

/-- Kronecker-delta formula `⟨σ, τ⟩_g = g(σ) g(τ) δ(σ, τ)` on basis `n`-simplices. -/
theorem weightedChainForm_single_one (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ)
    (σ τ : Simplex K n) :
    weightedChainForm K g n (single σ 1) (single τ 1) =
      by classical exact if σ = τ then simplexWeight g σ.1.1 * simplexWeight g τ.1.1 else 0 := by
  classical
  rw [weightedChainForm_single]
  split_ifs <;> ring

theorem weightedChainForm_sum_support (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ)
    (a b : SimplicialChain K n) :
    weightedChainForm K g n a b =
      by classical exact
        ∑ σ ∈ a.support ∪ b.support, a σ * b σ * (simplexWeight g σ.1.1) ^ 2 := by
  classical
  rw [weightedChainForm_apply, Finsupp.sum]
  have hsub : a.support ⊆ a.support ∪ b.support := Finset.subset_union_left
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun σ _ ↦ by ring
  · intro σ _ hnot
    have ha0 : a σ = 0 := Finsupp.notMem_support_iff.mp hnot
    simp [ha0]

/-- The `g`-weighted bilinear form `weightedChainForm K g n` is symmetric and
positive-semidefinite. -/
theorem isPosSemidef_weightedChainForm (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ) :
    (weightedChainForm K g n).IsPosSemidef := by
  classical
  refine ⟨⟨fun a b ↦ ?_⟩, ⟨fun a ↦ ?_⟩⟩
  · rw [weightedChainForm_sum_support, weightedChainForm_sum_support, Finset.union_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ by ring
  · rw [weightedChainForm_sum_support]
    exact Finset.sum_nonneg fun σ _ ↦ by
      have hsq : a σ * a σ * simplexWeight g σ.1.1 ^ 2 = (a σ * simplexWeight g σ.1.1) ^ 2 := by
        ring
      rw [hsq]
      exact sq_nonneg _

theorem weightedChainForm_self_eq_zero_iff (K : PreAbstractSimplicialComplex V) (g : V → ℝ)
    (n : ℕ) (a : SimplicialChain K n) :
    weightedChainForm K g n a a = 0 ↔
      ∀ σ : Simplex K n, a σ = 0 ∨ simplexWeight g σ.1.1 = 0 := by
  classical
  rw [weightedChainForm_sum_support, Finset.union_idempotent]
  have hterm : ∀ σ : Simplex K n,
      a σ * a σ * simplexWeight g σ.1.1 ^ 2 = (a σ * simplexWeight g σ.1.1) ^ 2 :=
    fun σ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h σ
    by_cases hσ : σ ∈ a.support
    · exact mul_eq_zero.mp (sq_eq_zero_iff.mp (h σ hσ))
    · exact Or.inl (Finsupp.notMem_support_iff.mp hσ)
  · intro h σ _
    rcases h σ with ha | hg
    · simp [ha]
    · simp [hg]

/-- When `g` is non-vanishing on all vertices of every `n`-simplex of `K`, `weightedChainForm K g n`
is strictly positive-definite. -/
theorem isPosDef_weightedChainForm_of_forall_ne_zero (K : PreAbstractSimplicialComplex V)
    (g : V → ℝ) (n : ℕ) (hg : ∀ σ : Simplex K n, simplexWeight g σ.1.1 ≠ 0) :
    (weightedChainForm K g n).IsPosDef := by
  rw [LinearMap.isPosDef_iff_isPosSemidef_and_eq_zero, ← LinearMap.BilinForm.isPosSemidef_iff]
  refine ⟨isPosSemidef_weightedChainForm K g n, fun a ha ↦ ?_⟩
  ext σ
  rcases (weightedChainForm_self_eq_zero_iff K g n a).mp ha σ with h0 | hg0
  · exact h0
  · exact False.elim (hg σ hg0)

/-- On the maximal `g`-nonvanishing subcomplex `K_g^×`, `weightedChainForm` is strictly
positive-definite in every degree `n`. -/
theorem isPosDef_weightedChainForm_nonvanishingSubcomplex (K : PreAbstractSimplicialComplex V)
    (g : V → ℝ) (n : ℕ) :
    (weightedChainForm (nonvanishingSubcomplex K g) g n).IsPosDef :=
  isPosDef_weightedChainForm_of_forall_ne_zero _ g n fun σ ↦
    (mem_nonvanishingSubcomplex_iff.mp σ.1.2).2

/-- Subcomplex inclusion `C_n(K'; ℝ) →ₗ[ℝ] C_n(K; ℝ)` preserves `weightedChainForm`. -/
theorem weightedChainForm_subcomplexChainMap {K' K : PreAbstractSimplicialComplex V} (hKL : K' ≤ K)
    (g : V → ℝ) (n : ℕ) (a b : SimplicialChain K' n) :
    weightedChainForm K g n (subcomplexChainMap hKL n a) (subcomplexChainMap hKL n b) =
      weightedChainForm K' g n a b := by
  rw [weightedChainForm_apply, weightedChainForm_apply]
  change (Finsupp.mapDomain (Simplex.mapLe hKL (n := n)) a).sum _ = _
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ by ring) (fun _ _ _ ↦ by ring)]
  refine Finsupp.sum_congr fun σ _ ↦ ?_
  rw [subcomplexChainMap_apply_mapLe, Simplex.mapLe_val]

/-- Scaling `g` by `c : ℝ` scales `weightedChainForm K g n` by `c ^ (2 * (n + 1))`. -/
theorem weightedChainForm_smul (K : PreAbstractSimplicialComplex V) (c : ℝ) (g : V → ℝ) (n : ℕ)
    (a b : SimplicialChain K n) :
    weightedChainForm K (c • g) n a b = c ^ (2 * (n + 1)) * weightedChainForm K g n a b := by
  classical
  rw [weightedChainForm_sum_support, weightedChainForm_sum_support, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [simplexWeight_smul, σ.2]
  ring

/-- The null subspace `N_n(K, g; ℝ) = nullSubspace (weightedChainForm K g n)` in `C_n(K; ℝ)`. -/
def chainNullSubspace (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ) :
    Submodule ℝ (SimplicialChain K n) :=
  nullSubspace (weightedChainForm K g n)

theorem chainNullSubspace_def (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ) :
    chainNullSubspace K g n = nullSubspace (weightedChainForm K g n) := by
  rw [chainNullSubspace]

@[simp, grind =]
theorem mem_chainNullSubspace_iff {K : PreAbstractSimplicialComplex V} {g : V → ℝ} {n : ℕ}
    {b : SimplicialChain K n} :
    b ∈ chainNullSubspace K g n ↔ weightedChainForm K g n b b = 0 := by
  rw [chainNullSubspace_def]
  exact mem_nullSubspace_iff_self_eq_zero (isPosSemidef_weightedChainForm K g n) b

theorem mem_chainNullSubspace_iff_forall_apply {K : PreAbstractSimplicialComplex V} {g : V → ℝ}
    {n : ℕ} {b : SimplicialChain K n} :
    b ∈ chainNullSubspace K g n ↔
      ∀ a : SimplicialChain K n, weightedChainForm K g n b a = 0 := by
  rw [chainNullSubspace_def, mem_nullSubspace_iff]

end WeightedChainForm

/-! ### 6. Concrete `(f, g)`-weighted homology and categorical equivalence -/

section WeightedHomologySection

variable {V : Type u} [LinearOrder V]

/-- Submodule of `n`-boundaries inside `ker ∂^f_n`. -/
abbrev weightedBoundariesInCycles (K : PreAbstractSimplicialComplex V) (f : V → ℝ) (n : ℕ) :
    Submodule ℝ (LinearMap.ker (weightedOutBoundary K f n)) :=
  (LinearMap.range (weightedBoundary K f n)).comap
    (LinearMap.ker (weightedOutBoundary K f n)).subtype

/-- Concrete `n`-th `(f, g)`-weighted homology module `H_n(K, f, g; ℝ) = ker ∂^f_n ⧸ im ∂^f_{n+1}`
(whose underlying vector space depends on `(K, f)` and carries the form induced by `g`). -/
abbrev WeightedHomology (K : PreAbstractSimplicialComplex V) (f : V → ℝ) (n : ℕ) : Type u :=
  LinearMap.ker (weightedOutBoundary K f n) ⧸ weightedBoundariesInCycles K f n

private theorem d_apply_eq_weightedBoundary (K : PreAbstractSimplicialComplex V) (f : V → ℝ)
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

/-- Canonical `ℝ`-linear isomorphism between categorical homology
`(weightedChainComplex K f).homology n` and concrete quotient `WeightedHomology K f n`. -/
def weightedChainComplexHomologyEquiv (K : PreAbstractSimplicialComplex V) (f : V → ℝ) :
    (n : ℕ) → ((weightedChainComplex K f).homology n : Type u) ≃ₗ[ℝ] WeightedHomology K f n
  | 0 =>
    let C := weightedChainComplex K f
    let S' := C.sc' 1 0 0
    let e0 : C.homology 0 ≅ S'.moduleCatLeftHomologyData.H :=
      ShortComplex.homologyMapIso (C.isoSc' 1 0 0 (by simp) (by simp)) ≪≫ S'.moduleCatHomologyIso
    let eX0 := (eqToIso (weightedChainComplex_X K f 0)).toLinearEquiv
    let eX1 := (eqToIso (weightedChainComplex_X K f 1)).toLinearEquiv
    let fK : (S'.g.hom.ker : Type u) ≃ₗ[ℝ] LinearMap.ker (weightedOutBoundary K f 0) :=
      { toFun := fun x ↦ ⟨eX0 x.1, by simp⟩
        invFun := fun y ↦ ⟨eX0.symm y.1, LinearMap.mem_ker.mpr (by
          have hd0 : C.d 0 0 = 0 := C.shape 0 0 (by simp)
          change (C.d 0 0).hom (eX0.symm y.1) = 0
          rw [hd0]; rfl)⟩
        left_inv := fun x ↦ Subtype.ext (eX0.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eX0.apply_symm_apply y.1)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eX0 _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul eX0 _ _) }
    e0.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ fK (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
        Submodule.coe_subtype, fK, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
        refine ⟨eX1 w, ?_⟩
        have hw' : (C.d 1 0).hom w = x := congrArg Subtype.val hw
        have hy' : eX0 x = y := congrArg Subtype.val hxy
        rw [← d_apply_eq_weightedBoundary K f 0 w, hw', hy']
      · rintro ⟨u, hu⟩
        refine ⟨⟨eX0.symm y, LinearMap.mem_ker.mpr (by
          have hd0 : C.d 0 0 = 0 := C.shape 0 0 (by simp)
          change (C.d 0 0).hom (eX0.symm y) = 0
          rw [hd0]; rfl)⟩, ⟨eX1.symm u, Subtype.ext ?_⟩, Subtype.ext (eX0.apply_symm_apply y)⟩
        apply eX0.injective
        change eX0 ((C.d 1 0).hom (eX1.symm u)) = eX0 (eX0.symm y)
        rw [d_apply_eq_weightedBoundary K f 0 (eX1.symm u), eX1.apply_symm_apply,
          eX0.apply_symm_apply, hu]))
  | n + 1 =>
    let C := weightedChainComplex K f
    let S' := C.sc' (n + 2) (n + 1) n
    let e0 : C.homology (n + 1) ≅ S'.moduleCatLeftHomologyData.H :=
      ShortComplex.homologyMapIso (C.isoSc' (n + 2) (n + 1) n (by simp) (by simp)) ≪≫
        S'.moduleCatHomologyIso
    let eX0 := (eqToIso (weightedChainComplex_X K f n)).toLinearEquiv
    let eX1 := (eqToIso (weightedChainComplex_X K f (n + 1))).toLinearEquiv
    let eX2 := (eqToIso (weightedChainComplex_X K f (n + 2))).toLinearEquiv
    let fK : (S'.g.hom.ker : Type u) ≃ₗ[ℝ] LinearMap.ker (weightedOutBoundary K f (n + 1)) :=
      { toFun := fun x ↦ ⟨eX1 x.1, LinearMap.mem_ker.mpr (by
          change weightedBoundary K f n (eX1 x.1) = 0
          rw [← d_apply_eq_weightedBoundary K f n x.1]
          have hx : (C.d (n + 1) n).hom x.1 = 0 := LinearMap.mem_ker.mp x.2
          rw [hx, map_zero])⟩
        invFun := fun y ↦ ⟨eX1.symm y.1, LinearMap.mem_ker.mpr (by
          apply eX0.injective
          change eX0 ((C.d (n + 1) n).hom (eX1.symm y.1)) = eX0 0
          rw [d_apply_eq_weightedBoundary K f n (eX1.symm y.1), eX1.apply_symm_apply, map_zero]
          exact LinearMap.mem_ker.mp y.2)⟩
        left_inv := fun x ↦ Subtype.ext (eX1.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (eX1.apply_symm_apply y.1)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eX1 _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul eX1 _ _) }
    e0.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ fK (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
        Submodule.coe_subtype, fK, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
        refine ⟨eX2 w, ?_⟩
        have hw' : (C.d (n + 2) (n + 1)).hom w = x := congrArg Subtype.val hw
        have hy' : eX1 x = y := congrArg Subtype.val hxy
        rw [← d_apply_eq_weightedBoundary K f (n + 1) w, hw', hy']
      · rintro ⟨u, hu⟩
        refine ⟨⟨eX1.symm y, LinearMap.mem_ker.mpr (by
          apply eX0.injective
          change eX0 ((C.d (n + 1) n).hom (eX1.symm y)) = eX0 0
          rw [d_apply_eq_weightedBoundary K f n (eX1.symm y), eX1.apply_symm_apply, map_zero]
          exact LinearMap.mem_ker.mp hy)⟩,
          ⟨eX2.symm u, Subtype.ext ?_⟩, Subtype.ext (eX1.apply_symm_apply y)⟩
        apply eX1.injective
        change eX1 ((C.d (n + 2) (n + 1)).hom (eX2.symm u)) = eX1 (eX1.symm y)
        rw [d_apply_eq_weightedBoundary K f (n + 1) (eX2.symm u), eX2.apply_symm_apply,
          eX1.apply_symm_apply, hu]))

/-- The symmetric positive-semidefinite bilinear form `⟨·, ·⟩_g` induced on `WeightedHomology K f n`
by restricting `weightedChainForm K g n` to `ker ∂^f_n` and passing to the quotient by
`im ∂^f_{n+1}`. -/
def weightedHomologyForm [Finite V] (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ) :
    LinearMap.BilinForm ℝ (WeightedHomology K f n) :=
  quotientSubspaceForm
    ((weightedChainForm K g n).restrict (LinearMap.ker (weightedOutBoundary K f n)))
    ((isPosSemidef_weightedChainForm K g n).restrict (LinearMap.ker (weightedOutBoundary K f n)))
    (weightedBoundariesInCycles K f n)

theorem weightedHomologyForm_def [Finite V] (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (n : ℕ) :
    weightedHomologyForm K f g n =
      quotientSubspaceForm
        ((weightedChainForm K g n).restrict (LinearMap.ker (weightedOutBoundary K f n)))
        ((isPosSemidef_weightedChainForm K g n).restrict
          (LinearMap.ker (weightedOutBoundary K f n)))
        (weightedBoundariesInCycles K f n) := by
  rw [weightedHomologyForm]

@[simp]
theorem weightedHomologyForm_mk [Finite V] (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (n : ℕ) (a b : LinearMap.ker (weightedOutBoundary K f n)) :
    weightedHomologyForm K f g n (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      quotientSubspaceForm
        ((weightedChainForm K g n).restrict (LinearMap.ker (weightedOutBoundary K f n)))
        ((isPosSemidef_weightedChainForm K g n).restrict
          (LinearMap.ker (weightedOutBoundary K f n)))
        (weightedBoundariesInCycles K f n)
        (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) := by
  rw [weightedHomologyForm_def]

/-- The symmetric positive-semidefinite bilinear form `weightedHomologyForm K f g n` on
`WeightedHomology K f n`. -/
theorem isPosSemidef_weightedHomologyForm [Finite V] (K : PreAbstractSimplicialComplex V)
    (f g : V → ℝ) (n : ℕ) : (weightedHomologyForm K f g n).IsPosSemidef := by
  rw [weightedHomologyForm_def]
  exact isPosSemidef_quotientSubspaceForm _ _ _

/-- When `g` is non-vanishing on all vertices of every `n`-simplex of `K`,
`weightedHomologyForm K f g n` is strictly positive-definite. -/
theorem isPosDef_weightedHomologyForm_of_forall_ne_zero [Finite V]
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ)
    (hg : ∀ σ : Simplex K n, simplexWeight g σ.1.1 ≠ 0) :
    (weightedHomologyForm K f g n).IsPosDef := by
  rw [weightedHomologyForm_def, isPosDef_quotientSubspaceForm_iff]
  intro x hx
  have hpd := isPosDef_weightedChainForm_of_forall_ne_zero K g n hg
  have hpsd := (isPosSemidef_weightedChainForm K g n).restrict
    (LinearMap.ker (weightedOutBoundary K f n))
  rw [mem_nullSubspace_iff_self_eq_zero hpsd] at hx
  have hx0 : x.1 = 0 := hpd.apply_self_eq_zero_iff.mp hx
  have hxbot : x = 0 := Subtype.ext hx0
  rw [hxbot]
  exact zero_mem _

/-- On the maximal `g`-nonvanishing subcomplex `K_g^×`, `weightedHomologyForm` is strictly
positive-definite in every degree `n`. -/
theorem isPosDef_weightedHomologyForm_nonvanishingSubcomplex [Finite V]
    (K : PreAbstractSimplicialComplex V) (f g : V → ℝ) (n : ℕ) :
    (weightedHomologyForm (nonvanishingSubcomplex K g) f g n).IsPosDef :=
  isPosDef_weightedHomologyForm_of_forall_ne_zero _ f g n fun σ ↦
    (mem_nonvanishingSubcomplex_iff.mp σ.1.2).2

/-- The real inner product space `(C_n(K_g^×; ℝ), ⟨·, ·⟩_g)`. -/
abbrev WeightedChainInnerSpace (K : PreAbstractSimplicialComplex V) (g : V → ℝ) (n : ℕ) :
    Type u :=
  WithFormInner (weightedChainForm (nonvanishingSubcomplex K g) g n)
    (isPosDef_weightedChainForm_nonvanishingSubcomplex K g n)

/-- The real inner product space `(H_n(K_g^×, f, g; ℝ), ⟨·, ·⟩_g)`. -/
abbrev WeightedHomologyInnerSpace [Finite V] (K : PreAbstractSimplicialComplex V) (f g : V → ℝ)
    (n : ℕ) : Type u :=
  WithFormInner (weightedHomologyForm (nonvanishingSubcomplex K g) f g n)
    (isPosDef_weightedHomologyForm_nonvanishingSubcomplex K f g n)

end WeightedHomologySection

end Papers.arxiv_2103_04252
