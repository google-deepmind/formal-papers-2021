module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erich Cavalcanti, "Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0",
arXiv:2105.14425 (v2), https://arxiv.org/abs/2105.14425, DOI: 10.1103/PhysRevD.104.085019.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.MatrixTree.Directed
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Feynman Graph Incidence, Symanzik Polynomials, and Loop Elimination

Core mathematical definitions for Schwinger parametric representations of spin-0 Feynman amplitudes
in periodically compactified Euclidean spaces (`arXiv:2105.14425v2`):

1. **Oriented multigraph incidence and reduced Laplacian**: signed incidence `incidenceMatrix`,
   reduced incidence `reducedIncidence`, and reduced Laplacian `reducedLaplacian` (`d_G(u)`).
2. **Symanzik polynomials (determinant/inverse and 1-tree / 2-tree forms)**: `symanzikU`,
   `symanzikV`, `spanningTreeFinset`, `symanzikUTree`, `twoTreeFinset`, `twoTreeComponent`,
   `twoTreeMomentum`, and `symanzikVTree`.
3. **Loop-eliminated Todorov matrices and near-dimensional-reduction shift**: `trailingTreeEdges`,
   `IsTrailingSpanningTree`, `treeIncidence`, `loopIncidenceReal`, `loopCycleMatrix`, `loopMatrix`,
   `adjugateLoopMatrix`, `loopLinearVec`, `treeQuadForm`, `nearRedDimShift`, and
   `nearRedDimObjective`.
4. **Sector parameterization and barred quantities**: `sectorCoord`, `unitSectorCoord`, `barredU`,
   `barredV`, `barredM`, `barredA`, `barredBtilde`, and `barredMassSq`.

## Main declarations

- `Papers.arxiv_2105_14425.incidenceMatrix`,
  `Papers.arxiv_2105_14425.sum_incidenceMatrix_eq_zero`,
  `Papers.arxiv_2105_14425.reducedIncidence`, `Papers.arxiv_2105_14425.reducedLaplacian`,
  `Papers.arxiv_2105_14425.isSymm_reducedLaplacian`,
  `Papers.arxiv_2105_14425.reducedLaplacian_smul`
- `Papers.arxiv_2105_14425.matsubaraFreq`, `Papers.arxiv_2105_14425.symanzikU`,
  `Papers.arxiv_2105_14425.symanzikV`, `Papers.arxiv_2105_14425.symanzikV_real`,
  `Papers.arxiv_2105_14425.symanzikV_pi`, `Papers.arxiv_2105_14425.symanzikV_sum`
- `Papers.arxiv_2105_14425.spanningTreeFinset`, `Papers.arxiv_2105_14425.symanzikUTree`,
  `Papers.arxiv_2105_14425.twoTreeFinset`, `Papers.arxiv_2105_14425.twoTreeComponent`,
  `Papers.arxiv_2105_14425.twoTreeMomentum`, `Papers.arxiv_2105_14425.symanzikVTree`
- `Papers.arxiv_2105_14425.trailingTreeEdges`,
  `Papers.arxiv_2105_14425.IsTrailingSpanningTree`,
  `Papers.arxiv_2105_14425.treeIncidence`, `Papers.arxiv_2105_14425.treeIncidenceReal`,
  `Papers.arxiv_2105_14425.loopIncidenceReal`, `Papers.arxiv_2105_14425.loopCycleMatrix`,
  `Papers.arxiv_2105_14425.loopMatrix`, `Papers.arxiv_2105_14425.adjugateLoopMatrix`,
  `Papers.arxiv_2105_14425.loopLinearVec`, `Papers.arxiv_2105_14425.treeQuadForm`,
  `Papers.arxiv_2105_14425.nearRedDimShift`, `Papers.arxiv_2105_14425.nearRedDimObjective`
- `Papers.arxiv_2105_14425.sectorCoord`, `Papers.arxiv_2105_14425.unitSectorCoord`,
  `Papers.arxiv_2105_14425.sum_sectorCoord`, `Papers.arxiv_2105_14425.sectorCoord_pos`,
  `Papers.arxiv_2105_14425.barredU`, `Papers.arxiv_2105_14425.barredV`,
  `Papers.arxiv_2105_14425.barredM`, `Papers.arxiv_2105_14425.barredA`,
  `Papers.arxiv_2105_14425.barredBtilde`, `Papers.arxiv_2105_14425.barredMassSq`

## Source correspondence

`CompactifiedParametricRepresentation.tex` (`arXiv:2105.14425v2`):
- Section 2 (``): `incidenceMatrix`, `matsubaraFreq`, `reducedLaplacian`
  (``), `symanzikU` and `symanzikV` (``), `symanzikUTree` and
  `symanzikVTree` (``), `loopMatrix`, `loopLinearVec`, `treeQuadForm`
  (``).
- Section 3 (``): `nearRedDimObjective`, `nearRedDimShift`.
- Section 4 (``): `adjugateLoopMatrix`, `sectorCoord`, `barredU`, `barredV`,
  `barredM`, `barredA`, `barredBtilde`, `barredMassSq`.

## Formalization Notes

None in definitions; compiled-source formula discrepancies are isolated in `Errata.lean`.
-/

@[expose] public section

open Matrix
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2105_14425

/-! ### Oriented Multigraph Incidence and Reduced Laplacian -/

section Incidence

variable {n I : ℕ}

/-- Signed vertex-edge incidence matrix `ε_{v, i}` of an oriented multigraph `G` with `n + 1`
vertices and `I` internal edges: `+1` at `G.src i`, `-1` at `G.tgt i`, and `0` on non-loops when
incident to neither (`0` on self-loops). -/
def incidenceMatrix (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) :
    Matrix (Fin (n + 1)) (Fin I) ℤ :=
  Matrix.of fun v i ↦ (if G.src i = v then 1 else 0) - (if G.tgt i = v then 1 else 0)

/-- Definitional expansion of `Papers.arxiv_2105_14425.incidenceMatrix`. -/
theorem incidenceMatrix_def (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) :
    incidenceMatrix G = Matrix.of fun v i ↦
      (if G.src i = v then 1 else 0) - (if G.tgt i = v then 1 else 0) := rfl

@[simp, grind =]
theorem incidenceMatrix_apply (G : DirectedMultigraph (Fin (n + 1)) (Fin I))
    (v : Fin (n + 1)) (i : Fin I) :
    incidenceMatrix G v i = (if G.src i = v then 1 else 0) - (if G.tgt i = v then 1 else 0) := rfl

/-- Each column of the incidence matrix sums to zero over all `n + 1` vertices. -/
theorem sum_incidenceMatrix_eq_zero (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (i : Fin I) :
    ∑ v : Fin (n + 1), incidenceMatrix G v i = 0 := by
  simp [incidenceMatrix_apply, Finset.sum_sub_distrib]

/-- Real-valued reduced incidence matrix obtained by deleting the reference vertex `Fin.last n`. -/
def reducedIncidence (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) : Matrix (Fin n) (Fin I) ℝ :=
  Matrix.of fun v i ↦ (incidenceMatrix G v.castSucc i : ℝ)

/-- Definitional expansion of `Papers.arxiv_2105_14425.reducedIncidence`. -/
theorem reducedIncidence_def (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) :
    reducedIncidence G = Matrix.of fun v i ↦ (incidenceMatrix G v.castSucc i : ℝ) := rfl

@[simp, grind =]
theorem reducedIncidence_apply (G : DirectedMultigraph (Fin (n + 1)) (Fin I))
    (v : Fin n) (i : Fin I) :
    reducedIncidence G v i = (incidenceMatrix G v.castSucc i : ℝ) := rfl

/-- Symmetric `n × n` reduced Laplacian matrix `[d_G(u)]_{v₁, v₂} = ∑ i, ε_{v₁, i} ε_{v₂, i} / u_i`
for Schwinger parameters `u : Fin I → ℝ`. -/
noncomputable def reducedLaplacian (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (u : Fin I → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun v₁ v₂ ↦ ∑ i : Fin I, reducedIncidence G v₁ i * reducedIncidence G v₂ i / u i

/-- Definitional expansion of `Papers.arxiv_2105_14425.reducedLaplacian`. -/
theorem reducedLaplacian_def (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (u : Fin I → ℝ) :
    reducedLaplacian G u =
      Matrix.of fun v₁ v₂ ↦ ∑ i : Fin I, reducedIncidence G v₁ i * reducedIncidence G v₂ i / u i :=
  rfl

@[simp, grind =]
theorem reducedLaplacian_apply (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (u : Fin I → ℝ)
    (v₁ v₂ : Fin n) :
    reducedLaplacian G u v₁ v₂ =
      ∑ i : Fin I, reducedIncidence G v₁ i * reducedIncidence G v₂ i / u i := rfl

/-- Factorization `d_G(u) = ε_red * diagonal (u⁻¹) * ε_redᵀ`. -/
theorem reducedLaplacian_eq_mul_diagonal (G : DirectedMultigraph (Fin (n + 1)) (Fin I))
    (u : Fin I → ℝ) :
    reducedLaplacian G u =
      reducedIncidence G * Matrix.diagonal (fun i ↦ (u i)⁻¹) * (reducedIncidence G)ᵀ := by
  ext v₁ v₂
  simp only [reducedLaplacian_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_eq_mul_inv]
  ring

/-- The reduced Laplacian `d_G(u)` is symmetric for all parameter assignments `u`. -/
theorem isSymm_reducedLaplacian (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (u : Fin I → ℝ) :
    (reducedLaplacian G u).IsSymm := by
  ext v₁ v₂
  simp only [Matrix.transpose_apply, reducedLaplacian_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Homogeneity of `reducedLaplacian` under uniform scaling of Schwinger parameters:
`d_G(c • u) = c⁻¹ • d_G(u)`. -/
theorem reducedLaplacian_smul (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (c : ℝ)
    (u : Fin I → ℝ) :
    reducedLaplacian G (fun i ↦ c * u i) = c⁻¹ • reducedLaplacian G u := by
  ext v₁ v₂
  simp only [reducedLaplacian_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end Incidence

/-! ### Matsubara Frequencies and Symanzik Polynomials -/

section Symanzik

/-- Matsubara frequency `ω_α^k = (2π / L_α) k` for compactification length `L_α` and `k : ℤ`. -/
noncomputable def matsubaraFreq (Lα : ℝ) (k : ℤ) : ℝ :=
  (2 * Real.pi / Lα) * (k : ℝ)

/-- Definitional expansion of `Papers.arxiv_2105_14425.matsubaraFreq`. -/
theorem matsubaraFreq_def (Lα : ℝ) (k : ℤ) :
    matsubaraFreq Lα k = (2 * Real.pi / Lα) * (k : ℝ) := rfl

@[simp, grind =]
theorem matsubaraFreq_apply (Lα : ℝ) (k : ℤ) :
    matsubaraFreq Lα k = (2 * Real.pi / Lα) * (k : ℝ) := rfl

/-- Zero mode Matsubara frequency vanishes: `ω_α^0 = 0`. -/
theorem matsubaraFreq_zero (Lα : ℝ) : matsubaraFreq Lα 0 = 0 := by
  simp [matsubaraFreq_apply]

/-- Additivity of Matsubara frequencies: `ω_α^{k₁ + k₂} = ω_α^{k₁} + ω_α^{k₂}`. -/
theorem matsubaraFreq_add (Lα : ℝ) (k₁ k₂ : ℤ) :
    matsubaraFreq Lα (k₁ + k₂) = matsubaraFreq Lα k₁ + matsubaraFreq Lα k₂ := by
  simp only [matsubaraFreq_def, Int.cast_add]
  ring

/-- Negation of Matsubara frequencies: `ω_α^{-k} = -ω_α^k`. -/
theorem matsubaraFreq_neg (Lα : ℝ) (k : ℤ) :
    matsubaraFreq Lα (-k) = -matsubaraFreq Lα k := by
  simp only [matsubaraFreq_def, Int.cast_neg]
  ring

variable {n I : ℕ}

/-- First Symanzik polynomial `U(u) = (∏ i, u_i) det d_G(u)` defined via the reduced Laplacian. -/
noncomputable def symanzikU (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (u : Fin I → ℝ) : ℝ :=
  (∏ i : Fin I, u i) * (reducedLaplacian G u).det

/-- Definitional expansion of `Papers.arxiv_2105_14425.symanzikU`. -/
theorem symanzikU_def (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (u : Fin I → ℝ) :
    symanzikU G u = (∏ i : Fin I, u i) * (reducedLaplacian G u).det := rfl

/-- Homogeneity of `symanzikU`: when `n ≤ I` and `c ≠ 0`, `U(c • u) = c ^ (I - n) * U(u)`. -/
theorem symanzikU_smul (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) {c : ℝ} (hc : c ≠ 0)
    (hnI : n ≤ I) (u : Fin I → ℝ) :
    symanzikU G (fun i ↦ c * u i) = c ^ (I - n) * symanzikU G u := by
  rw [symanzikU_def, symanzikU_def, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, reducedLaplacian_smul, Matrix.det_smul, Fintype.card_fin]
  have hpow : c ^ I * (c⁻¹) ^ n = c ^ (I - n) := by
    rw [inv_pow, ← pow_sub₀ c hc hnI]
  linear_combination (∏ i : Fin I, u i) * (reducedLaplacian G u).det * hpow

/-- Second Symanzik polynomial `V(q; u) = U(u) ∑_{v₁, v₂} ⟪q_{v₁}, q_{v₂}⟫ [d_G(u)⁻¹]_{v₁, v₂}` for
external momenta `q` in a real inner product space `E`. -/
noncomputable def symanzikV {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (u : Fin I → ℝ) (q : Fin n → E) : ℝ :=
  symanzikU G u *
    ∑ v₁ : Fin n, ∑ v₂ : Fin n, inner ℝ (q v₁) (q v₂) * (reducedLaplacian G u)⁻¹ v₁ v₂

/-- Definitional expansion of `Papers.arxiv_2105_14425.symanzikV`. -/
theorem symanzikV_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (u : Fin I → ℝ) (q : Fin n → E) :
    symanzikV G u q = symanzikU G u *
      ∑ v₁ : Fin n, ∑ v₂ : Fin n, inner ℝ (q v₁) (q v₂) * (reducedLaplacian G u)⁻¹ v₁ v₂ := rfl

/-- Specialization of `symanzikV` to scalar external momentum components `q : Fin n → ℝ`. -/
theorem symanzikV_real (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (u : Fin I → ℝ)
    (q : Fin n → ℝ) :
    symanzikV G u q =
      symanzikU G u * ∑ v₁ : Fin n, ∑ v₂ : Fin n, q v₁ * q v₂ * (reducedLaplacian G u)⁻¹ v₁ v₂ := by
  rw [symanzikV_def]
  congr 1
  refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm (q v₂) (q v₁)]

/-- Additivity of `symanzikV` across `d` compactified Euclidean coordinates `Fin d → ℝ`. -/
theorem symanzikV_pi {d : ℕ} (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (u : Fin I → ℝ)
    (ω : Fin d → Fin n → ℝ) :
    symanzikV G u (fun v ↦ WithLp.toLp 2 (fun α ↦ ω α v)) =
      ∑ α : Fin d, symanzikV G u (ω α) := by
  simp only [symanzikV_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  have hswap : ∀ v₁ : Fin n,
      (∑ v₂ : Fin n, (∑ α : Fin d, ω α v₂ * ω α v₁) * (reducedLaplacian G u)⁻¹ v₁ v₂) =
        ∑ α : Fin d, ∑ v₂ : Fin n, ω α v₂ * ω α v₁ * (reducedLaplacian G u)⁻¹ v₁ v₂ := by
    intro v₁
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  have h1 :
      (∑ v₁ : Fin n, ∑ v₂ : Fin n,
          (∑ α : Fin d, ω α v₂ * ω α v₁) * (reducedLaplacian G u)⁻¹ v₁ v₂) =
        ∑ α : Fin d, ∑ v₁ : Fin n, ∑ v₂ : Fin n,
          ω α v₂ * ω α v₁ * (reducedLaplacian G u)⁻¹ v₁ v₂ := by
    simp_rw [hswap]
    exact Finset.sum_comm
  rw [h1, Finset.mul_sum]
  simp_rw [RCLike.inner_apply, conj_trivial]

/-- Decomposition `V(P; u) = V(p; u) + ∑ α, V(ω_α; u)` for full `(D - d) + d` external momenta. -/
theorem symanzikV_sum {Dnc d : ℕ} (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (u : Fin I → ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (ω : Fin d → Fin n → ℝ) :
    symanzikV G u (fun v ↦ WithLp.toLp 2 (Sum.elim (p v) (fun α ↦ ω α v))) =
      symanzikV G u p + ∑ α : Fin d, symanzikV G u (ω α) := by
  rw [← symanzikV_pi]
  simp only [symanzikV_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hsplit :
      (∑ v₁ : Fin n, ∑ v₂ : Fin n,
          ((∑ μ : Fin Dnc, p v₂ μ * p v₁ μ) + ∑ α : Fin d, ω α v₂ * ω α v₁) *
            (reducedLaplacian G u)⁻¹ v₁ v₂) =
        (∑ v₁ : Fin n, ∑ v₂ : Fin n,
          (∑ μ : Fin Dnc, p v₂ μ * p v₁ μ) * (reducedLaplacian G u)⁻¹ v₁ v₂) +
        (∑ v₁ : Fin n, ∑ v₂ : Fin n,
          (∑ α : Fin d, ω α v₂ * ω α v₁) * (reducedLaplacian G u)⁻¹ v₁ v₂) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hsplit, mul_add]

/-- Homogeneity of `symanzikV`: when `n ≤ I` and `c ≠ 0`,
`V(q; c • u) = c ^ (I - n + 1) * V(q; u)`. -/
theorem symanzikV_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) {c : ℝ} (hc : c ≠ 0)
    (hnI : n ≤ I) (u : Fin I → ℝ) (q : Fin n → E) :
    symanzikV G (fun i ↦ c * u i) q = c ^ (I - n + 1) * symanzikV G u q := by
  by_cases hdet : (reducedLaplacian G u).det = 0
  · have hU1 : symanzikU G u = 0 := by simp [symanzikU_def, hdet]
    have hU2 : symanzikU G (fun i ↦ c * u i) = 0 := by
      rw [symanzikU_smul G hc hnI, hU1, mul_zero]
    simp [symanzikV_def, hU1, hU2]
  · rw [symanzikV_def, symanzikV_def, symanzikU_smul G hc hnI, reducedLaplacian_smul]
    have hinv : (c⁻¹ • reducedLaplacian G u)⁻¹ = c • (reducedLaplacian G u)⁻¹ := by
      refine Matrix.inv_eq_left_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
        Matrix.nonsing_inv_mul _ (Ne.isUnit hdet)]
    rw [hinv]
    have hsum :
        (∑ v₁ : Fin n, ∑ v₂ : Fin n,
            inner ℝ (q v₁) (q v₂) * (c • (reducedLaplacian G u)⁻¹) v₁ v₂) =
          c * ∑ v₁ : Fin n, ∑ v₂ : Fin n,
            inner ℝ (q v₁) (q v₂) * (reducedLaplacian G u)⁻¹ v₁ v₂ := by
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ by ring
    rw [hsum, pow_succ]
    ring

/-! ### Graph-Theoretic 1-Trees and 2-Trees -/

/-- Finset of all spanning 1-trees of `G`: edge subsets `T` whose restricted undirected multigraph
`G.restrictGraph T` is a tree. -/
noncomputable def spanningTreeFinset (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) :
    Finset (Finset (Fin I)) := by
  classical
  exact Finset.univ.filter fun T : Finset (Fin I) ↦ (G.restrictGraph T).IsTree

/-- Membership characterization for `Papers.arxiv_2105_14425.spanningTreeFinset`. -/
@[simp]
theorem mem_spanningTreeFinset (G : DirectedMultigraph (Fin (n + 1)) (Fin I))
    (T : Finset (Fin I)) :
    T ∈ spanningTreeFinset G ↔ (G.restrictGraph T).IsTree := by
  classical
  simp [spanningTreeFinset]

/-- Tree-sum definition of the first Symanzik polynomial: `U(u) = ∑_{T ∈ 1-trees} ∏_{i ∉ T} u_i`. -/
noncomputable def symanzikUTree (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (u : Fin I → ℝ) :
    ℝ :=
  ∑ T ∈ spanningTreeFinset G, ∏ i ∈ Finset.univ \ T, u i

/-- Definitional expansion of `Papers.arxiv_2105_14425.symanzikUTree`. -/
theorem symanzikUTree_def (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (u : Fin I → ℝ) :
    symanzikUTree G u = ∑ T ∈ spanningTreeFinset G, ∏ i ∈ Finset.univ \ T, u i := rfl

/-- Finset of all spanning 2-trees of `G`: edge subsets `K` whose restricted undirected multigraph
`G.restrictGraph K` is a forest with `2` connected components. -/
noncomputable def twoTreeFinset (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) :
    Finset (Finset (Fin I)) := by
  classical
  exact Finset.univ.filter fun K : Finset (Fin I) ↦
    (G.restrictGraph K).IsForest ∧ (G.restrictGraph K).componentCount = 2

/-- Membership characterization for `Papers.arxiv_2105_14425.twoTreeFinset`. -/
@[simp]
theorem mem_twoTreeFinset (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (K : Finset (Fin I)) :
    K ∈ twoTreeFinset G ↔
      (G.restrictGraph K).IsForest ∧ (G.restrictGraph K).componentCount = 2 := by
  classical
  simp [twoTreeFinset]

/-- For a 2-tree `K`, the vertex component not containing the reference vertex `Fin.last n`. -/
noncomputable def twoTreeComponent (G : DirectedMultigraph (Fin (n + 1)) (Fin I))
    (K : Finset (Fin I)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v : Fin n ↦ ¬ (G.restrictGraph K).Reachable v.castSucc (Fin.last n)

/-- Membership characterization for `Papers.arxiv_2105_14425.twoTreeComponent`. -/
@[simp]
theorem mem_twoTreeComponent (G : DirectedMultigraph (Fin (n + 1)) (Fin I))
    (K : Finset (Fin I)) (v : Fin n) :
    v ∈ twoTreeComponent G K ↔ ¬ (G.restrictGraph K).Reachable v.castSucc (Fin.last n) := by
  classical
  simp [twoTreeComponent]

/-- Total external momentum `Q_K` entering the non-reference component of a 2-tree `K`. -/
noncomputable def twoTreeMomentum {E : Type*} [AddCommMonoid E]
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (K : Finset (Fin I)) (q : Fin n → E) : E :=
  ∑ v ∈ twoTreeComponent G K, q v

/-- Definitional expansion of `Papers.arxiv_2105_14425.twoTreeMomentum`. -/
theorem twoTreeMomentum_def {E : Type*} [AddCommMonoid E]
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (K : Finset (Fin I)) (q : Fin n → E) :
    twoTreeMomentum G K q = ∑ v ∈ twoTreeComponent G K, q v := rfl

/-- Tree-sum definition of the second Symanzik polynomial:
`V(q; u) = ∑_{K ∈ 2-trees} ‖Q_K‖² ∏_{i ∉ K} u_i`. -/
noncomputable def symanzikVTree {E : Type*} [NormedAddCommGroup E]
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (u : Fin I → ℝ) (q : Fin n → E) : ℝ :=
  ∑ K ∈ twoTreeFinset G, ‖twoTreeMomentum G K q‖ ^ 2 * ∏ i ∈ Finset.univ \ K, u i

/-- Definitional expansion of `Papers.arxiv_2105_14425.symanzikVTree`. -/
theorem symanzikVTree_def {E : Type*} [NormedAddCommGroup E]
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) (u : Fin I → ℝ) (q : Fin n → E) :
    symanzikVTree G u q =
      ∑ K ∈ twoTreeFinset G, ‖twoTreeMomentum G K q‖ ^ 2 * ∏ i ∈ Finset.univ \ K, u i := rfl

end Symanzik

/-! ### Trailing Spanning Trees and Todorov Loop-Eliminated Matrices -/

section LoopElimination

variable {n L : ℕ}

/-- The trailing `n = V - 1` internal edges `{L, L + 1, ..., L + n - 1}` eliminated by momentum
conservation in a graph with `I = L + n` internal lines. -/
def trailingTreeEdges (n L : ℕ) : Finset (Fin (L + n)) :=
  Finset.univ.image (Fin.natAdd L)

/-- Definitional expansion of `Papers.arxiv_2105_14425.trailingTreeEdges`. -/
theorem trailingTreeEdges_def (n L : ℕ) :
    trailingTreeEdges n L = Finset.univ.image (Fin.natAdd L) := rfl

@[simp]
theorem mem_trailingTreeEdges (n L : ℕ) (i : Fin (L + n)) :
    i ∈ trailingTreeEdges n L ↔ ∃ v₀ : Fin n, Fin.natAdd L v₀ = i := by
  simp [trailingTreeEdges]

/-- Cardinality of `trailingTreeEdges n L` is `n`. -/
@[simp]
theorem card_trailingTreeEdges (n L : ℕ) : (trailingTreeEdges n L).card = n := by
  rw [trailingTreeEdges_def,
    Finset.card_image_iff.mpr (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)),
    Finset.card_univ, Fintype.card_fin]

/-- Predicate expressing that the trailing `n` edges form a spanning tree of `G`. -/
def IsTrailingSpanningTree (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) : Prop :=
  (G.restrictGraph (trailingTreeEdges n L)).IsTree

/-- Definitional expansion of `Papers.arxiv_2105_14425.IsTrailingSpanningTree`. -/
theorem isTrailingSpanningTree_def (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) :
    IsTrailingSpanningTree G ↔ (G.restrictGraph (trailingTreeEdges n L)).IsTree := Iff.rfl

/-- Characterization of `IsTrailingSpanningTree` via `spanningTreeFinset`. -/
theorem isTrailingSpanningTree_iff (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) :
    IsTrailingSpanningTree G ↔ trailingTreeEdges n L ∈ spanningTreeFinset G := by
  simp [IsTrailingSpanningTree]

/-- Integer `n × n` reduced tree-incidence submatrix `ε̄_{v, v₀} = ε_{v, L + v₀}`. -/
def treeIncidence (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun v v₀ ↦ incidenceMatrix G v.castSucc (Fin.natAdd L v₀)

/-- Definitional expansion of `Papers.arxiv_2105_14425.treeIncidence`. -/
theorem treeIncidence_def (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) :
    treeIncidence G = Matrix.of fun v v₀ ↦ incidenceMatrix G v.castSucc (Fin.natAdd L v₀) := rfl

@[simp, grind =]
theorem treeIncidence_apply (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (v v₀ : Fin n) :
    treeIncidence G v v₀ = incidenceMatrix G v.castSucc (Fin.natAdd L v₀) := rfl

/-- Real-valued `n × n` reduced tree-incidence matrix `ε̄`. -/
def treeIncidenceReal (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) :
    Matrix (Fin n) (Fin n) ℝ :=
  (treeIncidence G).map (Int.cast : ℤ → ℝ)

/-- Definitional expansion of `Papers.arxiv_2105_14425.treeIncidenceReal`. -/
theorem treeIncidenceReal_def (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) :
    treeIncidenceReal G = (treeIncidence G).map (Int.cast : ℤ → ℝ) := rfl

@[simp, grind =]
theorem treeIncidenceReal_apply (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (v v₀ : Fin n) :
    treeIncidenceReal G v v₀ = (treeIncidence G v v₀ : ℝ) := rfl

/-- Real-valued `n × L` reduced loop-incidence matrix `ε_{v, ℓ}` for `ℓ : Fin L`. -/
def loopIncidenceReal (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) :
    Matrix (Fin n) (Fin L) ℝ :=
  Matrix.of fun v ℓ ↦ (incidenceMatrix G v.castSucc (Fin.castAdd n ℓ) : ℝ)

/-- Definitional expansion of `Papers.arxiv_2105_14425.loopIncidenceReal`. -/
theorem loopIncidenceReal_def (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) :
    loopIncidenceReal G =
      Matrix.of fun v ℓ ↦ (incidenceMatrix G v.castSucc (Fin.castAdd n ℓ) : ℝ) :=
  rfl

@[simp, grind =]
theorem loopIncidenceReal_apply (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (v : Fin n) (ℓ : Fin L) :
    loopIncidenceReal G v ℓ = (incidenceMatrix G v.castSucc (Fin.castAdd n ℓ) : ℝ) := rfl

/-- Fundamental cycle routing matrix `C = ε̄⁻¹ * ε_loop` of size `n × L`. -/
noncomputable def loopCycleMatrix (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) :
    Matrix (Fin n) (Fin L) ℝ :=
  (treeIncidenceReal G)⁻¹ * loopIncidenceReal G

/-- Definitional expansion of `Papers.arxiv_2105_14425.loopCycleMatrix`. -/
theorem loopCycleMatrix_def (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) :
    loopCycleMatrix G = (treeIncidenceReal G)⁻¹ * loopIncidenceReal G := rfl

/-- Loop-eliminated `L × L` symmetric quadratic matrix `M(u)` (``):
`M = diag(u_loop) + Cᵀ * diag(u_tree) * C`. -/
noncomputable def loopMatrix (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (u : Fin (L + n) → ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.diagonal (fun ℓ ↦ u (Fin.castAdd n ℓ)) +
    (loopCycleMatrix G)ᵀ * Matrix.diagonal (fun v₀ ↦ u (Fin.natAdd L v₀)) * loopCycleMatrix G

/-- Definitional expansion of `Papers.arxiv_2105_14425.loopMatrix`. -/
theorem loopMatrix_def (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (u : Fin (L + n) → ℝ) :
    loopMatrix G u = Matrix.diagonal (fun ℓ ↦ u (Fin.castAdd n ℓ)) +
      (loopCycleMatrix G)ᵀ * Matrix.diagonal (fun v₀ ↦ u (Fin.natAdd L v₀)) * loopCycleMatrix G :=
  rfl

/-- Entrywise formula for `loopMatrix G u` matching ``. -/
theorem loopMatrix_apply (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (u : Fin (L + n) → ℝ) (ℓ₁ ℓ₂ : Fin L) :
    loopMatrix G u ℓ₁ ℓ₂ =
      (if ℓ₁ = ℓ₂ then u (Fin.castAdd n ℓ₁) else 0) +
        ∑ v₀ : Fin n,
          u (Fin.natAdd L v₀) * loopCycleMatrix G v₀ ℓ₁ * loopCycleMatrix G v₀ ℓ₂ := by
  simp only [loopMatrix_def, Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply,
    Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
  ring

/-- The loop matrix `M(u)` is symmetric for all `u`. -/
theorem isSymm_loopMatrix (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (u : Fin (L + n) → ℝ) : (loopMatrix G u).IsSymm := by
  ext ℓ₁ ℓ₂
  rw [Matrix.transpose_apply, loopMatrix_apply, loopMatrix_apply]
  congr 1
  · by_cases h : ℓ₁ = ℓ₂
    · subst h; simp
    · simp [h, Ne.symm h]
  · refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
    ring

/-- Homogeneity of `loopMatrix`: `M(s • u) = s • M(u)` for every scalar `s : ℝ`. -/
theorem loopMatrix_smul (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (s : ℝ)
    (u : Fin (L + n) → ℝ) :
    loopMatrix G (fun i ↦ s * u i) = s • loopMatrix G u := by
  ext ℓ₁ ℓ₂
  simp only [loopMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : ℓ₁ = ℓ₂
  · subst h
    simp only [↓reduceIte, mul_add]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₀ _ ↦ by ring
  · simp only [h, ↓reduceIte, zero_add]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₀ _ ↦ by ring

/-- Classical adjugate matrix `A(u) = M(u).adjugate` (`A = M⁻¹ det M = U M⁻¹`). -/
noncomputable def adjugateLoopMatrix (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (u : Fin (L + n) → ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  (loopMatrix G u).adjugate

/-- Definitional expansion of `Papers.arxiv_2105_14425.adjugateLoopMatrix`. -/
theorem adjugateLoopMatrix_def (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (u : Fin (L + n) → ℝ) :
    adjugateLoopMatrix G u = (loopMatrix G u).adjugate := rfl

/-- The adjugate loop matrix `A(u)` is symmetric for all `u`. -/
theorem isSymm_adjugateLoopMatrix (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (u : Fin (L + n) → ℝ) : (adjugateLoopMatrix G u).IsSymm := by
  rw [adjugateLoopMatrix_def, Matrix.IsSymm, Matrix.adjugate_transpose]
  exact congrArg Matrix.adjugate (isSymm_loopMatrix G u).eq

/-- Homogeneity of `adjugateLoopMatrix`: `A(s • u) = s ^ (L - 1) • A(u)`. -/
theorem adjugateLoopMatrix_smul (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (s : ℝ) (u : Fin (L + n) → ℝ) :
    adjugateLoopMatrix G (fun i ↦ s * u i) = s ^ (L - 1) • adjugateLoopMatrix G u := by
  rw [adjugateLoopMatrix_def, adjugateLoopMatrix_def, loopMatrix_smul, Matrix.adjugate_smul]
  simp

/-- Loop linear source vector `B(u, q) ∈ ℝ^L` (`` and ``):
`B_ℓ = ∑_{v₀} u_{L + v₀} C_{v₀, ℓ} (ε̄⁻¹ q)_{v₀}`. -/
noncomputable def loopLinearVec (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (u : Fin (L + n) → ℝ) (q : Fin n → ℝ) : Fin L → ℝ :=
  ((loopCycleMatrix G)ᵀ * Matrix.diagonal (fun v₀ ↦ u (Fin.natAdd L v₀))) *ᵥ
    ((treeIncidenceReal G)⁻¹ *ᵥ q)

/-- Definitional expansion of `Papers.arxiv_2105_14425.loopLinearVec`. -/
theorem loopLinearVec_def (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (u : Fin (L + n) → ℝ) (q : Fin n → ℝ) :
    loopLinearVec G u q =
      ((loopCycleMatrix G)ᵀ * Matrix.diagonal (fun v₀ ↦ u (Fin.natAdd L v₀))) *ᵥ
        ((treeIncidenceReal G)⁻¹ *ᵥ q) := rfl

/-- Entrywise expansion of `loopLinearVec G u q` matching ``. -/
theorem loopLinearVec_apply (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (u : Fin (L + n) → ℝ) (q : Fin n → ℝ) (ℓ : Fin L) :
    loopLinearVec G u q ℓ =
      ∑ v₀ : Fin n,
        u (Fin.natAdd L v₀) * loopCycleMatrix G v₀ ℓ * ((treeIncidenceReal G)⁻¹ *ᵥ q) v₀ := by
  simp only [loopLinearVec_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
  ring

/-- Scaling `q` scales `loopLinearVec` linearly. -/
theorem loopLinearVec_smul_q (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (u : Fin (L + n) → ℝ) (c : ℝ) (q : Fin n → ℝ) :
    loopLinearVec G u (c • q) = c • loopLinearVec G u q := by
  rw [loopLinearVec_def, Matrix.mulVec_smul, Matrix.mulVec_smul, ← loopLinearVec_def]

/-- Homogeneity of `loopLinearVec` in Schwinger parameters `u`: `B(s • u, q) = s • B(u, q)`. -/
theorem loopLinearVec_smul_u (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (s : ℝ) (u : Fin (L + n) → ℝ) (q : Fin n → ℝ) :
    loopLinearVec G (fun i ↦ s * u i) q = s • loopLinearVec G u q := by
  ext ℓ
  simp only [loopLinearVec_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v₀ _ ↦ by ring

/-- Tree quadratic form `F(u, q) = ∑_{v₀} u_{L + v₀} ((ε̄⁻¹ q)_{v₀})²` (``). -/
noncomputable def treeQuadForm (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (u : Fin (L + n) → ℝ) (q : Fin n → ℝ) : ℝ :=
  dotProduct ((treeIncidenceReal G)⁻¹ *ᵥ q)
    (Matrix.diagonal (fun v₀ ↦ u (Fin.natAdd L v₀)) *ᵥ ((treeIncidenceReal G)⁻¹ *ᵥ q))

/-- Definitional expansion of `Papers.arxiv_2105_14425.treeQuadForm`. -/
theorem treeQuadForm_def (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (u : Fin (L + n) → ℝ) (q : Fin n → ℝ) :
    treeQuadForm G u q =
      dotProduct ((treeIncidenceReal G)⁻¹ *ᵥ q)
        (Matrix.diagonal (fun v₀ ↦ u (Fin.natAdd L v₀)) *ᵥ ((treeIncidenceReal G)⁻¹ *ᵥ q)) := rfl

/-- Coordinate sum formula for `treeQuadForm G u q` matching ``. -/
theorem treeQuadForm_apply (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (u : Fin (L + n) → ℝ) (q : Fin n → ℝ) :
    treeQuadForm G u q =
      ∑ v₀ : Fin n, u (Fin.natAdd L v₀) * ((treeIncidenceReal G)⁻¹ *ᵥ q) v₀ ^ 2 := by
  simp only [treeQuadForm_def, dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun v₀ _ ↦ by ring

/-- Homogeneity of `treeQuadForm` in Schwinger parameters `u`: `F(s • u, q) = s * F(u, q)`. -/
theorem treeQuadForm_smul_u (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (s : ℝ) (u : Fin (L + n) → ℝ) (q : Fin n → ℝ) :
    treeQuadForm G (fun i ↦ s * u i) q = s * treeQuadForm G u q := by
  simp only [treeQuadForm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v₀ _ ↦ by ring

/-- Near-dimensional-reduction fractional shift vector
`Z̃_α = M⁻¹ B̃_α - round(M⁻¹ B̃_α) ∈ [-1/2, 1/2]^L`. -/
noncomputable def nearRedDimShift (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (u : Fin (L + n) → ℝ) (np : Fin n → ℤ) : Fin L → ℝ :=
  fun ℓ ↦
    let x := ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np v : ℝ))) ℓ
    x - (round x : ℝ)

/-- Definitional expansion of `Papers.arxiv_2105_14425.nearRedDimShift`. -/
theorem nearRedDimShift_def (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (u : Fin (L + n) → ℝ) (np : Fin n → ℤ) (ℓ : Fin L) :
    nearRedDimShift G u np ℓ =
      ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np v : ℝ))) ℓ -
        (round (((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np v : ℝ))) ℓ) : ℝ) := rfl

/-- Near-dimensional-reduction quadratic exponent `G_α(w)` (`Sec:NearRedDim`). -/
noncomputable def nearRedDimObjective (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (u : Fin (L + n) → ℝ) (np : Fin n → ℤ) (w : Fin L → ℤ) : ℝ :=
  let btilde := loopLinearVec G u (fun v ↦ (np v : ℝ))
  let x := (loopMatrix G u)⁻¹ *ᵥ btilde
  let diff : Fin L → ℝ := fun ℓ ↦ (w ℓ : ℝ) - x ℓ
  treeQuadForm G u (fun v ↦ (np v : ℝ)) - dotProduct btilde x +
    dotProduct diff (loopMatrix G u *ᵥ diff)

/-- Definitional expansion of `Papers.arxiv_2105_14425.nearRedDimObjective`. -/
theorem nearRedDimObjective_def (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (u : Fin (L + n) → ℝ) (np : Fin n → ℤ) (w : Fin L → ℤ) :
    nearRedDimObjective G u np w =
      treeQuadForm G u (fun v ↦ (np v : ℝ)) -
        dotProduct (loopLinearVec G u (fun v ↦ (np v : ℝ)))
          ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np v : ℝ))) +
        dotProduct
          (fun ℓ ↦ (w ℓ : ℝ) - ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np v : ℝ))) ℓ)
          (loopMatrix G u *ᵥ
            fun ℓ ↦ (w ℓ : ℝ) - ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np v : ℝ))) ℓ) :=
  rfl

end LoopElimination

/-! ### Sector Parameterization and Barred Quantities -/

section Sectorization

/-- Recursive sector coordinates mapping `(s, t₁, ..., t_m) ∈ (0, ∞) × (0, 1)^m` to Schwinger
parameters `(u₁, ..., u_{m+1}) ∈ (0, ∞)^{m+1}` with `∑ i, u_i = s`. -/
def sectorCoord : (m : ℕ) → ℝ → (Fin m → ℝ) → Fin (m + 1) → ℝ
  | 0, s, _ => fun _ ↦ s
  | m + 1, s, t =>
      Fin.snoc (sectorCoord m (s * t 0) (fun j ↦ t j.succ)) (s * (1 - t 0))

@[simp]
theorem sectorCoord_zero (s : ℝ) (t : Fin 0 → ℝ) (i : Fin 1) :
    sectorCoord 0 s t i = s := rfl

@[simp]
theorem sectorCoord_succ (m : ℕ) (s : ℝ) (t : Fin (m + 1) → ℝ) :
    sectorCoord (m + 1) s t =
      Fin.snoc (sectorCoord m (s * t 0) (fun j ↦ t j.succ)) (s * (1 - t 0)) := rfl

/-- Unit-scale sector coordinates `ū_i(t) = sectorCoord m 1 t i`. -/
def unitSectorCoord (m : ℕ) (t : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  sectorCoord m 1 t

/-- Definitional expansion of `Papers.arxiv_2105_14425.unitSectorCoord`. -/
theorem unitSectorCoord_def (m : ℕ) (t : Fin m → ℝ) :
    unitSectorCoord m t = sectorCoord m 1 t := rfl

/-- Scaling of `sectorCoord` in the radial proper-time coordinate `s`:
`sectorCoord m (c * s) t i = c * sectorCoord m s t i`. -/
theorem sectorCoord_smul (m : ℕ) (c s : ℝ) (t : Fin m → ℝ) (i : Fin (m + 1)) :
    sectorCoord m (c * s) t i = c * sectorCoord m s t i := by
  induction m generalizing c s with
  | zero => simp
  | succ m ih =>
    rw [sectorCoord_succ, sectorCoord_succ]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]; ring
    · simp only [Fin.snoc_castSucc]
      rw [mul_assoc, ih c (s * t 0) (fun k ↦ t k.succ) j]

/-- Representation `sectorCoord m s t i = s * unitSectorCoord m t i`. -/
theorem sectorCoord_eq_mul_unitSectorCoord (m : ℕ) (s : ℝ) (t : Fin m → ℝ) (i : Fin (m + 1)) :
    sectorCoord m s t i = s * unitSectorCoord m t i := by
  rw [unitSectorCoord_def, ← sectorCoord_smul, mul_one]

/-- The sector coordinates partition the radial parameter `s`: `∑ i, u_i(s, t) = s`. -/
theorem sum_sectorCoord (m : ℕ) (s : ℝ) (t : Fin m → ℝ) :
    ∑ i : Fin (m + 1), sectorCoord m s t i = s := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [sectorCoord_succ, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [ih (s * t 0) (fun j ↦ t j.succ)]
    ring

/-- The unit sector coordinates sum to `1`: `∑ i, ū_i(t) = 1`. -/
theorem sum_unitSectorCoord (m : ℕ) (t : Fin m → ℝ) :
    ∑ i : Fin (m + 1), unitSectorCoord m t i = 1 := by
  rw [unitSectorCoord_def, sum_sectorCoord]

/-- Positivity of sector coordinates for `s > 0` and `t ∈ (0, 1)^m`. -/
theorem sectorCoord_pos (m : ℕ) {s : ℝ} (hs : 0 < s) {t : Fin m → ℝ}
    (ht : ∀ j : Fin m, t j ∈ Set.Ioo (0 : ℝ) 1) (i : Fin (m + 1)) :
    0 < sectorCoord m s t i := by
  induction m generalizing s with
  | zero => simpa using hs
  | succ m ih =>
    rw [sectorCoord_succ]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]
      exact mul_pos hs (sub_pos.mpr (ht 0).2)
    · simp only [Fin.snoc_castSucc]
      exact ih (mul_pos hs (ht 0).1) (fun k ↦ ht k.succ) j

/-- Positivity of unit sector coordinates for `t ∈ (0, 1)^m`. -/
theorem unitSectorCoord_pos (m : ℕ) {t : Fin m → ℝ}
    (ht : ∀ j : Fin m, t j ∈ Set.Ioo (0 : ℝ) 1) (i : Fin (m + 1)) :
    0 < unitSectorCoord m t i :=
  sectorCoord_pos m zero_lt_one ht i

/-- Barred first Symanzik polynomial `Ū(t) = U(ū(t))` (``). -/
noncomputable def barredU {n m : ℕ} (G : DirectedMultigraph (Fin (n + 1)) (Fin (m + 1)))
    (t : Fin m → ℝ) : ℝ :=
  symanzikU G (unitSectorCoord m t)

/-- Definitional expansion of `Papers.arxiv_2105_14425.barredU`. -/
theorem barredU_def {n m : ℕ} (G : DirectedMultigraph (Fin (n + 1)) (Fin (m + 1)))
    (t : Fin m → ℝ) :
    barredU G t = symanzikU G (unitSectorCoord m t) := rfl

/-- Barred second Symanzik polynomial `V̄(q; t) = V(q; ū(t))`. -/
noncomputable def barredV {n m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (m + 1))) (q : Fin n → E) (t : Fin m → ℝ) : ℝ :=
  symanzikV G (unitSectorCoord m t) q

/-- Definitional expansion of `Papers.arxiv_2105_14425.barredV`. -/
theorem barredV_def {n m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (m + 1))) (q : Fin n → E) (t : Fin m → ℝ) :
    barredV G q t = symanzikV G (unitSectorCoord m t) q := rfl

/-- Barred loop matrix `M̄(t) = M(ū(t))`. -/
noncomputable def barredM {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (t : Fin m → ℝ) :
    Matrix (Fin L) (Fin L) ℝ :=
  loopMatrix G (fun i ↦ unitSectorCoord m t (Fin.cast hI i))

/-- Definitional expansion of `Papers.arxiv_2105_14425.barredM`. -/
theorem barredM_def {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (t : Fin m → ℝ) :
    barredM hI G t = loopMatrix G (fun i ↦ unitSectorCoord m t (Fin.cast hI i)) := rfl

/-- Barred adjugate matrix `Ā(t) = A(ū(t))`. -/
noncomputable def barredA {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (t : Fin m → ℝ) :
    Matrix (Fin L) (Fin L) ℝ :=
  adjugateLoopMatrix G (fun i ↦ unitSectorCoord m t (Fin.cast hI i))

/-- Definitional expansion of `Papers.arxiv_2105_14425.barredA`. -/
theorem barredA_def {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (t : Fin m → ℝ) :
    barredA hI G t = adjugateLoopMatrix G (fun i ↦ unitSectorCoord m t (Fin.cast hI i)) := rfl

/-- Barred loop mode linear vector `B̄̃_α(t) = B̃_α(ū(t))`. -/
noncomputable def barredBtilde {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (np : Fin n → ℤ) (t : Fin m → ℝ) :
    Fin L → ℝ :=
  loopLinearVec G (fun i ↦ unitSectorCoord m t (Fin.cast hI i)) (fun v ↦ (np v : ℝ))

/-- Definitional expansion of `Papers.arxiv_2105_14425.barredBtilde`. -/
theorem barredBtilde_def {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (np : Fin n → ℤ) (t : Fin m → ℝ) :
    barredBtilde hI G np t =
      loopLinearVec G (fun i ↦ unitSectorCoord m t (Fin.cast hI i)) (fun v ↦ (np v : ℝ)) := rfl

/-- Sector-averaged squared mass `ℳ²(t, m) = ∑ i, ū_i(t) m_i²` (`Eq. 633`). -/
def barredMassSq {m : ℕ} (mass : Fin (m + 1) → ℝ) (t : Fin m → ℝ) : ℝ :=
  ∑ i : Fin (m + 1), unitSectorCoord m t i * (mass i) ^ 2

/-- Definitional expansion of `Papers.arxiv_2105_14425.barredMassSq`. -/
theorem barredMassSq_def {m : ℕ} (mass : Fin (m + 1) → ℝ) (t : Fin m → ℝ) :
    barredMassSq mass t = ∑ i : Fin (m + 1), unitSectorCoord m t i * (mass i) ^ 2 := rfl

/-- In the equal-mass case `m_i = m₀`, `ℳ²(t, m) = m₀²`. -/
theorem barredMassSq_const {m : ℕ} (m₀ : ℝ) (t : Fin m → ℝ) :
    barredMassSq (fun _ ↦ m₀) t = m₀ ^ 2 := by
  rw [barredMassSq_def, ← Finset.sum_mul, sum_unitSectorCoord, one_mul]

/-- Homogeneity of `symanzikU` along sector coordinates: `U(u(s, t)) = s ^ (m + 1 - n) * Ū(t)`. -/
theorem symanzikU_sectorCoord {n m : ℕ} (G : DirectedMultigraph (Fin (n + 1)) (Fin (m + 1)))
    {s : ℝ} (hs : s ≠ 0) (hnI : n ≤ m + 1) (t : Fin m → ℝ) :
    symanzikU G (sectorCoord m s t) = s ^ (m + 1 - n) * barredU G t := by
  rw [barredU_def, ← symanzikU_smul G hs hnI]
  congr 1
  ext i
  exact sectorCoord_eq_mul_unitSectorCoord m s t i

/-- Homogeneity of `symanzikV` along sector coordinates:
`V(q; u(s, t)) = s ^ (m + 1 - n + 1) * V̄(q; t)`. -/
theorem symanzikV_sectorCoord {n m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (G : DirectedMultigraph (Fin (n + 1)) (Fin (m + 1)))
    {s : ℝ} (hs : s ≠ 0) (hnI : n ≤ m + 1) (q : Fin n → E) (t : Fin m → ℝ) :
    symanzikV G (sectorCoord m s t) q = s ^ (m + 1 - n + 1) * barredV G q t := by
  rw [barredV_def, ← symanzikV_smul G hs hnI]
  congr 1
  ext i
  exact sectorCoord_eq_mul_unitSectorCoord m s t i

/-- Homogeneity of `loopMatrix` along sector coordinates: `M(u(s, t)) = s • M̄(t)`. -/
theorem loopMatrix_sectorCoord {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (s : ℝ) (t : Fin m → ℝ) :
    loopMatrix G (fun i ↦ sectorCoord m s t (Fin.cast hI i)) = s • barredM hI G t := by
  rw [barredM_def, ← loopMatrix_smul]
  congr 1
  ext i
  exact sectorCoord_eq_mul_unitSectorCoord m s t (Fin.cast hI i)

/-- Homogeneity of `adjugateLoopMatrix` along sector coordinates:
`A(u(s, t)) = s ^ (L - 1) • Ā(t)`. -/
theorem adjugateLoopMatrix_sectorCoord {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (s : ℝ) (t : Fin m → ℝ) :
    adjugateLoopMatrix G (fun i ↦ sectorCoord m s t (Fin.cast hI i)) =
      s ^ (L - 1) • barredA hI G t := by
  rw [barredA_def, ← adjugateLoopMatrix_smul G]
  congr 1
  ext i
  exact sectorCoord_eq_mul_unitSectorCoord m s t (Fin.cast hI i)

/-- Homogeneity of `loopLinearVec` along sector coordinates: `B̃_α(u(s, t)) = s • B̄̃_α(t)`. -/
theorem loopLinearVec_sectorCoord {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (s : ℝ) (np : Fin n → ℤ)
    (t : Fin m → ℝ) :
    loopLinearVec G (fun i ↦ sectorCoord m s t (Fin.cast hI i)) (fun v ↦ (np v : ℝ)) =
      s • barredBtilde hI G np t := by
  rw [barredBtilde_def, ← loopLinearVec_smul_u]
  congr 1
  ext i
  exact sectorCoord_eq_mul_unitSectorCoord m s t (Fin.cast hI i)

end Sectorization

end Papers.arxiv_2105_14425
