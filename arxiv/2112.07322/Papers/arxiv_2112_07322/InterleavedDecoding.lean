module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxime Bombar, Alain Couvreur, "Right-hand
   side decoding of Gabidulin code and applications", arXiv:2112.07322 (v2),
   https://arxiv.org/abs/2112.07322. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07322.PuncturedDecoding

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Right-Hand Side Decoding of Interleaved Gabidulin Codes and LIGA Cryptanalysis

Formalizes Section 3 of Maxime Bombar and Alain Couvreur, *Right-hand side decoding of Gabidulin
code and applications* (`arXiv:2112.07322v2`):
* `rowSpace_interleavedExtMatrix_eq`, `interleavedRankWeight_eq_rank_interleavedExtMatrix`, and
  `prop_common_row_support`: Proposition 4 (`prop:common_row_support`), identifying the row space
  of the row-wise basis extension matrix $\mathrm{Ext}_{\mathscr{B}}(\mathbf{E})$ with the joint
  row support $\bigsqcup_{i=1}^u \mathrm{RowSupp}_K(\mathbf{e}^{(i)})$ of dimension
  $t = \mathrm{rk}_K(\mathbf{E})$.
* `exists_commonLocatorPolynomial_punctured` and `exists_commonLocatorPolynomial`: Lemma 1
  (`lem:common_locator_polynomial`), constructing a common right error locator $\Lambda \in
  \mathcal{L}_{\le t}$ satisfying $(E_i \circ G) \circ \Lambda \equiv 0 \pmod{X^{q^m} - X}$ for
  any $n \le m$ (and $E_i \circ \Lambda \equiv 0 \pmod{X^{q^m} - X}$ in the full-length case
  $n = m$).
* `interleavedRightWBNL_to_SL`, `exists_nonzero_interleavedRightWBSLSolution`,
  `interleaved_system_counts`, and `recover_interleaved_from_WBSL`: reduction of the interleaved
  nonlinear system `(4)` to the linearized system `(5)` of $u \cdot n$ equations in
  $t + 1 + u(k + t)$ unknowns (decoding radius $t \le \frac{u}{u+1}(n - k)$) and recovery of
  $(C_1, \dots, C_u)$ via right Euclidean division.
* `exists_units_mul_rows_eq_zero_of_rank_le`, `liga_rank_zeta_reduction`,
  `liga_rank_zeta_reduction_of_rank_le`, and `liga_failure_threshold_iff`: Section 3.4 cryptanalytic
  interpretation of the LIGA encryption scheme (`\LIGA{}`), showing that when
  $\zeta = \mathrm{rk}_L(\mathbf{E}) \le u$, invertible row operations over $L$ reduce `(5)` to
  $\zeta \cdot n$ equations in $t + 1 + \zeta(k + t)$ unknowns, which has more unknowns than
  equations iff $t > \frac{\zeta}{\zeta + 1}(n - k) \iff \zeta < \frac{t}{n - k - t}$.
-/

@[expose] public section

noncomputable section

open scoped Matrix
open TauCeti.OreExtension RankMetric

namespace Papers.arxiv_2112_07322

section Interleaved

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L] [FiniteDimensional K L]

omit [Fintype K] [FiniteDimensional K L] in
/-- For any finite $K$-basis $\mathscr{B}$ of $L$, the $K$-row space of the row-wise extension
matrix $\mathrm{Ext}_{\mathscr{B}}(\mathbf{E})$ equals the joint row support
$\bigsqcup_{i=1}^u \mathrm{RowSupp}_K(\mathbf{e}^{(i)})$. -/
theorem rowSpace_interleavedExtMatrix_eq {u n : ℕ} {κ : Type*} [Fintype κ]
    (B : Module.Basis κ K L) (E : Matrix (Fin u) (Fin n) L) :
    LinearMap.range (Matrix.vecMulLinear (interleavedExtMatrix K L B E)) =
      ⨆ i : Fin u, rowSupport K L (E i) := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    rw [Matrix.vecMulLinear_apply]
    have hsum : Matrix.vecMul y (interleavedExtMatrix K L B E) =
        ∑ i : Fin u, Matrix.vecMul (fun r ↦ y (i, r)) (extMatrix K L B (E i)) := by
      ext j
      simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Fintype.sum_prod_type]
      rfl
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    refine Submodule.mem_iSup_of_mem i ?_
    rw [rowSupport_eq_range_vecMulLinear K L B (E i)]
    exact ⟨fun r ↦ y (i, r), rfl⟩
  · refine iSup_le fun i ↦ ?_
    rw [rowSupport_eq_range_vecMulLinear K L B (E i)]
    rintro _ ⟨y, rfl⟩
    refine ⟨fun p ↦ if p.1 = i then y p.2 else 0, ?_⟩
    ext j
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      simp [hi']
    · intro hnot
      exact (hnot (Finset.mem_univ i)).elim

omit [Fintype K] [FiniteDimensional K L] in
/-- For any finite $K$-basis $\mathscr{B}$ of $L$, the basis-free interleaved rank weight
$\mathrm{rk}_K(\mathbf{E})$ equals the matrix rank of $\mathrm{Ext}_{\mathscr{B}}(\mathbf{E})$. -/
theorem interleavedRankWeight_eq_rank_interleavedExtMatrix {u n : ℕ} {κ : Type*} [Finite κ]
    (B : Module.Basis κ K L) (E : Matrix (Fin u) (Fin n) L) :
    interleavedRankWeight K L E = (interleavedExtMatrix K L B E).rank := by
  have : Fintype κ := Fintype.ofFinite κ
  have hlin : (interleavedExtMatrix K L B E).vecMulLinear =
      (interleavedExtMatrix K L B E)ᵀ.mulVecLin := by
    ext v i
    simp [Matrix.vecMul, dotProduct]
  rw [interleavedRankWeight_def, ← rowSpace_interleavedExtMatrix_eq K L B E, hlin,
    ← Matrix.rank_transpose]
  rfl

omit [Fintype K] [FiniteDimensional K L] in
/-- **Proposition 4 (`prop:common_row_support`, `main.tex:537-540`)**:
For every row $i \in \{1, \dots, u\}$, the row support $\mathrm{RowSupp}_K(\mathbf{e}^{(i)})$ is
contained in the joint $K$-row space $\bigsqcup_{j=1}^u \mathrm{RowSupp}_K(\mathbf{e}^{(j)})$,
which has $K$-dimension equal to $t = \mathrm{rk}_K(\mathbf{E})$. -/
theorem prop_common_row_support {u n : ℕ} (E : Matrix (Fin u) (Fin n) L) :
    (∀ i : Fin u,
      rowSupport K L (E i) ≤ ⨆ j : Fin u, rowSupport K L (E j)) ∧
      Module.finrank K
        (iSup (α := Submodule K (Fin n → K)) fun j : Fin u ↦ rowSupport K L (E j)) =
          interleavedRankWeight K L E :=
  ⟨fun i ↦ le_iSup (fun j : Fin u ↦ rowSupport K L (E j)) i, rfl⟩

omit [Fintype K] [FiniteDimensional K L] in
/-- Basis-explicit form of Proposition 4 (`prop:common_row_support`): for any $K$-basis
$\mathscr{B}$ of $L$, every row support $\mathrm{RowSupp}_K(\mathbf{e}^{(i)})$ is contained in
the $K$-row space of $\mathrm{Ext}_{\mathscr{B}}(\mathbf{E})$, which has $K$-dimension
$t = \mathrm{rk}_K(\mathbf{E})$. -/
theorem prop_common_row_support_extMatrix {u n : ℕ} {κ : Type*} [Fintype κ]
    (B : Module.Basis κ K L) (E : Matrix (Fin u) (Fin n) L) :
    (∀ i : Fin u, rowSupport K L (E i) ≤
      LinearMap.range (Matrix.vecMulLinear (interleavedExtMatrix K L B E))) ∧
      Module.finrank K (LinearMap.range (Matrix.vecMulLinear (interleavedExtMatrix K L B E))) =
        interleavedRankWeight K L E := by
  rw [rowSpace_interleavedExtMatrix_eq K L B E]
  exact prop_common_row_support K L E

omit [Fintype K] [Field L] [Algebra K L] [FiniteDimensional K L] in
/-- Standard dot-product bilinear form on `Fin n → K`. -/
private def dotBilin (n : ℕ) : LinearMap.BilinForm K (Fin n → K) :=
  LinearMap.mk₂ K (fun v w : Fin n → K ↦ ∑ j : Fin n, v j * w j)
    (fun v₁ v₂ w ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun c v w ↦ by simp [mul_assoc, Finset.mul_sum])
    (fun v w₁ w₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun c v w ↦ by simp [mul_left_comm, Finset.mul_sum])

omit [Fintype K] [Field L] [Algebra K L] [FiniteDimensional K L] in
/-- Helper: dot-product orthogonal complement of `⊤` in `Fin n → K` is `⊥`. -/
private lemma dotBilin_orthogonal_top (n : ℕ) :
    LinearMap.BilinForm.orthogonal (dotBilin K n) ⊤ = ⊥ := by
  ext v
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_top, forall_true_left,
    Submodule.mem_bot, dotBilin, LinearMap.mk₂_apply]
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun hv w ↦ by subst hv; simp⟩
  have hj := h (Pi.single j 1)
  rw [Finset.sum_eq_single j] at hj
  · simpa using hj
  · intro j' _ hj'
    simp [hj']
  · intro hnot
    exact (hnot (Finset.mem_univ j)).elim

/-- General form of **Lemma 1 (`lem:common_locator_polynomial`)** for arbitrary length $n \le m$:
given $K$-linearly independent evaluation points $g = (g_1, \dots, g_n) \in L^n$, a co-interpolator
$G \in \mathcal{L}$ with $\mathrm{Im}(\mathrm{ev}(G)) = \mathrm{Span}_K(g_1, \dots, g_n)$, an
error matrix $\mathbf{E} \in \mathcal{M}_{u \times n}(L)$ of $K$-rank
$t = \mathrm{rk}_K(\mathbf{E})$, and row interpolators $E_1, \dots, E_u$ of $\mathbf{E}$, there
exists a monic $q$-polynomial $\Lambda \in \mathcal{L}$ of $q$-degree $t$ (in particular
$\Lambda \neq 0$ and $\Lambda \in \mathcal{L}_{\le t}$) such that
$(E_i \circ G) \circ \Lambda \equiv 0 \pmod{X^{q^m} - X}$ for every $i \in \{1, \dots, u\}$. -/
theorem exists_commonLocatorPolynomial_punctured {u n : ℕ} {g : Fin n → L}
    {E : Matrix (Fin u) (Fin n) L} {Epoly : Fin u → QPoly K L} {G : QPoly K L}
    (hE_int : ∀ i : Fin u, IsInterpolator K L g (E i) (Epoly i))
    (hG_rng : LinearMap.range (evalQPoly K L G) = colSupport K L g) :
    ∃ Λ : QPoly K L, Λ.leadingCoeff = 1 ∧ Λ.natDegree = interleavedRankWeight K L E ∧
      ∀ i : Fin u, evalQPoly K L ((Epoly i * G) * Λ) = 0 := by
  have : Fintype L := Module.fintypeOfFintype (Module.finBasis K L)
  let m := Module.finrank K L
  let t := interleavedRankWeight K L E
  let B := Module.finBasis K L
  let V : Submodule K (Fin n → K) := ⨆ i : Fin u, rowSupport K L (E i)
  let evalRows : (Fin n → K) →ₗ[K] (Fin u → L) :=
    { toFun := fun v i ↦ ∑ j : Fin n, v j • E i j
      map_add' := fun v₁ v₂ ↦ by
        ext i
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext i
        simp [mul_smul, Finset.smul_sum] }
  have hker_evalRows :
      LinearMap.ker evalRows = LinearMap.BilinForm.orthogonal (dotBilin K n) V := by
    ext v
    simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply,
      LinearMap.BilinForm.mem_orthogonal_iff, dotBilin, LinearMap.mk₂_apply]
    constructor
    · intro hv w hw
      have hw_mem : w ∈ LinearMap.range (Matrix.vecMulLinear (interleavedExtMatrix K L B E)) := by
        rw [rowSpace_interleavedExtMatrix_eq K L B E]
        exact hw
      rcases hw_mem with ⟨y, rfl⟩
      simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct]
      calc ∑ j : Fin n, (∑ p : Fin u × Fin m, y p * interleavedExtMatrix K L B E p j) * v j
          = ∑ p : Fin u × Fin m, y p * ∑ j : Fin n, v j * B.repr (E p.1 j) p.2 := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            change y p * interleavedExtMatrix K L B E p j * v j =
              y p * (v j * interleavedExtMatrix K L B E p j)
            ring
        _ = 0 := by
            refine Finset.sum_eq_zero fun p _ ↦ ?_
            have hcoord : ∑ j : Fin n, v j * B.repr (E p.1 j) p.2 = 0 := by
              have h0 := congrArg (fun z : L ↦ B.repr z p.2) (hv p.1)
              rw [map_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
              simpa [evalRows, map_sum, map_smul, smul_eq_mul] using h0
            rw [hcoord, mul_zero]
    · intro horth i
      apply B.repr.injective
      ext r
      have hlhs : B.repr (evalRows v i) r = ∑ j : Fin n, v j * B.repr (E i j) r := by
        simp [evalRows, map_sum, map_smul, smul_eq_mul]
      rw [hlhs, map_zero, Finsupp.coe_zero, Pi.zero_apply]
      have hrow_mem : (fun j : Fin n ↦ B.repr (E i j) r) ∈ V := by
        refine Submodule.mem_iSup_of_mem i ?_
        rw [rowSupport_eq_range_vecMulLinear K L B (E i)]
        refine ⟨Pi.single r 1, ?_⟩
        ext j
        simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, extMatrix_apply]
        rw [Finset.sum_eq_single r]
        · simp
        · intro r' _ hr'
          simp [hr']
        · intro hnot
          exact (hnot (Finset.mem_univ r)).elim
      have hdot := horth _ hrow_mem
      simpa [mul_comm] using hdot
  have hrefl : (dotBilin K n).IsRefl := by
    intro v w h
    simp only [dotBilin, LinearMap.mk₂_apply] at h ⊢
    rw [← h]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hker_dim : Module.finrank K (LinearMap.ker evalRows) = n - t := by
    have horth := (dotBilin K n).finrank_add_finrank_orthogonal hrefl V
    rw [dotBilin_orthogonal_top K n, inf_bot_eq, finrank_bot, add_zero,
      Module.finrank_pi, Fintype.card_fin] at horth
    rw [hker_evalRows]
    change interleavedRankWeight K L E +
      Module.finrank K (LinearMap.BilinForm.orthogonal (dotBilin K n) V) = n at horth
    dsimp [t]
    omega
  have hrng_evalRows : Module.finrank K (LinearMap.range evalRows) = t := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evalRows
    rw [Module.finrank_pi, Fintype.card_fin, hker_dim] at hrn
    have ht_le_n : t ≤ n := by
      have hle : Module.finrank K V ≤ Module.finrank K (Fin n → K) := Submodule.finrank_le V
      rw [Module.finrank_pi, Fintype.card_fin] at hle
      exact hle
    omega
  let T : L →ₗ[K] (Fin u → L) :=
    { toFun := fun x i ↦ evalQPoly K L (Epoly i * G) x
      map_add' := fun x₁ x₂ ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp }
  have hrng_T_eq : LinearMap.range T = LinearMap.range evalRows := by
    ext w
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      have hGx : evalQPoly K L G x ∈ Submodule.span K (Set.range g) := by
        rw [← colSupport_def, ← hG_rng]
        exact ⟨x, rfl⟩
      have hex : ∀ z ∈ Submodule.span K (Set.range g),
          ∃ v : Fin n → K, ∑ j : Fin n, v j • g j = z := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨j, rfl⟩
          exact ⟨Pi.single j 1, by simp⟩
        | zero => exact ⟨0, by simp⟩
        | add u₁ u₂ _ _ hu₁ hu₂ =>
          rcases hu₁ with ⟨v₁, hv₁⟩
          rcases hu₂ with ⟨v₂, hv₂⟩
          exact ⟨v₁ + v₂, by simp [add_smul, Finset.sum_add_distrib, hv₁, hv₂]⟩
        | smul c u₁ _ hu₁ =>
          rcases hu₁ with ⟨v₁, hv₁⟩
          exact ⟨c • v₁, by simp [mul_smul, ← Finset.smul_sum, hv₁]⟩
      rcases hex _ hGx with ⟨v, hv⟩
      refine ⟨v, funext fun i ↦ ?_⟩
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_apply_eq_comp, ← hv, map_sum,
        map_smul, evalRows]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hE_int i j]
    · rintro ⟨v, rfl⟩
      have hsum_mem : (∑ j : Fin n, v j • g j) ∈ LinearMap.range (evalQPoly K L G) := by
        rw [hG_rng, colSupport_def]
        exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      rcases hsum_mem with ⟨x, hx⟩
      refine ⟨x, funext fun i ↦ ?_⟩
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_apply_eq_comp, hx, map_sum,
        map_smul, evalRows]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hE_int i j]
  have hker_T_dim : Module.finrank K (LinearMap.ker T) = m - t := by
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [hrng_T_eq, hrng_evalRows] at hrn
    dsimp [m]
    omega
  obtain ⟨Λ, hΛ_monic, hΛ_deg, hΛ_rng⟩ := exists_monic_range_eq_subspace K L (LinearMap.ker T)
  have ht_le_m : t ≤ m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [hrng_T_eq, hrng_evalRows] at hrn
    dsimp [m]
    omega
  refine ⟨Λ, hΛ_monic, ?_, fun i ↦ ?_⟩
  · rw [hΛ_deg, hker_T_dim]
    omega
  · ext x
    have hx_ker : evalQPoly K L Λ x ∈ LinearMap.ker T := by
      rw [← hΛ_rng]
      exact ⟨x, rfl⟩
    rw [LinearMap.mem_ker, funext_iff] at hx_ker
    simpa [T, map_mul, mul_apply_eq_comp] using hx_ker i

/-- **Lemma 1 (`lem:common_locator_polynomial`, `main.tex:567-573`)** in the full-length case
$n = m = [L:K]$: given $K$-linearly independent evaluation points $g = (g_1, \dots, g_n) \in L^n$,
an error matrix $\mathbf{E} \in \mathcal{M}_{u \times n}(L)$ of $K$-rank
$t = \mathrm{rk}_K(\mathbf{E})$, and row interpolators $E_1, \dots, E_u$ of $\mathbf{E}$, there
exists a monic $q$-polynomial $\Lambda \in \mathcal{L}$ of $q$-degree $t$ (hence $\Lambda \neq 0$
and $\Lambda \in \mathcal{L}_{\le t}$) such that
$E_i \circ \Lambda \equiv 0 \pmod{X^{q^m} - X}$ for all $i \in \{1, \dots, u\}$. -/
theorem exists_commonLocatorPolynomial {u n : ℕ} (hn : n = Module.finrank K L)
    {g : Fin n → L} (hg : LinearIndependent K g)
    {E : Matrix (Fin u) (Fin n) L} {Epoly : Fin u → QPoly K L}
    (hE_int : ∀ i : Fin u, IsInterpolator K L g (E i) (Epoly i)) :
    ∃ Λ : QPoly K L, Λ.leadingCoeff = 1 ∧ Λ.natDegree = interleavedRankWeight K L E ∧
      ∀ i : Fin u, evalQPoly K L (Epoly i * Λ) = 0 := by
  have hG1_rng : LinearMap.range (evalQPoly K L (1 : QPoly K L)) = colSupport K L g := by
    have hspan_top : colSupport K L g = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [colSupport_def, finrank_span_eq_card hg]; simp [hn])
    rw [hspan_top, eq_top_iff]
    intro x _
    refine ⟨x, ?_⟩
    rw [map_one]
    rfl
  obtain ⟨Λ, hmonic, hdeg, hev⟩ :=
    exists_commonLocatorPolynomial_punctured K L hE_int hG1_rng
  refine ⟨Λ, hmonic, hdeg, fun i ↦ ?_⟩
  simpa using hev i

omit [FiniteDimensional K L] in
/-- Linearization `(4) → (5)` (`main.tex:578-594`): every solution $(\Lambda, (C_i)_i)$ of the
interleaved nonlinear system `(4)` yields a solution $(\Lambda, (C_i \circ \Lambda)_i)$ of the
interleaved linearized system `(5)`. -/
theorem interleavedRightWBNL_to_SL {u n t k : ℕ} {g : Fin n → L}
    {Y : Fin u → QPoly K L} {Λ : QPoly K L} {C : Fin u → QPoly K L}
    (hsol : IsInterleavedRightWBNLSolution K L g Y t k Λ C) :
    IsInterleavedRightWBSLSolution K L g Y t k Λ (fun i ↦ C i * Λ) := by
  rcases hsol with ⟨heq, hΛ, hC⟩
  refine ⟨heq, hΛ, fun i ↦ ?_⟩
  have hnl_i : IsRightWBNLSolution K L g (Y i) t k Λ (C i) := ⟨heq i, hΛ, hC i⟩
  exact (rightWBNL_to_rightWBSL K L hnl_i).2.2

/-- Existence of a nonzero solution $(\Lambda, (N_i)_i)$ to the interleaved linearized system `(5)`
with $\Lambda$ monic of $q$-degree $t = \mathrm{rk}_K(\mathbf{E})$ and $N_i = C_i \circ \Lambda$. -/
theorem exists_nonzero_interleavedRightWBSLSolution {u n k : ℕ} (hn : n = Module.finrank K L)
    {g : Fin n → L} (hg : LinearIndependent K g)
    {Y C Epoly : Fin u → QPoly K L} {E : Matrix (Fin u) (Fin n) L}
    (hY : ∀ i : Fin u, Y i = C i + Epoly i)
    (hC : ∀ i : Fin u, C i ∈ qPolyLT K L k)
    (hE_int : ∀ i : Fin u, IsInterpolator K L g (E i) (Epoly i)) :
    ∃ Λ : QPoly K L, Λ.leadingCoeff = 1 ∧ Λ ≠ 0 ∧
      IsInterleavedRightWBSLSolution K L g Y (interleavedRankWeight K L E) k Λ
        (fun i ↦ C i * Λ) := by
  obtain ⟨Λ, hΛ_monic, hΛ_deg, hEΛ⟩ := exists_commonLocatorPolynomial K L hn hg hE_int
  have hΛ_ne : Λ ≠ 0 := fun h0 ↦ by simp [h0] at hΛ_monic
  have hnl : IsInterleavedRightWBNLSolution K L g Y (interleavedRankWeight K L E) k Λ C := by
    refine ⟨fun i j ↦ ?_, ?_, hC⟩
    · rw [hY i, add_mul, map_add, LinearMap.add_apply, hEΛ i, LinearMap.zero_apply, add_zero]
    · rw [mem_qPolyLE_iff, hΛ_deg]
  exact ⟨Λ, hΛ_monic, hΛ_ne, interleavedRightWBNL_to_SL K L hnl⟩

omit [Field K] [Fintype K] [Field L] [Algebra K L] [FiniteDimensional K L] in
/-- Equation and unknown count comparison for system `(5)` (`main.tex:595-597`):
system `(5)` has $u \cdot n$ homogeneous $L$-linear equations in $(t + 1) + u \cdot (k + t)$
unknowns, and the number of non-trivial unknowns $(t + 1) + u(k + t) - 1$ is at most $u \cdot n$
if and only if $(u + 1) \cdot t \le u \cdot (n - k)$ (i.e. $t \le \frac{u}{u+1}(n - k)$). -/
theorem interleaved_system_counts {u n k t : ℕ} (hk : k ≤ n) :
    ((t + 1) + u * (k + t) ≤ u * n + 1) ↔ ((u + 1) * t ≤ u * (n - k)) := by
  have h1 : (u + 1) * t = u * t + t := by ring
  have h2 : u * (k + t) = u * k + u * t := by ring
  have h3 : u * (n - k) + u * k = u * n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hk]
  omega

omit [FiniteDimensional K L] in
/-- Unique codeword recovery from system `(5)` (`main.tex:598-599`): whenever $(\Lambda, N)$
satisfies $\Lambda \neq 0$ and $N_i = C_i \circ \Lambda$, right Euclidean division of $N_i$ by
$\Lambda$ yields quotient $C_i$ and remainder $0$ for every $i \in \{1, \dots, u\}$. -/
theorem recover_interleaved_from_WBSL {u : ℕ} {Λ : QPoly K L} (hΛ_ne : Λ ≠ 0)
    {C N : Fin u → QPoly K L} (hN : ∀ i : Fin u, N i = C i * Λ) :
    ∀ (i : Fin u) (Q R : QPoly K L),
      N i = Q * Λ + R → (R = 0 ∨ R.natDegree < Λ.natDegree) → Q = C i ∧ R = 0 := by
  intro i Q R hdecomp hR
  have heq : Q * Λ + R = C i * Λ + 0 := by rw [← hdecomp, hN i, add_zero]
  exact rightDivMod_unique K L hΛ_ne heq hR (Or.inl rfl)

omit [Fintype K] [FiniteDimensional K L] in
/-- Helper (`main.tex:648-653`): multiplying a row vector $v \in L^n$ by a scalar $a \in L$
cannot enlarge its $K$-row support. -/
lemma rowSupport_smul_le {n : ℕ} (a : L) (v : Fin n → L) :
    rowSupport K L (a • v) ≤ rowSupport K L v := by
  rintro _ ⟨φ, rfl⟩
  refine ⟨φ.comp (LinearMap.mulLeft K a), ?_⟩
  ext j
  rfl

omit [Fintype K] [FiniteDimensional K L] in
/-- Helper: left multiplication of $\mathbf{E} \in \mathcal{M}_{u \times n}(L)$ by any matrix
$S \in \mathcal{M}_{u' \times u}(L)$ does not increase the interleaved $K$-rank weight. -/
theorem interleavedRankWeight_mul_le {u' u n : ℕ}
    (S : Matrix (Fin u') (Fin u) L) (E : Matrix (Fin u) (Fin n) L) :
    interleavedRankWeight K L (S * E) ≤ interleavedRankWeight K L E := by
  refine Submodule.finrank_mono ?_
  refine iSup_le fun i' ↦ ?_
  have hrow : (S * E) i' = ∑ i : Fin u, S i' i • E i := by
    ext j
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [hrow]
  have hsub : rowSupport K L (∑ i : Fin u, S i' i • E i) ≤
      ⨆ i : Fin u, rowSupport K L (S i' i • E i) := by
    rintro _ ⟨φ, rfl⟩
    have hvec : dualEvalMap K L (∑ i : Fin u, S i' i • E i) φ =
        ∑ i : Fin u, dualEvalMap K L (S i' i • E i) φ := by
      ext j
      simp [map_sum]
    rw [hvec]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨φ, rfl⟩
  exact hsub.trans (iSup_mono fun i ↦ rowSupport_smul_le K L (S i' i) (E i))

omit [Fintype K] [FiniteDimensional K L] in
/-- Invertible $L$-row operations preserve the interleaved $K$-rank weight
$\mathrm{rk}_K(\mathbf{E})$. -/
theorem interleavedRankWeight_units_mul {u n : ℕ}
    (S : (Matrix (Fin u) (Fin u) L)ˣ) (E : Matrix (Fin u) (Fin n) L) :
    interleavedRankWeight K L (S.val * E) = interleavedRankWeight K L E := by
  refine le_antisymm (interleavedRankWeight_mul_le K L S.val E) ?_
  have hinv : S.inv * (S.val * E) = E := by
    rw [← Matrix.mul_assoc, S.inv_val, Matrix.one_mul]
  calc interleavedRankWeight K L E
      = interleavedRankWeight K L (S.inv * (S.val * E)) := by rw [hinv]
    _ ≤ interleavedRankWeight K L (S.val * E) :=
        interleavedRankWeight_mul_le K L S.inv (S.val * E)

omit [Field K] [Fintype K] [Algebra K L] [FiniteDimensional K L] in
/-- Row reduction by $\mathrm{GL}_u(L)$: any matrix $\mathbf{E} \in \mathcal{M}_{u \times n}(L)$
of $L$-rank at most $\zeta \le u$ admits an invertible row-operation matrix $S \in \mathrm{GL}_u(L)$
such that rows $i \ge \zeta$ of $S \mathbf{E}$ vanish identically. -/
theorem exists_units_mul_rows_eq_zero_of_rank_le {u n ζ : ℕ} (hζ : ζ ≤ u)
    (E : Matrix (Fin u) (Fin n) L) (hrk : E.rank ≤ ζ) :
    ∃ S : (Matrix (Fin u) (Fin u) L)ˣ,
      ∀ i : Fin u, ζ ≤ i.1 → (S.val * E) i = 0 := by
  classical
  let K_ker : Submodule L (Fin u → L) := LinearMap.ker (Matrix.vecMulLinear E)
  have hlin : E.vecMulLinear = Eᵀ.mulVecLin := by
    ext v j
    simp [Matrix.vecMul, dotProduct, mul_comm]
  have hrng_dim : Module.finrank L (LinearMap.range (Matrix.vecMulLinear E)) = E.rank := by
    rw [hlin, ← Matrix.rank_transpose]
    rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.vecMulLinear E)
  rw [hrng_dim, Module.finrank_pi, Fintype.card_fin] at hrn
  have hker_ge : u - ζ ≤ Module.finrank L K_ker := by
    dsimp [K_ker]
    omega
  let bK : Module.Basis (Fin (Module.finrank L K_ker)) L K_ker := Module.finBasis L K_ker
  let v : Fin (u - ζ) → (Fin u → L) := fun r ↦ (bK ⟨r.1, Nat.lt_of_lt_of_le r.2 hker_ge⟩).1
  have hv_li : LinearIndependent L v := by
    have hcomp : v = K_ker.subtype ∘ (fun r : Fin (u - ζ) ↦
        bK ⟨r.1, Nat.lt_of_lt_of_le r.2 hker_ge⟩) := rfl
    rw [hcomp]
    refine LinearIndependent.map' ?_ K_ker.subtype (Submodule.ker_subtype K_ker)
    exact bK.linearIndependent.comp _ fun r₁ r₂ h ↦
      Fin.ext (congrArg (Fin.val : Fin (Module.finrank L K_ker) → ℕ) h)
  have hs_ind : LinearIndepOn L id (Set.range v) := hv_li.linearIndepOn_id
  let ι := hs_ind.extend (Set.subset_univ (Set.range v))
  let bExt : Module.Basis ι L (Fin u → L) := Module.Basis.extend hs_ind
  have hcard_ι : Fintype.card ι = u := by
    have h1 := Module.finrank_eq_card_basis bExt
    rw [Module.finrank_pi, Fintype.card_fin] at h1
    exact h1.symm
  let f : Fin (u - ζ) ↪ ι :=
    ⟨fun r ↦ ⟨v r, hs_ind.subset_extend (Set.subset_univ (Set.range v)) ⟨r, rfl⟩⟩,
      fun r₁ r₂ h ↦ hv_li.injective (congrArg (Subtype.val : ι → (Fin u → L)) h)⟩
  let eComp : Fin ζ ≃ {x : ι // x ∉ Set.range f} :=
    (Fintype.equivFinOfCardEq (by
      have hsum := Fintype.card_subtype_compl (· ∈ Set.range f)
      have hcard_rng : Fintype.card (Set.range f) = u - ζ := by
        rw [Fintype.card_range]
        exact Fintype.card_fin (u - ζ)
      rw [hsum, hcard_ι, hcard_rng]
      omega)).symm
  let eSum : Fin ζ ⊕ Fin (u - ζ) ≃ ι :=
    (Equiv.sumComm _ _).trans
      ((Equiv.sumCongr (Equiv.ofInjective f f.injective) eComp).trans
        (Equiv.sumCompl (· ∈ Set.range f)))
  have hζ_add : ζ + (u - ζ) = u := Nat.add_sub_of_le hζ
  let eIdx : Fin u ≃ ι :=
    (finCongr hζ_add.symm).trans (finSumFinEquiv.symm.trans eSum)
  let B : Module.Basis (Fin u) L (Fin u → L) := bExt.reindex eIdx.symm
  have hB_ker : ∀ i : Fin u, ζ ≤ i.1 → B i ∈ K_ker := by
    intro i hi
    have hlt_sub : i.1 - ζ < u - ζ := by omega
    let r : Fin (u - ζ) := ⟨i.1 - ζ, hlt_sub⟩
    have hi_eq : (finCongr hζ_add.symm) i = finSumFinEquiv (Sum.inr r) := by
      ext
      simp [r, finSumFinEquiv, Fin.natAdd]
      omega
    have heIdx : eIdx i = f r := by
      simp [eIdx, hi_eq, eSum, Equiv.sumCompl_apply_inl]
    have hBi : B i = v r := by
      simp only [B, Module.Basis.reindex_apply, Equiv.symm_symm, heIdx, bExt, f]
      exact Module.Basis.extend_apply_self hs_ind (f r)
    rw [hBi]
    exact (bK ⟨r.1, Nat.lt_of_lt_of_le r.2 hker_ge⟩).2
  let M : Matrix (Fin u) (Fin u) L := Matrix.of fun i j ↦ B i j
  have hM_transpose : Mᵀ = (Pi.basisFun L (Fin u)).toMatrix B := by
    ext j i
    simp [M, Module.Basis.toMatrix_apply]
  have : Invertible Mᵀ := by
    rw [hM_transpose]
    exact (Pi.basisFun L (Fin u)).invertibleToMatrix B
  have hM_unit : IsUnit M.det := by
    rw [← Matrix.det_transpose]
    exact Matrix.isUnit_det_of_invertible Mᵀ
  refine ⟨M.nonsingInvUnit hM_unit, fun i hi ↦ ?_⟩
  ext j
  have hrow_eq : (M.nonsingInvUnit hM_unit).val i = B i := rfl
  have hmul_j : ((M.nonsingInvUnit hM_unit).val * E) i j = Matrix.vecMulLinear E (B i) j := by
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, hrow_eq]
  rw [hmul_j, LinearMap.mem_ker.mp (hB_ker i hi), Pi.zero_apply]

omit [FiniteDimensional K L] in
/-- **Section 3.4 LIGA Rank-$\zeta$ Row-Space Reduction (`main.tex:648-653`)**:
Let $\mathbf{Y} = \mathbf{C} + \mathbf{E} \in \mathcal{M}_{u \times n}(L)$ with
$\mathbf{C} \in I\mathscr{G}_{u, k}(\mathbf{g})$ and $\zeta \le u$. If an invertible row-change
matrix $S \in \mathrm{GL}_u(L)$ reduces $\mathbf{E}$ so that rows $i \ge \zeta$ of $S \mathbf{E}$
vanish, let $\widetilde{\mathbf{Y}}, \widetilde{\mathbf{C}}, \widetilde{\mathbf{E}} \in
\mathcal{M}_{\zeta \times n}(L)$ be the top $\zeta$ rows of $S \mathbf{Y}, S \mathbf{C},
S \mathbf{E}$. Then:
1. $\widetilde{\mathbf{Y}} = \widetilde{\mathbf{C}} + \widetilde{\mathbf{E}}$;
2. $\widetilde{\mathbf{C}} \in I\mathscr{G}_{\zeta, k}(\mathbf{g})$;
3. $\mathrm{rk}_K(\widetilde{\mathbf{E}}) = \mathrm{rk}_K(\mathbf{E})$,
so the reduced system `(5)` has $\zeta \cdot n$ equations in $t + 1 + \zeta(k + t)$ unknowns
with the same $K$-error rank $t = \mathrm{rk}_K(\mathbf{E})$. -/
theorem liga_rank_zeta_reduction {u n k ζ : ℕ} (hζ : ζ ≤ u) {g : Fin n → L}
    {Y C E : Matrix (Fin u) (Fin n) L} (hY : Y = C + E)
    (hC : C ∈ interleavedGabidulinCode K L u g k)
    (S : (Matrix (Fin u) (Fin u) L)ˣ)
    (hzero : ∀ i : Fin u, ζ ≤ i.1 → (S.val * E) i = 0) :
    let Y' : Matrix (Fin ζ) (Fin n) L :=
      Matrix.of fun r j ↦ (S.val * Y) ⟨r.1, Nat.lt_of_lt_of_le r.2 hζ⟩ j
    let C' : Matrix (Fin ζ) (Fin n) L :=
      Matrix.of fun r j ↦ (S.val * C) ⟨r.1, Nat.lt_of_lt_of_le r.2 hζ⟩ j
    let E' : Matrix (Fin ζ) (Fin n) L :=
      Matrix.of fun r j ↦ (S.val * E) ⟨r.1, Nat.lt_of_lt_of_le r.2 hζ⟩ j
    Y' = C' + E' ∧
      C' ∈ interleavedGabidulinCode K L ζ g k ∧
      interleavedRankWeight K L E' = interleavedRankWeight K L E := by
  let emb : Fin ζ → Fin u := fun r ↦ ⟨r.1, Nat.lt_of_lt_of_le r.2 hζ⟩
  let P : Matrix (Fin ζ) (Fin u) L := Matrix.of fun r i ↦ if emb r = i then 1 else 0
  let Y' : Matrix (Fin ζ) (Fin n) L := Matrix.of fun r j ↦ (S.val * Y) (emb r) j
  let C' : Matrix (Fin ζ) (Fin n) L := Matrix.of fun r j ↦ (S.val * C) (emb r) j
  let E' : Matrix (Fin ζ) (Fin n) L := Matrix.of fun r j ↦ (S.val * E) (emb r) j
  have hY'_eq : Y' = C' + E' := by
    ext r j
    simp [Y', C', E', hY, Matrix.mul_add]
  have hC'_mem : C' ∈ interleavedGabidulinCode K L ζ g k := by
    intro r
    have hrow : C' r = ∑ i : Fin u, S.val (emb r) i • C i := by
      ext j
      simp [C', Matrix.mul_apply, Finset.sum_apply]
    rw [hrow]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hC i)
  have hE'_eq_mul : E' = P * (S.val * E) := by
    ext r j
    simp [E', P, Matrix.mul_apply]
  have hE'_rk : interleavedRankWeight K L E' = interleavedRankWeight K L E := by
    refine le_antisymm ?_ ?_
    · rw [hE'_eq_mul, ← interleavedRankWeight_units_mul K L S E]
      exact interleavedRankWeight_mul_le K L P (S.val * E)
    · rw [← interleavedRankWeight_units_mul K L S E]
      refine Submodule.finrank_mono ?_
      refine iSup_le fun i ↦ ?_
      by_cases hi : ζ ≤ i.1
      · rw [hzero i hi]
        have hbot : rowSupport K L (0 : Fin n → L) = ⊥ := by
          rw [eq_bot_iff]
          rintro _ ⟨φ, rfl⟩
          ext j
          simp
        rw [hbot]
        exact bot_le
      · push Not at hi
        let r : Fin ζ := ⟨i.1, hi⟩
        have hri : E' r = (S.val * E) i := by
          ext j
          rfl
        rw [← hri]
        exact le_iSup (fun r' : Fin ζ ↦ rowSupport K L (E' r')) r
  exact ⟨hY'_eq, hC'_mem, hE'_rk⟩

omit [FiniteDimensional K L] in
/-- **Section 3.4 LIGA Rank-$\zeta$ Reduction from $L$-Rank Hypothesis (`main.tex:648-653`)**:
Whenever $\mathbf{Y} = \mathbf{C} + \mathbf{E} \in \mathcal{M}_{u \times n}(L)$ with
$\mathbf{C} \in I\mathscr{G}_{u, k}(\mathbf{g})$ and $L$-rank $\mathbf{rank}_L(\mathbf{E}) \le
\zeta \le u$, there exists $S \in \mathrm{GL}_u(L)$ reducing $(\mathbf{Y}, \mathbf{C}, \mathbf{E})$
to $(\widetilde{\mathbf{Y}}, \widetilde{\mathbf{C}}, \widetilde{\mathbf{E}}) \in
\mathcal{M}_{\zeta \times n}(L)$ with $\widetilde{\mathbf{Y}} = \widetilde{\mathbf{C}} +
\widetilde{\mathbf{E}}$, $\widetilde{\mathbf{C}} \in I\mathscr{G}_{\zeta, k}(\mathbf{g})$, and
$\mathrm{rk}_K(\widetilde{\mathbf{E}}) = \mathrm{rk}_K(\mathbf{E})$. -/
theorem liga_rank_zeta_reduction_of_rank_le {u n k ζ : ℕ} (hζ : ζ ≤ u) {g : Fin n → L}
    {Y C E : Matrix (Fin u) (Fin n) L} (hY : Y = C + E)
    (hC : C ∈ interleavedGabidulinCode K L u g k) (hrk : E.rank ≤ ζ) :
    ∃ S : (Matrix (Fin u) (Fin u) L)ˣ,
      let Y' : Matrix (Fin ζ) (Fin n) L :=
        Matrix.of fun r j ↦ (S.val * Y) ⟨r.1, Nat.lt_of_lt_of_le r.2 hζ⟩ j
      let C' : Matrix (Fin ζ) (Fin n) L :=
        Matrix.of fun r j ↦ (S.val * C) ⟨r.1, Nat.lt_of_lt_of_le r.2 hζ⟩ j
      let E' : Matrix (Fin ζ) (Fin n) L :=
        Matrix.of fun r j ↦ (S.val * E) ⟨r.1, Nat.lt_of_lt_of_le r.2 hζ⟩ j
      Y' = C' + E' ∧
        C' ∈ interleavedGabidulinCode K L ζ g k ∧
        interleavedRankWeight K L E' = interleavedRankWeight K L E := by
  obtain ⟨S, hzero⟩ := exists_units_mul_rows_eq_zero_of_rank_le L hζ E hrk
  exact ⟨S, liga_rank_zeta_reduction K L hζ hY hC S hzero⟩

omit [Field K] [Fintype K] [Field L] [Algebra K L] [FiniteDimensional K L] in
/-- **LIGA Failure Condition Equivalence (`main.tex:654-656`)**:
For $n > k + t$, the reduced system `(5)` of $\zeta \cdot n$ equations in
$t + 1 + \zeta(k + t)$ unknowns has strictly more unknowns than equations
($t + 1 + \zeta(k + t) > \zeta \cdot n$, equivalently $t > \frac{\zeta}{\zeta + 1}(n - k)$)
if and only if $\zeta < \frac{t}{n - k - t}$ (i.e. $\zeta \cdot (n - k - t) < t$). -/
theorem liga_failure_threshold_iff {n k t ζ : ℕ} (hnt : k + t < n) :
    ((ζ + 1) * t > ζ * (n - k)) ↔ (ζ * (n - k - t) < t) := by
  have h1 : (ζ + 1) * t = ζ * t + t := by ring
  have h2 : ζ * (n - k - t) + ζ * t = ζ * (n - k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  omega

end Interleaved

end Papers.arxiv_2112_07322
