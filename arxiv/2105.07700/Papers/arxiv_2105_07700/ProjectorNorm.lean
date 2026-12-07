module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Nevskii, "On Properties of a
   Regular Simplex Inscribed into a Ball", arXiv:2105.07700v1, https://arxiv.org/abs/2105.07700v1,
   DOI: https://doi.org/10.18255/1818-1015-2021-2-186-197. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07700.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.AffineSpace.Basis

/-!
# Interpolation Projector Norms, Affine Invariance, and Regular Simplices

Exact operator-norm formulas for linear Lagrange interpolation projectors on compact subsets and
Euclidean balls of $\mathbb{R}^n$, affine-transformation characterizations (Lemma 1 and Theorem 3),
and the closed-form norm formula for regular simplices inscribed in Euclidean balls from
Mikhail Nevskii, *On Properties of a Regular Simplex Inscribed into a Ball* (`arXiv:2105.07700`).

## Main declarations

* `lebesgueFun`: the Lebesgue function $\lambda(x) = \sum_{j=1}^{n+1} |\lambda_j(x)|$.
* `opNorm_interpProjector_eq_sSup` and `exists_max_lebesgueFun_eq_opNorm`: exact characterization
  $\|P\|_\Omega = \max_{x \in \Omega} \sum_{j=1}^{n+1} |\lambda_j(x)|$.
* `opNorm_interpProjector_eq_barycentric`: barycentric coordinate formula for $\|P\|_\Omega$.
* `opNorm_interpProjector_ball`: closed-form norm of an interpolation projector on a Euclidean
  ball $B(x^{(0)}; R)$.
* `existsUnique_affineEquiv_simplex` (Lemma 1): existence, uniqueness, matrix formula, and
  Lagrange formula for the affine transformation mapping a simplex $S$ onto $S'$.
* `opNorm_interpProjector_map_affineEquiv` (Theorem 3): affine invariance $\|P\|_\Omega =
  \|P'\|_{\Omega'}$ of the interpolation projector norm.
* `opNorm_interpProjector_regularSimplex`: norm formula $\|P\|_B = \max\{\psi(a), \psi(a+1)\}$
  for a regular simplex inscribed in a ball $B$.

## Source correspondence

* Section 1: Lebesgue constant formula for $\|P\|_\Omega$, barycentric formula
  (Eq. (2)), general ball formula (Eq. (3)), and regular inscribed simplex norm formula
  (Eq. (4)).
* Section 3: Lemma 1 (Eq. (12), Eq. (13)) and Theorem 3.

-/

public section

noncomputable section

open Finset Module Metric
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2105_07700

-- ## Lebesgue function and operator norm on compact sets

/-- The Lebesgue function $\lambda(x) = \sum_{j=1}^{n+1} |\lambda_j(x)|$ of an $n$-simplex $S$. -/
@[expose] def lebesgueFun {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin (n + 1), |lagrangePoly s j x|

/-- Definitional unfolding of `lebesgueFun`. -/
theorem lebesgueFun_def {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (x : EuclideanSpace ℝ (Fin n)) :
    lebesgueFun s x = ∑ j : Fin (n + 1), |lagrangePoly s j x| :=
  rfl

/-- `lebesgueFun s x` is always at least `1`. -/
theorem one_le_lebesgueFun {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (x : EuclideanSpace ℝ (Fin n)) :
    1 ≤ lebesgueFun s x := by
  calc (1 : ℝ) = ∑ j : Fin (n + 1), lagrangePoly s j x := (sum_lagrangePoly_eq_one s x).symm
    _ ≤ ∑ j : Fin (n + 1), |lagrangePoly s j x| :=
      Finset.sum_le_sum fun j _ ↦ le_abs_self _

/-- `lebesgueFun s` is continuous on $\mathbb{R}^n$. -/
theorem continuous_lebesgueFun {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    Continuous (lebesgueFun s) := by
  unfold lebesgueFun
  have hterm (j : Fin (n + 1)) : Continuous fun x ↦ |lagrangePoly s j x| :=
    ((lagrangePoly s j).continuous_of_finiteDimensional).abs
  fun_prop

/-- Given distinct points $x^{(1)}, \dots, x^{(n+1)} \in \mathbb{R}^n$ and target values
$c_1, \dots, c_{n+1} \in [-1, 1]$, there exists a continuous function
$g : \mathbb{R}^n \to \mathbb{R}$ with $|g(x)| \le 1$ everywhere and $g(x^{(j)}) = c_j$. -/
private theorem exists_continuous_bound_one_apply_eq {n : ℕ}
    {x : Fin (n + 1) → EuclideanSpace ℝ (Fin n)} (hx : Function.Injective x)
    (c : Fin (n + 1) → ℝ) (hc : ∀ j, |c j| ≤ 1) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, Continuous g ∧ (∀ z, |g z| ≤ 1) ∧ ∀ j, g (x j) = c j := by
  let pairs : Finset (Fin (n + 1) × Fin (n + 1)) :=
    Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let δ : ℝ := if h : pairs.Nonempty then
    (pairs.inf' h fun p ↦ dist (x p.1) (x p.2)) / 2 else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · refine half_pos ((Finset.lt_inf'_iff h).mpr fun p hp ↦ ?_)
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      exact dist_pos.mpr fun heq ↦ hne (hx heq)
    · exact zero_lt_one
  have hδ_le {i j : Fin (n + 1)} (hij : i ≠ j) : 2 * δ ≤ dist (x i) (x j) := by
    have hmem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hne : pairs.Nonempty := ⟨(i, j), hmem⟩
    have hinf : pairs.inf' hne (fun p ↦ dist (x p.1) (x p.2)) ≤ dist (x i) (x j) :=
      Finset.inf'_le _ hmem
    have hδ_eq : δ = (pairs.inf' hne fun p ↦ dist (x p.1) (x p.2)) / 2 := by
      simp [δ, hne]
    linarith
  let φ : Fin (n + 1) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun j z ↦ max 0 (1 - dist z (x j) / δ)
  have hφ_cont (j : Fin (n + 1)) : Continuous (φ j) := by
    dsimp only [φ]
    fun_prop
  have hφ_nonneg (j : Fin (n + 1)) (z : EuclideanSpace ℝ (Fin n)) : 0 ≤ φ j z := le_max_left _ _
  have hφ_le_one (j : Fin (n + 1)) (z : EuclideanSpace ℝ (Fin n)) : φ j z ≤ 1 := by
    refine max_le zero_le_one ?_
    have : 0 ≤ dist z (x j) / δ := div_nonneg dist_nonneg hδ_pos.le
    linarith
  have hφ_self (j : Fin (n + 1)) : φ j (x j) = 1 := by
    simp [φ]
  have hφ_disj (z : EuclideanSpace ℝ (Fin n)) {i j : Fin (n + 1)} (hij : i ≠ j)
      (hi : 0 < φ i z) : φ j z = 0 := by
    have hdi : dist z (x i) < δ := by
      have : 0 < 1 - dist z (x i) / δ := by
        simpa [φ] using hi
      exact (div_lt_one hδ_pos).mp (by linarith)
    have hdj : δ ≤ dist z (x j) := by
      have htri := dist_triangle (x i) z (x j)
      rw [dist_comm (x i) z] at htri
      linarith [hδ_le hij]
    apply max_eq_left
    have : 1 ≤ dist z (x j) / δ := (one_le_div hδ_pos).mpr hdj
    linarith
  refine ⟨fun z ↦ ∑ j : Fin (n + 1), c j * φ j z, by fun_prop, fun z ↦ ?_, fun k ↦ ?_⟩
  · dsimp only
    by_cases hex : ∃ j : Fin (n + 1), 0 < φ j z
    · obtain ⟨j₀, hj₀⟩ := hex
      have hsum : ∑ j : Fin (n + 1), c j * φ j z = c j₀ * φ j₀ z := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        have herase : ∑ j ∈ Finset.univ.erase j₀, c j * φ j z = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [hφ_disj z (Finset.ne_of_mem_erase hj).symm hj₀, mul_zero]
        rw [herase, add_zero]
      rw [hsum, abs_mul, abs_of_nonneg (hφ_nonneg j₀ z)]
      nlinarith [hc j₀, hφ_le_one j₀ z, abs_nonneg (c j₀)]
    · push Not at hex
      have hsum : ∑ j : Fin (n + 1), c j * φ j z = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h0 : φ j z = 0 := le_antisymm (hex j) (hφ_nonneg j z)
        rw [h0, mul_zero]
      rw [hsum, abs_zero]
      exact zero_le_one
  · dsimp only
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hφ_self k, mul_one]
    have herase : ∑ j ∈ Finset.univ.erase k, c j * φ j (x k) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hφ_disj (x k) (Finset.ne_of_mem_erase hj).symm (by rw [hφ_self k]; exact zero_lt_one),
        mul_zero]
    rw [herase, add_zero]

/-- On any compact set $\Omega \subseteq \mathbb{R}^n$ containing the vertices of $S$, the
Lebesgue function attains its maximum at some $y \in \Omega$, and $\|P\|_\Omega = \lambda(y)$. -/
theorem exists_max_lebesgueFun_eq_opNorm {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompact Ω)
    (hs : ∀ j : Fin (n + 1), s.points j ∈ Ω) :
    let : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
    ∃ y ∈ Ω, (∀ x ∈ Ω, lebesgueFun s x ≤ lebesgueFun s y) ∧
      ‖interpProjector s Ω hs‖ = lebesgueFun s y := by
  intro _
  have hne : Ω.Nonempty := ⟨s.points 0, hs 0⟩
  obtain ⟨y, hyΩ, hmax⟩ := hΩ.exists_isMaxOn hne (continuous_lebesgueFun s).continuousOn
  refine ⟨y, hyΩ, fun x hx ↦ hmax hx, le_antisymm ?_ ?_⟩
  · refine IntegralEquation.opNorm_lagrangeProjectorCLM_le_of_lebesgue _ _
      (le_trans zero_le_one (one_le_lebesgueFun s y)) fun z ↦ ?_
    simpa [lebesgueFun] using hmax z.2
  · let c : Fin (n + 1) → ℝ := fun j ↦ if 0 ≤ lagrangePoly s j y then 1 else -1
    have hc (j : Fin (n + 1)) : |c j| ≤ 1 := by
      dsimp only [c]; split_ifs <;> norm_num
    obtain ⟨g, hg_cont, hg_bound, hg_eq⟩ :=
      exists_continuous_bound_one_apply_eq s.independent.injective c hc
    let f : C(Ω, ℝ) := ⟨fun z ↦ g z.1, hg_cont.comp continuous_subtype_val⟩
    have hf_norm : ‖f‖ ≤ 1 := by
      rw [ContinuousMap.norm_le _ zero_le_one]
      intro z
      simpa [f, Real.norm_eq_abs] using hg_bound z.1
    have hval : interpProjector s Ω hs f ⟨y, hyΩ⟩ = lebesgueFun s y := by
      rw [interpProjector_apply, lebesgueFun]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change g (s.points j) * lagrangePoly s j y = |lagrangePoly s j y|
      rw [hg_eq j]
      dsimp only [c]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · have h0' : lagrangePoly s j y < 0 := lt_of_not_ge h0
        rw [neg_one_mul, abs_of_neg h0']
    calc lebesgueFun s y = |interpProjector s Ω hs f ⟨y, hyΩ⟩| := by
          rw [hval, abs_of_nonneg (le_trans zero_le_one (one_le_lebesgueFun s y))]
      _ ≤ ‖interpProjector s Ω hs f‖ := by
          rw [← Real.norm_eq_abs]
          exact ContinuousMap.norm_coe_le_norm _ _
      _ ≤ ‖interpProjector s Ω hs‖ * ‖f‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖interpProjector s Ω hs‖ * 1 :=
          mul_le_mul_of_nonneg_left hf_norm (norm_nonneg _)
      _ = ‖interpProjector s Ω hs‖ := mul_one _

/-- Operator norm formula $\|P\|_\Omega = \sup_{x \in \Omega} \sum_{j=1}^{n+1} |\lambda_j(x)|$. -/
theorem opNorm_interpProjector_eq_sSup {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompact Ω)
    (hs : ∀ j : Fin (n + 1), s.points j ∈ Ω) :
    let : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
    ‖interpProjector s Ω hs‖ = sSup ((lebesgueFun s) '' Ω) := by
  intro _
  obtain ⟨y, hyΩ, hmax, hop⟩ := exists_max_lebesgueFun_eq_opNorm s hΩ hs
  rw [hop]
  refine le_antisymm (le_csSup ⟨lebesgueFun s y, ?_⟩ ⟨y, hyΩ, rfl⟩)
    (csSup_le ⟨lebesgueFun s y, ⟨y, hyΩ, rfl⟩⟩ ?_)
  · rintro _ ⟨x, hx, rfl⟩; exact hmax x hx
  · rintro _ ⟨x, hx, rfl⟩; exact hmax x hx

/-- Barycentric coordinate formula (Section 1, Eq. (2)):
$\|P\|_\Omega = \sup \{ \sum_{j=1}^{n+1} |\beta_j| : \sum_{j=1}^{n+1} \beta_j x^{(j)} \in \Omega,
\sum_{j=1}^{n+1} \beta_j = 1 \}$. -/
theorem opNorm_interpProjector_eq_barycentric {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompact Ω)
    (hs : ∀ j : Fin (n + 1), s.points j ∈ Ω) :
    let : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
    ‖interpProjector s Ω hs‖ =
      sSup {r : ℝ | ∃ β : Fin (n + 1) → ℝ,
        (∑ j : Fin (n + 1), β j • s.points j) ∈ Ω ∧
        ∑ j : Fin (n + 1), β j = 1 ∧
        r = ∑ j : Fin (n + 1), |β j|} := by
  intro _
  rw [opNorm_interpProjector_eq_sSup s hΩ hs]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, lebesgueFun]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun j ↦ lagrangePoly s j x,
      by simpa using hx, sum_lagrangePoly_eq_one s x, rfl⟩
  · rintro ⟨β, hx, hsum, rfl⟩
    refine ⟨∑ j : Fin (n + 1), β j • s.points j, hx, ?_⟩
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hcomb : Finset.univ.affineCombination ℝ s.points β =
        ∑ k : Fin (n + 1), β k • s.points k :=
      Finset.affineCombination_eq_linear_combination _ _ _ hsum
    rw [← hcomb]
    exact (FiniteElement.simplexAffineBasis s).coord_apply_combination_of_mem
      (Finset.mem_univ j) hsum

-- ## Vertex matrix inverse and Euclidean ball norm formula

/-- In coordinates, the basic Lagrange polynomials $\lambda_j(x)$ are given by the columns of
$\mathbf{S}^{-1}$: $\lambda_j(x) = \sum_{i=1}^n (\mathbf{S}^{-1})_{i, j} x_i +
(\mathbf{S}^{-1})_{n+1, j}$. -/
theorem lagrangePoly_eq_vertexMatrix_inv {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin n)) :
    lagrangePoly s j x =
      (∑ i : Fin n, (vertexMatrix s)⁻¹ i.castSucc j * x i) +
        (vertexMatrix s)⁻¹ (Fin.last n) j := by
  have hunit : IsUnit (vertexMatrix s).det := by
    by_contra hnu
    have hdet0 : (vertexMatrix s).det = 0 := by_contra fun h0 ↦ hnu (Ne.isUnit h0)
    have hdetT : (vertexMatrix s)ᵀ.det = 0 := by rw [Matrix.det_transpose, hdet0]
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    have hsum_c : ∑ k : Fin (n + 1), c k = 0 := by
      have hlast := congr_fun hc_mul (Fin.last n)
      simpa [Matrix.mulVec, dotProduct, vertexMatrix_last] using hlast
    have hcomb_zero : Finset.univ.weightedVSub s.points c = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum_c 0,
        Finset.weightedVSubOfPoint_apply]
      ext i
      have hi := congr_fun hc_mul i.castSucc
      simp only [Matrix.mulVec, Matrix.transpose_apply, vertexMatrix_castSucc, dotProduct,
        Pi.zero_apply] at hi
      simpa [mul_comm] using hi
    have hc_zero : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))), c k = 0 :=
      s.independent Finset.univ c hsum_c hcomb_zero
    exact hc_ne (funext fun k ↦ hc_zero k (Finset.mem_univ k))
  have hmul : vertexMatrix s * (vertexMatrix s)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hunit
  let rhs : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ :=
    { toFun := fun z ↦ (∑ i : Fin n, (vertexMatrix s)⁻¹ i.castSucc j * z i) +
        (vertexMatrix s)⁻¹ (Fin.last n) j
      linear :=
        { toFun := fun v ↦ ∑ i : Fin n, (vertexMatrix s)⁻¹ i.castSucc j * v i
          map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r v ↦ by
            simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
            refine Finset.sum_congr rfl fun i _ ↦ by ring }
      map_vadd' := fun z v ↦ by
        simp only [vadd_eq_add, PiLp.add_apply, mul_add, Finset.sum_add_distrib,
          LinearMap.coe_mk, AddHom.coe_mk]
        ring }
  have hagree : ∀ k : Fin (n + 1), lagrangePoly s j (s.points k) = rhs (s.points k) := by
    intro k
    have hentry := congr_fun (congr_fun hmul k) j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at hentry
    simp only [vertexMatrix_castSucc, vertexMatrix_last, one_mul, Matrix.one_apply] at hentry
    dsimp only [rhs]
    rcases eq_or_ne k j with rfl | hkj
    · simp only [lagrangePoly_apply_self, ite_true] at hentry ⊢
      calc (1 : ℝ) = (∑ x : Fin n, (s.points k).ofLp x * (vertexMatrix s)⁻¹ x.castSucc k) +
            (vertexMatrix s)⁻¹ (Fin.last n) k := hentry.symm
        _ = (∑ i : Fin n, (vertexMatrix s)⁻¹ i.castSucc k * (s.points k) i) +
            (vertexMatrix s)⁻¹ (Fin.last n) k := by
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · simp only [lagrangePoly_apply_ne s hkj.symm, ite_eq_right hkj] at hentry ⊢
      calc (0 : ℝ) = (∑ x : Fin n, (s.points k).ofLp x * (vertexMatrix s)⁻¹ x.castSucc j) +
            (vertexMatrix s)⁻¹ (Fin.last n) j := hentry.symm
        _ = (∑ i : Fin n, (vertexMatrix s)⁻¹ i.castSucc j * (s.points k) i) +
            (vertexMatrix s)⁻¹ (Fin.last n) j := by
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hext : lagrangePoly s j = rhs := by
    refine AffineMap.ext_on (FiniteElement.simplexAffineBasis s).tot ?_
    rintro _ ⟨k, rfl⟩
    exact hagree k
  exact congr_fun (congr_arg DFunLike.coe hext) x

/-- General Euclidean ball norm formula (Section 1, Eq. (3)): for $B = B(x^{(0)}; R)$
with $R > 0$,
$\|P\|_B = \sup_{f \in \{-1, 1\}^{n+1}} \left[ R \left(\sum_{i=1}^n \left(\sum_{j=1}^{n+1}
f_j l_{ij}\right)^2\right)^{1/2} + \left|\sum_{j=1}^{n+1} f_j \lambda_j(x^{(0)})\right| \right]$. -/
theorem opNorm_interpProjector_ball {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (hs : ∀ j : Fin (n + 1), s.points j ∈ Metric.closedBall x₀ R) :
    ‖interpProjector s (Metric.closedBall x₀ R) hs‖ =
      ⨆ f : Fin (n + 1) → Bool,
        R * Real.sqrt (∑ i : Fin n,
          (∑ j : Fin (n + 1), (if f j then (1 : ℝ) else -1) *
            (vertexMatrix s)⁻¹ i.castSucc j) ^ 2) +
        |∑ j : Fin (n + 1), (if f j then (1 : ℝ) else -1) * lagrangePoly s j x₀| := by
  have hcomp : IsCompact (Metric.closedBall x₀ R) := isCompact_closedBall x₀ R
  rw [opNorm_interpProjector_eq_sSup s hcomp hs]
  let signVal : Bool → ℝ := fun b ↦ if b then 1 else -1
  let term : (Fin (n + 1) → Bool) → ℝ := fun f ↦
    R * Real.sqrt (∑ i : Fin n,
      (∑ j : Fin (n + 1), signVal (f j) * (vertexMatrix s)⁻¹ i.castSucc j) ^ 2) +
    |∑ j : Fin (n + 1), signVal (f j) * lagrangePoly s j x₀|
  have hlin (f : Fin (n + 1) → Bool) (x : EuclideanSpace ℝ (Fin n)) :
      ∑ j : Fin (n + 1), signVal (f j) * lagrangePoly s j x =
        ⟪WithLp.toLp 2 (fun i : Fin n ↦ ∑ j : Fin (n + 1),
          signVal (f j) * (vertexMatrix s)⁻¹ i.castSucc j), x - x₀⟫_ℝ +
        ∑ j : Fin (n + 1), signVal (f j) * lagrangePoly s j x₀ := by
    have hdiff (j : Fin (n + 1)) :
        lagrangePoly s j x - lagrangePoly s j x₀ =
          ∑ i : Fin n, (vertexMatrix s)⁻¹ i.castSucc j * (x i - x₀ i) := by
      rw [lagrangePoly_eq_vertexMatrix_inv s j x, lagrangePoly_eq_vertexMatrix_inv s j x₀]
      ring_nf
      rw [← Finset.sum_sub_distrib]
    have hsum_diff :
        ∑ j : Fin (n + 1), signVal (f j) * (lagrangePoly s j x - lagrangePoly s j x₀) =
          ⟪WithLp.toLp 2 (fun i : Fin n ↦ ∑ j : Fin (n + 1),
            signVal (f j) * (vertexMatrix s)⁻¹ i.castSucc j), x - x₀⟫_ℝ := by
      simp_rw [hdiff, Finset.mul_sum]
      rw [Finset.sum_comm, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, PiLp.sub_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfac (j : Fin (n + 1)) :
          signVal (f j) * ((vertexMatrix s)⁻¹ i.castSucc j * (x.ofLp i - x₀.ofLp i)) =
            (x.ofLp i - x₀.ofLp i) * (signVal (f j) * (vertexMatrix s)⁻¹ i.castSucc j) := by ring
      simp_rw [hfac, ← Finset.mul_sum]
    linarith [show ∑ j : Fin (n + 1), signVal (f j) * (lagrangePoly s j x - lagrangePoly s j x₀) =
      (∑ j : Fin (n + 1), signVal (f j) * lagrangePoly s j x) -
      (∑ j : Fin (n + 1), signVal (f j) * lagrangePoly s j x₀) by
        simp [mul_sub, Finset.sum_sub_distrib]]
  have hle_ball (f : Fin (n + 1) → Bool) {x : EuclideanSpace ℝ (Fin n)}
      (hx : x ∈ Metric.closedBall x₀ R) :
      ∑ j : Fin (n + 1), signVal (f j) * lagrangePoly s j x ≤ term f := by
    rw [hlin f x]
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦
      ∑ j : Fin (n + 1), signVal (f j) * (vertexMatrix s)⁻¹ i.castSucc j)
    have hv_norm : ‖v‖ = Real.sqrt (∑ i : Fin n,
        (∑ j : Fin (n + 1), signVal (f j) * (vertexMatrix s)⁻¹ i.castSucc j) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp [v, Real.norm_eq_abs, sq_abs]
    have hx_norm : ‖x - x₀‖ ≤ R := by simpa [dist_eq_norm] using hx
    calc ⟪v, x - x₀⟫_ℝ + ∑ j, signVal (f j) * lagrangePoly s j x₀
        ≤ |⟪v, x - x₀⟫_ℝ| + |∑ j, signVal (f j) * lagrangePoly s j x₀| :=
          add_le_add (le_abs_self _) (le_abs_self _)
      _ ≤ ‖v‖ * ‖x - x₀‖ + |∑ j, signVal (f j) * lagrangePoly s j x₀| := by
          gcongr
          simpa [Real.norm_eq_abs] using abs_real_inner_le_norm v (x - x₀)
      _ ≤ ‖v‖ * R + |∑ j, signVal (f j) * lagrangePoly s j x₀| := by
          gcongr
      _ = term f := by
          dsimp only [term]
          rw [hv_norm, mul_comm R]
  have hattain (f : Fin (n + 1) → Bool) :
      ∃ x ∈ Metric.closedBall x₀ R, term f ≤ lebesgueFun s x := by
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦
      ∑ j : Fin (n + 1), signVal (f j) * (vertexMatrix s)⁻¹ i.castSucc j)
    let c₀ : ℝ := ∑ j : Fin (n + 1), signVal (f j) * lagrangePoly s j x₀
    let eps : ℝ := if 0 ≤ c₀ then 1 else -1
    have heps_mul : eps * c₀ = |c₀| := by
      dsimp only [eps]
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · have h0' : c₀ < 0 := lt_of_not_ge h0
        rw [neg_one_mul, abs_of_neg h0']
    have heps_abs : |eps| = 1 := by dsimp only [eps]; split_ifs <;> norm_num
    by_cases hv0 : v = 0
    · refine ⟨x₀, Metric.mem_closedBall_self hR.le, ?_⟩
      have hv_sqrt : Real.sqrt (∑ i : Fin n,
          (∑ j : Fin (n + 1), signVal (f j) * (vertexMatrix s)⁻¹ i.castSucc j) ^ 2) = 0 := by
        have h0 : ‖v‖ = 0 := by simp [hv0]
        rw [EuclideanSpace.norm_eq] at h0
        simpa [v, Real.norm_eq_abs, sq_abs] using h0
      have hterm0 : term f = |c₀| := by
        dsimp only [term, c₀]; rw [hv_sqrt, mul_zero, zero_add]
      rw [hterm0]
      calc |c₀| ≤ ∑ j : Fin (n + 1), |signVal (f j) * lagrangePoly s j x₀| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = lebesgueFun s x₀ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul]
            have hsign : |signVal (f j)| = 1 := by
              dsimp only [signVal]; cases f j <;> norm_num
            rw [hsign, one_mul]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let x : EuclideanSpace ℝ (Fin n) := x₀ + (eps * R / ‖v‖) • v
      have hx_mem : x ∈ Metric.closedBall x₀ R := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        simp only [x, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
          heps_abs, one_mul, abs_of_pos hR, abs_of_pos hv_pos]
        rw [div_mul_cancel₀ _ hv_pos.ne']
      refine ⟨x, hx_mem, ?_⟩
      have hinner : ⟪v, x - x₀⟫_ℝ = eps * (R * ‖v‖) := by
        simp only [x, add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hv_pos.ne']
      have hv_norm : ‖v‖ = Real.sqrt (∑ i : Fin n,
          (∑ j : Fin (n + 1), signVal (f j) * (vertexMatrix s)⁻¹ i.castSucc j) ^ 2) := by
        rw [EuclideanSpace.norm_eq]
        simp [v, Real.norm_eq_abs, sq_abs]
      have hlin_x : ∑ j : Fin (n + 1), signVal (f j) * lagrangePoly s j x =
          eps * term f := by
        have heps_sq : eps ^ 2 = 1 := by
          dsimp only [eps]; split_ifs <;> norm_num
        rw [hlin f x, hinner]
        dsimp only [term]
        rw [← hv_norm]
        change eps * (R * ‖v‖) + c₀ = eps * (R * ‖v‖ + |c₀|)
        rw [← heps_mul]
        linear_combination -c₀ * heps_sq
      have hterm_nonneg : 0 ≤ term f := by
        dsimp only [term]
        positivity
      calc term f = |eps * term f| := by
            rw [abs_mul, heps_abs, one_mul, abs_of_nonneg hterm_nonneg]
        _ = |∑ j : Fin (n + 1), signVal (f j) * lagrangePoly s j x| := by
            rw [hlin_x]
        _ ≤ ∑ j : Fin (n + 1), |signVal (f j) * lagrangePoly s j x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = lebesgueFun s x := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul]
            have hsign : |signVal (f j)| = 1 := by
              dsimp only [signVal]; cases f j <;> norm_num
            rw [hsign, one_mul]
  have hne_f : Nonempty (Fin (n + 1) → Bool) := ⟨fun _ ↦ true⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨lebesgueFun s x₀, ⟨x₀, Metric.mem_closedBall_self hR.le, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    let f₀ : Fin (n + 1) → Bool := fun j ↦ decide (0 ≤ lagrangePoly s j x)
    have heq_f₀ : lebesgueFun s x = ∑ j : Fin (n + 1), signVal (f₀ j) * lagrangePoly s j x := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [f₀, signVal]
      by_cases h0 : 0 ≤ lagrangePoly s j x
      · simp [h0, abs_of_nonneg h0]
      · have h0' : lagrangePoly s j x < 0 := lt_of_not_ge h0
        simp [not_le.mpr h0', abs_of_neg h0']
    rw [heq_f₀]
    exact (hle_ball f₀ hx).trans (le_ciSup (Finite.bddAbove_range term) f₀)
  · refine ciSup_le fun f ↦ ?_
    obtain ⟨x, hx, htx⟩ := hattain f
    exact htx.trans (le_csSup (hcomp.image (continuous_lebesgueFun s)).bddAbove ⟨x, hx, rfl⟩)

-- ## Lemma 1 and Theorem 3: Affine transformations and norm invariance

/-- **Lemma 1** (Section 3): Given two nondegenerate $n$-simplices $S$ and $S'$ in
$\mathbb{R}^n$, there exists a unique affine equivalence
$F : \mathbb{R}^n \simeq^a[\mathbb{R}] \mathbb{R}^n$ mapping the vertices of $S$ to those of
$S'$. Moreover, for every $x \in \mathbb{R}^n$, $F(x)$ is given by both the Lagrange formula
$F(x) = \sum_{j=1}^{n+1} \lambda_j(x) y^{(j)}$ (Eq. (13))
and the vertex-matrix formula (Eq. (12)). -/
theorem existsUnique_affineEquiv_simplex {n : ℕ}
    (s s' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    (∃! F : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ j : Fin (n + 1), F (s.points j) = s'.points j) ∧
    ∀ F : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ j : Fin (n + 1), F (s.points j) = s'.points j) →
        (∀ x : EuclideanSpace ℝ (Fin n),
          F x = ∑ j : Fin (n + 1), lagrangePoly s j x • s'.points j) ∧
        (∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin n),
          F x i = ∑ k : Fin (n + 1),
            (∑ j : Fin (n + 1), s'.points j i * (vertexMatrix s)⁻¹ k j) *
              Fin.lastCases (1 : ℝ) (fun m ↦ x m) k) := by
  let b := FiniteElement.simplexAffineBasis s
  let b' := FiniteElement.simplexAffineBasis s'
  obtain ⟨F₀, hF₀⟩ := b.exists_affineEquiv_apply_eq b'
  refine ⟨⟨F₀, hF₀, fun G hG ↦ ?_⟩, fun F hF ↦ ?_⟩
  · refine DFunLike.ext G F₀ fun x ↦ ?_
    have haff : G.toAffineMap = F₀.toAffineMap := by
      refine AffineMap.ext_on b.tot ?_
      rintro _ ⟨j, rfl⟩
      have hFj : F₀ (s.points j) = s'.points j := hF₀ j
      simp only [b, FiniteElement.simplexAffineBasis_apply, AffineEquiv.coe_toAffineMap, hG j, hFj]
    exact congr_arg
      (fun f : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) ↦ f x) haff
  · have hF_lagrange (x : EuclideanSpace ℝ (Fin n)) :
        F x = ∑ j : Fin (n + 1), lagrangePoly s j x • s'.points j := by
      have hx := b.affineCombination_coord_eq_self x
      have hw := sum_lagrangePoly_eq_one s x
      have hmap := Finset.univ.map_affineCombination b (fun j ↦ lagrangePoly s j x) hw F.toAffineMap
      have hFx : F x =
          F.toAffineMap (Finset.univ.affineCombination ℝ b fun j ↦ lagrangePoly s j x) :=
        congr_arg F hx.symm
      rw [hFx, hmap, Finset.affineCombination_eq_linear_combination _ _ _ hw]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Function.comp_apply, AffineEquiv.coe_toAffineMap,
        b, FiniteElement.simplexAffineBasis_apply, hF j]
    refine ⟨hF_lagrange, fun x i ↦ ?_⟩
    rw [hF_lagrange x]
    have hsum_apply (t : Finset (Fin (n + 1))) :
        (∑ j ∈ t, lagrangePoly s j x • s'.points j) i =
          ∑ j ∈ t, lagrangePoly s j x * s'.points j i := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, ih]
    rw [hsum_apply]
    simp_rw [lagrangePoly_eq_vertexMatrix_inv, add_mul]
    rw [Finset.sum_add_distrib]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    symm
    rw [Fin.sum_univ_castSucc, Fin.lastCases_last]
    symm
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Fin.lastCases_castSucc]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Affine equivalences preserve basic Lagrange polynomials (barycentric coordinates). -/
theorem lagrangePoly_map_affineEquiv {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (F : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin n)) :
    lagrangePoly (s.map F.toAffineMap F.injective) j (F x) = lagrangePoly s j x := by
  let b := FiniteElement.simplexAffineBasis s
  let b' := FiniteElement.simplexAffineBasis (s.map F.toAffineMap F.injective)
  have hx : Finset.univ.affineCombination ℝ b (fun i ↦ b.coord i x) = x :=
    b.affineCombination_coord_eq_self x
  have hw : ∑ i : Fin (n + 1), b.coord i x = 1 :=
    b.sum_coord_apply_eq_one x
  have hFx : F x = Finset.univ.affineCombination ℝ b' (fun i ↦ b.coord i x) := by
    calc F x = F.toAffineMap (Finset.univ.affineCombination ℝ b (fun i ↦ b.coord i x)) :=
          congr_arg F hx.symm
      _ = Finset.univ.affineCombination ℝ (F.toAffineMap ∘ b) (fun i ↦ b.coord i x) :=
          Finset.univ.map_affineCombination b (fun i ↦ b.coord i x) hw F.toAffineMap
      _ = Finset.univ.affineCombination ℝ b' (fun i ↦ b.coord i x) :=
          Finset.univ.affineCombination_congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  change b'.coord j (F x) = b.coord j x
  rw [hFx]
  exact b'.coord_apply_combination_of_mem (Finset.mem_univ j) hw

/-- **Theorem 3** (Section 3): The operator norm of the
linear interpolation projector is invariant under any nondegenerate affine transformation $F$:
$\|P\|_\Omega = \|P'\|_{F(\Omega)}$. -/
theorem opNorm_interpProjector_map_affineEquiv {n : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompact Ω)
    (hs : ∀ j : Fin (n + 1), s.points j ∈ Ω)
    (F : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    let : CompactSpace (F '' Ω) :=
      isCompact_iff_compactSpace.mp (hΩ.image F.continuous_of_finiteDimensional)
    let : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
    ‖interpProjector (s.map F.toAffineMap F.injective) (F '' Ω)
        (fun j ↦ ⟨s.points j, hs j, rfl⟩)‖ =
      ‖interpProjector s Ω hs‖ := by
  intro _ _
  have hΩ' : IsCompact (F '' Ω) := hΩ.image F.continuous_of_finiteDimensional
  have hs' : ∀ j : Fin (n + 1), (s.map F.toAffineMap F.injective).points j ∈ F '' Ω :=
    fun j ↦ ⟨s.points j, hs j, rfl⟩
  rw [opNorm_interpProjector_eq_sSup (s.map F.toAffineMap F.injective) hΩ' hs',
    opNorm_interpProjector_eq_sSup s hΩ hs]
  congr 1
  ext r
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    simp only [lebesgueFun, lagrangePoly_map_affineEquiv]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨F x, ⟨x, hx, rfl⟩, ?_⟩
    simp only [lebesgueFun, lagrangePoly_map_affineEquiv]

-- ## Regular simplex norm formula

/-- Any two regular simplices inscribed in Euclidean balls of positive radii in $\mathbb{R}^n$
($n \ge 1$) are related by an invertible affine transformation (in fact a similarity) sending
one circumscribed ball onto the other. -/
theorem exists_affineEquiv_of_isRegularInscribedSimplex {n : ℕ} (hn : 1 ≤ n)
    {s₁ s₂ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n}
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {R₁ R₂ : ℝ}
    (hs₁ : IsRegularInscribedSimplex s₁ x₁ R₁)
    (hs₂ : IsRegularInscribedSimplex s₂ x₂ R₂) :
    ∃ F : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ j : Fin (n + 1), F (s₁.points j) = s₂.points j) ∧
      F '' Metric.closedBall x₁ R₁ = Metric.closedBall x₂ R₂ := by
  obtain ⟨hR₁, hnorm₁, _, _⟩ := isRegularInscribedSimplex_iff.mp hs₁
  obtain ⟨hR₂, hnorm₂, _, _⟩ := isRegularInscribedSimplex_iff.mp hs₂
  have hinner₁ := (hs₁.edge_sq_and_inner hn).1
  have hinner₂ := (hs₂.edge_sq_and_inner hn).1
  let b₁ := (FiniteElement.simplexAffineBasis s₁).basisOf 0
  let b₂ := (FiniteElement.simplexAffineBasis s₂).basisOf 0
  let L : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    b₁.equiv b₂ (Equiv.refl _)
  let r : ℝ := R₂ / R₁
  have hr_pos : 0 < r := div_pos hR₂ hR₁
  have hb₁_apply (a : {j : Fin (n + 1) // j ≠ 0}) : b₁ a = s₁.points a.1 - s₁.points 0 :=
    AffineBasis.basisOf_apply (FiniteElement.simplexAffineBasis s₁) 0 a
  have hb₂_apply (a : {j : Fin (n + 1) // j ≠ 0}) : b₂ a = s₂.points a.1 - s₂.points 0 :=
    AffineBasis.basisOf_apply (FiniteElement.simplexAffineBasis s₂) 0 a
  have hL_inner_basis : ∀ a b : {j : Fin (n + 1) // j ≠ 0},
      ⟪L (b₁ a), L (b₁ b)⟫_ℝ = r ^ 2 * ⟪b₁ a, b₁ b⟫_ℝ := by
    intro a b
    have hLa : L (b₁ a) = s₂.points a.1 - s₂.points 0 := by
      rw [Basis.equiv_apply, Equiv.refl_apply, hb₂_apply]
    have hLb : L (b₁ b) = s₂.points b.1 - s₂.points 0 := by
      rw [Basis.equiv_apply, Equiv.refl_apply, hb₂_apply]
    rw [hLa, hLb, hb₁_apply, hb₁_apply]
    have hrewrite (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
        (x₀ : EuclideanSpace ℝ (Fin n)) (u v : Fin (n + 1)) :
        ⟪s.points u - s.points 0, s.points v - s.points 0⟫_ℝ =
          ⟪s.points u - x₀, s.points v - x₀⟫_ℝ - ⟪s.points u - x₀, s.points 0 - x₀⟫_ℝ -
          ⟪s.points 0 - x₀, s.points v - x₀⟫_ℝ + ⟪s.points 0 - x₀, s.points 0 - x₀⟫_ℝ := by
      calc ⟪s.points u - s.points 0, s.points v - s.points 0⟫_ℝ
          = ⟪(s.points u - x₀) - (s.points 0 - x₀),
              (s.points v - x₀) - (s.points 0 - x₀)⟫_ℝ := by
            congr 1 <;> abel
        _ = ⟪s.points u - x₀, (s.points v - x₀) - (s.points 0 - x₀)⟫_ℝ -
              ⟪s.points 0 - x₀, (s.points v - x₀) - (s.points 0 - x₀)⟫_ℝ :=
            inner_sub_left _ _ _
        _ = (⟪s.points u - x₀, s.points v - x₀⟫_ℝ - ⟪s.points u - x₀, s.points 0 - x₀⟫_ℝ) -
              (⟪s.points 0 - x₀, s.points v - x₀⟫_ℝ - ⟪s.points 0 - x₀, s.points 0 - x₀⟫_ℝ) := by
            rw [inner_sub_right (s.points u - x₀), inner_sub_right (s.points 0 - x₀)]
        _ = _ := by ring
    rw [hrewrite s₂ x₂ a.1 b.1, hrewrite s₁ x₁ a.1 b.1]
    simp only [real_inner_self_eq_norm_sq, hnorm₁ 0, hnorm₂ 0, hinner₁ a.1 0 a.2,
      hinner₂ a.1 0 a.2, hinner₁ 0 b.1 b.2.symm, hinner₂ 0 b.1 b.2.symm]
    rcases eq_or_ne a b with rfl | hab
    · simp only [real_inner_self_eq_norm_sq, hnorm₁ a.1, hnorm₂ a.1]
      dsimp only [r]
      field_simp [hR₁.ne']
    · have hab' : a.1 ≠ b.1 := Subtype.coe_ne_coe.mpr hab
      rw [hinner₁ a.1 b.1 hab', hinner₂ a.1 b.1 hab']
      dsimp only [r]
      field_simp [hR₁.ne']
  have hL_inner (u v : EuclideanSpace ℝ (Fin n)) : ⟪L u, L v⟫_ℝ = r ^ 2 * ⟪u, v⟫_ℝ := by
    have hu : u ∈ Submodule.span ℝ (Set.range b₁) := by rw [b₁.span_eq]; exact Submodule.mem_top
    have hv : v ∈ Submodule.span ℝ (Set.range b₁) := by rw [b₁.span_eq]; exact Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      induction hv using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b, rfl⟩ := hy
        exact hL_inner_basis a b
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ =>
        rw [map_add, inner_add_right, inner_add_right, ih₁, ih₂, mul_add]
      | smul c y _ ih =>
        rw [map_smul, inner_smul_right, inner_smul_right, ih]
        ring
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rw [map_add, inner_add_left, inner_add_left, ih₁, ih₂, mul_add]
    | smul c x _ ih =>
      rw [map_smul, inner_smul_left, inner_smul_left, ih]
      ring
  have hL_norm (u : EuclideanSpace ℝ (Fin n)) : ‖L u‖ = r * ‖u‖ := by
    have hsq : ‖L u‖ ^ 2 = (r * ‖u‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hL_inner, real_inner_self_eq_norm_sq]
      ring
    have h1 : 0 ≤ ‖L u‖ := norm_nonneg _
    have h2 : 0 ≤ r * ‖u‖ := mul_nonneg hr_pos.le (norm_nonneg _)
    nlinarith
  let F : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((AffineEquiv.vaddConst ℝ (s₁.points 0)).symm.trans L.toAffineEquiv).trans
      (AffineEquiv.vaddConst ℝ (s₂.points 0))
  have hF_sub (x y : EuclideanSpace ℝ (Fin n)) : F x - F y = L (x - y) := by
    calc F x - F y = (L (x - s₁.points 0) + s₂.points 0) - (L (y - s₁.points 0) + s₂.points 0) :=
          rfl
      _ = L (x - s₁.points 0) - L (y - s₁.points 0) := by abel
      _ = L ((x - s₁.points 0) - (y - s₁.points 0)) := (map_sub L _ _).symm
      _ = L (x - y) := by congr 1; abel
  have hF_pts (j : Fin (n + 1)) : F (s₁.points j) = s₂.points j := by
    rcases eq_or_ne j 0 with rfl | hj
    · simp [F]
    · have hLj : L (s₁.points j - s₁.points 0) = s₂.points j - s₂.points 0 := by
        rw [← hb₁_apply ⟨j, hj⟩, Basis.equiv_apply, Equiv.refl_apply, hb₂_apply]
      calc F (s₁.points j) = F (s₁.points 0) + (F (s₁.points j) - F (s₁.points 0)) := by abel
        _ = s₂.points 0 + L (s₁.points j - s₁.points 0) := by
          rw [hF_sub]
          simp [F]
        _ = s₂.points j := by rw [hLj]; abel
  have hF_cent : F x₁ = x₂ := by
    have hc₁ := hs₁.centroid_eq
    have hc₂ := hs₂.centroid_eq
    rw [← hc₁, ← hc₂]
    have hw : ∑ _j : Fin (n + 1), ((n : ℝ) + 1)⁻¹ = 1 := by
      simp [mul_inv_cancel₀ (by positivity : ((n : ℝ) + 1) ≠ 0)]
    have hcomb₁ : s₁.centroid = Finset.univ.affineCombination ℝ s₁.points
        (fun _ ↦ ((n : ℝ) + 1)⁻¹) := by
      rw [Affine.Simplex.centroid_eq_affineCombination]
      congr 1; ext j; simp [Finset.centroidWeights_apply, Nat.cast_add]
    have hcomb₂ : s₂.centroid = Finset.univ.affineCombination ℝ s₂.points
        (fun _ ↦ ((n : ℝ) + 1)⁻¹) := by
      rw [Affine.Simplex.centroid_eq_affineCombination]
      congr 1; ext j; simp [Finset.centroidWeights_apply, Nat.cast_add]
    rw [hcomb₁, hcomb₂]
    change F.toAffineMap (Finset.univ.affineCombination ℝ s₁.points (fun _ ↦ ((n : ℝ) + 1)⁻¹)) =
      Finset.univ.affineCombination ℝ s₂.points (fun _ ↦ ((n : ℝ) + 1)⁻¹)
    rw [Finset.univ.map_affineCombination s₁.points _ hw F.toAffineMap]
    exact Finset.affineCombination_congr (s := Finset.univ)
      (p₁ := F.toAffineMap ∘ s₁.points) (p₂ := s₂.points)
      (w₁ := fun _ ↦ ((n : ℝ) + 1)⁻¹) (w₂ := fun _ ↦ ((n : ℝ) + 1)⁻¹)
      (fun _ _ ↦ rfl) (fun j _ ↦ hF_pts j)
  refine ⟨F, hF_pts, ?_⟩
  ext y
  simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← hF_cent, hF_sub, hL_norm]
    calc r * ‖x - x₁‖ ≤ r * R₁ := mul_le_mul_of_nonneg_left hx hr_pos.le
      _ = R₂ := div_mul_cancel₀ R₂ hR₁.ne'
  · intro hy
    refine ⟨F.symm y, ?_, F.apply_symm_apply y⟩
    have hy' : ‖F (F.symm y) - F x₁‖ ≤ R₂ := by rwa [F.apply_symm_apply, hF_cent]
    rw [hF_sub, hL_norm] at hy'
    have hmul : r * ‖F.symm y - x₁‖ ≤ r * R₁ := by
      rwa [div_mul_cancel₀ R₂ hR₁.ne']
    exact le_of_mul_le_mul_left hmul hr_pos

/-- Explicit formula $\lambda_j(x) = \frac{1}{n+1} + \frac{n}{n+1} \langle x^{(j)}, x \rangle$
for the basic Lagrange polynomials of `unitBallRegSimplex n hn`. -/
theorem lagrangePoly_unitBallRegSimplex {n : ℕ} (hn : 1 ≤ n)
    (j : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin n)) :
    lagrangePoly (unitBallRegSimplex n hn) j x =
      1 / ((n : ℝ) + 1) + (n : ℝ) / ((n : ℝ) + 1) *
        ⟪(unitBallRegSimplex n hn).points j, x⟫_ℝ := by
  let s₀ := unitBallRegSimplex n hn
  have hreg := isRegularInscribedSimplex_unitBallRegSimplex hn
  obtain ⟨_, hnorm, _, _⟩ := isRegularInscribedSimplex_iff.mp hreg
  have hinner := (hreg.edge_sq_and_inner hn).1
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  let rhs : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ :=
    { toFun := fun z ↦ 1 / ((n : ℝ) + 1) + (n : ℝ) / ((n : ℝ) + 1) * ⟪s₀.points j, z⟫_ℝ
      linear := ((n : ℝ) / ((n : ℝ) + 1)) • (innerSL ℝ (s₀.points j))
      map_vadd' := fun z v ↦ by
        simp only [vadd_eq_add, inner_add_right, LinearMap.smul_apply, smul_eq_mul]
        set a := ⟪s₀.points j, v⟫_ℝ
        set b := ⟪s₀.points j, z⟫_ℝ
        change 1 / ((n : ℝ) + 1) + (n : ℝ) / ((n : ℝ) + 1) * (a + b) =
          (n : ℝ) / ((n : ℝ) + 1) * a + (1 / ((n : ℝ) + 1) + (n : ℝ) / ((n : ℝ) + 1) * b)
        ring }
  have hagree : ∀ k : Fin (n + 1), lagrangePoly s₀ j (s₀.points k) = rhs (s₀.points k) := by
    intro k
    rcases eq_or_ne j k with rfl | hjk
    · rw [lagrangePoly_apply_self]
      change 1 = 1 / ((n : ℝ) + 1) + (n : ℝ) / ((n : ℝ) + 1) * ⟪s₀.points j, s₀.points j⟫_ℝ
      rw [real_inner_self_eq_norm_sq]
      have hk0 : ‖s₀.points j‖ = 1 := by simpa using hnorm j
      rw [hk0]
      field_simp [hn1_ne]
      ring
    · rw [lagrangePoly_apply_ne s₀ hjk]
      change 0 = 1 / ((n : ℝ) + 1) + (n : ℝ) / ((n : ℝ) + 1) * ⟪s₀.points j, s₀.points k⟫_ℝ
      have hjk0 : ⟪s₀.points j, s₀.points k⟫_ℝ = -(1 / (n : ℝ)) := by
        simpa using hinner j k hjk
      rw [hjk0]
      field_simp [hn_ne, hn1_ne]
      ring
  have hext : lagrangePoly s₀ j = rhs := by
    refine AffineMap.ext_on (FiniteElement.simplexAffineBasis s₀).tot ?_
    rintro _ ⟨k, rfl⟩
    exact hagree k
  exact congr_fun (congr_arg DFunLike.coe hext) x

private theorem sum_signVal_bool {n : ℕ} (f : Fin (n + 1) → Bool) :
    ∑ j : Fin (n + 1), (if f j then (1 : ℝ) else -1) =
      (n : ℝ) + 1 - 2 * ((Finset.univ.filter fun j ↦ f j = false).card : ℝ) := by
  have hterm (j : Fin (n + 1)) :
      (if f j then (1 : ℝ) else -1) = 1 - 2 * (if f j = false then (1 : ℝ) else 0) := by
    cases f j <;> norm_num
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]

private theorem norm_unitBallRegSimplex_signedSum_vec {n : ℕ} (hn : 1 ≤ n)
    (f : Fin (n + 1) → Bool) :
    let s₀ := unitBallRegSimplex n hn
    let t : ℕ := (Finset.univ.filter fun j ↦ f j = false).card
    ‖((n : ℝ) / ((n : ℝ) + 1)) •
        ∑ j : Fin (n + 1), (if f j then (1 : ℝ) else -1) • s₀.points j‖ =
      2 * Real.sqrt n / ((n : ℝ) + 1) *
        Real.sqrt ((t : ℝ) * ((n : ℝ) + 1 - (t : ℝ))) := by
  intro s₀ t
  have hreg₀ := isRegularInscribedSimplex_unitBallRegSimplex hn
  obtain ⟨_, hnorm₀, _, _⟩ := isRegularInscribedSimplex_iff.mp hreg₀
  have hinner₀ := (hreg₀.edge_sq_and_inner hn).1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := hn1_pos.ne'
  let signVal : Bool → ℝ := fun b ↦ if b then 1 else -1
  have ht_le : t ≤ n + 1 := by
    simpa [t] using Finset.card_le_univ (Finset.univ.filter fun j ↦ f j = false)
  have hsum_sign : ∑ j : Fin (n + 1), signVal (f j) = (n : ℝ) + 1 - 2 * (t : ℝ) :=
    sum_signVal_bool f
  have hsum_sq : ‖∑ j : Fin (n + 1), signVal (f j) • s₀.points j‖ ^ 2 =
      4 * (t : ℝ) * ((n : ℝ) + 1 - (t : ℝ)) / (n : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    have hdiag : ∀ j : Fin (n + 1),
        ∑ k : Fin (n + 1), signVal (f j) * (signVal (f k) * ⟪s₀.points j, s₀.points k⟫_ℝ) =
          1 + (1 / (n : ℝ)) - (1 / (n : ℝ)) * signVal (f j) * ((n : ℝ) + 1 - 2 * (t : ℝ)) := by
      intro j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), real_inner_self_eq_norm_sq]
      have hj1 : ‖s₀.points j‖ = 1 := by simpa using hnorm₀ j
      have hsign_sq : signVal (f j) * signVal (f j) = 1 := by
        dsimp only [signVal]; cases f j <;> norm_num
      rw [hj1, one_pow, mul_one, hsign_sq]
      have herase : ∑ k ∈ Finset.univ.erase j,
          signVal (f j) * (signVal (f k) * ⟪s₀.points j, s₀.points k⟫_ℝ) =
          -(1 / (n : ℝ)) * signVal (f j) *
            (∑ k ∈ Finset.univ.erase j, signVal (f k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hjk : ⟪s₀.points j, s₀.points k⟫_ℝ = -(1 / (n : ℝ)) := by
          simpa using hinner₀ j k (Finset.ne_of_mem_erase hk).symm
        rw [hjk]
        ring
      have hsum_erase : ∑ k ∈ Finset.univ.erase j, signVal (f k) =
          ((n : ℝ) + 1 - 2 * (t : ℝ)) - signVal (f j) := by
        linarith [Finset.add_sum_erase (Finset.univ : Finset (Fin (n + 1)))
          (fun k ↦ signVal (f k)) (Finset.mem_univ j), hsum_sign]
      rw [herase, hsum_erase]
      calc 1 + -(1 / (n : ℝ)) * signVal (f j) *
            ((n : ℝ) + 1 - 2 * (t : ℝ) - signVal (f j))
          = 1 + (1 / (n : ℝ)) * (signVal (f j) * signVal (f j)) -
            (1 / (n : ℝ)) * signVal (f j) * ((n : ℝ) + 1 - 2 * (t : ℝ)) := by ring
        _ = 1 + (1 / (n : ℝ)) -
            (1 / (n : ℝ)) * signVal (f j) * ((n : ℝ) + 1 - 2 * (t : ℝ)) := by rw [hsign_sq, mul_one]
    simp_rw [hdiag]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, hsum_sign, Nat.cast_add, Nat.cast_one]
    field_simp [hn_ne]
    ring
  have hv_sq : ‖((n : ℝ) / ((n : ℝ) + 1)) • ∑ j : Fin (n + 1), signVal (f j) • s₀.points j‖ ^ 2 =
      (2 * Real.sqrt n / ((n : ℝ) + 1) *
        Real.sqrt ((t : ℝ) * ((n : ℝ) + 1 - (t : ℝ)))) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hn_pos hn1_pos), mul_pow, hsum_sq]
    have hrad_nonneg : 0 ≤ (t : ℝ) * ((n : ℝ) + 1 - (t : ℝ)) := by
      have : (t : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast ht_le
      exact mul_nonneg (Nat.cast_nonneg t) (by linarith)
    rw [div_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hrad_nonneg]
    field_simp [hn_ne, hn1_ne]
    ring
  have h1 : 0 ≤ ‖((n : ℝ) / ((n : ℝ) + 1)) •
      ∑ j : Fin (n + 1), signVal (f j) • s₀.points j‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * Real.sqrt n / ((n : ℝ) + 1) *
      Real.sqrt ((t : ℝ) * ((n : ℝ) + 1 - (t : ℝ))) := by positivity
  nlinarith

private theorem sum_lagrangePoly_unitBallRegSimplex_le_psi {n : ℕ} (hn : 1 ≤ n)
    (f : Fin (n + 1) → Bool) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∑ j : Fin (n + 1), (if f j then (1 : ℝ) else -1) *
        lagrangePoly (unitBallRegSimplex n hn) j x ≤
      psi n ((Finset.univ.filter fun j ↦ f j = false).card : ℝ) := by
  let s₀ := unitBallRegSimplex n hn
  let t : ℕ := (Finset.univ.filter fun j ↦ f j = false).card
  let signVal : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := hn1_pos.ne'
  have hsum_sign : ∑ j : Fin (n + 1), signVal (f j) = (n : ℝ) + 1 - 2 * (t : ℝ) :=
    sum_signVal_bool f
  let v : EuclideanSpace ℝ (Fin n) :=
    ((n : ℝ) / ((n : ℝ) + 1)) • ∑ j : Fin (n + 1), signVal (f j) • s₀.points j
  have hv_norm : ‖v‖ = 2 * Real.sqrt n / ((n : ℝ) + 1) *
      Real.sqrt ((t : ℝ) * ((n : ℝ) + 1 - (t : ℝ))) :=
    norm_unitBallRegSimplex_signedSum_vec hn f
  have hsum_val : ∑ j : Fin (n + 1), signVal (f j) * lagrangePoly s₀ j x =
      (1 - 2 * (t : ℝ) / ((n : ℝ) + 1)) + ⟪v, x⟫_ℝ := by
    simp_rw [s₀, lagrangePoly_unitBallRegSimplex hn, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, hsum_sign]
    congr 1
    · field_simp [hn1_ne]
    · dsimp only [v]
      rw [inner_smul_left, starRingEnd_apply, star_trivial, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, starRingEnd_apply, star_trivial]
      dsimp only [s₀]
      ring
  have hx_norm : ‖x‖ ≤ 1 := by simpa using hx
  rw [hsum_val]
  rw [psi_def]
  calc (1 - 2 * (t : ℝ) / ((n : ℝ) + 1)) + ⟪v, x⟫_ℝ
      ≤ |1 - 2 * (t : ℝ) / ((n : ℝ) + 1)| + |⟪v, x⟫_ℝ| :=
        add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ |1 - 2 * (t : ℝ) / ((n : ℝ) + 1)| + ‖v‖ * ‖x‖ := by
        gcongr
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm v x
    _ ≤ |1 - 2 * (t : ℝ) / ((n : ℝ) + 1)| + ‖v‖ * 1 := by
        gcongr
    _ = 2 * Real.sqrt n / ((n : ℝ) + 1) *
          Real.sqrt ((t : ℝ) * ((n : ℝ) + 1 - (t : ℝ))) +
        |1 - 2 * (t : ℝ) / ((n : ℝ) + 1)| := by
        rw [mul_one, hv_norm, add_comm]

private theorem psi_mono_left {n : ℕ} (hn : 1 ≤ n) {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v)
    (hv_star : v ≤ ((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2) :
    psi n u ≤ psi n v := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := hn1_pos.ne'
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  have hv_half : v ≤ ((n : ℝ) + 1) / 2 := by linarith [Real.sqrt_nonneg ((n : ℝ) + 1)]
  have hu_half : u ≤ ((n : ℝ) + 1) / 2 := le_trans huv hv_half
  have habs_u : |1 - 2 * u / ((n : ℝ) + 1)| = 1 - 2 * u / ((n : ℝ) + 1) :=
    abs_of_nonneg (by rw [sub_nonneg, div_le_one hn1_pos]; linarith)
  have habs_v : |1 - 2 * v / ((n : ℝ) + 1)| = 1 - 2 * v / ((n : ℝ) + 1) :=
    abs_of_nonneg (by rw [sub_nonneg, div_le_one hn1_pos]; linarith)
  simp only [psi_def]
  rw [habs_u, habs_v]
  have hsu_nonneg : 0 ≤ u * ((n : ℝ) + 1 - u) := mul_nonneg hu0 (by linarith)
  have hsv_nonneg : 0 ≤ v * ((n : ℝ) + 1 - v) := mul_nonneg (by linarith) (by linarith)
  have hsub_pos : 0 < (n : ℝ) + 1 - u - v := by linarith
  have hkey_sq : (Real.sqrt (v * ((n : ℝ) + 1 - v)) +
      Real.sqrt (u * ((n : ℝ) + 1 - u))) ^ 2 ≤
      (n : ℝ) * ((n : ℝ) + 1 - u - v) ^ 2 := by
    have h1 : (Real.sqrt (v * ((n : ℝ) + 1 - v)) +
        Real.sqrt (u * ((n : ℝ) + 1 - u))) ^ 2 ≤
        2 * (v * ((n : ℝ) + 1 - v) + u * ((n : ℝ) + 1 - u)) := by
      have hsq_diff := sq_nonneg (Real.sqrt (v * ((n : ℝ) + 1 - v)) -
        Real.sqrt (u * ((n : ℝ) + 1 - u)))
      have hsu := Real.sq_sqrt hsu_nonneg
      have hsv := Real.sq_sqrt hsv_nonneg
      linarith [show (Real.sqrt (v * ((n : ℝ) + 1 - v)) +
        Real.sqrt (u * ((n : ℝ) + 1 - u))) ^ 2 +
        (Real.sqrt (v * ((n : ℝ) + 1 - v)) -
          Real.sqrt (u * ((n : ℝ) + 1 - u))) ^ 2 =
        2 * (Real.sqrt (v * ((n : ℝ) + 1 - v)) ^ 2 +
          Real.sqrt (u * ((n : ℝ) + 1 - u)) ^ 2) by ring]
    have hmid_sq : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1 - u - v) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity)
        (show Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 - u - v by linarith) 2
      rwa [Real.sq_sqrt hn1_pos.le] at hsq
    have hquad : 2 * (v * ((n : ℝ) + 1 - v) + u * ((n : ℝ) + 1 - u)) ≤
        ((n : ℝ) + 1) ^ 2 - ((n : ℝ) + 1 - u - v) ^ 2 := by
      have hvu := sq_nonneg (v - u)
      linarith [show 2 * (v * ((n : ℝ) + 1 - v) + u * ((n : ℝ) + 1 - u)) +
        ((n : ℝ) + 1 - u - v) ^ 2 + (v - u) ^ 2 = ((n : ℝ) + 1) ^ 2 by ring]
    have hmid_mul : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1 - u - v) ^ 2 := by
      nlinarith [hmid_sq]
    calc (Real.sqrt (v * ((n : ℝ) + 1 - v)) + Real.sqrt (u * ((n : ℝ) + 1 - u))) ^ 2
        ≤ 2 * (v * ((n : ℝ) + 1 - v) + u * ((n : ℝ) + 1 - u)) := h1
      _ ≤ ((n : ℝ) + 1) ^ 2 - ((n : ℝ) + 1 - u - v) ^ 2 := hquad
      _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1 - u - v) ^ 2 - ((n : ℝ) + 1 - u - v) ^ 2 := by
          linarith
      _ = (n : ℝ) * ((n : ℝ) + 1 - u - v) ^ 2 := by ring
  have hkey : Real.sqrt (v * ((n : ℝ) + 1 - v)) +
      Real.sqrt (u * ((n : ℝ) + 1 - u)) ≤
      Real.sqrt n * ((n : ℝ) + 1 - u - v) := by
    have hrhs_nonneg : 0 ≤ Real.sqrt n * ((n : ℝ) + 1 - u - v) := by positivity
    have hsq' : (Real.sqrt (v * ((n : ℝ) + 1 - v)) +
        Real.sqrt (u * ((n : ℝ) + 1 - u))) ^ 2 ≤
        (Real.sqrt n * ((n : ℝ) + 1 - u - v)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      exact hkey_sq
    nlinarith [Real.sqrt_nonneg (v * ((n : ℝ) + 1 - v)),
      Real.sqrt_nonneg (u * ((n : ℝ) + 1 - u))]
  have hdiff_sqrt : (v - u) * ((n : ℝ) + 1 - u - v) =
      (Real.sqrt (v * ((n : ℝ) + 1 - v)) - Real.sqrt (u * ((n : ℝ) + 1 - u))) *
      (Real.sqrt (v * ((n : ℝ) + 1 - v)) + Real.sqrt (u * ((n : ℝ) + 1 - u))) := by
    have hsu := Real.sq_sqrt hsu_nonneg
    have hsv := Real.sq_sqrt hsv_nonneg
    linarith [show (v - u) * ((n : ℝ) + 1 - u - v) =
      v * ((n : ℝ) + 1 - v) - u * ((n : ℝ) + 1 - u) by ring,
      show (Real.sqrt (v * ((n : ℝ) + 1 - v)) - Real.sqrt (u * ((n : ℝ) + 1 - u))) *
        (Real.sqrt (v * ((n : ℝ) + 1 - v)) + Real.sqrt (u * ((n : ℝ) + 1 - u))) =
        Real.sqrt (v * ((n : ℝ) + 1 - v)) ^ 2 - Real.sqrt (u * ((n : ℝ) + 1 - u)) ^ 2 by ring]
  have hnonneg : 0 ≤ Real.sqrt (v * ((n : ℝ) + 1 - v)) -
      Real.sqrt (u * ((n : ℝ) + 1 - u)) := by
    refine sub_nonneg.mpr (Real.sqrt_le_sqrt ?_)
    have : 0 < (v - u) * ((n : ℝ) + 1 - u - v) := mul_pos (sub_pos.mpr hlt) hsub_pos
    linarith [show v * ((n : ℝ) + 1 - v) - u * ((n : ℝ) + 1 - u) =
      (v - u) * ((n : ℝ) + 1 - u - v) by ring]
  have hmul_ineq : (v - u) * ((n : ℝ) + 1 - u - v) ≤
      Real.sqrt n * ((n : ℝ) + 1 - u - v) *
      (Real.sqrt (v * ((n : ℝ) + 1 - v)) - Real.sqrt (u * ((n : ℝ) + 1 - u))) := by
    calc (v - u) * ((n : ℝ) + 1 - u - v)
        = (Real.sqrt (v * ((n : ℝ) + 1 - v)) - Real.sqrt (u * ((n : ℝ) + 1 - u))) *
            (Real.sqrt (v * ((n : ℝ) + 1 - v)) + Real.sqrt (u * ((n : ℝ) + 1 - u))) :=
          hdiff_sqrt
      _ ≤ (Real.sqrt (v * ((n : ℝ) + 1 - v)) - Real.sqrt (u * ((n : ℝ) + 1 - u))) *
            (Real.sqrt n * ((n : ℝ) + 1 - u - v)) :=
          mul_le_mul_of_nonneg_left hkey hnonneg
      _ = Real.sqrt n * ((n : ℝ) + 1 - u - v) *
            (Real.sqrt (v * ((n : ℝ) + 1 - v)) - Real.sqrt (u * ((n : ℝ) + 1 - u))) := by
          ring
  have hvu_le : v - u ≤ Real.sqrt n *
      (Real.sqrt (v * ((n : ℝ) + 1 - v)) - Real.sqrt (u * ((n : ℝ) + 1 - u))) := by
    have hfac : ((v - u) - Real.sqrt n *
        (Real.sqrt (v * ((n : ℝ) + 1 - v)) - Real.sqrt (u * ((n : ℝ) + 1 - u)))) *
        ((n : ℝ) + 1 - u - v) ≤ 0 := by linarith
    nlinarith
  have hstep : 2 * (v - u) / ((n : ℝ) + 1) ≤
      2 * Real.sqrt n / ((n : ℝ) + 1) *
        (Real.sqrt (v * ((n : ℝ) + 1 - v)) - Real.sqrt (u * ((n : ℝ) + 1 - u))) := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hn1_pos]
    linarith
  linarith [show (1 - 2 * u / ((n : ℝ) + 1)) - (1 - 2 * v / ((n : ℝ) + 1)) =
    2 * (v - u) / ((n : ℝ) + 1) by field_simp [hn1_ne]; ring]

private theorem psi_mono_right {n : ℕ} (hn : 1 ≤ n) {u v : ℝ}
    (hu_star : ((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2 ≤ u)
    (huv : u ≤ v) (hv_half : v ≤ ((n : ℝ) + 1) / 2) :
    psi n v ≤ psi n u := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := hn1_pos.ne'
  have ht_star_nonneg : 0 ≤ ((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2 := by
    have hle : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      rw [Real.sqrt_le_left hn1_pos.le]; nlinarith
    linarith
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  have hu0 : 0 ≤ u := le_trans ht_star_nonneg hu_star
  have hv0 : 0 ≤ v := le_trans hu0 huv
  have habs_u : |1 - 2 * u / ((n : ℝ) + 1)| = 1 - 2 * u / ((n : ℝ) + 1) :=
    abs_of_nonneg (by rw [sub_nonneg, div_le_one hn1_pos]; linarith)
  have habs_v : |1 - 2 * v / ((n : ℝ) + 1)| = 1 - 2 * v / ((n : ℝ) + 1) :=
    abs_of_nonneg (by rw [sub_nonneg, div_le_one hn1_pos]; linarith)
  simp only [psi_def]
  rw [habs_u, habs_v]
  have hsu_nonneg : 0 ≤ u * ((n : ℝ) + 1 - u) := mul_nonneg hu0 (by linarith)
  have hsv_nonneg : 0 ≤ v * ((n : ℝ) + 1 - v) := mul_nonneg hv0 (by linarith)
  have hsub_pos : 0 < (n : ℝ) + 1 - u - v := by linarith
  have hu_le_v : u * ((n : ℝ) + 1 - u) ≤ v * ((n : ℝ) + 1 - v) := by
    have : 0 < (v - u) * ((n : ℝ) + 1 - u - v) := mul_pos (sub_pos.mpr hlt) hsub_pos
    linarith [show v * ((n : ℝ) + 1 - v) - u * ((n : ℝ) + 1 - u) =
      (v - u) * ((n : ℝ) + 1 - u - v) by ring]
  have hkey_sq : (n : ℝ) * ((n : ℝ) + 1 - u - v) ^ 2 ≤
      (Real.sqrt (v * ((n : ℝ) + 1 - v)) +
        Real.sqrt (u * ((n : ℝ) + 1 - u))) ^ 2 := by
    have hsqrt_le : Real.sqrt (u * ((n : ℝ) + 1 - u)) ≤
        Real.sqrt (v * ((n : ℝ) + 1 - v)) := Real.sqrt_le_sqrt hu_le_v
    have h1 : 4 * (u * ((n : ℝ) + 1 - u)) ≤
        (Real.sqrt (v * ((n : ℝ) + 1 - v)) +
          Real.sqrt (u * ((n : ℝ) + 1 - u))) ^ 2 := by
      have hsu := Real.sq_sqrt hsu_nonneg
      have hprod : Real.sqrt (u * ((n : ℝ) + 1 - u)) ^ 2 ≤
          Real.sqrt (v * ((n : ℝ) + 1 - v)) * Real.sqrt (u * ((n : ℝ) + 1 - u)) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
      have hsq_nonneg := sq_nonneg (Real.sqrt (v * ((n : ℝ) + 1 - v)) -
        Real.sqrt (u * ((n : ℝ) + 1 - u)))
      linarith [show (Real.sqrt (v * ((n : ℝ) + 1 - v)) +
        Real.sqrt (u * ((n : ℝ) + 1 - u))) ^ 2 =
        (Real.sqrt (v * ((n : ℝ) + 1 - v)) - Real.sqrt (u * ((n : ℝ) + 1 - u))) ^ 2 +
        4 * (Real.sqrt (v * ((n : ℝ) + 1 - v)) * Real.sqrt (u * ((n : ℝ) + 1 - u))) by ring]
    have hmid_sq : ((n : ℝ) + 1 - u - v) ^ 2 ≤ (n : ℝ) + 1 := by
      have hsq := pow_le_pow_left₀ hsub_pos.le
        (show (n : ℝ) + 1 - u - v ≤ Real.sqrt ((n : ℝ) + 1) by linarith) 2
      rwa [Real.sq_sqrt hn1_pos.le] at hsq
    have hu_mid_sq : ((n : ℝ) + 1 - 2 * u) ^ 2 ≤ (n : ℝ) + 1 := by
      have hsq := pow_le_pow_left₀ (by linarith)
        (show (n : ℝ) + 1 - 2 * u ≤ Real.sqrt ((n : ℝ) + 1) by linarith) 2
      rwa [Real.sq_sqrt hn1_pos.le] at hsq
    have hmul1 : (n : ℝ) * ((n : ℝ) + 1 - u - v) ^ 2 ≤ (n : ℝ) * ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hmid_sq hn_pos.le
    calc (n : ℝ) * ((n : ℝ) + 1 - u - v) ^ 2
        ≤ (n : ℝ) * ((n : ℝ) + 1) := hmul1
      _ = ((n : ℝ) + 1) ^ 2 - ((n : ℝ) + 1) := by ring
      _ ≤ ((n : ℝ) + 1) ^ 2 - ((n : ℝ) + 1 - 2 * u) ^ 2 := by linarith
      _ = 4 * (u * ((n : ℝ) + 1 - u)) := by ring
      _ ≤ (Real.sqrt (v * ((n : ℝ) + 1 - v)) +
            Real.sqrt (u * ((n : ℝ) + 1 - u))) ^ 2 := h1
  have hkey : Real.sqrt n * ((n : ℝ) + 1 - u - v) ≤
      Real.sqrt (v * ((n : ℝ) + 1 - v)) +
      Real.sqrt (u * ((n : ℝ) + 1 - u)) := by
    have hsq' : (Real.sqrt n * ((n : ℝ) + 1 - u - v)) ^ 2 ≤
        (Real.sqrt (v * ((n : ℝ) + 1 - v)) +
          Real.sqrt (u * ((n : ℝ) + 1 - u))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      exact hkey_sq
    nlinarith [Real.sqrt_nonneg n, Real.sqrt_nonneg (v * ((n : ℝ) + 1 - v)),
      Real.sqrt_nonneg (u * ((n : ℝ) + 1 - u))]
  have hdiff_sqrt : (v - u) * ((n : ℝ) + 1 - u - v) =
      (Real.sqrt (v * ((n : ℝ) + 1 - v)) - Real.sqrt (u * ((n : ℝ) + 1 - u))) *
      (Real.sqrt (v * ((n : ℝ) + 1 - v)) + Real.sqrt (u * ((n : ℝ) + 1 - u))) := by
    have hsu := Real.sq_sqrt hsu_nonneg
    have hsv := Real.sq_sqrt hsv_nonneg
    linarith [show (v - u) * ((n : ℝ) + 1 - u - v) =
      v * ((n : ℝ) + 1 - v) - u * ((n : ℝ) + 1 - u) by ring,
      show (Real.sqrt (v * ((n : ℝ) + 1 - v)) - Real.sqrt (u * ((n : ℝ) + 1 - u))) *
        (Real.sqrt (v * ((n : ℝ) + 1 - v)) + Real.sqrt (u * ((n : ℝ) + 1 - u))) =
        Real.sqrt (v * ((n : ℝ) + 1 - v)) ^ 2 - Real.sqrt (u * ((n : ℝ) + 1 - u)) ^ 2 by ring]
  have hnonneg : 0 ≤ Real.sqrt (v * ((n : ℝ) + 1 - v)) -
      Real.sqrt (u * ((n : ℝ) + 1 - u)) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt hu_le_v)
  have hmul_ineq : Real.sqrt n * ((n : ℝ) + 1 - u - v) *
      (Real.sqrt (v * ((n : ℝ) + 1 - v)) - Real.sqrt (u * ((n : ℝ) + 1 - u))) ≤
      (v - u) * ((n : ℝ) + 1 - u - v) := by
    calc Real.sqrt n * ((n : ℝ) + 1 - u - v) *
          (Real.sqrt (v * ((n : ℝ) + 1 - v)) - Real.sqrt (u * ((n : ℝ) + 1 - u)))
        = (Real.sqrt (v * ((n : ℝ) + 1 - v)) - Real.sqrt (u * ((n : ℝ) + 1 - u))) *
            (Real.sqrt n * ((n : ℝ) + 1 - u - v)) := by ring
      _ ≤ (Real.sqrt (v * ((n : ℝ) + 1 - v)) - Real.sqrt (u * ((n : ℝ) + 1 - u))) *
            (Real.sqrt (v * ((n : ℝ) + 1 - v)) + Real.sqrt (u * ((n : ℝ) + 1 - u))) :=
          mul_le_mul_of_nonneg_left hkey hnonneg
      _ = (v - u) * ((n : ℝ) + 1 - u - v) := hdiff_sqrt.symm
  have hstep : 2 * Real.sqrt n / ((n : ℝ) + 1) *
      (Real.sqrt (v * ((n : ℝ) + 1 - v)) - Real.sqrt (u * ((n : ℝ) + 1 - u))) ≤
      2 * (v - u) / ((n : ℝ) + 1) := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hn1_pos]
    have hfac : (Real.sqrt n *
        (Real.sqrt (v * ((n : ℝ) + 1 - v)) - Real.sqrt (u * ((n : ℝ) + 1 - u))) -
        (v - u)) * ((n : ℝ) + 1 - u - v) ≤ 0 := by linarith
    nlinarith
  linarith [show (1 - 2 * u / ((n : ℝ) + 1)) - (1 - 2 * v / ((n : ℝ) + 1)) =
    2 * (v - u) / ((n : ℝ) + 1) by field_simp [hn1_ne]; ring]

private theorem psi_nat_le_max_aIndex {n : ℕ} (hn : 1 ≤ n) (t : ℕ) (ht : t ≤ n + 1) :
    psi n t ≤ max (psi n (aIndex n)) (psi n ((aIndex n : ℝ) + 1)) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  suffices hhalf : ∀ m : ℕ, 2 * m ≤ n + 1 →
      psi n m ≤ max (psi n (aIndex n)) (psi n ((aIndex n : ℝ) + 1)) by
    rcases le_or_gt (2 * t) (n + 1) with hm | hm
    · exact hhalf t hm
    · have hm' : 2 * (n + 1 - t) ≤ n + 1 := by omega
      have hsymm : psi n t = psi n ((n + 1 - t : ℕ) : ℝ) := by
        rw [Nat.cast_sub ht, Nat.cast_add, Nat.cast_one, psi_symm]
      rw [hsymm]
      exact hhalf (n + 1 - t) hm'
  intro m hm
  set a := aIndex n
  have ht_star_nonneg : 0 ≤ ((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2 := by
    have hle : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      rw [Real.sqrt_le_left hn1_pos.le]; nlinarith
    linarith
  have ha_fl : ⌊((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2⌋ = (a : ℤ) := by
    dsimp only [a, aIndex]
    exact (Int.toNat_of_nonneg (Int.floor_nonneg.mpr ht_star_nonneg)).symm
  have ha_le_star : (a : ℝ) ≤ ((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2 := by
    rw [← Int.cast_natCast, ← ha_fl]; exact Int.floor_le _
  have hstar_lt_a1 : ((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2 < (a : ℝ) + 1 := by
    have := Int.lt_floor_add_one (((n : ℝ) + 1) / 2 - Real.sqrt ((n : ℝ) + 1) / 2)
    rw [ha_fl] at this; exact_mod_cast this
  rcases le_or_gt m a with hma | hma
  · exact (psi_mono_left hn (Nat.cast_nonneg m) (Nat.cast_le.mpr hma) ha_le_star).trans
      (le_max_left _ _)
  · have ha1_le : a + 1 ≤ m := hma
    have hm_half : (m : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
      have : 2 * (m : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hm
      linarith
    exact (psi_mono_right hn hstar_lt_a1.le (by exact_mod_cast ha1_le) hm_half).trans
      (le_max_right _ _)

/-- **Regular simplex norm formula** (Section 1, Eq. (4)): For any regular $n$-simplex
$S$ inscribed in a Euclidean ball $B = B(x^{(0)}; R)$ ($n \ge 1$, $R > 0$),
$\|P\|_B = \max\{\psi(a), \psi(a+1)\}$. -/
theorem opNorm_interpProjector_regularSimplex {n : ℕ} (hn : 1 ≤ n)
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hs : IsRegularInscribedSimplex s x₀ R)
    (hsB : ∀ j : Fin (n + 1), s.points j ∈ Metric.closedBall x₀ R) :
    ‖interpProjector s (Metric.closedBall x₀ R) hsB‖ =
      max (psi n (aIndex n)) (psi n ((aIndex n : ℝ) + 1)) := by
  let s₀ := unitBallRegSimplex n hn
  have hreg₀ := isRegularInscribedSimplex_unitBallRegSimplex hn
  obtain ⟨F, hF_pts, hF_ball⟩ := exists_affineEquiv_of_isRegularInscribedSimplex hn hs hreg₀
  have hmap : s.map F.toAffineMap F.injective = s₀ := by
    refine Affine.Simplex.ext fun j ↦ hF_pts j
  rw [opNorm_interpProjector_eq_sSup s (isCompact_closedBall x₀ R) hsB]
  have himg : (lebesgueFun s) '' Metric.closedBall x₀ R =
      (lebesgueFun s₀) '' Metric.closedBall 0 1 := by
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨F x, hF_ball ▸ ⟨x, hx, rfl⟩, ?_⟩
      simp only [lebesgueFun, ← hmap, lagrangePoly_map_affineEquiv]
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ F '' Metric.closedBall x₀ R := hF_ball.symm ▸ hy
      obtain ⟨x, hx, rfl⟩ := hy'
      refine ⟨x, hx, ?_⟩
      simp only [lebesgueFun, ← hmap, lagrangePoly_map_affineEquiv]
  rw [himg]
  obtain ⟨_, hnorm₀, _, _⟩ := isRegularInscribedSimplex_iff.mp hreg₀
  have hinner₀ := (hreg₀.edge_sq_and_inner hn).1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := hn1_pos.ne'
  let signVal : Bool → ℝ := fun b ↦ if b then 1 else -1
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨lebesgueFun s₀ 0, ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    let f₀ : Fin (n + 1) → Bool := fun j ↦ decide (0 ≤ lagrangePoly s₀ j x)
    have heq_f₀ : lebesgueFun s₀ x = ∑ j : Fin (n + 1), signVal (f₀ j) * lagrangePoly s₀ j x := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [f₀, signVal]
      by_cases h0 : 0 ≤ lagrangePoly s₀ j x
      · simp [h0, abs_of_nonneg h0]
      · have h0' : lagrangePoly s₀ j x < 0 := lt_of_not_ge h0
        simp [not_le.mpr h0', abs_of_neg h0']
    rw [heq_f₀]
    have ht_le : (Finset.univ.filter fun j ↦ f₀ j = false).card ≤ n + 1 := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun j ↦ f₀ j = false)
    exact (sum_lagrangePoly_unitBallRegSimplex_le_psi hn f₀ hx).trans
      (psi_nat_le_max_aIndex hn _ ht_le)
  · set k := kIndex n
    have hk_le : k ≤ n + 1 := by
      have hk_half := kIndex_le_half_add_one hn
      have : (k : ℝ) ≤ (n : ℝ) + 1 := by linarith
      exact_mod_cast this
    obtain ⟨I, _, hI_card⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin (n + 1)))) (n := k) (by simpa using hk_le)
    let f : Fin (n + 1) → Bool := fun j ↦ decide (j ∉ I)
    have hf_card : (Finset.univ.filter fun j ↦ f j = false).card = k := by
      have heq : (Finset.univ.filter fun j ↦ f j = false) = I := by
        ext j; simp [f]
      rw [heq, hI_card]
    have hsum_sign : ∑ j : Fin (n + 1), signVal (f j) = (n : ℝ) + 1 - 2 * (k : ℝ) := by
      simpa [signVal, hf_card] using sum_signVal_bool f
    let v : EuclideanSpace ℝ (Fin n) :=
      ((n : ℝ) / ((n : ℝ) + 1)) • ∑ j : Fin (n + 1), signVal (f j) • s₀.points j
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hv_lin : ∑ j : Fin (n + 1), signVal (f j) • s₀.points j = 0 := by
        have h1' := congr_arg ((((n : ℝ) + 1) / (n : ℝ)) • ·) hv0
        rw [smul_zero] at h1'
        dsimp only [v] at h1'
        rw [smul_smul, show (((n : ℝ) + 1) / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) + 1)) = 1 by
          field_simp [hn_ne, hn1_ne], one_smul] at h1'
        exact h1'
      have h1 : 1 ≤ k := one_le_kIndex hn
      have hk_half := kIndex_le_half_add_one hn
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
      have hj₀_f : signVal (f j₀) = -1 := by simp [f, hj₀, signVal]
      have hpair := congr_arg (fun w ↦ ⟪w, s₀.points j₀⟫_ℝ) hv_lin
      rw [sum_inner, inner_zero_left] at hpair
      simp_rw [inner_smul_left, starRingEnd_apply, star_trivial] at hpair
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), real_inner_self_eq_norm_sq,
        show ‖s₀.points j₀‖ = 1 by simpa using hnorm₀ j₀, one_pow, mul_one, hj₀_f] at hpair
      have herase : ∑ j ∈ Finset.univ.erase j₀, signVal (f j) * ⟪s₀.points j, s₀.points j₀⟫_ℝ =
          -(1 / (n : ℝ)) * (((n : ℝ) + 1 - 2 * (k : ℝ)) - (-1)) := by
        have h1' : ∑ j ∈ Finset.univ.erase j₀, signVal (f j) * ⟪s₀.points j, s₀.points j₀⟫_ℝ =
            ∑ j ∈ Finset.univ.erase j₀, -(1 / (n : ℝ)) * signVal (f j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjj₀ : ⟪s₀.points j, s₀.points j₀⟫_ℝ = -(1 / (n : ℝ)) := by
            simpa using hinner₀ j j₀ (Finset.ne_of_mem_erase hj)
          rw [hjj₀]; ring
        rw [h1', ← Finset.mul_sum]
        congr 1
        linarith [Finset.add_sum_erase (Finset.univ : Finset (Fin (n + 1)))
          (fun j ↦ signVal (f j)) (Finset.mem_univ j₀), hsum_sign, hj₀_f]
      rw [herase] at hpair
      have hk_eq : (k : ℝ) = (n : ℝ) + 1 := by
        field_simp [hn_ne] at hpair
        linarith
      have hk_gt : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) / 2 := hk_eq ▸ hk_half
      linarith
    have hv_norm : ‖v‖ = 2 * Real.sqrt n / ((n : ℝ) + 1) *
        Real.sqrt ((k : ℝ) * ((n : ℝ) + 1 - (k : ℝ))) := by
      simpa [v, signVal, hf_card] using norm_unitBallRegSimplex_signedSum_vec hn f
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let y : EuclideanSpace ℝ (Fin n) := (1 / ‖v‖) • v
    have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      simp [y, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have hpsi_k : max (psi n (aIndex n)) (psi n ((aIndex n : ℝ) + 1)) = psi n k := by
      dsimp only [k]
      rw [kIndex_def]
      split_ifs with hge
      · rw [Nat.cast_add, Nat.cast_one, max_eq_right hge]
      · exact max_eq_left (le_of_not_ge hge)
    rw [hpsi_k]
    calc psi n k
        = (1 - 2 * (k : ℝ) / ((n : ℝ) + 1)) + ‖v‖ := by
          have habs_k : |1 - 2 * (k : ℝ) / ((n : ℝ) + 1)| = 1 - 2 * (k : ℝ) / ((n : ℝ) + 1) := by
            apply abs_of_nonneg
            have hk_half := kIndex_le_half_add_one hn
            rw [sub_nonneg, div_le_one hn1_pos]
            linarith
          rw [psi_def]
          rw [habs_k, hv_norm, add_comm]
      _ = ∑ j : Fin (n + 1), signVal (f j) * lagrangePoly s₀ j y := by
          simp_rw [s₀, lagrangePoly_unitBallRegSimplex hn, mul_add, Finset.sum_add_distrib,
            ← Finset.sum_mul, hsum_sign]
          congr 1
          · field_simp [hn1_ne]
          · have hinner_y : ⟪v, y⟫_ℝ = ‖v‖ := by
              simp only [y, inner_smul_right, real_inner_self_eq_norm_sq]
              field_simp [hv_pos.ne']
            rw [← hinner_y]
            dsimp only [v]
            rw [inner_smul_left, starRingEnd_apply, star_trivial, sum_inner, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [inner_smul_left, starRingEnd_apply, star_trivial]
            dsimp only [s₀]
            ring
      _ ≤ lebesgueFun s₀ y := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          calc signVal (f j) * lagrangePoly s₀ j y
              ≤ |signVal (f j) * lagrangePoly s₀ j y| := le_abs_self _
            _ = |lagrangePoly s₀ j y| := by
              rw [abs_mul]
              have hs_abs : |signVal (f j)| = 1 := by dsimp only [signVal]; cases f j <;> norm_num
              rw [hs_abs, one_mul]
      _ ≤ sSup ((lebesgueFun s₀) '' Metric.closedBall 0 1) :=
          le_csSup ((isCompact_closedBall 0 1).image (continuous_lebesgueFun s₀)).bddAbove
            ⟨y, hy_mem, rfl⟩

end Papers.arxiv_2105_07700
