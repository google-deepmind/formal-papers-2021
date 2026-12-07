module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajay B. Harish, Vijay Nandurdikar, Shubham
   Deshpande, Stephanie Andress, "Mathematics of stable tensegrity structures",
   arXiv:2101.09616, https://arxiv.org/abs/2101.09616, DOI: https://doi.org/10.46298/jtcam.7337.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09616.LinearizationStability
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.NormNum.NatFactorial

/-!
# Form-Finding Strategy via Simplex Ray Projection for $n$-Rod Tensegrities

This module formalizes the geometric form-finding framework for $n$-rod tensegrity structures in
$\mathbb{R}^3$ (`arXiv:2101.09616v4`) under standard Lean axioms: exact counting of unordered and
ordered distinct-rod candidate string pairs, combinatorial benchmarks for the $10$-rod regular
dodecahedron, Riesz vectors for rod length-equality constraints and their orthogonality and linear
independence jointly with rigid-body motions, normalization of string self-stresses onto the unit
$L$-simplex, face-zero constraint elimination, unique orthogonal centroid projection onto nonempty
affine subspaces, centroid-to-projection ray exit geometry, single-negative safe string elimination,
and multi-negative branching completeness.

## Main declarations

* **Candidate distinct-rod string pairs and dodecahedron counts**:
  `candidateStringPairs`, `candidateStringSym2`, `card_candidateStringPairs`,
  `card_subtype_isDistinctRodPair`, `card_candidateStringSym2` ($2n(n - 1)$ for all $n \in
  \mathbb{N}$), `dodecahedron_min_strings`, `card_candidateStringSym2_ten`,
  `dodecahedron_candidate_partition`, `dodecahedron_face_edges_choose_zero`,
  `dodecahedron_sixty_choose_fortyfive`, `dodecahedron_ninety_choose_fortyfive`,
  `dodecahedron_ninety_choose_fortyfive_bounds`, `dodecahedron_all_choose_fortyfive_bounds`.
* **Rod Riesz vectors and the $(n + 6)$-element rod-and-rigid-body family**:
  `configInner`, `rodRieszVec`, `configInner_rodRieszVec_eq_edgeCovector`,
  `configInner_rodRieszVec_self`, `configInner_rodRieszVec_of_ne`, `linearIndependent_rodRieszVec`,
  `configInner_rodRieszVec_of_mem_trivialFlexSubmodule`, `rodAndRigidFamily`,
  `linearIndependent_rodAndRigidFamily_iff`, `finrank_span_rodAndRigidFamily`.
* **Simplex $\Delta_L$, normalized self-stress affine subspace, and face-zero omission**:
  `simplexHyperplane`, `finrank_direction_simplexHyperplane`, `unitSimplex`, `convex_unitSimplex`,
  `isCompact_unitSimplex`, `selfStressAffineSubspace`,
  `exists_nonneg_selfStress_iff_nonempty_inter_unitSimplex`,
  `hasPositiveStringSelfStress_iff_exists_mem_selfStressAffineSubspace`,
  `faceOmit_mem_selfStressAffineSubspace_inter_unitSimplex`,
  `nonempty_selfStress_inter_face_iff_succAbove`.
* **Iterative centroid projection, ray-exit geometry, safe drop, and branching completeness**:
  `simplexCentroid`, `nearest_in_affineSubspace_iff_inner_eq_zero`,
  `existsUnique_nearest_in_affineSubspace`, `centroidRay`, `rayExitParam`,
  `printedRayFormula_sum_eq_zero`, `rayExitParam_min_properties`, `almostNonnegExcept`,
  `nonempty_inter_unitSimplex_face_iff_of_mem_almostNonnegExcept`,
  `nonempty_inter_unitSimplex_iff_exists_neg_face`, `selfStress_safeDrop_iff`,
  `selfStress_branching_iff`, `threeRodTenString_formFinding_nonvacuous`.

## Source correspondence

* Section 5 (`Section5/section5.tex`, L1--101):
  - Candidate string pair counts and $10$-rod dodecahedron combinatorics (L2--8, L33--37, Fig. 4,
    Eq. (39)): `candidateStringPairs`, `candidateStringSym2`, `card_candidateStringSym2`,
    `dodecahedron_min_strings`, `card_candidateStringSym2_ten`,
    `dodecahedron_sixty_choose_fortyfive`, `dodecahedron_ninety_choose_fortyfive`,
    `dodecahedron_all_choose_fortyfive_bounds`.
  - Rod Riesz vectors and combined $(n + 6)$-element family $\mathcal{E}$ (L12--31, Eq. (38)):
    `configInner`, `rodRieszVec`, `configInner_rodRieszVec_eq_edgeCovector`,
    `linearIndependent_rodRieszVec`, `rodAndRigidFamily`, `linearIndependent_rodAndRigidFamily_iff`,
    `finrank_span_rodAndRigidFamily`.
  - Simplex normalization and face-zero string omission (L39--71, Figs. 5--6, Eqs. (40)--(41)):
    `simplexHyperplane`, `unitSimplex`, `selfStressAffineSubspace`,
    `exists_nonneg_selfStress_iff_nonempty_inter_unitSimplex`,
    `hasPositiveStringSelfStress_iff_exists_mem_selfStressAffineSubspace`,
    `faceOmit_mem_selfStressAffineSubspace_inter_unitSimplex`.
  - Iterative centroid projection, ray exit, safe drop, and branching (L73--100, Fig. 7,
    Eqs. (42)--(44)): `simplexCentroid`, `existsUnique_nearest_in_affineSubspace`, `centroidRay`,
    `rayExitParam`, `printedRayFormula_sum_eq_zero`, `rayExitParam_min_properties`,
    `almostNonnegExcept`, `nonempty_inter_unitSimplex_face_iff_of_mem_almostNonnegExcept`,
    `nonempty_inter_unitSimplex_iff_exists_neg_face`, `selfStress_safeDrop_iff`,
    `selfStress_branching_iff`, `threeRodTenString_formFinding_nonvacuous`.

## Formalization Notes

* **Dodecahedron face-edge binomial count (`Section5/section5.tex` L8, `arXiv:2101.09616v4`)**: For
  $n = 10$ ($45$ required strings, $30$ face edges, $60$ face diagonals, $90$ interior connections),
  L8 states that allowing only the $30$ face edges already gives $53$ trillion ways. Since
  $30 < 45$, $\binom{30}{45} = 0$ (`dodecahedron_face_edges_choose_zero`); $\binom{60}{45} =
  53{,}194{,}089{,}192{,}720 \approx 5.32 \times 10^{13}$ (`dodecahedron_sixty_choose_fortyfive`)
  arises from the $60$ face diagonals, while the $90$ surface pairs give $\binom{90}{45} =
  103{,}827{,}421{,}287{,}553{,}411{,}369{,}671{,}120 \approx 1.04 \times 10^{26}$
  (`dodecahedron_ninety_choose_fortyfive`) and all $180$ pairs give $\binom{180}{45} \approx
  6.24 \times 10^{42}$ (`dodecahedron_all_choose_fortyfive_bounds`).
* **Ray-hyperplane intersection display (`Section5/section5.tex` L93, Eq. (44),
  `arXiv:2101.09616v4`)**: For the ray $Q = \{q + t\mathbf{r} \mid t \in \mathbb{R}\}$ with
  $q = (m, \dots, m)$ ($m = 1/(L+1)$) and $\mathbf{r} = \varepsilon - q$, L93 writes
  $\rho = q + q + t_\ell \mathbf{r} = \left(\frac{m}{m - \varepsilon_\ell}\right) \mathbf{r}$.
  Whenever $\sum_k \varepsilon_k = 1$, $t_\ell \mathbf{r}$ has coordinate sum $0 \ne 1$ and
  $q + q + t_\ell \mathbf{r}$ has coordinate sum $2 \ne 1$ (`printedRayFormula_sum_eq_zero`); the
  actual intersection point on $Q$ meeting $\lambda_\ell = 0$ inside $\sum_k \lambda_k = 1$ is
  $\rho = q + t_\ell \mathbf{r}$ with $t_\ell = \frac{m}{m - \varepsilon_\ell}$
  (`centroidRay_rayExitParam_mem_and_apply_eq_zero`).
* **Minor index and notation slips (`Section5/section5.tex` L16, L42, L48--50, L60, L85, L87, L97,
  `arXiv:2101.09616v4`)**: L16 writes $\mathbf{e}_i$ for rod index $r$; L42, L48--50, and L87
  repeat $\rho_n$ (for $\rho_{n-1}$) and middle sign $+\rho_r$; L60 writes $L = 180$ where
  $L + 1 = 180$; L85 writes $\varepsilon_{L+1}$ for $\varepsilon_L$; and L97 writes "$\mathcal{E}$
  does not meet $\mathcal{E}$ at a face" for the normalized self-stress space not meeting
  $\Delta_L$ at the single-coordinate face.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2101_09616

/-! ### Candidate distinct-rod string pairs and dodecahedron combinatorial counts -/

/-- Decidability of `IsDistinctRodPair` on `Fin (2 * n) × Fin (2 * n)`. -/
instance instDecidablePredIsDistinctRodPair {n : ℕ} :
    DecidablePred (IsDistinctRodPair (n := n)) :=
  fun e ↦ decidable_of_iff' (e.1 < e.2 ∧ rodOfVertex e.1 ≠ rodOfVertex e.2) isDistinctRodPair_iff

/-- Ordered endpoint pairs $(i, j)$ with $i < j$ whose endpoints belong to distinct rods. -/
def candidateStringPairs (n : ℕ) : Finset (Fin (2 * n) × Fin (2 * n)) :=
  Finset.univ.filter fun e ↦ IsDistinctRodPair e

/-- Definitional unfolding of `candidateStringPairs`. -/
theorem candidateStringPairs_def (n : ℕ) :
    candidateStringPairs n = Finset.univ.filter fun e ↦ IsDistinctRodPair e := rfl

/-- Membership characterization of `candidateStringPairs n`. -/
@[simp, grind =]
theorem mem_candidateStringPairs_iff {n : ℕ} {e : Fin (2 * n) × Fin (2 * n)} :
    e ∈ candidateStringPairs n ↔ IsDistinctRodPair e := by simp [candidateStringPairs]

/-- Unordered endpoint pairs $\{i, j\} \in \mathrm{Sym2}(\mathrm{Fin}(2n))$ that are non-diagonal
($i \ne j$) and do not coincide with any rod pair $\{2r, 2r + 1\}$. -/
def candidateStringSym2 (n : ℕ) : Finset (Sym2 (Fin (2 * n))) :=
  Finset.univ.filter fun e ↦ ¬ e.IsDiag ∧ ∀ r : Fin n, e ≠ s(rodEnd0 r, rodEnd1 r)

/-- Definitional unfolding of `candidateStringSym2`. -/
theorem candidateStringSym2_def (n : ℕ) :
    candidateStringSym2 n =
      Finset.univ.filter fun e ↦ ¬ e.IsDiag ∧ ∀ r : Fin n, e ≠ s(rodEnd0 r, rodEnd1 r) := rfl

/-- Membership characterization of `candidateStringSym2 n`. -/
@[simp, grind =]
theorem mem_candidateStringSym2_iff {n : ℕ} {e : Sym2 (Fin (2 * n))} :
    e ∈ candidateStringSym2 n ↔ ¬ e.IsDiag ∧ ∀ r : Fin n, e ≠ s(rodEnd0 r, rodEnd1 r) := by
  simp [candidateStringSym2]

/-- Two endpoints $i, j \in \mathrm{Fin}(2n)$ belong to distinct rods iff $i \ne j$ and the
unordered pair $\{i, j\}$ is not a rod pair $\{2r, 2r + 1\}$. -/
theorem rodOfVertex_ne_iff_not_isDiag_and_ne_rod {n : ℕ} {i j : Fin (2 * n)} :
    rodOfVertex i ≠ rodOfVertex j ↔
      ¬ s(i, j).IsDiag ∧ ∀ r : Fin n, s(i, j) ≠ s(rodEnd0 r, rodEnd1 r) := by
  rw [Sym2.mk_isDiag_iff]
  constructor
  · intro hne
    refine ⟨fun hij ↦ hne (congrArg rodOfVertex hij), fun r hsym ↦ hne ?_⟩
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rw [rodOfVertex_rodEnd0, rodOfVertex_rodEnd1]
  · rintro ⟨hij, hnotrod⟩ hsame
    apply hnotrod (rodOfVertex i)
    have hi := eq_rodEnd0_or_eq_rodEnd1 i
    have hj := eq_rodEnd0_or_eq_rodEnd1 j
    rw [← hsame] at hj
    rw [Sym2.eq_iff]
    rcases hi with hi0 | hi1 <;> rcases hj with hj0 | hj1
    · exact (hij (hi0.trans hj0.symm)).elim
    · exact Or.inl ⟨hi0, hj1⟩
    · exact Or.inr ⟨hi1, hj0⟩
    · exact (hij (hi1.trans hj1.symm)).elim

private lemma card_other_rod_vertices {n : ℕ} (i : Fin (2 * n)) :
    (Finset.univ.filter fun j : Fin (2 * n) ↦ rodOfVertex i ≠ rodOfVertex j).card =
      2 * (n - 1) := by
  have heq : (Finset.univ.filter fun j : Fin (2 * n) ↦ rodOfVertex i ≠ rodOfVertex j) =
      (Finset.univ.erase (rodEnd0 (rodOfVertex i))).erase (rodEnd1 (rodOfVertex i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    refine ⟨fun hne ↦ ⟨fun h1 ↦ hne ?_, fun h0 ↦ hne ?_⟩, fun ⟨h1, h0⟩ hsame ↦ ?_⟩
    · rw [h1, rodOfVertex_rodEnd1]
    · rw [h0, rodOfVertex_rodEnd0]
    · rcases eq_rodEnd0_or_eq_rodEnd1 j with hj0 | hj1
      · exact h0 (by rwa [← hsame] at hj0)
      · exact h1 (by rwa [← hsame] at hj1)
  have hmem1 : rodEnd1 (rodOfVertex i) ∈
      (Finset.univ : Finset (Fin (2 * n))).erase (rodEnd0 (rodOfVertex i)) :=
    Finset.mem_erase.mpr ⟨(rodEnd0_ne_rodEnd1 _ _).symm, Finset.mem_univ _⟩
  rw [heq, Finset.card_erase_of_mem hmem1, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  have hi : i.1 < 2 * n := i.2
  omega

/-- Exact count of ordered distinct-rod string pairs ($i < j$, distinct rods):
`#(candidateStringPairs n) = 2 * n * (n - 1)` for every $n \in \mathbb{N}$. -/
theorem card_candidateStringPairs (n : ℕ) :
    (candidateStringPairs n).card = 2 * n * (n - 1) := by
  let allOrdered : Finset (Fin (2 * n) × Fin (2 * n)) :=
    Finset.univ.filter fun e ↦ rodOfVertex e.1 ≠ rodOfVertex e.2
  let upper : Finset (Fin (2 * n) × Fin (2 * n)) :=
    Finset.univ.filter fun e ↦ e.2 < e.1 ∧ rodOfVertex e.1 ≠ rodOfVertex e.2
  let sig := (Finset.univ : Finset (Fin (2 * n))).sigma fun i ↦
    Finset.univ.filter fun j : Fin (2 * n) ↦ rodOfVertex i ≠ rodOfVertex j
  have hall_card : allOrdered.card = 2 * (2 * n * (n - 1)) := by
    have hbij : sig.card = allOrdered.card := by
      refine Finset.card_bij (fun x _ ↦ (x.1, x.2)) ?_ ?_ ?_
      · intro ⟨i, j⟩ hx
        simp only [sig, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
        simp [allOrdered, hx]
      · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h; cases h; rfl
      · intro ⟨i, j⟩ he
        simp only [allOrdered, Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact ⟨⟨i, j⟩, by simp [sig, he], rfl⟩
    rw [← hbij, Finset.card_sigma]
    simp only [card_other_rod_vertices, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    ring
  have hunion : allOrdered = candidateStringPairs n ∪ upper := by
    ext ⟨i, j⟩
    simp only [allOrdered, upper, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mem_candidateStringPairs_iff, isDistinctRodPair_iff]
    refine ⟨fun hne ↦ ?_, fun h ↦ h.elim And.right And.right⟩
    rcases lt_or_gt_of_ne (fun hij ↦ hne (congrArg rodOfVertex hij)) with hlt | hgt
    · exact Or.inl ⟨hlt, hne⟩
    · exact Or.inr ⟨hgt, hne⟩
  have hdisj : Disjoint (candidateStringPairs n) upper := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    rw [mem_candidateStringPairs_iff, isDistinctRodPair_iff] at h1
    simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    exact lt_asymm h1.1 h2.1
  have hswap : (candidateStringPairs n).card = upper.card := by
    refine Finset.card_bij (fun e _ ↦ (e.2, e.1)) ?_ ?_ ?_
    · intro ⟨i, j⟩ he
      rw [mem_candidateStringPairs_iff, isDistinctRodPair_iff] at he
      simp [upper, he.1, he.2.symm]
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h; cases h; rfl
    · intro ⟨i, j⟩ he
      simp only [upper, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact ⟨(j, i), mem_candidateStringPairs_iff.mpr ⟨he.1, he.2.symm⟩, rfl⟩
  have hsum : allOrdered.card = (candidateStringPairs n).card + upper.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  exact Nat.mul_left_cancel Nat.two_pos (by omega)

/-- Cardinality of `{e : Fin (2 * n) × Fin (2 * n) // IsDistinctRodPair e}` equals $2n(n - 1)$. -/
theorem card_subtype_isDistinctRodPair (n : ℕ) :
    Fintype.card {e : Fin (2 * n) × Fin (2 * n) // IsDistinctRodPair e} = 2 * n * (n - 1) := by
  rw [Fintype.card_of_subtype (candidateStringPairs n) fun _ ↦ mem_candidateStringPairs_iff,
    card_candidateStringPairs]

/-- Exact count of unordered candidate string pairs: `#(candidateStringSym2 n) = 2 * n * (n - 1)`
for every $n \in \mathbb{N}$. -/
theorem card_candidateStringSym2 (n : ℕ) :
    (candidateStringSym2 n).card = 2 * n * (n - 1) := by
  rw [← card_candidateStringPairs n]
  symm
  refine Finset.card_bij (fun e _ ↦ s(e.1, e.2)) ?_ ?_ ?_
  · intro ⟨i, j⟩ he
    rw [mem_candidateStringPairs_iff, isDistinctRodPair_iff,
      rodOfVertex_ne_iff_not_isDiag_and_ne_rod] at he
    exact mem_candidateStringSym2_iff.mpr he.2
  · intro ⟨i₁, j₁⟩ he₁ ⟨i₂, j₂⟩ he₂ hsym
    rw [mem_candidateStringPairs_iff, isDistinctRodPair_iff] at he₁ he₂
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (lt_asymm he₁.1 he₂.1).elim
  · intro z hz
    rw [mem_candidateStringSym2_iff] at hz
    rcases z with ⟨i, j⟩
    have hrod := rodOfVertex_ne_iff_not_isDiag_and_ne_rod.mpr hz
    rcases lt_or_gt_of_ne (Sym2.mk_isDiag_iff.not.mp hz.1) with hlt | hgt
    · exact ⟨(i, j), mem_candidateStringPairs_iff.mpr ⟨hlt, hrod⟩, rfl⟩
    · exact ⟨(j, i), mem_candidateStringPairs_iff.mpr ⟨hgt, hrod.symm⟩, Sym2.eq_swap⟩

/-- Minimum string count for linearization stability of a $10$-rod tensegrity: $5(10 - 1) = 45$. -/
theorem dodecahedron_min_strings : 5 * (10 - 1) = 45 := by norm_num

/-- Total unordered candidate string pairs for a $10$-rod tensegrity: $180$. -/
theorem card_candidateStringSym2_ten : (candidateStringSym2 10).card = 180 := by
  rw [card_candidateStringSym2]

/-- Partition of the $180$ candidate string pairs of the $10$-rod regular dodecahedron into
$30$ face edges, $60$ face diagonals, and $90$ interior connections. -/
theorem dodecahedron_candidate_partition : 30 + 60 + 90 = 180 := by norm_num

/-- Choosing $45$ distinct strings from the $30$ face edges alone gives $\binom{30}{45} = 0$. -/
theorem dodecahedron_face_edges_choose_zero : Nat.choose 30 45 = 0 :=
  Nat.choose_eq_zero_of_lt (by norm_num)

/-- Exact binomial count of $45$-string subsets from the $60$-element pool:
$\binom{60}{45} = 53{,}194{,}089{,}192{,}720$. -/
theorem dodecahedron_sixty_choose_fortyfive : Nat.choose 60 45 = 53194089192720 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num

/-- Exact binomial count of $45$-string subsets from the $30 + 60 = 90$ surface candidates:
$\binom{90}{45} = 103{,}827{,}421{,}287{,}553{,}411{,}369{,}671{,}120$. -/
theorem dodecahedron_ninety_choose_fortyfive :
    Nat.choose 90 45 = 103827421287553411369671120 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num

/-- Order-of-magnitude bounds for choosing $45$ strings from the $90$ surface candidates:
$10^{26} < \binom{90}{45} < 2 \times 10^{26}$ ($\approx 1.04 \times 10^{26}$). -/
theorem dodecahedron_ninety_choose_fortyfive_bounds :
    10 ^ 26 < Nat.choose 90 45 ∧ Nat.choose 90 45 < 2 * 10 ^ 26 := by
  rw [dodecahedron_ninety_choose_fortyfive]; norm_num

/-- Sharp order-of-magnitude bounds for choosing $45$ strings from all $180$ distinct-rod candidate
pairs of the $10$-rod dodecahedron: $6 \times 10^{42} < \binom{180}{45} < 7 \times 10^{42}$. -/
theorem dodecahedron_all_choose_fortyfive_bounds :
    6 * 10 ^ 42 < Nat.choose 180 45 ∧ Nat.choose 180 45 < 7 * 10 ^ 42 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]; norm_num

/-! ### Rod Riesz vectors and the $(n + 6)$-element rod-and-rigid-body family -/

/-- Canonical Euclidean inner product on the $6n$-dimensional configuration space
$(\mathrm{Fin}(2n) \to \mathbb{R}^3)$, given by $\sum_{i=0}^{2n-1} \langle u_i, v_i \rangle$. -/
noncomputable def configInner {n : ℕ} (u v : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin (2 * n), ⟪u i, v i⟫_ℝ

/-- Definitional unfolding of `configInner`. -/
theorem configInner_def {n : ℕ} (u v : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    configInner u v = ∑ i : Fin (2 * n), ⟪u i, v i⟫_ℝ := rfl

/-- Symmetry of `configInner`. -/
theorem configInner_comm {n : ℕ} (u v : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    configInner u v = configInner v u :=
  Finset.sum_congr rfl fun i _ ↦ real_inner_comm (v i) (u i)

/-- Additivity of `configInner` in its first argument. -/
theorem configInner_add_left {n : ℕ} (u₁ u₂ v : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    configInner (u₁ + u₂) v = configInner u₁ v + configInner u₂ v := by
  simp [configInner_def, inner_add_left, Finset.sum_add_distrib]

/-- Additivity of `configInner` in its second argument. -/
theorem configInner_add_right {n : ℕ} (u v₁ v₂ : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    configInner u (v₁ + v₂) = configInner u v₁ + configInner u v₂ := by
  simp [configInner_def, inner_add_right, Finset.sum_add_distrib]

/-- Scalar homogeneity of `configInner` in its first argument. -/
theorem configInner_smul_left {n : ℕ} (c : ℝ) (u v : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    configInner (c • u) v = c * configInner u v := by
  simp [configInner_def, real_inner_smul_left, Finset.mul_sum]

/-- Scalar homogeneity of `configInner` in its second argument. -/
theorem configInner_smul_right {n : ℕ} (c : ℝ) (u v : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    configInner u (c • v) = c * configInner u v := by
  simp [configInner_def, real_inner_smul_right, Finset.mul_sum]

/-- Finite-sum linearity of `configInner` in its first argument. -/
theorem configInner_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (v : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    configInner (∑ a ∈ s, f a) v = ∑ a ∈ s, configInner (f a) v := by
  simp only [configInner_def, Finset.sum_apply, sum_inner]; exact Finset.sum_comm

/-- Self-inner product equals the sum of squared vertex Euclidean norms. -/
theorem configInner_self_eq_sum_norm_sq {n : ℕ} (u : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    configInner u u = ∑ i : Fin (2 * n), ‖u i‖ ^ 2 :=
  Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq (u i)

/-- Nonnegativity of `configInner u u`. -/
theorem configInner_self_nonneg {n : ℕ} (u : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ configInner u u := by
  rw [configInner_self_eq_sum_norm_sq]; exact Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖u i‖

/-- Positive-definiteness of `configInner`: `configInner u u = 0 ↔ u = 0`. -/
@[simp, grind =]
theorem configInner_self_eq_zero {n : ℕ} {u : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} :
    configInner u u = 0 ↔ u = 0 := by
  rw [configInner_self_eq_sum_norm_sq,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖u i‖]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  ext i c
  simp [norm_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))]

/-- Rod constraint Riesz vector $\mathbf{e}_r$ in configuration space, equal to $p_{2r} - p_{2r+1}$
at vertex $2r$, $p_{2r+1} - p_{2r}$ at vertex $2r + 1$, and $0$ elsewhere. -/
noncomputable def rodRieszVec {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (r : Fin n) :
    Fin (2 * n) → EuclideanSpace ℝ (Fin 3) :=
  fun i ↦
    if i = rodEnd0 r then p (rodEnd0 r) - p (rodEnd1 r)
    else if i = rodEnd1 r then p (rodEnd1 r) - p (rodEnd0 r)
    else 0

/-- Definitional unfolding of `rodRieszVec`. -/
theorem rodRieszVec_def {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (r : Fin n) :
    rodRieszVec p r = fun i ↦
      if i = rodEnd0 r then p (rodEnd0 r) - p (rodEnd1 r)
      else if i = rodEnd1 r then p (rodEnd1 r) - p (rodEnd0 r)
      else 0 := rfl

/-- Evaluation of `rodRieszVec p r` at `rodEnd0 r`. -/
@[simp, grind =]
theorem rodRieszVec_apply_rodEnd0 {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (r : Fin n) : rodRieszVec p r (rodEnd0 r) = p (rodEnd0 r) - p (rodEnd1 r) := by
  simp [rodRieszVec_def]

/-- Evaluation of `rodRieszVec p r` at `rodEnd1 r`. -/
@[simp, grind =]
theorem rodRieszVec_apply_rodEnd1 {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (r : Fin n) : rodRieszVec p r (rodEnd1 r) = p (rodEnd1 r) - p (rodEnd0 r) := by
  simp [rodRieszVec_def, (rodEnd0_ne_rodEnd1 r r).symm]

/-- `rodRieszVec p r` vanishes on every vertex belonging to any other rod $s \ne r$. -/
theorem rodRieszVec_apply_of_ne {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    {r : Fin n} {i : Fin (2 * n)} (h0 : i ≠ rodEnd0 r) (h1 : i ≠ rodEnd1 r) :
    rodRieszVec p r i = 0 := by simp [rodRieszVec_def, h0, h1]

/-- Riesz representation identity: pairing `rodRieszVec p r` against `δp` via `configInner`
recovers the linearized rod covector `edgeCovector p (rodEnd0 r) (rodEnd1 r) δp`. -/
theorem configInner_rodRieszVec_eq_edgeCovector {n : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (r : Fin n)
    (δp : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    configInner (rodRieszVec p r) δp = edgeCovector p (rodEnd0 r) (rodEnd1 r) δp := by
  rw [configInner_def, sum_fin_two_mul, Finset.sum_eq_single r]
  · rw [rodRieszVec_apply_rodEnd0, rodRieszVec_apply_rodEnd1, edgeCovector_apply, edgeVec_def]
    have hneg : p (rodEnd0 r) - p (rodEnd1 r) = -(p (rodEnd1 r) - p (rodEnd0 r)) :=
      (neg_sub _ _).symm
    rw [hneg, inner_neg_left, inner_sub_right]; ring
  · intro s _ hsr
    rw [rodRieszVec_apply_of_ne p (fun h ↦ hsr (rodEnd0_injective h)) (rodEnd0_ne_rodEnd1 s r),
      rodRieszVec_apply_of_ne p (rodEnd0_ne_rodEnd1 r s).symm (fun h ↦ hsr (rodEnd1_injective h)),
      inner_zero_left, inner_zero_left, add_zero]
  · exact fun hr ↦ (hr (Finset.mem_univ r)).elim

/-- Squared norm of `rodRieszVec p r`:
`configInner (rodRieszVec p r) (rodRieszVec p r) = 2 * ‖edgeVec p (rodEnd0 r) (rodEnd1 r)‖ ^ 2`. -/
theorem configInner_rodRieszVec_self {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (r : Fin n) : configInner (rodRieszVec p r) (rodRieszVec p r) =
      2 * ‖edgeVec p (rodEnd0 r) (rodEnd1 r)‖ ^ 2 := by
  rw [configInner_rodRieszVec_eq_edgeCovector, edgeCovector_apply, rodRieszVec_apply_rodEnd1,
    rodRieszVec_apply_rodEnd0, edgeVec_def]
  have hdiff : (p (rodEnd1 r) - p (rodEnd0 r)) - (p (rodEnd0 r) - p (rodEnd1 r)) =
      (2 : ℝ) • (p (rodEnd1 r) - p (rodEnd0 r)) := by
    ext c; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hdiff, real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- Distinct rod Riesz vectors are mutually orthogonal (`r ≠ s`). -/
theorem configInner_rodRieszVec_of_ne {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    {r s : Fin n} (hrs : r ≠ s) : configInner (rodRieszVec p r) (rodRieszVec p s) = 0 := by
  rw [configInner_rodRieszVec_eq_edgeCovector, edgeCovector_apply,
    rodRieszVec_apply_of_ne p (rodEnd0_ne_rodEnd1 s r).symm (fun h ↦ hrs (rodEnd1_injective h)),
    rodRieszVec_apply_of_ne p (fun h ↦ hrs (rodEnd0_injective h)) (rodEnd0_ne_rodEnd1 r s),
    sub_zero, inner_zero_right]

/-- Whenever every rod has distinct endpoints ($p_{2r} \ne p_{2r+1}$), the $n$ rod Riesz vectors
`rodRieszVec p` are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_rodRieszVec {n : ℕ} {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)}
    (hrod : ∀ r : Fin n, p (rodEnd0 r) ≠ p (rodEnd1 r)) :
    LinearIndependent ℝ (rodRieszVec p) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  have h0 : configInner (∑ s : Fin n, c s • rodRieszVec p s) (rodRieszVec p r) = 0 := by
    rw [hc, configInner_def]; simp
  rw [configInner_sum_left, Finset.sum_eq_single r] at h0
  · rw [configInner_smul_left, configInner_rodRieszVec_self, mul_eq_zero] at h0
    have hnorm_pos : 0 < ‖edgeVec p (rodEnd0 r) (rodEnd1 r)‖ := by
      rw [← edgeModulus_def, edgeModulus_pos_iff]; exact hrod r
    exact h0.resolve_right (by positivity)
  · intro s _ hsr; rw [configInner_smul_left, configInner_rodRieszVec_of_ne p hsr, mul_zero]
  · exact fun hr ↦ (hr (Finset.mem_univ r)).elim

/-- Every rod Riesz vector is orthogonal to `EuclideanGeometry.trivialFlexSubmodule p`. -/
theorem configInner_rodRieszVec_of_mem_trivialFlexSubmodule {n : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} (r : Fin n)
    {u : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ EuclideanGeometry.trivialFlexSubmodule p) :
    configInner (rodRieszVec p r) u = 0 := by
  rw [configInner_rodRieszVec_eq_edgeCovector]
  exact edgeCovector_eq_zero_of_mem_trivialFlexSubmodule hu (rodEnd0 r) (rodEnd1 r)

/-- Every rod Riesz vector is orthogonal to each canonical rigid-body translation mode. -/
theorem configInner_rodRieszVec_rigidTransMotion {n : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (r : Fin n) (a : Fin 3) :
    configInner (rodRieszVec p r) (rigidTransMotion n a) = 0 :=
  configInner_rodRieszVec_of_mem_trivialFlexSubmodule r
    (rigidTransMotion_mem_trivialFlexSubmodule p a)

/-- Every rod Riesz vector is orthogonal to each canonical linearized axis-rotation mode. -/
theorem configInner_rodRieszVec_rigidRotMotion {n : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) (r : Fin n) (a : Fin 3) :
    configInner (rodRieszVec p r) (rigidRotMotion p a) = 0 :=
  configInner_rodRieszVec_of_mem_trivialFlexSubmodule r
    (rigidRotMotion_mem_trivialFlexSubmodule p a)

/-- Combined $(n + 6)$-element family $\mathcal{E}$ consisting of the $n$ rod Riesz vectors
followed by the $3$ rigid-body translation modes and $3$ linearized axis-rotation modes. -/
noncomputable def rodAndRigidFamily {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    Fin n ⊕ (Fin 3 ⊕ Fin 3) → (Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :=
  Sum.elim (rodRieszVec p) (Sum.elim (rigidTransMotion n) (rigidRotMotion p))

/-- Definitional unfolding of `rodAndRigidFamily`. -/
theorem rodAndRigidFamily_def {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)) :
    rodAndRigidFamily p =
      Sum.elim (rodRieszVec p) (Sum.elim (rigidTransMotion n) (rigidRotMotion p)) := rfl

/-- Evaluation of `rodAndRigidFamily p` on a rod index. -/
@[simp, grind =]
theorem rodAndRigidFamily_apply_rod {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (r : Fin n) : rodAndRigidFamily p (Sum.inl r) = rodRieszVec p r := rfl

/-- Evaluation of `rodAndRigidFamily p` on a rigid-body translation index. -/
@[simp, grind =]
theorem rodAndRigidFamily_apply_trans {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (a : Fin 3) : rodAndRigidFamily p (Sum.inr (Sum.inl a)) = rigidTransMotion n a := rfl

/-- Evaluation of `rodAndRigidFamily p` on a rigid-body rotation index. -/
@[simp, grind =]
theorem rodAndRigidFamily_apply_rot {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (a : Fin 3) : rodAndRigidFamily p (Sum.inr (Sum.inr a)) = rigidRotMotion p a := rfl

private lemma card_rodAndRigidFamily_index (n : ℕ) :
    Fintype.card (Fin n ⊕ (Fin 3 ⊕ Fin 3)) = n + 6 := by simp

private lemma rigidMotionCombo_apply {n : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (b ω : Fin 3 → ℝ) (i : Fin (2 * n)) (c : Fin 3) :
    ((∑ y : Fin 3 ⊕ Fin 3,
      Sum.elim b ω y • Sum.elim (rigidTransMotion n) (rigidRotMotion p) y) i) c =
      b c + ∑ a : Fin 3, ω a * axisRotVec a (p i) c := by
  have heq : (∑ y : Fin 3 ⊕ Fin 3,
        Sum.elim b ω y • Sum.elim (rigidTransMotion n) (rigidRotMotion p) y) i =
      ∑ a : Fin 3, b a • EuclideanSpace.single a (1 : ℝ) +
        ∑ a : Fin 3, ω a • axisRotVec a (p i) := by
    rw [Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ ↦ rfl)
      (Finset.sum_congr rfl fun a _ ↦ rfl)
  rw [heq]
  fin_cases c <;> simp [Fin.sum_univ_three]

private lemma not_linearIndependent_rigidBodyMotions_of_collinear {n : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)} (hcol : Collinear ℝ (Set.range p)) :
    ¬ LinearIndependent ℝ (Sum.elim (rigidTransMotion n) (rigidRotMotion p)) := by
  intro hli
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · let c : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim 0 ![1, 0, 0]
    have hsum : ∑ y : Fin 3 ⊕ Fin 3,
        c y • Sum.elim (rigidTransMotion 0) (rigidRotMotion p) y = 0 := by ext i; exact Fin.elim0 i
    have hc0 := Fintype.linearIndependent_iff.mp hli c hsum (Sum.inr 0)
    simp [c] at hc0
  · let i₀ : Fin (2 * n) := ⟨0, by omega⟩
    rw [collinear_iff_of_mem (Set.mem_range_self i₀)] at hcol
    obtain ⟨v, hv⟩ := hcol
    classical
    let ω : Fin 3 → ℝ := if v = 0 then ![1, 0, 0] else fun a ↦ v a
    have hω_nz : ∃ a₀ : Fin 3, ω a₀ ≠ 0 := by
      by_cases hv0 : v = 0
      · exact ⟨0, by simp [ω, hv0]⟩
      · by_contra hall; push Not at hall; apply hv0; ext a; simpa [ω, hv0] using hall a
    obtain ⟨a₀, ha₀⟩ := hω_nz
    let b : Fin 3 → ℝ := fun c ↦ -∑ a : Fin 3, ω a * axisRotVec a (p i₀) c
    have hrot_eq : ∀ i : Fin (2 * n), ∀ c : Fin 3,
        ∑ a : Fin 3, ω a * axisRotVec a (p i) c =
          ∑ a : Fin 3, ω a * axisRotVec a (p i₀) c := by
      intro i c
      obtain ⟨t, ht⟩ := hv (p i) (Set.mem_range_self i)
      by_cases hv0 : v = 0
      · rw [hv0, smul_zero, zero_vadd] at ht; rw [ht]
      · rw [vadd_eq_add] at ht
        have htc : ∀ d : Fin 3, p i d = t * v d + p i₀ d := fun d ↦ by
          simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
            congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u d) ht
        fin_cases c <;>
          simp [ω, hv0, Fin.sum_univ_three, axisRotVec_def, htc 0, htc 1, htc 2] <;> ring
    have hsum : ∑ y : Fin 3 ⊕ Fin 3,
        Sum.elim b ω y • Sum.elim (rigidTransMotion n) (rigidRotMotion p) y = 0 := by
      ext i c
      change ((∑ y : Fin 3 ⊕ Fin 3,
        Sum.elim b ω y • Sum.elim (rigidTransMotion n) (rigidRotMotion p) y) i) c = 0
      rw [rigidMotionCombo_apply, hrot_eq i c]; dsimp only [b]; ring
    exact ha₀ (Fintype.linearIndependent_iff.mp hli (Sum.elim b ω) hsum (Sum.inr a₀))

/-- Exact collinearity criterion for the $(n + 6)$-element rod-and-rigid-body family: assuming all
$n$ rods have nonzero length ($p_{2r} \ne p_{2r+1}$), `rodAndRigidFamily p` is linearly independent
over $\mathbb{R}$ **if and only if** the rod endpoints are not all collinear. -/
theorem linearIndependent_rodAndRigidFamily_iff {n : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)}
    (hrod : ∀ r : Fin n, p (rodEnd0 r) ≠ p (rodEnd1 r)) :
    LinearIndependent ℝ (rodAndRigidFamily p) ↔ ¬ Collinear ℝ (Set.range p) := by
  constructor
  · intro hli hcol
    exact not_linearIndependent_rigidBodyMotions_of_collinear hcol
      (hli.comp Sum.inr Sum.inr_injective)
  · intro hp
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let uRod : Fin (2 * n) → EuclideanSpace ℝ (Fin 3) :=
      ∑ r : Fin n, c (Sum.inl r) • rodRieszVec p r
    let uRig : Fin (2 * n) → EuclideanSpace ℝ (Fin 3) :=
      ∑ y : Fin 3 ⊕ Fin 3, c (Sum.inr y) • Sum.elim (rigidTransMotion n) (rigidRotMotion p) y
    have hsplit : uRod + uRig = 0 := by rw [← hc, Fintype.sum_sum_type]; rfl
    have huRig_mem : uRig ∈ EuclideanGeometry.trivialFlexSubmodule p := by
      rw [trivialFlexSubmodule_eq_span_rigidMotions p]
      exact Submodule.sum_mem _ fun y _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
    have horth : configInner uRod uRig = 0 := by
      dsimp only [uRod]; rw [configInner_sum_left]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [configInner_smul_left,
        configInner_rodRieszVec_of_mem_trivialFlexSubmodule r huRig_mem, mul_zero]
    have huRod_self : configInner uRod uRod = 0 := by
      have h0 : configInner uRod (uRod + uRig) = 0 := by rw [hsplit, configInner_def]; simp
      rwa [configInner_add_right, horth, add_zero] at h0
    have huRod_zero : uRod = 0 := configInner_self_eq_zero.mp huRod_self
    have huRig_zero : uRig = 0 := by rwa [huRod_zero, zero_add] at hsplit
    have hrod_li := Fintype.linearIndependent_iff.mp (linearIndependent_rodRieszVec hrod)
      (fun r ↦ c (Sum.inl r)) huRod_zero
    have hrig_li := Fintype.linearIndependent_iff.mp
      (linearIndependent_rigidBodyMotions_and_gauge hp).1 (fun y ↦ c (Sum.inr y)) huRig_zero
    rintro (r | y)
    · exact hrod_li r
    · exact hrig_li y

/-- On any non-collinear configuration $p$ with non-degenerate rods ($p_{2r} \ne p_{2r+1}$), the
span of `rodAndRigidFamily p` has dimension $n + 6$. -/
theorem finrank_span_rodAndRigidFamily {n : ℕ} {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)}
    (hrod : ∀ r : Fin n, p (rodEnd0 r) ≠ p (rodEnd1 r)) (hp : ¬ Collinear ℝ (Set.range p)) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (rodAndRigidFamily p))) = n + 6 := by
  rw [finrank_span_eq_card ((linearIndependent_rodAndRigidFamily_iff hrod).mpr hp),
    card_rodAndRigidFamily_index]

/-! ### Simplex $\Delta_L$, normalized self-stress affine subspace, and face-zero omission -/

/-- Coordinate-sum linear functional $x \mapsto \sum_{k=0}^L x_k$ on $\mathbb{R}^{L+1}$. -/
noncomputable def coordSumLinearMap (L : ℕ) : EuclideanSpace ℝ (Fin (L + 1)) →ₗ[ℝ] ℝ where
  toFun x := ∑ k : Fin (L + 1), x k
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

/-- Definitional unfolding of `coordSumLinearMap`. -/
theorem coordSumLinearMap_def (L : ℕ) :
    (coordSumLinearMap L : EuclideanSpace ℝ (Fin (L + 1)) → ℝ) = fun x ↦ ∑ k, x k := rfl

/-- Evaluation of `coordSumLinearMap L` at `x`. -/
@[simp, grind =]
theorem coordSumLinearMap_apply (L : ℕ) (x : EuclideanSpace ℝ (Fin (L + 1))) :
    coordSumLinearMap L x = ∑ k : Fin (L + 1), x k := rfl

/-- Affine hyperplane $\{x \in \mathbb{R}^{L+1} \mid \sum_{k=0}^L x_k = 1\}$ containing the unit
$L$-simplex. -/
noncomputable def simplexHyperplane (L : ℕ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin (L + 1))) where
  carrier := {x | ∑ k : Fin (L + 1), x k = 1}
  smul_vsub_vadd_mem' := by
    intro c p₁ p₂ p₃ h₁ h₂ h₃
    change ∑ k : Fin (L + 1), (c • (p₁ - p₂) + p₃) k = 1
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mul_sub]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      h₁, h₂, h₃]
    ring

/-- Definitional unfolding of the carrier of `simplexHyperplane L`. -/
theorem coe_simplexHyperplane (L : ℕ) :
    (simplexHyperplane L : Set (EuclideanSpace ℝ (Fin (L + 1)))) =
      {x | ∑ k : Fin (L + 1), x k = 1} := rfl

/-- Membership characterization of `simplexHyperplane L`. -/
@[simp, grind =]
theorem mem_simplexHyperplane_iff {L : ℕ} {x : EuclideanSpace ℝ (Fin (L + 1))} :
    x ∈ simplexHyperplane L ↔ ∑ k : Fin (L + 1), x k = 1 := Iff.rfl

/-- `simplexHyperplane L` is nonempty. -/
theorem simplexHyperplane_nonempty (L : ℕ) :
    (simplexHyperplane L : Set (EuclideanSpace ℝ (Fin (L + 1)))).Nonempty :=
  ⟨EuclideanSpace.single 0 1, by simp [PiLp.single_apply]⟩

/-- The direction submodule of `simplexHyperplane L` is $\ker(\mathrm{coordSumLinearMap}\,L)$. -/
theorem direction_simplexHyperplane (L : ℕ) :
    (simplexHyperplane L).direction = LinearMap.ker (coordSumLinearMap L) := by
  have hp0 : EuclideanSpace.single (0 : Fin (L + 1)) (1 : ℝ) ∈ simplexHyperplane L := by
    rw [mem_simplexHyperplane_iff]; simp [PiLp.single_apply]
  ext v
  rw [← AffineSubspace.vadd_mem_iff_mem_direction v hp0, vadd_eq_add, mem_simplexHyperplane_iff,
    LinearMap.mem_ker, coordSumLinearMap_apply]
  simp only [PiLp.add_apply, Finset.sum_add_distrib]
  have hs0 : ∑ k : Fin (L + 1), (EuclideanSpace.single (0 : Fin (L + 1)) (1 : ℝ)) k = 1 := hp0
  rw [hs0]; constructor <;> intro h <;> linarith

/-- Membership characterization of `(simplexHyperplane L).direction`. -/
@[simp, grind =]
theorem mem_direction_simplexHyperplane_iff {L : ℕ} {v : EuclideanSpace ℝ (Fin (L + 1))} :
    v ∈ (simplexHyperplane L).direction ↔ ∑ k : Fin (L + 1), v k = 0 := by
  rw [direction_simplexHyperplane, LinearMap.mem_ker, coordSumLinearMap_apply]

/-- The direction of `simplexHyperplane L` has dimension $L$. -/
theorem finrank_direction_simplexHyperplane (L : ℕ) :
    Module.finrank ℝ (simplexHyperplane L).direction = L := by
  rw [direction_simplexHyperplane]
  have hrn := LinearMap.finrank_range_add_finrank_ker (coordSumLinearMap L)
  rw [finrank_euclideanSpace_fin] at hrn
  have hrange_top : LinearMap.range (coordSumLinearMap L) = ⊤ := by
    rw [eq_top_iff]; intro r _
    refine ⟨r • EuclideanSpace.single (0 : Fin (L + 1)) (1 : ℝ), ?_⟩
    rw [map_smul, coordSumLinearMap_apply]; simp [PiLp.single_apply]
  rw [hrange_top, finrank_top, Module.finrank_self] at hrn; omega

/-- Unit $L$-simplex $\Delta_L = \{x \in \mathbb{R}^{L+1} \mid (\forall k,\, 0 \le x_k) \land
\sum_{k=0}^L x_k = 1\}$. -/
def unitSimplex (L : ℕ) : Set (EuclideanSpace ℝ (Fin (L + 1))) :=
  {x | (∀ k : Fin (L + 1), 0 ≤ x k) ∧ ∑ k : Fin (L + 1), x k = 1}

/-- Definitional unfolding of `unitSimplex`. -/
theorem unitSimplex_def (L : ℕ) :
    unitSimplex L = {x | (∀ k : Fin (L + 1), 0 ≤ x k) ∧ ∑ k : Fin (L + 1), x k = 1} := rfl

/-- Membership characterization of `unitSimplex L`. -/
@[simp, grind =]
theorem mem_unitSimplex_iff {L : ℕ} {x : EuclideanSpace ℝ (Fin (L + 1))} :
    x ∈ unitSimplex L ↔ (∀ k : Fin (L + 1), 0 ≤ x k) ∧ ∑ k : Fin (L + 1), x k = 1 := Iff.rfl

/-- `unitSimplex L` is contained in `simplexHyperplane L`. -/
theorem unitSimplex_subset_simplexHyperplane (L : ℕ) :
    unitSimplex L ⊆ (simplexHyperplane L : Set (EuclideanSpace ℝ (Fin (L + 1)))) :=
  fun _ hx ↦ hx.2

/-- Every coordinate of $x \in \Delta_L$ satisfies $x_k \le 1$. -/
theorem apply_le_one_of_mem_unitSimplex {L : ℕ} {x : EuclideanSpace ℝ (Fin (L + 1))}
    (hx : x ∈ unitSimplex L) (k : Fin (L + 1)) : x k ≤ 1 := by
  rw [← hx.2]; exact Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ k)

/-- `unitSimplex L` is convex in $\mathbb{R}^{L+1}$. -/
theorem convex_unitSimplex (L : ℕ) : Convex ℝ (unitSimplex L) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (hx.1 k)) (mul_nonneg hb (hy.1 k)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

/-- `unitSimplex L` is compact in $\mathbb{R}^{L+1}$. -/
theorem isCompact_unitSimplex (L : ℕ) : IsCompact (unitSimplex L) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨?_, ?_⟩
  · have hcont_sum : Continuous (fun x : EuclideanSpace ℝ (Fin (L + 1)) ↦
        ∑ k : Fin (L + 1), x k) := by
      classical
      have hind : ∀ s : Finset (Fin (L + 1)),
          Continuous (fun x : EuclideanSpace ℝ (Fin (L + 1)) ↦ ∑ k ∈ s, x k) := fun s ↦
        Finset.induction_on s (by simpa using continuous_const) fun a t hat ih ↦ by
          simp_rw [Finset.sum_insert hat]
          exact Continuous.add (PiLp.continuous_apply 2 _ a) ih
      exact hind Finset.univ
    have heq : unitSimplex L =
        (⋂ k : Fin (L + 1), {x : EuclideanSpace ℝ (Fin (L + 1)) | 0 ≤ x k}) ∩
          {x : EuclideanSpace ℝ (Fin (L + 1)) | ∑ k : Fin (L + 1), x k = 1} := by
      ext x; simp [unitSimplex_def]
    rw [heq]
    exact IsClosed.inter
      (isClosed_iInter fun k ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ k))
      (isClosed_eq hcont_sum continuous_const)
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨L + 1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ ((L : ℝ) + 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ k : Fin (L + 1), ‖x k‖ ^ 2
          ≤ ∑ _k : Fin (L + 1), (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
            rw [Real.norm_eq_abs, sq_abs]
            nlinarith [hx.1 k, apply_le_one_of_mem_unitSimplex hx k]
        _ = (L : ℝ) + 1 := by simp
        _ ≤ ((L : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) L]
    by_contra hlt; push Not at hlt
    nlinarith [norm_nonneg x, Nat.cast_nonneg (α := ℝ) L]

/-- Normalized string self-stress affine subspace $\mathcal{H} \subseteq \mathbb{R}^{L+1}$ for a
candidate string list $T \colon \mathrm{Fin}(L + 1) \to \mathrm{Fin}(2n) \times \mathrm{Fin}(2n)$,
consisting of vectors $x$ with $\sum_{k=0}^L x_k = 1$ for which there exist rod coefficients
$\rho \colon \mathrm{Fin}\,n \to \mathbb{R}$ satisfying
$\sum_{k=0}^L x_k [C_{T_k}] = -\sum_{r=0}^{n-1} \rho_r [C_{2r,2r+1}]$. -/
noncomputable def selfStressAffineSubspace {n L : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (T : Fin (L + 1) → Fin (2 * n) × Fin (2 * n)) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin (L + 1))) where
  carrier := {x | ∑ k : Fin (L + 1), x k = 1 ∧
    ∃ ρ : Fin n → ℝ,
      ∑ k : Fin (L + 1), x k • edgeCovector p (T k).1 (T k).2 =
        -∑ r : Fin n, ρ r • edgeCovector p (rodEnd0 r) (rodEnd1 r)}
  smul_vsub_vadd_mem' := by
    intro c p₁ p₂ p₃ ⟨hs₁, ρ₁, hρ₁⟩ ⟨hs₂, ρ₂, hρ₂⟩ ⟨hs₃, ρ₃, hρ₃⟩
    refine ⟨?_, fun r ↦ c * (ρ₁ r - ρ₂ r) + ρ₃ r, ?_⟩
    · change ∑ k : Fin (L + 1), (c • (p₁ - p₂) + p₃) k = 1
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mul_sub]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hs₁, hs₂, hs₃]; ring
    · change ∑ k : Fin (L + 1), ((c • (p₁ - p₂) + p₃) k) • edgeCovector p (T k).1 (T k).2 =
        -∑ r : Fin n, (c * (ρ₁ r - ρ₂ r) + ρ₃ r) • edgeCovector p (rodEnd0 r) (rodEnd1 r)
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mul_sub,
        add_smul, sub_smul, mul_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.smul_sum, hρ₁, hρ₂, hρ₃, smul_neg]
      abel

/-- Definitional unfolding of the carrier of `selfStressAffineSubspace p T`. -/
theorem coe_selfStressAffineSubspace {n L : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (T : Fin (L + 1) → Fin (2 * n) × Fin (2 * n)) :
    (selfStressAffineSubspace p T : Set (EuclideanSpace ℝ (Fin (L + 1)))) =
      {x | ∑ k : Fin (L + 1), x k = 1 ∧ ∃ ρ : Fin n → ℝ,
        ∑ k : Fin (L + 1), x k • edgeCovector p (T k).1 (T k).2 =
          -∑ r : Fin n, ρ r • edgeCovector p (rodEnd0 r) (rodEnd1 r)} := rfl

/-- Membership characterization of `selfStressAffineSubspace p T`. -/
@[simp, grind =]
theorem mem_selfStressAffineSubspace_iff {n L : ℕ} {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)}
    {T : Fin (L + 1) → Fin (2 * n) × Fin (2 * n)} {x : EuclideanSpace ℝ (Fin (L + 1))} :
    x ∈ selfStressAffineSubspace p T ↔
      ∑ k : Fin (L + 1), x k = 1 ∧ ∃ ρ : Fin n → ℝ,
        ∑ k : Fin (L + 1), x k • edgeCovector p (T k).1 (T k).2 =
          -∑ r : Fin n, ρ r • edgeCovector p (rodEnd0 r) (rodEnd1 r) := Iff.rfl

/-- `selfStressAffineSubspace p T` is an affine subspace of `simplexHyperplane L`. -/
theorem selfStressAffineSubspace_le_simplexHyperplane {n L : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (T : Fin (L + 1) → Fin (2 * n) × Fin (2 * n)) :
    selfStressAffineSubspace p T ≤ simplexHyperplane L := fun _ hx ↦ hx.1

/-- Simplex normalization equivalence for nontrivial nonnegative string self-stresses:
a nonzero nonnegative string weight vector $a \colon \mathrm{Fin}(L + 1) \to \mathbb{R}$ balances
rod self-stress weights $\rho$ **if and only if** `selfStressAffineSubspace p T` intersects
`unitSimplex L`. -/
theorem exists_nonneg_selfStress_iff_nonempty_inter_unitSimplex {n L : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (T : Fin (L + 1) → Fin (2 * n) × Fin (2 * n)) :
    (∃ (ρ : Fin n → ℝ) (a : Fin (L + 1) → ℝ),
      (∀ k : Fin (L + 1), 0 ≤ a k) ∧ (∃ k : Fin (L + 1), 0 < a k) ∧
        ∑ r : Fin n, ρ r • edgeCovector p (rodEnd0 r) (rodEnd1 r) +
          ∑ k : Fin (L + 1), a k • edgeCovector p (T k).1 (T k).2 = 0) ↔
      ((selfStressAffineSubspace p T : Set (EuclideanSpace ℝ (Fin (L + 1)))) ∩
        unitSimplex L).Nonempty := by
  constructor
  · rintro ⟨ρ, a, ha_nonneg, ⟨k₀, hk₀⟩, hsum⟩
    let S : ℝ := ∑ k : Fin (L + 1), a k
    have hS_pos : 0 < S :=
      Finset.sum_pos' (fun k _ ↦ ha_nonneg k) ⟨k₀, Finset.mem_univ k₀, hk₀⟩
    let x : EuclideanSpace ℝ (Fin (L + 1)) := WithLp.toLp 2 fun k ↦ a k / S
    have hx_sum : ∑ k : Fin (L + 1), x k = 1 := by
      change ∑ k : Fin (L + 1), a k / S = 1; rw [← Finset.sum_div, div_self hS_pos.ne']
    refine ⟨x, ⟨hx_sum, fun r ↦ ρ r / S, ?_⟩, fun k ↦ div_nonneg (ha_nonneg k) hS_pos.le, hx_sum⟩
    have hscaled := congrArg (fun φ : Module.Dual ℝ _ ↦ S⁻¹ • φ)
      (eq_neg_of_add_eq_zero_right hsum)
    simpa only [x, div_eq_inv_mul, mul_smul, ← Finset.smul_sum, smul_neg] using hscaled
  · rintro ⟨x, ⟨_, ρ, hρ⟩, hx_nonneg, hx_sum⟩
    have hex_pos : ∃ k : Fin (L + 1), 0 < x k := by
      by_contra hnone; push Not at hnone
      linarith [Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) ↦ hnone k]
    refine ⟨ρ, fun k ↦ x k, hx_nonneg, hex_pos, ?_⟩
    rw [hρ, add_neg_cancel]

/-- Strictly positive string self-stress characterization: `HasPositiveStringSelfStress p T`
holds **if and only if** `selfStressAffineSubspace p T` contains a point in the strict interior of
`unitSimplex L` ($\forall k,\, 0 < x_k$). -/
theorem hasPositiveStringSelfStress_iff_exists_mem_selfStressAffineSubspace {n L : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (T : Fin (L + 1) → Fin (2 * n) × Fin (2 * n)) :
    HasPositiveStringSelfStress p T ↔
      ∃ x ∈ selfStressAffineSubspace p T, ∀ k : Fin (L + 1), 0 < x k := by
  rw [hasPositiveStringSelfStress_iff]
  constructor
  · rintro ⟨ρ, a, ha_pos, hsum⟩
    let S : ℝ := ∑ k : Fin (L + 1), a k
    have hS_pos : 0 < S := Finset.sum_pos (fun k _ ↦ ha_pos k) Finset.univ_nonempty
    let x : EuclideanSpace ℝ (Fin (L + 1)) := WithLp.toLp 2 fun k ↦ a k / S
    refine ⟨x, ⟨?_, fun r ↦ ρ r / S, ?_⟩, fun k ↦ div_pos (ha_pos k) hS_pos⟩
    · change ∑ k : Fin (L + 1), a k / S = 1; rw [← Finset.sum_div, div_self hS_pos.ne']
    · have hscaled := congrArg (fun φ : Module.Dual ℝ _ ↦ S⁻¹ • φ)
        (eq_neg_of_add_eq_zero_right hsum)
      simpa only [x, div_eq_inv_mul, mul_smul, ← Finset.smul_sum, smul_neg] using hscaled
  · rintro ⟨x, ⟨_, ρ, hρ⟩, hx_pos⟩
    refine ⟨ρ, fun k ↦ x k, hx_pos, ?_⟩; rw [hρ, add_neg_cancel]

/-- Face-zero omission lemma: if $x \in \mathcal{H}(T) \cap \Delta_{L+1}$ satisfies $x_\ell = 0$,
omitting coordinate $\ell$ via `ℓ.succAbove` yields a normalized nonnegative self-stress in
$\mathcal{H}(T \circ \ell.\mathrm{succAbove}) \cap \Delta_L$. -/
theorem faceOmit_mem_selfStressAffineSubspace_inter_unitSimplex {n L : ℕ}
    {p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3)}
    {T : Fin (L + 2) → Fin (2 * n) × Fin (2 * n)} {x : EuclideanSpace ℝ (Fin (L + 2))}
    (hx : x ∈ (selfStressAffineSubspace p T : Set (EuclideanSpace ℝ (Fin (L + 2)))) ∩
      unitSimplex (L + 1)) {ℓ : Fin (L + 2)} (hℓ : x ℓ = 0) :
    WithLp.toLp 2 (fun k : Fin (L + 1) ↦ x (ℓ.succAbove k)) ∈
      (selfStressAffineSubspace p (T ∘ ℓ.succAbove) : Set (EuclideanSpace ℝ (Fin (L + 1)))) ∩
        unitSimplex L := by
  rcases hx with ⟨⟨_, ρ, hρ⟩, hx_nonneg, hx_sum⟩
  have hsum_red : ∑ k : Fin (L + 1), x (ℓ.succAbove k) = 1 := by
    linarith [Fin.sum_univ_succAbove (fun i : Fin (L + 2) ↦ x i) ℓ]
  have hcov_red : ∑ k : Fin (L + 1),
      x (ℓ.succAbove k) • edgeCovector p (T (ℓ.succAbove k)).1 (T (ℓ.succAbove k)).2 =
        -∑ r : Fin n, ρ r • edgeCovector p (rodEnd0 r) (rodEnd1 r) := by
    have hsplit := Fin.sum_univ_succAbove
      (fun i : Fin (L + 2) ↦ x i • edgeCovector p (T i).1 (T i).2) ℓ
    rw [hℓ, zero_smul, zero_add] at hsplit; rw [← hsplit, hρ]
  exact ⟨⟨hsum_red, ρ, hcov_red⟩, fun k ↦ hx_nonneg (ℓ.succAbove k), hsum_red⟩

/-- Exact equivalence between intersecting the $\ell$-th coordinate face of $\Delta_{L+1}$ on
candidate list $T$ and intersecting $\Delta_L$ on $T \circ \ell.\mathrm{succAbove}$. -/
theorem nonempty_selfStress_inter_face_iff_succAbove {n L : ℕ}
    (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (T : Fin (L + 2) → Fin (2 * n) × Fin (2 * n)) (ℓ : Fin (L + 2)) :
    ((selfStressAffineSubspace p T : Set (EuclideanSpace ℝ (Fin (L + 2)))) ∩
      unitSimplex (L + 1) ∩ {x | x ℓ = 0}).Nonempty ↔
      ((selfStressAffineSubspace p (T ∘ ℓ.succAbove) : Set (EuclideanSpace ℝ (Fin (L + 1)))) ∩
        unitSimplex L).Nonempty := by
  constructor
  · rintro ⟨x, hx, hℓ⟩
    exact ⟨_, faceOmit_mem_selfStressAffineSubspace_inter_unitSimplex hx hℓ⟩
  · rintro ⟨y, ⟨_, ρ, hρ⟩, hy_nonneg, hy_sum⟩
    let x : EuclideanSpace ℝ (Fin (L + 2)) :=
      WithLp.toLp 2 (ℓ.insertNth (0 : ℝ) fun k : Fin (L + 1) ↦ y k)
    have hx_same : x ℓ = 0 := by simp [x]
    have hx_succ : ∀ k : Fin (L + 1), x (ℓ.succAbove k) = y k := fun k ↦ by simp [x]
    have hx_sum : ∑ i : Fin (L + 2), x i = 1 := by
      rw [Fin.sum_univ_succAbove (fun i : Fin (L + 2) ↦ x i) ℓ, hx_same, zero_add]
      simp_rw [hx_succ]; exact hy_sum
    have hx_nonneg : ∀ i : Fin (L + 2), 0 ≤ x i := fun i ↦ by
      by_cases hi : i = ℓ
      · rw [hi, hx_same]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi; rw [hx_succ]; exact hy_nonneg k
    have hx_cov : ∑ i : Fin (L + 2), x i • edgeCovector p (T i).1 (T i).2 =
        -∑ r : Fin n, ρ r • edgeCovector p (rodEnd0 r) (rodEnd1 r) := by
      rw [Fin.sum_univ_succAbove
        (fun i : Fin (L + 2) ↦ x i • edgeCovector p (T i).1 (T i).2) ℓ,
        hx_same, zero_smul, zero_add]
      simp_rw [hx_succ]; exact hρ
    exact ⟨x, ⟨⟨hx_sum, ρ, hx_cov⟩, hx_nonneg, hx_sum⟩, hx_same⟩

/-! ### Iterative centroid projection, ray-exit parameter, safe drop, and branching -/

/-- Centroid $q = (1/(L+1), \dots, 1/(L+1)) \in \mathbb{R}^{L+1}$ of `unitSimplex L`. -/
noncomputable def simplexCentroid (L : ℕ) : EuclideanSpace ℝ (Fin (L + 1)) :=
  WithLp.toLp 2 fun _ ↦ 1 / (L + 1 : ℝ)

/-- Definitional unfolding of `simplexCentroid`. -/
theorem simplexCentroid_def (L : ℕ) :
    simplexCentroid L = WithLp.toLp 2 fun _ ↦ 1 / (L + 1 : ℝ) := rfl

/-- Evaluation of `simplexCentroid L` at coordinate `k`. -/
@[simp, grind =]
theorem simplexCentroid_apply (L : ℕ) (k : Fin (L + 1)) :
    simplexCentroid L k = 1 / (L + 1 : ℝ) := rfl

/-- Every coordinate of `simplexCentroid L` is strictly positive. -/
theorem simplexCentroid_pos (L : ℕ) (k : Fin (L + 1)) :
    0 < simplexCentroid L k := by rw [simplexCentroid_apply]; positivity

/-- The coordinates of `simplexCentroid L` sum to $1$. -/
@[grind =]
theorem sum_simplexCentroid (L : ℕ) : ∑ k : Fin (L + 1), simplexCentroid L k = 1 := by
  simp only [simplexCentroid_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  have hne : (L : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]

/-- `simplexCentroid L` belongs to `unitSimplex L`. -/
theorem simplexCentroid_mem_unitSimplex (L : ℕ) : simplexCentroid L ∈ unitSimplex L :=
  ⟨fun k ↦ (simplexCentroid_pos L k).le, sum_simplexCentroid L⟩

/-- `simplexCentroid L` belongs to `simplexHyperplane L`. -/
theorem simplexCentroid_mem_simplexHyperplane (L : ℕ) : simplexCentroid L ∈ simplexHyperplane L :=
  sum_simplexCentroid L

/-- Orthogonality characterization of the nearest point to `simplexCentroid L` in an affine
subspace $H \subseteq \mathbb{R}^{L+1}$: for $\varepsilon \in H$, $\varepsilon$ minimizes
$\|q - u\|$ over $u \in H$ iff $\langle q - \varepsilon, u - \varepsilon \rangle = 0$ for all
$u \in H$. -/
theorem nearest_in_affineSubspace_iff_inner_eq_zero {L : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (L + 1)))}
    {ε : EuclideanSpace ℝ (Fin (L + 1))} (hε : ε ∈ H) :
    (∀ u ∈ H, ‖simplexCentroid L - ε‖ ≤ ‖simplexCentroid L - u‖) ↔
      ∀ u ∈ H, ⟪simplexCentroid L - ε, u - ε⟫_ℝ = 0 := by
  let q := simplexCentroid L
  constructor
  · intro hmin u hu
    by_cases hue : u = ε
    · rw [hue, sub_self, inner_zero_right]
    · have hnorm_pos : 0 < ‖u - ε‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hue)
      let c : ℝ := ⟪q - ε, u - ε⟫_ℝ
      let t : ℝ := c / ‖u - ε‖ ^ 2
      have hle : ‖q - ε‖ ≤ ‖q - (t • (u - ε) + ε)‖ :=
        hmin (t • (u - ε) + ε) (H.smul_vsub_vadd_mem t hu hε hε)
      have hsq_le : ‖q - ε‖ ^ 2 ≤ ‖q - (t • (u - ε) + ε)‖ ^ 2 := by
        nlinarith [norm_nonneg (q - ε), norm_nonneg (q - (t • (u - ε) + ε))]
      have hexp : ‖q - (t • (u - ε) + ε)‖ ^ 2 =
          ‖q - ε‖ ^ 2 - 2 * (t * c) + t ^ 2 * ‖u - ε‖ ^ 2 := by
        have hrew : q - (t • (u - ε) + ε) = (q - ε) - t • (u - ε) := by abel
        rw [hrew, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
      have hval : 2 * (t * c) - t ^ 2 * ‖u - ε‖ ^ 2 = c ^ 2 / ‖u - ε‖ ^ 2 := by
        dsimp only [t]; field_simp [hnorm_pos.ne']; ring
      have hc2_nonpos : c ^ 2 / ‖u - ε‖ ^ 2 ≤ 0 := by linarith
      have hc2_zero : c ^ 2 ≤ 0 := by
        have hmul := mul_nonpos_of_nonpos_of_nonneg hc2_nonpos hnorm_pos.le
        rwa [div_mul_cancel₀ _ hnorm_pos.ne'] at hmul
      exact sq_eq_zero_iff.mp (le_antisymm hc2_zero (sq_nonneg c))
  · intro horth u hu
    have hpyth : ‖q - u‖ ^ 2 = ‖q - ε‖ ^ 2 + ‖u - ε‖ ^ 2 := by
      have hrew : q - u = (q - ε) - (u - ε) := by abel
      rw [hrew, norm_sub_sq_real, horth u hu]; ring
    have hsq_le : ‖q - ε‖ ^ 2 ≤ ‖q - u‖ ^ 2 := by linarith [sq_nonneg ‖u - ε‖]
    by_contra hlt; push Not at hlt; nlinarith [norm_nonneg (q - u)]

/-- Strict norm inequality for the nearest point to `simplexCentroid L` in $H$: if
$\varepsilon \in H$ minimizes $\|q - u\|$ over $u \in H$, then $\|q - \varepsilon\| < \|q - u\|$
for every $u \in H$ with $u \ne \varepsilon$. -/
theorem norm_sub_lt_of_nearest_in_affineSubspace {L : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (L + 1)))}
    {ε : EuclideanSpace ℝ (Fin (L + 1))} (hε : ε ∈ H)
    (hmin : ∀ u ∈ H, ‖simplexCentroid L - ε‖ ≤ ‖simplexCentroid L - u‖)
    {u : EuclideanSpace ℝ (Fin (L + 1))} (hu : u ∈ H) (hne : u ≠ ε) :
    ‖simplexCentroid L - ε‖ < ‖simplexCentroid L - u‖ := by
  have horth := (nearest_in_affineSubspace_iff_inner_eq_zero hε).mp hmin u hu
  have hpyth : ‖simplexCentroid L - u‖ ^ 2 = ‖simplexCentroid L - ε‖ ^ 2 + ‖u - ε‖ ^ 2 := by
    have hrew : simplexCentroid L - u = (simplexCentroid L - ε) - (u - ε) := by abel
    rw [hrew, norm_sub_sq_real, horth]; ring
  have hpos : 0 < ‖u - ε‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  by_contra hnot_lt; push Not at hnot_lt
  nlinarith [norm_nonneg (simplexCentroid L - u), norm_nonneg (simplexCentroid L - ε)]

/-- Unique nearest point theorem: every nonempty affine subspace $H \subseteq \mathbb{R}^{L+1}$
admits a unique point $\varepsilon \in H$ minimizing $\|\mathrm{simplexCentroid}\,L - u\|$ over
$u \in H$, with strict inequality for $u \ne \varepsilon$ and exact orthogonality
$\langle q - \varepsilon, u - \varepsilon \rangle = 0$ for all $u \in H$. -/
theorem existsUnique_nearest_in_affineSubspace {L : ℕ}
    (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (L + 1))))
    (hH : (H : Set (EuclideanSpace ℝ (Fin (L + 1)))).Nonempty) :
    ∃! ε : EuclideanSpace ℝ (Fin (L + 1)),
      ε ∈ H ∧ (∀ u ∈ H, ‖simplexCentroid L - ε‖ ≤ ‖simplexCentroid L - u‖) ∧
        (∀ u ∈ H, u ≠ ε → ‖simplexCentroid L - ε‖ < ‖simplexCentroid L - u‖) ∧
        (∀ u ∈ H, ⟪simplexCentroid L - ε, u - ε⟫_ℝ = 0) := by
  obtain ⟨u₀, hu₀⟩ := hH
  rw [SetLike.mem_coe] at hu₀
  let proj : EuclideanSpace ℝ (Fin (L + 1)) :=
    H.direction.starProjection (simplexCentroid L - u₀)
  let ε : EuclideanSpace ℝ (Fin (L + 1)) := proj + u₀
  have hε_mem : ε ∈ H :=
    AffineSubspace.vadd_mem_of_mem_direction (H.direction.starProjection_apply_mem _) hu₀
  have horth : ∀ u ∈ H, ⟪simplexCentroid L - ε, u - ε⟫_ℝ = 0 := fun u hu ↦ by
    have hu_dir : u - ε ∈ H.direction := AffineSubspace.vsub_mem_direction hu hε_mem
    have hq_sub : simplexCentroid L - ε =
        (simplexCentroid L - u₀) - H.direction.starProjection (simplexCentroid L - u₀) := by
      dsimp only [ε, proj]; abel
    rw [hq_sub]
    exact H.direction.starProjection_inner_eq_zero (simplexCentroid L - u₀) (u - ε) hu_dir
  have hmin := (nearest_in_affineSubspace_iff_inner_eq_zero hε_mem).mpr horth
  have hstrict : ∀ u ∈ H, u ≠ ε → ‖simplexCentroid L - ε‖ < ‖simplexCentroid L - u‖ :=
    fun u hu hne ↦ norm_sub_lt_of_nearest_in_affineSubspace hε_mem hmin hu hne
  refine ⟨ε, ⟨hε_mem, hmin, hstrict, horth⟩, ?_⟩
  rintro ε' ⟨hε'_mem, hmin', -, -⟩
  by_contra hne
  linarith [hstrict ε' hε'_mem hne, hmin' ε hε_mem]

/-- Line $Q(t) = q + t(\varepsilon - q)$ passing through `simplexCentroid L` ($t = 0$) and
$\varepsilon$ ($t = 1$). -/
noncomputable def centroidRay (L : ℕ) (ε : EuclideanSpace ℝ (Fin (L + 1))) (t : ℝ) :
    EuclideanSpace ℝ (Fin (L + 1)) :=
  simplexCentroid L + t • (ε - simplexCentroid L)

/-- Definitional unfolding of `centroidRay`. -/
theorem centroidRay_def (L : ℕ) (ε : EuclideanSpace ℝ (Fin (L + 1))) (t : ℝ) :
    centroidRay L ε t = simplexCentroid L + t • (ε - simplexCentroid L) := rfl

/-- Coordinate evaluation of `centroidRay L ε t` at `k`. -/
@[simp, grind =]
theorem centroidRay_apply (L : ℕ) (ε : EuclideanSpace ℝ (Fin (L + 1))) (t : ℝ)
    (k : Fin (L + 1)) :
    centroidRay L ε t k = 1 / (L + 1 : ℝ) + t * (ε k - 1 / (L + 1 : ℝ)) := by
  simp [centroidRay_def]

/-- `centroidRay L ε 0 = simplexCentroid L`. -/
@[simp, grind =]
theorem centroidRay_zero (L : ℕ) (ε : EuclideanSpace ℝ (Fin (L + 1))) :
    centroidRay L ε 0 = simplexCentroid L := by simp [centroidRay_def]

/-- `centroidRay L ε 1 = ε`. -/
@[simp, grind =]
theorem centroidRay_one (L : ℕ) (ε : EuclideanSpace ℝ (Fin (L + 1))) :
    centroidRay L ε 1 = ε := by simp [centroidRay_def]

/-- Ray-hyperplane intersection parameter $t_\ell = \frac{m}{m - \varepsilon_\ell}$ where
$m = \frac{1}{L + 1}$. -/
noncomputable def rayExitParam (L : ℕ) (ε : EuclideanSpace ℝ (Fin (L + 1)))
    (ℓ : Fin (L + 1)) : ℝ :=
  (1 / (L + 1 : ℝ)) / (1 / (L + 1 : ℝ) - ε ℓ)

/-- Definitional unfolding of `rayExitParam`. -/
theorem rayExitParam_def (L : ℕ) (ε : EuclideanSpace ℝ (Fin (L + 1))) (ℓ : Fin (L + 1)) :
    rayExitParam L ε ℓ = (1 / (L + 1 : ℝ)) / (1 / (L + 1 : ℝ) - ε ℓ) := rfl

/-- Discrepancy check for the unshifted ray-multiple expression: whenever
$\sum_k \varepsilon_k = 1$, `rayExitParam L ε ℓ • (ε - simplexCentroid L)` has coordinate sum $0$
($\ne 1$), and `simplexCentroid L + simplexCentroid L + rayExitParam L ε ℓ • (ε -
simplexCentroid L)` has coordinate sum $2 \ne 1$. -/
theorem printedRayFormula_sum_eq_zero {L : ℕ} {ε : EuclideanSpace ℝ (Fin (L + 1))}
    (hε : ∑ k : Fin (L + 1), ε k = 1) (ℓ : Fin (L + 1)) :
    ∑ k : Fin (L + 1), (rayExitParam L ε ℓ • (ε - simplexCentroid L)) k = 0 ∧
      ∑ k : Fin (L + 1),
        (simplexCentroid L + simplexCentroid L +
          rayExitParam L ε ℓ • (ε - simplexCentroid L)) k = 2 := by
  have h0 : ∑ k : Fin (L + 1), (rayExitParam L ε ℓ • (ε - simplexCentroid L)) k = 0 := by
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hε, sum_simplexCentroid, sub_self, mul_zero]
  refine ⟨h0, ?_⟩
  simp only [PiLp.add_apply, Finset.sum_add_distrib, sum_simplexCentroid, h0]; norm_num

/-- Whenever $\varepsilon \in \mathrm{simplexHyperplane}\,L$, every point on `centroidRay L ε`
lies in `simplexHyperplane L`, and for $\varepsilon_\ell < \frac{1}{L+1}$ the ray point at
`rayExitParam L ε ℓ` meets the coordinate hyperplane $\lambda_\ell = 0$. -/
theorem centroidRay_rayExitParam_mem_and_apply_eq_zero {L : ℕ}
    {ε : EuclideanSpace ℝ (Fin (L + 1))} (hε : ε ∈ simplexHyperplane L)
    {ℓ : Fin (L + 1)} (hℓ : ε ℓ < 1 / (L + 1 : ℝ)) :
    centroidRay L ε (rayExitParam L ε ℓ) ∈ simplexHyperplane L ∧
      centroidRay L ε (rayExitParam L ε ℓ) ℓ = 0 := by
  refine ⟨?_, ?_⟩
  · rw [centroidRay_def, add_comm (simplexCentroid L)]
    exact (simplexHyperplane L).smul_vsub_vadd_mem (rayExitParam L ε ℓ) hε
      (simplexCentroid_mem_simplexHyperplane L) (simplexCentroid_mem_simplexHyperplane L)
  · rw [centroidRay_apply, rayExitParam_def]
    let m : ℝ := 1 / (L + 1 : ℝ)
    change m + m / (m - ε ℓ) * (ε ℓ - m) = 0
    have hdenom : m - ε ℓ ≠ 0 := by dsimp only [m]; linarith
    field_simp [hdenom]; ring

/-- Every vector $\varepsilon \in \mathrm{simplexHyperplane}\,L \setminus \Delta_L$ has at least
one strictly negative coordinate, which forces $1 \le L$. -/
theorem exists_neg_and_one_le_of_notMem_unitSimplex {L : ℕ}
    {ε : EuclideanSpace ℝ (Fin (L + 1))}
    (hε_hyp : ε ∈ simplexHyperplane L) (hε_not : ε ∉ unitSimplex L) :
    (∃ k : Fin (L + 1), ε k < 0) ∧ 1 ≤ L := by
  rw [mem_simplexHyperplane_iff] at hε_hyp
  have hex : ∃ k : Fin (L + 1), ε k < 0 := by
    by_contra hnonneg; push Not at hnonneg; exact hε_not ⟨hnonneg, hε_hyp⟩
  refine ⟨hex, ?_⟩
  rcases Nat.eq_zero_or_pos L with rfl | hpos
  · obtain ⟨k, hk⟩ := hex
    rw [Fin.eq_zero k] at hk
    have hsum1 : ε 0 = 1 := by simpa using hε_hyp
    linarith
  · exact hpos

/-- Every vector $\varepsilon \in \mathbb{R}^{L+1}$ attains its minimum coordinate at some index
`l_min : Fin (L + 1)`. -/
theorem exists_min_coord {L : ℕ} (ε : EuclideanSpace ℝ (Fin (L + 1))) :
    ∃ l_min : Fin (L + 1), ∀ k : Fin (L + 1), ε l_min ≤ ε k := by
  obtain ⟨l_min, -, hl_min⟩ :=
    Finset.exists_min_image Finset.univ (fun k : Fin (L + 1) ↦ ε k) Finset.univ_nonempty
  exact ⟨l_min, fun k ↦ hl_min k (Finset.mem_univ k)⟩

/-- Complete ray-exit geometry at any most-negative index `l_min` of
$\varepsilon \in \mathrm{simplexHyperplane}\,L \setminus \Delta_L$:
1. $\varepsilon_{\underline{\ell}} < 0$;
2. $0 < t_{\underline{\ell}} < 1$;
3. $t_{\underline{\ell}} \le t_k$ for every $k$ with $\varepsilon_k < 1/(L+1)$;
4. `centroidRay L ε (rayExitParam L ε l_min)` lies on the $\underline{\ell}$-face of $\Delta_L$;
5. for $t \ge 0$, `centroidRay L ε t ∈ unitSimplex L ↔ t ≤ rayExitParam L ε l_min`. -/
theorem rayExitParam_min_properties {L : ℕ}
    {ε : EuclideanSpace ℝ (Fin (L + 1))}
    (hε_hyp : ε ∈ simplexHyperplane L) (hε_not : ε ∉ unitSimplex L)
    {l_min : Fin (L + 1)} (hl_min : ∀ k : Fin (L + 1), ε l_min ≤ ε k) :
    ε l_min < 0 ∧
      (0 < rayExitParam L ε l_min ∧ rayExitParam L ε l_min < 1) ∧
      (∀ k : Fin (L + 1), ε k < 1 / (L + 1 : ℝ) →
        rayExitParam L ε l_min ≤ rayExitParam L ε k) ∧
      centroidRay L ε (rayExitParam L ε l_min) ∈ unitSimplex L ∧
      centroidRay L ε (rayExitParam L ε l_min) l_min = 0 ∧
      ∀ t : ℝ, 0 ≤ t →
        (centroidRay L ε t ∈ unitSimplex L ↔ t ≤ rayExitParam L ε l_min) := by
  obtain ⟨⟨k₀, hk₀⟩, -⟩ := exists_neg_and_one_le_of_notMem_unitSimplex hε_hyp hε_not
  have hneg : ε l_min < 0 := lt_of_le_of_lt (hl_min k₀) hk₀
  let m : ℝ := 1 / (L + 1 : ℝ)
  have hm_pos : 0 < m := by dsimp only [m]; positivity
  have hden_pos : 0 < m - ε l_min := by linarith
  have ht_pos : 0 < rayExitParam L ε l_min := by
    rw [rayExitParam_def]; exact div_pos hm_pos hden_pos
  have ht_lt_one : rayExitParam L ε l_min < 1 := by
    rw [rayExitParam_def, div_lt_one hden_pos]; linarith
  have ht_le : ∀ k : Fin (L + 1), ε k < m → rayExitParam L ε l_min ≤ rayExitParam L ε k := by
    intro k hk; rw [rayExitParam_def, rayExitParam_def]
    exact div_le_div_of_nonneg_left hm_pos.le (by linarith) (by linarith [hl_min k])
  obtain ⟨hray_hyp, hray_zero⟩ :=
    centroidRay_rayExitParam_mem_and_apply_eq_zero hε_hyp (lt_trans hneg hm_pos)
  have hray_coord : ∀ k : Fin (L + 1),
      centroidRay L ε (rayExitParam L ε l_min) k = m * (ε k - ε l_min) / (m - ε l_min) := by
    intro k; rw [centroidRay_apply, rayExitParam_def]
    change m + m / (m - ε l_min) * (ε k - m) = m * (ε k - ε l_min) / (m - ε l_min)
    field_simp [hden_pos.ne']; ring
  have hray_mem : centroidRay L ε (rayExitParam L ε l_min) ∈ unitSimplex L :=
    ⟨fun k ↦ by
      rw [hray_coord k]
      exact div_nonneg (mul_nonneg hm_pos.le (sub_nonneg.mpr (hl_min k))) hden_pos.le, hray_hyp⟩
  have ht_iff : ∀ t : ℝ, 0 ≤ t →
      (centroidRay L ε t ∈ unitSimplex L ↔ t ≤ rayExitParam L ε l_min) := by
    intro t ht0
    constructor
    · intro hmem
      have h0 : 0 ≤ m + t * (ε l_min - m) := by simpa [centroidRay_apply, m] using hmem.1 l_min
      rw [rayExitParam_def, le_div_iff₀ hden_pos]; linarith
    · intro htle
      refine ⟨fun k ↦ ?_, ?_⟩
      · rw [centroidRay_apply]
        change 0 ≤ m + t * (ε k - m)
        by_cases hkm : m ≤ ε k
        · linarith [mul_nonneg ht0 (sub_nonneg.mpr hkm)]
        · push Not at hkm
          have hge := mul_le_mul_of_nonpos_right htle (show ε k - m ≤ 0 by linarith)
          have hbase : 0 ≤ m + rayExitParam L ε l_min * (ε k - m) := hray_mem.1 k
          linarith
      · rw [← mem_simplexHyperplane_iff, centroidRay_def, add_comm (simplexCentroid L)]
        exact (simplexHyperplane L).smul_vsub_vadd_mem t hε_hyp
          (simplexCentroid_mem_simplexHyperplane L) (simplexCentroid_mem_simplexHyperplane L)
  exact ⟨hneg, ⟨ht_pos, ht_lt_one⟩, ht_le, hray_mem, hray_zero, ht_iff⟩

/-- Convex orthant-relaxation set $\Sigma = \{x \in \mathbb{R}^{L+1} \mid
\forall k \ne \underline{\ell},\, 0 \le x_k\}$ allowing negativity only at coordinate `l_min`. -/
def almostNonnegExcept (L : ℕ) (l_min : Fin (L + 1)) : Set (EuclideanSpace ℝ (Fin (L + 1))) :=
  {x | ∀ k : Fin (L + 1), k ≠ l_min → 0 ≤ x k}

/-- Definitional unfolding of `almostNonnegExcept`. -/
theorem almostNonnegExcept_def (L : ℕ) (l_min : Fin (L + 1)) :
    almostNonnegExcept L l_min = {x | ∀ k : Fin (L + 1), k ≠ l_min → 0 ≤ x k} := rfl

/-- Membership characterization of `almostNonnegExcept L l_min`. -/
@[simp, grind =]
theorem mem_almostNonnegExcept_iff {L : ℕ} {l_min : Fin (L + 1)}
    {x : EuclideanSpace ℝ (Fin (L + 1))} :
    x ∈ almostNonnegExcept L l_min ↔ ∀ k : Fin (L + 1), k ≠ l_min → 0 ≤ x k := Iff.rfl

/-- `almostNonnegExcept L l_min` is convex in $\mathbb{R}^{L+1}$. -/
theorem convex_almostNonnegExcept (L : ℕ) (l_min : Fin (L + 1)) :
    Convex ℝ (almostNonnegExcept L l_min) := fun _ hx _ hy _ _ ha hb _ k hk ↦
  add_nonneg (mul_nonneg ha (hx k hk)) (mul_nonneg hb (hy k hk))

/-- Single-negative safe drop theorem: if $H \le \mathrm{simplexHyperplane}\,L$ contains a point
$\varepsilon \in H$ whose **only** negative coordinate is `l_min`
($\varepsilon_{\underline{\ell}} < 0$ and $\varepsilon \in \Sigma$), then $H$ intersects
`unitSimplex L` **if and only if** $H$ intersects the face
$\{x \in \Delta_L \mid x_{\underline{\ell}} = 0\}$. -/
theorem nonempty_inter_unitSimplex_face_iff_of_mem_almostNonnegExcept {L : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (L + 1)))} (hH : H ≤ simplexHyperplane L)
    {ε : EuclideanSpace ℝ (Fin (L + 1))} (hε_mem : ε ∈ H) {l_min : Fin (L + 1)}
    (hε_neg : ε l_min < 0) (hε_almost : ε ∈ almostNonnegExcept L l_min) :
    ((H : Set (EuclideanSpace ℝ (Fin (L + 1)))) ∩ unitSimplex L).Nonempty ↔
      ((H : Set (EuclideanSpace ℝ (Fin (L + 1)))) ∩ unitSimplex L ∩
        {x | x l_min = 0}).Nonempty := by
  constructor
  · rintro ⟨x, hxH, hxS⟩
    have hε_sum : ∑ k : Fin (L + 1), ε k = 1 := hH hε_mem
    have hden_pos : 0 < x l_min - ε l_min := by linarith [hxS.1 l_min]
    let s : ℝ := (-ε l_min) / (x l_min - ε l_min)
    have hs_nonneg : 0 ≤ s := div_nonneg (by linarith) hden_pos.le
    have hs_le_one : s ≤ 1 := (div_le_one hden_pos).mpr (by linarith [hxS.1 l_min])
    let y : EuclideanSpace ℝ (Fin (L + 1)) := (1 - s) • ε + s • x
    have hyH : y ∈ (H : Set (EuclideanSpace ℝ (Fin (L + 1)))) :=
      H.convex hε_mem hxH (sub_nonneg.mpr hs_le_one) hs_nonneg (sub_add_cancel 1 s)
    have hy0 : y l_min = 0 := by
      simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s]
      field_simp [hden_pos.ne']; ring
    have hyS : y ∈ unitSimplex L := by
      refine ⟨fun k ↦ ?_, ?_⟩
      · by_cases hk : k = l_min
        · rw [hk, hy0]
        · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs_le_one) (hε_almost k hk))
            (mul_nonneg hs_nonneg (hxS.1 k))
      · simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hε_sum, hxS.2, mul_one, sub_add_cancel]
    exact ⟨y, ⟨hyH, hyS⟩, hy0⟩
  · rintro ⟨y, hy, -⟩; exact ⟨y, hy⟩

/-- Multi-negative branching completeness theorem: if $H \le \mathrm{simplexHyperplane}\,L$
contains $\varepsilon \in H \setminus \Delta_L$, then $H$ intersects `unitSimplex L` **if and only
if** there exists a strictly negative coordinate $\varepsilon_\ell < 0$ of $\varepsilon$ such that
$H$ intersects the face $\{x \in \Delta_L \mid x_\ell = 0\}$. -/
theorem nonempty_inter_unitSimplex_iff_exists_neg_face {L : ℕ}
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (L + 1)))} (hH : H ≤ simplexHyperplane L)
    {ε : EuclideanSpace ℝ (Fin (L + 1))} (hε_mem : ε ∈ H) (hε_not : ε ∉ unitSimplex L) :
    ((H : Set (EuclideanSpace ℝ (Fin (L + 1)))) ∩ unitSimplex L).Nonempty ↔
      ∃ ℓ : Fin (L + 1), ε ℓ < 0 ∧
        ((H : Set (EuclideanSpace ℝ (Fin (L + 1)))) ∩ unitSimplex L ∩
          {x | x ℓ = 0}).Nonempty := by
  constructor
  · rintro ⟨x, hxH, hxS⟩
    have hε_hyp : ε ∈ simplexHyperplane L := hH hε_mem
    obtain ⟨⟨k₀, hk₀⟩, -⟩ := exists_neg_and_one_le_of_notMem_unitSimplex hε_hyp hε_not
    let negSet : Finset (Fin (L + 1)) := Finset.univ.filter fun k : Fin (L + 1) ↦ ε k < 0
    have hneg_ne : negSet.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩⟩
    let ratio : Fin (L + 1) → ℝ := fun k ↦ x k / (x k - ε k)
    obtain ⟨ℓ, hℓ_mem, hℓ_min⟩ := Finset.exists_min_image negSet ratio hneg_ne
    have hεℓ : ε ℓ < 0 := (Finset.mem_filter.mp hℓ_mem).2
    have hden_ℓ : 0 < x ℓ - ε ℓ := by linarith [hxS.1 ℓ]
    let s : ℝ := ratio ℓ
    have hs_nonneg : 0 ≤ s := div_nonneg (hxS.1 ℓ) hden_ℓ.le
    have hs_lt_one : s < 1 := (div_lt_one hden_ℓ).mpr (by linarith)
    let y : EuclideanSpace ℝ (Fin (L + 1)) := (1 - s) • x + s • ε
    have hyH : y ∈ (H : Set (EuclideanSpace ℝ (Fin (L + 1)))) :=
      H.convex hxH hε_mem (sub_nonneg.mpr hs_lt_one.le) hs_nonneg (sub_add_cancel 1 s)
    have hy0 : y ℓ = 0 := by
      simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s, ratio]
      field_simp [hden_ℓ.ne']; ring
    have hyS : y ∈ unitSimplex L := by
      refine ⟨fun k ↦ ?_, ?_⟩
      · simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases hεk : ε k < 0
        · have hs_le : s ≤ x k / (x k - ε k) :=
            hℓ_min k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hεk⟩)
          have hmul := (le_div_iff₀ (show 0 < x k - ε k by linarith [hxS.1 k])).mp hs_le
          linarith
        · push Not at hεk
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs_lt_one.le) (hxS.1 k))
            (mul_nonneg hs_nonneg hεk)
      · have hε_sum : ∑ k : Fin (L + 1), ε k = 1 := hε_hyp
        simp only [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hxS.2, hε_sum, mul_one, sub_add_cancel]
    exact ⟨ℓ, hεℓ, y, ⟨hyH, hyS⟩, hy0⟩
  · rintro ⟨ℓ, -, y, hy, -⟩; exact ⟨y, hy⟩

/-- Specialization of single-negative safe drop to `selfStressAffineSubspace p T` on $L + 2$
candidate strings: if $\varepsilon \in \mathcal{H}(T)$ has `l_min` as its unique negative
coordinate, dropping `l_min` via `T ∘ l_min.succAbove` preserves existence of a nontrivial
nonnegative self-stress. -/
theorem selfStress_safeDrop_iff {n L : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (T : Fin (L + 2) → Fin (2 * n) × Fin (2 * n)) {ε : EuclideanSpace ℝ (Fin (L + 2))}
    (hε_mem : ε ∈ selfStressAffineSubspace p T) {l_min : Fin (L + 2)} (hε_neg : ε l_min < 0)
    (hε_almost : ε ∈ almostNonnegExcept (L + 1) l_min) :
    ((selfStressAffineSubspace p T : Set (EuclideanSpace ℝ (Fin (L + 2)))) ∩
      unitSimplex (L + 1)).Nonempty ↔
      ((selfStressAffineSubspace p (T ∘ l_min.succAbove) :
        Set (EuclideanSpace ℝ (Fin (L + 1)))) ∩ unitSimplex L).Nonempty :=
  (nonempty_inter_unitSimplex_face_iff_of_mem_almostNonnegExcept
    (selfStressAffineSubspace_le_simplexHyperplane p T) hε_mem hε_neg hε_almost).trans
    (nonempty_selfStress_inter_face_iff_succAbove p T l_min)

/-- Specialization of multi-negative branching completeness to `selfStressAffineSubspace p T` on
$L + 2$ candidate strings: if $\varepsilon \in \mathcal{H}(T) \setminus \Delta_{L+1}$, then a
nontrivial nonnegative self-stress exists on $T$ **if and only if** omitting some string $\ell$
with $\varepsilon_\ell < 0$ yields a nontrivial nonnegative self-stress on `T ∘ ℓ.succAbove`. -/
theorem selfStress_branching_iff {n L : ℕ} (p : Fin (2 * n) → EuclideanSpace ℝ (Fin 3))
    (T : Fin (L + 2) → Fin (2 * n) × Fin (2 * n)) {ε : EuclideanSpace ℝ (Fin (L + 2))}
    (hε_mem : ε ∈ selfStressAffineSubspace p T) (hε_not : ε ∉ unitSimplex (L + 1)) :
    ((selfStressAffineSubspace p T : Set (EuclideanSpace ℝ (Fin (L + 2)))) ∩
      unitSimplex (L + 1)).Nonempty ↔
      ∃ ℓ : Fin (L + 2), ε ℓ < 0 ∧
        ((selfStressAffineSubspace p (T ∘ ℓ.succAbove) :
          Set (EuclideanSpace ℝ (Fin (L + 1)))) ∩ unitSimplex L).Nonempty := by
  rw [nonempty_inter_unitSimplex_iff_exists_neg_face
    (selfStressAffineSubspace_le_simplexHyperplane p T) hε_mem hε_not]
  exact exists_congr fun ℓ ↦ and_congr_right fun _ ↦
    nonempty_selfStress_inter_face_iff_succAbove p T ℓ

/-! ### Intended-domain verification on the 3D 3-rod, 10-string tensegrity ($L = 9$) -/

/-- Every rod of `threeRodTenStringConfig` has distinct endpoints in $\mathbb{R}^3$. -/
theorem threeRodTenStringConfig_rod_endpoints_ne (r : Fin 3) :
    threeRodTenStringConfig (rodEnd0 r) ≠ threeRodTenStringConfig (rodEnd1 r) := by
  obtain ⟨ρ, a, ha_pos, hself⟩ := hasPositiveStringSelfStress_iff.mp
    (isLinearizationStable_iff.mp isLinearizationStable_threeRodTenString).2
  obtain ⟨-, hmod, -⟩ := threeRodTenString_rod_selfStress_neg ha_pos hself
  have hprod_pos := hmod r
  have hm_nonneg := edgeModulus_nonneg threeRodTenStringConfig (rodEnd0 r) (rodEnd1 r)
  have hm_ne : edgeModulus threeRodTenStringConfig (rodEnd0 r) (rodEnd1 r) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos
  exact edgeModulus_pos_iff.mp (lt_of_le_of_ne hm_nonneg hm_ne.symm)

/-- Intended-domain verification on the 3D 3-rod, 10-string tensegrity (`n = 3`, `L = 9`,
`L + 1 = 10 = 5 * (3 - 1)`):
1. `#(candidateStringSym2 3) = 12` distinct-rod candidate string pairs;
2. `rodAndRigidFamily threeRodTenStringConfig` is linearly independent and spans a $9$-dimensional
   subspace of the $18$-dimensional configuration space;
3. `selfStressAffineSubspace threeRodTenStringConfig threeRodTenStringPairs` is a singleton
   whose unique element $\varepsilon^*$ lies in the strict interior of `unitSimplex 9` and is the
   unique nearest point to `simplexCentroid 9`;
4. adjoining the 11th distinct-rod candidate pair `(0, 5)` (`L + 2 = 11`) gives an 11-string
   candidate list whose `(0 : Fin 11)` face-omission recovers `threeRodTenStringPairs` with
   nonempty `unitSimplex 9` intersection. -/
theorem threeRodTenString_formFinding_nonvacuous :
    (candidateStringSym2 3).card = 12 ∧
      LinearIndependent ℝ (rodAndRigidFamily (n := 3) threeRodTenStringConfig) ∧
      Module.finrank ℝ (Submodule.span ℝ
        (Set.range (rodAndRigidFamily (n := 3) threeRodTenStringConfig))) = 9 ∧
      (∃! ε : EuclideanSpace ℝ (Fin 10),
        ε ∈ selfStressAffineSubspace (n := 3) (L := 9)
            threeRodTenStringConfig threeRodTenStringPairs ∧
          (∀ k : Fin 10, 0 < ε k) ∧ ε ∈ unitSimplex 9 ∧
          ∀ u ∈ selfStressAffineSubspace (n := 3) (L := 9)
              threeRodTenStringConfig threeRodTenStringPairs,
            ‖simplexCentroid 9 - ε‖ ≤ ‖simplexCentroid 9 - u‖) ∧
      ((selfStressAffineSubspace (n := 3) (L := 10) threeRodTenStringConfig
          (Fin.cons ((0 : Fin 6), (5 : Fin 6)) threeRodTenStringPairs) :
            Set (EuclideanSpace ℝ (Fin 11))) ∩
        unitSimplex 10 ∩ {x | x 0 = 0}).Nonempty := by
  have hstab := isLinearizationStable_iff.mp isLinearizationStable_threeRodTenString
  have hli := (linearIndependent_rodAndRigidFamily_iff (n := 3)
    threeRodTenStringConfig_rod_endpoints_ne).mpr not_collinear_threeRodTenStringConfig
  have hdim := finrank_span_rodAndRigidFamily (n := 3)
    threeRodTenStringConfig_rod_endpoints_ne not_collinear_threeRodTenStringConfig
  obtain ⟨ε₀, hε₀_mem, hε₀_pos⟩ :=
    (hasPositiveStringSelfStress_iff_exists_mem_selfStressAffineSubspace
      (n := 3) (L := 9) threeRodTenStringConfig threeRodTenStringPairs).mp hstab.2
  have hε₀_simp : ε₀ ∈ unitSimplex 9 :=
    ⟨fun k ↦ (hε₀_pos k).le, (mem_selfStressAffineSubspace_iff.mp hε₀_mem).1⟩
  have hsub_singleton : ∀ u ∈ selfStressAffineSubspace (n := 3) (L := 9)
      threeRodTenStringConfig threeRodTenStringPairs, u = ε₀ := by
    intro u hu
    obtain ⟨hsum_ε₀, ρ₀, hρ₀⟩ := mem_selfStressAffineSubspace_iff.mp hε₀_mem
    obtain ⟨hsum_u, ρu, hρu⟩ := mem_selfStressAffineSubspace_iff.mp hu
    have h1 : ∑ r : Fin 3, ρ₀ r •
          edgeCovector (n := 3) threeRodTenStringConfig (rodEnd0 r) (rodEnd1 r) +
        ∑ k : Fin 10, ε₀ k • edgeCovector (n := 3) threeRodTenStringConfig
          (threeRodTenStringPairs k).1 (threeRodTenStringPairs k).2 = 0 := by
      rw [hρ₀, add_neg_cancel]
    have h2 : ∑ r : Fin 3, ρu r •
          edgeCovector (n := 3) threeRodTenStringConfig (rodEnd0 r) (rodEnd1 r) +
        ∑ k : Fin 10, u k • edgeCovector (n := 3) threeRodTenStringConfig
          (threeRodTenStringPairs k).1 (threeRodTenStringPairs k).2 = 0 := by
      rw [hρu, add_neg_cancel]
    have hne : ρ₀ ≠ 0 ∨ (fun k : Fin 10 ↦ ε₀ k) ≠ 0 :=
      Or.inr fun h0 ↦ (hε₀_pos 0).ne' (congrFun h0 0)
    obtain ⟨t, -, hut⟩ := selfStress_unique_up_to_scalar (n := 3) (σ := 10)
      not_collinear_threeRodTenStringConfig hstab.1 rfl hne h1 h2
    have ht1 : t = 1 := by
      have hsum_eq : ∑ k : Fin 10, u k = t * ∑ k : Fin 10, ε₀ k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by simpa using congrFun hut k
      rw [hsum_u, hsum_ε₀, mul_one] at hsum_eq
      exact hsum_eq.symm
    ext k; simpa [ht1] using congrFun hut k
  refine ⟨by rw [card_candidateStringSym2], hli, hdim, ?_, ?_⟩
  · refine ⟨ε₀, ⟨hε₀_mem, hε₀_pos, hε₀_simp, fun u hu ↦ by rw [hsub_singleton u hu]⟩, ?_⟩
    rintro u ⟨hu_mem, -, -, -⟩; exact hsub_singleton u hu_mem
  · rw [nonempty_selfStress_inter_face_iff_succAbove (n := 3) (L := 9)]
    have hcons : Fin.cons ((0 : Fin 6), (5 : Fin 6)) threeRodTenStringPairs ∘
        (0 : Fin 11).succAbove = threeRodTenStringPairs := by ext k <;> simp [Fin.succAbove_zero]
    rw [hcons]; exact ⟨ε₀, hε₀_mem, hε₀_simp⟩

end Papers.arxiv_2101_09616
