module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keller Blackwell, Mary Wootters, "A Note on
   the Permuted Puzzles Toy Conjecture", arXiv:2108.07885 (v2),
   https://arxiv.org/abs/2108.07885. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Permuted Puzzles Ensembles, Rank Distinguisher, and Kernel Subspace

Core definitions and algebraic/probabilistic API for the formalization of Keller Blackwell and
Mary Wootters, "A Note on the Permuted Puzzles Toy Conjecture" (`arXiv:2108.07885v2`), proved
under standard Lean axioms.

## Main declarations

- `Decision`, `Decision.isCase1`: two-valued output type of the rank distinguisher and its Boolean
  encoding.
- `permutedGraphSet`, `permutedSubgraphSet`, `puzzleToBool`: permuted full and restricted function
  graphs in `F × F`, together with the equivalence encoding an `m`-tuple of subsets of `F × F` as
  a Boolean string `(Fin m × (F × F)) → Bool`.
- `coeffToPoly`, `uniformDegreeLEPMF`, `uniformPolyTuplePMF`, `uniformFuncTuplePMF`,
  `uniformSubsetPMF`, `uniformSubsetTuplePMF`, `uniformFintype_fin_pi_eq_prodPMF`: uniform
  samplers for bounded-degree polynomials, arbitrary functions, and fixed-size evaluation subsets,
  together with product-distribution factorizations via `ProbabilityTheory.prodPMF`.
- `case1Dist`, `case2Dist`, `newCase1Dist`, `newCase2Dist`: permuted-graph ensembles for the
  original and replacement permuted puzzles conjectures.
- `indicatorMatrix`, `rankThreshold`, `card_le_card_sq`, `two_le_card`, `distinguisher`,
  `distinguisherBool`, `graphMatrix`: puzzle indicator matrix, rank threshold `|F|^2 - |F| + 1`,
  finite-field cardinality bounds, rank-based distinguisher, unpermuted graph matrix, and
  column-permutation rank invariance.
- `zeroSumRowSubspace`, `finrank_zeroSumRowSubspace`: the `(q - 1)`-dimensional subspace of
  vectors on `F × F` constant along second coordinates whose row values sum to zero.

## Source correspondence

- `note.tex` (`arXiv:2108.07885v2`):
  - Section 2 (``, lines 29--63): permuted puzzle ensembles, indicator matrix `M`,
    rank threshold `q^2 - q + 1`, rank distinguisher, unpermuted graph matrix `A`, column
    permutation invariance, and `(q - 1)`-dimensional row-constant subspace `K`.
  - Section 3 (lines 103--112): resampled `100 λ`-subset permuted puzzle ensembles.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_07885

open scoped BigOperators ENNReal

/-! ### Distinguisher output type -/

/-- Two-case output label returned by a permuted-puzzles distinguisher. -/
inductive Decision : Type
  /-- Output indicating the polynomial-graph ensemble. -/
  | case1
  /-- Output indicating the random-function-graph ensemble. -/
  | case2
  deriving DecidableEq

/-- Finite enumeration of the two `Decision` constructors. -/
instance instFintypeDecision : Fintype Decision where
  elems := {.case1, .case2}
  complete := by rintro (_ | _) <;> simp

/-- Inhabited structure on `Decision` defaulting to `Decision.case1`. -/
instance instInhabitedDecision : Inhabited Decision := ⟨.case1⟩

/-- Boolean indicator of `Decision.case1`, mapping `.case1` to `true` and `.case2` to `false`. -/
def Decision.isCase1 : Decision → Bool
  | .case1 => true
  | .case2 => false

/-- Evaluating `Decision.isCase1` on `Decision.case1` yields `true`. -/
@[simp] theorem Decision.isCase1_case1 : Decision.case1.isCase1 = true := by rfl

/-- Evaluating `Decision.isCase1` on `Decision.case2` yields `false`. -/
@[simp] theorem Decision.isCase1_case2 : Decision.case2.isCase1 = false := by rfl

/-- `Decision.isCase1` equals `true` if and only if the decision is `Decision.case1`. -/
@[simp] theorem Decision.isCase1_eq_true_iff (d : Decision) :
    d.isCase1 = true ↔ d = .case1 := by cases d <;> simp

/-- `Decision.isCase1` equals `false` if and only if the decision is `Decision.case2`. -/
@[simp] theorem Decision.isCase1_eq_false_iff (d : Decision) :
    d.isCase1 = false ↔ d = .case2 := by cases d <;> simp

/-- Cardinality of `Decision` is `2`. -/
@[simp] theorem Decision.card : Fintype.card Decision = 2 := by rfl

/-! ### Permuted function graphs and Boolean encoding -/

/-- Image `{ π(x, f(x)) : x ∈ F }` of the full graph of `f : F → F` under `π : Perm (F × F)`. -/
def permutedGraphSet {F : Type*} (π : Equiv.Perm (F × F)) (f : F → F) : Set (F × F) :=
  (fun x : F ↦ π (x, f x)) '' Set.univ

/-- Definitional unfolding of `permutedGraphSet`. -/
theorem permutedGraphSet_def {F : Type*} (π : Equiv.Perm (F × F)) (f : F → F) :
    permutedGraphSet π f = (fun x : F ↦ π (x, f x)) '' Set.univ := by rfl

/-- Existential characterization of membership in `permutedGraphSet π f`. -/
theorem mem_permutedGraphSet_iff_exists {F : Type*} (π : Equiv.Perm (F × F)) (f : F → F)
    (p : F × F) : p ∈ permutedGraphSet π f ↔ ∃ x : F, π (x, f x) = p := by
  simp [permutedGraphSet_def]

/-- Pointwise characterization of membership in `permutedGraphSet π f` via `π.symm`. -/
@[simp] theorem mem_permutedGraphSet {F : Type*} (π : Equiv.Perm (F × F)) (f : F → F)
    (p : F × F) : p ∈ permutedGraphSet π f ↔ f (π.symm p).1 = (π.symm p).2 := by
  rw [mem_permutedGraphSet_iff_exists]
  refine ⟨fun ⟨x, hx⟩ ↦ by subst hx; simp, fun h ↦ ⟨(π.symm p).1, ?_⟩⟩
  rw [h, Prod.mk.eta, π.apply_symm_apply]

/-- Image `{ π(x, f(x)) : x ∈ Ω }` of the graph of `f` restricted to `Ω : Finset F`. -/
def permutedSubgraphSet {F : Type*} (π : Equiv.Perm (F × F)) (Ω : Finset F) (f : F → F) :
    Set (F × F) :=
  (fun x : F ↦ π (x, f x)) '' (Ω : Set F)

/-- Definitional unfolding of `permutedSubgraphSet`. -/
theorem permutedSubgraphSet_def {F : Type*} (π : Equiv.Perm (F × F)) (Ω : Finset F)
    (f : F → F) : permutedSubgraphSet π Ω f = (fun x : F ↦ π (x, f x)) '' (Ω : Set F) := by rfl

/-- Existential characterization of membership in `permutedSubgraphSet π Ω f`. -/
theorem mem_permutedSubgraphSet_iff_exists {F : Type*} (π : Equiv.Perm (F × F)) (Ω : Finset F)
    (f : F → F) (p : F × F) : p ∈ permutedSubgraphSet π Ω f ↔ ∃ x ∈ Ω, π (x, f x) = p := by
  simp [permutedSubgraphSet_def]

/-- Pointwise characterization of membership in `permutedSubgraphSet π Ω f` via `π.symm`. -/
@[simp] theorem mem_permutedSubgraphSet {F : Type*} (π : Equiv.Perm (F × F)) (Ω : Finset F)
    (f : F → F) (p : F × F) :
    p ∈ permutedSubgraphSet π Ω f ↔ (π.symm p).1 ∈ Ω ∧ f (π.symm p).1 = (π.symm p).2 := by
  rw [mem_permutedSubgraphSet_iff_exists]
  refine ⟨fun ⟨x, hx, hp⟩ ↦ by subst hp; simpa using hx, fun ⟨hx, hf⟩ ↦ ⟨(π.symm p).1, hx, ?_⟩⟩
  rw [hf, Prod.mk.eta, π.apply_symm_apply]

/-- Restricting `permutedSubgraphSet` to `Finset.univ` recovers `permutedGraphSet`. -/
@[simp] theorem permutedSubgraphSet_univ {F : Type*} [Fintype F] (π : Equiv.Perm (F × F))
    (f : F → F) : permutedSubgraphSet π Finset.univ f = permutedGraphSet π f := by
  simp [permutedSubgraphSet_def, permutedGraphSet_def]

/-- Equivalence between `m`-tuples of subsets of `F × F` and Boolean indicator tables on
`Fin m × (F × F)`. -/
noncomputable def puzzleToBool {F : Type*} {m : ℕ} :
    (Fin m → Set (F × F)) ≃ ((Fin m × (F × F)) → Bool) where
  toFun U ip := by classical exact decide (ip.2 ∈ U ip.1)
  invFun b i := { p : F × F | b (i, p) = true }
  left_inv U := by classical ext i p; simp
  right_inv b := by classical ext ⟨i, p⟩; simp

/-- Entry `ip` of `puzzleToBool U` is `true` iff `ip.2 ∈ U ip.1`. -/
@[simp] theorem puzzleToBool_apply_eq_true {F : Type*} {m : ℕ} (U : Fin m → Set (F × F))
    (ip : Fin m × (F × F)) : puzzleToBool U ip = true ↔ ip.2 ∈ U ip.1 := by
  classical simp [puzzleToBool]

/-- Entry `ip` of `puzzleToBool U` is `false` iff `ip.2 ∉ U ip.1`. -/
@[simp] theorem puzzleToBool_apply_eq_false {F : Type*} {m : ℕ} (U : Fin m → Set (F × F))
    (ip : Fin m × (F × F)) : puzzleToBool U ip = false ↔ ip.2 ∉ U ip.1 := by
  classical simp [puzzleToBool]

/-- Definitional unfolding of `puzzleToBool.symm`. -/
theorem puzzleToBool_symm_def {F : Type*} {m : ℕ} (b : (Fin m × (F × F)) → Bool) (i : Fin m) :
    puzzleToBool.symm b i = { p : F × F | b (i, p) = true } := by rfl

/-- Membership in the `i`-th subset decoded by `puzzleToBool.symm b`. -/
@[simp] theorem mem_puzzleToBool_symm {F : Type*} {m : ℕ} (b : (Fin m × (F × F)) → Bool)
    (i : Fin m) (p : F × F) : p ∈ puzzleToBool.symm b i ↔ b (i, p) = true := by rfl

/-! ### Uniform polynomial, function, and subset samplers -/

/-- Uniform distribution on `Fin m → α` factors as the `m`-fold product `prodPMF` of
`PMF.uniformFintype α`. -/
theorem uniformFintype_fin_pi_eq_prodPMF {α : Type*} [Fintype α] [Nonempty α] (m : ℕ) :
    PMF.uniformFintype (Fin m → α) =
      ProbabilityTheory.prodPMF (fun _ : Fin m ↦ PMF.uniformFintype α) := by
  ext x
  rw [PMF.uniformFintype_apply, ProbabilityTheory.prodPMF_apply]
  simp [Fintype.card_fin, ENNReal.inv_pow]

/-- Canonical bijection from `(d + 1)`-tuples of coefficients in `F` to polynomials of degree at
most `d` in `Polynomial F`, coerced to `Polynomial F`. -/
noncomputable def coeffToPoly (F : Type*) [Semiring F] (d : ℕ) (c : Fin (d + 1) → F) :
    Polynomial F :=
  ((Polynomial.degreeLTEquiv F (d + 1)).symm c : Polynomial F)

/-- Definitional unfolding of `coeffToPoly`. -/
theorem coeffToPoly_def (F : Type*) [Semiring F] (d : ℕ) (c : Fin (d + 1) → F) :
    coeffToPoly F d c = ((Polynomial.degreeLTEquiv F (d + 1)).symm c : Polynomial F) := by rfl

/-- `coeffToPoly F d` is injective on coefficient tuples `Fin (d + 1) → F`. -/
theorem coeffToPoly_injective (F : Type*) [Semiring F] (d : ℕ) :
    Function.Injective (coeffToPoly F d) :=
  Subtype.val_injective.comp (Polynomial.degreeLTEquiv F (d + 1)).symm.injective

/-- Every polynomial constructed by `coeffToPoly F d` has degree at most `d`. -/
@[simp] theorem coeffToPoly_mem_degreeLE (F : Type*) [Semiring F] (d : ℕ)
    (c : Fin (d + 1) → F) : coeffToPoly F d c ∈ Polynomial.degreeLE F d := by
  rw [← Polynomial.degreeLT_succ_eq_degreeLE]
  exact ((Polynomial.degreeLTEquiv F (d + 1)).symm c).2

/-- The range of `coeffToPoly F d` is `Polynomial.degreeLE F d`. -/
@[simp] theorem range_coeffToPoly (F : Type*) [Semiring F] (d : ℕ) :
    Set.range (coeffToPoly F d) = (Polynomial.degreeLE F d : Set (Polynomial F)) := by
  ext p
  rw [Set.mem_range, SetLike.mem_coe, ← Polynomial.degreeLT_succ_eq_degreeLE]
  refine ⟨fun ⟨c, hc⟩ ↦ hc ▸ ((Polynomial.degreeLTEquiv F (d + 1)).symm c).2, fun hp ↦ ?_⟩
  exact ⟨Polynomial.degreeLTEquiv F (d + 1) ⟨p, hp⟩,
    congrArg Subtype.val ((Polynomial.degreeLTEquiv F (d + 1)).symm_apply_apply ⟨p, hp⟩)⟩

/-- Uniform probability mass function on polynomials in `Polynomial F` of degree at most `d`. -/
noncomputable def uniformDegreeLEPMF (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    PMF (Polynomial F) :=
  (PMF.uniformFintype (Fin (d + 1) → F)).map (coeffToPoly F d)

/-- Definitional unfolding of `uniformDegreeLEPMF`. -/
theorem uniformDegreeLEPMF_def (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    uniformDegreeLEPMF F d = (PMF.uniformFintype (Fin (d + 1) → F)).map (coeffToPoly F d) := by
  rfl

/-- The support of `uniformDegreeLEPMF F d` is the set of polynomials of degree at most `d`. -/
@[simp] theorem support_uniformDegreeLEPMF (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    (uniformDegreeLEPMF F d).support = (Polynomial.degreeLE F d : Set (Polynomial F)) := by
  rw [uniformDegreeLEPMF_def, PMF.support_map, PMF.support_uniformFintype, Set.image_univ,
    range_coeffToPoly]

/-- Every polynomial of degree at most `d` has probability `(|F| ^ (d + 1))⁻¹` under
`uniformDegreeLEPMF F d`. -/
theorem uniformDegreeLEPMF_apply_of_mem {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {p : Polynomial F} (hp : p ∈ Polynomial.degreeLE F d) :
    uniformDegreeLEPMF F d p = ((Fintype.card F : ℝ≥0∞) ^ (d + 1))⁻¹ := by
  have hr : p ∈ Set.range (coeffToPoly F d) := by rw [range_coeffToPoly]; exact hp
  rcases hr with ⟨c, rfl⟩
  rw [uniformDegreeLEPMF_def, PMF.map_apply, tsum_eq_single c]
  · simp [Fintype.card_fin]
  · intro c' hc'
    split_ifs with h
    · exact absurd (coeffToPoly_injective F d h.symm) hc'
    · rfl

/-- Polynomials of degree strictly greater than `d` have probability `0` under
`uniformDegreeLEPMF F d`. -/
theorem uniformDegreeLEPMF_apply_of_notMem {F : Type*} [Field F] [Fintype F] {d : ℕ}
    {p : Polynomial F} (hp : p ∉ Polynomial.degreeLE F d) : uniformDegreeLEPMF F d p = 0 := by
  rw [PMF.apply_eq_zero_iff, support_uniformDegreeLEPMF, SetLike.mem_coe]
  exact hp

/-- Uniform probability mass function on `m`-tuples of polynomials in `Polynomial F` of degree at
most `d`. -/
noncomputable def uniformPolyTuplePMF (F : Type*) [Field F] [Fintype F] (d m : ℕ) :
    PMF (Fin m → Polynomial F) :=
  (PMF.uniformFintype (Fin m → Fin (d + 1) → F)).map (fun c i ↦ coeffToPoly F d (c i))

/-- Definitional unfolding of `uniformPolyTuplePMF`. -/
theorem uniformPolyTuplePMF_def (F : Type*) [Field F] [Fintype F] (d m : ℕ) :
    uniformPolyTuplePMF F d m =
      (PMF.uniformFintype (Fin m → Fin (d + 1) → F)).map
        (fun c i ↦ coeffToPoly F d (c i)) := by rfl

/-- The support of `uniformPolyTuplePMF F d m` consists of tuples whose coordinates all lie in
`Polynomial.degreeLE F d`. -/
@[simp] theorem support_uniformPolyTuplePMF (F : Type*) [Field F] [Fintype F] (d m : ℕ) :
    (uniformPolyTuplePMF F d m).support =
      { p : Fin m → Polynomial F | ∀ i, p i ∈ Polynomial.degreeLE F d } := by
  ext p
  rw [uniformPolyTuplePMF_def, PMF.mem_support_map_iff]
  simp only [PMF.support_uniformFintype, Set.mem_univ, true_and, Set.mem_ofPred_eq]
  refine ⟨fun ⟨c, hc⟩ i ↦ hc ▸ coeffToPoly_mem_degreeLE F d (c i), fun hp ↦ ?_⟩
  choose c hc using fun i ↦ show p i ∈ Set.range (coeffToPoly F d) by
    rw [range_coeffToPoly]; exact hp i
  exact ⟨c, funext hc⟩

/-- Membership characterization for the support of `uniformPolyTuplePMF F d m`. -/
theorem mem_support_uniformPolyTuplePMF {F : Type*} [Field F] [Fintype F] {d m : ℕ}
    {p : Fin m → Polynomial F} :
    p ∈ (uniformPolyTuplePMF F d m).support ↔ ∀ i, p i ∈ Polynomial.degreeLE F d := by
  rw [support_uniformPolyTuplePMF, Set.mem_ofPred_eq]

/-- Product-distribution factorization of `uniformPolyTuplePMF F d m` over independent uniform
coefficient tuples. -/
theorem uniformPolyTuplePMF_eq_prodPMF (F : Type*) [Field F] [Fintype F] (d m : ℕ) :
    uniformPolyTuplePMF F d m =
      (ProbabilityTheory.prodPMF
        (fun _ : Fin m ↦ PMF.uniformFintype (Fin (d + 1) → F))).map
        (fun c i ↦ coeffToPoly F d (c i)) := by
  rw [uniformPolyTuplePMF_def, uniformFintype_fin_pi_eq_prodPMF]

/-- Uniform probability mass function on `m`-tuples of arbitrary functions `F → F`. -/
noncomputable def uniformFuncTuplePMF (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    PMF (Fin m → F → F) := by
  classical exact PMF.uniformFintype (Fin m → F → F)

/-- Definitional unfolding of `uniformFuncTuplePMF`. -/
theorem uniformFuncTuplePMF_def (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    uniformFuncTuplePMF F m =
      @PMF.uniformFintype (Fin m → F → F)
        (@Pi.instFintype (Fin m) (fun _ ↦ F → F) _ _ fun _ ↦
          @Pi.instFintype F (fun _ ↦ F) (Classical.decEq F) _ _) _ := by
  classical rfl

/-- Pointwise mass of `uniformFuncTuplePMF F m` at any function tuple `q : Fin m → F → F`. -/
@[simp] theorem uniformFuncTuplePMF_apply (F : Type*) [Field F] [Fintype F] (m : ℕ)
    (q : Fin m → F → F) :
    uniformFuncTuplePMF F m q = (((Fintype.card F : ℝ≥0∞) ^ Fintype.card F) ^ m)⁻¹ := by
  classical
  rw [uniformFuncTuplePMF_def, PMF.uniformFintype_apply]
  simp [Fintype.card_fin]

/-- The support of `uniformFuncTuplePMF F m` is `Set.univ`. -/
@[simp] theorem support_uniformFuncTuplePMF (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    (uniformFuncTuplePMF F m).support = Set.univ := by
  ext q; simp [PMF.mem_support_iff, ENNReal.natCast_ne_top]

/-- `uniformFuncTuplePMF F m` factors as the `m`-fold independent product of
`PMF.uniformFintype (F → F)`. -/
theorem uniformFuncTuplePMF_eq_prodPMF (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    uniformFuncTuplePMF F m =
      @ProbabilityTheory.prodPMF (Fin m) (fun _ ↦ F → F) _
        (fun _ ↦ @Pi.instFintype F (fun _ ↦ F) (Classical.decEq F) _ _)
        (fun _ : Fin m ↦
          @PMF.uniformFintype (F → F)
            (@Pi.instFintype F (fun _ ↦ F) (Classical.decEq F) _ _) _) := by
  classical rw [uniformFuncTuplePMF_def, uniformFintype_fin_pi_eq_prodPMF]

/-- Uniform probability mass function on `k`-element subsets of `F` when `k ≤ |F|`. -/
noncomputable def uniformSubsetPMF (F : Type*) [Fintype F] (k : ℕ) (hk : k ≤ Fintype.card F) :
    PMF (Finset F) :=
  have hne : Nonempty ↥(Finset.powersetCard k (Finset.univ : Finset F)) :=
    (Finset.powersetCard_nonempty.mpr (by simpa using hk)).to_subtype
  (@PMF.uniformFintype ↥(Finset.powersetCard k (Finset.univ : Finset F)) _ hne).map Subtype.val

/-- Definitional unfolding of `uniformSubsetPMF`. -/
theorem uniformSubsetPMF_def (F : Type*) [Fintype F] (k : ℕ) (hk : k ≤ Fintype.card F) :
    uniformSubsetPMF F k hk =
      (@PMF.uniformFintype ↥(Finset.powersetCard k (Finset.univ : Finset F)) _
        (Finset.powersetCard_nonempty.mpr (by simpa using hk)).to_subtype).map Subtype.val := by
  rfl

/-- The support of `uniformSubsetPMF F k hk` consists of all `k`-element subsets of `F`. -/
@[simp] theorem support_uniformSubsetPMF (F : Type*) [Fintype F] (k : ℕ)
    (hk : k ≤ Fintype.card F) :
    (uniformSubsetPMF F k hk).support = { s : Finset F | s.card = k } := by
  ext s
  rw [uniformSubsetPMF_def, PMF.mem_support_map_iff]
  simp only [PMF.support_uniformFintype, Set.mem_univ, true_and, Set.mem_ofPred_eq, Subtype.exists]
  exact ⟨fun ⟨t, ht, hts⟩ ↦ hts ▸ (Finset.mem_powersetCard.mp ht).2,
    fun hs ↦ ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩, rfl⟩⟩

/-- Every `k`-element subset of `F` has probability `(Nat.choose |F| k)⁻¹` under
`uniformSubsetPMF F k hk`. -/
theorem uniformSubsetPMF_apply_of_card_eq {F : Type*} [Fintype F] {k : ℕ}
    {hk : k ≤ Fintype.card F} {s : Finset F} (hs : s.card = k) :
    uniformSubsetPMF F k hk s = (Nat.choose (Fintype.card F) k : ℝ≥0∞)⁻¹ := by
  let S := Finset.powersetCard k (Finset.univ : Finset F)
  have : Nonempty ↥S := (Finset.powersetCard_nonempty.mpr (by simpa using hk)).to_subtype
  let s' : ↥S := ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩⟩
  rw [uniformSubsetPMF_def, PMF.map_apply, tsum_eq_single s']
  · split_ifs with h
    · simp [S]
    · exact absurd rfl h
  · intro t ht
    split_ifs with h
    · exact absurd (Subtype.ext h.symm) ht
    · rfl

/-- Subsets of `F` of cardinality different from `k` have probability `0` under
`uniformSubsetPMF F k hk`. -/
theorem uniformSubsetPMF_apply_of_card_ne {F : Type*} [Fintype F] {k : ℕ}
    {hk : k ≤ Fintype.card F} {s : Finset F} (hs : s.card ≠ k) :
    uniformSubsetPMF F k hk s = 0 := by
  rw [PMF.apply_eq_zero_iff, support_uniformSubsetPMF, Set.mem_ofPred_eq]; exact hs

/-- Uniform probability mass function on `m`-tuples of `k`-element subsets of `F` when
`k ≤ |F|`. -/
noncomputable def uniformSubsetTuplePMF (F : Type*) [Fintype F] (m k : ℕ)
    (hk : k ≤ Fintype.card F) : PMF (Fin m → Finset F) :=
  have hne : Nonempty ↥(Finset.powersetCard k (Finset.univ : Finset F)) :=
    (Finset.powersetCard_nonempty.mpr (by simpa using hk)).to_subtype
  (@PMF.uniformFintype (Fin m → ↥(Finset.powersetCard k (Finset.univ : Finset F))) _
    (@Pi.instNonempty _ _ fun _ ↦ hne)).map (fun Ω i ↦ (Ω i).1)

/-- Definitional unfolding of `uniformSubsetTuplePMF`. -/
theorem uniformSubsetTuplePMF_def (F : Type*) [Fintype F] (m k : ℕ)
    (hk : k ≤ Fintype.card F) :
    uniformSubsetTuplePMF F m k hk =
      (@PMF.uniformFintype (Fin m → ↥(Finset.powersetCard k (Finset.univ : Finset F))) _
        (@Pi.instNonempty _ _ fun _ ↦
          (Finset.powersetCard_nonempty.mpr (by simpa using hk)).to_subtype)).map
        (fun Ω i ↦ (Ω i).1) := by rfl

/-- The support of `uniformSubsetTuplePMF F m k hk` consists of subset tuples whose coordinates
all have cardinality `k`. -/
@[simp] theorem support_uniformSubsetTuplePMF (F : Type*) [Fintype F] (m k : ℕ)
    (hk : k ≤ Fintype.card F) :
    (uniformSubsetTuplePMF F m k hk).support =
      { Ω : Fin m → Finset F | ∀ i, (Ω i).card = k } := by
  ext Ω
  rw [uniformSubsetTuplePMF_def, PMF.mem_support_map_iff]
  simp only [PMF.support_uniformFintype, Set.mem_univ, true_and, Set.mem_ofPred_eq]
  exact ⟨fun ⟨Ω', hΩ'⟩ i ↦ hΩ' ▸ (Finset.mem_powersetCard.mp (Ω' i).2).2,
    fun hΩ ↦ ⟨fun i ↦ ⟨Ω i, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hΩ i⟩⟩, rfl⟩⟩

/-- Membership characterization for the support of `uniformSubsetTuplePMF F m k hk`. -/
theorem mem_support_uniformSubsetTuplePMF {F : Type*} [Fintype F] {m k : ℕ}
    {hk : k ≤ Fintype.card F} {Ω : Fin m → Finset F} :
    Ω ∈ (uniformSubsetTuplePMF F m k hk).support ↔ ∀ i, (Ω i).card = k := by
  rw [support_uniformSubsetTuplePMF, Set.mem_ofPred_eq]

/-- `uniformSubsetTuplePMF F m k hk` factors as the `m`-fold independent product of
`uniformSubsetPMF F k hk`. -/
theorem uniformSubsetTuplePMF_eq_prodPMF (F : Type*) [Fintype F] (m k : ℕ)
    (hk : k ≤ Fintype.card F) :
    uniformSubsetTuplePMF F m k hk =
      ProbabilityTheory.prodPMF (fun _ : Fin m ↦ uniformSubsetPMF F k hk) := by
  let S := Finset.powersetCard k (Finset.univ : Finset F)
  have : Nonempty ↥S := (Finset.powersetCard_nonempty.mpr (by simpa using hk)).to_subtype
  ext Ω
  rw [ProbabilityTheory.prodPMF_apply]
  by_cases hΩ : ∀ i, (Ω i).card = k
  · let Ω' : Fin m → ↥S := fun i ↦
      ⟨Ω i, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hΩ i⟩⟩
    have hΩ_eq : (fun i ↦ (Ω' i).1) = Ω := rfl
    have hLHS : uniformSubsetTuplePMF F m k hk Ω =
        ((Nat.choose (Fintype.card F) k : ℝ≥0∞)⁻¹) ^ m := by
      rw [uniformSubsetTuplePMF_def, PMF.map_apply, tsum_eq_single Ω']
      · split_ifs with h
        · simp [Fintype.card_fin, ENNReal.inv_pow]
        · exact absurd hΩ_eq.symm h
      · intro Ψ hΨ
        split_ifs with h
        · exact absurd (funext fun i ↦ Subtype.ext (congrFun h.symm i)) hΨ
        · rfl
    have hprod : (∏ i : Fin m, uniformSubsetPMF F k hk (Ω i)) =
        ((Nat.choose (Fintype.card F) k : ℝ≥0∞)⁻¹) ^ m := by
      rw [Finset.prod_congr rfl fun i _ ↦ uniformSubsetPMF_apply_of_card_eq (hΩ i)]; simp
    rw [hLHS, hprod]
  · push Not at hΩ
    obtain ⟨i₀, hi₀⟩ := hΩ
    have hLHS : uniformSubsetTuplePMF F m k hk Ω = 0 := by
      rw [PMF.apply_eq_zero_iff, mem_support_uniformSubsetTuplePMF]; exact fun hall ↦ hi₀ (hall i₀)
    rw [hLHS, Finset.prod_eq_zero (Finset.mem_univ i₀) (uniformSubsetPMF_apply_of_card_ne hi₀)]

/-! ### Permuted puzzle ensembles -/

/-- Original polynomial permuted-graph ensemble: draw `m` independent polynomials `p_i` of degree
at most `d` and a single uniform permutation `π` of `F × F`, and output the full permuted graphs
`{ π(x, p_i(x)) : x ∈ F }`. -/
noncomputable def case1Dist (F : Type*) [Field F] [Fintype F] (d m : ℕ) :
    PMF (Fin m → Set (F × F)) :=
  (uniformPolyTuplePMF F d m).bind fun p ↦
    (@PMF.uniformFintype (Equiv.Perm (F × F))
      (@fintypePerm (F × F) (Classical.decEq (F × F)) _) _).map fun π i ↦
        permutedGraphSet π (fun x ↦ (p i).eval x)

/-- Definitional unfolding of `case1Dist`. -/
theorem case1Dist_def (F : Type*) [Field F] [Fintype F] (d m : ℕ) :
    case1Dist F d m =
      (uniformPolyTuplePMF F d m).bind fun p ↦
        (@PMF.uniformFintype (Equiv.Perm (F × F))
          (@fintypePerm (F × F) (Classical.decEq (F × F)) _) _).map fun π i ↦
            permutedGraphSet π (fun x ↦ (p i).eval x) := by rfl

/-- Support of `case1Dist F d m`. -/
@[simp] theorem support_case1Dist (F : Type*) [Field F] [Fintype F] (d m : ℕ) :
    (case1Dist F d m).support =
      { U : Fin m → Set (F × F) |
        ∃ (p : Fin m → Polynomial F) (π : Equiv.Perm (F × F)),
          (∀ i, p i ∈ Polynomial.degreeLE F d) ∧
            U = fun i ↦ permutedGraphSet π (fun x ↦ (p i).eval x) } := by
  ext U; rw [case1Dist_def]
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, support_uniformPolyTuplePMF,
    PMF.support_uniformFintype, Set.mem_ofPred_eq, Set.mem_univ, true_and]
  exact ⟨fun ⟨p, hp, π, hU⟩ ↦ ⟨p, π, hp, hU.symm⟩, fun ⟨p, π, hp, hU⟩ ↦ ⟨p, hp, π, hU.symm⟩⟩

/-- Membership characterization for the support of `case1Dist F d m`. -/
theorem mem_support_case1Dist {F : Type*} [Field F] [Fintype F] {d m : ℕ}
    {U : Fin m → Set (F × F)} :
    U ∈ (case1Dist F d m).support ↔
      ∃ (p : Fin m → Polynomial F) (π : Equiv.Perm (F × F)),
        (∀ i, p i ∈ Polynomial.degreeLE F d) ∧
          U = fun i ↦ permutedGraphSet π (fun x ↦ (p i).eval x) := by
  rw [support_case1Dist, Set.mem_ofPred_eq]

/-- Original random-function permuted-graph ensemble: draw `m` independent functions `q_i : F → F`
and a single uniform permutation `π` of `F × F`, and output `{ π(x, q_i(x)) : x ∈ F }`. -/
noncomputable def case2Dist (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    PMF (Fin m → Set (F × F)) :=
  (uniformFuncTuplePMF F m).bind fun q ↦
    (@PMF.uniformFintype (Equiv.Perm (F × F))
      (@fintypePerm (F × F) (Classical.decEq (F × F)) _) _).map fun π i ↦ permutedGraphSet π (q i)

/-- Definitional unfolding of `case2Dist`. -/
theorem case2Dist_def (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    case2Dist F m =
      (uniformFuncTuplePMF F m).bind fun q ↦
        (@PMF.uniformFintype (Equiv.Perm (F × F))
          (@fintypePerm (F × F) (Classical.decEq (F × F)) _) _).map fun π i ↦
            permutedGraphSet π (q i) := by rfl

/-- Support of `case2Dist F m`. -/
@[simp] theorem support_case2Dist (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    (case2Dist F m).support =
      { U : Fin m → Set (F × F) |
        ∃ (q : Fin m → F → F) (π : Equiv.Perm (F × F)),
          U = fun i ↦ permutedGraphSet π (q i) } := by
  ext U; rw [case2Dist_def]
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, support_uniformFuncTuplePMF,
    PMF.support_uniformFintype, Set.mem_univ, true_and, Set.mem_ofPred_eq]
  exact ⟨fun ⟨q, π, hU⟩ ↦ ⟨q, π, hU.symm⟩, fun ⟨q, π, hU⟩ ↦ ⟨q, π, hU.symm⟩⟩

/-- Membership characterization for the support of `case2Dist F m`. -/
theorem mem_support_case2Dist {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {U : Fin m → Set (F × F)} :
    U ∈ (case2Dist F m).support ↔
      ∃ (q : Fin m → F → F) (π : Equiv.Perm (F × F)), U = fun i ↦ permutedGraphSet π (q i) := by
  rw [support_case2Dist, Set.mem_ofPred_eq]

/-- Replacement polynomial permuted-subgraph ensemble with independent uniform `k`-subsets
`Ω_i ⊆ F`. -/
noncomputable def newCase1Dist (F : Type*) [Field F] [Fintype F] (d m k : ℕ)
    (hk : k ≤ Fintype.card F) : PMF (Fin m → Set (F × F)) :=
  (uniformPolyTuplePMF F d m).bind fun p ↦
    (@PMF.uniformFintype (Equiv.Perm (F × F))
      (@fintypePerm (F × F) (Classical.decEq (F × F)) _) _).bind fun π ↦
        (uniformSubsetTuplePMF F m k hk).map fun Ω i ↦
          permutedSubgraphSet π (Ω i) (fun x ↦ (p i).eval x)

/-- Definitional unfolding of `newCase1Dist`. -/
theorem newCase1Dist_def (F : Type*) [Field F] [Fintype F] (d m k : ℕ)
    (hk : k ≤ Fintype.card F) :
    newCase1Dist F d m k hk =
      (uniformPolyTuplePMF F d m).bind fun p ↦
        (@PMF.uniformFintype (Equiv.Perm (F × F))
          (@fintypePerm (F × F) (Classical.decEq (F × F)) _) _).bind fun π ↦
            (uniformSubsetTuplePMF F m k hk).map fun Ω i ↦
              permutedSubgraphSet π (Ω i) (fun x ↦ (p i).eval x) := by rfl

/-- Support of `newCase1Dist F d m k hk`. -/
@[simp] theorem support_newCase1Dist (F : Type*) [Field F] [Fintype F] (d m k : ℕ)
    (hk : k ≤ Fintype.card F) :
    (newCase1Dist F d m k hk).support =
      { U : Fin m → Set (F × F) |
        ∃ (p : Fin m → Polynomial F) (π : Equiv.Perm (F × F)) (Ω : Fin m → Finset F),
          (∀ i, p i ∈ Polynomial.degreeLE F d) ∧ (∀ i, (Ω i).card = k) ∧
            U = fun i ↦ permutedSubgraphSet π (Ω i) (fun x ↦ (p i).eval x) } := by
  ext U; rw [newCase1Dist_def]
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, support_uniformPolyTuplePMF,
    PMF.support_uniformFintype, support_uniformSubsetTuplePMF, Set.mem_ofPred_eq, Set.mem_univ,
    true_and]
  exact ⟨fun ⟨p, hp, π, Ω, hΩ, hU⟩ ↦ ⟨p, π, Ω, hp, hΩ, hU.symm⟩,
    fun ⟨p, π, Ω, hp, hΩ, hU⟩ ↦ ⟨p, hp, π, Ω, hΩ, hU.symm⟩⟩

/-- Membership characterization for the support of `newCase1Dist F d m k hk`. -/
theorem mem_support_newCase1Dist {F : Type*} [Field F] [Fintype F] {d m k : ℕ}
    {hk : k ≤ Fintype.card F} {U : Fin m → Set (F × F)} :
    U ∈ (newCase1Dist F d m k hk).support ↔
      ∃ (p : Fin m → Polynomial F) (π : Equiv.Perm (F × F)) (Ω : Fin m → Finset F),
        (∀ i, p i ∈ Polynomial.degreeLE F d) ∧ (∀ i, (Ω i).card = k) ∧
          U = fun i ↦ permutedSubgraphSet π (Ω i) (fun x ↦ (p i).eval x) := by
  rw [support_newCase1Dist, Set.mem_ofPred_eq]

/-- Replacement random-function permuted-subgraph ensemble with independent uniform `k`-subsets
`Ω_i ⊆ F`. -/
noncomputable def newCase2Dist (F : Type*) [Field F] [Fintype F] (m k : ℕ)
    (hk : k ≤ Fintype.card F) : PMF (Fin m → Set (F × F)) :=
  (uniformFuncTuplePMF F m).bind fun q ↦
    (@PMF.uniformFintype (Equiv.Perm (F × F))
      (@fintypePerm (F × F) (Classical.decEq (F × F)) _) _).bind fun π ↦
        (uniformSubsetTuplePMF F m k hk).map fun Ω i ↦ permutedSubgraphSet π (Ω i) (q i)

/-- Definitional unfolding of `newCase2Dist`. -/
theorem newCase2Dist_def (F : Type*) [Field F] [Fintype F] (m k : ℕ)
    (hk : k ≤ Fintype.card F) :
    newCase2Dist F m k hk =
      (uniformFuncTuplePMF F m).bind fun q ↦
        (@PMF.uniformFintype (Equiv.Perm (F × F))
          (@fintypePerm (F × F) (Classical.decEq (F × F)) _) _).bind fun π ↦
            (uniformSubsetTuplePMF F m k hk).map fun Ω i ↦
              permutedSubgraphSet π (Ω i) (q i) := by rfl

/-- Support of `newCase2Dist F m k hk`. -/
@[simp] theorem support_newCase2Dist (F : Type*) [Field F] [Fintype F] (m k : ℕ)
    (hk : k ≤ Fintype.card F) :
    (newCase2Dist F m k hk).support =
      { U : Fin m → Set (F × F) |
        ∃ (q : Fin m → F → F) (π : Equiv.Perm (F × F)) (Ω : Fin m → Finset F),
          (∀ i, (Ω i).card = k) ∧ U = fun i ↦ permutedSubgraphSet π (Ω i) (q i) } := by
  ext U; rw [newCase2Dist_def]
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, support_uniformFuncTuplePMF,
    PMF.support_uniformFintype, support_uniformSubsetTuplePMF, Set.mem_univ, true_and,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨q, π, Ω, hΩ, hU⟩ ↦ ⟨q, π, Ω, hΩ, hU.symm⟩,
    fun ⟨q, π, Ω, hΩ, hU⟩ ↦ ⟨q, π, Ω, hΩ, hU.symm⟩⟩

/-- Membership characterization for the support of `newCase2Dist F m k hk`. -/
theorem mem_support_newCase2Dist {F : Type*} [Field F] [Fintype F] {m k : ℕ}
    {hk : k ≤ Fintype.card F} {U : Fin m → Set (F × F)} :
    U ∈ (newCase2Dist F m k hk).support ↔
      ∃ (q : Fin m → F → F) (π : Equiv.Perm (F × F)) (Ω : Fin m → Finset F),
        (∀ i, (Ω i).card = k) ∧ U = fun i ↦ permutedSubgraphSet π (Ω i) (q i) := by
  rw [support_newCase2Dist, Set.mem_ofPred_eq]

/-! ### Indicator matrix, graph matrix, rank distinguisher, and zero-sum row subspace -/

/-- `m × (F × F)` `{0, 1}`-matrix over `F` whose `(i, p)` entry indicates whether `p ∈ U i`. -/
noncomputable def indicatorMatrix {F : Type*} [Field F] {m : ℕ}
    (U : Fin m → Set (F × F)) : Matrix (Fin m) (F × F) F :=
  Matrix.of fun i p ↦ by classical exact if p ∈ U i then 1 else 0

/-- Definitional unfolding of `indicatorMatrix`. -/
theorem indicatorMatrix_def {F : Type*} [Field F] {m : ℕ} (U : Fin m → Set (F × F)) :
    indicatorMatrix U =
      Matrix.of fun i p ↦ @ite F (p ∈ U i) (Classical.propDecidable _) 1 0 := by
  ext i p; dsimp [indicatorMatrix]

/-- Entry `(i, p)` of `indicatorMatrix U` equals `1` when `p ∈ U i`. -/
theorem indicatorMatrix_apply_of_mem {F : Type*} [Field F] {m : ℕ} {U : Fin m → Set (F × F)}
    {i : Fin m} {p : F × F} (h : p ∈ U i) : indicatorMatrix U i p = 1 := by
  classical simp [indicatorMatrix, h]

/-- Entry `(i, p)` of `indicatorMatrix U` equals `0` when `p ∉ U i`. -/
theorem indicatorMatrix_apply_of_notMem {F : Type*} [Field F] {m : ℕ} {U : Fin m → Set (F × F)}
    {i : Fin m} {p : F × F} (h : p ∉ U i) : indicatorMatrix U i p = 0 := by
  classical simp [indicatorMatrix, h]

/-- Entry `(i, p)` of `indicatorMatrix (puzzleToBool.symm b)` reads bit `b (i, p)` directly as
`1` or `0` in `F`. -/
@[simp] theorem indicatorMatrix_puzzleToBool_symm {F : Type*} [Field F] {m : ℕ}
    (b : (Fin m × (F × F)) → Bool) (i : Fin m) (p : F × F) :
    indicatorMatrix (puzzleToBool.symm b) i p = if b (i, p) = true then 1 else 0 := by
  by_cases h : b (i, p) = true
  · rw [indicatorMatrix_apply_of_mem h]; simp [h]
  · rw [indicatorMatrix_apply_of_notMem h]; simp [h]

/-- Rank threshold `|F| ^ 2 - |F| + 1` separating polynomial-graph rank from full random-function
graph rank. -/
def rankThreshold (F : Type*) [Fintype F] : ℕ := (Fintype.card F) ^ 2 - Fintype.card F + 1

/-- Definitional unfolding of `rankThreshold`. -/
theorem rankThreshold_def (F : Type*) [Fintype F] :
    rankThreshold F = (Fintype.card F) ^ 2 - Fintype.card F + 1 := by rfl

/-- For any finite type `F`, `|F| ≤ |F| ^ 2`. -/
theorem card_le_card_sq (F : Type*) [Fintype F] : Fintype.card F ≤ (Fintype.card F) ^ 2 := by
  rw [sq]; exact Nat.le_mul_self (Fintype.card F)

/-- Every finite field `F` has at least `2` elements. -/
theorem two_le_card (F : Type*) [Field F] [Fintype F] : 2 ≤ Fintype.card F :=
  Fintype.one_lt_card

/-- The rank threshold `|F| ^ 2 - |F| + 1` is strictly positive. -/
theorem rankThreshold_pos (F : Type*) [Fintype F] : 0 < rankThreshold F := Nat.succ_pos _

/-- Rank-nullity arithmetic identity `(q^2 - q + 1) + (q - 1) = q^2` for a finite field `F` of
size `q`. -/
theorem rankThreshold_add_card_sub_one (F : Type*) [Field F] [Fintype F] :
    rankThreshold F + (Fintype.card F - 1) = (Fintype.card F) ^ 2 := by
  have hsq := card_le_card_sq F
  have h2 := two_le_card F
  rw [rankThreshold_def]; omega

/-- Matrix-rank distinguisher returning `Decision.case1` when `rank(M) < |F|^2 - |F| + 1` and
`Decision.case2` otherwise. -/
noncomputable def distinguisher {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (U : Fin m → Set (F × F)) : Decision :=
  if (indicatorMatrix U).rank < rankThreshold F then .case1 else .case2

/-- Definitional unfolding of `distinguisher`. -/
theorem distinguisher_def {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (U : Fin m → Set (F × F)) :
    distinguisher U =
      if (indicatorMatrix U).rank < rankThreshold F then .case1 else .case2 := by rfl

/-- `distinguisher U` outputs `.case1` iff `(indicatorMatrix U).rank < rankThreshold F`. -/
@[simp] theorem distinguisher_eq_case1_iff {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (U : Fin m → Set (F × F)) :
    distinguisher U = .case1 ↔ (indicatorMatrix U).rank < rankThreshold F := by
  rw [distinguisher_def]; split_ifs with h <;> simp [h]

/-- `distinguisher U` outputs `.case2` iff `rankThreshold F ≤ (indicatorMatrix U).rank`. -/
@[simp] theorem distinguisher_eq_case2_iff {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (U : Fin m → Set (F × F)) :
    distinguisher U = .case2 ↔ rankThreshold F ≤ (indicatorMatrix U).rank := by
  rw [distinguisher_def]; split_ifs with h <;> simp [h, not_lt.mp]

/-- Boolean-input wrapper for `distinguisher`, outputting `true` on `Decision.case1` and `false`
on `Decision.case2`. -/
noncomputable def distinguisherBool {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (b : (Fin m × (F × F)) → Bool) : Bool :=
  (distinguisher (puzzleToBool.symm b)).isCase1

/-- Definitional unfolding of `distinguisherBool`. -/
theorem distinguisherBool_def {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (b : (Fin m × (F × F)) → Bool) :
    distinguisherBool b = (distinguisher (puzzleToBool.symm b)).isCase1 := by rfl

/-- `distinguisherBool b` outputs `true` iff `(indicatorMatrix (puzzleToBool.symm b)).rank <
rankThreshold F`. -/
@[simp] theorem distinguisherBool_eq_true_iff {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (b : (Fin m × (F × F)) → Bool) :
    distinguisherBool b = true ↔
      (indicatorMatrix (puzzleToBool.symm b)).rank < rankThreshold F := by
  simp [distinguisherBool_def]

/-- `distinguisherBool b` outputs `false` iff
`rankThreshold F ≤ (indicatorMatrix (puzzleToBool.symm b)).rank`. -/
@[simp] theorem distinguisherBool_eq_false_iff {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (b : (Fin m × (F × F)) → Bool) :
    distinguisherBool b = false ↔
      rankThreshold F ≤ (indicatorMatrix (puzzleToBool.symm b)).rank := by
  simp [distinguisherBool_def]

/-- Evaluating `distinguisherBool` on `puzzleToBool U` agrees with `(distinguisher U).isCase1`. -/
@[simp] theorem distinguisherBool_puzzleToBool {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (U : Fin m → Set (F × F)) :
    distinguisherBool (puzzleToBool U) = (distinguisher U).isCase1 := by
  simp [distinguisherBool_def]

/-- Pushing `D` through `puzzleToBool` and `distinguisherBool` equals pushing `D` through
`distinguisher` and `Decision.isCase1`. -/
theorem map_puzzleToBool_map_distinguisherBool_eq {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (D : PMF (Fin m → Set (F × F))) :
    (D.map puzzleToBool).map distinguisherBool =
      (D.map distinguisher).map Decision.isCase1 := by
  rw [PMF.map_comp, PMF.map_comp]; congr 1; ext U; simp [Function.comp_apply]

/-- Pushing `D` through `puzzleToBool` and `distinguisherBool` assigns mass `(D.map distinguisher)
.case1` to `true`. -/
theorem map_puzzleToBool_map_distinguisherBool_true {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (D : PMF (Fin m → Set (F × F))) :
    ((D.map puzzleToBool).map distinguisherBool) true = (D.map distinguisher) .case1 := by
  rw [map_puzzleToBool_map_distinguisherBool_eq, PMF.map_apply, tsum_eq_single Decision.case1]
  · simp
  · rintro (_ | _) hd <;> [exact absurd rfl hd; simp]

/-- Pushing `D` through `puzzleToBool` and `distinguisherBool` assigns mass `(D.map distinguisher)
.case2` to `false`. -/
theorem map_puzzleToBool_map_distinguisherBool_false {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (D : PMF (Fin m → Set (F × F))) :
    ((D.map puzzleToBool).map distinguisherBool) false = (D.map distinguisher) .case2 := by
  rw [map_puzzleToBool_map_distinguisherBool_eq, PMF.map_apply, tsum_eq_single Decision.case2]
  · simp
  · rintro (_ | _) hd <;> [simp; exact absurd rfl hd]

/-- Pushing a puzzle distribution `D` through `puzzleToBool` and `distinguisherBool` matches
`true` to `(D.map distinguisher) .case1` and `false` to `(D.map distinguisher) .case2`. -/
theorem map_puzzleToBool_map_distinguisherBool {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (D : PMF (Fin m → Set (F × F))) :
    ((D.map puzzleToBool).map distinguisherBool) true = (D.map distinguisher) .case1 ∧
      ((D.map puzzleToBool).map distinguisherBool) false = (D.map distinguisher) .case2 :=
  ⟨map_puzzleToBool_map_distinguisherBool_true D, map_puzzleToBool_map_distinguisherBool_false D⟩

/-- Unpermuted `m × (F × F)` graph indicator matrix `A_{i, (α, β)} = 1[f_i(α) = β]`. -/
noncomputable def graphMatrix {F : Type*} [Field F] {m : ℕ}
    (f : Fin m → F → F) : Matrix (Fin m) (F × F) F :=
  Matrix.of fun i p ↦ by classical exact if f i p.1 = p.2 then 1 else 0

/-- Definitional unfolding of `graphMatrix`. -/
theorem graphMatrix_def {F : Type*} [Field F] {m : ℕ} (f : Fin m → F → F) :
    graphMatrix f =
      Matrix.of fun i p ↦ @ite F (f i p.1 = p.2) (Classical.propDecidable _) 1 0 := by
  ext i p; dsimp [graphMatrix]

/-- Entry `(i, p)` of `graphMatrix f` equals `1` when `f i p.1 = p.2`. -/
theorem graphMatrix_apply_of_eq {F : Type*} [Field F] {m : ℕ} {f : Fin m → F → F}
    {i : Fin m} {p : F × F} (h : f i p.1 = p.2) : graphMatrix f i p = 1 := by
  classical simp [graphMatrix, h]

/-- Entry `(i, p)` of `graphMatrix f` equals `0` when `f i p.1 ≠ p.2`. -/
theorem graphMatrix_apply_of_ne {F : Type*} [Field F] {m : ℕ} {f : Fin m → F → F}
    {i : Fin m} {p : F × F} (h : f i p.1 ≠ p.2) : graphMatrix f i p = 0 := by
  classical simp [graphMatrix, h]

/-- Action of `(graphMatrix f).mulVec` on `v : F × F → F`: the `i`-th coordinate sums
`v (α, f i α)` over `α : F`. -/
@[simp] theorem mulVec_graphMatrix_apply {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (f : Fin m → F → F) (v : F × F → F) (i : Fin m) :
    (graphMatrix f).mulVec v i = ∑ α : F, v (α, f i α) := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hterm : ∀ β : F, graphMatrix f i (α, β) * v (α, β) =
      if β = f i α then v (α, β) else 0 := by
    intro β
    by_cases hβ : f i α = β
    · rw [graphMatrix_apply_of_eq hβ, one_mul]
      split_ifs with h <;> [rfl; exact absurd hβ.symm h]
    · rw [graphMatrix_apply_of_ne hβ, zero_mul]
      split_ifs with h <;> [exact absurd h.symm hβ; rfl]
  simp [hterm]

/-- Action of `(graphMatrix f).mulVecLin` on `v : F × F → F`: the `i`-th coordinate sums
`v (α, f i α)` over `α : F`. -/
theorem mulVecLin_graphMatrix_apply {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (f : Fin m → F → F) (v : F × F → F) (i : Fin m) :
    (graphMatrix f).mulVecLin v i = ∑ α : F, v (α, f i α) := by simp

/-- A vector `v : F × F → F` lies in `ker (graphMatrix f).mulVecLin` iff
`∑ α : F, v (α, f i α) = 0` for every row `i : Fin m`. -/
theorem mem_ker_graphMatrix_iff {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {f : Fin m → F → F} {v : F × F → F} :
    v ∈ LinearMap.ker (graphMatrix f).mulVecLin ↔ ∀ i : Fin m, ∑ α : F, v (α, f i α) = 0 := by
  simp [LinearMap.mem_ker, funext_iff]

/-- Rank-nullity identity `(graphMatrix f).rank + finrank (ker (graphMatrix f).mulVecLin) = |F|^2`
for the unpermuted graph matrix. -/
theorem rank_graphMatrix_add_finrank_ker {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (f : Fin m → F → F) :
    (graphMatrix f).rank + Module.finrank F (LinearMap.ker (graphMatrix f).mulVecLin) =
      (Fintype.card F) ^ 2 := by
  classical
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, sq]

/-- The indicator matrix of `i ↦ permutedGraphSet π (f i)` is obtained from `graphMatrix f` by
permuting columns via `π.symm`. -/
theorem indicatorMatrix_permutedGraphSet {F : Type*} [Field F] {m : ℕ}
    (π : Equiv.Perm (F × F)) (f : Fin m → F → F) :
    indicatorMatrix (fun i ↦ permutedGraphSet π (f i)) =
      (graphMatrix f).submatrix id π.symm := by
  ext i p
  by_cases h : f i (π.symm p).1 = (π.symm p).2
  · rw [indicatorMatrix_apply_of_mem ((mem_permutedGraphSet π (f i) p).mpr h),
      Matrix.submatrix_apply, id_eq, graphMatrix_apply_of_eq h]
  · have hm : p ∉ permutedGraphSet π (f i) := by simpa [mem_permutedGraphSet] using h
    rw [indicatorMatrix_apply_of_notMem hm, Matrix.submatrix_apply, id_eq,
      graphMatrix_apply_of_ne h]

/-- Permuting `F × F` by `π` preserves the matrix rank: the indicator matrix of
`i ↦ permutedGraphSet π (f i)` has the same rank as `graphMatrix f`. -/
@[simp] theorem rank_indicatorMatrix_permutedGraphSet {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (π : Equiv.Perm (F × F)) (f : Fin m → F → F) :
    (indicatorMatrix (fun i ↦ permutedGraphSet π (f i))).rank = (graphMatrix f).rank := by
  rw [indicatorMatrix_permutedGraphSet]
  exact Matrix.rank_submatrix (graphMatrix f) (Equiv.refl (Fin m)) π.symm

/-- On permuted function graphs `i ↦ permutedGraphSet π (f i)`, `distinguisher` depends only on
`(graphMatrix f).rank`, independent of `π`. -/
@[simp] theorem distinguisher_permutedGraphSet {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (π : Equiv.Perm (F × F)) (f : Fin m → F → F) :
    distinguisher (fun i ↦ permutedGraphSet π (f i)) =
      if (graphMatrix f).rank < rankThreshold F then .case1 else .case2 := by
  rw [distinguisher_def, rank_indicatorMatrix_permutedGraphSet]

/-- Pushing `case1Dist F d m` through `distinguisher` eliminates the uniform permutation `π` and
reduces to evaluating the rank test on `graphMatrix` of `p`. -/
theorem map_distinguisher_case1Dist (F : Type*) [Field F] [Fintype F] (d m : ℕ) :
    (case1Dist F d m).map distinguisher =
      (uniformPolyTuplePMF F d m).map (fun p ↦
        if (graphMatrix (fun i x ↦ (p i).eval x)).rank < rankThreshold F then .case1
        else .case2) := by
  classical
  rw [case1Dist_def, PMF.map_bind]
  have hinner : ∀ p : Fin m → Polynomial F,
      ((@PMF.uniformFintype (Equiv.Perm (F × F))
          (@fintypePerm (F × F) (Classical.decEq (F × F)) _) _).map
          (fun π i ↦ permutedGraphSet π (fun x ↦ (p i).eval x))).map distinguisher =
        PMF.pure (if (graphMatrix (fun i x ↦ (p i).eval x)).rank < rankThreshold F then .case1
          else .case2) := by
    intro p; rw [PMF.map_comp]
    have hconst : (distinguisher ∘ fun (π : Equiv.Perm (F × F)) i ↦
        permutedGraphSet π (fun x ↦ (p i).eval x)) =
        Function.const (Equiv.Perm (F × F))
          (if (graphMatrix (fun i x ↦ (p i).eval x)).rank < rankThreshold F then .case1
            else .case2) := by ext π; simp [Function.comp_apply]
    rw [hconst, PMF.map_const]
  simp_rw [hinner]
  exact PMF.bind_pure_comp _ _

/-- Pushing `case2Dist F m` through `distinguisher` eliminates the uniform permutation `π` and
reduces to evaluating the rank test on `graphMatrix q`. -/
theorem map_distinguisher_case2Dist (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    (case2Dist F m).map distinguisher =
      (uniformFuncTuplePMF F m).map (fun q ↦
        if (graphMatrix q).rank < rankThreshold F then .case1 else .case2) := by
  classical
  rw [case2Dist_def, PMF.map_bind]
  have hinner : ∀ q : Fin m → F → F,
      ((@PMF.uniformFintype (Equiv.Perm (F × F))
          (@fintypePerm (F × F) (Classical.decEq (F × F)) _) _).map
          (fun π i ↦ permutedGraphSet π (q i))).map distinguisher =
        PMF.pure (if (graphMatrix q).rank < rankThreshold F then .case1 else .case2) := by
    intro q; rw [PMF.map_comp]
    have hconst : (distinguisher ∘ fun (π : Equiv.Perm (F × F)) i ↦ permutedGraphSet π (q i)) =
        Function.const (Equiv.Perm (F × F))
          (if (graphMatrix q).rank < rankThreshold F then .case1 else .case2) := by
      ext π; simp [Function.comp_apply]
    rw [hconst, PMF.map_const]
  simp_rw [hinner]
  exact PMF.bind_pure_comp _ _

/-- Subspace `K ⊆ F^(F × F)` of vectors `v` constant in their second coordinate (`v (α, β) = w α`)
whose row values sum to zero (`∑ α, w α = 0`). -/
def zeroSumRowSubspace (F : Type*) [Field F] [Fintype F] : Submodule F (F × F → F) where
  carrier := { v : F × F → F | ∃ w : F → F, (∀ α β : F, v (α, β) = w α) ∧ ∑ α : F, w α = 0 }
  zero_mem' := ⟨0, fun _ _ ↦ rfl, by simp⟩
  add_mem' := by
    rintro v₁ v₂ ⟨w₁, hw₁, hsum₁⟩ ⟨w₂, hw₂, hsum₂⟩
    exact ⟨w₁ + w₂, fun α β ↦ by simp [hw₁ α β, hw₂ α β],
      by simp [Finset.sum_add_distrib, hsum₁, hsum₂]⟩
  smul_mem' := by
    rintro c v ⟨w, hw, hsum⟩
    exact ⟨c • w, fun α β ↦ by simp [hw α β], by simp [← Finset.mul_sum, hsum]⟩

/-- Membership in `zeroSumRowSubspace F`. -/
@[simp] theorem mem_zeroSumRowSubspace {F : Type*} [Field F] [Fintype F] {v : F × F → F} :
    v ∈ zeroSumRowSubspace F ↔
      ∃ w : F → F, (∀ α β : F, v (α, β) = w α) ∧ ∑ α : F, w α = 0 := by rfl

/-- Every vector in `zeroSumRowSubspace F` lies in the kernel of `(graphMatrix f).mulVecLin` for
any tuple of functions `f : Fin m → F → F`. -/
theorem zeroSumRowSubspace_le_ker_graphMatrix {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (f : Fin m → F → F) :
    zeroSumRowSubspace F ≤ LinearMap.ker (graphMatrix f).mulVecLin := by
  intro v hv
  obtain ⟨w, hw, hsum⟩ := mem_zeroSumRowSubspace.mp hv
  rw [mem_ker_graphMatrix_iff]
  intro i; simpa [hw] using hsum

/-- The subspace `zeroSumRowSubspace F` has dimension `|F| - 1` over `F`. -/
@[simp] theorem finrank_zeroSumRowSubspace (F : Type*) [Field F] [Fintype F] :
    Module.finrank F (zeroSumRowSubspace F) = Fintype.card F - 1 := by
  classical
  let sumLM : (F → F) →ₗ[F] F :=
    { toFun := fun w ↦ ∑ α : F, w α
      map_add' := fun w₁ w₂ ↦ Finset.sum_add_distrib
      map_smul' := fun c w ↦ by simp [Finset.mul_sum] }
  have hsurj : Function.Surjective sumLM := fun c ↦ ⟨Pi.single 0 c, by simp [sumLM]⟩
  have hfr_range : Module.finrank F (LinearMap.range sumLM) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hfr_sum := LinearMap.finrank_range_add_finrank_ker sumLM
  rw [hfr_range, Module.finrank_fintype_fun_eq_card] at hfr_sum
  let e : LinearMap.ker sumLM ≃ₗ[F] zeroSumRowSubspace F :=
    { toFun := fun w ↦ ⟨fun p ↦ w.1 p.1, w.1, fun _ _ ↦ rfl, LinearMap.mem_ker.mp w.2⟩
      invFun := fun v ↦
        ⟨fun α ↦ v.1 (α, 0), by
          obtain ⟨w, hw, hsum⟩ := v.2
          rw [LinearMap.mem_ker]
          change ∑ α : F, v.1 (α, 0) = 0
          simpa [hw] using hsum⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun w ↦ by ext α; rfl
      right_inv := fun v ↦ by
        obtain ⟨w, hw, _⟩ := v.2
        ext ⟨α, β⟩; dsimp; rw [hw α 0, hw α β] }
  rw [← e.finrank_eq]; omega

end Papers.arxiv_2108_07885
