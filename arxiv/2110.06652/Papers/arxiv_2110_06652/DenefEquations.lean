module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Descombes, Boris Pioline, "On the
   existence of scaling multi-centered black holes", arXiv:2110.06652 (v3),
   https://arxiv.org/abs/2110.06652, DOI: https://doi.org/10.1007/s00023-022-01185-x. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2110_06652.Biconnected

/-!
# Denef's Equations, Block-Cut Moduli Decomposition, and Non-Abelian Abelianization

This module formalizes Denef's multi-centered black hole equations as quiver current conservation,
the scaling and attractor specializations, the strong-connectivity obstruction, the block-cut tree
gluing bijection on translation-reduced moduli spaces, and the totally Abelianized quiver for
non-Abelian dimension vectors from Sections 1, 2.1, 2.2, and 2.5 of Pierre Descombes and Boris
Pioline, *On the existence of scaling multi-centered black holes* (`arXiv:2110.06652v3`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_06652.Space3`, `Papers.arxiv_2110_06652.arrowDist`,
  `Papers.arxiv_2110_06652.IsSeparatedOnArrows`, `Papers.arxiv_2110_06652.invDistCurrent`,
  `Papers.arxiv_2110_06652.IsDenefSolution`, `Papers.arxiv_2110_06652.denefCurrent`.
* `Papers.arxiv_2110_06652.IsScalingSolution`, `Papers.arxiv_2110_06652.attractorZeta`,
  `Papers.arxiv_2110_06652.IsAttractorSolution`, `Papers.arxiv_2110_06652.scalingCurrent`,
  `Papers.arxiv_2110_06652.attractorCurrent`.
* `Papers.arxiv_2110_06652.isStronglyConnected_of_isScalingSolution`,
  `Papers.arxiv_2110_06652.isStronglyConnected_of_isAttractorSolution`,
  `Papers.arxiv_2110_06652.denefQuotientEquivPiBlock`: Proposition 2.1 (Section 2.2)
  and block-cut moduli gluing $S_Q^\zeta \simeq \prod_{b \in B} S_{Q^b}^{\zeta^b}$ (Eq. 2.7).
* `Papers.arxiv_2110_06652.AbelianizedNode`, `Papers.arxiv_2110_06652.abelianizedProj`,
  `Papers.arxiv_2110_06652.isStronglyConnected_of_nonAbelian_scaling`,
  `Papers.arxiv_2110_06652.isStronglyConnected_of_nonAbelian_attractor`: totally Abelianized
  quiver $Q^d$ (Section 2.5) and Proposition 2.5 (Section 2.5, line 1159).

## Source correspondence

* Section 1 (Eqs. (1.1), (1.3), (1.4)), Section 2.1 (Eq. (2.2), Eq. (2.5)),
  Section 2.2 (Proposition 2.1, Eq. (2.7)), Section 2.5 (Eq. (2.18), Proposition 2.5).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_06652

open Quiver
open scoped BigOperators

universe u v

/-! ### 1. Denef's Equations as Current Conservation (Section 2.1, Eqs. (2.2), (2.5)) -/

/-- Three-dimensional Euclidean ambient space $\mathbb{R}^3$ for black hole centers. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

private def sigmaEquivTotal (W : Type*) [Quiver W] : (Σ a b : W, a ⟶ b) ≃ Total W :=
  ⟨fun s ↦ ⟨s.1, s.2.1, s.2.2⟩, fun e ↦ ⟨e.left, e.right, e.hom⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem sum_total_left_eq {W : Type*} [Quiver W] [Fintype W] [DecidableEq W]
    [∀ a b : W, Fintype (a ⟶ b)] (x : W) (f : W → W → ℝ) :
    (∑ a : Total W, if a.left = x then f a.left a.right else 0) =
      ∑ y : W, (Fintype.card (x ⟶ y) : ℝ) * f x y := by
  rw [← Equiv.sum_comp (sigmaEquivTotal W), ← Finset.univ_sigma_univ, Finset.sum_sigma,
    Finset.sum_eq_single x]
  · rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [sigmaEquivTotal, Finset.card_univ, nsmul_eq_mul]
  · intro u _ hux; rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [sigmaEquivTotal, hux]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

private theorem sum_total_right_eq {W : Type*} [Quiver W] [Fintype W] [DecidableEq W]
    [∀ a b : W, Fintype (a ⟶ b)] (x : W) (f : W → W → ℝ) :
    (∑ a : Total W, if a.right = x then f a.left a.right else 0) =
      ∑ y : W, (Fintype.card (y ⟶ x) : ℝ) * f y x := by
  rw [← Equiv.sum_comp (sigmaEquivTotal W), ← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single x]
  · simp [sigmaEquivTotal, Finset.card_univ, nsmul_eq_mul]
  · intro v _ hvx; exact Finset.sum_eq_zero fun _ _ ↦ by simp [sigmaEquivTotal, hvx]
  · intro hx; exact (hx (Finset.mem_univ x)).elim

section QuiverPositions

variable {V : Type u} [Quiver.{v} V]

/-- Euclidean inter-center distance $r_{ij} = \|\vec{r}_i - \vec{r}_j\|$ along an arrow $a$. -/
noncomputable def arrowDist (r : V → Space3) (a : Total V) : ℝ := ‖r a.left - r a.right‖
/-- Definitional unfolding of `arrowDist`. -/
theorem arrowDist_def (r : V → Space3) :
    arrowDist r = fun a ↦ ‖r a.left - r a.right‖ := by rfl
/-- Pointwise evaluation of `arrowDist`. -/
@[grind =] theorem arrowDist_apply (r : V → Space3) (a : Total V) :
    arrowDist r a = ‖r a.left - r a.right‖ := by rfl
/-- Inter-center distances along bundled arrows are non-negative. -/
theorem arrowDist_nonneg (r : V → Space3) (a : Total V) : 0 ≤ arrowDist r a := norm_nonneg _
/-- Inter-center arrow distances are invariant under simultaneous translation of all centers. -/
theorem arrowDist_add_const (r : V → Space3) (t : Space3) (a : Total V) :
    arrowDist (fun i ↦ r i + t) a = arrowDist r a := by
  simp only [arrowDist_apply, add_sub_add_right_eq_sub]

/-- Predicate stating that arrow endpoints in `V` occupy distinct positions in $\mathbb{R}^3$. -/
@[expose] def IsSeparatedOnArrows (r : V → Space3) : Prop := ∀ a : Total V, r a.left ≠ r a.right
/-- Definitional unfolding of `IsSeparatedOnArrows`. -/
theorem isSeparatedOnArrows_def (r : V → Space3) :
    IsSeparatedOnArrows r = ∀ a : Total V, r a.left ≠ r a.right := rfl
/-- Equivalence unfolding `IsSeparatedOnArrows`. -/
@[grind =] theorem isSeparatedOnArrows_iff (r : V → Space3) :
    IsSeparatedOnArrows r ↔ ∀ a : Total V, r a.left ≠ r a.right := Iff.rfl
/-- Every arrow of an arrow-separated configuration has strictly positive Euclidean length. -/
theorem IsSeparatedOnArrows.arrowDist_pos {r : V → Space3} (hr : IsSeparatedOnArrows r)
    (a : Total V) : 0 < arrowDist r a := norm_sub_pos_iff.mpr (hr a)
/-- Arrow separation is preserved under simultaneous translation in $\mathbb{R}^3$. -/
theorem IsSeparatedOnArrows.add_const {r : V → Space3} (hr : IsSeparatedOnArrows r)
    (t : Space3) : IsSeparatedOnArrows (fun i ↦ r i + t) := fun a h ↦ hr a (add_right_cancel h)
/-- Any injective center configuration on a loopless quiver is separated on arrows. -/
theorem Function.Injective.isSeparatedOnArrows {r : V → Space3} (hr : Function.Injective r)
    (hloop : IsLoopless V) : IsSeparatedOnArrows r := fun a h ↦ hloop.left_ne_right a (hr h)

/-- Inverse-distance current $a \mapsto 1 / \|\vec{r}_{s(a)} - \vec{r}_{t(a)}\|$ on arrows. -/
noncomputable def invDistCurrent (r : V → Space3) (a : Total V) : ℝ := 1 / arrowDist r a
/-- Definitional unfolding of `invDistCurrent`. -/
theorem invDistCurrent_def (r : V → Space3) :
    invDistCurrent r = fun a ↦ 1 / arrowDist r a := by rfl
/-- Pointwise evaluation of `invDistCurrent`. -/
@[grind =] theorem invDistCurrent_apply (r : V → Space3) (a : Total V) :
    invDistCurrent r a = 1 / arrowDist r a := by rfl
/-- On an arrow-separated configuration, `invDistCurrent r` is strictly positive on each arrow. -/
theorem IsSeparatedOnArrows.invDistCurrent_pos {r : V → Space3} (hr : IsSeparatedOnArrows r)
    (a : Total V) : 0 < invDistCurrent r a := one_div_pos.mpr (hr.arrowDist_pos a)
/-- The inverse-distance current is invariant under simultaneous translation in $\mathbb{R}^3$. -/
@[simp] theorem invDistCurrent_add_const (r : V → Space3) (t : Space3) :
    invDistCurrent (fun i ↦ r i + t) = invDistCurrent r :=
  funext fun _ ↦ by simp only [invDistCurrent_apply, arrowDist_add_const]

/-- Shifted Denef current $\lambda^\chi_a = \chi_a + 1 / r_{s(a),t(a)}$ for $\chi$ and $r$. -/
noncomputable def denefCurrent (χ : Total V → ℝ) (r : V → Space3) (a : Total V) : ℝ :=
  χ a + invDistCurrent r a
/-- Definitional unfolding of `denefCurrent`. -/
theorem denefCurrent_def (χ : Total V → ℝ) (r : V → Space3) :
    denefCurrent χ r = χ + invDistCurrent r := by rfl
/-- Pointwise evaluation of `denefCurrent`. -/
@[grind =] theorem denefCurrent_apply (χ : Total V → ℝ) (r : V → Space3) (a : Total V) :
    denefCurrent χ r a = χ a + invDistCurrent r a := by rfl
/-- Canonical scaling current $\lambda^0_a = 1 / r_{s(a),t(a)}$ associated to $r$. -/
noncomputable def scalingCurrent (r : V → Space3) : Total V → ℝ := invDistCurrent r
/-- Definitional unfolding of `scalingCurrent`. -/
theorem scalingCurrent_def (r : V → Space3) : scalingCurrent r = invDistCurrent r := by rfl
/-- Pointwise evaluation of `scalingCurrent`. -/
@[grind =] theorem scalingCurrent_apply (r : V → Space3) (a : Total V) :
    scalingCurrent r a = 1 / arrowDist r a := by rfl
/-- Canonical attractor current $\lambda^\star_a = 1 + 1 / r_{s(a),t(a)}$ associated to $r$. -/
noncomputable def attractorCurrent (r : V → Space3) : Total V → ℝ := denefCurrent (fun _ ↦ 1) r
/-- Definitional unfolding of `attractorCurrent`. -/
theorem attractorCurrent_def (r : V → Space3) :
    attractorCurrent r = denefCurrent (fun _ ↦ 1) r := by rfl
/-- Pointwise evaluation of `attractorCurrent`. -/
@[grind =] theorem attractorCurrent_apply (r : V → Space3) (a : Total V) :
    attractorCurrent r a = 1 + 1 / arrowDist r a := by rfl
end QuiverPositions

section FiniteDenefEquations
variable {V : Type u} [Quiver.{v} V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]

/-- Configuration $r : V \to \mathbb{R}^3$ solving Denef's equations at stability $\zeta$:
arrow endpoints are distinct and $\partial_1((1 / r_{s(a),t(a)})_{a \in Q_1}) = -\zeta$. -/
def IsDenefSolution (ζ : V → ℝ) (r : V → Space3) : Prop :=
  IsSeparatedOnArrows r ∧ boundaryMap₁ V (invDistCurrent r) = -ζ
/-- Definitional unfolding of `IsDenefSolution`. -/
theorem isDenefSolution_def (ζ : V → ℝ) (r : V → Space3) :
    IsDenefSolution ζ r = (IsSeparatedOnArrows r ∧ boundaryMap₁ V (invDistCurrent r) = -ζ) := by
  rfl
/-- Equivalence unfolding `IsDenefSolution`. -/
@[grind =] theorem isDenefSolution_iff (ζ : V → ℝ) (r : V → Space3) :
    IsDenefSolution ζ r ↔ IsSeparatedOnArrows r ∧ boundaryMap₁ V (invDistCurrent r) = -ζ := by
  rfl
/-- Every Denef solution separates the endpoints of all arrows. -/
theorem IsDenefSolution.isSeparatedOnArrows {ζ : V → ℝ} {r : V → Space3}
    (h : IsDenefSolution ζ r) : IsSeparatedOnArrows r := h.1
/-- Denef solutions are preserved under simultaneous $\mathbb{R}^3$ translations. -/
theorem IsDenefSolution.add_const {ζ : V → ℝ} {r : V → Space3} (h : IsDenefSolution ζ r)
    (t : Space3) : IsDenefSolution ζ (fun i ↦ r i + t) :=
  ⟨h.1.add_const t, by rw [invDistCurrent_add_const]; exact h.2⟩

/-- Pointwise arrow-sum characterization of Denef's equations at each node $i \in V$. -/
theorem isDenefSolution_iff_sum [DecidableEq V] (ζ : V → ℝ) (r : V → Space3) :
    IsDenefSolution ζ r ↔ IsSeparatedOnArrows r ∧ ∀ i : V,
      (∑ a : Total V, if a.left = i then 1 / ‖r a.left - r a.right‖ else 0) -
        (∑ a : Total V, if a.right = i then 1 / ‖r a.left - r a.right‖ else 0) = ζ i := by
  rw [isDenefSolution_iff, funext_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [boundaryMap₁_apply, Pi.neg_apply]; simp only [invDistCurrent_apply, arrowDist_apply]
  constructor <;> intro h <;> linarith

/-- Necessary stability-sum condition $\partial_0(\zeta) = 0$ for any Denef solution. -/
theorem IsDenefSolution.boundaryMap₀_eq_zero {ζ : V → ℝ} {r : V → Space3}
    (h : IsDenefSolution ζ r) : boundaryMap₀ V ζ = 0 := by
  rw [← neg_neg ζ, ← h.2, map_neg, boundaryMap₀_boundaryMap₁, neg_zero]
/-- Necessary neutrality condition $\sum_{i \in V} \zeta_i = 0$ for any Denef solution. -/
theorem IsDenefSolution.sum_zeta_eq_zero {ζ : V → ℝ} {r : V → Space3}
    (h : IsDenefSolution ζ r) : (∑ i : V, ζ i) = 0 := by
  rw [← boundaryMap₀_apply]; exact h.boundaryMap₀_eq_zero

/-- Current-conservation reformulation of Denef's equations when $\partial_1(\chi) = \zeta$. -/
theorem isDenefSolution_iff_isConservedCurrent {χ : Total V → ℝ} {ζ : V → ℝ}
    (hχ : boundaryMap₁ V χ = ζ) (r : V → Space3) :
    IsDenefSolution ζ r ↔ IsSeparatedOnArrows r ∧ IsConservedCurrent (denefCurrent χ r) := by
  rw [isDenefSolution_iff, isConservedCurrent_iff, denefCurrent_def, map_add, hχ]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ eq_neg_of_add_eq_zero_right h⟩
  rw [h, add_neg_cancel]

/-- On a weakly connected finite quiver, every $\zeta \in \ker(\partial_0)$ admits $\chi$ with
$\partial_1(\chi) = \zeta$. -/
theorem exists_chi_of_boundaryMap₀_eq_zero (hconn : IsWeaklyConnected V) {ζ : V → ℝ}
    (hζ : boundaryMap₀ V ζ = 0) : ∃ χ : Total V → ℝ, boundaryMap₁ V χ = ζ := by
  have : Nonempty V := (isWeaklyConnected_def V ▸ hconn).nonempty
  have hmem : ζ ∈ LinearMap.ker (boundaryMap₀ V) := hζ
  rw [← (range_boundaryMap₁_eq_ker_boundaryMap₀_iff V).mpr hconn] at hmem; exact hmem

/-- Scaling solution: Denef solution at vanishing stability parameter ($\zeta = 0$). -/
def IsScalingSolution (r : V → Space3) : Prop := IsDenefSolution 0 r
/-- Definitional unfolding of `IsScalingSolution`. -/
theorem isScalingSolution_def (r : V → Space3) :
    IsScalingSolution r = IsDenefSolution 0 r := by rfl
/-- Equivalence unfolding `IsScalingSolution`. -/
@[grind =] theorem isScalingSolution_iff (r : V → Space3) :
    IsScalingSolution r ↔ IsDenefSolution 0 r := by rfl

variable (V) in
/-- Attractor stability parameter $\zeta^\star = \partial_1(1)$ on `V`. -/
noncomputable def attractorZeta : V → ℝ := boundaryMap₁ V (fun _ ↦ 1)
/-- Definitional unfolding of `attractorZeta`. -/
theorem attractorZeta_def : attractorZeta V = boundaryMap₁ V (fun _ ↦ 1) := by rfl
/-- Pointwise formula for `attractorZeta V i` as incoming minus outgoing arrow count. -/
theorem attractorZeta_apply [DecidableEq V] (i : V) :
    attractorZeta V i = (∑ a : Total V, if a.right = i then (1 : ℝ) else 0) -
      (∑ a : Total V, if a.left = i then (1 : ℝ) else 0) :=
  boundaryMap₁_apply V (fun _ ↦ 1) i

/-- Attractor solution: Denef solution at $\zeta^\star = \partial_1(1)$. -/
def IsAttractorSolution (r : V → Space3) : Prop := IsDenefSolution (attractorZeta V) r
/-- Definitional unfolding of `IsAttractorSolution`. -/
theorem isAttractorSolution_def (r : V → Space3) :
    IsAttractorSolution r = IsDenefSolution (attractorZeta V) r := by rfl
/-- Equivalence unfolding `IsAttractorSolution`. -/
@[grind =] theorem isAttractorSolution_iff (r : V → Space3) :
    IsAttractorSolution r ↔ IsDenefSolution (attractorZeta V) r := by rfl

/-- Current-conservation characterization of scaling solutions via `scalingCurrent`. -/
theorem isScalingSolution_iff_isConservedCurrent (r : V → Space3) :
    IsScalingSolution r ↔ IsSeparatedOnArrows r ∧ IsConservedCurrent (scalingCurrent r) := by
  rw [isScalingSolution_iff, scalingCurrent_def, ← zero_add (invDistCurrent r),
    ← denefCurrent_def]
  exact isDenefSolution_iff_isConservedCurrent (map_zero _) r

/-- Current-conservation characterization of attractor solutions via `attractorCurrent`. -/
theorem isAttractorSolution_iff_isConservedCurrent (r : V → Space3) :
    IsAttractorSolution r ↔ IsSeparatedOnArrows r ∧ IsConservedCurrent (attractorCurrent r) :=
  isDenefSolution_iff_isConservedCurrent rfl r

/-- Every scaling solution induces a strictly positive conserved current $\lambda^0 = 1 / r$. -/
theorem IsScalingSolution.isPosConservedCurrent {r : V → Space3} (hr : IsScalingSolution r) :
    IsPosConservedCurrent (scalingCurrent r) := by
  obtain ⟨hsep, hcons⟩ := (isScalingSolution_iff_isConservedCurrent r).mp hr
  exact (isPosConservedCurrent_iff _).mpr ⟨hcons, hsep.invDistCurrent_pos⟩

/-- Every attractor solution induces a strictly positive conserved current $1 + 1 / r$. -/
theorem IsAttractorSolution.isPosConservedCurrent {r : V → Space3} (hr : IsAttractorSolution r) :
    IsPosConservedCurrent (attractorCurrent r) := by
  obtain ⟨hsep, hcons⟩ := (isAttractorSolution_iff_isConservedCurrent r).mp hr
  refine (isPosConservedCurrent_iff _).mpr ⟨hcons, fun a ↦ ?_⟩
  rw [attractorCurrent_def, denefCurrent_apply]
  exact add_pos zero_lt_one (hsep.invDistCurrent_pos a)

/-- Scaling solutions are preserved under nonzero scalar dilation of all centers. -/
theorem IsScalingSolution.smul_of_ne_zero {r : V → Space3} (hr : IsScalingSolution r) {c : ℝ}
    (hc : c ≠ 0) : IsScalingSolution (fun i ↦ c • r i) := by
  rw [isScalingSolution_iff, isDenefSolution_iff] at hr ⊢
  refine ⟨fun a h ↦ hr.1 a ((smul_right_inj hc).mp h), ?_⟩
  have hcur : invDistCurrent (fun i ↦ c • r i) = (|c|⁻¹) • invDistCurrent r := by
    ext a
    simp only [invDistCurrent_apply, Pi.smul_apply, smul_eq_mul, arrowDist_apply, ← smul_sub,
      norm_smul, Real.norm_eq_abs]
    ring
  rw [hcur, map_smul, hr.2, neg_zero, smul_zero]

/-- Dilation invariance of scaling solutions under strictly positive rescaling $c > 0$. -/
theorem IsScalingSolution.smul {r : V → Space3} (hr : IsScalingSolution r) {c : ℝ}
    (hc : 0 < c) : IsScalingSolution (fun i ↦ c • r i) := hr.smul_of_ne_zero hc.ne'

end FiniteDenefEquations

private theorem card_sub_dsz {V : Type u} {κ : V → V → ℤ} (hskew : ∀ x y : V, κ x y = -κ y x)
    (i j : V) : ((κ i j).toNat : ℝ) - ((κ j i).toNat : ℝ) = (κ i j : ℝ) := by
  have h := DSZCenter.card_hom_sub_card_hom hskew ⟨i⟩ ⟨j⟩
  simp only [DSZCenter.card_hom] at h; exact_mod_cast h

/-- For a skew-symmetric Dirac pairing $\kappa : V \to V \to \mathbb{Z}$ and an injective map
$r : \mathrm{DSZCenter}\,\kappa \to \mathbb{R}^3$, Denef's equations on `DSZCenter κ` coincide
with $\sum_{j \neq i} \kappa_{ij} / \|\vec{r}_i - \vec{r}_j\| = \zeta_i$. -/
theorem isDenefSolution_dsz_iff {V : Type u} [Fintype V] [DecidableEq V]
    {κ : V → V → ℤ} (hskew : ∀ x y : V, κ x y = -κ y x)
    (ζ : DSZCenter κ → ℝ) {r : DSZCenter κ → Space3} (hr : Function.Injective r) :
    IsDenefSolution ζ r ↔
      ∀ i : V, (∑ j ∈ Finset.univ.erase i, (κ i j : ℝ) / ‖r ⟨i⟩ - r ⟨j⟩‖) = ζ ⟨i⟩ := by
  have hsep := Function.Injective.isSeparatedOnArrows hr (DSZCenter.isLoopless hskew)
  have hfor : ∀ P : DSZCenter κ → Prop, (∀ x, P x) ↔ ∀ i : V, P ⟨i⟩ :=
    fun _ ↦ ⟨fun h i ↦ h ⟨i⟩, fun h ⟨i⟩ ↦ h i⟩
  rw [isDenefSolution_iff_sum, and_iff_right hsep, hfor]; refine forall_congr' fun i ↦ ?_
  rw [sum_total_left_eq (⟨i⟩ : DSZCenter κ) (fun u v ↦ 1 / ‖r u - r v‖),
    sum_total_right_eq (⟨i⟩ : DSZCenter κ) (fun u v ↦ 1 / ‖r u - r v‖)]
  simp only [DSZCenter.card_hom]
  rw [← Equiv.sum_comp (DSZCenter.equiv κ).symm, ← Equiv.sum_comp (DSZCenter.equiv κ).symm,
    ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  dsimp only [DSZCenter.equiv_symm_apply]; rw [sub_self, zero_add]
  have hsum : (∑ j ∈ Finset.univ.erase i,
      (((κ i j).toNat : ℝ) * (1 / ‖r ⟨i⟩ - r ⟨j⟩‖) -
        ((κ j i).toNat : ℝ) * (1 / ‖r ⟨j⟩ - r ⟨i⟩‖))) =
      ∑ j ∈ Finset.univ.erase i, (κ i j : ℝ) / ‖r ⟨i⟩ - r ⟨j⟩‖ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_sub_rev (r ⟨j⟩) (r ⟨i⟩), ← card_sub_dsz hskew i j]; ring
  rw [hsum]

/-- On `DSZCenter κ` for skew-symmetric $\kappa$, `attractorZeta` evaluates to
$-\sum_{j \neq i} \kappa_{ij}$. -/
theorem attractorZeta_dsz {V : Type u} [Fintype V] [DecidableEq V]
    {κ : V → V → ℤ} (hskew : ∀ x y : V, κ x y = -κ y x) (i : V) :
    attractorZeta (DSZCenter κ) ⟨i⟩ = -∑ j ∈ Finset.univ.erase i, (κ i j : ℝ) := by
  rw [attractorZeta_apply, sum_total_right_eq (⟨i⟩ : DSZCenter κ) (fun _ _ ↦ 1),
    sum_total_left_eq (⟨i⟩ : DSZCenter κ) (fun _ _ ↦ 1)]
  simp only [DSZCenter.card_hom, mul_one]
  rw [← Equiv.sum_comp (DSZCenter.equiv κ).symm, ← Equiv.sum_comp (DSZCenter.equiv κ).symm,
    ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  dsimp only [DSZCenter.equiv_symm_apply]; rw [sub_self, zero_add, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by linarith [card_sub_dsz hskew i j]

/-! ### 2. Strong Connectivity (Proposition 2.1) and Block-Cut Gluing (Eq. 2.7) -/

private def treeWalkSum {W : Type*} {G : SimpleGraph W} {E : Type*} [AddCommGroup E]
    (w : W → W → E) : ∀ {u v : W}, G.Walk u v → E
  | _, _, .nil => 0
  | x, _, .cons (v := y) _ q => w x y + treeWalkSum w q

private theorem treeWalkSum_append {W : Type*} {G : SimpleGraph W} {E : Type*} [AddCommGroup E]
    (w : W → W → E) {x y z : W} (p : G.Walk x y) (q : G.Walk y z) :
    treeWalkSum w (p.append q) = treeWalkSum w p + treeWalkSum w q := by
  induction p with
  | nil => simp [treeWalkSum]
  | cons _ _ ih => simp only [SimpleGraph.Walk.cons_append, treeWalkSum, ih, add_assoc]

private theorem treeWalkSum_concat {W : Type*} {G : SimpleGraph W} {E : Type*} [AddCommGroup E]
    (w : W → W → E) {x y z : W} (p : G.Walk x y) (hadj : G.Adj y z) :
    treeWalkSum w (p.concat hadj) = treeWalkSum w p + w y z := by
  rw [SimpleGraph.Walk.concat_eq_append, treeWalkSum_append]; simp [treeWalkSum]

private noncomputable def treePotential {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (x₀ : W) {E : Type*} [AddCommGroup E] (w : W → W → E) (x : W) : E :=
  treeWalkSum w (hT.existsUnique_path x₀ x).choose

private theorem treePotential_root {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (x₀ : W) {E : Type*} [AddCommGroup E] (w : W → W → E) :
    treePotential hT x₀ w x₀ = 0 := by
  have hnil : (hT.existsUnique_path x₀ x₀).choose = .nil :=
    (hT.existsUnique_path x₀ x₀).unique
      (hT.existsUnique_path x₀ x₀).choose_spec.1 SimpleGraph.Walk.IsPath.nil
  rw [treePotential, hnil, treeWalkSum]

private theorem treePotential_sub_eq {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (x₀ : W) {E : Type*} [AddCommGroup E] {w : W → W → E}
    (hw : ∀ {a b : W}, T.Adj a b → w b a = -w a b) {x y : W} (hadj : T.Adj x y) :
    treePotential hT x₀ w y - treePotential hT x₀ w x = w x y := by
  classical
  let px := (hT.existsUnique_path x₀ x).choose
  have hpx : px.IsPath := (hT.existsUnique_path x₀ x).choose_spec.1
  let py := (hT.existsUnique_path x₀ y).choose
  have hpy : py.IsPath := (hT.existsUnique_path x₀ y).choose_spec.1
  change treeWalkSum w py - treeWalkSum w px = w x y
  by_cases hy : y ∈ px.support
  · let q₁ := px.takeUntil y hy; let q₂ := px.dropUntil y hy
    have hq₁_eq : q₁ = py := (hT.existsUnique_path x₀ y).unique (hpx.takeUntil hy) hpy
    have he_path : (SimpleGraph.Walk.cons hadj.symm .nil).IsPath := by
      simp [SimpleGraph.Walk.cons_isPath_iff, hadj.symm.ne]
    have hq₂_eq : q₂ = SimpleGraph.Walk.cons hadj.symm .nil :=
      (hT.existsUnique_path y x).unique (hpx.dropUntil hy) he_path
    have hpx_eq : px = py.concat hadj.symm := by
      rw [← px.take_spec hy]; change q₁.append q₂ = py.concat hadj.symm
      rw [hq₁_eq, hq₂_eq, SimpleGraph.Walk.concat_eq_append]
    rw [hpx_eq, treeWalkSum_concat, hw hadj]; abel
  · have hcat_path : (px.concat hadj).IsPath := SimpleGraph.Walk.IsPath.mk' (by
      rw [px.support_concat, ← List.concat_eq_append, List.nodup_concat]
      exact ⟨hy, hpx.support_nodup⟩)
    rw [(hT.existsUnique_path x₀ y).unique hpy hcat_path, treeWalkSum_concat]; abel

private theorem eq_treePotential_of_sub_eq {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (x₀ : W) {E : Type*} [AddCommGroup E] {w : W → W → E}
    (hw : ∀ {a b : W}, T.Adj a b → w b a = -w a b) {U : W → E}
    (hU₀ : U x₀ = 0) (hU : ∀ {a b : W}, T.Adj a b → U b - U a = w a b) :
    U = treePotential hT x₀ w := by
  have hwalk : ∀ {u v : W} (p : T.Walk u v),
      U v - U u = treePotential hT x₀ w v - treePotential hT x₀ w u := by
    intro u v p; induction p with
    | nil => simp
    | @cons a b c hadj _ ih =>
      have h₁ : U c - U a = (U c - U b) + (U b - U a) := by abel
      have h₂ : treePotential hT x₀ w c - treePotential hT x₀ w a =
          (treePotential hT x₀ w c - treePotential hT x₀ w b) +
            (treePotential hT x₀ w b - treePotential hT x₀ w a) := by abel
      rw [h₁, h₂, ih, hU hadj, treePotential_sub_eq hT x₀ hw hadj]
  ext x; have hx := hwalk (hT.existsUnique_path x₀ x).choose
  rw [hU₀, treePotential_root, sub_zero, sub_zero] at hx; exact hx

private abbrev BlockV (V : Type u) [Quiver.{v} V] :=
  (TauCeti.Quiver.underlyingGraph V).BlockVertex
private abbrev BlockCutV (V : Type u) [Quiver.{v} V] :=
  (TauCeti.Quiver.underlyingGraph V).BlockCutVertex
private noncomputable def chosenBlockOfVertex {V : Type u} [Quiver.{v} V] (v : V) :
    BlockV V :=
  ⟨((TauCeti.Quiver.underlyingGraph V).exists_isBlock_mem v).choose,
    ((TauCeti.Quiver.underlyingGraph V).exists_isBlock_mem v).choose_spec.1⟩
private theorem mem_chosenBlockOfVertex {V : Type u} [Quiver.{v} V] (v : V) :
    v ∈ (chosenBlockOfVertex v).val :=
  ((TauCeti.Quiver.underlyingGraph V).exists_isBlock_mem v).choose_spec.2
private noncomputable def blockBasePt {V : Type u} [Quiver.{v} V] (b : BlockV V) : b.val :=
  Classical.choice b.2.nonempty.to_subtype

section ModuliAndBlockGluing
variable {V : Type u} [Quiver.{v} V] [Fintype V] [∀ a b : V, Fintype (a ⟶ b)]

/-- Any weakly connected finite quiver admitting a scaling solution is strongly connected. -/
theorem isStronglyConnected_of_isScalingSolution (hconn : IsWeaklyConnected V)
    {r : V → Space3} (hr : IsScalingSolution r) : IsStronglyConnected V :=
  isStronglyConnected_of_isPosConservedCurrent hconn hr.isPosConservedCurrent

/-- Any weakly connected finite quiver admitting an attractor solution is strongly connected. -/
theorem isStronglyConnected_of_isAttractorSolution (hconn : IsWeaklyConnected V)
    {r : V → Space3} (hr : IsAttractorSolution r) : IsStronglyConnected V :=
  isStronglyConnected_of_isPosConservedCurrent hconn hr.isPosConservedCurrent

variable (V) in
/-- Solutions $r : V \to \mathbb{R}^3$ to Denef's equations on `V` at stability $\zeta$. -/
@[expose] def DenefSolution (ζ : V → ℝ) : Type u := {r : V → Space3 // IsDenefSolution ζ r}

private abbrev solPos {ζ : V → ℝ} (r : DenefSolution V ζ) : V → Space3 := r.1

variable (V) in
/-- Overall $\mathbb{R}^3$-translation equivalence relation on `DenefSolution V ζ`. -/
def denefTranslationSetoid (ζ : V → ℝ) : Setoid (DenefSolution V ζ) where
  r r₁ r₂ := ∃ t : Space3, ∀ i : V, r₂.1 i = r₁.1 i + t
  iseqv := {
    refl := fun r ↦ ⟨0, fun i ↦ (add_zero (r.1 i)).symm⟩
    symm := fun {_ _} ⟨t, ht⟩ ↦ ⟨-t, fun i ↦ by rw [ht i, add_neg_cancel_right]⟩
    trans := fun {_ _ _} ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ↦
      ⟨t₁ + t₂, fun i ↦ by rw [ht₂ i, ht₁ i, add_assoc]⟩ }

variable (V) in
/-- Moduli space $S_Q^\zeta$ of Denef solutions modulo overall $\mathbb{R}^3$ translations. -/
def DenefQuotient (ζ : V → ℝ) : Type u := Quotient (denefTranslationSetoid V ζ)
variable (V) in
/-- Moduli space $S_Q^0$ of scaling solutions modulo overall $\mathbb{R}^3$ translations. -/
abbrev ScalingQuotient : Type u := DenefQuotient V 0
variable (V) in
/-- Moduli space $S_Q^\star$ of attractor solutions modulo overall $\mathbb{R}^3$ translations. -/
abbrev AttractorQuotient : Type u := DenefQuotient V (attractorZeta V)

private noncomputable def relPos {ζ : V → ℝ} (q : DenefQuotient V ζ) (x y : V) : Space3 :=
  Quotient.liftOn q (fun r : DenefSolution V ζ ↦ solPos r x - solPos r y) fun r₁ r₂ ⟨t, ht⟩ ↦ by
    change r₁.1 x - r₁.1 y = r₂.1 x - r₂.1 y; rw [ht x, ht y, add_sub_add_right_eq_sub]
private theorem relPos_mk {ζ : V → ℝ} (r : DenefSolution V ζ) (x y : V) :
    relPos (Quotient.mk (denefTranslationSetoid V ζ) r) x y = solPos r x - solPos r y := rfl
private theorem relPos_swap {ζ : V → ℝ} (q : DenefQuotient V ζ) (x y : V) :
    relPos q y x = -relPos q x y :=
  Quotient.inductionOn q fun r ↦ (neg_sub (solPos r x) (solPos r y)).symm

/-- Transport equivalence between `DenefQuotient V ζ₁` and `DenefQuotient V ζ₂` for `ζ₁ = ζ₂`. -/
def denefQuotientCongr {ζ₁ ζ₂ : V → ℝ} (h : ζ₁ = ζ₂) :
    DenefQuotient V ζ₁ ≃ DenefQuotient V ζ₂ := h ▸ Equiv.refl _

/-- On a finite loopless quiver, $r$ solves Denef's equations for $\partial_1(\chi)$ iff its
restriction to each biconnected block $b$ solves Denef's equations for $\partial_1(\chi|_b)$. -/
theorem isDenefSolution_iff_forall_block (hloop : IsLoopless V) (χ : Total V → ℝ)
    (r : V → Space3) :
    IsDenefSolution (boundaryMap₁ V χ) r ↔
      ∀ b : (TauCeti.Quiver.underlyingGraph V).BlockVertex,
        IsDenefSolution (boundaryMap₁ b.val (restrictCurrent b χ)) (fun x : b.val ↦ r x.1) := by
  have hsep : IsSeparatedOnArrows r ↔
      ∀ b : BlockV V, IsSeparatedOnArrows (fun x : b.val ↦ r x.1) := by
    refine ⟨fun hr b a ↦ hr ((subtypeIncl (· ∈ b.val)).mapTotal a), fun hall a ↦ ?_⟩
    let s := totalEquivSigmaBlockArrows hloop a
    have ha := (totalEquivSigmaBlockArrows hloop).symm_apply_apply a
    rw [totalEquivSigmaBlockArrows_symm_apply] at ha; rw [← ha]; exact hall s.1 s.2
  rw [isDenefSolution_iff_isConservedCurrent rfl, hsep,
    isConservedCurrent_iff_forall_block hloop, ← forall_and]
  exact forall_congr' fun _ ↦ by rw [isDenefSolution_iff_isConservedCurrent rfl]; rfl

/-- Restriction of a global Denef solution on `V` to a biconnected component `b`. -/
noncomputable def restrictDenefSolution (hloop : IsLoopless V) (χ : Total V → ℝ)
    (b : (TauCeti.Quiver.underlyingGraph V).BlockVertex)
    (r : DenefSolution V (boundaryMap₁ V χ)) :
    DenefSolution b.val (boundaryMap₁ b.val (restrictCurrent b χ)) :=
  ⟨fun x ↦ r.1 x.1, (isDenefSolution_iff_forall_block hloop χ r.1).mp r.2 b⟩

/-- Restriction of a translation class in `DenefQuotient` to a biconnected component `b`. -/
noncomputable def restrictDenefQuotient (hloop : IsLoopless V) (χ : Total V → ℝ)
    (b : (TauCeti.Quiver.underlyingGraph V).BlockVertex) :
    DenefQuotient V (boundaryMap₁ V χ) →
      DenefQuotient b.val (boundaryMap₁ b.val (restrictCurrent b χ)) :=
  Quotient.map (restrictDenefSolution hloop χ b) fun _ _ ⟨t, ht⟩ ↦ ⟨t, fun x ↦ ht x.1⟩

private noncomputable def blockCutWeight (χ : Total V → ℝ)
    (q : ∀ b : BlockV V, DenefQuotient b.val (boundaryMap₁ b.val (restrictCurrent b χ))) :
    BlockCutV V → BlockCutV V → Space3
  | .inl b, .inr c =>
    let _ := Classical.propDecidable ((c : V) ∈ b.val)
    if hc : (c : V) ∈ b.val then relPos (q b) ⟨c.1, hc⟩ (blockBasePt b) else 0
  | .inr c, .inl b =>
    let _ := Classical.propDecidable ((c : V) ∈ b.val)
    if hc : (c : V) ∈ b.val then relPos (q b) (blockBasePt b) ⟨c.1, hc⟩ else 0
  | _, _ => 0

private theorem blockCutWeight_antisymm (χ : Total V → ℝ)
    (q : ∀ b : BlockV V, DenefQuotient b.val (boundaryMap₁ b.val (restrictCurrent b χ)))
    {x y : BlockCutV V} (_ : (TauCeti.Quiver.underlyingGraph V).blockCutGraph.Adj x y) :
    blockCutWeight χ q y x = -blockCutWeight χ q x y := by
  rcases x with b | c <;> rcases y with b' | c' <;> dsimp only [blockCutWeight]
  · simp
  · by_cases hc : (c' : V) ∈ b.val
    · simp only [hc, ↓reduceDIte]; exact relPos_swap (q b) _ _
    · simp [hc]
  · by_cases hc : (c : V) ∈ b'.val
    · simp only [hc, ↓reduceDIte]; exact relPos_swap (q b') _ _
    · simp [hc]
  · simp

private noncomputable def gluedBlockPos (hconn : IsWeaklyConnected V) (b₀ : BlockV V)
    (χ : Total V → ℝ)
    (q : ∀ b : BlockV V, DenefQuotient b.val (boundaryMap₁ b.val (restrictCurrent b χ)))
    (v : V) : Space3 :=
  let bv := chosenBlockOfVertex v
  treePotential hconn.blockCutGraph_isTree (.inl b₀) (blockCutWeight χ q) (.inl bv) +
    relPos (q bv) ⟨v, mem_chosenBlockOfVertex v⟩ (blockBasePt bv)

private theorem gluedBlockPos_on_block (hconn : IsWeaklyConnected V) (b₀ b : BlockV V)
    (χ : Total V → ℝ)
    (q : ∀ b' : BlockV V, DenefQuotient b'.val (boundaryMap₁ b'.val (restrictCurrent b' χ)))
    {v : V} (hv : v ∈ b.val) :
    gluedBlockPos hconn b₀ χ q v =
      treePotential hconn.blockCutGraph_isTree (.inl b₀) (blockCutWeight χ q) (.inl b) +
        relPos (q b) ⟨v, hv⟩ (blockBasePt b) := by
  let hT := hconn.blockCutGraph_isTree
  let U := treePotential hT (.inl b₀) (blockCutWeight χ q)
  have h_eq : ∀ (b₁ : BlockV V) (hb₁ : v ∈ b₁.val), b₁ = b →
      U (.inl b₁) + relPos (q b₁) ⟨v, hb₁⟩ (blockBasePt b₁) =
        U (.inl b) + relPos (q b) ⟨v, hv⟩ (blockBasePt b) := by rintro b₁ hb₁ rfl; rfl
  rcases eq_or_ne (chosenBlockOfVertex v) b with hbe | hbe
  · exact h_eq (chosenBlockOfVertex v) (mem_chosenBlockOfVertex v) hbe
  · let bv := chosenBlockOfVertex v; have hbv : v ∈ bv.val := mem_chosenBlockOfVertex v
    let c : (TauCeti.Quiver.underlyingGraph V).CutVertex :=
      ⟨v, bv.2.isCutVertex_of_ne b.2 (fun h ↦ hbe (Subtype.ext h)) hbv hv⟩
    have hcut : ∀ (b₁ : BlockV V) (hb₁ : v ∈ b₁.val),
        U (.inl b₁) + relPos (q b₁) ⟨v, hb₁⟩ (blockBasePt b₁) = U (.inr c) := fun b₁ hb₁ ↦ by
      have hU := treePotential_sub_eq hT (.inl b₀) (blockCutWeight_antisymm χ q)
        ((SimpleGraph.blockCutGraph_adj_block_cutVertex _ b₁ c).mpr hb₁)
      change U (.inr c) - U (.inl b₁) = blockCutWeight χ q (.inl b₁) (.inr c) at hU
      dsimp only [blockCutWeight] at hU; simp only [c, hb₁, ↓reduceDIte] at hU; rw [← hU]; abel
    exact (hcut bv hbv).trans (hcut b hv).symm

/-- Bijectivity of the block-restriction map on `DenefQuotient V (boundaryMap₁ V χ)`. -/
theorem restrictDenefQuotient_bijective (hconn : IsWeaklyConnected V) (hloop : IsLoopless V)
    (χ : Total V → ℝ) :
    Function.Bijective (fun (z : DenefQuotient V (boundaryMap₁ V χ))
      (b : (TauCeti.Quiver.underlyingGraph V).BlockVertex) ↦
        restrictDenefQuotient hloop χ b z) := by
  let b₀ := chosenBlockOfVertex (Classical.choice (isWeaklyConnected_def V ▸ hconn).nonempty)
  have hsol : ∀ q : (∀ b : BlockV V,
      DenefQuotient b.val (boundaryMap₁ b.val (restrictCurrent b χ))),
      IsDenefSolution (boundaryMap₁ V χ) (gluedBlockPos hconn b₀ χ q) := by
    intro q; rw [isDenefSolution_iff_forall_block hloop χ]; intro b
    let rb := Quotient.out (q b)
    have hrb_eq : Quotient.mk (denefTranslationSetoid b.val _) rb = q b := Quotient.out_eq (q b)
    let tb := treePotential hconn.blockCutGraph_isTree (.inl b₀) (blockCutWeight χ q) (.inl b) -
      solPos rb (blockBasePt b)
    have hfun : (fun x : b.val ↦ gluedBlockPos hconn b₀ χ q x.1) =
        fun x : b.val ↦ solPos rb x + tb := by
      funext x; rw [gluedBlockPos_on_block hconn b₀ b χ q x.2, ← hrb_eq, relPos_mk]
      dsimp only [tb]; abel
    rw [hfun]; exact rb.2.add_const tb
  let g : (∀ b : BlockV V, DenefQuotient b.val (boundaryMap₁ b.val (restrictCurrent b χ))) →
      DenefQuotient V (boundaryMap₁ V χ) :=
    fun q ↦ Quotient.mk _ ⟨gluedBlockPos hconn b₀ χ q, hsol q⟩
  have hleft : Function.LeftInverse g (fun z b ↦ restrictDenefQuotient hloop χ b z) := fun z ↦
    Quotient.inductionOn z fun r ↦ by
      let q : ∀ b : BlockV V, DenefQuotient b.val (boundaryMap₁ b.val (restrictCurrent b χ)) :=
        fun b ↦ Quotient.mk (denefTranslationSetoid b.val _) (restrictDenefSolution hloop χ b r)
      let Ur : BlockCutV V → Space3
        | .inl b => solPos r (blockBasePt b).1 - solPos r (blockBasePt b₀).1
        | .inr c => solPos r c.1 - solPos r (blockBasePt b₀).1
      have hUr_eq : Ur = treePotential hconn.blockCutGraph_isTree (.inl b₀)
          (blockCutWeight χ q) := by
        refine eq_treePotential_of_sub_eq hconn.blockCutGraph_isTree (.inl b₀)
          (blockCutWeight_antisymm χ q) (sub_self _) ?_
        rintro (b | c) (b' | c') hadj
        · exact (SimpleGraph.not_blockCutGraph_adj_block_block _ b b' hadj).elim
        · have hc : (c' : V) ∈ b.val :=
            (SimpleGraph.blockCutGraph_adj_block_cutVertex _ b c').mp hadj
          dsimp only [Ur, blockCutWeight]; simp only [hc, ↓reduceDIte]
          change _ = solPos r c'.1 - solPos r (blockBasePt b).1; abel
        · have hc : (c : V) ∈ b'.val :=
            (SimpleGraph.blockCutGraph_adj_cutVertex_block _ c b').mp hadj
          dsimp only [Ur, blockCutWeight]; simp only [hc, ↓reduceDIte]
          change _ = solPos r (blockBasePt b').1 - solPos r c.1; abel
        · exact (SimpleGraph.not_blockCutGraph_adj_cutVertex_cutVertex _ c c' hadj).elim
      apply Quotient.sound; refine ⟨solPos r (blockBasePt b₀).1, fun v ↦ ?_⟩
      change solPos r v = gluedBlockPos hconn b₀ χ q v + solPos r (blockBasePt b₀).1
      dsimp only [gluedBlockPos]; rw [← hUr_eq]
      change solPos r v = (solPos r (blockBasePt (chosenBlockOfVertex v)).1 -
        solPos r (blockBasePt b₀).1 + (solPos r v -
        solPos r (blockBasePt (chosenBlockOfVertex v)).1)) + solPos r (blockBasePt b₀).1
      abel
  have hright : Function.RightInverse g (fun z b ↦ restrictDenefQuotient hloop χ b z) :=
    fun q ↦ funext fun b ↦ by
      let rb := Quotient.out (q b)
      have hrb_eq : Quotient.mk (denefTranslationSetoid b.val _) rb = q b := Quotient.out_eq (q b)
      let tb := solPos rb (blockBasePt b) -
        treePotential hconn.blockCutGraph_isTree (.inl b₀) (blockCutWeight χ q) (.inl b)
      rw [← hrb_eq]; apply Quotient.sound; refine ⟨tb, fun x ↦ ?_⟩
      change solPos rb x = gluedBlockPos hconn b₀ χ q x.1 + tb
      rw [gluedBlockPos_on_block hconn b₀ b χ q x.2, ← hrb_eq, relPos_mk]; dsimp only [tb]; abel
  exact ⟨hleft.injective, hright.surjective⟩

/-- Canonical block-gluing bijection $S_Q^\zeta \simeq \prod_{b \in B} S_{Q^b}^{\zeta^b}$ on any
finite weakly connected loopless quiver for $\zeta = \partial_1(\chi)$. -/
noncomputable def denefQuotientEquivPiBlock (hconn : IsWeaklyConnected V) (hloop : IsLoopless V)
    (χ : Total V → ℝ) :
    DenefQuotient V (boundaryMap₁ V χ) ≃
      ∀ b : (TauCeti.Quiver.underlyingGraph V).BlockVertex,
        DenefQuotient b.val (boundaryMap₁ b.val (restrictCurrent b χ)) :=
  Equiv.ofBijective (fun z b ↦ restrictDenefQuotient hloop χ b z)
    (restrictDenefQuotient_bijective hconn hloop χ)

/-- Canonical block-gluing bijection $S_Q^0 \simeq \prod_{b \in B} S_{Q^b}^0$ for scaling
solutions on a finite weakly connected loopless quiver. -/
noncomputable def scalingQuotientEquivPiBlock (hconn : IsWeaklyConnected V)
    (hloop : IsLoopless V) :
    ScalingQuotient V ≃
      ∀ b : (TauCeti.Quiver.underlyingGraph V).BlockVertex, ScalingQuotient b.val :=
  (denefQuotientCongr (map_zero (boundaryMap₁ V)).symm).trans <|
    (denefQuotientEquivPiBlock hconn hloop 0).trans <|
      Equiv.piCongrRight fun b ↦
        denefQuotientCongr (by rw [restrictCurrent_zero, map_zero])

/-- Canonical block-gluing bijection $S_Q^\star \simeq \prod_{b \in B} S_{Q^b}^\star$ for
attractor solutions on a finite weakly connected loopless quiver. -/
noncomputable def attractorQuotientEquivPiBlock (hconn : IsWeaklyConnected V)
    (hloop : IsLoopless V) :
    AttractorQuotient V ≃
      ∀ b : (TauCeti.Quiver.underlyingGraph V).BlockVertex, AttractorQuotient b.val :=
  denefQuotientEquivPiBlock hconn hloop (fun _ ↦ 1)

end ModuliAndBlockGluing

/-- Restricting the unit background current to any block `b` recovers `attractorZeta b.val`. -/
theorem boundaryMap₁_restrictCurrent_one {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Fintype (a ⟶ b)] (b : (TauCeti.Quiver.underlyingGraph V).BlockVertex) :
    boundaryMap₁ b.val (restrictCurrent b (fun _ ↦ 1)) = attractorZeta b.val := by rfl

/-! ### 3. Totally Abelianized Quiver $Q^d$ and Non-Abelian Solutions (Section 2.5) -/

/-- A node $(i, k)$ of the totally Abelianized quiver $Q^d$ attached to $d : V \to \mathbb{N}$. -/
@[ext]
structure AbelianizedNode (V : Type u) (d : V → ℕ) : Type u where
  /-- Underlying node in the base quiver `V`. -/
  node : V
  /-- Copy index in `Fin (d node)`. -/
  copy : Fin (d node)

namespace AbelianizedNode

/-- Canonical bijection between `AbelianizedNode V d` and `Σ i : V, Fin (d i)`. -/
@[expose] def equivSigma (V : Type u) (d : V → ℕ) : AbelianizedNode V d ≃ Σ i : V, Fin (d i) :=
  ⟨fun x ↦ ⟨x.node, x.copy⟩, fun s ↦ ⟨s.1, s.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `(AbelianizedNode.equivSigma V d).symm`. -/
@[simp, grind =] theorem equivSigma_symm_apply (V : Type u) (d : V → ℕ) (s : Σ i : V, Fin (d i)) :
    (equivSigma V d).symm s = ⟨s.1, s.2⟩ := rfl
end AbelianizedNode

/-- Decidable equality on `AbelianizedNode V d`. -/
@[expose, instance_reducible]
def AbelianizedNode.instDecidableEq {V : Type u} [DecidableEq V] (d : V → ℕ) :
    DecidableEq (AbelianizedNode V d) := Equiv.decidableEq (AbelianizedNode.equivSigma V d)
/-- Finiteness of `AbelianizedNode V d` on any finite base quiver `V`. -/
@[instance_reducible]
def AbelianizedNode.instFintype {V : Type u} [Fintype V] (d : V → ℕ) :
    Fintype (AbelianizedNode V d) :=
  Fintype.ofEquiv (Σ i : V, Fin (d i)) (AbelianizedNode.equivSigma V d).symm
/-- Quiver structure on `AbelianizedNode V d` with arrows induced by base arrows in `V`. -/
@[expose, instance_reducible]
def AbelianizedNode.instQuiver {V : Type u} [Quiver.{v} V] (d : V → ℕ) :
    Quiver.{v} (AbelianizedNode V d) where Hom x y := x.node ⟶ y.node

scoped[Papers.arxiv_2110_06652] attribute [instance]
  AbelianizedNode.instDecidableEq AbelianizedNode.instFintype AbelianizedNode.instQuiver

/-- Finiteness of hom-types on `AbelianizedNode V d`. -/
@[expose, instance_reducible]
def AbelianizedNode.instFintypeHom {V : Type u} [Quiver.{v} V] [∀ a b : V, Fintype (a ⟶ b)]
    (d : V → ℕ) (x y : AbelianizedNode V d) : Fintype (x ⟶ y) :=
  inferInstanceAs (Fintype (x.node ⟶ y.node))
/-- Decidable equality on hom-types of `AbelianizedNode V d`. -/
@[instance_reducible]
def AbelianizedNode.instDecidableEqHom {V : Type u} [Quiver.{v} V] [∀ a b : V, DecidableEq (a ⟶ b)]
    (d : V → ℕ) (x y : AbelianizedNode V d) : DecidableEq (x ⟶ y) :=
  inferInstanceAs (DecidableEq (x.node ⟶ y.node))

scoped[Papers.arxiv_2110_06652] attribute [instance]
  AbelianizedNode.instFintypeHom AbelianizedNode.instDecidableEqHom

section AbelianizedBasic

variable {V : Type u} [Quiver.{v} V]

variable (V) in
/-- Canonical projection prefunctor $p : Q^d \to Q$ forgetting the copy index. -/
@[expose] def abelianizedProj (d : V → ℕ) : AbelianizedNode V d ⥤q V :=
  { obj x := x.node, map f := f }
/-- Action of `abelianizedProj` on nodes. -/
@[simp, grind =] theorem abelianizedProj_obj (V : Type u) [Quiver.{v} V] (d : V → ℕ)
    (x : AbelianizedNode V d) : (abelianizedProj V d).obj x = x.node := rfl
/-- Action of `abelianizedProj` on arrows. -/
@[simp, grind =] theorem abelianizedProj_map (V : Type u) [Quiver.{v} V] (d : V → ℕ)
    {x y : AbelianizedNode V d} (f : x ⟶ y) : (abelianizedProj V d).map f = f := rfl
/-- Action of `abelianizedProj` on bundled arrows. -/
@[simp, grind =] theorem mapTotal_abelianizedProj (V : Type u) [Quiver.{v} V] (d : V → ℕ)
    (a : Total (AbelianizedNode V d)) :
    (abelianizedProj V d).mapTotal a = ⟨a.left.node, a.right.node, a.hom⟩ := rfl

variable (V) in
/-- Canonical bijection identifying bundled arrows of `AbelianizedNode V d` with triples
$(a, k, k')$ for $a \in \mathrm{Total}\,V$. -/
@[expose] def totalAbelianizedEquiv (d : V → ℕ) :
    Total (AbelianizedNode V d) ≃ Σ a : Total V, Fin (d a.left) × Fin (d a.right) :=
  ⟨fun e ↦ ⟨⟨e.left.node, e.right.node, e.hom⟩, (e.left.copy, e.right.copy)⟩,
    fun s ↦ ⟨⟨s.1.left, s.2.1⟩, ⟨s.1.right, s.2.2⟩, s.1.hom⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The totally Abelianized quiver of a loopless quiver is loopless. -/
theorem IsLoopless.abelianized {d : V → ℕ} (h : IsLoopless V) :
    IsLoopless (AbelianizedNode V d) := fun x ↦ h x.node
/-- The totally Abelianized quiver of an antisymmetric quiver is antisymmetric. -/
theorem IsAntisymmetricQuiver.abelianized {d : V → ℕ} (h : IsAntisymmetricQuiver V) :
    IsAntisymmetricQuiver (AbelianizedNode V d) := fun x y hxy ↦ h x.node y.node hxy

end AbelianizedBasic

/-- The number of nodes of `AbelianizedNode V d` equals $\sum_{i \in V} d_i$. -/
@[simp] theorem card_abelianizedNode {V : Type u} [Fintype V] (d : V → ℕ) :
    Fintype.card (AbelianizedNode V d) = ∑ i : V, d i := by
  rw [Fintype.card_congr (AbelianizedNode.equivSigma V d), Fintype.card_sigma]; simp

/-- Bundled arrow count of `AbelianizedNode V d` as $\sum_{a \in Q_1} d_{s(a)} d_{t(a)}$. -/
@[simp] theorem card_total_abelianized {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (d : V → ℕ) :
    Fintype.card (Total (AbelianizedNode V d)) = ∑ a : Total V, d a.left * d a.right := by
  rw [Fintype.card_congr (totalAbelianizedEquiv V d), Fintype.card_sigma]
  simp [Fintype.card_prod]

/-- Pointwise formula for `attractorZeta` on `AbelianizedNode V d`. -/
theorem attractorZeta_abelianized {V : Type u} [Quiver.{v} V] [Fintype V] [DecidableEq V]
    [∀ a b : V, Fintype (a ⟶ b)] (d : V → ℕ) (x : AbelianizedNode V d) :
    attractorZeta (AbelianizedNode V d) x =
      (∑ a : Total V, if a.right = x.node then (d a.left : ℝ) else 0) -
        (∑ a : Total V, if a.left = x.node then (d a.right : ℝ) else 0) := by
  rw [attractorZeta_apply,
    sum_total_right_eq x (fun _ _ ↦ 1), sum_total_left_eq x (fun _ _ ↦ 1),
    sum_total_right_eq x.node (fun u _ ↦ (d u : ℝ)),
    sum_total_left_eq x.node (fun _ v ↦ (d v : ℝ)),
    ← Equiv.sum_comp (AbelianizedNode.equivSigma V d).symm,
    ← Equiv.sum_comp (AbelianizedNode.equivSigma V d).symm,
    ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_sigma]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · change (∑ _ : Fin (d j), (Fintype.card (j ⟶ x.node) : ℝ) * 1) = _; simp [mul_comm]
  · change (∑ _ : Fin (d j), (Fintype.card (x.node ⟶ j) : ℝ) * 1) = _; simp [mul_comm]

/-- Non-Abelian Denef equations on `AbelianizedNode (DSZCenter κ)` for skew-symmetric `κ`. -/
theorem isDenefSolution_abelianized_dsz_iff {V : Type u} [Fintype V] [DecidableEq V]
    {κ : V → V → ℤ} (hskew : ∀ x y : V, κ x y = -κ y x) (d : V → ℕ) (ζ : V → ℝ)
    (r : AbelianizedNode (DSZCenter κ) (fun x ↦ d x.val) → Space3) :
    IsDenefSolution (fun x ↦ ζ x.node.val) r ↔
      IsSeparatedOnArrows r ∧ ∀ (i : V) (k : Fin (d i)),
        (∑ j ∈ Finset.univ.erase i, ∑ k' : Fin (d j),
          (κ i j : ℝ) / ‖r ⟨⟨i⟩, k⟩ - r ⟨⟨j⟩, k'⟩‖) = ζ i := by
  let d' : DSZCenter κ → ℕ := fun x ↦ d x.val
  have hfor : ∀ P : AbelianizedNode (DSZCenter κ) d' → Prop,
      (∀ x, P x) ↔ ∀ (i : V) (k : Fin (d i)), P ⟨⟨i⟩, k⟩ :=
    fun _ ↦ ⟨fun h i k ↦ h ⟨⟨i⟩, k⟩, fun h ⟨⟨i⟩, k⟩ ↦ h i k⟩
  rw [isDenefSolution_iff_sum]; refine and_congr_right fun _ ↦ ?_; rw [hfor]
  refine forall_congr' fun i ↦ forall_congr' fun k ↦ ?_
  rw [sum_total_left_eq (⟨⟨i⟩, k⟩ : AbelianizedNode (DSZCenter κ) d') (fun u v ↦ 1 / ‖r u - r v‖),
    sum_total_right_eq (⟨⟨i⟩, k⟩ : AbelianizedNode (DSZCenter κ) d') (fun u v ↦ 1 / ‖r u - r v‖)]
  have hcardL : ∀ y : AbelianizedNode (DSZCenter κ) d',
      Fintype.card ((⟨⟨i⟩, k⟩ : AbelianizedNode (DSZCenter κ) d') ⟶ y) = (κ i y.node.val).toNat :=
    fun y ↦ DSZCenter.card_hom κ ⟨i⟩ y.node
  have hcardR : ∀ y : AbelianizedNode (DSZCenter κ) d',
      Fintype.card (y ⟶ (⟨⟨i⟩, k⟩ : AbelianizedNode (DSZCenter κ) d')) = (κ y.node.val i).toNat :=
    fun y ↦ DSZCenter.card_hom κ y.node ⟨i⟩
  simp_rw [hcardL, hcardR]
  let eqv : V ≃ DSZCenter κ := ⟨fun v ↦ ⟨v⟩, fun x ↦ x.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hii : (κ i i).toNat = 0 := by have := hskew i i; omega
  rw [← Equiv.sum_comp (AbelianizedNode.equivSigma (DSZCenter κ) d').symm,
    ← Equiv.sum_comp (AbelianizedNode.equivSigma (DSZCenter κ) d').symm,
    ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_sigma,
    ← Equiv.sum_comp eqv, ← Equiv.sum_comp eqv,
    ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  dsimp only [Function.comp_apply, AbelianizedNode.equivSigma_symm_apply, eqv, Equiv.coe_fn_mk,
    d']
  simp only [hii, CharP.cast_eq_zero, zero_mul, Finset.sum_const_zero, sub_self, zero_add]
  have hsum : (∑ j ∈ Finset.univ.erase i,
      ((∑ k' : Fin (d j), ((κ i j).toNat : ℝ) * (1 / ‖r ⟨⟨i⟩, k⟩ - r ⟨⟨j⟩, k'⟩‖)) -
      (∑ k' : Fin (d j), ((κ j i).toNat : ℝ) * (1 / ‖r ⟨⟨j⟩, k'⟩ - r ⟨⟨i⟩, k⟩‖)))) =
      ∑ j ∈ Finset.univ.erase i, ∑ k' : Fin (d j),
        (κ i j : ℝ) / ‖r ⟨⟨i⟩, k⟩ - r ⟨⟨j⟩, k'⟩‖ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [norm_sub_rev (r ⟨⟨j⟩, k'⟩) (r ⟨⟨i⟩, k⟩), ← card_sub_dsz hskew i j]; ring
  rw [hsum]

/-- Neutrality $\sum_{i \in V} d_i \zeta_i = 0$ for non-Abelian Denef solutions on $Q^d$. -/
theorem sum_mul_zeta_eq_zero_of_nonAbelian_denef {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ} {ζ : V → ℝ} {r : AbelianizedNode V d → Space3}
    (hr : IsDenefSolution (fun x : AbelianizedNode V d ↦ ζ x.node) r) :
    (∑ i : V, (d i : ℝ) * ζ i) = 0 := by
  have hsum := hr.sum_zeta_eq_zero
  rw [← Equiv.sum_comp (AbelianizedNode.equivSigma V d).symm, ← Finset.univ_sigma_univ,
    Finset.sum_sigma] at hsum
  simpa [Finset.sum_const, nsmul_eq_mul] using hsum

private def liftAbelianizedNode {V : Type u} {d : V → ℕ} (hd : ∀ i : V, 1 ≤ d i) (i : V) :
    AbelianizedNode V d := ⟨i, ⟨0, hd i⟩⟩

private def liftPosPath {V : Type u} [Quiver.{v} V] {d : V → ℕ} (hd : ∀ i : V, 1 ≤ d i) :
    ∀ {a b : V} (p : Path a b), p.length ≠ 0 → ∀ (ka : Fin (d a)) (kb : Fin (d b)),
      Path (⟨a, ka⟩ : AbelianizedNode V d) ⟨b, kb⟩
  | _, _, .nil, hne, _, _ => (hne rfl).elim
  | a, b, .cons (b := c) q e, _, ka, kb => by
    by_cases hq : q.length = 0
    · obtain rfl := q.eq_of_length_zero hq
      exact Quiver.Hom.toPath (V := AbelianizedNode V d) (a := ⟨a, ka⟩) (b := ⟨b, kb⟩) e
    · exact Path.cons (b := (⟨c, ⟨0, hd c⟩⟩ : AbelianizedNode V d))
        (c := ⟨b, kb⟩) (liftPosPath hd q hq ka ⟨0, hd c⟩) e

section ConnectivityAbelianized
variable {V : Type u} [Quiver.{v} V] {d : V → ℕ}

/-- Weak connectivity of `AbelianizedNode V d` implies weak connectivity of `V` ($d_i \ge 1$). -/
theorem isWeaklyConnected_of_abelianized (hd : ∀ i : V, 1 ≤ d i)
    (h : IsWeaklyConnected (AbelianizedNode V d)) : IsWeaklyConnected V := by
  rw [isWeaklyConnected_def] at h ⊢
  have : Nonempty V := ⟨(Classical.choice h.nonempty).node⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨w⟩ := h.preconnected (liftAbelianizedNode hd u) (liftAbelianizedNode hd v)
  have hwalk : ∀ {x y : AbelianizedNode V d},
      (TauCeti.Quiver.underlyingGraph (AbelianizedNode V d)).Walk x y →
      (TauCeti.Quiver.underlyingGraph V).Reachable x.node y.node := by
    intro x y w'; induction w' with
    | nil => exact .rfl
    | @cons x y _ hadj _ ih =>
      by_cases hxy : x.node = y.node
      · exact hxy ▸ ih
      · rw [TauCeti.Quiver.underlyingGraph_adj] at hadj
        exact (SimpleGraph.Adj.reachable
          (TauCeti.Quiver.underlyingGraph_adj.mpr ⟨hxy, hadj.2⟩)).trans ih
  exact hwalk w

/-- Strong connectivity of `AbelianizedNode V d` yields that of `V` when $d_i \ge 1$. -/
theorem isStronglyConnected_of_abelianized (hd : ∀ i : V, 1 ≤ d i)
    (h : IsStronglyConnected (AbelianizedNode V d)) : IsStronglyConnected V := by
  rw [isStronglyConnected_def] at h ⊢
  refine ⟨⟨(Classical.choice h.1).node⟩, fun i j ↦ ?_⟩
  obtain ⟨p⟩ := h.2 (liftAbelianizedNode hd i) (liftAbelianizedNode hd j)
  exact ⟨(abelianizedProj V d).mapPath p⟩

/-- Weak connectivity equivalence for `AbelianizedNode V d` on nontrivial `V` ($d_i \ge 1$). -/
theorem isWeaklyConnected_abelianized_iff [Nontrivial V] (hd : ∀ i : V, 1 ≤ d i) :
    IsWeaklyConnected (AbelianizedNode V d) ↔ IsWeaklyConnected V := by
  refine ⟨isWeaklyConnected_of_abelianized hd, fun hconn ↦ ?_⟩
  rw [isWeaklyConnected_def] at hconn ⊢; obtain ⟨v₀⟩ := hconn.nonempty
  have : Nonempty (AbelianizedNode V d) := ⟨liftAbelianizedNode hd v₀⟩
  let GA := TauCeti.Quiver.underlyingGraph (AbelianizedNode V d)
  have hadjL : ∀ {x y : AbelianizedNode V d},
      (TauCeti.Quiver.underlyingGraph V).Adj x.node y.node → GA.Adj x y := fun h ↦ by
    rw [TauCeti.Quiver.underlyingGraph_adj] at h ⊢
    exact ⟨fun e ↦ h.1 (congrArg AbelianizedNode.node e), h.2⟩
  have hcopy : ∀ (i : V) (k₁ k₂ : Fin (d i)), GA.Reachable ⟨i, k₁⟩ ⟨i, k₂⟩ := by
    intro i k₁ k₂; obtain ⟨j, hji⟩ := exists_ne i; obtain ⟨w⟩ := hconn.preconnected i j
    cases w with
    | nil => exact (hji rfl).elim
    | @cons _ u _ hadj _ =>
      exact (hadjL (x := ⟨i, k₁⟩) (y := liftAbelianizedNode hd u) hadj).reachable.trans
        (hadjL (x := liftAbelianizedNode hd u) (y := ⟨i, k₂⟩) hadj.symm).reachable
  have hwalk : ∀ {u v : V}, (TauCeti.Quiver.underlyingGraph V).Walk u v →
      GA.Reachable (liftAbelianizedNode hd u) (liftAbelianizedNode hd v) := by
    intro u v w; induction w with
    | nil => exact .rfl
    | @cons a b _ hadj _ ih => exact (hadjL hadj).reachable.trans ih
  refine ⟨fun x y ↦ ?_⟩; obtain ⟨w⟩ := hconn.preconnected x.node y.node
  exact (hcopy x.node x.copy ⟨0, hd x.node⟩).trans
    ((hwalk w).trans (hcopy y.node ⟨0, hd y.node⟩ y.copy))

/-- Strong connectivity equivalence for `AbelianizedNode V d` on nontrivial `V` ($d_i \ge 1$). -/
theorem isStronglyConnected_abelianized_iff [Nontrivial V] (hd : ∀ i : V, 1 ≤ d i) :
    IsStronglyConnected (AbelianizedNode V d) ↔ IsStronglyConnected V := by
  refine ⟨isStronglyConnected_of_abelianized hd, fun hsc ↦ ?_⟩
  rw [isStronglyConnected_def] at hsc ⊢; obtain ⟨v₀⟩ := hsc.1
  refine ⟨⟨liftAbelianizedNode hd v₀⟩, fun x y ↦ ?_⟩
  by_cases hxy : x.node = y.node
  · obtain ⟨u, hu⟩ := exists_ne x.node
    obtain ⟨p₁⟩ := hsc.2 x.node u; obtain ⟨p₂⟩ := hsc.2 u y.node
    have hlen : (p₁.comp p₂).length ≠ 0 := by
      rw [Path.length_comp]
      have hp₁ : p₁.length ≠ 0 := fun h0 ↦ hu (p₁.eq_of_length_zero h0).symm
      omega
    exact ⟨liftPosPath hd (p₁.comp p₂) hlen x.copy y.copy⟩
  · obtain ⟨p⟩ := hsc.2 x.node y.node
    exact ⟨liftPosPath hd p (fun h0 ↦ hxy (p.eq_of_length_zero h0)) x.copy y.copy⟩

end ConnectivityAbelianized

private theorem isStronglyConnected_of_nonAbelian_posCurrent {V : Type u} [Quiver.{v} V]
    [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] (hconn : IsWeaklyConnected V) {d : V → ℕ}
    (hd : ∀ i : V, 1 ≤ d i) {J : Total (AbelianizedNode V d) → ℝ} (hJ : IsPosConservedCurrent J) :
    IsStronglyConnected V := by
  by_cases hnt : Nontrivial V
  · exact isStronglyConnected_of_abelianized hd
      (isStronglyConnected_of_isPosConservedCurrent
        ((isWeaklyConnected_abelianized_iff hd).mpr hconn) hJ)
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    exact (isStronglyConnected_def V).symm ▸
      ⟨(isWeaklyConnected_def V ▸ hconn).nonempty, fun i j ↦ ⟨Subsingleton.elim i j ▸ Path.nil⟩⟩

/-- Any weakly connected finite quiver admitting a non-Abelian scaling solution ($d_i \ge 1$) is
strongly connected. -/
theorem isStronglyConnected_of_nonAbelian_scaling {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (hconn : IsWeaklyConnected V) {d : V → ℕ}
    (hd : ∀ i : V, 1 ≤ d i) {r : AbelianizedNode V d → Space3} (hr : IsScalingSolution r) :
    IsStronglyConnected V :=
  isStronglyConnected_of_nonAbelian_posCurrent hconn hd hr.isPosConservedCurrent

/-- Any weakly connected finite quiver admitting a non-Abelian attractor solution ($d_i \ge 1$) is
strongly connected. -/
theorem isStronglyConnected_of_nonAbelian_attractor {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (hconn : IsWeaklyConnected V) {d : V → ℕ}
    (hd : ∀ i : V, 1 ≤ d i) {r : AbelianizedNode V d → Space3} (hr : IsAttractorSolution r) :
    IsStronglyConnected V :=
  isStronglyConnected_of_nonAbelian_posCurrent hconn hd hr.isPosConservedCurrent

end Papers.arxiv_2110_06652
