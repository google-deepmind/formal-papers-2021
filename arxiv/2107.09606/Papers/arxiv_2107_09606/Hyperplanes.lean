module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Akrami, P. G. Casazza, M. A. Hasankhani
   Fard, A. Rahimi, "A note on phase (norm) retrievable Real Hilbert space (fusion) frames",
   arXiv:2107.09606, https://arxiv.org/abs/2107.09606. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09606.VectorRetrieval
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Hyperplanes and Norm Retrieval in Real Hilbert Spaces

Formalization of Section 3 (*Hyperplanes*, lines 395–462) of F. Akrami, P. G. Casazza,
M. A. Hasankhani Fard, and A. Rahimi, *A note on phase (norm) retrievable Real Hilbert space
(fusion) frames* (`main.tex`, `arXiv:2107.09606v2`), under standard
Lean axioms.

## Main declarations

- Hyperplane predicate and orthogonality/independence equivalences:
  `IsHyperplane`, `isHyperplane_def`, `isHyperplane_iff`, `isHyperplane_iff_finrank_add_one`,
  `orthogonal_span_singleton_isHyperplane`, `IsHyperplane.exists_unit_mem_orthogonal`,
  `IsHyperplane.eq_orthogonal_span_singleton`,
  `iSupIndep_orthogonal_iff_forall_linearIndependent`,
  `iSupIndep_orthogonal_iff_exists_linearIndependent`.
- Theorem 3.1 (``): `finrank_le_card_of_isHyperplane_of_subspacesDoNormRetrieval`,
  `finrank_le_card_of_isHyperplane_linearIndependent_of_subspacesDoNormRetrieval`.
- Theorem 3.2 (``): `subspacesDoNormRetrieval_of_forall_mem_span`,
  `subspacesDoNormRetrieval_iff_forall_mem_span_of_finite`,
  `subspacesDoNormRetrieval_iff_forall_mem_span`.
- Example 3.3 (``): `ex33NormalVec`, `ex33Subspace`,
  `not_linearIndependent_ex33NormalVec`, `ex33Subspace_isHyperplane`,
  `not_iSupIndep_ex33Subspace_orthogonal`, `ex33Subspace_doesNormRetrieval`.
- Example 3.4: `ex34NormalVec`, `ex34Subspace`, `not_linearIndependent_ex34NormalVec`,
  `ex34Subspace_isHyperplane`, `not_iSupIndep_ex34Subspace_orthogonal`,
  `ex34Subspace_doesNormRetrieval`, `ex34_card_lt_finrank`.
- Theorem 3.5 counterexample and sharp repair:
  `counterexample35Base`, `counterexample35Complement`, `counterexample35Subspace`,
  `counterexample35_isHyperplane`, `counterexample35_doesNormRetrieval_subspace`,
  `counterexample35_lifted_isHyperplane`, `counterexample35_not_doesNormRetrieval`,
  `subspacesDoNormRetrieval_sup_orthogonal_iff_affineSpan`,
  `subspacesDoNormRetrieval_sup_orthogonal_iff_finsupp`,
  `subspacesDoNormRetrieval_onb_sup_iff_affineSpan`,
  `subspacesDoNormRetrieval_onb_map_sup_iff_affineSpan`,
  `twoDimThreeLine_lifted_isHyperplane`, `twoDimThreeLine_lifted_doesNormRetrieval`,
  `ex33Subspace_doesNormRetrieval_via_thm35`, `ex34Subspace_doesNormRetrieval_via_thm35`.

## Source correspondence

From `main.tex` (`arXiv:2107.09606v2`, lines 395–462):
- Theorem 3.1 (``): `finrank_le_card_of_isHyperplane_of_subspacesDoNormRetrieval`,
  `finrank_le_card_of_isHyperplane_linearIndependent_of_subspacesDoNormRetrieval`.
- Theorem 3.2 (``): `subspacesDoNormRetrieval_iff_forall_mem_span`.
- Example 3.3 (``): `ex33Subspace_isHyperplane`,
  `not_iSupIndep_ex33Subspace_orthogonal`, `ex33Subspace_doesNormRetrieval`.
- Example 3.4: `ex34Subspace_isHyperplane`, `not_iSupIndep_ex34Subspace_orthogonal`,
  `ex34Subspace_doesNormRetrieval`, `ex34_card_lt_finrank`.
- Theorem 3.5 (lines 458–462): literal statement refuted by
  `counterexample35_not_doesNormRetrieval`; sharp repair proved in
  `subspacesDoNormRetrieval_onb_sup_iff_affineSpan` and
  `subspacesDoNormRetrieval_onb_map_sup_iff_affineSpan`.

## Formalization Notes

- **Theorem 3.5 (lines 458–462) missing affine-span hypothesis**: The paper claims that if
  `{W_i}_{i=1}^m` does norm retrieval in `span {e_1, ..., e_k}` (`1 ≤ k < n`), then
  `{W_i + span {e_{k+1}, ..., e_n}}_{i=1}^m` does norm retrieval in `ℝⁿ`. This fails for `n = 3`,
  `k = 2`, `W_0 = span {e_1}`, `W_1 = span {e_0}` (`counterexample35_not_doesNormRetrieval` via
  `(2, 2, 1)` and `(1, 1, 2)`). The sharp necessary-and-sufficient condition is that `ι` is
  nonempty and every `x ∈ span {e_1, ..., e_k}` lies in the affine hull of `{P_{W_i} x}_{i ∈ ι}`.
- **Example 3.3 (line 417) minor typo**: The text writes `The {W_i^⊥}_{i=1}^3 are hyperplanes
  doing norm retrieval`, whereas lines 416 and 418 make clear this refers to `{W_i}_{i=1}^3`.
-/

public section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace

namespace Papers.arxiv_2107_09606

private lemma starProjection_congr_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K L : Submodule ℝ H} [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
    (h : K = L) (x : H) : K.starProjection x = L.starProjection x := by
  subst h; rfl

private lemma norm_sq_smul_add_smul_of_orthonormal
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b : ι → H} (hb : Orthonormal ℝ b) {i j : ι} (hij : i ≠ j) (a c : ℝ) :
    ‖a • b i + c • b j‖ ^ 2 = a ^ 2 + c ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, hb.norm_eq_one i, hb.norm_eq_one j,
    mul_one, mul_one, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, hb.inner_eq_zero hij]
  ring

private lemma starProjection_inf_eq_of_mem
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {U V : Submodule ℝ H} [U.HasOrthogonalProjection] [(U ⊓ V).HasOrthogonalProjection]
    {x : H} (hUx : U.starProjection x ∈ V) :
    (U ⊓ V).starProjection x = U.starProjection x := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.mem_inf.mpr ⟨U.starProjection_apply_mem x, hUx⟩) fun w hw ↦ ?_
  exact (Submodule.mem_orthogonal' U _).mp
    (Submodule.sub_starProjection_mem_orthogonal x) w (Submodule.mem_inf.mp hw).1

/-! ### Hyperplane API and independence characterizations -/

section HyperplaneAPI

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A subspace `W` of a real inner product space `H` is a **hyperplane** if its orthogonal
complement `Wᗮ` is one-dimensional (`Module.finrank ℝ Wᗮ = 1`). -/
def IsHyperplane (W : Submodule ℝ H) : Prop :=
  Module.finrank ℝ Wᗮ = 1

/-- Definitional equation for `IsHyperplane`. -/
theorem isHyperplane_def (W : Submodule ℝ H) :
    IsHyperplane W = (Module.finrank ℝ Wᗮ = 1) := by rfl

/-- Characterization of `IsHyperplane`. -/
@[simp, grind =]
theorem isHyperplane_iff {W : Submodule ℝ H} :
    IsHyperplane W ↔ Module.finrank ℝ Wᗮ = 1 := by rfl

/-- In a finite-dimensional real inner product space, `W` is a hyperplane if and only if
`Module.finrank ℝ W + 1 = Module.finrank ℝ H`. -/
theorem isHyperplane_iff_finrank_add_one [FiniteDimensional ℝ H] (W : Submodule ℝ H) :
    IsHyperplane W ↔ Module.finrank ℝ W + 1 = Module.finrank ℝ H := by
  have hsum := W.finrank_add_finrank_orthogonal
  rw [isHyperplane_iff]
  omega

/-- The orthogonal complement `(ℝ ∙ φ)ᗮ` of a nonzero vector `φ` is a hyperplane. -/
theorem orthogonal_span_singleton_isHyperplane {φ : H} (hφ : φ ≠ 0) :
    IsHyperplane (ℝ ∙ φ)ᗮ := by
  have : FiniteDimensional ℝ (ℝ ∙ φ) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton φ)
  have : CompleteSpace (ℝ ∙ φ) := FiniteDimensional.completeSpace ℝ (ℝ ∙ φ)
  rw [isHyperplane_iff, (ℝ ∙ φ).orthogonal_orthogonal, finrank_span_singleton hφ]

/-- Every hyperplane admits a unit normal vector `φ ∈ Wᗮ` spanning `Wᗮ`. -/
theorem IsHyperplane.exists_unit_mem_orthogonal {W : Submodule ℝ H} (hW : IsHyperplane W) :
    ∃ φ ∈ Wᗮ, ‖φ‖ = 1 ∧ Wᗮ = ℝ ∙ φ := by
  rw [isHyperplane_iff] at hW
  have hne_bot : Wᗮ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hW; exact zero_ne_one hW
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let φ : H := ‖v‖⁻¹ • v
  have hφ_mem : φ ∈ Wᗮ := Wᗮ.smul_mem _ hv
  have hφ_norm : ‖φ‖ = 1 := norm_smul_inv_norm hv0
  have hφ_ne : φ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hφ_norm; exact zero_ne_one hφ_norm
  have : FiniteDimensional ℝ Wᗮ := Module.finite_of_finrank_eq_succ hW
  have hle : ℝ ∙ φ ≤ Wᗮ := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hφ_mem)
  have hfin : Module.finrank ℝ (ℝ ∙ φ) = Module.finrank ℝ Wᗮ := by
    rw [finrank_span_singleton hφ_ne, hW]
  exact ⟨φ, hφ_mem, hφ_norm, (Submodule.eq_of_le_of_finrank_eq hle hfin).symm⟩

/-- Every hyperplane admitting an orthogonal projection has the form `(ℝ ∙ φ)ᗮ` for a unit
vector `φ`. -/
theorem IsHyperplane.eq_orthogonal_span_singleton {W : Submodule ℝ H}
    [W.HasOrthogonalProjection] (hW : IsHyperplane W) :
    ∃ φ : H, ‖φ‖ = 1 ∧ W = (ℝ ∙ φ)ᗮ := by
  obtain ⟨φ, _, hnorm, hspan⟩ := hW.exists_unit_mem_orthogonal
  exact ⟨φ, hnorm, by rw [← W.orthogonal_orthogonal, hspan]⟩

/-- For a family of hyperplanes `W : ι → Submodule ℝ H`, lattice independence of `(W i)ᗮ` is
equivalent to linear independence of every choice of nonzero normal vectors `φ i ∈ (W i)ᗮ`. -/
theorem iSupIndep_orthogonal_iff_forall_linearIndependent {W : ι → Submodule ℝ H}
    (hW : ∀ i, IsHyperplane (W i)) :
    iSupIndep (fun i ↦ (W i)ᗮ) ↔
      ∀ φ : ι → H, (∀ i, φ i ∈ (W i)ᗮ ∧ φ i ≠ 0) → LinearIndependent ℝ φ := by
  refine ⟨fun hindep φ hφ ↦
    hindep.linearIndependent (fun i ↦ (W i)ᗮ) (fun i ↦ (hφ i).1) (fun i ↦ (hφ i).2),
    fun hforall ↦ ?_⟩
  choose φ hφ_mem hφ_norm hφ_span using fun i ↦ (hW i).exists_unit_mem_orthogonal
  have hφ_ne : ∀ i, φ i ≠ 0 := fun i h ↦ by
    have hn := hφ_norm i; rw [h, norm_zero] at hn; exact zero_ne_one hn
  have hli : LinearIndependent ℝ φ := hforall φ fun i ↦ ⟨hφ_mem i, hφ_ne i⟩
  simpa [fun i ↦ (hφ_span i).symm] using hli.iSupIndep_span_singleton

/-- For a family of hyperplanes `W : ι → Submodule ℝ H`, lattice independence of `(W i)ᗮ` is
equivalent to the existence of a linearly independent choice of nonzero normal vectors
`φ i ∈ (W i)ᗮ`. -/
theorem iSupIndep_orthogonal_iff_exists_linearIndependent {W : ι → Submodule ℝ H}
    (hW : ∀ i, IsHyperplane (W i)) :
    iSupIndep (fun i ↦ (W i)ᗮ) ↔
      ∃ φ : ι → H, (∀ i, φ i ∈ (W i)ᗮ ∧ φ i ≠ 0) ∧ LinearIndependent ℝ φ := by
  refine ⟨fun hindep ↦ ?_, fun ⟨φ, hφ, hli⟩ ↦ ?_⟩
  · choose φ hφ_mem hφ_norm _ using fun i ↦ (hW i).exists_unit_mem_orthogonal
    have hφ_ne : ∀ i, φ i ≠ 0 := fun i h ↦ by
      have hn := hφ_norm i; rw [h, norm_zero] at hn; exact zero_ne_one hn
    exact ⟨φ, fun i ↦ ⟨hφ_mem i, hφ_ne i⟩,
      (iSupIndep_orthogonal_iff_forall_linearIndependent hW).mp hindep φ
        fun i ↦ ⟨hφ_mem i, hφ_ne i⟩⟩
  · have hspan : ∀ i, (W i)ᗮ = ℝ ∙ φ i := fun i ↦ by
      have hfr : Module.finrank ℝ (W i)ᗮ = 1 := isHyperplane_iff.mp (hW i)
      have : FiniteDimensional ℝ (W i)ᗮ := Module.finite_of_finrank_eq_succ hfr
      have hle : ℝ ∙ φ i ≤ (W i)ᗮ := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hφ i).1)
      have hfin : Module.finrank ℝ (ℝ ∙ φ i) = Module.finrank ℝ (W i)ᗮ := by
        rw [finrank_span_singleton (hφ i).2, hfr]
      exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm
    simpa [fun i ↦ (hspan i).symm] using hli.iSupIndep_span_singleton

end HyperplaneAPI

/-! ### Lower bound on independent norm-retrieving hyperplanes (Theorem 3.1) -/

section Theorem31

/-- If `{W_i}_{i ∈ ι}` is a finite family of hyperplanes in a finite-dimensional real inner
product space `H` such that `{(W i)ᗮ}` are independent and `W` does norm retrieval, then
`Module.finrank ℝ H ≤ Fintype.card ι`. -/
theorem finrank_le_card_of_isHyperplane_of_subspacesDoNormRetrieval
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [Fintype ι] {W : ι → Submodule ℝ H}
    (hhyper : ∀ i, IsHyperplane (W i))
    (hindep : iSupIndep (fun i ↦ (W i)ᗮ))
    (hnorm : SubspacesDoNormRetrieval W) :
    Module.finrank ℝ H ≤ Fintype.card ι := by
  classical
  by_contra! hlt
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard0 | hcard_pos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
    have hpos : 0 < Module.finrank ℝ H := by omega
    have : Nontrivial H := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨z, hz⟩ := exists_ne (0 : H)
    have hnz := (subspacesDoNormRetrieval_iff.mp hnorm) z 0 fun i ↦ (IsEmpty.false i).elim
    rw [norm_zero, norm_eq_zero] at hnz
    exact hz hnz
  · choose φ hφ_mem hφ_norm hφ_span using fun i ↦ (hhyper i).exists_unit_mem_orthogonal
    have hφ_ne : ∀ i, φ i ≠ 0 := fun i h ↦ by
      have hn := hφ_norm i; rw [h, norm_zero] at hn; exact zero_ne_one hn
    have hli : LinearIndependent ℝ φ :=
      (iSupIndep_orthogonal_iff_forall_linearIndependent hhyper).mp hindep φ
        fun i ↦ ⟨hφ_mem i, hφ_ne i⟩
    let Sφ : Submodule ℝ H := Submodule.span ℝ (Set.range φ)
    let T : H →ₗ[ℝ] (ι → ℝ) :=
      { toFun := fun x i ↦ ⟪x, φ i⟫_ℝ
        map_add' := fun x y ↦ by ext i; exact inner_add_left x y (φ i)
        map_smul' := fun r x ↦ by ext i; exact real_inner_smul_left x (φ i) r }
    have hker : LinearMap.ker T = Sφᗮ := by
      ext x
      rw [LinearMap.mem_ker, Submodule.mem_orthogonal']
      refine ⟨fun hx z hz ↦ ?_, fun hx ↦ funext fun i ↦ ?_⟩
      · induction hz using Submodule.span_induction with
        | mem w hw =>
          rcases hw with ⟨i, rfl⟩
          simpa [T] using congrFun hx i
        | zero => simp
        | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
        | smul r a _ ha => rw [inner_smul_right, ha, mul_zero]
      · exact hx (φ i) (Submodule.subset_span ⟨i, rfl⟩)
    have hfr_Sφ : Module.finrank ℝ Sφ = Fintype.card ι := finrank_span_eq_card hli
    have hfr_range : Module.finrank ℝ (LinearMap.range T) = Fintype.card ι := by
      have h1 := T.finrank_range_add_finrank_ker
      have h2 := Sφ.finrank_add_finrank_orthogonal
      rw [hker] at h1; rw [hfr_Sφ] at h2; omega
    have hrange_top : LinearMap.range T = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hfr_range, Module.finrank_pi])
    obtain ⟨u, hu⟩ := (hrange_top ▸ trivial : (fun _ : ι ↦ (1 : ℝ)) ∈ LinearMap.range T)
    have hu_inner : ∀ i, ⟪u, φ i⟫_ℝ = 1 := fun i ↦ congrFun hu i
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hcard_pos
    have hu_ge_one : 1 ≤ ‖u‖ := by
      have hcs := abs_real_inner_le_norm u (φ i₀)
      rw [hu_inner i₀, hφ_norm i₀, mul_one, abs_one] at hcs
      exact hcs
    have hsq_nonneg : 0 ≤ ‖u‖ ^ 2 - 1 := by nlinarith
    have hSφ_orth_pos : 0 < Module.finrank ℝ Sφᗮ := by
      have h2 := Sφ.finrank_add_finrank_orthogonal; rw [hfr_Sφ] at h2; omega
    have hSφ_orth_ne : Sφᗮ ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hSφ_orth_pos; exact lt_irrefl 0 hSφ_orth_pos
    obtain ⟨z₀, hz₀, hz₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSφ_orth_ne
    let z : H := ‖z₀‖⁻¹ • z₀
    have hz_norm : ‖z‖ = 1 := norm_smul_inv_norm hz₀_ne
    have hz_inner : ∀ i, ⟪z, φ i⟫_ℝ = 0 := fun i ↦
      (Submodule.mem_orthogonal' Sφ z).mp (Sφᗮ.smul_mem _ hz₀) (φ i)
        (Submodule.subset_span ⟨i, rfl⟩)
    let y : H := √(‖u‖ ^ 2 - 1) • z
    have hy_sq : ‖y‖ ^ 2 = ‖u‖ ^ 2 - 1 := by
      rw [norm_smul, Real.norm_eq_abs, hz_norm, mul_one, sq_abs, Real.sq_sqrt hsq_nonneg]
    have hproj_eq : ∀ i : ι, ‖(W i).starProjection u‖ = ‖(W i).starProjection y‖ := fun i ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have hu_pyth := (W i).norm_sq_eq_add_norm_sq_starProjection u
      have hy_pyth := (W i).norm_sq_eq_add_norm_sq_starProjection y
      have : FiniteDimensional ℝ (ℝ ∙ φ i) :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_singleton (φ i))
      have hWu : (W i)ᗮ.starProjection u = φ i := by
        rw [starProjection_congr_eq (hφ_span i) u,
          Submodule.starProjection_unit_singleton ℝ (hφ_norm i) u,
          real_inner_comm, hu_inner i, one_smul]
      have hWy : (W i)ᗮ.starProjection y = 0 := by
        rw [starProjection_congr_eq (hφ_span i) y,
          Submodule.starProjection_unit_singleton ℝ (hφ_norm i) y,
          real_inner_comm, real_inner_smul_left, hz_inner i, mul_zero, zero_smul]
      rw [hWu, hφ_norm i, one_pow] at hu_pyth
      rw [hWy, norm_zero] at hy_pyth
      linarith
    have hsq_eq : ‖u‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [(subspacesDoNormRetrieval_iff.mp hnorm) u y hproj_eq]
    linarith

/-- If `{W_i}_{i ∈ ι}` are hyperplanes with linearly independent normal vectors `φ i ∈ (W i)ᗮ` and
`W` does norm retrieval, then `Module.finrank ℝ H ≤ Fintype.card ι`. -/
theorem finrank_le_card_of_isHyperplane_linearIndependent_of_subspacesDoNormRetrieval
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [Fintype ι] {W : ι → Submodule ℝ H}
    (hhyper : ∀ i, IsHyperplane (W i))
    {φ : ι → H} (hmem : ∀ i, φ i ∈ (W i)ᗮ) (hli : LinearIndependent ℝ φ)
    (hnorm : SubspacesDoNormRetrieval W) :
    Module.finrank ℝ H ≤ Fintype.card ι :=
  finrank_le_card_of_isHyperplane_of_subspacesDoNormRetrieval hhyper
    ((iSupIndep_orthogonal_iff_exists_linearIndependent hhyper).mpr
      ⟨φ, fun i ↦ ⟨hmem i, hli.ne_zero i⟩, hli⟩) hnorm

end Theorem31

/-! ### Span characterization of subspace norm retrieval -/

section Theorem32

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If every nonzero `x : H` lies in `span {P_i x}`, then `{W_i}` does norm retrieval (valid
without finiteness or completeness assumptions). -/
theorem subspacesDoNormRetrieval_of_forall_mem_span
    {W : ι → Submodule ℝ H} [∀ i, (W i).HasOrthogonalProjection]
    (hspan : ∀ x : H, x ≠ 0 →
      x ∈ Submodule.span ℝ (Set.range fun i ↦ (W i).starProjection x)) :
    SubspacesDoNormRetrieval W := by
  rw [subspacesDoNormRetrieval_iff]
  intro x y hxy
  by_cases hsum : x + y = 0
  · rw [eq_neg_of_add_eq_zero_left hsum, norm_neg]
  · have hxpy := hspan (x + y) hsum
    have horth : ∀ z ∈ Submodule.span ℝ (Set.range fun i ↦ (W i).starProjection (x + y)),
        ⟪z, x - y⟫_ℝ = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨i, rfl⟩
        have hdiff : (x - y) - (W i).starProjection (x - y) ∈ (W i)ᗮ :=
          Submodule.sub_starProjection_mem_orthogonal (x - y)
        have h0 : ⟪(W i).starProjection (x + y),
            (x - y) - (W i).starProjection (x - y)⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal' (W i) _).mp hdiff _
            (Submodule.starProjection_apply_mem (W i) (x + y))
        have hP : ⟪(W i).starProjection (x + y), x - y⟫_ℝ =
            ⟪(W i).starProjection (x + y), (W i).starProjection (x - y)⟫_ℝ := by
          rw [inner_sub_right, sub_eq_zero] at h0; exact h0
        rw [hP, map_add, map_sub, inner_add_left, inner_sub_right, inner_sub_right,
          real_inner_comm ((W i).starProjection y) ((W i).starProjection x),
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hxy i]
        ring
      | zero => simp
      | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul r a _ ha => rw [inner_smul_left, RCLike.conj_to_real, ha, mul_zero]
    have hinner := horth (x + y) hxpy
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm y x,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hinner
    exact (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg y)).mp (by linarith)

private lemma mem_span_starProjection_of_subspacesDoNormRetrieval_aux
    {W : ι → Submodule ℝ H} [∀ i, (W i).HasOrthogonalProjection]
    (hnorm : SubspacesDoNormRetrieval W) (x : H)
    [(Submodule.span ℝ (Set.range fun i ↦ (W i).starProjection x)).HasOrthogonalProjection] :
    x ∈ Submodule.span ℝ (Set.range fun i ↦ (W i).starProjection x) := by
  let S := Submodule.span ℝ (Set.range fun i ↦ (W i).starProjection x)
  by_contra hxS
  set u : H := x - S.starProjection x
  have hu_ne : u ≠ 0 := by
    intro hu0
    have heq : x = S.starProjection x := sub_eq_zero.mp hu0
    exact hxS ((congrArg (· ∈ S) heq).mpr (S.starProjection_apply_mem x))
  have hu_orth : u ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hPi_orth : ∀ i : ι, ⟪(W i).starProjection x, (W i).starProjection u⟫_ℝ = 0 := fun i ↦ by
    have hux : ⟪(W i).starProjection x, u⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' S u).mp hu_orth _ (Submodule.subset_span ⟨i, rfl⟩)
    have h0 : ⟪(W i).starProjection x, u - (W i).starProjection u⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' (W i) _).mp (Submodule.sub_starProjection_mem_orthogonal u)
        _ (Submodule.starProjection_apply_mem _ x)
    rw [inner_sub_right, hux, zero_sub, neg_eq_zero] at h0
    exact h0
  have hproj_eq : ∀ i : ι,
      ‖(W i).starProjection (x + u)‖ = ‖(W i).starProjection (x - u)‖ := fun i ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [(W i).starProjection.map_add x u, (W i).starProjection.map_sub x u,
      norm_add_sq_real ((W i).starProjection x) ((W i).starProjection u),
      norm_sub_sq_real ((W i).starProjection x) ((W i).starProjection u), hPi_orth i]
    ring
  have hnorm_eq : ‖x + u‖ = ‖x - u‖ :=
    (subspacesDoNormRetrieval_iff.mp hnorm) (x + u) (x - u) hproj_eq
  have hxu_sq : ‖x + u‖ ^ 2 - ‖x - u‖ ^ 2 = 4 * ⟪x, u⟫_ℝ := by
    rw [norm_add_sq_real x u, norm_sub_sq_real x u]; ring
  have hxu : ⟪x, u⟫_ℝ = 0 := by
    have hsq : ‖x + u‖ ^ 2 = ‖x - u‖ ^ 2 := by rw [hnorm_eq]
    linarith
  have hSu : ⟪S.starProjection x, u⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' S u).mp hu_orth _ (S.starProjection_apply_mem x)
  have hu_sq : ⟪x, u⟫_ℝ = ‖u‖ ^ 2 := by
    have hx_split : x = S.starProjection x + u := (add_sub_cancel _ _).symm
    conv_lhs => rw [hx_split]
    rw [inner_add_left, hSu, zero_add, real_inner_self_eq_norm_sq]
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu_ne)
  linarith

/-- If a finite family of closed subspaces `{W_i}` does norm retrieval, then every `x : H` lies in
`span {(W i).starProjection x}`. -/
theorem mem_span_starProjection_of_subspacesDoNormRetrieval_of_finite [Finite ι]
    {W : ι → Submodule ℝ H} [∀ i, (W i).HasOrthogonalProjection]
    (hnorm : SubspacesDoNormRetrieval W) (x : H) :
    x ∈ Submodule.span ℝ (Set.range fun i ↦ (W i).starProjection x) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun i ↦ (W i).starProjection x)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  exact mem_span_starProjection_of_subspacesDoNormRetrieval_aux hnorm x

/-- For a finite family of closed subspaces `{W_i}_{i ∈ ι}`, `SubspacesDoNormRetrieval W` holds if
and only if every nonzero `x` lies in `span {(W i).starProjection x}`. -/
theorem subspacesDoNormRetrieval_iff_forall_mem_span_of_finite [Finite ι]
    {W : ι → Submodule ℝ H} [∀ i, (W i).HasOrthogonalProjection] :
    SubspacesDoNormRetrieval W ↔
      ∀ x : H, x ≠ 0 → x ∈ Submodule.span ℝ (Set.range fun i ↦ (W i).starProjection x) :=
  ⟨fun hnorm x _ ↦ mem_span_starProjection_of_subspacesDoNormRetrieval_of_finite hnorm x,
    subspacesDoNormRetrieval_of_forall_mem_span⟩

/-- In a finite-dimensional real inner product space `H`, if `SubspacesDoNormRetrieval W` holds,
then every `x : H` lies in `span {(W i).starProjection x}`. -/
theorem mem_span_starProjection_of_subspacesDoNormRetrieval [FiniteDimensional ℝ H]
    {W : ι → Submodule ℝ H} (hnorm : SubspacesDoNormRetrieval W) (x : H) :
    x ∈ Submodule.span ℝ (Set.range fun i ↦ (W i).starProjection x) :=
  mem_span_starProjection_of_subspacesDoNormRetrieval_aux hnorm x

/-- In a finite-dimensional real inner product space `H`, `SubspacesDoNormRetrieval W` holds if and
only if every nonzero `x` lies in `span {(W i).starProjection x}`. -/
theorem subspacesDoNormRetrieval_iff_forall_mem_span [FiniteDimensional ℝ H]
    {W : ι → Submodule ℝ H} :
    SubspacesDoNormRetrieval W ↔
      ∀ x : H, x ≠ 0 → x ∈ Submodule.span ℝ (Set.range fun i ↦ (W i).starProjection x) :=
  ⟨fun hnorm x _ ↦ mem_span_starProjection_of_subspacesDoNormRetrieval hnorm x,
    subspacesDoNormRetrieval_of_forall_mem_span⟩

end Theorem32

/-! ### Examples 3.3 and 3.4: Dependent hyperplanes doing norm retrieval -/

section Examples33And34

/-- Normal vectors for the 2D three-line configuration in `ℝⁿ` (`n > 2`):
`φ₀ = e₀`, `φ₁ = e₁`, `φ₂ = (e₀ - e₁) / √2`. -/
noncomputable def twoDimThreeLineNormalVec (n : ℕ) (hn : 2 < n) :
    Fin 3 → EuclideanSpace ℝ (Fin n) :=
  fun i ↦ match i with
    | 0 => EuclideanSpace.basisFun (Fin n) ℝ ⟨0, by omega⟩
    | 1 => EuclideanSpace.basisFun (Fin n) ℝ ⟨1, by omega⟩
    | 2 => (1 / √2) •
        (EuclideanSpace.basisFun (Fin n) ℝ ⟨0, by omega⟩ -
          EuclideanSpace.basisFun (Fin n) ℝ ⟨1, by omega⟩)

/-- Definitional equation for `twoDimThreeLineNormalVec`. -/
theorem twoDimThreeLineNormalVec_def (n : ℕ) (hn : 2 < n) :
    twoDimThreeLineNormalVec n hn = fun i : Fin 3 ↦ match i with
      | 0 => EuclideanSpace.basisFun (Fin n) ℝ ⟨0, by omega⟩
      | 1 => EuclideanSpace.basisFun (Fin n) ℝ ⟨1, by omega⟩
      | 2 => (1 / √2) •
          (EuclideanSpace.basisFun (Fin n) ℝ ⟨0, by omega⟩ -
            EuclideanSpace.basisFun (Fin n) ℝ ⟨1, by omega⟩) := by rfl

private lemma twoDimThreeLineNormalVec_norm (n : ℕ) (hn : 2 < n) (i : Fin 3) :
    ‖twoDimThreeLineNormalVec n hn i‖ = 1 := by
  rw [twoDimThreeLineNormalVec_def]
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  fin_cases i
  · exact e.orthonormal.norm_eq_one ⟨0, by omega⟩
  · exact e.orthonormal.norm_eq_one ⟨1, by omega⟩
  · have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
    have hsub_sq : ‖e ⟨0, by omega⟩ - e ⟨1, by omega⟩‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, e.orthonormal.norm_eq_one ⟨0, by omega⟩,
        e.orthonormal.norm_eq_one ⟨1, by omega⟩, e.orthonormal.inner_eq_zero hne]
      norm_num
    have hsub : ‖e ⟨0, by omega⟩ - e ⟨1, by omega⟩‖ = √2 := by
      rw [← hsub_sq, Real.sqrt_sq (norm_nonneg _)]
    change ‖(1 / √2) • (e ⟨0, by omega⟩ - e ⟨1, by omega⟩)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hsub, one_div_mul_cancel]
    positivity

private lemma twoDimThreeLineNormalVec_not_linearIndependent (n : ℕ) (hn : 2 < n) :
    ¬ LinearIndependent ℝ (twoDimThreeLineNormalVec n hn) := by
  intro hli
  have hmul : (-√2) * (1 / √2) = -1 := by
    have hpos : (0 : ℝ) < √2 := by positivity
    field_simp [hpos.ne']
  let c : Fin 3 → ℝ := ![1, -1, -√2]
  have hsum : ∑ i : Fin 3, c i • twoDimThreeLineNormalVec n hn i = 0 := by
    rw [Fin.sum_univ_three, twoDimThreeLineNormalVec_def]
    dsimp [c]; rw [smul_smul, hmul]; module
  have h0 : c 0 = 0 := (Fintype.linearIndependent_iff.mp hli c hsum) 0
  simp [c] at h0

private lemma twoDimThreeLine_starProjection_apply (n : ℕ) (hn : 2 < n)
    (x : EuclideanSpace ℝ (Fin n)) :
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    (ℝ ∙ twoDimThreeLineNormalVec n hn 0)ᗮ.starProjection x = x - x i₀ • e i₀ ∧
    (ℝ ∙ twoDimThreeLineNormalVec n hn 1)ᗮ.starProjection x = x - x i₁ • e i₁ ∧
    (ℝ ∙ twoDimThreeLineNormalVec n hn 2)ᗮ.starProjection x =
      x - ((x i₀ - x i₁) / 2) • (e i₀ - e i₁) := by
  have hproj : ∀ i : Fin 3, (ℝ ∙ twoDimThreeLineNormalVec n hn i)ᗮ.starProjection x =
      x - ⟪twoDimThreeLineNormalVec n hn i, x⟫_ℝ • twoDimThreeLineNormalVec n hn i := fun i ↦ by
    rw [Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_unit_singleton ℝ (twoDimThreeLineNormalVec_norm n hn i) x]
  refine ⟨?_, ?_, ?_⟩
  · rw [hproj 0, twoDimThreeLineNormalVec_def]; dsimp only; rw [EuclideanSpace.basisFun_inner]
  · rw [hproj 1, twoDimThreeLineNormalVec_def]; dsimp only; rw [EuclideanSpace.basisFun_inner]
  · rw [hproj 2, twoDimThreeLineNormalVec_def]
    dsimp only
    rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left, EuclideanSpace.basisFun_inner,
      EuclideanSpace.basisFun_inner, smul_smul]
    have hhalf : (1 / √2 : ℝ) * (1 / √2) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt (by norm_num)]
    have hmul : (1 / √2) * (x ⟨0, by omega⟩ - x ⟨1, by omega⟩) * (1 / √2) =
        (x ⟨0, by omega⟩ - x ⟨1, by omega⟩) / 2 := by
      rw [mul_right_comm, hhalf]; ring
    rw [hmul]

private lemma twoDimThreeLine_doesNormRetrieval (n : ℕ) (hn : 2 < n) :
    SubspacesDoNormRetrieval (fun i : Fin 3 ↦ (ℝ ∙ twoDimThreeLineNormalVec n hn i)ᗮ) := by
  refine subspacesDoNormRetrieval_iff_forall_mem_span.mpr fun x _ ↦ ?_
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let S := Submodule.span ℝ
    (Set.range fun i : Fin 3 ↦ (ℝ ∙ twoDimThreeLineNormalVec n hn i)ᗮ.starProjection x)
  have hP0 : (ℝ ∙ twoDimThreeLineNormalVec n hn 0)ᗮ.starProjection x ∈ S :=
    Submodule.subset_span ⟨0, rfl⟩
  have hP1 : (ℝ ∙ twoDimThreeLineNormalVec n hn 1)ᗮ.starProjection x ∈ S :=
    Submodule.subset_span ⟨1, rfl⟩
  have hP2 : (ℝ ∙ twoDimThreeLineNormalVec n hn 2)ᗮ.starProjection x ∈ S :=
    Submodule.subset_span ⟨2, rfl⟩
  obtain ⟨hp0, hp1, hp2⟩ := twoDimThreeLine_starProjection_apply n hn x
  by_cases hab : x i₀ ^ 2 + x i₁ ^ 2 = 0
  · have ha : x i₀ = 0 := by nlinarith [sq_nonneg (x i₀), sq_nonneg (x i₁)]
    have hxeq : (ℝ ∙ twoDimThreeLineNormalVec n hn 0)ᗮ.starProjection x = x := by
      rw [hp0, ha, zero_smul, sub_zero]
    exact (congrArg (· ∈ S) hxeq).mp hP0
  · let u₁ : EuclideanSpace ℝ (Fin n) :=
      (ℝ ∙ twoDimThreeLineNormalVec n hn 1)ᗮ.starProjection x -
        (ℝ ∙ twoDimThreeLineNormalVec n hn 0)ᗮ.starProjection x
    let u₂ : EuclideanSpace ℝ (Fin n) :=
      (2 : ℝ) • (ℝ ∙ twoDimThreeLineNormalVec n hn 2)ᗮ.starProjection x -
        (ℝ ∙ twoDimThreeLineNormalVec n hn 0)ᗮ.starProjection x -
        (ℝ ∙ twoDimThreeLineNormalVec n hn 1)ᗮ.starProjection x
    have hu1_eq : u₁ = x i₀ • e i₀ - x i₁ • e i₁ := by dsimp [u₁]; rw [hp0, hp1]; module
    have hu2_eq : u₂ = x i₁ • e i₀ + x i₀ • e i₁ := by dsimp [u₂]; rw [hp0, hp1, hp2]; module
    have he0_eq : (x i₀ ^ 2 + x i₁ ^ 2)⁻¹ • (x i₀ • u₁ + x i₁ • u₂) = e i₀ := by
      rw [hu1_eq, hu2_eq]
      have hvec : x i₀ • (x i₀ • e i₀ - x i₁ • e i₁) + x i₁ • (x i₁ • e i₀ + x i₀ • e i₁) =
          (x i₀ ^ 2 + x i₁ ^ 2) • e i₀ := by module
      rw [hvec, smul_smul, inv_mul_cancel₀ hab, one_smul]
    have he0_mem : e i₀ ∈ S := (congrArg (· ∈ S) he0_eq).mp
      (S.smul_mem _ (S.add_mem (S.smul_mem _ (S.sub_mem hP1 hP0))
        (S.smul_mem _ (S.sub_mem (S.sub_mem (S.smul_mem 2 hP2) hP0) hP1))))
    have hxeq : x i₀ • e i₀ + (ℝ ∙ twoDimThreeLineNormalVec n hn 0)ᗮ.starProjection x = x := by
      rw [hp0]; module
    exact (congrArg (· ∈ S) hxeq).mp (S.add_mem (S.smul_mem _ he0_mem) hP0)

/-- Three unit normal vectors in `ℝ³` (`φ₀ = e₀`, `φ₁ = e₁`, `φ₂ = (e₀ - e₁) / √2`) whose
orthogonal hyperplanes do norm retrieval despite being linearly dependent. -/
noncomputable def ex33NormalVec : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  twoDimThreeLineNormalVec 3 (by decide)

/-- Definitional equation for `ex33NormalVec`. -/
theorem ex33NormalVec_def :
    ex33NormalVec = twoDimThreeLineNormalVec 3 (by decide) := by rfl

@[simp]
theorem ex33NormalVec_zero :
    ex33NormalVec 0 = EuclideanSpace.basisFun (Fin 3) ℝ 0 := by
  rw [ex33NormalVec_def, twoDimThreeLineNormalVec_def]; rfl

@[simp]
theorem ex33NormalVec_one :
    ex33NormalVec 1 = EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
  rw [ex33NormalVec_def, twoDimThreeLineNormalVec_def]; rfl

@[simp]
theorem ex33NormalVec_two :
    ex33NormalVec 2 =
      (1 / √2) • (EuclideanSpace.basisFun (Fin 3) ℝ 0 - EuclideanSpace.basisFun (Fin 3) ℝ 1) := by
  rw [ex33NormalVec_def, twoDimThreeLineNormalVec_def]; rfl

/-- Three hyperplanes in `ℝ³` defined as `W i = (ℝ ∙ ex33NormalVec i)ᗮ`. -/
noncomputable def ex33Subspace (i : Fin 3) : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (ℝ ∙ ex33NormalVec i)ᗮ

/-- Definitional equation for `ex33Subspace`. -/
theorem ex33Subspace_def (i : Fin 3) :
    ex33Subspace i = (ℝ ∙ ex33NormalVec i)ᗮ := by rfl

/-- Membership characterization for `ex33Subspace`. -/
@[simp, grind =]
theorem mem_ex33Subspace_iff (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ ex33Subspace i ↔ ⟪ex33NormalVec i, x⟫_ℝ = 0 := by
  rw [ex33Subspace_def, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- Every `ex33Subspace i` is a hyperplane in `ℝ³`. -/
theorem ex33Subspace_isHyperplane (i : Fin 3) : IsHyperplane (ex33Subspace i) := by
  rw [ex33Subspace_def, ex33NormalVec_def]
  exact orthogonal_span_singleton_isHyperplane
    (norm_ne_zero_iff.mp
      (by rw [twoDimThreeLineNormalVec_norm 3 (by decide) i]; exact one_ne_zero))

/-- The normal vectors `ex33NormalVec` are linearly dependent (`φ₀ - φ₁ - √2 φ₂ = 0`). -/
theorem not_linearIndependent_ex33NormalVec : ¬ LinearIndependent ℝ ex33NormalVec := by
  rw [ex33NormalVec_def]; exact twoDimThreeLineNormalVec_not_linearIndependent 3 (by decide)

/-- The orthogonal complements `(ex33Subspace i)ᗮ` are not independent in `ℝ³`. -/
theorem not_iSupIndep_ex33Subspace_orthogonal :
    ¬ iSupIndep (fun i ↦ (ex33Subspace i)ᗮ) := by
  intro hindep
  have hmem : ∀ i, ex33NormalVec i ∈ (ex33Subspace i)ᗮ ∧ ex33NormalVec i ≠ 0 := fun i ↦ by
    rw [ex33Subspace_def]
    refine ⟨Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self _), ?_⟩
    rw [ex33NormalVec_def]
    exact norm_ne_zero_iff.mp
      (by rw [twoDimThreeLineNormalVec_norm 3 (by decide) i]; exact one_ne_zero)
  exact not_linearIndependent_ex33NormalVec
    ((iSupIndep_orthogonal_iff_forall_linearIndependent ex33Subspace_isHyperplane).mp
      hindep ex33NormalVec hmem)

/-- The three hyperplanes `ex33Subspace` do norm retrieval in `ℝ³` even though their orthogonal
complements are linearly dependent. -/
theorem ex33Subspace_doesNormRetrieval : SubspacesDoNormRetrieval ex33Subspace := by
  have heq : ex33Subspace = fun i ↦ (ℝ ∙ twoDimThreeLineNormalVec 3 (by decide) i)ᗮ := by
    funext i; rw [ex33Subspace_def, ex33NormalVec_def]
  convert twoDimThreeLine_doesNormRetrieval 3 (by decide)

/-- Three unit normal vectors in `ℝ⁴` (`φ₀ = e₀`, `φ₁ = e₁`, `φ₂ = (e₀ - e₁) / √2`) whose
orthogonal hyperplanes do norm retrieval with fewer hyperplanes than the ambient dimension. -/
noncomputable def ex34NormalVec : Fin 3 → EuclideanSpace ℝ (Fin 4) :=
  twoDimThreeLineNormalVec 4 (by decide)

/-- Definitional equation for `ex34NormalVec`. -/
theorem ex34NormalVec_def :
    ex34NormalVec = twoDimThreeLineNormalVec 4 (by decide) := by rfl

@[simp]
theorem ex34NormalVec_zero :
    ex34NormalVec 0 = EuclideanSpace.basisFun (Fin 4) ℝ 0 := by
  rw [ex34NormalVec_def, twoDimThreeLineNormalVec_def]; rfl

@[simp]
theorem ex34NormalVec_one :
    ex34NormalVec 1 = EuclideanSpace.basisFun (Fin 4) ℝ 1 := by
  rw [ex34NormalVec_def, twoDimThreeLineNormalVec_def]; rfl

@[simp]
theorem ex34NormalVec_two :
    ex34NormalVec 2 =
      (1 / √2) • (EuclideanSpace.basisFun (Fin 4) ℝ 0 - EuclideanSpace.basisFun (Fin 4) ℝ 1) := by
  rw [ex34NormalVec_def, twoDimThreeLineNormalVec_def]; rfl

/-- Three hyperplanes in `ℝ⁴` defined as `W i = (ℝ ∙ ex34NormalVec i)ᗮ`. -/
noncomputable def ex34Subspace (i : Fin 3) : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
  (ℝ ∙ ex34NormalVec i)ᗮ

/-- Definitional equation for `ex34Subspace`. -/
theorem ex34Subspace_def (i : Fin 3) :
    ex34Subspace i = (ℝ ∙ ex34NormalVec i)ᗮ := by rfl

/-- Membership characterization for `ex34Subspace`. -/
@[simp, grind =]
theorem mem_ex34Subspace_iff (i : Fin 3) (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ ex34Subspace i ↔ ⟪ex34NormalVec i, x⟫_ℝ = 0 := by
  rw [ex34Subspace_def, Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- Every `ex34Subspace i` is a hyperplane in `ℝ⁴`. -/
theorem ex34Subspace_isHyperplane (i : Fin 3) : IsHyperplane (ex34Subspace i) := by
  rw [ex34Subspace_def, ex34NormalVec_def]
  exact orthogonal_span_singleton_isHyperplane
    (norm_ne_zero_iff.mp
      (by rw [twoDimThreeLineNormalVec_norm 4 (by decide) i]; exact one_ne_zero))

/-- The normal vectors `ex34NormalVec` are linearly dependent (`φ₀ - φ₁ - √2 φ₂ = 0`). -/
theorem not_linearIndependent_ex34NormalVec : ¬ LinearIndependent ℝ ex34NormalVec := by
  rw [ex34NormalVec_def]; exact twoDimThreeLineNormalVec_not_linearIndependent 4 (by decide)

/-- The orthogonal complements `(ex34Subspace i)ᗮ` are not independent in `ℝ⁴`. -/
theorem not_iSupIndep_ex34Subspace_orthogonal :
    ¬ iSupIndep (fun i ↦ (ex34Subspace i)ᗮ) := by
  intro hindep
  have hmem : ∀ i, ex34NormalVec i ∈ (ex34Subspace i)ᗮ ∧ ex34NormalVec i ≠ 0 := fun i ↦ by
    rw [ex34Subspace_def]
    refine ⟨Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self _), ?_⟩
    rw [ex34NormalVec_def]
    exact norm_ne_zero_iff.mp
      (by rw [twoDimThreeLineNormalVec_norm 4 (by decide) i]; exact one_ne_zero)
  exact not_linearIndependent_ex34NormalVec
    ((iSupIndep_orthogonal_iff_forall_linearIndependent ex34Subspace_isHyperplane).mp
      hindep ex34NormalVec hmem)

/-- Three hyperplanes `ex34Subspace` in `ℝ⁴` do norm retrieval (`3 < 4`), showing that
independence of `(W i)ᗮ` cannot be dropped from the hyperplane cardinality bound. -/
theorem ex34Subspace_doesNormRetrieval : SubspacesDoNormRetrieval ex34Subspace := by
  have heq : ex34Subspace = fun i ↦ (ℝ ∙ twoDimThreeLineNormalVec 4 (by decide) i)ᗮ := by
    funext i; rw [ex34Subspace_def, ex34NormalVec_def]
  convert twoDimThreeLine_doesNormRetrieval 4 (by decide)

/-- The hyperplane family `ex34Subspace` has strictly fewer subspaces than `finrank ℝ ℝ⁴`. -/
theorem ex34_card_lt_finrank :
    Fintype.card (Fin 3) < Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp

end Examples33And34

/-! ### Theorem 3.5: orthogonal extension, counterexample, and sharp repair -/

section Theorem35

/-- Orthogonal projection onto `U ⊔ Kᗮ` splits cleanly on `x + z` (`x ∈ K`, `z ∈ Kᗮ`)
whenever `U ≤ K`. -/
theorem starProjection_sup_orthogonal_add
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K U : Submodule ℝ H} [U.HasOrthogonalProjection] [(U ⊔ Kᗮ).HasOrthogonalProjection]
    (hUK : U ≤ K) {x z : H} (hx : x ∈ K) (hz : z ∈ Kᗮ) :
    (U ⊔ Kᗮ).starProjection (x + z) = U.starProjection x + z := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((U ⊔ Kᗮ).add_mem (Submodule.mem_sup_left (U.starProjection_apply_mem x))
      (Submodule.mem_sup_right hz)) fun w hw ↦ ?_
  rw [Submodule.mem_sup] at hw
  rcases hw with ⟨u, hu, l, hl, rfl⟩
  have hsplit : (x + z) - (U.starProjection x + z) = x - U.starProjection x := by abel
  rw [hsplit, inner_add_right]
  have h1 : ⟪x - U.starProjection x, u⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' U _).mp (U.sub_starProjection_mem_orthogonal x) u hu
  have h2 : ⟪x - U.starProjection x, l⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' K l).mp hl _
      (K.sub_mem hx (hUK (U.starProjection_apply_mem x)))
  rw [h1, h2, add_zero]

/-- Orthogonal projection onto `U ⊔ Kᗮ` decomposes via `K.starProjection` and
`Kᗮ.starProjection` whenever `U ≤ K`. -/
theorem starProjection_sup_orthogonal_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K U : Submodule ℝ H} [K.HasOrthogonalProjection] [U.HasOrthogonalProjection]
    [(U ⊔ Kᗮ).HasOrthogonalProjection] (hUK : U ≤ K) (v : H) :
    (U ⊔ Kᗮ).starProjection v = U.starProjection (K.starProjection v) + Kᗮ.starProjection v := by
  have hv : v = K.starProjection v + Kᗮ.starProjection v :=
    (K.starProjection_add_starProjection_orthogonal v).symm
  conv_lhs => rw [hv]
  exact starProjection_sup_orthogonal_add hUK (K.starProjection_apply_mem v)
    (Kᗮ.starProjection_apply_mem v)

/-- For a subspace `W₀ : Submodule ℝ K`, projecting `(x : H)` (`x : K`) onto `W₀.map K.subtype`
agrees with coercing `W₀.starProjection x`. -/
theorem map_subtype_starProjection_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Submodule ℝ H} (W₀ : Submodule ℝ K)
    [W₀.HasOrthogonalProjection] [(W₀.map K.subtype).HasOrthogonalProjection] (x : K) :
    (W₀.map K.subtype).starProjection (x : H) = ((W₀.starProjection x : K) : H) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.mem_map_of_mem (W₀.starProjection_apply_mem x)) fun w hw ↦ ?_
  rcases Submodule.mem_map.mp hw with ⟨w', hw', rfl⟩
  change ⟪((x - W₀.starProjection x : K) : H), (w' : H)⟫_ℝ = 0
  rw [← Submodule.coe_inner K (x - W₀.starProjection x) w']
  exact (Submodule.mem_orthogonal' W₀ _).mp (W₀.sub_starProjection_mem_orthogonal x) w' hw'

/-- Hyperplane preservation under `W ↦ W ⊔ Kᗮ` in finite dimensions. -/
theorem isHyperplane_sup_orthogonal_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {K W : Submodule ℝ H} (hWK : W ≤ K) :
    IsHyperplane (W ⊔ Kᗮ) ↔ Module.finrank ℝ W + 1 = Module.finrank ℝ K := by
  rw [isHyperplane_iff_finrank_add_one]
  have hdisj : W ⊓ Kᗮ = ⊥ :=
    eq_bot_iff.mpr fun x hx ↦
      (disjoint_iff.mp K.orthogonal_disjoint) ▸ (⟨hWK hx.1, hx.2⟩ : x ∈ K ⊓ Kᗮ)
  have hWL := Submodule.finrank_sup_add_finrank_inf_eq W Kᗮ
  rw [hdisj, finrank_bot, add_zero] at hWL
  have hKL := K.finrank_add_finrank_orthogonal
  omega

/-- Hyperplane preservation under `W₀ ↦ W₀.map K.subtype ⊔ Kᗮ`. -/
theorem isHyperplane_map_subtype_sup_orthogonal_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {K : Submodule ℝ H} (W₀ : Submodule ℝ K) :
    IsHyperplane (W₀.map K.subtype ⊔ Kᗮ) ↔ IsHyperplane W₀ := by
  rw [isHyperplane_sup_orthogonal_iff (Submodule.map_subtype_le K W₀),
    isHyperplane_iff_finrank_add_one, Submodule.finrank_map_subtype_eq K W₀]

private lemma mem_affineSpan_range_iff_exists_finsupp
    {V ι : Type*} [AddCommGroup V] [Module ℝ V] {p : ι → V} {x : V} :
    x ∈ affineSpan ℝ (Set.range p) ↔
      ∃ c : ι →₀ ℝ, c.sum (fun _ r ↦ r) = 1 ∧ c.sum (fun i r ↦ r • p i) = x := by
  classical
  rw [mem_affineSpan_iff_eq_affineCombination]
  refine ⟨fun ⟨s, w, hw1, hwx⟩ ↦ ?_, fun ⟨c, hc1, hcx⟩ ↦ ?_⟩
  · have hlin : s.affineCombination ℝ p w = ∑ i ∈ s, w i • p i :=
      s.affineCombination_eq_linear_combination p w hw1
    let c : ι →₀ ℝ := Finsupp.onFinset s (fun i ↦ if i ∈ s then w i else 0) fun i hi ↦ by
      by_contra hns; simp [hns] at hi
    refine ⟨c, ?_, ?_⟩
    · dsimp only [c]
      rw [Finsupp.onFinset_sum _ (fun _ ↦ rfl)]
      exact (Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h).trans hw1
    · dsimp only [c]
      rw [Finsupp.onFinset_sum _ (fun i ↦ zero_smul ℝ (p i))]
      calc ∑ i ∈ s, (if i ∈ s then w i else 0) • p i
          = ∑ i ∈ s, w i • p i := Finset.sum_congr rfl fun i hi ↦ by
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
        _ = s.affineCombination ℝ p w := hlin.symm
        _ = x := hwx.symm
  · refine ⟨c.support, c, hc1, ?_⟩
    rw [c.support.affineCombination_eq_linear_combination p c hc1]
    exact hcx.symm

/-- Let `K` be a subspace of a finite-dimensional real inner product space `H` with `Kᗮ ≠ ⊥`,
and let `W : ι → Submodule ℝ H` satisfy `∀ i, W i ≤ K`. Then `{W i ⊔ Kᗮ}` does norm retrieval in
`H` if and only if `ι` is nonempty and every `x ∈ K` lies in the affine span of
`{(W i).starProjection x}_{i ∈ ι}`. -/
theorem subspacesDoNormRetrieval_sup_orthogonal_iff_affineSpan
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {K : Submodule ℝ H} (hK : Kᗮ ≠ ⊥)
    {W : ι → Submodule ℝ H} (hWK : ∀ i, W i ≤ K) :
    SubspacesDoNormRetrieval (fun i ↦ W i ⊔ Kᗮ) ↔
      Nonempty ι ∧ ∀ x ∈ K,
        x ∈ affineSpan ℝ (Set.range fun i ↦ (W i).starProjection x) := by
  rw [subspacesDoNormRetrieval_iff_forall_mem_span]
  refine ⟨fun hspan ↦ ?_, fun ⟨_, haff⟩ v _ ↦ ?_⟩
  · obtain ⟨z₀, hz₀, hz₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    have hι : Nonempty ι := by
      have hz₀_span := hspan z₀ hz₀_ne
      by_contra hempty
      have : IsEmpty ι := not_nonempty_iff.mp hempty
      rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hz₀_span
      exact hz₀_ne hz₀_span
    refine ⟨hι, fun x hx ↦ ?_⟩
    have hxz_ne : x + z₀ ≠ 0 := by
      intro h0
      have hxz_eq : x = -z₀ := eq_neg_of_add_eq_zero_left h0
      rw [hxz_eq] at hx
      have hbot : z₀ ∈ K ⊓ Kᗮ := ⟨by simpa using K.neg_mem hx, hz₀⟩
      rw [(disjoint_iff.mp K.orthogonal_disjoint), Submodule.mem_bot] at hbot
      exact hz₀_ne hbot
    have hxz_span := hspan (x + z₀) hxz_ne
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hxz_span
    obtain ⟨c, hc⟩ := hxz_span
    have hsplit : (c.sum fun i r ↦ r • (W i).starProjection x) + (c.sum fun _ r ↦ r) • z₀ =
        x + z₀ := by
      calc (c.sum fun i r ↦ r • (W i).starProjection x) + (c.sum fun _ r ↦ r) • z₀
          = (c.sum fun i r ↦ r • (W i).starProjection x) + (c.sum fun _ r ↦ r • z₀) := by
              congr 1; simp [Finsupp.sum, Finset.sum_smul]
        _ = c.sum fun i r ↦ r • ((W i).starProjection x + z₀) := by
              simp only [Finsupp.sum, ← Finset.sum_add_distrib, smul_add]
        _ = c.sum fun i r ↦ r • (W i ⊔ Kᗮ).starProjection (x + z₀) :=
              Finsupp.sum_congr fun i _ ↦ by rw [starProjection_sup_orthogonal_add (hWK i) hx hz₀]
        _ = x + z₀ := hc
    have hK_mem : (c.sum fun i r ↦ r • (W i).starProjection x) - x ∈ K :=
      K.sub_mem (K.sum_mem fun i _ ↦ K.smul_mem _ (hWK i ((W i).starProjection_apply_mem x))) hx
    have hdiff_eq : (c.sum fun i r ↦ r • (W i).starProjection x) - x =
        (1 - c.sum fun _ r ↦ r) • z₀ := by
      rw [sub_smul, one_smul]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ x]; exact hsplit)
    have hinf : (c.sum fun i r ↦ r • (W i).starProjection x) - x ∈ K ⊓ Kᗮ :=
      ⟨hK_mem, hdiff_eq ▸ Kᗮ.smul_mem _ hz₀⟩
    rw [(disjoint_iff.mp K.orthogonal_disjoint), Submodule.mem_bot] at hinf
    have hc1 : c.sum (fun _ r ↦ r) = 1 := by
      rcases smul_eq_zero.mp (hdiff_eq.symm.trans hinf) with h0 | h0
      · linarith
      · exact absurd h0 hz₀_ne
    exact mem_affineSpan_range_iff_exists_finsupp.mpr ⟨c, hc1, sub_eq_zero.mp hinf⟩
  · let x := K.starProjection v
    let z := Kᗮ.starProjection v
    obtain ⟨c, hc1, hcx⟩ := mem_affineSpan_range_iff_exists_finsupp.mp
      (haff x (K.starProjection_apply_mem v))
    rw [Finsupp.mem_span_range_iff_exists_finsupp]
    refine ⟨c, ?_⟩
    calc (c.sum fun i r ↦ r • (W i ⊔ Kᗮ).starProjection v)
        = c.sum fun i r ↦ r • ((W i).starProjection x + z) :=
            Finsupp.sum_congr fun i _ ↦ by rw [starProjection_sup_orthogonal_apply (hWK i) v]
      _ = (c.sum fun i r ↦ r • (W i).starProjection x) + (c.sum fun _ r ↦ r • z) := by
            simp only [Finsupp.sum, smul_add, Finset.sum_add_distrib]
      _ = x + (c.sum fun _ r ↦ r) • z := by
            rw [hcx]; congr 1; simp [Finsupp.sum, Finset.sum_smul]
      _ = v := by rw [hc1, one_smul]; exact K.starProjection_add_starProjection_orthogonal v

/-- Explicit `Finsupp` characterization equivalent to
`subspacesDoNormRetrieval_sup_orthogonal_iff_affineSpan`. -/
theorem subspacesDoNormRetrieval_sup_orthogonal_iff_finsupp
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {K : Submodule ℝ H} (hK : Kᗮ ≠ ⊥)
    {W : ι → Submodule ℝ H} (hWK : ∀ i, W i ≤ K) :
    SubspacesDoNormRetrieval (fun i ↦ W i ⊔ Kᗮ) ↔
      Nonempty ι ∧ ∀ x ∈ K, ∃ c : ι →₀ ℝ,
        c.sum (fun _ r ↦ r) = 1 ∧ c.sum (fun i r ↦ r • (W i).starProjection x) = x := by
  rw [subspacesDoNormRetrieval_sup_orthogonal_iff_affineSpan hK hWK]
  simp_rw [mem_affineSpan_range_iff_exists_finsupp]

/-- For an orthonormal basis `b : OrthonormalBasis (Fin n) ℝ H`, the orthogonal complement of
`span {b j | j.1 < k}` is `span {b j | k ≤ j.1}`. -/
theorem orthogonal_span_lt_eq_span_ge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ H) (k : ℕ) :
    (Submodule.span ℝ (b '' {j : Fin n | j.1 < k}))ᗮ =
      Submodule.span ℝ (b '' {j : Fin n | k ≤ j.1}) := by
  have : FiniteDimensional ℝ H := b.toBasis.finiteDimensional_of_finite
  let s₁ : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.1 < k)
  let s₂ : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1)
  have hK_eq : Submodule.span ℝ (b '' {j : Fin n | j.1 < k}) =
      Submodule.span ℝ (Set.range fun j : s₁ ↦ b j.1) := by
    congr 1; ext x; simp [s₁]
  have hL_eq : Submodule.span ℝ (b '' {j : Fin n | k ≤ j.1}) =
      Submodule.span ℝ (Set.range fun j : s₂ ↦ b j.1) := by
    congr 1; ext x; simp [s₂]
  have hle : Submodule.span ℝ (b '' {j : Fin n | k ≤ j.1}) ≤
      (Submodule.span ℝ (b '' {j : Fin n | j.1 < k}))ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal']
    intro z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨i, hi, rfl⟩
      exact b.orthonormal.inner_eq_zero (fun h ↦ by
        have hi' : i.1 < k := hi; have hj' : k ≤ j.1 := hj; omega)
    | zero => simp
    | add u v _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
    | smul r u _ hu => rw [inner_smul_right, hu, mul_zero]
  have hli1 : LinearIndependent ℝ (fun j : s₁ ↦ b j.1) :=
    b.toBasis.linearIndependent.comp Subtype.val Subtype.coe_injective
  have hli2 : LinearIndependent ℝ (fun j : s₂ ↦ b j.1) :=
    b.toBasis.linearIndependent.comp Subtype.val Subtype.coe_injective
  have hfr1 : Module.finrank ℝ (Submodule.span ℝ (b '' {j : Fin n | j.1 < k})) = s₁.card := by
    rw [hK_eq, finrank_span_eq_card hli1, Fintype.card_coe]
  have hfr2 : Module.finrank ℝ (Submodule.span ℝ (b '' {j : Fin n | k ≤ j.1})) = s₂.card := by
    rw [hL_eq, finrank_span_eq_card hli2, Fintype.card_coe]
  have hpart : s₁.card + s₂.card = n := by
    have hdisj : Disjoint s₁ s₂ := Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by omega
    have hunion : s₁ ∪ s₂ = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, s₁, s₂]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hfr_H : Module.finrank ℝ H = n := by
    rw [Module.finrank_eq_card_basis b.toBasis, Fintype.card_fin]
  have hsum := (Submodule.span ℝ (b '' {j : Fin n | j.1 < k})).finrank_add_finrank_orthogonal
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- When `k < n`, `span {b j | k ≤ j.1}` is nontrivial. -/
theorem span_ge_ne_bot
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n k : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ H) (hkn : k < n) :
    Submodule.span ℝ (b '' {j : Fin n | k ≤ j.1}) ≠ ⊥ := by
  intro hbot
  have hmem : b ⟨k, hkn⟩ ∈ Submodule.span ℝ (b '' {j : Fin n | k ≤ j.1}) :=
    Submodule.subset_span ⟨⟨k, hkn⟩, show k ≤ (⟨k, hkn⟩ : Fin n).1 from le_rfl, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have hnorm := b.orthonormal.norm_eq_one ⟨k, hkn⟩
  rw [hmem, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Given an orthonormal basis `b : OrthonormalBasis (Fin n) ℝ H`, `k < n`,
`K = span {b j | j.1 < k}`, `L = span {b j | k ≤ j.1}`, and `W : ι → Submodule ℝ H` with
`∀ i, W i ≤ K`, `{W i ⊔ L}` does norm retrieval in `H` if and only if `ι` is nonempty and every
`x ∈ K` lies in the affine span of `{(W i).starProjection x}`. -/
theorem subspacesDoNormRetrieval_onb_sup_iff_affineSpan
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {n k : ℕ} (b : OrthonormalBasis (Fin n) ℝ H) (hkn : k < n)
    {W : ι → Submodule ℝ H}
    (hWK : ∀ i, W i ≤ Submodule.span ℝ (b '' {j : Fin n | j.1 < k})) :
    SubspacesDoNormRetrieval
        (fun i ↦ W i ⊔ Submodule.span ℝ (b '' {j : Fin n | k ≤ j.1})) ↔
      Nonempty ι ∧ ∀ x ∈ Submodule.span ℝ (b '' {j : Fin n | j.1 < k}),
        x ∈ affineSpan ℝ (Set.range fun i ↦ (W i).starProjection x) := by
  have hL : (Submodule.span ℝ (b '' {j : Fin n | j.1 < k}))ᗮ =
      Submodule.span ℝ (b '' {j : Fin n | k ≤ j.1}) :=
    orthogonal_span_lt_eq_span_ge b k
  have hK : (Submodule.span ℝ (b '' {j : Fin n | j.1 < k}))ᗮ ≠ ⊥ := by
    rw [hL]; exact span_ge_ne_bot b hkn
  simpa only [← hL] using subspacesDoNormRetrieval_sup_orthogonal_iff_affineSpan hK hWK

/-- For `W₀ : ι → Submodule ℝ K` with `K = span {b j | j.1 < k}` and `L = span {b j | k ≤ j.1}`
(`k < n`), `{(W₀ i).map K.subtype ⊔ L}` does norm retrieval in `H` if and only if `ι` is nonempty
and every `x : K` lies in the affine span of `{(W₀ i).starProjection x}`. -/
theorem subspacesDoNormRetrieval_onb_map_sup_iff_affineSpan
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {n k : ℕ} (b : OrthonormalBasis (Fin n) ℝ H) (hkn : k < n)
    (W₀ : ι → Submodule ℝ (Submodule.span ℝ (b '' {j : Fin n | j.1 < k}))) :
    SubspacesDoNormRetrieval (fun i ↦
        (W₀ i).map (Submodule.span ℝ (b '' {j : Fin n | j.1 < k})).subtype ⊔
          Submodule.span ℝ (b '' {j : Fin n | k ≤ j.1})) ↔
      Nonempty ι ∧ ∀ x : Submodule.span ℝ (b '' {j : Fin n | j.1 < k}),
        x ∈ affineSpan ℝ (Set.range fun i ↦ (W₀ i).starProjection x) := by
  let K := Submodule.span ℝ (b '' {j : Fin n | j.1 < k})
  rw [subspacesDoNormRetrieval_onb_sup_iff_affineSpan b hkn
    (fun i ↦ Submodule.map_subtype_le K (W₀ i))]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨c, hc1, hcx⟩ := mem_affineSpan_range_iff_exists_finsupp.mp (h x.1 x.2)
    refine mem_affineSpan_range_iff_exists_finsupp.mpr ⟨c, hc1, Subtype.ext ?_⟩
    have hsum_coe : ((c.sum fun i r ↦ r • (W₀ i).starProjection x : K) : H) =
        c.sum fun i r ↦ r • ((W₀ i).map K.subtype).starProjection x.1 := by
      simp only [Finsupp.sum, Submodule.coe_sum, SetLike.val_smul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_subtype_starProjection_apply (W₀ i) x]
    exact hsum_coe.trans hcx
  · obtain ⟨c, hc1, hcx⟩ := mem_affineSpan_range_iff_exists_finsupp.mp (h ⟨x, hx⟩)
    refine mem_affineSpan_range_iff_exists_finsupp.mpr ⟨c, hc1, ?_⟩
    have hsum_coe : (c.sum fun i r ↦ r • ((W₀ i).map K.subtype).starProjection x) =
        ((c.sum fun i r ↦ r • (W₀ i).starProjection ⟨x, hx⟩ : K) : H) := by
      simp only [Finsupp.sum, Submodule.coe_sum, SetLike.val_smul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_subtype_starProjection_apply (W₀ i) ⟨x, hx⟩]
    exact hsum_coe.trans (congrArg Subtype.val hcx)

/-! #### Counterexample to orthogonal-complement norm-retrieval lifting -/

/-- Base subspace `K = span {e₀, e₁}` of `ℝ³` for the orthogonal-extension counterexample. -/
noncomputable def counterexample35Base : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ (EuclideanSpace.basisFun (Fin 3) ℝ '' {j : Fin 3 | j.1 < 2})

/-- Definitional equation for `counterexample35Base`. -/
theorem counterexample35Base_def :
    counterexample35Base =
      Submodule.span ℝ (EuclideanSpace.basisFun (Fin 3) ℝ '' {j : Fin 3 | j.1 < 2}) := by rfl

/-- Complementary subspace `L = span {e₂}` of `ℝ³` for the orthogonal-extension counterexample. -/
noncomputable def counterexample35Complement : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ (EuclideanSpace.basisFun (Fin 3) ℝ '' {j : Fin 3 | 2 ≤ j.1})

/-- Definitional equation for `counterexample35Complement`. -/
theorem counterexample35Complement_def :
    counterexample35Complement =
      Submodule.span ℝ (EuclideanSpace.basisFun (Fin 3) ℝ '' {j : Fin 3 | 2 ≤ j.1}) := by rfl

/-- Two orthogonal hyperplanes `W₀ = ℝ ∙ e₁` and `W₁ = ℝ ∙ e₀` inside `counterexample35Base`. -/
noncomputable def counterexample35Subspace : Fin 2 → Submodule ℝ counterexample35Base :=
  fun i ↦ match i with
    | 0 => ℝ ∙ ⟨EuclideanSpace.basisFun (Fin 3) ℝ 1,
        by rw [counterexample35Base_def]; exact Submodule.subset_span ⟨1, by decide, rfl⟩⟩
    | 1 => ℝ ∙ ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0,
        by rw [counterexample35Base_def]; exact Submodule.subset_span ⟨0, by decide, rfl⟩⟩

/-- Definitional equation for `counterexample35Subspace`. -/
theorem counterexample35Subspace_def :
    counterexample35Subspace = fun i : Fin 2 ↦ match i with
      | 0 => ℝ ∙ ⟨EuclideanSpace.basisFun (Fin 3) ℝ 1,
          by rw [counterexample35Base_def]; exact Submodule.subset_span ⟨1, by decide, rfl⟩⟩
      | 1 => ℝ ∙ ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0,
          by rw [counterexample35Base_def]; exact Submodule.subset_span ⟨0, by decide, rfl⟩⟩ := by
  rfl

private lemma counterexample35_mem_K (x : counterexample35Base) :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    (x : EuclideanSpace ℝ (Fin 3)) = x.1 0 • e 0 + x.1 1 • e 1 ∧ x.1 2 = 0 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hzero : ∀ y ∈ Submodule.span ℝ (e '' {j : Fin 3 | j.1 < 2}), y 2 = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨j, hj, rfl⟩
      have hne : (2 : Fin 3) ≠ j := fun h ↦ by
        have hj' : j.1 < 2 := hj; have : j.1 = 2 := congrArg Fin.val h.symm; omega
      dsimp only [e]
      rw [EuclideanSpace.basisFun_apply, PiLp.single_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    | zero => simp
    | add u v _ _ hu hv => simp [hu, hv]
    | smul r u _ hu => simp [hu]
  have hx2 : x.1 2 = 0 := hzero x.1 ((congrArg (x.1 ∈ ·) counterexample35Base_def).mp x.2)
  refine ⟨?_, hx2⟩
  have hs := e.sum_repr x.1
  rw [Fin.sum_univ_three, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_repr, hx2, zero_smul, add_zero] at hs
  exact hs.symm

/-- Both `counterexample35Subspace 0` and `counterexample35Subspace 1` are hyperplanes in
`counterexample35Base`. -/
theorem counterexample35_isHyperplane (i : Fin 2) :
    IsHyperplane (counterexample35Subspace i) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hfin : Module.finrank ℝ counterexample35Base = 2 := by
    rw [counterexample35Base_def]
    let s : Finset (Fin 3) := Finset.univ.filter (fun j : Fin 3 ↦ j.1 < 2)
    have hset : e '' {j : Fin 3 | j.1 < 2} = Set.range (fun j : s ↦ e j.1) := by
      ext x
      exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩, h⟩,
        fun ⟨⟨j, hj⟩, h⟩ ↦ ⟨j, (Finset.mem_filter.mp hj).2, h⟩⟩
    have hli : LinearIndependent ℝ (fun j : s ↦ e j.1) :=
      e.toBasis.linearIndependent.comp Subtype.val Subtype.coe_injective
    rw [hset, finrank_span_eq_card hli, Fintype.card_coe]; decide
  rw [isHyperplane_iff_finrank_add_one, hfin, counterexample35Subspace_def]
  fin_cases i
  · have hne : (⟨e 1, by
        rw [counterexample35Base_def]; exact Submodule.subset_span ⟨1, by decide, rfl⟩⟩ :
        counterexample35Base) ≠ 0 := fun h ↦ by
      have hn := e.orthonormal.norm_eq_one 1
      have h0 : e 1 = 0 := congrArg Subtype.val h
      rw [h0, norm_zero] at hn; exact zero_ne_one hn
    rw [finrank_span_singleton hne]
  · have hne : (⟨e 0, by
        rw [counterexample35Base_def]; exact Submodule.subset_span ⟨0, by decide, rfl⟩⟩ :
        counterexample35Base) ≠ 0 := fun h ↦ by
      have hn := e.orthonormal.norm_eq_one 0
      have h0 : e 0 = 0 := congrArg Subtype.val h
      rw [h0, norm_zero] at hn; exact zero_ne_one hn
    rw [finrank_span_singleton hne]

/-- `{counterexample35Subspace 0, counterexample35Subspace 1}` does norm retrieval in
`counterexample35Base`. -/
theorem counterexample35_doesNormRetrieval_subspace :
    SubspacesDoNormRetrieval counterexample35Subspace := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let v₀ : counterexample35Base :=
    ⟨e 0, by rw [counterexample35Base_def]; exact Submodule.subset_span ⟨0, by decide, rfl⟩⟩
  let v₁ : counterexample35Base :=
    ⟨e 1, by rw [counterexample35Base_def]; exact Submodule.subset_span ⟨1, by decide, rfl⟩⟩
  have hv₀_norm : ‖v₀‖ = 1 := e.orthonormal.norm_eq_one 0
  have hv₁_norm : ‖v₁‖ = 1 := e.orthonormal.norm_eq_one 1
  have hproj_norm : ∀ x : counterexample35Base,
      ‖(counterexample35Subspace 0).starProjection x‖ ^ 2 +
      ‖(counterexample35Subspace 1).starProjection x‖ ^ 2 = ‖x‖ ^ 2 := fun x ↦ by
    obtain ⟨hx_repr, _⟩ := counterexample35_mem_K x
    have hx_sub : x = x.1 0 • v₀ + x.1 1 • v₁ := Subtype.ext hx_repr
    have hW0 : counterexample35Subspace 0 = ℝ ∙ v₁ := by rw [counterexample35Subspace_def]
    have hW1 : counterexample35Subspace 1 = ℝ ∙ v₀ := by rw [counterexample35Subspace_def]
    have hP0 : (counterexample35Subspace 0).starProjection x = x.1 1 • v₁ := by
      rw [starProjection_congr_eq hW0 x, Submodule.starProjection_unit_singleton ℝ hv₁_norm x]
      congr 1; exact EuclideanSpace.basisFun_inner (Fin 3) ℝ x.1 1
    have hP1 : (counterexample35Subspace 1).starProjection x = x.1 0 • v₀ := by
      rw [starProjection_congr_eq hW1 x, Submodule.starProjection_unit_singleton ℝ hv₀_norm x]
      congr 1; exact EuclideanSpace.basisFun_inner (Fin 3) ℝ x.1 0
    rw [hP0, hP1, norm_smul, norm_smul, hv₁_norm, hv₀_norm, mul_one, mul_one,
      Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
    have horth : Orthonormal ℝ (fun b : Fin 2 ↦ match b with | 0 => v₀ | 1 => v₁) := by
      refine ⟨fun k ↦ by fin_cases k <;> simp [hv₀_norm, hv₁_norm], fun j k hjk ↦ ?_⟩
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · rw [Submodule.coe_inner]; exact e.orthonormal.inner_eq_zero (i := 0) (j := 1) (by decide)
      · rw [Submodule.coe_inner]; exact e.orthonormal.inner_eq_zero (i := 1) (j := 0) (by decide)
      · exact absurd rfl hjk
    have hx_norm : ‖x‖ ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 := by
      conv_lhs => rw [hx_sub]
      exact norm_sq_smul_add_smul_of_orthonormal horth (i := 0) (j := 1) (by decide)
        (x.1 0) (x.1 1)
    linarith
  rw [subspacesDoNormRetrieval_iff]
  intro x y hxy
  exact (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg y)).mp
    (by rw [← hproj_norm x, ← hproj_norm y, hxy 0, hxy 1])

/-- The lifted subspaces `(counterexample35Subspace i).map _ ⊔ counterexample35Complement` are
hyperplanes in `ℝ³`. -/
theorem counterexample35_lifted_isHyperplane (i : Fin 2) :
    IsHyperplane ((counterexample35Subspace i).map counterexample35Base.subtype ⊔
      counterexample35Complement) := by
  have hL : counterexample35Baseᗮ = counterexample35Complement := by
    rw [counterexample35Base_def, counterexample35Complement_def]
    exact orthogonal_span_lt_eq_span_ge (EuclideanSpace.basisFun (Fin 3) ℝ) 2
  rw [← hL, isHyperplane_map_subtype_sup_orthogonal_iff]
  exact counterexample35_isHyperplane i

/-- Although `{counterexample35Subspace 0, counterexample35Subspace 1}` are hyperplanes doing norm
retrieval in `K = span {e₀, e₁}`, lifting them to `W_i ⊔ span {e₂}` fails norm retrieval in `ℝ³`
(witnessed by `x = (2, 2, 1)` and `y = (1, 1, 2)`). -/
theorem counterexample35_not_doesNormRetrieval :
    ¬ SubspacesDoNormRetrieval (fun i ↦
      (counterexample35Subspace i).map counterexample35Base.subtype ⊔
        counterexample35Complement) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let Wlift : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    fun i ↦ (counterexample35Subspace i).map counterexample35Base.subtype ⊔
      counterexample35Complement
  have hW_eq : ∀ i : Fin 2, Wlift i = (ℝ ∙ e i.castSucc)ᗮ := fun i ↦ by
    have hle : Wlift i ≤ (ℝ ∙ e i.castSucc)ᗮ := by
      refine sup_le ?_ ?_
      · rw [Submodule.map_le_iff_le_comap]
        intro u hu
        rw [counterexample35Subspace_def] at hu
        fin_cases i <;>
        · rw [Submodule.mem_span_singleton] at hu; rcases hu with ⟨r, rfl⟩
          rw [Submodule.mem_comap, Submodule.coe_subtype, SetLike.val_smul,
            Submodule.mem_orthogonal_singleton_iff_inner_right, inner_smul_right,
            e.orthonormal.inner_eq_zero (by decide), mul_zero]
      · rw [counterexample35Complement_def, Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
        exact e.orthonormal.inner_eq_zero fun h ↦ by
          have hj' : 2 ≤ j.1 := hj; have hi' : (i.castSucc : Fin 3).1 < 2 := i.2
          have : (i.castSucc : Fin 3).1 = j.1 := congrArg Fin.val h; omega
    have hfr1 : Module.finrank ℝ (Wlift i) = 2 := by
      have h1 := (isHyperplane_iff_finrank_add_one (Wlift i)).mp
        (counterexample35_lifted_isHyperplane i)
      simp only [finrank_euclideanSpace_fin] at h1; omega
    have hfr2 : Module.finrank ℝ (ℝ ∙ e i.castSucc)ᗮ = 2 := by
      have hhyp := orthogonal_span_singleton_isHyperplane (norm_ne_zero_iff.mp
        (by rw [e.orthonormal.norm_eq_one i.castSucc]; exact one_ne_zero))
      have h2 := (isHyperplane_iff_finrank_add_one (ℝ ∙ e i.castSucc)ᗮ).mp hhyp
      simp only [finrank_euclideanSpace_fin] at h2; omega
    exact Submodule.eq_of_le_of_finrank_eq hle (hfr1.trans hfr2.symm)
  have hnorm3 : ∀ a b c : ℝ, ‖a • e 0 + b • e 1 + c • e 2‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 :=
    fun a b c ↦ by
      have h12 :=
        norm_sq_smul_add_smul_of_orthonormal e.orthonormal (i := 0) (j := 1) (by decide) a b
      have hinner : ⟪a • e 0 + b • e 1, c • e 2⟫_ℝ = 0 := by
        simp only [inner_add_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          e.orthonormal.inner_eq_zero (i := 0) (j := 2) (by decide),
          e.orthonormal.inner_eq_zero (i := 1) (j := 2) (by decide), mul_zero, add_zero]
      rw [norm_add_sq_real, h12, norm_smul, e.orthonormal.norm_eq_one 2, mul_one,
        Real.norm_eq_abs, sq_abs, hinner]
      ring
  have hP0_eq : ∀ a b c : ℝ,
      (Wlift 0).starProjection (a • e 0 + b • e 1 + c • e 2) = b • e 1 + c • e 2 := fun a b c ↦ by
    have hW0 : Wlift 0 = (ℝ ∙ e 0)ᗮ := hW_eq 0
    rw [starProjection_congr_eq hW0 _, Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_unit_singleton ℝ (e.orthonormal.norm_eq_one 0) _]
    have hin : ⟪e 0, a • e 0 + b • e 1 + c • e 2⟫_ℝ = a := by
      simp [inner_add_right, inner_smul_right, e.orthonormal.norm_eq_one,
        e.orthonormal.inner_eq_zero]
    rw [hin]; module
  have hP1_eq : ∀ a b c : ℝ,
      (Wlift 1).starProjection (a • e 0 + b • e 1 + c • e 2) = a • e 0 + c • e 2 := fun a b c ↦ by
    have hW1 : Wlift 1 = (ℝ ∙ e 1)ᗮ := hW_eq 1
    rw [starProjection_congr_eq hW1 _, Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_unit_singleton ℝ (e.orthonormal.norm_eq_one 1) _]
    have hin : ⟪e 1, a • e 0 + b • e 1 + c • e 2⟫_ℝ = b := by
      simp [inner_add_right, inner_smul_right, e.orthonormal.norm_eq_one,
        e.orthonormal.inner_eq_zero]
    rw [hin]; module
  let x : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • e 0 + (2 : ℝ) • e 1 + (1 : ℝ) • e 2
  let y : EuclideanSpace ℝ (Fin 3) := (1 : ℝ) • e 0 + (1 : ℝ) • e 1 + (2 : ℝ) • e 2
  have hnorm_x : ‖x‖ ^ 2 = 9 := by dsimp [x]; rw [hnorm3]; norm_num
  have hnorm_y : ‖y‖ ^ 2 = 6 := by dsimp [y]; rw [hnorm3]; norm_num
  have hproj_eq : ∀ i : Fin 2, ‖(Wlift i).starProjection x‖ = ‖(Wlift i).starProjection y‖ := by
    intro i
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    fin_cases i
    · change ‖(Wlift 0).starProjection x‖ ^ 2 = ‖(Wlift 0).starProjection y‖ ^ 2
      dsimp [x, y]
      rw [hP0_eq, hP0_eq, norm_sq_smul_add_smul_of_orthonormal e.orthonormal (by decide) 2 1,
        norm_sq_smul_add_smul_of_orthonormal e.orthonormal (by decide) 1 2]
      norm_num
    · change ‖(Wlift 1).starProjection x‖ ^ 2 = ‖(Wlift 1).starProjection y‖ ^ 2
      dsimp [x, y]
      rw [hP1_eq, hP1_eq, norm_sq_smul_add_smul_of_orthonormal e.orthonormal (by decide) 2 1,
        norm_sq_smul_add_smul_of_orthonormal e.orthonormal (by decide) 1 2]
      norm_num
  intro hnr
  have hsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by rw [(subspacesDoNormRetrieval_iff.mp hnr) x y hproj_eq]
  linarith

/-! #### General `n ≥ 3` lifted hyperplane family -/

/-- The three lines in `K = span {e₀, e₁}` inside `ℝⁿ` (`n > 2`) orthogonal to
`twoDimThreeLineNormalVec n hn`. -/
noncomputable def twoDimThreeLineBaseSubspace (n : ℕ) (hn : 2 < n) (i : Fin 3) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (ℝ ∙ twoDimThreeLineNormalVec n hn i)ᗮ ⊓
    Submodule.span ℝ (EuclideanSpace.basisFun (Fin n) ℝ '' {j : Fin n | j.1 < 2})

/-- Definitional equation for `twoDimThreeLineBaseSubspace`. -/
theorem twoDimThreeLineBaseSubspace_def (n : ℕ) (hn : 2 < n) (i : Fin 3) :
    twoDimThreeLineBaseSubspace n hn i =
      (ℝ ∙ twoDimThreeLineNormalVec n hn i)ᗮ ⊓
        Submodule.span ℝ (EuclideanSpace.basisFun (Fin n) ℝ '' {j : Fin n | j.1 < 2}) := by rfl

private lemma twoDimThreeLine_lifted_eq_orthogonal (n : ℕ) (hn : 2 < n) (i : Fin 3) :
    twoDimThreeLineBaseSubspace n hn i ⊔
      Submodule.span ℝ (EuclideanSpace.basisFun (Fin n) ℝ '' {j : Fin n | 2 ≤ j.1}) =
        (ℝ ∙ twoDimThreeLineNormalVec n hn i)ᗮ := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let K := Submodule.span ℝ (e '' {j : Fin n | j.1 < 2})
  let L := Submodule.span ℝ (e '' {j : Fin n | 2 ≤ j.1})
  have hL : Kᗮ = L := orthogonal_span_lt_eq_span_ge e 2
  have hφ_in_K : twoDimThreeLineNormalVec n hn i ∈ K := by
    rw [twoDimThreeLineNormalVec_def]
    fin_cases i
    · exact Submodule.subset_span ⟨⟨0, by omega⟩, by simp, rfl⟩
    · exact Submodule.subset_span ⟨⟨1, by omega⟩, by simp, rfl⟩
    · exact K.smul_mem _ (K.sub_mem (Submodule.subset_span ⟨⟨0, by omega⟩, by simp, rfl⟩)
        (Submodule.subset_span ⟨⟨1, by omega⟩, by simp, rfl⟩))
  have hWK : twoDimThreeLineBaseSubspace n hn i ≤ K := by
    rw [twoDimThreeLineBaseSubspace_def]; exact inf_le_right
  have hle : twoDimThreeLineBaseSubspace n hn i ⊔ L ≤ (ℝ ∙ twoDimThreeLineNormalVec n hn i)ᗮ := by
    refine sup_le (by rw [twoDimThreeLineBaseSubspace_def]; exact inf_le_left) ?_
    rw [← hL]
    exact Submodule.orthogonal_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hφ_in_K))
  have hfin_K : Module.finrank ℝ K = 2 := by
    let s : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.1 < 2)
    have hset : e '' {j : Fin n | j.1 < 2} = Set.range (fun j : s ↦ e j.1) := by
      ext x
      exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩, h⟩,
        fun ⟨⟨j, hj⟩, h⟩ ↦ ⟨j, (Finset.mem_filter.mp hj).2, h⟩⟩
    have hEq : K = Submodule.span ℝ (Set.range fun j : s ↦ e j.1) := by dsimp [K]; rw [hset]
    have hli : LinearIndependent ℝ (fun j : s ↦ e j.1) :=
      e.toBasis.linearIndependent.comp Subtype.val Subtype.coe_injective
    have hs_eq : s = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext j; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hEq, finrank_span_eq_card hli, Fintype.card_coe, hs_eq,
      Finset.card_pair (by intro h; simp [Fin.ext_iff] at h)]
  have hhyp_base :
      Module.finrank ℝ (twoDimThreeLineBaseSubspace n hn i) + 1 = Module.finrank ℝ K := by
    have h1 := Submodule.finrank_add_inf_finrank_orthogonal
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hφ_in_K))
    have hsp : Module.finrank ℝ (ℝ ∙ twoDimThreeLineNormalVec n hn i) = 1 :=
      finrank_span_singleton (norm_ne_zero_iff.mp
        (by rw [twoDimThreeLineNormalVec_norm n hn i]; exact one_ne_zero))
    have hbase : ((ℝ ∙ twoDimThreeLineNormalVec n hn i)ᗮ ⊓ K) =
        twoDimThreeLineBaseSubspace n hn i := (twoDimThreeLineBaseSubspace_def n hn i).symm
    rw [hbase, hsp] at h1; omega
  have hhyp_lift : IsHyperplane (twoDimThreeLineBaseSubspace n hn i ⊔ L) := by
    rw [← hL]; exact (isHyperplane_sup_orthogonal_iff hWK).mpr hhyp_base
  have hfr1 : Module.finrank ℝ ↥(twoDimThreeLineBaseSubspace n hn i ⊔ L) + 1 = n := by
    have h := (isHyperplane_iff_finrank_add_one (twoDimThreeLineBaseSubspace n hn i ⊔ L)).mp
      hhyp_lift
    simpa [finrank_euclideanSpace_fin] using h
  have hfr2 : Module.finrank ℝ (ℝ ∙ twoDimThreeLineNormalVec n hn i)ᗮ + 1 = n := by
    have hhyp := orthogonal_span_singleton_isHyperplane (norm_ne_zero_iff.mp
      (by rw [twoDimThreeLineNormalVec_norm n hn i]; exact one_ne_zero))
    have h := (isHyperplane_iff_finrank_add_one (ℝ ∙ twoDimThreeLineNormalVec n hn i)ᗮ).mp hhyp
    simpa [finrank_euclideanSpace_fin] using h
  have hfr_eq : Module.finrank ℝ ↥(twoDimThreeLineBaseSubspace n hn i ⊔ L) =
      Module.finrank ℝ (ℝ ∙ twoDimThreeLineNormalVec n hn i)ᗮ := by omega
  exact Submodule.eq_of_le_of_finrank_eq hle hfr_eq

/-- For every `n > 2`, the lifted subspaces `twoDimThreeLineBaseSubspace n hn i ⊔ L` are
hyperplanes in `ℝⁿ`. -/
theorem twoDimThreeLine_lifted_isHyperplane (n : ℕ) (hn : 2 < n) (i : Fin 3) :
    IsHyperplane (twoDimThreeLineBaseSubspace n hn i ⊔
      Submodule.span ℝ (EuclideanSpace.basisFun (Fin n) ℝ '' {j : Fin n | 2 ≤ j.1})) := by
  rw [twoDimThreeLine_lifted_eq_orthogonal n hn i]
  exact orthogonal_span_singleton_isHyperplane (norm_ne_zero_iff.mp
    (by rw [twoDimThreeLineNormalVec_norm n hn i]; exact one_ne_zero))

/-- For every `n > 2`, the three lifted hyperplanes
`twoDimThreeLineBaseSubspace n hn i ⊔ span {e_j | 2 ≤ j}` do norm retrieval in `ℝⁿ`. -/
theorem twoDimThreeLine_lifted_doesNormRetrieval (n : ℕ) (hn : 2 < n) :
    SubspacesDoNormRetrieval (fun i : Fin 3 ↦ twoDimThreeLineBaseSubspace n hn i ⊔
      Submodule.span ℝ (EuclideanSpace.basisFun (Fin n) ℝ '' {j : Fin n | 2 ≤ j.1})) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let K := Submodule.span ℝ (e '' {j : Fin n | j.1 < 2})
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by intro h; simp [i₀, i₁, Fin.ext_iff] at h
  have hWK : ∀ i : Fin 3, twoDimThreeLineBaseSubspace n hn i ≤ K := fun i ↦ by
    rw [twoDimThreeLineBaseSubspace_def]; exact inf_le_right
  refine (subspacesDoNormRetrieval_onb_sup_iff_affineSpan e hn hWK).mpr ⟨⟨0⟩, fun x hx ↦ ?_⟩
  have hx_repr : x = x i₀ • e i₀ + x i₁ • e i₁ := by
    have hsupp : ∀ j : Fin n, j ≠ i₀ → j ≠ i₁ → x j = 0 := by
      intro j hj0 hj1
      induction hx using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨m, hm, rfl⟩
        have hm0 : m ≠ j := fun h ↦ by
          have hm' : m.1 < 2 := hm
          rcases (by omega : m.1 = 0 ∨ m.1 = 1) with h0 | h1
          · exact hj0 (h ▸ Fin.ext h0)
          · exact hj1 (h ▸ Fin.ext h1)
        dsimp only [e]
        rw [EuclideanSpace.basisFun_apply, PiLp.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hm0)]
      | zero => simp
      | add u v _ _ hu hv => simp [hu, hv]
      | smul r u _ hu => simp [hu]
    have hs := e.sum_repr x
    simp only [OrthonormalBasis.repr_apply_apply] at hs
    have hin : ∀ j : Fin n, ⟪e j, x⟫_ℝ = x j :=
      fun j ↦ EuclideanSpace.basisFun_inner (Fin n) ℝ x j
    simp_rw [hin] at hs
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin n ↦ j = i₀ ∨ j = i₁)] at hs
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ (j = i₀ ∨ j = i₁)),
        x j • e j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
      rw [hsupp j hj.1 hj.2, zero_smul]
    have hpair : Finset.univ.filter (fun j : Fin n ↦ j = i₀ ∨ j = i₁) = {i₀, i₁} := by
      ext j; simp
    rw [hzero, add_zero, hpair, Finset.sum_pair hi₀₁] at hs
    exact hs.symm
  obtain ⟨hp0_amb, hp1_amb, hp2_amb⟩ := twoDimThreeLine_starProjection_apply n hn x
  have hφ_in_K : ∀ i : Fin 3, twoDimThreeLineNormalVec n hn i ∈ K := fun i ↦ by
    rw [twoDimThreeLineNormalVec_def]
    fin_cases i
    · exact Submodule.subset_span ⟨i₀, by simp [i₀], rfl⟩
    · exact Submodule.subset_span ⟨i₁, by simp [i₁], rfl⟩
    · exact K.smul_mem _ (K.sub_mem (Submodule.subset_span ⟨i₀, by simp [i₀], rfl⟩)
        (Submodule.subset_span ⟨i₁, by simp [i₁], rfl⟩))
  have hP_inf : ∀ i : Fin 3, (twoDimThreeLineBaseSubspace n hn i).starProjection x =
      (ℝ ∙ twoDimThreeLineNormalVec n hn i)ᗮ.starProjection x := fun i ↦ by
    have hmemK : (ℝ ∙ twoDimThreeLineNormalVec n hn i)ᗮ.starProjection x ∈ K := by
      rw [Submodule.starProjection_orthogonal_val,
        Submodule.starProjection_unit_singleton ℝ (twoDimThreeLineNormalVec_norm n hn i) x]
      exact K.sub_mem hx (K.smul_mem _ (hφ_in_K i))
    rw [starProjection_congr_eq (twoDimThreeLineBaseSubspace_def n hn i) x]
    exact starProjection_inf_eq_of_mem hmemK
  have hp0 : (twoDimThreeLineBaseSubspace n hn 0).starProjection x = x i₁ • e i₁ := by
    rw [hP_inf 0, hp0_amb]; conv_lhs => lhs; rw [hx_repr]
    dsimp only [e, i₀, i₁]; module
  have hp1 : (twoDimThreeLineBaseSubspace n hn 1).starProjection x = x i₀ • e i₀ := by
    rw [hP_inf 1, hp1_amb]; conv_lhs => lhs; rw [hx_repr]
    dsimp only [e, i₀, i₁]; module
  have hp2 : (twoDimThreeLineBaseSubspace n hn 2).starProjection x =
      ((x i₀ + x i₁) / 2) • e i₀ + ((x i₀ + x i₁) / 2) • e i₁ := by
    rw [hP_inf 2, hp2_amb]; conv_lhs => lhs; rw [hx_repr]
    dsimp only [e, i₀, i₁]; module
  rw [mem_affineSpan_range_iff_exists_finsupp]
  by_cases hab : x i₀ ^ 2 + x i₁ ^ 2 = 0
  · have ha : x i₀ = 0 := by nlinarith [sq_nonneg (x i₀), sq_nonneg (x i₁)]
    have hb : x i₁ = 0 := by nlinarith [sq_nonneg (x i₀), sq_nonneg (x i₁)]
    refine ⟨Finsupp.single 0 1, by simp, ?_⟩
    rw [Finsupp.sum_single_index (by simp), one_smul, hp0, hb, zero_smul]
    rw [hx_repr, ha, hb, zero_smul, zero_smul, add_zero]
  · let a : ℝ := x i₀
    let b : ℝ := x i₁
    let d : ℝ := a ^ 2 + b ^ 2
    have hd : d ≠ 0 := hab
    let w : Fin 3 → ℝ := ![(b ^ 2 - a * b) / d, (a ^ 2 - a * b) / d, (2 * a * b) / d]
    let c : Fin 3 →₀ ℝ := Finsupp.equivFunOnFinite.symm w
    refine ⟨c, ?_, ?_⟩
    · have hsum : c.sum (fun _ r ↦ r) = ∑ i : Fin 3, w i := by simp [c, Finsupp.sum_fintype]
      rw [hsum, Fin.sum_univ_three]; dsimp [w]; field_simp [hd]; dsimp [d]; ring
    · have hsum : c.sum (fun i r ↦ r • (twoDimThreeLineBaseSubspace n hn i).starProjection x) =
          ∑ i : Fin 3, w i • (twoDimThreeLineBaseSubspace n hn i).starProjection x := by
        simp [c, Finsupp.sum_fintype]
      rw [hsum, Fin.sum_univ_three, hp0, hp1, hp2]
      dsimp [w]
      rw [smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
      have hcoeff0 : (a ^ 2 - a * b) / d * a + (2 * a * b) / d * ((a + b) / 2) = a := by
        field_simp [hd]; dsimp [d]; ring
      have hcoeff1 : (b ^ 2 - a * b) / d * b + (2 * a * b) / d * ((a + b) / 2) = b := by
        field_simp [hd]; dsimp [d]; ring
      calc ((b ^ 2 - a * b) / d * b) • e i₁ + ((a ^ 2 - a * b) / d * a) • e i₀ +
            (((2 * a * b) / d * ((a + b) / 2)) • e i₀ +
              ((2 * a * b) / d * ((a + b) / 2)) • e i₁)
          = ((a ^ 2 - a * b) / d * a + (2 * a * b) / d * ((a + b) / 2)) • e i₀ +
              ((b ^ 2 - a * b) / d * b + (2 * a * b) / d * ((a + b) / 2)) • e i₁ := by module
        _ = a • e i₀ + b • e i₁ := by rw [hcoeff0, hcoeff1]
        _ = x := hx_repr.symm

/-- `ex33Subspace` coincides with the `n = 3` specialization of
`twoDimThreeLine_lifted_doesNormRetrieval`. -/
theorem ex33Subspace_doesNormRetrieval_via_thm35 : SubspacesDoNormRetrieval ex33Subspace := by
  have heq : ex33Subspace = fun i : Fin 3 ↦ twoDimThreeLineBaseSubspace 3 (by decide) i ⊔
      Submodule.span ℝ (EuclideanSpace.basisFun (Fin 3) ℝ '' {j : Fin 3 | 2 ≤ j.1}) := by
    funext i
    rw [twoDimThreeLine_lifted_eq_orthogonal 3 (by decide) i, ex33Subspace_def, ex33NormalVec_def]
  convert twoDimThreeLine_lifted_doesNormRetrieval 3 (by decide)

/-- `ex34Subspace` coincides with the `n = 4` specialization of
`twoDimThreeLine_lifted_doesNormRetrieval`. -/
theorem ex34Subspace_doesNormRetrieval_via_thm35 : SubspacesDoNormRetrieval ex34Subspace := by
  have heq : ex34Subspace = fun i : Fin 3 ↦ twoDimThreeLineBaseSubspace 4 (by decide) i ⊔
      Submodule.span ℝ (EuclideanSpace.basisFun (Fin 4) ℝ '' {j : Fin 4 | 2 ≤ j.1}) := by
    funext i
    rw [twoDimThreeLine_lifted_eq_orthogonal 4 (by decide) i, ex34Subspace_def, ex34NormalVec_def]
  convert twoDimThreeLine_lifted_doesNormRetrieval 4 (by decide)

end Theorem35

end Papers.arxiv_2107_09606
