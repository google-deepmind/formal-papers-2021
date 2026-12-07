module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Sababheh, Shiva Sheybani, Hamid
   Reza Moradi, "Matrix Fej\'{e}r and Levin-Ste\v{c}kin Inequalities", arXiv:2102.07335v2,
   https://arxiv.org/abs/2102.07335. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.OperatorConvex.Basic
public import Papers.arxiv_2102_07335.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SchurHorn
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Matrix Fejér Inequalities for Convex Functions

This module formalizes Section 2 matrix Fejér weak submajorization inequalities for convex
functions (Theorem 2.1) of Sababheh–Sheybani–Moradi (`arXiv:2102.07335v2`),
together with the valid operator-convex versions—and scalar-convexity counterexamples—of the
unproved Section 1 introductory preview displays (`main.tex` lines 73–79):

1. **Continuity of `cfc` along matrix segments, operator-convex Fejér bounds, and Section 1
   counterexamples**: midpoint algebraic/Rayleigh identities (`midpoint_eq_convex_combo`,
   `re_inner_toEuclideanLin_midpoint`), continuity and entrywise interval integrability of
   $t \mapsto p(t) f((1 - t)A + tB)$, the valid Loewner/eigenvalue Fejér double inequalities
   under `ContinuousLinearMap.IsOperatorConvexOn` (`operatorConvex_fejer_lower_le`,
   `operatorConvex_fejer_upper_le`, `operatorConvex_fejer_lower_eigenvalueLE`,
   `operatorConvex_fejer_upper_eigenvalueLE`), and explicit $2 \times 2$ counterexamples showing
   that the Section 1 eigenvalue preview displays fail under scalar convexity or convex monotonicity
   alone (`counterexample_section1_preview_upper_eigenvalueLE`,
   `counterexample_section1_preview_lower_eigenvalueLE`).
2. **Section 2: Fejér matrix inequalities for convex functions**: Rayleigh quotient Fejér bound
   Eq. (2.3) (`fejer_rayleigh_quotient_le`), integrated Mond–Pečarić bound Eq. (2.4)
   (`fejer_integrated_mond_pecaric_le`), combined midpoint Rayleigh bound Eq. (2.5)
   (`fejer_midpoint_rayleigh_le_integrated_cfc`), Ky Fan / Schur–Horn prefix-sum bound
   (`sum_Iic_re_inner_le_sum_Iic_eigenvalues₀`), Theorem 2.1
   (`matrix_fejer_weakMajorization`), and its Hermite–Hadamard specialization $p(t) = 1$
   (`matrix_hermiteHadamard_weakMajorization`).

## Main declarations

* `Papers.arxiv_2102_07335.isHermitian_cfc`,
  `Papers.arxiv_2102_07335.midpoint_eq_convex_combo`,
  `Papers.arxiv_2102_07335.isHermitian_midpoint`,
  `Papers.arxiv_2102_07335.spectrum_midpoint_subset`,
  `Papers.arxiv_2102_07335.re_inner_toEuclideanLin_midpoint`,
  `Papers.arxiv_2102_07335.isHermitian_cfc_comp`,
  `Papers.arxiv_2102_07335.re_inner_toEuclideanLin_cfc_eq_sum`
* `Papers.arxiv_2102_07335.continuousOn_cfc_convex_combo`,
  `Papers.arxiv_2102_07335.continuousOn_p_smul_cfc`,
  `Papers.arxiv_2102_07335.intervalIntegrable_cfc_convex_combo`,
  `Papers.arxiv_2102_07335.intervalIntegrable_p_smul_cfc`,
  `Papers.arxiv_2102_07335.isHermitian_fejer_rhs`,
  `Papers.arxiv_2102_07335.matrixIntervalIntegral_p_smul_cfc_swap`
* `Papers.arxiv_2102_07335.isOperatorConvexOn_matrix_cfc_le`,
  `Papers.arxiv_2102_07335.operatorConvex_fejer_lower_le`,
  `Papers.arxiv_2102_07335.operatorConvex_fejer_upper_le`,
  `Papers.arxiv_2102_07335.operatorConvex_fejer_lower_eigenvalueLE`,
  `Papers.arxiv_2102_07335.operatorConvex_fejer_upper_eigenvalueLE`,
  `Papers.arxiv_2102_07335.counterexample_section1_preview_upper_eigenvalueLE`,
  `Papers.arxiv_2102_07335.counterexample_section1_preview_lower_eigenvalueLE`
* `Papers.arxiv_2102_07335.fejer_rayleigh_quotient_le`,
  `Papers.arxiv_2102_07335.fejer_integrated_mond_pecaric_le`,
  `Papers.arxiv_2102_07335.fejer_midpoint_rayleigh_le_integrated_cfc`,
  `Papers.arxiv_2102_07335.sum_Iic_re_inner_le_sum_Iic_eigenvalues₀`,
  `Papers.arxiv_2102_07335.matrix_fejer_weakMajorization`,
  `Papers.arxiv_2102_07335.matrix_hermiteHadamard_weakMajorization`

## Source correspondence

Read against `main.tex` (`arXiv:2102.07335v2`):

* Section 1, lines 73–81 (Moslehian 2013): unproved introductory preview remarks (lines 73–79,
  whose pointwise eigenvalue bounds fail under convexity/monotonicity alone, as shown in
  `counterexample_section1_preview_upper_eigenvalueLE` and
  `counterexample_section1_preview_lower_eigenvalueLE`; valid operator-convex versions proved in
  `isOperatorConvexOn_matrix_cfc_le`, `operatorConvex_fejer_lower_le`,
  `operatorConvex_fejer_upper_le`, `operatorConvex_fejer_lower_eigenvalueLE`,
  `operatorConvex_fejer_upper_eigenvalueLE`) and Hermite–Hadamard remark (line 81, proved in
  `matrix_hermiteHadamard_weakMajorization`).
* Section 2, Theorem 2.1, lines 86–134 and Eqs. (2.1)–(2.5):
  `fejer_rayleigh_quotient_le`, `fejer_integrated_mond_pecaric_le`,
  `fejer_midpoint_rayleigh_le_integrated_cfc`, `sum_Iic_re_inner_le_sum_Iic_eigenvalues₀`,
  `matrix_fejer_weakMajorization`.

## Formalization Notes

Theorem 2.1 holds unconditionally as stated. The unproved introductory preview
displays in Section 1 (lines 73–79) state pointwise eigenvalue inequalities $\lambda(\cdot) \le
\lambda(\cdot)$ without operator convexity and do not hold in full generality under convexity or
convex monotonicity alone (see `counterexample_section1_preview_lower_eigenvalueLE` and
`counterexample_section1_preview_upper_eigenvalueLE`); `operatorConvex_fejer_lower_eigenvalueLE`
and `operatorConvex_fejer_upper_eigenvalueLE` establish the valid operator-convex versions.
-/

public section

namespace Papers.arxiv_2102_07335

open MeasureTheory Set Matrix PaperLib
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

private lemma toEuclideanLin_real_smul {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (c : ℝ) (M : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    toEuclideanLin (c • M) x = (c : 𝕜) • toEuclideanLin M x := by
  ext i
  simp [toLpLin_apply, smul_mulVec, RCLike.real_smul_eq_coe_mul]

/-! ### Continuity and Hermitian Properties of `cfc` along Matrix Segments -/

/-- For any real-valued function $f : \mathbb{R} \to \mathbb{R}$ and matrix $A$, `cfc f A` is
Hermitian. -/
theorem isHermitian_cfc {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (f : ℝ → ℝ) (A : Matrix n n 𝕜) : (cfc f A).IsHermitian :=
  cfc_predicate f A

/-- The midpoint `(2⁻¹ : ℝ) • (A + B)` equals the symmetric convex combination
`(1 - 2⁻¹) • A + (2⁻¹ : ℝ) • B`. -/
theorem midpoint_eq_convex_combo {n 𝕜 : Type*} [RCLike 𝕜] (A B : Matrix n n 𝕜) :
    (2⁻¹ : ℝ) • (A + B) = (1 - (2⁻¹ : ℝ)) • A + (2⁻¹ : ℝ) • B := by
  rw [smul_add]; norm_num

/-- If $A$ and $B$ are Hermitian, then their midpoint $\frac{A + B}{2}$ is Hermitian. -/
theorem isHermitian_midpoint {n 𝕜 : Type*} [RCLike 𝕜] {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((2⁻¹ : ℝ) • (A + B)).IsHermitian :=
  isHermitian_real_smul (hA.add hB) 2⁻¹

/-- If $A$ and $B$ are Hermitian with spectra in a convex set $J \subseteq \mathbb{R}$, then
$\sigma_{\mathbb{R}}\left(\frac{A + B}{2}\right) \subseteq J$. -/
theorem spectrum_midpoint_subset {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {J : Set ℝ} (hJ : Convex ℝ J) (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J) :
    spectrum ℝ ((2⁻¹ : ℝ) • (A + B)) ⊆ J := by
  rw [midpoint_eq_convex_combo]
  exact (isHermitian_and_spectrum_convex_combo_subset hA hB hJ hsA hsB ⟨by norm_num, by norm_num⟩).2

/-- The Rayleigh quotient of the midpoint $\frac{A + B}{2}$ is the arithmetic mean of the Rayleigh
quotients of $A$ and $B$. -/
theorem re_inner_toEuclideanLin_midpoint {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A B : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪toEuclideanLin ((2⁻¹ : ℝ) • (A + B)) x, x⟫_𝕜 =
      (RCLike.re ⟪toEuclideanLin A x, x⟫_𝕜 + RCLike.re ⟪toEuclideanLin B x, x⟫_𝕜) / 2 := by
  rw [midpoint_eq_convex_combo, re_inner_toEuclideanLin_convex_combo]; ring

/-- Functional calculus composition identity `cfc (g ∘ f) A = cfc g (cfc f A)` for any Hermitian
matrix $A$ and any functions $f, g : \mathbb{R} \to \mathbb{R}$. -/
theorem isHermitian_cfc_comp {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (g f : ℝ → ℝ) :
    cfc (g ∘ f) A = cfc g (cfc f A) := by
  apply toEuclideanLin.injective
  apply hA.eigenvectorBasis.toBasis.ext
  intro i
  rw [OrthonormalBasis.coe_toBasis]
  have h1 := toEuclideanLin_eigenvectorBasis hA i
  have h2 := hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f h1
  have h3 := (isHermitian_cfc f A).toEuclideanLin_cfc_apply_of_apply_eq_smul g h2
  exact (hA.toEuclideanLin_cfc_apply_of_apply_eq_smul (g ∘ f) h1).trans h3.symm

/-- Spectral expansion of $\mathrm{re}\langle f(A) x, x \rangle$ for any Hermitian matrix $A$ and
any function $f : \mathbb{R} \to \mathbb{R}$. -/
theorem re_inner_toEuclideanLin_cfc_eq_sum {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪toEuclideanLin (cfc f A) x, x⟫_𝕜 =
      ∑ i : n, ‖(hA.eigenvectorBasis.repr x) i‖ ^ 2 * f (hA.eigenvalues i) := by
  have key : ⟪toEuclideanLin (cfc f A) x, x⟫_𝕜 =
      ((∑ i : n, ‖(hA.eigenvectorBasis.repr x) i‖ ^ 2 * f (hA.eigenvalues i) : ℝ) : 𝕜) := by
    rw [← hA.eigenvectorBasis.repr.inner_map_map (toEuclideanLin (cfc f A) x) x, PiLp.inner_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcfc_H : (cfc f A).IsHermitian := isHermitian_cfc f A
    have hrepr : hA.eigenvectorBasis.repr (toEuclideanLin (cfc f A) x) i =
        (f (hA.eigenvalues i) : 𝕜) * hA.eigenvectorBasis.repr x i := by
      rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
        ← (isSymmetric_toEuclideanLin_iff.mpr hcfc_H) (hA.eigenvectorBasis i) x,
        hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f (toEuclideanLin_eigenvectorBasis hA i),
        inner_smul_left, RCLike.conj_ofReal]
    rw [RCLike.inner_apply, hrepr, map_mul, RCLike.conj_ofReal,
      mul_comm (f (hA.eigenvalues i) : 𝕜), ← mul_assoc, RCLike.mul_conj]
  rw [key, RCLike.ofReal_re]

/-- If $A, B \in \mathcal{M}_n(\mathbb{K})$ are Hermitian with spectra in a convex set
$J \subseteq \mathbb{R}$ and $f : \mathbb{R} \to \mathbb{R}$ is continuous on $J$, then the
matrix curve $t \mapsto f((1 - t)A + tB)$ is continuous on $[0, 1]$. -/
theorem continuousOn_cfc_convex_combo {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {J : Set ℝ} (hJ : Convex ℝ J) (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {f : ℝ → ℝ} (hfc : ContinuousOn f J) :
    ContinuousOn (fun t : ℝ ↦ cfc f ((1 - t) • A + t • B)) (Icc 0 1) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact (continuous_of_const fun _ _ ↦ Subsingleton.elim _ _).continuousOn
  · let S : Finset ℝ := Finset.univ.image hA.eigenvalues ∪ Finset.univ.image hB.eigenvalues
    have hS_ne : S.Nonempty :=
      Finset.Nonempty.mono Finset.subset_union_left (Finset.univ_nonempty.image hA.eigenvalues)
    have hS_sub : (S : Set ℝ) ⊆ J := by
      intro x hx
      simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and] at hx
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact hsA (hA.eigenvalues_mem_spectrum_real i)
      · exact hsB (hB.eigenvalues_mem_spectrum_real i)
    let m : ℝ := S.min' hS_ne
    let M : ℝ := S.max' hS_ne
    have hmM : m ≤ M := S.min'_le M (S.max'_mem hS_ne)
    have hIcc_sub : Icc m M ⊆ J :=
      hJ.ordConnected.out (hS_sub (S.min'_mem hS_ne)) (hS_sub (S.max'_mem hS_ne))
    have hsA_Icc : spectrum ℝ A ⊆ Icc m M := by
      rw [hA.spectrum_real_eq_range_eigenvalues]
      rintro _ ⟨i, rfl⟩
      have hiS : hA.eigenvalues i ∈ S :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      exact ⟨S.min'_le _ hiS, S.le_max' _ hiS⟩
    have hsB_Icc : spectrum ℝ B ⊆ Icc m M := by
      rw [hB.spectrum_real_eq_range_eigenvalues]
      rintro _ ⟨i, rfl⟩
      have hiS : hB.eigenvalues i ∈ S :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      exact ⟨S.min'_le _ hiS, S.le_max' _ hiS⟩
    let clamp : ℝ → ℝ := fun x ↦ max m (min M x)
    have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ x : ℝ, clamp x ∈ Icc m M := fun x ↦
      ⟨le_max_left m (min M x), max_le hmM (min_le_left M x)⟩
    have hclamp_eq : ∀ x ∈ Icc m M, clamp x = x := fun x hx ↦ by
      dsimp only [clamp]; rw [min_eq_right hx.2, max_eq_right hx.1]
    have hg_cont : Continuous (fun x ↦ f (clamp x)) :=
      hfc.comp_continuous hclamp_cont fun x ↦ hIcc_sub (hclamp_mem x)
    have hseg_cont : Continuous (fun t : ℝ ↦ (1 - t) • A + t • B) := by fun_prop
    have hseg_maps : MapsTo (fun t : ℝ ↦ (1 - t) • A + t • B) (Icc 0 1)
        {C : Matrix n n 𝕜 | C.IsHermitian} :=
      fun t ht ↦ (isHermitian_and_spectrum_convex_combo_subset hA hB hJ hsA hsB ht).1
    have hcfc_g : ContinuousOn (fun t : ℝ ↦ cfc (fun x ↦ f (clamp x)) ((1 - t) • A + t • B))
        (Icc 0 1) :=
      (TauCeti.continuousOn_matrix_cfc hg_cont).comp hseg_cont.continuousOn hseg_maps
    refine hcfc_g.congr fun t ht ↦ ?_
    have hspec_t : spectrum ℝ ((1 - t) • A + t • B) ⊆ Icc m M :=
      (isHermitian_and_spectrum_convex_combo_subset hA hB (convex_Icc m M) hsA_Icc hsB_Icc ht).2
    exact cfc_congr fun x hx ↦ congrArg f (hclamp_eq x (hspec_t hx)).symm

/-- Continuity of the weighted curve $t \mapsto p(t) f((1 - t)A + tB)$ on $[0, 1]$. -/
theorem continuousOn_p_smul_cfc {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {J : Set ℝ} (hJ : Convex ℝ J) (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {f : ℝ → ℝ} (hfc : ContinuousOn f J) {p : ℝ → ℝ} (hpc : ContinuousOn p (Icc 0 1)) :
    ContinuousOn (fun t : ℝ ↦ p t • cfc f ((1 - t) • A + t • B)) (Icc 0 1) :=
  hpc.smul (continuousOn_cfc_convex_combo hA hB hJ hsA hsB hfc)

/-- Entrywise interval integrability of $t \mapsto f((1 - t)A + tB)$ on $[0, 1]$. -/
theorem intervalIntegrable_cfc_convex_combo {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {J : Set ℝ} (hJ : Convex ℝ J) (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {f : ℝ → ℝ} (hfc : ContinuousOn f J) (i j : n) :
    IntervalIntegrable (fun t : ℝ ↦ cfc f ((1 - t) • A + t • B) i j) volume 0 1 := by
  have hcont_entry : Continuous (fun M : Matrix n n 𝕜 ↦ M i j) := by fun_prop
  exact (hcont_entry.comp_continuousOn
    (continuousOn_cfc_convex_combo hA hB hJ hsA hsB hfc)).intervalIntegrable_of_Icc zero_le_one

/-- Entrywise interval integrability of $t \mapsto p(t) f((1 - t)A + tB)$ on $[0, 1]$. -/
theorem intervalIntegrable_p_smul_cfc {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {J : Set ℝ} (hJ : Convex ℝ J) (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {f : ℝ → ℝ} (hfc : ContinuousOn f J) {p : ℝ → ℝ} (hpc : ContinuousOn p (Icc 0 1))
    (i j : n) :
    IntervalIntegrable (fun t : ℝ ↦ (p t • cfc f ((1 - t) • A + t • B)) i j) volume 0 1 := by
  have hcont_entry : Continuous (fun M : Matrix n n 𝕜 ↦ M i j) := by fun_prop
  exact (hcont_entry.comp_continuousOn
    (continuousOn_p_smul_cfc hA hB hJ hsA hsB hfc hpc)).intervalIntegrable_of_Icc zero_le_one

/-- The weighted matrix integral $\int_0^1 p(t) f((1 - t)A + tB) \, dt$ is Hermitian. -/
theorem isHermitian_fejer_rhs {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {J : Set ℝ} (hJ : Convex ℝ J) (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {f : ℝ → ℝ} (hfc : ContinuousOn f J) {p : ℝ → ℝ} (hpc : ContinuousOn p (Icc 0 1)) :
    (matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1).IsHermitian :=
  isHermitian_matrixIntervalIntegral zero_le_one
    (fun t _ ↦ isHermitian_real_smul (isHermitian_cfc f ((1 - t) • A + t • B)) (p t))
    (intervalIntegrable_p_smul_cfc hA hB hJ hsA hsB hfc hpc)

/-- If $p$ is symmetric on $[0, 1]$, then
$\int_0^1 p(t) f((1 - t)B + tA) \, dt = \int_0^1 p(t) f((1 - t)A + tB) \, dt$. -/
theorem matrixIntervalIntegral_p_smul_cfc_swap {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A B : Matrix n n 𝕜) (f : ℝ → ℝ) {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) :
    matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • B + t • A)) 0 1 =
      matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1 := by
  ext i j
  simp only [matrixIntervalIntegral_apply]
  have hswap : ∀ t : ℝ, (1 - (1 - t)) • A + (1 - t) • B = (1 - t) • B + t • A := fun t ↦ by
    rw [sub_sub_cancel, add_comm]
  have hcongr : EqOn
      (fun t : ℝ ↦ (p t • cfc f ((1 - t) • B + t • A)) i j)
      (fun t : ℝ ↦ (p (1 - t) • cfc f ((1 - (1 - t)) • A + (1 - t) • B)) i j)
      (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp only
    rw [isSymmetricOnUnit_iff.mp hp_symm t ht, hswap]
  rw [intervalIntegral.integral_congr hcongr]
  simpa [sub_zero] using
    (intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ (p u • cfc f ((1 - u) • A + u • B)) i j)
      (1 : ℝ) (a := (0 : ℝ)) (b := 1))

/-! ### Section 1: Operator-Convex Matrix Fejér Double Inequality -/

universe u

private noncomputable def matrixToEuclideanCLMAlgHom (n : Type u) [Fintype n] [DecidableEq n] :
    Matrix n n ℂ →ₐ[ℝ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) where
  toFun M := (toEuclideanLin M).toContinuousLinearMap
  map_one' := by ext x i; simp
  map_mul' M₁ M₂ := by ext x i; simp [toLpLin_apply, mulVec_mulVec]
  map_zero' := by ext x i; simp
  map_add' M₁ M₂ := by ext x i; simp [toLpLin_apply]
  commutes' r := by ext x i; simp [Algebra.algebraMap_eq_smul_one, toLpLin_apply, smul_mulVec]

/-- Bridge from `ContinuousLinearMap.IsOperatorConvexOn` to Hermitian matrices over $\mathbb{C}$:
if $f$ is operator convex on a convex set $J \subseteq \mathbb{R}$, then
$f((1 - t)A + tB) \le (1 - t)f(A) + t f(B)$ in the Loewner partial order for all Hermitian matrices
$A, B \in \mathcal{M}_n(\mathbb{C})$ with spectra in $J$ and all $t \in [0, 1]$. -/
theorem isOperatorConvexOn_matrix_cfc_le {n : Type u} [Fintype n] [DecidableEq n]
    {J : Set ℝ} (hJ : Convex ℝ J) {f : ℝ → ℝ}
    (hf : ContinuousLinearMap.IsOperatorConvexOn.{u} J f)
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cfc f ((1 - t) • A + t • B) ≤ (1 - t) • cfc f A + t • cfc f B := by
  let φ := matrixToEuclideanCLMAlgHom n
  have hφ_sa : ∀ {M : Matrix n n ℂ}, M.IsHermitian → IsSelfAdjoint (φ M) := fun {M} hM ↦
    _root_.ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (isSymmetric_toEuclideanLin_iff.mpr hM)
  have hφ_spec : ∀ {M : Matrix n n ℂ}, spectrum ℝ M ⊆ J → spectrum ℝ (φ M) ⊆ J :=
    fun {M} hsM ↦ (AlgHom.spectrum_apply_subset φ M).trans hsM
  have hφ_cfc : ∀ {M : Matrix n n ℂ} (hM : M.IsHermitian), spectrum ℝ M ⊆ J →
      cfc f (φ M) = φ (cfc f M) := fun {M} hM hsM ↦ by
    apply _root_.ContinuousLinearMap.coe_inj.mp
    apply hM.eigenvectorBasis.toBasis.ext
    intro i
    rw [OrthonormalBasis.coe_toBasis]
    have heig := toEuclideanLin_eigenvectorBasis hM i
    have h1 : φ M (hM.eigenvectorBasis i) = hM.eigenvalues i • hM.eigenvectorBasis i := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      exact heig
    have h2 := ContinuousLinearMap.cfc_apply_eq_smul_of_apply_eq_smul (hφ_sa hM)
      (hf.continuousOn.mono (hφ_spec hsM)) h1
    have h3 : φ (cfc f M) (hM.eigenvectorBasis i) =
        f (hM.eigenvalues i) • hM.eigenvectorBasis i := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      exact hM.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig
    exact h2.trans h3.symm
  have hC := isHermitian_and_spectrum_convex_combo_subset hA hB hJ hsA hsB ht
  have hop := hf.apply_le (hφ_sa hA) (hφ_sa hB) (hφ_spec hsA) (hφ_spec hsB) ht.1 ht.2
  have hmap_combo : (1 - t) • φ A + t • φ B = φ ((1 - t) • A + t • B) := by
    rw [map_add, map_smul, map_smul]
  rw [hmap_combo, hφ_cfc hC.1 hC.2, hφ_cfc hA hsA, hφ_cfc hB hsB, ← map_smul, ← map_smul,
    ← map_add] at hop
  have hRHS_H : ((1 - t) • cfc f A + t • cfc f B).IsHermitian :=
    (isHermitian_real_smul (isHermitian_cfc f A) (1 - t)).add
      (isHermitian_real_smul (isHermitian_cfc f B) t)
  have hLHS_H : (cfc f ((1 - t) • A + t • B)).IsHermitian :=
    isHermitian_cfc f ((1 - t) • A + t • B)
  have hinner := (ContinuousLinearMap.le_iff_re_inner_le (hφ_sa hLHS_H) (hφ_sa hRHS_H)).mp hop
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hRHS_H.sub hLHS_H, fun x ↦ ?_⟩
  rw [RCLike.nonneg_iff]
  refine ⟨?_, ?_⟩
  · have hx := hinner (WithLp.toLp 2 x)
    change RCLike.re ⟪toEuclideanLin (cfc f ((1 - t) • A + t • B)) (WithLp.toLp 2 x),
        WithLp.toLp 2 x⟫_ℂ ≤
      RCLike.re ⟪toEuclideanLin ((1 - t) • cfc f A + t • cfc f B) (WithLp.toLp 2 x),
        WithLp.toLp 2 x⟫_ℂ at hx
    rw [re_inner_toEuclideanLin_eq_re_dotProduct, re_inner_toEuclideanLin_eq_re_dotProduct] at hx
    rw [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg]
    exact hx
  · have hself : star (star x ⬝ᵥ (((1 - t) • cfc f A + t • cfc f B -
        cfc f ((1 - t) • A + t • B)) *ᵥ x)) =
      star x ⬝ᵥ (((1 - t) • cfc f A + t • cfc f B -
        cfc f ((1 - t) • A + t • B)) *ᵥ x) := by
      rw [← Matrix.star_dotProduct, Matrix.star_mulVec, (hRHS_H.sub hLHS_H).eq,
        Matrix.dotProduct_mulVec]
    exact RCLike.conj_eq_iff_im.mp hself

/-- Operator-convex lower Fejér inequality in the Loewner partial order (Section 1, motivating
line 74): if $f$ is operator convex on $J$, then
$\left(\int_0^1 p(t) \, dt\right) f\left(\frac{A + B}{2}\right) \le
\int_0^1 p(t) f((1 - t)A + tB) \, dt$. -/
theorem operatorConvex_fejer_lower_le {n : Type u} [Fintype n] [DecidableEq n]
    {J : Set ℝ} (hJ : Convex ℝ J) {f : ℝ → ℝ}
    (hf : ContinuousLinearMap.IsOperatorConvexOn.{u} J f)
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) :
    (∫ t in (0 : ℝ)..1, p t) • cfc f ((2⁻¹ : ℝ) • (A + B)) ≤
      matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1 := by
  have hfc : ContinuousOn f J := hf.continuousOn
  have hint₁ := intervalIntegrable_p_smul_cfc hA hB hJ hsA hsB hfc hpc
  have hint₂ := intervalIntegrable_p_smul_cfc hB hA hJ hsB hsA hfc hpc
  have hint_const : ∀ i j,
      IntervalIntegrable (fun t ↦ (p t • cfc f ((2⁻¹ : ℝ) • (A + B))) i j) volume 0 1 :=
    fun i j ↦ ((hpc.smul continuousOn_const).intervalIntegrable_of_Icc zero_le_one)
  have hmono : matrixIntervalIntegral (fun t ↦ p t • cfc f ((2⁻¹ : ℝ) • (A + B))) 0 1 ≤
      matrixIntervalIntegral
        (fun t ↦ (2⁻¹ : ℝ) • (p t • cfc f ((1 - t) • A + t • B) +
          p t • cfc f ((1 - t) • B + t • A))) 0 1 := by
    refine matrixIntervalIntegral_mono zero_le_one (fun t ht ↦ ?_) hint_const
      (fun i j ↦ ((hint₁ i j).add (hint₂ i j)).smul (2⁻¹ : ℝ))
    have hX₁ := isHermitian_and_spectrum_convex_combo_subset hA hB hJ hsA hsB ht
    have hX₂ := isHermitian_and_spectrum_convex_combo_subset hB hA hJ hsB hsA ht
    have hmid_eq : (1 - (2⁻¹ : ℝ)) • ((1 - t) • A + t • B) +
        (2⁻¹ : ℝ) • ((1 - t) • B + t • A) = (2⁻¹ : ℝ) • (A + B) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
      push_cast; ring
    have hop := isOperatorConvexOn_matrix_cfc_le hJ hf hX₁.1 hX₂.1 hX₁.2 hX₂.2
      (t := 2⁻¹) ⟨by norm_num, by norm_num⟩
    rw [hmid_eq] at hop
    refine (smul_le_smul_of_nonneg_left hop (hp_nonneg t ht)).trans_eq ?_
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
    push_cast; ring
  rw [matrixIntervalIntegral_const_mul_smul, matrixIntervalIntegral_smul,
    matrixIntervalIntegral_add hint₁ hint₂,
    matrixIntervalIntegral_p_smul_cfc_swap A B f hp_symm] at hmono
  have htwo : (2⁻¹ : ℝ) • (matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1 +
      matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1) =
      matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1 := by
    rw [← two_smul ℝ, smul_smul]; norm_num
  rwa [htwo] at hmono

/-- Operator-convex upper Fejér inequality in the Loewner partial order (Section 1, motivating
line 78): if $f$ is operator convex on $J$, then
$\int_0^1 p(t) f((1 - t)A + tB) \, dt \le
\left(\int_0^1 p(t) \, dt\right) \frac{f(A) + f(B)}{2}$. -/
theorem operatorConvex_fejer_upper_le {n : Type u} [Fintype n] [DecidableEq n]
    {J : Set ℝ} (hJ : Convex ℝ J) {f : ℝ → ℝ}
    (hf : ContinuousLinearMap.IsOperatorConvexOn.{u} J f)
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) :
    matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1 ≤
      (∫ t in (0 : ℝ)..1, p t) • ((2⁻¹ : ℝ) • (cfc f A + cfc f B)) := by
  have hfc : ContinuousOn f J := hf.continuousOn
  have hint₁ := intervalIntegrable_p_smul_cfc hA hB hJ hsA hsB hfc hpc
  have hint₂ := intervalIntegrable_p_smul_cfc hB hA hJ hsB hsA hfc hpc
  have hint_const : ∀ i j,
      IntervalIntegrable (fun t ↦ (p t • ((2⁻¹ : ℝ) • (cfc f A + cfc f B))) i j) volume 0 1 :=
    fun i j ↦ ((hpc.smul continuousOn_const).intervalIntegrable_of_Icc zero_le_one)
  have hmono : matrixIntervalIntegral
        (fun t ↦ (2⁻¹ : ℝ) • (p t • cfc f ((1 - t) • A + t • B) +
          p t • cfc f ((1 - t) • B + t • A))) 0 1 ≤
      matrixIntervalIntegral (fun t ↦ p t • ((2⁻¹ : ℝ) • (cfc f A + cfc f B))) 0 1 := by
    refine matrixIntervalIntegral_mono zero_le_one (fun t ht ↦ ?_)
      (fun i j ↦ ((hint₁ i j).add (hint₂ i j)).smul (2⁻¹ : ℝ)) hint_const
    have hop₁ := isOperatorConvexOn_matrix_cfc_le hJ hf hA hB hsA hsB ht
    have hop₂ := isOperatorConvexOn_matrix_cfc_le hJ hf hB hA hsB hsA ht
    have hsum : cfc f ((1 - t) • A + t • B) + cfc f ((1 - t) • B + t • A) ≤
        cfc f A + cfc f B := by
      refine (add_le_add hop₁ hop₂).trans_eq ?_
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
      push_cast; ring
    have hhalf := smul_le_smul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2⁻¹)
    have hsmul := smul_le_smul_of_nonneg_left hhalf (hp_nonneg t ht)
    rwa [smul_comm (p t) (2⁻¹ : ℝ), smul_add] at hsmul
  rw [matrixIntervalIntegral_const_mul_smul, matrixIntervalIntegral_smul,
    matrixIntervalIntegral_add hint₁ hint₂,
    matrixIntervalIntegral_p_smul_cfc_swap A B f hp_symm] at hmono
  have htwo : (2⁻¹ : ℝ) • (matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1 +
      matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1) =
      matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1 := by
    rw [← two_smul ℝ, smul_smul]; norm_num
  rwa [htwo] at hmono

/-- Operator-convex lower Fejér eigenvalue inequality (valid operator-convex version of the unproved
Section 1 introductory preview remark on line 74, which does not hold under convexity alone):
$\lambda\left(\int_0^1 p(t) \, dt \, f\left(\frac{A + B}{2}\right)\right) \le
\lambda\left(\int_0^1 p(t) f((1 - t)A + tB) \, dt\right)$. -/
theorem operatorConvex_fejer_lower_eigenvalueLE {n : Type u} [Fintype n] [DecidableEq n]
    {J : Set ℝ} (hJ : Convex ℝ J) {f : ℝ → ℝ}
    (hf : ContinuousLinearMap.IsOperatorConvexOn.{u} J f)
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) :
    EigenvalueLE
      (isHermitian_real_smul (isHermitian_cfc f ((2⁻¹ : ℝ) • (A + B))) (∫ t in (0 : ℝ)..1, p t))
      (isHermitian_fejer_rhs hA hB hJ hsA hsB hf.continuousOn hpc) :=
  eigenvalueLE_of_le _ _
    (operatorConvex_fejer_lower_le hJ hf hA hB hsA hsB hp_symm hp_nonneg hpc)

/-- Operator-convex upper Fejér eigenvalue inequality (valid operator-convex version of the unproved
Section 1 introductory preview remark on line 78, which does not hold under convex monotonicity
alone):
$\lambda\left(\int_0^1 p(t) f((1 - t)A + tB) \, dt\right) \le
\lambda\left(\int_0^1 p(t) \, dt \, \frac{f(A) + f(B)}{2}\right)$. -/
theorem operatorConvex_fejer_upper_eigenvalueLE {n : Type u} [Fintype n] [DecidableEq n]
    {J : Set ℝ} (hJ : Convex ℝ J) {f : ℝ → ℝ}
    (hf : ContinuousLinearMap.IsOperatorConvexOn.{u} J f)
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) :
    EigenvalueLE
      (isHermitian_fejer_rhs hA hB hJ hsA hsB hf.continuousOn hpc)
      (isHermitian_real_smul
        (isHermitian_real_smul ((isHermitian_cfc f A).add (isHermitian_cfc f B)) 2⁻¹)
        (∫ t in (0 : ℝ)..1, p t)) :=
  eigenvalueLE_of_le _ _
    (operatorConvex_fejer_upper_le hJ hf hA hB hsA hsB hp_symm hp_nonneg hpc)

private lemma posSemidef_fin2_of_hermitian {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.IsHermitian) {a d : ℝ} (ha_eq : M 0 0 = (a : ℂ)) (hd_eq : M 1 1 = (d : ℂ))
    (ha : 0 < a) (hdet : Complex.normSq (M 0 1) ≤ a * d) :
    M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM, fun x ↦ ?_⟩
  rw [RCLike.nonneg_iff]
  refine ⟨?_, ?_⟩
  · have h10 : M 1 0 = star (M 0 1) := (congr_fun (congr_fun hM.eq 1) 0).symm
    let b : ℂ := M 0 1
    have hid : a * RCLike.re (star x ⬝ᵥ (M *ᵥ x)) =
        Complex.normSq ((a : ℂ) * x 0 + b * x 1) +
          (a * d - Complex.normSq b) * Complex.normSq (x 1) := by
      change a * (star x ⬝ᵥ (M *ᵥ x)).re = _
      simp only [dotProduct, mulVec, Fin.sum_univ_two, ha_eq, hd_eq, h10, b, Pi.star_apply]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply,
        Complex.add_im, Complex.mul_im]
      ring
    have hrhs : 0 ≤ Complex.normSq ((a : ℂ) * x 0 + b * x 1) +
        (a * d - Complex.normSq b) * Complex.normSq (x 1) :=
      add_nonneg (Complex.normSq_nonneg _)
        (mul_nonneg (sub_nonneg.mpr hdet) (Complex.normSq_nonneg _))
    exact nonneg_of_mul_nonneg_right (hid.symm ▸ hrhs) ha
  · have hself : star (star x ⬝ᵥ (M *ᵥ x)) = star x ⬝ᵥ (M *ᵥ x) := by
      rw [← Matrix.star_dotProduct, Matrix.star_mulVec, hM.eq, Matrix.dotProduct_mulVec]
    exact RCLike.conj_eq_iff_im.mp hself

private lemma spectrum_real_nonneg_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA_psd : A.PosSemidef) : spectrum ℝ A ⊆ Ici 0 := by
  have hA : A.IsHermitian := hA_psd.isHermitian
  rw [hA.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  let v : EuclideanSpace ℂ n := hA.eigenvectorBasis i
  have hv : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
  have heig : hA.eigenvalues i = RCLike.re ⟪toEuclideanLin A v, v⟫_ℂ := by
    have hact := toEuclideanLin_eigenvectorBasis hA i
    change toEuclideanLin A v = (hA.eigenvalues i : ℂ) • v at hact
    rw [hact, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hv]
    simp
  rw [heig, re_inner_toEuclideanLin_eq_re_dotProduct]
  exact hA_psd.re_dotProduct_nonneg v.ofLp

private lemma le_eigenvalues₀_of_smul_one_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ}
    (hle : (c : ℝ) • (1 : Matrix n n ℂ) ≤ A) (k : Fin (Fintype.card n)) :
    c ≤ hA.eigenvalues₀ k := by
  let C : Matrix n n ℂ := (c : ℝ) • (1 : Matrix n n ℂ)
  have hC : C.IsHermitian := isHermitian_real_smul isHermitian_one c
  have heig_le := eigenvalueLE_iff.mp (eigenvalueLE_of_le hC hA hle) k
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivOfCardEq (Fintype.card_fin _).symm
  have hC_eig : hC.eigenvalues₀ = fun _ : Fin (Fintype.card n) ↦ c := by
    refine (isSymmetric_toEuclideanLin_iff.mpr hC).eigenvalues_eq_of_eigenbasis
      finrank_euclideanSpace ((EuclideanSpace.basisFun n ℂ).reindex e) antitone_const fun i ↦ ?_
    ext j
    simp [C, toLpLin_apply, RCLike.real_smul_eq_coe_mul, Matrix.one_apply]
  rw [hC_eig] at heig_le
  exact heig_le

private lemma eigenvalues₀_fin2_last_le_re_inner {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) {v : EuclideanSpace ℂ (Fin 2)} (hv : ‖v‖ = 1) :
    hA.eigenvalues₀ ⟨1, by decide⟩ ≤ RCLike.re ⟪toEuclideanLin A v, v⟫_ℂ := by
  have hT : (toEuclideanLin A).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  obtain ⟨V, hV_dim, hV_le⟩ :=
    hT.exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace ⟨1, by decide⟩
  have hV_top : V = ⊤ := Submodule.eq_top_of_finrank_eq (by simp [hV_dim])
  exact hV_le v (by rw [hV_top]; trivial) hv

private lemma re_inner_real_smul {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℂ) (r : ℝ) (u : EuclideanSpace ℂ n) :
    RCLike.re ⟪toEuclideanLin Q (r • u), r • u⟫_ℂ =
      r ^ 2 * RCLike.re ⟪toEuclideanLin Q u, u⟫_ℂ := by
  have h1 : toEuclideanLin Q (r • u) = (r : ℂ) • toEuclideanLin Q u := by
    rw [show (r : ℝ) • u = (r : ℂ) • u from rfl, map_smul]
  have h2 : (r : ℝ) • u = (r : ℂ) • u := rfl
  have h3 : ((r : ℂ) * ((r : ℂ) * ⟪toEuclideanLin Q u, u⟫_ℂ)) =
      (((r ^ 2 : ℝ) : ℂ) * ⟪toEuclideanLin Q u, u⟫_ℂ) := by push_cast; ring
  rw [h1, h2, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  change ((r : ℂ) * ((r : ℂ) * ⟪toEuclideanLin Q u, u⟫_ℂ)).re =
    r ^ 2 * (⟪toEuclideanLin Q u, u⟫_ℂ).re
  rw [h3, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma re_inner_cfc_abs_le_of_sq_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) {v : EuclideanSpace ℂ n} (hv : ‖v‖ = 1)
    {c : ℝ} (hc : 0 ≤ c) (hnorm : ‖toEuclideanLin M v‖ ^ 2 ≤ c ^ 2) :
    RCLike.re ⟪toEuclideanLin (cfc (abs : ℝ → ℝ) M) v, v⟫_ℂ ≤ c := by
  rw [re_inner_toEuclideanLin_cfc_eq_sum hM (abs : ℝ → ℝ) v]
  let w : n → ℝ := fun i ↦ ‖(hM.eigenvectorBasis.repr v) i‖
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) w
    (fun i ↦ w i * |hM.eigenvalues i|)
  have hlhs : (∑ i : n, w i * (w i * |hM.eigenvalues i|)) =
      ∑ i : n, ‖(hM.eigenvectorBasis.repr v) i‖ ^ 2 * |hM.eigenvalues i| := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [w]; ring
  have hw_sum : (∑ i : n, w i ^ 2) = 1 := sum_norm_sq_eigenvectorBasis_repr_eq_one hM hv
  have hnorm_eq : (∑ i : n, (w i * |hM.eigenvalues i|) ^ 2) = ‖toEuclideanLin M v‖ ^ 2 := by
    have hmap := hM.eigenvectorBasis.repr.norm_map (toEuclideanLin M v)
    have hnorm_sq : ‖toEuclideanLin M v‖ ^ 2 =
        ∑ i : n, ‖(hM.eigenvectorBasis.repr (toEuclideanLin M v)) i‖ ^ 2 := by
      rw [← hmap, EuclideanSpace.norm_eq]
      exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hnorm_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hact : toEuclideanLin M (hM.eigenvectorBasis i) =
        (hM.eigenvalues i : ℂ) • hM.eigenvectorBasis i := toEuclideanLin_eigenvectorBasis hM i
    have hrepr : (hM.eigenvectorBasis.repr (toEuclideanLin M v)) i =
        (hM.eigenvalues i : ℂ) * (hM.eigenvectorBasis.repr v) i := by
      rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
        ← (isSymmetric_toEuclideanLin_iff.mpr hM) (hM.eigenvectorBasis i) v,
        hact, inner_smul_left, Complex.conj_ofReal]
    rw [hrepr, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_comm]
    dsimp only [w]
    ring
  rw [hlhs, hw_sum, one_mul, hnorm_eq] at hcs
  exact (abs_le_of_sq_le_sq' (hcs.trans hnorm) hc).2

/-- **Counterexample to the unproved Section 1 upper eigenvalue preview display** (`main.tex`,
line 78): for $J = [0, \infty)$, $f(t) = t^3$ (continuous, convex, and non-decreasing on $J$),
$p(t) = 1$, $A = \begin{pmatrix} 2 & 3 \\ 3 & 9 \end{pmatrix}$, and
$B = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$, we have
$\lambda_2\!\left(\int_0^1 ((1-t)A + tB)^3 \, dt\right) \ge \frac{4}{5} >
\frac{657}{829} \ge \lambda_2\!\left(\frac{A^3 + B^3}{2}\right)$,
so $\lambda\!\left(\int_0^1 p(t) f((1 - t)A + tB) \, dt\right) \le
\lambda\!\left(\int_0^1 p(t) \, dt \, \frac{f(A) + f(B)}{2}\right)$ fails without operator
convexity. -/
theorem counterexample_section1_preview_upper_eigenvalueLE :
    let J : Set ℝ := Ici 0
    let f : ℝ → ℝ := fun x ↦ x ^ 3
    let p : ℝ → ℝ := fun _ ↦ 1
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![2, 3; 3, 9]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    ConvexOn ℝ J f ∧ ContinuousOn f J ∧ MonotoneOn f J ∧
      IsSymmetricOnUnit p ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t) ∧ ContinuousOn p (Icc 0 1) ∧
      ∃ (hA : A.IsHermitian) (hB : B.IsHermitian)
        (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J),
        ¬ EigenvalueLE
            (isHermitian_fejer_rhs hA hB (convex_Ici (0 : ℝ)) hsA hsB
              (by fun_prop : ContinuousOn f J)
              (continuousOn_const : ContinuousOn p (Icc 0 1)))
            (isHermitian_real_smul
              (isHermitian_real_smul ((isHermitian_cfc f A).add (isHermitian_cfc f B)) 2⁻¹)
              (∫ t in (0 : ℝ)..1, p t)) := by
  dsimp only
  let J : Set ℝ := Ici (0 : ℝ)
  let f : ℝ → ℝ := fun x ↦ x ^ 3
  let p : ℝ → ℝ := fun _ ↦ 1
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![2, 3; 3, 9]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  have hf_conv : ConvexOn ℝ J f := convexOn_pow 3
  have hf_cont : ContinuousOn f J := by fun_prop
  have hf_mono : MonotoneOn f J := fun x hx y hy hxy ↦
    pow_le_pow_left₀ hx hxy 3
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hA_psd : A.PosSemidef :=
    posSemidef_fin2_of_hermitian hA (a := 2) (d := 9) (by simp [A]) (by simp [A])
      (by norm_num) (by simp [A]; norm_num)
  have hB_psd : B.PosSemidef :=
    posSemidef_fin2_of_hermitian hB (a := 1) (d := 0) (by simp [B]) (by simp [B])
      (by norm_num) (by simp [B])
  have hsA : spectrum ℝ A ⊆ J := spectrum_real_nonneg_of_posSemidef hA_psd
  have hsB : spectrum ℝ B ⊆ J := spectrum_real_nonneg_of_posSemidef hB_psd
  refine ⟨hf_conv, hf_cont, hf_mono, isSymmetricOnUnit_const 1, fun _ _ ↦ zero_le_one,
    continuousOn_const, hA, hB, hsA, hsB, fun hle ↦ ?_⟩
  have hcfc_pow : ∀ {M : Matrix (Fin 2) (Fin 2) ℂ}, M.IsHermitian → cfc f M = M ^ 3 :=
    fun {M} hM ↦ by
      have : IsSelfAdjoint M := hM.isSelfAdjoint
      have hfn : f = fun x : ℝ ↦ (id x) ^ 3 := rfl
      rw [hfn, cfc_pow (id : ℝ → ℝ) 3 M, cfc_id ℝ M]
  let LHS := matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1
  let RHS := (∫ t in (0 : ℝ)..1, p t) • ((2⁻¹ : ℝ) • (cfc f A + cfc f B))
  have hLHS_eq : LHS = !![((69 / 2 : ℝ) : ℂ), ((175 / 2 : ℝ) : ℂ);
      ((175 / 2 : ℝ) : ℂ), ((228 : ℝ) : ℂ)] := by
    have hseg_pow : ∀ t : ℝ, cfc f ((1 - t) • A + t • B) =
        ((1 - t) • A + t • B) ^ 3 := fun t ↦
      hcfc_pow ((isHermitian_real_smul hA (1 - t)).add (isHermitian_real_smul hB t))
    have hpoly : ∀ (t : ℝ) (i j : Fin 2),
        (p t • cfc f ((1 - t) • A + t • B)) i j =
          ((1 - t) ^ 3 : ℂ) * (A ^ 3) i j +
          (((1 - t) ^ 2 * t : ℝ) : ℂ) * (A * A * B + A * B * A + B * A * A) i j +
          (((1 - t) * t ^ 2 : ℝ) : ℂ) * (A * B * B + B * A * B + B * B * A) i j +
          (t ^ 3 : ℂ) * (B ^ 3) i j := by
      intro t i j
      rw [one_smul, hseg_pow t]
      fin_cases i <;> fin_cases j <;>
        simp [A, B, pow_succ, Matrix.mul_apply, Fin.sum_univ_two,
          RCLike.real_smul_eq_coe_mul] <;> ring
    have ht0 : (∫ t in (0 : ℝ)..1, ((1 - t) ^ 3 : ℂ)) = ((1 / 4 : ℝ) : ℂ) := by
      have hre : (fun t : ℝ ↦ ((1 - t) ^ 3 : ℂ)) =
          fun t : ℝ ↦ ((((1 - t) ^ 3 : ℝ) : ℂ)) := by ext t; push_cast; rfl
      rw [hre, intervalIntegral.integral_ofReal]
      have hreal : (∫ t in (0 : ℝ)..1, (1 - t) ^ 3) = 1 / 4 := by
        rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ 3) 1, sub_self, sub_zero,
          integral_pow]
        norm_num
      rw [hreal]
    have ht1 : (∫ t in (0 : ℝ)..1, (((1 - t) ^ 2 * t : ℝ) : ℂ)) = ((1 / 12 : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_ofReal]
      have hreal : (∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * t) = 1 / 12 := by
        have hrew : (fun t : ℝ ↦ (1 - t) ^ 2 * t) = fun t ↦ t - 2 * t ^ 2 + t ^ 3 := by
          ext t; ring
        have hi1 : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
          Continuous.intervalIntegrable (by fun_prop) 0 1
        have hi2 : IntervalIntegrable (fun t : ℝ ↦ 2 * t ^ 2) volume 0 1 :=
          Continuous.intervalIntegrable (by fun_prop) 0 1
        have hi3 : IntervalIntegrable (fun t : ℝ ↦ t ^ 3) volume 0 1 :=
          Continuous.intervalIntegrable (by fun_prop) 0 1
        rw [hrew, intervalIntegral.integral_add (hi1.sub hi2) hi3,
          intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
          integral_id, integral_pow, integral_pow]
        norm_num
      rw [hreal]
    have ht2 : (∫ t in (0 : ℝ)..1, (((1 - t) * t ^ 2 : ℝ) : ℂ)) = ((1 / 12 : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_ofReal]
      have hreal : (∫ t in (0 : ℝ)..1, (1 - t) * t ^ 2) = 1 / 12 := by
        have hrew : (fun t : ℝ ↦ (1 - t) * t ^ 2) = fun t ↦ t ^ 2 - t ^ 3 := by
          ext t; ring
        have hi2 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume 0 1 :=
          Continuous.intervalIntegrable (by fun_prop) 0 1
        have hi3 : IntervalIntegrable (fun t : ℝ ↦ t ^ 3) volume 0 1 :=
          Continuous.intervalIntegrable (by fun_prop) 0 1
        rw [hrew, intervalIntegral.integral_sub hi2 hi3, integral_pow, integral_pow]
        norm_num
      rw [hreal]
    have ht3 : (∫ t in (0 : ℝ)..1, (t ^ 3 : ℂ)) = ((1 / 4 : ℝ) : ℂ) := by
      have hre : (fun t : ℝ ↦ (t ^ 3 : ℂ)) = fun t : ℝ ↦ (((t ^ 3 : ℝ) : ℂ)) := by
        ext t; push_cast; rfl
      rw [hre, intervalIntegral.integral_ofReal, integral_pow]
      norm_num
    have hi0 : IntervalIntegrable (fun t : ℝ ↦ ((1 - t) ^ 3 : ℂ)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ (((1 - t) ^ 2 * t : ℝ) : ℂ)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ (((1 - t) * t ^ 2 : ℝ) : ℂ)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hi3 : IntervalIntegrable (fun t : ℝ ↦ (t ^ 3 : ℂ)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    ext i j
    simp only [LHS, matrixIntervalIntegral_apply]
    simp_rw [hpoly _ i j]
    rw [intervalIntegral.integral_add
        (((hi0.mul_const _).add (hi1.mul_const _)).add (hi2.mul_const _)) (hi3.mul_const _),
      intervalIntegral.integral_add ((hi0.mul_const _).add (hi1.mul_const _)) (hi2.mul_const _),
      intervalIntegral.integral_add (hi0.mul_const _) (hi1.mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      ht0, ht1, ht2, ht3]
    fin_cases i <;> fin_cases j <;>
      simp [A, B, pow_succ, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hRHS_eq : RHS = !![(63 : ℂ), (168 : ℂ); (168 : ℂ), ((909 / 2 : ℝ) : ℂ)] := by
    have hint_one : (∫ t in (0 : ℝ)..1, p t) = 1 := by simp [p]
    rw [show RHS = (∫ t in (0 : ℝ)..1, p t) • ((2⁻¹ : ℝ) • (A ^ 3 + B ^ 3)) by
      simp only [RHS, hcfc_pow hA, hcfc_pow hB]]
    rw [hint_one, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, pow_succ, RCLike.real_smul_eq_coe_mul] <;> norm_num
  have hLHS_H : LHS.IsHermitian :=
    isHermitian_fejer_rhs hA hB (convex_Ici (0 : ℝ)) hsA hsB hf_cont continuousOn_const
  have hRHS_H : RHS.IsHermitian :=
    isHermitian_real_smul
      (isHermitian_real_smul ((isHermitian_cfc f A).add (isHermitian_cfc f B)) 2⁻¹)
      (∫ t in (0 : ℝ)..1, p t)
  have hLHS_ge : ((4 / 5 : ℝ) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ LHS := by
    rw [Matrix.le_iff]
    refine posSemidef_fin2_of_hermitian
      (hLHS_H.sub (isHermitian_real_smul isHermitian_one (4 / 5)))
      (a := 337 / 10) (d := 1136 / 5) ?_ ?_ (by norm_num) ?_
    · rw [Matrix.sub_apply, hLHS_eq]; simp [RCLike.real_smul_eq_coe_mul]; norm_num
    · rw [Matrix.sub_apply, hLHS_eq]; simp [RCLike.real_smul_eq_coe_mul]; norm_num
    · rw [Matrix.sub_apply, hLHS_eq]
      simp
      norm_num
  have heig_LHS : (4 / 5 : ℝ) ≤ hLHS_H.eigenvalues₀ ⟨1, by decide⟩ :=
    le_eigenvalues₀_of_smul_one_le hLHS_H hLHS_ge ⟨1, by decide⟩
  let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(27 : ℂ), (-10 : ℂ)]
  have hu_sq : ‖u‖ ^ 2 = 829 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg]
    norm_num
  have hu_pos : 0 < ‖u‖ := by
    by_contra hle0
    have h0 : ‖u‖ = 0 := le_antisymm (not_lt.mp hle0) (norm_nonneg u)
    rw [h0] at hu_sq
    norm_num at hu_sq
  let v : EuclideanSpace ℂ (Fin 2) := (‖u‖⁻¹ : ℝ) • u
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), inv_mul_cancel₀ hu_pos.ne']
  have hRHS_ray : RCLike.re ⟪toEuclideanLin RHS v, v⟫_ℂ = 657 / 829 := by
    rw [hRHS_eq]
    dsimp only [v]
    rw [re_inner_real_smul _ (‖u‖⁻¹) u, re_inner_toEuclideanLin_eq_re_dotProduct]
    have hquad_u : RCLike.re (star u.ofLp ⬝ᵥ
        (!![(63 : ℂ), (168 : ℂ); (168 : ℂ), ((909 / 2 : ℝ) : ℂ)] *ᵥ u.ofLp)) = 657 := by
      change (star u.ofLp ⬝ᵥ _).re = 657
      simp [u, dotProduct, mulVec, Fin.sum_univ_two]
      norm_num
    rw [hquad_u, inv_pow, hu_sq]
    norm_num
  have heig_RHS : hRHS_H.eigenvalues₀ ⟨1, by decide⟩ ≤ 657 / 829 :=
    (eigenvalues₀_fin2_last_le_re_inner hRHS_H hv).trans_eq hRHS_ray
  have hle_1 : hLHS_H.eigenvalues₀ ⟨1, by decide⟩ ≤ hRHS_H.eigenvalues₀ ⟨1, by decide⟩ :=
    (eigenvalueLE_iff.mp hle) ⟨1, by decide⟩
  linarith

/-- **Counterexample to the unproved Section 1 lower eigenvalue preview display** (`main.tex`,
line 74): for $J = \mathbb{R}$, $f(t) = |t|$ (continuous and convex on $\mathbb{R}$),
$p(t) = 1$, $A = \begin{pmatrix} -2 & -1 \\ -1 & -1 \end{pmatrix}$, and
$B = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$, we have
$\lambda_2\!\left(\left|\frac{A + B}{2}\right|\right) = \frac{1}{2} > \frac{31}{64} \ge
\lambda_2\!\left(\int_0^1 |(1 - t)A + tB| \, dt\right)$,
so $\lambda\!\left(\int_0^1 p(t) \, dt \, f\!\left(\frac{A + B}{2}\right)\right) \le
\lambda\!\left(\int_0^1 p(t) f((1 - t)A + tB) \, dt\right)$ fails without operator convexity. -/
theorem counterexample_section1_preview_lower_eigenvalueLE :
    let J : Set ℝ := univ
    let f : ℝ → ℝ := abs
    let p : ℝ → ℝ := fun _ ↦ 1
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![-2, -1; -1, -1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, 2]
    ConvexOn ℝ J f ∧ ContinuousOn f J ∧
      IsSymmetricOnUnit p ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t) ∧ ContinuousOn p (Icc 0 1) ∧
      ∃ (hA : A.IsHermitian) (hB : B.IsHermitian)
        (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J),
        ¬ EigenvalueLE
            (isHermitian_real_smul
              (isHermitian_cfc f ((2⁻¹ : ℝ) • (A + B))) (∫ t in (0 : ℝ)..1, p t))
            (isHermitian_fejer_rhs hA hB convex_univ hsA hsB
              (continuous_abs.continuousOn : ContinuousOn f J)
              (continuousOn_const : ContinuousOn p (Icc 0 1))) := by
  dsimp only
  let J : Set ℝ := univ
  let f : ℝ → ℝ := abs
  let p : ℝ → ℝ := fun _ ↦ 1
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![-2, -1; -1, -1]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, 2]
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hf_conv : ConvexOn ℝ J f := ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    simpa [f, smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
      abs_add_le (a * x) (b * y)⟩
  refine ⟨hf_conv, continuous_abs.continuousOn, isSymmetricOnUnit_const 1,
    fun _ _ ↦ zero_le_one, continuousOn_const, hA, hB, subset_univ _, subset_univ _, fun hle ↦ ?_⟩
  let LHS := (∫ t in (0 : ℝ)..1, p t) • cfc f ((2⁻¹ : ℝ) • (A + B))
  let RHS := matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1
  have hLHS_H : LHS.IsHermitian :=
    isHermitian_real_smul (isHermitian_cfc f ((2⁻¹ : ℝ) • (A + B))) (∫ t in (0 : ℝ)..1, p t)
  have hRHS_H : RHS.IsHermitian :=
    isHermitian_fejer_rhs hA hB convex_univ (subset_univ _) (subset_univ _)
      continuous_abs.continuousOn continuousOn_const
  let H : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • (A + B)
  have hH : H.IsHermitian := isHermitian_midpoint hA hB
  have hH_sq : H * H = ((1 / 4 : ℝ) : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, A, B, Matrix.mul_apply, Fin.sum_univ_two, RCLike.real_smul_eq_coe_mul] <;>
      norm_num
  have hH_spec : spectrum ℝ H ⊆ {(-1 / 2 : ℝ), (1 / 2 : ℝ)} := by
    rw [hH.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    let w := hH.eigenvectorBasis i
    have hw : ‖w‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have hact : toEuclideanLin H w = (hH.eigenvalues i : ℂ) • w :=
      toEuclideanLin_eigenvectorBasis hH i
    have hact2 : toEuclideanLin (H * H) w = ((hH.eigenvalues i ^ 2 : ℝ) : ℂ) • w := by
      have hmul : toEuclideanLin (H * H) w = toEuclideanLin H (toEuclideanLin H w) := by
        ext k; simp [toLpLin_apply, mulVec_mulVec]
      rw [hmul, hact, map_smul, hact, smul_smul, ← pow_two]
      norm_cast
    have hact_rhs : toEuclideanLin (H * H) w = ((1 / 4 : ℝ) : ℂ) • w := by
      rw [hH_sq, toEuclideanLin_real_smul]
      ext k; simp
    have hsq_eq : ((hH.eigenvalues i ^ 2 : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) := by
      have hsub : (((hH.eigenvalues i ^ 2 - 1 / 4 : ℝ) : ℂ)) • w = 0 := by
        have hrew : (((hH.eigenvalues i ^ 2 - 1 / 4 : ℝ) : ℂ)) =
            ((hH.eigenvalues i ^ 2 : ℝ) : ℂ) - ((1 / 4 : ℝ) : ℂ) := by push_cast; rfl
        rw [hrew, sub_smul, ← hact2, hact_rhs, sub_self]
      rcases smul_eq_zero.mp hsub with hc | hw0
      · exact sub_eq_zero.mp (by simpa using hc)
      · exact False.elim (by rw [hw0, norm_zero] at hw; norm_num at hw)
    have hsq_real : hH.eigenvalues i ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      have hre : hH.eigenvalues i ^ 2 = 1 / 4 := by exact_mod_cast hsq_eq
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_real with heq | heq
    · right; simpa using heq
    · left; linarith
  have hcfc_H : cfc f H = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hcongr : cfc f H = cfc (fun _ : ℝ ↦ (1 / 2 : ℝ)) H := by
      refine cfc_congr fun x hx ↦ ?_
      rcases hH_spec hx with rfl | rfl
      · norm_num [f]
      · norm_num [f]
    rw [hcongr, cfc_const (1 / 2 : ℝ) H]
    simp [Algebra.algebraMap_eq_smul_one]
  have hLHS_eq : LHS = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hint_one : (∫ t in (0 : ℝ)..1, p t) = 1 := by simp [p]
    simp only [LHS, hint_one, one_smul]
    exact hcfc_H
  have heig_LHS : (1 / 2 : ℝ) ≤ hLHS_H.eigenvalues₀ ⟨1, by decide⟩ :=
    le_eigenvalues₀_of_smul_one_le hLHS_H (by rw [hLHS_eq]) ⟨1, by decide⟩
  let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), (-1 : ℂ)]
  have hu_sq : ‖u‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp [u]
    norm_num
  have hu_pos : 0 < ‖u‖ := by
    by_contra hle0
    have h0 : ‖u‖ = 0 := le_antisymm (not_lt.mp hle0) (norm_nonneg u)
    rw [h0] at hu_sq
    norm_num at hu_sq
  let v : EuclideanSpace ℂ (Fin 2) := (‖u‖⁻¹ : ℝ) • u
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), inv_mul_cancel₀ hu_pos.ne']
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ (1 - t) • A + t • B
  have hM_H : ∀ t : ℝ, (M t).IsHermitian := fun t ↦
    (isHermitian_real_smul hA (1 - t)).add (isHermitian_real_smul hB t)
  have hM_entries : ∀ t : ℝ, M t = !![((-2 + 3 * t : ℝ) : ℂ), ((-1 + 2 * t : ℝ) : ℂ);
      ((-1 + 2 * t : ℝ) : ℂ), ((-1 + 3 * t : ℝ) : ℂ)] := fun t ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, A, B, RCLike.real_smul_eq_coe_mul] <;> ring
  have hM_ray : ∀ t : ℝ, RCLike.re ⟪toEuclideanLin (M t) v, v⟫_ℂ = t - 1 / 2 := fun t ↦ by
    rw [hM_entries t]
    dsimp only [v]
    rw [re_inner_real_smul _ (‖u‖⁻¹) u, re_inner_toEuclideanLin_eq_re_dotProduct]
    have hquad_u : RCLike.re (star u.ofLp ⬝ᵥ
        (!![((-2 + 3 * t : ℝ) : ℂ), ((-1 + 2 * t : ℝ) : ℂ);
            ((-1 + 2 * t : ℝ) : ℂ), ((-1 + 3 * t : ℝ) : ℂ)] *ᵥ u.ofLp)) = 2 * t - 1 := by
      change (star u.ofLp ⬝ᵥ _).re = 2 * t - 1
      simp [u, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hquad_u, inv_pow, hu_sq]
    ring
  have hM_norm_sq : ∀ t : ℝ, ‖toEuclideanLin (M t) v‖ ^ 2 = ((t - 1) ^ 2 + t ^ 2) / 2 := fun t ↦ by
    have hmulVec_u : toEuclideanLin (M t) u =
        WithLp.toLp 2 ![(((t - 1 : ℝ) : ℂ)), (((-t : ℝ) : ℂ))] := by
      ext i
      rw [hM_entries t]
      fin_cases i <;> simp [u, toLpLin_apply] <;> ring
    have hu_img_sq : ‖toEuclideanLin (M t) u‖ ^ 2 = (t - 1) ^ 2 + t ^ 2 := by
      rw [hmulVec_u, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      ring
    rw [show toEuclideanLin (M t) v = (‖u‖⁻¹ : ℝ) • toEuclideanLin (M t) u by
      simp [v]]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), mul_pow, inv_pow,
      hu_sq, hu_img_sq]
    ring
  let g : ℝ → ℝ := fun t ↦ RCLike.re ⟪toEuclideanLin (cfc f (M t)) v, v⟫_ℂ
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    have hcfc_cont : ContinuousOn (fun t ↦ cfc f (M t)) (Icc 0 1) :=
      continuousOn_cfc_convex_combo hA hB convex_univ (subset_univ _) (subset_univ _)
        continuous_abs.continuousOn
    have hquad_cont : Continuous (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦
        RCLike.re ⟪toEuclideanLin X v, v⟫_ℂ) := by
      simp_rw [re_inner_toEuclideanLin_eq_re_dotProduct]
      fun_prop
    exact hquad_cont.comp_continuousOn hcfc_cont
  have hg_int : IntervalIntegrable g volume 0 1 := hg_cont.intervalIntegrable_of_Icc zero_le_one
  have hg_left : ∀ t ∈ Icc (0 : ℝ) (1 / 4), g t = 1 / 2 - t := fun t ht ↦ by
    have hneg_psd : (-M t).PosSemidef := by
      refine posSemidef_fin2_of_hermitian (hM_H t).neg (a := 2 - 3 * t) (d := 1 - 3 * t)
        (by rw [Matrix.neg_apply, hM_entries]; push_cast; simp; ring)
        (by rw [Matrix.neg_apply, hM_entries]; push_cast; simp; ring)
        (by linarith [ht.2]) ?_
      rw [Matrix.neg_apply, hM_entries]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_neg]
      have hns : Complex.normSq (((-1 + 2 * t : ℝ) : ℂ)) = (-1 + 2 * t) ^ 2 := by
        simp [Complex.normSq_apply]; ring
      rw [hns]
      nlinarith [ht.1, ht.2]
    have hspec : spectrum ℝ (M t) ⊆ Iic 0 := by
      rw [(hM_H t).spectrum_real_eq_range_eigenvalues]
      rintro _ ⟨i, rfl⟩
      let w := (hM_H t).eigenvectorBasis i
      have hw : ‖w‖ = 1 := (hM_H t).eigenvectorBasis.orthonormal.1 i
      have heig : (hM_H t).eigenvalues i = - RCLike.re (star w.ofLp ⬝ᵥ ((-M t) *ᵥ w.ofLp)) := by
        have hact := toEuclideanLin_eigenvectorBasis (hM_H t) i
        change toEuclideanLin (M t) w = ((hM_H t).eigenvalues i : ℂ) • w at hact
        have hpos : (hM_H t).eigenvalues i = RCLike.re ⟪toEuclideanLin (M t) w, w⟫_ℂ := by
          rw [hact, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hw]
          simp
        rw [hpos, re_inner_toEuclideanLin_eq_re_dotProduct, Matrix.neg_mulVec, dotProduct_neg,
          map_neg, neg_neg]
      rw [heig]
      exact neg_nonpos.mpr (hneg_psd.re_dotProduct_nonneg w.ofLp)
    have hcfc_neg : cfc f (M t) = -M t := by
      have hcongr : cfc f (M t) = cfc (fun x : ℝ ↦ -id x) (M t) :=
        cfc_congr fun x hx ↦ abs_of_nonpos (hspec hx)
      rw [hcongr, cfc_neg (id : ℝ → ℝ) (M t), cfc_id ℝ (M t)]
    change RCLike.re ⟪toEuclideanLin (cfc f (M t)) v, v⟫_ℂ = 1 / 2 - t
    rw [hcfc_neg]
    have hneg_inner : RCLike.re ⟪toEuclideanLin (-M t) v, v⟫_ℂ =
        -RCLike.re ⟪toEuclideanLin (M t) v, v⟫_ℂ := by
      rw [map_neg, LinearMap.neg_apply, inner_neg_left, map_neg]
    rw [hneg_inner, hM_ray t]
    ring
  have hg_right : ∀ t ∈ Icc (3 / 4 : ℝ) 1, g t = t - 1 / 2 := fun t ht ↦ by
    have hpos_psd : (M t).PosSemidef := by
      refine posSemidef_fin2_of_hermitian (hM_H t) (a := -2 + 3 * t) (d := -1 + 3 * t)
        (by rw [hM_entries]; simp) (by rw [hM_entries]; simp)
        (by linarith [ht.1]) ?_
      rw [hM_entries]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hns : Complex.normSq (((-1 + 2 * t : ℝ) : ℂ)) = (-1 + 2 * t) ^ 2 := by
        simp [Complex.normSq_apply]; ring
      rw [hns]
      nlinarith [ht.1, ht.2]
    have hspec : spectrum ℝ (M t) ⊆ Ici 0 := spectrum_real_nonneg_of_posSemidef hpos_psd
    have hcfc_pos : cfc f (M t) = M t := by
      have hcongr : cfc f (M t) = cfc (id : ℝ → ℝ) (M t) :=
        cfc_congr fun x hx ↦ abs_of_nonneg (hspec hx)
      rw [hcongr, cfc_id ℝ (M t)]
    change RCLike.re ⟪toEuclideanLin (cfc f (M t)) v, v⟫_ℂ = t - 1 / 2
    rw [hcfc_pos, hM_ray t]
  have hg_mid : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), g t ≤ 19 / 32 := fun t ht ↦ by
    refine re_inner_cfc_abs_le_of_sq_norm_le (hM_H t) hv (by norm_num) ?_
    rw [hM_norm_sq t]
    have hquad : ((t - 1) ^ 2 + t ^ 2) / 2 = (t - 1 / 2) ^ 2 + 1 / 4 := by ring
    rw [hquad]
    nlinarith [ht.1, ht.2]
  have hRHS_ray : RCLike.re ⟪toEuclideanLin RHS v, v⟫_ℂ ≤ 31 / 64 := by
    have hint_mat := intervalIntegrable_p_smul_cfc hA hB convex_univ (subset_univ _)
      (subset_univ _) continuous_abs.continuousOn (p := p) continuousOn_const
    rw [re_inner_toEuclideanLin_matrixIntervalIntegral hint_mat v]
    have hcongr : (∫ t in (0 : ℝ)..1,
        RCLike.re ⟪toEuclideanLin (p t • cfc f ((1 - t) • A + t • B)) v, v⟫_ℂ) =
        ∫ t in (0 : ℝ)..1, g t :=
      intervalIntegral.integral_congr fun t _ ↦ by simp [g, p, M]
    rw [hcongr]
    have hg01 : IntervalIntegrable g volume 0 (1 / 4) :=
      hg_int.mono_set (uIcc_subset_uIcc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
    have hg13 : IntervalIntegrable g volume (1 / 4) (3 / 4) :=
      hg_int.mono_set (uIcc_subset_uIcc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
    have hg34 : IntervalIntegrable g volume (3 / 4) 1 :=
      hg_int.mono_set (uIcc_subset_uIcc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
    have hg03 : IntervalIntegrable g volume 0 (3 / 4) :=
      hg_int.mono_set (uIcc_subset_uIcc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals hg03 hg34,
      ← intervalIntegral.integral_add_adjacent_intervals hg01 hg13]
    have hi_left : (∫ t in (0 : ℝ)..(1 / 4), g t) = 3 / 32 := by
      have hc : EqOn g (fun t ↦ 1 / 2 - t) (uIcc 0 (1 / 4)) := by
        rw [uIcc_of_le (by norm_num)]; exact hg_left
      rw [intervalIntegral.integral_congr hc,
        intervalIntegral.integral_sub intervalIntegrable_const
          (Continuous.intervalIntegrable (by fun_prop) 0 (1 / 4)),
        intervalIntegral.integral_const, integral_id, smul_eq_mul]
      norm_num
    have hi_right : (∫ t in (3 / 4 : ℝ)..1, g t) = 3 / 32 := by
      have hc : EqOn g (fun t ↦ t - 1 / 2) (uIcc (3 / 4) 1) := by
        rw [uIcc_of_le (by norm_num)]; exact hg_right
      rw [intervalIntegral.integral_congr hc,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) (3 / 4) 1)
          intervalIntegrable_const,
        intervalIntegral.integral_const, integral_id, smul_eq_mul]
      norm_num
    have hi_mid : (∫ t in (1 / 4 : ℝ)..(3 / 4), g t) ≤ 19 / 64 := by
      have hm := intervalIntegral.integral_mono_on (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
        hg13 intervalIntegrable_const hg_mid
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    linarith
  have heig_RHS : hRHS_H.eigenvalues₀ ⟨1, by decide⟩ ≤ 31 / 64 :=
    (eigenvalues₀_fin2_last_le_re_inner hRHS_H hv).trans hRHS_ray
  have hle_1 : hLHS_H.eigenvalues₀ ⟨1, by decide⟩ ≤ hRHS_H.eigenvalues₀ ⟨1, by decide⟩ :=
    (eigenvalueLE_iff.mp hle) ⟨1, by decide⟩
  linarith


/-! ### Section 2: Fejér Matrix Inequalities for Convex Functions -/

/-- Eq. (2.3) (Section 2, line 108): for a convex continuous function $f$ on $J$,
symmetric nonnegative continuous weight $p$ on $[0, 1]$, Hermitian matrices $A, B$ with spectra
in $J$, and any unit vector $x$,
$\left(\int_0^1 p(t) \, dt\right)
f\left(\frac{\mathrm{re}\langle Ax, x \rangle + \mathrm{re}\langle Bx, x \rangle}{2}\right) \le
\int_0^1 p(t) f((1 - t)\mathrm{re}\langle Ax, x \rangle +
  t\,\mathrm{re}\langle Bx, x \rangle) \, dt$. -/
theorem fejer_rayleigh_quotient_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f) (hfc : ContinuousOn f J)
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    (∫ t in (0 : ℝ)..1, p t) *
        f ((RCLike.re ⟪toEuclideanLin A x, x⟫_𝕜 + RCLike.re ⟪toEuclideanLin B x, x⟫_𝕜) / 2) ≤
      ∫ t in (0 : ℝ)..1,
        p t * f ((1 - t) * RCLike.re ⟪toEuclideanLin A x, x⟫_𝕜 +
          t * RCLike.re ⟪toEuclideanLin B x, x⟫_𝕜) :=
  scalar_fejer_lower_le hf hfc
    (re_inner_mem_of_spectrum_subset hA hf.1 hsA hx)
    (re_inner_mem_of_spectrum_subset hB hf.1 hsB hx)
    hp_symm hp_nonneg hpc

/-- Eq. (2.4) (Section 2, line 116): integrated Mond–Pečarić operator Jensen inequality
along the matrix segment $(1 - t)A + tB$ weighted by $p(t) \ge 0$. -/
theorem fejer_integrated_mond_pecaric_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f) (hfc : ContinuousOn f J)
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    (∫ t in (0 : ℝ)..1,
        p t * f (RCLike.re ⟪toEuclideanLin ((1 - t) • A + t • B) x, x⟫_𝕜)) ≤
      RCLike.re ⟪toEuclideanLin
        (matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1) x, x⟫_𝕜 := by
  have hint_mat := intervalIntegrable_p_smul_cfc hA hB hf.1 hsA hsB hfc hpc
  rw [re_inner_toEuclideanLin_matrixIntervalIntegral hint_mat x]
  have hmaps : MapsTo (fun t : ℝ ↦ RCLike.re ⟪toEuclideanLin ((1 - t) • A + t • B) x, x⟫_𝕜)
      (Icc 0 1) J := fun t ht ↦ by
    have hC := isHermitian_and_spectrum_convex_combo_subset hA hB hf.1 hsA hsB ht
    exact re_inner_mem_of_spectrum_subset hC.1 hf.1 hC.2 hx
  have hcont_ray : Continuous (fun t : ℝ ↦
      RCLike.re ⟪toEuclideanLin ((1 - t) • A + t • B) x, x⟫_𝕜) := by
    simp_rw [re_inner_toEuclideanLin_convex_combo]; fun_prop
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ p t * f (RCLike.re ⟪toEuclideanLin ((1 - t) • A + t • B) x, x⟫_𝕜))
      volume 0 1 :=
    (hpc.mul (hfc.comp hcont_ray.continuousOn hmaps)).intervalIntegrable_of_Icc zero_le_one
  have hcont_rhs : ContinuousOn
      (fun t : ℝ ↦ RCLike.re ⟪toEuclideanLin (p t • cfc f ((1 - t) • A + t • B)) x, x⟫_𝕜)
      (Icc 0 1) := by
    simp_rw [re_inner_toEuclideanLin_eq_re_dotProduct]
    have hcont_quad : Continuous (fun M : Matrix n n 𝕜 ↦
        RCLike.re (star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp))) := by fun_prop
    exact hcont_quad.comp_continuousOn (continuousOn_p_smul_cfc hA hB hf.1 hsA hsB hfc hpc)
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ RCLike.re ⟪toEuclideanLin (p t • cfc f ((1 - t) • A + t • B)) x, x⟫_𝕜)
      volume 0 1 :=
    hcont_rhs.intervalIntegrable_of_Icc zero_le_one
  refine intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun t ht ↦ ?_
  have hC := isHermitian_and_spectrum_convex_combo_subset hA hB hf.1 hsA hsB ht
  have hmp := apply_re_inner_le_re_inner_cfc hC.1 hC.2 hf hx
  have hsmul : RCLike.re ⟪toEuclideanLin (p t • cfc f ((1 - t) • A + t • B)) x, x⟫_𝕜 =
      p t * RCLike.re ⟪toEuclideanLin (cfc f ((1 - t) • A + t • B)) x, x⟫_𝕜 := by
    rw [toEuclideanLin_real_smul, inner_smul_left, RCLike.conj_ofReal, RCLike.mul_re,
      RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
  rw [hsmul]
  exact mul_le_mul_of_nonneg_left hmp (hp_nonneg t ht)

/-- Eq. (2.5) (Section 2, line 120): for any unit vector $x$,
$\left(\int_0^1 p(t) \, dt\right)
f\left(\mathrm{re}\left\langle \frac{A+B}{2} x, x \right\rangle\right)
\le \mathrm{re}\left\langle \left(\int_0^1 p(t) f((1 - t)A + tB) \, dt\right) x, x \right\rangle$.
-/
theorem fejer_midpoint_rayleigh_le_integrated_cfc {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f) (hfc : ContinuousOn f J)
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) {x : EuclideanSpace 𝕜 n} (hx : ‖x‖ = 1) :
    (∫ t in (0 : ℝ)..1, p t) * f (RCLike.re ⟪toEuclideanLin ((2⁻¹ : ℝ) • (A + B)) x, x⟫_𝕜) ≤
      RCLike.re ⟪toEuclideanLin
        (matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1) x, x⟫_𝕜 := by
  rw [re_inner_toEuclideanLin_midpoint]
  have h4 := fejer_rayleigh_quotient_le hf hfc hA hB hsA hsB hp_symm hp_nonneg hpc hx
  have h5 := fejer_integrated_mond_pecaric_le hf hfc hA hB hsA hsB hp_nonneg hpc hx
  simp_rw [re_inner_toEuclideanLin_convex_combo] at h5
  exact h4.trans h5

/-- Ky Fan / Schur–Horn prefix-sum bound: for any Hermitian $R \in \mathcal{M}_n(\mathbb{K})$,
any orthonormal basis $v$ of $\mathrm{EuclideanSpace}\, \mathbb{K}\, n$ indexed by
$\mathrm{Fin}\, (\mathrm{card}\, n)$, and any $k : \mathrm{Fin}\, (\mathrm{card}\, n)$,
$\sum_{j \le k} \mathrm{re}\langle R v_j, v_j \rangle \le \sum_{j \le k} \lambda_j(R)$. -/
theorem sum_Iic_re_inner_le_sum_Iic_eigenvalues₀ {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {R : Matrix n n 𝕜} (hR : R.IsHermitian)
    (v : OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n))
    (k : Fin (Fintype.card n)) :
    ∑ j ∈ Finset.Iic k, RCLike.re ⟪toEuclideanLin R (v j), v j⟫_𝕜 ≤
      ∑ j ∈ Finset.Iic k, hR.eigenvalues₀ j := by
  let c : Fin (Fintype.card n) → ℝ := fun j ↦ if j ≤ k then 1 else 0
  have hc : Antitone c := fun i j hij ↦ by
    dsimp only [c]
    split_ifs with hjk hik
    · exact le_rfl
    · exact (hik (hij.trans hjk)).elim
    · exact zero_le_one
    · exact le_rfl
  have hschur :=
    (isSymmetric_toEuclideanLin_iff.mpr hR).sum_mul_re_inner_apply_self_le_sum_mul_eigenvalues
      finrank_euclideanSpace v hc
  have hsum_eq : ∀ g : Fin (Fintype.card n) → ℝ,
      (∑ j : Fin (Fintype.card n), c j * g j) = ∑ j ∈ Finset.Iic k, g j := fun g ↦ by
    simp only [c, ite_mul, one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext j; simp
  rw [hsum_eq, hsum_eq] at hschur
  exact hschur

/-- **Theorem 2.1** (Section 2, lines 86–134):
Let $f : J \to \mathbb{R}$ be convex and continuous on a convex set $J \subseteq \mathbb{R}$, and
let $p : [0, 1] \to [0, \infty)$ be continuous and symmetric about $t = \frac{1}{2}$. If
$A, B \in \mathcal{M}_n(\mathbb{K})$ are Hermitian with spectra in $J$, then
$\lambda\left(\left(\int_0^1 p(t) \, dt\right) f\left(\frac{A + B}{2}\right)\right) \prec_w
\lambda\left(\int_0^1 p(t) f((1 - t)A + tB) \, dt\right)$. -/
theorem matrix_fejer_weakMajorization {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f) (hfc : ContinuousOn f J)
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {p : ℝ → ℝ} (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc 0 1)) :
    MatrixWeaklySubmajorizedBy
      (isHermitian_real_smul (isHermitian_cfc f ((2⁻¹ : ℝ) • (A + B))) (∫ t in (0 : ℝ)..1, p t))
      (isHermitian_fejer_rhs hA hB hf.1 hsA hsB hfc hpc) := by
  let H : Matrix n n 𝕜 := (2⁻¹ : ℝ) • (A + B)
  have hH : H.IsHermitian := isHermitian_midpoint hA hB
  let c : ℝ := ∫ t in (0 : ℝ)..1, p t
  have hc : 0 ≤ c := intervalIntegral.integral_nonneg zero_le_one hp_nonneg
  let hL : (c • cfc f H).IsHermitian := isHermitian_real_smul (isHermitian_cfc f H) c
  let R : Matrix n n 𝕜 := matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1
  have hR : R.IsHermitian := isHermitian_fejer_rhs hA hB hf.1 hsA hsB hfc hpc
  let m : ℕ := Fintype.card n
  let e : n ≃ Fin m := Fintype.equivOfCardEq (Fintype.card_fin m).symm
  let μ : Fin m → ℝ := fun i ↦ f (hH.eigenvalues (e.symm i))
  let σ : Equiv.Perm (Fin m) := Tuple.sortDesc μ
  have hμ_anti : Antitone (μ ∘ σ) := Tuple.antitone_sortDesc μ
  have hcμ_anti : Antitone (fun j : Fin m ↦ c * μ (σ j)) :=
    fun i j hij ↦ mul_le_mul_of_nonneg_left (hμ_anti hij) hc
  let v : OrthonormalBasis (Fin m) 𝕜 (EuclideanSpace 𝕜 n) :=
    hH.eigenvectorBasis.reindex (e.trans σ.symm)
  have hv_apply : ∀ j : Fin m, v j = hH.eigenvectorBasis (e.symm (σ j)) := fun j ↦ by simp [v]
  have hL_eig : ∀ j : Fin m,
      toEuclideanLin (c • cfc f H) (v j) = ((c * μ (σ j) : ℝ) : 𝕜) • v j := fun j ↦ by
    rw [hv_apply, toEuclideanLin_real_smul]
    have h1 := toEuclideanLin_eigenvectorBasis hH (e.symm (σ j))
    have h2 := hH.toEuclideanLin_cfc_apply_of_apply_eq_smul f h1
    rw [h2, smul_smul, ← RCLike.ofReal_mul]
  have hL_eigenvalues₀ : hL.eigenvalues₀ = fun j : Fin m ↦ c * μ (σ j) :=
    (isSymmetric_toEuclideanLin_iff.mpr hL).eigenvalues_eq_of_eigenbasis
      finrank_euclideanSpace v hcμ_anti hL_eig
  have hv_rayleigh : ∀ j : Fin m,
      RCLike.re ⟪toEuclideanLin H (v j), v j⟫_𝕜 = hH.eigenvalues (e.symm (σ j)) := fun j ↦ by
    have hv_norm : ‖v j‖ = 1 := v.orthonormal.1 j
    have h1 : toEuclideanLin H (v j) = (hH.eigenvalues (e.symm (σ j)) : 𝕜) • v j := by
      rw [hv_apply]; exact toEuclideanLin_eigenvectorBasis hH (e.symm (σ j))
    rw [h1, inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K, hv_norm]; simp
  rw [matrixWeaklySubmajorizedBy_iff]
  intro k
  calc
    ∑ j ∈ Finset.Iic k, hL.eigenvalues₀ j
      = ∑ j ∈ Finset.Iic k, c * f (RCLike.re ⟪toEuclideanLin H (v j), v j⟫_𝕜) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [congr_fun hL_eigenvalues₀ j, hv_rayleigh j]
    _ ≤ ∑ j ∈ Finset.Iic k, RCLike.re ⟪toEuclideanLin R (v j), v j⟫_𝕜 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact fejer_midpoint_rayleigh_le_integrated_cfc hf hfc hA hB hsA hsB
            hp_symm hp_nonneg hpc (v.orthonormal.1 j)
    _ ≤ ∑ j ∈ Finset.Iic k, hR.eigenvalues₀ j :=
          sum_Iic_re_inner_le_sum_Iic_eigenvalues₀ hR v k

/-- Matrix Hermite–Hadamard weak submajorization inequality (Section 1, line 81; Moslehian 2013,
specializing Theorem 2.1 to $p(t) = 1$):
$\lambda\left(f\left(\frac{A + B}{2}\right)\right) \prec_w
\lambda\left(\int_0^1 f((1 - t)A + tB) \, dt\right)$. -/
theorem matrix_hermiteHadamard_weakMajorization {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {J : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ J f) (hfc : ContinuousOn f J)
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J) :
    MatrixWeaklySubmajorizedBy
      (isHermitian_cfc f ((2⁻¹ : ℝ) • (A + B)))
      (isHermitian_matrixIntervalIntegral zero_le_one
        (fun t _ ↦ isHermitian_cfc f ((1 - t) • A + t • B))
        (intervalIntegrable_cfc_convex_combo hA hB hf.1 hsA hsB hfc)) := by
  have h := matrix_fejer_weakMajorization hf hfc hA hB hsA hsB
    (isSymmetricOnUnit_const 1) (fun _ _ ↦ zero_le_one) continuousOn_const
  have hint_one : (∫ _ : ℝ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp
  rw [matrixWeaklySubmajorizedBy_iff] at h ⊢
  intro k
  have hk := h k
  have hL_eq : (isHermitian_real_smul (isHermitian_cfc f ((2⁻¹ : ℝ) • (A + B)))
      (∫ _ : ℝ in (0 : ℝ)..1, (1 : ℝ))).eigenvalues₀ =
      (isHermitian_cfc f ((2⁻¹ : ℝ) • (A + B))).eigenvalues₀ := by
    congr 1; simp [hint_one]
  have hR_eq : (isHermitian_fejer_rhs hA hB hf.1 hsA hsB hfc
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1))).eigenvalues₀ =
      (isHermitian_matrixIntervalIntegral zero_le_one
        (fun t _ ↦ isHermitian_cfc f ((1 - t) • A + t • B))
        (intervalIntegrable_cfc_convex_combo hA hB hf.1 hsA hsB hfc)).eigenvalues₀ := by
    congr 1; ext i j; simp
  rwa [hL_eq, hR_eq] at hk

end Papers.arxiv_2102_07335
