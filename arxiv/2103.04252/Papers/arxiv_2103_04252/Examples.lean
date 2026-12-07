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

public import Papers.arxiv_2103_04252.ExampleTriangle
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Section 4 Path, Tetrahedron, and Star Examples (``) and Joint Non-Vacuity

Formalization of `Example~\ref{ex-2}` (1)–(3) (Section 4, lines 899–997) of Shiquan Ren and
Chengyuan Wu, *Weighted Simplicial Complexes and Weighted Analytic Torsions*
(`arXiv:2103.04252v2`), proved under standard Lean axioms, together with sharp repairs and
compiling counterexamples for the three `Example~\ref{ex-2}` errata and a joint non-vacuity check
instantiating all main results on a genuine domain complex.

## Main declarations

- `Papers.arxiv_2103_04252.ex2Path5`,
  `Papers.arxiv_2103_04252.weightedAnalyticTorsion_ex2Path5`,
  `Papers.arxiv_2103_04252.weightedAnalyticTorsion_ex2Path5_eq_sum_formula`,
  `Papers.arxiv_2103_04252.erratum_ex2Path5_counterexample` (`` (1))
- `Papers.arxiv_2103_04252.ex2TetraSkeleton`,
  `Papers.arxiv_2103_04252.weightedAnalyticTorsion_ex2TetraSkeleton`,
  `Papers.arxiv_2103_04252.erratum_ex2TetraSkeleton_counterexample` (`` (2))
- `Papers.arxiv_2103_04252.ex2Star4`,
  `Papers.arxiv_2103_04252.weightedAnalyticTorsion_ex2Star4`,
  `Papers.arxiv_2103_04252.weightedAnalyticTorsion_ex2Star4_eq_signed_iff`,
  `Papers.arxiv_2103_04252.erratum_ex2Star4_counterexample` (`` (3))
- `Papers.arxiv_2103_04252.joint_nonvacuity_main_results`

## Source correspondence

- `main.tex` lines 899–997:
  - Example `\ref{ex-2}` (1) (lines 902–910): `ex2Path5`, `weightedAnalyticTorsion_ex2Path5`,
    `weightedAnalyticTorsion_ex2Path5_eq_sum_formula`, `erratum_ex2Path5_counterexample`.
  - Example `\ref{ex-2}` (2) (lines 912–952): `ex2TetraSkeleton`,
    `weightedAnalyticTorsion_ex2TetraSkeleton`, `erratum_ex2TetraSkeleton_counterexample`.
  - Example `\ref{ex-2}` (3) (lines 956–995): `ex2Star4`, `weightedAnalyticTorsion_ex2Star4`,
    `weightedAnalyticTorsion_ex2Star4_eq_signed_iff`, `erratum_ex2Star4_counterexample`.

## Formalization Notes

- Example `\ref{ex-2}` (1) (line 909): copies the 4-vertex path formula (`i ≤ 3, k ≤ 3, j ≤ 2`)
  onto the 5-vertex path `P_5`; the true torsion is `|r₁ r₂ r₃| √(∑_{i=0}^4 r_i^2)`.
- Example `\ref{ex-2}` (2) (lines 935, 939, 951): miswrites `h_0`, takes non-cycles for `h_1`,
  and asserts the `P_4` formula; the true torsion of `K_4` is `(∑_{i=0}^3 r_i^2)^(3/2)`.
- Example `\ref{ex-2}` (3) (lines 986, 994): omits the absolute value on `f(v_0) / g(v_0)`,
  which holds if and only if `0 < f(v_0) / g(v_0)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_04252

open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Example 4.2 (``) and Errata 3–5 -/

section Example2

/-- 5-vertex path graph `P_5` on `Fin 5` (`` (1)). -/
def ex2Path5 : PreAbstractSimplicialComplex (Fin 5) where
  faces := {σ : Finset (Fin 5) | σ.Nonempty ∧
    (σ.card = 1 ∨ σ = {0, 1} ∨ σ = {1, 2} ∨ σ = {2, 3} ∨ σ = {3, 4})}
  isRelLowerSet_faces := by
    intro σ hσ
    refine ⟨hσ.1, fun τ hτσ hτne ↦ ⟨hτne, ?_⟩⟩
    rcases Nat.lt_trichotomy τ.card 2 with h1 | h2 | h3
    · exact Or.inl (by have := Finset.card_pos.mpr hτne; omega)
    · have hle : σ.card ≤ 2 := by
        rcases hσ.2 with hc | rfl | rfl | rfl | rfl
        · omega
        all_goals decide
      have hcard := Finset.card_le_card hτσ
      have heq : τ = σ := Finset.eq_of_subset_of_card_le hτσ (by omega)
      subst heq
      exact hσ.2
    · have hle : σ.card ≤ 2 := by
        rcases hσ.2 with hc | rfl | rfl | rfl | rfl
        · omega
        all_goals decide
      have hcard := Finset.card_le_card hτσ
      omega

private def ex2Path5Equiv1 :
    Fin 4 ≃ Simplex (nonvanishingSubcomplex ex2Path5 1) 1 where
  toFun
    | 0 => ⟨⟨{0, 1}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨by decide, by decide⟩, by simp⟩⟩, by decide⟩
    | 1 => ⟨⟨{1, 2}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨by decide, by decide⟩, by simp⟩⟩, by decide⟩
    | 2 => ⟨⟨{2, 3}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨by decide, by decide⟩, by simp⟩⟩, by decide⟩
    | 3 => ⟨⟨{3, 4}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨by decide, by decide⟩, by simp⟩⟩, by decide⟩
  invFun s :=
    if s.1.1 = {0, 1} then 0
    else if s.1.1 = {1, 2} then 1
    else if s.1.1 = {2, 3} then 2
    else 3
  left_inv i := by fin_cases i <;> decide
  right_inv s := by
    have hcases := (mem_nonvanishingSubcomplex_iff.mp s.1.2).1.2
    have hcard := s.2
    rcases hcases with h1 | h | h | h | h
    · omega
    · exact Simplex.ext (by simp [h])
    · exact Simplex.ext (by simp [h, show ({1, 2} : Finset (Fin 5)) ≠ {0, 1} by decide])
    · exact Simplex.ext (by simp [h, show ({2, 3} : Finset (Fin 5)) ≠ {0, 1} by decide,
        show ({2, 3} : Finset (Fin 5)) ≠ {1, 2} by decide])
    · exact Simplex.ext (by simp [h, show ({3, 4} : Finset (Fin 5)) ≠ {0, 1} by decide,
        show ({3, 4} : Finset (Fin 5)) ≠ {1, 2} by decide,
        show ({3, 4} : Finset (Fin 5)) ≠ {2, 3} by decide])

/-- Sharp repair for `Example~\ref{ex-2}` (1) (`main.tex` line 909): on the 5-vertex path
`ex2Path5`, `T(P_5, f, g) = |r₁ r₂ r₃| √(∑_{i=0}^4 r_i^2)` where `r_i = f(v_i) / g(v_i)`. -/
theorem weightedAnalyticTorsion_ex2Path5 (f g : Fin 5 → ℝ)
    (hf : ∀ i : Fin 5, f i ≠ 0) (hg : ∀ i : Fin 5, g i ≠ 0) :
    weightedAnalyticTorsion ex2Path5 f g =
      |(f 1 / g 1) * (f 2 / g 2) * (f 3 / g 3)| *
        Real.sqrt (∑ i : Fin 5, (f i / g i) ^ 2) := by
  rw [weightedAnalyticTorsion_eq_div_one,
    nonvanishingSubcomplex_eq_self_of_nonvanishing ex2Path5 hg]
  let r : Fin 5 → ℝ := fun i ↦ f i / g i
  have hr : ∀ i : Fin 5, r i ≠ 0 := fun i ↦ div_ne_zero (hf i) (hg i)
  have hEmpty2 : IsEmpty (Simplex (nonvanishingSubcomplex ex2Path5 1) 2) := ⟨fun σ ↦ by
    have hle : σ.1.1.card ≤ 2 := by
      rcases (mem_nonvanishingSubcomplex_iff.mp σ.1.2).1.2 with hc | h | h | h | h
      · omega
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
    have h3 := σ.2
    omega⟩
  rw [weightedAnalyticTorsion_eq_sqrt_prod_pos_eigenvalues_one ex2Path5 r 1 hEmpty2]
  let b0 : Fin 5 → WeightedChainInnerSpace ex2Path5 (1 : Fin 5 → ℝ) 0 := fun i ↦
    unitChain ex2Path5 0
      ⟨⟨{i}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨Finset.singleton_nonempty _, Or.inl (by simp)⟩, by simp⟩⟩, by simp⟩
  let b1 : Fin 4 → WeightedChainInnerSpace ex2Path5 (1 : Fin 5 → ℝ) 1 :=
    fun k ↦ unitChain ex2Path5 1 (ex2Path5Equiv1 k)
  have hb0_orth : ∀ i j : Fin 5, ⟪b0 i, b0 j⟫_ℝ = if i = j then 1 else 0 := by
    intro i j; dsimp only [b0]; rw [inner_unitChain]; fin_cases i <;> fin_cases j <;> simp
  have hd0 : subcomplexBoundaryInner ex2Path5 r 1 0 (b1 0) = r 0 • b0 1 - r 1 • b0 0 ∧
      subcomplexBoundaryInner ex2Path5 r 1 0 (b1 1) = r 1 • b0 2 - r 2 • b0 1 ∧
      subcomplexBoundaryInner ex2Path5 r 1 0 (b1 2) = r 2 • b0 3 - r 3 • b0 2 ∧
      subcomplexBoundaryInner ex2Path5 r 1 0 (b1 3) = r 3 • b0 4 - r 4 • b0 3 := by
    have hp0 := simplex_face_pair (ex2Path5Equiv1 0) (by decide : (0 : Fin 5) < 1) rfl
    have hp1 := simplex_face_pair (ex2Path5Equiv1 1) (by decide : (1 : Fin 5) < 2) rfl
    have hp2 := simplex_face_pair (ex2Path5Equiv1 2) (by decide : (2 : Fin 5) < 3) rfl
    have hp3 := simplex_face_pair (ex2Path5Equiv1 3) (by decide : (3 : Fin 5) < 4) rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [b1]
      rw [subcomplexBoundaryInner_unitChain_edge, hp0.1, hp0.2.1]
      congr 1
      · congr 2; exact Simplex.ext hp0.2.2.1
      · congr 2; exact Simplex.ext hp0.2.2.2
    · dsimp only [b1]
      rw [subcomplexBoundaryInner_unitChain_edge, hp1.1, hp1.2.1]
      congr 1
      · congr 2; exact Simplex.ext hp1.2.2.1
      · congr 2; exact Simplex.ext hp1.2.2.2
    · dsimp only [b1]
      rw [subcomplexBoundaryInner_unitChain_edge, hp2.1, hp2.2.1]
      congr 1
      · congr 2; exact Simplex.ext hp2.2.2.1
      · congr 2; exact Simplex.ext hp2.2.2.2
    · dsimp only [b1]
      rw [subcomplexBoundaryInner_unitChain_edge, hp3.1, hp3.2.1]
      congr 1
      · congr 2; exact Simplex.ext hp3.2.2.1
      · congr 2; exact Simplex.ext hp3.2.2.2
  have hker : LinearMap.ker (hodgeLaplacian ex2Path5 r 1 1) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have h0 : ⟪x, hodgeLaplacian ex2Path5 r 1 1 x⟫_ℝ = 0 := by rw [hx, inner_zero_right]
    rw [inner_hodgeLaplacian_one_eq_of_isEmpty ex2Path5 r hEmpty2, real_inner_self_eq_norm_sq,
      sq_eq_zero_iff, norm_eq_zero] at h0
    rw [expand_unitChain_equiv ex2Path5 1 ex2Path5Equiv1 x] at h0 ⊢
    change subcomplexBoundaryInner ex2Path5 r 1 0 (∑ i : Fin 4, _ • b1 i) = 0 at h0
    rw [Fin.sum_univ_four, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      hd0.1, hd0.2.1, hd0.2.2.1, hd0.2.2.2] at h0
    have hc0 := congrArg (fun v ↦ ⟪b0 0, v⟫_ℝ) h0
    have hc1 := congrArg (fun v ↦ ⟪b0 1, v⟫_ℝ) h0
    have hc2 := congrArg (fun v ↦ ⟪b0 2, v⟫_ℝ) h0
    have hc3 := congrArg (fun v ↦ ⟪b0 3, v⟫_ℝ) h0
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, inner_zero_right,
      hb0_orth, Fin.reduceEq, ↓reduceIte] at hc0 hc1 hc2 hc3
    ring_nf at hc0 hc1 hc2 hc3
    have ha0 : ⟪unitChain ex2Path5 1 (ex2Path5Equiv1 0), x⟫_ℝ = 0 := by
      have h : ⟪unitChain ex2Path5 1 (ex2Path5Equiv1 0), x⟫_ℝ * r 1 = 0 := by linarith
      exact (mul_eq_zero.mp h).resolve_right (hr 1)
    have ha1 : ⟪unitChain ex2Path5 1 (ex2Path5Equiv1 1), x⟫_ℝ = 0 := by
      have h : ⟪unitChain ex2Path5 1 (ex2Path5Equiv1 1), x⟫_ℝ * r 2 = 0 := by
        rw [ha0] at hc1; linarith
      exact (mul_eq_zero.mp h).resolve_right (hr 2)
    have ha2 : ⟪unitChain ex2Path5 1 (ex2Path5Equiv1 2), x⟫_ℝ = 0 := by
      have h : ⟪unitChain ex2Path5 1 (ex2Path5Equiv1 2), x⟫_ℝ * r 3 = 0 := by
        rw [ha1] at hc2; linarith
      exact (mul_eq_zero.mp h).resolve_right (hr 3)
    have ha3 : ⟪unitChain ex2Path5 1 (ex2Path5Equiv1 3), x⟫_ℝ = 0 := by
      have h : ⟪unitChain ex2Path5 1 (ex2Path5Equiv1 3), x⟫_ℝ * r 4 = 0 := by
        rw [ha2] at hc3; linarith
      exact (mul_eq_zero.mp h).resolve_right (hr 4)
    simp only [Fin.sum_univ_four, ha0, ha1, ha2, ha3, zero_smul, add_zero]
    exact Submodule.zero_mem _
  simp only [hodgeLaplacianEigenvalues_def]
  rw [prod_pos_eigenvalues_eq_det_of_ker_eq_bot (isSymmetric_hodgeLaplacian ex2Path5 r 1 1)
    (inner_hodgeLaplacian_nonneg ex2Path5 r 1 1) hker,
    det_eq_det_inner_gram ex2Path5 1 ex2Path5Equiv1 (hodgeLaplacian ex2Path5 r 1 1)]
  have hgram : (Matrix.of fun i j : Fin 4 ↦
      ⟪unitChain ex2Path5 1 (ex2Path5Equiv1 i),
        hodgeLaplacian ex2Path5 r 1 1 (unitChain ex2Path5 1 (ex2Path5Equiv1 j))⟫_ℝ).det =
      (r 1 * r 2 * r 3) ^ 2 * (∑ i : Fin 5, (r i) ^ 2) := by
    rw [Matrix.det_fin_four]
    simp only [Matrix.of_apply]
    have hE : ∀ i j : Fin 4,
        ⟪unitChain ex2Path5 1 (ex2Path5Equiv1 i),
          hodgeLaplacian ex2Path5 r 1 1 (unitChain ex2Path5 1 (ex2Path5Equiv1 j))⟫_ℝ =
          ⟪subcomplexBoundaryInner ex2Path5 r 1 0 (b1 i),
            subcomplexBoundaryInner ex2Path5 r 1 0 (b1 j)⟫_ℝ :=
      fun i j ↦ inner_hodgeLaplacian_one_eq_of_isEmpty ex2Path5 r hEmpty2 (b1 i) (b1 j)
    simp only [hE, hd0.1, hd0.2.1, hd0.2.2.1, hd0.2.2.2, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hb0_orth, Fin.reduceEq, ↓reduceIte,
      Fin.sum_univ_five]
    ring
  rw [hgram, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Equivalent 5-vertex alternating-product expression for `Example~\ref{ex-2}` (1), repairing the
4-vertex index bounds of `main.tex` line 909. -/
theorem weightedAnalyticTorsion_ex2Path5_eq_sum_formula (f g : Fin 5 → ℝ)
    (hf : ∀ i : Fin 5, f i ≠ 0) (hg : ∀ i : Fin 5, g i ≠ 0) :
    weightedAnalyticTorsion ex2Path5 f g =
      (1 / Real.sqrt (∑ i : Fin 5, (f i / g i) ^ 2)) *
        |∑ k : Fin 5, (f k / g k) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ (j : ℕ) < (k : ℕ)),
            f j.succ / g j.succ) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ (k : ℕ) ≤ (j : ℕ)),
            f j.castSucc / g j.castSucc)| := by
  rw [weightedAnalyticTorsion_ex2Path5 f g hf hg]
  let r : Fin 5 → ℝ := fun i ↦ f i / g i
  let S : ℝ := ∑ i : Fin 5, (r i) ^ 2
  have hr0 : r 0 ≠ 0 := div_ne_zero (hf 0) (hg 0)
  have hSpos : 0 < S := by
    have h0 : 0 < (r 0) ^ 2 := sq_pos_of_ne_zero hr0
    have hsum : S = (r 0) ^ 2 + (r 1) ^ 2 + (r 2) ^ 2 + (r 3) ^ 2 + (r 4) ^ 2 :=
      Fin.sum_univ_five _
    nlinarith [sq_nonneg (r 1), sq_nonneg (r 2), sq_nonneg (r 3), sq_nonneg (r 4)]
  have hprod_sum :
      ∑ k : Fin 5, r k *
          (∏ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ (j : ℕ) < (k : ℕ)), r j.succ) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ (k : ℕ) ≤ (j : ℕ)), r j.castSucc) =
        (r 1 * r 2 * r 3) * S := by
    rw [Fin.sum_univ_five]
    have hv0 : ((0 : Fin 5) : ℕ) = 0 := rfl
    have hv1 : ((1 : Fin 5) : ℕ) = 1 := rfl
    have hv2 : ((2 : Fin 5) : ℕ) = 2 := rfl
    have hv3 : ((3 : Fin 5) : ℕ) = 3 := rfl
    have hv4 : ((4 : Fin 5) : ℕ) = 4 := rfl
    have h0l : Finset.univ.filter (fun j : Fin 4 ↦ (j : ℕ) < 0) = ∅ := by decide
    have h0r : Finset.univ.filter (fun j : Fin 4 ↦ 0 ≤ (j : ℕ)) = {0, 1, 2, 3} := by decide
    have h1l : Finset.univ.filter (fun j : Fin 4 ↦ (j : ℕ) < 1) = {0} := by decide
    have h1r : Finset.univ.filter (fun j : Fin 4 ↦ 1 ≤ (j : ℕ)) = {1, 2, 3} := by decide
    have h2l : Finset.univ.filter (fun j : Fin 4 ↦ (j : ℕ) < 2) = {0, 1} := by decide
    have h2r : Finset.univ.filter (fun j : Fin 4 ↦ 2 ≤ (j : ℕ)) = {2, 3} := by decide
    have h3l : Finset.univ.filter (fun j : Fin 4 ↦ (j : ℕ) < 3) = {0, 1, 2} := by decide
    have h3r : Finset.univ.filter (fun j : Fin 4 ↦ 3 ≤ (j : ℕ)) = {3} := by decide
    have h4l : Finset.univ.filter (fun j : Fin 4 ↦ (j : ℕ) < 4) = {0, 1, 2, 3} := by decide
    have h4r : Finset.univ.filter (fun j : Fin 4 ↦ 4 ≤ (j : ℕ)) = ∅ := by decide
    change _ = (r 1 * r 2 * r 3) * S
    rw [hv0, hv1, hv2, hv3, hv4, h0l, h0r, h1l, h1r, h2l, h2r, h3l, h3r, h4l, h4r]
    simp only [Finset.prod_empty, Finset.prod_singleton,
      Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
      Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2} : Finset (Fin 4)))]
    have hcs0 : (0 : Fin 4).castSucc = 0 := rfl
    have hcs1 : (1 : Fin 4).castSucc = 1 := rfl
    have hcs2 : (2 : Fin 4).castSucc = 2 := rfl
    have hcs3 : (3 : Fin 4).castSucc = 3 := rfl
    have hs0 : (0 : Fin 4).succ = 1 := rfl
    have hs1 : (1 : Fin 4).succ = 2 := rfl
    have hs2 : (2 : Fin 4).succ = 3 := rfl
    have hs3 : (3 : Fin 4).succ = 4 := rfl
    rw [hcs0, hcs1, hcs2, hcs3, hs0, hs1, hs2, hs3]
    dsimp only [S]
    rw [Fin.sum_univ_five]
    ring
  change |r 1 * r 2 * r 3| * Real.sqrt S =
    (1 / Real.sqrt S) * |∑ k : Fin 5, r k *
      (∏ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ (j : ℕ) < (k : ℕ)), r j.succ) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin 4 ↦ (k : ℕ) ≤ (j : ℕ)), r j.castSucc)|
  rw [hprod_sum, abs_mul (r 1 * r 2 * r 3) S, abs_of_pos hSpos]
  have hsq_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hSpos
  calc |r 1 * r 2 * r 3| * Real.sqrt S
      = (1 / Real.sqrt S) * (|r 1 * r 2 * r 3| * (Real.sqrt S * Real.sqrt S)) := by
          field_simp [hsq_pos.ne']
    _ = (1 / Real.sqrt S) * (|r 1 * r 2 * r 3| * S) := by rw [Real.mul_self_sqrt hSpos.le]

/-- Erratum 3 counterexample (`Example~\ref{ex-2}` (1), `main.tex` line 909): for `f ≡ 1, g ≡ 1`
on `ex2Path5`, `T(P_5, 1, 1) = √5 ≠ 2`. -/
theorem erratum_ex2Path5_counterexample :
    ∃ f g : Fin 5 → ℝ,
      (∀ i : Fin 5, f i ≠ 0) ∧ (∀ i : Fin 5, g i ≠ 0) ∧
      weightedAnalyticTorsion ex2Path5 f g ≠
        (1 / Real.sqrt (∑ i : Fin 4, (f i.castSucc / g i.castSucc) ^ 2)) *
          |∑ k : Fin 4, (f k.castSucc / g k.castSucc) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (j : ℕ) < (k : ℕ)),
              f j.succ.castSucc / g j.succ.castSucc) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (k : ℕ) ≤ (j : ℕ)),
              f j.castSucc.castSucc / g j.castSucc.castSucc)| := by
  let f : Fin 5 → ℝ := fun _ ↦ 1
  let g : Fin 5 → ℝ := fun _ ↦ 1
  refine ⟨f, g, fun _ ↦ one_ne_zero, fun _ ↦ one_ne_zero, ?_⟩
  rw [weightedAnalyticTorsion_ex2Path5 f g (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)]
  have hlhs : |(f 1 / g 1) * (f 2 / g 2) * (f 3 / g 3)| *
      Real.sqrt (∑ i : Fin 5, (f i / g i) ^ 2) = Real.sqrt 5 := by
    rw [Fin.sum_univ_five]
    norm_num [f, g]
  have hrhs1 : ∑ i : Fin 4, (f i.castSucc / g i.castSucc) ^ 2 = 4 := by
    rw [Fin.sum_univ_four]
    norm_num [f, g]
  have hrhs2 :
      (∑ k : Fin 4, (f k.castSucc / g k.castSucc) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (j : ℕ) < (k : ℕ)),
          f j.succ.castSucc / g j.succ.castSucc) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (k : ℕ) ≤ (j : ℕ)),
          f j.castSucc.castSucc / g j.castSucc.castSucc)) = 4 := by
    simp [f, g]
  rw [hlhs, hrhs1, hrhs2]
  have h2 : (1 / Real.sqrt 4) * |(4 : ℝ)| = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [h2]
  intro h
  have hsq := congrArg (fun t ↦ t ^ 2) h
  norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hsq

/-- Complete graph `K_4` on `{0, 1, 2, 3}` in `Fin 5` (`` (2)). -/
def ex2TetraSkeleton : PreAbstractSimplicialComplex (Fin 5) where
  faces := {σ : Finset (Fin 5) | σ.Nonempty ∧ σ ⊆ {0, 1, 2, 3} ∧ σ.card ≤ 2}
  isRelLowerSet_faces _ hσ := ⟨hσ.1, fun _ hτσ hτne ↦
    ⟨hτne, hτσ.trans hσ.2.1, (Finset.card_le_card hτσ).trans hσ.2.2⟩⟩

private theorem fin5_subset_0123_cases {σ : Finset (Fin 5)} (hne : σ.Nonempty)
    (hsub : σ ⊆ {0, 1, 2, 3}) (hle : σ.card ≤ 2) :
    (σ.card = 1 ∧ (σ = {0} ∨ σ = {1} ∨ σ = {2} ∨ σ = {3})) ∨
      (σ.card = 2 ∧ (σ = {0, 1} ∨ σ = {0, 2} ∨ σ = {0, 3} ∨
        σ = {1, 2} ∨ σ = {1, 3} ∨ σ = {2, 3})) := by
  have hpos : 0 < σ.card := Finset.card_pos.mpr hne
  have hmem_elt : ∀ x ∈ σ, x = (0 : Fin 5) ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
    intro x hx
    have := hsub hx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  rcases Nat.lt_trichotomy σ.card 2 with h1 | h2 | h3
  · have hc1 : σ.card = 1 := by omega
    left
    refine ⟨hc1, ?_⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1
    rcases hmem_elt x (Finset.mem_singleton_self x) with rfl | rfl | rfl | rfl <;> simp
  · right
    refine ⟨h2, ?_⟩
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
    rcases hmem_elt x (by simp) with rfl | rfl | rfl | rfl <;>
      rcases hmem_elt y (by simp) with rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl (Finset.pair_comm 1 0)
    · exact absurd rfl hxy
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inl (Finset.pair_comm 2 0))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.pair_comm 2 1))))
    · exact absurd rfl hxy
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact Or.inr (Or.inr (Or.inl (Finset.pair_comm 3 0)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.pair_comm 3 1)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.pair_comm 3 2)))))
    · exact absurd rfl hxy
  · omega

private def ex2TetraEquiv0 :
    Fin 4 ≃ Simplex (nonvanishingSubcomplex ex2TetraSkeleton 1) 0 where
  toFun i := ⟨⟨{i.castSucc}, mem_nonvanishingSubcomplex_iff.mpr
    ⟨⟨Finset.singleton_nonempty _, by fin_cases i <;> decide, by simp⟩, by simp⟩⟩, by simp⟩
  invFun s :=
    if s.1.1 = {0} then 0 else if s.1.1 = {1} then 1 else if s.1.1 = {2} then 2 else 3
  left_inv i := by fin_cases i <;> decide
  right_inv s := by
    have hs := (mem_nonvanishingSubcomplex_iff.mp s.1.2).1
    have hcard := s.2
    rcases fin5_subset_0123_cases hs.1 hs.2.1 hs.2.2 with ⟨_, h1⟩ | ⟨hc, _⟩
    · rcases h1 with h | h | h | h
      · exact Simplex.ext (by simp [h])
      · exact Simplex.ext (by simp [h, show ({1} : Finset (Fin 5)) ≠ {0} by decide])
      · exact Simplex.ext (by simp [h, show ({2} : Finset (Fin 5)) ≠ {0} by decide,
          show ({2} : Finset (Fin 5)) ≠ {1} by decide])
      · exact Simplex.ext (by simp [h, show ({3} : Finset (Fin 5)) ≠ {0} by decide,
          show ({3} : Finset (Fin 5)) ≠ {1} by decide,
          show ({3} : Finset (Fin 5)) ≠ {2} by decide])
    · omega

private def ex2TetraEquiv1 :
    Fin 6 ≃ Simplex (nonvanishingSubcomplex ex2TetraSkeleton 1) 1 where
  toFun
    | 0 => ⟨⟨{0, 1}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨by decide, by decide, by decide⟩, by simp⟩⟩, by decide⟩
    | 1 => ⟨⟨{0, 2}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨by decide, by decide, by decide⟩, by simp⟩⟩, by decide⟩
    | 2 => ⟨⟨{0, 3}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨by decide, by decide, by decide⟩, by simp⟩⟩, by decide⟩
    | 3 => ⟨⟨{1, 2}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨by decide, by decide, by decide⟩, by simp⟩⟩, by decide⟩
    | 4 => ⟨⟨{1, 3}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨by decide, by decide, by decide⟩, by simp⟩⟩, by decide⟩
    | 5 => ⟨⟨{2, 3}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨by decide, by decide, by decide⟩, by simp⟩⟩, by decide⟩
  invFun s :=
    if s.1.1 = {0, 1} then 0
    else if s.1.1 = {0, 2} then 1
    else if s.1.1 = {0, 3} then 2
    else if s.1.1 = {1, 2} then 3
    else if s.1.1 = {1, 3} then 4
    else 5
  left_inv i := by fin_cases i <;> decide
  right_inv s := by
    have hs := (mem_nonvanishingSubcomplex_iff.mp s.1.2).1
    have hcard := s.2
    rcases fin5_subset_0123_cases hs.1 hs.2.1 hs.2.2 with ⟨hc, _⟩ | ⟨_, h2⟩
    · omega
    · rcases h2 with h | h | h | h | h | h
      · exact Simplex.ext (by simp [h])
      · exact Simplex.ext (by simp [h, show ({0, 2} : Finset (Fin 5)) ≠ {0, 1} by decide])
      · exact Simplex.ext (by simp [h, show ({0, 3} : Finset (Fin 5)) ≠ {0, 1} by decide,
          show ({0, 3} : Finset (Fin 5)) ≠ {0, 2} by decide])
      · exact Simplex.ext (by simp [h, show ({1, 2} : Finset (Fin 5)) ≠ {0, 1} by decide,
          show ({1, 2} : Finset (Fin 5)) ≠ {0, 2} by decide,
          show ({1, 2} : Finset (Fin 5)) ≠ {0, 3} by decide])
      · exact Simplex.ext (by simp [h, show ({1, 3} : Finset (Fin 5)) ≠ {0, 1} by decide,
          show ({1, 3} : Finset (Fin 5)) ≠ {0, 2} by decide,
          show ({1, 3} : Finset (Fin 5)) ≠ {0, 3} by decide,
          show ({1, 3} : Finset (Fin 5)) ≠ {1, 2} by decide])
      · exact Simplex.ext (by simp [h, show ({2, 3} : Finset (Fin 5)) ≠ {0, 1} by decide,
          show ({2, 3} : Finset (Fin 5)) ≠ {0, 2} by decide,
          show ({2, 3} : Finset (Fin 5)) ≠ {0, 3} by decide,
          show ({2, 3} : Finset (Fin 5)) ≠ {1, 2} by decide,
          show ({2, 3} : Finset (Fin 5)) ≠ {1, 3} by decide])

/-- Sharp repair for `Example~\ref{ex-2}` (2) (`main.tex` lines 912–952): the true weighted
analytic torsion of the 4-vertex complete graph `ex2TetraSkeleton` is
`(∑_{i=0}^3 (f(v_i) / g(v_i))^2) ^ (3 / 2)`, rather than the `P_4` path formula. -/
theorem weightedAnalyticTorsion_ex2TetraSkeleton (f g : Fin 5 → ℝ)
    (hf : ∀ i : Fin 5, f i ≠ 0) (hg : ∀ i : Fin 5, g i ≠ 0) :
    weightedAnalyticTorsion ex2TetraSkeleton f g =
      (∑ i : Fin 4, (f i.castSucc / g i.castSucc) ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [weightedAnalyticTorsion_eq_div_one,
    nonvanishingSubcomplex_eq_self_of_nonvanishing ex2TetraSkeleton hg]
  let r : Fin 5 → ℝ := fun i ↦ f i / g i
  let S : ℝ := (r 0) ^ 2 + (r 1) ^ 2 + (r 2) ^ 2 + (r 3) ^ 2
  have hr0 : r 0 ≠ 0 := div_ne_zero (hf 0) (hg 0)
  have hSpos : 0 < S := by
    nlinarith [sq_pos_of_ne_zero hr0, sq_nonneg (r 1), sq_nonneg (r 2), sq_nonneg (r 3)]
  have hEmpty2 : IsEmpty (Simplex (nonvanishingSubcomplex ex2TetraSkeleton 1) 2) := ⟨fun σ ↦ by
    have hle := (mem_nonvanishingSubcomplex_iff.mp σ.1.2).1.2.2
    have h3 := σ.2
    omega⟩
  rw [weightedAnalyticTorsion_eq_sqrt_prod_pos_eigenvalues_zero ex2TetraSkeleton r 1 hEmpty2]
  let b0 : Fin 4 → WeightedChainInnerSpace ex2TetraSkeleton (1 : Fin 5 → ℝ) 0 :=
    fun i ↦ unitChain ex2TetraSkeleton 0 (ex2TetraEquiv0 i)
  let b1 : Fin 6 → WeightedChainInnerSpace ex2TetraSkeleton (1 : Fin 5 → ℝ) 1 :=
    fun k ↦ unitChain ex2TetraSkeleton 1 (ex2TetraEquiv1 k)
  have hb0_orth : ∀ i j : Fin 4, ⟪b0 i, b0 j⟫_ℝ = if i = j then 1 else 0 := by
    intro i j; dsimp only [b0]; rw [inner_unitChain]; fin_cases i <;> fin_cases j <;> simp
  have hd0 : subcomplexBoundaryInner ex2TetraSkeleton r 1 0 (b1 0) = r 0 • b0 1 - r 1 • b0 0 ∧
      subcomplexBoundaryInner ex2TetraSkeleton r 1 0 (b1 1) = r 0 • b0 2 - r 2 • b0 0 ∧
      subcomplexBoundaryInner ex2TetraSkeleton r 1 0 (b1 2) = r 0 • b0 3 - r 3 • b0 0 ∧
      subcomplexBoundaryInner ex2TetraSkeleton r 1 0 (b1 3) = r 1 • b0 2 - r 2 • b0 1 ∧
      subcomplexBoundaryInner ex2TetraSkeleton r 1 0 (b1 4) = r 1 • b0 3 - r 3 • b0 1 ∧
      subcomplexBoundaryInner ex2TetraSkeleton r 1 0 (b1 5) = r 2 • b0 3 - r 3 • b0 2 := by
    have hp0 := simplex_face_pair (ex2TetraEquiv1 0) (by decide : (0 : Fin 5) < 1) rfl
    have hp1 := simplex_face_pair (ex2TetraEquiv1 1) (by decide : (0 : Fin 5) < 2) rfl
    have hp2 := simplex_face_pair (ex2TetraEquiv1 2) (by decide : (0 : Fin 5) < 3) rfl
    have hp3 := simplex_face_pair (ex2TetraEquiv1 3) (by decide : (1 : Fin 5) < 2) rfl
    have hp4 := simplex_face_pair (ex2TetraEquiv1 4) (by decide : (1 : Fin 5) < 3) rfl
    have hp5 := simplex_face_pair (ex2TetraEquiv1 5) (by decide : (2 : Fin 5) < 3) rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [b1]; rw [subcomplexBoundaryInner_unitChain_edge, hp0.1, hp0.2.1]
      congr 1
      · congr 2; exact Simplex.ext hp0.2.2.1
      · congr 2; exact Simplex.ext hp0.2.2.2
    · dsimp only [b1]; rw [subcomplexBoundaryInner_unitChain_edge, hp1.1, hp1.2.1]
      congr 1
      · congr 2; exact Simplex.ext hp1.2.2.1
      · congr 2; exact Simplex.ext hp1.2.2.2
    · dsimp only [b1]; rw [subcomplexBoundaryInner_unitChain_edge, hp2.1, hp2.2.1]
      congr 1
      · congr 2; exact Simplex.ext hp2.2.2.1
      · congr 2; exact Simplex.ext hp2.2.2.2
    · dsimp only [b1]; rw [subcomplexBoundaryInner_unitChain_edge, hp3.1, hp3.2.1]
      congr 1
      · congr 2; exact Simplex.ext hp3.2.2.1
      · congr 2; exact Simplex.ext hp3.2.2.2
    · dsimp only [b1]; rw [subcomplexBoundaryInner_unitChain_edge, hp4.1, hp4.2.1]
      congr 1
      · congr 2; exact Simplex.ext hp4.2.2.1
      · congr 2; exact Simplex.ext hp4.2.2.2
    · dsimp only [b1]; rw [subcomplexBoundaryInner_unitChain_edge, hp5.1, hp5.2.1]
      congr 1
      · congr 2; exact Simplex.ext hp5.2.2.1
      · congr 2; exact Simplex.ext hp5.2.2.2
  have hLap : ∀ x : WeightedChainInnerSpace ex2TetraSkeleton (1 : Fin 5 → ℝ) 0,
      hodgeLaplacian ex2TetraSkeleton r 1 0 x =
        S • x -
          (r 0 * ⟪b0 0, x⟫_ℝ + r 1 * ⟪b0 1, x⟫_ℝ + r 2 * ⟪b0 2, x⟫_ℝ + r 3 * ⟪b0 3, x⟫_ℝ) •
            (r 0 • b0 0 + r 1 • b0 1 + r 2 • b0 2 + r 3 • b0 3) := by
    intro x
    rw [hodgeLaplacian_zero_apply_equiv ex2TetraSkeleton r ex2TetraEquiv1 x]
    change (∑ k : Fin 6, ⟪subcomplexBoundaryInner ex2TetraSkeleton r 1 0 (b1 k), x⟫_ℝ •
        subcomplexBoundaryInner ex2TetraSkeleton r 1 0 (b1 k)) = _
    rw [Fin.sum_univ_six, hd0.1, hd0.2.1, hd0.2.2.1, hd0.2.2.2.1, hd0.2.2.2.2.1, hd0.2.2.2.2.2]
    refine eq_of_inner_unitChain_eq ex2TetraSkeleton 0 fun σ ↦ ?_
    obtain ⟨j, rfl⟩ := ex2TetraEquiv0.surjective σ
    change ⟪b0 j, _⟫_ℝ = ⟪b0 j, _⟫_ℝ
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
    · simp only [inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, hb0_orth, Fin.reduceEq, ↓reduceIte]
      dsimp only [S]
      ring
  let u : Fin 4 → WeightedChainInnerSpace ex2TetraSkeleton (1 : Fin 5 → ℝ) 0 := fun i ↦
    match i with
    | 0 => r 0 • b0 0 + r 1 • b0 1 + r 2 • b0 2 + r 3 • b0 3
    | 1 => r 1 • b0 0 - r 0 • b0 1
    | 2 => r 2 • b0 0 - r 0 • b0 2
    | 3 => r 3 • b0 0 - r 0 • b0 3
  have hu0 : u 0 = r 0 • b0 0 + r 1 • b0 1 + r 2 • b0 2 + r 3 • b0 3 := rfl
  have hu1 : u 1 = r 1 • b0 0 - r 0 • b0 1 := rfl
  have hu2 : u 2 = r 2 • b0 0 - r 0 • b0 2 := rfl
  have hu3 : u 3 = r 3 • b0 0 - r 0 • b0 3 := rfl
  have hu_li : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_four, hu0, hu1, hu2, hu3] at hc
    have h0 := congrArg (fun v ↦ ⟪b0 0, v⟫_ℝ) hc
    have h1 := congrArg (fun v ↦ ⟪b0 1, v⟫_ℝ) hc
    have h2 := congrArg (fun v ↦ ⟪b0 2, v⟫_ℝ) hc
    have h3 := congrArg (fun v ↦ ⟪b0 3, v⟫_ℝ) hc
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, inner_zero_right,
      hb0_orth, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
      sub_zero, zero_sub] at h0 h1 h2 h3
    have hS0 : c 0 * S = 0 := by
      calc c 0 * S = (c 0 * r 0 + c 1 * r 1 + c 2 * r 2 + c 3 * r 3) * r 0 +
              (c 0 * r 1 + c 1 * -r 0) * r 1 + (c 0 * r 2 + c 2 * -r 0) * r 2 +
              (c 0 * r 3 + c 3 * -r 0) * r 3 := by
            dsimp only [S]; ring
        _ = 0 := by rw [h0, h1, h2, h3]; ring
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hS0).resolve_right hSpos.ne'
    have hc1 : c 1 = 0 := by
      rw [hc0, zero_mul, zero_add, mul_neg] at h1
      exact (mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_right hr0
    have hc2 : c 2 = 0 := by
      rw [hc0, zero_mul, zero_add, mul_neg] at h2
      exact (mul_eq_zero.mp (neg_eq_zero.mp h2)).resolve_right hr0
    have hc3 : c 3 = 0 := by
      rw [hc0, zero_mul, zero_add, mul_neg] at h3
      exact (mul_eq_zero.mp (neg_eq_zero.mp h3)).resolve_right hr0
    intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> assumption
  have hcard : Fintype.card (Fin 4) =
      Module.finrank ℝ (WeightedChainInnerSpace ex2TetraSkeleton (1 : Fin 5 → ℝ) 0) := by
    rw [card_subcomplex_simplex_finrank ex2TetraSkeleton 0 4 ex2TetraEquiv0, Fintype.card_fin]
  let Bu := basisOfLinearIndependentOfCardEqFinrank hu_li hcard
  let d : Fin 4 → ℝ := fun i ↦ if i = 0 then 0 else S
  have hdiag : ∀ i : Fin 4,
      hodgeLaplacian ex2TetraSkeleton r 1 0 (Bu i) = d i • Bu i := by
    intro i
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [hu0, hLap]
      simp only [d, ↓reduceIte, zero_smul, inner_add_right, real_inner_smul_right, hb0_orth,
        Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add]
      dsimp only [S]
      module
    · have hz1 : r 0 * ⟪b0 0, u 1⟫_ℝ + r 1 * ⟪b0 1, u 1⟫_ℝ +
          r 2 * ⟪b0 2, u 1⟫_ℝ + r 3 * ⟪b0 3, u 1⟫_ℝ = 0 := by
        simp only [hu1, inner_sub_right, real_inner_smul_right, hb0_orth, Fin.reduceEq, ↓reduceIte]
        ring
      rw [hu1, hLap, ← hu1, hz1, zero_smul, sub_zero]
      simp [d]
    · have hz2 : r 0 * ⟪b0 0, u 2⟫_ℝ + r 1 * ⟪b0 1, u 2⟫_ℝ +
          r 2 * ⟪b0 2, u 2⟫_ℝ + r 3 * ⟪b0 3, u 2⟫_ℝ = 0 := by
        simp only [hu2, inner_sub_right, real_inner_smul_right, hb0_orth, Fin.reduceEq, ↓reduceIte]
        ring
      rw [hu2, hLap, ← hu2, hz2, zero_smul, sub_zero]
      simp [d]
    · have hz3 : r 0 * ⟪b0 0, u 3⟫_ℝ + r 1 * ⟪b0 1, u 3⟫_ℝ +
          r 2 * ⟪b0 2, u 3⟫_ℝ + r 3 * ⟪b0 3, u 3⟫_ℝ = 0 := by
        simp only [hu3, inner_sub_right, real_inner_smul_right, hb0_orth, Fin.reduceEq, ↓reduceIte]
        ring
      rw [hu3, hLap, ← hu3, hz3, zero_smul, sub_zero]
      simp [d]
  simp only [hodgeLaplacianEigenvalues_def]
  rw [prod_pos_eigenvalues_of_basis_eigenvector
    (isSymmetric_hodgeLaplacian ex2TetraSkeleton r 1 0) Bu d hdiag]
  have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ 0 < d i) = {1, 2, 3} := by
    ext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [d, hSpos]
  rw [hfilt, Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]
  have hd123 : d 1 * (d 2 * d 3) = S ^ (3 : ℕ) := by
    have h1 : d 1 = S := by simp [d]
    have h2 : d 2 = S := by simp [d]
    have h3 : d 3 = S := by simp [d]
    rw [h1, h2, h3]
    ring
  rw [hd123, Real.sqrt_eq_rpow, ← Real.rpow_natCast S 3, ← Real.rpow_mul hSpos.le]
  have hsum : ∑ i : Fin 4, (f i.castSucc / g i.castSucc) ^ 2 = S := by
    rw [Fin.sum_univ_four]
    rfl
  rw [hsum]
  norm_num

/-- Erratum 4 counterexample (`Example~\ref{ex-2}` (2), `main.tex` lines 935–951): for
`f ≡ 1, g ≡ 1` on `ex2TetraSkeleton`, `T(K_4, 1, 1) = 8 ≠ 2`. -/
theorem erratum_ex2TetraSkeleton_counterexample :
    ∃ f g : Fin 5 → ℝ,
      (∀ i : Fin 5, f i ≠ 0) ∧ (∀ i : Fin 5, g i ≠ 0) ∧
      weightedAnalyticTorsion ex2TetraSkeleton f g ≠
        (1 / Real.sqrt (∑ i : Fin 4, (f i.castSucc / g i.castSucc) ^ 2)) *
          |∑ k : Fin 4, (f k.castSucc / g k.castSucc) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (j : ℕ) < (k : ℕ)),
              f j.succ.castSucc / g j.succ.castSucc) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (k : ℕ) ≤ (j : ℕ)),
              f j.castSucc.castSucc / g j.castSucc.castSucc)| := by
  let f : Fin 5 → ℝ := fun _ ↦ 1
  let g : Fin 5 → ℝ := fun _ ↦ 1
  refine ⟨f, g, fun _ ↦ one_ne_zero, fun _ ↦ one_ne_zero, ?_⟩
  rw [weightedAnalyticTorsion_ex2TetraSkeleton f g (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)]
  have hS : ∑ i : Fin 4, (f i.castSucc / g i.castSucc) ^ 2 = 4 := by
    rw [Fin.sum_univ_four]
    norm_num [f, g]
  have hrhs :
      (∑ k : Fin 4, (f k.castSucc / g k.castSucc) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (j : ℕ) < (k : ℕ)),
          f j.succ.castSucc / g j.succ.castSucc) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ (k : ℕ) ≤ (j : ℕ)),
          f j.castSucc.castSucc / g j.castSucc.castSucc)) = 4 := by
    simp [f, g]
  rw [hS, hrhs]
  have hlhs : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : (1 / Real.sqrt 4) * |(4 : ℝ)| = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hlhs, h2]
  norm_num

/-- Star graph `K_{1,4}` centered at `0` in `Fin 5` (`` (3)). -/
def ex2Star4 : PreAbstractSimplicialComplex (Fin 5) where
  faces := {σ : Finset (Fin 5) | σ.Nonempty ∧
    (σ.card = 1 ∨ σ = {0, 1} ∨ σ = {0, 2} ∨ σ = {0, 3} ∨ σ = {0, 4})}
  isRelLowerSet_faces := by
    intro σ hσ
    refine ⟨hσ.1, fun τ hτσ hτne ↦ ⟨hτne, ?_⟩⟩
    rcases Nat.lt_trichotomy τ.card 2 with h1 | h2 | h3
    · exact Or.inl (by have := Finset.card_pos.mpr hτne; omega)
    · have hle : σ.card ≤ 2 := by
        rcases hσ.2 with hc | rfl | rfl | rfl | rfl
        · omega
        all_goals decide
      have hcard := Finset.card_le_card hτσ
      have heq : τ = σ := Finset.eq_of_subset_of_card_le hτσ (by omega)
      subst heq
      exact hσ.2
    · have hle : σ.card ≤ 2 := by
        rcases hσ.2 with hc | rfl | rfl | rfl | rfl
        · omega
        all_goals decide
      have hcard := Finset.card_le_card hτσ
      omega

private def ex2Star4Equiv1 :
    Fin 4 ≃ Simplex (nonvanishingSubcomplex ex2Star4 1) 1 where
  toFun
    | 0 => ⟨⟨{0, 1}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨by decide, by decide⟩, by simp⟩⟩, by decide⟩
    | 1 => ⟨⟨{0, 2}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨by decide, by decide⟩, by simp⟩⟩, by decide⟩
    | 2 => ⟨⟨{0, 3}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨by decide, by decide⟩, by simp⟩⟩, by decide⟩
    | 3 => ⟨⟨{0, 4}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨by decide, by decide⟩, by simp⟩⟩, by decide⟩
  invFun s :=
    if s.1.1 = {0, 1} then 0
    else if s.1.1 = {0, 2} then 1
    else if s.1.1 = {0, 3} then 2
    else 3
  left_inv i := by fin_cases i <;> decide
  right_inv s := by
    have hcases := (mem_nonvanishingSubcomplex_iff.mp s.1.2).1.2
    have hcard := s.2
    rcases hcases with h1 | h | h | h | h
    · omega
    · exact Simplex.ext (by simp [h])
    · exact Simplex.ext (by simp [h, show ({0, 2} : Finset (Fin 5)) ≠ {0, 1} by decide])
    · exact Simplex.ext (by simp [h, show ({0, 3} : Finset (Fin 5)) ≠ {0, 1} by decide,
        show ({0, 3} : Finset (Fin 5)) ≠ {0, 2} by decide])
    · exact Simplex.ext (by simp [h, show ({0, 4} : Finset (Fin 5)) ≠ {0, 1} by decide,
        show ({0, 4} : Finset (Fin 5)) ≠ {0, 2} by decide,
        show ({0, 4} : Finset (Fin 5)) ≠ {0, 3} by decide])

/-- Sharp repair for `Example~\ref{ex-2}` (3) (`main.tex` lines 986 & 994): for the star graph
`ex2Star4`, `T(M, f, g) = |f(v_0) / g(v_0)|^3 √(∑_{i=0}^4 (f(v_i) / g(v_i))^2)`. -/
theorem weightedAnalyticTorsion_ex2Star4 (f g : Fin 5 → ℝ)
    (hf : ∀ i : Fin 5, f i ≠ 0) (hg : ∀ i : Fin 5, g i ≠ 0) :
    weightedAnalyticTorsion ex2Star4 f g =
      |f 0 / g 0| ^ 3 * Real.sqrt (∑ i : Fin 5, (f i / g i) ^ 2) := by
  rw [weightedAnalyticTorsion_eq_div_one,
    nonvanishingSubcomplex_eq_self_of_nonvanishing ex2Star4 hg]
  let r : Fin 5 → ℝ := fun i ↦ f i / g i
  have hr : ∀ i : Fin 5, r i ≠ 0 := fun i ↦ div_ne_zero (hf i) (hg i)
  have hEmpty2 : IsEmpty (Simplex (nonvanishingSubcomplex ex2Star4 1) 2) := ⟨fun σ ↦ by
    have hle : σ.1.1.card ≤ 2 := by
      rcases (mem_nonvanishingSubcomplex_iff.mp σ.1.2).1.2 with hc | h | h | h | h
      · omega
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
    have h3 := σ.2
    omega⟩
  rw [weightedAnalyticTorsion_eq_sqrt_prod_pos_eigenvalues_one ex2Star4 r 1 hEmpty2]
  let b0 : Fin 5 → WeightedChainInnerSpace ex2Star4 (1 : Fin 5 → ℝ) 0 := fun i ↦
    unitChain ex2Star4 0
      ⟨⟨{i}, mem_nonvanishingSubcomplex_iff.mpr
        ⟨⟨Finset.singleton_nonempty _, Or.inl (by simp)⟩, by simp⟩⟩, by simp⟩
  let b1 : Fin 4 → WeightedChainInnerSpace ex2Star4 (1 : Fin 5 → ℝ) 1 :=
    fun k ↦ unitChain ex2Star4 1 (ex2Star4Equiv1 k)
  have hb0_orth : ∀ i j : Fin 5, ⟪b0 i, b0 j⟫_ℝ = if i = j then 1 else 0 := by
    intro i j; dsimp only [b0]; rw [inner_unitChain]; fin_cases i <;> fin_cases j <;> simp
  have hd0 : subcomplexBoundaryInner ex2Star4 r 1 0 (b1 0) = r 0 • b0 1 - r 1 • b0 0 ∧
      subcomplexBoundaryInner ex2Star4 r 1 0 (b1 1) = r 0 • b0 2 - r 2 • b0 0 ∧
      subcomplexBoundaryInner ex2Star4 r 1 0 (b1 2) = r 0 • b0 3 - r 3 • b0 0 ∧
      subcomplexBoundaryInner ex2Star4 r 1 0 (b1 3) = r 0 • b0 4 - r 4 • b0 0 := by
    have hp0 := simplex_face_pair (ex2Star4Equiv1 0) (by decide : (0 : Fin 5) < 1) rfl
    have hp1 := simplex_face_pair (ex2Star4Equiv1 1) (by decide : (0 : Fin 5) < 2) rfl
    have hp2 := simplex_face_pair (ex2Star4Equiv1 2) (by decide : (0 : Fin 5) < 3) rfl
    have hp3 := simplex_face_pair (ex2Star4Equiv1 3) (by decide : (0 : Fin 5) < 4) rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [b1]; rw [subcomplexBoundaryInner_unitChain_edge, hp0.1, hp0.2.1]
      congr 1
      · congr 2; exact Simplex.ext hp0.2.2.1
      · congr 2; exact Simplex.ext hp0.2.2.2
    · dsimp only [b1]; rw [subcomplexBoundaryInner_unitChain_edge, hp1.1, hp1.2.1]
      congr 1
      · congr 2; exact Simplex.ext hp1.2.2.1
      · congr 2; exact Simplex.ext hp1.2.2.2
    · dsimp only [b1]; rw [subcomplexBoundaryInner_unitChain_edge, hp2.1, hp2.2.1]
      congr 1
      · congr 2; exact Simplex.ext hp2.2.2.1
      · congr 2; exact Simplex.ext hp2.2.2.2
    · dsimp only [b1]; rw [subcomplexBoundaryInner_unitChain_edge, hp3.1, hp3.2.1]
      congr 1
      · congr 2; exact Simplex.ext hp3.2.2.1
      · congr 2; exact Simplex.ext hp3.2.2.2
  have hker : LinearMap.ker (hodgeLaplacian ex2Star4 r 1 1) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have h0 : ⟪x, hodgeLaplacian ex2Star4 r 1 1 x⟫_ℝ = 0 := by rw [hx, inner_zero_right]
    rw [inner_hodgeLaplacian_one_eq_of_isEmpty ex2Star4 r hEmpty2, real_inner_self_eq_norm_sq,
      sq_eq_zero_iff, norm_eq_zero] at h0
    rw [expand_unitChain_equiv ex2Star4 1 ex2Star4Equiv1 x] at h0 ⊢
    change subcomplexBoundaryInner ex2Star4 r 1 0 (∑ i : Fin 4, _ • b1 i) = 0 at h0
    rw [Fin.sum_univ_four, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      hd0.1, hd0.2.1, hd0.2.2.1, hd0.2.2.2] at h0
    have hc1 := congrArg (fun v ↦ ⟪b0 1, v⟫_ℝ) h0
    have hc2 := congrArg (fun v ↦ ⟪b0 2, v⟫_ℝ) h0
    have hc3 := congrArg (fun v ↦ ⟪b0 3, v⟫_ℝ) h0
    have hc4 := congrArg (fun v ↦ ⟪b0 4, v⟫_ℝ) h0
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, inner_zero_right,
      hb0_orth, Fin.reduceEq, ↓reduceIte] at hc1 hc2 hc3 hc4
    ring_nf at hc1 hc2 hc3 hc4
    have ha0 : ⟪unitChain ex2Star4 1 (ex2Star4Equiv1 0), x⟫_ℝ = 0 := by
      have h : ⟪unitChain ex2Star4 1 (ex2Star4Equiv1 0), x⟫_ℝ * r 0 = 0 := by linarith
      exact (mul_eq_zero.mp h).resolve_right (hr 0)
    have ha1 : ⟪unitChain ex2Star4 1 (ex2Star4Equiv1 1), x⟫_ℝ = 0 := by
      have h : ⟪unitChain ex2Star4 1 (ex2Star4Equiv1 1), x⟫_ℝ * r 0 = 0 := by linarith
      exact (mul_eq_zero.mp h).resolve_right (hr 0)
    have ha2 : ⟪unitChain ex2Star4 1 (ex2Star4Equiv1 2), x⟫_ℝ = 0 := by
      have h : ⟪unitChain ex2Star4 1 (ex2Star4Equiv1 2), x⟫_ℝ * r 0 = 0 := by linarith
      exact (mul_eq_zero.mp h).resolve_right (hr 0)
    have ha3 : ⟪unitChain ex2Star4 1 (ex2Star4Equiv1 3), x⟫_ℝ = 0 := by
      have h : ⟪unitChain ex2Star4 1 (ex2Star4Equiv1 3), x⟫_ℝ * r 0 = 0 := by linarith
      exact (mul_eq_zero.mp h).resolve_right (hr 0)
    simp only [Fin.sum_univ_four, ha0, ha1, ha2, ha3, zero_smul, add_zero]
    exact Submodule.zero_mem _
  simp only [hodgeLaplacianEigenvalues_def]
  rw [prod_pos_eigenvalues_eq_det_of_ker_eq_bot (isSymmetric_hodgeLaplacian ex2Star4 r 1 1)
    (inner_hodgeLaplacian_nonneg ex2Star4 r 1 1) hker,
    det_eq_det_inner_gram ex2Star4 1 ex2Star4Equiv1 (hodgeLaplacian ex2Star4 r 1 1)]
  have hgram : (Matrix.of fun i j : Fin 4 ↦
      ⟪unitChain ex2Star4 1 (ex2Star4Equiv1 i),
        hodgeLaplacian ex2Star4 r 1 1 (unitChain ex2Star4 1 (ex2Star4Equiv1 j))⟫_ℝ).det =
      ((r 0) ^ 3) ^ 2 * (∑ i : Fin 5, (r i) ^ 2) := by
    rw [Matrix.det_fin_four]
    simp only [Matrix.of_apply]
    have hE : ∀ i j : Fin 4,
        ⟪unitChain ex2Star4 1 (ex2Star4Equiv1 i),
          hodgeLaplacian ex2Star4 r 1 1 (unitChain ex2Star4 1 (ex2Star4Equiv1 j))⟫_ℝ =
          ⟪subcomplexBoundaryInner ex2Star4 r 1 0 (b1 i),
            subcomplexBoundaryInner ex2Star4 r 1 0 (b1 j)⟫_ℝ :=
      fun i j ↦ inner_hodgeLaplacian_one_eq_of_isEmpty ex2Star4 r hEmpty2 (b1 i) (b1 j)
    simp only [hE, hd0.1, hd0.2.1, hd0.2.2.1, hd0.2.2.2, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hb0_orth, Fin.reduceEq, ↓reduceIte,
      Fin.sum_univ_five]
    ring
  rw [hgram, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_pow]

/-- Exact sign condition under which the paper's unsigned formula in `Example~\ref{ex-2}` (3)
holds (`main.tex` line 994): `0 < f(v_0) / g(v_0)`. -/
theorem weightedAnalyticTorsion_ex2Star4_eq_signed_iff (f g : Fin 5 → ℝ)
    (hf : ∀ i : Fin 5, f i ≠ 0) (hg : ∀ i : Fin 5, g i ≠ 0) :
    weightedAnalyticTorsion ex2Star4 f g =
        (f 0 / g 0) ^ 3 * Real.sqrt (∑ i : Fin 5, (f i / g i) ^ 2) ↔
      0 < f 0 / g 0 := by
  rw [weightedAnalyticTorsion_ex2Star4 f g hf hg]
  have hr0 : f 0 / g 0 ≠ 0 := div_ne_zero (hf 0) (hg 0)
  have hSpos : 0 < Real.sqrt (∑ i : Fin 5, (f i / g i) ^ 2) := by
    refine Real.sqrt_pos.mpr ?_
    rw [Fin.sum_univ_five]
    nlinarith [sq_pos_of_ne_zero hr0, sq_nonneg (f 1 / g 1), sq_nonneg (f 2 / g 2),
      sq_nonneg (f 3 / g 3), sq_nonneg (f 4 / g 4)]
  rw [mul_eq_mul_right_iff, or_iff_left hSpos.ne']
  constructor
  · intro h
    by_contra hle
    have hneg : f 0 / g 0 < 0 := lt_of_le_of_ne (not_lt.mp hle) hr0
    have hlhs : 0 < |f 0 / g 0| ^ 3 := pow_pos (abs_pos.mpr hr0) 3
    have hrhs : (f 0 / g 0) ^ 3 < 0 := Odd.pow_neg (by decide) hneg
    linarith
  · intro hpos
    rw [abs_of_pos hpos]

/-- Erratum 5 counterexample (`Example~\ref{ex-2}` (3), `main.tex` lines 986 & 994): taking
`f = (-1, 1, 1, 1, 1)` and `g ≡ 1` on `ex2Star4`, `T = √5 ≠ -√5`. -/
theorem erratum_ex2Star4_counterexample :
    ∃ f g : Fin 5 → ℝ,
      (∀ i : Fin 5, f i ≠ 0) ∧ (∀ i : Fin 5, g i ≠ 0) ∧
      weightedAnalyticTorsion ex2Star4 f g ≠
        (f 0 / g 0) ^ 3 * Real.sqrt (∑ i : Fin 5, (f i / g i) ^ 2) := by
  let f : Fin 5 → ℝ := fun i ↦ if i = 0 then -1 else 1
  let g : Fin 5 → ℝ := fun _ ↦ 1
  refine ⟨f, g, fun i ↦ by fin_cases i <;> norm_num [f], fun _ ↦ one_ne_zero, ?_⟩
  rw [ne_eq, weightedAnalyticTorsion_ex2Star4_eq_signed_iff f g
    (fun i ↦ by fin_cases i <;> norm_num [f]) (fun _ ↦ one_ne_zero)]
  norm_num [f, g]

end Example2

/-! ### 2. Joint non-vacuity of the main results -/

section JointNonVacuity

/-- Joint non-vacuity check verifying that all hypotheses of `Theorem~\ref{th-main}`,
`Proposition~\ref{pr-6.f}`, `Proposition~\ref{pr-3.v}`, `Proposition~\ref{pr-add}`,
`Theorem~\ref{pr-3.19.g}`, and `Theorem~\ref{th-isom}` hold jointly on a genuine simplicial
complex with degenerate vertex weight (`ex1SolidTriangle`, `g(3) = 0`), non-constant weights,
negative rescaling constant `c = -2`, and non-unit torsion. -/
theorem joint_nonvacuity_main_results :
    ∃ (K : PreAbstractSimplicialComplex (Fin 4)) (f g h : Fin 4 → ℝ) (c : ℝ),
      (∀ v : Fin 4, h v ≠ 0) ∧ c ≠ 0 ∧ (∀ v : Fin 4, g v ≠ 0 → f v ≠ 0) ∧
      weightedAnalyticTorsion K f g ≠ 1 ∧
      weightedAnalyticTorsion K (weightIndicator g * f * h) (weightIndicator f * g * h) =
        weightedAnalyticTorsion K (weightIndicator g * f) (weightIndicator f * g) ∧
      weightedAnalyticTorsion K (weightIndicator g * f) (c • (weightIndicator f * g)) =
        |c| ^ (weightedAlternatingBoundaryDim K (weightIndicator f * weightIndicator g)) *
          weightedAnalyticTorsion K (weightIndicator g * f) (weightIndicator f * g) ∧
      weightedAnalyticTorsion K (c • (weightIndicator g * f)) (weightIndicator f * g) =
        |c| ^ (-weightedAlternatingBoundaryDim K (weightIndicator f * weightIndicator g)) *
          weightedAnalyticTorsion K (weightIndicator g * f) (weightIndicator f * g) ∧
      weightedAnalyticTorsion K (h * f) (h * g) = weightedAnalyticTorsion K f g ∧
      weightedAnalyticTorsion K f (c • g) =
        |c| ^ (weightedAlternatingBoundaryDim K g) * weightedAnalyticTorsion K f g ∧
      weightedAnalyticTorsion K (c • f) g =
        |c| ^ (-weightedAlternatingBoundaryDim K g) * weightedAnalyticTorsion K f g ∧
      (weightedHomologyForm K f g 0).IsPosSemidef ∧
      ∃ e : WeightedHomology K f 0 ≃ₗ[ℝ] WeightedHomology K (f * h) 0,
        ∀ x y : WeightedHomology K f 0,
          weightedHomologyForm K (f * h) (g * h) 0 (e x) (e y) =
            weightedHomologyForm K f g 0 x y := by
  let K := ex1SolidTriangle
  let f : Fin 4 → ℝ := ![2, 2, 1, 5]
  let g : Fin 4 → ℝ := ![1, 2, 1, 0]
  let h : Fin 4 → ℝ := ![3, -1, 2, 7]
  let c : ℝ := -2
  have hh : ∀ v : Fin 4, h v ≠ 0 := fun v ↦ by fin_cases v <;> norm_num [h]
  have hc : c ≠ 0 := by norm_num [c]
  have hfg : ∀ v : Fin 4, g v ≠ 0 → f v ≠ 0 := fun v _ ↦ by fin_cases v <;> norm_num [f]
  have hf : ∀ v : Fin 4, f v ≠ 0 := fun v ↦ by fin_cases v <;> norm_num [f]
  have hT : weightedAnalyticTorsion K f g = Real.sqrt 6 := by
    rw [weightedAnalyticTorsion_ex1SolidTriangle f g hf (by norm_num [g]) (by norm_num [g])
      (by norm_num [g]) (by norm_num [g]), Fin.sum_univ_three]
    norm_num [f, g]
  refine ⟨K, f, g, h, c, hh, hc, hfg, ?_,
    weightedAnalyticTorsion_mul_indicator K f g hh,
    weightedAnalyticTorsion_indicator_smul_right K f g hc,
    weightedAnalyticTorsion_indicator_smul_left K f g hc,
    weightedAnalyticTorsion_mul_left K f g hh,
    weightedAnalyticTorsion_smul_right K f g hfg hc,
    weightedAnalyticTorsion_smul_left K f g hfg hc,
    isPosSemidef_weightedHomologyForm K f g 0,
    ⟨weightScaleHomologyEquiv K f h hh 0,
      weightedHomologyForm_weightScaleHomologyEquiv K f g h hh 0⟩⟩
  rw [hT]
  intro h1
  have hsq := congrArg (fun t ↦ t ^ 2) h1
  norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] at hsq

end JointNonVacuity

end Papers.arxiv_2103_04252
