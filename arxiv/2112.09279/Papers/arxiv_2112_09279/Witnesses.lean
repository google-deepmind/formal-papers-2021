module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Xavier Boix, Kimberly
   Villalobos Carballo, Dick den Hertog, "Robust Upper Bounds for Adversarial Training",
   arXiv:2112.09279 (v1), https://arxiv.org/abs/2112.09279. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ConcaveConjugate
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2112_09279.Certification
public import Papers.arxiv_2112_09279.ConvolutionalConjugate
public import Papers.arxiv_2112_09279.Defs
public import Papers.arxiv_2112_09279.LossBounds
public import Papers.arxiv_2112_09279.MultiLayerRUB
public import Papers.arxiv_2112_09279.TwoLayerRUB
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Errata Counterexamples and Non-Vacuity Witnesses

Constructs explicit, compiling mathematical counterexamples for the three source-statement
discrepancies recorded in `README.md#formalization-notes`, together with non-vacuity
witnesses exercising all principal definitions and theorems on non-degenerate ReLU networks and
2D MaxPool–ReLU architectures under standard Lean axioms:

1. **Erratum 1 (`lemma2_nonconvex_counterexample`)**:
   Strict duality gap `<` (`-1 < -1 / 2`) for Lemma 2 when
   `g(z₁, z₂) = -(z₁ - 1)² - (z₂ - 1)²` is continuous and strictly concave on
   `EuclideanSpace ℝ (Fin 2)` and `z(δ) = (max δ 0, max (-δ) 0)` maps `[-1, 1]` onto a
   nonconvex ReLU image.
2. **Erratum 2 (`theorem3_threeLayer_counterexample`, `corollary2_threeLayer_counterexample`)**:
   Concrete 3-layer ReLU MLP (`r = ![1, 2, 2, 2]`, `ρ = 1`) exhibiting strict gap `-1 < 0 ≤ RHS`
   against the unguarded equality in Theorem 3 (`\label{general-decomposition}`, both intermediate
   split depths `l = 0` and `l = 1`) and Corollary 2 (`\label{cor:p-norm}`, `p = 1`, `q = ∞`).
3. **Erratum 3 (`lemma5a_counterexample`, `lemma5b_counterexample`,
   `lemma5b_index_mismatch_witness`)**:
   `1 × 2` MaxPool–ReLU counterexamples refuting the omitted coordinate bounds and the
   pooled-vs-input index mismatch `u_{cd}` vs `∑_{i ∈ I_{cd}} u_i` in Lemma 5.
4. **Non-vacuity witnesses**:
   `twoLayer_rub_nonvacuous_witness`, `threeLayer_rub_nonvacuous_witness`, and
   `maxPoolRelu_nonvacuous_witness` verifying joint hypotheses, local affine exactness, and
   nontrivial `L_1`-ball certified classification on mixed-sign non-degenerate networks.

## Source correspondence

Corresponds to `robustness.tex` (`arXiv:2112.09279v2`) Section 5
(Lemma `concave-bound`), Appendix B (Theorem `general-decomposition`, Corollary `cor:p-norm`),
and Appendix D (Lemma `conjugate-computation-cnn`), as analyzed in
`README.md#formalization-notes`.

## Formalization Notes

Documents and witnesses all three errata items in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2112_09279

open scoped ENNReal InnerProductSpace Matrix NNReal

/-! ### Private Euclidean and concrete network helpers -/

private theorem eucl2_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma fin2_cases (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private abbrev threeLayerWidths (i : Fin 4) : ℕ :=
  if i.val = 0 then 1 else 2

private abbrev twoByTwoWidths : Fin 3 → ℕ :=
  fun _ ↦ 2

private abbrev threeByTwoWidths : Fin 4 → ℕ :=
  fun _ ↦ 2

/-! ### Erratum 1: Strict gap in Lemma 2 for nonconvex ReLU image -/

/-- Erratum 1 counterexample (`README.md#formalization-notes` Item 1): Lemma 2 fails
equality over `U = [-1, 1]` for a continuous, strictly concave quadratic objective
`g(z₁, z₂) = -(z₁ - 1)² - (z₂ - 1)²` composed with a 1-layer ReLU feature map
`z(δ) = ([δ]^+, [-δ]^+)`, giving primal supremum `-1` and dual infimum `-1 / 2` (`-1 < -1 / 2`). -/
theorem lemma2_nonconvex_counterexample :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → ℝ) (z : ℝ → EuclideanSpace ℝ (Fin 2)),
      ConcaveOn ℝ Set.univ g ∧ StrictConcaveOn ℝ Set.univ g ∧
        Continuous g ∧ Continuous z ∧ ¬ Convex ℝ (z '' Set.Icc (-1 : ℝ) 1) ∧
        (⨆ δ ∈ Set.Icc (-1 : ℝ) 1, (g (z δ) : EReal)) = ((-1 : ℝ) : EReal) ∧
        (⨅ v ∈ {v : EuclideanSpace ℝ (Fin 2) |
            VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
              (fun x ↦ (g x : EReal)) v ≠ ⊥},
          ⨆ δ ∈ Set.Icc (-1 : ℝ) 1,
            ((⟪z δ, v⟫_ℝ : EReal) -
              VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
                (fun x ↦ (g x : EReal)) v)) = ((-1 / 2 : ℝ) : EReal) ∧
        (⨆ δ ∈ Set.Icc (-1 : ℝ) 1, (g (z δ) : EReal)) <
          ⨅ v ∈ {v : EuclideanSpace ℝ (Fin 2) |
              VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
                (fun x ↦ (g x : EReal)) v ≠ ⊥},
            ⨆ δ ∈ Set.Icc (-1 : ℝ) 1,
              ((⟪z δ, v⟫_ℝ : EReal) -
                VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
                  (fun x ↦ (g x : EReal)) v) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun u ↦ -(u.ofLp 0 - 1) ^ 2 - (u.ofLp 1 - 1) ^ 2
  let z : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun δ ↦ WithLp.toLp 2 (reluVec (fun i : Fin 2 ↦ if i = 0 then δ else -δ))
  let gE : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ (g x : EReal)
  let gConj :=
    VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) gE
  have hstrict : StrictConcaveOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
    have hdiff : (u.ofLp 0 - v.ofLp 0) ^ 2 + (u.ofLp 1 - v.ofLp 1) ^ 2 > 0 := by
      by_contra hle
      push Not at hle
      have h0 : u.ofLp 0 - v.ofLp 0 = 0 := by
        nlinarith [sq_nonneg (u.ofLp 0 - v.ofLp 0), sq_nonneg (u.ofLp 1 - v.ofLp 1)]
      have h1 : u.ofLp 1 - v.ofLp 1 = 0 := by
        nlinarith [sq_nonneg (u.ofLp 0 - v.ofLp 0), sq_nonneg (u.ofLp 1 - v.ofLp 1)]
      exact huv (PiLp.ext (fin2_cases _ (sub_eq_zero.mp h0) (sub_eq_zero.mp h1)))
    have hident :
        ∀ s t : ℝ, (a * s + b * t - 1) ^ 2 =
          a * (s - 1) ^ 2 + b * (t - 1) ^ 2 - a * b * (s - t) ^ 2 := fun s t ↦ by
      have hb' : b = 1 - a := by linarith
      subst hb'; ring
    simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hident (u.ofLp 0) (v.ofLp 0), hident (u.ofLp 1) (v.ofLp 1)]
    nlinarith [mul_pos (mul_pos ha hb) hdiff]
  have hcont_g : Continuous g := by
    have hof := PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)
    have hc0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) :=
      (continuous_apply 0).comp hof
    have hc1 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) :=
      (continuous_apply 1).comp hof
    exact (((hc0.sub continuous_const).pow 2).neg).sub ((hc1.sub continuous_const).pow 2)
  have hcont_z : Continuous z := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_reluVec.comp ?_)
    refine continuous_pi (fin2_cases _ ?_ ?_)
    · exact continuous_id
    · exact continuous_id.neg
  have hz0 (δ : ℝ) : (z δ).ofLp 0 = max δ 0 := by simp [z, reluVec_apply]
  have hz1 (δ : ℝ) : (z δ).ofLp 1 = max (-δ) 0 := by simp [z, reluVec_apply]
  have hnconv : ¬ Convex ℝ (z '' Set.Icc (-1 : ℝ) 1) := by
    intro hconv
    have hmid := hconv ⟨1, by norm_num, rfl⟩ ⟨-1, by norm_num, rfl⟩
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    rcases hmid with ⟨δ, _, hδ⟩
    have hc0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) hδ
    have hc1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) hδ
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz0, hz1] at hc0 hc1
    norm_num at hc0 hc1
    rcases le_total δ 0 with hle | hge
    · rw [max_eq_right hle] at hc0; linarith
    · rw [max_eq_right (neg_nonpos.mpr hge)] at hc1; linarith
  have hprimal : (⨆ δ ∈ Set.Icc (-1 : ℝ) 1, (g (z δ) : EReal)) = ((-1 : ℝ) : EReal) := by
    refine le_antisymm (iSup₂_le fun δ hδ ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
    · rw [Set.mem_Icc] at hδ
      simp only [g, hz0, hz1]
      rcases le_total 0 δ with hpos | hneg
      · rw [max_eq_left hpos, max_eq_right (neg_nonpos.mpr hpos)]
        nlinarith [sq_nonneg (δ - 1)]
      · rw [max_eq_right hneg, max_eq_left (neg_nonneg.mpr hneg)]
        nlinarith [sq_nonneg (-δ - 1)]
    · refine le_trans ?_
        (le_iSup₂ (f := fun δ (_ : δ ∈ Set.Icc (-1 : ℝ) 1) ↦ (g (z δ) : EReal)) 1 (by norm_num))
      rw [EReal.coe_le_coe_iff]
      simp [g, hz0, hz1]
  have hdual :
      (⨅ v ∈ {v : EuclideanSpace ℝ (Fin 2) | gConj v ≠ ⊥},
          ⨆ δ ∈ Set.Icc (-1 : ℝ) 1, ((⟪z δ, v⟫_ℝ : EReal) - gConj v)) =
        ((-1 / 2 : ℝ) : EReal) := by
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    have hx₀_g : g x₀ = -1 / 2 := by simp [g, x₀]; norm_num
    let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
    have hv₁_conj : gConj v₁ = ((3 / 2 : ℝ) : EReal) := by
      refine le_antisymm ?_ (VariationalAnalysis.le_erealConcaveConjugate fun x ↦ ?_)
      · refine (VariationalAnalysis.erealConcaveConjugate_le (innerₗ (EuclideanSpace ℝ (Fin 2)))
          gE x₀ v₁).trans ?_
        rw [innerₗ_apply_apply, eucl2_inner, show gE x₀ = ((-1 / 2 : ℝ) : EReal) from
          congrArg ((↑) : ℝ → EReal) hx₀_g, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        change (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 - (-1 / 2) ≤ 3 / 2
        norm_num
      · rw [innerₗ_apply_apply, eucl2_inner, show gE x = (g x : EReal) from rfl,
          ← EReal.coe_sub, EReal.coe_le_coe_iff]
        change (3 / 2 : ℝ) ≤ x.ofLp 0 * 1 + x.ofLp 1 * 1 - g x
        simp only [g]
        nlinarith [sq_nonneg (x.ofLp 0 - 1 / 2), sq_nonneg (x.ofLp 1 - 1 / 2)]
    have hv₁_mem : v₁ ∈ {v : EuclideanSpace ℝ (Fin 2) | gConj v ≠ ⊥} := by
      change gConj v₁ ≠ ⊥
      rw [hv₁_conj]
      exact EReal.coe_ne_bot _
    refine le_antisymm ((iInf₂_le v₁ hv₁_mem).trans (iSup₂_le fun δ hδ ↦ ?_))
      (le_iInf₂ fun v _ ↦ ?_)
    · rw [Set.mem_Icc] at hδ
      rw [hv₁_conj, ← EReal.coe_sub, EReal.coe_le_coe_iff, eucl2_inner, hz0, hz1]
      change max δ 0 * 1 + max (-δ) 0 * 1 - 3 / 2 ≤ -1 / 2
      rcases le_total 0 δ with hpos | hneg
      · rw [max_eq_left hpos, max_eq_right (neg_nonpos.mpr hpos)]; linarith [hδ.2]
      · rw [max_eq_right hneg, max_eq_left (neg_nonneg.mpr hneg)]; linarith [hδ.1]
    · have hcc_le : gConj v ≤
          (((1 / 2) * (v.ofLp 0 + v.ofLp 1) + 1 / 2 : ℝ) : EReal) := by
        refine (VariationalAnalysis.erealConcaveConjugate_le (innerₗ (EuclideanSpace ℝ (Fin 2)))
          gE x₀ v).trans ?_
        rw [innerₗ_apply_apply, eucl2_inner, show gE x₀ = ((-1 / 2 : ℝ) : EReal) from
          congrArg ((↑) : ℝ → EReal) hx₀_g, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        change (1 / 2 : ℝ) * v.ofLp 0 + (1 / 2 : ℝ) * v.ofLp 1 - (-1 / 2) ≤ _
        linarith
      have hneg_le : -(((1 / 2) * (v.ofLp 0 + v.ofLp 1) + 1 / 2 : ℝ) : EReal) ≤ -gConj v :=
        EReal.neg_le_neg_iff.mpr hcc_le
      rcases le_total (v.ofLp 1) (v.ofLp 0) with hv | hv
      · refine le_trans ?_ (le_iSup₂ (f := fun δ (_ : δ ∈ Set.Icc (-1 : ℝ) 1) ↦
            ((⟪z δ, v⟫_ℝ : EReal) - gConj v)) 1 (by norm_num))
        have hdot : ⟪z 1, v⟫_ℝ = v.ofLp 0 := by rw [eucl2_inner, hz0, hz1]; norm_num
        rw [hdot, sub_eq_add_neg]
        refine le_trans ?_ (add_le_add_right hneg_le (v.ofLp 0 : EReal))
        rw [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
      · refine le_trans ?_ (le_iSup₂ (f := fun δ (_ : δ ∈ Set.Icc (-1 : ℝ) 1) ↦
            ((⟪z δ, v⟫_ℝ : EReal) - gConj v)) (-1) (by norm_num))
        have hdot : ⟪z (-1), v⟫_ℝ = v.ofLp 1 := by rw [eucl2_inner, hz0, hz1]; norm_num
        rw [hdot, sub_eq_add_neg]
        refine le_trans ?_ (add_le_add_right hneg_le (v.ofLp 1 : EReal))
        rw [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
  refine ⟨g, z, hstrict.concaveOn, hstrict, hcont_g, hcont_z, hnconv, hprimal, hdual, ?_⟩
  rw [hprimal, hdual, EReal.coe_lt_coe_iff]
  norm_num

/-! ### Erratum 2: Three-layer counterexamples for Theorem 3 and Corollary 2 -/

private def threeLayerCounterW0 : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i.val = 0 then 1 else -1

private def threeLayerCounterW1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then -2 else 0

private def threeLayerCounterW2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i _ ↦ if i.val = 0 then -1 else 0

private def threeLayerCounterTheta : (reluMLPSpec threeLayerWidths).Parameters
  | ⟨0, _⟩ => (threeLayerCounterW0, fun _ ↦ 0)
  | ⟨1, _⟩ => (threeLayerCounterW1, fun _ ↦ 1)
  | ⟨2, _⟩ => (threeLayerCounterW2, fun _ ↦ 0)

private lemma threeLayer_univ_eq :
    (Finset.univ : Finset (Fin (threeLayerWidths 0))) = {⟨0, by decide⟩} := by
  ext i
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  exact Fin.ext (Nat.lt_one_iff.mp i.isLt)

private lemma threeLayer_sum_univ (f : Fin (threeLayerWidths 0) → ℝ) :
    ∑ i, f i = f ⟨0, by decide⟩ := by
  rw [threeLayer_univ_eq, Finset.sum_singleton]

private lemma threeLayerCounter_lpBall_iff (δ : Fin (threeLayerWidths 0) → ℝ) :
    δ ∈ lpBall 1 (1 : ℝ) ↔ |δ ⟨0, by decide⟩| ≤ 1 := by
  rw [mem_lpBall_iff, lpNorm_one_eq_sum, threeLayer_sum_univ]

private lemma threeLayerCounter_preAct0 (δ : Fin (threeLayerWidths 0) → ℝ) :
    preActivation threeLayerWidths threeLayerCounterTheta (0 + δ) 0 =
      fun i : Fin 2 ↦ if i = 0 then δ ⟨0, by decide⟩ else -δ ⟨0, by decide⟩ := by
  rw [preActivation_zero]
  ext i
  rw [Pi.add_apply, Matrix.mulVec, dotProduct]
  change ∑ j : Fin (threeLayerWidths 0),
      (threeLayerCounterTheta 0).1 i j * (0 + δ) j + (threeLayerCounterTheta 0).2 i = _
  rw [threeLayer_sum_univ]
  have hw : (threeLayerCounterTheta 0).1 i ⟨0, by decide⟩ =
      if i.val = 0 then (1 : ℝ) else -1 := rfl
  have hb : (threeLayerCounterTheta 0).2 i = 0 := rfl
  rw [hw, hb, Pi.add_apply, Pi.zero_apply, zero_add, add_zero]
  fin_cases i <;> simp

private lemma threeLayerCounter_preAct1 (δ : Fin (threeLayerWidths 0) → ℝ) :
    preActivation threeLayerWidths threeLayerCounterTheta (0 + δ) 1 =
      fun i : Fin 2 ↦
        if i = 0 then 1 - 2 * max (δ ⟨0, by decide⟩) 0
        else 1 - 2 * max (-δ ⟨0, by decide⟩) 0 := by
  have h1 := preActivation_succ (L := 1) threeLayerWidths threeLayerCounterTheta (0 + δ) 0
  rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, h1,
    show (Fin.castSucc (0 : Fin 2)) = 0 from rfl, threeLayerCounter_preAct0]
  ext i
  have hw : ∀ a b : Fin 2, (threeLayerCounterTheta (0 : Fin 2).succ).1 a b =
      threeLayerCounterW1 a b := fun _ _ ↦ rfl
  have hb : ∀ a : Fin 2, (threeLayerCounterTheta (0 : Fin 2).succ).2 a = 1 := fun _ ↦ rfl
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, hw, hb, reluVec_apply]
  change (∑ j : Fin 2, threeLayerCounterW1 i j *
      max (if j = 0 then δ ⟨0, by decide⟩ else -δ ⟨0, by decide⟩) 0) + 1 = _
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp [threeLayerCounterW1] <;> ring

private lemma threeLayerCounter_margin (δ : Fin (threeLayerWidths 0) → ℝ) :
    dotProduct (classContrast (1 : Fin 2) 0)
        (networkOutput threeLayerWidths threeLayerCounterTheta (0 + δ)) =
      -(max (1 - 2 * max (δ ⟨0, by decide⟩) 0) 0 +
          max (1 - 2 * max (-δ ⟨0, by decide⟩) 0) 0) := by
  rw [dotProduct_classContrast, networkOutput_eq_preActivation_last]
  have h2 := preActivation_succ (L := 1) threeLayerWidths threeLayerCounterTheta (0 + δ) 1
  rw [show (Fin.last 2 : Fin 3) = (1 : Fin 2).succ from rfl, h2,
    show (Fin.castSucc (1 : Fin 2)) = 1 from rfl, threeLayerCounter_preAct1]
  have hw : ∀ a b : Fin 2, (threeLayerCounterTheta (1 : Fin 2).succ).1 a b =
      threeLayerCounterW2 a b := fun _ _ ↦ rfl
  have hb : ∀ a : Fin 2, (threeLayerCounterTheta (1 : Fin 2).succ).2 a = 0 := fun _ ↦ rfl
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, hw, hb, reluVec_apply]
  change (∑ j : Fin 2, threeLayerCounterW2 0 j *
      max (if j = 0 then 1 - 2 * max (δ ⟨0, by decide⟩) 0
        else 1 - 2 * max (-δ ⟨0, by decide⟩) 0) 0 + 0) -
    (∑ j : Fin 2, threeLayerCounterW2 1 j *
      max (if j = 0 then 1 - 2 * max (δ ⟨0, by decide⟩) 0
        else 1 - 2 * max (-δ ⟨0, by decide⟩) 0) 0 + 0) = _
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp [threeLayerCounterW2]
  ring

private lemma threeLayerCounter_primal_eq :
    sSup ((fun δ ↦ dotProduct (classContrast (1 : Fin 2) 0)
        (networkOutput threeLayerWidths threeLayerCounterTheta (0 + δ))) '' lpBall 1 1) = -1 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨fun _ ↦ 1, ?_, ?_⟩, ?_⟩
  · rw [threeLayerCounter_lpBall_iff]; norm_num
  · dsimp only
    rw [threeLayerCounter_margin]; norm_num
  · rintro _ ⟨δ, _, rfl⟩
    dsimp only
    rw [threeLayerCounter_margin]
    rcases le_total (δ ⟨0, by decide⟩) 0 with hle | hge
    · have h0 : 1 - 2 * max (δ ⟨0, by decide⟩) 0 = 1 := by rw [max_eq_right hle]; ring
      rw [h0]
      linarith [le_max_right (1 - 2 * max (-δ ⟨0, by decide⟩) 0) 0, le_max_left (1 : ℝ) 0]
    · have h1 : 1 - 2 * max (-δ ⟨0, by decide⟩) 0 = 1 := by
        rw [max_eq_right (neg_nonpos.mpr hge)]; ring
      rw [h1]
      linarith [le_max_right (1 - 2 * max (δ ⟨0, by decide⟩) 0) 0, le_max_left (1 : ℝ) 0]

private lemma threeLayerCounter_dualPQ1 (s t : GateTuple threeLayerWidths) :
    dualWeightP threeLayerWidths 1 0 threeLayerCounterTheta s t 1 = 0 ∧
      dualWeightQ threeLayerWidths 1 0 threeLayerCounterTheta s t 1 = t 1 := by
  have hmul : threeLayerCounterW2.transpose *ᵥ classContrast (1 : Fin 2) 0 = fun _ ↦ -1 := by
    ext i
    fin_cases i <;>
      simp [threeLayerCounterW2, Matrix.mulVec, dotProduct]
  have h1 : (1 : Fin 2) = Fin.last 1 := rfl
  constructor
  · rw [h1, dualWeightP_last]
    change hadamard (reluVec (threeLayerCounterW2.transpose *ᵥ classContrast (1 : Fin 2) 0))
      (s 1) = 0
    rw [hmul]
    ext i; simp [hadamard_apply, reluVec_apply]
  · rw [h1, dualWeightQ_last]
    change hadamard (reluVec (-(threeLayerCounterW2.transpose *ᵥ classContrast (1 : Fin 2) 0)))
      (t 1) = t 1
    rw [hmul]
    ext i; simp [hadamard_apply, reluVec_apply]

private lemma threeLayerCounter_dualPQ0 (s t : GateTuple threeLayerWidths) :
    dualWeightP threeLayerWidths 1 0 threeLayerCounterTheta s t 0 =
        (fun i : Fin 2 ↦ 2 * t 1 i * s 0 i) ∧
      dualWeightQ threeLayerWidths 1 0 threeLayerCounterTheta s t 0 = 0 := by
  obtain ⟨hp1, hq1⟩ := threeLayerCounter_dualPQ1 s t
  have h0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  have hposW1 : posPartMatrix threeLayerCounterW1 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [threeLayerCounterW1]
  have hnegW1 : negPartMatrix threeLayerCounterW1 =
      Matrix.of fun i j ↦ if i.val = j.val then 2 else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [threeLayerCounterW1]
  constructor
  · rw [h0, dualWeightP_castSucc]
    change hadamard ((posPartMatrix threeLayerCounterW1).transpose *ᵥ
        dualWeightP threeLayerWidths 1 0 threeLayerCounterTheta s t 1 +
      (negPartMatrix threeLayerCounterW1).transpose *ᵥ
        dualWeightQ threeLayerWidths 1 0 threeLayerCounterTheta s t 1) (s 0) = _
    rw [hp1, hq1, hposW1, hnegW1]
    ext i
    fin_cases i <;> simp [hadamard_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [h0, dualWeightQ_castSucc]
    change hadamard ((negPartMatrix threeLayerCounterW1).transpose *ᵥ
        dualWeightP threeLayerWidths 1 0 threeLayerCounterTheta s t 1 +
      (posPartMatrix threeLayerCounterW1).transpose *ᵥ
        dualWeightQ threeLayerWidths 1 0 threeLayerCounterTheta s t 1) (t 0) = 0
    rw [hp1, hq1, hposW1, hnegW1]
    ext i; simp [hadamard_apply]

private lemma threeLayerCounter_bias1 (s t : GateTuple threeLayerWidths) :
    biasSumR threeLayerWidths 1 0 threeLayerCounterTheta s t 1 = 0 := by
  rw [show (1 : Fin 2) = Fin.last 1 from rfl, biasSumR_last]

private lemma threeLayerCounter_bias0 (s t : GateTuple threeLayerWidths) :
    biasSumR threeLayerWidths 1 0 threeLayerCounterTheta s t 0 = -(t 1 0 + t 1 1) := by
  obtain ⟨hp1, hq1⟩ := threeLayerCounter_dualPQ1 s t
  change biasSumR threeLayerWidths 1 0 threeLayerCounterTheta s t ((0 : Fin 1).castSucc) = _
  rw [biasSumR_castSucc, show (0 : Fin 1).succ = (1 : Fin 2) from rfl, threeLayerCounter_bias1,
    add_zero, hp1, hq1]
  change dotProduct (0 - t 1) (fun _ : Fin 2 ↦ (1 : ℝ)) = _
  simp [dotProduct, Fin.sum_univ_two]

private lemma threeLayerCounter_inner1_eval (s t : GateTuple threeLayerWidths)
    (ht_nn : ∀ i : Fin 2, 0 ≤ t 1 i) :
    theorem3InnerObj threeLayerWidths threeLayerCounterTheta 0 1 0 (lpBall 1 1) 1 s t =
      |t 1 0 - t 1 1| := by
  obtain ⟨hp1, hq1⟩ := threeLayerCounter_dualPQ1 s t
  rw [theorem3InnerObj_apply, hp1, hq1, threeLayerCounter_bias1]
  have hfn : (fun δ : Fin (threeLayerWidths 0) → ℝ ↦
      dotProduct (0 - t 1) (preActivation threeLayerWidths threeLayerCounterTheta (0 + δ) 1) +
        0 + dotProduct (classContrast (1 : Fin 2) 0) (threeLayerCounterTheta (Fin.last 2)).2) =
      fun δ ↦ -(t 1 0 * (1 - 2 * max (δ ⟨0, by decide⟩) 0) +
        t 1 1 * (1 - 2 * max (-δ ⟨0, by decide⟩) 0)) := by
    ext δ
    rw [threeLayerCounter_preAct1]
    change dotProduct (0 - t 1)
        (fun i : Fin 2 ↦
          if i = 0 then 1 - 2 * max (δ ⟨0, by decide⟩) 0
          else 1 - 2 * max (-δ ⟨0, by decide⟩) 0) + 0 +
      dotProduct (classContrast (1 : Fin 2) 0) 0 = _
    simp [dotProduct, Fin.sum_univ_two]
    ring
  rw [show (Fin.castSucc 1 : Fin 3) = 1 from rfl, show Fin.last (1 + 1) = Fin.last 2 from rfl,
    hfn]
  apply IsGreatest.csSup_eq
  constructor
  · rcases le_total (t 1 1) (t 1 0) with ht | ht
    · refine ⟨fun _ ↦ 1, (threeLayerCounter_lpBall_iff _).mpr (by norm_num), ?_⟩
      dsimp only
      rw [abs_of_nonneg (sub_nonneg.mpr ht)]
      norm_num; ring
    · refine ⟨fun _ ↦ -1, (threeLayerCounter_lpBall_iff _).mpr (by norm_num), ?_⟩
      dsimp only
      rw [abs_of_nonpos (sub_nonpos.mpr ht)]
      norm_num; ring
  · rintro _ ⟨δ, hδ, rfl⟩
    rw [threeLayerCounter_lpBall_iff] at hδ
    dsimp only
    rcases le_total 0 (δ ⟨0, by decide⟩) with hpos | hneg
    · have hle1 := (abs_le.mp hδ).2
      rw [max_eq_left hpos, max_eq_right (neg_nonpos.mpr hpos)]
      have h1 : -(t 1 0 * (1 - 2 * δ ⟨0, by decide⟩) + t 1 1 * (1 - 2 * 0)) =
          δ ⟨0, by decide⟩ * (t 1 0 - t 1 1) -
            (1 - δ ⟨0, by decide⟩) * (t 1 0 + t 1 1) := by ring
      have h2 : 0 ≤ (1 - δ ⟨0, by decide⟩) * (t 1 0 + t 1 1) :=
        mul_nonneg (sub_nonneg.mpr hle1) (add_nonneg (ht_nn 0) (ht_nn 1))
      have h3 : δ ⟨0, by decide⟩ * (t 1 0 - t 1 1) ≤ |t 1 0 - t 1 1| :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) hpos).trans
          (mul_le_of_le_one_left (abs_nonneg _) hle1)
      linarith
    · have hge1 := (abs_le.mp hδ).1
      rw [max_eq_right hneg, max_eq_left (neg_nonneg.mpr hneg)]
      have h1 : -(t 1 0 * (1 - 2 * 0) + t 1 1 * (1 - 2 * -δ ⟨0, by decide⟩)) =
          (-δ ⟨0, by decide⟩) * (t 1 1 - t 1 0) -
            (1 + δ ⟨0, by decide⟩) * (t 1 0 + t 1 1) := by ring
      have h2 : 0 ≤ (1 + δ ⟨0, by decide⟩) * (t 1 0 + t 1 1) :=
        mul_nonneg (by linarith) (add_nonneg (ht_nn 0) (ht_nn 1))
      have h3 : (-δ ⟨0, by decide⟩) * (t 1 1 - t 1 0) ≤ |t 1 0 - t 1 1| := by
        rw [abs_sub_comm]
        exact (mul_le_mul_of_nonneg_left (le_abs_self _) (neg_nonneg.mpr hneg)).trans
          (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
      linarith

private lemma threeLayerCounter_inner0_eval (s t : GateTuple threeLayerWidths) :
    theorem3InnerObj threeLayerWidths threeLayerCounterTheta 0 1 0 (lpBall 1 1) 0 s t =
      2 * |t 1 0 * s 0 0 - t 1 1 * s 0 1| - (t 1 0 + t 1 1) := by
  obtain ⟨hp0, hq0⟩ := threeLayerCounter_dualPQ0 s t
  rw [theorem3InnerObj_apply, hp0, hq0, threeLayerCounter_bias0]
  have hfn : (fun δ : Fin (threeLayerWidths 0) → ℝ ↦
      dotProduct ((fun i : Fin 2 ↦ 2 * t 1 i * s 0 i) - 0)
        (preActivation threeLayerWidths threeLayerCounterTheta (0 + δ) 0) +
        (-(t 1 0 + t 1 1)) +
        dotProduct (classContrast (1 : Fin 2) 0) (threeLayerCounterTheta (Fin.last 2)).2) =
      fun δ ↦ 2 * (t 1 0 * s 0 0 - t 1 1 * s 0 1) * δ ⟨0, by decide⟩ - (t 1 0 + t 1 1) := by
    ext δ
    rw [threeLayerCounter_preAct0]
    change dotProduct ((fun i : Fin 2 ↦ 2 * t 1 i * s 0 i) - 0)
        (fun i : Fin 2 ↦ if i = 0 then δ ⟨0, by decide⟩ else -δ ⟨0, by decide⟩) +
      (-(t 1 0 + t 1 1)) + dotProduct (classContrast (1 : Fin 2) 0) 0 = _
    simp [dotProduct, Fin.sum_univ_two]
    ring
  rw [show (Fin.castSucc 0 : Fin 3) = 0 from rfl, show Fin.last (1 + 1) = Fin.last 2 from rfl,
    hfn]
  apply IsGreatest.csSup_eq
  constructor
  · rcases le_total (t 1 1 * s 0 1) (t 1 0 * s 0 0) with h | h
    · refine ⟨fun _ ↦ 1, (threeLayerCounter_lpBall_iff _).mpr (by norm_num), ?_⟩
      dsimp only
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · refine ⟨fun _ ↦ -1, (threeLayerCounter_lpBall_iff _).mpr (by norm_num), ?_⟩
      dsimp only
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  · rintro _ ⟨δ, hδ, rfl⟩
    rw [threeLayerCounter_lpBall_iff] at hδ
    dsimp only
    have hab := mul_le_mul_of_nonneg_left hδ (abs_nonneg (t 1 0 * s 0 0 - t 1 1 * s 0 1))
    have hmul : (t 1 0 * s 0 0 - t 1 1 * s 0 1) * δ ⟨0, by decide⟩ ≤
        |(t 1 0 * s 0 0 - t 1 1 * s 0 1) * δ ⟨0, by decide⟩| := le_abs_self _
    rw [abs_mul] at hmul
    linarith

private lemma threeLayerCounter_cor2_eval (s t : GateTuple threeLayerWidths) :
    corollary2DualObj threeLayerWidths threeLayerCounterTheta 0 1 0 ∞ 1 s t =
      2 * |t 1 0 * s 0 0 - t 1 1 * s 0 1| - (t 1 0 + t 1 1) := by
  obtain ⟨hp0, hq0⟩ := threeLayerCounter_dualPQ0 s t
  have htop : ∀ v : Fin (threeLayerWidths 0) → ℝ, lpNorm ∞ v = |v ⟨0, by decide⟩| := fun v ↦ by
    have : Nonempty (Fin (threeLayerWidths 0)) := ⟨⟨0, by decide⟩⟩
    rw [lpNorm_top_eq_sup']
    simp [threeLayer_univ_eq]
  rw [corollary2DualObj_apply, hp0, hq0, htop]
  have hR1 : biasSumROne threeLayerWidths 1 0 threeLayerCounterTheta s t = -(t 1 0 + t 1 1) := by
    rw [biasSumROne_eq, threeLayerCounter_bias0]
    change dotProduct _ (fun _ : Fin 2 ↦ (0 : ℝ)) + _ = _
    simp
  have hw0 :
      (threeLayerCounterW0.transpose *ᵥ ((fun i : Fin 2 ↦ 2 * t 1 i * s 0 i) - 0))
          ⟨0, by decide⟩ =
        2 * (t 1 0 * s 0 0 - t 1 1 * s 0 1) := by
    simp [threeLayerCounterW0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  change 1 * |(threeLayerCounterW0.transpose *ᵥ ((fun i : Fin 2 ↦ 2 * t 1 i * s 0 i) - 0))
        ⟨0, by decide⟩| +
      dotProduct _ (threeLayerCounterW0 *ᵥ 0) +
      biasSumROne threeLayerWidths 1 0 threeLayerCounterTheta s t +
      dotProduct (classContrast (1 : Fin 2) 0) 0 = _
  rw [hw0, hR1, Matrix.mulVec_zero, dotProduct_zero, dotProduct_zero, abs_mul, abs_two]
  ring

private lemma threeLayerCounter_saddle1_nonneg :
    0 ≤ iteratedBoxSaddle threeLayerWidths 1
      (theorem3InnerObj threeLayerWidths threeLayerCounterTheta 0 1 0 (lpBall 1 1) 1) 0 0 := by
  rw [show (1 : Fin 2) = Fin.last 1 from rfl, iteratedBoxSaddle_last, layerBoxSaddle_apply]
  have hlow : ∀ s₁ ∈ unitBox (Fin 2),
      BddBelow ((fun t₁ ↦ theorem3InnerObj threeLayerWidths threeLayerCounterTheta 0 1 0
        (lpBall 1 1) 1 (Function.update 0 1 s₁) (Function.update 0 1 t₁)) '' unitBox (Fin 2)) :=
    fun _ _ ↦ ⟨0, by
      rintro _ ⟨t₁, ht₁, rfl⟩
      dsimp only
      rw [threeLayerCounter_inner1_eval _ _ fun i ↦ by simp [(mem_unitBox_iff.mp ht₁ i).1]]
      exact abs_nonneg _⟩
  have hup : BddAbove ((fun s₁ ↦ sInf ((fun t₁ ↦
      theorem3InnerObj threeLayerWidths threeLayerCounterTheta 0 1 0 (lpBall 1 1) 1
        (Function.update 0 1 s₁) (Function.update 0 1 t₁)) '' unitBox (Fin 2))) ''
          unitBox (Fin 2)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s₁, hs₁, rfl⟩
    refine (csInf_le (hlow s₁ hs₁) ⟨0, zero_mem_unitBox _, rfl⟩).trans ?_
    dsimp only
    rw [threeLayerCounter_inner1_eval _ _ fun _ ↦ by simp]
    simp
  refine le_trans ?_ (le_csSup hup ⟨0, zero_mem_unitBox _, rfl⟩)
  exact le_csInf (Set.Nonempty.image _ (nonempty_unitBox _)) fun _ ⟨t₁, ht₁, h⟩ ↦
    h ▸ by
      dsimp only
      rw [show (Fin.last 1 : Fin 2) = 1 from rfl,
        threeLayerCounter_inner1_eval _ _ fun i ↦ by simp [(mem_unitBox_iff.mp ht₁ i).1]]
      exact abs_nonneg _

private lemma threeLayerCounter_saddle_nonneg
    {Φ : GateTuple threeLayerWidths → GateTuple threeLayerWidths → ℝ}
    (hΦ : ∀ s t, Φ s t = 2 * |t 1 0 * s 0 0 - t 1 1 * s 0 1| - (t 1 0 + t 1 1)) :
    0 ≤ iteratedBoxSaddle threeLayerWidths 0 Φ 0 0 := by
  have h1 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
  have h2 : (1 : Fin 2) = Fin.last 1 := rfl
  have hbdd_box : ∀ s ∈ multiUnitBox threeLayerWidths, ∀ t ∈ multiUnitBox threeLayerWidths,
      |Φ s t| ≤ 4 := fun s hs t ht ↦ by
    rw [mem_multiUnitBox_iff] at hs ht
    have hs0 := mem_unitBox_iff.mp (hs 0) 0
    have hs1 := mem_unitBox_iff.mp (hs 0) 1
    have ht0 := mem_unitBox_iff.mp (ht 1) 0
    have ht1 := mem_unitBox_iff.mp (ht 1) 1
    rw [hΦ]
    have hmul0 : 0 ≤ t 1 0 * s 0 0 ∧ t 1 0 * s 0 0 ≤ 1 :=
      ⟨mul_nonneg ht0.1 hs0.1,
        (mul_le_mul_of_nonneg_right ht0.2 hs0.1).trans (by linarith [hs0.2])⟩
    have hmul1 : 0 ≤ t 1 1 * s 0 1 ∧ t 1 1 * s 0 1 ≤ 1 :=
      ⟨mul_nonneg ht1.1 hs1.1,
        (mul_le_mul_of_nonneg_right ht1.2 hs1.1).trans (by linarith [hs1.2])⟩
    have habs : |t 1 0 * s 0 0 - t 1 1 * s 0 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_le]
    exact ⟨by linarith [abs_nonneg (t 1 0 * s 0 0 - t 1 1 * s 0 1)],
      by linarith [abs_nonneg (t 1 0 * s 0 0 - t 1 1 * s 0 1)]⟩
  have hbdd_in : ∀ (s t : GateTuple threeLayerWidths),
      s ∈ multiUnitBox threeLayerWidths → t ∈ multiUnitBox threeLayerWidths →
      ∀ s₀ ∈ unitBox (Fin 2),
        BddBelow ((fun t₀ ↦ Φ (Function.update s 0 s₀) (Function.update t 0 t₀)) ''
          unitBox (Fin 2)) := fun s t hs ht s₀ hs₀ ↦
    ⟨-4, fun _ ⟨t₀, ht₀, h⟩ ↦ h ▸ neg_le_of_abs_le
      (hbdd_box _ (update_mem_multiUnitBox hs 0 hs₀) _ (update_mem_multiUnitBox ht 0 ht₀))⟩
  have hbdd_mid : ∀ (s t : GateTuple threeLayerWidths),
      s ∈ multiUnitBox threeLayerWidths → t ∈ multiUnitBox threeLayerWidths →
      BddAbove ((fun s₀ ↦ sInf ((fun t₀ ↦ Φ (Function.update s 0 s₀) (Function.update t 0 t₀)) ''
        unitBox (Fin 2))) '' unitBox (Fin 2)) :=
    fun s t hs ht ↦ ⟨4, fun _ ⟨s₀, hs₀, h⟩ ↦ h ▸ (csInf_le (hbdd_in s t hs ht s₀ hs₀)
      ⟨0, zero_mem_unitBox _, rfl⟩).trans ((le_abs_self _).trans
        (hbdd_box _ (update_mem_multiUnitBox hs 0 hs₀) _
          (update_mem_multiUnitBox ht 0 (zero_mem_unitBox _))))⟩
  have hlayer0_nonneg : ∀ (s₁ : Fin 2 → ℝ) (hs₁ : s₁ ∈ unitBox (Fin 2))
      (t₁ : Fin 2 → ℝ) (ht₁ : t₁ ∈ unitBox (Fin 2)),
      0 ≤ layerBoxSaddle threeLayerWidths 0 Φ (Function.update 0 1 s₁)
        (Function.update 0 1 t₁) := by
    intro s₁ hs₁ t₁ ht₁
    have hs_mem : Function.update (0 : GateTuple threeLayerWidths) 1 s₁ ∈
        multiUnitBox threeLayerWidths :=
      update_mem_multiUnitBox (zero_mem_multiUnitBox _) 1 hs₁
    have ht_mem : Function.update (0 : GateTuple threeLayerWidths) 1 t₁ ∈
        multiUnitBox threeLayerWidths :=
      update_mem_multiUnitBox (zero_mem_multiUnitBox _) 1 ht₁
    let s₀ : Fin 2 → ℝ := fun i ↦
      if i = 0 then (if t₁ 1 ≤ t₁ 0 then 1 else 0) else (if t₁ 1 ≤ t₁ 0 then 0 else 1)
    have hs₀_mem : s₀ ∈ unitBox (Fin 2) := by
      rw [mem_unitBox_iff]
      intro i
      fin_cases i <;> dsimp only [s₀] <;> split_ifs <;> norm_num
    rw [layerBoxSaddle_apply]
    refine le_trans ?_ (le_csSup (hbdd_mid _ _ hs_mem ht_mem) ⟨s₀, hs₀_mem, rfl⟩)
    refine le_csInf (Set.Nonempty.image _ (nonempty_unitBox _)) fun _ ⟨t₀, _, h⟩ ↦ ?_
    dsimp only at h
    rw [← h, hΦ]
    have hupd_t1 : Function.update (Function.update (0 : GateTuple threeLayerWidths) 1 t₁) 0 t₀ 1 =
        t₁ := by
      rw [Function.update_of_ne (by decide), Function.update_self]
    have hupd_s0 : Function.update (Function.update (0 : GateTuple threeLayerWidths) 1 s₁) 0 s₀ 0 =
        s₀ := by
      rw [Function.update_self]
    rw [hupd_t1, hupd_s0]
    rw [mem_unitBox_iff] at ht₁
    rcases le_or_gt (t₁ 1) (t₁ 0) with hle | hgt
    · have hs0 : s₀ 0 = 1 := by simp [s₀, hle]
      have hs1 : s₀ 1 = 0 := by simp [s₀, hle]
      rw [hs0, hs1, mul_one, mul_zero, sub_zero, abs_of_nonneg (ht₁ 0).1]
      linarith
    · have hnot : ¬ t₁ 1 ≤ t₁ 0 := not_le.mpr hgt
      have hs0 : s₀ 0 = 0 := by simp [s₀, hnot]
      have hs1 : s₀ 1 = 1 := by simp [s₀, hnot]
      rw [hs0, hs1, mul_zero, mul_one, zero_sub, abs_neg, abs_of_nonneg (ht₁ 1).1]
      linarith
  have hlayer_low : ∀ s₁ ∈ unitBox (Fin 2),
      BddBelow ((fun t₁ ↦ layerBoxSaddle threeLayerWidths 0 Φ (Function.update 0 1 s₁)
          (Function.update 0 1 t₁)) '' unitBox (Fin 2)) :=
    fun s₁ hs₁ ↦ ⟨0, fun _ ⟨t₁, ht₁, h⟩ ↦ h ▸ hlayer0_nonneg s₁ hs₁ t₁ ht₁⟩
  have hlayer_up :
      BddAbove ((fun s₁ ↦ sInf ((fun t₁ ↦ layerBoxSaddle threeLayerWidths 0 Φ
          (Function.update 0 1 s₁) (Function.update 0 1 t₁)) '' unitBox (Fin 2))) ''
            unitBox (Fin 2)) := by
    refine ⟨4, ?_⟩
    rintro _ ⟨s₁, hs₁, rfl⟩
    refine (csInf_le (hlayer_low s₁ hs₁) ⟨0, zero_mem_unitBox _, rfl⟩).trans ?_
    dsimp only
    rw [layerBoxSaddle_apply]
    refine csSup_le (Set.Nonempty.image _ (nonempty_unitBox _)) fun _ ⟨s₀, hs₀, h'⟩ ↦ ?_
    dsimp only at h'
    rw [← h']
    have hs' := update_mem_multiUnitBox (zero_mem_multiUnitBox threeLayerWidths) 1 hs₁
    have ht' := update_mem_multiUnitBox (zero_mem_multiUnitBox threeLayerWidths) 1
      (zero_mem_unitBox _)
    exact (csInf_le (hbdd_in _ _ hs' ht' s₀ hs₀) ⟨0, zero_mem_unitBox _, rfl⟩).trans
      ((le_abs_self _).trans (hbdd_box _ (update_mem_multiUnitBox hs' 0 hs₀) _
        (update_mem_multiUnitBox ht' 0 (zero_mem_unitBox _))))
  rw [h1, iteratedBoxSaddle_castSucc, show (0 : Fin 1).succ = (1 : Fin 2) from rfl, h2,
    iteratedBoxSaddle_last, layerBoxSaddle_apply]
  refine le_trans ?_ (le_csSup hlayer_up ⟨0, zero_mem_unitBox _, rfl⟩)
  exact le_csInf (Set.Nonempty.image _ (nonempty_unitBox _))
    fun _ ⟨t₁, ht₁, h⟩ ↦ h ▸ hlayer0_nonneg 0 (zero_mem_unitBox _) t₁ ht₁

/-- Erratum 2 counterexample (`README.md#formalization-notes` Item 2): on a 3-layer ReLU MLP
(`r = ![1, 2, 2, 2]`,
`ρ = 1`, `U = lpBall 1 1`), the primal worst-case class margin equals `-1` while Theorem 3's
iterated saddle RHS is `≥ 0` at both split depths `l = 0` and `l = 1`, strictly violating the
source equality claim (`-1 < 0 ≤ RHS`). -/
theorem theorem3_threeLayer_counterexample :
    ∃ (r : Fin 4 → ℕ) (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
      (y k : Fin (r (Fin.last 3))),
      sSup ((fun δ ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ))) '' lpBall 1 1) =
        -1 ∧
      (∀ l : Fin 2,
        0 ≤ iteratedBoxSaddle r l (theorem3InnerObj r θ x y k (lpBall 1 1) l) 0 0) ∧
      (∀ l : Fin 2,
        sSup ((fun δ ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ))) '' lpBall 1 1) <
          iteratedBoxSaddle r l (theorem3InnerObj r θ x y k (lpBall 1 1) l) 0 0) := by
  have hl : ∀ l : Fin 2,
      0 ≤ iteratedBoxSaddle threeLayerWidths l
        (theorem3InnerObj threeLayerWidths threeLayerCounterTheta 0 1 0 (lpBall 1 1) l) 0 0 := by
    intro l
    fin_cases l
    · exact threeLayerCounter_saddle_nonneg threeLayerCounter_inner0_eval
    · exact threeLayerCounter_saddle1_nonneg
  refine ⟨threeLayerWidths, threeLayerCounterTheta, 0, 1, 0, threeLayerCounter_primal_eq, hl,
    fun l ↦ ?_⟩
  rw [threeLayerCounter_primal_eq]
  linarith [hl l]

/-- Erratum 2 counterexample (`README.md#formalization-notes` Item 2) for Corollary 2
(`\label{cor:p-norm}`,
`p = 1`, `q = ∞`, `ρ = 1`): on the same 3-layer ReLU MLP, the primal worst-case class margin
equals `-1` while the dual saddle objective `corollary2DualObj` evaluates to `≥ 0`. -/
theorem corollary2_threeLayer_counterexample :
    ∃ (r : Fin 4 → ℕ) (θ : (reluMLPSpec r).Parameters) (x : Fin (r 0) → ℝ)
      (y k : Fin (r (Fin.last 3))),
      sSup ((fun δ ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ))) '' lpBall 1 1) =
        -1 ∧
      0 ≤ iteratedBoxSaddle r 0 (corollary2DualObj r θ x y k ∞ 1) 0 0 ∧
      sSup ((fun δ ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ))) '' lpBall 1 1) <
        iteratedBoxSaddle r 0 (corollary2DualObj r θ x y k ∞ 1) 0 0 := by
  have hnonneg := threeLayerCounter_saddle_nonneg threeLayerCounter_cor2_eval
  refine ⟨threeLayerWidths, threeLayerCounterTheta, 0, 1, 0, threeLayerCounter_primal_eq, hnonneg,
    ?_⟩
  rw [threeLayerCounter_primal_eq]
  linarith

/-! ### Erratum 3: MaxPool–ReLU conjugate counterexamples and index-mismatch witnesses -/

private def oneByTwoWindow : Fin 1 → Fin 1 → Finset (Fin 1 × Fin 2) :=
  fun _ _ ↦ Finset.univ

private lemma oneByTwoWindow_props :
    (∀ c d, (oneByTwoWindow c d).Nonempty) ∧
      (Pairwise fun cd₁ cd₂ : Fin 1 × Fin 1 ↦
        Disjoint (oneByTwoWindow cd₁.1 cd₁.2) (oneByTwoWindow cd₂.1 cd₂.2)) ∧
      (∀ i : Fin 1 × Fin 2, ∃ c d, i ∈ oneByTwoWindow c d) :=
  ⟨fun _ _ ↦ Finset.univ_nonempty,
   fun cd₁ cd₂ hne ↦ absurd (Subsingleton.elim cd₁ cd₂) hne,
   fun _ ↦ ⟨0, 0, Finset.mem_univ _⟩⟩

/-- Erratum 3 counterexample (`README.md#formalization-notes` Item 3) for Lemma 5(a): on a single
`1 × 2` pooling
window `I_{0,0} = {(0, 0), (0, 1)}` with `p_{0,0} = 1`, the dual vector `z = (2, -1)` satisfies the
source condition `0 ≤ ∑_{i ∈ I_{0,0}} z_i ≤ p_{0,0}`, yet `f^*(z) = ⊤ ≠ 0`. -/
theorem lemma5a_counterexample :
    ∃ (I : Fin 1 → Fin 1 → Finset (Fin 1 × Fin 2)) (hI_ne : ∀ c d, (I c d).Nonempty)
      (p : Fin 1 → Fin 1 → ℝ) (z : EuclideanSpace ℝ (Fin 1 × Fin 2)),
      (Pairwise fun cd₁ cd₂ : Fin 1 × Fin 1 ↦ Disjoint (I cd₁.1 cd₁.2) (I cd₂.1 cd₂.2)) ∧
      (∀ i : Fin 1 × Fin 2, ∃ c d, i ∈ I c d) ∧
      (∀ c d, 0 ≤ p c d) ∧
      (∀ c d, 0 ≤ ∑ i ∈ I c d, z.ofLp i ∧ ∑ i ∈ I c d, z.ofLp i ≤ p c d) ∧
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1 × Fin 2)))
        (maxPoolReluConvex I hI_ne p) z = ⊤ := by
  obtain ⟨hI_ne, hI_disj, hcov⟩ := oneByTwoWindow_props
  let p : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let z : EuclideanSpace ℝ (Fin 1 × Fin 2) := WithLp.toLp 2 fun i ↦ if i.2 = 0 then 2 else -1
  refine ⟨oneByTwoWindow, hI_ne, p, z, hI_disj, hcov, fun _ _ ↦ zero_le_one, fun c d ↦ ?_, ?_⟩
  · have hsum : ∑ i ∈ oneByTwoWindow 0 0, z.ofLp i = 1 := by
      simp [oneByTwoWindow, z, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num
    rw [Fin.eq_zero c, Fin.eq_zero d, hsum]
    norm_num [p]
  · rw [lemma5a_maxPoolRelu_conj_of_cover oneByTwoWindow hI_ne hI_disj hcov p z]
    have hfail : ¬ ∀ c d,
        (∀ i ∈ oneByTwoWindow c d, 0 ≤ z.ofLp i) ∧
          ∑ i ∈ oneByTwoWindow c d, z.ofLp i ≤ p c d := by
      intro h
      have h01 := (h 0 0).1 (0, 1) (Finset.mem_univ _)
      simp [z] at h01
      norm_num at h01
    rw [ite_eq_right hfail]

/-- Erratum 3 counterexample (`README.md#formalization-notes` Item 3) for Lemma 5(b): on a single
`1 × 2` pooling
window `I_{0,0} = {(0, 0), (0, 1)}` with `u = (0, 0)` and `q_{0,0} = 1`, the dual vector
`z = (-2, 1)` satisfies `-q_{0,0} ≤ ∑_{i ∈ I_{0,0}} z_i ≤ 0`, yet `g_*(z) = ⊥ ≠ 0`. -/
theorem lemma5b_counterexample :
    ∃ (I : Fin 1 → Fin 1 → Finset (Fin 1 × Fin 2)) (hI_ne : ∀ c d, (I c d).Nonempty)
      (u : Fin 1 × Fin 2 → ℝ) (q : Fin 1 → Fin 1 → ℝ) (z : EuclideanSpace ℝ (Fin 1 × Fin 2)),
      (Pairwise fun cd₁ cd₂ : Fin 1 × Fin 1 ↦ Disjoint (I cd₁.1 cd₁.2) (I cd₂.1 cd₂.2)) ∧
      (∀ i : Fin 1 × Fin 2, ∃ c d, i ∈ I c d) ∧
      (∀ i, 0 ≤ u i) ∧ (∀ c d, 0 ≤ q c d) ∧
      (∀ c d, (∑ i ∈ I c d, u i) - q c d ≤ ∑ i ∈ I c d, z.ofLp i ∧
        ∑ i ∈ I c d, z.ofLp i ≤ ∑ i ∈ I c d, u i) ∧
      VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ (Fin 1 × Fin 2)))
        (maxPoolReluConcave I hI_ne u q) z = ⊥ := by
  obtain ⟨hI_ne, hI_disj, hcov⟩ := oneByTwoWindow_props
  let u : Fin 1 × Fin 2 → ℝ := fun _ ↦ 0
  let q : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let z : EuclideanSpace ℝ (Fin 1 × Fin 2) := WithLp.toLp 2 fun i ↦ if i.2 = 0 then -2 else 1
  refine ⟨oneByTwoWindow, hI_ne, u, q, z, hI_disj, hcov, fun _ ↦ le_rfl, fun _ _ ↦ zero_le_one,
    fun c d ↦ ?_, ?_⟩
  · have hsum : ∑ i ∈ oneByTwoWindow 0 0, z.ofLp i = -1 := by
      simp [oneByTwoWindow, z, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num
    have husum : ∑ i ∈ oneByTwoWindow 0 0, u i = 0 := by simp [oneByTwoWindow, u]
    rw [Fin.eq_zero c, Fin.eq_zero d, hsum, husum]
    norm_num [q]
  · rw [lemma5b_maxPoolRelu_concaveConj_of_cover oneByTwoWindow hI_ne hI_disj hcov u q z]
    have hfail : ¬ ∀ c d, (∀ i ∈ oneByTwoWindow c d, z.ofLp i ≤ u i) ∧
        ∑ i ∈ oneByTwoWindow c d, u i - q c d ≤ ∑ i ∈ oneByTwoWindow c d, z.ofLp i := by
      intro h
      have h01 := (h 0 0).1 (0, 1) (Finset.mem_univ _)
      simp [z, u] at h01
      norm_num at h01
    rw [ite_eq_right hfail]

/-- Erratum 3 index-mismatch witness (`README.md#formalization-notes` Item 3): on
`I_{0,0} = {(0, 0), (0, 1)}` with
`u = (1, 1)` and `q_{0,0} = 1`, `z₁ = (1, 1/2)` satisfies `g_*(z₁) = 0` despite exceeding the
unsummed bound `1` (`3/2 > 1`), while `z₂ = (1/4, 1/4)` satisfies `0 ≤ z₂ ≤ 1` and
`0 ≤ ∑ z₂_i ≤ 1` yet yields `g_*(z₂) = ⊥` (`1/2 < 2 - 1`). -/
theorem lemma5b_index_mismatch_witness :
    ∃ (I : Fin 1 → Fin 1 → Finset (Fin 1 × Fin 2)) (hI_ne : ∀ c d, (I c d).Nonempty)
      (u : Fin 1 × Fin 2 → ℝ) (q : Fin 1 → Fin 1 → ℝ)
      (z₁ z₂ : EuclideanSpace ℝ (Fin 1 × Fin 2)),
      (Pairwise fun cd₁ cd₂ : Fin 1 × Fin 1 ↦ Disjoint (I cd₁.1 cd₁.2) (I cd₂.1 cd₂.2)) ∧
      (∀ i : Fin 1 × Fin 2, ∃ c d, i ∈ I c d) ∧
      (∀ i, u i = 1) ∧ (∀ c d, q c d = 1) ∧
      (1 < ∑ i ∈ I 0 0, z₁.ofLp i) ∧
      VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ (Fin 1 × Fin 2)))
        (maxPoolReluConcave I hI_ne u q) z₁ = 0 ∧
      (∀ i, 0 ≤ z₂.ofLp i ∧ z₂.ofLp i ≤ u i) ∧
      (0 ≤ ∑ i ∈ I 0 0, z₂.ofLp i ∧ ∑ i ∈ I 0 0, z₂.ofLp i ≤ 1) ∧
      VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ (Fin 1 × Fin 2)))
        (maxPoolReluConcave I hI_ne u q) z₂ = ⊥ := by
  obtain ⟨hI_ne, hI_disj, hcov⟩ := oneByTwoWindow_props
  let u : Fin 1 × Fin 2 → ℝ := fun _ ↦ 1
  let q : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let z₁ : EuclideanSpace ℝ (Fin 1 × Fin 2) :=
    WithLp.toLp 2 fun i ↦ if i.2 = 0 then 1 else 1 / 2
  let z₂ : EuclideanSpace ℝ (Fin 1 × Fin 2) := WithLp.toLp 2 fun _ ↦ 1 / 4
  have husum : ∑ i ∈ oneByTwoWindow 0 0, u i = 2 := by simp [oneByTwoWindow, u]
  have hz₁sum : ∑ i ∈ oneByTwoWindow 0 0, z₁.ofLp i = 3 / 2 := by
    simp [oneByTwoWindow, z₁, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num
  have hz₂sum : ∑ i ∈ oneByTwoWindow 0 0, z₂.ofLp i = 1 / 2 := by
    simp [oneByTwoWindow, z₂]; norm_num
  refine ⟨oneByTwoWindow, hI_ne, u, q, z₁, z₂, hI_disj, hcov, fun _ ↦ rfl, fun _ _ ↦ rfl,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hz₁sum]; norm_num
  · rw [lemma5b_maxPoolRelu_concaveConj_of_cover oneByTwoWindow hI_ne hI_disj hcov u q z₁]
    have hok : ∀ c d, (∀ i ∈ oneByTwoWindow c d, z₁.ofLp i ≤ u i) ∧
        ∑ i ∈ oneByTwoWindow c d, u i - q c d ≤ ∑ i ∈ oneByTwoWindow c d, z₁.ofLp i :=
      fun c d ↦ by
        refine ⟨fun i _ ↦ ?_, ?_⟩
        · fin_cases i <;> simp [z₁, u]; norm_num
        · simp only [Fin.eq_zero c, Fin.eq_zero d]
          rw [husum, hz₁sum]; norm_num [q]
    rw [ite_eq_left hok]
  · intro i; simp [z₂, u]; norm_num
  · rw [hz₂sum]; norm_num
  · rw [lemma5b_maxPoolRelu_concaveConj_of_cover oneByTwoWindow hI_ne hI_disj hcov u q z₂]
    have hfail : ¬ ∀ c d, (∀ i ∈ oneByTwoWindow c d, z₂.ofLp i ≤ u i) ∧
        ∑ i ∈ oneByTwoWindow c d, u i - q c d ≤ ∑ i ∈ oneByTwoWindow c d, z₂.ofLp i := by
      intro h
      have hbad := (h 0 0).2
      rw [husum, hz₂sum] at hbad
      norm_num [q] at hbad
    rw [ite_eq_right hfail]

/-! ### Non-vacuity witnesses on non-degenerate ReLU networks and 2D MaxPool–ReLU layers -/

private def twoByTwoW0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else -1

private noncomputable def twoByTwoB0 : Fin 2 → ℝ
  | 0 => 1
  | 1 => -1 / 2

private def twoByTwoW1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 2
    | 0, 1 => -1
    | 1, 0 => -1
    | _, _ => 1

private def twoByTwoB1 : Fin 2 → ℝ
  | 0 => 0
  | 1 => 3

private noncomputable def twoByTwoTheta : (reluMLPSpec twoByTwoWidths).Parameters
  | ⟨0, _⟩ => (twoByTwoW0, twoByTwoB0)
  | ⟨1, _⟩ => (twoByTwoW1, twoByTwoB1)

private def twoByTwoX : Fin 2 → ℝ
  | 0 => 1
  | 1 => 0

private lemma twoByTwo_preAct0 :
    preActivation twoByTwoWidths twoByTwoTheta twoByTwoX 0 =
      fun j : Fin 2 ↦ if j = 0 then 2 else -3 / 2 := by
  rw [preActivation_zero]
  change twoByTwoW0 *ᵥ twoByTwoX + twoByTwoB0 = _
  ext j
  fin_cases j <;>
    simp [twoByTwoW0, twoByTwoB0, twoByTwoX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    norm_num

private lemma twoLayerG1_twoByTwo_eval (m : Fin 2) (a : ℝ) :
    twoLayerG1 twoByTwoWidths twoByTwoTheta twoByTwoX m a =
      fun j : Fin 2 ↦ if j = 0 then 2 + a * twoByTwoW0 0 m else -3 / 2 + a * twoByTwoW0 1 m := by
  rw [twoLayerG1_def]
  change a • (twoByTwoW0 *ᵥ Pi.single m 1) + (twoByTwoW0 *ᵥ twoByTwoX + twoByTwoB0) = _
  ext j
  fin_cases j <;>
    simp [twoByTwoW0, twoByTwoB0, twoByTwoX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

private lemma twoLayerG2_twoByTwo_eval (m : Fin 2) (a : ℝ) (ha : |a| ≤ 1 / 4) :
    twoLayerG2 twoByTwoWidths twoByTwoTheta 0 1 (signGate (preActivation twoByTwoWidths
        twoByTwoTheta twoByTwoX 0)) twoByTwoX a m =
      -3 - 3 * a * twoByTwoW0 0 m := by
  have ht₀ : signGate (preActivation twoByTwoWidths twoByTwoTheta twoByTwoX 0) =
      fun j : Fin 2 ↦ if j = 0 then 1 else 0 := by
    rw [twoByTwo_preAct0]
    ext j
    fin_cases j
    · simp [signGate_apply, Real.sign_of_pos (by norm_num : (0 : ℝ) < 2)]
    · simp [signGate_apply, Real.sign_of_neg (by norm_num : (-3 / 2 : ℝ) < 0)]
  have hw1 : |twoByTwoW0 1 m| = 1 := by fin_cases m <;> simp [twoByTwoW0]
  have ha1 : |a * twoByTwoW0 1 m| ≤ 1 / 4 := by rw [abs_mul, hw1, mul_one]; exact ha
  have hc1 : -3 / 2 + a * twoByTwoW0 1 m ≤ 0 := by linarith [(abs_le.mp ha1).2]
  have hcw : twoByTwoW1.transpose *ᵥ classContrast (0 : Fin 2) 1 =
      fun j : Fin 2 ↦ if j = 0 then -3 else 2 := by
    ext j
    fin_cases j <;>
      simp [twoByTwoW1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  rw [twoLayerG2_apply, ht₀, twoLayerG1_twoByTwo_eval]
  change dotProduct (reluVec (twoByTwoW1.transpose *ᵥ classContrast (0 : Fin 2) 1))
      (reluVec fun j : Fin 2 ↦
        if j = 0 then 2 + a * twoByTwoW0 0 m else -3 / 2 + a * twoByTwoW0 1 m) -
    dotProduct (reluVec (-(twoByTwoW1.transpose *ᵥ classContrast (0 : Fin 2) 1)))
      (hadamard (fun j : Fin 2 ↦
        if j = 0 then 2 + a * twoByTwoW0 0 m else -3 / 2 + a * twoByTwoW0 1 m)
          (fun j : Fin 2 ↦ if j = 0 then 1 else 0)) +
    dotProduct (classContrast (0 : Fin 2) 1) twoByTwoB1 = _
  rw [hcw]
  simp only [dotProduct, Fin.sum_univ_two, reluVec_apply, hadamard_apply, Pi.neg_apply,
    classContrast_def, twoByTwoB1]
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte, Pi.sub_apply, Pi.single_apply, one_ne_zero,
    neg_neg]
  rw [max_eq_right (by norm_num : (-3 : ℝ) ≤ 0), max_eq_left (by norm_num : (0 : ℝ) ≤ 2),
    max_eq_left (by norm_num : (0 : ℝ) ≤ 3), max_eq_right (by norm_num : (-2 : ℝ) ≤ 0),
    max_eq_right hc1]
  ring

/-- Non-vacuity witness for the two-layer framework (`LossBounds`, `TwoLayerRUB`): exhibits a
non-degenerate `2 → 2 → 2` ReLU MLP with mixed-sign weights, nonzero biases, nonzero hidden
pre-activations, `DifferentiableAt`, exact Theorem 1 decomposition, positive perturbation radius
`ρ = 1 / 4`, strictly negative `twoLayerG2` bound certifying class `0` across `lpBall 1 (1 / 4)`,
and strict positivity of the dataset `twoLayerRubEmpiricalLoss` upper bound. -/
theorem twoLayer_rub_nonvacuous_witness :
    ∃ (r : Fin 3 → ℕ) (_ : NeZero (r 0)) (θ : (reluMLPSpec r).Parameters)
      (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last 2))) (ρ : ℝ),
      0 < ρ ∧ k ≠ y ∧
      (∀ j : Fin (r 1), preActivation r θ x 0 j ≠ 0) ∧
      DifferentiableAt ℝ (networkOutput r θ) x ∧
      sSup ((fun δ ↦ dotProduct (classContrast y k) (networkOutput r θ (x + δ))) ''
          lpBall 1 ρ) =
        sSup ((fun s ↦ sInf ((fun t ↦ sSup ((fun δ ↦
          dotProduct (twoLayerP r θ y k s - twoLayerQ r θ y k t) (preActivation r θ (x + δ) 0) +
            dotProduct (classContrast y k) (θ 1).2) '' lpBall 1 ρ)) '' unitBox (Fin (r 1)))) ''
              unitBox (Fin (r 1))) ∧
      (∀ δ ∈ lpBall 1 ρ, networkOutput r θ (x + δ) k < networkOutput r θ (x + δ) y) ∧
      robustEmpiricalLoss r crossEntropyLoss (lpBall 1 ρ) (fun _ : Fin 1 ↦ (x, y)) θ ≤
        twoLayerRubEmpiricalLoss r ρ (fun _ : Fin 1 ↦ (x, y)) θ ∧
      0 < twoLayerRubEmpiricalLoss r ρ (fun _ : Fin 1 ↦ (x, y)) θ := by
  have : NeZero (twoByTwoWidths 0) := ⟨by decide⟩
  have hz : ∀ j : Fin 2, preActivation twoByTwoWidths twoByTwoTheta twoByTwoX 0 j ≠ 0 := by
    intro j
    rw [twoByTwo_preAct0]
    fin_cases j <;> norm_num
  have hdiff := differentiableAt_twoLayer_of_preActivation_ne_zero twoByTwoWidths twoByTwoTheta hz
  have hthm1 := theorem1_twoLayer_decomposition twoByTwoWidths twoByTwoTheta twoByTwoX 0 1
    (nonempty_lpBall 1 (by norm_num)) (convex_lpBall le_rfl (1 / 4))
    (isBounded_lpBall le_rfl (1 / 4))
  have hg2_neg : ∀ k' : Fin 2, k' ≠ 0 →
      (Finset.univ.sup' Finset.univ_nonempty fun m : Fin 2 ↦
        max (twoLayerG2 twoByTwoWidths twoByTwoTheta 0 k'
            (signGate (preActivation twoByTwoWidths twoByTwoTheta twoByTwoX 0))
            twoByTwoX (1 / 4) m)
          (twoLayerG2 twoByTwoWidths twoByTwoTheta 0 k'
            (signGate (preActivation twoByTwoWidths twoByTwoTheta twoByTwoX 0))
            twoByTwoX (-(1 / 4)) m)) < 0 := by
    intro k' hk'
    have hk1 : k' = 1 := by fin_cases k' <;> [exact (hk' rfl).elim; rfl]
    rw [hk1, Finset.sup'_lt_iff]
    intro m _
    rw [twoLayerG2_twoByTwo_eval m (1 / 4) (by norm_num),
      twoLayerG2_twoByTwo_eval m (-(1 / 4)) (by norm_num), max_lt_iff]
    fin_cases m <;> simp [twoByTwoW0] <;> norm_num
  have hcert : ∀ δ ∈ lpBall 1 (1 / 4),
      networkOutput twoByTwoWidths twoByTwoTheta (twoByTwoX + δ) 1 <
        networkOutput twoByTwoWidths twoByTwoTheta (twoByTwoX + δ) 0 := fun δ hδ ↦
    twoLayer_certified_class_of_rub_neg twoByTwoWidths twoByTwoTheta twoByTwoX 0
      (by norm_num) (signGate_mem_unitBox _) hg2_neg hδ fin2_one_ne_zero
  have hrub := robustEmpiricalLoss_le_twoLayerRubEmpiricalLoss twoByTwoWidths
    (ρ := 1 / 4) (by norm_num) (fun _ : Fin 1 ↦ (twoByTwoX, 0)) twoByTwoTheta
  have hpos_rub : 0 < twoLayerRubEmpiricalLoss twoByTwoWidths (1 / 4)
      (fun _ : Fin 1 ↦ (twoByTwoX, 0)) twoByTwoTheta := by
    have h0_le : 0 ≤ robustEmpiricalLoss twoByTwoWidths crossEntropyLoss (lpBall 1 (1 / 4))
        (fun _ : Fin 1 ↦ (twoByTwoX, 0)) twoByTwoTheta := by
      rw [robustEmpiricalLoss_apply]
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg 1))
        (Finset.sum_nonneg fun _ _ ↦ ?_)
      have hbdd : BddAbove ((fun δ ↦ crossEntropyLoss 0
          (networkOutput twoByTwoWidths twoByTwoTheta (twoByTwoX + δ))) '' lpBall 1 (1 / 4)) :=
        ((isCompact_lpBall le_rfl (1 / 4)).image ((continuous_crossEntropyLoss 0).comp
          ((continuous_networkOutput twoByTwoWidths twoByTwoTheta).comp
            (continuous_const.add continuous_id)))).bddAbove
      exact (crossEntropyLoss_nonneg _ _).trans
        (le_csSup hbdd ⟨0, zero_mem_lpBall 1 (by norm_num), rfl⟩)
    have hneq0 : twoLayerRubEmpiricalLoss twoByTwoWidths (1 / 4)
        (fun _ : Fin 1 ↦ (twoByTwoX, 0)) twoByTwoTheta ≠ 0 := by
      rw [twoLayerRubEmpiricalLoss_apply, Fin.sum_univ_one, twoLayerRubSampleLoss_apply,
        Nat.cast_one, inv_one, one_mul]
      have hsum_gt : (1 : ℝ) < ∑ k : Fin 2, Real.exp
          (Finset.univ.sup' Finset.univ_nonempty fun m : Fin 2 ↦
            max (twoLayerG2 twoByTwoWidths twoByTwoTheta 0 k
                (signGate (preActivation twoByTwoWidths twoByTwoTheta twoByTwoX 0))
                twoByTwoX (1 / 4) m)
              (twoLayerG2 twoByTwoWidths twoByTwoTheta 0 k
                (signGate (preActivation twoByTwoWidths twoByTwoTheta twoByTwoX 0))
                twoByTwoX (-(1 / 4)) m)) := by
        rw [Fin.sum_univ_two]
        have he0 : Real.exp
            (Finset.univ.sup' Finset.univ_nonempty fun m : Fin 2 ↦
              max (twoLayerG2 twoByTwoWidths twoByTwoTheta 0 0
                  (signGate (preActivation twoByTwoWidths twoByTwoTheta twoByTwoX 0))
                  twoByTwoX (1 / 4) m)
                (twoLayerG2 twoByTwoWidths twoByTwoTheta 0 0
                  (signGate (preActivation twoByTwoWidths twoByTwoTheta twoByTwoX 0))
                  twoByTwoX (-(1 / 4)) m)) = 1 := by
          simp only [twoLayerG2_self, max_self, Finset.sup'_const, Real.exp_zero]
        rw [he0]
        linarith [Real.exp_pos (Finset.univ.sup' Finset.univ_nonempty fun m : Fin 2 ↦
          max (twoLayerG2 twoByTwoWidths twoByTwoTheta 0 1
              (signGate (preActivation twoByTwoWidths twoByTwoTheta twoByTwoX 0))
              twoByTwoX (1 / 4) m)
            (twoLayerG2 twoByTwoWidths twoByTwoTheta 0 1
              (signGate (preActivation twoByTwoWidths twoByTwoTheta twoByTwoX 0))
              twoByTwoX (-(1 / 4)) m))]
      exact (Real.log_pos hsum_gt).ne'
    exact lt_of_le_of_ne (h0_le.trans hrub) hneq0.symm
  exact ⟨twoByTwoWidths, inferInstance, twoByTwoTheta, twoByTwoX, 0, 1, 1 / 4, by norm_num,
    fin2_one_ne_zero, hz, hdiff, hthm1, hcert, hrub, hpos_rub⟩

private def threeByTwoW1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => 1
    | _, _ => -2

private def threeByTwoB1 : Fin 2 → ℝ
  | 0 => 0
  | 1 => 1

private def threeByTwoW2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 2
    | 0, 1 => -1
    | 1, 0 => -1
    | _, _ => 1

private def threeByTwoB2 : Fin 2 → ℝ
  | 0 => 3
  | 1 => 0

private noncomputable def threeByTwoTheta : (reluMLPSpec threeByTwoWidths).Parameters
  | ⟨0, _⟩ => (twoByTwoW0, twoByTwoB0)
  | ⟨1, _⟩ => (threeByTwoW1, threeByTwoB1)
  | ⟨2, _⟩ => (threeByTwoW2, threeByTwoB2)

private lemma threeByTwo_preAct0 :
    preActivation threeByTwoWidths threeByTwoTheta twoByTwoX 0 =
      fun j : Fin 2 ↦ if j = 0 then 2 else -3 / 2 := by
  rw [preActivation_zero]
  change twoByTwoW0 *ᵥ twoByTwoX + twoByTwoB0 = _
  ext j
  fin_cases j <;>
    simp [twoByTwoW0, twoByTwoB0, twoByTwoX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    norm_num

private lemma threeByTwo_preAct1 :
    preActivation threeByTwoWidths threeByTwoTheta twoByTwoX 1 =
      fun j : Fin 2 ↦ if j = 0 then 2 else 3 := by
  have hsucc := preActivation_succ (L := 1) threeByTwoWidths threeByTwoTheta twoByTwoX 0
  change preActivation threeByTwoWidths threeByTwoTheta twoByTwoX 1 =
    threeByTwoW1 *ᵥ reluVec (preActivation threeByTwoWidths threeByTwoTheta twoByTwoX 0) +
      threeByTwoB1 at hsucc
  rw [hsucc, threeByTwo_preAct0]
  ext j
  fin_cases j <;>
    simp [threeByTwoW1, threeByTwoB1, Matrix.mulVec, dotProduct, reluVec_apply,
      Fin.sum_univ_two] <;>
    norm_num

private lemma propNetGFinal_threeByTwo_eval (m : Fin 2) (a : ℝ) (ha : |a| ≤ 1 / 4) :
    propNetGFinal threeByTwoWidths threeByTwoTheta twoByTwoX 0 1
        (nominalSignGate threeByTwoWidths threeByTwoTheta twoByTwoX) a m =
      -3 - a * twoByTwoW0 0 m := by
  let t₀ := nominalSignGate threeByTwoWidths threeByTwoTheta twoByTwoX
  have ht₀_0 : t₀ 0 = fun j : Fin 2 ↦ if j = 0 then 1 else 0 := by
    dsimp only [t₀]
    rw [nominalSignGate_apply, show (0 : Fin 2).castSucc = 0 from rfl, threeByTwo_preAct0]
    ext j
    fin_cases j
    · simp [signGate_apply, Real.sign_of_pos (by norm_num : (0 : ℝ) < 2)]
    · simp [signGate_apply, Real.sign_of_neg (by norm_num : (-3 / 2 : ℝ) < 0)]
  have ht₀_1 : t₀ 1 = fun _ : Fin 2 ↦ 1 := by
    dsimp only [t₀]
    rw [nominalSignGate_apply, show (1 : Fin 2).castSucc = 1 from rfl, threeByTwo_preAct1]
    ext j
    fin_cases j
    · simp [signGate_apply, Real.sign_of_pos (by norm_num : (0 : ℝ) < 2)]
    · simp [signGate_apply, Real.sign_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hw0 : |twoByTwoW0 0 m| = 1 := by fin_cases m <;> simp [twoByTwoW0]
  have hw1 : |twoByTwoW0 1 m| = 1 := by fin_cases m <;> simp [twoByTwoW0]
  have ha0 : |a * twoByTwoW0 0 m| ≤ 1 / 4 := by rw [abs_mul, hw0, mul_one]; exact ha
  have ha1 : |a * twoByTwoW0 1 m| ≤ 1 / 4 := by rw [abs_mul, hw1, mul_one]; exact ha
  have hc0 : 0 ≤ 2 + a * twoByTwoW0 0 m := by linarith [(abs_le.mp ha0).1]
  have hc1 : -3 / 2 + a * twoByTwoW0 1 m ≤ 0 := by linarith [(abs_le.mp ha1).2]
  have h3pos : 0 ≤ 3 + a * twoByTwoW0 0 m := by linarith [(abs_le.mp ha0).1]
  have hg0pos : propNetG threeByTwoWidths threeByTwoTheta twoByTwoX t₀ m a 0 1 =
      fun j : Fin 2 ↦ if j = 0 then 2 + a * twoByTwoW0 0 m else -3 / 2 + a * twoByTwoW0 1 m := by
    rw [propNetG_zero]
    change (1 : ℝ) • (a • (twoByTwoW0 *ᵥ Pi.single m 1) +
        (twoByTwoW0 *ᵥ twoByTwoX + twoByTwoB0)) = _
    ext j
    fin_cases j <;>
      simp [twoByTwoW0, twoByTwoB0, twoByTwoX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      ring
  have hg0neg : propNetG threeByTwoWidths threeByTwoTheta twoByTwoX t₀ m a 0 (-1) =
      fun j : Fin 2 ↦
        if j = 0 then -(2 + a * twoByTwoW0 0 m) else -(-3 / 2 + a * twoByTwoW0 1 m) := by
    rw [propNetG_zero]
    change (-1 : ℝ) • (a • (twoByTwoW0 *ᵥ Pi.single m 1) +
        (twoByTwoW0 *ᵥ twoByTwoX + twoByTwoB0)) = _
    ext j
    fin_cases j <;>
      simp [twoByTwoW0, twoByTwoB0, twoByTwoX, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      ring
  have hrelu0 : reluVec (propNetG threeByTwoWidths threeByTwoTheta twoByTwoX t₀ m a 0 1) =
      fun j : Fin 2 ↦ if j = 0 then 2 + a * twoByTwoW0 0 m else 0 := by
    rw [hg0pos]; ext j; fin_cases j <;> simp [reluVec_apply, hc0, hc1]
  have hhad0 : hadamard (propNetG threeByTwoWidths threeByTwoTheta twoByTwoX t₀ m a 0 (-1))
      (t₀ 0) = fun j : Fin 2 ↦ if j = 0 then -(2 + a * twoByTwoW0 0 m) else 0 := by
    rw [hg0neg, ht₀_0]; ext j; fin_cases j <;> simp [hadamard_apply]
  have hposW1 : posPartMatrix ((1 : ℝ) • threeByTwoW1) =
      Matrix.of fun i j ↦ match i.val, j.val with
        | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 1 | _, _ => 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [threeByTwoW1]
  have hnegW1 : posPartMatrix ((-(1 : ℝ)) • threeByTwoW1) =
      Matrix.of fun i j ↦ match i.val, j.val with | 1, 1 => 2 | _, _ => 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [threeByTwoW1]
  have hg1pos : propNetG threeByTwoWidths threeByTwoTheta twoByTwoX t₀ m a (Fin.last 1) 1 =
      fun j : Fin 2 ↦ if j = 0 then 2 + a * twoByTwoW0 0 m else 3 + a * twoByTwoW0 0 m := by
    rw [show (Fin.last 1 : Fin 2) = (0 : Fin 1).succ from rfl, propNetG_succ]
    change posPartMatrix ((1 : ℝ) • threeByTwoW1) *ᵥ
        reluVec (propNetG threeByTwoWidths threeByTwoTheta twoByTwoX t₀ m a 0 1) +
      posPartMatrix ((-(1 : ℝ)) • threeByTwoW1) *ᵥ
        hadamard (propNetG threeByTwoWidths threeByTwoTheta twoByTwoX t₀ m a 0 (-1)) (t₀ 0) +
      (1 : ℝ) • threeByTwoB1 = _
    rw [hrelu0, hhad0, hposW1, hnegW1]
    ext j
    fin_cases j <;> simp [threeByTwoB1, Matrix.mulVec, dotProduct]; ring
  have hg1neg : propNetG threeByTwoWidths threeByTwoTheta twoByTwoX t₀ m a (Fin.last 1) (-1) =
      fun j : Fin 2 ↦
        if j = 0 then -(2 + a * twoByTwoW0 0 m) else -(3 + a * twoByTwoW0 0 m) := by
    rw [show (Fin.last 1 : Fin 2) = (0 : Fin 1).succ from rfl, propNetG_succ]
    change posPartMatrix ((-1 : ℝ) • threeByTwoW1) *ᵥ
        reluVec (propNetG threeByTwoWidths threeByTwoTheta twoByTwoX t₀ m a 0 1) +
      posPartMatrix ((-(-1 : ℝ)) • threeByTwoW1) *ᵥ
        hadamard (propNetG threeByTwoWidths threeByTwoTheta twoByTwoX t₀ m a 0 (-1)) (t₀ 0) +
      (-1 : ℝ) • threeByTwoB1 = _
    rw [show (-(-1 : ℝ)) = 1 from neg_neg 1, show (-1 : ℝ) = -(1 : ℝ) from rfl,
      hrelu0, hhad0, hposW1, hnegW1]
    ext j
    fin_cases j <;> simp [threeByTwoB1, Matrix.mulVec, dotProduct]; ring
  have hcw : threeByTwoW2.transpose *ᵥ classContrast (0 : Fin 2) 1 =
      fun j : Fin 2 ↦ if j = 0 then -3 else 2 := by
    ext j
    fin_cases j <;>
      simp [threeByTwoW2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  rw [propNetGFinal_apply]
  change dotProduct (reluVec (threeByTwoW2.transpose *ᵥ classContrast (0 : Fin 2) 1))
      (reluVec (propNetG threeByTwoWidths threeByTwoTheta twoByTwoX t₀ m a (Fin.last 1) 1)) +
    dotProduct (reluVec (-(threeByTwoW2.transpose *ᵥ classContrast (0 : Fin 2) 1)))
      (hadamard (propNetG threeByTwoWidths threeByTwoTheta twoByTwoX t₀ m a (Fin.last 1) (-1))
        (t₀ 1)) +
    dotProduct (classContrast (0 : Fin 2) 1) threeByTwoB2 = _
  rw [hg1pos, hg1neg, ht₀_1, hcw]
  simp only [dotProduct, Fin.sum_univ_two, reluVec_apply, hadamard_apply, Pi.neg_apply,
    classContrast_def, threeByTwoB2]
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte, Pi.sub_apply, Pi.single_apply, one_ne_zero,
    neg_neg]
  rw [max_eq_right (by norm_num : (-3 : ℝ) ≤ 0), max_eq_left (by norm_num : (0 : ℝ) ≤ 2),
    max_eq_left (by norm_num : (0 : ℝ) ≤ 3), max_eq_right (by norm_num : (-2 : ℝ) ≤ 0),
    max_eq_left h3pos]
  ring

/-- Non-vacuity witness for the multi-layer framework (`MultiLayerRUB`, `Certification`): exhibits
a non-degenerate 3-layer (`2 → 2 → 2 → 2`) ReLU MLP with mixed-sign weights, nonzero biases, nonzero
hidden pre-activations at `x = (1, 0)`, local linear exactness
`eventually_networkOutput_eq_linearApprox`, strictly negative `propNetGFinal` certification bound
over `lpBall 1 (1 / 4)`, dataset-level `robustEmpiricalLoss_le_multilayerRubEmpiricalLoss`, and
positive `arubEmpiricalCrossEntropyLoss`. -/
theorem threeLayer_rub_nonvacuous_witness :
    ∃ (r : Fin 4 → ℕ) (_ : NeZero (r 0)) (θ : (reluMLPSpec r).Parameters)
      (x : Fin (r 0) → ℝ) (y k : Fin (r (Fin.last 3))) (ρ : ℝ),
      0 < ρ ∧ k ≠ y ∧
      (∀ i : Fin 2, ∀ j : Fin (r i.castSucc.succ), preActivation r θ x i.castSucc j ≠ 0) ∧
      DifferentiableAt ℝ (networkOutput r θ) x ∧
      (∀ᶠ δ in nhds (0 : Fin (r 0) → ℝ),
        networkOutput r θ (x + δ) = networkOutput r θ x + networkJacobian r θ x *ᵥ δ) ∧
      (∀ δ ∈ lpBall 1 ρ, networkOutput r θ (x + δ) k < networkOutput r θ (x + δ) y) ∧
      robustEmpiricalLoss r crossEntropyLoss (lpBall 1 ρ) (fun _ : Fin 1 ↦ (x, y)) θ ≤
        multilayerRubEmpiricalLoss r ρ (fun _ : Fin 1 ↦ (x, y)) θ ∧
      0 < arubEmpiricalCrossEntropyLoss r ∞ ρ (fun _ : Fin 1 ↦ (x, y)) θ := by
  have : NeZero (threeByTwoWidths 0) := ⟨by decide⟩
  have hz : ∀ i : Fin 2, ∀ j : Fin 2,
      preActivation threeByTwoWidths threeByTwoTheta twoByTwoX i.castSucc j ≠ 0 := by
    intro i j
    fin_cases i
    · change preActivation threeByTwoWidths threeByTwoTheta twoByTwoX 0 j ≠ 0
      rw [threeByTwo_preAct0]
      fin_cases j <;> norm_num
    · change preActivation threeByTwoWidths threeByTwoTheta twoByTwoX 1 j ≠ 0
      rw [threeByTwo_preAct1]
      fin_cases j <;> norm_num
  have hdiff := differentiableAt_networkOutput_of_preActivation_ne_zero
    threeByTwoWidths threeByTwoTheta hz
  have hev := eventually_networkOutput_eq_linearApprox threeByTwoWidths threeByTwoTheta hz
  have hcert_bound : ∀ k' : Fin 2, k' ≠ 0 →
      (Finset.univ.sup' Finset.univ_nonempty fun m : Fin 2 ↦
        max (propNetGFinal threeByTwoWidths threeByTwoTheta twoByTwoX 0 k'
            (nominalSignGate threeByTwoWidths threeByTwoTheta twoByTwoX) (1 / 4) m)
          (propNetGFinal threeByTwoWidths threeByTwoTheta twoByTwoX 0 k'
            (nominalSignGate threeByTwoWidths threeByTwoTheta twoByTwoX) (-(1 / 4)) m)) < 0 := by
    intro k' hk'
    have hk1 : k' = 1 := by fin_cases k' <;> [exact (hk' rfl).elim; rfl]
    rw [hk1, Finset.sup'_lt_iff]
    intro m _
    rw [propNetGFinal_threeByTwo_eval m (1 / 4) (by norm_num),
      propNetGFinal_threeByTwo_eval m (-(1 / 4)) (by norm_num), max_lt_iff]
    fin_cases m <;> simp [twoByTwoW0] <;> norm_num
  have hcert : ∀ δ ∈ lpBall 1 (1 / 4),
      networkOutput threeByTwoWidths threeByTwoTheta (twoByTwoX + δ) 1 <
        networkOutput threeByTwoWidths threeByTwoTheta (twoByTwoX + δ) 0 := fun δ hδ ↦
    multilayer_certified_class_of_rub_neg threeByTwoWidths threeByTwoTheta twoByTwoX 0
      (by norm_num) (nominalSignGate_mem_multiUnitBox _ _ _) hcert_bound hδ fin2_one_ne_zero
  have hrub := robustEmpiricalLoss_le_multilayerRubEmpiricalLoss threeByTwoWidths
    (ρ := 1 / 4) (by norm_num) (fun _ : Fin 1 ↦ (twoByTwoX, 0)) threeByTwoTheta
  have harub_pos : 0 < arubEmpiricalCrossEntropyLoss threeByTwoWidths ∞ (1 / 4)
      (fun _ : Fin 1 ↦ (twoByTwoX, 0)) threeByTwoTheta := by
    rw [arubEmpiricalCrossEntropyLoss_apply, Fin.sum_univ_one, arubCrossEntropyLoss_apply,
      Nat.cast_one, inv_one, one_mul]
    refine Real.log_pos ?_
    rw [Fin.sum_univ_two, arubMarginApprox_self, Real.exp_zero]
    linarith [Real.exp_pos (arubMarginApprox ∞ (1 / 4) 0
      (networkOutput threeByTwoWidths threeByTwoTheta twoByTwoX)
      (networkJacobian threeByTwoWidths threeByTwoTheta twoByTwoX) 1)]
  exact ⟨threeByTwoWidths, inferInstance, threeByTwoTheta, twoByTwoX, 0, 1, 1 / 4, by norm_num,
    fin2_one_ne_zero, hz, hdiff, hev, hcert, hrub, harub_pos⟩

private lemma sum_pair_row (c : Fin 2) (f : Fin 2 × Fin 2 → ℝ) :
    ∑ i ∈ ({(c, (0 : Fin 2)), (c, (1 : Fin 2))} : Finset (Fin 2 × Fin 2)), f i =
      f (c, 0) + f (c, 1) :=
  Finset.sum_pair (fun h ↦ fin2_one_ne_zero (congrArg Prod.snd h).symm)

/-- Non-vacuity witness for convolutional MaxPool–ReLU duality (`ConvolutionalConjugate`):
constructs a `2 × 2` grid partitioned into two genuine `1 × 2` pooling windows `I c _ = {(c, 0),
(c, 1)}` with strictly positive weights `p, q`, strictly distinct nonzero input weights `u`, and
non-constant mixed-sign input `x`, verifying `maxPool2d_reluVec_eq` and both `lemma5a` and
`lemma5b` effective-domain characterizations. -/
theorem maxPoolRelu_nonvacuous_witness :
    ∃ (I : Fin 2 → Fin 1 → Finset (Fin 2 × Fin 2)) (hI_ne : ∀ c d, (I c d).Nonempty)
      (p q : Fin 2 → Fin 1 → ℝ) (u x : Fin 2 × Fin 2 → ℝ)
      (z_a z_b z_out : EuclideanSpace ℝ (Fin 2 × Fin 2)),
      (Pairwise fun cd₁ cd₂ : Fin 2 × Fin 1 ↦ Disjoint (I cd₁.1 cd₁.2) (I cd₂.1 cd₂.2)) ∧
      (∀ i : Fin 2 × Fin 2, ∃ c d, i ∈ I c d) ∧
      (∀ c d, 0 < p c d ∧ 0 < q c d) ∧
      (∀ c d, maxPool2d I hI_ne (reluVec x) c d = reluScalar (maxPool2d I hI_ne x c d)) ∧
      Convex ℝ {r : EuclideanSpace ℝ (Fin 2 × Fin 2) × ℝ |
        maxPoolReluConvex I hI_ne p r.1 ≤ (r.2 : EReal)} ∧
      ConcaveOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦
        dotProduct y.ofLp u - frobInner2d q (maxPool2d I hI_ne (reluVec y.ofLp))) ∧
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2 × Fin 2)))
        (maxPoolReluConvex I hI_ne p) z_a = 0 ∧
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2 × Fin 2)))
        (maxPoolReluConvex I hI_ne p) z_out = ⊤ ∧
      VariationalAnalysis.erealConcaveConjugate (innerₗ (EuclideanSpace ℝ (Fin 2 × Fin 2)))
        (maxPoolReluConcave I hI_ne u q) z_b = 0 := by
  let I : Fin 2 → Fin 1 → Finset (Fin 2 × Fin 2) := fun c _ ↦ {(c, 0), (c, 1)}
  have hI_ne : ∀ c d, (I c d).Nonempty := fun c _ ↦ ⟨(c, 0), by simp [I]⟩
  have hI_disj : Pairwise fun cd₁ cd₂ : Fin 2 × Fin 1 ↦
      Disjoint (I cd₁.1 cd₁.2) (I cd₂.1 cd₂.2) := by
    intro ⟨c₁, d₁⟩ ⟨c₂, d₂⟩ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have hc₁ : i.1 = c₁ := by
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hi₁
      rcases hi₁ with rfl | rfl <;> rfl
    have hc₂ : i.1 = c₂ := by
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hi₂
      rcases hi₂ with rfl | rfl <;> rfl
    exact hne (Prod.ext (hc₁.symm.trans hc₂) (Subsingleton.elim d₁ d₂))
  have hcov : ∀ i : Fin 2 × Fin 2, ∃ c d, i ∈ I c d := fun ⟨a, b⟩ ↦
    ⟨a, 0, by fin_cases b <;> simp [I]⟩
  let p : Fin 2 → Fin 1 → ℝ := fun c _ ↦ if c = 0 then 2 else 3
  let q : Fin 2 → Fin 1 → ℝ := fun c _ ↦ if c = 0 then 1 else 2
  let u : Fin 2 × Fin 2 → ℝ := fun i ↦ (i.1.val : ℝ) + 2 * (i.2.val : ℝ) + 1
  let x : Fin 2 × Fin 2 → ℝ :=
    fun i ↦ if i.1 = 0 then (if i.2 = 0 then -1 else 2) else (if i.2 = 0 then -2 else -1 / 2)
  let z_a : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 fun i ↦
    if i.1 = 0 then (if i.2 = 0 then 1 / 2 else 1) else (if i.2 = 0 then 1 else 3 / 2)
  let z_b : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 fun i ↦
    if i.1 = 0 then (if i.2 = 0 then 3 / 4 else 11 / 4) else (if i.2 = 0 then 1 else 7 / 2)
  let z_out : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 fun i ↦
    if i.1 = 0 ∧ i.2 = 0 then 3 else 0
  have hpq : ∀ c d, 0 < p c d ∧ 0 < q c d := fun c _ ↦ by
    fin_cases c <;> simp [p, q]
  have hp_nn : ∀ c d, 0 ≤ p c d := fun c d ↦ (hpq c d).1.le
  have hq_nn : ∀ c d, 0 ≤ q c d := fun c d ↦ (hpq c d).2.le
  refine ⟨I, hI_ne, p, q, u, x, z_a, z_b, z_out, hI_disj, hcov, hpq,
    fun c d ↦ maxPool2d_reluVec_eq I hI_ne x c d,
    convex_epigraph_maxPoolReluConvex I hI_ne hp_nn,
    concaveOn_sub_frobInner2d_maxPool2d_reluVec I hI_ne u hq_nn, ?_, ?_, ?_⟩
  · rw [lemma5a_maxPoolRelu_conj_of_cover I hI_ne hI_disj hcov p z_a]
    have hok : ∀ c d, (∀ i ∈ I c d, 0 ≤ z_a.ofLp i) ∧ ∑ i ∈ I c d, z_a.ofLp i ≤ p c d := by
      intro c d
      refine ⟨fun i _ ↦ ?_, ?_⟩
      · fin_cases i <;> norm_num [z_a]
      · change ∑ i ∈ ({(c, (0 : Fin 2)), (c, (1 : Fin 2))} : Finset (Fin 2 × Fin 2)),
            z_a.ofLp i ≤ p c d
        rw [sum_pair_row]
        fin_cases c <;> norm_num [z_a, p]
    rw [ite_eq_left hok]
  · rw [lemma5a_maxPoolRelu_conj_of_cover I hI_ne hI_disj hcov p z_out]
    have hfail : ¬ ∀ c d, (∀ i ∈ I c d, 0 ≤ z_out.ofLp i) ∧
        ∑ i ∈ I c d, z_out.ofLp i ≤ p c d := by
      intro h
      have h0 := (h 0 0).2
      change ∑ i ∈ ({((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2))} :
          Finset (Fin 2 × Fin 2)), z_out.ofLp i ≤ p 0 0 at h0
      rw [sum_pair_row] at h0
      simp [z_out, p] at h0
      norm_num at h0
    rw [ite_eq_right hfail]
  · rw [lemma5b_maxPoolRelu_concaveConj_of_cover I hI_ne hI_disj hcov u q z_b]
    have hok : ∀ c d, (∀ i ∈ I c d, z_b.ofLp i ≤ u i) ∧
        ∑ i ∈ I c d, u i - q c d ≤ ∑ i ∈ I c d, z_b.ofLp i := by
      intro c d
      refine ⟨fun i _ ↦ ?_, ?_⟩
      · fin_cases i <;> simp [z_b, u] <;> norm_num
      · change ∑ i ∈ ({(c, (0 : Fin 2)), (c, (1 : Fin 2))} : Finset (Fin 2 × Fin 2)), u i -
            q c d ≤
          ∑ i ∈ ({(c, (0 : Fin 2)), (c, (1 : Fin 2))} : Finset (Fin 2 × Fin 2)), z_b.ofLp i
        rw [sum_pair_row, sum_pair_row]
        fin_cases c <;> simp [z_b, u, q] <;> norm_num
    rw [ite_eq_left hok]

end Papers.arxiv_2112_09279
