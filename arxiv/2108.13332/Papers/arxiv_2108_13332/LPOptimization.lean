module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarnab Mitra, Lev Tauz, Lara Dolecek,
   "Overcoming Data Availability Attacks in Blockchain Systems: Short Code-Length LDPC Code
   Design for Coded Merkle Tree", arXiv:2108.13332 (v3), https://arxiv.org/abs/2108.13332, DOI:
   https://doi.org/10.1109/TCOMM.2022.3194138. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import Papers.arxiv_2108_13332.LPSampling

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Epigraph Linear Programs and Strong Duality for CMT Sampling

This module formalizes the base-layer and multi-layer epigraph linear programs of Section IV
(Eq. (1)) and Section IV-A (Eq. (2)) of Mitra–Tauz–Dolecek (`arXiv:2108.13332v3`) under standard
Lean axioms:
1. **Base-layer epigraph LP**: `baseLPObj`, `baseLPMatrix`, `baseLPRhs`, exact primal-feasibility
   equivalence `baseLP_isUnrestrictedIneqPrimalFeasible_iff`, and existence of optimal strategies
   with strong dual certificates `exists_baseLP_optimal`.
2. **Multi-layer epigraph LP**: `layerScale` ($\xi^{(j)}$), `fullLPObj`, `fullLPMatrix`,
   `fullLPRhs`, `fullLP_isUnrestrictedIneqPrimalFeasible_iff`, and `exists_fullLP_optimal`.
3. **Concrete witness on `cmtFig2`**: `exists_cmtFig2_fullLP_witness` instantiating
   `exists_fullLP_optimal` and `layer_strFailureProb_le` on the `(16, 1/2, 4, 3)` CMT `cmtFig2` with
   explicit $\mathbb{F}_2$ parity-check matrices.

## Main declarations

- `Papers.arxiv_2108_13332.baseLPObj`, `Papers.arxiv_2108_13332.baseLPMatrix`,
  `Papers.arxiv_2108_13332.baseLPRhs`,
  `Papers.arxiv_2108_13332.baseLP_isUnrestrictedIneqPrimalFeasible_iff`,
  `Papers.arxiv_2108_13332.exists_baseLP_optimal`.
- `Papers.arxiv_2108_13332.layerScale`, `Papers.arxiv_2108_13332.fullLPObj`,
  `Papers.arxiv_2108_13332.fullLPMatrix`, `Papers.arxiv_2108_13332.fullLPRhs`,
  `Papers.arxiv_2108_13332.fullLP_isUnrestrictedIneqPrimalFeasible_iff`,
  `Papers.arxiv_2108_13332.exists_fullLP_optimal`,
  `Papers.arxiv_2108_13332.exists_cmtFig2_fullLP_witness`.

## Source correspondence

- `ms.tex`:
  - Section IV (Eq. (1)): `baseLPObj`, `baseLPMatrix`, `baseLPRhs`,
    `baseLP_isUnrestrictedIneqPrimalFeasible_iff`, `exists_baseLP_optimal`.
  - Section IV-A (Eq. (2)): `layerScale`, `fullLPObj`, `fullLPMatrix`,
    `fullLPRhs`, `fullLP_isUnrestrictedIneqPrimalFeasible_iff`, `exists_fullLP_optimal`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2108_13332

open InformationTheory

/-! ### 4. Epigraph Linear Programs and Strong Duality -/

section BaseEpigraphLP

variable {ρ F : Type*} [Zero F] [DecidableEq F]

/-- Objective of the base-layer epigraph LP:
`max(max_k (1 - (Π *ᵥ x)_k), θ * (1 - β_l μ))`. -/
noncomputable def baseLPObj {n : ℕ} (H : Matrix ρ (Fin n) F) (μ : ℕ) (θ : ℝ)
    (x : Fin n → ℝ) (βL : ℝ) : ℝ := by
  classical
  exact if h : (smallStoppingSets H μ).Nonempty then
    max ((Finset.univ : Finset ↥(smallStoppingSets H μ)).sup'
      (Finset.univ_nonempty_iff.mpr ⟨⟨_, h.choose_spec⟩⟩)
      (fun k ↦ 1 - (stoppingSetMatrix H μ *ᵥ x) k)) (θ * (1 - βL * (μ : ℝ)))
  else θ * (1 - βL * (μ : ℝ))

/-- Definitional expansion of `baseLPObj`. -/
theorem baseLPObj_def {n : ℕ} (H : Matrix ρ (Fin n) F) (μ : ℕ) (θ : ℝ)
    (x : Fin n → ℝ) (βL : ℝ) :
    baseLPObj H μ θ x βL = by
      classical
      exact if h : (smallStoppingSets H μ).Nonempty then
        max ((Finset.univ : Finset ↥(smallStoppingSets H μ)).sup'
          (Finset.univ_nonempty_iff.mpr ⟨⟨_, h.choose_spec⟩⟩)
          (fun k ↦ 1 - (stoppingSetMatrix H μ *ᵥ x) k)) (θ * (1 - βL * (μ : ℝ)))
      else θ * (1 - βL * (μ : ℝ)) := rfl

/-- Evaluation of `baseLPObj` when `smallStoppingSets H μ` is nonempty. -/
theorem baseLPObj_eq_of_nonempty {n : ℕ} (H : Matrix ρ (Fin n) F) (μ : ℕ) (θ : ℝ)
    (x : Fin n → ℝ) (βL : ℝ) (hne : (smallStoppingSets H μ).Nonempty) :
    baseLPObj H μ θ x βL =
      max ((Finset.univ : Finset ↥(smallStoppingSets H μ)).sup'
        (Finset.univ_nonempty_iff.mpr ⟨⟨_, hne.choose_spec⟩⟩)
        (fun k ↦ 1 - (stoppingSetMatrix H μ *ᵥ x) k)) (θ * (1 - βL * (μ : ℝ))) := by
  rw [baseLPObj_def]; simp only [hne, ↓reduceDIte]

/-- Pack `(x, β_l, t)` into `Fin n ⊕ Unit ⊕ Unit` for the base-layer LP. -/
def baseLPPack {n : ℕ} (x : Fin n → ℝ) (βL t : ℝ) : Fin n ⊕ Unit ⊕ Unit → ℝ :=
  Sum.elim x (Sum.elim (fun _ ↦ βL) (fun _ ↦ t))

/-- Every vector `z : Fin n ⊕ Unit ⊕ Unit → ℝ` decomposes as `baseLPPack`. -/
theorem baseLPPack_unpack {n : ℕ} (z : Fin n ⊕ Unit ⊕ Unit → ℝ) :
    baseLPPack (fun i ↦ z (.inl i)) (z (.inr (.inl ()))) (z (.inr (.inr ()))) = z := by
  ext r; rcases r with i | (_ | _) <;> rfl

/-- Cost vector `(0, 0, 1)` selecting `t` in the base-layer LP. -/
def baseLPCost {n : ℕ} : Fin n ⊕ Unit ⊕ Unit → ℝ := Sum.elim 0 (Sum.elim 0 fun _ ↦ 1)

/-- Inner product with `baseLPCost` equals `t`. -/
@[simp] theorem baseLPCost_dotProduct {n : ℕ} (x : Fin n → ℝ) (βL t : ℝ) :
    baseLPCost ⬝ᵥ baseLPPack x βL t = t := by simp [dotProduct, baseLPCost, baseLPPack]

/-- Inequality matrix `A` for the epigraph encoding `A *ᵥ z ≥ b` of the base-layer LP. -/
noncomputable def baseLPMatrix {n : ℕ} (H : Matrix ρ (Fin n) F) (μ : ℕ) (θ : ℝ) :
    Matrix ((Fin n ⊕ Fin n) ⊕ (Unit ⊕ Unit ⊕ Unit) ⊕ (↥(smallStoppingSets H μ) ⊕ Unit))
      (Fin n ⊕ Unit ⊕ Unit) ℝ :=
  Matrix.of fun r c ↦ match r with
    | .inl (.inl i) => match c with
      | .inl j => if j = i then 1 else 0 | .inr (.inl ()) => -1 | .inr (.inr ()) => 0
    | .inl (.inr i) => match c with | .inl j => if j = i then -1 else 0 | .inr _ => 0
    | .inr (.inl (.inl ())) => match c with | .inr (.inl ()) => 1 | _ => 0
    | .inr (.inl (.inr (.inl ()))) => match c with | .inl _ => 1 | .inr _ => 0
    | .inr (.inl (.inr (.inr ()))) => match c with | .inl _ => -1 | .inr _ => 0
    | .inr (.inr (.inl k)) => match c with
      | .inl j => stoppingSetMatrix H μ k j | .inr (.inl ()) => 0 | .inr (.inr ()) => 1
    | .inr (.inr (.inr ())) => match c with
      | .inl _ => 0 | .inr (.inl ()) => θ * (μ : ℝ) | .inr (.inr ()) => 1

/-- Right-hand side `b` for the epigraph encoding `A *ᵥ z ≥ b` of the base-layer LP. -/
def baseLPRhs {n : ℕ} (H : Matrix ρ (Fin n) F) (μ : ℕ) (θ : ℝ) :
    (Fin n ⊕ Fin n) ⊕ (Unit ⊕ Unit ⊕ Unit) ⊕ (↥(smallStoppingSets H μ) ⊕ Unit) → ℝ
  | .inl (.inl _) => 0
  | .inl (.inr _) => -1
  | .inr (.inl (.inl ())) => 0
  | .inr (.inl (.inr (.inl ()))) => 1
  | .inr (.inl (.inr (.inr ()))) => -1
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr ())) => θ

private lemma baseLPMatrix_mulVec_pack {n : ℕ} (H : Matrix ρ (Fin n) F) (μ : ℕ) (θ : ℝ)
    (x : Fin n → ℝ) (βL t : ℝ) :
    (∀ i, (baseLPMatrix H μ θ *ᵥ baseLPPack x βL t) (.inl (.inl i)) = x i - βL) ∧
    (∀ i, (baseLPMatrix H μ θ *ᵥ baseLPPack x βL t) (.inl (.inr i)) = -x i) ∧
    ((baseLPMatrix H μ θ *ᵥ baseLPPack x βL t) (.inr (.inl (.inl ()))) = βL) ∧
    ((baseLPMatrix H μ θ *ᵥ baseLPPack x βL t) (.inr (.inl (.inr (.inl ())))) = ∑ i, x i) ∧
    ((baseLPMatrix H μ θ *ᵥ baseLPPack x βL t) (.inr (.inl (.inr (.inr ())))) = -∑ i, x i) ∧
    (∀ k, (baseLPMatrix H μ θ *ᵥ baseLPPack x βL t) (.inr (.inr (.inl k))) =
      (stoppingSetMatrix H μ *ᵥ x) k + t) ∧
    ((baseLPMatrix H μ θ *ᵥ baseLPPack x βL t) (.inr (.inr (.inr ()))) =
      θ * (μ : ℝ) * βL + t) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, ?_, fun k ↦ ?_, ?_⟩ <;>
    simp [Matrix.mulVec, dotProduct, baseLPMatrix, baseLPPack, Fintype.sum_sum_type,
      Finset.sum_neg_distrib]
  ring

/-- Exact primal-feasibility equivalence for the base-layer epigraph LP. -/
theorem baseLP_isUnrestrictedIneqPrimalFeasible_iff {n : ℕ} (H : Matrix ρ (Fin n) F)
    (μ : ℕ) (θ : ℝ) (x : Fin n → ℝ) (βL t : ℝ) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible (baseLPMatrix H μ θ) (baseLPRhs H μ θ)
        (baseLPPack x βL t) ↔
      IsBaseSamplingStrategy x βL ∧ baseLPObj H μ θ x βL ≤ t := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := baseLPMatrix_mulVec_pack H μ θ x βL t
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, isBaseSamplingStrategy_iff,
    baseLPObj_def]
  constructor
  · intro hfeas
    have hsum1 : 1 ≤ ∑ i, x i := by
      have hi := hfeas (.inr (.inl (.inr (.inl ())))); rw [h4, baseLPRhs] at hi; exact hi
    have hsum2 : ∑ i, x i ≤ 1 := by
      have hi := hfeas (.inr (.inl (.inr (.inr ())))); rw [h5, baseLPRhs] at hi; linarith
    have hstrong : θ * (1 - βL * (μ : ℝ)) ≤ t := by
      have hi := hfeas (.inr (.inr (.inr ()))); rw [h7, baseLPRhs] at hi; linarith
    refine ⟨⟨fun i ↦ ⟨by have hi := hfeas (.inl (.inl i)); rw [h1, baseLPRhs] at hi; linarith,
      by have hi := hfeas (.inl (.inr i)); rw [h2, baseLPRhs] at hi; linarith⟩,
      by have hi := hfeas (.inr (.inl (.inl ()))); rw [h3, baseLPRhs] at hi; exact hi,
      le_antisymm hsum2 hsum1⟩, ?_⟩
    split_ifs with hne
    · refine max_le (Finset.sup'_le _ _ fun k _ ↦ ?_) hstrong
      have hk := hfeas (.inr (.inr (.inl k))); rw [h6, baseLPRhs] at hk; linarith
    · exact hstrong
  · rintro ⟨⟨hbounds, hβ, hsum⟩, hobj⟩ r
    have hstrong : θ * (1 - βL * (μ : ℝ)) ≤ t := by
      split_ifs at hobj
      · exact (le_max_right _ _).trans hobj
      · exact hobj
    rcases r with (i | i) | ((⟨⟩ | (⟨⟩ | ⟨⟩)) | (k | ⟨⟩))
    · rw [h1, baseLPRhs]; linarith [(hbounds i).1]
    · rw [h2, baseLPRhs]; linarith [(hbounds i).2]
    · rw [h3, baseLPRhs]; exact hβ
    · rw [h4, baseLPRhs]; exact hsum.ge
    · rw [h5, baseLPRhs]; linarith
    · rw [h6, baseLPRhs]
      have hne : (smallStoppingSets H μ).Nonempty := ⟨k.1, k.2⟩
      simp only [hne, ↓reduceDIte] at hobj
      have hk := (Finset.le_sup' (fun k' : ↥(smallStoppingSets H μ) ↦
        1 - (stoppingSetMatrix H μ *ᵥ x) k') (Finset.mem_univ k)).trans
        ((le_max_left _ _).trans hobj)
      linarith
    · rw [h7, baseLPRhs]; linarith

/-- Existence and strong LP duality for the base-layer epigraph LP. -/
theorem exists_baseLP_optimal {n : ℕ} (hn : 0 < n) (H : Matrix ρ (Fin n) F) (μ : ℕ) (θ : ℝ) :
    ∃ (x : Fin n → ℝ) (βL t : ℝ)
      (y : (Fin n ⊕ Fin n) ⊕ (Unit ⊕ Unit ⊕ Unit) ⊕ (↥(smallStoppingSets H μ) ⊕ Unit) → ℝ),
      IsBaseSamplingStrategy x βL ∧ t = baseLPObj H μ θ x βL ∧
      (∀ x' βL', IsBaseSamplingStrategy x' βL' →
        baseLPObj H μ θ x βL ≤ baseLPObj H μ θ x' βL') ∧
      LinearProgramming.IsUnrestrictedIneqPrimalOptimal (baseLPMatrix H μ θ)
        (baseLPRhs H μ θ) baseLPCost (baseLPPack x βL t) ∧
      LinearProgramming.IsUnrestrictedIneqDualOptimal (baseLPMatrix H μ θ)
        (baseLPRhs H μ θ) baseLPCost y ∧
      t = baseLPRhs H μ θ ⬝ᵥ y := by
  classical
  let x₀ : Fin n → ℝ := fun _ ↦ (1 : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx₀ : IsBaseSamplingStrategy x₀ 0 :=
    ⟨fun _ ↦ ⟨div_nonneg zero_le_one hn_pos.le, div_le_one_of_le₀ h1_le_n hn_pos.le⟩, le_rfl,
      by simp [x₀, hn_pos.ne']⟩
  have hfeas : ∃ z, LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (baseLPMatrix H μ θ) (baseLPRhs H μ θ) z :=
    ⟨baseLPPack x₀ 0 (baseLPObj H μ θ x₀ 0),
      (baseLP_isUnrestrictedIneqPrimalFeasible_iff H μ θ x₀ 0 _).mpr ⟨hx₀, le_rfl⟩⟩
  have hbdd : BddBelow ((baseLPCost ⬝ᵥ ·) ''
      {z | LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (baseLPMatrix H μ θ) (baseLPRhs H μ θ) z}) := by
    refine ⟨min θ (θ * (1 - (μ : ℝ))), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [← baseLPPack_unpack z] at hz ⊢
    obtain ⟨hxβ, hobj⟩ := (baseLP_isUnrestrictedIneqPrimalFeasible_iff H μ θ _ _ _).mp hz
    have hstrong : θ * (1 - z (.inr (.inl ())) * (μ : ℝ)) ≤ baseLPObj H μ θ
        (fun i ↦ z (.inl i)) (z (.inr (.inl ()))) := by
      rw [baseLPObj_def]; split_ifs
      · exact le_max_right _ _
      · exact le_rfl
    have hβ_le : z (.inr (.inl ())) ≤ 1 := hxβ.beta_le_one hn
    have hβ_ge : 0 ≤ z (.inr (.inl ())) := hxβ.nonneg_beta
    have hμ_ge : (0 : ℝ) ≤ (μ : ℝ) := Nat.cast_nonneg μ
    have hmin : min θ (θ * (1 - (μ : ℝ))) ≤ θ * (1 - z (.inr (.inl ())) * (μ : ℝ)) := by
      rcases le_total 0 θ with hθ | hθ
      · exact min_le_of_right_le (mul_le_mul_of_nonneg_left (by nlinarith) hθ)
      · refine min_le_of_left_le ?_
        have h1 : 1 - z (.inr (.inl ())) * (μ : ℝ) ≤ 1 := by nlinarith
        have := mul_le_mul_of_nonpos_left h1 hθ; linarith
    dsimp only; rw [baseLPCost_dotProduct]
    exact hmin.trans (hstrong.trans hobj)
  obtain ⟨z, y, hz_opt, hy_opt, hgap⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow
      hfeas hbdd
  let x : Fin n → ℝ := fun i ↦ z (.inl i)
  let βL : ℝ := z (.inr (.inl ()))
  let t : ℝ := z (.inr (.inr ()))
  have hz_unpack : baseLPPack x βL t = z := baseLPPack_unpack z
  have hz_opt' : LinearProgramming.IsUnrestrictedIneqPrimalOptimal (baseLPMatrix H μ θ)
      (baseLPRhs H μ θ) baseLPCost (baseLPPack x βL t) := hz_unpack.symm ▸ hz_opt
  obtain ⟨hxβ, hobj_le⟩ := (baseLP_isUnrestrictedIneqPrimalFeasible_iff H μ θ x βL t).mp
    hz_opt'.isUnrestrictedIneqPrimalFeasible
  have hle_obj : t ≤ baseLPObj H μ θ x βL := by
    simpa [baseLPCost_dotProduct] using hz_opt'.le_dotProduct
      ((baseLP_isUnrestrictedIneqPrimalFeasible_iff H μ θ x βL _).mpr ⟨hxβ, le_rfl⟩)
  have ht_eq : t = baseLPObj H μ θ x βL := le_antisymm hle_obj hobj_le
  rw [← hz_unpack, baseLPCost_dotProduct] at hgap
  refine ⟨x, βL, t, y, hxβ, ht_eq, fun x' βL' hxβ' ↦ ?_, hz_opt', hy_opt, hgap⟩
  simpa [baseLPCost_dotProduct, ← ht_eq] using hz_opt'.le_dotProduct
    ((baseLP_isUnrestrictedIneqPrimalFeasible_iff H μ θ x' βL' _).mpr ⟨hxβ', le_rfl⟩)

end BaseEpigraphLP

section FullEpigraphLP

/-- Layer scaling factor `ξ^(j)`: `1 / 2` for intermediate layers `j < l` and `1` at the base. -/
noncomputable def layerScale (P : CMTLayout) (j : Fin P.layers) : ℝ :=
  if j.1 + 1 < P.layers then 1 / 2 else 1

/-- Definitional expansion of `layerScale`. -/
theorem layerScale_def (P : CMTLayout) (j : Fin P.layers) :
    layerScale P j = if j.1 + 1 < P.layers then 1 / 2 else 1 := rfl

/-- Nonnegativity of `layerScale`. -/
theorem layerScale_nonneg (P : CMTLayout) (j : Fin P.layers) : 0 ≤ layerScale P j := by
  rw [layerScale_def]; split_ifs <;> norm_num

/-- Upper bound `layerScale ≤ 1`. -/
theorem layerScale_le_one (P : CMTLayout) (j : Fin P.layers) : layerScale P j ≤ 1 := by
  rw [layerScale_def]; split_ifs <;> norm_num

/-- Objective of the multi-layer epigraph LP:
`max(max_j max_k (1 - (Δ^(j) *ᵥ x)_k), max_j θ^(j) (1 - ξ^(j) β^(j) μ_j))`. -/
noncomputable def fullLPObj (P : CMTLayout) {ρ : Fin P.layers → Type*} {F : Type*}
    [Zero F] [DecidableEq F] (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (μ : Fin P.layers → ℕ) (θ : Fin P.layers → ℝ) (x : Fin P.nBase → ℝ)
    (β : Fin P.layers → ℝ) : ℝ :=
  let strongTerm : ℝ := (Finset.univ : Finset (Fin P.layers)).sup'
    ⟨P.topLayer, Finset.mem_univ _⟩ fun j ↦ θ j * (1 - layerScale P j * β j * (μ j : ℝ))
  @dite ℝ (Nonempty (Σ j : Fin P.layers, ↥(smallStoppingSets (H j) (μ j))))
    (Classical.propDecidable _)
    (fun h ↦ max ((Finset.univ : Finset (Σ j : Fin P.layers, ↥(smallStoppingSets (H j) (μ j)))).sup'
      (Finset.univ_nonempty_iff.mpr h)
      fun p ↦ 1 - (merkleStoppingMatrix P p.1 (H p.1) (μ p.1) *ᵥ x) p.2) strongTerm)
    (fun _ ↦ strongTerm)

/-- Definitional expansion of `fullLPObj`. -/
theorem fullLPObj_def (P : CMTLayout) {ρ : Fin P.layers → Type*} {F : Type*}
    [Zero F] [DecidableEq F] (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (μ : Fin P.layers → ℕ) (θ : Fin P.layers → ℝ) (x : Fin P.nBase → ℝ)
    (β : Fin P.layers → ℝ) :
    fullLPObj P H μ θ x β =
      let strongTerm : ℝ := (Finset.univ : Finset (Fin P.layers)).sup'
        ⟨P.topLayer, Finset.mem_univ _⟩ fun j ↦ θ j * (1 - layerScale P j * β j * (μ j : ℝ))
      @dite ℝ (Nonempty (Σ j : Fin P.layers, ↥(smallStoppingSets (H j) (μ j))))
        (Classical.propDecidable _)
        (fun h ↦ max
          ((Finset.univ : Finset (Σ j : Fin P.layers, ↥(smallStoppingSets (H j) (μ j)))).sup'
            (Finset.univ_nonempty_iff.mpr h)
            fun p ↦ 1 - (merkleStoppingMatrix P p.1 (H p.1) (μ p.1) *ᵥ x) p.2) strongTerm)
        (fun _ ↦ strongTerm) := rfl

/-- Nested layer-by-layer form of `fullLPObj` when every layer has nonempty `smallStoppingSets`. -/
theorem fullLPObj_eq_of_nonempty (P : CMTLayout) {ρ : Fin P.layers → Type*} {F : Type*}
    [Zero F] [DecidableEq F] (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (μ : Fin P.layers → ℕ) (θ : Fin P.layers → ℝ) (x : Fin P.nBase → ℝ)
    (β : Fin P.layers → ℝ) (hne : ∀ j : Fin P.layers, (smallStoppingSets (H j) (μ j)).Nonempty) :
    fullLPObj P H μ θ x β =
      max ((Finset.univ : Finset (Fin P.layers)).sup' ⟨P.topLayer, Finset.mem_univ _⟩ fun j ↦
          (Finset.univ : Finset ↥(smallStoppingSets (H j) (μ j))).sup'
            (Finset.univ_nonempty_iff.mpr ⟨⟨_, (hne j).choose_spec⟩⟩)
            fun k ↦ 1 - (merkleStoppingMatrix P j (H j) (μ j) *ᵥ x) k)
        ((Finset.univ : Finset (Fin P.layers)).sup' ⟨P.topLayer, Finset.mem_univ _⟩
          fun j ↦ θ j * (1 - layerScale P j * β j * (μ j : ℝ))) := by
  have hsig : Nonempty (Σ j : Fin P.layers, ↥(smallStoppingSets (H j) (μ j))) :=
    ⟨⟨P.topLayer, ⟨_, (hne P.topLayer).choose_spec⟩⟩⟩
  rw [fullLPObj_def]
  simp only [hsig, ↓reduceDIte]
  congr 1
  let hne_layer : ∀ j : Fin P.layers,
      (Finset.univ : Finset ↥(smallStoppingSets (H j) (μ j))).Nonempty :=
    fun j ↦ Finset.univ_nonempty_iff.mpr ⟨⟨_, (hne j).choose_spec⟩⟩
  let inner : Fin P.layers → ℝ := fun j ↦
    (Finset.univ : Finset ↥(smallStoppingSets (H j) (μ j))).sup' (hne_layer j)
      fun k ↦ 1 - (merkleStoppingMatrix P j (H j) (μ j) *ᵥ x) k
  refine le_antisymm
    (Finset.sup'_le (Finset.univ_nonempty_iff.mpr hsig)
      (fun p ↦ 1 - (merkleStoppingMatrix P p.1 (H p.1) (μ p.1) *ᵥ x) p.2) fun p _ ↦ ?_)
    (Finset.sup'_le ⟨P.topLayer, Finset.mem_univ _⟩ inner fun j _ ↦ ?_)
  · exact (Finset.le_sup' (s := (Finset.univ : Finset ↥(smallStoppingSets (H p.1) (μ p.1))))
        (f := fun k ↦ 1 - (merkleStoppingMatrix P p.1 (H p.1) (μ p.1) *ᵥ x) k)
        (Finset.mem_univ p.2)).trans
      (Finset.le_sup' (s := (Finset.univ : Finset (Fin P.layers))) inner (Finset.mem_univ p.1))
  · refine Finset.sup'_le (hne_layer j)
      (fun k ↦ 1 - (merkleStoppingMatrix P j (H j) (μ j) *ᵥ x) k) fun k _ ↦ ?_
    let p : Σ j' : Fin P.layers, ↥(smallStoppingSets (H j') (μ j')) := ⟨j, k⟩
    exact Finset.le_sup'
      (s := (Finset.univ : Finset (Σ j' : Fin P.layers, ↥(smallStoppingSets (H j') (μ j')))))
      (f := fun q ↦ 1 - (merkleStoppingMatrix P q.1 (H q.1) (μ q.1) *ᵥ x) q.2)
      (Finset.mem_univ p)

/-- Pack `(x, β, t)` into `Fin P.nBase ⊕ Fin P.layers ⊕ Unit` for the multi-layer LP. -/
def fullLPPack {P : CMTLayout} (x : Fin P.nBase → ℝ) (β : Fin P.layers → ℝ) (t : ℝ) :
    Fin P.nBase ⊕ Fin P.layers ⊕ Unit → ℝ :=
  Sum.elim x (Sum.elim β fun _ ↦ t)

/-- Every vector `z : Fin P.nBase ⊕ Fin P.layers ⊕ Unit → ℝ` decomposes as `fullLPPack`. -/
theorem fullLPPack_unpack {P : CMTLayout} (z : Fin P.nBase ⊕ Fin P.layers ⊕ Unit → ℝ) :
    fullLPPack (fun i ↦ z (.inl i)) (fun j ↦ z (.inr (.inl j))) (z (.inr (.inr ()))) = z := by
  ext r; rcases r with i | (j | ⟨⟩) <;> rfl

/-- Cost vector `(0, 0, 1)` selecting `t` in the multi-layer LP. -/
def fullLPCost (P : CMTLayout) : Fin P.nBase ⊕ Fin P.layers ⊕ Unit → ℝ :=
  Sum.elim 0 (Sum.elim 0 fun _ ↦ 1)

/-- Inner product with `fullLPCost P` equals `t`. -/
@[simp] theorem fullLPCost_dotProduct {P : CMTLayout} (x : Fin P.nBase → ℝ)
    (β : Fin P.layers → ℝ) (t : ℝ) : fullLPCost P ⬝ᵥ fullLPPack x β t = t := by
  simp [dotProduct, fullLPCost, fullLPPack, Finset.sum_const]

/-- Inequality matrix `A` for the epigraph encoding `A *ᵥ z ≥ b` of the multi-layer LP. -/
noncomputable def fullLPMatrix (P : CMTLayout) {ρ : Fin P.layers → Type*} {F : Type*}
    [Zero F] [DecidableEq F] (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (μ : Fin P.layers → ℕ) (θ : Fin P.layers → ℝ) :
    Matrix ((Fin P.nBase ⊕ Fin P.nBase) ⊕ (Unit ⊕ Unit) ⊕
        ((Σ j : {j : Fin P.layers // j.1 + 1 < P.layers}, Fin (P.layerLen j.1)) ⊕
          Fin P.layers) ⊕
        ((Σ j : Fin P.layers, ↥(smallStoppingSets (H j) (μ j))) ⊕ Fin P.layers))
      (Fin P.nBase ⊕ Fin P.layers ⊕ Unit) ℝ :=
  Matrix.of fun r c ↦ match r with
    | .inl (.inl i) => match c with
      | .inl i' => if i' = i then 1 else 0
      | .inr (.inl j) => if j = P.lastLayer then -1 else 0 | .inr (.inr ()) => 0
    | .inl (.inr i) => match c with | .inl i' => if i' = i then -1 else 0 | .inr _ => 0
    | .inr (.inl (.inl ())) => match c with | .inl _ => 1 | .inr _ => 0
    | .inr (.inl (.inr ())) => match c with | .inl _ => -1 | .inr _ => 0
    | .inr (.inr (.inl (.inl ⟨j, k⟩))) => match c with
      | .inl i => P.layerSampleMatrix j.1 k i
      | .inr (.inl j') => if j' = j.1 then -1 else 0 | .inr (.inr ()) => 0
    | .inr (.inr (.inl (.inr j))) => match c with
      | .inr (.inl j') => if j' = j then 1 else 0 | _ => 0
    | .inr (.inr (.inr (.inl ⟨j, k⟩))) => match c with
      | .inl i => merkleStoppingMatrix P j (H j) (μ j) k i
      | .inr (.inl _) => 0 | .inr (.inr ()) => 1
    | .inr (.inr (.inr (.inr j))) => match c with
      | .inl _ => 0
      | .inr (.inl j') => if j' = j then θ j * layerScale P j * (μ j : ℝ) else 0
      | .inr (.inr ()) => 1

/-- Right-hand side `b` for the epigraph encoding `A *ᵥ z ≥ b` of the multi-layer LP. -/
def fullLPRhs (P : CMTLayout) {ρ : Fin P.layers → Type*} {F : Type*} [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (μ : Fin P.layers → ℕ) (θ : Fin P.layers → ℝ) :
    (Fin P.nBase ⊕ Fin P.nBase) ⊕ (Unit ⊕ Unit) ⊕
      ((Σ j : {j : Fin P.layers // j.1 + 1 < P.layers}, Fin (P.layerLen j.1)) ⊕ Fin P.layers) ⊕
      ((Σ j : Fin P.layers, ↥(smallStoppingSets (H j) (μ j))) ⊕ Fin P.layers) → ℝ
  | .inl (.inl _) => 0
  | .inl (.inr _) => -1
  | .inr (.inl (.inl ())) => 1
  | .inr (.inl (.inr ())) => -1
  | .inr (.inr (.inl (.inl _))) => 0
  | .inr (.inr (.inl (.inr _))) => 0
  | .inr (.inr (.inr (.inl _))) => 1
  | .inr (.inr (.inr (.inr j))) => θ j

private lemma fullLPMatrix_mulVec_pack (P : CMTLayout) {ρ : Fin P.layers → Type*} {F : Type*}
    [Zero F] [DecidableEq F] (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (μ : Fin P.layers → ℕ) (θ : Fin P.layers → ℝ)
    (x : Fin P.nBase → ℝ) (β : Fin P.layers → ℝ) (t : ℝ) :
    (∀ i, (fullLPMatrix P H μ θ *ᵥ fullLPPack x β t) (.inl (.inl i)) = x i - β P.lastLayer) ∧
    (∀ i, (fullLPMatrix P H μ θ *ᵥ fullLPPack x β t) (.inl (.inr i)) = -x i) ∧
    ((fullLPMatrix P H μ θ *ᵥ fullLPPack x β t) (.inr (.inl (.inl ()))) = ∑ i, x i) ∧
    ((fullLPMatrix P H μ θ *ᵥ fullLPPack x β t) (.inr (.inl (.inr ()))) = -∑ i, x i) ∧
    (∀ j k, (fullLPMatrix P H μ θ *ᵥ fullLPPack x β t) (.inr (.inr (.inl (.inl ⟨j, k⟩)))) =
      (P.layerSampleMatrix j.1 *ᵥ x) k - β j.1) ∧
    (∀ j, (fullLPMatrix P H μ θ *ᵥ fullLPPack x β t) (.inr (.inr (.inl (.inr j)))) = β j) ∧
    (∀ j k, (fullLPMatrix P H μ θ *ᵥ fullLPPack x β t) (.inr (.inr (.inr (.inl ⟨j, k⟩)))) =
      (merkleStoppingMatrix P j (H j) (μ j) *ᵥ x) k + t) ∧
    (∀ j, (fullLPMatrix P H μ θ *ᵥ fullLPPack x β t) (.inr (.inr (.inr (.inr j)))) =
      θ j * layerScale P j * (μ j : ℝ) * β j + t) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, fun j k ↦ ?_, fun j ↦ ?_, fun j k ↦ ?_, fun j ↦ ?_⟩
  all_goals simp [Matrix.mulVec, dotProduct, fullLPMatrix, fullLPPack, Fintype.sum_sum_type,
    Finset.sum_neg_distrib]
  all_goals ring

/-- Exact primal-feasibility equivalence for the multi-layer epigraph LP. -/
theorem fullLP_isUnrestrictedIneqPrimalFeasible_iff (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (μ : Fin P.layers → ℕ) (θ : Fin P.layers → ℝ)
    (x : Fin P.nBase → ℝ) (β : Fin P.layers → ℝ) (t : ℝ) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible (fullLPMatrix P H μ θ)
        (fullLPRhs P H μ θ) (fullLPPack x β t) ↔
      IsLayerSamplingStrategy P x β ∧ fullLPObj P H μ θ x β ≤ t := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := fullLPMatrix_mulVec_pack P H μ θ x β t
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, isLayerSamplingStrategy_iff,
    isBaseSamplingStrategy_iff, fullLPObj_def]
  constructor
  · intro hfeas
    have hsum1 : 1 ≤ ∑ i, x i := by
      have hi := hfeas (.inr (.inl (.inl ()))); rw [h3, fullLPRhs] at hi; exact hi
    have hsum2 : ∑ i, x i ≤ 1 := by
      have hi := hfeas (.inr (.inl (.inr ()))); rw [h4, fullLPRhs] at hi; linarith
    have hβ : ∀ j, 0 ≤ β j := fun j ↦ by
      have hj := hfeas (.inr (.inr (.inl (.inr j)))); rw [h6, fullLPRhs] at hj; exact hj
    have hstrong : (Finset.univ : Finset (Fin P.layers)).sup'
        ⟨P.topLayer, Finset.mem_univ _⟩
        (fun j ↦ θ j * (1 - layerScale P j * β j * (μ j : ℝ))) ≤ t :=
      Finset.sup'_le _ _ fun j _ ↦ by
        have hj := hfeas (.inr (.inr (.inr (.inr j)))); rw [h8, fullLPRhs] at hj; linarith
    refine ⟨⟨⟨fun i ↦ ⟨by have hi := hfeas (.inl (.inl i)); rw [h1, fullLPRhs] at hi; linarith,
      by have hi := hfeas (.inl (.inr i)); rw [h2, fullLPRhs] at hi; linarith⟩,
      hβ P.lastLayer, le_antisymm hsum2 hsum1⟩, hβ, fun j hj k ↦ by
      have hjk := hfeas (.inr (.inr (.inl (.inl ⟨⟨j, hj⟩, k⟩)))); rw [h5, fullLPRhs] at hjk
      linarith⟩, ?_⟩
    dsimp only; split_ifs with hsig
    · refine max_le (Finset.sup'_le _ _ fun p _ ↦ ?_) hstrong
      have hp := hfeas (.inr (.inr (.inr (.inl p)))); rw [h7, fullLPRhs] at hp; linarith
    · exact hstrong
  · rintro ⟨⟨⟨hbounds, -, hsum⟩, hβ, hA⟩, hobj⟩ r
    dsimp only at hobj
    have hstrong : ∀ j, θ j * (1 - layerScale P j * β j * (μ j : ℝ)) ≤ t := fun j ↦ by
      refine (Finset.le_sup' (fun j' ↦ θ j' * (1 - layerScale P j' * β j' * (μ j' : ℝ)))
        (Finset.mem_univ j)).trans ?_
      split_ifs at hobj
      · exact (le_max_right _ _).trans hobj
      · exact hobj
    rcases r with (i | i) | ((⟨⟩ | ⟨⟩) | ((⟨⟨j, hj⟩, k⟩ | j) | (⟨j, k⟩ | j)))
    · rw [h1, fullLPRhs]; linarith [(hbounds i).1]
    · rw [h2, fullLPRhs]; linarith [(hbounds i).2]
    · rw [h3, fullLPRhs]; exact hsum.ge
    · rw [h4, fullLPRhs]; linarith
    · rw [h5, fullLPRhs]; linarith [hA j hj k]
    · rw [h6, fullLPRhs]; exact hβ j
    · rw [h7, fullLPRhs]
      have hsig : Nonempty (Σ j' : Fin P.layers, ↥(smallStoppingSets (H j') (μ j'))) := ⟨⟨j, k⟩⟩
      simp only [hsig, ↓reduceDIte] at hobj
      have hk := (Finset.le_sup' (fun p : Σ j', ↥(smallStoppingSets (H j') (μ j')) ↦
        1 - (merkleStoppingMatrix P p.1 (H p.1) (μ p.1) *ᵥ x) p.2)
        (Finset.mem_univ ⟨j, k⟩)).trans ((le_max_left _ _).trans hobj)
      linarith
    · rw [h8, fullLPRhs]; linarith [hstrong j]

/-- Existence and strong LP duality for the multi-layer epigraph LP. -/
theorem exists_fullLP_optimal (P : CMTLayout) {ρ : Fin P.layers → Type*} {F : Type*}
    [Zero F] [DecidableEq F] (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (μ : Fin P.layers → ℕ) (θ : Fin P.layers → ℝ) :
    ∃ (x : Fin P.nBase → ℝ) (β : Fin P.layers → ℝ) (t : ℝ)
      (y : (Fin P.nBase ⊕ Fin P.nBase) ⊕ (Unit ⊕ Unit) ⊕
        ((Σ j : {j : Fin P.layers // j.1 + 1 < P.layers}, Fin (P.layerLen j.1)) ⊕ Fin P.layers) ⊕
        ((Σ j : Fin P.layers, ↥(smallStoppingSets (H j) (μ j))) ⊕ Fin P.layers) → ℝ),
      IsLayerSamplingStrategy P x β ∧ t = fullLPObj P H μ θ x β ∧
      (∀ x' β', IsLayerSamplingStrategy P x' β' →
        fullLPObj P H μ θ x β ≤ fullLPObj P H μ θ x' β') ∧
      LinearProgramming.IsUnrestrictedIneqPrimalOptimal (fullLPMatrix P H μ θ)
        (fullLPRhs P H μ θ) (fullLPCost P) (fullLPPack x β t) ∧
      LinearProgramming.IsUnrestrictedIneqDualOptimal (fullLPMatrix P H μ θ)
        (fullLPRhs P H μ θ) (fullLPCost P) y ∧
      t = fullLPRhs P H μ θ ⬝ᵥ y := by
  classical
  let x₀ : Fin P.nBase → ℝ := fun _ ↦ (1 : ℝ) / (P.nBase : ℝ)
  have hn_pos : (0 : ℝ) < (P.nBase : ℝ) := by exact_mod_cast P.nBase_pos
  have h1_le_n : (1 : ℝ) ≤ (P.nBase : ℝ) := by exact_mod_cast P.nBase_pos
  have hx₀_dist : IsBaseSamplingDist x₀ :=
    ⟨fun _ ↦ div_nonneg zero_le_one hn_pos.le, by simp [x₀, hn_pos.ne']⟩
  have hx₀ : IsLayerSamplingStrategy P x₀ 0 :=
    ⟨⟨fun _ ↦ ⟨div_nonneg zero_le_one hn_pos.le, div_le_one_of_le₀ h1_le_n hn_pos.le⟩,
      le_rfl, hx₀_dist.sum_eq_one⟩, fun _ ↦ le_rfl,
      fun j _ k ↦ P.layerSampleMatrix_mulVec_nonneg j hx₀_dist.nonneg k⟩
  have hfeas : ∃ z, LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (fullLPMatrix P H μ θ) (fullLPRhs P H μ θ) z :=
    ⟨fullLPPack x₀ 0 (fullLPObj P H μ θ x₀ 0),
      (fullLP_isUnrestrictedIneqPrimalFeasible_iff P H μ θ x₀ 0 _).mpr ⟨hx₀, le_rfl⟩⟩
  let j₀ := P.topLayer
  have hbdd : BddBelow ((fullLPCost P ⬝ᵥ ·) ''
      {z | LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (fullLPMatrix P H μ θ) (fullLPRhs P H μ θ) z}) := by
    refine ⟨min (θ j₀) (θ j₀ * (1 - layerScale P j₀ * (μ j₀ : ℝ))), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [← fullLPPack_unpack z] at hz ⊢
    obtain ⟨hxβ, hobj⟩ := (fullLP_isUnrestrictedIneqPrimalFeasible_iff P H μ θ _ _ _).mp hz
    have hstrong : θ j₀ * (1 - layerScale P j₀ * z (.inr (.inl j₀)) * (μ j₀ : ℝ)) ≤
        fullLPObj P H μ θ (fun i ↦ z (.inl i)) (fun j ↦ z (.inr (.inl j))) := by
      have hj₀ := Finset.le_sup'
        (fun j ↦ θ j * (1 - layerScale P j * z (.inr (.inl j)) * (μ j : ℝ)))
        (Finset.mem_univ j₀) (s := Finset.univ)
      rw [fullLPObj_def]; dsimp only; split_ifs
      · exact hj₀.trans (le_max_right _ _)
      · exact hj₀
    have hβ_ge : 0 ≤ z (.inr (.inl j₀)) := hxβ.nonneg_beta j₀
    have hβ_le : z (.inr (.inl j₀)) ≤ 1 := hxβ.beta_le_one j₀
    have hξ_ge : 0 ≤ layerScale P j₀ := layerScale_nonneg P j₀
    have hμ_ge : (0 : ℝ) ≤ (μ j₀ : ℝ) := Nat.cast_nonneg (μ j₀)
    have hprod_le : layerScale P j₀ * z (.inr (.inl j₀)) * (μ j₀ : ℝ) ≤
        layerScale P j₀ * (μ j₀ : ℝ) := by
      calc
        layerScale P j₀ * z (.inr (.inl j₀)) * (μ j₀ : ℝ)
            ≤ layerScale P j₀ * 1 * (μ j₀ : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_le hξ_ge) hμ_ge
        _ = layerScale P j₀ * (μ j₀ : ℝ) := by ring
    have hprod_ge : 0 ≤ layerScale P j₀ * z (.inr (.inl j₀)) * (μ j₀ : ℝ) := by positivity
    have hmin : min (θ j₀) (θ j₀ * (1 - layerScale P j₀ * (μ j₀ : ℝ))) ≤
        θ j₀ * (1 - layerScale P j₀ * z (.inr (.inl j₀)) * (μ j₀ : ℝ)) := by
      rcases le_total 0 (θ j₀) with hθ | hθ
      · exact min_le_of_right_le (mul_le_mul_of_nonneg_left (sub_le_sub_left hprod_le 1) hθ)
      · refine min_le_of_left_le ?_
        have h1 : 1 - layerScale P j₀ * z (.inr (.inl j₀)) * (μ j₀ : ℝ) ≤ 1 := by linarith
        have := mul_le_mul_of_nonpos_left h1 hθ; linarith
    dsimp only; rw [fullLPCost_dotProduct]
    exact hmin.trans (hstrong.trans hobj)
  obtain ⟨z, y, hz_opt, hy_opt, hgap⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow
      hfeas hbdd
  let x : Fin P.nBase → ℝ := fun i ↦ z (.inl i)
  let β : Fin P.layers → ℝ := fun j ↦ z (.inr (.inl j))
  let t : ℝ := z (.inr (.inr ()))
  have hz_unpack : fullLPPack x β t = z := fullLPPack_unpack z
  have hz_opt' : LinearProgramming.IsUnrestrictedIneqPrimalOptimal (fullLPMatrix P H μ θ)
      (fullLPRhs P H μ θ) (fullLPCost P) (fullLPPack x β t) := hz_unpack.symm ▸ hz_opt
  obtain ⟨hxβ, hobj_le⟩ := (fullLP_isUnrestrictedIneqPrimalFeasible_iff P H μ θ x β t).mp
    hz_opt'.isUnrestrictedIneqPrimalFeasible
  have hle_obj : t ≤ fullLPObj P H μ θ x β := by
    simpa [fullLPCost_dotProduct] using hz_opt'.le_dotProduct
      ((fullLP_isUnrestrictedIneqPrimalFeasible_iff P H μ θ x β _).mpr ⟨hxβ, le_rfl⟩)
  have ht_eq : t = fullLPObj P H μ θ x β := le_antisymm hle_obj hobj_le
  rw [← hz_unpack, fullLPCost_dotProduct] at hgap
  refine ⟨x, β, t, y, hxβ, ht_eq, fun x' β' hxβ' ↦ ?_, hz_opt', hy_opt, hgap⟩
  simpa [fullLPCost_dotProduct, ← ht_eq] using hz_opt'.le_dotProduct
    ((fullLP_isUnrestrictedIneqPrimalFeasible_iff P H μ θ x' β' _).mpr ⟨hxβ', le_rfl⟩)

end FullEpigraphLP

/-! ### 5. Concrete Witness on `cmtFig2` -/

section Witness

private def witnessPairMatrix (n : ℕ) : Matrix (Fin 3) (Fin n) (ZMod 2) :=
  Matrix.of fun r v ↦ if v.1 < 2 then 1 else if r.1 = v.1 % 3 then 1 else 0

private lemma witnessPair_isStoppingSet {n : ℕ} (hn : 2 ≤ n) :
    IsStoppingSet (witnessPairMatrix n) {⟨0, by omega⟩, ⟨1, by omega⟩} := by
  refine ⟨⟨⟨0, by omega⟩, Finset.mem_insert_self _ _⟩, fun r _ ↦ ?_⟩
  rw [vnDegreeIn_def]
  have h0 : witnessPairMatrix n r ⟨0, by omega⟩ ≠ 0 := by simp [witnessPairMatrix]
  have h1 : witnessPairMatrix n r ⟨1, by omega⟩ ≠ 0 := by simp [witnessPairMatrix]
  have hcard : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)).card = 2 :=
    Finset.card_pair (by simp [Fin.ext_iff])
  have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) ⊆
      ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)).filter
        (fun v ↦ witnessPairMatrix n r v ≠ 0) := by
    intro v hv; rw [Finset.mem_filter]
    rcases Finset.mem_insert.mp hv with rfl | hv1
    · exact ⟨hv, h0⟩
    · have hv1' := Finset.mem_singleton.mp hv1; subst hv1'; exact ⟨hv, h1⟩
  calc
    2 = ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)).card := hcard.symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Concrete witness on `cmtFig2`: every layer admits a genuine `ZMod 2` parity-check matrix
with nonempty `smallStoppingSets` (`μ = 3`), and `exists_fullLP_optimal` yields an optimal
multi-layer sampling strategy satisfying the strong-adversary bound. -/
theorem exists_cmtFig2_fullLP_witness :
    ∃ (H : ∀ j : Fin cmtFig2.layers, Matrix (Fin 3) (Fin (cmtFig2.layerLen j)) (ZMod 2))
      (x : Fin cmtFig2.nBase → ℝ) (β : Fin cmtFig2.layers → ℝ) (t : ℝ)
      (hxβ : IsLayerSamplingStrategy cmtFig2 x β),
      (∀ j, (smallStoppingSets (H j) 3).Nonempty) ∧
      t = fullLPObj cmtFig2 H (fun _ ↦ 3) (fun _ ↦ 1) x β ∧
      ∀ j : Fin cmtFig2.layers, j.1 + 1 < cmtFig2.layers →
        strAdversaryFailureProb cmtFig2 j (H j) x hxβ.to_isBaseSamplingDist 2 ≤
          max (medAdversaryFailureProb cmtFig2 j (H j) 3 x hxβ.to_isBaseSamplingDist 2)
            (strFailureBound cmtFig2 j (β j) 3 2) := by
  let H : ∀ j : Fin cmtFig2.layers, Matrix (Fin 3) (Fin (cmtFig2.layerLen j)) (ZMod 2) :=
    fun j ↦ witnessPairMatrix (cmtFig2.layerLen j)
  have hne : ∀ j : Fin cmtFig2.layers, (smallStoppingSets (H j) 3).Nonempty := fun j ↦ by
    have h2 : 2 ≤ cmtFig2.layerLen j := cmtFig2.two_le_layerLen j
    refine ⟨{⟨0, by omega⟩, ⟨1, by omega⟩}, (mem_smallStoppingSets_iff (H j) 3 _).mpr
      ⟨witnessPair_isStoppingSet h2, (Finset.card_pair (by simp [Fin.ext_iff])).trans_lt
        (by omega)⟩⟩
  obtain ⟨x, β, t, _, hxβ, ht_eq, _, _, _, _⟩ :=
    exists_fullLP_optimal cmtFig2 H (fun _ ↦ 3) (fun _ ↦ 1)
  exact ⟨H, x, β, t, hxβ, hne, ht_eq, fun j hj ↦ layer_strFailureProb_le cmtFig2 hj (H j) 3 hxβ 2⟩

end Witness

end Papers.arxiv_2108_13332
