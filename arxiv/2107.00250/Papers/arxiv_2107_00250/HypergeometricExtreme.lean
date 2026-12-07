module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Mundici, "De Finetti for
   mathematics undergraduates", arXiv:2107.00250, https://arxiv.org/abs/2107.00250. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2107_00250.Defs
public import Papers.arxiv_2107_00250.ProductStates

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Powerset

/-!
# Hypergeometric Extreme States and Convex Decomposition on Finite Free Boolean Algebras

This module formalizes Section 3.2, Part 1 (`L3987–4130`) of Daniele Mundici's *"De Finetti for
mathematics undergraduates"* (`arXiv:2107.00250v2`) under standard Lean axioms: the compact
convex exchangeable state space `exchangeableFinStateSpace N`, binomial miniterm counts and
hypergeometric states `hypergeomState N K hK`, identification of extreme points
`extremePoints_exchangeableFinStateSpace` and Minkowski–Carathéodory decomposition
`convexHull_hypergeomState_eq` / `exists_weights_eq_sum_hypergeomState` (``),
`hypergeomState_embedLe_mintermFin` and `` in both `Fin (N + 1)` and
`Finset.Icc` summation forms).

## Main declarations

- `Papers.arxiv_2107_00250.exchangeableFinStateSpace`, `isCompact_exchangeableFinStateSpace`,
  `convex_exchangeableFinStateSpace`: compact convex space of exchangeable states on `F_N`.
- `Papers.arxiv_2107_00250.card_filter_posCount_eq`, `hypergeomState`: binomial miniterm counts
  and hypergeometric states `ξ_{N,K}`.
- `Papers.arxiv_2107_00250.hypergeomState_mem_extremePoints`,
  `extremePoints_exchangeableFinStateSpace`, `convexHull_hypergeomState_eq`,
  `exists_weights_eq_sum_hypergeomState`: extreme points and Minkowski–Carathéodory decomposition.
- `Papers.arxiv_2107_00250.hypergeomState_embedLe_mintermFin`,
  `omegaMiniterm_eq_sum_Icc_hypergeom`, `exists_weights_omegaMiniterm_eq_sum_Icc`: hypergeometric
  miniterm restriction formulas.

## Source correspondence

- `main.tex` (`arXiv:2107.00250v2`):
  - `main.tex` L3988–4072, ``: `exchangeableFinStateSpace`, `hypergeomState`,
    `extremePoints_exchangeableFinStateSpace`, `exists_weights_eq_sum_hypergeomState`.
  - `main.tex` L4074–4129, ``: `hypergeomState_embedLe_mintermFin`,
    `omegaMiniterm_eq_sum_Icc_hypergeom`, `exists_weights_omegaMiniterm_eq_sum_Icc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_00250

open scoped BigOperators

/-! ## Finite Exchangeable State Space (`L3988–3994`) -/

section ExchangeableFinStateSpace

/-- The subset of `FreeBooleanAlgebra (Fin N) → ℝ` consisting of states on `F_N` whose values on
miniterms depend only on the positive literal count `posCount`. -/
def exchangeableFinStateSpace (N : ℕ) : Set (FreeBooleanAlgebra (Fin N) → ℝ) :=
  {f ∈ stateSpace (FreeBooleanAlgebra (Fin N)) |
    ∀ τ₁ τ₂ : Fin N → Bool, posCount τ₁ = posCount τ₂ → f (mintermFin τ₁) = f (mintermFin τ₂)}
lemma exchangeableFinStateSpace_def (N : ℕ) :
    exchangeableFinStateSpace N = {f ∈ stateSpace (FreeBooleanAlgebra (Fin N)) |
      ∀ τ₁ τ₂ : Fin N → Bool, posCount τ₁ = posCount τ₂ →
        f (mintermFin τ₁) = f (mintermFin τ₂)} := by rfl
/-- Raw `stateSpace` membership characterization of `exchangeableFinStateSpace N`. -/
lemma mem_exchangeableFinStateSpace_iff_stateSpace {N : ℕ} {f : FreeBooleanAlgebra (Fin N) → ℝ} :
    f ∈ exchangeableFinStateSpace N ↔ f ∈ stateSpace (FreeBooleanAlgebra (Fin N)) ∧
      ∀ τ₁ τ₂ : Fin N → Bool, posCount τ₁ = posCount τ₂ →
        f (mintermFin τ₁) = f (mintermFin τ₂) := Iff.rfl
/-- Bridge between `exchangeableFinStateSpace N` and `State` together with `IsExchangeableFin`. -/
theorem mem_exchangeableFinStateSpace_iff {N : ℕ} {f : FreeBooleanAlgebra (Fin N) → ℝ} :
    f ∈ exchangeableFinStateSpace N ↔ ∃ σ : State (FreeBooleanAlgebra (Fin N)),
      IsExchangeableFin σ ∧ (σ : FreeBooleanAlgebra (Fin N) → ℝ) = f := by
  refine ⟨fun ⟨hf, hex⟩ ↦ ?_, fun ⟨σ, hσ, hcoe⟩ ↦ ?_⟩
  · let σ := (stateEquivStateSpace (FreeBooleanAlgebra (Fin N))).symm ⟨f, hf⟩
    have hcoe : (σ : FreeBooleanAlgebra (Fin N) → ℝ) = f :=
      funext fun x ↦ stateEquivStateSpace_symm_apply ⟨f, hf⟩ x
    refine ⟨σ, isExchangeableFin_iff.mpr fun τ₁ τ₂ hpos ↦ ?_, hcoe⟩
    rw [congrFun hcoe _, congrFun hcoe _, hex τ₁ τ₂ hpos]
  · subst hcoe; have hmem := (stateEquivStateSpace (FreeBooleanAlgebra (Fin N)) σ).2
    rw [coe_stateEquivStateSpace_apply] at hmem; exact ⟨hmem, isExchangeableFin_iff.mp hσ⟩
/-- A coerced state `σ` lies in `exchangeableFinStateSpace N` iff `IsExchangeableFin σ`. -/
@[simp, grind =] lemma coe_mem_exchangeableFinStateSpace_iff {N : ℕ}
    {σ : State (FreeBooleanAlgebra (Fin N))} :
    (σ : FreeBooleanAlgebra (Fin N) → ℝ) ∈ exchangeableFinStateSpace N ↔ IsExchangeableFin σ :=
  ⟨fun h ↦ isExchangeableFin_iff.mpr h.2,
    fun hσ ↦ mem_exchangeableFinStateSpace_iff.mpr ⟨σ, hσ, rfl⟩⟩
/-- `exchangeableFinStateSpace N` is closed in the product topology on
`FreeBooleanAlgebra (Fin N) → ℝ`. -/
theorem isClosed_exchangeableFinStateSpace (N : ℕ) : IsClosed (exchangeableFinStateSpace N) := by
  have heq : exchangeableFinStateSpace N = stateSpace (FreeBooleanAlgebra (Fin N)) ∩
      ⋂ (τ₁ : Fin N → Bool) (τ₂ : Fin N → Bool) (_ : posCount τ₁ = posCount τ₂),
        {f : FreeBooleanAlgebra (Fin N) → ℝ | f (mintermFin τ₁) = f (mintermFin τ₂)} := by
    ext f; simp [exchangeableFinStateSpace]
  rw [heq]; exact (isClosed_stateSpace (FreeBooleanAlgebra (Fin N))).inter
    (isClosed_iInter fun τ₁ ↦ isClosed_iInter fun τ₂ ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply (mintermFin τ₁)) (continuous_apply (mintermFin τ₂)))
/-- `exchangeableFinStateSpace N` is compact in the product topology. -/
theorem isCompact_exchangeableFinStateSpace (N : ℕ) : IsCompact (exchangeableFinStateSpace N) :=
  (isCompact_stateSpace (FreeBooleanAlgebra (Fin N))).of_isClosed_subset
    (isClosed_exchangeableFinStateSpace N) fun _ hf ↦ hf.1
/-- `exchangeableFinStateSpace N` is convex in `FreeBooleanAlgebra (Fin N) → ℝ`. -/
theorem convex_exchangeableFinStateSpace (N : ℕ) : Convex ℝ (exchangeableFinStateSpace N) :=
  fun _ hf _ hg _ _ ha hb hab ↦
    ⟨convex_stateSpace (FreeBooleanAlgebra (Fin N)) hf.1 hg.1 ha hb hab, fun τ₁ τ₂ hpos ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf.2 τ₁ τ₂ hpos, hg.2 τ₁ τ₂ hpos]⟩
private noncomputable def stateOfEvalWeights {N : ℕ} (v : (Fin N → Bool) → ℝ)
    (hv0 : ∀ τ, 0 ≤ v τ) (hv1 : ∑ τ : Fin N → Bool, v τ = 1) :
    State (FreeBooleanAlgebra (Fin N)) where
  toFun x := ∑ τ ∈ Finset.univ.filter
    (fun τ : Fin N → Bool ↦ FreeBooleanAlgebra.eval τ x = true), v τ
  nonneg' _ := Finset.sum_nonneg fun τ _ ↦ hv0 τ
  le_one' _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun τ _ _ ↦ hv0 τ).trans_eq hv1
  map_top' := by
    rw [show (Finset.univ.filter fun τ : Fin N → Bool ↦
      FreeBooleanAlgebra.eval τ (⊤ : FreeBooleanAlgebra (Fin N)) = true) = Finset.univ by
        ext; simp [FreeBooleanAlgebra.eval_top], hv1]
  map_sup_of_disjoint' {x y} hxy := by
    let S := fun z : FreeBooleanAlgebra (Fin N) ↦
      Finset.univ.filter fun τ : Fin N → Bool ↦ FreeBooleanAlgebra.eval τ z = true
    have hdisj : Disjoint (S x) (S y) := Finset.disjoint_filter.mpr fun τ _ hx hy ↦
      mintermFin_ne_bot τ
        (le_bot_iff.mp (hxy (mintermFin_le_iff_eval.mpr hx) (mintermFin_le_iff_eval.mpr hy)))
    change ∑ τ ∈ S (x ⊔ y), v τ = ∑ τ ∈ S x, v τ + ∑ τ ∈ S y, v τ
    rw [show S (x ⊔ y) = S x ∪ S y by ext; simp [S, FreeBooleanAlgebra.eval_sup, Bool.or_eq_true],
      Finset.sum_union hdisj]
private lemma stateOfEvalWeights_mintermFin {N : ℕ} (v : (Fin N → Bool) → ℝ)
    (hv0 : ∀ τ, 0 ≤ v τ) (hv1 : ∑ τ : Fin N → Bool, v τ = 1) (τ : Fin N → Bool) :
    stateOfEvalWeights v hv0 hv1 (mintermFin τ) = v τ := by
  change ∑ σ ∈ Finset.univ.filter
    (fun σ : Fin N → Bool ↦ FreeBooleanAlgebra.eval σ (mintermFin τ) = true), v σ = v τ
  rw [show (Finset.univ.filter fun σ : Fin N → Bool ↦
    FreeBooleanAlgebra.eval σ (mintermFin τ) = true) = {τ} by
      ext; simp [eval_mintermFin_eq_true_iff], Finset.sum_singleton]
private lemma state_eq_sum_eval_mintermFin {N : ℕ}
    (σ : State (FreeBooleanAlgebra (Fin N))) (x : FreeBooleanAlgebra (Fin N)) :
    σ x = ∑ τ ∈ Finset.univ.filter
      (fun τ : Fin N → Bool ↦ FreeBooleanAlgebra.eval τ x = true), σ (mintermFin τ) := by
  let S := Finset.univ.filter fun τ : Fin N → Bool ↦ FreeBooleanAlgebra.eval τ x = true
  have hx : S.sup mintermFin = x := sup_filter_mintermFin_eq x
  have hsup : S.SupIndep mintermFin := by
    rw [mintermFin_def]; exact BooleanAlgebra.supIndep_minterm FreeBooleanAlgebra.of S
  conv_lhs => rw [← hx]
  exact σ.map_finset_sup S hsup
private lemma sum_state_mintermFin {N : ℕ} (σ : State (FreeBooleanAlgebra (Fin N))) :
    ∑ τ : Fin N → Bool, σ (mintermFin τ) = 1 := by
  have h := state_eq_sum_eval_mintermFin σ ⊤
  rw [σ.map_top, show (Finset.univ.filter fun τ : Fin N → Bool ↦
    FreeBooleanAlgebra.eval τ (⊤ : FreeBooleanAlgebra (Fin N)) = true) = Finset.univ by
      ext; simp [FreeBooleanAlgebra.eval_top]] at h
  exact h.symm
private lemma state_ext_mintermFin {N : ℕ} {σ₁ σ₂ : State (FreeBooleanAlgebra (Fin N))}
    (h : ∀ τ : Fin N → Bool, σ₁ (mintermFin τ) = σ₂ (mintermFin τ)) : σ₁ = σ₂ :=
  DFunLike.ext _ _ fun x ↦ by
    rw [state_eq_sum_eval_mintermFin σ₁ x, state_eq_sum_eval_mintermFin σ₂ x]
    exact Finset.sum_congr rfl fun τ _ ↦ h τ
private lemma posCount_le {m : ℕ} (τ : Fin m → Bool) : posCount τ ≤ m := by
  have := posCount_add_negCount τ; omega

end ExchangeableFinStateSpace

/-! ## Miniterm Counts and Hypergeometric States (`L3994–4005`) -/

section HypergeomState

/-- The number of bit tuples `τ : Fin N → Bool` with `posCount τ = K` equals `Nat.choose N K`. -/
theorem card_filter_posCount_eq (N K : ℕ) :
    (Finset.univ.filter fun τ : Fin N → Bool ↦ posCount τ = K).card = Nat.choose N K := by
  rw [show Nat.choose N K = ((Finset.univ : Finset (Fin N)).powersetCard K).card by
    rw [Finset.card_powersetCard, Finset.card_fin]]
  refine Finset.card_bij (fun τ _ ↦ Finset.univ.filter fun i : Fin N ↦ τ i = true)
    (fun τ hτ ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (posCount_apply τ).symm.trans (Finset.mem_filter.mp hτ).2⟩)
    (fun _ _ _ _ h ↦ funext fun i ↦ Bool.eq_iff_iff.mpr <| by simpa using Finset.ext_iff.mp h i)
    (fun s hs ↦ ⟨fun i ↦ decide (i ∈ s), ?_, by ext; simp⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, posCount_apply, decide_eq_true_eq]
  rw [show (Finset.univ.filter fun i : Fin N ↦ i ∈ s) = s by ext; simp,
    (Finset.mem_powersetCard.mp hs).2]
/-- For every `K ≤ N`, there exists a bit tuple `τ : Fin N → Bool` with `posCount τ = K`. -/
theorem exists_posCount_eq {N K : ℕ} (hK : K ≤ N) : ∃ τ : Fin N → Bool, posCount τ = K := by
  obtain ⟨τ, hτ⟩ := Finset.card_pos.mp (by rw [card_filter_posCount_eq]; exact Nat.choose_pos hK)
  exact ⟨τ, (Finset.mem_filter.mp hτ).2⟩
private lemma sum_univ_hypergeomWeight {N K : ℕ} (hK : K ≤ N) :
    ∑ τ : Fin N → Bool, (if posCount τ = K then (Nat.choose N K : ℝ)⁻¹ else 0) = 1 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_filter_posCount_eq]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hK).ne')
/-- The hypergeometric state on `FreeBooleanAlgebra (Fin N)` for `K ≤ N`, assigning
`(Nat.choose N K : ℝ)⁻¹` to each miniterm with `posCount τ = K` and `0` to all other miniterms. -/
noncomputable def hypergeomState (N K : ℕ) (hK : K ≤ N) : State (FreeBooleanAlgebra (Fin N)) :=
  stateOfEvalWeights (fun τ ↦ if posCount τ = K then (Nat.choose N K : ℝ)⁻¹ else 0)
    (fun _ ↦ by split_ifs <;> positivity) (sum_univ_hypergeomWeight hK)
lemma hypergeomState_apply (N K : ℕ) (hK : K ≤ N) (x : FreeBooleanAlgebra (Fin N)) :
    hypergeomState N K hK x =
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin N → Bool ↦ FreeBooleanAlgebra.eval τ x = true),
        if posCount τ = K then (Nat.choose N K : ℝ)⁻¹ else 0 := by rfl
private lemma hypergeomState_eq_sum_le (N K : ℕ) (hK : K ≤ N) (x : FreeBooleanAlgebra (Fin N))
    [DecidablePred fun τ : Fin N → Bool ↦ mintermFin τ ≤ x] :
    hypergeomState N K hK x =
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin N → Bool ↦ mintermFin τ ≤ x),
        if posCount τ = K then (Nat.choose N K : ℝ)⁻¹ else 0 := by
  rw [hypergeomState_apply]
  exact Finset.sum_congr (Finset.filter_congr fun _ _ ↦ mintermFin_le_iff_eval.symm) fun _ _ ↦ rfl
/-- Value of `hypergeomState N K hK` on a miniterm `mintermFin τ`. -/
@[simp, grind =]
theorem hypergeomState_mintermFin (N K : ℕ) (hK : K ≤ N) (τ : Fin N → Bool) :
    hypergeomState N K hK (mintermFin τ) =
      if posCount τ = K then (Nat.choose N K : ℝ)⁻¹ else 0 :=
  stateOfEvalWeights_mintermFin _ _ _ τ
/-- Every hypergeometric state `hypergeomState N K hK` is exchangeable on `F_N`. -/
theorem isExchangeableFin_hypergeomState (N K : ℕ) (hK : K ≤ N) :
    IsExchangeableFin (hypergeomState N K hK) :=
  isExchangeableFin_iff.mpr fun τ₁ τ₂ hpos ↦ by
    rw [hypergeomState_mintermFin, hypergeomState_mintermFin, hpos]
/-- Coerced to a function, `hypergeomState N K hK` belongs to `exchangeableFinStateSpace N`. -/
theorem hypergeomState_mem_exchangeableFinStateSpace (N K : ℕ) (hK : K ≤ N) :
    (hypergeomState N K hK : FreeBooleanAlgebra (Fin N) → ℝ) ∈ exchangeableFinStateSpace N :=
  coe_mem_exchangeableFinStateSpace_iff.mpr (isExchangeableFin_hypergeomState N K hK)
/-- Injectivity of `hypergeomState N` in the parameter `K ≤ N`. -/
theorem hypergeomState_inj {N K₁ K₂ : ℕ} {h₁ : K₁ ≤ N} {h₂ : K₂ ≤ N}
    (h : hypergeomState N K₁ h₁ = hypergeomState N K₂ h₂) : K₁ = K₂ := by
  obtain ⟨τ, hτ⟩ := exists_posCount_eq h₁
  have heval := DFunLike.congr_fun h (mintermFin τ)
  simp only [hypergeomState_mintermFin, hτ, ↓reduceIte] at heval; by_contra hne
  rw [ite_eq_right_iff.mpr fun hEq ↦ (hne hEq).elim] at heval
  have hpos : (0 : ℝ) < (Nat.choose N K₁ : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos h₁))
  linarith
/-- Function-coercion form of injectivity of `hypergeomState N` in `K ≤ N`. -/
theorem coe_hypergeomState_inj {N K₁ K₂ : ℕ} {h₁ : K₁ ≤ N} {h₂ : K₂ ≤ N}
    (h : (hypergeomState N K₁ h₁ : FreeBooleanAlgebra (Fin N) → ℝ) =
      (hypergeomState N K₂ h₂ : FreeBooleanAlgebra (Fin N) → ℝ)) : K₁ = K₂ :=
  hypergeomState_inj (DFunLike.coe_injective h)

end HypergeomState

/-! ## Extremality and Minkowski–Carathéodory Decomposition (`L4014–4072`,
``) -/

section ExtremeAndDecomposition

private lemma sum_fiberwise_posCount {N : ℕ} (g : (Fin N → Bool) → ℝ) :
    ∑ K : Fin (N + 1),
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin N → Bool ↦ posCount τ = K.1), g τ =
      ∑ τ : Fin N → Bool, g τ := by
  let idx : (Fin N → Bool) → Fin (N + 1) :=
    fun τ ↦ ⟨posCount τ, Nat.lt_succ_of_le (posCount_le τ)⟩
  rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin N → Bool))) (g := idx) (f := g)]
  exact Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr (by ext; simp [idx, Fin.ext_iff])
    fun _ _ ↦ rfl
/-- Every hypergeometric state `hypergeomState N K hK` is an extreme point of
`exchangeableFinStateSpace N`. -/
theorem hypergeomState_mem_extremePoints (N K : ℕ) (hK : K ≤ N) :
    (hypergeomState N K hK : FreeBooleanAlgebra (Fin N) → ℝ) ∈
      (exchangeableFinStateSpace N).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨hypergeomState_mem_exchangeableFinStateSpace N K hK, fun f₁ hf₁ f₂ hf₂ hseg ↦ ?_⟩
  obtain ⟨σ₁, hσ₁_ex, rfl⟩ := mem_exchangeableFinStateSpace_iff.mp hf₁
  have hσ₁ := isExchangeableFin_iff.mp hσ₁_ex
  obtain ⟨σ₂, _, rfl⟩ := mem_exchangeableFinStateSpace_iff.mp hf₂
  rw [openSegment_eq_image₂] at hseg
  rcases hseg with ⟨⟨a, b⟩, ⟨ha, hb, _⟩, hcomb⟩
  have hzero : ∀ τ : Fin N → Bool, posCount τ ≠ K → σ₁ (mintermFin τ) = 0 := fun τ hne ↦ by
    have hτ := congrFun hcomb (mintermFin τ)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hypergeomState_mintermFin,
      ite_eq_right_iff.mpr fun hEq ↦ (hne hEq).elim] at hτ
    nlinarith [σ₁.nonneg (mintermFin τ), σ₂.nonneg (mintermFin τ)]
  obtain ⟨τ₀, hτ₀⟩ := exists_posCount_eq hK
  have htot := sum_state_mintermFin σ₁
  rw [← sum_fiberwise_posCount, Finset.sum_eq_single ⟨K, Nat.lt_succ_of_le hK⟩
    (fun J _ hJne ↦ Finset.sum_eq_zero fun τ hτ ↦ hzero τ fun hK' ↦
      hJne (Fin.ext ((Finset.mem_filter.mp hτ).2.symm.trans hK')))
    (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)] at htot
  have hconst : ∑ τ ∈ Finset.univ.filter (fun τ : Fin N → Bool ↦ posCount τ = K),
      σ₁ (mintermFin τ) = (Nat.choose N K : ℝ) * σ₁ (mintermFin τ₀) := by
    rw [Finset.sum_congr rfl fun τ hτ ↦ hσ₁ τ τ₀ ((Finset.mem_filter.mp hτ).2.trans hτ₀.symm),
      Finset.sum_const, nsmul_eq_mul, card_filter_posCount_eq]
  have hval : σ₁ (mintermFin τ₀) = (Nat.choose N K : ℝ)⁻¹ :=
    eq_inv_of_mul_eq_one_right (hconst.symm.trans htot)
  suffices hst : σ₁ = hypergeomState N K hK by rw [hst]
  refine state_ext_mintermFin fun τ ↦ ?_
  rw [hypergeomState_mintermFin]
  split_ifs with hpos
  · rw [hσ₁ τ τ₀ (hpos.trans hτ₀.symm), hval]
  · exact hzero τ hpos
private lemma sum_univ_residualWeight {N K : ℕ} (σ : State (FreeBooleanAlgebra (Fin N)))
    {c : ℝ} (hc0 : c < 1)
    (hc_eq : ∑ τ ∈ Finset.univ.filter (fun τ : Fin N → Bool ↦ posCount τ = K),
      σ (mintermFin τ) = c) :
    ∑ τ : Fin N → Bool, (if posCount τ = K then 0 else (1 - c)⁻¹ * σ (mintermFin τ)) = 1 := by
  have htot := sum_state_mintermFin σ
  have hpart : ∑ τ : Fin N → Bool, σ (mintermFin τ) =
      (∑ τ : Fin N → Bool, if posCount τ = K then σ (mintermFin τ) else 0) +
      ∑ τ : Fin N → Bool, if posCount τ = K then 0 else σ (mintermFin τ) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hc_eq] at hpart
  have hsum : ∑ τ : Fin N → Bool, (if posCount τ = K then 0 else σ (mintermFin τ)) = 1 - c := by
    linarith
  have hmul : ∑ τ : Fin N → Bool,
      (if posCount τ = K then 0 else (1 - c)⁻¹ * σ (mintermFin τ)) =
      (1 - c)⁻¹ * ∑ τ : Fin N → Bool, (if posCount τ = K then 0 else σ (mintermFin τ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [hmul, hsum, inv_mul_cancel₀ (sub_pos.mpr hc0).ne']
private noncomputable def residualExchangeableState {N K : ℕ}
    (σ : State (FreeBooleanAlgebra (Fin N))) (c : ℝ) (hc0 : c < 1)
    (hc_eq : ∑ τ ∈ Finset.univ.filter (fun τ : Fin N → Bool ↦ posCount τ = K),
      σ (mintermFin τ) = c) :
    State (FreeBooleanAlgebra (Fin N)) :=
  stateOfEvalWeights (fun τ ↦ if posCount τ = K then 0 else (1 - c)⁻¹ * σ (mintermFin τ))
    (fun _ ↦ by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hc0.le)) (σ.nonneg _))
    (sum_univ_residualWeight σ hc0 hc_eq)
private lemma residualExchangeableState_mintermFin {N K : ℕ}
    (σ : State (FreeBooleanAlgebra (Fin N))) (c : ℝ) (hc0 : c < 1)
    (hc_eq : ∑ τ ∈ Finset.univ.filter (fun τ : Fin N → Bool ↦ posCount τ = K),
      σ (mintermFin τ) = c) (τ : Fin N → Bool) :
    residualExchangeableState σ c hc0 hc_eq (mintermFin τ) =
      if posCount τ = K then 0 else (1 - c)⁻¹ * σ (mintermFin τ) :=
  stateOfEvalWeights_mintermFin _ _ _ τ
/-- The extreme points of `exchangeableFinStateSpace N` are precisely the `N + 1` hypergeometric
states `hypergeomState N K hK` for `K ≤ N`. -/
theorem extremePoints_exchangeableFinStateSpace (N : ℕ) :
    (exchangeableFinStateSpace N).extremePoints ℝ =
      {f | ∃ (K : ℕ) (hK : K ≤ N),
        f = (hypergeomState N K hK : FreeBooleanAlgebra (Fin N) → ℝ)} := by
  refine Set.Subset.antisymm (fun f hf ↦ ?_) (fun _ ⟨K, hK, hEq⟩ ↦
    hEq ▸ hypergeomState_mem_extremePoints N K hK)
  obtain ⟨σ, hσ_ex, rfl⟩ := mem_exchangeableFinStateSpace_iff.mp (extremePoints_subset hf)
  have hσ := isExchangeableFin_iff.mp hσ_ex
  let c : Fin (N + 1) → ℝ := fun J ↦
    ∑ τ ∈ Finset.univ.filter (fun τ : Fin N → Bool ↦ posCount τ = J.1), σ (mintermFin τ)
  have hc_sum : ∑ J : Fin (N + 1), c J = 1 :=
    (sum_fiberwise_posCount fun τ ↦ σ (mintermFin τ)).trans (sum_state_mintermFin σ)
  obtain ⟨K₀, _, hK₀_pos⟩ : ∃ J ∈ (Finset.univ : Finset (Fin (N + 1))), 0 < c J := by
    by_contra hall; push Not at hall; linarith [Finset.sum_nonpos hall]
  have hK₀ : K₀.1 ≤ N := Nat.lt_succ_iff.mp K₀.2
  obtain ⟨τ₀, hτ₀⟩ := exists_posCount_eq hK₀
  have hcK₀_eq : c K₀ = (Nat.choose N K₀.1 : ℝ) * σ (mintermFin τ₀) := by
    change ∑ τ ∈ Finset.univ.filter (fun τ : Fin N → Bool ↦ posCount τ = K₀.1),
      σ (mintermFin τ) = _
    rw [Finset.sum_congr rfl fun τ hτ ↦ hσ τ τ₀ ((Finset.mem_filter.mp hτ).2.trans hτ₀.symm),
      Finset.sum_const, nsmul_eq_mul, card_filter_posCount_eq]
  have hc_le_one : c K₀ ≤ 1 := by
    have := Finset.single_le_sum (f := c)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ σ.nonneg _) (Finset.mem_univ K₀)
    linarith
  rcases hc_le_one.eq_or_lt with hc1 | hclt
  · refine ⟨K₀.1, hK₀, ?_⟩
    suffices hst : σ = hypergeomState N K₀.1 hK₀ by rw [hst]
    have hval : σ (mintermFin τ₀) = (Nat.choose N K₀.1 : ℝ)⁻¹ :=
      eq_inv_of_mul_eq_one_right (hcK₀_eq.symm.trans hc1)
    refine state_ext_mintermFin fun τ ↦ ?_
    rw [hypergeomState_mintermFin]
    split_ifs with hpos
    · rw [hσ τ τ₀ (hpos.trans hτ₀.symm), hval]
    · let J : Fin (N + 1) := ⟨posCount τ, Nat.lt_succ_of_le (posCount_le τ)⟩
      have hJne : J ≠ K₀ := fun heq ↦ hpos (congrArg Fin.val heq)
      have hpair : c K₀ + c J ≤ ∑ L : Fin (N + 1), c L := by
        rw [← Finset.sum_pair hJne.symm]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ σ.nonneg _
      have hle : σ (mintermFin τ) ≤ c J := Finset.single_le_sum (fun _ _ ↦ σ.nonneg _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, rfl⟩)
      linarith [σ.nonneg (mintermFin τ)]
  · let ψ := residualExchangeableState σ (c K₀) hclt rfl
    have hψ_mem : (ψ : FreeBooleanAlgebra (Fin N) → ℝ) ∈ exchangeableFinStateSpace N :=
      coe_mem_exchangeableFinStateSpace_iff.mpr <| isExchangeableFin_iff.mpr fun τ₁ τ₂ hpos ↦ by
        rw [residualExchangeableState_mintermFin, residualExchangeableState_mintermFin, hpos,
          hσ τ₁ τ₂ hpos]
    have hseg : (σ : FreeBooleanAlgebra (Fin N) → ℝ) ∈
        openSegment ℝ (hypergeomState N K₀.1 hK₀ : FreeBooleanAlgebra (Fin N) → ℝ) ψ := by
      rw [openSegment_eq_image₂]
      refine ⟨⟨c K₀, 1 - c K₀⟩, ⟨hK₀_pos, sub_pos.mpr hclt, by ring⟩, funext fun x ↦ ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [state_eq_sum_eval_mintermFin (hypergeomState N K₀.1 hK₀) x,
        state_eq_sum_eval_mintermFin ψ x, state_eq_sum_eval_mintermFin σ x,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [hypergeomState_mintermFin, residualExchangeableState_mintermFin]
      split_ifs with hpos
      · have hne : (Nat.choose N K₀.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hK₀).ne'
        rw [hcK₀_eq, hσ τ τ₀ (hpos.trans hτ₀.symm)]; field_simp [hne]; ring
      · rw [mul_zero, zero_add, ← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hclt).ne', one_mul]
    exact ⟨K₀.1, hK₀, ((mem_extremePoints_iff_left.mp hf).2 _
      (hypergeomState_mem_exchangeableFinStateSpace N K₀.1 hK₀) _ hψ_mem hseg).symm⟩
/-- Minkowski–Carathéodory convex-hull identity: `exchangeableFinStateSpace N` equals the convex
hull of the hypergeometric states `hypergeomState N K hK` (`K ≤ N`). -/
theorem convexHull_hypergeomState_eq (N : ℕ) :
    convexHull ℝ {f | ∃ (K : ℕ) (hK : K ≤ N),
      f = (hypergeomState N K hK : FreeBooleanAlgebra (Fin N) → ℝ)} =
      exchangeableFinStateSpace N := by
  let _ : Fintype (FreeBooleanAlgebra (Fin N)) := Fintype.ofFinite _
  rw [← extremePoints_exchangeableFinStateSpace N]
  exact (isCompact_exchangeableFinStateSpace N).convexHull_extremePoints
    (convex_exchangeableFinStateSpace N)
/-- Every exchangeable state on `FreeBooleanAlgebra (Fin N)` is a convex combination of the
hypergeometric states `hypergeomState N 0 _, ..., hypergeomState N N _`. -/
theorem exists_weights_eq_sum_hypergeomState {N : ℕ}
    (σ : State (FreeBooleanAlgebra (Fin N))) (hσ : IsExchangeableFin σ) :
    ∃ w : Fin (N + 1) → ℝ, (∀ K, 0 ≤ w K) ∧ ∑ K : Fin (N + 1), w K = 1 ∧
      ∀ x : FreeBooleanAlgebra (Fin N),
        σ x = ∑ K : Fin (N + 1), w K * hypergeomState N K.1 (Nat.lt_succ_iff.mp K.2) x := by
  classical
  let g : Fin (N + 1) → (FreeBooleanAlgebra (Fin N) → ℝ) :=
    fun K ↦ hypergeomState N K.1 (Nat.lt_succ_iff.mp K.2)
  have hg_inj : Function.Injective g := fun _ _ h ↦ Fin.ext (coe_hypergeomState_inj h)
  let s : Finset (FreeBooleanAlgebra (Fin N) → ℝ) := Finset.univ.image g
  have hs_coe : (s : Set (FreeBooleanAlgebra (Fin N) → ℝ)) =
      {f | ∃ (K : ℕ) (hK : K ≤ N),
        f = (hypergeomState N K hK : FreeBooleanAlgebra (Fin N) → ℝ)} := by
    ext f
    simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
      Set.mem_ofPred_eq, g]
    exact ⟨fun ⟨K, hK⟩ ↦ ⟨K.1, Nat.lt_succ_iff.mp K.2, hK.symm⟩,
      fun ⟨K, hK, hf⟩ ↦ ⟨⟨K, Nat.lt_succ_of_le hK⟩, hf.symm⟩⟩
  have hmem : (σ : FreeBooleanAlgebra (Fin N) → ℝ) ∈ convexHull ℝ (s : Set _) := by
    rw [hs_coe, convexHull_hypergeomState_eq]
    exact coe_mem_exchangeableFinStateSpace_iff.mpr hσ
  obtain ⟨w₀, hw₀_nonneg, hw₀_sum, hw₀_eq⟩ := Finset.mem_convexHull'.mp hmem
  refine ⟨fun K ↦ w₀ (g K),
    fun K ↦ hw₀_nonneg (g K) (Finset.mem_image_of_mem g (Finset.mem_univ K)),
    (Finset.sum_image (f := w₀) fun _ _ _ _ h ↦ hg_inj h).symm.trans hw₀_sum, fun x ↦ ?_⟩
  rw [← congrFun hw₀_eq x, Finset.sum_image (f := fun y ↦ w₀ y • y) fun _ _ _ _ h ↦ hg_inj h]
  simp [g]
/-- Linearity of restriction along `embedLe h : F_n → F_N`: any hypergeometric weight
decomposition of `σ.comp (embedFin N)` restricts to `embedFin n`. -/
theorem embedFin_eq_sum_hypergeomState_of_weights {n N : ℕ} (h : n ≤ N)
    {σ : State (FreeBooleanAlgebra ℕ)} {w : Fin (N + 1) → ℝ}
    (hw : ∀ x : FreeBooleanAlgebra (Fin N),
      σ (embedFin N x) = ∑ K : Fin (N + 1),
        w K * hypergeomState N K.1 (Nat.lt_succ_iff.mp K.2) x)
    (r : FreeBooleanAlgebra (Fin n)) :
    σ (embedFin n r) = ∑ K : Fin (N + 1),
      w K * hypergeomState N K.1 (Nat.lt_succ_iff.mp K.2) (embedLe h r) := by
  rw [← embedFin_embedLe h r, hw (embedLe h r)]
/-- For any exchangeable state `σ` on `FreeBooleanAlgebra ℕ` and `n ≤ N`, there exist nonnegative
weights summing to `1` that decompose `σ` on `F_N` and on `F_n` via `embedLe h`. -/
theorem exists_weights_embedFin_eq_sum_hypergeomState {n N : ℕ} (h : n ≤ N)
    {σ : State (FreeBooleanAlgebra ℕ)} (hσ : IsExchangeable σ) :
    ∃ w : Fin (N + 1) → ℝ, (∀ K, 0 ≤ w K) ∧ ∑ K : Fin (N + 1), w K = 1 ∧
      (∀ x : FreeBooleanAlgebra (Fin N),
        σ (embedFin N x) = ∑ K : Fin (N + 1),
          w K * hypergeomState N K.1 (Nat.lt_succ_iff.mp K.2) x) ∧
      ∀ r : FreeBooleanAlgebra (Fin n),
        σ (embedFin n r) = ∑ K : Fin (N + 1),
          w K * hypergeomState N K.1 (Nat.lt_succ_iff.mp K.2) (embedLe h r) := by
  obtain ⟨w, hw0, hw1, hwx⟩ := exists_weights_eq_sum_hypergeomState
    (σ.comp (embedFin N)) (hσ.comp_embedFin N)
  have hwx' : ∀ x : FreeBooleanAlgebra (Fin N),
      σ (embedFin N x) = ∑ K : Fin (N + 1),
        w K * hypergeomState N K.1 (Nat.lt_succ_iff.mp K.2) x := fun x ↦ by
    simpa [State.comp_apply] using hwx x
  exact ⟨w, hw0, hw1, hwx', embedFin_eq_sum_hypergeomState_of_weights h hwx'⟩

end ExtremeAndDecomposition

/-! ## Hypergeometric Restriction Formula on Miniterms (`L4074–4129`,
``) -/

section MinitermRestriction

/-- An `N`-variable miniterm `mintermFin υ` lies below `embedLe h (mintermFin τ)` iff `υ` agrees
with `τ` on the first `n` generators `Fin.castLE h i`. -/
theorem mintermFin_le_embedLe_mintermFin_iff {n N : ℕ} (h : n ≤ N)
    {υ : Fin N → Bool} {τ : Fin n → Bool} :
    mintermFin υ ≤ embedLe h (mintermFin τ) ↔ ∀ i : Fin n, υ (Fin.castLE h i) = τ i := by
  rw [mintermFin_le_iff_eval, eval_embedLe, eval_mintermFin_eq_true_iff, funext_iff]
private lemma posCount_split_castLE {n N : ℕ} (h : n ≤ N) (υ : Fin N → Bool) :
    posCount υ = posCount (fun i : Fin n ↦ υ (Fin.castLE h i)) +
      posCount (fun k : Fin (N - n) ↦ υ ⟨n + k.1, by omega⟩) := by
  rw [posCount_eq_sum, posCount_eq_sum, posCount_eq_sum]
  let e₁ : Fin n ↪ Fin N := ⟨Fin.castLE h, Fin.castLE_injective h⟩
  let e₂ : Fin (N - n) ↪ Fin N := ⟨fun k ↦ ⟨n + k.1, by omega⟩,
    fun _ _ heq ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val heq))⟩
  have hdisj : Disjoint (Finset.univ.map e₁) (Finset.univ.map e₂) := by
    rw [Finset.disjoint_left]; rintro j hj₁ hj₂
    rcases Finset.mem_map.mp hj₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hj₂ with ⟨k, _, heq⟩
    have : n + k.1 = i.1 := congrArg Fin.val heq; omega
  have hunion : Finset.univ.map e₁ ∪ Finset.univ.map e₂ = (Finset.univ : Finset (Fin N)) := by
    ext j; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    by_cases hj : j.1 < n
    · exact Or.inl ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨j.1 - n, by omega⟩, Fin.ext (by change n + (j.1 - n) = j.1; omega)⟩
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]; rfl
/-- If `mintermFin υ ≤ embedLe h (mintermFin τ)`, then `posCount τ ≤ posCount υ` and
`posCount υ ≤ N - n + posCount τ`. -/
theorem posCount_bounds_of_mintermFin_le_embedLe {n N : ℕ} (h : n ≤ N)
    {υ : Fin N → Bool} {τ : Fin n → Bool}
    (hle : mintermFin υ ≤ embedLe h (mintermFin τ)) :
    posCount τ ≤ posCount υ ∧ posCount υ ≤ N - n + posCount τ := by
  have hsplit := posCount_split_castLE h υ
  rw [funext ((mintermFin_le_embedLe_mintermFin_iff h).mp hle)] at hsplit
  have := posCount_le (fun k : Fin (N - n) ↦ υ ⟨n + k.1, by omega⟩); omega
private def extendBitTuple {n N : ℕ} (_ : n ≤ N) (τ : Fin n → Bool)
    (ρ : Fin (N - n) → Bool) (j : Fin N) : Bool :=
  if hj : j.1 < n then τ ⟨j.1, hj⟩ else ρ ⟨j.1 - n, by omega⟩
private lemma extendBitTuple_castLE {n N : ℕ} (h : n ≤ N) (τ : Fin n → Bool)
    (ρ : Fin (N - n) → Bool) (i : Fin n) :
    extendBitTuple h τ ρ (Fin.castLE h i) = τ i := by simp [extendBitTuple, i.2]
private lemma extendBitTuple_shift {n N : ℕ} (h : n ≤ N) (τ : Fin n → Bool)
    (ρ : Fin (N - n) → Bool) (k : Fin (N - n)) :
    extendBitTuple h τ ρ ⟨n + k.1, by omega⟩ = ρ k := by
  have hnot : ¬ (n + k.1 < n) := by omega
  simp only [extendBitTuple, hnot, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp; omega
private lemma card_filter_mintermFin_le_embedLe_posCount {n N : ℕ} (h : n ≤ N)
    (τ : Fin n → Bool) (K : ℕ)
    [DecidablePred fun υ : Fin N → Bool ↦
      mintermFin υ ≤ embedLe h (mintermFin τ) ∧ posCount υ = K] :
    (Finset.univ.filter fun υ : Fin N → Bool ↦
      mintermFin υ ≤ embedLe h (mintermFin τ) ∧ posCount υ = K).card =
      if posCount τ ≤ K ∧ K ≤ N - n + posCount τ then
        Nat.choose (N - n) (K - posCount τ)
      else 0 := by
  split_ifs with hbounds
  · rw [← card_filter_posCount_eq (N - n) (K - posCount τ)]
    refine Finset.card_bij (fun υ _ ↦ fun k : Fin (N - n) ↦ υ ⟨n + k.1, by omega⟩)
      (fun υ hυ ↦ ?_) (fun υ₁ hυ₁ υ₂ hυ₂ heq ↦ ?_) (fun ρ hρ ↦ ?_)
    · rcases (Finset.mem_filter.mp hυ).2 with ⟨hle, hpos⟩
      have hsplit := posCount_split_castLE h υ
      rw [funext ((mintermFin_le_embedLe_mintermFin_iff h).mp hle), hpos] at hsplit
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · have h₁ := (mintermFin_le_embedLe_mintermFin_iff h).mp (Finset.mem_filter.mp hυ₁).2.1
      have h₂ := (mintermFin_le_embedLe_mintermFin_iff h).mp (Finset.mem_filter.mp hυ₂).2.1
      funext j; by_cases hj : j.1 < n
      · exact (h₁ ⟨j.1, hj⟩).trans (h₂ ⟨j.1, hj⟩).symm
      · have hk := congrFun heq ⟨j.1 - n, by omega⟩
        have hj_eq : (⟨n + (j.1 - n), by omega⟩ : Fin N) = j := Fin.ext (by simp; omega)
        simpa [hj_eq] using hk
    · have hρ_pos : posCount ρ = K - posCount τ := (Finset.mem_filter.mp hρ).2
      refine ⟨extendBitTuple h τ ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mintermFin_le_embedLe_mintermFin_iff h).mpr (extendBitTuple_castLE h τ ρ), ?_⟩,
        funext (extendBitTuple_shift h τ ρ)⟩
      rw [posCount_split_castLE h,
        show (fun i : Fin n ↦ extendBitTuple h τ ρ (Fin.castLE h i)) = τ from
          funext (extendBitTuple_castLE h τ ρ),
        show (fun k : Fin (N - n) ↦ extendBitTuple h τ ρ ⟨n + k.1, by omega⟩) = ρ from
          funext (extendBitTuple_shift h τ ρ), hρ_pos]
      omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro _ _ ⟨hle, hpos⟩
    exact hbounds (hpos ▸ posCount_bounds_of_mintermFin_le_embedLe h hle)
/-- Count of `N`-variable miniterms `υ` below `embedLe h (mintermFin τ)` with `posCount υ = K`. -/
theorem natCard_mintermFin_le_embedLe_posCount {n N : ℕ} (h : n ≤ N)
    (τ : Fin n → Bool) (K : ℕ) :
    Nat.card {υ : Fin N → Bool // mintermFin υ ≤ embedLe h (mintermFin τ) ∧ posCount υ = K} =
      if posCount τ ≤ K ∧ K ≤ N - n + posCount τ then
        Nat.choose (N - n) (K - posCount τ)
      else 0 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_filter_mintermFin_le_embedLe_posCount h τ K]
/-- Value of `hypergeomState N K hK` on an embedded `n`-variable miniterm
`embedLe h (mintermFin τ)`. -/
theorem hypergeomState_embedLe_mintermFin {n N K : ℕ} (h : n ≤ N) (hK : K ≤ N)
    (τ : Fin n → Bool) :
    hypergeomState N K hK (embedLe h (mintermFin τ)) =
      if posCount τ ≤ K ∧ K ≤ N - n + posCount τ then
        (Nat.choose (N - n) (K - posCount τ) : ℝ) / (Nat.choose N K : ℝ)
      else 0 := by
  classical
  rw [hypergeomState_eq_sum_le, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.filter_filter, Finset.sum_const, nsmul_eq_mul,
    card_filter_mintermFin_le_embedLe_posCount h τ K]
  split_ifs
  · ring
  · simp
/-- Hypergeometric representation of `σ (omegaMiniterm τ)` summed over `Fin (N + 1)` for any
weights `w` decomposing `σ.comp (embedFin N)`. -/
theorem omegaMiniterm_eq_sum_fin_hypergeom {n N : ℕ} (h : n ≤ N)
    {σ : State (FreeBooleanAlgebra ℕ)} {w : Fin (N + 1) → ℝ}
    (hw : ∀ x : FreeBooleanAlgebra (Fin N),
      σ (embedFin N x) = ∑ K : Fin (N + 1),
        w K * hypergeomState N K.1 (Nat.lt_succ_iff.mp K.2) x)
    (τ : Fin n → Bool) :
    σ (omegaMiniterm τ) = ∑ K : Fin (N + 1),
      if posCount τ ≤ K.1 ∧ K.1 ≤ N - n + posCount τ then
        w K * ((Nat.choose (N - n) (K.1 - posCount τ) : ℝ) / (Nat.choose N K.1 : ℝ))
      else 0 := by
  rw [omegaMiniterm_def, embedFin_eq_sum_hypergeomState_of_weights h hw (mintermFin τ)]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [hypergeomState_embedLe_mintermFin h (Nat.lt_succ_iff.mp K.2) τ]
  split_ifs <;> ring
/-- Hypergeometric representation of `σ (omegaMiniterm τ)` summed over
`Finset.Icc (posCount τ) (N - n + posCount τ)` for `Fin (N + 1)`-indexed weights `w`. -/
theorem omegaMiniterm_eq_sum_Icc_of_fin_weights {n N : ℕ} (h : n ≤ N)
    {σ : State (FreeBooleanAlgebra ℕ)} {w : Fin (N + 1) → ℝ}
    (hw : ∀ x : FreeBooleanAlgebra (Fin N),
      σ (embedFin N x) = ∑ K : Fin (N + 1),
        w K * hypergeomState N K.1 (Nat.lt_succ_iff.mp K.2) x)
    (τ : Fin n → Bool) :
    σ (omegaMiniterm τ) =
      ∑ K ∈ Finset.Icc (posCount τ) (N - n + posCount τ),
        (if hK : K < N + 1 then w ⟨K, hK⟩ else 0) *
          ((Nat.choose (N - n) (K - posCount τ) : ℝ) / (Nat.choose N K : ℝ)) := by
  rw [omegaMiniterm_eq_sum_fin_hypergeom h hw τ, ← Finset.sum_filter]
  have := posCount_le τ
  refine Finset.sum_bij (fun K _ ↦ K.1)
    (fun K hK ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hK).2)
    (fun _ _ _ _ heq ↦ Fin.ext heq) (fun K hK ↦ ?_) (fun K _ ↦ by simp [K.2])
  rcases Finset.mem_Icc.mp hK with ⟨hlo, hhi⟩
  exact ⟨⟨K, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi⟩, rfl⟩
/-- Hypergeometric representation of `σ (omegaMiniterm τ)` summed over
`Finset.Icc (posCount τ) (N - n + posCount τ)` for a sequence of weights `μ : ℕ → ℝ` extending
`w : Fin (N + 1) → ℝ`. -/
theorem omegaMiniterm_eq_sum_Icc_hypergeom {n N : ℕ} (h : n ≤ N)
    {σ : State (FreeBooleanAlgebra ℕ)} {w : Fin (N + 1) → ℝ} {μ : ℕ → ℝ}
    (hw : ∀ x : FreeBooleanAlgebra (Fin N),
      σ (embedFin N x) = ∑ K : Fin (N + 1),
        w K * hypergeomState N K.1 (Nat.lt_succ_iff.mp K.2) x)
    (hμ : ∀ K : Fin (N + 1), μ K.1 = w K) (τ : Fin n → Bool) :
    σ (omegaMiniterm τ) =
      ∑ K ∈ Finset.Icc (posCount τ) (N - n + posCount τ),
        μ K * ((Nat.choose (N - n) (K - posCount τ) : ℝ) / (Nat.choose N K : ℝ)) := by
  rw [omegaMiniterm_eq_sum_Icc_of_fin_weights h hw τ]
  have := posCount_le τ
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  rcases Finset.mem_Icc.mp hK with ⟨_, hhi⟩
  have hlt : K < N + 1 := by omega
  simp only [hlt, ↓reduceDIte, ← hμ ⟨K, hlt⟩]
/-- For every exchangeable state `σ` on `FreeBooleanAlgebra ℕ` and every `N : ℕ`, there exist
nonnegative weights `μ : ℕ → ℝ` summing to `1` on `{0, ..., N}` that decompose `σ` on `F_N` and
express `σ (omegaMiniterm τ)` via the hypergeometric sum over
`Finset.Icc (posCount τ) (N - n + posCount τ)` for all `n ≤ N` and `τ : Fin n → Bool`. -/
theorem exists_weights_omegaMiniterm_eq_sum_Icc {σ : State (FreeBooleanAlgebra ℕ)}
    (hσ : IsExchangeable σ) (N : ℕ) :
    ∃ μ : ℕ → ℝ, (∀ K, 0 ≤ μ K) ∧ ∑ K ∈ Finset.Icc 0 N, μ K = 1 ∧
      (∀ x : FreeBooleanAlgebra (Fin N),
        σ (embedFin N x) = ∑ K : Fin (N + 1),
          μ K.1 * hypergeomState N K.1 (Nat.lt_succ_iff.mp K.2) x) ∧
      ∀ {n : ℕ}, n ≤ N → ∀ τ : Fin n → Bool,
        σ (omegaMiniterm τ) =
          ∑ K ∈ Finset.Icc (posCount τ) (N - n + posCount τ),
            μ K * ((Nat.choose (N - n) (K - posCount τ) : ℝ) / (Nat.choose N K : ℝ)) := by
  obtain ⟨w, hw0, hw1, hwx⟩ := exists_weights_eq_sum_hypergeomState
    (σ.comp (embedFin N)) (hσ.comp_embedFin N)
  have hwx' : ∀ x : FreeBooleanAlgebra (Fin N),
      σ (embedFin N x) = ∑ K : Fin (N + 1),
        w K * hypergeomState N K.1 (Nat.lt_succ_iff.mp K.2) x := fun x ↦ by
    simpa [State.comp_apply] using hwx x
  let μ : ℕ → ℝ := fun K ↦ if hK : K < N + 1 then w ⟨K, hK⟩ else 0
  have hμw : ∀ K : Fin (N + 1), μ K.1 = w K := fun K ↦ by simp only [μ, K.2, ↓reduceDIte]
  have hμ0 : ∀ K, 0 ≤ μ K := fun K ↦ by
    simp only [μ]; split_ifs with hK
    · exact hw0 ⟨K, hK⟩
    · exact le_rfl
  refine ⟨μ, hμ0, ?_, fun x ↦ by simp_rw [hμw]; exact hwx' x,
    fun h τ ↦ omegaMiniterm_eq_sum_Icc_hypergeom h hwx' hμw τ⟩
  rw [← hw1]
  exact Finset.sum_bij
    (fun K hK ↦ (⟨K, Nat.lt_succ_iff.mpr (Finset.mem_Icc.mp hK).2⟩ : Fin (N + 1)))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ congrArg Fin.val heq)
    (fun K _ ↦ ⟨K.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.lt_succ_iff.mp K.2⟩, rfl⟩)
    (fun K hK ↦ hμw ⟨K, Nat.lt_succ_iff.mpr (Finset.mem_Icc.mp hK).2⟩)

end MinitermRestriction

end Papers.arxiv_2107_00250
