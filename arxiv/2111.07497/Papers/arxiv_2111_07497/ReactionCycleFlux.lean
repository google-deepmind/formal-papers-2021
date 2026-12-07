module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Chen, Wu-Jun Gao, Lu-Yao Qiao, Ying
   Sheng, "The limit of mesoscopic one-way fluxes in a nonequilibrium chemical reaction with
   complex mechanism", arXiv:2111.07497 (v1), https://arxiv.org/abs/2111.07497. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07497.PropensityAsymptotics
public import Papers.arxiv_2111_07497.ReactionCycleMap

/-!
# Macroscopic One-Way Reaction Cycle Fluxes and the Large-Volume Limit

Formalization of Lemma 3.5 and Theorem 3.6 of Yong Chen, Wu-Jun Gao, Lu-Yao Qiao, and Ying
Sheng, *The limit of mesoscopic one-way fluxes in a nonequilibrium chemical reaction with complex
mechanism* (`arXiv:2111.07497v1`):
* Macroscopic transition rate matrix `macroGenerator` ($\hat{Q}$) and large-volume scaling limit
  `tendsto_inv_smul_scaledCMEGenerator` ($V^{-1} Q(V) \to \hat{Q}$);
* Lemma 3.5: cycle-edge product asymptotics `macroCycleFactor`,
  `cycleEdgeProd_macroGenerator_eq_macroCycleFactor`, and
  `cycleEdgeProd_scaledCMEGenerator_div_pow_sub_isBigO`;
* Theorem 3.6 (Section 3 Main Theorem): macroscopic reaction cycle flux `macroReactionCycleFlux`
  ($\mathcal{J}_{\tilde{c}}$), explicit factor expansion
  `macroReactionCycleFlux_eq_sum_macroCycleFactor`, and large-volume limit
  `tendsto_scaledReactionCycleFlux_div_vol`, instantiated on `catalyticThreeCycleCRN`.

## Main declarations

* In `Papers.arxiv_2111_07497.ChemicalReactionNetwork.MassActionKinetics`:
  `macroOffDiagRate`, `macroGenerator`, `isMarkovGenerator_macroGenerator`,
  `macroGenerator_apply_add_colY`, `macroGenerator_apply_sub_colY`, `scaledCMEGenerator`,
  `scaledCMEGenerator_eq_cmeGenerator`,
  `isMarkovGenerator_scaledCMEGenerator_of_fallingProd_nonneg`,
  `scaledCMEGenerator_apply_add_colY`, `scaledCMEGenerator_apply_sub_colY`,
  `inv_smul_scaledCMEGenerator_sub_isBigO`, `tendsto_inv_smul_scaledCMEGenerator`,
  `macroCycleFactor`, `cycleEdgeProd_macroGenerator_eq_macroCycleFactor`,
  `cycleEdgeProd_scaledCMEGenerator_div_pow_sub_isBigO`, `scaledReactionCycleFlux`,
  `macroReactionCycleFlux`, `macroReactionCycleFlux_eq_sum_macroCycleFactor`,
  `tendsto_scaledReactionCycleFlux_div_vol`.
* In `Papers.arxiv_2111_07497.ChemicalReactionNetwork`:
  `catalyticThreeCycleConc`, `catalyticThreeCycleExtConc`,
  `isIrreducible_macroGenerator_catalyticThreeCycle`,
  `tendsto_reactionCycleFlux_div_vol_catalyticThreeCycle`.

## Source correspondence

`main.tex` (`arXiv:2111.07497v1`, Section 3):
* Lemma 3.5 (lines 520–595): `MassActionKinetics.macroCycleFactor`,
  `MassActionKinetics.cycleEdgeProd_scaledCMEGenerator_div_pow_sub_isBigO`.
* Theorem 3.6 & Remark 3.7 (lines 597–796): `MassActionKinetics.macroGenerator`,
  `MassActionKinetics.macroReactionCycleFlux`,
  `MassActionKinetics.tendsto_scaledReactionCycleFlux_div_vol`.

## Formalization Notes

* Theorem 3.6 (lines 597–796) requires non-degeneracy `D(\hat{Q}) ≠ 0`
  (`macroGenerator.cycleFluxDenominator ≠ 0`) and signed internal-column uniqueness
  `HasDistinctSignedInternalColumns`; see `ErrataCounterexamples.lean` and
  `README.md#formalization-notes`.
* `scaledCMEGenerator` and `scaledReactionCycleFlux` decouple the fixed finite graph `S` from
  a `V`-indexed count profile `ny V u` satisfying `ny V u j / (V * N_A) - β u j = O(V⁻¹)`,
  reconciling `main.tex`'s fixed finite `S` with nonzero limiting concentrations `β` (reducing
  to `cmeGenerator` / `reactionCycleFlux` when `ny V u j = u.1 j`); see `README.md`.
* Lines 603, 738, 752, 766 write `\sum_{s=1}^N` instead of `\sum_{s=2}^N` (simple cycles have
  length `s ≥ 2`, matching Lemma 3.1 line 410).
* Lines 529–530 and 617–621 write `\alpha_i` factors on `r_{+M}` and `r_{-1}` even under the
  single-input/output convention (included uniformly here and collapsing to `1` when
  `productX`/`reactantX` vanish).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Topology NNReal

namespace Papers.arxiv_2111_07497
namespace ChemicalReactionNetwork

namespace MassActionKinetics

section MacroscopicCycleFluxTheory

variable {N₁ N₂ M : ℕ} {crn : ChemicalReactionNetwork N₁ N₂ M}

/-- Off-diagonal macroscopic transition rate `q̂(u, v)` obtained by replacing `r_{±ℓ}` in
`cmeOffDiagRate` with the macroscopic rate coefficients `a_{±ℓ}` at concentrations `(α, β u)`. -/
def macroOffDiagRate (kin : MassActionKinetics crn) (α : Fin N₁ → ℝ)
    (β : (Fin N₂ → ℕ) → Fin N₂ → ℝ) (u v : Fin N₂ → ℕ) : ℝ :=
  ∑ ℓ : Fin M,
    ((if (fun j ↦ (v j : ℤ)) = (fun j ↦ (u j : ℤ)) + crn.colY ℓ then
        kin.macroForwardRate ℓ α (β u) else 0) +
     (if (fun j ↦ (v j : ℤ)) = (fun j ↦ (u j : ℤ)) - crn.colY ℓ then
        kin.macroBackwardRate ℓ α (β u) else 0))

theorem macroOffDiagRate_def (kin : MassActionKinetics crn) (α : Fin N₁ → ℝ)
    (β : (Fin N₂ → ℕ) → Fin N₂ → ℝ) (u v : Fin N₂ → ℕ) :
    kin.macroOffDiagRate α β u v =
      ∑ ℓ : Fin M,
        ((if (fun j ↦ (v j : ℤ)) = (fun j ↦ (u j : ℤ)) + crn.colY ℓ then
            kin.macroForwardRate ℓ α (β u) else 0) +
         (if (fun j ↦ (v j : ℤ)) = (fun j ↦ (u j : ℤ)) - crn.colY ℓ then
            kin.macroBackwardRate ℓ α (β u) else 0)) := by rfl

/-- Macroscopic transition rate matrix `Q̂` (denoted `\hat{Q}` / `\tilde{Q}` in Section 3)
on `S`. -/
def macroGenerator (kin : MassActionKinetics crn) (S : Finset (Fin N₂ → ℕ))
    (α : Fin N₁ → ℝ) (β : S → Fin N₂ → ℝ) : Matrix S S ℝ :=
  Matrix.of fun u v ↦
    if u = v then -∑ w ∈ Finset.univ.erase u, kin.macroOffDiagRate α (fun x ↦
      if hx : x ∈ S then β ⟨x, hx⟩ else 0) u.1 w.1
    else kin.macroOffDiagRate α (fun x ↦ if hx : x ∈ S then β ⟨x, hx⟩ else 0) u.1 v.1

theorem macroGenerator_def (kin : MassActionKinetics crn) (S : Finset (Fin N₂ → ℕ))
    (α : Fin N₁ → ℝ) (β : S → Fin N₂ → ℝ) :
    kin.macroGenerator S α β = Matrix.of fun u v ↦
      if u = v then -∑ w ∈ Finset.univ.erase u, kin.macroOffDiagRate α (fun x ↦
        if hx : x ∈ S then β ⟨x, hx⟩ else 0) u.1 w.1
      else kin.macroOffDiagRate α (fun x ↦ if hx : x ∈ S then β ⟨x, hx⟩ else 0) u.1 v.1 :=
  by rfl

theorem macroGenerator_apply_of_ne (kin : MassActionKinetics crn) (S : Finset (Fin N₂ → ℕ))
    (α : Fin N₁ → ℝ) (β : S → Fin N₂ → ℝ) {u v : S} (huv : u ≠ v) :
    kin.macroGenerator S α β u v =
      ∑ ℓ : Fin M,
        ((if (fun j ↦ (v.1 j : ℤ)) = (fun j ↦ (u.1 j : ℤ)) + crn.colY ℓ then
            kin.macroForwardRate ℓ α (β u) else 0) +
         (if (fun j ↦ (v.1 j : ℤ)) = (fun j ↦ (u.1 j : ℤ)) - crn.colY ℓ then
            kin.macroBackwardRate ℓ α (β u) else 0)) := by
  rw [kin.macroGenerator_def]
  simp [huv, kin.macroOffDiagRate_def]

theorem macroGenerator_diag (kin : MassActionKinetics crn) (S : Finset (Fin N₂ → ℕ))
    (α : Fin N₁ → ℝ) (β : S → Fin N₂ → ℝ) (u : S) :
    kin.macroGenerator S α β u u =
      -∑ w ∈ Finset.univ.erase u, kin.macroGenerator S α β u w := by
  rw [kin.macroGenerator_def]
  simp only [Matrix.of_apply, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hw).symm]

/-- For nonnegative concentrations `0 ≤ α` and `0 ≤ β u`, `macroGenerator` is a conservative
Markov generator. -/
theorem isMarkovGenerator_macroGenerator (kin : MassActionKinetics crn) (S : Finset (Fin N₂ → ℕ))
    {α : Fin N₁ → ℝ} {β : S → Fin N₂ → ℝ} (hα : 0 ≤ α) (hβ : ∀ u, 0 ≤ β u) :
    (kin.macroGenerator S α β).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun u v huv ↦ ?_, fun u ↦ ?_⟩
  · rw [kin.macroGenerator_apply_of_ne S α β huv]
    refine Finset.sum_nonneg fun ℓ _ ↦ add_nonneg ?_ ?_
    · split_ifs
      · exact kin.macroForwardRate_nonneg ℓ hα (hβ u)
      · exact le_rfl
    · split_ifs
      · exact kin.macroBackwardRate_nonneg ℓ hα (hβ u)
      · exact le_rfl
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), kin.macroGenerator_diag,
      neg_add_cancel]

/-- Under `HasDistinctSignedInternalColumns`, off-diagonal entries of `macroGenerator` along
`+colY ℓ` equal `macroForwardRate ℓ`. -/
theorem macroGenerator_apply_add_colY (kin : MassActionKinetics crn)
    (huniq : crn.HasDistinctSignedInternalColumns) (S : Finset (Fin N₂ → ℕ))
    (α : Fin N₁ → ℝ) (β : S → Fin N₂ → ℝ) {u v : S} {ℓ : Fin M}
    (hstep : (fun j ↦ (v.1 j : ℤ)) = (fun j ↦ (u.1 j : ℤ)) + crn.colY ℓ) :
    kin.macroGenerator S α β u v = kin.macroForwardRate ℓ α (β u) := by
  have hsub : (fun j ↦ (v.1 j : ℤ)) - (fun j ↦ (u.1 j : ℤ)) = crn.colY ℓ := by
    ext j; have hj := congrFun hstep j; dsimp at hj ⊢; omega
  have huv : u ≠ v := fun heq ↦ by
    subst heq; apply huniq.colY_ne_zero ℓ; rw [← hsub]; simp
  rw [kin.macroGenerator_apply_of_ne S α β huv, Finset.sum_eq_single ℓ]
  · have hne : (fun j ↦ (v.1 j : ℤ)) ≠ (fun j ↦ (u.1 j : ℤ)) - crn.colY ℓ := fun hn ↦ by
      have h1 : (fun j ↦ (v.1 j : ℤ)) - (fun j ↦ (u.1 j : ℤ)) = -crn.colY ℓ := by
        ext j; have hj := congrFun hn j; dsimp at hj ⊢; omega
      exact huniq.colY_ne_neg ℓ ℓ (hsub.symm.trans h1)
    rw [ite_eq_left hstep, ite_eq_right hne, add_zero]
  · intro m _ hmℓ
    have h1 : (fun j ↦ (v.1 j : ℤ)) ≠ (fun j ↦ (u.1 j : ℤ)) + crn.colY m := fun hp ↦ by
      have hs : (fun j ↦ (v.1 j : ℤ)) - (fun j ↦ (u.1 j : ℤ)) = crn.colY m := by
        ext j; have hj := congrFun hp j; dsimp at hj ⊢; omega
      exact hmℓ (huniq.colY_injective (hs.symm.trans hsub))
    have h2 : (fun j ↦ (v.1 j : ℤ)) ≠ (fun j ↦ (u.1 j : ℤ)) - crn.colY m := fun hn ↦ by
      have hs : (fun j ↦ (v.1 j : ℤ)) - (fun j ↦ (u.1 j : ℤ)) = -crn.colY m := by
        ext j; have hj := congrFun hn j; dsimp at hj ⊢; omega
      exact huniq.colY_ne_neg ℓ m (hsub.symm.trans hs)
    rw [ite_eq_right h1, ite_eq_right h2, add_zero]
  · intro h; exact absurd (Finset.mem_univ ℓ) h

/-- Under `HasDistinctSignedInternalColumns`, off-diagonal entries of `macroGenerator` along
`-colY ℓ` equal `macroBackwardRate ℓ`. -/
theorem macroGenerator_apply_sub_colY (kin : MassActionKinetics crn)
    (huniq : crn.HasDistinctSignedInternalColumns) (S : Finset (Fin N₂ → ℕ))
    (α : Fin N₁ → ℝ) (β : S → Fin N₂ → ℝ) {u v : S} {ℓ : Fin M}
    (hstep : (fun j ↦ (v.1 j : ℤ)) = (fun j ↦ (u.1 j : ℤ)) - crn.colY ℓ) :
    kin.macroGenerator S α β u v = kin.macroBackwardRate ℓ α (β u) := by
  have hsub : (fun j ↦ (v.1 j : ℤ)) - (fun j ↦ (u.1 j : ℤ)) = -crn.colY ℓ := by
    ext j; have hj := congrFun hstep j; dsimp at hj ⊢; omega
  have huv : u ≠ v := fun heq ↦ by
    subst heq; apply huniq.colY_ne_zero ℓ; exact neg_eq_zero.mp (by rw [← hsub]; simp)
  rw [kin.macroGenerator_apply_of_ne S α β huv, Finset.sum_eq_single ℓ]
  · have hne : (fun j ↦ (v.1 j : ℤ)) ≠ (fun j ↦ (u.1 j : ℤ)) + crn.colY ℓ := fun hp ↦ by
      have h1 : (fun j ↦ (v.1 j : ℤ)) - (fun j ↦ (u.1 j : ℤ)) = crn.colY ℓ := by
        ext j; have hj := congrFun hp j; dsimp at hj ⊢; omega
      exact huniq.colY_ne_neg ℓ ℓ (h1.symm.trans hsub)
    rw [ite_eq_right hne, ite_eq_left hstep, zero_add]
  · intro m _ hmℓ
    have h1 : (fun j ↦ (v.1 j : ℤ)) ≠ (fun j ↦ (u.1 j : ℤ)) + crn.colY m := fun hp ↦ by
      have hs : (fun j ↦ (v.1 j : ℤ)) - (fun j ↦ (u.1 j : ℤ)) = crn.colY m := by
        ext j; have hj := congrFun hp j; dsimp at hj ⊢; omega
      exact huniq.colY_ne_neg m ℓ (hs.symm.trans hsub)
    have h2 : (fun j ↦ (v.1 j : ℤ)) ≠ (fun j ↦ (u.1 j : ℤ)) - crn.colY m := fun hn ↦ by
      have hs : (fun j ↦ (v.1 j : ℤ)) - (fun j ↦ (u.1 j : ℤ)) = -crn.colY m := by
        ext j; have hj := congrFun hn j; dsimp at hj ⊢; omega
      exact hmℓ (huniq.colY_injective (neg_inj.mp (hs.symm.trans hsub)))
    rw [ite_eq_right h1, ite_eq_right h2, add_zero]
  · intro h; exact absurd (Finset.mem_univ ℓ) h

/-- Volume-indexed CME generator with state-dependent scaled particle counts `ny V u` (in the paper,
each vertex `y ∈ S` has concentration vector `β(y)` approximated by `ny V y / (V * N_A)` to order
`O(V⁻¹)`). -/
noncomputable def scaledCMEGenerator (kin : MassActionKinetics crn) (S : Finset (Fin N₂ → ℕ))
    (nx : Fin N₁ → ℝ) (ny : S → Fin N₂ → ℝ) (V : ℝ) : Matrix S S ℝ :=
  Matrix.of fun u v ↦
    if u = v then
      -∑ w ∈ Finset.univ.erase u,
        ∑ ℓ : Fin M,
          ((if (fun j ↦ (w.1 j : ℤ)) = (fun j ↦ (u.1 j : ℤ)) + crn.colY ℓ then
              kin.forwardRate ℓ nx (ny u) V else 0) +
           (if (fun j ↦ (w.1 j : ℤ)) = (fun j ↦ (u.1 j : ℤ)) - crn.colY ℓ then
              kin.backwardRate ℓ nx (ny u) V else 0))
    else
      ∑ ℓ : Fin M,
        ((if (fun j ↦ (v.1 j : ℤ)) = (fun j ↦ (u.1 j : ℤ)) + crn.colY ℓ then
            kin.forwardRate ℓ nx (ny u) V else 0) +
         (if (fun j ↦ (v.1 j : ℤ)) = (fun j ↦ (u.1 j : ℤ)) - crn.colY ℓ then
            kin.backwardRate ℓ nx (ny u) V else 0))

theorem scaledCMEGenerator_def (kin : MassActionKinetics crn) (S : Finset (Fin N₂ → ℕ))
    (nx : Fin N₁ → ℝ) (ny : S → Fin N₂ → ℝ) (V : ℝ) :
    kin.scaledCMEGenerator S nx ny V = Matrix.of fun u v ↦
      if u = v then
        -∑ w ∈ Finset.univ.erase u,
          ∑ ℓ : Fin M,
            ((if (fun j ↦ (w.1 j : ℤ)) = (fun j ↦ (u.1 j : ℤ)) + crn.colY ℓ then
                kin.forwardRate ℓ nx (ny u) V else 0) +
             (if (fun j ↦ (w.1 j : ℤ)) = (fun j ↦ (u.1 j : ℤ)) - crn.colY ℓ then
                kin.backwardRate ℓ nx (ny u) V else 0))
      else
        ∑ ℓ : Fin M,
          ((if (fun j ↦ (v.1 j : ℤ)) = (fun j ↦ (u.1 j : ℤ)) + crn.colY ℓ then
              kin.forwardRate ℓ nx (ny u) V else 0) +
           (if (fun j ↦ (v.1 j : ℤ)) = (fun j ↦ (u.1 j : ℤ)) - crn.colY ℓ then
              kin.backwardRate ℓ nx (ny u) V else 0)) := by rfl

/-- When `ny u = fun j ↦ (u.1 j : ℝ)`, `scaledCMEGenerator` coincides identically with
`cmeGenerator`. -/
theorem scaledCMEGenerator_eq_cmeGenerator (kin : MassActionKinetics crn)
    (S : Finset (Fin N₂ → ℕ)) (nx : Fin N₁ → ℝ) (V : ℝ) :
    kin.scaledCMEGenerator S nx (fun u j ↦ (u.1 j : ℝ)) V = kin.cmeGenerator S nx V := by
  ext u v
  by_cases huv : u = v
  · subst huv
    rw [kin.cmeGenerator_diag, kin.scaledCMEGenerator_def]
    simp [kin.cmeOffDiagRate_def]
  · rw [kin.cmeGenerator_apply_of_ne _ _ _ huv, kin.scaledCMEGenerator_def]
    simp [kin.cmeOffDiagRate_def, huv]

theorem scaledCMEGenerator_apply_of_ne (kin : MassActionKinetics crn) (S : Finset (Fin N₂ → ℕ))
    (nx : Fin N₁ → ℝ) (ny : S → Fin N₂ → ℝ) (V : ℝ) {u v : S} (huv : u ≠ v) :
    kin.scaledCMEGenerator S nx ny V u v =
      ∑ ℓ : Fin M,
        ((if (fun j ↦ (v.1 j : ℤ)) = (fun j ↦ (u.1 j : ℤ)) + crn.colY ℓ then
            kin.forwardRate ℓ nx (ny u) V else 0) +
         (if (fun j ↦ (v.1 j : ℤ)) = (fun j ↦ (u.1 j : ℤ)) - crn.colY ℓ then
            kin.backwardRate ℓ nx (ny u) V else 0)) := by
  rw [kin.scaledCMEGenerator_def]
  simp [huv]

theorem scaledCMEGenerator_diag (kin : MassActionKinetics crn) (S : Finset (Fin N₂ → ℕ))
    (nx : Fin N₁ → ℝ) (ny : S → Fin N₂ → ℝ) (V : ℝ) (u : S) :
    kin.scaledCMEGenerator S nx ny V u u =
      -∑ w ∈ Finset.univ.erase u, kin.scaledCMEGenerator S nx ny V u w := by
  rw [kin.scaledCMEGenerator_def]
  simp only [Matrix.of_apply, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hw).symm]

/-- `scaledCMEGenerator` is a conservative Markov generator when `0 < V` and all external and
internal falling products are nonnegative. -/
theorem isMarkovGenerator_scaledCMEGenerator_of_fallingProd_nonneg (kin : MassActionKinetics crn)
    (S : Finset (Fin N₂ → ℕ)) {nx : Fin N₁ → ℝ} {ny : S → Fin N₂ → ℝ}
    (hfx : ∀ ℓ, 0 ≤ fallingProd nx (fun i ↦ crn.reactantX i ℓ))
    (hbx : ∀ ℓ, 0 ≤ fallingProd nx (fun i ↦ crn.productX i ℓ))
    (hfy : ∀ u ℓ, 0 ≤ fallingProd (ny u) (fun j ↦ crn.reactantY j ℓ))
    (hby : ∀ u ℓ, 0 ≤ fallingProd (ny u) (fun j ↦ crn.productY j ℓ))
    {V : ℝ} (hV : 0 < V) : (kin.scaledCMEGenerator S nx ny V).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun u v huv ↦ ?_, fun u ↦ ?_⟩
  · rw [kin.scaledCMEGenerator_apply_of_ne S nx ny V huv]
    refine Finset.sum_nonneg fun ℓ _ ↦ add_nonneg ?_ ?_
    · split_ifs
      · rw [kin.forwardRate_def]
        exact mul_nonneg (mul_nonneg (kin.mesoscopicRatePos_nonneg ℓ hV) (hfx ℓ)) (hfy u ℓ)
      · exact le_rfl
    · split_ifs
      · rw [kin.backwardRate_def]
        exact mul_nonneg (mul_nonneg (kin.mesoscopicRateNeg_nonneg ℓ hV) (hbx ℓ)) (hby u ℓ)
      · exact le_rfl
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), kin.scaledCMEGenerator_diag,
      neg_add_cancel]

/-- Under `HasDistinctSignedInternalColumns`, off-diagonal entries of `scaledCMEGenerator` along
`+colY ℓ` equal `forwardRate ℓ`. -/
theorem scaledCMEGenerator_apply_add_colY (kin : MassActionKinetics crn)
    (huniq : crn.HasDistinctSignedInternalColumns) (S : Finset (Fin N₂ → ℕ))
    (nx : Fin N₁ → ℝ) (ny : S → Fin N₂ → ℝ) (V : ℝ) {u v : S} {ℓ : Fin M}
    (hstep : (fun j ↦ (v.1 j : ℤ)) = (fun j ↦ (u.1 j : ℤ)) + crn.colY ℓ) :
    kin.scaledCMEGenerator S nx ny V u v = kin.forwardRate ℓ nx (ny u) V := by
  have hsub : (fun j ↦ (v.1 j : ℤ)) - (fun j ↦ (u.1 j : ℤ)) = crn.colY ℓ := by
    ext j; have hj := congrFun hstep j; dsimp at hj ⊢; omega
  have huv : u ≠ v := fun heq ↦ by
    subst heq; apply huniq.colY_ne_zero ℓ; rw [← hsub]; simp
  rw [kin.scaledCMEGenerator_apply_of_ne S nx ny V huv, Finset.sum_eq_single ℓ]
  · have hne : (fun j ↦ (v.1 j : ℤ)) ≠ (fun j ↦ (u.1 j : ℤ)) - crn.colY ℓ := fun hn ↦ by
      have h1 : (fun j ↦ (v.1 j : ℤ)) - (fun j ↦ (u.1 j : ℤ)) = -crn.colY ℓ := by
        ext j; have hj := congrFun hn j; dsimp at hj ⊢; omega
      exact huniq.colY_ne_neg ℓ ℓ (hsub.symm.trans h1)
    rw [ite_eq_left hstep, ite_eq_right hne, add_zero]
  · intro m _ hmℓ
    have h1 : (fun j ↦ (v.1 j : ℤ)) ≠ (fun j ↦ (u.1 j : ℤ)) + crn.colY m := fun hp ↦ by
      have hs : (fun j ↦ (v.1 j : ℤ)) - (fun j ↦ (u.1 j : ℤ)) = crn.colY m := by
        ext j; have hj := congrFun hp j; dsimp at hj ⊢; omega
      exact hmℓ (huniq.colY_injective (hs.symm.trans hsub))
    have h2 : (fun j ↦ (v.1 j : ℤ)) ≠ (fun j ↦ (u.1 j : ℤ)) - crn.colY m := fun hn ↦ by
      have hs : (fun j ↦ (v.1 j : ℤ)) - (fun j ↦ (u.1 j : ℤ)) = -crn.colY m := by
        ext j; have hj := congrFun hn j; dsimp at hj ⊢; omega
      exact huniq.colY_ne_neg ℓ m (hsub.symm.trans hs)
    rw [ite_eq_right h1, ite_eq_right h2, add_zero]
  · intro h; exact absurd (Finset.mem_univ ℓ) h

/-- Under `HasDistinctSignedInternalColumns`, off-diagonal entries of `scaledCMEGenerator` along
`-colY ℓ` equal `backwardRate ℓ`. -/
theorem scaledCMEGenerator_apply_sub_colY (kin : MassActionKinetics crn)
    (huniq : crn.HasDistinctSignedInternalColumns) (S : Finset (Fin N₂ → ℕ))
    (nx : Fin N₁ → ℝ) (ny : S → Fin N₂ → ℝ) (V : ℝ) {u v : S} {ℓ : Fin M}
    (hstep : (fun j ↦ (v.1 j : ℤ)) = (fun j ↦ (u.1 j : ℤ)) - crn.colY ℓ) :
    kin.scaledCMEGenerator S nx ny V u v = kin.backwardRate ℓ nx (ny u) V := by
  have hsub : (fun j ↦ (v.1 j : ℤ)) - (fun j ↦ (u.1 j : ℤ)) = -crn.colY ℓ := by
    ext j; have hj := congrFun hstep j; dsimp at hj ⊢; omega
  have huv : u ≠ v := fun heq ↦ by
    subst heq; apply huniq.colY_ne_zero ℓ; exact neg_eq_zero.mp (by rw [← hsub]; simp)
  rw [kin.scaledCMEGenerator_apply_of_ne S nx ny V huv, Finset.sum_eq_single ℓ]
  · have hne : (fun j ↦ (v.1 j : ℤ)) ≠ (fun j ↦ (u.1 j : ℤ)) + crn.colY ℓ := fun hp ↦ by
      have h1 : (fun j ↦ (v.1 j : ℤ)) - (fun j ↦ (u.1 j : ℤ)) = crn.colY ℓ := by
        ext j; have hj := congrFun hp j; dsimp at hj ⊢; omega
      exact huniq.colY_ne_neg ℓ ℓ (h1.symm.trans hsub)
    rw [ite_eq_right hne, ite_eq_left hstep, zero_add]
  · intro m _ hmℓ
    have h1 : (fun j ↦ (v.1 j : ℤ)) ≠ (fun j ↦ (u.1 j : ℤ)) + crn.colY m := fun hp ↦ by
      have hs : (fun j ↦ (v.1 j : ℤ)) - (fun j ↦ (u.1 j : ℤ)) = crn.colY m := by
        ext j; have hj := congrFun hp j; dsimp at hj ⊢; omega
      exact huniq.colY_ne_neg m ℓ (hs.symm.trans hsub)
    have h2 : (fun j ↦ (v.1 j : ℤ)) ≠ (fun j ↦ (u.1 j : ℤ)) - crn.colY m := fun hn ↦ by
      have hs : (fun j ↦ (v.1 j : ℤ)) - (fun j ↦ (u.1 j : ℤ)) = -crn.colY m := by
        ext j; have hj := congrFun hn j; dsimp at hj ⊢; omega
      exact hmℓ (huniq.colY_injective (neg_inj.mp (hs.symm.trans hsub)))
    rw [ite_eq_right h1, ite_eq_right h2, add_zero]
  · intro h; exact absurd (Finset.mem_univ ℓ) h

private lemma isBigO_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (g : ℝ → ℝ)
    (hf : ∀ i ∈ s, f i =O[atTop] g) :
    (fun V ↦ ∑ i ∈ s, f i V) =O[atTop] g := by
  classical
  induction s using Finset.induction with
  | empty => simp [isBigO_zero]
  | @insert a t hat ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine (h1.add h2).congr_left fun V ↦ ?_
    simp [Finset.sum_insert hat]

/-- Entrywise `O(V⁻¹)` error between `V⁻¹ • scaledCMEGenerator` and `macroGenerator`. -/
theorem inv_smul_scaledCMEGenerator_sub_isBigO (kin : MassActionKinetics crn)
    (S : Finset (Fin N₂ → ℕ)) {nx : ℝ → Fin N₁ → ℝ} {ny : ℝ → S → Fin N₂ → ℝ}
    {α : Fin N₁ → ℝ} {β : S → Fin N₂ → ℝ}
    (hnx : ∀ i, (fun V ↦ nx V i / (V * kin.avogadro) - α i) =O[atTop] (fun V : ℝ ↦ V⁻¹))
    (hny : ∀ u j, (fun V ↦ ny V u j / (V * kin.avogadro) - β u j) =O[atTop] (fun V : ℝ ↦ V⁻¹))
    (u v : S) :
    (fun V ↦ (V⁻¹ • kin.scaledCMEGenerator S (nx V) (ny V) V) u v -
        kin.macroGenerator S α β u v) =O[atTop] (fun V : ℝ ↦ V⁻¹) := by
  have hoff : ∀ a b : S, a ≠ b →
      (fun V ↦ (V⁻¹ • kin.scaledCMEGenerator S (nx V) (ny V) V) a b -
          kin.macroGenerator S α β a b) =O[atTop] (fun V : ℝ ↦ V⁻¹) := fun a b hab ↦ by
    have hsum : (fun V ↦ ∑ ℓ : Fin M,
        (((if (fun j ↦ (b.1 j : ℤ)) = (fun j ↦ (a.1 j : ℤ)) + crn.colY ℓ then
            kin.forwardRate ℓ (nx V) (ny V a) V / V - kin.macroForwardRate ℓ α (β a) else 0) +
          (if (fun j ↦ (b.1 j : ℤ)) = (fun j ↦ (a.1 j : ℤ)) - crn.colY ℓ then
            kin.backwardRate ℓ (nx V) (ny V a) V / V - kin.macroBackwardRate ℓ α (β a) else 0))))
        =O[atTop] (fun V : ℝ ↦ V⁻¹) := by
      refine isBigO_finset_sum Finset.univ _ _ fun ℓ _ ↦ IsBigO.add ?_ ?_
      · split_ifs
        · exact kin.forwardRate_div_vol_sub_isBigO ℓ hnx (hny a)
        · exact isBigO_zero _ _
      · split_ifs
        · exact kin.backwardRate_div_vol_sub_isBigO ℓ hnx (hny a)
        · exact isBigO_zero _ _
    refine hsum.congr_left fun V ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, kin.macroGenerator_apply_of_ne S α β hab]
    simp only [scaledCMEGenerator, Matrix.of_apply, ite_eq_right hab, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    split_ifs <;> ring
  by_cases huv : u = v
  · subst huv
    have hdiag : (fun V ↦ -∑ w ∈ Finset.univ.erase u,
        ((V⁻¹ • kin.scaledCMEGenerator S (nx V) (ny V) V) u w -
          kin.macroGenerator S α β u w)) =O[atTop] (fun V : ℝ ↦ V⁻¹) :=
      (isBigO_finset_sum _ _ _ fun w hw ↦ hoff u w (Finset.ne_of_mem_erase hw).symm).neg_left
    refine hdiag.congr_left fun V ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, kin.macroGenerator_diag, Finset.sum_sub_distrib]
    have hsc_diag : kin.scaledCMEGenerator S (nx V) (ny V) V u u =
        -∑ w ∈ Finset.univ.erase u, kin.scaledCMEGenerator S (nx V) (ny V) V u w := by
      simp only [scaledCMEGenerator, Matrix.of_apply, ↓reduceIte]
      congr 1; refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hw).symm]
    rw [hsc_diag, mul_neg, Finset.mul_sum]
    simp only [Matrix.smul_apply, smul_eq_mul]; ring
  · exact hoff u v huv

/-- **Section 3 Remark**: `V⁻¹ • scaledCMEGenerator → macroGenerator` as `V → ∞`, and consequently
every complementary principal minor of `V⁻¹ • scaledCMEGenerator` converges to that of `Q̂`. -/
theorem tendsto_inv_smul_scaledCMEGenerator (kin : MassActionKinetics crn)
    (S : Finset (Fin N₂ → ℕ)) {nx : ℝ → Fin N₁ → ℝ} {ny : ℝ → S → Fin N₂ → ℝ}
    {α : Fin N₁ → ℝ} {β : S → Fin N₂ → ℝ}
    (hnx : ∀ i, (fun V ↦ nx V i / (V * kin.avogadro) - α i) =O[atTop] (fun V : ℝ ↦ V⁻¹))
    (hny : ∀ u j, (fun V ↦ ny V u j / (V * kin.avogadro) - β u j) =O[atTop] (fun V : ℝ ↦ V⁻¹)) :
    Tendsto (fun V ↦ V⁻¹ • kin.scaledCMEGenerator S (nx V) (ny V) V) atTop
      (𝓝 (kin.macroGenerator S α β)) := by
  refine tendsto_pi_nhds.mpr fun u ↦ tendsto_pi_nhds.mpr fun v ↦ ?_
  exact tendsto_sub_nhds_zero_iff.mp
    ((kin.inv_smul_scaledCMEGenerator_sub_isBigO S hnx hny u v).trans_tendsto
      tendsto_inv_atTop_zero)

/-- Explicit macroscopic cycle factor from Lemma 3.5 and Theorem 3.6:
`N_A^{|c|} * ∏_ℓ k_{+ℓ}^{c_ℓ^+} * (∏_i α_i^{\Xi_{+ℓ}^{i,X}})^{c_ℓ^+} *
(∏_{e ∈ E_+(c,ℓ)} ∏_j β_{e.1,j}^{\Xi_{+ℓ}^{j,Y}}) * k_{-ℓ}^{c_ℓ^-} *
(∏_i α_i^{\Xi_{-ℓ}^{i,X}})^{c_ℓ^-} * (∏_{e ∈ E_-(c,ℓ)} ∏_j β_{e.1,j}^{\Xi_{-ℓ}^{j,Y}})`. -/
def macroCycleFactor (kin : MassActionKinetics crn) {S : Finset (Fin N₂ → ℕ)}
    (α : Fin N₁ → ℝ) (β : S → Fin N₂ → ℝ) (c : Cycle S) : ℝ :=
  kin.avogadro ^ c.length *
    ∏ ℓ : Fin M,
      ((kin.kPos ℓ ^ crn.forwardCycleCount c ℓ *
          (∏ i : Fin N₁, α i ^ crn.reactantX i ℓ) ^ crn.forwardCycleCount c ℓ *
          ((c.edgeCycle.toMultiset.filter fun e : S × S ↦
              (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) + crn.colY ℓ).map
            fun e ↦ ∏ j : Fin N₂, β e.1 j ^ crn.reactantY j ℓ).prod) *
       (kin.kNeg ℓ ^ crn.backwardCycleCount c ℓ *
          (∏ i : Fin N₁, α i ^ crn.productX i ℓ) ^ crn.backwardCycleCount c ℓ *
          ((c.edgeCycle.toMultiset.filter fun e : S × S ↦
              (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) - crn.colY ℓ).map
            fun e ↦ ∏ j : Fin N₂, β e.1 j ^ crn.productY j ℓ).prod))

private lemma multiset_prod_const_mul {α : Type*} (m : Multiset α) (a : ℝ) (f : α → ℝ) :
    (m.map fun x ↦ a * f x).prod = a ^ m.card * (m.map f).prod := by
  induction m using Multiset.induction with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', ih]; ring

/-- Under `HasDistinctSignedInternalColumns`, for any reaction-graph cycle `c`, the cycle edge
product `(macroGenerator S α β).cycleEdgeProd c` equals the explicit factored expression
`macroCycleFactor α β c` from Lemma 3.5. -/
theorem cycleEdgeProd_macroGenerator_eq_macroCycleFactor (kin : MassActionKinetics crn)
    (huniq : crn.HasDistinctSignedInternalColumns) {S : Finset (Fin N₂ → ℕ)}
    (α : Fin N₁ → ℝ) (β : S → Fin N₂ → ℝ) {c : Cycle S} (hc : crn.IsReactionGraphCycle c) :
    (kin.macroGenerator S α β).cycleEdgeProd c = kin.macroCycleFactor α β c := by
  have hfac_edge : ∀ e ∈ c.edgeCycle.toMultiset,
      kin.macroGenerator S α β e.1 e.2 =
        ∏ ℓ : Fin M,
          ((if (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) + crn.colY ℓ then
              kin.macroForwardRate ℓ α (β e.1) else 1) *
           (if (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) - crn.colY ℓ then
              kin.macroBackwardRate ℓ α (β e.1) else 1)) := fun e he ↦ by
    obtain ⟨ℓ₀, hℓ₀ | hℓ₀⟩ := (crn.isReactionGraphCycle_def c).mp hc e he
    · rw [kin.macroGenerator_apply_add_colY huniq S α β hℓ₀, Finset.prod_eq_single ℓ₀]
      · have hsub0 : (fun j ↦ (e.2.1 j : ℤ)) - (fun j ↦ (e.1.1 j : ℤ)) = crn.colY ℓ₀ := by
          ext j; have hj := congrFun hℓ₀ j; dsimp at hj ⊢; omega
        have hne : (fun j ↦ (e.2.1 j : ℤ)) ≠ (fun j ↦ (e.1.1 j : ℤ)) - crn.colY ℓ₀ := fun hn ↦ by
          have hs : (fun j ↦ (e.2.1 j : ℤ)) - (fun j ↦ (e.1.1 j : ℤ)) = -crn.colY ℓ₀ := by
            ext j; have hj := congrFun hn j; dsimp at hj ⊢; omega
          exact huniq.colY_ne_neg ℓ₀ ℓ₀ (hsub0.symm.trans hs)
        rw [ite_eq_left hℓ₀, ite_eq_right hne, mul_one]
      · intro m _ hmℓ
        have hsub0 : (fun j ↦ (e.2.1 j : ℤ)) - (fun j ↦ (e.1.1 j : ℤ)) = crn.colY ℓ₀ := by
          ext j; have hj := congrFun hℓ₀ j; dsimp at hj ⊢; omega
        have h1 : (fun j ↦ (e.2.1 j : ℤ)) ≠ (fun j ↦ (e.1.1 j : ℤ)) + crn.colY m := fun hp ↦ by
          have hs : (fun j ↦ (e.2.1 j : ℤ)) - (fun j ↦ (e.1.1 j : ℤ)) = crn.colY m := by
            ext j; have hj := congrFun hp j; dsimp at hj ⊢; omega
          exact hmℓ (huniq.colY_injective (hs.symm.trans hsub0))
        have h2 : (fun j ↦ (e.2.1 j : ℤ)) ≠ (fun j ↦ (e.1.1 j : ℤ)) - crn.colY m := fun hn ↦ by
          have hs : (fun j ↦ (e.2.1 j : ℤ)) - (fun j ↦ (e.1.1 j : ℤ)) = -crn.colY m := by
            ext j; have hj := congrFun hn j; dsimp at hj ⊢; omega
          exact huniq.colY_ne_neg ℓ₀ m (hsub0.symm.trans hs)
        rw [ite_eq_right h1, ite_eq_right h2, mul_one]
      · intro h; exact absurd (Finset.mem_univ ℓ₀) h
    · rw [kin.macroGenerator_apply_sub_colY huniq S α β hℓ₀, Finset.prod_eq_single ℓ₀]
      · have hsub0 : (fun j ↦ (e.2.1 j : ℤ)) - (fun j ↦ (e.1.1 j : ℤ)) = -crn.colY ℓ₀ := by
          ext j; have hj := congrFun hℓ₀ j; dsimp at hj ⊢; omega
        have hne : (fun j ↦ (e.2.1 j : ℤ)) ≠ (fun j ↦ (e.1.1 j : ℤ)) + crn.colY ℓ₀ := fun hp ↦ by
          have hs : (fun j ↦ (e.2.1 j : ℤ)) - (fun j ↦ (e.1.1 j : ℤ)) = crn.colY ℓ₀ := by
            ext j; have hj := congrFun hp j; dsimp at hj ⊢; omega
          exact huniq.colY_ne_neg ℓ₀ ℓ₀ (hs.symm.trans hsub0)
        rw [ite_eq_right hne, ite_eq_left hℓ₀, one_mul]
      · intro m _ hmℓ
        have hsub0 : (fun j ↦ (e.2.1 j : ℤ)) - (fun j ↦ (e.1.1 j : ℤ)) = -crn.colY ℓ₀ := by
          ext j; have hj := congrFun hℓ₀ j; dsimp at hj ⊢; omega
        have h1 : (fun j ↦ (e.2.1 j : ℤ)) ≠ (fun j ↦ (e.1.1 j : ℤ)) + crn.colY m := fun hp ↦ by
          have hs : (fun j ↦ (e.2.1 j : ℤ)) - (fun j ↦ (e.1.1 j : ℤ)) = crn.colY m := by
            ext j; have hj := congrFun hp j; dsimp at hj ⊢; omega
          exact huniq.colY_ne_neg m ℓ₀ (hs.symm.trans hsub0)
        have h2 : (fun j ↦ (e.2.1 j : ℤ)) ≠ (fun j ↦ (e.1.1 j : ℤ)) - crn.colY m := fun hn ↦ by
          have hs : (fun j ↦ (e.2.1 j : ℤ)) - (fun j ↦ (e.1.1 j : ℤ)) = -crn.colY m := by
            ext j; have hj := congrFun hn j; dsimp at hj ⊢; omega
          exact hmℓ (huniq.colY_injective (neg_inj.mp (hs.symm.trans hsub0)))
        rw [ite_eq_right h1, ite_eq_right h2, mul_one]
      · intro h; exact absurd (Finset.mem_univ ℓ₀) h
  have hprod_comm : ∀ (m : Multiset (S × S)) (f : Fin M → S × S → ℝ),
      (m.map fun e ↦ ∏ ℓ : Fin M, f ℓ e).prod = ∏ ℓ : Fin M, (m.map (f ℓ)).prod := fun m f ↦ by
    induction m using Multiset.induction with
    | empty => simp
    | cons a s ih => simp only [Multiset.map_cons, Multiset.prod_cons, ih, Finset.prod_mul_distrib]
  have hfilt_prod : ∀ (m : Multiset (S × S)) (p : S × S → Prop) [DecidablePred p] (g : S × S → ℝ),
      (m.map fun e ↦ if p e then g e else 1).prod = ((m.filter p).map g).prod := fun m p _ g ↦ by
    induction m using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      by_cases hp : p a
      · rw [Multiset.filter_cons_of_pos s hp, Multiset.map_cons, Multiset.prod_cons,
          Multiset.map_cons, Multiset.prod_cons, ite_eq_left hp, ih]
      · rw [Multiset.filter_cons_of_neg s hp, Multiset.map_cons, Multiset.prod_cons,
          ite_eq_right hp, one_mul, ih]
  rw [Matrix.cycleEdgeProd_def, Multiset.map_congr rfl hfac_edge, hprod_comm]
  have hstep : ∀ ℓ : Fin M,
      (c.edgeCycle.toMultiset.map fun e ↦
          (if (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) + crn.colY ℓ then
              kin.macroForwardRate ℓ α (β e.1) else 1) *
          (if (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) - crn.colY ℓ then
              kin.macroBackwardRate ℓ α (β e.1) else 1)).prod =
        kin.avogadro ^ (crn.forwardCycleCount c ℓ + crn.backwardCycleCount c ℓ) *
          ((kin.kPos ℓ ^ crn.forwardCycleCount c ℓ *
              (∏ i : Fin N₁, α i ^ crn.reactantX i ℓ) ^ crn.forwardCycleCount c ℓ *
              ((c.edgeCycle.toMultiset.filter fun e : S × S ↦
                  (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) + crn.colY ℓ).map
                fun e ↦ ∏ j : Fin N₂, β e.1 j ^ crn.reactantY j ℓ).prod) *
           (kin.kNeg ℓ ^ crn.backwardCycleCount c ℓ *
              (∏ i : Fin N₁, α i ^ crn.productX i ℓ) ^ crn.backwardCycleCount c ℓ *
              ((c.edgeCycle.toMultiset.filter fun e : S × S ↦
                  (fun j ↦ (e.2.1 j : ℤ)) = (fun j ↦ (e.1.1 j : ℤ)) - crn.colY ℓ).map
                fun e ↦ ∏ j : Fin N₂, β e.1 j ^ crn.productY j ℓ).prod)) := fun ℓ ↦ by
    have hmul : ∀ (m : Multiset (S × S)) (f g : S × S → ℝ),
        (m.map fun e ↦ f e * g e).prod = (m.map f).prod * (m.map g).prod := fun m f g ↦ by
      induction m using Multiset.induction with
      | empty => simp
      | cons a s ih => simp only [Multiset.map_cons, Multiset.prod_cons, ih]; ring
    rw [hmul, hfilt_prod, hfilt_prod]
    simp_rw [macroForwardRate_def, macroBackwardRate_def,
      show ∀ e : S × S,
        kin.kPos ℓ * kin.avogadro * (∏ i, α i ^ crn.reactantX i ℓ) *
            (∏ j, β e.1 j ^ crn.reactantY j ℓ) =
          (kin.avogadro * (kin.kPos ℓ * ∏ i, α i ^ crn.reactantX i ℓ)) *
            (∏ j, β e.1 j ^ crn.reactantY j ℓ) from fun _ ↦ by ring,
      show ∀ e : S × S,
        kin.kNeg ℓ * kin.avogadro * (∏ i, α i ^ crn.productX i ℓ) *
            (∏ j, β e.1 j ^ crn.productY j ℓ) =
          (kin.avogadro * (kin.kNeg ℓ * ∏ i, α i ^ crn.productX i ℓ)) *
            (∏ j, β e.1 j ^ crn.productY j ℓ) from fun _ ↦ by ring]
    rw [multiset_prod_const_mul, multiset_prod_const_mul, ← forwardCycleCount_def,
      ← backwardCycleCount_def, pow_add, mul_pow, mul_pow, mul_pow, mul_pow]
    ring
  simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    sum_forward_add_backward_eq_length huniq hc]
  rw [macroCycleFactor]
  simp only [Finset.prod_mul_distrib]

/-- **Lemma 3.5**: for any reaction-graph cycle `c` of length `s = c.length` under
`HasDistinctSignedInternalColumns`, the cycle edge product of `scaledCMEGenerator` satisfies
`q_{y₁ y₂} ⋯ q_{y_s y₁} / V^s = macroCycleFactor α β c + O(V⁻¹)`. -/
theorem cycleEdgeProd_scaledCMEGenerator_div_pow_sub_isBigO (kin : MassActionKinetics crn)
    (huniq : crn.HasDistinctSignedInternalColumns) {S : Finset (Fin N₂ → ℕ)}
    {nx : ℝ → Fin N₁ → ℝ} {ny : ℝ → S → Fin N₂ → ℝ}
    {α : Fin N₁ → ℝ} {β : S → Fin N₂ → ℝ}
    (hnx : ∀ i, (fun V ↦ nx V i / (V * kin.avogadro) - α i) =O[atTop] (fun V : ℝ ↦ V⁻¹))
    (hny : ∀ u j, (fun V ↦ ny V u j / (V * kin.avogadro) - β u j) =O[atTop] (fun V : ℝ ↦ V⁻¹))
    {c : Cycle S} (hc : crn.IsReactionGraphCycle c) :
    (fun V ↦ (kin.scaledCMEGenerator S (nx V) (ny V) V).cycleEdgeProd c / V ^ c.length -
        kin.macroCycleFactor α β c) =O[atTop] (fun V : ℝ ↦ V⁻¹) := by
  rw [← kin.cycleEdgeProd_macroGenerator_eq_macroCycleFactor huniq α β hc]
  have hprod : ∀ m : Multiset (S × S),
      (fun V ↦ (m.map fun e ↦ (V⁻¹ • kin.scaledCMEGenerator S (nx V) (ny V) V) e.1 e.2).prod -
          (m.map fun e ↦ kin.macroGenerator S α β e.1 e.2).prod) =O[atTop]
        (fun V : ℝ ↦ V⁻¹) := fun m ↦ by
    induction m using Multiset.induction with
    | empty => simp [isBigO_zero]
    | cons a s ih =>
      have ha := kin.inv_smul_scaledCMEGenerator_sub_isBigO S hnx hny a.1 a.2
      have ha_bd : (fun V ↦ (V⁻¹ • kin.scaledCMEGenerator S (nx V) (ny V) V) a.1 a.2) =O[atTop]
          (fun _ ↦ (1 : ℝ)) :=
        (tendsto_sub_nhds_zero_iff.mp (ha.trans_tendsto tendsto_inv_atTop_zero)).isBigO_one ℝ
      have hs_bd : (fun V ↦ (s.map fun e ↦
            (V⁻¹ • kin.scaledCMEGenerator S (nx V) (ny V) V) e.1 e.2).prod) =O[atTop]
          (fun _ ↦ (1 : ℝ)) :=
        (tendsto_sub_nhds_zero_iff.mp (ih.trans_tendsto tendsto_inv_atTop_zero)).isBigO_one ℝ
      have h1 : (fun V ↦ ((V⁻¹ • kin.scaledCMEGenerator S (nx V) (ny V) V) a.1 a.2 -
            kin.macroGenerator S α β a.1 a.2) *
          (s.map fun e ↦ (V⁻¹ • kin.scaledCMEGenerator S (nx V) (ny V) V) e.1 e.2).prod) =O[atTop]
          (fun V : ℝ ↦ V⁻¹) := by simpa only [mul_one] using ha.mul hs_bd
      have h2 := ih.const_mul_left (kin.macroGenerator S α β a.1 a.2)
      refine (h1.add h2).congr_left fun V ↦ ?_
      simp only [Multiset.map_cons, Multiset.prod_cons]; ring
  refine (hprod c.edgeCycle.toMultiset).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  have heq : (c.edgeCycle.toMultiset.map fun e ↦
        (V⁻¹ • kin.scaledCMEGenerator S (nx V) (ny V) V) e.1 e.2).prod =
      (V⁻¹ • kin.scaledCMEGenerator S (nx V) (ny V) V).cycleEdgeProd c := rfl
  have heq2 : (c.edgeCycle.toMultiset.map fun e ↦ kin.macroGenerator S α β e.1 e.2).prod =
      (kin.macroGenerator S α β).cycleEdgeProd c := rfl
  rw [heq, heq2, Matrix.cycleEdgeProd_smul, inv_pow, div_eq_inv_mul]

/-- Volume-indexed mesoscopic reaction cycle flux using `scaledCMEGenerator`. -/
noncomputable def scaledReactionCycleFlux (kin : MassActionKinetics crn)
    (S : Finset (Fin N₂ → ℕ)) (nx : Fin N₁ → ℝ) (ny : S → Fin N₂ → ℝ) (V : ℝ)
    (ctilde : Fin M → ℤ) : ℝ :=
  ∑ c : {c : Cycle S // c.IsSimpleCycle},
    if crn.netCycleCount c.1 = ctilde then (kin.scaledCMEGenerator S nx ny V).cycleFlux c.1 else 0

theorem scaledReactionCycleFlux_eq_reactionCycleFlux (kin : MassActionKinetics crn)
    (S : Finset (Fin N₂ → ℕ)) (nx : Fin N₁ → ℝ) (V : ℝ) (ctilde : Fin M → ℤ) :
    kin.scaledReactionCycleFlux S nx (fun u j ↦ (u.1 j : ℝ)) V ctilde =
      kin.reactionCycleFlux S nx V ctilde := by
  rw [scaledReactionCycleFlux, kin.reactionCycleFlux_def, kin.scaledCMEGenerator_eq_cmeGenerator]

/-- Macroscopic reaction cycle flux `J_{c̃}`: sum of macroscopic directed cycle fluxes
`(macroGenerator S α β).cycleFlux c` over all simple cycles `c` in `S` with `φ(c) = c̃`. -/
noncomputable def macroReactionCycleFlux (kin : MassActionKinetics crn)
    (S : Finset (Fin N₂ → ℕ)) (α : Fin N₁ → ℝ) (β : S → Fin N₂ → ℝ)
    (ctilde : Fin M → ℤ) : ℝ :=
  ∑ c : {c : Cycle S // c.IsSimpleCycle},
    if crn.netCycleCount c.1 = ctilde then (kin.macroGenerator S α β).cycleFlux c.1 else 0

theorem macroReactionCycleFlux_def (kin : MassActionKinetics crn) (S : Finset (Fin N₂ → ℕ))
    (α : Fin N₁ → ℝ) (β : S → Fin N₂ → ℝ) (ctilde : Fin M → ℤ) :
    kin.macroReactionCycleFlux S α β ctilde =
      ∑ c : {c : Cycle S // c.IsSimpleCycle},
        if crn.netCycleCount c.1 = ctilde then (kin.macroGenerator S α β).cycleFlux c.1 else 0 :=
  by rfl

/-- Explicit expansion of `macroReactionCycleFlux` matching the right-hand side of the Section 3
Main Theorem (using `macroCycleFactor` on reaction-graph cycles and `0` on non-reaction-graph
cycles). -/
theorem macroReactionCycleFlux_eq_sum_macroCycleFactor (kin : MassActionKinetics crn)
    (huniq : crn.HasDistinctSignedInternalColumns) (S : Finset (Fin N₂ → ℕ))
    (α : Fin N₁ → ℝ) (β : S → Fin N₂ → ℝ) (ctilde : Fin M → ℤ) :
    kin.macroReactionCycleFlux S α β ctilde =
      ∑ s ∈ Finset.Icc 2 S.card,
        ∑ c : {c : Cycle S // c.IsSimpleCycle},
          if c.1.length = s then
            (by
              classical
              exact if crn.IsReactionGraphCycle c.1 then
                (-1 : ℝ) ^ (s - 1) * kin.macroCycleFactor α β c.1 *
                  (kin.macroGenerator S α β).complPrincipalMinor c.1.toFinset /
                  (kin.macroGenerator S α β).cycleFluxDenominator
              else 0) *
              ∏ ℓ : Fin M, if crn.netCycleCount c.1 ℓ = ctilde ℓ then (1 : ℝ) else 0
          else 0 := by
  classical
  rw [macroReactionCycleFlux_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hlen2 : 2 ≤ c.1.length := c.2.two_le_length
  have hlenS : c.1.length ≤ S.card := by
    have h1 := Finset.card_le_univ c.1.toFinset
    rw [Cycle.card_toFinset_eq_length c.2.nodup, Fintype.card_coe] at h1; exact h1
  rw [Finset.sum_eq_single c.1.length]
  · simp only [↓reduceIte]
    have hflux_eq : (kin.macroGenerator S α β).cycleFlux c.1 =
        if crn.IsReactionGraphCycle c.1 then
          (-1 : ℝ) ^ (c.1.length - 1) * kin.macroCycleFactor α β c.1 *
            (kin.macroGenerator S α β).complPrincipalMinor c.1.toFinset /
            (kin.macroGenerator S α β).cycleFluxDenominator
        else 0 := by
      by_cases hrg : crn.IsReactionGraphCycle c.1
      · rw [ite_eq_left hrg, Matrix.cycleFlux_def,
          kin.cycleEdgeProd_macroGenerator_eq_macroCycleFactor huniq α β hrg]
      · rw [ite_eq_right hrg, Matrix.cycleFlux_def]
        have hzero : (kin.macroGenerator S α β).cycleEdgeProd c.1 = 0 := by
          rw [isReactionGraphCycle_def] at hrg; push Not at hrg
          obtain ⟨e, he, hno⟩ := hrg
          rw [Matrix.cycleEdgeProd_def]
          refine Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨e, he, ?_⟩)
          have he' : e ∈ c.1.edgeCycle := by
            revert he
            generalize c.1.edgeCycle = ec
            induction ec using Quotient.inductionOn' with | h l => simp
          have hne : e.1 ≠ e.2 :=
            Cycle.hasDirectedEdge_ne_of_isSimpleCycle c.2 he'
          rw [kin.macroGenerator_apply_of_ne S α β hne]
          exact Finset.sum_eq_zero fun ℓ _ ↦ by simp [(hno ℓ).1, (hno ℓ).2]
        simp [hzero]
    rw [hflux_eq]
    by_cases h : crn.netCycleCount c.1 = ctilde
    · rw [ite_eq_left h]
      have hprod : (∏ ℓ : Fin M, if crn.netCycleCount c.1 ℓ = ctilde ℓ then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun ℓ _ ↦ by rw [congrFun h ℓ, ite_eq_left rfl]
      rw [hprod, mul_one]
    · rw [ite_eq_right h]
      have hex : ∃ ℓ : Fin M, crn.netCycleCount c.1 ℓ ≠ ctilde ℓ := by
        by_contra hall; push Not at hall; exact h (funext hall)
      obtain ⟨ℓ₀, hℓ₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (ite_eq_right hℓ₀), mul_zero]
  · intro s _ hne; exact ite_eq_right (Ne.symm hne)
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hlen2, hlenS⟩) hnot

/-- **Theorem 3.6 (Section 3 Main Theorem, repaired with explicit non-degeneracy `D(Q̂) ≠ 0`)**:
as `V → ∞`, the volume-normalized mesoscopic reaction cycle flux `ω_{c̃}(V) / V` (modeled via
`scaledReactionCycleFlux` / `scaledCMEGenerator` so that the fixed finite state graph `S` is
decoupled from the `V`-indexed count profile `ny V u` approximating `V * N_A * β u`) converges
to `J_{c̃}` (`macroReactionCycleFlux`), provided `D(Q̂) ≠ 0` (for example whenever `Q̂` is an
irreducible Markov generator). -/
theorem tendsto_scaledReactionCycleFlux_div_vol (kin : MassActionKinetics crn)
    (S : Finset (Fin N₂ → ℕ)) {nx : ℝ → Fin N₁ → ℝ} {ny : ℝ → S → Fin N₂ → ℝ}
    {α : Fin N₁ → ℝ} {β : S → Fin N₂ → ℝ}
    (hnx : ∀ i, (fun V ↦ nx V i / (V * kin.avogadro) - α i) =O[atTop] (fun V : ℝ ↦ V⁻¹))
    (hny : ∀ u j, (fun V ↦ ny V u j / (V * kin.avogadro) - β u j) =O[atTop] (fun V : ℝ ↦ V⁻¹))
    (hD : (kin.macroGenerator S α β).cycleFluxDenominator ≠ 0) (ctilde : Fin M → ℤ) :
    Tendsto (fun V ↦ kin.scaledReactionCycleFlux S (nx V) (ny V) V ctilde / V) atTop
      (𝓝 (kin.macroReactionCycleFlux S α β ctilde)) := by
  have htendQ := kin.tendsto_inv_smul_scaledCMEGenerator S hnx hny
  have hne : ∀ᶠ V : ℝ in atTop, V ≠ 0 := (eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ h.ne'
  have hfun : (fun V ↦ kin.scaledReactionCycleFlux S (nx V) (ny V) V ctilde / V) =
      fun V ↦ ∑ c : {c : Cycle S // c.IsSimpleCycle},
        if crn.netCycleCount c.1 = ctilde then
          (kin.scaledCMEGenerator S (nx V) (ny V) V).cycleFlux c.1 / V else 0 := by
    ext V; rw [scaledReactionCycleFlux, Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
  rw [hfun, macroReactionCycleFlux_def]
  have hsum : ∀ (t : Finset {c : Cycle S // c.IsSimpleCycle}),
      Tendsto (fun V ↦ ∑ c ∈ t,
          if crn.netCycleCount c.1 = ctilde then
            (kin.scaledCMEGenerator S (nx V) (ny V) V).cycleFlux c.1 / V else 0) atTop
        (𝓝 (∑ c ∈ t,
          if crn.netCycleCount c.1 = ctilde then
            (kin.macroGenerator S α β).cycleFlux c.1 else 0)) :=
    fun t ↦ by
      induction t using Finset.induction with
      | empty => simp
      | @insert a s has ih =>
        simp_rw [Finset.sum_insert has]
        refine Tendsto.add ?_ ih
        by_cases h : crn.netCycleCount a.1 = ctilde
        · simp only [h, ↓reduceIte]
          exact Matrix.tendsto_cycleFlux_div_of_tendsto a.2.nodup htendQ hne hD
        · simp [h]
  exact hsum Finset.univ

end MacroscopicCycleFluxTheory

end MassActionKinetics

/-! ### 2. Non-degenerate catalytic three-cycle witness -/

section Witness

/-- Strictly positive concentration profile `β : catalyticThreeCycleStates → Fin 3 → ℝ` for the
catalytic three-cycle network (`β u j = (j.1 : ℝ) + 5` uniformly, matching
`PropensityAsymptotics.lean`). -/
def catalyticThreeCycleConc : catalyticThreeCycleStates → Fin 3 → ℝ :=
  fun _ j ↦ (j.1 : ℝ) + 5

theorem catalyticThreeCycleConc_def (u : catalyticThreeCycleStates) (j : Fin 3) :
    catalyticThreeCycleConc u j = (j.1 : ℝ) + 5 := by rfl

/-- External concentration profile `α = (2, 3)` for `catalyticThreeCycleCRN`. -/
def catalyticThreeCycleExtConc : Fin 2 → ℝ :=
  fun i ↦ (i.1 : ℝ) + 2

theorem catalyticThreeCycleExtConc_def (i : Fin 2) :
    catalyticThreeCycleExtConc i = (i.1 : ℝ) + 2 := by rfl

private def catState0 : catalyticThreeCycleStates :=
  ⟨fun j ↦ if j = 0 then 1 else 0, mem_catalyticThreeCycleStates_iff _ |>.mpr (Or.inl rfl)⟩

private def catState1 : catalyticThreeCycleStates :=
  ⟨fun j ↦ if j = 1 then 1 else 0, mem_catalyticThreeCycleStates_iff _ |>.mpr (Or.inr (Or.inl rfl))⟩

private def catState2 : catalyticThreeCycleStates :=
  ⟨fun j ↦ if j = 2 then 1 else 0, mem_catalyticThreeCycleStates_iff _ |>.mpr (Or.inr (Or.inr rfl))⟩

private instance : Nonempty catalyticThreeCycleStates := ⟨catState0⟩

private lemma catState_trichotomy (u : catalyticThreeCycleStates) :
    u = catState0 ∨ u = catState1 ∨ u = catState2 := by
  rcases u with ⟨f, hf⟩
  rw [mem_catalyticThreeCycleStates_iff] at hf
  rcases hf with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma catStep01 :
    (fun j : Fin 3 ↦ (catState1.1 j : ℤ)) =
      (fun j ↦ (catState0.1 j : ℤ)) + catalyticThreeCycleCRN.colY 0 := by
  ext j; fin_cases j <;> decide

private lemma catStep12 :
    (fun j : Fin 3 ↦ (catState2.1 j : ℤ)) =
      (fun j ↦ (catState1.1 j : ℤ)) + catalyticThreeCycleCRN.colY 1 := by
  ext j; fin_cases j <;> decide

private lemma catStep20 :
    (fun j : Fin 3 ↦ (catState0.1 j : ℤ)) =
      (fun j ↦ (catState2.1 j : ℤ)) + catalyticThreeCycleCRN.colY 2 := by
  ext j; fin_cases j <;> decide

/-- The macroscopic generator `Q̂` of `catalyticThreeCycleKinetics` at `(α, β)` is an irreducible
Markov generator with strictly nonzero cycle-flux denominator `D(Q̂) ≠ 0`. -/
theorem isIrreducible_macroGenerator_catalyticThreeCycle :
    let Qhat := catalyticThreeCycleKinetics.macroGenerator catalyticThreeCycleStates
      catalyticThreeCycleExtConc catalyticThreeCycleConc
    Qhat.IsIrreducibleGenerator ∧ Qhat.cycleFluxDenominator ≠ 0 := by
  intro Qhat
  have hM : Qhat.IsMarkovGenerator :=
    catalyticThreeCycleKinetics.isMarkovGenerator_macroGenerator catalyticThreeCycleStates
      (fun i ↦ by dsimp [catalyticThreeCycleExtConc]; positivity)
      (fun u j ↦ by dsimp [catalyticThreeCycleConc]; positivity)
  have huniq := hasDistinctSignedInternalColumns_catalyticThreeCycleCRN
  have h01 : Qhat catState0 catState1 = 20 := by
    dsimp only [Qhat]
    rw [catalyticThreeCycleKinetics.macroGenerator_apply_add_colY huniq _ _ _ catStep01]
    exact macroForwardRate_catalyticThreeCycle 0
  have h12 : Qhat catState1 catState2 = 24 := by
    dsimp only [Qhat]
    rw [catalyticThreeCycleKinetics.macroGenerator_apply_add_colY huniq _ _ _ catStep12]
    exact macroForwardRate_catalyticThreeCycle 1
  have h20 : Qhat catState2 catState0 = 42 := by
    dsimp only [Qhat]
    rw [catalyticThreeCycleKinetics.macroGenerator_apply_add_colY huniq _ _ _ catStep20]
    exact macroForwardRate_catalyticThreeCycle 2
  have hne01 : catState0 ≠ catState1 := by decide
  have hne12 : catState1 ≠ catState2 := by decide
  have hne20 : catState2 ≠ catState0 := by decide
  have r01 : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < Qhat a b) catState0 catState1 :=
    Relation.ReflTransGen.single ⟨hne01, by rw [h01]; norm_num⟩
  have r12 : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < Qhat a b) catState1 catState2 :=
    Relation.ReflTransGen.single ⟨hne12, by rw [h12]; norm_num⟩
  have r20 : Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < Qhat a b) catState2 catState0 :=
    Relation.ReflTransGen.single ⟨hne20, by rw [h20]; norm_num⟩
  have hirr : Qhat.IsIrreducibleGenerator := ⟨hM, fun u v ↦ by
    rcases catState_trichotomy u with rfl | rfl | rfl <;>
      rcases catState_trichotomy v with rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact r01
    · exact r01.trans r12
    · exact r12.trans r20
    · exact Relation.ReflTransGen.refl
    · exact r12
    · exact r20
    · exact r20.trans r01
    · exact Relation.ReflTransGen.refl⟩
  exact ⟨hirr, Matrix.cycleFluxDenominator_ne_zero hirr⟩

/-- End-to-end Theorem 3.6 instantiation on the genuine open catalytic three-cycle network
`catalyticThreeCycleCRN` with integer floor particle counts (`scaledReactionCycleFlux` at
`ny V u j = ⌊2 * V * β u j⌋₊`): the volume-normalized mesoscopic reaction cycle flux for
`c̃ = (1, 1, 1)` converges to `J_{(1,1,1)} > 0` as `V → ∞`. -/
theorem tendsto_reactionCycleFlux_div_vol_catalyticThreeCycle :
    let ctilde : Fin 3 → ℤ := fun _ ↦ 1
    let nx : ℝ → Fin 2 → ℝ := fun V i ↦
      (Nat.floor (V * 2 * catalyticThreeCycleExtConc i) : ℝ)
    let ny : ℝ → catalyticThreeCycleStates → Fin 3 → ℝ := fun V u j ↦
      (Nat.floor (V * 2 * catalyticThreeCycleConc u j) : ℝ)
    Tendsto (fun V ↦ catalyticThreeCycleKinetics.scaledReactionCycleFlux
        catalyticThreeCycleStates (nx V) (ny V) V ctilde / V) atTop
      (𝓝 (catalyticThreeCycleKinetics.macroReactionCycleFlux catalyticThreeCycleStates
        catalyticThreeCycleExtConc catalyticThreeCycleConc ctilde)) ∧
      0 < catalyticThreeCycleKinetics.macroReactionCycleFlux catalyticThreeCycleStates
        catalyticThreeCycleExtConc catalyticThreeCycleConc ctilde := by
  intro ctilde nx ny
  have ⟨hirr, hD⟩ := isIrreducible_macroGenerator_catalyticThreeCycle
  have hav : catalyticThreeCycleKinetics.avogadro = 2 := rfl
  have hnx : ∀ i, (fun V ↦ nx V i / (V * catalyticThreeCycleKinetics.avogadro) -
      catalyticThreeCycleExtConc i) =O[atTop] (fun V : ℝ ↦ V⁻¹) := fun i ↦ by
    simpa only [nx, hav] using
      isBigO_inv_floor_nat (by positivity : (0 : ℝ) < 2)
        (by dsimp [catalyticThreeCycleExtConc]; positivity)
  have hny : ∀ u j, (fun V ↦ ny V u j / (V * catalyticThreeCycleKinetics.avogadro) -
      catalyticThreeCycleConc u j) =O[atTop] (fun V : ℝ ↦ V⁻¹) := fun u j ↦ by
    simpa only [ny, hav] using
      isBigO_inv_floor_nat (by positivity : (0 : ℝ) < 2)
        (by dsimp [catalyticThreeCycleConc]; positivity)
  refine ⟨catalyticThreeCycleKinetics.tendsto_scaledReactionCycleFlux_div_vol
    catalyticThreeCycleStates hnx hny hD ctilde, ?_⟩
  let c₀ : Cycle catalyticThreeCycleStates := ([catState0, catState1, catState2] : List _)
  have hc₀ : c₀.IsSimpleCycle :=
    ⟨Cycle.nodup_coe_iff.mpr (by decide),
      (Cycle.nontrivial_coe_nodup_iff (by decide)).mpr (by simp)⟩
  have hnet : catalyticThreeCycleCRN.netCycleCount c₀ = ctilde := by
    ext ℓ; fin_cases ℓ <;> decide
  have hpos_c₀ : 0 < (catalyticThreeCycleKinetics.macroGenerator catalyticThreeCycleStates
      catalyticThreeCycleExtConc catalyticThreeCycleConc).cycleFlux c₀ := by
    rw [Matrix.cycleFlux_pos_iff_of_isSimpleCycle hirr hc₀]
    intro x y hxy
    have huniq := hasDistinctSignedInternalColumns_catalyticThreeCycleCRN
    have hmem : (x, y) ∈ [(catState0, catState1), (catState1, catState2),
        (catState2, catState0)] := by
      simpa [c₀, Cycle.hasDirectedEdge_iff, Cycle.edgeCycle_cons] using hxy
    rcases List.mem_cons.mp hmem with h1 | hrest
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      rw [catalyticThreeCycleKinetics.macroGenerator_apply_add_colY huniq _ _ _ catStep01]
      have h0 : catalyticThreeCycleKinetics.macroForwardRate 0 catalyticThreeCycleExtConc
          (catalyticThreeCycleConc catState0) = 20 := macroForwardRate_catalyticThreeCycle 0
      rw [h0]; norm_num
    · rcases List.mem_cons.mp hrest with h2 | hrest2
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        rw [catalyticThreeCycleKinetics.macroGenerator_apply_add_colY huniq _ _ _ catStep12]
        have h1 : catalyticThreeCycleKinetics.macroForwardRate 1 catalyticThreeCycleExtConc
            (catalyticThreeCycleConc catState1) = 24 := macroForwardRate_catalyticThreeCycle 1
        rw [h1]; norm_num
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hrest2)
        rw [catalyticThreeCycleKinetics.macroGenerator_apply_add_colY huniq _ _ _ catStep20]
        have h2 : catalyticThreeCycleKinetics.macroForwardRate 2 catalyticThreeCycleExtConc
            (catalyticThreeCycleConc catState2) = 42 := macroForwardRate_catalyticThreeCycle 2
        rw [h2]; norm_num
  rw [MassActionKinetics.macroReactionCycleFlux_def]
  refine lt_of_lt_of_le hpos_c₀ ?_
  have hle := Finset.single_le_sum (s := Finset.univ)
    (f := fun c : {c : Cycle catalyticThreeCycleStates // c.IsSimpleCycle} ↦
      if catalyticThreeCycleCRN.netCycleCount c.1 = ctilde then
        (catalyticThreeCycleKinetics.macroGenerator catalyticThreeCycleStates
          catalyticThreeCycleExtConc catalyticThreeCycleConc).cycleFlux c.1 else 0)
    (fun c _ ↦ by
      split_ifs
      · exact Matrix.cycleFlux_nonneg_of_isSimpleCycle hirr c.2
      · exact le_rfl)
    (Finset.mem_univ ⟨c₀, hc₀⟩)
  simpa [hnet] using hle

end Witness

end ChemicalReactionNetwork
end Papers.arxiv_2111_07497
