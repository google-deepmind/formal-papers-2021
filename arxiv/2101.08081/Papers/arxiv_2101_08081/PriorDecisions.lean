module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Trifonov, "Recursive Trellis
   Processing of Large Polarization Kernels", arXiv:2101.08081 (v2),
   https://arxiv.org/abs/2101.08081. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08081.MaximizationForest

/-!
# Handling Prior Decisions via CBT Index Offsets (Section III-B.2)

This module formalizes Section III-B.2 ("Handling prior decisions": Equations (10)–(12)) of
Peter Trifonov, *Recursive Trellis Processing of Large Polarization Kernels*
(`arXiv:2101.08081v2`).

## Main declarations

- `Papers.«arxiv-2101.08081».priorDecisionOffset`,
  `Papers.«arxiv-2101.08081».residualPriorDecisions`,
  `Papers.«arxiv-2101.08081».residualPriorPrefix`:
  the aggregate prior-decision offset $h_{x,y} = \sum_{j=0}^{i-1} u_j h_{j,x,y}$ (Equation (10))
  or $\sum_{j=0}^{i-1} u_j \omega_{j,x,y}$ (Equation (12)), and residual prior-decision masks for
  unsolvable rows.
- `Papers.«arxiv-2101.08081».priorDecisionWord_decomp_of_row_eq`,
  `Papers.«arxiv-2101.08081».extendedCBTEntryQ_eq_shift_of_solvable_subset`,
  `Papers.«arxiv-2101.08081».extendedCBTEntryQ_eq_cbtQ_shift_of_all_solvable`:
  single-section **Equation (10)** absorption of solvable rows $j \in S$ (showing proper
  subsections need $h_{j,x',y'} = 0$ once solved at $[x, y)$, and fallback $h_{j,x,y} = 0$
  for $j \notin S$).
- `Papers.«arxiv-2101.08081».extendedCBTEntryQ_eq_max_with_priorDecisionOffset_general`,
  `Papers.«arxiv-2101.08081».extendedCBTEntryQ_eq_max_with_priorDecisionOffset`,
  `Papers.«arxiv-2101.08081».canonicalSectionSolvableSet`,
  `Papers.«arxiv-2101.08081».canonicalSectionOffset`,
  `Papers.«arxiv-2101.08081».extendedCBTEntryQ_eq_max_with_canonicalPriorOffset`:
  **Equations (10) & (11) (`\label{mCBTOffset}`)** for arbitrary partial-solvability subsets
  $(S_L, S_R)$, canonical section offsets (zero on unsolvable rows), and full-solvability
  specialization to untranslated child tables.
- `Papers.«arxiv-2101.08081».maxForestSubtreeQWithTables`,
  `Papers.«arxiv-2101.08081».subforest_index_with_priorDecisionOffset`,
  `Papers.«arxiv-2101.08081».extendedCBTEntryQ_eq_maxForestSubtreeQ_with_partialPriorOffset`,
  `Papers.«arxiv-2101.08081».extendedCBTEntryQ_eq_maxForestSubtreeQ_with_priorDecisionOffset`,
  `Papers.«arxiv-2101.08081».canonicalSubforestSolvableSet`,
  `Papers.«arxiv-2101.08081».canonicalSubforestOffset`,
  `Papers.«arxiv-2101.08081».extendedCBTEntryQ_eq_maxForestSubtreeQ_with_canonicalPriorOffset`:
  **Equation (12)** connecting the translated phase-$i$ CBT entry ($i \ge i_0$) to a shifted
  subtree root of the phase-$i_0$ maximization forest, with residual prior decisions at smaller
  sections for unsolvable rows $j < i_0$ ($\omega_{j,x,y} = 0$).

## Source correspondence

- Section III-B.2, Equations (10)–(11) (`\label{mCBTOffset}`, lines 311–336):
  `priorDecisionOffset`, `residualPriorDecisions`, `priorDecisionWord_decomp_of_row_eq`,
  `extendedCBTEntryQ_eq_shift_of_solvable_subset`,
  `extendedCBTEntryQ_eq_cbtQ_shift_of_all_solvable`,
  `extendedCBTEntryQ_eq_max_with_priorDecisionOffset_general`,
  `extendedCBTEntryQ_eq_max_with_priorDecisionOffset`,
  `canonicalSectionSolvableSet`, `canonicalSectionOffset`,
  `extendedCBTEntryQ_eq_max_with_canonicalPriorOffset`
- Section III-B.2, Equation (12) (lines 337–353):
  `maxForestSubtreeQWithTables`, `residualPriorPrefix`, `subforest_index_with_priorDecisionOffset`,
  `extendedCBTEntryQ_eq_maxForestSubtreeQ_with_partialPriorOffset`,
  `extendedCBTEntryQ_eq_maxForestSubtreeQ_with_priorDecisionOffset`,
  `canonicalSubforestSolvableSet`, `canonicalSubforestOffset`,
  `extendedCBTEntryQ_eq_maxForestSubtreeQ_with_canonicalPriorOffset`

## Formalization notes

Line 352 of `rkp.tex` writes $\sum_{j=0}^{i-1} u_i \omega_{j,x,y}$ where
$\sum_{j=0}^{i-1} u_j \omega_{j,x,y}$ is intended (see `Papers/arxiv-2101.08081/README.md`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_08081

open Matrix BigOperators Finset
open TauCeti (LinearCode)

/-! ### Section III-B.2: Handling Prior Decisions (Equations (10)–(12)) -/

/-- The prior-decision position offset $h_{x,y} = \sum_{j=0}^{i-1} u_j h_{j,x,y}$ at section
$[x, y)$ given prior decisions $u_0^{i-1}$ and the per-row coset offset vectors $h_{j,x,y}$ from
Equation (10) (or $\omega_{j,x,y}$ from Equation (12)). -/
def priorDecisionOffset {i : ℕ} {ι : Type*} (uPrev : Fin i → ZMod 2)
    (hRow : Fin i → ι → ZMod 2) : ι → ZMod 2 :=
  ∑ j : Fin i, uPrev j • hRow j

/-- Evaluation of `priorDecisionOffset`. -/
@[simp]
theorem priorDecisionOffset_apply {i : ℕ} {ι : Type*} (uPrev : Fin i → ZMod 2)
    (hRow : Fin i → ι → ZMod 2) (r : ι) :
    priorDecisionOffset uPrev hRow r = ∑ j : Fin i, uPrev j * hRow j r := by
  simp [priorDecisionOffset, Finset.sum_apply]

/-- When all prior decisions vanish ($u_0^{i-1} = 0$), the position offset $h_{x,y}$ is zero. -/
@[simp]
theorem priorDecisionOffset_zero {i : ℕ} {ι : Type*} (hRow : Fin i → ι → ZMod 2) :
    priorDecisionOffset (0 : Fin i → ZMod 2) hRow = 0 := by
  ext r
  simp [priorDecisionOffset]

/-- If each row $j < i$ of the kernel restricted to $[x, y)$ decomposes according to Equation (10)
as $f_{j,x,y} G_{i,x,y}^{(s)} + h_{j,x,y} G_{i,x,y}' = K_{j, x..y-1}$, then the prior-decision
shift $\sum_{j=0}^{i-1} u_j K_{j, x..y-1}$ decomposes as
$(\sum_{j=0}^{i-1} u_j f_{j,x,y}) G_{i,x,y}^{(s)} + h_{x,y} G_{i,x,y}'$. -/
theorem priorDecisionWord_decomp_of_row_eq {l i x y kS k' : ℕ}
    (hi : i ≤ l) (hy : y ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (Gs : Matrix (Fin kS) (Fin (y - x)) (ZMod 2))
    (G' : Matrix (Fin k') (Fin (y - x)) (ZMod 2))
    (fRow : Fin i → Fin kS → ZMod 2)
    (hRow : Fin i → Fin k' → ZMod 2)
    (hdecomp : ∀ j : Fin i,
      (fRow j ᵥ* Gs) + (hRow j ᵥ* G') =
        sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c))
    (uPrev : Fin i → ZMod 2) :
    sectionRestrictLinear (x := x) hy (priorDecisionWord hi K uPrev) =
      ((∑ j : Fin i, uPrev j • fRow j) ᵥ* Gs) +
        (priorDecisionOffset uPrev hRow ᵥ* G') := by
  ext c
  simp only [Pi.add_apply, Matrix.vecMul, dotProduct, priorDecisionOffset_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm (s := univ) (t := univ)]
  rw [Finset.sum_comm (s := univ) (t := univ) (f := fun r j ↦ uPrev j * hRow j r * G' r c)]
  rw [← Finset.sum_add_distrib]
  simp only [sectionRestrictLinear_apply, priorDecisionWord_def, Matrix.vecMul, dotProduct,
    kernelTopRows_apply]
  refine Fintype.sum_congr _ _ fun j ↦ ?_
  have hj := congr_fun (hdecomp j) c
  simp only [Pi.add_apply, Matrix.vecMul, dotProduct, sectionRestrictLinear_apply] at hj
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, hj]

/-- Residual prior decisions $u_{\mathrm{res}} \in \mathbb{F}_2^i$ obtained by zeroing out all
coordinates $j \in S$ that have already been absorbed into a section offset $h_{j,x,y}$ (or
$\omega_{j,x,y}$). -/
def residualPriorDecisions {i : ℕ} (S : Finset (Fin i)) (uPrev : Fin i → ZMod 2)
    (j : Fin i) : ZMod 2 :=
  if j ∈ S then 0 else uPrev j

/-- Unfolding lemma for `residualPriorDecisions`. -/
theorem residualPriorDecisions_def {i : ℕ} (S : Finset (Fin i)) (uPrev : Fin i → ZMod 2) :
    residualPriorDecisions S uPrev = fun j ↦ if j ∈ S then 0 else uPrev j := by rfl

/-- Evaluation of `residualPriorDecisions`. -/
@[simp]
theorem residualPriorDecisions_apply {i : ℕ} (S : Finset (Fin i)) (uPrev : Fin i → ZMod 2)
    (j : Fin i) :
    residualPriorDecisions S uPrev j = if j ∈ S then 0 else uPrev j := by rfl

/-- When every row $j < i$ is solved ($S = \mathrm{univ}$), no residual prior decisions remain. -/
@[simp]
theorem residualPriorDecisions_univ {i : ℕ} (uPrev : Fin i → ZMod 2) :
    residualPriorDecisions Finset.univ uPrev = 0 := by
  ext j; simp

/-- When no rows are solved ($S = \emptyset$), all prior decisions remain in the residual. -/
@[simp]
theorem residualPriorDecisions_empty {i : ℕ} (uPrev : Fin i → ZMod 2) :
    residualPriorDecisions ∅ uPrev = uPrev := by
  ext j; simp

/-- Residual prior decisions vanish when $u_0^{i-1} = 0$. -/
@[simp]
theorem residualPriorDecisions_zero {i : ℕ} (S : Finset (Fin i)) :
    residualPriorDecisions S (0 : Fin i → ZMod 2) = 0 := by
  ext j; simp

/-- Residual phase-$i_0$ prefix of prior decisions $u_0^{i-1}$ ($i_0 \le i$) obtained by zeroing out
indices $j < i_0$ that belong to a solvable set $S_0 \subseteq \{0, \dots, i - 1\}$. Unsolvable
rows $j < i_0$ ($j \notin S_0$) remain active when looking up child CBTs constructed at phase
$i_0$. -/
def residualPriorPrefix {i₀ i : ℕ} (h0i : i₀ ≤ i) (S₀ : Finset (Fin i))
    (uPrev : Fin i → ZMod 2) (j : Fin i₀) : ZMod 2 :=
  if (⟨j.val, lt_of_lt_of_le j.isLt h0i⟩ : Fin i) ∈ S₀ then 0
  else uPrev ⟨j.val, lt_of_lt_of_le j.isLt h0i⟩

/-- Unfolding lemma for `residualPriorPrefix`. -/
theorem residualPriorPrefix_def {i₀ i : ℕ} (h0i : i₀ ≤ i) (S₀ : Finset (Fin i))
    (uPrev : Fin i → ZMod 2) :
    residualPriorPrefix h0i S₀ uPrev = fun j ↦
      if (⟨j.val, lt_of_lt_of_le j.isLt h0i⟩ : Fin i) ∈ S₀ then 0
      else uPrev ⟨j.val, lt_of_lt_of_le j.isLt h0i⟩ := by rfl

/-- Evaluation of `residualPriorPrefix`. -/
@[simp]
theorem residualPriorPrefix_apply {i₀ i : ℕ} (h0i : i₀ ≤ i) (S₀ : Finset (Fin i))
    (uPrev : Fin i → ZMod 2) (j : Fin i₀) :
    residualPriorPrefix h0i S₀ uPrev j =
      if (⟨j.val, lt_of_lt_of_le j.isLt h0i⟩ : Fin i) ∈ S₀ then 0
      else uPrev ⟨j.val, lt_of_lt_of_le j.isLt h0i⟩ := by rfl

/-- When every row $j < i$ is solved at phase $i_0$ ($S_0 = \mathrm{univ}$), the residual
phase-$i_0$ prefix is zero. -/
@[simp]
theorem residualPriorPrefix_univ {i₀ i : ℕ} (h0i : i₀ ≤ i) (uPrev : Fin i → ZMod 2) :
    residualPriorPrefix h0i Finset.univ uPrev = 0 := by
  ext j; simp

/-- When no rows are solved ($S_0 = \emptyset$), `residualPriorPrefix` restricts $u_0^{i-1}$ to
the first $i_0$ coordinates. -/
@[simp]
theorem residualPriorPrefix_empty {i₀ i : ℕ} (h0i : i₀ ≤ i) (uPrev : Fin i → ZMod 2) :
    residualPriorPrefix h0i ∅ uPrev =
      fun j ↦ uPrev ⟨j.val, lt_of_lt_of_le j.isLt h0i⟩ := by
  ext j; simp

/-- The residual phase-$i_0$ prefix vanishes when $u_0^{i-1} = 0$. -/
@[simp]
theorem residualPriorPrefix_zero {i₀ i : ℕ} (h0i : i₀ ≤ i) (S₀ : Finset (Fin i)) :
    residualPriorPrefix h0i S₀ (0 : Fin i → ZMod 2) = 0 := by
  ext j; simp

private lemma sectionCorrelation_lastCases_zero {l a b : ℕ} (hb : b ≤ l)
    (w : Fin (b - a) → ZMod 2) (s : Fin l → ℝ) :
    sectionCorrelation (by omega : b ≤ l + 1) w (Fin.lastCases 0 s) =
      sectionCorrelation hb w s := by
  rw [sectionCorrelation_def, sectionCorrelation_def]
  refine Fintype.sum_congr _ _ fun j ↦ ?_
  have hcast : (⟨a + j.val, by omega⟩ : Fin (l + 1)) =
      (⟨a + j.val, by omega⟩ : Fin l).castSucc := rfl
  rw [hcast, Fin.lastCases_castSucc]

private lemma priorDecisionOffset_eq_sum_subset {i : ℕ} {ι : Type*}
    (S : Finset (Fin i)) (uPrev : Fin i → ZMod 2) (hRow : Fin i → ι → ZMod 2)
    (hzero : ∀ j ∉ S, hRow j = 0) :
    priorDecisionOffset uPrev hRow = ∑ j ∈ S, uPrev j • hRow j := by
  ext r
  simp only [priorDecisionOffset_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  symm
  refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_
  simp [hzero j hj]

private lemma priorDecisionWord_eq_residual_add_sum_subset {l i : ℕ} (hi : i ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (S : Finset (Fin i)) (uPrev : Fin i → ZMod 2) :
    priorDecisionWord hi K uPrev =
      priorDecisionWord hi K (residualPriorDecisions S uPrev) +
        ∑ j ∈ S, uPrev j • fun c ↦ K ⟨j.val, by omega⟩ c := by
  ext c
  simp only [priorDecisionWord_def, Matrix.vecMul, dotProduct, kernelTopRows_apply,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, residualPriorDecisions_apply]
  rw [← Finset.sum_sdiff (Finset.subset_univ S)]
  congr 1
  have hdiff : ∑ j : Fin i,
      (if j ∈ S then 0 else uPrev j) * K ⟨j.val, by omega⟩ c =
      ∑ j ∈ univ \ S, (if j ∈ S then 0 else uPrev j) * K ⟨j.val, by omega⟩ c := by
    symm
    refine Finset.sum_subset Finset.sdiff_subset fun j _ hj ↦ ?_
    have hjS : j ∈ S := by simpa [Finset.mem_sdiff] using hj
    simp [hjS]
  rw [hdiff]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjS : j ∉ S := (Finset.mem_sdiff.mp hj).2
  simp [hjS]

private lemma priorDecisionWord_eq_prefix_add_sum_subset {l i₀ i : ℕ}
    (h0i : i₀ ≤ i) (hi : i ≤ l) (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (S₀ : Finset (Fin i)) (hge : ∀ j : Fin i, i₀ ≤ j.val → j ∈ S₀)
    (uPrev : Fin i → ZMod 2) :
    priorDecisionWord hi K uPrev =
      priorDecisionWord (by omega : i₀ ≤ l) K (residualPriorPrefix h0i S₀ uPrev) +
        ∑ j ∈ S₀, uPrev j • fun c ↦ K ⟨j.val, by omega⟩ c := by
  ext c
  simp only [priorDecisionWord_def, Matrix.vecMul, dotProduct, kernelTopRows_apply,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, residualPriorPrefix_apply]
  rw [← Finset.sum_sdiff (Finset.subset_univ S₀)]
  congr 1
  let g : Fin i₀ → Fin i := fun j₀ ↦ ⟨j₀.val, lt_of_lt_of_le j₀.isLt h0i⟩
  have hsum₀ :
      ∑ j₀ : Fin i₀, (if g j₀ ∈ S₀ then 0 else uPrev (g j₀)) * K ⟨(g j₀).val, by omega⟩ c =
        ∑ j₀ ∈ univ.filter (fun j₀ : Fin i₀ ↦ g j₀ ∉ S₀),
          uPrev (g j₀) * K ⟨(g j₀).val, by omega⟩ c := by
    have hite : ∀ j₀ : Fin i₀,
        (if g j₀ ∈ S₀ then 0 else uPrev (g j₀)) * K ⟨(g j₀).val, by omega⟩ c =
          if g j₀ ∉ S₀ then uPrev (g j₀) * K ⟨(g j₀).val, by omega⟩ c else 0 := by
      intro j₀; by_cases h : g j₀ ∈ S₀ <;> simp [h]
    simp_rw [hite]
    rw [← Finset.sum_filter]
  rw [hsum₀]
  symm
  refine Finset.sum_bij (fun j₀ _ ↦ g j₀) ?_ ?_ ?_ ?_
  · intro j₀ hj₀
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj₀).2⟩
  · intro j₁ _ j₂ _ h
    simpa [g, Fin.ext_iff] using h
  · intro j hj
    have hjS : j ∉ S₀ := (Finset.mem_sdiff.mp hj).2
    have hlt : j.val < i₀ := by
      by_contra hnot
      exact hjS (hge j (by omega))
    refine ⟨⟨j.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    simpa [g] using hjS
  · intro j₀ _
    rfl

private lemma sectionRestrictLinear_priorDecisionWord_subset_decomp
    {l i x y kS k' : ℕ} (hi : i ≤ l) (hy : y ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (Gs : Matrix (Fin kS) (Fin (y - x)) (ZMod 2))
    (G' : Matrix (Fin k') (Fin (y - x)) (ZMod 2))
    (S : Finset (Fin i))
    (fRow : Fin i → Fin kS → ZMod 2) (hRow : Fin i → Fin k' → ZMod 2)
    (hdecomp : ∀ j ∈ S,
      (fRow j ᵥ* Gs) + (hRow j ᵥ* G') =
        sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c))
    (hzero : ∀ j ∉ S, hRow j = 0)
    (uPrev : Fin i → ZMod 2) :
    sectionRestrictLinear (x := x) hy (priorDecisionWord hi K uPrev) =
      sectionRestrictLinear (x := x) hy
        (priorDecisionWord hi K (residualPriorDecisions S uPrev)) +
      ((∑ j ∈ S, uPrev j • fRow j) ᵥ* Gs) +
      (priorDecisionOffset uPrev hRow ᵥ* G') := by
  rw [priorDecisionWord_eq_residual_add_sum_subset hi K S uPrev, map_add, map_sum,
    priorDecisionOffset_eq_sum_subset S uPrev hRow hzero]
  ext c
  simp only [Pi.add_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.vecMul, dotProduct, Finset.sum_mul]
  rw [add_assoc]
  congr 1
  rw [Finset.sum_comm (s := univ) (t := S) (f := fun r j ↦ uPrev j * fRow j r * Gs r c)]
  rw [Finset.sum_comm (s := univ) (t := S) (f := fun r j ↦ uPrev j * hRow j r * G' r c)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjc := congr_fun (hdecomp j hj) c
  simp only [Pi.add_apply, Matrix.vecMul, dotProduct, sectionRestrictLinear_apply] at hjc
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, hjc, sectionRestrictLinear_apply]

/-- When all prior decisions vanish ($u_0^{i-1} = 0$), the translated CBT entry
`extendedCBTEntryQ` coincides with the base `SectionBasis.cbtQ` evaluated on `Fin.lastCases 0 s`. -/
theorem extendedCBTEntryQ_zero_eq_cbtQ {l i x y kS k' : ℕ}
    (hi : i ≤ l) (hy : y ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (B : SectionBasis (extendedKernelCode K i hi) x y (by omega) kS k')
    (s : Fin l → ℝ) (v : Fin k' → ZMod 2) :
    extendedCBTEntryQ hi hy K (0 : Fin i → ZMod 2) (v ᵥ* B.G') s =
      B.cbtQ (Fin.lastCases 0 s) v := by
  rw [extendedCBTEntryQ_def, SectionBasis.cbtQ_def]
  have htr : translatedSectionCoset hi hy K (0 : Fin i → ZMod 2)
      (sectionCosetOfRep (extendedKernelCode K i hi) (by omega) (v ᵥ* B.G')) =
      sectionCosetOfRep (extendedKernelCode K i hi) (by omega) (v ᵥ* B.G') := by
    ext w
    rw [mem_translatedSectionCoset_iff]
    have hw0 : sectionRestrictLinear (x := x) hy (priorDecisionWord hi K 0) = 0 := by
      ext j
      simp [sectionRestrictLinear_apply, priorDecisionWord_def]
    simp [hw0]
  have hnon := sectionCosetOfRep_nonempty (extendedKernelCode K i hi) (by omega : y ≤ l + 1)
    (v ᵥ* B.G')
  rw [cosetMaxCorrelation_congr_set hy htr _ hnon s]
  apply le_antisymm
  · rw [cosetMaxCorrelation_le_iff]
    intro c hc
    rw [← sectionCorrelation_lastCases_zero hy c s]
    exact sectionCorrelation_le_cosetMaxCorrelation (by omega) _ hnon _ hc
  · rw [cosetMaxCorrelation_le_iff]
    intro c hc
    rw [sectionCorrelation_lastCases_zero hy c s]
    exact sectionCorrelation_le_cosetMaxCorrelation hy _ hnon _ hc

/-- **Single-section Equation (10) shift theorem (`rkp.tex:319-330`)**:
For any `SectionBasis` $B$ of $\overline{\mathcal{C}}^{(i)}$ on $[x, y) \subseteq [0, l)$ and any
subset $S \subseteq \{0, \dots, i-1\}$ of prior rows solving Equation (10) on $[x, y)$ (with
fallback $h_{j,x,y} = 0$ for unsolvable rows $j \notin S$), absorbing the solvable rows turns the
translated CBT entry at $u_0^{i-1}$ into the translated CBT entry at
`residualPriorDecisions S uPrev` evaluated at $v + h_{x,y}$. -/
theorem extendedCBTEntryQ_eq_shift_of_solvable_subset
    {l i x y kS k' : ℕ}
    (hi : i ≤ l) (hy : y ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (B : SectionBasis (extendedKernelCode K i hi) x y (by omega) kS k')
    (S : Finset (Fin i))
    (fRow : Fin i → Fin kS → ZMod 2) (hRow : Fin i → Fin k' → ZMod 2)
    (hdecomp : ∀ j ∈ S,
      (fRow j ᵥ* B.Gs) + (hRow j ᵥ* B.G') =
        sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c))
    (hzero : ∀ j ∉ S, hRow j = 0)
    (uPrev : Fin i → ZMod 2) (s : Fin l → ℝ) (v : Fin k' → ZMod 2) :
    extendedCBTEntryQ hi hy K uPrev (v ᵥ* B.G') s =
      extendedCBTEntryQ hi hy K (residualPriorDecisions S uPrev)
        ((v + priorDecisionOffset uPrev hRow) ᵥ* B.G') s := by
  rw [extendedCBTEntryQ_def, extendedCBTEntryQ_def]
  apply cosetMaxCorrelation_congr_set
  ext c
  rw [mem_translatedSectionCoset_iff, mem_translatedSectionCoset_iff,
    mem_sectionCosetOfRep_iff, mem_sectionCosetOfRep_iff]
  have hw := sectionRestrictLinear_priorDecisionWord_subset_decomp hi hy K B.Gs B.G' S
    fRow hRow hdecomp hzero uPrev
  have hf : (∑ j ∈ S, uPrev j • fRow j) ᵥ* B.Gs ∈
      shortenedSectionCode (extendedKernelCode K i hi) x y (by omega) := by
    rw [← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp B.Gs_gen]
    exact Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩
  rw [hw, Matrix.add_vecMul]
  have hdiff :
      c - (sectionRestrictLinear (x := x) hy
          (priorDecisionWord hi K (residualPriorDecisions S uPrev)) +
        ((∑ j ∈ S, uPrev j • fRow j) ᵥ* B.Gs) +
        (priorDecisionOffset uPrev hRow ᵥ* B.G')) - (v ᵥ* B.G') =
      (c - sectionRestrictLinear (x := x) hy
          (priorDecisionWord hi K (residualPriorDecisions S uPrev)) -
        ((v ᵥ* B.G') + (priorDecisionOffset uPrev hRow ᵥ* B.G'))) -
        ((∑ j ∈ S, uPrev j • fRow j) ᵥ* B.Gs) := by
    abel
  rw [hdiff]
  exact ⟨fun h ↦ by simpa using Submodule.add_mem _ h hf,
    fun h ↦ Submodule.sub_mem _ h hf⟩

/-- **Single-section Equation (10) full-solvability corollary (`rkp.tex:329`)**:
When every prior row $j < i$ solves Equation (10) on $[x, y)$ ($S = \mathrm{univ}$), all prior
decisions are absorbed into the offset $h_{x,y}$ and `extendedCBTEntryQ` equals the base CBT entry
`B.cbtQ (Fin.lastCases 0 s) (v + h_{x,y})` — so proper subsections need $h_{j,x',y'} = 0$ once
solved at $[x, y)$. -/
theorem extendedCBTEntryQ_eq_cbtQ_shift_of_all_solvable
    {l i x y kS k' : ℕ}
    (hi : i ≤ l) (hy : y ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (B : SectionBasis (extendedKernelCode K i hi) x y (by omega) kS k')
    (fRow : Fin i → Fin kS → ZMod 2) (hRow : Fin i → Fin k' → ZMod 2)
    (hdecomp : ∀ j : Fin i,
      (fRow j ᵥ* B.Gs) + (hRow j ᵥ* B.G') =
        sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c))
    (uPrev : Fin i → ZMod 2) (s : Fin l → ℝ) (v : Fin k' → ZMod 2) :
    extendedCBTEntryQ hi hy K uPrev (v ᵥ* B.G') s =
      B.cbtQ (Fin.lastCases 0 s) (v + priorDecisionOffset uPrev hRow) := by
  rw [extendedCBTEntryQ_eq_shift_of_solvable_subset hi hy K B Finset.univ fRow hRow
    (fun j _ ↦ hdecomp j) (fun j hj ↦ absurd (Finset.mem_univ j) hj) uPrev s v,
    residualPriorDecisions_univ]
  exact extendedCBTEntryQ_zero_eq_cbtQ hi hy K B s (v + priorDecisionOffset uPrev hRow)

private lemma concatSectionWords_sub {x z y : ℕ} (hxz : x ≤ z) (hzy : z ≤ y)
    (cL₁ cL₂ : Fin (z - x) → ZMod 2) (cR₁ cR₂ : Fin (y - z) → ZMod 2) :
    concatSectionWords hxz hzy (cL₁ - cL₂) (cR₁ - cR₂) =
      concatSectionWords hxz hzy cL₁ cR₁ - concatSectionWords hxz hzy cL₂ cR₂ := by
  rw [eq_sub_iff_add_eq, ← concatSectionWords_add, sub_add_cancel, sub_add_cancel]

private lemma sectionRestrictLinear_concat_split {n x z y : ℕ}
    (hxz : x ≤ z) (hzy : z ≤ y) (hy : y ≤ n) (w : Fin n → ZMod 2) :
    sectionRestrictLinear (x := x) hy w =
      concatSectionWords hxz hzy
        (sectionRestrictLinear (x := x) (hzy.trans hy) w)
        (sectionRestrictLinear (x := z) hy w) := by
  ext j; by_cases hlt : j.val < z - x
  · simp [concatSectionWords_apply_lt hxz hzy _ _ j hlt]
  · have hidx : z + (j.val - (z - x)) = x + j.val := by omega
    rw [concatSectionWords_apply_ge hxz hzy _ _ j hlt]
    simp only [sectionRestrictLinear_apply]; congr 1; ext; exact hidx.symm

/-- Base recursive CBT merge on translated extended-kernel cosets (without absorbing prior rows on
either child section, i.e., $S_L = S_R = \emptyset$). -/
theorem extendedCBTEntryQ_eq_max_add
    {l i x z y kSL kSR kCL kCR k'' k' : ℕ}
    (hi : i ≤ l) (hxz : x ≤ z) (hzy : z ≤ y) (hy : y ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (B : SplitSectionBasis (extendedKernelCode K i hi) hxz hzy (by omega)
      kSL kSR kCL kCR k'' k')
    (uPrev : Fin i → ZMod 2) (s : Fin l → ℝ) (v : Fin k' → ZMod 2) :
    extendedCBTEntryQ hi hy K uPrev (v ᵥ* B.G') s =
      univMax fun w : Fin k'' → ZMod 2 ↦
        extendedCBTEntryQ hi (hzy.trans hy) K uPrev (B.leftCosetIdx w v ᵥ* B.BL.G') s +
          extendedCBTEntryQ hi hy K uPrev (B.rightCosetIdx w v ᵥ* B.BR.G') s := by
  have hwFull := sectionRestrictLinear_concat_split hxz hzy hy (priorDecisionWord hi K uPrev)
  have hmem : ∀ c : Fin (y - x) → ZMod 2,
      c ∈ translatedSectionCoset hi hy K uPrev
          (sectionCosetOfRep (extendedKernelCode K i hi) (by omega) (v ᵥ* B.G')) ↔
        ∃ w : Fin k'' → ZMod 2,
          ∃ cL ∈ translatedSectionCoset hi (hzy.trans hy) K uPrev
            (sectionCosetOfRep (extendedKernelCode K i hi) (by omega)
              (B.leftCosetIdx w v ᵥ* B.BL.G')),
          ∃ cR ∈ translatedSectionCoset hi hy K uPrev
            (sectionCosetOfRep (extendedKernelCode K i hi) (by omega)
              (B.rightCosetIdx w v ᵥ* B.BR.G')),
            c = concatSectionWords hxz hzy cL cR := by
    intro c
    rw [mem_translatedSectionCoset_iff, B.mem_sectionCosetOfRep_iff_concat v]
    constructor
    · rintro ⟨w, cL, hcL, cR, hcR, hcw⟩
      refine ⟨w,
        cL + sectionRestrictLinear (x := x) (hzy.trans hy) (priorDecisionWord hi K uPrev),
        mem_translatedSectionCoset_iff.mpr (by simpa using hcL),
        cR + sectionRestrictLinear (x := z) hy (priorDecisionWord hi K uPrev),
        mem_translatedSectionCoset_iff.mpr (by simpa using hcR), ?_⟩
      rw [concatSectionWords_add, ← hwFull, ← hcw]
      abel
    · rintro ⟨w, cL, hcL, cR, hcR, rfl⟩
      refine ⟨w,
        cL - sectionRestrictLinear (x := x) (hzy.trans hy) (priorDecisionWord hi K uPrev),
        mem_translatedSectionCoset_iff.mp hcL,
        cR - sectionRestrictLinear (x := z) hy (priorDecisionWord hi K uPrev),
        mem_translatedSectionCoset_iff.mp hcR, ?_⟩
      rw [concatSectionWords_sub, ← hwFull]
  apply le_antisymm
  · rw [extendedCBTEntryQ_def, cosetMaxCorrelation_le_iff]
    intro c hc
    rcases (hmem c).mp hc with ⟨w, cL, hcL, cR, hcR, rfl⟩
    rw [sectionCorrelation_concatSectionWords hxz hzy hy cL cR s]
    have hL_le : sectionCorrelation (hzy.trans hy) cL s ≤
        extendedCBTEntryQ hi (hzy.trans hy) K uPrev (B.leftCosetIdx w v ᵥ* B.BL.G') s := by
      rw [extendedCBTEntryQ_def]
      exact sectionCorrelation_le_cosetMaxCorrelation (hzy.trans hy) _ _ s hcL
    have hR_le : sectionCorrelation hy cR s ≤
        extendedCBTEntryQ hi hy K uPrev (B.rightCosetIdx w v ᵥ* B.BR.G') s := by
      rw [extendedCBTEntryQ_def]
      exact sectionCorrelation_le_cosetMaxCorrelation hy _ _ s hcR
    exact (add_le_add hL_le hR_le).trans
      (le_univMax (fun w' : Fin k'' → ZMod 2 ↦
        extendedCBTEntryQ hi (hzy.trans hy) K uPrev (B.leftCosetIdx w' v ᵥ* B.BL.G') s +
          extendedCBTEntryQ hi hy K uPrev (B.rightCosetIdx w' v ᵥ* B.BR.G') s) w)
  · rw [univMax_le_iff]
    intro w
    obtain ⟨cL, hcL, hL_eq⟩ := exists_mem_eq_cosetMaxCorrelation (hzy.trans hy)
      (translatedSectionCoset hi (hzy.trans hy) K uPrev
        (sectionCosetOfRep (extendedKernelCode K i hi) (by omega)
          (B.leftCosetIdx w v ᵥ* B.BL.G')))
      (translatedSectionCoset_nonempty _ _ _ _ (sectionCosetOfRep_nonempty _ _ _)) s
    obtain ⟨cR, hcR, hR_eq⟩ := exists_mem_eq_cosetMaxCorrelation hy
      (translatedSectionCoset hi hy K uPrev
        (sectionCosetOfRep (extendedKernelCode K i hi) (by omega)
          (B.rightCosetIdx w v ᵥ* B.BR.G')))
      (translatedSectionCoset_nonempty _ _ _ _ (sectionCosetOfRep_nonempty _ _ _)) s
    rw [extendedCBTEntryQ_def, extendedCBTEntryQ_def, ← hL_eq, ← hR_eq,
      ← sectionCorrelation_concatSectionWords hxz hzy hy cL cR s, extendedCBTEntryQ_def]
    exact sectionCorrelation_le_cosetMaxCorrelation hy _ _ s
      ((hmem _).mpr ⟨w, cL, hcL, cR, hcR, rfl⟩)

/-- **General Equations (10) & (11) (`\label{mCBTOffset}`, Section III-B.2)**:
For any `SplitSectionBasis` $B$ of $\overline{\mathcal{C}}^{(i)}$ on $[x, y) \subseteq [0, l)$
and arbitrary subsets $S_L, S_R \subseteq \{0, \dots, i-1\}$ of prior rows solving Equation (10) on
$[x, z)$ and $[z, y)$ (with fallback $h_{j,x,z} = 0$ for $j \notin S_L$ and $h_{j,z,y} = 0$ for
$j \notin S_R$), the translated CBT entry at phase $i$ merges the residual translated child CBT
entries shifted by $(h_{x,z}, h_{z,y})$. -/
theorem extendedCBTEntryQ_eq_max_with_priorDecisionOffset_general
    {l i x z y kSL kSR kCL kCR k'' k' : ℕ}
    (hi : i ≤ l) (hxz : x ≤ z) (hzy : z ≤ y) (hy : y ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (B : SplitSectionBasis (extendedKernelCode K i hi) hxz hzy (by omega)
      kSL kSR kCL kCR k'' k')
    (SL SR : Finset (Fin i))
    (fL : Fin i → Fin kSL → ZMod 2) (hL : Fin i → Fin kCL → ZMod 2)
    (hdecompL : ∀ j ∈ SL,
      (fL j ᵥ* B.BL.Gs) + (hL j ᵥ* B.BL.G') =
        sectionRestrictLinear (x := x) (hzy.trans hy) (fun c ↦ K ⟨j.val, by omega⟩ c))
    (hzeroL : ∀ j ∉ SL, hL j = 0)
    (fR : Fin i → Fin kSR → ZMod 2) (hR : Fin i → Fin kCR → ZMod 2)
    (hdecompR : ∀ j ∈ SR,
      (fR j ᵥ* B.BR.Gs) + (hR j ᵥ* B.BR.G') =
        sectionRestrictLinear (x := z) hy (fun c ↦ K ⟨j.val, by omega⟩ c))
    (hzeroR : ∀ j ∉ SR, hR j = 0)
    (uPrev : Fin i → ZMod 2) (s : Fin l → ℝ) (v : Fin k' → ZMod 2) :
    extendedCBTEntryQ hi hy K uPrev (v ᵥ* B.G') s =
      univMax fun w : Fin k'' → ZMod 2 ↦
        extendedCBTEntryQ hi (hzy.trans hy) K (residualPriorDecisions SL uPrev)
          ((B.leftCosetIdx w v + priorDecisionOffset uPrev hL) ᵥ* B.BL.G') s +
        extendedCBTEntryQ hi hy K (residualPriorDecisions SR uPrev)
          ((B.rightCosetIdx w v + priorDecisionOffset uPrev hR) ᵥ* B.BR.G') s := by
  rw [extendedCBTEntryQ_eq_max_add hi hxz hzy hy K B uPrev s v]
  refine univMax_congr fun w ↦ ?_
  rw [extendedCBTEntryQ_eq_shift_of_solvable_subset hi (hzy.trans hy) K B.BL SL fL hL
      hdecompL hzeroL uPrev s (B.leftCosetIdx w v),
    extendedCBTEntryQ_eq_shift_of_solvable_subset hi hy K B.BR SR fR hR
      hdecompR hzeroR uPrev s (B.rightCosetIdx w v)]

/-- **Equations (10) & (11) (`\label{mCBTOffset}`, Section III-B.2)**:
For a `SplitSectionBasis` $B$ of $\overline{\mathcal{C}}^{(i)}$ on $[x, y) \subseteq [0, l)$, if
every prior kernel row $j < i$ decomposes on $[x, z)$ and $[z, y)$ according to Equation (10) as
$f_{j,x,z} G_{x,z}^{(s)} + h_{j,x,z} G_{x,z}' = K_{j, x..z-1}$ and
$f_{j,z,y} G_{z,y}^{(s)} + h_{j,z,y} G_{z,y}' = K_{j, z..y-1}$,
then the shortened-code residuals $f_{j,x,z} G_{x,z}^{(s)}, f_{j,z,y} G_{z,y}^{(s)}$ are absorbed
into $s_{x,z}, s_{z,y}$ and the translated CBT entry `extendedCBTEntryQ` satisfies Equation (11):
$$T_{x,y}[v].q = \max_{w \in \mathbb{F}_2^{k''}}
  \left(T_{x,z}[a(w, v) + h_{x,z}].q + T_{z,y}[b(w, v) + h_{z,y}].q\right).$$ -/
theorem extendedCBTEntryQ_eq_max_with_priorDecisionOffset
    {l i x z y kSL kSR kCL kCR k'' k' : ℕ}
    (hi : i ≤ l) (hxz : x ≤ z) (hzy : z ≤ y) (hy : y ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (B : SplitSectionBasis (extendedKernelCode K i hi) hxz hzy (by omega)
      kSL kSR kCL kCR k'' k')
    (fL : Fin i → Fin kSL → ZMod 2) (hL : Fin i → Fin kCL → ZMod 2)
    (hdecompL : ∀ j : Fin i,
      (fL j ᵥ* B.BL.Gs) + (hL j ᵥ* B.BL.G') =
        sectionRestrictLinear (x := x) (hzy.trans hy) (fun c ↦ K ⟨j.val, by omega⟩ c))
    (fR : Fin i → Fin kSR → ZMod 2) (hR : Fin i → Fin kCR → ZMod 2)
    (hdecompR : ∀ j : Fin i,
      (fR j ᵥ* B.BR.Gs) + (hR j ᵥ* B.BR.G') =
        sectionRestrictLinear (x := z) hy (fun c ↦ K ⟨j.val, by omega⟩ c))
    (uPrev : Fin i → ZMod 2)
    (s : Fin l → ℝ) (v : Fin k' → ZMod 2) :
    let sExt : Fin (l + 1) → ℝ := Fin.lastCases 0 s
    extendedCBTEntryQ hi hy K uPrev (v ᵥ* B.G') s =
      univMax fun w : Fin k'' → ZMod 2 ↦
        B.BL.cbtQ sExt (B.leftCosetIdx w v + priorDecisionOffset uPrev hL) +
          B.BR.cbtQ sExt (B.rightCosetIdx w v + priorDecisionOffset uPrev hR) := by
  intro sExt
  rw [extendedCBTEntryQ_eq_max_with_priorDecisionOffset_general hi hxz hzy hy K B
    Finset.univ Finset.univ fL hL (fun j _ ↦ hdecompL j)
    (fun j hj ↦ absurd (Finset.mem_univ j) hj)
    fR hR (fun j _ ↦ hdecompR j)
    (fun j hj ↦ absurd (Finset.mem_univ j) hj) uPrev s v]
  refine univMax_congr fun w ↦ ?_
  simp only [residualPriorDecisions_univ]
  rw [extendedCBTEntryQ_zero_eq_cbtQ hi (hzy.trans hy) K B.BL s _,
    extendedCBTEntryQ_zero_eq_cbtQ hi hy K B.BR s _]

/-- The canonical set of prior kernel rows $j < i$ whose restriction to section $[x, y)$ lies in
$p_{x,y}(\overline{\mathcal{C}}^{(i)})$, i.e., admits a solution $(f_{j,x,y}, h_{j,x,y})$ to
Equation (10). -/
def canonicalSectionSolvableSet {l i : ℕ} (hi : i ≤ l) (x y : ℕ) (hy : y ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) : Finset (Fin i) :=
  @Finset.filter (Fin i)
    (fun j ↦ sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c) ∈
      puncturedSectionCode (extendedKernelCode K i hi) x y (by omega))
    (Classical.decPred _) Finset.univ

/-- Unfolding lemma for `canonicalSectionSolvableSet`. -/
theorem canonicalSectionSolvableSet_def {l i : ℕ} (hi : i ≤ l) (x y : ℕ) (hy : y ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) :
    canonicalSectionSolvableSet hi x y hy K =
      @Finset.filter (Fin i)
        (fun j ↦ sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c) ∈
          puncturedSectionCode (extendedKernelCode K i hi) x y (by omega))
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `canonicalSectionSolvableSet`. -/
@[simp]
theorem mem_canonicalSectionSolvableSet_iff {l i x y : ℕ} {hi : i ≤ l} {hy : y ≤ l}
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} {j : Fin i} :
    j ∈ canonicalSectionSolvableSet hi x y hy K ↔
      sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c) ∈
        puncturedSectionCode (extendedKernelCode K i hi) x y (by omega) := by
  rw [canonicalSectionSolvableSet, @Finset.mem_filter]
  simp

/-- The canonical per-row offset vector $h_{j,x,y}$ solving Equation (10) via
`(B.Gp_gen.encodingEquiv B.rows_linIndep).symm` when row $j$ lies in
`canonicalSectionSolvableSet`, and taking the paper's explicit fallback $h_{j,x,y} = 0$ when
Equation (10) has no solution. -/
def canonicalSectionOffset {l i x y kS k' : ℕ}
    {hi : i ≤ l} (hy : y ≤ l) {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    (B : SectionBasis (extendedKernelCode K i hi) x y (by omega) kS k')
    (j : Fin i) : Fin k' → ZMod 2 :=
  if hj : j ∈ canonicalSectionSolvableSet hi x y hy K then
    fun c ↦ (B.Gp_gen.encodingEquiv B.rows_linIndep).symm
      ⟨sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c),
        mem_canonicalSectionSolvableSet_iff.mp hj⟩ (Sum.inr c)
  else 0

/-- Unfolding lemma for `canonicalSectionOffset`. -/
theorem canonicalSectionOffset_def {l i x y kS k' : ℕ}
    {hi : i ≤ l} (hy : y ≤ l) {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    (B : SectionBasis (extendedKernelCode K i hi) x y (by omega) kS k')
    (j : Fin i) :
    canonicalSectionOffset hy B j =
      if hj : j ∈ canonicalSectionSolvableSet hi x y hy K then
        fun c ↦ (B.Gp_gen.encodingEquiv B.rows_linIndep).symm
          ⟨sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c),
            mem_canonicalSectionSolvableSet_iff.mp hj⟩ (Sum.inr c)
      else 0 := by rfl

/-- Fallback value $h_{j,x,y} = 0$ (`rkp.tex:330`) whenever row $j$ has no solution to
Equation (10) on $[x, y)$. -/
theorem canonicalSectionOffset_eq_zero_of_not_mem {l i x y kS k' : ℕ}
    {hi : i ≤ l} {hy : y ≤ l} {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    (B : SectionBasis (extendedKernelCode K i hi) x y (by omega) kS k')
    {j : Fin i} (hj : j ∉ canonicalSectionSolvableSet hi x y hy K) :
    canonicalSectionOffset hy B j = 0 := by
  simp [canonicalSectionOffset, hj]

private def canonicalSectionShort {l i x y kS k' : ℕ}
    {hi : i ≤ l} (hy : y ≤ l) {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    (B : SectionBasis (extendedKernelCode K i hi) x y (by omega) kS k')
    (j : Fin i) : Fin kS → ZMod 2 :=
  if hj : j ∈ canonicalSectionSolvableSet hi x y hy K then
    fun c ↦ (B.Gp_gen.encodingEquiv B.rows_linIndep).symm
      ⟨sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c),
        mem_canonicalSectionSolvableSet_iff.mp hj⟩ (Sum.inl c)
  else 0

private lemma canonicalSection_decomp_of_mem {l i x y kS k' : ℕ}
    {hi : i ≤ l} (hy : y ≤ l) {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    (B : SectionBasis (extendedKernelCode K i hi) x y (by omega) kS k')
    {j : Fin i} (hj : j ∈ canonicalSectionSolvableSet hi x y hy K) :
    (canonicalSectionShort hy B j ᵥ* B.Gs) + (canonicalSectionOffset hy B j ᵥ* B.G') =
      sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c) := by
  let coeff := (B.Gp_gen.encodingEquiv B.rows_linIndep).symm
    ⟨sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c),
      mem_canonicalSectionSolvableSet_iff.mp hj⟩
  have helim : Sum.elim (canonicalSectionShort hy B j) (canonicalSectionOffset hy B j) =
      coeff := by
    ext x
    cases x with
    | inl c => simp [canonicalSectionShort, hj, coeff]
    | inr c => simp [canonicalSectionOffset, hj, coeff]
  rw [← B.vecMul_fromRows_eq, helim]
  exact B.Gp_gen.vecMul_encodingEquiv_symm_apply B.rows_linIndep
    ⟨sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c),
      mem_canonicalSectionSolvableSet_iff.mp hj⟩

/-- **Canonical Equations (10) & (11) (`\label{mCBTOffset}`, Section III-B.2)**:
With zero external solvability hypotheses on any `SplitSectionBasis` $B$ of
$\overline{\mathcal{C}}^{(i)}$, decomposing solvable rows in `canonicalSectionSolvableSet` via
`canonicalSectionOffset` (and setting unsolvable offsets to $0$) yields exact recursive CBT
merging with residual prior decisions on $[x, z)$ and $[z, y)$. -/
theorem extendedCBTEntryQ_eq_max_with_canonicalPriorOffset
    {l i x z y kSL kSR kCL kCR k'' k' : ℕ}
    (hi : i ≤ l) (hxz : x ≤ z) (hzy : z ≤ y) (hy : y ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (B : SplitSectionBasis (extendedKernelCode K i hi) hxz hzy (by omega)
      kSL kSR kCL kCR k'' k')
    (uPrev : Fin i → ZMod 2) (s : Fin l → ℝ) (v : Fin k' → ZMod 2) :
    let SL := canonicalSectionSolvableSet hi x z (hzy.trans hy) K
    let SR := canonicalSectionSolvableSet hi z y hy K
    extendedCBTEntryQ hi hy K uPrev (v ᵥ* B.G') s =
      univMax fun w : Fin k'' → ZMod 2 ↦
        extendedCBTEntryQ hi (hzy.trans hy) K (residualPriorDecisions SL uPrev)
          ((B.leftCosetIdx w v +
            priorDecisionOffset uPrev (canonicalSectionOffset (hzy.trans hy) B.BL)) ᵥ*
              B.BL.G') s +
        extendedCBTEntryQ hi hy K (residualPriorDecisions SR uPrev)
          ((B.rightCosetIdx w v +
            priorDecisionOffset uPrev (canonicalSectionOffset hy B.BR)) ᵥ* B.BR.G') s := by
  exact extendedCBTEntryQ_eq_max_with_priorDecisionOffset_general hi hxz hzy hy K B
    (canonicalSectionSolvableSet hi x z (hzy.trans hy) K)
    (canonicalSectionSolvableSet hi z y hy K)
    (canonicalSectionShort (hzy.trans hy) B.BL)
    (canonicalSectionOffset (hzy.trans hy) B.BL)
    (fun j hj ↦ canonicalSection_decomp_of_mem (hzy.trans hy) B.BL hj)
    (fun j hj ↦ canonicalSectionOffset_eq_zero_of_not_mem B.BL hj)
    (canonicalSectionShort hy B.BR)
    (canonicalSectionOffset hy B.BR)
    (fun j hj ↦ canonicalSection_decomp_of_mem hy B.BR hj)
    (fun j hj ↦ canonicalSectionOffset_eq_zero_of_not_mem B.BR hj)
    uPrev s v

/-- Maximization forest subtree root value parameterized by arbitrary child CBT tables `TL` and
`TR` on $[x, z)$ and $[z, y)$ (allowing translated/residual prior-decision child tables in
Equation (12)). -/
def maxForestSubtreeQWithTables {n x z y kSL kSR kCL kCR k'' k' k_lo k_hi : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (B : SplitSectionBasis C hxz hzy hy kSL kSR kCL kCR k'' k')
    (hk : k_lo + k_hi = k'')
    (TL : (Fin kCL → ZMod 2) → ℝ) (TR : (Fin kCR → ZMod 2) → ℝ)
    (wHi : Fin k_hi → ZMod 2) (v : Fin k' → ZMod 2) : ℝ :=
  univMax fun wLo : Fin k_lo → ZMod 2 ↦
    let w := joinForestIndex hk wLo wHi
    TL (B.leftCosetIdx w v) + TR (B.rightCosetIdx w v)

/-- Unfolding lemma for `maxForestSubtreeQWithTables`. -/
theorem maxForestSubtreeQWithTables_def {n x z y kSL kSR kCL kCR k'' k' k_lo k_hi : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (B : SplitSectionBasis C hxz hzy hy kSL kSR kCL kCR k'' k')
    (hk : k_lo + k_hi = k'')
    (TL : (Fin kCL → ZMod 2) → ℝ) (TR : (Fin kCR → ZMod 2) → ℝ)
    (wHi : Fin k_hi → ZMod 2) (v : Fin k' → ZMod 2) :
    maxForestSubtreeQWithTables B hk TL TR wHi v =
      univMax fun wLo : Fin k_lo → ZMod 2 ↦
        let w := joinForestIndex hk wLo wHi
        TL (B.leftCosetIdx w v) + TR (B.rightCosetIdx w v) := by rfl

/-- Specializing `maxForestSubtreeQWithTables` to the base child CBT tables `B.BL.cbtQ s` and
`B.BR.cbtQ s` recovers `maxForestSubtreeQ`. -/
theorem maxForestSubtreeQWithTables_eq_maxForestSubtreeQ
    {n x z y kSL kSR kCL kCR k'' k' k_lo k_hi : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (B : SplitSectionBasis C hxz hzy hy kSL kSR kCL kCR k'' k')
    (hk : k_lo + k_hi = k'')
    (s : Fin n → ℝ) (wHi : Fin k_hi → ZMod 2) (v : Fin k' → ZMod 2) :
    maxForestSubtreeQWithTables B hk (B.BL.cbtQ s) (B.BR.cbtQ s) wHi v =
      maxForestSubtreeQ B hk s wHi v := by
  rw [maxForestSubtreeQWithTables_def, maxForestSubtreeQ_def]

/-- **Equation (12) (Forest Subtree Offset Indexing, algebraic form)**: For a section where the CBT
at phase $i > i_0$ is obtained from the maximization forest constructed at phase $i_0$ via
transition matrix $M_{i,x,y}$ and offset vectors $\omega_{j,x,y}$ satisfying
$\omega_{j,x,y} \begin{pmatrix} G_{i_0,x,y}'' \\ G_{i_0,x,y}' \end{pmatrix} = K_{j, x..y-1}$,
the combined index $\begin{pmatrix} w & v \end{pmatrix} =
\begin{pmatrix} \overline{w} & \overline{v} \end{pmatrix} M_{i,x,y} +
\sum_{j=0}^{i-1} u_j \omega_{j,x,y}$ evaluates in the phase-$i_0$ generator basis to the phase-$i$
generator combination plus the prior-decision shift $\sum_{j=0}^{i-1} u_j K_{j, x..y-1}$. -/
theorem subforest_index_with_priorDecisionOffset
    {i m k₀'' k₀' k_i'' k_i' : ℕ}
    (G₀ : Matrix (Fin k₀'' ⊕ Fin k₀') (Fin m) (ZMod 2))
    (Gᵢ : Matrix (Fin k_i'' ⊕ Fin k_i') (Fin m) (ZMod 2))
    (M : Matrix (Fin k_i'' ⊕ Fin k_i') (Fin k₀'' ⊕ Fin k₀') (ZMod 2))
    (hM : M * G₀ = Gᵢ)
    (ω : Fin i → (Fin k₀'' ⊕ Fin k₀') → ZMod 2)
    (κ : Fin i → Fin m → ZMod 2)
    (hω : ∀ j : Fin i, ω j ᵥ* G₀ = κ j)
    (uPrev : Fin i → ZMod 2)
    (wBar : Fin k_i'' → ZMod 2) (vBar : Fin k_i' → ZMod 2) :
    ((Sum.elim wBar vBar ᵥ* M + priorDecisionOffset uPrev ω) ᵥ* G₀) =
      (Sum.elim wBar vBar ᵥ* Gᵢ) + ∑ j : Fin i, uPrev j • κ j := by
  rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, hM]
  congr 1
  ext c
  simp only [Matrix.vecMul, dotProduct, priorDecisionOffset_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun j ↦ ?_
  have hj := congr_fun (hω j) c
  simp only [Matrix.vecMul, dotProduct] at hj
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, hj]

/-- **General Equation (12) with partial solvability (`rkp.tex:337-353`)**:
Under Lemma 2's hypotheses at phases $i_0 \le i \le l$, let $S_0 \subseteq \{0, \dots, i-1\}$
contain all rows $j \ge i_0$ (which always lie in $p_{x,y}(\overline{\mathcal{C}}^{(i_0)})$)
and any subset of rows $j < i_0$ solvable in the phase-$i_0$ basis $G_{i_0,x,y}^{(p)}$, with
$\omega_j = 0$ for unsolvable rows $j \notin S_0$. Then the translated phase-$i$ CBT entry equals
`maxForestSubtreeQWithTables` evaluated on the phase-$i_0$ child CBT tables translated by the
residual prior decisions `residualPriorPrefix h0i S₀ uPrev`. -/
theorem extendedCBTEntryQ_eq_maxForestSubtreeQ_with_partialPriorOffset
    {l i₀ i x z y kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀' kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' k_rem kᵢ' : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (h0i : i₀ ≤ i) (hi : i ≤ l)
    (hxz : x ≤ z) (hzy : z ≤ y) (hy : y ≤ l)
    (hL : shortenedSectionCode (extendedKernelCode K i hi) x z (by omega) =
      shortenedSectionCode (extendedKernelCode K i₀ (by omega)) x z (by omega))
    (hR : shortenedSectionCode (extendedKernelCode K i hi) z y (by omega) =
      shortenedSectionCode (extendedKernelCode K i₀ (by omega)) z y (by omega))
    (B₀ : SplitSectionBasis (extendedKernelCode K i₀ (by omega)) hxz hzy (by omega)
      kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀')
    (Bᵢ : SplitSectionBasis (extendedKernelCode K i hi) hxz hzy (by omega)
      kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ')
    (hk : kᵢ'' + k_rem = k₀'')
    (hG''_nested : ∀ r : Fin kᵢ'', Bᵢ.G''.row r = B₀.G''.row ⟨r.val, by omega⟩)
    (S₀ : Finset (Fin i))
    (hge : ∀ j : Fin i, i₀ ≤ j.val → j ∈ S₀)
    (fL : Fin i → Fin kSL₀ → ZMod 2) (fR : Fin i → Fin kSR₀ → ZMod 2)
    (ω : Fin i → (Fin k₀'' ⊕ Fin k₀') → ZMod 2)
    (hω : ∀ j ∈ S₀,
      concatSectionWords hxz hzy (fL j ᵥ* B₀.BL.Gs) (fR j ᵥ* B₀.BR.Gs) +
        (ω j ᵥ* Matrix.fromRows B₀.G'' B₀.G') =
      sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c))
    (hzero : ∀ j ∉ S₀, ω j = 0)
    (uPrev : Fin i → ZMod 2)
    (s : Fin l → ℝ) (vBar : Fin kᵢ' → ZMod 2) :
    let hp := puncturedSectionCode_extendedKernelCode_antitone K h0i hi hy
    let uRes₀ := residualPriorPrefix h0i S₀ uPrev
    let TL : (Fin kCL₀ → ZMod 2) → ℝ := fun a ↦
      extendedCBTEntryQ (by omega : i₀ ≤ l) (hzy.trans hy) K uRes₀ (a ᵥ* B₀.BL.G') s
    let TR : (Fin kCR₀ → ZMod 2) → ℝ := fun b ↦
      extendedCBTEntryQ (by omega : i₀ ≤ l) hy K uRes₀ (b ᵥ* B₀.BR.G') s
    let ωSum := priorDecisionOffset uPrev ω
    extendedCBTEntryQ hi hy K uPrev (vBar ᵥ* Bᵢ.G') s =
      maxForestSubtreeQWithTables B₀ hk TL TR
        (subforestWHi hp B₀ Bᵢ hk vBar + dropForestIndex hk (ωSum ∘ Sum.inl))
        (subforestTreeIdx hp B₀ Bᵢ vBar + (ωSum ∘ Sum.inr)) := by
  intro hp uRes₀ TL TR ωSum
  have hwPrior : sectionRestrictLinear (x := x) hy (priorDecisionWord hi K uPrev) =
      sectionRestrictLinear (x := x) hy
        (priorDecisionWord (by omega : i₀ ≤ l) K uRes₀) +
      concatSectionWords hxz hzy
        ((∑ j ∈ S₀, uPrev j • fL j) ᵥ* B₀.BL.Gs)
        ((∑ j ∈ S₀, uPrev j • fR j) ᵥ* B₀.BR.Gs) +
      (ωSum ᵥ* Matrix.fromRows B₀.G'' B₀.G') := by
    rw [priorDecisionWord_eq_prefix_add_sum_subset h0i hi K S₀ hge uPrev, map_add, map_sum,
      add_assoc]
    congr 1
    ext c
    have hωSum : ωSum = ∑ j ∈ S₀, uPrev j • ω j :=
      priorDecisionOffset_eq_sum_subset S₀ uPrev ω hzero
    have hsum :
        (concatSectionWords hxz hzy
          ((∑ j ∈ S₀, uPrev j • fL j) ᵥ* B₀.BL.Gs)
          ((∑ j ∈ S₀, uPrev j • fR j) ᵥ* B₀.BR.Gs) +
          (ωSum ᵥ* Matrix.fromRows B₀.G'' B₀.G')) c =
        ∑ j ∈ S₀, uPrev j *
          (concatSectionWords hxz hzy (fL j ᵥ* B₀.BL.Gs) (fR j ᵥ* B₀.BR.Gs) +
            (ω j ᵥ* Matrix.fromRows B₀.G'' B₀.G')) c := by
      rw [hωSum]
      by_cases hlt : c.val < z - x
      · simp only [Pi.add_apply, concatSectionWords_apply_lt hxz hzy _ _ c hlt,
          Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> rw [Finset.sum_comm] <;> simp_rw [mul_assoc]
      · simp only [Pi.add_apply, concatSectionWords_apply_ge hxz hzy _ _ c hlt,
          Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> rw [Finset.sum_comm] <;> simp_rw [mul_assoc]
    rw [Finset.sum_apply, hsum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, hω j hj]
  let wShift : Fin kᵢ'' → ZMod 2 :=
    subforestWLoShift hp B₀ Bᵢ hk vBar + takeForestIndex hk (ωSum ∘ Sum.inl)
  let wHiEff : Fin k_rem → ZMod 2 :=
    subforestWHi hp B₀ Bᵢ hk vBar + dropForestIndex hk (ωSum ∘ Sum.inl)
  let vEff : Fin k₀' → ZMod 2 :=
    subforestTreeIdx hp B₀ Bᵢ vBar + (ωSum ∘ Sum.inr)
  have hmem : ∀ c : Fin (y - x) → ZMod 2,
      c ∈ translatedSectionCoset hi hy K uPrev
          (sectionCosetOfRep (extendedKernelCode K i hi) (by omega) (vBar ᵥ* Bᵢ.G')) ↔
        ∃ wBar : Fin kᵢ'' → ZMod 2,
          let w := joinForestIndex hk (wBar + wShift) wHiEff
          ∃ cL ∈ translatedSectionCoset (by omega : i₀ ≤ l) (hzy.trans hy) K uRes₀
            (sectionCosetOfRep (extendedKernelCode K i₀ (by omega)) (by omega)
              (B₀.leftCosetIdx w vEff ᵥ* B₀.BL.G')),
          ∃ cR ∈ translatedSectionCoset (by omega : i₀ ≤ l) hy K uRes₀
            (sectionCosetOfRep (extendedKernelCode K i₀ (by omega)) (by omega)
              (B₀.rightCosetIdx w vEff ᵥ* B₀.BR.G')),
            c = concatSectionWords hxz hzy cL cR := by
    intro c
    rw [mem_translatedSectionCoset_iff, Bᵢ.mem_sectionCosetOfRep_iff_concat vBar]
    have hpair : ∀ wBar : Fin kᵢ'' → ZMod 2,
        let w := joinForestIndex hk (wBar + wShift) wHiEff
        (∀ cL : Fin (z - x) → ZMod 2,
          cL ∈ sectionCosetOfRep (extendedKernelCode K i hi) (by omega)
            (Bᵢ.leftCosetIdx wBar vBar ᵥ* Bᵢ.BL.G') ↔
          cL + sectionRestrictLinear (x := x) (hzy.trans hy) (priorDecisionWord hi K uPrev) ∈
            translatedSectionCoset (by omega : i₀ ≤ l) (hzy.trans hy) K uRes₀
              (sectionCosetOfRep (extendedKernelCode K i₀ (by omega)) (by omega)
                (B₀.leftCosetIdx w vEff ᵥ* B₀.BL.G'))) ∧
        (∀ cR : Fin (y - z) → ZMod 2,
          cR ∈ sectionCosetOfRep (extendedKernelCode K i hi) (by omega)
            (Bᵢ.rightCosetIdx wBar vBar ᵥ* Bᵢ.BR.G') ↔
          cR + sectionRestrictLinear (x := z) hy (priorDecisionWord hi K uPrev) ∈
            translatedSectionCoset (by omega : i₀ ≤ l) hy K uRes₀
              (sectionCosetOfRep (extendedKernelCode K i₀ (by omega)) (by omega)
                (B₀.rightCosetIdx w vEff ᵥ* B₀.BR.G'))) := by
      intro wBar
      dsimp only
      let w := joinForestIndex hk (wBar + wShift) wHiEff
      have hsplit := subforestM_vecMul_split hp B₀ Bᵢ hk hG''_nested wBar vBar
      have hM : (Sum.elim wBar vBar ᵥ* subforestM hp B₀ Bᵢ) + ωSum = Sum.elim w vEff := by
        ext r
        cases r with
        | inl j =>
          have h1 := congr_fun hsplit.1 j
          simp only [Pi.add_apply, Function.comp_apply] at h1 ⊢
          rw [h1]
          by_cases hlt : j.val < kᵢ''
          · simp only [Sum.elim_inl, w, wShift, joinForestIndex_apply_lt hk _ _ j hlt,
              Pi.add_apply, takeForestIndex_apply, Function.comp_apply, Fin.eta]
            abel
          · have heq : kᵢ'' + (j.val - kᵢ'') = j.val := by omega
            simp only [Sum.elim_inl, w, wHiEff, joinForestIndex_apply_ge hk _ _ j hlt,
              Pi.add_apply, dropForestIndex_apply, Function.comp_apply, heq, Fin.eta]
        | inr j =>
          have h2 := congr_fun hsplit.2 j
          simp only [Pi.add_apply, Function.comp_apply] at h2 ⊢
          rw [h2]
          rfl
      have hdec := subforestM_decomp hp B₀ Bᵢ wBar vBar
      have hsum_full :
          concatSectionWords hxz hzy
            (((Sum.elim wBar vBar ᵥ* subforestShortL hp B₀ Bᵢ) +
              ∑ j ∈ S₀, uPrev j • fL j) ᵥ* B₀.BL.Gs)
            (((Sum.elim wBar vBar ᵥ* subforestShortR hp B₀ Bᵢ) +
              ∑ j ∈ S₀, uPrev j • fR j) ᵥ* B₀.BR.Gs) +
          ((w ᵥ* B₀.G'') + (vEff ᵥ* B₀.G')) +
          sectionRestrictLinear (x := x) hy (priorDecisionWord (by omega : i₀ ≤ l) K uRes₀) =
          (wBar ᵥ* Bᵢ.G'') + (vBar ᵥ* Bᵢ.G') +
            sectionRestrictLinear (x := x) hy (priorDecisionWord hi K uPrev) := by
        have hM_eq : (Sum.elim w vEff) ᵥ* Matrix.fromRows B₀.G'' B₀.G' =
            (w ᵥ* B₀.G'') + (vEff ᵥ* B₀.G') := by
          ext j; simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
        rw [← hM_eq, ← hM, Matrix.add_vecMul, Matrix.add_vecMul, Matrix.add_vecMul,
          concatSectionWords_add, hwPrior, ← hdec]
        abel
      constructor
      · intro cL
        rw [mem_translatedSectionCoset_iff, mem_sectionCosetOfRep_iff,
          mem_sectionCosetOfRep_iff, hL]
        have hproj := congrArg (leftSectionProj hzy) hsum_full
        have hresL : ∀ {i₁ : ℕ} (hi₁ : i₁ ≤ l) (u : Fin i₁ → ZMod 2),
            leftSectionProj hzy (sectionRestrictLinear (x := x) hy (priorDecisionWord hi₁ K u)) =
              sectionRestrictLinear (x := x) (hzy.trans hy) (priorDecisionWord hi₁ K u) :=
          fun _ _ ↦ by ext j; simp [leftSectionProj_apply, sectionRestrictLinear_apply]
        simp only [leftSectionProj_add, leftSectionProj_concatSectionWords,
          SplitSectionBasis.G''_def, SplitSectionBasis.G'_def,
          leftSectionProj_vecMul_concatCols, hresL] at hproj
        let wᵢL := sectionRestrictLinear (x := x) (hzy.trans hy) (priorDecisionWord hi K uPrev)
        let w₀L := sectionRestrictLinear (x := x) (hzy.trans hy)
          (priorDecisionWord (by omega : i₀ ≤ l) K uRes₀)
        have h1 : (wBar ᵥ* Bᵢ.G00) + (vBar ᵥ* Bᵢ.G10) =
            ((Sum.elim wBar vBar ᵥ* Bᵢ.Ahat) ᵥ* Bᵢ.BL.Gs) +
              (Bᵢ.leftCosetIdx wBar vBar ᵥ* Bᵢ.BL.G') := by
          rw [Bᵢ.leftCosetIdx_def]; exact (Bᵢ.left_transition_eq wBar vBar).symm
        have h2 : (w ᵥ* B₀.G00) + (vEff ᵥ* B₀.G10) =
            ((Sum.elim w vEff ᵥ* B₀.Ahat) ᵥ* B₀.BL.Gs) +
              (B₀.leftCosetIdx w vEff ᵥ* B₀.BL.G') := by
          rw [B₀.leftCosetIdx_def]; exact (B₀.left_transition_eq w vEff).symm
        rw [h1, h2] at hproj
        have hmemL₀ : ∀ u : Fin kSL₀ → ZMod 2,
            u ᵥ* B₀.BL.Gs ∈ shortenedSectionCode (extendedKernelCode K i₀ (by omega))
              x z (by omega) := fun u ↦ by
          rw [← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp B₀.BL.Gs_gen]
          exact Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩
        have hmemLᵢ : ∀ u : Fin kSLᵢ → ZMod 2,
            u ᵥ* Bᵢ.BL.Gs ∈ shortenedSectionCode (extendedKernelCode K i₀ (by omega))
              x z (by omega) := fun u ↦ by
          rw [← hL, ← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp Bᵢ.BL.Gs_gen]
          exact Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩
        have hdiff : ((Bᵢ.leftCosetIdx wBar vBar ᵥ* Bᵢ.BL.G') + wᵢL) -
            ((B₀.leftCosetIdx w vEff ᵥ* B₀.BL.G') + w₀L) ∈
            shortenedSectionCode (extendedKernelCode K i₀ (by omega)) x z (by omega) := by
          have hEq : ((Bᵢ.leftCosetIdx wBar vBar ᵥ* Bᵢ.BL.G') + wᵢL) -
              ((B₀.leftCosetIdx w vEff ᵥ* B₀.BL.G') + w₀L) =
              (((Sum.elim wBar vBar ᵥ* subforestShortL hp B₀ Bᵢ) +
                ∑ j ∈ S₀, uPrev j • fL j) ᵥ* B₀.BL.Gs) +
                ((Sum.elim w vEff ᵥ* B₀.Ahat) ᵥ* B₀.BL.Gs) -
                ((Sum.elim wBar vBar ᵥ* Bᵢ.Ahat) ᵥ* Bᵢ.BL.Gs) := by
            calc ((Bᵢ.leftCosetIdx wBar vBar ᵥ* Bᵢ.BL.G') + wᵢL) -
                  ((B₀.leftCosetIdx w vEff ᵥ* B₀.BL.G') + w₀L)
                = (((Sum.elim wBar vBar ᵥ* Bᵢ.Ahat) ᵥ* Bᵢ.BL.Gs) +
                    (Bᵢ.leftCosetIdx wBar vBar ᵥ* Bᵢ.BL.G') + wᵢL) -
                  (((Sum.elim w vEff ᵥ* B₀.Ahat) ᵥ* B₀.BL.Gs) +
                    (B₀.leftCosetIdx w vEff ᵥ* B₀.BL.G') + w₀L) +
                  ((Sum.elim w vEff ᵥ* B₀.Ahat) ᵥ* B₀.BL.Gs) -
                  ((Sum.elim wBar vBar ᵥ* Bᵢ.Ahat) ᵥ* Bᵢ.BL.Gs) := by abel
              _ = _ := by rw [← hproj]; abel
          rw [hEq]
          exact Submodule.sub_mem _ (Submodule.add_mem _ (hmemL₀ _) (hmemL₀ _)) (hmemLᵢ _)
        exact ⟨fun hc ↦ by convert Submodule.add_mem _ hc hdiff using 1; abel,
          fun hc ↦ by convert Submodule.sub_mem _ hc hdiff using 1; abel⟩
      · intro cR
        rw [mem_translatedSectionCoset_iff, mem_sectionCosetOfRep_iff,
          mem_sectionCosetOfRep_iff, hR]
        have hproj := congrArg (rightSectionProj hxz) hsum_full
        have hresR : ∀ {i₁ : ℕ} (hi₁ : i₁ ≤ l) (u : Fin i₁ → ZMod 2),
            rightSectionProj hxz (sectionRestrictLinear (x := x) hy (priorDecisionWord hi₁ K u)) =
              sectionRestrictLinear (x := z) hy (priorDecisionWord hi₁ K u) := fun _ _ ↦ by
          ext j; have hidx : x + ((z - x) + j.val) = z + j.val := by omega
          simp only [rightSectionProj_apply, sectionRestrictLinear_apply]; congr 1; ext; exact hidx
        simp only [rightSectionProj_add, rightSectionProj_concatSectionWords,
          SplitSectionBasis.G''_def, SplitSectionBasis.G'_def,
          rightSectionProj_vecMul_concatCols, hresR] at hproj
        let wᵢR := sectionRestrictLinear (x := z) hy (priorDecisionWord hi K uPrev)
        let w₀R := sectionRestrictLinear (x := z) hy
          (priorDecisionWord (by omega : i₀ ≤ l) K uRes₀)
        have h1 : (wBar ᵥ* Bᵢ.G01) + (vBar ᵥ* Bᵢ.G11) =
            ((Sum.elim wBar vBar ᵥ* Bᵢ.Btilde) ᵥ* Bᵢ.BR.Gs) +
              (Bᵢ.rightCosetIdx wBar vBar ᵥ* Bᵢ.BR.G') := by
          rw [Bᵢ.rightCosetIdx_def]; exact (Bᵢ.right_transition_eq wBar vBar).symm
        have h2 : (w ᵥ* B₀.G01) + (vEff ᵥ* B₀.G11) =
            ((Sum.elim w vEff ᵥ* B₀.Btilde) ᵥ* B₀.BR.Gs) +
              (B₀.rightCosetIdx w vEff ᵥ* B₀.BR.G') := by
          rw [B₀.rightCosetIdx_def]; exact (B₀.right_transition_eq w vEff).symm
        rw [h1, h2] at hproj
        have hmemR₀ : ∀ u : Fin kSR₀ → ZMod 2,
            u ᵥ* B₀.BR.Gs ∈ shortenedSectionCode (extendedKernelCode K i₀ (by omega))
              z y (by omega) := fun u ↦ by
          rw [← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp B₀.BR.Gs_gen]
          exact Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩
        have hmemRᵢ : ∀ u : Fin kSRᵢ → ZMod 2,
            u ᵥ* Bᵢ.BR.Gs ∈ shortenedSectionCode (extendedKernelCode K i₀ (by omega))
              z y (by omega) := fun u ↦ by
          rw [← hR, ← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp Bᵢ.BR.Gs_gen]
          exact Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩
        have hdiff : ((Bᵢ.rightCosetIdx wBar vBar ᵥ* Bᵢ.BR.G') + wᵢR) -
            ((B₀.rightCosetIdx w vEff ᵥ* B₀.BR.G') + w₀R) ∈
            shortenedSectionCode (extendedKernelCode K i₀ (by omega)) z y (by omega) := by
          have hEq : ((Bᵢ.rightCosetIdx wBar vBar ᵥ* Bᵢ.BR.G') + wᵢR) -
              ((B₀.rightCosetIdx w vEff ᵥ* B₀.BR.G') + w₀R) =
              (((Sum.elim wBar vBar ᵥ* subforestShortR hp B₀ Bᵢ) +
                ∑ j ∈ S₀, uPrev j • fR j) ᵥ* B₀.BR.Gs) +
                ((Sum.elim w vEff ᵥ* B₀.Btilde) ᵥ* B₀.BR.Gs) -
                ((Sum.elim wBar vBar ᵥ* Bᵢ.Btilde) ᵥ* Bᵢ.BR.Gs) := by
            calc ((Bᵢ.rightCosetIdx wBar vBar ᵥ* Bᵢ.BR.G') + wᵢR) -
                  ((B₀.rightCosetIdx w vEff ᵥ* B₀.BR.G') + w₀R)
                = (((Sum.elim wBar vBar ᵥ* Bᵢ.Btilde) ᵥ* Bᵢ.BR.Gs) +
                    (Bᵢ.rightCosetIdx wBar vBar ᵥ* Bᵢ.BR.G') + wᵢR) -
                  (((Sum.elim w vEff ᵥ* B₀.Btilde) ᵥ* B₀.BR.Gs) +
                    (B₀.rightCosetIdx w vEff ᵥ* B₀.BR.G') + w₀R) +
                  ((Sum.elim w vEff ᵥ* B₀.Btilde) ᵥ* B₀.BR.Gs) -
                  ((Sum.elim wBar vBar ᵥ* Bᵢ.Btilde) ᵥ* Bᵢ.BR.Gs) := by abel
              _ = _ := by rw [← hproj]; abel
          rw [hEq]
          exact Submodule.sub_mem _ (Submodule.add_mem _ (hmemR₀ _) (hmemR₀ _)) (hmemRᵢ _)
        exact ⟨fun hc ↦ by convert Submodule.add_mem _ hc hdiff using 1; abel,
          fun hc ↦ by convert Submodule.sub_mem _ hc hdiff using 1; abel⟩
    have hwFull := sectionRestrictLinear_concat_split hxz hzy hy (priorDecisionWord hi K uPrev)
    constructor
    · rintro ⟨wBar, cL, hcL, cR, hcR, hcw⟩
      refine ⟨wBar,
        cL + sectionRestrictLinear (x := x) (hzy.trans hy) (priorDecisionWord hi K uPrev),
        (hpair wBar).1 cL |>.mp hcL,
        cR + sectionRestrictLinear (x := z) hy (priorDecisionWord hi K uPrev),
        (hpair wBar).2 cR |>.mp hcR, ?_⟩
      rw [concatSectionWords_add, ← hwFull, ← hcw]; abel
    · rintro ⟨wBar, cL, hcL, cR, hcR, rfl⟩
      refine ⟨wBar,
        cL - sectionRestrictLinear (x := x) (hzy.trans hy) (priorDecisionWord hi K uPrev),
        ((hpair wBar).1 _).mpr (by simpa using hcL),
        cR - sectionRestrictLinear (x := z) hy (priorDecisionWord hi K uPrev),
        ((hpair wBar).2 _).mpr (by simpa using hcR), ?_⟩
      rw [concatSectionWords_sub, ← hwFull]
  rw [maxForestSubtreeQWithTables_def]
  let e : (Fin kᵢ'' → ZMod 2) ≃ (Fin kᵢ'' → ZMod 2) := Equiv.addRight wShift
  rw [← univMax_equiv e]
  apply le_antisymm
  · rw [extendedCBTEntryQ_def, cosetMaxCorrelation_le_iff]
    intro c hc
    rcases (hmem c).mp hc with ⟨wBar, cL, hcL, cR, hcR, rfl⟩
    rw [sectionCorrelation_concatSectionWords hxz hzy hy cL cR s]
    have hL_le : sectionCorrelation (hzy.trans hy) cL s ≤
        TL (B₀.leftCosetIdx (joinForestIndex hk (e wBar) wHiEff) vEff) := by
      dsimp only [TL]
      rw [extendedCBTEntryQ_def]
      exact sectionCorrelation_le_cosetMaxCorrelation (hzy.trans hy) _ _ s hcL
    have hR_le : sectionCorrelation hy cR s ≤
        TR (B₀.rightCosetIdx (joinForestIndex hk (e wBar) wHiEff) vEff) := by
      dsimp only [TR]
      rw [extendedCBTEntryQ_def]
      exact sectionCorrelation_le_cosetMaxCorrelation hy _ _ s hcR
    exact (add_le_add hL_le hR_le).trans
      (le_univMax (fun wBar' : Fin kᵢ'' → ZMod 2 ↦
        TL (B₀.leftCosetIdx (joinForestIndex hk (e wBar') wHiEff) vEff) +
          TR (B₀.rightCosetIdx (joinForestIndex hk (e wBar') wHiEff) vEff)) wBar)
  · rw [univMax_le_iff]
    intro wBar
    dsimp only [TL, TR]
    let w := joinForestIndex hk (e wBar) wHiEff
    obtain ⟨cL, hcL, hL_eq⟩ := exists_mem_eq_cosetMaxCorrelation (hzy.trans hy)
      (translatedSectionCoset (by omega : i₀ ≤ l) (hzy.trans hy) K uRes₀
        (sectionCosetOfRep (extendedKernelCode K i₀ (by omega)) (by omega)
          (B₀.leftCosetIdx w vEff ᵥ* B₀.BL.G')))
      (translatedSectionCoset_nonempty _ _ _ _ (sectionCosetOfRep_nonempty _ _ _)) s
    obtain ⟨cR, hcR, hR_eq⟩ := exists_mem_eq_cosetMaxCorrelation hy
      (translatedSectionCoset (by omega : i₀ ≤ l) hy K uRes₀
        (sectionCosetOfRep (extendedKernelCode K i₀ (by omega)) (by omega)
          (B₀.rightCosetIdx w vEff ᵥ* B₀.BR.G')))
      (translatedSectionCoset_nonempty _ _ _ _ (sectionCosetOfRep_nonempty _ _ _)) s
    rw [extendedCBTEntryQ_def, extendedCBTEntryQ_def, ← hL_eq, ← hR_eq,
      ← sectionCorrelation_concatSectionWords hxz hzy hy cL cR s, extendedCBTEntryQ_def]
    exact sectionCorrelation_le_cosetMaxCorrelation hy _ _ s
      ((hmem _).mpr ⟨wBar, cL, hcL, cR, hcR, rfl⟩)

/-- **Equation (12) connected to `extendedCBTEntryQ` and `maxForestSubtreeQ`**:
Under Lemma 2's hypotheses at phases $i_0 \le i \le l$, if each prior kernel row $j < i$
decomposes on $[x, y)$ in the phase-$i_0$ basis $G_{i_0,x,y}^{(p)}$ as
$(f_{j,L} G_{i_0,x,z}^{(s)}, f_{j,R} G_{i_0,z,y}^{(s)}) +
\omega_j \begin{pmatrix} G_{i_0,x,y}'' \\ G_{i_0,x,y}' \end{pmatrix} = K_{j, x..y-1}$,
then the translated phase-$i$ CBT entry `extendedCBTEntryQ` equals the phase-$i_0$ maximization
forest subtree root indexed by the shifted outer path and tree index
$(w_{\mathrm{hi}}(\overline{v}) + \omega_{\mathrm{hi}}, v(\overline{v}) + \omega_v)$ from
$\begin{pmatrix} w & v \end{pmatrix} =
\begin{pmatrix} \overline{w} & \overline{v} \end{pmatrix} M_{i,x,y} +
\sum_{j=0}^{i-1} u_j \omega_{j,x,y}$. -/
theorem extendedCBTEntryQ_eq_maxForestSubtreeQ_with_priorDecisionOffset
    {l i₀ i x z y kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀' kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' k_rem kᵢ' : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (h0i : i₀ ≤ i) (hi : i ≤ l)
    (hxz : x ≤ z) (hzy : z ≤ y) (hy : y ≤ l)
    (hL : shortenedSectionCode (extendedKernelCode K i hi) x z (by omega) =
      shortenedSectionCode (extendedKernelCode K i₀ (by omega)) x z (by omega))
    (hR : shortenedSectionCode (extendedKernelCode K i hi) z y (by omega) =
      shortenedSectionCode (extendedKernelCode K i₀ (by omega)) z y (by omega))
    (B₀ : SplitSectionBasis (extendedKernelCode K i₀ (by omega)) hxz hzy (by omega)
      kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀')
    (Bᵢ : SplitSectionBasis (extendedKernelCode K i hi) hxz hzy (by omega)
      kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ')
    (hk : kᵢ'' + k_rem = k₀'')
    (hG''_nested : ∀ r : Fin kᵢ'', Bᵢ.G''.row r = B₀.G''.row ⟨r.val, by omega⟩)
    (fL : Fin i → Fin kSL₀ → ZMod 2) (fR : Fin i → Fin kSR₀ → ZMod 2)
    (ω : Fin i → (Fin k₀'' ⊕ Fin k₀') → ZMod 2)
    (hω : ∀ j : Fin i,
      concatSectionWords hxz hzy (fL j ᵥ* B₀.BL.Gs) (fR j ᵥ* B₀.BR.Gs) +
        (ω j ᵥ* Matrix.fromRows B₀.G'' B₀.G') =
      sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c))
    (uPrev : Fin i → ZMod 2)
    (s : Fin l → ℝ) (vBar : Fin kᵢ' → ZMod 2) :
    let hp := puncturedSectionCode_extendedKernelCode_antitone K h0i hi hy
    let sExt : Fin (l + 1) → ℝ := Fin.lastCases 0 s
    let ωSum := priorDecisionOffset uPrev ω
    extendedCBTEntryQ hi hy K uPrev (vBar ᵥ* Bᵢ.G') s =
      maxForestSubtreeQ B₀ hk sExt
        (subforestWHi hp B₀ Bᵢ hk vBar + dropForestIndex hk (ωSum ∘ Sum.inl))
        (subforestTreeIdx hp B₀ Bᵢ vBar + (ωSum ∘ Sum.inr)) := by
  intro hp sExt ωSum
  have hmain := extendedCBTEntryQ_eq_maxForestSubtreeQ_with_partialPriorOffset
    K h0i hi hxz hzy hy hL hR B₀ Bᵢ hk hG''_nested Finset.univ
    (fun _ _ ↦ Finset.mem_univ _) fL fR ω (fun j _ ↦ hω j)
    (fun j hj ↦ absurd (Finset.mem_univ j) hj) uPrev s vBar
  dsimp only at hmain
  rw [hmain, ← maxForestSubtreeQWithTables_eq_maxForestSubtreeQ B₀ hk sExt]
  rw [maxForestSubtreeQWithTables_def, maxForestSubtreeQWithTables_def]
  refine univMax_congr fun wLo ↦ ?_
  simp only [residualPriorPrefix_univ]
  rw [extendedCBTEntryQ_zero_eq_cbtQ (by omega : i₀ ≤ l) (hzy.trans hy) K B₀.BL s _,
    extendedCBTEntryQ_zero_eq_cbtQ (by omega : i₀ ≤ l) hy K B₀.BR s _]

/-- The canonical set of prior kernel rows $j < i$ whose restriction to section $[x, y)$ lies in
$p_{x,y}(\overline{\mathcal{C}}^{(i_0)})$, i.e., admits a solution $\omega_{j,x,y}$ in Equation
(12) at phase $i_0 \le i$. -/
def canonicalSubforestSolvableSet {l i₀ i : ℕ} (h0i : i₀ ≤ i) (hi : i ≤ l)
    (x y : ℕ) (hy : y ≤ l) (K : Matrix (Fin l) (Fin l) (ZMod 2)) : Finset (Fin i) :=
  @Finset.filter (Fin i)
    (fun j ↦ sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c) ∈
      puncturedSectionCode (extendedKernelCode K i₀ (by omega)) x y (by omega))
    (Classical.decPred _) Finset.univ

/-- Unfolding lemma for `canonicalSubforestSolvableSet`. -/
theorem canonicalSubforestSolvableSet_def {l i₀ i : ℕ} (h0i : i₀ ≤ i) (hi : i ≤ l)
    (x y : ℕ) (hy : y ≤ l) (K : Matrix (Fin l) (Fin l) (ZMod 2)) :
    canonicalSubforestSolvableSet h0i hi x y hy K =
      @Finset.filter (Fin i)
        (fun j ↦ sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c) ∈
          puncturedSectionCode (extendedKernelCode K i₀ (by omega)) x y (by omega))
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `canonicalSubforestSolvableSet`. -/
@[simp]
theorem mem_canonicalSubforestSolvableSet_iff {l i₀ i x y : ℕ}
    {h0i : i₀ ≤ i} {hi : i ≤ l} {hy : y ≤ l} {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    {j : Fin i} :
    j ∈ canonicalSubforestSolvableSet h0i hi x y hy K ↔
      sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c) ∈
        puncturedSectionCode (extendedKernelCode K i₀ (by omega)) x y (by omega) := by
  rw [canonicalSubforestSolvableSet, @Finset.mem_filter]
  simp

/-- Every prior row $j$ with $i_0 \le j < i$ automatically belongs to
`canonicalSubforestSolvableSet` (since $p_{x,y}(\overline{\mathcal{C}}^{(j)}) \le
p_{x,y}(\overline{\mathcal{C}}^{(i_0)})$). -/
theorem mem_canonicalSubforestSolvableSet_of_ge {l i₀ i x y : ℕ}
    {h0i : i₀ ≤ i} {hi : i ≤ l} {hy : y ≤ l} {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    {j : Fin i} (hj : i₀ ≤ j.val) :
    j ∈ canonicalSubforestSolvableSet h0i hi x y hy K := by
  rw [mem_canonicalSubforestSolvableSet_iff]
  have hmem : sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c) ∈
      puncturedSectionCode (extendedKernelCode K j.val (by omega)) x y (by omega) := by
    rw [puncturedSectionCode_extendedKernelCode_eq K (by omega : j.val ≤ l) hy,
      mem_puncturedSectionCode_iff]
    refine ⟨Pi.single ⟨0, by omega⟩ 1 ᵥ* kernelLastRows K j.val (by omega),
      mem_kernelSubcode_iff.mpr ⟨Pi.single ⟨0, by omega⟩ 1, rfl⟩, fun c ↦ ?_⟩
    simp [Matrix.single_vecMul, Matrix.row, sectionRestrictLinear_apply]
  exact puncturedSectionCode_extendedKernelCode_antitone (x := x) K hj (by omega) hy hmem

/-- The canonical phase-$i_0$ forest offset vector $\omega_{j,x,y}$ solving Equation (12) on
`canonicalSubforestSolvableSet`, and taking the paper's explicit fallback $\omega_{j,x,y} = 0$
whenever Equation (12) has no solution (which can only occur for $j < i_0$). -/
def canonicalSubforestOffset {l i₀ i x z y kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀' : ℕ}
    (h0i : i₀ ≤ i) (hi : i ≤ l) {hxz : x ≤ z} {hzy : z ≤ y} (hy : y ≤ l)
    {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    (B₀ : SplitSectionBasis (extendedKernelCode K i₀ (by omega)) hxz hzy (by omega)
      kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀')
    (j : Fin i) : (Fin k₀'' ⊕ Fin k₀') → ZMod 2 :=
  if hj : j ∈ canonicalSubforestSolvableSet h0i hi x y hy K then
    let coeff := (B₀.Gp_gen_eq.encodingEquiv B₀.rows_linIndep_Gp).symm
      ⟨sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c),
        mem_canonicalSubforestSolvableSet_iff.mp hj⟩
    Sum.elim (fun c ↦ coeff (Sum.inl (Sum.inr c))) (fun c ↦ coeff (Sum.inr c))
  else 0

/-- Unfolding lemma for `canonicalSubforestOffset`. -/
theorem canonicalSubforestOffset_def {l i₀ i x z y kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀' : ℕ}
    (h0i : i₀ ≤ i) (hi : i ≤ l) {hxz : x ≤ z} {hzy : z ≤ y} (hy : y ≤ l)
    {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    (B₀ : SplitSectionBasis (extendedKernelCode K i₀ (by omega)) hxz hzy (by omega)
      kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀')
    (j : Fin i) :
    canonicalSubforestOffset h0i hi hy B₀ j =
      if hj : j ∈ canonicalSubforestSolvableSet h0i hi x y hy K then
        let coeff := (B₀.Gp_gen_eq.encodingEquiv B₀.rows_linIndep_Gp).symm
          ⟨sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c),
            mem_canonicalSubforestSolvableSet_iff.mp hj⟩
        Sum.elim (fun c ↦ coeff (Sum.inl (Sum.inr c))) (fun c ↦ coeff (Sum.inr c))
      else 0 := by rfl

/-- Fallback value $\omega_{j,x,y} = 0$ (`rkp.tex:347`) whenever row $j$ has no solution to
Equation (12) in the phase-$i_0$ basis on $[x, y)$. -/
theorem canonicalSubforestOffset_eq_zero_of_not_mem
    {l i₀ i x z y kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀' : ℕ}
    {h0i : i₀ ≤ i} {hi : i ≤ l} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ l}
    {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    (B₀ : SplitSectionBasis (extendedKernelCode K i₀ (by omega)) hxz hzy (by omega)
      kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀')
    {j : Fin i} (hj : j ∉ canonicalSubforestSolvableSet h0i hi x y hy K) :
    canonicalSubforestOffset h0i hi hy B₀ j = 0 := by
  simp [canonicalSubforestOffset, hj]

private def canonicalSubforestCoeff {l i₀ i x z y kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀' : ℕ}
    (h0i : i₀ ≤ i) (hi : i ≤ l) {hxz : x ≤ z} {hzy : z ≤ y} (hy : y ≤ l)
    {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    (B₀ : SplitSectionBasis (extendedKernelCode K i₀ (by omega)) hxz hzy (by omega)
      kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀')
    (j : Fin i) : (((Fin kSL₀ ⊕ Fin kSR₀) ⊕ Fin k₀'') ⊕ Fin k₀') → ZMod 2 :=
  if hj : j ∈ canonicalSubforestSolvableSet h0i hi x y hy K then
    (B₀.Gp_gen_eq.encodingEquiv B₀.rows_linIndep_Gp).symm
      ⟨sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c),
        mem_canonicalSubforestSolvableSet_iff.mp hj⟩
  else 0

private lemma vecMul_splitGp_eq_local {n x z y kSL kSR kCL kCR k'' k' : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (B : SplitSectionBasis C hxz hzy hy kSL kSR kCL kCR k'' k')
    (uL : Fin kSL → ZMod 2) (uR : Fin kSR → ZMod 2)
    (w : Fin k'' → ZMod 2) (v : Fin k' → ZMod 2) :
    Sum.elim (Sum.elim (Sum.elim uL uR) w) v ᵥ* B.Gp =
      concatSectionWords hxz hzy (uL ᵥ* B.BL.Gs) (uR ᵥ* B.BR.Gs) +
        (Sum.elim w v ᵥ* Matrix.fromRows B.G'' B.G') := by
  have h1 : Sum.elim (Sum.elim (Sum.elim uL uR) w) v ᵥ* B.Gp =
      (uL ᵥ* concatCols hxz hzy B.BL.Gs 0) +
        (uR ᵥ* concatCols hxz hzy 0 B.BR.Gs) + ((w ᵥ* B.G'') + (v ᵥ* B.G')) := by
    ext j
    simp only [SplitSectionBasis.Gp_def, SplitSectionBasis.Gs_def, Matrix.vecMul, dotProduct,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Pi.add_apply]
    abel
  have h2 : Sum.elim w v ᵥ* Matrix.fromRows B.G'' B.G' = (w ᵥ* B.G'') + (v ᵥ* B.G') := by
    ext j; simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  rw [h1, h2, vecMul_concatCols, vecMul_concatCols, Matrix.vecMul_zero, Matrix.vecMul_zero,
    ← concatSectionWords_add, add_zero, zero_add]

private lemma canonicalSubforest_decomp_of_mem
    {l i₀ i x z y kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀' : ℕ}
    (h0i : i₀ ≤ i) (hi : i ≤ l) {hxz : x ≤ z} {hzy : z ≤ y} (hy : y ≤ l)
    {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    (B₀ : SplitSectionBasis (extendedKernelCode K i₀ (by omega)) hxz hzy (by omega)
      kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀')
    {j : Fin i} (hj : j ∈ canonicalSubforestSolvableSet h0i hi x y hy K) :
    let coeff := canonicalSubforestCoeff h0i hi hy B₀ j
    concatSectionWords hxz hzy
      ((fun c ↦ coeff (Sum.inl (Sum.inl (Sum.inl c)))) ᵥ* B₀.BL.Gs)
      ((fun c ↦ coeff (Sum.inl (Sum.inl (Sum.inr c)))) ᵥ* B₀.BR.Gs) +
      (canonicalSubforestOffset h0i hi hy B₀ j ᵥ* Matrix.fromRows B₀.G'' B₀.G') =
      sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c) := by
  intro coeff
  have helim :
      Sum.elim (Sum.elim (Sum.elim (fun c ↦ coeff (Sum.inl (Sum.inl (Sum.inl c))))
        (fun c ↦ coeff (Sum.inl (Sum.inl (Sum.inr c)))))
        (canonicalSubforestOffset h0i hi hy B₀ j ∘ Sum.inl))
        (canonicalSubforestOffset h0i hi hy B₀ j ∘ Sum.inr) =
      (B₀.Gp_gen_eq.encodingEquiv B₀.rows_linIndep_Gp).symm
        ⟨sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c),
          mem_canonicalSubforestSolvableSet_iff.mp hj⟩ := by
    ext x
    rcases x with ((c | c) | c) | c <;> simp [coeff, canonicalSubforestCoeff,
      canonicalSubforestOffset, hj]
  have hrow : Sum.elim (canonicalSubforestOffset h0i hi hy B₀ j ∘ Sum.inl)
      (canonicalSubforestOffset h0i hi hy B₀ j ∘ Sum.inr) =
      canonicalSubforestOffset h0i hi hy B₀ j := by ext x; cases x <;> rfl
  rw [← hrow, ← vecMul_splitGp_eq_local, helim]
  exact B₀.Gp_gen_eq.vecMul_encodingEquiv_symm_apply B₀.rows_linIndep_Gp
    ⟨sectionRestrictLinear (x := x) hy (fun c ↦ K ⟨j.val, by omega⟩ c),
      mem_canonicalSubforestSolvableSet_iff.mp hj⟩

/-- **Canonical Equation (12) (`rkp.tex:337-353`)**:
With zero external solvability hypotheses beyond Lemma 2's conditions, decomposing solvable rows
in `canonicalSubforestSolvableSet` via `canonicalSubforestOffset` (and falling back to
$\omega_{j,x,y} = 0$ on unsolvable rows $j < i_0$) realizes the exact paper recipe: unsolvable
prior decisions remain in `residualPriorPrefix` on the phase-$i_0$ child CBTs while solvable
prior decisions shift the phase-$i_0$ maximization forest indices. -/
theorem extendedCBTEntryQ_eq_maxForestSubtreeQ_with_canonicalPriorOffset
    {l i₀ i x z y kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀' kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' k_rem kᵢ' : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (h0i : i₀ ≤ i) (hi : i ≤ l)
    (hxz : x ≤ z) (hzy : z ≤ y) (hy : y ≤ l)
    (hL : shortenedSectionCode (extendedKernelCode K i hi) x z (by omega) =
      shortenedSectionCode (extendedKernelCode K i₀ (by omega)) x z (by omega))
    (hR : shortenedSectionCode (extendedKernelCode K i hi) z y (by omega) =
      shortenedSectionCode (extendedKernelCode K i₀ (by omega)) z y (by omega))
    (B₀ : SplitSectionBasis (extendedKernelCode K i₀ (by omega)) hxz hzy (by omega)
      kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀')
    (Bᵢ : SplitSectionBasis (extendedKernelCode K i hi) hxz hzy (by omega)
      kSLᵢ kSRᵢ kCLᵢ kCRᵢ kᵢ'' kᵢ')
    (hk : kᵢ'' + k_rem = k₀'')
    (hG''_nested : ∀ r : Fin kᵢ'', Bᵢ.G''.row r = B₀.G''.row ⟨r.val, by omega⟩)
    (uPrev : Fin i → ZMod 2)
    (s : Fin l → ℝ) (vBar : Fin kᵢ' → ZMod 2) :
    let hp := puncturedSectionCode_extendedKernelCode_antitone K h0i hi hy
    let S₀ := canonicalSubforestSolvableSet h0i hi x y hy K
    let uRes₀ := residualPriorPrefix h0i S₀ uPrev
    let TL : (Fin kCL₀ → ZMod 2) → ℝ := fun a ↦
      extendedCBTEntryQ (by omega : i₀ ≤ l) (hzy.trans hy) K uRes₀ (a ᵥ* B₀.BL.G') s
    let TR : (Fin kCR₀ → ZMod 2) → ℝ := fun b ↦
      extendedCBTEntryQ (by omega : i₀ ≤ l) hy K uRes₀ (b ᵥ* B₀.BR.G') s
    let ωSum := priorDecisionOffset uPrev (canonicalSubforestOffset h0i hi hy B₀)
    extendedCBTEntryQ hi hy K uPrev (vBar ᵥ* Bᵢ.G') s =
      maxForestSubtreeQWithTables B₀ hk TL TR
        (subforestWHi hp B₀ Bᵢ hk vBar + dropForestIndex hk (ωSum ∘ Sum.inl))
        (subforestTreeIdx hp B₀ Bᵢ vBar + (ωSum ∘ Sum.inr)) := by
  exact extendedCBTEntryQ_eq_maxForestSubtreeQ_with_partialPriorOffset
    K h0i hi hxz hzy hy hL hR B₀ Bᵢ hk hG''_nested
    (canonicalSubforestSolvableSet h0i hi x y hy K)
    (fun _ hj ↦ mem_canonicalSubforestSolvableSet_of_ge hj)
    (fun j c ↦ canonicalSubforestCoeff h0i hi hy B₀ j (Sum.inl (Sum.inl (Sum.inl c))))
    (fun j c ↦ canonicalSubforestCoeff h0i hi hy B₀ j (Sum.inl (Sum.inl (Sum.inr c))))
    (canonicalSubforestOffset h0i hi hy B₀)
    (fun _ hj ↦ canonicalSubforest_decomp_of_mem h0i hi hy B₀ hj)
    (fun _ hj ↦ canonicalSubforestOffset_eq_zero_of_not_mem B₀ hj)
    uPrev s vBar

end Papers.arxiv_2101_08081

end
