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

public import Papers.arxiv_2101_08081.PriorDecisions

/-!
# Special Trellises and Arikan Non-Vacuity (Section III-B.3)

This module formalizes Section III-B.3 ("Special trellises") of Peter Trifonov,
*Recursive Trellis Processing of Large Polarization Kernels* (`arXiv:2101.08081v2`):
constant-shift invariance of CBT maximization and final LLR extraction, the min-sum function,
Special Trellises 1–4 linked directly to `SplitSectionBasis` and `LinearCode`, formal proofs of
both statement discrepancies in Special Trellis 3 (the swapped $k', k''$ dimensions and the printed
entry $-a$ instead of $-(a+b)$) together with a concrete `LinearCode` witness and repaired formula,
and non-vacuity witnesses on the extended kernel codes of the Arikan kernel $F_2$.

## Main declarations

- `Papers.«arxiv-2101.08081».finalLLR_sub_const_invariant`,
  `Papers.«arxiv-2101.08081».cbtOffsetMax_sub_const_covariant`:
  invariance of final LLR extraction and covariance of CBT merge maximization under constant
  shifts of section CBT entries.
- `Papers.«arxiv-2101.08081».sgnReal`, `Papers.«arxiv-2101.08081».minSumVal`,
  `Papers.«arxiv-2101.08081».minSumVal_eq_half_abs_add_sub_abs_sub`,
  `Papers.«arxiv-2101.08081».max_abs_eq_half_abs_add_add_abs_sub`,
  `Papers.«arxiv-2101.08081».specialTrellis1_halfDiff_of_antisymm`:
  real sign function, min-sum operation, and algebraic identities.
- `Papers.«arxiv-2101.08081».specialTrellis1_cbt_eq_shift`,
  `Papers.«arxiv-2101.08081».SplitSectionBasis.specialTrellis1_cbtQ_eq_shift`:
  Special Trellis 1 ($k' = k'' = 1$, $\hat G = (1, 0)^T$, $\tilde G = (1, 1)^T$).
- `Papers.«arxiv-2101.08081».specialTrellis2_cbt_eq_shift`,
  `Papers.«arxiv-2101.08081».SplitSectionBasis.specialTrellis2_cbtQ_eq_shift`,
  `Papers.«arxiv-2101.08081».SplitSectionBasis.specialTrellis2_cbtQ_zeroOffset_eq_shift`,
  `Papers.«arxiv-2101.08081».SplitSectionBasis.specialTrellis2_extendedCBTEntryQ_eq_shift`:
  Special Trellis 2 ($k' = 1$, $k'' = 0$, $\hat G = \tilde G = (1)$) with arbitrary offsets and
  direct connection to `extendedCBTEntryQ`.
- `Papers.«arxiv-2101.08081».SplitSectionBasis.Ghat_inl_eq_zero_of_Gtilde_inl_eq_zero`,
  `Papers.«arxiv-2101.08081».specialTrellis3_literal_dims_impossible`,
  `Papers.«arxiv-2101.08081».specialTrellis3_repaired_cbt_eq_shift`,
  `Papers.«arxiv-2101.08081».SplitSectionBasis.specialTrellis3_repaired_cbtQ_eq_shift`,
  `Papers.«arxiv-2101.08081».specialTrellis3WitnessCode`,
  `Papers.«arxiv-2101.08081».specialTrellis3WitnessBasis`,
  `Papers.«arxiv-2101.08081».specialTrellis3_literal_counterexample`:
  Special Trellis 3 disproofs (impossibility of $k' = 0, k'' = 2$ and counterexample to
  $T_{x,y}[3].q = -a$), repaired $k' = 2, k'' = 0$ merge formula, and concrete `LinearCode`
  witness.
- `Papers.«arxiv-2101.08081».specialTrellis4_abs_reduction`,
  `Papers.«arxiv-2101.08081».cosetMaxCorrelation_eq_max_abs_of_allOnes_mem`,
  `Papers.«arxiv-2101.08081».SectionBasis.cbtQ_add_allOnes_neg`,
  `Papers.«arxiv-2101.08081».SplitSectionBasis.specialTrellis4_cbtQ_abs_reduction`,
  `Papers.«arxiv-2101.08081».SplitSectionBasis.specialTrellis4_cbtQ_abs_reduction_of_kS_zero`:
  Special Trellis 4 (all-ones row in $s_{x,y}(C)$ halves maximization via absolute values).
- `Papers.«arxiv-2101.08081».arikanPhase0SplitBasis`,
  `Papers.«arxiv-2101.08081».arikanPhase1SplitBasis`,
  `Papers.«arxiv-2101.08081».arikan_lemma2_nonvacuity`:
  genuine `SplitSectionBasis` witnesses on Arikan $F_2$ extended kernel codes instantiating
  Special Trellises 1, 2, 4 and Lemma 2.

## Source correspondence

- Section III-B.3 (line 355): `finalLLR_sub_const_invariant`, `cbtOffsetMax_sub_const_covariant`
- Section III-B.3, item 1 (line 357): `sgnReal`, `minSumVal`, `specialTrellis1_cbt_eq_shift`,
  `SplitSectionBasis.specialTrellis1_cbtQ_eq_shift`, `specialTrellis1_halfDiff_of_antisymm`
- Section III-B.3, item 2 (line 358): `specialTrellis2_cbt_eq_shift`,
  `SplitSectionBasis.specialTrellis2_cbtQ_eq_shift`,
  `SplitSectionBasis.specialTrellis2_extendedCBTEntryQ_eq_shift`
- Section III-B.3, item 3 (line 358): `specialTrellis3_literal_dims_impossible`,
  `specialTrellis3_repaired_cbt_eq_shift`,
  `SplitSectionBasis.specialTrellis3_repaired_cbtQ_eq_shift`,
  `specialTrellis3_literal_counterexample`
- Section III-B.3, item 4 (line 359): `specialTrellis4_abs_reduction`,
  `cosetMaxCorrelation_eq_max_abs_of_allOnes_mem`,
  `SplitSectionBasis.specialTrellis4_cbtQ_abs_reduction`,
  `SplitSectionBasis.specialTrellis4_cbtQ_abs_reduction_of_kS_zero`

## Formalization notes

Item 3 of Section III-B.3 (`rkp.tex`, line 358) has two typographical discrepancies: (a) it swaps
$k'_{i,x,y}$ and $k''_{i,x,y}$, writing $k'_{i,x,y} = 0, k''_{i,x,y} = 2$ instead of
$k'_{i,x,y} = 2, k''_{i,x,y} = 0$ (`specialTrellis3_literal_dims_impossible`); and (b) it prints
$T_{x,y}[3].q = -a$ instead of $T_{x,y}[3].q = -(a + b) = -T_{x,y}[0].q$
(`specialTrellis3_literal_counterexample`). Item 4 (`rkp.tex`, line 359) requires subsection CBT
antisymmetry (which holds automatically when $k_{S,L} = k_{S,R} = 0$,
`SplitSectionBasis.specialTrellis4_cbtQ_abs_reduction_of_kS_zero`), and fails in general when a
subsection shortened code is nontrivial (`specialTrellis4_literal_counterexample` in
`Papers/arxiv-2101.08081/SpecialTrellis4Counterexample.lean`). All results are proved using
standard Lean axioms; see `Papers/arxiv-2101.08081/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_08081

open Matrix BigOperators Finset
open TauCeti (LinearCode)
open InformationTheory (arikanKernel)

private lemma zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  decide +revert

private lemma zmod2_add_self (b : ZMod 2) : b + b = 0 := by
  decide +revert

private lemma univMax_fin1_zmod2 (f : (Fin 1 → ZMod 2) → ℝ) :
    univMax f = max (f 0) (f (fun _ ↦ 1)) := by
  apply le_antisymm
  · rw [univMax_le_iff]
    intro w
    rcases zmod2_cases (w 0) with h0 | h1
    · have hw : w = 0 := by ext i; fin_cases i; exact h0
      rw [hw]; exact le_max_left _ _
    · have hw : w = fun _ ↦ 1 := by ext i; fin_cases i; exact h1
      rw [hw]; exact le_max_right _ _
  · exact max_le (le_univMax f 0) (le_univMax f (fun _ ↦ 1))

private lemma univMax_fin0_zmod2 (f : (Fin 0 → ZMod 2) → ℝ) :
    univMax f = f Fin.elim0 := by
  apply le_antisymm
  · rw [univMax_le_iff]; intro w
    have hw : w = Fin.elim0 := by ext i; exact Fin.elim0 i
    rw [hw]
  · exact le_univMax f Fin.elim0

private lemma univMax_zmod2 (f : ZMod 2 → ℝ) :
    univMax f = max (f 0) (f 1) := by
  apply le_antisymm
  · rw [univMax_le_iff]; intro b
    rcases zmod2_cases b with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_univMax f 0) (le_univMax f 1)

private lemma isGen_eq_local {ι ρ : Type*} [Fintype ρ] {C : LinearCode (ZMod 2) ι}
    {G : Matrix ρ ι (ZMod 2)} (h : C.IsGeneratorMatrix G) : G.generatedBy = C :=
  (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp h

private lemma concatCols_row {r x z y : ℕ} (hxz : x ≤ z) (hzy : z ≤ y)
    (A : Matrix (Fin r) (Fin (z - x)) (ZMod 2))
    (B : Matrix (Fin r) (Fin (y - z)) (ZMod 2)) (i : Fin r) :
    (concatCols hxz hzy A B).row i = concatSectionWords hxz hzy (A.row i) (B.row i) := by
  have h := vecMul_concatCols hxz hzy A B (Pi.single i 1)
  simpa [Matrix.single_vecMul, Matrix.row] using h

private lemma concatCols_apply {r x z y : ℕ} (hxz : x ≤ z) (hzy : z ≤ y)
    (A : Matrix (Fin r) (Fin (z - x)) (ZMod 2))
    (B : Matrix (Fin r) (Fin (y - z)) (ZMod 2)) (i : Fin r) (j : Fin (y - x)) :
    concatCols hxz hzy A B i j = concatSectionWords hxz hzy (A.row i) (B.row i) j :=
  congr_fun (concatCols_row hxz hzy A B i) j

private lemma max_add_sub_eq_add_abs (u v : ℝ) : max (u + v) (u - v) = u + |v| := by
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h, max_eq_left (by linarith)]
  · rw [abs_of_nonpos h, max_eq_right (by linarith)]; ring

/-! ### 1. Constant-shift invariance of CBT maximization and final LLR extraction -/

/-- Subtracting a common constant $C$ from both final CBT entries leaves the final LLR
$(T_0 - T_1) / 2$ unchanged. -/
theorem finalLLR_sub_const_invariant (T₀ T₁ C : ℝ) :
    ((T₀ - C) - (T₁ - C)) / 2 = (T₀ - T₁) / 2 := by
  ring

/-- Subtracting section-wide constants $C_L$ and $C_R$ from the left and right subsection CBTs
shifts every merged CBT maximum by $C_L + C_R$. -/
theorem cbtOffsetMax_sub_const_covariant {α β γ : Type*} [Fintype α] [Nonempty α]
    (TL : β → ℝ) (TR : γ → ℝ) (a : α → β) (b : α → γ) (CL CR : ℝ) :
    univMax (fun w : α ↦ (TL (a w) - CL) + (TR (b w) - CR)) =
      univMax (fun w : α ↦ TL (a w) + TR (b w)) - (CL + CR) := by
  apply le_antisymm
  · rw [univMax_le_iff]; intro w
    have hw := le_univMax (fun w' : α ↦ TL (a w') + TR (b w')) w
    linarith
  · have hle : univMax (fun w : α ↦ TL (a w) + TR (b w)) ≤
        univMax (fun w : α ↦ (TL (a w) - CL) + (TR (b w) - CR)) + (CL + CR) := by
      rw [univMax_le_iff]; intro w
      have hw := le_univMax (fun w' : α ↦ (TL (a w') - CL) + (TR (b w') - CR)) w
      linarith
    linarith

/-! ### 2. Sign function and min-sum identities -/

/-- Real sign function $\mathrm{sgn}(x) \in \{-1, 0, 1\}$. -/
def sgnReal (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Unfolding lemma for `sgnReal`. -/
theorem sgnReal_def (x : ℝ) :
    sgnReal x = if 0 < x then 1 else if x < 0 then -1 else 0 := by rfl

/-- The min-sum function $\mathrm{sgn}(a)\,\mathrm{sgn}(b)\,\min(|a|, |b|)$. -/
def minSumVal (a b : ℝ) : ℝ :=
  sgnReal a * sgnReal b * min |a| |b|

/-- Unfolding lemma for `minSumVal`. -/
theorem minSumVal_def (a b : ℝ) :
    minSumVal a b = sgnReal a * sgnReal b * min |a| |b| := by rfl

/-- Algebraic identity relating the min-sum function to $|a + b|$ and $|a - b|$:
$\mathrm{sgn}(a)\,\mathrm{sgn}(b)\,\min(|a|, |b|) = \frac{|a + b| - |a - b|}{2}$. -/
theorem minSumVal_eq_half_abs_add_sub_abs_sub (a b : ℝ) :
    minSumVal a b = (|a + b| - |a - b|) / 2 := by
  rw [minSumVal_def, sgnReal_def, sgnReal_def]
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb
  · have ha' : ¬ (0 < a) := not_lt_of_gt ha
    have hb' : ¬ (0 < b) := not_lt_of_gt hb
    simp only [ha', hb', ha, hb, ↓reduceIte, abs_of_neg ha, abs_of_neg hb,
      abs_of_neg (add_neg ha hb)]
    rcases le_total a b with hab | hab
    · rw [min_eq_right (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring
  · simp
  · have ha' : ¬ (0 < a) := not_lt_of_gt ha
    simp only [ha', ha, hb, ↓reduceIte, abs_of_neg ha, abs_of_pos hb,
      abs_of_neg (by linarith : a - b < 0)]
    rcases le_total (-a) b with hab | hab
    · rw [min_eq_left hab, abs_of_nonneg (by linarith)]; ring
    · rw [min_eq_right hab, abs_of_nonpos (by linarith)]; ring
  · simp
  · simp
  · simp
  · have hb' : ¬ (0 < b) := not_lt_of_gt hb
    simp only [ha, hb', hb, ↓reduceIte, abs_of_pos ha, abs_of_neg hb,
      abs_of_pos (by linarith : 0 < a - b)]
    rcases le_total a (-b) with hab | hab
    · rw [min_eq_left hab, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right hab, abs_of_nonneg (by linarith)]; ring
  · simp
  · simp only [ha, hb, ↓reduceIte, abs_of_pos ha, abs_of_pos hb, abs_of_pos (add_pos ha hb)]
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right hab, abs_of_nonneg (by linarith)]; ring

/-- Dual identity for $\max(|a|, |b|)$:
$\max(|a|, |b|) = \frac{|a + b| + |a - b|}{2}$. -/
theorem max_abs_eq_half_abs_add_add_abs_sub (a b : ℝ) :
    max |a| |b| = (|a + b| + |a - b|) / 2 := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb)]
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left hab, abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonneg (by linarith : 0 ≤ a - b)]
    rcases le_total a (-b) with hab | hab
    · rw [max_eq_right hab, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left hab, abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos (by linarith : a - b ≤ 0)]
    rcases le_total (-a) b with hab | hab
    · rw [max_eq_right hab, abs_of_nonneg (by linarith)]; ring
    · rw [max_eq_left hab, abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (add_nonpos ha hb)]
    rcases le_total a b with hab | hab
    · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring

/-- When a 2-entry CBT is already antisymmetric ($T[1] = -T[0]$), the half-difference
$(T[0] - T[1]) / 2$ reduces directly to $T[0]$. -/
theorem specialTrellis1_halfDiff_of_antisymm (T : ZMod 2 → ℝ) (h : T 1 = -T 0) :
    (T 0 - T 1) / 2 = T 0 := by
  rw [h]
  ring

/-! ### 3. Special Trellis 1 -/

/-- Algebraic Special Trellis 1 shift identity: for any $T_L, T_R : \mathbb{F}_2 \to \mathbb{R}$,
subtracting $M = \frac{T_L(0) + T_L(1)}{2} + \frac{T_R(0) + T_R(1)}{2} + \max(|a|, |b|)$ from the
two merged maxima yields $(\mathrm{minSumVal}(a, b), -\mathrm{minSumVal}(a, b))$. -/
theorem specialTrellis1_cbt_eq_shift (TL TR : ZMod 2 → ℝ) :
    let a := (TL 0 - TL 1) / 2
    let b := (TR 0 - TR 1) / 2
    let M := (TL 0 + TL 1) / 2 + (TR 0 + TR 1) / 2 + max |a| |b|
    max (TL 0 + TR 0) (TL 1 + TR 1) - M = minSumVal a b ∧
      max (TL 0 + TR 1) (TL 1 + TR 0) - M = -minSumVal a b := by
  intro a b M
  have hmax0 : max (TL 0 + TR 0) (TL 1 + TR 1) =
      (TL 0 + TL 1) / 2 + (TR 0 + TR 1) / 2 + |a + b| := by
    have h0 : TL 0 + TR 0 = (TL 0 + TL 1) / 2 + (TR 0 + TR 1) / 2 + (a + b) := by
      dsimp [a, b]; ring
    have h1 : TL 1 + TR 1 = (TL 0 + TL 1) / 2 + (TR 0 + TR 1) / 2 - (a + b) := by
      dsimp [a, b]; ring
    rw [h0, h1, max_add_sub_eq_add_abs]
  have hmax1 : max (TL 0 + TR 1) (TL 1 + TR 0) =
      (TL 0 + TL 1) / 2 + (TR 0 + TR 1) / 2 + |a - b| := by
    have h0 : TL 0 + TR 1 = (TL 0 + TL 1) / 2 + (TR 0 + TR 1) / 2 + (a - b) := by
      dsimp [a, b]; ring
    have h1 : TL 1 + TR 0 = (TL 0 + TL 1) / 2 + (TR 0 + TR 1) / 2 - (a - b) := by
      dsimp [a, b]; ring
    rw [h0, h1, max_add_sub_eq_add_abs]
  have hM : M = (TL 0 + TL 1) / 2 + (TR 0 + TR 1) / 2 + (|a + b| + |a - b|) / 2 := by
    dsimp [M]; rw [max_abs_eq_half_abs_add_add_abs_sub]
  rw [hmax0, hmax1, hM, minSumVal_eq_half_abs_add_sub_abs_sub]
  constructor <;> ring

namespace SplitSectionBasis

/-- **Special Trellis 1 on a genuine `SplitSectionBasis`**: for any section split with
$k' = k'' = 1$, $\widehat{G} = \begin{pmatrix} 1 \\ 0 \end{pmatrix}$, and
$\widetilde{G} = \begin{pmatrix} 1 \\ 1 \end{pmatrix}$, the merged CBT entries `B.cbtQ s`
equal $(\mathrm{minSumVal}(a, b), -\mathrm{minSumVal}(a, b))$ up to the common constant shift
$M$. -/
theorem specialTrellis1_cbtQ_eq_shift
    {n x z y kSL kSR : ℕ} {C : LinearCode (ZMod 2) (Fin n)}
    {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (B : SplitSectionBasis C hxz hzy hy kSL kSR 1 1 1 1)
    (hGhat0 : B.Ghat (Sum.inl 0) 0 = 1)
    (hGhat1 : B.Ghat (Sum.inr 0) 0 = 0)
    (hGtilde0 : B.Gtilde (Sum.inl 0) 0 = 1)
    (hGtilde1 : B.Gtilde (Sum.inr 0) 0 = 1)
    (s : Fin n → ℝ) :
    let a := (B.BL.cbtQ s 0 - B.BL.cbtQ s (fun _ ↦ 1)) / 2
    let b := (B.BR.cbtQ s 0 - B.BR.cbtQ s (fun _ ↦ 1)) / 2
    let M := (B.BL.cbtQ s 0 + B.BL.cbtQ s (fun _ ↦ 1)) / 2 +
      (B.BR.cbtQ s 0 + B.BR.cbtQ s (fun _ ↦ 1)) / 2 + max |a| |b|
    B.cbtQ s (fun _ ↦ 0) - M = minSumVal a b ∧
      B.cbtQ s (fun _ ↦ 1) - M = -minSumVal a b := by
  intro a b M
  have hleft : ∀ (w v : Fin 1 → ZMod 2), B.leftCosetIdx w v = w := by
    intro w v; ext j; fin_cases j
    simp [SplitSectionBasis.leftCosetIdx_def, Matrix.vecMul, dotProduct,
      Fintype.sum_sum_type, hGhat0, hGhat1]
  have hright : ∀ (w v : Fin 1 → ZMod 2), B.rightCosetIdx w v = w + v := by
    intro w v; ext j; fin_cases j
    simp [SplitSectionBasis.rightCosetIdx_def, Matrix.vecMul, dotProduct,
      Fintype.sum_sum_type, hGtilde0, hGtilde1]
  have hc0 : B.cbtQ s (fun _ ↦ 0) =
      max (B.BL.cbtQ s 0 + B.BR.cbtQ s 0)
        (B.BL.cbtQ s (fun _ ↦ 1) + B.BR.cbtQ s (fun _ ↦ 1)) := by
    rw [cbtMaxCorrelation_eq_max_add B s (fun _ ↦ 0), univMax_fin1_zmod2]
    simp only [hleft, hright]
    have h00 : (0 : Fin 1 → ZMod 2) + (fun _ ↦ 0) = 0 := by ext i; simp
    have h10 : (fun _ : Fin 1 ↦ (1 : ZMod 2)) + (fun _ ↦ 0) = fun _ ↦ 1 := by ext i; simp
    rw [h00, h10]
  have hc1 : B.cbtQ s (fun _ ↦ 1) =
      max (B.BL.cbtQ s 0 + B.BR.cbtQ s (fun _ ↦ 1))
        (B.BL.cbtQ s (fun _ ↦ 1) + B.BR.cbtQ s 0) := by
    rw [cbtMaxCorrelation_eq_max_add B s (fun _ ↦ 1), univMax_fin1_zmod2]
    simp only [hleft, hright]
    have h01 : (0 : Fin 1 → ZMod 2) + (fun _ ↦ 1) = fun _ ↦ 1 := by ext i; simp
    have h11 : (fun _ : Fin 1 ↦ (1 : ZMod 2)) + (fun _ ↦ 1) = 0 := by
      ext i; exact zmod2_add_self 1
    rw [h01, h11]
  rw [hc0, hc1]
  have h0 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) = 0 := rfl
  simpa only [h0] using specialTrellis1_cbt_eq_shift
    (fun x ↦ B.BL.cbtQ s (fun _ ↦ x)) (fun x ↦ B.BR.cbtQ s (fun _ ↦ x))

end SplitSectionBasis

/-! ### 4. Special Trellis 2 -/

/-- Algebraic Special Trellis 2 shift identity: for any $T_L, T_R : \mathbb{F}_2 \to \mathbb{R}$
and binary prior-decision offsets $h_L, h_R \in \mathbb{F}_2$, subtracting
$M = \frac{T_L(0) + T_L(1)}{2} + \frac{T_R(0) + T_R(1)}{2}$ yields
$((-1)^{h_L} a + (-1)^{h_R} b,\ -((-1)^{h_L} a + (-1)^{h_R} b))$. -/
theorem specialTrellis2_cbt_eq_shift (TL TR : ZMod 2 → ℝ) (hL hR : ZMod 2) :
    let a := (TL 0 - TL 1) / 2
    let b := (TR 0 - TR 1) / 2
    let M := (TL 0 + TL 1) / 2 + (TR 0 + TR 1) / 2
    (TL hL + TR hR) - M = bitSign hL * a + bitSign hR * b ∧
      (TL (1 + hL) + TR (1 + hR)) - M = -(bitSign hL * a + bitSign hR * b) := by
  intro a b M
  have hL0 := binary_eval_eq_avg_add_half_bitSign_sub TL hL
  have hR0 := binary_eval_eq_avg_add_half_bitSign_sub TR hR
  have hL1 := binary_eval_eq_avg_add_half_bitSign_sub TL (1 + hL)
  have hR1 := binary_eval_eq_avg_add_half_bitSign_sub TR (1 + hR)
  rw [bitSign_add, bitSign_one] at hL1 hR1
  constructor
  · rw [hL0, hR0]; dsimp [a, b, M]; ring
  · rw [hL1, hR1]; dsimp [a, b, M]; ring

namespace SplitSectionBasis

/-- **Special Trellis 2 on a genuine `SplitSectionBasis` (arbitrary offsets)**: for any section
split with $k' = 1$, $k'' = 0$, and $\widehat{G} = \widetilde{G} = (1)$, the offset CBT merge
$\max_{w \in \mathbb{F}_2^0} (T_L[a(w, v) + h_L] + T_R[b(w, v) + h_R])$ equals
$((-1)^{h_L} a + (-1)^{h_R} b,\ -((-1)^{h_L} a + (-1)^{h_R} b))$ up to the common constant shift
$M$. -/
theorem specialTrellis2_cbtQ_eq_shift
    {n x z y kSL kSR : ℕ} {C : LinearCode (ZMod 2) (Fin n)}
    {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (B : SplitSectionBasis C hxz hzy hy kSL kSR 1 1 0 1)
    (hGhat : B.Ghat (Sum.inr 0) 0 = 1)
    (hGtilde : B.Gtilde (Sum.inr 0) 0 = 1)
    (s : Fin n → ℝ) (hL hR : Fin 1 → ZMod 2) :
    let a := (B.BL.cbtQ s 0 - B.BL.cbtQ s (fun _ ↦ 1)) / 2
    let b := (B.BR.cbtQ s 0 - B.BR.cbtQ s (fun _ ↦ 1)) / 2
    let M := (B.BL.cbtQ s 0 + B.BL.cbtQ s (fun _ ↦ 1)) / 2 +
      (B.BR.cbtQ s 0 + B.BR.cbtQ s (fun _ ↦ 1)) / 2
    univMax (fun w : Fin 0 → ZMod 2 ↦
      B.BL.cbtQ s (B.leftCosetIdx w (fun _ ↦ 0) + hL) +
        B.BR.cbtQ s (B.rightCosetIdx w (fun _ ↦ 0) + hR)) - M =
      bitSign (hL 0) * a + bitSign (hR 0) * b ∧
    univMax (fun w : Fin 0 → ZMod 2 ↦
      B.BL.cbtQ s (B.leftCosetIdx w (fun _ ↦ 1) + hL) +
        B.BR.cbtQ s (B.rightCosetIdx w (fun _ ↦ 1) + hR)) - M =
      -(bitSign (hL 0) * a + bitSign (hR 0) * b) := by
  intro a b M
  have hleft : ∀ (w : Fin 0 → ZMod 2) (v : Fin 1 → ZMod 2), B.leftCosetIdx w v = v := by
    intro w v; ext j; fin_cases j
    simp [SplitSectionBasis.leftCosetIdx_def, Matrix.vecMul, dotProduct,
      Fintype.sum_sum_type, hGhat]
  have hright : ∀ (w : Fin 0 → ZMod 2) (v : Fin 1 → ZMod 2), B.rightCosetIdx w v = v := by
    intro w v; ext j; fin_cases j
    simp [SplitSectionBasis.rightCosetIdx_def, Matrix.vecMul, dotProduct,
      Fintype.sum_sum_type, hGtilde]
  have h0L : (fun _ : Fin 1 ↦ (0 : ZMod 2)) + hL = fun _ ↦ hL 0 := by ext j; fin_cases j; simp
  have h0R : (fun _ : Fin 1 ↦ (0 : ZMod 2)) + hR = fun _ ↦ hR 0 := by ext j; fin_cases j; simp
  have h1L : (fun _ : Fin 1 ↦ (1 : ZMod 2)) + hL = fun _ ↦ 1 + hL 0 := by ext j; fin_cases j; simp
  have h1R : (fun _ : Fin 1 ↦ (1 : ZMod 2)) + hR = fun _ ↦ 1 + hR 0 := by ext j; fin_cases j; simp
  rw [univMax_fin0_zmod2, univMax_fin0_zmod2, hleft, hright, hleft, hright, h0L, h0R, h1L, h1R]
  have h0 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) = 0 := rfl
  simpa only [h0] using specialTrellis2_cbt_eq_shift
    (fun x ↦ B.BL.cbtQ s (fun _ ↦ x)) (fun x ↦ B.BR.cbtQ s (fun _ ↦ x)) (hL 0) (hR 0)

/-- Zero-offset Special Trellis 2 directly on `B.cbtQ s`. -/
theorem specialTrellis2_cbtQ_zeroOffset_eq_shift
    {n x z y kSL kSR : ℕ} {C : LinearCode (ZMod 2) (Fin n)}
    {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (B : SplitSectionBasis C hxz hzy hy kSL kSR 1 1 0 1)
    (hGhat : B.Ghat (Sum.inr 0) 0 = 1)
    (hGtilde : B.Gtilde (Sum.inr 0) 0 = 1)
    (s : Fin n → ℝ) :
    let a := (B.BL.cbtQ s 0 - B.BL.cbtQ s (fun _ ↦ 1)) / 2
    let b := (B.BR.cbtQ s 0 - B.BR.cbtQ s (fun _ ↦ 1)) / 2
    let M := (B.BL.cbtQ s 0 + B.BL.cbtQ s (fun _ ↦ 1)) / 2 +
      (B.BR.cbtQ s 0 + B.BR.cbtQ s (fun _ ↦ 1)) / 2
    B.cbtQ s (fun _ ↦ 0) - M = a + b ∧
      B.cbtQ s (fun _ ↦ 1) - M = -(a + b) := by
  intro a b M
  have h := B.specialTrellis2_cbtQ_eq_shift hGhat hGtilde s 0 0
  rw [cbtMaxCorrelation_eq_max_add B s (fun _ ↦ 0),
    cbtMaxCorrelation_eq_max_add B s (fun _ ↦ 1)]
  simpa only [add_zero, Pi.zero_apply, bitSign_zero, one_mul] using h

/-- **Special Trellis 2 on `extendedCBTEntryQ` with prior-decision offsets**: combining
`extendedCBTEntryQ_eq_max_with_priorDecisionOffset` with `specialTrellis2_cbtQ_eq_shift` yields
$T_{x,y}[0].q - M = (-1)^{h_{x,z}} a + (-1)^{h_{z,y}} b$ and $T_{x,y}[1].q - M = -(T_{x,y}[0].q -
M)$ directly on the translated extended-kernel CBT. -/
theorem specialTrellis2_extendedCBTEntryQ_eq_shift
    {l i x z y kSL kSR : ℕ}
    (hi : i ≤ l) (hxz : x ≤ z) (hzy : z ≤ y) (hy : y ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (B : SplitSectionBasis (extendedKernelCode K i hi) hxz hzy (by omega) kSL kSR 1 1 0 1)
    (hGhat : B.Ghat (Sum.inr 0) 0 = 1)
    (hGtilde : B.Gtilde (Sum.inr 0) 0 = 1)
    (fL : Fin i → Fin kSL → ZMod 2) (hL : Fin i → Fin 1 → ZMod 2)
    (hdecompL : ∀ j : Fin i,
      (fL j ᵥ* B.BL.Gs) + (hL j ᵥ* B.BL.G') =
        sectionRestrictLinear (x := x) (hzy.trans hy) (fun c ↦ K ⟨j.val, by omega⟩ c))
    (fR : Fin i → Fin kSR → ZMod 2) (hR : Fin i → Fin 1 → ZMod 2)
    (hdecompR : ∀ j : Fin i,
      (fR j ᵥ* B.BR.Gs) + (hR j ᵥ* B.BR.G') =
        sectionRestrictLinear (x := z) hy (fun c ↦ K ⟨j.val, by omega⟩ c))
    (uPrev : Fin i → ZMod 2) (s : Fin l → ℝ) :
    let sExt : Fin (l + 1) → ℝ := Fin.lastCases 0 s
    let a := (B.BL.cbtQ sExt 0 - B.BL.cbtQ sExt (fun _ ↦ 1)) / 2
    let b := (B.BR.cbtQ sExt 0 - B.BR.cbtQ sExt (fun _ ↦ 1)) / 2
    let M := (B.BL.cbtQ sExt 0 + B.BL.cbtQ sExt (fun _ ↦ 1)) / 2 +
      (B.BR.cbtQ sExt 0 + B.BR.cbtQ sExt (fun _ ↦ 1)) / 2
    extendedCBTEntryQ hi hy K uPrev ((fun _ ↦ 0) ᵥ* B.G') s - M =
      bitSign (priorDecisionOffset uPrev hL 0) * a +
        bitSign (priorDecisionOffset uPrev hR 0) * b ∧
    extendedCBTEntryQ hi hy K uPrev ((fun _ ↦ 1) ᵥ* B.G') s - M =
      -(bitSign (priorDecisionOffset uPrev hL 0) * a +
        bitSign (priorDecisionOffset uPrev hR 0) * b) := by
  intro sExt a b M
  rw [extendedCBTEntryQ_eq_max_with_priorDecisionOffset hi hxz hzy hy K B fL hL hdecompL
      fR hR hdecompR uPrev s (fun _ ↦ 0),
    extendedCBTEntryQ_eq_max_with_priorDecisionOffset hi hxz hzy hy K B fL hL hdecompL
      fR hR hdecompR uPrev s (fun _ ↦ 1)]
  exact B.specialTrellis2_cbtQ_eq_shift hGhat hGtilde sExt
    (priorDecisionOffset uPrev hL) (priorDecisionOffset uPrev hR)

/-! ### 5. Special Trellis 3: Statement discrepancies, repair, and genuine `LinearCode` witness -/

/-- **Structural constraint for Special Trellis 3 (`rkp.tex:358`)**: for any `SplitSectionBasis`
and any shortened merge row $r \in \mathrm{Fin}\ k''$, if row `Sum.inl r` of $\widetilde{G}_{x,y}$
is zero, then row `Sum.inl r` of $\widehat{G}_{x,y}$ must also be zero. -/
theorem Ghat_inl_eq_zero_of_Gtilde_inl_eq_zero
    {n x z y kSL kSR kCL kCR k'' k' : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (B : SplitSectionBasis C hxz hzy hy kSL kSR kCL kCR k'' k')
    (r : Fin k'') (hR : B.Gtilde (Sum.inl r) = 0) :
    B.Ghat (Sum.inl r) = 0 := by
  have hsel : Sum.elim (Pi.single r (1 : ZMod 2)) (0 : Fin k' → ZMod 2) =
      Pi.single (Sum.inl r) 1 := by
    ext idx; cases idx <;> simp [Pi.single_apply]
  have hRightEq : B.Btilde.row (Sum.inl r) ᵥ* B.BR.Gs = B.G01.row r := by
    have h := B.right_transition_eq (Pi.single r 1) 0
    rw [hsel] at h
    simp only [Matrix.single_vecMul, one_smul, Matrix.zero_vecMul, add_zero] at h
    change (B.Btilde.row (Sum.inl r) ᵥ* B.BR.Gs) + (B.Gtilde (Sum.inl r) ᵥ* B.BR.G') =
      B.G01.row r at h
    rw [hR, Matrix.zero_vecMul, add_zero] at h
    exact h
  have hG01_mem : B.G01.row r ∈ shortenedSectionCode C z y hy := by
    rw [← hRightEq, ← isGen_eq_local B.BR.Gs_gen, Matrix.mem_generatedBy_iff]
    exact ⟨B.Btilde.row (Sum.inl r), rfl⟩
  have hRow_mem : B.G''.row r ∈ shortenedSectionCode C x y hy := by
    have hGsGen : (shortenedSectionCode C x y hy).IsGeneratorMatrix B.Gs := by
      rw [SplitSectionBasis.Gs_def, SplitSectionBasis.G''_def]
      exact B.Gs_gen
    rw [← isGen_eq_local hGsGen]
    have hrow : B.G''.row r = B.Gs.row (Sum.inr r) := by
      ext j; simp [SplitSectionBasis.Gs_def, Matrix.row]
    rw [hrow]
    exact Matrix.row_mem_generatedBy B.Gs (Sum.inr r)
  have hZeroRight_mem : concatSectionWords hxz hzy 0 (B.G01.row r) ∈
      shortenedSectionCode C x y hy :=
    concatSectionWords_mem_shortenedSectionCode hxz hzy hy (Submodule.zero_mem _) hG01_mem
  have hG''_row : B.G''.row r = concatSectionWords hxz hzy (B.G00.row r) (B.G01.row r) := by
    rw [SplitSectionBasis.G''_def]
    exact concatCols_row hxz hzy B.G00 B.G01 r
  have hLeftZero_eq : B.G''.row r - concatSectionWords hxz hzy 0 (B.G01.row r) =
      concatSectionWords hxz hzy (B.G00.row r) 0 := by
    rw [hG''_row]
    ext j
    rw [Pi.sub_apply]
    by_cases hlt : j.val < z - x
    · rw [concatSectionWords_apply_lt hxz hzy _ _ j hlt,
        concatSectionWords_apply_lt hxz hzy _ _ j hlt,
        concatSectionWords_apply_lt hxz hzy _ _ j hlt]
      simp
    · rw [concatSectionWords_apply_ge hxz hzy _ _ j hlt,
        concatSectionWords_apply_ge hxz hzy _ _ j hlt,
        concatSectionWords_apply_ge hxz hzy _ _ j hlt]
      simp
  have hLeftZero_mem : concatSectionWords hxz hzy (B.G00.row r) 0 ∈
      shortenedSectionCode C x y hy := by
    rw [← hLeftZero_eq]
    exact Submodule.sub_mem _ hRow_mem hZeroRight_mem
  have hG00_mem : B.G00.row r ∈ shortenedSectionCode C x z (hzy.trans hy) := by
    rw [mem_shortenedSectionCode_iff] at hLeftZero_mem ⊢
    rcases hLeftZero_mem with ⟨c, hcC, hcOut, hcEq⟩
    refine ⟨c, hcC, ?_, ?_⟩
    · intro i hi
      by_cases hxy : i ∈ sectionSet n x y
      · rw [mem_sectionSet_iff] at hi hxy
        have hge : ¬ (i.val - x < z - x) := by omega
        have hj := hcEq ⟨i.val - x, by omega⟩
        rw [concatSectionWords_apply_ge hxz hzy _ _ ⟨i.val - x, by omega⟩ hge] at hj
        have hidx : (⟨x + (i.val - x), by omega⟩ : Fin n) = i := by ext; dsimp; omega
        rw [hidx] at hj
        exact hj
      · exact hcOut i hxy
    · intro j
      have hj := hcEq ⟨j.val, by omega⟩
      rw [concatSectionWords_apply_lt hxz hzy _ _ ⟨j.val, by omega⟩ j.isLt] at hj
      exact hj
  have hLeftEq : (B.Ahat.row (Sum.inl r) ᵥ* B.BL.Gs) +
      (B.Ghat.row (Sum.inl r) ᵥ* B.BL.G') = B.G00.row r := by
    have h := B.left_transition_eq (Pi.single r 1) 0
    rw [hsel] at h
    simpa [Matrix.single_vecMul, Matrix.row] using h
  have hG00_gen : ∃ uL : Fin kSL → ZMod 2, uL ᵥ* B.BL.Gs = B.G00.row r := by
    rw [← isGen_eq_local B.BL.Gs_gen, Matrix.mem_generatedBy_iff] at hG00_mem
    exact hG00_mem
  rcases hG00_gen with ⟨uL, huL⟩
  have hG00_punc : B.G00.row r ∈ puncturedSectionCode C x z (hzy.trans hy) :=
    shortenedSectionCode_le_puncturedSectionCode C x z (hzy.trans hy) hG00_mem
  have huniq := (B.BL.existsUnique_decomp hG00_punc).unique
    (y₁ := (B.Ahat.row (Sum.inl r), B.Ghat.row (Sum.inl r))) (y₂ := (uL, 0))
    hLeftEq (by simpa using huL)
  exact congrArg Prod.snd huniq

end SplitSectionBasis

/-- **Special Trellis 3 dimension disproof (`rkp.tex:358`)**: no `SplitSectionBasis` can realize
the literally printed Special Trellis 3 dimensions $k' = 0, k'' = 2$ with $\widehat{G}_{0,0} = 1$
and $\widetilde{G}_{0,0} = 0$. -/
theorem specialTrellis3_literal_dims_impossible
    {n x z y kSL kSR : ℕ} {C : LinearCode (ZMod 2) (Fin n)}
    {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (B : SplitSectionBasis C hxz hzy hy kSL kSR 1 1 2 0) :
    ¬ (B.Ghat (Sum.inl 0) 0 = 1 ∧ B.Gtilde (Sum.inl 0) 0 = 0) := by
  rintro ⟨hGhat0, hGtilde0⟩
  have hR : B.Gtilde (Sum.inl 0) = 0 := by ext j; fin_cases j; exact hGtilde0
  have hL := B.Ghat_inl_eq_zero_of_Gtilde_inl_eq_zero 0 hR
  have h0 : B.Ghat (Sum.inl 0) 0 = 0 := congr_fun hL 0
  rw [h0] at hGhat0
  exact zero_ne_one hGhat0

/-- **Repaired algebraic Special Trellis 3** ($k' = 2, k'' = 0$): subtracting the common shift
$M = \frac{T_L(0) + T_L(1)}{2} + \frac{T_R(0) + T_R(1)}{2}$ yields the four entries
$(a + b,\ b - a,\ -(b - a),\ -(a + b))$. -/
theorem specialTrellis3_repaired_cbt_eq_shift (TL TR : ZMod 2 → ℝ) :
    let a := (TL 0 - TL 1) / 2
    let b := (TR 0 - TR 1) / 2
    let M := (TL 0 + TL 1) / 2 + (TR 0 + TR 1) / 2
    (TL 0 + TR 0) - M = a + b ∧
      (TL 1 + TR 0) - M = b - a ∧
      (TL 0 + TR 1) - M = -(b - a) ∧
      (TL 1 + TR 1) - M = -(a + b) := by
  intro a b M
  refine ⟨by dsimp [a, b, M]; ring, by dsimp [a, b, M]; ring,
    by dsimp [a, b, M]; ring, by dsimp [a, b, M]; ring⟩

namespace SplitSectionBasis

/-- **Repaired Special Trellis 3 on a genuine `SplitSectionBasis`**: for any section split with
$k' = 2$, $k'' = 0$, $\widehat{G} = \begin{pmatrix} 1 \\ 0 \end{pmatrix}$, and
$\widetilde{G} = \begin{pmatrix} 0 \\ 1 \end{pmatrix}$, the four merged CBT entries
`B.cbtQ s ![0, 0]`, `![1, 0]`, `![0, 1]`, `![1, 1]` equal $(a + b, b - a, -(b - a), -(a + b))$ up
to the common constant shift $M$. -/
theorem specialTrellis3_repaired_cbtQ_eq_shift
    {n x z y kSL kSR : ℕ} {C : LinearCode (ZMod 2) (Fin n)}
    {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (B : SplitSectionBasis C hxz hzy hy kSL kSR 1 1 0 2)
    (hGhat0 : B.Ghat (Sum.inr 0) 0 = 1)
    (hGhat1 : B.Ghat (Sum.inr 1) 0 = 0)
    (hGtilde0 : B.Gtilde (Sum.inr 0) 0 = 0)
    (hGtilde1 : B.Gtilde (Sum.inr 1) 0 = 1)
    (s : Fin n → ℝ) :
    let a := (B.BL.cbtQ s 0 - B.BL.cbtQ s (fun _ ↦ 1)) / 2
    let b := (B.BR.cbtQ s 0 - B.BR.cbtQ s (fun _ ↦ 1)) / 2
    let M := (B.BL.cbtQ s 0 + B.BL.cbtQ s (fun _ ↦ 1)) / 2 +
      (B.BR.cbtQ s 0 + B.BR.cbtQ s (fun _ ↦ 1)) / 2
    B.cbtQ s ![0, 0] - M = a + b ∧
      B.cbtQ s ![1, 0] - M = b - a ∧
      B.cbtQ s ![0, 1] - M = -(b - a) ∧
      B.cbtQ s ![1, 1] - M = -(a + b) := by
  intro a b M
  have hleft : ∀ (w : Fin 0 → ZMod 2) (v : Fin 2 → ZMod 2),
      B.leftCosetIdx w v = fun _ ↦ v 0 := by
    intro w v; ext j; fin_cases j
    simp [SplitSectionBasis.leftCosetIdx_def, Matrix.vecMul, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_two, hGhat0, hGhat1]
  have hright : ∀ (w : Fin 0 → ZMod 2) (v : Fin 2 → ZMod 2),
      B.rightCosetIdx w v = fun _ ↦ v 1 := by
    intro w v; ext j; fin_cases j
    simp [SplitSectionBasis.rightCosetIdx_def, Matrix.vecMul, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_two, hGtilde0, hGtilde1]
  have heval : ∀ v : Fin 2 → ZMod 2,
      B.cbtQ s v = B.BL.cbtQ s (fun _ ↦ v 0) + B.BR.cbtQ s (fun _ ↦ v 1) := by
    intro v
    rw [cbtMaxCorrelation_eq_max_add B s v, univMax_fin0_zmod2, hleft, hright]
  rw [heval ![0, 0], heval ![1, 0], heval ![0, 1], heval ![1, 1]]
  have h0 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) = 0 := rfl
  have hrep := specialTrellis3_repaired_cbt_eq_shift
    (fun x ↦ B.BL.cbtQ s (fun _ ↦ x)) (fun x ↦ B.BR.cbtQ s (fun _ ↦ x))
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, h0] using hrep

end SplitSectionBasis

private def emptyMat (m : ℕ) : Matrix (Fin 0) (Fin m) (ZMod 2) :=
  Matrix.of fun r _ ↦ Fin.elim0 r

private lemma emptyMat_generatedBy (m : ℕ) : (emptyMat m).generatedBy = ⊥ := by
  ext w
  rw [Matrix.mem_generatedBy_iff, Submodule.mem_bot]
  constructor
  · rintro ⟨u, rfl⟩; ext j; simp [Matrix.vecMul, dotProduct]
  · rintro rfl; exact ⟨Fin.elim0, by ext j; simp [Matrix.vecMul, dotProduct]⟩

private lemma fromRows_empty_generatedBy {α β : Type*} [Fintype α] [Fintype β] [IsEmpty α] {m : ℕ}
    (A : Matrix α (Fin m) (ZMod 2)) (G : Matrix β (Fin m) (ZMod 2)) :
    (Matrix.fromRows A G).generatedBy = G.generatedBy := by
  ext w
  simp only [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u ∘ Sum.inr, ?_⟩
    ext j; simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  · rintro ⟨u, rfl⟩
    refine ⟨Sum.elim isEmptyElim u, ?_⟩
    ext j; simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]

private lemma linearIndependent_fromRows_empty {α β : Type*} [IsEmpty α]
    {m : ℕ} (A : Matrix α (Fin m) (ZMod 2)) {G : Matrix β (Fin m) (ZMod 2)}
    (hG : LinearIndependent (ZMod 2) G.row) :
    LinearIndependent (ZMod 2) (Matrix.fromRows A G).row := by
  have hrow : (Matrix.fromRows A G).row = G.row ∘ (Equiv.emptySum α β) := by
    ext x c
    rcases x with r | r
    · exact isEmptyElim r
    · rfl
  rw [hrow]
  exact hG.comp (Equiv.emptySum α β) (Equiv.emptySum α β).injective

private def mkZeroShortenedUnitBasis {n a b : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    (hb : b ≤ n) (hab : b - a = 1)
    (hS : shortenedSectionCode C a b hb = ⊥)
    (hP : puncturedSectionCode C a b hb = ⊤) :
    SectionBasis C a b hb 0 1 := by
  let G' : Matrix (Fin 1) (Fin (b - a)) (ZMod 2) := Matrix.of fun _ _ ↦ 1
  refine
    { Gs := emptyMat (b - a)
      G' := G'
      Gs_gen := by rw [TauCeti.LinearCode.isGeneratorMatrix_def, emptyMat_generatedBy, hS]
      Gp_gen := by
        rw [TauCeti.LinearCode.isGeneratorMatrix_def, fromRows_empty_generatedBy, hP]
        ext w
        simp only [Matrix.mem_generatedBy_iff, Submodule.mem_top, iff_true]
        refine ⟨fun _ ↦ w ⟨0, by omega⟩, ?_⟩
        ext j
        have hj : j = ⟨0, by omega⟩ := by ext; omega
        rw [hj]; simp [G', Matrix.vecMul, dotProduct]
      rows_linIndep := by
        refine linearIndependent_fromRows_empty _ ?_
        rw [Fintype.linearIndependent_iff]
        intro c hc r; fin_cases r
        simpa [G', Matrix.row] using congr_fun hc ⟨0, by omega⟩ }

private def mkZeroShortenedSplitBasis {n x z y k'' k' : ℕ}
    (C : LinearCode (ZMod 2) (Fin n)) (hxz : x ≤ z) (hzy : z ≤ y) (hy : y ≤ n)
    (hxz1 : z - x = 1) (hzy1 : y - z = 1)
    (hSL : shortenedSectionCode C x z (hzy.trans hy) = ⊥)
    (hPL : puncturedSectionCode C x z (hzy.trans hy) = ⊤)
    (hSR : shortenedSectionCode C z y hy = ⊥)
    (hPR : puncturedSectionCode C z y hy = ⊤)
    (G00 : Matrix (Fin k'') (Fin (z - x)) (ZMod 2))
    (G01 : Matrix (Fin k'') (Fin (y - z)) (ZMod 2))
    (G10 : Matrix (Fin k') (Fin (z - x)) (ZMod 2))
    (G11 : Matrix (Fin k') (Fin (y - z)) (ZMod 2))
    (hGs : (shortenedSectionCode C x y hy).IsGeneratorMatrix (concatCols hxz hzy G00 G01))
    (hGp : (puncturedSectionCode C x y hy).IsGeneratorMatrix
      (Matrix.fromRows (concatCols hxz hzy G00 G01) (concatCols hxz hzy G10 G11)))
    (hli : LinearIndependent (ZMod 2)
      (Matrix.fromRows (concatCols hxz hzy G00 G01) (concatCols hxz hzy G10 G11)).row) :
    SplitSectionBasis C hxz hzy hy 0 0 1 1 k'' k' := by
  let BL := mkZeroShortenedUnitBasis C (hzy.trans hy) hxz1 hSL hPL
  let BR := mkZeroShortenedUnitBasis C hy hzy1 hSR hPR
  let G0 := Matrix.fromRows (concatCols hxz hzy BL.Gs 0) (concatCols hxz hzy 0 BR.Gs)
  let e : ((Fin 0 ⊕ Fin 0) ⊕ Fin k'') ⊕ Fin k' ≃
      (Fin 0 ⊕ Fin 0) ⊕ (Fin k'' ⊕ Fin k') := Equiv.sumAssoc _ _ _
  have hrowP : (Matrix.fromRows (Matrix.fromRows G0 (concatCols hxz hzy G00 G01))
      (concatCols hxz hzy G10 G11)).row =
      (Matrix.fromRows G0 (Matrix.fromRows (concatCols hxz hzy G00 G01)
        (concatCols hxz hzy G10 G11))).row ∘ e := by
    ext idx c
    rcases idx with ((r | r) | r) | r <;> rfl
  refine
    { BL := BL
      BR := BR
      G00 := G00
      G01 := G01
      G10 := G10
      G11 := G11
      Gs_gen := by
        rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hGs ⊢
        rw [fromRows_empty_generatedBy, hGs]
      Gp_gen := by
        rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hGp ⊢
        rw [Matrix.generatedBy_eq_span_rows, hrowP, Set.range_comp, Equiv.range_eq_univ,
          Set.image_univ, ← Matrix.generatedBy_eq_span_rows, fromRows_empty_generatedBy, hGp]
      rows_linIndep := by
        change LinearIndependent (ZMod 2)
          (Matrix.fromRows (Matrix.fromRows G0 (concatCols hxz hzy G00 G01))
            (concatCols hxz hzy G10 G11)).row
        rw [hrowP]
        exact (linearIndependent_fromRows_empty G0 hli).comp e e.injective }

private lemma Ghat_Gtilde_of_kS_zero_unit
    {n x z y k'' k' : ℕ} {C : LinearCode (ZMod 2) (Fin n)}
    {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (B : SplitSectionBasis C hxz hzy hy 0 0 1 1 k'' k')
    (hL1 : B.BL.G' = Matrix.of fun _ _ ↦ 1)
    (hR1 : B.BR.G' = Matrix.of fun _ _ ↦ 1)
    (hxz1 : z - x = 1) (hzy1 : y - z = 1) :
    (∀ (r : Fin k'' ⊕ Fin k'),
      B.Ghat r 0 = (Matrix.fromRows B.G00 B.G10) r ⟨0, by omega⟩) ∧
    (∀ (r : Fin k'' ⊕ Fin k'),
      B.Gtilde r 0 = (Matrix.fromRows B.G01 B.G11) r ⟨0, by omega⟩) := by
  have hL : B.Ghat = Matrix.of (fun (r : Fin k'' ⊕ Fin k') (_ : Fin 1) ↦
      (Matrix.fromRows B.G00 B.G10) r ⟨0, by omega⟩) := by
    refine ((B.left_transition_unique (Matrix.of fun _ r ↦ Fin.elim0 r)
      (Matrix.of fun r _ ↦ (Matrix.fromRows B.G00 B.G10) r ⟨0, by omega⟩) ?_).2).symm
    intro w v; ext j
    have hj : j = ⟨0, by omega⟩ := by ext; omega
    subst hj; simp [hL1, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type]
  have hR : B.Gtilde = Matrix.of (fun (r : Fin k'' ⊕ Fin k') (_ : Fin 1) ↦
      (Matrix.fromRows B.G01 B.G11) r ⟨0, by omega⟩) := by
    refine ((B.right_transition_unique (Matrix.of fun _ r ↦ Fin.elim0 r)
      (Matrix.of fun r _ ↦ (Matrix.fromRows B.G01 B.G11) r ⟨0, by omega⟩) ?_).2).symm
    intro w v; ext j
    have hj : j = ⟨0, by omega⟩ := by ext; omega
    subst hj; simp [hR1, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type]
  exact ⟨fun r ↦ by rw [hL]; rfl, fun r ↦ by rw [hR]; rfl⟩

private def specialTrellis3WitnessGen : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  !![1, 0, 1, 0; 0, 1, 0, 1]

/-- Concrete $(4, 2)$ binary linear code spanned by $(1, 0, 1, 0)$ and $(0, 1, 0, 1)$, witnessing
repaired Special Trellis 3 on section $[0, 2)$ split at $z = 1$. -/
def specialTrellis3WitnessCode : LinearCode (ZMod 2) (Fin 4) :=
  specialTrellis3WitnessGen.generatedBy

private lemma mem_specialTrellis3WitnessCode_iff (c : Fin 4 → ZMod 2) :
    c ∈ specialTrellis3WitnessCode ↔ c 2 = c 0 ∧ c 3 = c 1 := by
  rw [specialTrellis3WitnessCode, Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨u, rfl⟩
    constructor <;> simp [specialTrellis3WitnessGen, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · rintro ⟨h2, h3⟩
    refine ⟨![c 0, c 1], ?_⟩
    ext j
    fin_cases j <;>
      simp [specialTrellis3WitnessGen, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h2, h3]

/-- Genuine `SplitSectionBasis` for `specialTrellis3WitnessCode` on `[0, 1, 2)` realizing the
repaired Special Trellis 3 parameters ($k' = 2, k'' = 0, \widehat{G} = (1, 0)^T, \widetilde{G} =
(0, 1)^T$). -/
def specialTrellis3WitnessBasis :
    SplitSectionBasis specialTrellis3WitnessCode
      (by decide : 0 ≤ 1) (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) 0 0 1 1 0 2 := by
  have hSL : shortenedSectionCode specialTrellis3WitnessCode 0 1 (by decide) = ⊥ := by
    ext w; rw [mem_shortenedSectionCode_iff, Submodule.mem_bot]
    refine ⟨?_, fun h ↦ h ▸ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl, fun _ ↦ rfl⟩⟩
    rintro ⟨c, hcC, hcOut, hw⟩
    rw [mem_specialTrellis3WitnessCode_iff] at hcC
    have hc2 : c 2 = 0 := hcOut 2 (by simp [mem_sectionSet_iff])
    ext j; have hj : j = ⟨0, by decide⟩ := by ext; omega
    rw [hj, ← hw ⟨0, by decide⟩]; change c 0 = 0; rw [← hcC.1, hc2]
  have hPL : puncturedSectionCode specialTrellis3WitnessCode 0 1 (by decide) = ⊤ := by
    ext w; simp only [mem_puncturedSectionCode_iff, Submodule.mem_top, iff_true]
    exact ⟨![w 0, 0, w 0, 0], by rw [mem_specialTrellis3WitnessCode_iff]; simp,
      fun j ↦ by fin_cases j; rfl⟩
  have hSR : shortenedSectionCode specialTrellis3WitnessCode 1 2 (by decide) = ⊥ := by
    ext w; rw [mem_shortenedSectionCode_iff, Submodule.mem_bot]
    refine ⟨?_, fun h ↦ h ▸ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl, fun _ ↦ rfl⟩⟩
    rintro ⟨c, hcC, hcOut, hw⟩
    rw [mem_specialTrellis3WitnessCode_iff] at hcC
    have hc3 : c 3 = 0 := hcOut 3 (by simp [mem_sectionSet_iff])
    ext j; have hj : j = ⟨0, by decide⟩ := by ext; omega
    rw [hj, ← hw ⟨0, by decide⟩]; change c 1 = 0; rw [← hcC.2, hc3]
  have hPR : puncturedSectionCode specialTrellis3WitnessCode 1 2 (by decide) = ⊤ := by
    ext w; simp only [mem_puncturedSectionCode_iff, Submodule.mem_top, iff_true]
    exact ⟨![0, w 0, 0, w 0], by rw [mem_specialTrellis3WitnessCode_iff]; simp,
      fun j ↦ by fin_cases j; rfl⟩
  have hS02 : shortenedSectionCode specialTrellis3WitnessCode 0 2 (by decide) = ⊥ := by
    ext w; rw [mem_shortenedSectionCode_iff, Submodule.mem_bot]
    refine ⟨?_, fun h ↦ h ▸ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl, fun _ ↦ rfl⟩⟩
    rintro ⟨c, hcC, hcOut, hw⟩
    rw [mem_specialTrellis3WitnessCode_iff] at hcC
    have hc2 : c 2 = 0 := hcOut 2 (by simp [mem_sectionSet_iff])
    have hc3 : c 3 = 0 := hcOut 3 (by simp [mem_sectionSet_iff])
    ext ⟨j, hj⟩
    rcases j with _ | _ | j
    · rw [← hw ⟨0, by decide⟩]; change c 0 = 0; rw [← hcC.1, hc2]
    · rw [← hw ⟨1, by decide⟩]; change c 1 = 0; rw [← hcC.2, hc3]
    · omega
  have hP02 : puncturedSectionCode specialTrellis3WitnessCode 0 2 (by decide) = ⊤ := by
    ext w; simp only [mem_puncturedSectionCode_iff, Submodule.mem_top, iff_true]
    exact ⟨![w 0, w 1, w 0, w 1], by rw [mem_specialTrellis3WitnessCode_iff]; simp,
      fun j ↦ by fin_cases j <;> rfl⟩
  let G00 : Matrix (Fin 0) (Fin 1) (ZMod 2) := emptyMat 1
  let G01 : Matrix (Fin 0) (Fin 1) (ZMod 2) := emptyMat 1
  let G10 : Matrix (Fin 2) (Fin 1) (ZMod 2) := !![1; 0]
  let G11 : Matrix (Fin 2) (Fin 1) (ZMod 2) := !![0; 1]
  have hG' : concatCols (by decide : 0 ≤ 1) (by decide : 1 ≤ 2) G10 G11 =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
    ext r c; rw [concatCols_apply]
    fin_cases r <;> fin_cases c <;>
      first
      | (rw [concatSectionWords_apply_lt _ _ _ _ _ (by decide)]; rfl)
      | (rw [concatSectionWords_apply_ge _ _ _ _ _ (by decide)]; rfl)
  refine mkZeroShortenedSplitBasis specialTrellis3WitnessCode (by decide) (by decide) (by decide)
    rfl rfl hSL hPL hSR hPR G00 G01 G10 G11 ?_ ?_ ?_
  · rw [TauCeti.LinearCode.isGeneratorMatrix_def, hS02]
    have h0 : concatCols (by decide : 0 ≤ 1) (by decide : 1 ≤ 2) G00 G01 = emptyMat 2 := by
      ext r; exact Fin.elim0 r
    rw [h0, emptyMat_generatedBy]
  · rw [TauCeti.LinearCode.isGeneratorMatrix_def, fromRows_empty_generatedBy, hG', hP02]
    ext w; simp only [Matrix.mem_generatedBy_iff, Submodule.mem_top, iff_true]
    exact ⟨w, by simp⟩
  · refine linearIndependent_fromRows_empty _ ?_
    rw [hG', Fintype.linearIndependent_iff]
    intro c hc r
    fin_cases r
    · simpa [Fin.sum_univ_two, Matrix.row] using congr_fun hc 0
    · simpa [Fin.sum_univ_two, Matrix.row] using congr_fun hc 1

/-- The witness `specialTrellis3WitnessBasis` satisfies the exact repaired Special Trellis 3
transition matrices $\widehat{G} = (1, 0)^T$ and $\widetilde{G} = (0, 1)^T$. -/
theorem specialTrellis3WitnessBasis_transitions :
    specialTrellis3WitnessBasis.Ghat (Sum.inr 0) 0 = 1 ∧
      specialTrellis3WitnessBasis.Ghat (Sum.inr 1) 0 = 0 ∧
      specialTrellis3WitnessBasis.Gtilde (Sum.inr 0) 0 = 0 ∧
      specialTrellis3WitnessBasis.Gtilde (Sum.inr 1) 0 = 1 := by
  have h := Ghat_Gtilde_of_kS_zero_unit specialTrellis3WitnessBasis rfl rfl rfl rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [specialTrellis3WitnessBasis, mkZeroShortenedSplitBasis] using h.1 (Sum.inr 0)
  · simpa [specialTrellis3WitnessBasis, mkZeroShortenedSplitBasis] using h.1 (Sum.inr 1)
  · simpa [specialTrellis3WitnessBasis, mkZeroShortenedSplitBasis] using h.2 (Sum.inr 0)
  · simpa [specialTrellis3WitnessBasis, mkZeroShortenedSplitBasis] using h.2 (Sum.inr 1)

private lemma cbtQ_of_kS_zero {n a b k' : ℕ} {C : LinearCode (ZMod 2) (Fin n)} {hb : b ≤ n}
    (B : SectionBasis C a b hb 0 k') (s : Fin n → ℝ) (v : Fin k' → ZMod 2) :
    B.cbtQ s v = sectionCorrelation hb (v ᵥ* B.G') s := by
  rw [SectionBasis.cbtQ_def, cosetMaxCorrelation_def]
  have hcoset : sectionCosetOfRep C hb (v ᵥ* B.G') = {v ᵥ* B.G'} := by
    rw [B.sectionCosetOfRep_eq_image]
    ext w
    simp only [mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨a', rfl⟩
      have ha' : a' ᵥ* B.Gs = 0 := by ext j; simp [Matrix.vecMul, dotProduct]
      rw [ha', zero_add]
    · rintro rfl
      refine ⟨Fin.elim0, ?_⟩
      have ha' : Fin.elim0 ᵥ* B.Gs = 0 := by ext j; simp [Matrix.vecMul, dotProduct]
      rw [ha', zero_add]
  have himg : (sectionCosetOfRep C hb (v ᵥ* B.G')).image
      (fun c ↦ sectionCorrelation hb c s) = {sectionCorrelation hb (v ᵥ* B.G') s} := by
    rw [hcoset, image_singleton]
  simp [himg]

/-- **Special Trellis 3 entry disproof (`rkp.tex:358`) on a genuine `LinearCode` witness**: on
`specialTrellis3WitnessBasis` with LLRs $s = (-1, -2, 0, 0)$ (so $a = -1, b = -2$), the four true
CBT values are $(-3, -1, 1, 3)$, whereas the literally printed tuple
$(a + b, b - a, -(b - a), -a) = (-3, -1, 1, 1)$ is not a constant shift of the true CBT table and
has the wrong maximum ($1 \ne 3$). -/
theorem specialTrellis3_literal_counterexample :
    let B := specialTrellis3WitnessBasis
    let s : Fin 4 → ℝ := ![-1, -2, 0, 0]
    let a := (B.BL.cbtQ s 0 - B.BL.cbtQ s (fun _ ↦ 1)) / 2
    let b := (B.BR.cbtQ s 0 - B.BR.cbtQ s (fun _ ↦ 1)) / 2
    a = -1 ∧ b = -2 ∧
      B.cbtQ s ![0, 0] = -3 ∧ B.cbtQ s ![1, 0] = -1 ∧
      B.cbtQ s ![0, 1] = 1 ∧ B.cbtQ s ![1, 1] = 3 ∧
      (¬ ∃ M : ℝ, B.cbtQ s ![0, 0] - M = a + b ∧ B.cbtQ s ![1, 1] - M = -a) ∧
      max (max (a + b) (b - a)) (max (-(b - a)) (-a)) ≠
        max (max (B.cbtQ s ![0, 0]) (B.cbtQ s ![1, 0]))
          (max (B.cbtQ s ![0, 1]) (B.cbtQ s ![1, 1])) := by
  intro B s a b
  have hL0 : B.BL.cbtQ s 0 = -1 := by
    rw [cbtQ_of_kS_zero, sectionCorrelation_def]
    simp [B, specialTrellis3WitnessBasis, mkZeroShortenedSplitBasis, mkZeroShortenedUnitBasis, s,
      Matrix.vecMul, dotProduct]
  have hL1 : B.BL.cbtQ s (fun _ ↦ 1) = 1 := by
    rw [cbtQ_of_kS_zero, sectionCorrelation_def]
    simp [B, specialTrellis3WitnessBasis, mkZeroShortenedSplitBasis, mkZeroShortenedUnitBasis, s,
      Matrix.vecMul, dotProduct]
  have hR0 : B.BR.cbtQ s 0 = -2 := by
    rw [cbtQ_of_kS_zero, sectionCorrelation_def]
    simp [B, specialTrellis3WitnessBasis, mkZeroShortenedSplitBasis, mkZeroShortenedUnitBasis, s,
      Matrix.vecMul, dotProduct]
  have hR1 : B.BR.cbtQ s (fun _ ↦ 1) = 2 := by
    rw [cbtQ_of_kS_zero, sectionCorrelation_def]
    simp [B, specialTrellis3WitnessBasis, mkZeroShortenedSplitBasis, mkZeroShortenedUnitBasis, s,
      Matrix.vecMul, dotProduct]
  have ha : a = -1 := by dsimp [a]; rw [hL0, hL1]; norm_num
  have hb : b = -2 := by dsimp [b]; rw [hR0, hR1]; norm_num
  have htr := specialTrellis3WitnessBasis_transitions
  have hrep := B.specialTrellis3_repaired_cbtQ_eq_shift htr.1 htr.2.1 htr.2.2.1 htr.2.2.2 s
  have hM0 : (B.BL.cbtQ s 0 + B.BL.cbtQ s (fun _ ↦ 1)) / 2 +
      (B.BR.cbtQ s 0 + B.BR.cbtQ s (fun _ ↦ 1)) / 2 = 0 := by
    rw [hL0, hL1, hR0, hR1]; norm_num
  have h00 : B.cbtQ s ![0, 0] = -3 := by linarith [hrep.1, hM0, ha, hb]
  have h10 : B.cbtQ s ![1, 0] = -1 := by linarith [hrep.2.1, hM0, ha, hb]
  have h01 : B.cbtQ s ![0, 1] = 1 := by linarith [hrep.2.2.1, hM0, ha, hb]
  have h11 : B.cbtQ s ![1, 1] = 3 := by linarith [hrep.2.2.2, hM0, ha, hb]
  refine ⟨ha, hb, h00, h10, h01, h11, ?_, ?_⟩
  · rintro ⟨M, h1, h2⟩; linarith
  · rw [ha, hb, h00, h10, h01, h11]; norm_num

/-! ### 6. Special Trellis 4 (all-ones row halves maximization via absolute values) -/

/-- Algebraic Special Trellis 4 identity: maximizing $(-1)^b F(w)$ over $(w, b) \in \alpha \times
\mathbb{F}_2$ reduces to maximizing $|F(w)|$ over $w \in \alpha$. -/
theorem specialTrellis4_abs_reduction {α : Type*} [Fintype α] [Nonempty α] (F : α → ℝ) :
    univMax (fun p : α × ZMod 2 ↦ bitSign p.2 * F p.1) = univMax (fun w : α ↦ |F w|) := by
  rw [univMax_prod (F := fun w b ↦ bitSign b * F w)]
  refine univMax_congr fun w ↦ ?_
  rw [univMax_zmod2, bitSign_zero, bitSign_one, one_mul, neg_one_mul]
  rcases le_total 0 (F w) with h | h
  · rw [abs_of_nonneg h, max_eq_left (by linarith)]
  · rw [abs_of_nonpos h, max_eq_right (by linarith)]

/-- **Special Trellis 4 directly on `LinearCode` cosets**: whenever the all-ones vector lies in
$s_{x,y}(C)$ and $\mathrm{span}\{\mathbf{1}\} \sqcup S_0 = s_{x,y}(C)$, maximizing correlation over
any section coset $c_{\mathrm{rep}} + s_{x,y}(C)$ reduces to maximizing
$|Q(c_{\mathrm{rep}} + u, r_x^{y-1})|$ over $u \in S_0$. -/
theorem cosetMaxCorrelation_eq_max_abs_of_allOnes_mem
    {n x y : ℕ} (C : LinearCode (ZMod 2) (Fin n)) (hy : y ≤ n)
    (h1 : (fun _ : Fin (y - x) ↦ (1 : ZMod 2)) ∈ shortenedSectionCode C x y hy)
    (S₀ : Submodule (ZMod 2) (Fin (y - x) → ZMod 2)) [Fintype S₀]
    (hdecomp : Submodule.span (ZMod 2) {fun _ : Fin (y - x) ↦ (1 : ZMod 2)} ⊔ S₀ =
      shortenedSectionCode C x y hy)
    (cRep : Fin (y - x) → ZMod 2) (s : Fin n → ℝ) :
    cosetMaxCorrelation hy (sectionCosetOfRep C hy cRep)
      (sectionCosetOfRep_nonempty C hy cRep) s =
      univMax fun u : S₀ ↦ |sectionCorrelation hy (cRep + u.1) s| := by
  have hS0_le : S₀ ≤ shortenedSectionCode C x y hy := hdecomp ▸ le_sup_right
  apply le_antisymm
  · rw [cosetMaxCorrelation_le_iff]
    intro c hc
    rw [mem_sectionCosetOfRep_iff, ← hdecomp, Submodule.mem_sup] at hc
    rcases hc with ⟨a, ha, u, hu, hcu⟩
    rw [Submodule.mem_span_singleton] at ha
    rcases ha with ⟨b, rfl⟩
    have hc_eq : c = (cRep + u) + b • (fun _ : Fin (y - x) ↦ (1 : ZMod 2)) := by
      rw [← sub_add_cancel c cRep, ← hcu]; abel
    rw [hc_eq]
    have hle : sectionCorrelation hy
        ((cRep + u) + b • (fun _ : Fin (y - x) ↦ (1 : ZMod 2))) s ≤
        |sectionCorrelation hy (cRep + u) s| := by
      rcases zmod2_cases b with rfl | rfl
      · simp [le_abs_self]
      · rw [one_smul, sectionCorrelation_add_ones]; exact neg_le_abs _
    exact hle.trans (le_univMax (fun u' : S₀ ↦ |sectionCorrelation hy (cRep + u'.1) s|) ⟨u, hu⟩)
  · rw [univMax_le_iff]
    intro u
    have hmem0 : cRep + u.1 ∈ sectionCosetOfRep C hy cRep := by
      rw [mem_sectionCosetOfRep_iff]; simpa using hS0_le u.2
    have hmem1 : (cRep + u.1) + (fun _ : Fin (y - x) ↦ (1 : ZMod 2)) ∈
        sectionCosetOfRep C hy cRep := by
      rw [mem_sectionCosetOfRep_iff]
      have hdiff : (cRep + u.1) + (fun _ : Fin (y - x) ↦ (1 : ZMod 2)) - cRep =
          u.1 + (fun _ : Fin (y - x) ↦ (1 : ZMod 2)) := by abel
      rw [hdiff]
      exact Submodule.add_mem _ (hS0_le u.2) h1
    have hle0 := sectionCorrelation_le_cosetMaxCorrelation hy _
      (sectionCosetOfRep_nonempty C hy cRep) s hmem0
    have hle1 := sectionCorrelation_le_cosetMaxCorrelation hy _
      (sectionCosetOfRep_nonempty C hy cRep) s hmem1
    rw [sectionCorrelation_add_ones] at hle1
    exact abs_le.mpr ⟨by linarith, hle0⟩

namespace SectionBasis

/-- When $k_S = 0$ and $g G'_{a,b} = \mathbf{1}$, shifting the CBT index by $g$ negates the CBT
entry: $T_{a,b}[a + g].q = -T_{a,b}[a].q$. -/
theorem cbtQ_add_allOnes_neg
    {n a b k' : ℕ} {C : LinearCode (ZMod 2) (Fin n)} {hb : b ≤ n}
    (B : SectionBasis C a b hb 0 k')
    (g : Fin k' → ZMod 2) (hg : g ᵥ* B.G' = fun _ ↦ 1)
    (s : Fin n → ℝ) (v : Fin k' → ZMod 2) :
    B.cbtQ s (v + g) = -B.cbtQ s v := by
  rw [cbtQ_of_kS_zero, cbtQ_of_kS_zero, Matrix.add_vecMul, hg, sectionCorrelation_add_ones]

end SectionBasis

namespace SplitSectionBasis

/-- **Special Trellis 4 on a `SplitSectionBasis` CBT merge**: when the left and right subsection
CBTs are antisymmetric under row $0$ of $\widehat{G}$ and $\widetilde{G}$, maximizing over
$w = (w_0, w_{\mathrm{tail}}) \in \mathbb{F}_2^{k_{\mathrm{rem}} + 1}$ halves to maximizing the
absolute value over $w_{\mathrm{tail}} \in \mathbb{F}_2^{k_{\mathrm{rem}}}$. -/
theorem specialTrellis4_cbtQ_abs_reduction
    {n x z y kSL kSR kCL kCR k_rem k' : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (B : SplitSectionBasis C hxz hzy hy kSL kSR kCL kCR (k_rem + 1) k')
    (s : Fin n → ℝ)
    (hAntiL : ∀ a : Fin kCL → ZMod 2, B.BL.cbtQ s (a + B.Ghat (Sum.inl 0)) = -B.BL.cbtQ s a)
    (hAntiR : ∀ b : Fin kCR → ZMod 2, B.BR.cbtQ s (b + B.Gtilde (Sum.inl 0)) = -B.BR.cbtQ s b)
    (v : Fin k' → ZMod 2) :
    B.cbtQ s v =
      univMax fun wTail : Fin k_rem → ZMod 2 ↦
        |B.BL.cbtQ s (B.leftCosetIdx (Fin.cons 0 wTail) v) +
          B.BR.cbtQ s (B.rightCosetIdx (Fin.cons 0 wTail) v)| := by
  rw [cbtMaxCorrelation_eq_max_add B s v]
  let e : (Fin k_rem → ZMod 2) × ZMod 2 ≃ (Fin (k_rem + 1) → ZMod 2) :=
    { toFun := fun p ↦ Fin.cons p.2 p.1
      invFun := fun w ↦ (Fin.tail w, w 0)
      left_inv := fun ⟨wTail, w0⟩ ↦ by ext <;> simp
      right_inv := fun w ↦ by simp }
  rw [← univMax_equiv e, ← specialTrellis4_abs_reduction]
  refine univMax_congr fun ⟨wTail, w0⟩ ↦ ?_
  have hcons : Fin.cons w0 wTail = Fin.cons (0 : ZMod 2) wTail + w0 • Pi.single 0 1 := by
    ext j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro i; simp
  have hsplit : Sum.elim (Fin.cons w0 wTail) v =
      Sum.elim (Fin.cons (0 : ZMod 2) wTail) v + w0 • Pi.single (Sum.inl 0) 1 := by
    ext idx
    rcases idx with r | r
    · simpa [Pi.single_apply] using congr_fun hcons r
    · simp
  have hL_shift : B.leftCosetIdx (Fin.cons w0 wTail) v =
      B.leftCosetIdx (Fin.cons 0 wTail) v + w0 • B.Ghat (Sum.inl 0) := by
    ext c
    simp only [SplitSectionBasis.leftCosetIdx_def, hsplit, Matrix.add_vecMul, Matrix.smul_vecMul,
      Matrix.single_vecMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    rfl
  have hR_shift : B.rightCosetIdx (Fin.cons w0 wTail) v =
      B.rightCosetIdx (Fin.cons 0 wTail) v + w0 • B.Gtilde (Sum.inl 0) := by
    ext c
    simp only [SplitSectionBasis.rightCosetIdx_def, hsplit, Matrix.add_vecMul, Matrix.smul_vecMul,
      Matrix.single_vecMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    rfl
  change B.BL.cbtQ s (B.leftCosetIdx (Fin.cons w0 wTail) v) +
      B.BR.cbtQ s (B.rightCosetIdx (Fin.cons w0 wTail) v) = _
  rw [hL_shift, hR_shift]
  rcases zmod2_cases w0 with rfl | rfl
  · simp
  · simp only [one_smul, bitSign_one, neg_one_mul]
    rw [hAntiL, hAntiR]; ring

/-- **Special Trellis 4 corollary for $k_{S,L} = k_{S,R} = 0$**: when row $0$ of $G''_{x,y}$ is the
all-ones vector and both subsections have trivial shortened code, subsection antisymmetry follows
automatically from `SectionBasis.cbtQ_add_allOnes_neg`, yielding the factor-of-2 absolute-value
reduction with zero extra antisymmetry assumptions. -/
theorem specialTrellis4_cbtQ_abs_reduction_of_kS_zero
    {n x z y kCL kCR k_rem k' : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} {hxz : x ≤ z} {hzy : z ≤ y} {hy : y ≤ n}
    (B : SplitSectionBasis C hxz hzy hy 0 0 kCL kCR (k_rem + 1) k')
    (hrow0 : B.G''.row 0 = fun _ ↦ 1)
    (s : Fin n → ℝ) (v : Fin k' → ZMod 2) :
    B.cbtQ s v =
      univMax fun wTail : Fin k_rem → ZMod 2 ↦
        |B.BL.cbtQ s (B.leftCosetIdx (Fin.cons 0 wTail) v) +
          B.BR.cbtQ s (B.rightCosetIdx (Fin.cons 0 wTail) v)| := by
  have hsel : Sum.elim (Pi.single (0 : Fin (k_rem + 1)) (1 : ZMod 2)) (0 : Fin k' → ZMod 2) =
      Pi.single (Sum.inl 0) 1 := by
    ext idx; cases idx <;> simp [Pi.single_apply]
  have hG''0 : B.G''.row 0 = concatSectionWords hxz hzy (B.G00.row 0) (B.G01.row 0) := by
    rw [SplitSectionBasis.G''_def]; exact concatCols_row hxz hzy B.G00 B.G01 0
  have hG00_one : B.G00.row 0 = fun _ ↦ 1 := by
    ext j
    have hj := congr_fun (hG''0.symm.trans hrow0) ⟨j.val, by omega⟩
    rw [concatSectionWords_apply_lt hxz hzy _ _ ⟨j.val, by omega⟩ j.isLt] at hj
    exact hj
  have hG01_one : B.G01.row 0 = fun _ ↦ 1 := by
    ext j
    have hnotlt : ¬ ((z - x) + j.val < z - x) := by omega
    have hj := congr_fun (hG''0.symm.trans hrow0) ⟨(z - x) + j.val, by omega⟩
    rw [concatSectionWords_apply_ge hxz hzy _ _ ⟨(z - x) + j.val, by omega⟩ hnotlt] at hj
    have hidx : (⟨(z - x) + j.val - (z - x), by omega⟩ : Fin (y - z)) = j := by ext; dsimp; omega
    rwa [hidx] at hj
  have hL_one : B.Ghat (Sum.inl 0) ᵥ* B.BL.G' = fun _ ↦ 1 := by
    have h := B.left_transition_eq (Pi.single 0 1) 0
    rw [hsel] at h
    have hGs0 : (Pi.single (Sum.inl (0 : Fin (k_rem + 1))) (1 : ZMod 2) ᵥ* B.Ahat) ᵥ* B.BL.Gs =
        0 := by ext j; simp [Matrix.vecMul, dotProduct]
    rw [hGs0, zero_add] at h
    have h' : B.Ghat.row (Sum.inl 0) ᵥ* B.BL.G' = B.G00.row 0 := by
      simpa [Matrix.single_vecMul] using h
    exact h'.trans hG00_one
  have hR_one : B.Gtilde (Sum.inl 0) ᵥ* B.BR.G' = fun _ ↦ 1 := by
    have h := B.right_transition_eq (Pi.single 0 1) 0
    rw [hsel] at h
    have hGs0 : (Pi.single (Sum.inl (0 : Fin (k_rem + 1))) (1 : ZMod 2) ᵥ* B.Btilde) ᵥ* B.BR.Gs =
        0 := by ext j; simp [Matrix.vecMul, dotProduct]
    rw [hGs0, zero_add] at h
    have h' : B.Gtilde.row (Sum.inl 0) ᵥ* B.BR.G' = B.G01.row 0 := by
      simpa [Matrix.single_vecMul] using h
    exact h'.trans hG01_one
  exact B.specialTrellis4_cbtQ_abs_reduction s
    (fun a ↦ B.BL.cbtQ_add_allOnes_neg (B.Ghat (Sum.inl 0)) hL_one s a)
    (fun b ↦ B.BR.cbtQ_add_allOnes_neg (B.Gtilde (Sum.inl 0)) hR_one s b) v

end SplitSectionBasis

/-! ### 7. Non-vacuity witnesses on Arikan $F_2$ extended kernel codes -/

private lemma mem_arikanPhase0_iff (c : Fin 3 → ZMod 2) :
    c ∈ extendedKernelCode arikanKernel 0 (by decide) ↔ c 0 = c 1 + c 2 := by
  rw [mem_extendedKernelCode_iff, extendedGeneratorMatrix_arikanKernel_zero]
  constructor
  · rintro ⟨a, rfl⟩; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
  · intro hc
    refine ⟨![c 2, c 1], ?_⟩
    ext j; fin_cases j
    · simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, add_comm] using hc.symm
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    · simp [Matrix.vecMul, dotProduct]

private lemma mem_arikanPhase1_iff (c : Fin 3 → ZMod 2) :
    c ∈ extendedKernelCode arikanKernel 1 (by decide) ↔ c 0 = c 2 ∧ c 1 = c 2 := by
  rw [mem_extendedKernelCode_iff, extendedGeneratorMatrix_arikanKernel_one]
  constructor
  · rintro ⟨a, rfl⟩; simp [Matrix.vecMul, dotProduct]
  · rintro ⟨h0, h1⟩
    refine ⟨fun _ ↦ c 2, ?_⟩
    ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, h0, h1]

private lemma arikanPhase0_shortened_01 :
    shortenedSectionCode (extendedKernelCode arikanKernel 0 (by decide)) 0 1 (by decide) = ⊥ := by
  ext w; rw [mem_shortenedSectionCode_iff, Submodule.mem_bot]
  refine ⟨?_, fun h ↦ h ▸ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl, fun _ ↦ rfl⟩⟩
  rintro ⟨c, hcC, hcOut, hw⟩; rw [mem_arikanPhase0_iff] at hcC
  have hc1 : c 1 = 0 := hcOut 1 (by simp [mem_sectionSet_iff])
  have hc2 : c 2 = 0 := hcOut 2 (by simp [mem_sectionSet_iff])
  ext j; have hj : j = ⟨0, by decide⟩ := by ext; omega
  rw [hj, ← hw ⟨0, by decide⟩]; change c 0 = 0; rw [hcC, hc1, hc2, add_zero]

private lemma arikanPhase0_shortened_12 :
    shortenedSectionCode (extendedKernelCode arikanKernel 0 (by decide)) 1 2 (by decide) = ⊥ := by
  ext w; rw [mem_shortenedSectionCode_iff, Submodule.mem_bot]
  refine ⟨?_, fun h ↦ h ▸ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl, fun _ ↦ rfl⟩⟩
  rintro ⟨c, hcC, hcOut, hw⟩; rw [mem_arikanPhase0_iff] at hcC
  have hc0 : c 0 = 0 := hcOut 0 (by simp [mem_sectionSet_iff])
  have hc2 : c 2 = 0 := hcOut 2 (by simp [mem_sectionSet_iff])
  ext j; have hj : j = ⟨0, by decide⟩ := by ext; omega
  rw [hj, ← hw ⟨0, by decide⟩]; change c 1 = 0; rw [hc0, hc2, add_zero] at hcC; exact hcC.symm

private lemma arikanPhase1_shortened_01 :
    shortenedSectionCode (extendedKernelCode arikanKernel 1 (by decide)) 0 1 (by decide) = ⊥ := by
  ext w; rw [mem_shortenedSectionCode_iff, Submodule.mem_bot]
  refine ⟨?_, fun h ↦ h ▸ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl, fun _ ↦ rfl⟩⟩
  rintro ⟨c, hcC, hcOut, hw⟩; rw [mem_arikanPhase1_iff] at hcC
  have hc2 : c 2 = 0 := hcOut 2 (by simp [mem_sectionSet_iff])
  ext j; have hj : j = ⟨0, by decide⟩ := by ext; omega
  rw [hj, ← hw ⟨0, by decide⟩]; change c 0 = 0; rw [hcC.1, hc2]

private lemma arikanPhase1_shortened_12 :
    shortenedSectionCode (extendedKernelCode arikanKernel 1 (by decide)) 1 2 (by decide) = ⊥ := by
  ext w; rw [mem_shortenedSectionCode_iff, Submodule.mem_bot]
  refine ⟨?_, fun h ↦ h ▸ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl, fun _ ↦ rfl⟩⟩
  rintro ⟨c, hcC, hcOut, hw⟩; rw [mem_arikanPhase1_iff] at hcC
  have hc2 : c 2 = 0 := hcOut 2 (by simp [mem_sectionSet_iff])
  ext j; have hj : j = ⟨0, by decide⟩ := by ext; omega
  rw [hj, ← hw ⟨0, by decide⟩]; change c 1 = 0; rw [hcC.2, hc2]

/-- Genuine `SplitSectionBasis` for the phase-0 extended kernel code $\overline{\mathcal{C}}^{(0)}$
of Arikan's kernel $F_2$ on section $[0, 2)$ split at $z = 1$ ($k_{S,L} = k_{S,R} = 0$,
$k_{C,L} = k_{C,R} = 1$, $k'' = 1$, $k' = 1$, satisfying both Special Trellis 1 and Special
Trellis 4). -/
def arikanPhase0SplitBasis :
    SplitSectionBasis (extendedKernelCode arikanKernel 0 (by decide))
      (by decide : 0 ≤ 1) (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) 0 0 1 1 1 1 := by
  have hPL : puncturedSectionCode (extendedKernelCode arikanKernel 0 (by decide)) 0 1 (by decide) =
      ⊤ := by
    ext w; simp only [mem_puncturedSectionCode_iff, Submodule.mem_top, iff_true]
    exact ⟨![w 0, 0, w 0], by rw [mem_arikanPhase0_iff]; simp, fun j ↦ by fin_cases j; rfl⟩
  have hPR : puncturedSectionCode (extendedKernelCode arikanKernel 0 (by decide)) 1 2 (by decide) =
      ⊤ := by
    ext w; simp only [mem_puncturedSectionCode_iff, Submodule.mem_top, iff_true]
    exact ⟨![0, w 0, w 0], by rw [mem_arikanPhase0_iff]; simpa using (zmod2_add_self (w 0)).symm,
      fun j ↦ by fin_cases j; rfl⟩
  let G00 : Matrix (Fin 1) (Fin 1) (ZMod 2) := !![1]
  let G01 : Matrix (Fin 1) (Fin 1) (ZMod 2) := !![1]
  let G10 : Matrix (Fin 1) (Fin 1) (ZMod 2) := !![0]
  let G11 : Matrix (Fin 1) (Fin 1) (ZMod 2) := !![1]
  have hG'' : concatCols (by decide : 0 ≤ 1) (by decide : 1 ≤ 2) G00 G01 =
      Matrix.of (fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ZMod 2)) := by
    ext r c; rw [concatCols_apply]; fin_cases r; fin_cases c
    · rw [concatSectionWords_apply_lt _ _ _ _ _ (by decide)]; rfl
    · rw [concatSectionWords_apply_ge _ _ _ _ _ (by decide)]; rfl
  have hG' : concatCols (by decide : 0 ≤ 1) (by decide : 1 ≤ 2) G10 G11 = !![0, 1] := by
    ext r c; rw [concatCols_apply]; fin_cases r; fin_cases c
    · rw [concatSectionWords_apply_lt _ _ _ _ _ (by decide)]; rfl
    · rw [concatSectionWords_apply_ge _ _ _ _ _ (by decide)]; rfl
  refine mkZeroShortenedSplitBasis (extendedKernelCode arikanKernel 0 (by decide))
    (by decide) (by decide) (by decide) rfl rfl arikanPhase0_shortened_01 hPL
    arikanPhase0_shortened_12 hPR G00 G01 G10 G11 ?_ ?_ ?_
  · rw [TauCeti.LinearCode.isGeneratorMatrix_def, hG'']
    ext w; rw [Matrix.mem_generatedBy_iff, mem_shortenedSectionCode_iff]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨![u 0, u 0, 0], by rw [mem_arikanPhase0_iff]; simp, ?_, ?_⟩
      · intro i hi; fin_cases i <;> simp [mem_sectionSet_iff] at hi ⊢
      · intro j; fin_cases j <;> simp [Matrix.vecMul, dotProduct]
    · rintro ⟨c, hcC, hcOut, hw⟩
      rw [mem_arikanPhase0_iff] at hcC
      have hc2 : c 2 = 0 := hcOut 2 (by simp [mem_sectionSet_iff])
      have h01 : c 0 = c 1 := by rw [hcC, hc2, add_zero]
      refine ⟨fun _ ↦ w 0, ?_⟩
      ext ⟨j, hj⟩
      rcases j with _ | _ | j
      · simp [Matrix.vecMul, dotProduct]
      · simp only [Matrix.vecMul, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Matrix.of_apply, mul_one]
        change w ⟨0, by decide⟩ = w ⟨1, by decide⟩
        rw [← hw ⟨0, by decide⟩, ← hw ⟨1, by decide⟩]
        exact h01
      · omega
  · rw [TauCeti.LinearCode.isGeneratorMatrix_def, hG'', hG']
    ext w; rw [Matrix.mem_generatedBy_iff, mem_puncturedSectionCode_iff]
    constructor
    · rintro ⟨_, _⟩
      refine ⟨![w 0, w 1, w 0 + w 1], ?_, fun j ↦ by fin_cases j <;> rfl⟩
      rw [mem_arikanPhase0_iff]
      calc w 0 = w 0 + (w 1 + w 1) := by rw [zmod2_add_self, add_zero]
        _ = w 1 + (w 0 + w 1) := by ring
    · rintro ⟨_, _, _⟩
      refine ⟨Sum.elim (fun _ ↦ w 0) (fun _ ↦ w 0 + w 1), ?_⟩
      ext ⟨j, hj⟩
      rcases j with _ | _ | j
      · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
      · simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply, mul_one]
        have h1 : (![![(0 : ZMod 2), 1]]) 0 1 = 1 := rfl
        change w 0 + (w 0 + w 1) * (![![(0 : ZMod 2), 1]]) 0 1 = w 1
        rw [h1, mul_one]
        calc w 0 + (w 0 + w 1) = (w 0 + w 0) + w 1 := by ring
          _ = w 1 := by rw [zmod2_add_self, zero_add]
      · omega
  · rw [hG'', hG', Fintype.linearIndependent_iff]
    intro c hc idx
    have h0 := congr_fun hc 0
    have h1 := congr_fun hc 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fintype.sum_sum_type,
      Matrix.row, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply, mul_one] at h0 h1
    have hm0 : (![![(0 : ZMod 2), 1]]) 0 0 = 0 := rfl
    have hm1 : (![![(0 : ZMod 2), 1]]) 0 1 = 1 := rfl
    rw [hm0, mul_zero, add_zero] at h0
    rw [hm1, mul_one, h0, zero_add] at h1
    rcases idx with r | r <;> fin_cases r
    · exact h0
    · exact h1

/-- `arikanPhase0SplitBasis` satisfies both the Special Trellis 1 transition-matrix pattern and
the Special Trellis 4 all-ones row condition. -/
theorem arikanPhase0SplitBasis_specialTrellis1_and_4 :
    arikanPhase0SplitBasis.Ghat (Sum.inl 0) 0 = 1 ∧
      arikanPhase0SplitBasis.Ghat (Sum.inr 0) 0 = 0 ∧
      arikanPhase0SplitBasis.Gtilde (Sum.inl 0) 0 = 1 ∧
      arikanPhase0SplitBasis.Gtilde (Sum.inr 0) 0 = 1 ∧
      arikanPhase0SplitBasis.G''.row 0 = fun _ ↦ 1 := by
  have h := Ghat_Gtilde_of_kS_zero_unit arikanPhase0SplitBasis rfl rfl rfl rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [arikanPhase0SplitBasis, mkZeroShortenedSplitBasis] using h.1 (Sum.inl 0)
  · simpa [arikanPhase0SplitBasis, mkZeroShortenedSplitBasis] using h.1 (Sum.inr 0)
  · simpa [arikanPhase0SplitBasis, mkZeroShortenedSplitBasis] using h.2 (Sum.inl 0)
  · simpa [arikanPhase0SplitBasis, mkZeroShortenedSplitBasis] using h.2 (Sum.inr 0)
  · ext j
    rw [SplitSectionBasis.G''_def, Matrix.row, concatCols_apply]
    fin_cases j
    · rw [concatSectionWords_apply_lt _ _ _ _ _ (by decide)]; rfl
    · rw [concatSectionWords_apply_ge _ _ _ _ _ (by decide)]; rfl

/-- Genuine `SplitSectionBasis` for the phase-1 extended kernel code $\overline{\mathcal{C}}^{(1)}$
of Arikan's kernel $F_2$ on section $[0, 2)$ split at $z = 1$ ($k_{S,L} = k_{S,R} = 0$,
$k_{C,L} = k_{C,R} = 1$, $k'' = 0$, $k' = 1$, satisfying Special Trellis 2). -/
def arikanPhase1SplitBasis :
    SplitSectionBasis (extendedKernelCode arikanKernel 1 (by decide))
      (by decide : 0 ≤ 1) (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) 0 0 1 1 0 1 := by
  have hPL : puncturedSectionCode (extendedKernelCode arikanKernel 1 (by decide)) 0 1 (by decide) =
      ⊤ := by
    ext w; simp only [mem_puncturedSectionCode_iff, Submodule.mem_top, iff_true]
    exact ⟨![w 0, w 0, w 0], by rw [mem_arikanPhase1_iff]; simp, fun j ↦ by fin_cases j; rfl⟩
  have hPR : puncturedSectionCode (extendedKernelCode arikanKernel 1 (by decide)) 1 2 (by decide) =
      ⊤ := by
    ext w; simp only [mem_puncturedSectionCode_iff, Submodule.mem_top, iff_true]
    exact ⟨![w 0, w 0, w 0], by rw [mem_arikanPhase1_iff]; simp, fun j ↦ by fin_cases j; rfl⟩
  have hS02 : shortenedSectionCode (extendedKernelCode arikanKernel 1 (by decide)) 0 2
      (by decide) = ⊥ := by
    ext w; rw [mem_shortenedSectionCode_iff, Submodule.mem_bot]
    refine ⟨?_, fun h ↦ h ▸ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl, fun _ ↦ rfl⟩⟩
    rintro ⟨c, hcC, hcOut, hw⟩; rw [mem_arikanPhase1_iff] at hcC
    have hc2 : c 2 = 0 := hcOut 2 (by simp [mem_sectionSet_iff])
    ext ⟨j, hj⟩
    rcases j with _ | _ | j
    · rw [← hw ⟨0, by decide⟩]; change c 0 = 0; rw [hcC.1, hc2]
    · rw [← hw ⟨1, by decide⟩]; change c 1 = 0; rw [hcC.2, hc2]
    · omega
  let G00 : Matrix (Fin 0) (Fin 1) (ZMod 2) := emptyMat 1
  let G01 : Matrix (Fin 0) (Fin 1) (ZMod 2) := emptyMat 1
  let G10 : Matrix (Fin 1) (Fin 1) (ZMod 2) := !![1]
  let G11 : Matrix (Fin 1) (Fin 1) (ZMod 2) := !![1]
  have hG' : concatCols (by decide : 0 ≤ 1) (by decide : 1 ≤ 2) G10 G11 =
      Matrix.of (fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ZMod 2)) := by
    ext r c; rw [concatCols_apply]; fin_cases r; fin_cases c
    · rw [concatSectionWords_apply_lt _ _ _ _ _ (by decide)]; rfl
    · rw [concatSectionWords_apply_ge _ _ _ _ _ (by decide)]; rfl
  refine mkZeroShortenedSplitBasis (extendedKernelCode arikanKernel 1 (by decide))
    (by decide) (by decide) (by decide) rfl rfl arikanPhase1_shortened_01 hPL
    arikanPhase1_shortened_12 hPR G00 G01 G10 G11 ?_ ?_ ?_
  · rw [TauCeti.LinearCode.isGeneratorMatrix_def, hS02]
    have h0 : concatCols (by decide : 0 ≤ 1) (by decide : 1 ≤ 2) G00 G01 = emptyMat 2 := by
      ext r; exact Fin.elim0 r
    rw [h0, emptyMat_generatedBy]
  · rw [TauCeti.LinearCode.isGeneratorMatrix_def, fromRows_empty_generatedBy, hG']
    ext w; rw [Matrix.mem_generatedBy_iff, mem_puncturedSectionCode_iff]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨![u 0, u 0, u 0], by rw [mem_arikanPhase1_iff]; simp,
        fun j ↦ by fin_cases j <;> simp [Matrix.vecMul, dotProduct]⟩
    · rintro ⟨c, hcC, hw⟩
      rw [mem_arikanPhase1_iff] at hcC
      refine ⟨fun _ ↦ c 2, ?_⟩
      ext ⟨j, hj⟩
      rcases j with _ | _ | j
      · rw [← hw ⟨0, by decide⟩]; change ((fun _ ↦ c 2) ᵥ* _) 0 = c 0
        simpa [Matrix.vecMul, dotProduct] using hcC.1.symm
      · rw [← hw ⟨1, by decide⟩]; change ((fun _ ↦ c 2) ᵥ* _) 1 = c 1
        simpa [Matrix.vecMul, dotProduct] using hcC.2.symm
      · omega
  · refine linearIndependent_fromRows_empty _ ?_
    rw [hG', Fintype.linearIndependent_iff]
    intro c hc r; fin_cases r
    simpa [Matrix.row] using congr_fun hc 0

/-- `arikanPhase1SplitBasis` satisfies the Special Trellis 2 transition-matrix pattern
$\widehat{G} = \widetilde{G} = (1)$. -/
theorem arikanPhase1SplitBasis_specialTrellis2 :
    arikanPhase1SplitBasis.Ghat (Sum.inr 0) 0 = 1 ∧
      arikanPhase1SplitBasis.Gtilde (Sum.inr 0) 0 = 1 := by
  have h := Ghat_Gtilde_of_kS_zero_unit arikanPhase1SplitBasis rfl rfl rfl rfl
  exact ⟨by simpa [arikanPhase1SplitBasis, mkZeroShortenedSplitBasis] using h.1 (Sum.inr 0),
    by simpa [arikanPhase1SplitBasis, mkZeroShortenedSplitBasis] using h.2 (Sum.inr 0)⟩

/-- **Non-vacuity of Lemma 2 on Arikan $F_2$ extended kernel codes**: instantiating
`lemma2_extendedKernelCode_subtree_reduction` on `arikanPhase0SplitBasis` ($i_0 = 0$) and
`arikanPhase1SplitBasis` ($i = 1$) confirms that all hypotheses hold jointly on genuine extended
kernel codes and that the phase-1 CBT equals a subtree root of the phase-0 maximization forest. -/
theorem arikan_lemma2_nonvacuity (s : Fin 3 → ℝ) (vBar : Fin 1 → ZMod 2) :
    let hp := puncturedSectionCode_extendedKernelCode_antitone
      arikanKernel (by decide : 0 ≤ 1) (by decide : 1 ≤ 2) (by decide : 2 ≤ 2)
    arikanPhase1SplitBasis.cbtQ s vBar =
      maxForestSubtreeQ arikanPhase0SplitBasis (k_lo := 0) (k_hi := 1) rfl s
        (subforestWHi hp arikanPhase0SplitBasis arikanPhase1SplitBasis rfl vBar)
        (subforestTreeIdx hp arikanPhase0SplitBasis arikanPhase1SplitBasis vBar) :=
  lemma2_extendedKernelCode_subtree_reduction arikanKernel
    (by decide : 0 ≤ 1) (by decide : 1 ≤ 2) (by decide : 0 ≤ 1) (by decide : 1 ≤ 2)
    (by decide : 2 ≤ 2)
    (arikanPhase1_shortened_01.trans arikanPhase0_shortened_01.symm)
    (arikanPhase1_shortened_12.trans arikanPhase0_shortened_12.symm)
    arikanPhase0SplitBasis arikanPhase1SplitBasis rfl (fun r ↦ Fin.elim0 r) s vBar

end Papers.arxiv_2101_08081

end
