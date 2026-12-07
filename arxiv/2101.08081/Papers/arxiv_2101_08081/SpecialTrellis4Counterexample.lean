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

public import Papers.arxiv_2101_08081.SpecialTrellises

/-!
# Counterexample to Special Trellis 4 (Section III-B.3)

This module constructs a genuine non-singular $6 \times 6$ polarization kernel $K$ and its phase-3
extended kernel code $\overline{\mathcal{C}}^{(3)} \le \mathbb{F}_2^7$, together with a valid
block-partitioned generator basis (`SplitSectionBasis`) on section $[0, 6)$ split at $z = 3$
($k_{S,L} = 1, k_{S,R} = 0, k_{C,L} = k_{C,R} = 2, k'' = 1, k' = 1$), proving that Special
Trellis 4 (`rkp.tex:359`, `arXiv:2101.08081v2`) fails in general when subsection shortened codes
are nontrivial ($k_{S,L} > 0$), even up to arbitrary input/output constant shifts or arbitrary
post-processing functions. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.08081».specialTrellis4CounterexampleKernel`: non-singular $6 \times 6$
  binary polarization kernel $K$.
- `Papers.«arxiv-2101.08081».isUnit_specialTrellis4CounterexampleKernel`: invertibility (`IsUnit`)
  of `specialTrellis4CounterexampleKernel`.
- `Papers.«arxiv-2101.08081».specialTrellis4CounterexampleBasis`: genuine `SplitSectionBasis` of
  $\overline{\mathcal{C}}^{(3)}$ on $[0, 6)$ split at $z = 3$ with $G_{0,6}'' = (1,1,1,1,1,1)$.
- `Papers.«arxiv-2101.08081».specialTrellis4_literal_counterexample`: counterexample showing
  `B.G''.row 0 = fun _ ↦ 1` and `B.Gs.row (Sum.inr 0) = fun _ ↦ 1` hold while the Special Trellis 4
  absolute-value reduction fails even up to arbitrary input/output shifts or arbitrary scalar
  functions.

## Source correspondence

- Section III-B.3, item 4 (`rkp.tex:359`, `arXiv:2101.08081v2`):
  `specialTrellis4CounterexampleKernel`, `isUnit_specialTrellis4CounterexampleKernel`,
  `specialTrellis4CounterexampleBasis`, `specialTrellis4_literal_counterexample`
-/

public section

noncomputable section

namespace Papers.arxiv_2101_08081

open Matrix BigOperators Finset
open TauCeti (LinearCode)

private lemma zmod2_cases' (b : ZMod 2) : b = 0 ∨ b = 1 := by
  decide +revert

private lemma zmod2_add_self' (b : ZMod 2) : b + b = 0 := by
  decide +revert

private lemma univMax_fin1_zmod2' (f : (Fin 1 → ZMod 2) → ℝ) :
    univMax f = max (f 0) (f (fun _ ↦ 1)) := by
  apply le_antisymm
  · rw [univMax_le_iff]
    intro w
    rcases zmod2_cases' (w 0) with h0 | h1
    · have hw : w = 0 := by ext i; fin_cases i; exact h0
      rw [hw]; exact le_max_left _ _
    · have hw : w = fun _ ↦ 1 := by ext i; fin_cases i; exact h1
      rw [hw]; exact le_max_right _ _
  · exact max_le (le_univMax f 0) (le_univMax f (fun _ ↦ 1))

private lemma concatCols_apply_eq {r x z y : ℕ} (hxz : x ≤ z) (hzy : z ≤ y)
    (A : Matrix (Fin r) (Fin (z - x)) (ZMod 2))
    (B : Matrix (Fin r) (Fin (y - z)) (ZMod 2)) (i : Fin r) (j : Fin (y - x)) :
    concatCols hxz hzy A B i j = concatSectionWords hxz hzy (A.row i) (B.row i) j := by
  have h := congr_fun (vecMul_concatCols hxz hzy A B (Pi.single i 1)) j
  simpa [Matrix.single_vecMul, Matrix.row] using h

/-- Non-singular $6 \times 6$ binary polarization kernel $K$ witnessing the failure of Special
Trellis 4 when a subsection shortened code is nontrivial ($k_{S,L} = 1$). -/
def specialTrellis4CounterexampleKernel : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  !![0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1;
     1, 0, 0, 1, 0, 0;
     1, 1, 0, 0, 0, 0;
     1, 1, 1, 1, 1, 1]

private def st4KernelInv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  !![1, 0, 0, 1, 0, 0;
     1, 0, 0, 1, 1, 0;
     1, 1, 1, 0, 1, 1;
     1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0]

/-- `specialTrellis4CounterexampleKernel` is invertible (`IsUnit`) over $\mathbb{F}_2$. -/
theorem isUnit_specialTrellis4CounterexampleKernel :
    IsUnit specialTrellis4CounterexampleKernel :=
  ⟨⟨specialTrellis4CounterexampleKernel, st4KernelInv, by decide, by decide⟩, rfl⟩

private lemma st4_extGen_eq :
    extendedGeneratorMatrix specialTrellis4CounterexampleKernel 3 (by decide) =
      !![1, 0, 0, 1, 0, 0, 1;
         1, 1, 0, 0, 0, 0, 0;
         1, 1, 1, 1, 1, 1, 0] := by
  ext r c
  fin_cases c
  · rw [extendedGeneratorMatrix_apply_lt _ _ _ _ _ (by decide)]; fin_cases r <;> rfl
  · rw [extendedGeneratorMatrix_apply_lt _ _ _ _ _ (by decide)]; fin_cases r <;> rfl
  · rw [extendedGeneratorMatrix_apply_lt _ _ _ _ _ (by decide)]; fin_cases r <;> rfl
  · rw [extendedGeneratorMatrix_apply_lt _ _ _ _ _ (by decide)]; fin_cases r <;> rfl
  · rw [extendedGeneratorMatrix_apply_lt _ _ _ _ _ (by decide)]; fin_cases r <;> rfl
  · rw [extendedGeneratorMatrix_apply_lt _ _ _ _ _ (by decide)]; fin_cases r <;> rfl
  · change extendedGeneratorMatrix specialTrellis4CounterexampleKernel 3
        (by decide) r (Fin.last 6) = _
    rw [extendedGeneratorMatrix_apply_last]; fin_cases r <;> rfl

private lemma mem_st4Code_iff (c : Fin 7 → ZMod 2) :
    c ∈ extendedKernelCode specialTrellis4CounterexampleKernel 3 (by decide) ↔
      c 0 = c 1 + c 6 ∧ c 2 = c 4 ∧ c 3 = c 4 + c 6 ∧ c 5 = c 4 := by
  rw [mem_extendedKernelCode_iff, st4_extGen_eq]
  constructor
  · rintro ⟨a, rfl⟩
    have ha : ∀ j : Fin 7, (a ᵥ* !![(1 : ZMod 2), 0, 0, 1, 0, 0, 1; 1, 1, 0, 0, 0, 0, 0;
        1, 1, 1, 1, 1, 1, 0]) j =
        a 0 * !![1, 0, 0, 1, 0, 0, 1; 1, 1, 0, 0, 0, 0, 0; 1, 1, 1, 1, 1, 1, 0] 0 j +
        a 1 * !![1, 0, 0, 1, 0, 0, 1; 1, 1, 0, 0, 0, 0, 0; 1, 1, 1, 1, 1, 1, 0] 1 j +
        a 2 * !![1, 0, 0, 1, 0, 0, 1; 1, 1, 0, 0, 0, 0, 0; 1, 1, 1, 1, 1, 1, 0] 2 j := by
      intro j; rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    simp_rw [ha]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change a 0 * 1 + a 1 * 1 + a 2 * 1 =
        (a 0 * 0 + a 1 * 1 + a 2 * 1) + (a 0 * 1 + a 1 * 0 + a 2 * 0); ring
    · change a 0 * 0 + a 1 * 0 + a 2 * 1 = a 0 * 0 + a 1 * 0 + a 2 * 1; rfl
    · change a 0 * 1 + a 1 * 0 + a 2 * 1 =
        (a 0 * 0 + a 1 * 0 + a 2 * 1) + (a 0 * 1 + a 1 * 0 + a 2 * 0); ring
    · change a 0 * 0 + a 1 * 0 + a 2 * 1 = a 0 * 0 + a 1 * 0 + a 2 * 1; rfl
  · rintro ⟨h0, h2, h3, h5⟩
    refine ⟨![c 6, c 1 + c 4, c 4], ?_⟩
    ext j
    have hj : (![c 6, c 1 + c 4, c 4] ᵥ* !![(1 : ZMod 2), 0, 0, 1, 0, 0, 1; 1, 1, 0, 0, 0, 0, 0;
        1, 1, 1, 1, 1, 1, 0]) j =
        c 6 * !![1, 0, 0, 1, 0, 0, 1; 1, 1, 0, 0, 0, 0, 0; 1, 1, 1, 1, 1, 1, 0] 0 j +
        (c 1 + c 4) * !![1, 0, 0, 1, 0, 0, 1; 1, 1, 0, 0, 0, 0, 0; 1, 1, 1, 1, 1, 1, 0] 1 j +
        c 4 * !![1, 0, 0, 1, 0, 0, 1; 1, 1, 0, 0, 0, 0, 0; 1, 1, 1, 1, 1, 1, 0] 2 j := by
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]; rfl
    rw [hj]
    fin_cases j
    · change c 6 * 1 + (c 1 + c 4) * 1 + c 4 * 1 = c 0
      calc c 6 * 1 + (c 1 + c 4) * 1 + c 4 * 1
            = c 1 + (c 4 + c 4) + c 6 := by ring
          _ = c 0 := by rw [zmod2_add_self', add_zero, h0]
    · change c 6 * 0 + (c 1 + c 4) * 1 + c 4 * 1 = c 1
      calc c 6 * 0 + (c 1 + c 4) * 1 + c 4 * 1
            = c 1 + (c 4 + c 4) := by ring
          _ = c 1 := by rw [zmod2_add_self', add_zero]
    · change c 6 * 0 + (c 1 + c 4) * 0 + c 4 * 1 = c 2
      rw [h2]; ring
    · change c 6 * 1 + (c 1 + c 4) * 0 + c 4 * 1 = c 3
      rw [h3]; ring
    · change c 6 * 0 + (c 1 + c 4) * 0 + c 4 * 1 = c 4
      ring
    · change c 6 * 0 + (c 1 + c 4) * 0 + c 4 * 1 = c 5
      rw [h5]; ring
    · change c 6 * 1 + (c 1 + c 4) * 0 + c 4 * 0 = c 6
      ring

private def st4LeftBasis :
    SectionBasis (extendedKernelCode specialTrellis4CounterexampleKernel 3 (by decide))
      0 3 (by decide) 1 2 where
  Gs := !![1, 1, 0]
  G' := !![1, 1, 1; 1, 0, 0]
  Gs_gen := by
    rw [LinearCode.isGeneratorMatrix_def]
    ext w
    rw [Matrix.mem_generatedBy_iff, mem_shortenedSectionCode_iff]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨![u 0, u 0, 0, 0, 0, 0, 0], ?_, ?_, ?_⟩
      · rw [mem_st4Code_iff]; simp
      · intro i hi; fin_cases i <;> simp [mem_sectionSet_iff] at hi ⊢
      · intro j; fin_cases j <;> simp [Matrix.vecMul, dotProduct]
    · rintro ⟨c, hcC, hcOut, hw⟩
      rw [mem_st4Code_iff] at hcC
      have hc4 : c 4 = 0 := hcOut 4 (by simp [mem_sectionSet_iff])
      have hc6 : c 6 = 0 := hcOut 6 (by simp [mem_sectionSet_iff])
      have h01 : c 0 = c 1 := by rw [hcC.1, hc6, add_zero]
      have hc2 : c 2 = 0 := by rw [hcC.2.1, hc4]
      refine ⟨fun _ ↦ c 1, ?_⟩
      ext j
      fin_cases j <;> simp [Matrix.vecMul, dotProduct, ← hw _, h01, hc2]
  Gp_gen := by
    rw [LinearCode.isGeneratorMatrix_def]
    ext w
    rw [Matrix.mem_generatedBy_iff, mem_puncturedSectionCode_iff]
    constructor
    · rintro ⟨_, _⟩
      refine ⟨![w 0, w 1, w 2, w 0 + w 1 + w 2, w 2, w 2, w 0 + w 1], ?_,
        fun j ↦ by fin_cases j <;> rfl⟩
      rw [mem_st4Code_iff]
      refine ⟨?_, rfl, ?_, rfl⟩
      · calc w 0 = w 0 + (w 1 + w 1) := by rw [zmod2_add_self', add_zero]
          _ = w 1 + (w 0 + w 1) := by ring
      · change w 0 + w 1 + w 2 = w 2 + (w 0 + w 1); ring
    · rintro ⟨_, _, _⟩
      refine ⟨Sum.elim (fun _ ↦ w 1 + w 2) ![w 2, w 0 + w 1], ?_⟩
      ext j
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_two,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]
      fin_cases j
      · change (w 1 + w 2) * 1 + (w 2 * 1 + (w 0 + w 1) * 1) = w 0
        calc (w 1 + w 2) * 1 + (w 2 * 1 + (w 0 + w 1) * 1)
              = w 0 + (w 1 + w 1) + (w 2 + w 2) := by ring
            _ = w 0 := by simp [zmod2_add_self']
      · change (w 1 + w 2) * 1 + (w 2 * 1 + (w 0 + w 1) * 0) = w 1
        calc (w 1 + w 2) * 1 + (w 2 * 1 + (w 0 + w 1) * 0)
              = w 1 + (w 2 + w 2) := by ring
            _ = w 1 := by simp [zmod2_add_self']
      · change (w 1 + w 2) * 0 + (w 2 * 1 + (w 0 + w 1) * 0) = w 2
        ring
  rows_linIndep := by
    rw [Fintype.linearIndependent_iff]
    intro u hu r
    have h0 := congr_fun hu 0
    have h1 := congr_fun hu 1
    have h2' := congr_fun hu 2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fintype.sum_sum_type,
      Matrix.row, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, mul_one, mul_zero,
      add_zero] at h0 h1 h2'
    have h2 : u (Sum.inr 0) = 0 := by
      change u (Sum.inl 0) * 0 + (u (Sum.inr 0) * 1 + u (Sum.inr 1) * 0) = 0 at h2'
      simpa using h2'
    have hL : u (Sum.inl 0) = 0 := by
      rw [h2, add_zero] at h1; exact h1
    have hR1 : u (Sum.inr 1) = 0 := by
      rw [hL, h2, zero_add, zero_add] at h0; exact h0
    rcases r with r | r <;> fin_cases r
    · exact hL
    · exact h2
    · exact hR1

private def st4RightBasis :
    SectionBasis (extendedKernelCode specialTrellis4CounterexampleKernel 3 (by decide))
      3 6 (by decide) 0 2 where
  Gs := Matrix.of fun r _ ↦ Fin.elim0 r
  G' := !![1, 1, 1; 1, 0, 0]
  Gs_gen := by
    rw [LinearCode.isGeneratorMatrix_def]
    ext w
    rw [Matrix.mem_generatedBy_iff, mem_shortenedSectionCode_iff]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl, fun j ↦ ?_⟩
      simp [Matrix.vecMul, dotProduct]
    · rintro ⟨c, hcC, hcOut, hw⟩
      rw [mem_st4Code_iff] at hcC
      have hc2 : c 2 = 0 := hcOut 2 (by simp [mem_sectionSet_iff])
      have hc6 : c 6 = 0 := hcOut 6 (by simp [mem_sectionSet_iff])
      have hc4 : c 4 = 0 := hc2 ▸ hcC.2.1.symm
      have hc3 : c 3 = 0 := by rw [hcC.2.2.1, hc4, hc6, add_zero]
      have hc5 : c 5 = 0 := by rw [hcC.2.2.2, hc4]
      refine ⟨Fin.elim0, ?_⟩
      ext j
      fin_cases j <;> simp [Matrix.vecMul, dotProduct, ← hw _, hc3, hc4, hc5]
  Gp_gen := by
    rw [LinearCode.isGeneratorMatrix_def]
    ext w
    rw [Matrix.mem_generatedBy_iff, mem_puncturedSectionCode_iff]
    constructor
    · rintro ⟨u, rfl⟩
      let b0 := u (Sum.inr 0)
      let b1 := u (Sum.inr 1)
      refine ⟨![b0 + b1, b0, b0, b0 + b1, b0, b0, b1], ?_, fun j ↦ ?_⟩
      · rw [mem_st4Code_iff]; exact ⟨rfl, rfl, rfl, rfl⟩
      · fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
          Fin.sum_univ_two, b0, b1]
    · rintro ⟨c, hcC, hw⟩
      rw [mem_st4Code_iff] at hcC
      refine ⟨Sum.elim Fin.elim0 ![c 4, c 6], ?_⟩
      ext j
      fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, ← hw _, hcC.2.2.1, hcC.2.2.2, add_comm]
  rows_linIndep := by
    rw [Fintype.linearIndependent_iff]
    intro u hu r
    have h0 := congr_fun hu 0
    have h1 := congr_fun hu 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fintype.sum_sum_type,
      Fintype.sum_empty, zero_add, Matrix.row, Matrix.fromRows_apply_inr, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      add_zero] at h0 h1
    have hR1 : u (Sum.inr 1) = 0 := by rw [h1, zero_add] at h0; exact h0
    rcases r with r | r
    · exact Fin.elim0 r
    · fin_cases r; exacts [h1, hR1]

private lemma st4_concat_GsL :
    concatCols (by decide : 0 ≤ 3) (by decide : 3 ≤ 6) st4LeftBasis.Gs 0 =
      !![1, 1, 0, 0, 0, 0] := by
  ext r c; rw [concatCols_apply_eq]; fin_cases r; fin_cases c <;>
    first
    | (rw [concatSectionWords_apply_lt _ _ _ _ _ (by decide)]; rfl)
    | (rw [concatSectionWords_apply_ge _ _ _ _ _ (by decide)]; rfl)

private lemma st4_concat_G'' :
    concatCols (by decide : 0 ≤ 3) (by decide : 3 ≤ 6)
      (!![1, 1, 1] : Matrix (Fin 1) (Fin 3) (ZMod 2)) !![1, 1, 1] =
      !![1, 1, 1, 1, 1, 1] := by
  ext r c; rw [concatCols_apply_eq]; fin_cases r; fin_cases c <;>
    first
    | (rw [concatSectionWords_apply_lt _ _ _ _ _ (by decide)]; rfl)
    | (rw [concatSectionWords_apply_ge _ _ _ _ _ (by decide)]; rfl)

private lemma st4_concat_G' :
    concatCols (by decide : 0 ≤ 3) (by decide : 3 ≤ 6)
      (!![1, 0, 0] : Matrix (Fin 1) (Fin 3) (ZMod 2)) !![1, 0, 0] =
      !![1, 0, 0, 1, 0, 0] := by
  ext r c; rw [concatCols_apply_eq]; fin_cases r; fin_cases c <;>
    first
    | (rw [concatSectionWords_apply_lt _ _ _ _ _ (by decide)]; rfl)
    | (rw [concatSectionWords_apply_ge _ _ _ _ _ (by decide)]; rfl)

/-- Genuine `SplitSectionBasis` of $\overline{\mathcal{C}}^{(3)}$ on section $[0, 6)$ split at
$z = 3$ ($k_{S,L} = 1, k_{S,R} = 0, k_{C,L} = k_{C,R} = 2, k'' = 1, k' = 1$), with an all-ones row
in $G''_{0,6}$. -/
def specialTrellis4CounterexampleBasis :
    SplitSectionBasis (extendedKernelCode specialTrellis4CounterexampleKernel 3 (by decide))
      (by decide : 0 ≤ 3) (by decide : 3 ≤ 6) (by decide : 6 ≤ 7) 1 0 2 2 1 1 where
  BL := st4LeftBasis
  BR := st4RightBasis
  G00 := !![1, 1, 1]
  G01 := !![1, 1, 1]
  G10 := !![1, 0, 0]
  G11 := !![1, 0, 0]
  Gs_gen := by
    rw [LinearCode.isGeneratorMatrix_def, st4_concat_GsL, st4_concat_G'']
    ext w
    rw [Matrix.mem_generatedBy_iff, mem_shortenedSectionCode_iff]
    constructor
    · rintro ⟨u, rfl⟩
      let u0 := u (Sum.inl (Sum.inl 0))
      let u1 := u (Sum.inr 0)
      refine ⟨![u0 + u1, u0 + u1, u1, u1, u1, u1, 0], ?_, ?_, ?_⟩
      · rw [mem_st4Code_iff]; simp
      · intro i hi; fin_cases i <;> simp [mem_sectionSet_iff] at hi ⊢
      · intro j; fin_cases j <;>
          simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, u0, u1]
    · rintro ⟨c, hcC, hcOut, hw⟩
      rw [mem_st4Code_iff] at hcC
      have hc6 : c 6 = 0 := hcOut 6 (by simp [mem_sectionSet_iff])
      have h01 : c 0 = c 1 := by rw [hcC.1, hc6, add_zero]
      have h34 : c 3 = c 4 := by rw [hcC.2.2.1, hc6, add_zero]
      refine ⟨Sum.elim (Sum.elim (fun _ ↦ c 1 + c 4) Fin.elim0) (fun _ ↦ c 4), ?_⟩
      ext j
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_empty, add_zero,
        Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, ← hw j]
      fin_cases j
      · change (c 1 + c 4) * 1 + c 4 * 1 = c 0
        calc (c 1 + c 4) * 1 + c 4 * 1 = c 1 + (c 4 + c 4) := by ring
          _ = c 0 := by rw [zmod2_add_self', add_zero, h01]
      · change (c 1 + c 4) * 1 + c 4 * 1 = c 1
        calc (c 1 + c 4) * 1 + c 4 * 1 = c 1 + (c 4 + c 4) := by ring
          _ = c 1 := by rw [zmod2_add_self', add_zero]
      · change (c 1 + c 4) * 0 + c 4 * 1 = c 2
        rw [mul_zero, zero_add, mul_one]; exact hcC.2.1.symm
      · change (c 1 + c 4) * 0 + c 4 * 1 = c 3
        rw [mul_zero, zero_add, mul_one]; exact h34.symm
      · change (c 1 + c 4) * 0 + c 4 * 1 = c 4
        rw [mul_zero, zero_add, mul_one]
      · change (c 1 + c 4) * 0 + c 4 * 1 = c 5
        rw [mul_zero, zero_add, mul_one]; exact hcC.2.2.2.symm
  Gp_gen := by
    rw [LinearCode.isGeneratorMatrix_def, st4_concat_GsL, st4_concat_G'', st4_concat_G']
    ext w
    rw [Matrix.mem_generatedBy_iff, mem_puncturedSectionCode_iff]
    constructor
    · rintro ⟨u, rfl⟩
      let u0 := u (Sum.inl (Sum.inl (Sum.inl 0)))
      let u1 := u (Sum.inl (Sum.inr 0))
      let u2 := u (Sum.inr 0)
      refine ⟨![u0 + u1 + u2, u0 + u1, u1, u1 + u2, u1, u1, u2], ?_, fun j ↦ ?_⟩
      · rw [mem_st4Code_iff]; exact ⟨rfl, rfl, rfl, rfl⟩
      · fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, u0, u1, u2]
    · rintro ⟨c, hcC, hw⟩
      rw [mem_st4Code_iff] at hcC
      refine ⟨Sum.elim (Sum.elim (Sum.elim (fun _ ↦ c 1 + c 4) Fin.elim0)
        (fun _ ↦ c 4)) (fun _ ↦ c 6), ?_⟩
      ext j
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_empty, add_zero,
        Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, ← hw j]
      fin_cases j
      · change (c 1 + c 4) * 1 + c 4 * 1 + c 6 * 1 = c 0
        calc (c 1 + c 4) * 1 + c 4 * 1 + c 6 * 1 = c 1 + (c 4 + c 4) + c 6 := by ring
          _ = c 0 := by rw [zmod2_add_self', add_zero, hcC.1]
      · change (c 1 + c 4) * 1 + c 4 * 1 + c 6 * 0 = c 1
        calc (c 1 + c 4) * 1 + c 4 * 1 + c 6 * 0 = c 1 + (c 4 + c 4) := by ring
          _ = c 1 := by rw [zmod2_add_self', add_zero]
      · change (c 1 + c 4) * 0 + c 4 * 1 + c 6 * 0 = c 2
        rw [mul_zero, zero_add, mul_one, mul_zero, add_zero]; exact hcC.2.1.symm
      · change (c 1 + c 4) * 0 + c 4 * 1 + c 6 * 1 = c 3
        rw [mul_zero, zero_add, mul_one, mul_one]; exact hcC.2.2.1.symm
      · change (c 1 + c 4) * 0 + c 4 * 1 + c 6 * 0 = c 4
        rw [mul_zero, zero_add, mul_one, mul_zero, add_zero]
      · change (c 1 + c 4) * 0 + c 4 * 1 + c 6 * 0 = c 5
        rw [mul_zero, zero_add, mul_one, mul_zero, add_zero]; exact hcC.2.2.2.symm
  rows_linIndep := by
    rw [st4_concat_GsL, st4_concat_G'', st4_concat_G', Fintype.linearIndependent_iff]
    intro u hu r
    have h0 : u (Sum.inl (Sum.inl (Sum.inl 0))) + u (Sum.inl (Sum.inr 0)) + u (Sum.inr 0) = 0 := by
      have h := congr_fun hu 0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fintype.sum_sum_type,
        Fintype.sum_empty, add_zero, Matrix.row, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton] at h
      change u (Sum.inl (Sum.inl (Sum.inl 0))) * 1 + u (Sum.inl (Sum.inr 0)) * 1 +
          u (Sum.inr 0) * 1 = 0 at h
      simpa using h
    have h1 : u (Sum.inl (Sum.inl (Sum.inl 0))) + u (Sum.inl (Sum.inr 0)) = 0 := by
      have h := congr_fun hu 1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fintype.sum_sum_type,
        Fintype.sum_empty, add_zero, Matrix.row, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton] at h
      change u (Sum.inl (Sum.inl (Sum.inl 0))) * 1 + u (Sum.inl (Sum.inr 0)) * 1 +
          u (Sum.inr 0) * 0 = 0 at h
      simpa using h
    have h2 : u (Sum.inl (Sum.inr 0)) = 0 := by
      have h := congr_fun hu 2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fintype.sum_sum_type,
        Fintype.sum_empty, add_zero, Matrix.row, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton] at h
      change u (Sum.inl (Sum.inl (Sum.inl 0))) * 0 + u (Sum.inl (Sum.inr 0)) * 1 +
          u (Sum.inr 0) * 0 = 0 at h
      simpa using h
    have hu0 : u (Sum.inl (Sum.inl (Sum.inl 0))) = 0 := by
      rw [h2, add_zero] at h1; exact h1
    have hu2 : u (Sum.inr 0) = 0 := by
      rw [hu0, h2, zero_add, zero_add] at h0; exact h0
    rcases r with ((r | r) | r) | r
    · fin_cases r; exact hu0
    · exact Fin.elim0 r
    · fin_cases r; exact h2
    · fin_cases r; exact hu2

private lemma st4_leftCosetIdx_eq (w v : Fin 1 → ZMod 2) :
    specialTrellis4CounterexampleBasis.leftCosetIdx w v = ![w 0, v 0] := by
  let Ghat0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) (ZMod 2) :=
    Matrix.of fun r c ↦ match r, c with
      | Sum.inl _, 0 => 1
      | Sum.inr _, 1 => 1
      | _, _ => 0
  have huniq : (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) (ZMod 2)) =
      specialTrellis4CounterexampleBasis.Ahat ∧
      Ghat0 = specialTrellis4CounterexampleBasis.Ghat := by
    refine specialTrellis4CounterexampleBasis.left_transition_unique 0 Ghat0 fun w' v' ↦ ?_
    ext j
    fin_cases j <;> simp [specialTrellis4CounterexampleBasis, st4LeftBasis, Ghat0,
      Matrix.vecMul, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.vecHead]
  rw [SplitSectionBasis.leftCosetIdx_def, ← huniq.2]
  ext j
  fin_cases j <;> simp [Ghat0, Matrix.vecMul, dotProduct, Fintype.sum_sum_type]

private lemma st4_rightCosetIdx_eq (w v : Fin 1 → ZMod 2) :
    specialTrellis4CounterexampleBasis.rightCosetIdx w v = ![w 0, v 0] := by
  let Btilde0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 0) (ZMod 2) := Matrix.of fun _ r ↦ Fin.elim0 r
  let Gtilde0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 2) (ZMod 2) :=
    Matrix.of fun r c ↦ match r, c with
      | Sum.inl _, 0 => 1
      | Sum.inr _, 1 => 1
      | _, _ => 0
  have huniq : Btilde0 = specialTrellis4CounterexampleBasis.Btilde ∧
      Gtilde0 = specialTrellis4CounterexampleBasis.Gtilde := by
    refine specialTrellis4CounterexampleBasis.right_transition_unique Btilde0 Gtilde0 fun w' v' ↦ ?_
    ext j
    fin_cases j <;> simp [specialTrellis4CounterexampleBasis, st4RightBasis, Gtilde0,
      Matrix.vecMul, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.vecHead]
  rw [SplitSectionBasis.rightCosetIdx_def, ← huniq.2]
  ext j
  fin_cases j <;> simp [Gtilde0, Matrix.vecMul, dotProduct, Fintype.sum_sum_type]

private lemma st4_cbtQ_L (s : Fin 7 → ℝ) (x : Fin 2 → ZMod 2) :
    st4LeftBasis.cbtQ s x =
      max (sectionCorrelation (by decide) (x ᵥ* st4LeftBasis.G') s)
        (sectionCorrelation (by decide) ((fun _ ↦ 1) ᵥ* st4LeftBasis.Gs + x ᵥ* st4LeftBasis.G')
          s) := by
  rw [SectionBasis.cbtQ_def]
  apply le_antisymm
  · rw [cosetMaxCorrelation_le_iff]
    intro c hc
    rw [st4LeftBasis.sectionCosetOfRep_eq_image, mem_image] at hc
    rcases hc with ⟨a', _, rfl⟩
    rcases zmod2_cases' (a' 0) with h0 | h1
    · have ha : a' = 0 := by ext r; fin_cases r; exact h0
      rw [ha, Matrix.zero_vecMul, zero_add]; exact le_max_left _ _
    · have ha : a' = fun _ ↦ 1 := by ext r; fin_cases r; exact h1
      rw [ha]; exact le_max_right _ _
  · refine max_le ?_ ?_
    · have hmem : x ᵥ* st4LeftBasis.G' ∈
          sectionCosetOfRep (extendedKernelCode specialTrellis4CounterexampleKernel 3 (by decide))
            (by decide : 3 ≤ 7) (x ᵥ* st4LeftBasis.G') :=
        self_mem_sectionCosetOfRep _ (by decide : 3 ≤ 7) _
      exact sectionCorrelation_le_cosetMaxCorrelation (by decide) _ _ s hmem
    · have hmem : (fun _ ↦ 1) ᵥ* st4LeftBasis.Gs + x ᵥ* st4LeftBasis.G' ∈
          sectionCosetOfRep (extendedKernelCode specialTrellis4CounterexampleKernel 3 (by decide))
            (by decide : 3 ≤ 7) (x ᵥ* st4LeftBasis.G') := by
        rw [st4LeftBasis.sectionCosetOfRep_eq_image, mem_image]
        exact ⟨fun _ ↦ 1, mem_univ _, rfl⟩
      exact sectionCorrelation_le_cosetMaxCorrelation (by decide) _ _ s hmem

private lemma st4_cbtQ_R (s : Fin 7 → ℝ) (x : Fin 2 → ZMod 2) :
    st4RightBasis.cbtQ s x = sectionCorrelation (by decide) (x ᵥ* st4RightBasis.G') s := by
  rw [SectionBasis.cbtQ_def]
  apply le_antisymm
  · rw [cosetMaxCorrelation_le_iff]
    intro c hc
    rw [st4RightBasis.sectionCosetOfRep_eq_image, mem_image] at hc
    rcases hc with ⟨a', _, rfl⟩
    have ha : a' ᵥ* st4RightBasis.Gs = 0 := by ext j; simp [Matrix.vecMul, dotProduct]
    rw [ha, zero_add]
  · exact sectionCorrelation_le_cosetMaxCorrelation (by decide) _ _ s
      (self_mem_sectionCosetOfRep _ (by decide) _)

/-- **Counterexample to Special Trellis 4 (`rkp.tex:359`, `arXiv:2101.08081v2`)**:
on `specialTrellis4CounterexampleBasis` (where $k_{S,L} = 1 > 0$) and LLRs
$s = (1, 1, -2, -1, 0, 0, 0)$, the all-ones row hypothesis holds literally in both $G''_{0,6}$
(`B.G''.row 0 = fun _ ↦ 1`) and $G^{(s)}_{0,6}$ (`B.Gs.row (Sum.inr 0) = fun _ ↦ 1`), yet the
$w = (0)$ subsection sums equal $-1$ for both $v = (0)$ and $v = (1)$ while the true merged CBT
entries are $5$ and $1$, ruling out any absolute-value reduction (even with arbitrary input/output
shifts or arbitrary scalar functions). -/
theorem specialTrellis4_literal_counterexample :
    let B := specialTrellis4CounterexampleBasis
    let s : Fin 7 → ℝ := ![1, 1, -2, -1, 0, 0, 0]
    B.G''.row 0 = (fun _ ↦ 1) ∧
      B.Gs.row (Sum.inr 0) = (fun _ ↦ 1) ∧
      (B.cbtQ s ![0] = 5 ∧ B.cbtQ s ![1] = 1) ∧
      B.BL.cbtQ s (B.leftCosetIdx ![0] ![0]) +
        B.BR.cbtQ s (B.rightCosetIdx ![0] ![0]) = -1 ∧
      B.BL.cbtQ s (B.leftCosetIdx ![0] ![1]) +
        B.BR.cbtQ s (B.rightCosetIdx ![0] ![1]) = -1 ∧
      (¬ ∃ (C M : ℝ),
        |B.BL.cbtQ s (B.leftCosetIdx ![0] ![0]) +
            B.BR.cbtQ s (B.rightCosetIdx ![0] ![0]) - C| = B.cbtQ s ![0] - M ∧
          |B.BL.cbtQ s (B.leftCosetIdx ![0] ![1]) +
            B.BR.cbtQ s (B.rightCosetIdx ![0] ![1]) - C| = B.cbtQ s ![1] - M) ∧
      (∀ (f : ℝ → ℝ) (M : ℝ),
        ¬ (f (B.BL.cbtQ s (B.leftCosetIdx ![0] ![0]) +
              B.BR.cbtQ s (B.rightCosetIdx ![0] ![0])) = B.cbtQ s ![0] - M ∧
            f (B.BL.cbtQ s (B.leftCosetIdx ![0] ![1]) +
              B.BR.cbtQ s (B.rightCosetIdx ![0] ![1])) = B.cbtQ s ![1] - M)) := by
  intro B s
  have hrow0 : B.G''.row 0 = fun _ ↦ 1 := by
    ext j
    rw [SplitSectionBasis.G''_def, Matrix.row_apply, concatCols_apply_eq]
    fin_cases j
    · rw [concatSectionWords_apply_lt _ _ _ _ _ (by decide)]; rfl
    · rw [concatSectionWords_apply_lt _ _ _ _ _ (by decide)]; rfl
    · rw [concatSectionWords_apply_lt _ _ _ _ _ (by decide)]; rfl
    · rw [concatSectionWords_apply_ge _ _ _ _ _ (by decide)]; rfl
    · rw [concatSectionWords_apply_ge _ _ _ _ _ (by decide)]; rfl
    · rw [concatSectionWords_apply_ge _ _ _ _ _ (by decide)]; rfl
  have hGsRow : B.Gs.row (Sum.inr 0) = fun _ ↦ 1 := by
    have hEq : B.Gs.row (Sum.inr 0) = B.G''.row 0 := by
      ext j; simp [SplitSectionBasis.Gs_def, Matrix.row]
    exact hEq.trans hrow0
  have hcorrL : ∀ w : Fin 3 → ZMod 2,
      sectionCorrelation (x := 0) (by decide : 3 ≤ 7) w s =
        bitSign (w 0) * s 0 + bitSign (w 1) * s 1 + bitSign (w 2) * s 2 := by
    intro w
    rw [sectionCorrelation_def]
    exact Fin.sum_univ_three (fun j : Fin 3 ↦ bitSign (w j) * s ⟨0 + j.val, by omega⟩)
  have hcorrR : ∀ w : Fin 3 → ZMod 2,
      sectionCorrelation (x := 3) (by decide : 6 ≤ 7) w s =
        bitSign (w 0) * s 3 + bitSign (w 1) * s 4 + bitSign (w 2) * s 5 := by
    intro w
    rw [sectionCorrelation_def]
    exact Fin.sum_univ_three (fun j : Fin 3 ↦ bitSign (w j) * s ⟨3 + j.val, by omega⟩)
  have hL00 : B.BL.cbtQ s ![0, 0] = 0 := by
    change st4LeftBasis.cbtQ s ![0, 0] = 0
    have hv1 : (![0, 0] : Fin 2 → ZMod 2) ᵥ* st4LeftBasis.G' = ![0, 0, 0] := by decide
    have hv2 : (fun _ : Fin 1 ↦ (1 : ZMod 2)) ᵥ* st4LeftBasis.Gs +
        (![0, 0] : Fin 2 → ZMod 2) ᵥ* st4LeftBasis.G' = ![1, 1, 0] := by decide
    rw [st4_cbtQ_L, hv2, hv1, hcorrL, hcorrL]
    norm_num [s, bitSign_def]
  have hL10 : B.BL.cbtQ s ![1, 0] = 4 := by
    change st4LeftBasis.cbtQ s ![1, 0] = 4
    have hv1 : (![1, 0] : Fin 2 → ZMod 2) ᵥ* st4LeftBasis.G' = ![1, 1, 1] := by decide
    have hv2 : (fun _ : Fin 1 ↦ (1 : ZMod 2)) ᵥ* st4LeftBasis.Gs +
        (![1, 0] : Fin 2 → ZMod 2) ᵥ* st4LeftBasis.G' = ![0, 0, 1] := by decide
    rw [st4_cbtQ_L, hv2, hv1, hcorrL, hcorrL]
    norm_num [s, bitSign_def]
  have hL01 : B.BL.cbtQ s ![0, 1] = -2 := by
    change st4LeftBasis.cbtQ s ![0, 1] = -2
    have hv1 : (![0, 1] : Fin 2 → ZMod 2) ᵥ* st4LeftBasis.G' = ![1, 0, 0] := by decide
    have hv2 : (fun _ : Fin 1 ↦ (1 : ZMod 2)) ᵥ* st4LeftBasis.Gs +
        (![0, 1] : Fin 2 → ZMod 2) ᵥ* st4LeftBasis.G' = ![0, 1, 0] := by decide
    rw [st4_cbtQ_L, hv2, hv1, hcorrL, hcorrL]
    norm_num [s, bitSign_def]
  have hL11 : B.BL.cbtQ s ![1, 1] = 2 := by
    change st4LeftBasis.cbtQ s ![1, 1] = 2
    have hv1 : (![1, 1] : Fin 2 → ZMod 2) ᵥ* st4LeftBasis.G' = ![0, 1, 1] := by decide
    have hv2 : (fun _ : Fin 1 ↦ (1 : ZMod 2)) ᵥ* st4LeftBasis.Gs +
        (![1, 1] : Fin 2 → ZMod 2) ᵥ* st4LeftBasis.G' = ![1, 0, 1] := by decide
    rw [st4_cbtQ_L, hv2, hv1, hcorrL, hcorrL]
    norm_num [s, bitSign_def]
  have hR00 : B.BR.cbtQ s ![0, 0] = -1 := by
    change st4RightBasis.cbtQ s ![0, 0] = -1
    have hv1 : (![0, 0] : Fin 2 → ZMod 2) ᵥ* st4RightBasis.G' = ![0, 0, 0] := by decide
    rw [st4_cbtQ_R, hv1, hcorrR]
    norm_num [s, bitSign_def]
  have hR10 : B.BR.cbtQ s ![1, 0] = 1 := by
    change st4RightBasis.cbtQ s ![1, 0] = 1
    have hv1 : (![1, 0] : Fin 2 → ZMod 2) ᵥ* st4RightBasis.G' = ![1, 1, 1] := by decide
    rw [st4_cbtQ_R, hv1, hcorrR]
    norm_num [s, bitSign_def]
  have hR01 : B.BR.cbtQ s ![0, 1] = 1 := by
    change st4RightBasis.cbtQ s ![0, 1] = 1
    have hv1 : (![0, 1] : Fin 2 → ZMod 2) ᵥ* st4RightBasis.G' = ![1, 0, 0] := by decide
    rw [st4_cbtQ_R, hv1, hcorrR]
    norm_num [s, bitSign_def]
  have hR11 : B.BR.cbtQ s ![1, 1] = -1 := by
    change st4RightBasis.cbtQ s ![1, 1] = -1
    have hv1 : (![1, 1] : Fin 2 → ZMod 2) ᵥ* st4RightBasis.G' = ![0, 1, 1] := by decide
    rw [st4_cbtQ_R, hv1, hcorrR]
    norm_num [s, bitSign_def]
  have hw00L : B.leftCosetIdx ![0] ![0] = ![0, 0] := st4_leftCosetIdx_eq ![0] ![0]
  have hw00R : B.rightCosetIdx ![0] ![0] = ![0, 0] := st4_rightCosetIdx_eq ![0] ![0]
  have hw01L : B.leftCosetIdx ![0] ![1] = ![0, 1] := st4_leftCosetIdx_eq ![0] ![1]
  have hw01R : B.rightCosetIdx ![0] ![1] = ![0, 1] := st4_rightCosetIdx_eq ![0] ![1]
  have hsum0 : B.BL.cbtQ s (B.leftCosetIdx ![0] ![0]) +
      B.BR.cbtQ s (B.rightCosetIdx ![0] ![0]) = -1 := by
    rw [hw00L, hw00R, hL00, hR00]; norm_num
  have hsum1 : B.BL.cbtQ s (B.leftCosetIdx ![0] ![1]) +
      B.BR.cbtQ s (B.rightCosetIdx ![0] ![1]) = -1 := by
    rw [hw01L, hw01R, hL01, hR01]; norm_num
  have hcbt0 : B.cbtQ s ![0] = 5 := by
    rw [cbtMaxCorrelation_eq_max_add B s ![0], univMax_fin1_zmod2']
    have h0 : (0 : Fin 1 → ZMod 2) = ![0] := by ext i; fin_cases i; rfl
    have h1 : (fun _ : Fin 1 ↦ (1 : ZMod 2)) = ![1] := by ext i; fin_cases i; rfl
    rw [h0, h1, st4_leftCosetIdx_eq, st4_rightCosetIdx_eq, st4_leftCosetIdx_eq,
      st4_rightCosetIdx_eq]
    change max (B.BL.cbtQ s ![0, 0] + B.BR.cbtQ s ![0, 0])
      (B.BL.cbtQ s ![1, 0] + B.BR.cbtQ s ![1, 0]) = 5
    rw [hL00, hR00, hL10, hR10]; norm_num
  have hcbt1 : B.cbtQ s ![1] = 1 := by
    rw [cbtMaxCorrelation_eq_max_add B s ![1], univMax_fin1_zmod2']
    have h0 : (0 : Fin 1 → ZMod 2) = ![0] := by ext i; fin_cases i; rfl
    have h1 : (fun _ : Fin 1 ↦ (1 : ZMod 2)) = ![1] := by ext i; fin_cases i; rfl
    rw [h0, h1, st4_leftCosetIdx_eq, st4_rightCosetIdx_eq, st4_leftCosetIdx_eq,
      st4_rightCosetIdx_eq]
    change max (B.BL.cbtQ s ![0, 1] + B.BR.cbtQ s ![0, 1])
      (B.BL.cbtQ s ![1, 1] + B.BR.cbtQ s ![1, 1]) = 1
    rw [hL01, hR01, hL11, hR11]; norm_num
  refine ⟨hrow0, hGsRow, ⟨hcbt0, hcbt1⟩, hsum0, hsum1, ?_, ?_⟩
  · rintro ⟨C, M, h1, h2⟩
    rw [hsum0, hcbt0] at h1
    rw [hsum1, hcbt1] at h2
    linarith
  · rintro f M ⟨h1, h2⟩
    rw [hsum0, hcbt0] at h1
    rw [hsum1, hcbt1] at h2
    linarith

end Papers.arxiv_2101_08081

end
