module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenshuo Guo, Fang-Wei Fu, "Polynomial-Time
   Key Recovery Attack on the Lau-Tan Cryptosystem Based on Gabidulin Codes", arXiv:2112.15466
   (v1), https://arxiv.org/abs/2112.15466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15466.NormalBasisCirculant

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Structural Properties of Gabidulin Codes and Generating Vectors

This module formalizes Section 4.1 ("Further results about Gabidulin codes") of Wenshuo Guo and
Fang-Wei Fu, *Polynomial-Time Key Recovery Attack on the Lau-Tan Cryptosystem Based on Gabidulin
Codes* (`arXiv:2112.15466v2`), together with boundary counterexamples at $k = n = 2$, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_15466.frobPowCode_gabidulinCode`,
  `Papers.arxiv_2112_15466.IsGeneratingVector.frobPowVec`,
  `Papers.arxiv_2112_15466.lemma4_frobPowCode_isGabidulinCode`: closure of $[n, k]$ Gabidulin
  codes and generator matrices under $l$-th Frobenius powers.
* `Papers.arxiv_2112_15466.gabidulinCode_inf_frobPowCode`,
  `Papers.arxiv_2112_15466.proposition3_gabidulinCode_inf_frobPowCode`: intersection
  $\mathcal{G} \cap \mathcal{G}^{[l]} = \mathrm{Gab}_{n, k - l}(\bm{g}^{[l]})$ for
  $l \le \min(k - 1, n - k)$.
* `Papers.arxiv_2112_15466.lemma5_isGeneratorMatrix_of_mooreMatrix_rows_mem`: for $k < n$, every
  nonzero $k \times n$ Moore matrix whose rows lie in an $[n, k]$ Gabidulin code $\mathcal{G}$ is
  a standard generator matrix of $\mathcal{G}$.
* `Papers.arxiv_2112_15466.proposition4_isGeneratingVector_iff_exists_smul`,
  `Papers.arxiv_2112_15466.proposition4_generatingVectors_union_zero_eq_span`: for $k < n$,
  generating vectors of $\mathcal{G} = \mathrm{Gab}_{n, k}(\bm{g})$ are precisely the nonzero
  scalar multiples $\gamma \bm{g}$ ($\gamma \in E^\times$), and together with $\bm{0}$ form the
  $1$-dimensional $E$-subspace spanned by $\bm{g}$.
* `Papers.arxiv_2112_15466.corollary1_ncard_isGeneratingVector`,
  `Papers.arxiv_2112_15466.corollary1_ncard_isStandardGeneratorMatrix`: for $k < n$, exact count
  $|E| - 1 = |F|^{[E : F]} - 1$ of generating vectors and standard generator matrices.
* `Papers.arxiv_2112_15466.errata_k_eq_n_counterexamples`: concrete $[2, 2]$ Gabidulin code over
  a quadratic extension of $\mathbb{F}_2$ witnessing the necessity of $k < n$.

## Source correspondence

* `main.tex` (`arXiv:2112.15466v2`, Section 4.1, lines 206–251;
  note `lemma` shares the `[theorem]` counter with `definition`, so `\label{lemma1}` compiles as
  Lemma 4 and `\label{lemma2}` compiles as Lemma 5):
  - Lemma 4 (`\label{lemma1}`, lines 208–213): Frobenius power of a Gabidulin code.
  - Proposition 3 (`\label{proposition2}`, lines 216–222): $\mathcal{G} \cap \mathcal{G}^{[l]}$.
  - Lemma 5 (`\label{lemma2}`, lines 224–229): nonzero Moore matrices in $\mathcal{G}$ ($k < n$).
  - Proposition 4 (`\label{proposition1}`, lines 232–246) and Section 1 (line 123): generating
    vector characterization and $1$-dimensional span.
  - Corollary 1 (`\label{corollary1}`, lines 249–251): $q^m - 1$ generating vectors and standard
    generator matrices.

## Formalization Notes

Definition 2 (`\label{gabidulin}`, lines 173–175) allows $1 \le k \le n \le m$, and Lemma 5
(`\label{lemma2}`, lines 224–226) explicitly assumes $k < n$, whereas Proposition 4
(`\label{proposition1}`, lines 232–234; also Section 1, line 123) and Corollary 1
(`\label{corollary1}`, lines 249–251) invoke Lemma 5 without restating $k < n$. At $k = n \ge 2$,
$\mathcal{G} = \mathbb{F}_{q^m}^n$ admits $\prod_{i=0}^{n-1}(q^m - q^i) > q^m - 1$ generating
vectors; see `errata_k_eq_n_counterexamples` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2112_15466

open scoped BigOperators Matrix

/-! ### 1. Section 4.1, Lemma 4: Frobenius Powers of Linear Codes and Gabidulin Codes -/

section FrobeniusPowerGabidulin

/-- Entrywise `l`-th Frobenius power distributes over vector-matrix multiplication `a ᵥ* G`. -/
theorem frobPowVec_vecMul (F : Type*) [Field F] [Fintype F]
    {E ρ ι : Type*} [CommRing E] [Algebra F E] [Fintype ρ]
    (l : ℕ) (a : ρ → E) (G : Matrix ρ ι E) :
    frobPowVec F l (a ᵥ* G) = frobPowVec F l a ᵥ* frobPowMatrix F l G := by
  ext j
  simp only [frobPowVec_apply, Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    frobPowMatrix_apply, frobPow_eq_frobeniusAlgHom_pow, map_sum, map_mul]

/-- The `l`-th Frobenius power of the row-span code `G.generatedBy` is generated by the `l`-th
Frobenius power matrix `frobPowMatrix F l G`. -/
theorem frobPowCode_generatedBy (F : Type*) [Field F] [Fintype F]
    {E ρ ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ρ]
    (l : ℕ) (G : Matrix ρ ι E) :
    frobPowCode F l G.generatedBy = (frobPowMatrix F l G).generatedBy := by
  ext v
  rw [mem_frobPowCode_iff, Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hw
    exact ⟨frobPowVec F l a, (frobPowVec_vecMul F l a G).symm⟩
  · rintro ⟨b, rfl⟩
    choose a ha using fun r : ρ ↦ frobPow_surjective F (E := E) l (b r)
    have hab : frobPowVec F l a = b := funext ha
    refine ⟨a ᵥ* G, Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩, ?_⟩
    rw [frobPowVec_vecMul, hab]

/-- If `G` is a generator matrix of `C`, then `frobPowMatrix F l G` is a generator matrix of
`frobPowCode F l C`. -/
theorem isGeneratorMatrix_frobPowMatrix (F : Type*) [Field F] [Fintype F]
    {E ρ ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ρ]
    {C : TauCeti.LinearCode E ι} {G : Matrix ρ ι E} (hG : C.IsGeneratorMatrix G) (l : ℕ) :
    (frobPowCode F l C).IsGeneratorMatrix (frobPowMatrix F l G) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG ⊢
  rw [← hG, frobPowCode_generatedBy]

/-- Entrywise Frobenius power preserves `E`-linear independence of matrix rows over a finite field
extension `E / F`. -/
theorem linearIndependent_row_frobPowMatrix (F : Type*) [Field F] [Fintype F]
    {E ρ ι : Type*} [Field E] [Finite E] [Algebra F E] [Finite ρ]
    {G : Matrix ρ ι E} (hli : LinearIndependent E G.row) (l : ℕ) :
    LinearIndependent E (frobPowMatrix F l G).row := by
  let _ := Fintype.ofFinite ρ
  rw [← Matrix.vecMul_injective_iff] at hli ⊢
  intro b₁ b₂ hb
  change b₁ ᵥ* frobPowMatrix F l G = b₂ ᵥ* frobPowMatrix F l G at hb
  choose a₁ ha₁ using fun r : ρ ↦ frobPow_surjective F (E := E) l (b₁ r)
  choose a₂ ha₂ using fun r : ρ ↦ frobPow_surjective F (E := E) l (b₂ r)
  have hab₁ : frobPowVec F l a₁ = b₁ := funext ha₁
  have hab₂ : frobPowVec F l a₂ = b₂ := funext ha₂
  have hvec : frobPowVec F l (a₁ ᵥ* G) = frobPowVec F l (a₂ ᵥ* G) := by
    rw [frobPowVec_vecMul, frobPowVec_vecMul, hab₁, hab₂, hb]
  have ha_eq : a₁ = a₂ := hli (frobPowVec_injective F l hvec)
  rw [← hab₁, ← hab₂, ha_eq]

/-- The `l`-th Frobenius power of `RankMetric.gabidulinCode F g k` is
`RankMetric.gabidulinCode F (frobPowVec F l g) k`. -/
theorem frobPowCode_gabidulinCode (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E]
    (l k : ℕ) (g : ι → E) :
    frobPowCode F l (RankMetric.gabidulinCode F g k) =
      RankMetric.gabidulinCode F (frobPowVec F l g) k := by
  ext v
  rw [mem_frobPowCode_iff, RankMetric.mem_gabidulinCode_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [RankMetric.mem_gabidulinCode_iff] at hw
    obtain ⟨f, hf⟩ := hw
    refine ⟨frobPowVec F l f, fun j ↦ ?_⟩
    rw [frobPowVec_apply, frobPowVec_apply, ← hf j, RankMetric.qPolyEval_apply,
      RankMetric.qPolyEval_apply]
    simp only [frobPowVec_apply, frobPow_eq_frobeniusAlgHom_pow, map_sum, map_mul, map_pow]
  · rintro ⟨f', hf'⟩
    choose f hf using fun i : Fin k ↦ frobPow_surjective F (E := E) l (f' i)
    refine ⟨fun j ↦ RankMetric.qPolyEval F f (g j),
      RankMetric.mem_gabidulinCode_iff.mpr ⟨f, fun _ ↦ rfl⟩, ?_⟩
    ext j
    rw [← hf' j, frobPowVec_apply, RankMetric.qPolyEval_apply, RankMetric.qPolyEval_apply]
    simp only [frobPowVec_apply, frobPow_eq_frobeniusAlgHom_pow, map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← frobPow_eq_frobeniusAlgHom_pow, hf i]

/-- If `g` is a generating vector of `C`, then `frobPowVec F l g` is a generating vector of
`frobPowCode F l C`. -/
theorem IsGeneratingVector.frobPowVec {F E ι : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] [Fintype ι]
    {k : ℕ} {C : TauCeti.LinearCode E ι} {g : ι → E}
    (hg : IsGeneratingVector F k C g) (l : ℕ) :
    IsGeneratingVector F k (frobPowCode F l C) (frobPowVec F l g) := by
  rw [isGeneratingVector_iff] at hg ⊢
  refine ⟨(rankWeight_frobPowVec F l g).trans hg.1, ?_⟩
  rw [hg.2, frobPowCode_gabidulinCode]

/-- For any `[n, k]` Gabidulin code `C` with generator matrix `G` and any natural number `l`, the
`l`-th Frobenius power `frobPowCode F l C` is an `[n, k]` Gabidulin code with generator matrix
`frobPowMatrix F l G`. -/
theorem lemma4_frobPowCode_isGabidulinCode (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ι]
    {k : ℕ} {C : TauCeti.LinearCode E ι} {G : Matrix (Fin k) ι E}
    (hC : RankMetric.IsGabidulinCode F k C) (hG : C.IsGeneratorMatrix G) (l : ℕ) :
    RankMetric.IsGabidulinCode F k (frobPowCode F l C) ∧
      (frobPowCode F l C).IsGeneratorMatrix (frobPowMatrix F l G) := by
  refine ⟨?_, isGeneratorMatrix_frobPowMatrix F hG l⟩
  rcases hC with ⟨hk1, hkn, g, hg_wt, rfl⟩
  exact ⟨hk1, hkn, frobPowVec F l g, (rankWeight_frobPowVec F l g).trans hg_wt,
    frobPowCode_gabidulinCode F l k g⟩

end FrobeniusPowerGabidulin

/-! ### 2. Section 4.1, Proposition 3: Intersection with Frobenius Powers -/

section IntersectionFrobeniusPower

/-- When `g : ι → E` has full rank weight `|ι|`, `l ≤ k`, and `k + l ≤ |ι|`, the intersection of
`gabidulinCode F g k` with its `l`-th Frobenius power equals
`gabidulinCode F (frobPowVec F l g) (k - l)`. -/
theorem gabidulinCode_inf_frobPowCode (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ι]
    {k l : ℕ} {g : ι → E} (hg_wt : RankMetric.rankWeight F E g = Fintype.card ι)
    (hlk : l ≤ k) (hkl : k + l ≤ Fintype.card ι) :
    RankMetric.gabidulinCode F g k ⊓ frobPowCode F l (RankMetric.gabidulinCode F g k) =
      RankMetric.gabidulinCode F (frobPowVec F l g) (k - l) := by
  rw [frobPowCode_gabidulinCode]
  apply le_antisymm
  · intro v hv
    rcases hv with ⟨hv₁, hv₂⟩
    let n := Fintype.card ι
    let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
    let ae : Fin n → E := g ∘ e
    let ve : Fin n → E := v ∘ e
    obtain ⟨f₁, hf₁⟩ := RankMetric.mem_gabidulinCode_iff.mp hv₁
    obtain ⟨f₂, hf₂⟩ := RankMetric.mem_gabidulinCode_iff.mp hv₂
    have hve₁ : ve ∈ RankMetric.gabidulinCode F ae k :=
      RankMetric.mem_gabidulinCode_iff.mpr ⟨f₁, fun j ↦ hf₁ (e j)⟩
    have hve₂ : ve ∈ RankMetric.gabidulinCode F (frobPowVec F l ae) k :=
      RankMetric.mem_gabidulinCode_iff.mpr ⟨f₂, fun j ↦ hf₂ (e j)⟩
    obtain ⟨c₁, hc₁⟩ := (RankMetric.mem_gabidulinCode_iff_vecMul_mooreMatrix F k ae ve).mp hve₁
    obtain ⟨c₂, hc₂⟩ :=
      (RankMetric.mem_gabidulinCode_iff_vecMul_mooreMatrix F k (frobPowVec F l ae) ve).mp hve₂
    let w₁ : Fin (k + l) → E := fun t ↦ if ht : (t : ℕ) < k then c₁ ⟨t, ht⟩ else 0
    let w₂ : Fin (k + l) → E := fun t ↦
      if ht : l ≤ (t : ℕ) then c₂ ⟨(t : ℕ) - l, by omega⟩ else 0
    have hw₁ : w₁ ᵥ* FiniteField.mooreMatrix F E (k + l) ae = ve := by
      rw [← hc₁]
      ext x
      simp only [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        FiniteField.mooreMatrix_apply]
      rw [Fin.sum_univ_add]
      have hfst : (∑ i : Fin k, w₁ (Fin.castAdd l i) *
          (ae x) ^ (Fintype.card F ^ ((Fin.castAdd l i : Fin (k + l)) : ℕ))) =
            ∑ i : Fin k, c₁ i * (ae x) ^ (Fintype.card F ^ (i : ℕ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [w₁, i.isLt]
      have hsnd : (∑ j : Fin l, w₁ (Fin.natAdd k j) *
          (ae x) ^ (Fintype.card F ^ ((Fin.natAdd k j : Fin (k + l)) : ℕ))) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [w₁]
      rw [hfst, hsnd, add_zero]
    have hw₂ : w₂ ᵥ* FiniteField.mooreMatrix F E (k + l) ae = ve := by
      rw [← hc₂]
      ext x
      simp only [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        FiniteField.mooreMatrix_apply, frobPowVec_apply, frobPow_def]
      let e' : Fin (l + k) ≃ Fin (k + l) := finCongr (Nat.add_comm l k)
      rw [← Equiv.sum_comp e'
          (fun t : Fin (k + l) ↦ w₂ t * (ae x) ^ (Fintype.card F ^ (t : ℕ))),
        Fin.sum_univ_add]
      have hfst : (∑ i : Fin l, w₂ (e' (Fin.castAdd k i)) *
          (ae x) ^ (Fintype.card F ^ ((e' (Fin.castAdd k i) : Fin (k + l)) : ℕ))) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hlt : ¬ l ≤ ((e' (Fin.castAdd k i) : Fin (k + l)) : ℕ) := by simp [e']
        simp [w₂, hlt]
      have hsnd : (∑ j : Fin k, w₂ (e' (Fin.natAdd l j)) *
          (ae x) ^ (Fintype.card F ^ ((e' (Fin.natAdd l j) : Fin (k + l)) : ℕ))) =
            ∑ j : Fin k, c₂ j * ((ae x) ^ (Fintype.card F ^ l)) ^ (Fintype.card F ^ (j : ℕ)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hge : l ≤ ((e' (Fin.natAdd l j) : Fin (k + l)) : ℕ) := by simp [e']
        have hval : ((e' (Fin.natAdd l j) : Fin (k + l)) : ℕ) = l + (j : ℕ) := by
          simp [e']; omega
        dsimp only [w₂]
        split_ifs
        have hidx : (⟨((e' (Fin.natAdd l j) : Fin (k + l)) : ℕ) - l, by omega⟩ : Fin k) = j := by
          ext; simp [hval]
        rw [hidx, hval, ← pow_mul, ← pow_add]
      rw [hfst, zero_add, hsnd]
    have hae_li : LinearIndependent F ae := by
      rw [← RankMetric.rankWeight_eq_card_iff_linearIndependent, Fintype.card_fin,
        RankMetric.rankWeight_comp_equiv]
      exact hg_wt
    have hli := FiniteField.linearIndependent_row_mooreMatrix hkl hae_li
    have hw_eq : w₁ = w₂ := (Matrix.vecMul_injective_iff.mpr hli) (hw₁.trans hw₂.symm)
    have hc₁_zero : ∀ i : Fin k, (i : ℕ) < l → c₁ i = 0 := fun i hi ↦ by
      have ht := congrFun hw_eq ⟨(i : ℕ), by omega⟩
      simpa [w₁, w₂, i.isLt, Nat.not_le.mpr hi] using ht
    have hve_res : ve ∈ RankMetric.gabidulinCode F (frobPowVec F l ae) (k - l) := by
      rw [RankMetric.mem_gabidulinCode_iff_vecMul_mooreMatrix]
      refine ⟨fun j : Fin (k - l) ↦ c₁ ⟨l + (j : ℕ), by omega⟩, ?_⟩
      rw [← hc₁]
      ext x
      simp only [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        FiniteField.mooreMatrix_apply, frobPowVec_apply, frobPow_def]
      let ek : Fin (l + (k - l)) ≃ Fin k := finCongr (Nat.add_sub_of_le hlk)
      conv_rhs =>
        rw [← Equiv.sum_comp ek (fun i : Fin k ↦ c₁ i * (ae x) ^ (Fintype.card F ^ (i : ℕ))),
          Fin.sum_univ_add]
      have hzero_top : (∑ i : Fin l, c₁ (ek (Fin.castAdd (k - l) i)) *
          (ae x) ^ (Fintype.card F ^ ((ek (Fin.castAdd (k - l) i) : Fin k) : ℕ))) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi_lt : ((ek (Fin.castAdd (k - l) i) : Fin k) : ℕ) < l := by simp [ek]
        rw [hc₁_zero _ hi_lt, zero_mul]
      rw [hzero_top, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hidx : ek (Fin.natAdd l j) = ⟨l + (j : ℕ), by omega⟩ := by ext; simp [ek]
      rw [hidx, ← pow_mul, ← pow_add]
    obtain ⟨f, hf⟩ := RankMetric.mem_gabidulinCode_iff.mp hve_res
    exact RankMetric.mem_gabidulinCode_iff.mpr ⟨f, fun j ↦ by simpa [ve, ae] using hf (e.symm j)⟩
  · rw [le_inf_iff]
    refine ⟨fun v hv ↦ ?_, RankMetric.gabidulinCode_mono (frobPowVec F l g) (Nat.sub_le k l)⟩
    rw [RankMetric.mem_gabidulinCode_iff] at hv ⊢
    rcases hv with ⟨f, hf⟩
    refine ⟨fun i : Fin k ↦
        if hi : l ≤ (i : ℕ) then f ⟨(i : ℕ) - l, by omega⟩ else 0, fun j ↦ ?_⟩
    rw [RankMetric.qPolyEval_apply]
    let ek : Fin (l + (k - l)) ≃ Fin k := finCongr (Nat.add_sub_of_le hlk)
    rw [← Equiv.sum_comp ek, Fin.sum_univ_add]
    have hfst : (∑ i : Fin l, (if hi : l ≤ ((ek (Fin.castAdd (k - l) i) : Fin k) : ℕ) then
          f ⟨((ek (Fin.castAdd (k - l) i) : Fin k) : ℕ) - l, by omega⟩ else 0) *
        (g j) ^ (Fintype.card F ^ ((ek (Fin.castAdd (k - l) i) : Fin k) : ℕ))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi_lt : ¬ l ≤ ((ek (Fin.castAdd (k - l) i) : Fin k) : ℕ) := by simp [ek]
      simp [hi_lt]
    rw [hfst, zero_add, ← hf j, RankMetric.qPolyEval_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hge : l ≤ ((ek (Fin.natAdd l t) : Fin k) : ℕ) := by simp [ek]
    have hval : ((ek (Fin.natAdd l t) : Fin k) : ℕ) = l + (t : ℕ) := by simp [ek]
    have hidx : (⟨((ek (Fin.natAdd l t) : Fin k) : ℕ) - l, by omega⟩ : Fin (k - l)) = t := by
      ext; simp [hval]
    split_ifs
    rw [hidx, hval, frobPowVec_apply, frobPow_def, ← pow_mul, ← pow_add, add_comm l (t : ℕ)]

/-- For an `[n, k]` Gabidulin code `C` with generating vector `g` and any integer `l` satisfying
`l ≤ min (k - 1) (|ι| - k)`, the intersection `C ⊓ frobPowCode F l C` equals
`gabidulinCode F (frobPowVec F l g) (k - l)` and is an `[n, k - l]` Gabidulin code with
`frobPowVec F l g` as a generating vector. -/
theorem proposition3_gabidulinCode_inf_frobPowCode (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ι]
    {k l : ℕ} {C : TauCeti.LinearCode E ι} {g : ι → E}
    (hC : RankMetric.IsGabidulinCode F k C) (hg : IsGeneratingVector F k C g)
    (hl : l ≤ min (k - 1) (Fintype.card ι - k)) :
    C ⊓ frobPowCode F l C =
        RankMetric.gabidulinCode F (frobPowVec F l g) (k - l) ∧
      RankMetric.IsGabidulinCode F (k - l) (C ⊓ frobPowCode F l C) ∧
      IsGeneratingVector F (k - l) (C ⊓ frobPowCode F l C) (frobPowVec F l g) := by
  have hk1 : 1 ≤ k := hC.1
  have hkn : k ≤ Fintype.card ι := hC.2.1
  have hl1 : l ≤ k - 1 := le_trans hl (min_le_left _ _)
  have hl2 : l ≤ Fintype.card ι - k := le_trans hl (min_le_right _ _)
  have heq : C ⊓ frobPowCode F l C =
      RankMetric.gabidulinCode F (frobPowVec F l g) (k - l) := by
    rw [hg.code_eq]
    exact gabidulinCode_inf_frobPowCode F hg.rankWeight_eq (by omega) (by omega)
  have hgen : IsGeneratingVector F (k - l) (C ⊓ frobPowCode F l C) (frobPowVec F l g) :=
    ⟨(rankWeight_frobPowVec F l g).trans hg.rankWeight_eq, heq⟩
  exact ⟨heq, hgen.isGabidulinCode (by omega) (by omega), hgen⟩

end IntersectionFrobeniusPower

/-! ### 3. Section 4.1, Lemma 5: Nonzero Moore Submatrices in a Gabidulin Code -/

section NonzeroMooreSubmatrix

private lemma rankWeight_padRightZero_le (F : Type*) [Field F] {E : Type*} [Field E]
    [Algebra F E] (n : ℕ) {l : ℕ} (v : Fin l → E) :
    RankMetric.rankWeight F E (RankMetric.padRightZero n v) ≤ l := by
  have hsupp :
      RankMetric.colSupport F E (RankMetric.padRightZero n v) ≤
        RankMetric.colSupport F E v := by
    rw [RankMetric.colSupport_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : (j : ℕ) < l
    · rw [RankMetric.padRightZero_apply_lt n v hj]
      exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · rw [RankMetric.padRightZero_apply_ge n v (Nat.le_of_not_lt hj)]
      exact Submodule.zero_mem _
  have _ : Module.Finite F (RankMetric.colSupport F E v) :=
    Module.Finite.span_of_finite F (Set.finite_range v)
  calc RankMetric.rankWeight F E (RankMetric.padRightZero n v)
      ≤ RankMetric.rankWeight F E v := Submodule.finrank_mono hsupp
    _ ≤ Fintype.card (Fin l) := RankMetric.rankWeight_le_card F E v
    _ = l := Fintype.card_fin l

/-- For `k < n`, if `C` is an `[n, k]` Gabidulin code and `A` is a nonzero `k × n` Moore matrix
all of whose rows belong to `C`, then `A` is a generator matrix of `C`, has `E`-linearly
independent rows, and is in fact a standard generator matrix of `C`. -/
theorem lemma5_isGeneratorMatrix_of_mooreMatrix_rows_mem (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {A : Matrix (Fin k) (Fin n) E}
    (hkn : k < n) (hC : RankMetric.IsGabidulinCode F k C)
    (hA_moore : RankMetric.IsMooreMatrix F A) (hA_ne : A ≠ 0)
    (hA_rows : ∀ i : Fin k, A.row i ∈ C) :
    C.IsGeneratorMatrix A ∧ LinearIndependent E A.row ∧ IsStandardGeneratorMatrix F C A := by
  classical
  rcases hC with ⟨hk1, hkn_le, g, hg_wt, hC_eq⟩
  rcases hA_moore with ⟨a, rfl⟩
  have ha_ne : a ≠ 0 := by rintro rfl; apply hA_ne; ext i j; simp
  let l := RankMetric.rankWeight F E a
  have hl_pos : 0 < l := (RankMetric.rankWeight_pos_iff F).mpr ha_ne
  have hl_le_n : l ≤ n := by simpa [l] using RankMetric.rankWeight_le_card F E a
  obtain ⟨a', Q, hQ, ha'_wt, ha_eq, hM_eq⟩ :=
    RankMetric.exists_mooreMatrix_padColsRightZero_mul_unit F k a
  have ha'_li : LinearIndependent F a' := by
    rw [← RankMetric.rankWeight_eq_card_iff_linearIndependent, Fintype.card_fin]
    exact ha'_wt
  have hkl_lt : k < l := by
    by_contra hnot_lt
    have hlk : l ≤ k := Nat.le_of_not_lt hnot_lt
    have hgen_top : (FiniteField.mooreMatrix F E l a').generatedBy = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Matrix.finrank_generatedBy, FiniteField.rank_mooreMatrix_square ha'_li,
        Module.finrank_fin_fun]
    let e₀ : Fin l → E := Pi.single ⟨0, hl_pos⟩ 1
    have he₀_mem : e₀ ∈ (FiniteField.mooreMatrix F E l a').generatedBy := by simp [hgen_top]
    obtain ⟨u₀, hu₀⟩ := Matrix.mem_generatedBy_iff.mp he₀_mem
    let u : Fin k → E := RankMetric.padRightZero k u₀
    have hu_mul : u ᵥ* FiniteField.mooreMatrix F E k a' = e₀ := by
      rw [← hu₀]
      ext s
      simp only [Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        FiniteField.mooreMatrix_apply]
      let ek : Fin (l + (k - l)) ≃ Fin k := finCongr (Nat.add_sub_of_le hlk)
      rw [← Equiv.sum_comp ek
        (fun i : Fin k ↦ u i * (a' s) ^ (Fintype.card F ^ (i : ℕ))), Fin.sum_univ_add]
      have hfst : (∑ i : Fin l, u (ek (Fin.castAdd (k - l) i)) *
          (a' s) ^ (Fintype.card F ^ ((ek (Fin.castAdd (k - l) i) : Fin k) : ℕ))) =
            ∑ i : Fin l, u₀ i * (a' s) ^ (Fintype.card F ^ (i : ℕ)) :=
        Finset.sum_congr rfl fun i _ ↦ by simp [u, ek]
      have hsnd : (∑ j : Fin (k - l), u (ek (Fin.natAdd l j)) *
          (a' s) ^ (Fintype.card F ^ ((ek (Fin.natAdd l j) : Fin k) : ℕ))) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hge : l ≤ ((ek (Fin.natAdd l j) : Fin k) : ℕ) := by simp [ek]
        simp [u, RankMetric.padRightZero_apply_ge k u₀ hge]
      rw [hfst, hsnd, add_zero]
    let c : Fin n → E := u ᵥ* FiniteField.mooreMatrix F E k a
    have hc_mem : c ∈ C :=
      (Matrix.generatedBy_le_iff.mpr hA_rows) (Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩)
    have hc_eq : c = RankMetric.padRightZero n e₀ ᵥ* Q.map (algebraMap F E) := by
      rw [show c = u ᵥ* FiniteField.mooreMatrix F E k a from rfl, hM_eq, ← Matrix.vecMul_vecMul,
        RankMetric.vecMul_padColsRightZero, hu_mul]
    let v₀ : Fin n → E := RankMetric.padRightZero n e₀
    have hv₀_ne : v₀ ≠ 0 := fun hv0 ↦ by
      have hval := congrFun hv0 ⟨0, Nat.lt_of_lt_of_le hl_pos hl_le_n⟩
      simp [v₀, e₀, hl_pos] at hval
    have hv₀_supp : Function.support v₀ ⊆ ({⟨0, Nat.lt_of_lt_of_le hl_pos hl_le_n⟩} : Set _) := by
      intro j hj
      rw [Set.mem_singleton_iff]
      by_contra hj_ne
      apply hj
      by_cases hj_lt : (j : ℕ) < l
      · have hj0 : (⟨(j : ℕ), hj_lt⟩ : Fin l) ≠ ⟨0, hl_pos⟩ :=
          fun heq ↦ hj_ne (Fin.ext (congrArg (Fin.val : Fin l → ℕ) heq))
        simp [v₀, e₀, hj_lt, Pi.single_eq_of_ne hj0]
      · exact RankMetric.padRightZero_apply_ge n e₀ (Nat.le_of_not_lt hj_lt)
    have hwt_v₀_le : RankMetric.rankWeight F E v₀ ≤ 1 :=
      (RankMetric.rankWeight_le_card_support F v₀).trans
        ((Set.ncard_le_ncard hv₀_supp).trans (by rw [Set.ncard_singleton]))
    have hwt_c_eq : RankMetric.rankWeight F E c = RankMetric.rankWeight F E v₀ := by
      rw [hc_eq, RankMetric.rankWeight_vecMul_map_of_isUnit F v₀ hQ]
    have hc_ne : c ≠ 0 := (RankMetric.rankWeight_pos_iff F).mp
      (hwt_c_eq.symm ▸ (RankMetric.rankWeight_pos_iff F).mpr hv₀_ne)
    have hmrd :=
      RankMetric.le_rankWeight_of_mem_gabidulinCode F hkn_le hg_wt (hC_eq ▸ hc_mem) hc_ne
    rw [Fintype.card_fin] at hmrd
    omega
  have hli_a' : LinearIndependent E (FiniteField.mooreMatrix F E k a').row :=
    FiniteField.linearIndependent_row_mooreMatrix (by omega) ha'_li
  have hli_A : LinearIndependent E (FiniteField.mooreMatrix F E k a).row := by
    rw [← Matrix.vecMul_injective_iff]
    intro c₁ c₂ hc
    have hsub : (c₁ - c₂) ᵥ* FiniteField.mooreMatrix F E k a = 0 := by
      change c₁ ᵥ* FiniteField.mooreMatrix F E k a = c₂ ᵥ* FiniteField.mooreMatrix F E k a at hc
      rw [Matrix.sub_vecMul, hc, sub_self]
    obtain ⟨uQ, huQ⟩ := hQ
    have hpad_zero :
        RankMetric.padRightZero n ((c₁ - c₂) ᵥ* FiniteField.mooreMatrix F E k a') = 0 := by
      rw [← RankMetric.vecMul_padColsRightZero]
      have hmul :
          ((c₁ - c₂) ᵥ* RankMetric.padColsRightZero n (FiniteField.mooreMatrix F E k a')) ᵥ*
            Q.map (algebraMap F E) = 0 := by
        rwa [Matrix.vecMul_vecMul, ← hM_eq]
      have hinv : Q.map (algebraMap F E) *
          (↑uQ⁻¹ : Matrix (Fin n) (Fin n) F).map (algebraMap F E) = 1 := by
        rw [← huQ, ← Matrix.map_mul, Units.mul_inv]; ext i j; simp [Matrix.one_apply]
      calc (c₁ - c₂) ᵥ* RankMetric.padColsRightZero n (FiniteField.mooreMatrix F E k a')
          = ((c₁ - c₂) ᵥ* RankMetric.padColsRightZero n (FiniteField.mooreMatrix F E k a')) ᵥ*
              (Q.map (algebraMap F E) *
                (↑uQ⁻¹ : Matrix (Fin n) (Fin n) F).map (algebraMap F E)) := by
            rw [hinv, Matrix.vecMul_one]
        _ = (((c₁ - c₂) ᵥ* RankMetric.padColsRightZero n (FiniteField.mooreMatrix F E k a')) ᵥ*
              Q.map (algebraMap F E)) ᵥ*
                (↑uQ⁻¹ : Matrix (Fin n) (Fin n) F).map (algebraMap F E) :=
            (Matrix.vecMul_vecMul _ _ _).symm
        _ = 0 := by rw [hmul, Matrix.zero_vecMul]
    have ha'_zero : (c₁ - c₂) ᵥ* FiniteField.mooreMatrix F E k a' = 0 :=
      funext fun s ↦ by simpa [s.2] using congrFun hpad_zero ⟨s.1, s.2.trans_le hl_le_n⟩
    have hdiff_zero : c₁ - c₂ = 0 := (Matrix.vecMul_injective_iff.mpr hli_a')
      (ha'_zero.trans (Matrix.zero_vecMul (FiniteField.mooreMatrix F E k a')).symm)
    exact sub_eq_zero.mp hdiff_zero
  have hgen_eq : (FiniteField.mooreMatrix F E k a).generatedBy = C := by
    apply Submodule.eq_of_le_of_finrank_eq (Matrix.generatedBy_le_iff.mpr hA_rows)
    rw [Matrix.finrank_generatedBy, hli_A.rank_matrix, Fintype.card_fin, hC_eq,
      RankMetric.finrank_gabidulinCode_of_rankWeight F hg_wt hkn_le]
  have hG_gen : C.IsGeneratorMatrix (FiniteField.mooreMatrix F E k a) := by
    rwa [TauCeti.LinearCode.isGeneratorMatrix_def]
  have ha_wt_full : RankMetric.rankWeight F E a = Fintype.card (Fin n) := by
    have hg_mem : g ∈ (FiniteField.mooreMatrix F E k a).generatedBy := by
      rw [hgen_eq, hC_eq]; exact RankMetric.mem_gabidulinCode_self F hk1 g
    obtain ⟨w, hw⟩ := Matrix.mem_generatedBy_iff.mp hg_mem
    have hg_eq : g =
        RankMetric.padRightZero n (w ᵥ* FiniteField.mooreMatrix F E k a') ᵥ*
          Q.map (algebraMap F E) := by
      rw [← hw, hM_eq, ← Matrix.vecMul_vecMul, RankMetric.vecMul_padColsRightZero]
    have hn_le_l : n ≤ l := by
      rw [show n = RankMetric.rankWeight F E g by simpa [Fintype.card_fin] using hg_wt.symm,
        hg_eq, RankMetric.rankWeight_vecMul_map_of_isUnit F _ hQ]
      exact rankWeight_padRightZero_le F n _
    rw [Fintype.card_fin]
    exact le_antisymm hl_le_n hn_le_l
  exact ⟨hG_gen, hli_A,
    ⟨a, ⟨ha_wt_full, hgen_eq.symm.trans (RankMetric.generatedBy_mooreMatrix F k a)⟩, rfl⟩⟩

end NonzeroMooreSubmatrix

/-! ### 4. Section 4.1, Proposition 4: Generating Vector Characterization -/

section GeneratingVectorCharacterization

private theorem gabidulinCode_comp_equiv (F : Type*) [Field F] [Fintype F]
    {E ι κ : Type*} [Field E] [Algebra F E] (g : ι → E) (e : κ ≃ ι) (k : ℕ) :
    RankMetric.gabidulinCode F (g ∘ e) k =
      (RankMetric.gabidulinCode F g k).map (LinearEquiv.funCongrLeft E E e).toLinearMap := by
  ext x
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply,
    RankMetric.mem_gabidulinCode_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨x ∘ e.symm, ⟨f, fun i ↦ ?_⟩, ?_⟩
    · simpa using hf (e.symm i)
    · ext j; simp
  · rintro ⟨y, ⟨f, hy⟩, rfl⟩
    exact ⟨f, fun j ↦ hy (e j)⟩

private theorem proposition4_isGeneratingVector_iff_exists_smul_fin (F : Type*) [Field F]
    [Fintype F] {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {g g' : Fin n → E}
    (hkn : k < n) (hC : RankMetric.IsGabidulinCode F k C)
    (hg : IsGeneratingVector F k C g) :
    IsGeneratingVector F k C g' ↔ ∃ γ : E, γ ≠ 0 ∧ g' = γ • g := by
  constructor
  · intro hg'
    by_cases heq : g' = g
    · exact ⟨1, one_ne_zero, by rw [one_smul, heq]⟩
    · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp heq
      have hg_j0 : g j₀ ≠ 0 := RankMetric.apply_ne_zero_of_rankWeight_eq F hg.rankWeight_eq j₀
      have hg'_j0 : g' j₀ ≠ 0 := RankMetric.apply_ne_zero_of_rankWeight_eq F hg'.rankWeight_eq j₀
      let γ : E := g' j₀ / g j₀
      have hγ : γ ≠ 0 := div_ne_zero hg'_j0 hg_j0
      let S : Matrix (Fin k) (Fin k) E :=
        Matrix.diagonal fun i : Fin k ↦ ((FiniteField.frobeniusAlgHom F E) ^ (i : ℕ)) γ
      have hSG : S * FiniteField.mooreMatrix F E k g = FiniteField.mooreMatrix F E k (γ • g) :=
        RankMetric.diagonal_frobPow_mul_mooreMatrix F k γ g
      let g_star : Fin n → E := γ • g - g'
      let G_star : Matrix (Fin k) (Fin n) E := FiniteField.mooreMatrix F E k g_star
      have hG_star :
          G_star = S * FiniteField.mooreMatrix F E k g - FiniteField.mooreMatrix F E k g' := by
        dsimp only [G_star]
        rw [hSG, FiniteField.mooreMatrix_sub]
      have hG_star_rows : ∀ i : Fin k, G_star.row i ∈ C := by
        intro i
        have hrow_eq : G_star.row i =
            (FiniteField.mooreMatrix F E k (γ • g)).row i -
              (FiniteField.mooreMatrix F E k g').row i := by
          rw [hG_star, hSG]
          rfl
        rw [hrow_eq]
        refine C.sub_mem ?_ ?_
        · rw [hg.code_eq, ← RankMetric.gabidulinCode_smul F hγ g]
          exact RankMetric.mooreMatrix_row_mem_gabidulinCode F k (γ • g) i
        · rw [hg'.code_eq]
          exact RankMetric.mooreMatrix_row_mem_gabidulinCode F k g' i
      have hg_star_j0 : g_star j₀ = 0 := by
        simp [g_star, γ, div_mul_cancel₀ (g' j₀) hg_j0]
      have hg_star_zero : g_star = 0 := by
        by_contra hg_star_ne
        have hG_star_ne : G_star ≠ 0 := fun hG0 ↦ by
          have hM0 : FiniteField.mooreMatrix F E k (0 : Fin n → E) = 0 := by ext i j; simp
          exact hg_star_ne (RankMetric.mooreMatrix_injective F hC.1 (hG0.trans hM0.symm))
        have hstd := (lemma5_isGeneratorMatrix_of_mooreMatrix_rows_mem F hkn hC
          ⟨g_star, rfl⟩ hG_star_ne hG_star_rows).2.2
        rcases hstd with ⟨a, ha, ha_eq⟩
        have hwt_full : RankMetric.rankWeight F E g_star = Fintype.card (Fin n) := by
          rw [RankMetric.mooreMatrix_injective F hC.1 ha_eq]; exact ha.rankWeight_eq
        have hsupp_compl : Function.support g_star ⊆ ({j₀} : Set (Fin n))ᶜ := fun j hj hmem ↦
          hj (Set.mem_singleton_iff.mp hmem ▸ hg_star_j0)
        have hwt_le : RankMetric.rankWeight F E g_star ≤ Fintype.card (Fin n) - 1 :=
          (RankMetric.rankWeight_le_card_support F g_star).trans
            ((Set.ncard_le_ncard hsupp_compl).trans
              (by rw [Set.ncard_compl, Nat.card_eq_fintype_card, Set.ncard_singleton]))
        rw [Fintype.card_fin] at hwt_full hwt_le
        omega
      exact ⟨γ, hγ, (sub_eq_zero.mp hg_star_zero).symm⟩
  · rintro ⟨γ, hγ, rfl⟩
    rw [isGeneratingVector_iff]
    exact ⟨(RankMetric.rankWeight_smul_of_ne_zero F E hγ g).trans hg.rankWeight_eq,
      hg.code_eq.trans (RankMetric.gabidulinCode_smul F hγ g).symm⟩

/-- For `k < |ι|`, if `C` is an `[n, k]` Gabidulin code with generating vector `g`, then a vector
`g' : ι → E` is a generating vector of `C` if and only if `g' = γ • g` for some nonzero scalar
`γ ∈ E`. -/
theorem proposition4_isGeneratingVector_iff_exists_smul (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Algebra F E] [Fintype ι]
    {k : ℕ} {C : TauCeti.LinearCode E ι} {g g' : ι → E}
    (hkn : k < Fintype.card ι) (hC : RankMetric.IsGabidulinCode F k C)
    (hg : IsGeneratingVector F k C g) :
    IsGeneratingVector F k C g' ↔ ∃ γ : E, γ ≠ 0 ∧ g' = γ • g := by
  let n := Fintype.card ι
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let φ := LinearEquiv.funCongrLeft E E e
  let Ce : TauCeti.LinearCode E (Fin n) := C.map φ.toLinearMap
  have hg_e : IsGeneratingVector F k Ce (g ∘ e) :=
    ⟨(RankMetric.rankWeight_comp_equiv F g e).trans hg.rankWeight_eq |>.trans
        (Fintype.card_fin n).symm,
      by dsimp only [Ce]; rw [hg.code_eq, ← gabidulinCode_comp_equiv]⟩
  have hCe_gab : RankMetric.IsGabidulinCode F k Ce :=
    hg_e.isGabidulinCode hC.1 (by simpa [n] using hC.2.1)
  have hgen_iff : IsGeneratingVector F k C g' ↔ IsGeneratingVector F k Ce (g' ∘ e) := by
    rw [isGeneratingVector_iff, isGeneratingVector_iff, RankMetric.rankWeight_comp_equiv,
      Fintype.card_fin]
    refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · dsimp only [Ce]; rw [h, ← gabidulinCode_comp_equiv]
    · dsimp only [Ce] at h; rw [gabidulinCode_comp_equiv] at h
      exact Submodule.map_injective_of_injective φ.injective h
  have hsmul_iff : (∃ γ : E, γ ≠ 0 ∧ g' ∘ e = γ • (g ∘ e)) ↔
      ∃ γ : E, γ ≠ 0 ∧ g' = γ • g := by
    refine exists_congr fun γ ↦ and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ by rw [h]; rfl⟩
    ext i
    simpa using congrFun h (e.symm i)
  rw [hgen_iff, proposition4_isGeneratingVector_iff_exists_smul_fin F hkn hCe_gab hg_e, hsmul_iff]

/-- In the `1`-coordinate edge case `Fintype.card ι = 1` (so `k = n = 1`), collinearity of
generating vectors `IsGeneratingVector F k C g' ↔ ∃ γ ≠ 0, g' = γ • g` still holds, showing that
the `k = n ≥ 2` failure is sharp. -/
theorem isGeneratingVector_iff_exists_smul_of_card_eq_one (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Algebra F E] [Fintype ι]
    {k : ℕ} {C : TauCeti.LinearCode E ι} {g : ι → E}
    (hcard : Fintype.card ι = 1) (hg : IsGeneratingVector F k C g) (g' : ι → E) :
    IsGeneratingVector F k C g' ↔ ∃ γ : E, γ ≠ 0 ∧ g' = γ • g := by
  let e : ι ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
  let i₀ : ι := e.symm 0
  have huniq : ∀ j : ι, j = i₀ := fun j ↦ by
    apply e.injective
    simpa [i₀] using Subsingleton.elim (e j) 0
  have hgi₀ : g i₀ ≠ 0 := RankMetric.apply_ne_zero_of_rankWeight_eq F hg.rankWeight_eq i₀
  constructor
  · intro hg'
    have hg'i₀ : g' i₀ ≠ 0 := RankMetric.apply_ne_zero_of_rankWeight_eq F hg'.rankWeight_eq i₀
    refine ⟨g' i₀ * (g i₀)⁻¹, mul_ne_zero hg'i₀ (inv_ne_zero hgi₀), ?_⟩
    ext j
    rw [huniq j, Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hgi₀, mul_one]
  · rintro ⟨γ, hγ, rfl⟩
    rw [isGeneratingVector_iff]
    exact ⟨(RankMetric.rankWeight_smul_of_ne_zero F E hγ g).trans hg.rankWeight_eq,
      hg.code_eq.trans (RankMetric.gabidulinCode_smul F hγ g).symm⟩

/-- For `k < |ι|`, the set of generating vectors of an `[n, k]` Gabidulin code `C` together with
the zero vector coincides with the `1`-dimensional `E`-subspace `Submodule.span E {g}`. -/
theorem proposition4_generatingVectors_union_zero_eq_span (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Algebra F E] [Fintype ι]
    {k : ℕ} {C : TauCeti.LinearCode E ι} {g : ι → E}
    (hkn : k < Fintype.card ι) (hC : RankMetric.IsGabidulinCode F k C)
    (hg : IsGeneratingVector F k C g) :
    {g' : ι → E | IsGeneratingVector F k C g'} ∪ {0} =
        (Submodule.span E ({g} : Set (ι → E)) : Set (ι → E)) ∧
      Module.finrank E (Submodule.span E ({g} : Set (ι → E))) = 1 := by
  refine ⟨?_, ?_⟩
  · ext v
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, SetLike.mem_coe,
      Submodule.mem_span_singleton,
      proposition4_isGeneratingVector_iff_exists_smul F hkn hC hg]
    refine ⟨?_, fun ⟨γ, hγv⟩ ↦ ?_⟩
    · rintro (⟨γ, _, rfl⟩ | rfl)
      · exact ⟨γ, rfl⟩
      · exact ⟨0, zero_smul E g⟩
    · subst hγv
      by_cases hγ : γ = 0
      · exact Or.inr (by simp [hγ])
      · exact Or.inl ⟨γ, hγ, rfl⟩
  · exact finrank_span_singleton ((RankMetric.rankWeight_pos_iff F).mp
      (by rw [hg.rankWeight_eq]; omega))

/-- For `k < n`, a `k × n` matrix `G'` is a standard generator matrix of an `[n, k]` Gabidulin
code `C` with generating vector `g` if and only if `G'` is obtained from `mooreMatrix F E k g` by
left-multiplying by the Frobenius diagonal matrix of some nonzero `γ ∈ E`. -/
theorem isStandardGeneratorMatrix_iff_exists_smul (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E]
    {k n : ℕ} {C : TauCeti.LinearCode E (Fin n)} {g : Fin n → E} {G' : Matrix (Fin k) (Fin n) E}
    (hkn : k < n) (hC : RankMetric.IsGabidulinCode F k C)
    (hg : IsGeneratingVector F k C g) :
    IsStandardGeneratorMatrix F C G' ↔
      ∃ γ : E, γ ≠ 0 ∧
        G' = Matrix.diagonal (fun i : Fin k ↦ frobPow F (i : ℕ) γ) *
          FiniteField.mooreMatrix F E k g := by
  have hkn' : k < Fintype.card (Fin n) := by simpa using hkn
  rw [isStandardGeneratorMatrix_iff]
  constructor
  · rintro ⟨g', hg', rfl⟩
    obtain ⟨γ, hγ, rfl⟩ :=
      (proposition4_isGeneratingVector_iff_exists_smul F hkn' hC hg).mp hg'
    refine ⟨γ, hγ, ?_⟩
    simp_rw [frobPow_eq_frobeniusAlgHom_pow]
    exact (RankMetric.diagonal_frobPow_mul_mooreMatrix F k γ g).symm
  · rintro ⟨γ, hγ, rfl⟩
    simp_rw [frobPow_eq_frobeniusAlgHom_pow]
    rw [RankMetric.diagonal_frobPow_mul_mooreMatrix F k γ g]
    exact ⟨γ • g,
      (proposition4_isGeneratingVector_iff_exists_smul F hkn' hC hg).mpr ⟨γ, hγ, rfl⟩, rfl⟩

end GeneratingVectorCharacterization

/-! ### 5. Section 4.1, Corollary 1: Enumeration of Generating Vectors and Standard Matrices -/

section Enumeration

/-- When `1 ≤ k`, forming `FiniteField.mooreMatrix F E k` defines a bijection from generating
vectors of `C` to standard generator matrices of `C`, with inverse given by extracting the top row.
-/
noncomputable def generatingVectorEquivStandardGeneratorMatrix (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E]
    {k n : ℕ} (hk : 1 ≤ k) (C : TauCeti.LinearCode E (Fin n)) :
    {g' : Fin n → E // IsGeneratingVector F k C g'} ≃
      {G' : Matrix (Fin k) (Fin n) E // IsStandardGeneratorMatrix F C G'} where
  toFun g' := ⟨FiniteField.mooreMatrix F E k g'.1,
    (isStandardGeneratorMatrix_iff F).mpr ⟨g'.1, g'.2, rfl⟩⟩
  invFun G' := ⟨G'.1.row ⟨0, hk⟩, by
    rcases (isStandardGeneratorMatrix_iff F).mp G'.2 with ⟨a, ha, hG⟩
    have hrow : G'.1.row ⟨0, hk⟩ = a := by rw [hG]; ext j; simp
    rwa [hrow]⟩
  left_inv g' := Subtype.ext (by ext j; simp)
  right_inv G' := Subtype.ext (by
    dsimp only
    rcases (isStandardGeneratorMatrix_iff F).mp G'.2 with ⟨a, _, hG⟩
    have hrow : G'.1.row ⟨0, hk⟩ = a := by rw [hG]; ext j; simp
    rw [hrow, hG])

/-- Evaluating `generatingVectorEquivStandardGeneratorMatrix` sends `g'` to
`FiniteField.mooreMatrix F E k g'`. -/
@[simp]
theorem coe_generatingVectorEquivStandardGeneratorMatrix_apply (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E]
    {k n : ℕ} (hk : 1 ≤ k) (C : TauCeti.LinearCode E (Fin n))
    (g' : {g' : Fin n → E // IsGeneratingVector F k C g'}) :
    ((generatingVectorEquivStandardGeneratorMatrix F hk C g') : Matrix (Fin k) (Fin n) E) =
      FiniteField.mooreMatrix F E k g'.1 := by
  simp [generatingVectorEquivStandardGeneratorMatrix]

/-- Evaluating the inverse of `generatingVectorEquivStandardGeneratorMatrix` extracts the top row
`G'.row ⟨0, hk⟩`. -/
@[simp]
theorem coe_generatingVectorEquivStandardGeneratorMatrix_symm_apply
    (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    {k n : ℕ} (hk : 1 ≤ k) (C : TauCeti.LinearCode E (Fin n))
    (G' : {G' : Matrix (Fin k) (Fin n) E // IsStandardGeneratorMatrix F C G'}) :
    ((generatingVectorEquivStandardGeneratorMatrix F hk C).symm G' : Fin n → E) =
      G'.1.row ⟨0, hk⟩ := by
  simp [generatingVectorEquivStandardGeneratorMatrix]

/-- For `k < |ι|`, scalar multiplication `u ↦ (u : E) • g` defines a bijection from the unit group
`Eˣ` to the subtype of generating vectors of `C`. -/
noncomputable def unitsEquivGeneratingVector (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Algebra F E] [Fintype ι]
    {k : ℕ} {C : TauCeti.LinearCode E ι} {g : ι → E}
    (hkn : k < Fintype.card ι) (hC : RankMetric.IsGabidulinCode F k C)
    (hg : IsGeneratingVector F k C g) :
    Eˣ ≃ {g' : ι → E // IsGeneratingVector F k C g'} where
  toFun u := ⟨(u : E) • g,
    (proposition4_isGeneratingVector_iff_exists_smul F hkn hC hg).mpr
      ⟨(u : E), u.ne_zero, rfl⟩⟩
  invFun g' :=
    let h := (proposition4_isGeneratingVector_iff_exists_smul F hkn hC hg).mp g'.2
    Units.mk0 h.choose h.choose_spec.1
  left_inv u := by
    dsimp only
    let h := (proposition4_isGeneratingVector_iff_exists_smul F hkn hC hg).mp
      ((proposition4_isGeneratingVector_iff_exists_smul F hkn hC hg).mpr
        ⟨(u : E), u.ne_zero, rfl⟩)
    obtain ⟨j₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hg_j0 : g j₀ ≠ 0 := RankMetric.apply_ne_zero_of_rankWeight_eq F hg.rankWeight_eq j₀
    exact Units.ext (mul_right_cancel₀ hg_j0 (congrFun h.choose_spec.2.symm j₀))
  right_inv g' := Subtype.ext
    ((proposition4_isGeneratingVector_iff_exists_smul F hkn hC hg).mp g'.2).choose_spec.2.symm

/-- Evaluating `unitsEquivGeneratingVector` at `u : Eˣ` returns `(u : E) • g`. -/
@[simp]
theorem coe_unitsEquivGeneratingVector_apply (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Algebra F E] [Fintype ι]
    {k : ℕ} {C : TauCeti.LinearCode E ι} {g : ι → E}
    (hkn : k < Fintype.card ι) (hC : RankMetric.IsGabidulinCode F k C)
    (hg : IsGeneratingVector F k C g) (u : Eˣ) :
    ((unitsEquivGeneratingVector F hkn hC hg u) : ι → E) = (u : E) • g := by
  simp [unitsEquivGeneratingVector]

/-- Bijection from the generating vectors of an `[n, k]` Gabidulin code (`k < |ι|`) onto the
multiplicative group `Eˣ`. -/
noncomputable def generatingVectorEquivUnits (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Algebra F E] [Fintype ι]
    {k : ℕ} {C : TauCeti.LinearCode E ι} {g : ι → E}
    (hkn : k < Fintype.card ι) (hC : RankMetric.IsGabidulinCode F k C)
    (hg : IsGeneratingVector F k C g) :
    {g' : ι → E // IsGeneratingVector F k C g'} ≃ Eˣ :=
  (unitsEquivGeneratingVector F hkn hC hg).symm

/-- Recovering a generating vector from its unit coordinate in `generatingVectorEquivUnits`. -/
@[simp]
theorem units_smul_generatingVectorEquivUnits_apply (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Algebra F E] [Fintype ι]
    {k : ℕ} {C : TauCeti.LinearCode E ι} {g : ι → E}
    (hkn : k < Fintype.card ι) (hC : RankMetric.IsGabidulinCode F k C)
    (hg : IsGeneratingVector F k C g)
    (g' : {g' : ι → E // IsGeneratingVector F k C g'}) :
    ((generatingVectorEquivUnits F hkn hC hg g' : Eˣ) : E) • g = g'.1 := by
  have happ :=
    congrArg Subtype.val ((unitsEquivGeneratingVector F hkn hC hg).apply_symm_apply g')
  rwa [coe_unitsEquivGeneratingVector_apply] at happ

/-- For `k < |ι|`, an `[n, k]` Gabidulin code `C` over a finite field extension `E / F` admits
exactly `Nat.card E - 1` generating vectors. -/
theorem corollary1_ncard_isGeneratingVector (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ι]
    {k : ℕ} {C : TauCeti.LinearCode E ι}
    (hkn : k < Fintype.card ι) (hC : RankMetric.IsGabidulinCode F k C) :
    {g' : ι → E | IsGeneratingVector F k C g'}.ncard = Nat.card E - 1 := by
  classical
  let _ := Fintype.ofFinite E
  obtain ⟨g, hg_wt, hC_eq⟩ := hC.2.2
  have hg : IsGeneratingVector F k C g := ⟨hg_wt, hC_eq⟩
  rw [← Nat.card_coe_set_eq]
  change Nat.card {g' : ι → E // IsGeneratingVector F k C g'} = Nat.card E - 1
  rw [Nat.card_congr (generatingVectorEquivUnits F hkn hC hg),
    Nat.card_eq_fintype_card, Fintype.card_units, Nat.card_eq_fintype_card]

/-- For `k < |ι|`, an `[n, k]` Gabidulin code `C` over `E / F` admits `|F|^{[E : F]} - 1`
generating vectors. -/
theorem corollary1_ncard_isGeneratingVector_eq_pow (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ι]
    {k : ℕ} {C : TauCeti.LinearCode E ι}
    (hkn : k < Fintype.card ι) (hC : RankMetric.IsGabidulinCode F k C) :
    {g' : ι → E | IsGeneratingVector F k C g'}.ncard =
      Nat.card F ^ Module.finrank F E - 1 := by
  have _ : Module.Finite F E := Module.Finite.of_finite
  rw [corollary1_ncard_isGeneratingVector F hkn hC,
    Module.natCard_eq_pow_finrank (K := F) (V := E)]

/-- For `k < n`, an `[n, k]` Gabidulin code `C` over a finite field extension `E / F` admits
exactly `Nat.card E - 1` standard generator matrices. -/
theorem corollary1_ncard_isStandardGeneratorMatrix (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Finite E] [Algebra F E]
    {k n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (hkn : k < n) (hC : RankMetric.IsGabidulinCode F k C) :
    {G' : Matrix (Fin k) (Fin n) E | IsStandardGeneratorMatrix F C G'}.ncard =
      Nat.card E - 1 := by
  have hkn' : k < Fintype.card (Fin n) := by simpa using hkn
  rw [← Nat.card_coe_set_eq, ← corollary1_ncard_isGeneratingVector F hkn' hC,
    ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (generatingVectorEquivStandardGeneratorMatrix F hC.1 C)).symm

/-- For `k < n`, an `[n, k]` Gabidulin code `C` over `E / F` admits `|F|^{[E : F]} - 1` standard
generator matrices. -/
theorem corollary1_ncard_isStandardGeneratorMatrix_eq_pow (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Finite E] [Algebra F E]
    {k n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (hkn : k < n) (hC : RankMetric.IsGabidulinCode F k C) :
    {G' : Matrix (Fin k) (Fin n) E | IsStandardGeneratorMatrix F C G'}.ncard =
      Nat.card F ^ Module.finrank F E - 1 := by
  have _ : Module.Finite F E := Module.Finite.of_finite
  rw [corollary1_ncard_isStandardGeneratorMatrix F hkn hC,
    Module.natCard_eq_pow_finrank (K := F) (V := E)]

end Enumeration

/-! ### 6. Boundary Counterexamples at `k = n = 2` -/

section BoundaryCounterexamples

/-- At the boundary `k = n = 2` (permitted by the standing Gabidulin code range `1 ≤ k ≤ n ≤ m`),
there exist a quadratic extension `E / ZMod 2`, a normal basis vector `g : Fin 2 → E`, and the
`[2, 2]` Gabidulin code `C = gabidulinCode (ZMod 2) g 2` for which:
1. the nonzero `2 × 2` Moore matrix `FiniteField.mooreMatrix (ZMod 2) E 2 ![1, 0]` has all rows
   in `C` yet is not a generator matrix of `C`;
2. `g' = ![g 0, g 0 + g 1] ∈ C` is a generating vector of `C` that is not of the form `γ • g` for
   any nonzero `γ ∈ E`;
3. both the number of generating vectors and the number of standard generator matrices of `C`
   strictly exceed `Nat.card E - 1`. -/
theorem errata_k_eq_n_counterexamples :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 2) E)
      (g : Fin 2 → E) (C : TauCeti.LinearCode E (Fin 2)),
      Module.finrank (ZMod 2) E = 2 ∧
      IsNormalBasisVector (ZMod 2) g ∧
      RankMetric.IsGabidulinCode (ZMod 2) 2 C ∧
      IsGeneratingVector (ZMod 2) 2 C g ∧
      (let A := FiniteField.mooreMatrix (ZMod 2) E 2 (![1, 0] : Fin 2 → E);
        RankMetric.IsMooreMatrix (ZMod 2) A ∧ A ≠ 0 ∧
          (∀ i : Fin 2, A.row i ∈ C) ∧ ¬ C.IsGeneratorMatrix A) ∧
      (let g' : Fin 2 → E := ![g 0, g 0 + g 1];
        g' ∈ C ∧ IsGeneratingVector (ZMod 2) 2 C g' ∧
          ¬ ∃ γ : E, γ ≠ 0 ∧ g' = γ • g) ∧
      Nat.card E - 1 <
        {v : Fin 2 → E | IsGeneratingVector (ZMod 2) 2 C v}.ncard ∧
      Nat.card E - 1 <
        {G' : Matrix (Fin 2) (Fin 2) E | IsStandardGeneratorMatrix (ZMod 2) C G'}.ncard := by
  classical
  obtain ⟨E, hField, hFin, hAlg, hfin⟩ :=
    FiniteField.exists_finiteField_extension (ZMod 2) (n := 2) (by omega)
  let _ : Field E := hField
  let _ : Fintype E := hFin
  let _ : Algebra (ZMod 2) E := hAlg
  obtain ⟨α, hα⟩ := FiniteField.exists_isNormalElement (ZMod 2) E
  have hnorm0 :
      IsNormalBasisVector (ZMod 2) (normalBasisVector (ZMod 2) (Module.finrank (ZMod 2) E) α) :=
    isNormalBasisVector_normalBasisVector_of_isNormalElement (ZMod 2) hα
  let g : Fin 2 → E := normalBasisVector (ZMod 2) 2 α
  have hg_reindex :
      g = normalBasisVector (ZMod 2) (Module.finrank (ZMod 2) E) α ∘ finCongr hfin.symm := by
    ext j; simp [g, normalBasisVector_apply, hfin]
  have hg_li : LinearIndependent (ZMod 2) g :=
    hg_reindex ▸ hnorm0.isBasisVector.linearIndependent.comp _ (finCongr hfin.symm).injective
  have hg_supp : RankMetric.colSupport (ZMod 2) E g = ⊤ := by
    rw [hg_reindex, RankMetric.colSupport_comp_equiv]
    exact hnorm0.isBasisVector.colSupport_eq_top
  have hα_ne : α ≠ 0 := by
    rcases hnorm0 with ⟨_, β, hβ_ne, hβ_eq⟩
    rintro rfl
    have h1 := congrFun hβ_eq ⟨1, by omega⟩
    have hsub : Module.finrank (ZMod 2) E - 1 - 1 = 0 := by omega
    simp [normalBasisVector_apply, hsub] at h1
    exact hβ_ne h1.symm
  have hg_norm : IsNormalBasisVector (ZMod 2) g := ⟨⟨hg_li, hg_supp⟩, α, hα_ne, rfl⟩
  have hg_wt : RankMetric.rankWeight (ZMod 2) E g = Fintype.card (Fin 2) := by
    simpa [Fintype.card_fin] using hg_norm.isBasisVector.rankWeight_eq
  let C : TauCeti.LinearCode E (Fin 2) := RankMetric.gabidulinCode (ZMod 2) g 2
  have hC_gab : RankMetric.IsGabidulinCode (ZMod 2) 2 C :=
    ⟨by omega, by simp, g, hg_wt, rfl⟩
  have hg_gen : IsGeneratingVector (ZMod 2) 2 C g := ⟨hg_wt, rfl⟩
  have hC_top : C = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [show C = RankMetric.gabidulinCode (ZMod 2) g 2 from rfl,
      RankMetric.finrank_gabidulinCode_of_rankWeight (ZMod 2) hg_wt (by simp),
      Module.finrank_fin_fun]
  let g' : Fin 2 → E := ![g 0, g 0 + g 1]
  have hg'_mem : g' ∈ C := by simp [hC_top]
  have hg'_li : LinearIndependent (ZMod 2) g' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    have hc' : ∑ j : Fin 2, (![c 0 + c 1, c 1] j) • g j = 0 := by
      rw [Fin.sum_univ_two]
      simpa [g', add_smul, smul_add, add_assoc] using hc
    have h0 := Fintype.linearIndependent_iff.mp hg_li ![c 0 + c 1, c 1] hc' 0
    have h1 := Fintype.linearIndependent_iff.mp hg_li ![c 0 + c 1, c 1] hc' 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hc0 : c 0 = 0 := by rw [h1, add_zero] at h0; exact h0
    intro i; fin_cases i <;> assumption
  have hg'_wt : RankMetric.rankWeight (ZMod 2) E g' = Fintype.card (Fin 2) :=
    (RankMetric.rankWeight_eq_card_iff_linearIndependent (ZMod 2) g').mpr hg'_li
  have hg'_top : RankMetric.gabidulinCode (ZMod 2) g' 2 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [RankMetric.finrank_gabidulinCode_of_rankWeight (ZMod 2) hg'_wt (by simp),
      Module.finrank_fin_fun]
  have hg'_gen : IsGeneratingVector (ZMod 2) 2 C g' := ⟨hg'_wt, by rw [hC_top, hg'_top]⟩
  have hg'_not_smul : ¬ ∃ γ : E, γ ≠ 0 ∧ g' = γ • g := by
    rintro ⟨γ, _, hsmul⟩
    have hg0_ne : g 0 ≠ 0 := RankMetric.apply_ne_zero_of_rankWeight_eq (ZMod 2) hg_wt 0
    have h0 : g 0 = γ * g 0 := by simpa [g'] using congrFun hsmul 0
    have hγ1 : γ = 1 := mul_right_cancel₀ hg0_ne (by simpa using h0.symm)
    have h1 : g 0 + g 1 = γ * g 1 := by simpa [g'] using congrFun hsmul 1
    rw [hγ1, one_mul] at h1
    exact hg0_ne (add_right_cancel (h1.trans (zero_add (g 1)).symm))
  refine ⟨E, hField, hFin, hAlg, g, C, hfin, hg_norm, hC_gab, hg_gen, ?_,
    ⟨hg'_mem, hg'_gen, hg'_not_smul⟩, ?_⟩
  · let A := FiniteField.mooreMatrix (ZMod 2) E 2 (![1, 0] : Fin 2 → E)
    have hA_ne : A ≠ 0 := fun h0 ↦ by simpa [A] using congrFun (congrFun h0 0) 0
    have hA_rows : ∀ i : Fin 2, A.row i ∈ C := fun _ ↦ by simp [hC_top]
    have hA_not_gen : ¬ C.IsGeneratorMatrix A := by
      rw [TauCeti.LinearCode.isGeneratorMatrix_def]
      intro hgen
      have hmem : (![0, 1] : Fin 2 → E) ∈ A.generatedBy := by simp [hgen, hC_top]
      obtain ⟨c, hc⟩ := Matrix.mem_generatedBy_iff.mp hmem
      have hc1 := congrFun hc 1
      simp [A, Matrix.vecMul_eq_sum] at hc1
    exact ⟨⟨![1, 0], rfl⟩, hA_ne, hA_rows, hA_not_gen⟩
  · let f : Eˣ → (Fin 2 → E) := fun u ↦ (u : E) • g
    have hf_inj : Function.Injective f := fun u₁ u₂ hu ↦
      Units.ext (mul_right_cancel₀
        (RankMetric.apply_ne_zero_of_rankWeight_eq (ZMod 2) hg_wt 0) (congrFun hu 0))
    let S : Set (Fin 2 → E) := {v : Fin 2 → E | IsGeneratingVector (ZMod 2) 2 C v}
    have hsub : Set.range f ⊂ S := by
      rw [Set.ssubset_iff_subset_ne]
      refine ⟨fun _ ⟨u, hu⟩ ↦ hu ▸ ⟨(RankMetric.rankWeight_smul_of_ne_zero (ZMod 2) E
          u.ne_zero g).trans hg_wt,
        (RankMetric.gabidulinCode_smul (ZMod 2) u.ne_zero g).symm⟩, fun heq ↦ ?_⟩
      rcases (heq.symm ▸ hg'_gen : g' ∈ Set.range f) with ⟨u, hu⟩
      exact hg'_not_smul ⟨(u : E), u.ne_zero, hu.symm⟩
    have hrange_ncard : (Set.range f).ncard = Nat.card E - 1 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_units, Nat.card_eq_fintype_card]
    have hlt_vec : Nat.card E - 1 < S.ncard :=
      hrange_ncard ▸ Set.ncard_lt_ncard hsub (Set.toFinite S)
    have hstd_card :
        {G' : Matrix (Fin 2) (Fin 2) E | IsStandardGeneratorMatrix (ZMod 2) C G'}.ncard =
          S.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact (Nat.card_congr
        (generatingVectorEquivStandardGeneratorMatrix (ZMod 2) (by omega) C)).symm
    exact ⟨hlt_vec, hstd_card ▸ hlt_vec⟩

end BoundaryCounterexamples

end Papers.arxiv_2112_15466
