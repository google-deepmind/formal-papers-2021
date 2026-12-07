module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenshuo Guo, Fang-Wei Fu, "Two Public-Key
   Cryptosystems Based on Expanded Gabidulin Codes", arXiv:2107.01610 (v3),
   https://arxiv.org/abs/2107.01610. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01610.HardProblemsAndProposals
public import TauCeti.InformationTheory.Coding.Systematic.Basic

import PaperLib.Algebra.MvPolynomial.MultiplicitySchwartzZippel

/-!
# Security Analysis, Twisted Frobenius Distinguisher, MinRank Reductions, and Parameters

This module formalizes Sections 6 and 7 of Wenshuo Guo
and Fang-Wei Fu, *"Two Public Key Cryptosystems Based on Expanded Gabidulin Codes"*
(`arXiv:2107.01610v3`):

1. **Frobenius dimension properties and base-field invariance (Section 6.1,
   `main.tex` lines 448–466)**:
   - **Proposition 5 (`main.tex` line 451)**:
     `sup_codeFrobeniusPow_gabidulinCode_eq` and `finrank_sup_codeFrobeniusPow_gabidulinCode`
     proving $\dim_{\mathbb{F}_{q^m}}(\mathcal{G} + \mathcal{G}^{[1]} + \cdots +
     \mathcal{G}^{[i]}) = \min(n, k + i)$ for an $[n, k]$ Gabidulin code $\mathcal{G}$.
   - **Proposition 6 (`main.tex` line 458)**:
     `finrank_sup_codeFrobeniusPow_le` ($\dim(\mathcal{C} + \mathcal{C}^{[1]} + \cdots +
     \mathcal{C}^{[i]}) \le \min(n, k(i + 1))$), `HasGenericFrobeniusSumDim`,
     `exists_hasGenericFrobeniusSumDim` (existence for all $k \le n \le m$ and $i \in \mathbb{N}$),
     and quantitative Schwartz–Zippel probability lower bounds (`prob_hasGenericFrobeniusSumDim_ge`,
     `condProb_hasGenericFrobeniusSumDim_ge`).
   - **Base-field Frobenius invariance (`main.tex` line 465)**:
     `codeFrobeniusPow_eq_self_of_baseField` proving $\widehat{\mathcal{G}}^{[i]} =
     \widehat{\mathcal{G}}$ over $\mathbb{F}_q$.
2. **Twisted Frobenius power and distinguisher for expanded Gabidulin codes (Section 6.2,
   `main.tex` lines 467–510)**:
   - `blockEntry` and `twistedFrobeniusMatPow`: $s$-th twisted Frobenius power
     $G^{(s)} = (G_{ij}^{q^s})$ of a block matrix, and `twistedFrobeniusMatPow_phiMatMatBasis`
     proving $(\Phi_{\mathcal{B}}(M))^{(s)} = \Phi_{\mathcal{B}}(M^{[s]})$.
   - `IsBlockInformationSet`, `isBlockInformationSet_expandedCode_iff`,
     `exists_isBlockInformationSet_expandedCode`, and
     `twistedFrobenius_generatedBy_eq_expandedCode_codeFrobeniusPow`: recovering
     $\widehat{\mathcal{C}}^{(s)} = \phi_{\mathcal{B}}(\mathcal{C}^{[s]})$ from any block
     information set $I$ without knowing $\mathcal{B}$.
   - **Proposition 7 (`main.tex` line 474)**:
     `finrank_sup_expandedGabidulin_twistedFrobenius` proving
     $\dim_{\mathbb{F}_q}(\widehat{\mathcal{G}} + \widehat{\mathcal{G}}^{(1)} + \cdots +
     \widehat{\mathcal{G}}^{(i)}) = \min(nm, (k + i)m)$.
   - **Proposition 8 (`main.tex` line 491)** and **Heuristic (`main.tex` line 503)**:
     `finrank_sup_expandedCode_twistedFrobenius_eq`, `exists_expandedCode_twistedFrobenius_eq`,
     `prob_expandedCode_twistedFrobenius_eq_ge`, `condProb_expandedCode_twistedFrobenius_eq_ge`,
     `TwistedFrobeniusHeuristic`, and `exists_twistedFrobeniusHeuristic`.
3. **Generic attacks: MinRank reductions and combinatorial bounds (Section 6.3,
   `main.tex` lines 511–537)**:
   - `sigmaBlockMap`
     ($\sigma_n : \mathbb{F}_q^{ns} \simeq_{\mathbb{F}_q} \mathcal{M}_{n, s}(\mathbb{F}_q)$),
     `proposal1_reduces_to_minRank`, `proposal2_reduces_to_minRank`, and combinatorial
     overdetermination bounds (`proposal1_comb_case1_bound`, `proposal1_comb_case2_bound`,
     `proposal2_comb_bound`).
4. **Parameters and performance (Section 7, `main.tex` lines 538–644)**:
   - Public-key size and information-rate formulas (`proposal1PublicKeyEntries`,
     `proposal1InfoRate`, `proposal2PublicKeyEntries`, `proposal2InfoRate`) and concrete
     verification of the suggested Table 4 parameter sets.

## Main declarations

* `Papers.arxiv_2107_01610.finrank_sup_codeFrobeniusPow_gabidulinCode`,
  `Papers.arxiv_2107_01610.prob_hasGenericFrobeniusSumDim_ge`,
  `Papers.arxiv_2107_01610.codeFrobeniusPow_eq_self_of_baseField`: Frobenius sum dimension of
  Gabidulin codes (Proposition 5), quantitative random-code generic-dimension lower bound
  (Proposition 6), and base-field Frobenius invariance.
* `Papers.arxiv_2107_01610.twistedFrobeniusMatPow`,
  `Papers.arxiv_2107_01610.twistedFrobenius_generatedBy_eq_expandedCode_codeFrobeniusPow`,
  `Papers.arxiv_2107_01610.finrank_sup_expandedGabidulin_twistedFrobenius`,
  `Papers.arxiv_2107_01610.prob_expandedCode_twistedFrobenius_eq_ge`,
  `Papers.arxiv_2107_01610.TwistedFrobeniusHeuristic`: twisted Frobenius power and expanded
  Gabidulin code distinguisher (Propositions 7, 8, and Heuristic).
* `Papers.arxiv_2107_01610.proposal1_reduces_to_minRank`,
  `Papers.arxiv_2107_01610.proposal2_reduces_to_minRank`: explicit reductions of Proposals I
  and II to MinRank instances.
* `Papers.arxiv_2107_01610.proposal1PublicKeyEntries`,
  `Papers.arxiv_2107_01610.proposal1InfoRate`,
  `Papers.arxiv_2107_01610.proposal2PublicKeyEntries`,
  `Papers.arxiv_2107_01610.proposal2InfoRate`:
  public key sizes and information rates.

## Source correspondence

* `main.tex` (`arXiv:2107.01610v3`):
  * Section 6.1 (lines 448–466): Proposition 5, Proposition 6, and
    $\widehat{\mathcal{G}}^{[i]} = \widehat{\mathcal{G}}$.
  * Section 6.2 (lines 467–510): twisted Frobenius power $G^{(s)}$, block information sets,
    Proposition 7, Proposition 8, and the random-code Heuristic.
  * Section 6.3 (lines 511–537): $\sigma_n$, MinRank reductions for
    Proposals I and II, and combinatorial attack parameter bounds.
  * Section 7 (lines 538–644): public-key size and information rate
    formulas and Table 4 parameter sets.

## Formalization Notes

See `README.md`.
-/

public section

noncomputable section

open Matrix Submodule TauCeti

namespace Papers.arxiv_2107_01610

/-! ### 1. Section 6.1: Frobenius powers of Gabidulin and base-field codes -/

section FrobeniusDimension

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

/-- **Proposition 5, submodule identity (`main.tex` line 451)**:
For an $[n, k]$ Gabidulin code $\mathcal{G} = \mathrm{Gab}_{n, k}(\bm{g})$ ($1 \le k \le n$,
$w_R(\bm{g}) = n$) and any $i \in \mathbb{N}$,
$$\mathcal{G} + \mathcal{G}^{[1]} + \cdots + \mathcal{G}^{[i]} =
\mathrm{Gab}_{n, \min(n, k + i)}(\bm{g}).$$ -/
theorem sup_codeFrobeniusPow_gabidulinCode_eq {n k : ℕ} {g : Fin n → E}
    (hg : rankWeight F g = n) (hk : 1 ≤ k) (i : ℕ) :
    ((⨆ r ∈ Finset.Iic i, codeFrobeniusPow F r (gabidulinCode F k g)) :
      LinearCode E (Fin n)) =
      gabidulinCode F (min n (k + i)) g := by
  apply le_antisymm
  · rw [iSup₂_le_iff]
    intro r hr
    rw [Finset.mem_Iic] at hr
    rw [gabidulinCode_def, ← generatedBy_matFrobeniusPow, Matrix.generatedBy_le_iff]
    intro s
    have hrow :
        (matFrobeniusPow (Fintype.card F) r (gabidulinGenMatrix (Fintype.card F) k g)).row s =
          vecFrobeniusPow (Fintype.card F) (r + (s : ℕ)) g := by
      ext j
      simp only [row_matFrobeniusPow, row_gabidulinGenMatrix, vecFrobeniusPow_vecFrobeniusPow,
        Nat.add_comm (s : ℕ) r]
    rw [hrow]
    by_cases hle : k + i ≤ n
    · have hmin : min n (k + i) = k + i := Nat.min_eq_right hle
      rw [hmin]
      have hidx : r + (s : ℕ) < k + i := by omega
      have hrow' : vecFrobeniusPow (Fintype.card F) (r + (s : ℕ)) g =
          (gabidulinGenMatrix (Fintype.card F) (k + i) g).row ⟨r + (s : ℕ), hidx⟩ := rfl
      rw [hrow', gabidulinCode_def]
      exact Matrix.row_mem_generatedBy _ _
    · have hmin : min n (k + i) = n := Nat.min_eq_left (by omega)
      rw [hmin, gabidulinCode_self_eq_top F hg]
      exact Submodule.mem_top
  · rw [gabidulinCode_def, Matrix.generatedBy_le_iff]
    intro m
    have hm_lt : (m : ℕ) < k + i := Nat.lt_of_lt_of_le m.2 (Nat.min_le_right n (k + i))
    let r : ℕ := if (m : ℕ) < k then 0 else (m : ℕ) - (k - 1)
    let s : ℕ := if (m : ℕ) < k then (m : ℕ) else k - 1
    have hr_le : r ≤ i := by
      dsimp [r]
      split_ifs <;> omega
    have hs_lt : s < k := by
      dsimp [s]
      split_ifs <;> omega
    have hrs_eq : r + s = (m : ℕ) := by
      dsimp [r, s]
      split_ifs <;> omega
    refine Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem (Finset.mem_Iic.mpr hr_le) ?_)
    have hrow_s : vecFrobeniusPow (Fintype.card F) s g ∈ gabidulinCode F k g := by
      have heq : vecFrobeniusPow (Fintype.card F) s g =
          (gabidulinGenMatrix (Fintype.card F) k g).row ⟨s, hs_lt⟩ := rfl
      rw [heq, gabidulinCode_def]
      exact Matrix.row_mem_generatedBy _ _
    have hmem := vecFrobeniusPow_mem_codeFrobeniusPow F r hrow_s
    have hcomp : vecFrobeniusPow (Fintype.card F) r (vecFrobeniusPow (Fintype.card F) s g) =
        (gabidulinGenMatrix (Fintype.card F) (min n (k + i)) g).row m := by
      rw [vecFrobeniusPow_vecFrobeniusPow, Nat.add_comm s r, hrs_eq]
      rfl
    rwa [hcomp] at hmem

/-- **Proposition 5 (`main.tex` line 451)**:
Let $\mathcal{G} \subseteq E^{\mathrm{Fin}\ n}$ be an $[n, k]$ Gabidulin code ($1 \le k \le n$,
$w_R(\bm{g}) = n$). For every $i \in \mathbb{N}$,
$$\dim_E(\mathcal{G} + \mathcal{G}^{[1]} + \cdots + \mathcal{G}^{[i]}) = \min(n, k + i).$$ -/
theorem finrank_sup_codeFrobeniusPow_gabidulinCode {n k : ℕ} {g : Fin n → E}
    (hg : rankWeight F g = n) (hk : 1 ≤ k) (i : ℕ) :
    Module.finrank E
      ((⨆ r ∈ Finset.Iic i, codeFrobeniusPow F r (gabidulinCode F k g)) :
        LinearCode E (Fin n)) =
      min n (k + i) := by
  rw [sup_codeFrobeniusPow_gabidulinCode_eq hg hk i,
    finrank_gabidulinCode F hg (Nat.min_le_left n (k + i))]

/-- **Proposition 6, deterministic upper bound (`main.tex` line 458)**:
For any $[n, k]$ linear code $\mathcal{C} \subseteq E^{\mathrm{Fin}\ n}$ over $E / F$ and any
$i \in \mathbb{N}$,
$$\dim_E(\mathcal{C} + \mathcal{C}^{[1]} + \cdots + \mathcal{C}^{[i]}) \le
\min(n, k(i + 1)).$$ -/
theorem finrank_sup_codeFrobeniusPow_le [FiniteDimensional F E] {n : ℕ}
    (C : LinearCode E (Fin n)) (i : ℕ) :
    Module.finrank E
      ((⨆ r ∈ Finset.Iic i, codeFrobeniusPow F r C) : LinearCode E (Fin n)) ≤
      min n (Module.finrank E C * (i + 1)) := by
  refine le_min ?_ ?_
  · have hle := Submodule.finrank_le
      ((⨆ r ∈ Finset.Iic i, codeFrobeniusPow F r C) : LinearCode E (Fin n))
    simpa [Module.finrank_fintype_fun_eq_card] using hle
  · induction i with
    | zero =>
      have hiic0 : Finset.Iic (0 : ℕ) = {0} := by ext x; simp
      have h0 : ((⨆ r ∈ Finset.Iic 0, codeFrobeniusPow F r C) : LinearCode E (Fin n)) = C := by
        rw [hiic0, Finset.iSup_singleton, codeFrobeniusPow_zero]
      rw [h0]
      simp
    | succ i ih =>
      have hiic : Finset.Iic (i + 1) = insert (i + 1) (Finset.Iic i) := by
        ext x
        simp only [Finset.mem_Iic, Finset.mem_insert]
        omega
      rw [hiic, Finset.iSup_insert]
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
        (codeFrobeniusPow F (i + 1) C)
        ((⨆ r ∈ Finset.Iic i, codeFrobeniusPow F r C) : LinearCode E (Fin n))
      rw [finrank_codeFrobeniusPow] at hgrass
      have hmul : Module.finrank E C * (i + 1 + 1) =
          Module.finrank E C + Module.finrank E C * (i + 1) := by ring
      omega

/-- **Proposition 6 (`main.tex` line 458)**:
Predicate asserting that an $[n, k]$ linear code $\mathcal{C} \subseteq E^{\mathrm{Fin}\ n}$
attains the generic Frobenius-sum dimension $\dim_E(\mathcal{C} + \mathcal{C}^{[1]} + \cdots +
\mathcal{C}^{[i]}) = \min(n, k(i + 1))$. -/
@[expose] def HasGenericFrobeniusSumDim {n : ℕ} (i : ℕ) (C : LinearCode E (Fin n)) : Prop :=
  Module.finrank E ((⨆ r ∈ Finset.Iic i, codeFrobeniusPow F r C) : LinearCode E (Fin n)) =
    min n (Module.finrank E C * (i + 1))

omit [Field F] [Algebra F E] in
/-- Definitional unfolding of `HasGenericFrobeniusSumDim`. -/
@[simp, grind =] theorem hasGenericFrobeniusSumDim_iff {n i : ℕ} {C : LinearCode E (Fin n)} :
    HasGenericFrobeniusSumDim (F := F) i C ↔
      Module.finrank E ((⨆ r ∈ Finset.Iic i, codeFrobeniusPow F r C) : LinearCode E (Fin n)) =
        min n (Module.finrank E C * (i + 1)) := Iff.rfl

omit [Field F] [Algebra F E] in
/-- Unpacking the Frobenius-sum dimension equality from `HasGenericFrobeniusSumDim`. -/
theorem HasGenericFrobeniusSumDim.finrank_eq {n i : ℕ} {C : LinearCode E (Fin n)}
    (h : HasGenericFrobeniusSumDim (F := F) i C) :
    Module.finrank E ((⨆ r ∈ Finset.Iic i, codeFrobeniusPow F r C) : LinearCode E (Fin n)) =
      min n (Module.finrank E C * (i + 1)) := h

omit [Field F] [Algebra F E] in
/-- Every $[n, k]$ linear code satisfies `HasGenericFrobeniusSumDim 0 C`. -/
theorem hasGenericFrobeniusSumDim_zero {n : ℕ} (C : LinearCode E (Fin n)) :
    HasGenericFrobeniusSumDim (F := F) 0 C := by
  have hle : Module.finrank E C ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hiic0 : Finset.Iic (0 : ℕ) = {0} := by ext x; simp
  have h0 : ((⨆ r ∈ Finset.Iic 0, codeFrobeniusPow F r C) : LinearCode E (Fin n)) = C := by
    rw [hiic0, Finset.iSup_singleton, codeFrobeniusPow_zero]
  rw [HasGenericFrobeniusSumDim, h0]
  simp [Nat.min_eq_right hle]

private def frobBlockSize (k n i : ℕ) (r : Fin k) : ℕ :=
  let d := min n (k * (i + 1))
  d / k + if (r : ℕ) < d % k then 1 else 0

private lemma one_le_frobBlockSize {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (i : ℕ) (r : Fin k) :
    1 ≤ frobBlockSize k n i r := by
  dsimp [frobBlockSize]
  have hd : k ≤ min n (k * (i + 1)) := le_min hkn (Nat.le_mul_of_pos_right k (Nat.succ_pos i))
  have hdiv : 1 ≤ min n (k * (i + 1)) / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hd)
  omega

private lemma frobBlockSize_le {k n : ℕ} (hk : 1 ≤ k) (i : ℕ) (r : Fin k) :
    frobBlockSize k n i r ≤ i + 1 := by
  dsimp [frobBlockSize]
  set d := min n (k * (i + 1))
  have hle : d ≤ k * (i + 1) := min_le_right n (k * (i + 1))
  by_cases hfull : d = k * (i + 1)
  · have hdiv : d / k = i + 1 := by rw [hfull, Nat.mul_div_right _ hk]
    have hmod : d % k = 0 := by rw [hfull, Nat.mul_mod_right]
    simp [hdiv, hmod]
  · have hlt : d < k * (i + 1) := lt_of_le_of_ne hle hfull
    have hdiv : d / k < i + 1 := Nat.div_lt_of_lt_mul hlt
    split_ifs <;> omega

private lemma sum_frobBlockSize (k n i : ℕ) :
    ∑ r : Fin k, frobBlockSize k n i r = min n (k * (i + 1)) := by
  by_cases hk : k = 0
  · subst hk
    simp
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    set d := min n (k * (i + 1))
    dsimp [frobBlockSize]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hmod_le : d % k ≤ k := (Nat.mod_lt d hk_pos).le
    have hif : ∑ r : Fin k, (if (r : ℕ) < d % k then 1 else 0) = d % k := by
      have hsub : (Finset.univ.filter fun r : Fin k ↦ (r : ℕ) < d % k) =
          Finset.map ⟨Fin.castLE hmod_le, Fin.castLE_injective hmod_le⟩ Finset.univ := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hr
          exact ⟨⟨r.1, hr⟩, rfl⟩
        · rintro ⟨s, rfl⟩
          exact s.2
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hsub, Finset.card_map,
        Finset.card_univ, Fintype.card_fin]
    rw [hif]
    exact Nat.div_add_mod d k

private def frobBlockOffset (k n i : ℕ) (r : Fin k) : ℕ :=
  let d := min n (k * (i + 1))
  (r : ℕ) * (d / k) + min (r : ℕ) (d % k)

private lemma frobBlockOffset_add_lt {k n : ℕ} (_hk : 1 ≤ k) (i : ℕ)
    (r : Fin k) (s : Fin (frobBlockSize k n i r)) :
    frobBlockOffset k n i r + (s : ℕ) < n := by
  dsimp [frobBlockOffset, frobBlockSize] at s ⊢
  let d := min n (k * (i + 1))
  have hd_le : d ≤ n := min_le_left n (k * (i + 1))
  have hr_lt : (r : ℕ) < k := r.2
  have hs_lt : (s : ℕ) < d / k + if (r : ℕ) < d % k then 1 else 0 := s.2
  have hdiv_mod : k * (d / k) + d % k = d := Nat.div_add_mod d k
  have hbound : (r : ℕ) * (d / k) + min (r : ℕ) (d % k) + (s : ℕ) < d := by
    by_cases hlt : (r : ℕ) < d % k
    · have hmin : min (r : ℕ) (d % k) = r := min_eq_left hlt.le
      have hmul : ((r : ℕ) + 1) * (d / k) ≤ k * (d / k) := Nat.mul_le_mul_right _ hr_lt
      have hs_le : (s : ℕ) ≤ d / k := by simp only [hlt, ↓reduceIte] at hs_lt; omega
      have hr1 : (r : ℕ) + 1 ≤ d % k := hlt
      nlinarith
    · have hge : d % k ≤ r := not_lt.mp hlt
      have hmin : min (r : ℕ) (d % k) = d % k := min_eq_right hge
      have hmul : ((r : ℕ) + 1) * (d / k) ≤ k * (d / k) := Nat.mul_le_mul_right _ hr_lt
      have hs_lt' : (s : ℕ) < d / k := by simp only [hlt, ↓reduceIte] at hs_lt; omega
      nlinarith
  exact lt_of_lt_of_le hbound hd_le

private def frobColEmbed {k n : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    (r : Fin k) × Fin (frobBlockSize k n i r) ↪ Fin n where
  toFun p := ⟨frobBlockOffset k n i p.1 + (p.2 : ℕ), frobBlockOffset_add_lt hk i p.1 p.2⟩
  inj' p₁ p₂ h := by
    have hval : frobBlockOffset k n i p₁.1 + (p₁.2 : ℕ) =
        frobBlockOffset k n i p₂.1 + (p₂.2 : ℕ) := congrArg Fin.val h
    have hmono : ∀ r₁ r₂ : Fin k, r₁ < r₂ →
        frobBlockOffset k n i r₁ + frobBlockSize k n i r₁ ≤ frobBlockOffset k n i r₂ := by
      intro r₁ r₂ hr
      dsimp [frobBlockOffset, frobBlockSize]
      set d := min n (k * (i + 1))
      have hr12 : (r₁ : ℕ) + 1 ≤ (r₂ : ℕ) := hr
      have hmul : ((r₁ : ℕ) + 1) * (d / k) ≤ (r₂ : ℕ) * (d / k) := Nat.mul_le_mul_right _ hr12
      by_cases h1 : (r₁ : ℕ) < d % k
      · have hmin1 : min (r₁ : ℕ) (d % k) = r₁ := min_eq_left h1.le
        have hmin2 : (r₁ : ℕ) + 1 ≤ min (r₂ : ℕ) (d % k) := le_min hr12 h1
        rw [hmin1]; simp only [h1, ↓reduceIte]; nlinarith
      · have hge1 : d % k ≤ r₁ := not_lt.mp h1
        have hmin1 : min (r₁ : ℕ) (d % k) = d % k := min_eq_right hge1
        have hmin2 : min (r₂ : ℕ) (d % k) = d % k := min_eq_right (hge1.trans hr.le)
        rw [hmin1, hmin2]; simp only [h1, ↓reduceIte]; nlinarith
    rcases p₁ with ⟨r₁, s₁⟩
    rcases p₂ with ⟨r₂, s₂⟩
    dsimp only at hval
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · have := hmono r₁ r₂ hlt; have hs := s₁.2; omega
    · have hs : (s₁ : ℕ) = (s₂ : ℕ) := by omega
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hs))
    · have := hmono r₂ r₁ hgt; have hs := s₂.2; omega

private def frobSubmatrix (q k n i : ℕ) (hk : 1 ≤ k) (G : Matrix (Fin k) (Fin n) E) :
    Matrix ((r : Fin k) × Fin (frobBlockSize k n i r))
      ((r : Fin k) × Fin (frobBlockSize k n i r)) E :=
  Matrix.of fun p p' ↦ (G p.1 (frobColEmbed hk i p')) ^ (q ^ (p.2 : ℕ))

private lemma frobSubmatrix_det_ne_zero_imp [FiniteDimensional F E] {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (i : ℕ) (G : Matrix (Fin k) (Fin n) E)
    (hdet : (frobSubmatrix (Fintype.card F) k n i hk G).det ≠ 0) :
    LinearIndependent E G.row ∧
      HasGenericFrobeniusSumDim (F := F) i G.generatedBy := by
  let M := frobSubmatrix (Fintype.card F) k n i hk G
  have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit hdet)
  have hM_li : LinearIndependent E M.row :=
    Matrix.vecMul_injective_iff.mp (Matrix.vecMul_injective_iff_isUnit.mpr hM_unit)
  have hG_li : LinearIndependent E G.row := by
    let idx0 : Fin k → (r : Fin k) × Fin (frobBlockSize k n i r) :=
      fun r ↦ ⟨r, ⟨0, one_le_frobBlockSize hk hkn i r⟩⟩
    have hidx0_inj : Function.Injective idx0 :=
      fun r₁ r₂ h ↦ by simpa [idx0] using congrArg Sigma.fst h
    have hsub_li := hM_li.comp idx0 hidx0_inj
    rw [Fintype.linearIndependent_iff] at hsub_li ⊢
    intro c hc; apply hsub_li; ext p'
    simpa [M, frobSubmatrix, idx0, Matrix.row_apply] using congrFun hc (frobColEmbed hk i p')
  have hfinrank_G : Module.finrank E G.generatedBy = k := by
    have h := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G) hG_li
    simpa using h.symm
  refine ⟨hG_li, ?_⟩
  let S : LinearCode E (Fin n) := ⨆ r ∈ Finset.Iic i, codeFrobeniusPow F r G.generatedBy
  have hupper : Module.finrank E S ≤ min n (Module.finrank E G.generatedBy * (i + 1)) :=
    finrank_sup_codeFrobeniusPow_le G.generatedBy i
  rw [hfinrank_G] at hupper
  let v : (r : Fin k) × Fin (frobBlockSize k n i r) → (Fin n → E) :=
    fun p ↦ vecFrobeniusPow (Fintype.card F) (p.2 : ℕ) (G.row p.1)
  have hv_mem : ∀ p, v p ∈ S := fun p ↦
    Submodule.mem_iSup_of_mem (p.2 : ℕ) (Submodule.mem_iSup_of_mem
      (Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp (lt_of_lt_of_le p.2.2 (frobBlockSize_le hk i p.1))))
      (vecFrobeniusPow_mem_codeFrobeniusPow F (p.2 : ℕ) (Matrix.row_mem_generatedBy G p.1)))
  have hv_li : LinearIndependent E v := by
    rw [Fintype.linearIndependent_iff] at hM_li ⊢
    intro c hc; apply hM_li; ext p'
    simpa [M, frobSubmatrix, v, Matrix.row_apply] using congrFun hc (frobColEmbed hk i p')
  let vS : (r : Fin k) × Fin (frobBlockSize k n i r) → S := fun p ↦ ⟨v p, hv_mem p⟩
  have hvS_li : LinearIndependent E vS := by
    rw [Fintype.linearIndependent_iff] at hv_li ⊢
    intro c hc; apply hv_li; simpa using congrArg Subtype.val hc
  have hlower : Fintype.card ((r : Fin k) × Fin (frobBlockSize k n i r)) ≤ Module.finrank E S :=
    hvS_li.fintype_card_le_finrank
  rw [Fintype.card_sigma] at hlower
  simp only [Fintype.card_fin, sum_frobBlockSize] at hlower
  rw [HasGenericFrobeniusSumDim, hfinrank_G]
  exact le_antisymm hupper hlower

private lemma exists_good_genMatrix [FiniteDimensional F E] {n k : ℕ}
    (hk : 1 ≤ k) (_hkn : k ≤ n) (hnm : n ≤ Module.finrank F E) (i : ℕ) :
    ∃ G : Matrix (Fin k) (Fin n) E,
      (frobSubmatrix (Fintype.card F) k n i hk G).det ≠ 0 := by
  classical
  let B := Module.finBasis F E
  have hbs : ∀ (r : Fin k) (s : Fin (frobBlockSize k n i r)), (s : ℕ) < Module.finrank F E := by
    intro r s
    have hle : frobBlockSize k n i r ≤ ∑ r' : Fin k, frobBlockSize k n i r' :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    rw [sum_frobBlockSize] at hle
    exact lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le s.2 hle) (min_le_left _ _)) hnm
  let G0 : Matrix (Fin k) (Fin n) E := Matrix.of fun r c ↦
    ∑ s : Fin (frobBlockSize k n i r),
      if c = frobColEmbed hk i ⟨r, s⟩ then B ⟨(s : ℕ), hbs r s⟩ else 0
  have hG0_apply : ∀ r r' s',
      G0 r (frobColEmbed hk i ⟨r', s'⟩) =
        if r = r' then B ⟨(s' : ℕ), hbs r' s'⟩ else 0 := by
    intro r r' s'
    dsimp [G0]
    by_cases hr : r = r'
    · subst hr
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single s']
      · simp
      · intro s _ hne
        have hinj : frobColEmbed hk i ⟨r, s'⟩ ≠ frobColEmbed hk i ⟨r, s⟩ := by
          intro h
          have := (frobColEmbed hk i).injective h
          exact hne (eq_of_heq (Sigma.ext_iff.mp this).2).symm
        simp [hinj]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ s'))
    · simp only [hr, ↓reduceIte]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hne : frobColEmbed hk i ⟨r', s'⟩ ≠ frobColEmbed hk i ⟨r, s⟩ := by
        intro h
        exact hr ((Sigma.ext_iff.mp ((frobColEmbed hk i).injective h)).1).symm
      simp [hne]
  let M0 := frobSubmatrix (Fintype.card F) k n i hk G0
  have hM0_li : LinearIndependent E M0.row := by
    rw [Fintype.linearIndependent_iff]
    intro u hu ⟨r', s'⟩
    have heval : ∀ t' : Fin (frobBlockSize k n i r'),
        ∑ s : Fin (frobBlockSize k n i r'),
          u ⟨r', s⟩ * (B ⟨(t' : ℕ), hbs r' t'⟩) ^ (Fintype.card F ^ (s : ℕ)) = 0 := by
      intro t'
      have hp := congrFun hu ⟨r', t'⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp
      rw [Fintype.sum_sigma] at hp
      have hinner : ∀ r : Fin k, r ≠ r' →
          ∑ s : Fin (frobBlockSize k n i r), u ⟨r, s⟩ * M0.row ⟨r, s⟩ ⟨r', t'⟩ = 0 := by
        intro r hr
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have h0 : G0 r (frobColEmbed hk i ⟨r', t'⟩) = 0 := by simp [hG0_apply, hr]
        have hqpow : 0 < Fintype.card F ^ (s : ℕ) := pow_pos Fintype.card_pos _
        simp [M0, frobSubmatrix, Matrix.row_apply, h0, zero_pow hqpow.ne']
      rw [Finset.sum_eq_single r' (fun r _ hr ↦ hinner r hr)
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ r')))] at hp
      simpa [M0, frobSubmatrix, Matrix.row_apply, hG0_apply] using hp
    let g_r : Fin (frobBlockSize k n i r') → E := fun t' ↦ B ⟨(t' : ℕ), hbs r' t'⟩
    have hg_li : LinearIndependent F g_r := by
      have hinj : Function.Injective (fun t' : Fin (frobBlockSize k n i r') ↦
          (⟨(t' : ℕ), hbs r' t'⟩ : Fin (Module.finrank F E))) :=
        fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)
      exact B.linearIndependent.comp _ hinj
    have hg_wt : rankWeight F g_r = frobBlockSize k n i r' := by
      simpa [Fintype.card_fin] using (rankWeight_eq_card_iff_linearIndependent F).mpr hg_li
    have hgab := linearIndependent_row_gabidulinGenMatrix F hg_wt (le_refl _)
    rw [Fintype.linearIndependent_iff] at hgab
    have hzero := hgab (fun s ↦ u ⟨r', s⟩) (by
      ext t'
      simpa [g_r, smul_eq_mul] using heval t')
    exact hzero s'
  have hM0_unit : IsUnit M0 :=
    Matrix.vecMul_injective_iff_isUnit.mp (Matrix.vecMul_injective_iff.mpr hM0_li)
  exact ⟨G0, (Matrix.isUnit_iff_isUnit_det M0).mp hM0_unit |>.ne_zero⟩

private lemma totalDegree_sum_le_of_le {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (D : ℕ)
    (hf : ∀ x ∈ s, (f x).totalDegree ≤ D) : (∑ x ∈ s, f x).totalDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a t))
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)))

private lemma totalDegree_prod_le {σ R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ x ∈ s, f x).totalDegree ≤ ∑ x ∈ s, (f x).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- **Proposition 6, unconditional existence (`main.tex` line 458)**:
For all $k \le n \le \dim_F E$ and every $i \in \mathbb{N}$, there exists an $[n, k]$ linear code
$\mathcal{C} \subseteq E^{\mathrm{Fin}\ n}$ satisfying `HasGenericFrobeniusSumDim i C`. -/
theorem exists_hasGenericFrobeniusSumDim [FiniteDimensional F E] {n k : ℕ}
    (hkn : k ≤ n) (hnm : n ≤ Module.finrank F E) (i : ℕ) :
    ∃ C : LinearCode E (Fin n),
      Module.finrank E C = k ∧ HasGenericFrobeniusSumDim (F := F) i C := by
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨⊥, finrank_bot E _, ?_⟩
    have hbot : ∀ r : ℕ, codeFrobeniusPow F r (⊥ : LinearCode E (Fin n)) = ⊥ := by
      intro r; rw [codeFrobeniusPow_def]
      refine le_antisymm (Submodule.span_le.mpr ?_) bot_le
      rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_bot] at hv ⊢; subst hv; ext j
      simp [zero_pow (pow_pos Fintype.card_pos r).ne']
    rw [HasGenericFrobeniusSumDim, finrank_bot]; simp only [zero_mul, Nat.min_zero]
    have hsup : ((⨆ r ∈ Finset.Iic i, codeFrobeniusPow F r (⊥ : LinearCode E (Fin n))) :
        LinearCode E (Fin n)) = ⊥ := le_antisymm (iSup₂_le fun r _ ↦ (hbot r).le) bot_le
    rw [hsup, finrank_bot]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    obtain ⟨G, hdet⟩ := exists_good_genMatrix (F := F) (E := E) hk1 hkn hnm i
    obtain ⟨hG_li, hgen⟩ := frobSubmatrix_det_ne_zero_imp (F := F) hk1 hkn i G hdet
    have hfin : Module.finrank E G.generatedBy = k := by
      have h := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (Matrix.isGeneratorMatrix_generatedBy G) hG_li
      simpa using h.symm
    exact ⟨G.generatedBy, hfin, hgen⟩

/-- **Proposition 6, Schwartz–Zippel failure-count bound (`main.tex` line 458)**:
For $1 \le k \le n \le m = \dim_F E$ and any $i \in \mathbb{N}$, the number of generator matrices
$G \in \mathcal{M}_{k, n}(E)$ that fail to have full rank $k$ or fail
`HasGenericFrobeniusSumDim i G.generatedBy` is at most
$\left(k \sum_{s=0}^i q^s\right) \cdot |E|^{k n - 1}$. -/
theorem card_genMatrix_not_hasGenericFrobeniusSumDim_le
    [FiniteDimensional F E] {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnm : n ≤ Module.finrank F E) (i : ℕ) :
    Nat.card {G : Matrix (Fin k) (Fin n) E //
        ¬ (LinearIndependent E G.row ∧
          HasGenericFrobeniusSumDim (F := F) i G.generatedBy)} ≤
      (k * ∑ s ∈ Finset.range (i + 1), Fintype.card F ^ s) *
        (Nat.card E) ^ (k * n - 1) := by
  classical
  have : Finite E := Module.finite_of_finite F
  let _ : Fintype E := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let eVar : Fin k × Fin n ≃ Fin (k * n) := finProdFinEquiv
  let M_poly : Matrix ((r : Fin k) × Fin (frobBlockSize k n i r))
      ((r : Fin k) × Fin (frobBlockSize k n i r)) (MvPolynomial (Fin (k * n)) E) :=
    Matrix.of fun p p' ↦
      (MvPolynomial.X (eVar (p.1, frobColEmbed hk i p'))) ^ (Fintype.card F ^ (p.2 : ℕ))
  let P : MvPolynomial (Fin (k * n)) E := M_poly.det
  let vOfG : Matrix (Fin k) (Fin n) E ≃ (Fin (k * n) → E) :=
    { toFun := fun G idx ↦ G (eVar.symm idx).1 (eVar.symm idx).2
      invFun := fun v r c ↦ v (eVar (r, c))
      left_inv := fun G ↦ by ext r c; simp
      right_inv := fun v ↦ by ext idx; simp }
  have heval_P : ∀ G : Matrix (Fin k) (Fin n) E,
      MvPolynomial.eval (vOfG G) P = (frobSubmatrix (Fintype.card F) k n i hk G).det := by
    intro G; dsimp [P]; rw [RingHom.map_det]; congr 1; ext p p'
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M_poly, Matrix.of_apply, map_pow,
      MvPolynomial.eval_X, frobSubmatrix]
    have hv : vOfG G (eVar (p.1, frobColEmbed hk i p')) = G p.1 (frobColEmbed hk i p') := by
      change G (eVar.symm (eVar (p.1, frobColEmbed hk i p'))).1
        (eVar.symm (eVar (p.1, frobColEmbed hk i p'))).2 = _
      rw [Equiv.symm_apply_apply]
    rw [hv]
  have hP_ne : P ≠ 0 := by
    obtain ⟨G0, hG0⟩ := exists_good_genMatrix (F := F) (E := E) hk hkn hnm i
    intro h0
    have hval := congrArg (MvPolynomial.eval (vOfG G0)) h0
    rw [heval_P G0, map_zero] at hval; exact hG0 hval
  have hP_deg : P.totalDegree ≤ k * ∑ s ∈ Finset.range (i + 1), Fintype.card F ^ s := by
    dsimp [P]; rw [Matrix.det_apply]
    refine totalDegree_sum_le_of_le _ _ _ fun σ _ ↦ ?_
    have hsmul : (Equiv.Perm.sign σ • ∏ p, M_poly (σ p) p).totalDegree ≤
        (∏ p, M_poly (σ p) p).totalDegree := by
      have hz : Equiv.Perm.sign σ • (∏ p, M_poly (σ p) p) =
          MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : E) * (∏ p, M_poly (σ p) p) := by
        rw [Units.smul_def, zsmul_eq_mul, map_intCast]
      rw [hz]
      exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])
    refine hsmul.trans ((totalDegree_prod_le _ _).trans ?_)
    have hprod_le : ∑ p : (r : Fin k) × Fin (frobBlockSize k n i r),
          (M_poly (σ p) p).totalDegree ≤
        ∑ p : (r : Fin k) × Fin (frobBlockSize k n i r), Fintype.card F ^ ((σ p).2 : ℕ) := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      dsimp [M_poly]
      exact (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
    refine hprod_le.trans ?_
    have hperm : ∑ p : (r : Fin k) × Fin (frobBlockSize k n i r),
          Fintype.card F ^ ((σ p).2 : ℕ) =
        ∑ p : (r : Fin k) × Fin (frobBlockSize k n i r), Fintype.card F ^ (p.2 : ℕ) :=
      Fintype.sum_equiv σ _ _ fun _ ↦ rfl
    rw [hperm, Fintype.sum_sigma]
    calc ∑ r : Fin k, ∑ s : Fin (frobBlockSize k n i r), Fintype.card F ^ (s : ℕ)
        ≤ ∑ r : Fin k, ∑ s ∈ Finset.range (i + 1), Fintype.card F ^ s := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [← Fin.sum_univ_eq_sum_range (fun s ↦ Fintype.card F ^ s)]
          let emb : Fin (frobBlockSize k n i r) ↪ Fin (i + 1) :=
            Fin.castLEEmb (frobBlockSize_le hk i r)
          calc ∑ s : Fin (frobBlockSize k n i r), Fintype.card F ^ (s : ℕ)
              = ∑ s ∈ Finset.univ.map emb, Fintype.card F ^ (s : ℕ) := by
                rw [Finset.sum_map]; rfl
            _ ≤ ∑ s : Fin (i + 1), Fintype.card F ^ (s : ℕ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun _ _ _ ↦ Nat.zero_le _
      _ = k * ∑ s ∈ Finset.range (i + 1), Fintype.card F ^ s := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hSZ := PaperLib.MvPolynomial.card_filter_le_orderAt_mul_le
    (R := E) hP_ne (fun _ : Fin (k * n) ↦ (Finset.univ : Finset E)) (fun _ ↦ Finset.card_univ) 1
  rw [mul_one] at hSZ
  have hpi : Fintype.piFinset (fun _ : Fin (k * n) ↦ (Finset.univ : Finset E)) = Finset.univ := by
    ext x; simp
  rw [hpi] at hSZ
  let sBad := Finset.univ.filter fun G : Matrix (Fin k) (Fin n) E ↦
    ¬ (LinearIndependent E G.row ∧ HasGenericFrobeniusSumDim (F := F) i G.generatedBy)
  let sDet := Finset.univ.filter fun G : Matrix (Fin k) (Fin n) E ↦
    (frobSubmatrix (Fintype.card F) k n i hk G).det = 0
  have hbad_sub : sBad ⊆ sDet := by
    intro G hG; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sBad, sDet] at hG ⊢
    by_contra hne; exact hG (frobSubmatrix_det_ne_zero_imp hk hkn i G hne)
  have hcard_eq : sDet.card =
      (Finset.univ.filter fun x : Fin (k * n) → E ↦ (1 : ℕ∞) ≤ P.orderAt x).card := by
    refine Finset.card_bij (fun G _ ↦ vOfG G) ?_ (fun _ _ _ _ h ↦ vOfG.injective h) ?_
    · intro G hG; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sDet] at hG ⊢
      rw [Order.one_le_iff_pos, MvPolynomial.orderAt_pos_iff, heval_P, hG]
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨vOfG.symm x, ?_, vOfG.apply_symm_apply x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sDet]
      rw [Order.one_le_iff_pos, MvPolynomial.orderAt_pos_iff] at hx
      rw [← heval_P, vOfG.apply_symm_apply, hx]
  calc sBad.card
      ≤ sDet.card := Finset.card_le_card hbad_sub
    _ = (Finset.univ.filter fun x : Fin (k * n) → E ↦ (1 : ℕ∞) ≤ P.orderAt x).card := hcard_eq
    _ ≤ P.totalDegree * (Fintype.card E) ^ (k * n - 1) := hSZ
    _ ≤ (k * ∑ s ∈ Finset.range (i + 1), Fintype.card F ^ s) *
          (Fintype.card E) ^ (k * n - 1) := Nat.mul_le_mul_right _ hP_deg

/-- **Proposition 6, quantitative probability bound (`main.tex` line 458)**:
For $1 \le k \le n \le m = \dim_F E$ and any $i \in \mathbb{N}$, the fraction of generator matrices
$G \in \mathcal{M}_{k, n}(E)$ whose generated code $\mathcal{C} = \langle G \rangle_E$ has
dimension $k$ and satisfies `HasGenericFrobeniusSumDim i C` is at least
$$1 - \frac{k \sum_{s=0}^i q^s}{q^m}.$$ -/
theorem prob_hasGenericFrobeniusSumDim_ge
    [FiniteDimensional F E] {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnm : n ≤ Module.finrank F E) (i : ℕ) :
    (1 : ℝ) -
        ((k : ℝ) * ∑ s ∈ Finset.range (i + 1), (Fintype.card F : ℝ) ^ s) /
          ((Fintype.card F : ℝ) ^ Module.finrank F E) ≤
      (Nat.card {G : Matrix (Fin k) (Fin n) E //
          LinearIndependent E G.row ∧
            HasGenericFrobeniusSumDim (F := F) i G.generatedBy} : ℝ) /
        (Nat.card (Matrix (Fin k) (Fin n) E) : ℝ) := by
  classical
  have : Finite E := Module.finite_of_finite F
  let _ : Fintype E := Fintype.ofFinite E
  have hbad := card_genMatrix_not_hasGenericFrobeniusSumDim_le (F := F) (E := E) hk hkn hnm i
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at hbad ⊢
  let p : Matrix (Fin k) (Fin n) E → Prop :=
    fun G ↦ LinearIndependent E G.row ∧ HasGenericFrobeniusSumDim (F := F) i G.generatedBy
  have hsplit : ((Finset.univ.filter p).card : ℝ) =
      (Fintype.card (Matrix (Fin k) (Fin n) E) : ℝ) -
        ((Finset.univ.filter (fun G ↦ ¬ p G)).card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not p (s := Finset.univ)
    simp only [Finset.card_univ] at h
    have h' : ((Finset.univ.filter p).card : ℝ) + ((Finset.univ.filter (fun G ↦ ¬ p G)).card : ℝ) =
        (Fintype.card (Matrix (Fin k) (Fin n) E) : ℝ) := by exact_mod_cast h
    linarith
  have hcard_mat : Fintype.card (Matrix (Fin k) (Fin n) E) = (Fintype.card E) ^ (k * n) := by
    change Fintype.card (Fin k → Fin n → E) = _
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul, mul_comm n k]
  have hcard_E : Fintype.card E = Fintype.card F ^ Module.finrank F E :=
    Module.card_eq_pow_finrank (K := F) (V := E)
  have hpow_split :
      (Fintype.card E) ^ (k * n) = Fintype.card E * (Fintype.card E) ^ (k * n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.mul_pos hk (hk.trans hkn)), pow_succ']
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ Module.finrank F E := by positivity
  have hE_pos : (0 : ℝ) < Fintype.card (Matrix (Fin k) (Fin n) E) := by rw [hcard_mat]; positivity
  have hbad_real : ((Finset.univ.filter (fun G ↦ ¬ p G)).card : ℝ) ≤
      ((k : ℝ) * ∑ s ∈ Finset.range (i + 1), (Fintype.card F : ℝ) ^ s) *
        ((Fintype.card E : ℝ) ^ (k * n - 1)) := by exact_mod_cast hbad
  rw [hsplit, sub_div, div_self hE_pos.ne']
  refine sub_le_sub_left ?_ 1
  rw [div_le_div_iff₀ hE_pos hq_pos]
  calc ((Finset.univ.filter (fun G ↦ ¬ p G)).card : ℝ) * (Fintype.card F : ℝ) ^ Module.finrank F E
      ≤ (((k : ℝ) * ∑ s ∈ Finset.range (i + 1), (Fintype.card F : ℝ) ^ s) *
          ((Fintype.card E : ℝ) ^ (k * n - 1))) * (Fintype.card F : ℝ) ^ Module.finrank F E :=
        mul_le_mul_of_nonneg_right hbad_real hq_pos.le
    _ = ((k : ℝ) * ∑ s ∈ Finset.range (i + 1), (Fintype.card F : ℝ) ^ s) *
          (Fintype.card (Matrix (Fin k) (Fin n) E) : ℝ) := by
        rw [hcard_mat, hpow_split, hcard_E]; push_cast; ring

/-- **Proposition 6, conditional probability over full-rank $[n, k]$ generator matrices
(`main.tex` line 458)**:
Conditioned on $G \in \mathcal{M}_{k, n}(E)$ having full row rank $k$ (so $\langle G \rangle_E$ is
genuinely an $[n, k]$ linear code), the fraction satisfying `HasGenericFrobeniusSumDim i` is at
least $1 - \frac{k \sum_{s=0}^i q^s}{q^m}$. -/
theorem condProb_hasGenericFrobeniusSumDim_ge
    [FiniteDimensional F E] {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hnm : n ≤ Module.finrank F E) (i : ℕ) :
    (1 : ℝ) -
        ((k : ℝ) * ∑ s ∈ Finset.range (i + 1), (Fintype.card F : ℝ) ^ s) /
          ((Fintype.card F : ℝ) ^ Module.finrank F E) ≤
      (Nat.card {G : Matrix (Fin k) (Fin n) E //
          LinearIndependent E G.row ∧
            HasGenericFrobeniusSumDim (F := F) i G.generatedBy} : ℝ) /
        (Nat.card {G : Matrix (Fin k) (Fin n) E // LinearIndependent E G.row} : ℝ) := by
  classical
  have : Finite E := Module.finite_of_finite F
  let _ : Fintype E := Fintype.ofFinite E
  have hprob := prob_hasGenericFrobeniusSumDim_ge (F := F) (E := E) hk hkn hnm i
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at hprob ⊢
  rw [Fintype.card_subtype]
  let sFull := Finset.univ.filter fun G : Matrix (Fin k) (Fin n) E ↦ LinearIndependent E G.row
  have hpos_full : 0 < sFull.card := by
    obtain ⟨G0, hdet⟩ := exists_good_genMatrix (F := F) (E := E) hk hkn hnm i
    obtain ⟨hli, _⟩ := frobSubmatrix_det_ne_zero_imp (F := F) hk hkn i G0 hdet
    exact Finset.card_pos.mpr ⟨G0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli⟩⟩
  have hle_real : (sFull.card : ℝ) ≤ Fintype.card (Matrix (Fin k) (Fin n) E) := by
    exact_mod_cast Finset.card_filter_le (Finset.univ : Finset (Matrix (Fin k) (Fin n) E)) _
  exact hprob.trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hpos_full) hle_real)

/-- **Section 6.1 (`main.tex` line 465)**:
Over the base field $F = \mathbb{F}_q$ itself, the $q$-Frobenius map fixes every element
($a^{q^i} = a$), so $\mathcal{D}^{[i]} = \mathcal{D}$ for every linear code
$\mathcal{D} \subseteq F^\kappa$ and every $i \in \mathbb{N}$. -/
theorem codeFrobeniusPow_eq_self_of_baseField {κ : Type*} (i : ℕ) (D : LinearCode F κ) :
    codeFrobeniusPow F i D = D := by
  have hfix : ∀ x : F, frobeniusPow (Fintype.card F) i x = x := by
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [← frobeniusPow_frobeniusPow, ih, frobeniusPow_def, pow_one, FiniteField.pow_card]
  have himg : vecFrobeniusPow (Fintype.card F) i '' (D : Set (κ → F)) = (D : Set (κ → F)) := by
    ext v; simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have heq : vecFrobeniusPow (Fintype.card F) i w = w := funext fun j ↦ hfix (w j)
      rwa [heq]
    · exact fun hv ↦ ⟨v, hv, funext fun j ↦ hfix (v j)⟩
  rw [codeFrobeniusPow_def, himg, Submodule.span_eq]

end FrobeniusDimension

/-! ### 2. Section 6.2: Twisted Frobenius power and distinguisher for expanded Gabidulin codes -/

section TwistedFrobenius

variable {F E ι : Type*} [Field F] [Field E] [Algebra F E]

/-- The $(r, c)$-th $\iota \times \iota$ submatrix block
$G_{r, c} \in \mathcal{M}_{\iota, \iota}(F)$
of a block matrix $G \in \mathcal{M}_{\rho \times \iota, \kappa \times \iota}(F)$
(`main.tex` line 470). -/
@[expose] def blockEntry {ρ κ : Type*} (G : Matrix (ρ × ι) (κ × ι) F) (r : ρ) (c : κ) :
    Matrix ι ι F :=
  Matrix.of fun i j ↦ G (r, i) (c, j)

omit [Field F] in
/-- Entry formula for `blockEntry`. -/
@[simp, grind =]
theorem blockEntry_apply {ρ κ : Type*} (G : Matrix (ρ × ι) (κ × ι) F) (r : ρ) (c : κ) (i j : ι) :
    blockEntry G r c i j = G (r, i) (c, j) := rfl

/-- The $(r, c)$-th block of $\Phi_{\mathcal{B}}(M)$ is $\Phi_{\mathcal{B}}(M_{r, c})$. -/
@[simp]
theorem blockEntry_phiMatMatBasis {ρ κ : Type*} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι F E) (M : Matrix ρ κ E) (r : ρ) (c : κ) :
    blockEntry (phiMatMatBasis B M) r c = phiMatBasis B (M r c) := by
  ext i j
  rfl

/-- **Section 6.2 (`main.tex` line 470)**:
The $s$-th **twisted Frobenius power** $G^{(s)} = (G_{r, c}^{q^s})$ of a block matrix
$G \in \mathcal{M}_{\rho \times \iota, \kappa \times \iota}(F)$, obtained by raising each
$\iota \times \iota$ block $G_{r, c}$ to the matrix power $q^s$. -/
@[expose] def twistedFrobeniusMatPow {ρ κ : Type*} [Fintype ι] [DecidableEq ι]
    (q s : ℕ) (G : Matrix (ρ × ι) (κ × ι) F) : Matrix (ρ × ι) (κ × ι) F :=
  Matrix.of fun p q' ↦ ((blockEntry G p.1 q'.1) ^ (q ^ s)) p.2 q'.2

/-- Definitional unfolding of `twistedFrobeniusMatPow`. -/
theorem twistedFrobeniusMatPow_def {ρ κ : Type*} [Fintype ι] [DecidableEq ι]
    (q s : ℕ) (G : Matrix (ρ × ι) (κ × ι) F) :
    twistedFrobeniusMatPow q s G =
      Matrix.of fun p q' ↦ ((blockEntry G p.1 q'.1) ^ (q ^ s)) p.2 q'.2 := rfl

/-- Entry formula for `twistedFrobeniusMatPow`. -/
theorem twistedFrobeniusMatPow_apply {ρ κ : Type*} [Fintype ι] [DecidableEq ι]
    (q s : ℕ) (G : Matrix (ρ × ι) (κ × ι) F) (r : ρ) (i : ι) (c : κ) (j : ι) :
    twistedFrobeniusMatPow q s G (r, i) (c, j) = ((blockEntry G r c) ^ (q ^ s)) i j := rfl

/-- Block-entry formula for `twistedFrobeniusMatPow`. -/
@[simp] theorem blockEntry_twistedFrobeniusMatPow {ρ κ : Type*} [Fintype ι] [DecidableEq ι]
    (q s : ℕ) (G : Matrix (ρ × ι) (κ × ι) F) (r : ρ) (c : κ) :
    blockEntry (twistedFrobeniusMatPow q s G) r c = (blockEntry G r c) ^ (q ^ s) := by
  ext i j; rfl

/-- At $s = 0$, the $0$-th twisted Frobenius power is $G$ itself: $G^{(0)} = G$. -/
@[simp] theorem twistedFrobeniusMatPow_zero {ρ κ : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (G : Matrix (ρ × ι) (κ × ι) F) : twistedFrobeniusMatPow q 0 G = G := by
  ext ⟨r, i⟩ ⟨c, j⟩; simp [twistedFrobeniusMatPow, blockEntry]

/-- Fundamental commutation of twisted Frobenius power with $\Phi_{\mathcal{B}}$
(`main.tex` lines 470, 481): $(\Phi_{\mathcal{B}}(M))^{(s)} = \Phi_{\mathcal{B}}(M^{[s]})$. -/
theorem twistedFrobeniusMatPow_phiMatMatBasis {ρ κ : Type*} [Fintype F] [Fintype ι]
    [DecidableEq ι] (s : ℕ) (B : Module.Basis ι F E) (M : Matrix ρ κ E) :
    twistedFrobeniusMatPow (Fintype.card F) s (phiMatMatBasis B M) =
      phiMatMatBasis B (matFrobeniusPow (Fintype.card F) s M) := by
  ext ⟨r, i⟩ ⟨c, j⟩
  change ((blockEntry (phiMatMatBasis B M) r c) ^ (Fintype.card F ^ s)) i j =
    phiMatBasis B ((M r c) ^ (Fintype.card F ^ s)) i j
  rw [blockEntry_phiMatMatBasis, ← map_pow]

/-- The block coordinate subset $I_S = S \times \iota \subseteq \kappa \times \iota$
associated to a subset $S \subseteq \kappa$ of block indices (`main.tex` line 470). -/
@[expose] def blockCoordSet {κ : Type*} (S : Set κ) : Set (κ × ι) := S ×ˢ (Set.univ : Set ι)

omit [Field F] in
/-- Definitional unfolding of `blockCoordSet`. -/
theorem blockCoordSet_def {κ : Type*} (S : Set κ) :
    blockCoordSet (ι := ι) S = S ×ˢ (Set.univ : Set ι) := rfl

omit [Field F] in
/-- Membership characterization for `blockCoordSet`. -/
@[simp, grind =] theorem mem_blockCoordSet {κ : Type*} (S : Set κ) (p : κ × ι) :
    p ∈ blockCoordSet (ι := ι) S ↔ p.1 ∈ S := by simp [blockCoordSet]

/-- **Section 6.2 (`main.tex` line 470)**:
A subset $S \subseteq \kappa$ defines a **block information set** $I_S = S \times \iota$ of
$\widehat{\mathcal{C}} \subseteq F^{\kappa \times \iota}$ if $I_S$ is an information set of
$\widehat{\mathcal{C}}$. -/
@[expose] def IsBlockInformationSet {κ : Type*} (C : LinearCode F (κ × ι)) (S : Set κ) : Prop :=
  TauCeti.IsInformationSet C (blockCoordSet S)

/-- Definitional unfolding of `IsBlockInformationSet`. -/
@[simp, grind =] theorem isBlockInformationSet_iff {κ : Type*} {C : LinearCode F (κ × ι)}
    {S : Set κ} :
    IsBlockInformationSet C S ↔ TauCeti.IsInformationSet C (blockCoordSet S) := Iff.rfl

/-- $S \subseteq \kappa$ is a block information set of $\widehat{\mathcal{C}} =
\phi_{\mathcal{B}}(\mathcal{C})$ if and only if $S$ is an information set of $\mathcal{C}$
(`main.tex` line 470). -/
theorem isBlockInformationSet_expandedCode_iff {κ : Type*} [Finite ι]
    (B : Module.Basis ι F E) (C : LinearCode E κ) (S : Set κ) :
    IsBlockInformationSet (expandedCode B C) S ↔ TauCeti.IsInformationSet C S := by
  rw [IsBlockInformationSet, TauCeti.isInformationSet_def, TauCeti.isInformationSet_def]
  constructor
  · intro hbij
    constructor
    · intro u₁ u₂ hEq
      have h1 : (⟨phiVecBasis B κ u₁.1, phiVecBasis_mem_expandedCode B u₁.2⟩ :
          expandedCode B C) =
          ⟨phiVecBasis B κ u₂.1, phiVecBasis_mem_expandedCode B u₂.2⟩ := by
        apply hbij.1
        ext ⟨⟨j, i⟩, ⟨hj, -⟩⟩
        have hji := congrFun hEq ⟨j, hj⟩
        simp [phiVecBasis_apply, hji]
      exact Subtype.ext ((phiVecBasis B κ).injective (congrArg Subtype.val h1))
    · intro y
      let yHat : (blockCoordSet (ι := ι) S) → F := fun p ↦ phiBasis B (y ⟨p.1.1, p.2.1⟩) p.1.2
      obtain ⟨⟨c, hc⟩, hc_eq⟩ := hbij.2 yHat
      obtain ⟨u, hu, rfl⟩ := (mem_expandedCode_iff B C c).mp hc
      refine ⟨⟨u, hu⟩, ?_⟩
      ext ⟨j, hj⟩
      apply (phiBasis B).injective
      ext i
      have hji := congrFun hc_eq ⟨(j, i), ⟨hj, trivial⟩⟩
      simpa [yHat, phiVecBasis_apply] using hji
  · intro hbij
    constructor
    · intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hEq
      obtain ⟨u₁, hu₁, rfl⟩ := (mem_expandedCode_iff B C c₁).mp hc₁
      obtain ⟨u₂, hu₂, rfl⟩ := (mem_expandedCode_iff B C c₂).mp hc₂
      have hu_eq : (⟨u₁, hu₁⟩ : C) = ⟨u₂, hu₂⟩ := by
        apply hbij.1
        ext ⟨j, hj⟩
        apply (phiBasis B).injective
        ext i
        have hji := congrFun hEq ⟨(j, i), ⟨hj, trivial⟩⟩
        simpa [phiVecBasis_apply] using hji
      exact Subtype.ext (congrArg (phiVecBasis B κ) (congrArg Subtype.val hu_eq))
    · intro yHat
      let y : S → E := fun j ↦ (phiBasis B).symm fun i ↦ yHat ⟨(j.1, i), ⟨j.2, trivial⟩⟩
      obtain ⟨⟨u, hu⟩, hu_eq⟩ := hbij.2 y
      refine ⟨⟨phiVecBasis B κ u, phiVecBasis_mem_expandedCode B hu⟩, ?_⟩
      ext ⟨⟨j, i⟩, ⟨hj, -⟩⟩
      have hji : u j = y ⟨j, hj⟩ := congrFun hu_eq ⟨j, hj⟩
      change phiBasis B (u j) i = yHat ⟨(j, i), ⟨hj, trivial⟩⟩
      rw [hji]
      exact congrFun ((phiBasis B).apply_symm_apply _) i

/-- Every expanded code $\widehat{\mathcal{C}} = \phi_{\mathcal{B}}(\mathcal{C})$ admits at
least one block information set (`main.tex` line 470). -/
theorem exists_isBlockInformationSet_expandedCode {κ : Type*} [Finite κ] [Finite ι]
    (B : Module.Basis ι F E) (C : LinearCode E κ) :
    ∃ S : Set κ, S.Finite ∧ IsBlockInformationSet (expandedCode B C) S := by
  obtain ⟨S, hfin, hS⟩ := TauCeti.exists_isInformationSet C
  exact ⟨S, hfin, (isBlockInformationSet_expandedCode_iff B C S).mpr hS⟩

/-- **Section 6.2 (`main.tex` line 470)**:
If $S \subseteq \kappa$ is a block information set of $\widehat{\mathcal{C}} =
\phi_{\mathcal{B}}(\mathcal{C})$ and $G_I \in \mathcal{M}_{S \times \iota, \kappa \times \iota}(F)$
is the block-systematic generator matrix of $\widehat{\mathcal{C}}$ (whose submatrix on the
columns $I_S = S \times \iota$ is the identity matrix $1$), then:
1. $G_I = \Phi_{\mathcal{B}}(G_S)$ where $G_S = h_S.\mathrm{generatorMatrix}$ is the systematic
   generator matrix of $\mathcal{C}$ on $S$, and
2. $\widehat{\mathcal{C}}^{(s)} = \langle G_I^{(s)} \rangle_F =
   \phi_{\mathcal{B}}(\mathcal{C}^{[s]})$ for every $s \in \mathbb{N}$ (independent of the
   choice of block information set $S$). -/
theorem twistedFrobenius_generatedBy_eq_expandedCode_codeFrobeniusPow {κ : Type*} [Fintype κ]
    [DecidableEq κ] [Fintype F] [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι F E) {C : LinearCode E κ} {S : Set κ} [DecidablePred (· ∈ S)]
    (hS : IsBlockInformationSet (expandedCode B C) S)
    {GI : Matrix (S × ι) (κ × ι) F}
    (hGI_gen : (expandedCode B C).IsGeneratorMatrix GI)
    (hGI_sys : ∀ (p q : S × ι), GI p (q.1.1, q.2) = if p = q then 1 else 0) (s : ℕ) :
    let hS_code : TauCeti.IsInformationSet C S :=
      (isBlockInformationSet_expandedCode_iff B C S).mp hS
    GI = phiMatMatBasis B hS_code.generatorMatrix ∧
      (twistedFrobeniusMatPow (Fintype.card F) s GI).generatedBy =
        expandedCode B (codeFrobeniusPow F s C) := by
  intro hS_code
  have hS_gen : C.IsGeneratorMatrix hS_code.generatorMatrix := by
    rw [LinearCode.isGeneratorMatrix_iff_forall]
    have h := LinearCode.isGeneratorMatrix_iff_forall.mp
      (Matrix.isGeneratorMatrix_generatedBy hS_code.generatorMatrix)
    simpa only [hS_code.generatedBy_generatorMatrix] using h
  have hPhi_gen : (expandedCode B C).IsGeneratorMatrix (phiMatMatBasis B hS_code.generatorMatrix) :=
    isGeneratorMatrix_phiMatMatBasis B hS_gen
  have hGI_eq : GI = phiMatMatBasis B hS_code.generatorMatrix := by
    ext ⟨r, i⟩ ⟨c, j⟩
    have hrow_mem : GI.row (r, i) ∈ expandedCode B C := by
      simpa [Matrix.single_vecMul] using
        (LinearCode.isGeneratorMatrix_iff_forall.mp hGI_gen).2 (Pi.single (r, i) 1)
    have hrow_mem' : (phiMatMatBasis B hS_code.generatorMatrix).row (r, i) ∈ expandedCode B C := by
      simpa [Matrix.single_vecMul] using
        (LinearCode.isGeneratorMatrix_iff_forall.mp hPhi_gen).2 (Pi.single (r, i) 1)
    have heq_sub : (⟨GI.row (r, i), hrow_mem⟩ : expandedCode B C) =
        ⟨(phiMatMatBasis B hS_code.generatorMatrix).row (r, i), hrow_mem'⟩ := by
      apply (TauCeti.isInformationSet_def _ _).mp hS |>.1
      ext ⟨⟨q, l⟩, ⟨hq, -⟩⟩
      have h1 : GI (r, i) (q, l) = if (r, i) = (⟨q, hq⟩, l) then 1 else 0 :=
        hGI_sys (r, i) (⟨q, hq⟩, l)
      have h2 : phiMatMatBasis B hS_code.generatorMatrix (r, i) (q, l) =
          if (r, i) = (⟨q, hq⟩, l) then 1 else 0 := by
        have hsub := congrFun (congrFun hS_code.generatorMatrix_submatrix r) ⟨q, hq⟩
        simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hsub
        rw [phiMatMatBasis_apply, hsub]
        by_cases hrq : r = ⟨q, hq⟩
        · subst hrq
          simp [Finsupp.single_apply]
        · have hne_pair : (r, i) ≠ (⟨q, hq⟩, l) := fun h ↦ hrq (Prod.mk.inj h).1
          simp [hrq, hne_pair]
      exact h1.trans h2.symm
    exact congrFun (congrArg Subtype.val heq_sub) (c, j)
  refine ⟨hGI_eq, ?_⟩
  rw [hGI_eq, twistedFrobeniusMatPow_phiMatMatBasis]
  let M' := matFrobeniusPow (Fintype.card F) s hS_code.generatorMatrix
  have hmat_gen : (codeFrobeniusPow F s C).IsGeneratorMatrix M' := by
    rw [LinearCode.isGeneratorMatrix_iff_forall]
    have h := LinearCode.isGeneratorMatrix_iff_forall.mp (Matrix.isGeneratorMatrix_generatedBy M')
    simpa only [M', generatedBy_matFrobeniusPow, hS_code.generatedBy_generatorMatrix] using h
  have hphi := isGeneratorMatrix_phiMatMatBasis B hmat_gen
  rw [LinearCode.isGeneratorMatrix_iff_forall] at hphi
  have hgenM := LinearCode.isGeneratorMatrix_iff_forall.mp
    (Matrix.isGeneratorMatrix_generatedBy (phiMatMatBasis B M'))
  apply le_antisymm
  · intro v hv
    obtain ⟨a, rfl⟩ := hgenM.1 v hv
    exact hphi.2 a
  · intro v hv
    obtain ⟨a, rfl⟩ := hphi.1 v hv
    exact hgenM.2 a

private lemma expandedCode_sup {κ : Type*} [Finite ι]
    (B : Module.Basis ι F E) (C₁ C₂ : LinearCode E κ) :
    expandedCode B (C₁ ⊔ C₂) = expandedCode B C₁ ⊔ expandedCode B C₂ := by
  apply le_antisymm
  · intro c hc
    obtain ⟨v, hv, rfl⟩ := (mem_expandedCode_iff B (C₁ ⊔ C₂) c).mp hc
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add]
    exact Submodule.add_mem_sup (phiVecBasis_mem_expandedCode B hv₁)
      (phiVecBasis_mem_expandedCode B hv₂)
  · refine sup_le ?_ ?_
    · rintro c hc; obtain ⟨v, hv, rfl⟩ := (mem_expandedCode_iff B C₁ c).mp hc
      exact phiVecBasis_mem_expandedCode B (Submodule.mem_sup_left hv)
    · rintro c hc; obtain ⟨v, hv, rfl⟩ := (mem_expandedCode_iff B C₂ c).mp hc
      exact phiVecBasis_mem_expandedCode B (Submodule.mem_sup_right hv)

private lemma expandedCode_iSup_Iic {κ : Type*} [Finite ι]
    (B : Module.Basis ι F E) (P : ℕ → LinearCode E κ) (i : ℕ) :
    ((⨆ r ∈ Finset.Iic i, expandedCode B (P r)) : LinearCode F (κ × ι)) =
      expandedCode B ((⨆ r ∈ Finset.Iic i, P r) : LinearCode E κ) := by
  induction i with
  | zero =>
    have hiic0 : Finset.Iic (0 : ℕ) = {0} := by ext x; simp
    simp [hiic0]
  | succ i ih =>
    have hiic : Finset.Iic (i + 1) = insert (i + 1) (Finset.Iic i) := by
      ext x; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
    rw [hiic, Finset.iSup_insert, Finset.iSup_insert, ih, expandedCode_sup]

/-- **Proposition 7 (`main.tex` lines 474–489)**:
Let $\mathcal{G} = \mathrm{Gab}_{n, k}(\bm{g}) \subseteq E^{\mathrm{Fin}\ n}$ ($1 \le k \le n$,
$w_R(\bm{g}) = n$) and let $\widehat{\mathcal{G}} = \phi_{\mathcal{B}}(\mathcal{G}) \subseteq
F^{\mathrm{Fin}\ n \times \iota}$ ($m = |\iota|$). Since $\widehat{\mathcal{G}}^{(r)} =
\phi_{\mathcal{B}}(\mathcal{G}^{[r]})$, for every $i \in \mathbb{N}$,
$$\dim_F(\widehat{\mathcal{G}} + \widehat{\mathcal{G}}^{(1)} + \cdots +
\widehat{\mathcal{G}}^{(i)}) = \min(nm, (k + i)m).$$ -/
theorem finrank_sup_expandedGabidulin_twistedFrobenius [Fintype F] [Fintype ι]
    (B : Module.Basis ι F E)
    {n k : ℕ} {g : Fin n → E} (hg : rankWeight F g = n) (hk : 1 ≤ k) (i : ℕ) :
    Module.finrank F
      ((⨆ r ∈ Finset.Iic i, expandedCode B (codeFrobeniusPow F r (gabidulinCode F k g))) :
        LinearCode F (Fin n × ι)) =
      min (n * Fintype.card ι) ((k + i) * Fintype.card ι) := by
  rw [expandedCode_iSup_Iic, finrank_expandedCode,
    finrank_sup_codeFrobeniusPow_gabidulinCode hg hk i]
  rcases le_total n (k + i) with hle | hle
  · rw [Nat.min_eq_left hle, Nat.min_eq_left (Nat.mul_le_mul_right _ hle), mul_comm]
  · rw [Nat.min_eq_right hle, Nat.min_eq_right (Nat.mul_le_mul_right _ hle), mul_comm]

/-- **Proposition 8 (`main.tex` lines 491–499)**:
For any $[n, k]$ code $\mathcal{C} \subseteq E^{\mathrm{Fin}\ n}$ with expanded code
$\widehat{\mathcal{C}} = \phi_{\mathcal{B}}(\mathcal{C})$,
$$\dim_F(\widehat{\mathcal{C}} + \widehat{\mathcal{C}}^{(1)} + \cdots +
\widehat{\mathcal{C}}^{(i)}) = m \cdot \dim_E(\mathcal{C} + \mathcal{C}^{[1]} + \cdots +
\mathcal{C}^{[i]}),$$
which equals $\min(nm, k(i + 1)m)$ whenever $\mathcal{C}$ has generic Frobenius sum
dimension $\min(n, k(i + 1))$. -/
theorem finrank_sup_expandedCode_twistedFrobenius_eq [Fintype F] [Fintype ι]
    (B : Module.Basis ι F E)
    {n : ℕ} (C : LinearCode E (Fin n)) (i : ℕ)
    (hgen : HasGenericFrobeniusSumDim (F := F) i C) :
    Module.finrank F
      ((⨆ r ∈ Finset.Iic i, expandedCode B (codeFrobeniusPow F r C)) :
        LinearCode F (Fin n × ι)) =
      min (n * Fintype.card ι) (Module.finrank E C * (i + 1) * Fintype.card ι) := by
  rw [expandedCode_iSup_Iic, finrank_expandedCode, hgen]
  rcases le_total n (Module.finrank E C * (i + 1)) with hle | hle
  · rw [Nat.min_eq_left hle, Nat.min_eq_left (Nat.mul_le_mul_right _ hle), mul_comm]
  · rw [Nat.min_eq_right hle, Nat.min_eq_right (Nat.mul_le_mul_right _ hle), mul_comm]

/-- **Proposition 8, unconditional existence (`main.tex` lines 491–499)**:
For any $F$-basis $\mathcal{B} = (\alpha_j)_{j \in \iota}$ of $E$ ($m = |\iota|$), $k \le n \le m$,
and $i \in \mathbb{N}$, there exists an $[n, k]$ linear code $\mathcal{C} \subseteq
E^{\mathrm{Fin}\ n}$ whose expanded code $\widehat{\mathcal{C}} = \phi_{\mathcal{B}}(\mathcal{C})$
has dimension $km$ and satisfies
$$\dim_F(\widehat{\mathcal{C}} + \widehat{\mathcal{C}}^{(1)} + \cdots +
\widehat{\mathcal{C}}^{(i)}) = \min(nm, k(i + 1)m).$$ -/
theorem exists_expandedCode_twistedFrobenius_eq [Fintype F] [Fintype ι]
    (B : Module.Basis ι F E) {n k : ℕ} (hkn : k ≤ n) (hn : n ≤ Fintype.card ι) (i : ℕ) :
    ∃ C : LinearCode E (Fin n),
      Module.finrank E C = k ∧
      Module.finrank F (expandedCode B C) = k * Fintype.card ι ∧
      Module.finrank F
        ((⨆ r ∈ Finset.Iic i, expandedCode B (codeFrobeniusPow F r C)) :
          LinearCode F (Fin n × ι)) =
        min (n * Fintype.card ι) (k * (i + 1) * Fintype.card ι) := by
  have : FiniteDimensional F E := Module.Finite.of_basis B
  have hdim : Module.finrank F E = Fintype.card ι := Module.finrank_eq_card_basis B
  obtain ⟨C, hC_dim, hgen⟩ := exists_hasGenericFrobeniusSumDim (F := F) (E := E) hkn (hdim ▸ hn) i
  refine ⟨C, hC_dim, ?_, ?_⟩
  · rw [finrank_expandedCode, hC_dim, mul_comm]
  · simpa [hC_dim] using finrank_sup_expandedCode_twistedFrobenius_eq B C i hgen

/-- **Proposition 8, quantitative probability bound (`main.tex` lines 491–499)**:
For any $F$-basis $\mathcal{B} = (\alpha_j)_{j \in \iota}$ of $E$ ($m = |\iota|$),
$1 \le k \le n \le m$, and $i \in \mathbb{N}$, for a uniformly random generator matrix
$G \in \mathcal{M}_{k, n}(E)$, the expanded code $\widehat{\mathcal{C}} =
\phi_{\mathcal{B}}(\langle G \rangle_E)$ has dimension $km$ and satisfies
$$\dim_F(\widehat{\mathcal{C}} + \widehat{\mathcal{C}}^{(1)} + \cdots +
\widehat{\mathcal{C}}^{(i)}) = \min(nm, k(i + 1)m)$$
with probability at least $1 - \frac{k \sum_{s=0}^i q^s}{q^m}$. -/
theorem prob_expandedCode_twistedFrobenius_eq_ge [Fintype F] [Fintype ι]
    (B : Module.Basis ι F E) {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hn : n ≤ Fintype.card ι) (i : ℕ) :
    (1 : ℝ) -
        ((k : ℝ) * ∑ s ∈ Finset.range (i + 1), (Fintype.card F : ℝ) ^ s) /
          ((Fintype.card F : ℝ) ^ Fintype.card ι) ≤
      (Nat.card {G : Matrix (Fin k) (Fin n) E //
          Module.finrank F (expandedCode B G.generatedBy) = k * Fintype.card ι ∧
          Module.finrank F
            ((⨆ r ∈ Finset.Iic i, expandedCode B (codeFrobeniusPow F r G.generatedBy)) :
              LinearCode F (Fin n × ι)) =
            min (n * Fintype.card ι) (k * (i + 1) * Fintype.card ι)} : ℝ) /
        (Nat.card (Matrix (Fin k) (Fin n) E) : ℝ) := by
  classical
  have : FiniteDimensional F E := Module.Finite.of_basis B
  have : Finite E := Module.finite_of_finite F
  let _ : Fintype E := Fintype.ofFinite E
  have hdim : Module.finrank F E = Fintype.card ι := Module.finrank_eq_card_basis B
  have hprob := prob_hasGenericFrobeniusSumDim_ge (F := F) (E := E) hk hkn (hdim ▸ hn) i
  rw [hdim, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at hprob
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let p₁ : Matrix (Fin k) (Fin n) E → Prop :=
    fun G ↦ LinearIndependent E G.row ∧ HasGenericFrobeniusSumDim (F := F) i G.generatedBy
  let p₂ : Matrix (Fin k) (Fin n) E → Prop := fun G ↦
    Module.finrank F (expandedCode B G.generatedBy) = k * Fintype.card ι ∧
      Module.finrank F ((⨆ r ∈ Finset.Iic i,
        expandedCode B (codeFrobeniusPow F r G.generatedBy)) : LinearCode F (Fin n × ι)) =
        min (n * Fintype.card ι) (k * (i + 1) * Fintype.card ι)
  have hsub : Finset.univ.filter p₁ ⊆ Finset.univ.filter p₂ := by
    intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, p₁, p₂] at hG ⊢
    have hfin : Module.finrank E G.generatedBy = k := by
      have h := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (Matrix.isGeneratorMatrix_generatedBy G) hG.1
      simpa using h.symm
    exact ⟨by rw [finrank_expandedCode, hfin, mul_comm],
      by simpa [hfin] using finrank_sup_expandedCode_twistedFrobenius_eq B G.generatedBy i hG.2⟩
  have hcard_le : ((Finset.univ.filter p₁).card : ℝ) ≤ ((Finset.univ.filter p₂).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hprob.trans (div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _))

/-- **Proposition 8, conditional probability over full-rank $[n, k]$ generator matrices
(`main.tex` lines 491–499)**:
Conditioned on $G \in \mathcal{M}_{k, n}(E)$ having full row rank $k$, the expanded code
$\widehat{\mathcal{C}} = \phi_{\mathcal{B}}(\langle G \rangle_E)$ attains the generic twisted
Frobenius sum dimension $\min(nm, k(i + 1)m)$ with probability at least
$1 - \frac{k \sum_{s=0}^i q^s}{q^m}$. -/
theorem condProb_expandedCode_twistedFrobenius_eq_ge [Fintype F] [Fintype ι]
    (B : Module.Basis ι F E) {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hn : n ≤ Fintype.card ι) (i : ℕ) :
    (1 : ℝ) -
        ((k : ℝ) * ∑ s ∈ Finset.range (i + 1), (Fintype.card F : ℝ) ^ s) /
          ((Fintype.card F : ℝ) ^ Fintype.card ι) ≤
      (Nat.card {G : Matrix (Fin k) (Fin n) E //
          LinearIndependent E G.row ∧
          Module.finrank F
            ((⨆ r ∈ Finset.Iic i, expandedCode B (codeFrobeniusPow F r G.generatedBy)) :
              LinearCode F (Fin n × ι)) =
            min (n * Fintype.card ι) (k * (i + 1) * Fintype.card ι)} : ℝ) /
        (Nat.card {G : Matrix (Fin k) (Fin n) E // LinearIndependent E G.row} : ℝ) := by
  classical
  have : FiniteDimensional F E := Module.Finite.of_basis B
  have : Finite E := Module.finite_of_finite F
  let _ : Fintype E := Fintype.ofFinite E
  have hdim : Module.finrank F E = Fintype.card ι := Module.finrank_eq_card_basis B
  have hprob := condProb_hasGenericFrobeniusSumDim_ge (F := F) (E := E) hk hkn (hdim ▸ hn) i
  rw [hdim, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype] at hprob
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  let p₁ : Matrix (Fin k) (Fin n) E → Prop :=
    fun G ↦ LinearIndependent E G.row ∧ HasGenericFrobeniusSumDim (F := F) i G.generatedBy
  let p₂ : Matrix (Fin k) (Fin n) E → Prop := fun G ↦ LinearIndependent E G.row ∧
    Module.finrank F ((⨆ r ∈ Finset.Iic i,
      expandedCode B (codeFrobeniusPow F r G.generatedBy)) : LinearCode F (Fin n × ι)) =
      min (n * Fintype.card ι) (k * (i + 1) * Fintype.card ι)
  have hsub : Finset.univ.filter p₁ ⊆ Finset.univ.filter p₂ := by
    intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, p₁, p₂] at hG ⊢
    have hfin : Module.finrank E G.generatedBy = k := by
      have h := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (Matrix.isGeneratorMatrix_generatedBy G) hG.1
      simpa using h.symm
    exact ⟨hG.1,
      by simpa [hfin] using finrank_sup_expandedCode_twistedFrobenius_eq B G.generatedBy i hG.2⟩
  have hcard_le : ((Finset.univ.filter p₁).card : ℝ) ≤ ((Finset.univ.filter p₂).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hprob.trans (div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _))

/-- **Heuristic (`main.tex` lines 501–507)**:
Predicate expressing the random-code twisted-Frobenius heuristic for a linear code
$\mathcal{C} \subseteq \mathbb{F}_q^{nm}$ with generator matrix
$G \in \mathcal{M}_{km, nm}(\mathbb{F}_q)$ and twisted Frobenius powers
$\mathcal{C}^{(r)} = \langle G^{(r)} \rangle_{\mathbb{F}_q}$:
$$\dim_{\mathbb{F}_q}(\mathcal{C} + \mathcal{C}^{(1)} + \cdots + \mathcal{C}^{(i)}) =
\min(nm, k(i + 1)m).$$ -/
@[expose] def TwistedFrobeniusHeuristic [Fintype F] (m n k i : ℕ)
    (C : LinearCode F (Fin n × Fin m)) (G : Matrix (Fin k × Fin m) (Fin n × Fin m) F) : Prop :=
  C.IsGeneratorMatrix G ∧ Module.finrank F ((⨆ r ∈ Finset.Iic i,
    (twistedFrobeniusMatPow (Fintype.card F) r G).generatedBy) : LinearCode F (Fin n × Fin m)) =
    min (n * m) (k * (i + 1) * m)

/-- Definitional unfolding of `TwistedFrobeniusHeuristic`. -/
theorem twistedFrobeniusHeuristic_iff [Fintype F] {m n k i : ℕ}
    {C : LinearCode F (Fin n × Fin m)} {G : Matrix (Fin k × Fin m) (Fin n × Fin m) F} :
    TwistedFrobeniusHeuristic m n k i C G ↔ C.IsGeneratorMatrix G ∧ Module.finrank F
      ((⨆ r ∈ Finset.Iic i, (twistedFrobeniusMatPow (Fintype.card F) r G).generatedBy) :
        LinearCode F (Fin n × Fin m)) = min (n * m) (k * (i + 1) * m) := Iff.rfl

/-- Project the generator-matrix property from `TwistedFrobeniusHeuristic`. -/
theorem TwistedFrobeniusHeuristic.isGeneratorMatrix [Fintype F] {m n k i : ℕ}
    {C : LinearCode F (Fin n × Fin m)} {G : Matrix (Fin k × Fin m) (Fin n × Fin m) F}
    (h : TwistedFrobeniusHeuristic m n k i C G) : C.IsGeneratorMatrix G := h.1

/-- Project the twisted-Frobenius sum dimension equality from `TwistedFrobeniusHeuristic`. -/
theorem TwistedFrobeniusHeuristic.finrank_sup_eq [Fintype F] {m n k i : ℕ}
    {C : LinearCode F (Fin n × Fin m)} {G : Matrix (Fin k × Fin m) (Fin n × Fin m) F}
    (h : TwistedFrobeniusHeuristic m n k i C G) :
    Module.finrank F ((⨆ r ∈ Finset.Iic i,
      (twistedFrobeniusMatPow (Fintype.card F) r G).generatedBy) : LinearCode F (Fin n × Fin m)) =
      min (n * m) (k * (i + 1) * m) := h.2

/-- Unconditional non-vacuity witness for `TwistedFrobeniusHeuristic`: for any $F$-basis
$\mathcal{B}$ of $E$ of size $m$, $k \le n \le m$, and $i \in \mathbb{N}$, there exists an
$[nm, km]$ code $\widehat{\mathcal{C}} \subseteq F^{\mathrm{Fin}\ n \times \mathrm{Fin}\ m}$ and
a generator matrix $G$ of $\widehat{\mathcal{C}}$ satisfying `TwistedFrobeniusHeuristic`. -/
theorem exists_twistedFrobeniusHeuristic [Fintype F] {m n k : ℕ}
    (B : Module.Basis (Fin m) F E) (hkn : k ≤ n) (hnm : n ≤ m) (i : ℕ) :
    ∃ (C : LinearCode F (Fin n × Fin m))
      (G : Matrix (Fin k × Fin m) (Fin n × Fin m) F),
      Module.finrank F C = k * m ∧ TwistedFrobeniusHeuristic m n k i C G := by
  classical
  have : FiniteDimensional F E := Module.Finite.of_basis B
  have hdim : Module.finrank F E = m := by
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis B
  by_cases hk0 : k = 0
  · subst hk0
    let G0 : Matrix (Fin 0 × Fin m) (Fin n × Fin m) F := 0
    have hbot : ∀ r : ℕ, (twistedFrobeniusMatPow (Fintype.card F) r G0).generatedBy = ⊥ := by
      intro r
      rw [eq_bot_iff, Matrix.generatedBy_le_iff]
      exact fun ⟨p, _⟩ ↦ p.elim0
    have hgen0 : (⊥ : LinearCode F (Fin n × Fin m)).IsGeneratorMatrix G0 := by
      have h0 := hbot 0; rw [twistedFrobeniusMatPow_zero] at h0
      have hgm := Matrix.isGeneratorMatrix_generatedBy G0; rwa [h0] at hgm
    have hsup : ((⨆ r ∈ Finset.Iic i, (twistedFrobeniusMatPow (Fintype.card F) r G0).generatedBy) :
        LinearCode F (Fin n × Fin m)) = ⊥ :=
      le_antisymm (iSup₂_le fun r _ ↦ (hbot r).le) bot_le
    refine ⟨⊥, G0, by simp, hgen0, ?_⟩; rw [hsup, finrank_bot]; simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    obtain ⟨G0, hdet⟩ := exists_good_genMatrix (F := F) (E := E) hk1 hkn (hdim ▸ hnm) i
    obtain ⟨hG0_li, hgen⟩ := frobSubmatrix_det_ne_zero_imp (F := F) hk1 hkn i G0 hdet
    have hfin : Module.finrank E G0.generatedBy = k := by
      have h := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (Matrix.isGeneratorMatrix_generatedBy G0) hG0_li
      simpa using h.symm
    let C := expandedCode B G0.generatedBy; let G := phiMatMatBasis B G0
    refine ⟨C, G, by dsimp [C]; rw [finrank_expandedCode, Fintype.card_fin, hfin, mul_comm], ?_⟩
    refine ⟨isGeneratorMatrix_phiMatMatBasis B (Matrix.isGeneratorMatrix_generatedBy G0), ?_⟩
    have hpow_eq : ∀ r : ℕ, (twistedFrobeniusMatPow (Fintype.card F) r G).generatedBy =
        expandedCode B (codeFrobeniusPow F r G0.generatedBy) := by
      intro r; dsimp [G]; rw [twistedFrobeniusMatPow_phiMatMatBasis]
      have hmat_gen : (codeFrobeniusPow F r G0.generatedBy).IsGeneratorMatrix
          (matFrobeniusPow (Fintype.card F) r G0) := by
        rw [LinearCode.isGeneratorMatrix_iff_forall]
        have h := LinearCode.isGeneratorMatrix_iff_forall.mp
          (Matrix.isGeneratorMatrix_generatedBy (matFrobeniusPow (Fintype.card F) r G0))
        simpa only [generatedBy_matFrobeniusPow] using h
      have hphi := LinearCode.isGeneratorMatrix_iff_forall.mp
        (isGeneratorMatrix_phiMatMatBasis B hmat_gen)
      have hgenM := LinearCode.isGeneratorMatrix_iff_forall.mp
        (Matrix.isGeneratorMatrix_generatedBy
          (phiMatMatBasis B (matFrobeniusPow (Fintype.card F) r G0)))
      exact le_antisymm
        (fun v hv ↦ by obtain ⟨a, rfl⟩ := hgenM.1 v hv; exact hphi.2 a)
        (fun v hv ↦ by obtain ⟨a, rfl⟩ := hphi.1 v hv; exact hgenM.2 a)
    have hsup_eq : ((⨆ r ∈ Finset.Iic i,
          (twistedFrobeniusMatPow (Fintype.card F) r G).generatedBy) :
          LinearCode F (Fin n × Fin m)) =
        ⨆ r ∈ Finset.Iic i, expandedCode B (codeFrobeniusPow F r G0.generatedBy) :=
      iSup_congr fun r ↦ iSup_congr fun _ ↦ hpow_eq r
    rw [hsup_eq]
    simpa [Fintype.card_fin, hfin] using
      finrank_sup_expandedCode_twistedFrobenius_eq B G0.generatedBy i hgen

end TwistedFrobenius

/-! ### 3. Section 6.3: MinRank reductions and combinatorial bounds -/

section GenericAttacks

variable {F : Type*} [Field F]

/-- **Section 6.3 (`main.tex` line 512)**:
The $F$-linear isomorphism $\sigma_n : F^{\mathrm{Fin}\ n \times \mathrm{Fin}\ s} \simeq_F
\mathcal{M}_{n, s}(F)$ reshaping a block vector $\bm{x} = (\bm{x}_1, \dots, \bm{x}_n)$ into
an $n \times s$ matrix whose $j$-th row is $\bm{x}_j$. -/
@[expose] def sigmaBlockMap (n s : ℕ) :
    (Fin n × Fin s → F) ≃ₗ[F] Matrix (Fin n) (Fin s) F where
  toFun x := Matrix.of fun j i ↦ x (j, i)
  invFun M p := M p.1 p.2
  map_add' _ _ := by ext j i; rfl
  map_smul' _ _ := by ext j i; rfl
  left_inv _ := by ext ⟨j, i⟩; rfl
  right_inv _ := by ext j i; rfl

/-- Entry formula for `sigmaBlockMap`. -/
@[simp, grind =]
theorem sigmaBlockMap_apply (n s : ℕ) (x : Fin n × Fin s → F) (j : Fin n) (i : Fin s) :
    sigmaBlockMap n s x j i = x (j, i) := rfl

/-- Inverse entry formula for `sigmaBlockMap`. -/
@[simp, grind =] theorem sigmaBlockMap_symm_apply (n s : ℕ) (M : Matrix (Fin n) (Fin s) F)
    (j : Fin n) (i : Fin s) : (sigmaBlockMap (F := F) n s).symm M (j, i) = M j i := rfl

/-- Rank weight $w_R(\bm{x}) = \mathrm{Rank}(\sigma_n(\bm{x}))$ of a block vector
$\bm{x} \in F^{\mathrm{Fin}\ n \times \mathrm{Fin}\ s}$ (`main.tex` line 514). -/
@[expose] def blockVecRankWeight {n s : ℕ} (x : Fin n × Fin s → F) : ℕ :=
  (sigmaBlockMap (F := F) n s x).rank

/-- Definitional unfolding of `blockVecRankWeight`. -/
theorem blockVecRankWeight_def {n s : ℕ} (x : Fin n × Fin s → F) :
    blockVecRankWeight x = (sigmaBlockMap (F := F) n s x).rank := rfl

/-- The block-vector rank weight of `0` is `0`. -/
@[simp, grind =] theorem blockVecRankWeight_zero (n s : ℕ) :
    blockVecRankWeight (F := F) (0 : Fin n × Fin s → F) = 0 := by simp [blockVecRankWeight]

/-- The block-vector rank weight is bounded above by the number of block rows $n$. -/
theorem blockVecRankWeight_le_rows {n s : ℕ} (x : Fin n × Fin s → F) :
    blockVecRankWeight x ≤ n := by
  simpa [blockVecRankWeight] using (sigmaBlockMap (F := F) n s x).rank_le_card_height

/-- The block-vector rank weight is bounded above by the block width $s$. -/
theorem blockVecRankWeight_le_cols {n s : ℕ} (x : Fin n × Fin s → F) :
    blockVecRankWeight x ≤ s := by
  simpa [blockVecRankWeight] using (sigmaBlockMap (F := F) n s x).rank_le_card_width

/-- **Section 6.3 (Reducing Proposal I to MinRank, `main.tex` line 516)**:
For a valid ciphertext $\bm{y} = \bm{u} G_{pub} + \bm{e}$ in Proposal I with
$w_R(\bm{e}) \le t$ and $N = \lambda n$, setting $M_0 = \sigma_n(\bm{y})$ and
$M_{i + 1} = \sigma_n(\mathrm{row}_i(G_{pub}))$ for $0 \le i < K$, the nonzero vector
$a = (1, -u_0, \dots, -u_{K - 1}) \in F^{\mathrm{Fin}\ (K + 1)}$ ($a_0 = 1 \neq 0$) solves the
MinRank instance $(M_0, M_1, \dots, M_K; t)$ over $\mathcal{M}_{n, \lambda}(F)$. -/
theorem proposal1_reduces_to_minRank {n lam K t : ℕ}
    (Gpub : Matrix (Fin K) (Fin n × Fin lam) F)
    (u : Fin K → F) (e : Fin n × Fin lam → F) (he : blockVecRankWeight e ≤ t) :
    let y : Fin n × Fin lam → F := u ᵥ* Gpub + e
    let M : Fin (K + 1) → Matrix (Fin n) (Fin lam) F :=
      Fin.cases (sigmaBlockMap n lam y) fun i ↦ sigmaBlockMap n lam (Gpub.row i)
    let a : Fin (K + 1) → F := Fin.cons 1 (-u)
    a 0 = 1 ∧ a ≠ 0 ∧ IsMinRankSolution M t a := by
  intro y M a
  have ha0 : a 0 = 1 := rfl
  have hane : a ≠ 0 := fun h ↦ one_ne_zero (ha0.symm.trans (congrFun h 0))
  refine ⟨ha0, hane, ?_⟩
  rw [isMinRankSolution_iff, Fin.sum_univ_succ]
  have h0 : a 0 • M 0 = sigmaBlockMap n lam y := by simp [a, M]
  have htail : ∑ i : Fin K, a i.succ • M i.succ = -sigmaBlockMap n lam (u ᵥ* Gpub) := by
    rw [Matrix.vecMul_eq_sum u Gpub, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [a, M, neg_smul]; rfl
  rw [h0, htail, ← sub_eq_add_neg, ← map_sub]
  have hy_sub : y - u ᵥ* Gpub = e := add_sub_cancel_left _ _
  rw [hy_sub]; exact he

/-- **Section 6.3 (Reducing Proposal II to MinRank, `main.tex` line 518)**:
For a valid ciphertext $\bm{y} = \bm{u} G_{pub} + \bm{e}$ in Proposal II with
$w_R(\bm{e}) \le \lambda t$ and $N = m n$, setting $M_0 = \sigma_n(\bm{y})$ and
$M_{i + 1} = \sigma_n(\mathrm{row}_i(G_{pub}))$ for $0 \le i < K$, the nonzero vector
$a = (1, -u_0, \dots, -u_{K - 1}) \in F^{\mathrm{Fin}\ (K + 1)}$ ($a_0 = 1 \neq 0$) solves the
MinRank instance $(M_0, M_1, \dots, M_K; \lambda t)$ over $\mathcal{M}_{n, m}(F)$. -/
theorem proposal2_reduces_to_minRank {n m K lam t : ℕ}
    (Gpub : Matrix (Fin K) (Fin n × Fin m) F)
    (u : Fin K → F) (e : Fin n × Fin m → F) (he : blockVecRankWeight e ≤ lam * t) :
    let y : Fin n × Fin m → F := u ᵥ* Gpub + e
    let M : Fin (K + 1) → Matrix (Fin n) (Fin m) F :=
      Fin.cases (sigmaBlockMap n m y) fun i ↦ sigmaBlockMap n m (Gpub.row i)
    let a : Fin (K + 1) → F := Fin.cons 1 (-u)
    a 0 = 1 ∧ a ≠ 0 ∧ IsMinRankSolution M (lam * t) a :=
  proposal1_reduces_to_minRank Gpub u e he

/-- **Section 6.3.1 (Combinatorial attack on Proposal I, $n > \lambda$, `main.tex` line 525)**:
Linear-system overdetermination bound
$n t' \le m(n - k) \iff t' \le \lfloor m(n - k) / n \rfloor$. -/
theorem proposal1_comb_case1_bound {m n k t' : ℕ} (hn : 1 ≤ n) :
    n * t' ≤ m * (n - k) ↔ t' ≤ (m * (n - k)) / n := by
  rw [mul_comm n t']; exact (Nat.le_div_iff_mul_le hn).symm

/-- **Section 6.3.1 (Combinatorial attack on Proposal I, $n \le \lambda$, `main.tex` line 527)**:
Linear-system overdetermination bound
$\lambda t' \le m(n - k) \iff t' \le \lfloor m(n - k) / \lambda \rfloor$. -/
theorem proposal1_comb_case2_bound {m n k lam t' : ℕ} (hlam : 1 ≤ lam) :
    lam * t' ≤ m * (n - k) ↔ t' ≤ (m * (n - k)) / lam := by
  rw [mul_comm lam t']; exact (Nat.le_div_iff_mul_le hlam).symm

/-- **Section 6.3.1 (Combinatorial attack on Proposal II, `main.tex` line 533)**:
Linear-system overdetermination bound
$m \lambda t' \le m(n - k) \iff t' \le \lfloor (n - k) / \lambda \rfloor$. -/
theorem proposal2_comb_bound {m n k lam t' : ℕ} (hm : 1 ≤ m) (hlam : 1 ≤ lam) :
    m * lam * t' ≤ m * (n - k) ↔ t' ≤ (n - k) / lam := by
  rw [mul_assoc, Nat.mul_le_mul_left_iff hm, mul_comm lam t']
  exact (Nat.le_div_iff_mul_le hlam).symm

end GenericAttacks

/-! ### 4. Section 7: Public key size, information rate, and parameters -/

section ParametersAndPerformance

/-- Number of non-systematic $\mathbb{F}_q$-entries $m r (n \lambda - m r)$ ($r = n - k$) in the
public systematic generator matrix of Proposal I (`main.tex` line 541). -/
@[expose] def proposal1PublicKeyEntries (m n k lam : ℕ) : ℕ :=
  m * (n - k) * (lam * n - m * (n - k))

/-- Definitional unfolding of `proposal1PublicKeyEntries`. -/
theorem proposal1PublicKeyEntries_def (m n k lam : ℕ) :
    proposal1PublicKeyEntries m n k lam = m * (n - k) * (lam * n - m * (n - k)) := rfl

/-- Information rate $(n \lambda - m r) / (n \lambda)$ ($r = n - k$) of Proposal I
(`main.tex` line 541). -/
@[expose] def proposal1InfoRate (m n k lam : ℕ) : ℚ :=
  ((lam * n - m * (n - k) : ℕ) : ℚ) / (lam * n : ℚ)

/-- Definitional unfolding of `proposal1InfoRate`. -/
theorem proposal1InfoRate_def (m n k lam : ℕ) :
    proposal1InfoRate m n k lam = ((lam * n - m * (n - k) : ℕ) : ℚ) / (lam * n : ℚ) := rfl

/-- Number of non-systematic $\mathbb{F}_q$-entries $r k m^2$ ($r = n - k$) in the public
systematic generator matrix of Proposal II (`main.tex` line 541). -/
@[expose] def proposal2PublicKeyEntries (m n k : ℕ) : ℕ := (n - k) * k * m ^ 2

/-- Definitional unfolding of `proposal2PublicKeyEntries`. -/
theorem proposal2PublicKeyEntries_def (m n k : ℕ) :
    proposal2PublicKeyEntries m n k = (n - k) * k * m ^ 2 := rfl

/-- Information rate $k / n$ of Proposal II (`main.tex` line 541). -/
@[expose] def proposal2InfoRate (n k : ℕ) : ℚ := (k : ℚ) / (n : ℚ)

/-- Definitional unfolding of `proposal2InfoRate`. -/
theorem proposal2InfoRate_def (n k : ℕ) : proposal2InfoRate n k = (k : ℚ) / (n : ℚ) := rfl

/-- **Table 2 (`main.tex` lines 554–556)**:
Exact non-systematic $\mathbb{F}_2$-entry counts and byte sizes for Proposal I over $\mathbb{F}_2$.
-/
theorem table2_proposal1_key_entries :
    proposal1PublicKeyEntries 31 31 19 29 = 196044 ∧
      proposal1PublicKeyEntries 38 38 20 36 = 467856 ∧
      proposal1PublicKeyEntries 45 45 25 43 = 931500 := by decide

/-- **Table 2 (`main.tex` lines 559–561)**:
Exact non-systematic $\mathbb{F}_2$-entry counts and byte sizes for Proposal II over $\mathbb{F}_2$.
-/
theorem table2_proposal2_key_entries :
    proposal2PublicKeyEntries 56 56 28 = 307328 * 8 ∧
      proposal2PublicKeyEntries 72 72 32 = 829440 * 8 ∧
      proposal2PublicKeyEntries 84 84 40 = 1552320 * 8 := by decide

/-- **Table 4 (`main.tex` lines 604–606)**:
Parameter admissibility ($k < n \le m$ and $m(n - k) < \lambda n$) and non-systematic entry
counts for the three suggested parameter sets of Proposal I over $\mathbb{F}_{13}$. -/
theorem table4_proposal1_params :
    (12 < 18 ∧ 18 ≤ 18 ∧ 18 * (18 - 12) < 16 * 18 ∧
      proposal1PublicKeyEntries 18 18 12 16 = 19440) ∧
    (11 < 21 ∧ 21 ≤ 21 ∧ 21 * (21 - 11) < 19 * 21 ∧
      proposal1PublicKeyEntries 21 21 11 19 = 39690) ∧
    (15 < 25 ∧ 25 ≤ 25 ∧ 25 * (25 - 15) < 23 * 25 ∧
      proposal1PublicKeyEntries 25 25 15 23 = 81250) := by decide

/-- **Table 4 (`main.tex` lines 609–611)**:
Parameter admissibility ($\lambda \le k < n \le m$) and non-systematic entry counts for the
three suggested parameter sets of Proposal II over $\mathbb{F}_{13}$. -/
theorem table4_proposal2_params :
    (2 ≤ 17 ∧ 17 < 29 ∧ 29 ≤ 29 ∧ proposal2PublicKeyEntries 29 29 17 = 171564) ∧
    (2 ≤ 21 ∧ 21 < 37 ∧ 37 ≤ 37 ∧ proposal2PublicKeyEntries 37 37 21 = 459984) ∧
    (2 ≤ 23 ∧ 23 < 43 ∧ 43 ≤ 43 ∧ proposal2PublicKeyEntries 43 43 23 = 850540) := by decide

end ParametersAndPerformance

end Papers.arxiv_2107_01610

end
