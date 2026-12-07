module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pourya Habib Zadeh, Suvrit Sra,
   "Introducing discrepancy values of matrices with application to bounding norms of
   commutators", arXiv:2111.11855v3, https://arxiv.org/abs/2111.11855v3, DOI:
   https://doi.org/10.1016/j.laa.2022.06.026. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2111_11855.HermitianDiscrepancy

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Hermitian Discrepancy Slackness, Cauchy Interlacing, and Direct-Sum Spread

Section 4.2 slackness and Cauchy interlacing for Hermitian matrices (`properties.tex`, lines
155--170) of *Introducing discrepancy values of matrices with application to bounding norms of
commutators* (`arXiv:2111.11855v3`), together with permutation-unitary and diagonal-spectrum helper
theorems reused across Section 4.3 and Appendix A.

## Main declarations

* Helper tools: `permUnitary`, `prefixSum_eq_sum_fin_ite`, `filter_eq_lt_card_of_downward`,
  `isHermitian_diagonal_ofReal`, `eigenvalues₀_eq_of_charpoly_prod`,
  `eigenvalues₀_diagonal_of_antitone`, `discrepancyValues_diagonal_of_antitone`.
* Slackness & interlacing: `discrepancyValues_eq_of_outer_eigenvalues_eq`,
  `discrepancyValues_eq_of_all_outer_eigenvalues_eq`, `discrepancyValues_submatrix_le`,
  `discrepancyValues_le_submatrix_corank_one`, `discrepancyValues_corank_one_interlacing`,
  `not_discrepancyValues_interlacing_corank_two`,
  `discrepancyValues_eq_half_spectralSpread_directSum_self`.
-/

public section
noncomputable section

open scoped Matrix BigOperators

namespace Papers.arxiv_2111_11855

open Matrix

/-! ### Shared Permutation and Spectral Helpers -/

section Helpers

/-- Permutation unitary matrix in $\mathbf{U}(n)$ induced by $\sigma \in S_n$. -/
def permUnitary {n : ℕ} (σ : Equiv.Perm (Fin n)) : unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.of fun i j ↦ if i = σ j then 1 else 0, by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · simp [σ.injective.eq_iff]
    · intro r _ hr; simp [show ¬ r = σ i from hr]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

/-- Definitional unfolding for `permUnitary`. -/
theorem permUnitary_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permUnitary σ : Matrix (Fin n) (Fin n) ℂ) = Matrix.of fun i j ↦ if i = σ j then 1 else 0 := by
  rfl

@[simp] theorem permUnitary_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (permUnitary σ : Matrix (Fin n) (Fin n) ℂ) i j = if i = σ j then 1 else 0 := by rfl

/-- Rewrite a prefix sum of length `k ≤ n` as a `Fin n` indicator sum. -/
theorem prefixSum_eq_sum_fin_ite {n : ℕ} (x : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    TauCeti.prefixSum k x = ∑ i : Fin n, if (i : ℕ) < k then x i else 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : m < n := Nat.lt_of_succ_le hk
    let im : Fin n := ⟨m, hm⟩
    rw [TauCeti.prefixSum_succ hm, ih hm.le]
    have hsplit (i : Fin n) : (if (i : ℕ) < m + 1 then x i else 0) =
        (if (i : ℕ) < m then x i else 0) + (if i = im then x i else 0) := by
      by_cases h1 : (i : ℕ) < m
      · have h2 : i ≠ im := fun h ↦ by have := congrArg Fin.val h; dsimp [im] at this; omega
        simp [h1, h2, show (i : ℕ) < m + 1 by omega]
      · by_cases h2 : i = im
        · subst h2; simp [im]
        · simp [h1, h2, show ¬ (i : ℕ) < m + 1 from fun h ↦ h2 (Fin.ext (by dsimp [im]; omega))]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ im]; simp [im]

/-- A downward-closed predicate on `Fin n` filters exactly the initial segment `< card`. -/
theorem filter_eq_lt_card_of_downward {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (hdown : ∀ i j : Fin n, i ≤ j → P j → P i) :
    Finset.univ.filter P =
      Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (Finset.univ.filter P).card) := by
  let k := (Finset.univ.filter P).card
  have hk : k ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hcard_lt (m : ℕ) (hm : m ≤ n) :
      (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m)).card = m := by
    have heq : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < m) =
        (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hm) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castLEEmb_apply]
      exact ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsub : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k) ⊆ Finset.univ.filter P := by
    intro i hi
    have hik : (i : ℕ) < k := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ i, ?_⟩
    by_contra hnotP
    have hsub' : Finset.univ.filter P ⊆
        Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (i : ℕ)) := fun j hj ↦ by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ j, ?_⟩
      by_contra hge
      exact hnotP (hdown i j (Fin.le_def.mpr (by omega)) (Finset.mem_filter.mp hj).2)
    have hle := (Finset.card_le_card hsub').trans_eq (hcard_lt i i.isLt.le)
    dsimp [k] at hik; omega
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_lt k hk])).symm

/-- A complex diagonal matrix with real entries is Hermitian. -/
theorem isHermitian_diagonal_ofReal {n : ℕ} (d : Fin n → ℝ) :
    (diagonal fun i : Fin n ↦ (d i : ℂ)).IsHermitian := by
  rw [IsHermitian, diagonal_conjTranspose]; ext i j; simp [diagonal_apply, Complex.conj_ofReal]

/-- Identify ordered eigenvalues of a Hermitian matrix whose characteristic polynomial splits into
antitone real roots. -/
theorem eigenvalues₀_eq_of_charpoly_prod {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) {μ : Fin n → ℝ} (hanti : Antitone μ)
    (hchar : M.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (μ i : ℂ))) :
    ∀ i : Fin n, hM.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact i.isLt⟩ = μ i := by
  let μ' : Fin (Fintype.card (Fin n)) → ℝ := fun j ↦ μ ⟨j, by have := j.isLt; simp at this; omega⟩
  have hanti' : Antitone μ' := fun a b hab ↦ hanti (Fin.mk_le_mk.mpr hab)
  have hchar' : M.charpoly =
      ∏ j : Fin (Fintype.card (Fin n)), (Polynomial.X - Polynomial.C (μ' j : ℂ)) :=
    hchar.trans (Fintype.prod_equiv (finCongr (Fintype.card_fin n)).symm _ _ fun _ ↦ rfl)
  have hroots : M.charpoly.roots.map RCLike.re = Multiset.map μ' Finset.univ.val := by
    rw [hchar', Polynomial.roots_prod]
    · simp [Function.comp_def]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have heq : hM.eigenvalues₀ = μ' := by
    apply List.ofFn_injective
    rw [← hM.sort_roots_charpoly_eq_eigenvalues₀]
    simp only [hroots, Fin.univ_val_map, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hanti'.sortedGE_ofFn
  intro i; exact congr_fun heq ⟨i, by rw [Fintype.card_fin]; exact i.isLt⟩

/-- Ordered eigenvalues of a real antitone diagonal matrix. -/
theorem eigenvalues₀_diagonal_of_antitone {n : ℕ} {d : Fin n → ℝ} (hd : Antitone d)
    (i : Fin n) :
    (isHermitian_diagonal_ofReal d).eigenvalues₀
      ⟨i, by rw [Fintype.card_fin]; exact i.isLt⟩ = d i :=
  eigenvalues₀_eq_of_charpoly_prod (isHermitian_diagonal_ofReal d) hd (charpoly_diagonal _) i

/-- Discrepancy values of a real antitone diagonal matrix. -/
theorem discrepancyValues_diagonal_of_antitone {n : ℕ} {d : Fin n → ℝ} (hd : Antitone d)
    (i : Fin n) :
    discrepancyValues (diagonal fun j : Fin n ↦ (d j : ℂ)) i =
      if (i : ℕ) / 2 < n / 2 then
        (d ⟨(i : ℕ) / 2, by omega⟩ - d ⟨n - 1 - (i : ℕ) / 2, by omega⟩) / 2
      else 0 := by
  rw [discrepancyValues_of_isHermitian (isHermitian_diagonal_ofReal d) i]
  split_ifs with h
  · rw [eigenvalues₀_diagonal_of_antitone hd ⟨(i : ℕ) / 2, by omega⟩,
      eigenvalues₀_diagonal_of_antitone hd ⟨n - 1 - (i : ℕ) / 2, by omega⟩]
  · rfl

end Helpers

/-! ### Section 4.2 Slackness, Interlacing, and Direct-Sum Spread -/

section HermitianInterlacing
variable {m n : ℕ}

/-- Outer-eigenvalue slackness for Hermitian matrices (`properties.tex`, Remark 4.5, lines
155--157): if $A, B \in M_n(\mathbb{C})$ are Hermitian and their top $q$ and bottom $q$ eigenvalues
coincide ($q \le \lfloor n / 2 \rfloor$), then their first $2q$ discrepancy values coincide
regardless of how the inner eigenvalues vary between those outer pairs. -/
theorem discrepancyValues_eq_of_outer_eigenvalues_eq {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {q : ℕ} (hq : q ≤ n / 2)
    (houter : ∀ r : ℕ, (hr : r < q) →
      hA.eigenvalues₀ ⟨r, by rw [Fintype.card_fin]; omega⟩ =
        hB.eigenvalues₀ ⟨r, by rw [Fintype.card_fin]; omega⟩ ∧
      hA.eigenvalues₀ ⟨n - 1 - r, by rw [Fintype.card_fin]; omega⟩ =
        hB.eigenvalues₀ ⟨n - 1 - r, by rw [Fintype.card_fin]; omega⟩)
    (i : Fin n) (hi : (i : ℕ) < 2 * q) :
    discrepancyValues A i = discrepancyValues B i := by
  have hr : (i : ℕ) / 2 < q := by omega
  have hlt : (i : ℕ) / 2 < n / 2 := lt_of_lt_of_le hr hq
  obtain ⟨h1, h2⟩ := houter ((i : ℕ) / 2) hr
  rw [discrepancyValues_of_isHermitian hA i, discrepancyValues_of_isHermitian hB i]
  simp only [hlt, ↓reduceIte, h1, h2]

/-- Full-vector slackness for Hermitian matrices: if all $\lfloor n / 2 \rfloor$ outer eigenvalue
pairs of Hermitian $A, B \in M_n(\mathbb{C})$ coincide (allowing the central eigenvalue when $n$ is
odd to vary freely between its neighbors), then `discrepancyValues A = discrepancyValues B`. -/
theorem discrepancyValues_eq_of_all_outer_eigenvalues_eq {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (houter : ∀ r : Fin (n / 2),
      hA.eigenvalues₀ ⟨r, by rw [Fintype.card_fin]; omega⟩ =
        hB.eigenvalues₀ ⟨r, by rw [Fintype.card_fin]; omega⟩ ∧
      hA.eigenvalues₀ ⟨n - 1 - r, by rw [Fintype.card_fin]; omega⟩ =
        hB.eigenvalues₀ ⟨n - 1 - r, by rw [Fintype.card_fin]; omega⟩) :
    discrepancyValues A = discrepancyValues B := by
  ext i
  by_cases hi : (i : ℕ) < 2 * (n / 2)
  · exact discrepancyValues_eq_of_outer_eigenvalues_eq hA hB le_rfl
      (fun r hr ↦ houter ⟨r, hr⟩) i hi
  · have hodd : n % 2 = 1 := by omega
    have hilast : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hilast, discrepancyValues_of_isHermitian_odd_last hA hodd,
      discrepancyValues_of_isHermitian_odd_last hB hodd]

/-- Upper Cauchy interlacing bound for discrepancy values of any principal submatrix
(`properties.tex`, Proposition 4.6, lines 161--163): for Hermitian $A \in M_n(\mathbb{C})$ and any
embedding $f : \mathrm{Fin}\;m \hookrightarrow \mathrm{Fin}\;n$,
$\delta_i(A.\mathrm{submatrix}\;f\;f) \le \delta_i(A)$ for every $i < m$. -/
theorem discrepancyValues_submatrix_le {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (f : Fin m ↪ Fin n) (i : Fin m) :
    discrepancyValues (A.submatrix f f) i ≤
      discrepancyValues A
        ⟨i, lt_of_lt_of_le i.isLt (by simpa using Fintype.card_le_of_embedding f)⟩ := by
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_embedding f
  let hB : (A.submatrix f f).IsHermitian := hA.submatrix f
  rw [discrepancyValues_of_isHermitian hB i]
  by_cases hlt : (i : ℕ) / 2 < m / 2
  · have hlt_n : (i : ℕ) / 2 < n / 2 := lt_of_lt_of_le hlt (Nat.div_le_div_right hmn)
    rw [discrepancyValues_of_isHermitian hA]; simp only [hlt, hlt_n, ↓reduceIte]
    let r : ℕ := (i : ℕ) / 2
    have hup := hA.eigenvalues₀_submatrix_le f ⟨r, by rw [Fintype.card_fin]; omega⟩
    have hlo := hA.eigenvalues₀_le_eigenvalues₀_submatrix f
      ⟨m - 1 - r, by rw [Fintype.card_fin]; omega⟩
    have hidx1 : Fin.castLE (Fintype.card_le_of_embedding f)
        (⟨r, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin m))) =
        ⟨r, by rw [Fintype.card_fin]; omega⟩ := by ext; rfl
    have hidx2 : Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
        ((⟨m - 1 - r, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin m))).addNat
          (Fintype.card (Fin n) - Fintype.card (Fin m))) =
        ⟨n - 1 - r, by rw [Fintype.card_fin]; omega⟩ := by
      ext; simp only [Fin.val_cast, Fin.val_addNat, Fintype.card_fin]; omega
    rw [hidx1] at hup; rw [hidx2] at hlo
    change (hB.eigenvalues₀ ⟨r, _⟩ - hB.eigenvalues₀ ⟨m - 1 - r, _⟩) / 2 ≤
      (hA.eigenvalues₀ ⟨r, _⟩ - hA.eigenvalues₀ ⟨n - 1 - r, _⟩) / 2
    linarith
  · simp only [hlt, ↓reduceIte]; exact discrepancyValues_nonneg A _

/-- Lower Cauchy interlacing bound for corank-$1$ principal submatrices: for Hermitian
$A \in M_{m+1}(\mathbb{C})$ and any $f : \mathrm{Fin}\;m \hookrightarrow \mathrm{Fin}\;(m + 1)$,
$\delta_j(A) \le \delta_{j - 2}(A.\mathrm{submatrix}\;f\;f)$ for every $2 \le j < m + 1$. -/
theorem discrepancyValues_le_submatrix_corank_one {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hA : A.IsHermitian) (f : Fin m ↪ Fin (m + 1)) (j : Fin (m + 1)) (hj : 2 ≤ (j : ℕ)) :
    discrepancyValues A j ≤
      discrepancyValues (A.submatrix f f) ⟨(j : ℕ) - 2, by omega⟩ := by
  let hB : (A.submatrix f f).IsHermitian := hA.submatrix f
  rw [discrepancyValues_of_isHermitian hA j]
  by_cases hlt : (j : ℕ) / 2 < (m + 1) / 2
  · let r : ℕ := (j : ℕ) / 2
    have hdiv : ((j : ℕ) - 2) / 2 = r - 1 := by dsimp [r]; omega
    have hlt_m : r - 1 < m / 2 := by dsimp [r] at hlt ⊢; omega
    rw [discrepancyValues_of_isHermitian hB]; simp only [hlt, hdiv, hlt_m, ↓reduceIte]
    have hlo := hA.eigenvalues₀_le_eigenvalues₀_submatrix f
      ⟨r - 1, by rw [Fintype.card_fin]; dsimp [r]; omega⟩
    have hup := hA.eigenvalues₀_submatrix_le f
      ⟨m - 1 - (r - 1), by rw [Fintype.card_fin]; omega⟩
    have hidx1 : Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
        ((⟨r - 1, by rw [Fintype.card_fin]; dsimp [r]; omega⟩ :
          Fin (Fintype.card (Fin m))).addNat
          (Fintype.card (Fin (m + 1)) - Fintype.card (Fin m))) =
        ⟨r, by rw [Fintype.card_fin]; omega⟩ := by
      ext; simp only [Fin.val_cast, Fin.val_addNat, Fintype.card_fin]; dsimp [r]; omega
    have hidx2 : Fin.castLE (Fintype.card_le_of_embedding f)
        (⟨m - 1 - (r - 1), by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin m))) =
        ⟨m + 1 - 1 - r, by rw [Fintype.card_fin]; omega⟩ := by
      ext; simp only [Fin.val_castLE]; dsimp [r]; omega
    rw [hidx1] at hlo; rw [hidx2] at hup
    change (hA.eigenvalues₀ ⟨r, _⟩ - hA.eigenvalues₀ ⟨m + 1 - 1 - r, _⟩) / 2 ≤
      (hB.eigenvalues₀ ⟨r - 1, _⟩ - hB.eigenvalues₀ ⟨m - 1 - (r - 1), _⟩) / 2
    linarith
  · simp only [hlt, ↓reduceIte]; exact discrepancyValues_nonneg _ _

/-- Full alternating Cauchy interlacing chain for corank-$1$ principal submatrices
$B = A.\mathrm{submatrix}\;f\;f$ of Hermitian $A \in M_{m+1}(\mathbb{C})$ (`properties.tex`,
Proposition 4.6, lines 161--163):
$\delta_{2r}(A) = \delta_{2r+1}(A) \ge \delta_{2r}(B) = \delta_{2r+1}(B) \ge \delta_{2r+2}(A)$. -/
theorem discrepancyValues_corank_one_interlacing {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hA : A.IsHermitian) (f : Fin m ↪ Fin (m + 1)) {r : ℕ} (hr : 2 * r + 1 < m) :
    let B := A.submatrix f f
    discrepancyValues A ⟨2 * r, by omega⟩ = discrepancyValues A ⟨2 * r + 1, by omega⟩ ∧
      discrepancyValues B ⟨2 * r, by omega⟩ ≤ discrepancyValues A ⟨2 * r + 1, by omega⟩ ∧
      discrepancyValues B ⟨2 * r, by omega⟩ = discrepancyValues B ⟨2 * r + 1, by omega⟩ ∧
      discrepancyValues A ⟨2 * r + 2, by omega⟩ ≤ discrepancyValues B ⟨2 * r + 1, by omega⟩ := by
  intro B
  have hB : B.IsHermitian := hA.submatrix f
  obtain ⟨hpA1, hpA2⟩ := discrepancyValues_of_isHermitian_pair hA ⟨r, by omega⟩
  obtain ⟨hpB1, hpB2⟩ := discrepancyValues_of_isHermitian_pair hB ⟨r, by omega⟩
  have heqA := hpA1.trans hpA2.symm
  have heqB := hpB1.trans hpB2.symm
  refine ⟨heqA, heqB ▸ discrepancyValues_submatrix_le hA f ⟨2 * r + 1, hr⟩, heqB, ?_⟩
  rw [← heqB]
  have hle := discrepancyValues_le_submatrix_corank_one hA f ⟨2 * r + 2, by omega⟩ (by dsimp; omega)
  simpa only [Nat.add_sub_cancel] using hle

/-- Counterexample at corank $2$: for the $4 \times 4$ Hermitian matrix
$A = \mathrm{diag}(10, 9, 1, 0)$ and its leading $2 \times 2$ principal submatrix
$B = \mathrm{diag}(10, 9)$, $\delta_0(B) = 1 / 2 < 4 = \delta_2(A)$, refuting the lower
interlacing step $\delta_0(B) \ge \delta_2(A)$ when $n - m \ge 2$. -/
theorem not_discrepancyValues_interlacing_corank_two :
    let A : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![10, 9, 1, 0]
    let f : Fin 2 ↪ Fin 4 := Fin.castLEEmb (by omega)
    let B : Matrix (Fin 2) (Fin 2) ℂ := A.submatrix f f
    A.IsHermitian ∧ discrepancyValues B 0 = 1 / 2 ∧ discrepancyValues A 2 = 4 ∧
      discrepancyValues B 0 < discrepancyValues A 2 := by
  intro A f B
  have hdA : A = diagonal fun i : Fin 4 ↦ (![(10 : ℝ), 9, 1, 0] i : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hdB : B = diagonal fun i : Fin 2 ↦ (![(10 : ℝ), 9] i : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, A, f]
  have hantiA : Antitone ![(10 : ℝ), 9, 1, 0] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  have hantiB : Antitone ![(10 : ℝ), 9] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  have hHermA : A.IsHermitian := hdA ▸ isHermitian_diagonal_ofReal _
  have hvalB : discrepancyValues B 0 = 1 / 2 := by
    rw [hdB, discrepancyValues_diagonal_of_antitone hantiB 0]; norm_num
  have hvalA : discrepancyValues A 2 = 4 := by
    rw [hdA, discrepancyValues_diagonal_of_antitone hantiA 2]; norm_num
  exact ⟨hHermA, hvalB, hvalA, by linarith⟩

/-- For any Hermitian matrix $A \in M_n(\mathbb{C})$ (`properties.tex`, lines 165--169), its
discrepancy values vector equals half the spectral spread of the $2n \times 2n$ block-diagonal
self-direct-sum $A \oplus A$ (automatically vanishing at the final coordinate when $n$ is odd). -/
theorem discrepancyValues_eq_half_spectralSpread_directSum_self {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)
    let A₂ : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
      Matrix.reindex e e (Matrix.fromBlocks A 0 0 A)
    have hA₂ : A₂.IsHermitian := by
      rw [IsHermitian]; ext i j
      simp only [A₂, reindex_apply, conjTranspose_apply, submatrix_apply]
      rcases e.symm i with r | r <;> rcases e.symm j with s | s
      · exact hA.apply r s
      · simp
      · simp
      · exact hA.apply r s
    discrepancyValues A =
      (1 / 2 : ℝ) •
        (spectralSpread hA₂ ∘ Fin.cast (Nat.mul_div_cancel_left n zero_lt_two).symm) := by
  intro e A₂ hA₂
  let lam : Fin n → ℝ := fun r ↦ hA.eigenvalues₀ ⟨r, by rw [Fintype.card_fin]; exact r.isLt⟩
  have hlam_anti : Antitone lam := fun a b hab ↦ hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hab)
  let lam₂ : Fin (2 * n) → ℝ := fun j ↦ lam ⟨(j : ℕ) / 2, by omega⟩
  have hlam₂_anti : Antitone lam₂ := fun a b hab ↦
    hlam_anti (Fin.mk_le_mk.mpr (Nat.div_le_div_right hab))
  have hcharA : A.charpoly = ∏ r : Fin n, (Polynomial.X - Polynomial.C (lam r : ℂ)) := by
    let U : Matrix (Fin n) (Fin n) ℂ := hA.eigenvectorUnitary.1
    have hUU : Uᴴ * U = 1 := by
      simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hspec := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at hspec
    conv_lhs => rw [hspec]
    rw [charpoly_mul_comm, ← Matrix.mul_assoc, hUU, one_mul, charpoly_diagonal]
    let eqc := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let eqv : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n)).symm.trans eqc
    refine Fintype.prod_equiv eqv.symm _ _ fun i ↦ ?_
    have hi : hA.eigenvalues i = lam (eqv.symm i) := by
      have h0 := hA.eigenvalues_apply_equivOfCardEq (eqc.symm i)
      rw [Equiv.apply_symm_apply] at h0; exact h0
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, hi]
  let τ : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    { toFun := fun s ↦ match s with
        | Sum.inl r => ⟨2 * (r : ℕ), by omega⟩
        | Sum.inr r => ⟨2 * (r : ℕ) + 1, by omega⟩
      invFun := fun j ↦ if (j : ℕ) % 2 = 0
        then Sum.inl ⟨(j : ℕ) / 2, by omega⟩ else Sum.inr ⟨(j : ℕ) / 2, by omega⟩
      left_inv := fun s ↦ by
        rcases s with r | r
        · simp only [show (2 * (r : ℕ)) % 2 = 0 by omega, ↓reduceIte, Sum.inl.injEq]
          ext; dsimp; omega
        · simp only [show ¬ (2 * (r : ℕ) + 1) % 2 = 0 by omega, ↓reduceIte, Sum.inr.injEq]
          ext; dsimp; omega
      right_inv := fun j ↦ by dsimp only; split_ifs <;> (ext; dsimp; omega) }
  have hcharA₂ : A₂.charpoly = ∏ j : Fin (2 * n), (Polynomial.X - Polynomial.C (lam₂ j : ℂ)) := by
    have hc1 : A₂.charpoly = A.charpoly * A.charpoly :=
      (charpoly_reindex e (Matrix.fromBlocks A 0 0 A)).trans (charpoly_fromBlocks_zero₁₂ A 0 A)
    let fsum : Fin n ⊕ Fin n → Polynomial ℂ := fun s ↦
      Polynomial.X - Polynomial.C (Sum.elim (fun r ↦ (lam r : ℂ)) (fun r ↦ (lam r : ℂ)) s)
    have hc2 : A.charpoly * A.charpoly = ∏ s : Fin n ⊕ Fin n, fsum s := by
      rw [Fintype.prod_sum_type, hcharA]; rfl
    rw [hc1, hc2]
    refine Fintype.prod_equiv τ _ _ fun s ↦ ?_
    rcases s with r | r
    · have h : (2 * (r : ℕ)) / 2 = (r : ℕ) := by omega
      dsimp only [fsum, Sum.elim_inl, τ, Equiv.coe_fn_mk, lam₂]
      exact congrArg (fun k ↦ Polynomial.X - Polynomial.C (lam k : ℂ)) (Fin.ext h.symm)
    · have h : (2 * (r : ℕ) + 1) / 2 = (r : ℕ) := by omega
      dsimp only [fsum, Sum.elim_inr, τ, Equiv.coe_fn_mk, lam₂]
      exact congrArg (fun k ↦ Polynomial.X - Polynomial.C (lam k : ℂ)) (Fin.ext h.symm)
  have heig₂ := eigenvalues₀_eq_of_charpoly_prod hA₂ hlam₂_anti hcharA₂
  ext i
  rw [Pi.smul_apply, smul_eq_mul, Function.comp_apply, spectralSpread_apply]
  have h1 := heig₂ ⟨i, by omega⟩
  have h2 := heig₂ ⟨2 * n - 1 - (i : ℕ), by omega⟩
  simp only [Fin.val_cast] at *
  rw [h1, h2, discrepancyValues_of_isHermitian hA i]
  dsimp only [lam₂, lam]
  by_cases hlt : (i : ℕ) / 2 < n / 2
  · have harg : (⟨(2 * n - 1 - (i : ℕ)) / 2, by rw [Fintype.card_fin]; omega⟩ :
        Fin (Fintype.card (Fin n))) =
        ⟨n - 1 - (i : ℕ) / 2, by rw [Fintype.card_fin]; omega⟩ := by ext; dsimp; omega
    simp only [hlt, ↓reduceIte]; rw [harg]; ring
  · have harg : (⟨(2 * n - 1 - (i : ℕ)) / 2, by rw [Fintype.card_fin]; omega⟩ :
        Fin (Fintype.card (Fin n))) =
        ⟨(i : ℕ) / 2, by rw [Fintype.card_fin]; omega⟩ := by ext; dsimp; omega
    simp only [hlt, ↓reduceIte]; rw [harg]; ring

end HermitianInterlacing

end Papers.arxiv_2111_11855
