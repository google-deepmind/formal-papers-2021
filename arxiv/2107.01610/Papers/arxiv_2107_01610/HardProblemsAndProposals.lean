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

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
public import Papers.arxiv_2107_01610.ExpandedGabidulin

/-!
# Hard Coding Problems (RSD & MinRank) and Expanded-Gabidulin Public-Key Cryptosystems

This module formalizes Sections 4 and 5 of Wenshuo Guo
and Fang-Wei Fu, *"Two Public Key Cryptosystems Based on Expanded Gabidulin Codes"*
(`arXiv:2107.01610v3`):

1. **Rank Syndrome Decoding (RSD) and MinRank problems (Section 4, `main.tex` lines 286–330)**:
   - `IsRSDSolution`: exact RSD instance predicate $w_R(\bm{e}) \le t$ and $H *ᵥ \bm{e} = \bm{s}$
     (Definition, `main.tex` line 289).
   - `subspaceContainmentProb`: the Gaussian-binomial subspace containment probability
     $\mathrm{P}_{\mathbb{F}_q}(u, v, w) = \begin{bmatrix} u - w \\ v - w \end{bmatrix}_q /
     \begin{bmatrix} u \\ v \end{bmatrix}_q$ (`main.tex` line 295), its explicit product formula
     (`subspaceContainmentProb_eq_prod_div_prod`), asymptotic bounds around $q^{-w(u-v)}$
     (`pow_div_qBinomConst_mul_pow_le_subspaceContainmentProb`,
     `subspaceContainmentProb_le_qBinomConst_mul_inv_pow`), and
     the linear-system overdetermination thresholds in Cases 1 and 2
     (`rsd_case1_overdetermined_iff`, `rsd_case2_overdetermined_iff`, `main.tex` lines 299–302).
   - `IsMinRankSolution` and Table 1 algebraic attack parameter definitions
     (`minRankAttackAB`, `minRankSupportMinorsLargeQ`, `minRankSupportMinorsBinary`,
     `main.tex` lines 305–329).
2. **Proposal I (`main.tex` lines 334–359)**:
   - `proposal1IndexEmbed`, `proposal1ParityCheckSubmatrix`, `proposal1ZeroPad`: column selection
     $S = \bigcup_{j=0}^{n-1} I_j$, shortened parity-check submatrix $\widehat{H}_S$, and
     shortened code $\widehat{\mathcal{G}}_S = \langle \widehat{H}_S \rangle^\perp$.
   - `proposal1Scrambler`: Kronecker block-diagonal column scrambler $T = I_n \otimes A \in
     GL_{\lambda n}(\mathbb{F}_q)$ and its block action $E \mapsto E A$.
   - `IsSystematicGenMatrix` and `proposal1_decryption_correct`: full proof of Proposal I
     decryption correctness showing $\mathrm{Rank}(E'') = \mathrm{Rank}(E') = \mathrm{Rank}(E) = t
     \le \lfloor (n - k) / 2 \rfloor$.
3. **Proposal II and Proposition 4 (`main.tex` lines 360–442)**:
   - **Proposition 4 (`main.tex` line 390)**:
     `rank_verticalBlocks_le_mul_rank_horizontalBlocks` proving
     $\mathrm{Rank}([M_1^T, \dots, M_\lambda^T]^T) \le \lambda \cdot
     \mathrm{Rank}([M_1, \dots, M_\lambda])$.
   - `proposal2BlockEmbed`, `proposal2Scrambler`, `proposal2ExtractVec`,
     `proposal2_decodable_of_errorMatrix_rank`, and `proposal2_decryption_correct`: block-packing
     transformation and full proof of Proposal II decryption correctness (including the divisibility
     case $\lambda \mid n$ of Remark 3, `main.tex` line 439).

## Main declarations

* `Papers.arxiv_2107_01610.IsRSDSolution`,
  `Papers.arxiv_2107_01610.subspaceContainmentProb`,
  `Papers.arxiv_2107_01610.subspaceContainmentProb_eq_prod_div_prod`,
  `Papers.arxiv_2107_01610.IsMinRankSolution`: RSD, Gaussian-binomial probability, and MinRank.
* `Papers.arxiv_2107_01610.proposal1ParityCheckSubmatrix`,
  `Papers.arxiv_2107_01610.proposal1Scrambler`,
  `Papers.arxiv_2107_01610.proposal1_decryption_correct`: Proposal I construction and decryption
  correctness.
* `Papers.arxiv_2107_01610.rank_verticalBlocks_le_mul_rank_horizontalBlocks`,
  `Papers.arxiv_2107_01610.proposal2Scrambler`,
  `Papers.arxiv_2107_01610.proposal2_decryption_correct`: Proposition 4 and Proposal II
  construction and decryption correctness.

## Source correspondence

* `main.tex` (`arXiv:2107.01610v3`):
  * Section 4.1 (lines 288–303): RSD problem,
    $\mathrm{P}_{\mathbb{F}_q}(u,v,w)$, and Cases 1–2 overdetermination bounds.
  * Section 4.2 (lines 304–330): MinRank problem and Table 1.
  * Section 5.1 (lines 334–359): Proposal I key generation, encryption, decryption, and
    correctness proof.
  * Section 5.2 (lines 360–442): Proposal II key generation, encryption, decryption,
    Proposition 4, correctness proof, and Remark 3.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Submodule TauCeti

namespace Papers.arxiv_2107_01610

/-! ### 1. Section 4: RSD problem, $\mathrm{P}_{\mathbb{F}_q}(u, v, w)$,
and MinRank -/

section HardProblems

/-- **Section 4.1 (RSD problem, `main.tex` line 289)**:
A vector $\bm{e} \in E^{\mathrm{Fin}\ n}$ is a solution to the Rank Syndrome Decoding instance
$(H, \bm{s}, t)$ over $E / F$ if $w_R(\bm{e}) \le t$ and $H *ᵥ \bm{e} = \bm{s}$. -/
def IsRSDSolution (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {n r : ℕ} (H : Matrix (Fin r) (Fin n) E) (s : Fin r → E) (t : ℕ) (e : Fin n → E) : Prop :=
  rankWeight F e ≤ t ∧ H *ᵥ e = s

/-- Definitional unfolding of `IsRSDSolution`. -/
@[simp, grind =]
theorem isRSDSolution_iff (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {n r : ℕ} {H : Matrix (Fin r) (Fin n) E} {s : Fin r → E} {t : ℕ} {e : Fin n → E} :
    IsRSDSolution F H s t e ↔ rankWeight F e ≤ t ∧ H *ᵥ e = s := Iff.rfl

/-- **Section 4.1 (`main.tex` line 295)**:
The Gaussian binomial ratio
$\mathrm{P}_{\mathbb{F}_q}(u, v, w) = \begin{bmatrix} u - w \\ v - w \end{bmatrix}_q /
\begin{bmatrix} u \\ v \end{bmatrix}_q$ giving the probability that a uniformly random
$v$-dimensional subspace of $\mathbb{F}_q^u$ contains a fixed $w$-dimensional subspace. -/
@[expose] def subspaceContainmentProb (q u v w : ℕ) : ℝ :=
  qBinom (q : ℝ) (u - w) (v - w) / qBinom (q : ℝ) u v

/-- Definitional unfolding of `subspaceContainmentProb`. -/
theorem subspaceContainmentProb_def (q u v w : ℕ) :
    subspaceContainmentProb q u v w =
      qBinom (q : ℝ) (u - w) (v - w) / qBinom (q : ℝ) u v := rfl

/-- **Section 4.1 (`main.tex` line 296)**:
Explicit product expansion of $\mathrm{P}_{\mathbb{F}_q}(u, v, w)$ for $q \ge 2$ and
$w \le v \le u$:
$$\mathrm{P}_{\mathbb{F}_q}(u, v, w) =
\frac{\prod_{i=0}^{v-w-1} (q^{u-w} - q^i)}{\prod_{i=0}^{v-w-1} (q^{v-w} - q^i)} \Bigg/
\frac{\prod_{i=0}^{v-1} (q^u - q^i)}{\prod_{i=0}^{v-1} (q^v - q^i)}.$$ -/
theorem subspaceContainmentProb_eq_prod_div_prod {q u v w : ℕ} (hq : 2 ≤ q)
    (hwv : w ≤ v) (hvu : v ≤ u) :
    subspaceContainmentProb q u v w =
      ((∏ i ∈ Finset.range (v - w), ((q : ℝ) ^ (u - w - i) - 1)) /
        (∏ i ∈ Finset.range (v - w), ((q : ℝ) ^ (i + 1) - 1))) /
      ((∏ i ∈ Finset.range v, ((q : ℝ) ^ (u - i) - 1)) /
        (∏ i ∈ Finset.range v, ((q : ℝ) ^ (i + 1) - 1))) := by
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  rw [subspaceContainmentProb_def,
    qBinom_eq_prod_div_prod hqR (by omega : v - w ≤ u - w),
    qBinom_eq_prod_div_prod hqR hvu]

/-- For $w \le v \le u$, $0 < \mathrm{P}_{\mathbb{F}_q}(u, v, w)$. -/
theorem subspaceContainmentProb_pos {q u v w : ℕ}
    (hwv : w ≤ v) (hvu : v ≤ u) :
    0 < subspaceContainmentProb q u v w := by
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  exact div_pos (qBinom_pos hq0 (by omega)) (qBinom_pos hq0 hvu)

/-- Asymptotic lower bound (`main.tex` line 296):
$q^{(v - w)(u - v)} / (C_q \cdot q^{v(u - v)}) \le \mathrm{P}_{\mathbb{F}_q}(u, v, w)$. -/
theorem pow_div_qBinomConst_mul_pow_le_subspaceContainmentProb {q u v w : ℕ} (hq : 2 ≤ q)
    (hwv : w ≤ v) (hvu : v ≤ u) :
    (q : ℝ) ^ ((v - w) * (u - v)) / (qBinomConst (q : ℝ) * (q : ℝ) ^ (v * (u - v))) ≤
      subspaceContainmentProb q u v w := by
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hC : 0 < qBinomConst (q : ℝ) := qBinomConst_pos hqR
  have hnum : (q : ℝ) ^ ((v - w) * (u - v)) ≤ qBinom (q : ℝ) (u - w) (v - w) := by
    have h := pow_mul_sub_le_qBinom hqR (by omega : v - w ≤ u - w)
    have hexp : (v - w) * (u - w - (v - w)) = (v - w) * (u - v) := by congr 1; omega
    rwa [hexp] at h
  have hden : qBinom (q : ℝ) u v ≤ qBinomConst (q : ℝ) * (q : ℝ) ^ (v * (u - v)) :=
    qBinom_le_qBinomConst_mul_pow hqR hvu
  have hden_pos : 0 < qBinom (q : ℝ) u v := qBinom_pos (by positivity) hvu
  rw [subspaceContainmentProb_def]
  exact div_le_div₀ (qBinom_pos (Nat.cast_nonneg q) (by omega)).le hnum hden_pos hden

/-- Asymptotic upper bound (`main.tex` line 296):
$\mathrm{P}_{\mathbb{F}_q}(u, v, w) \le C_q \cdot q^{-w(u - v)}$. -/
theorem subspaceContainmentProb_le_qBinomConst_mul_inv_pow {q u v w : ℕ} (hq : 2 ≤ q)
    (hwv : w ≤ v) (hvu : v ≤ u) :
    subspaceContainmentProb q u v w ≤
      qBinomConst (q : ℝ) * ((q : ℝ) ^ (w * (u - v)))⁻¹ := by
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have hC : 0 < qBinomConst (q : ℝ) := qBinomConst_pos hqR
  have hnum : qBinom (q : ℝ) (u - w) (v - w) ≤
      qBinomConst (q : ℝ) * (q : ℝ) ^ ((v - w) * (u - v)) := by
    have h := qBinom_le_qBinomConst_mul_pow hqR (by omega : v - w ≤ u - w)
    have hexp : (v - w) * (u - w - (v - w)) = (v - w) * (u - v) := by congr 1; omega
    rwa [hexp] at h
  have hden : (q : ℝ) ^ (v * (u - v)) ≤ qBinom (q : ℝ) u v :=
    pow_mul_sub_le_qBinom hqR hvu
  have hden_pos : 0 < (q : ℝ) ^ (v * (u - v)) := pow_pos hq0 _
  rw [subspaceContainmentProb_def]
  refine (div_le_div₀ (by positivity) hnum hden_pos hden).trans ?_
  have hexp : v * (u - v) = (v - w) * (u - v) + w * (u - v) := by
    calc v * (u - v)
        = ((v - w) + w) * (u - v) := by congr 1; omega
      _ = (v - w) * (u - v) + w * (u - v) := Nat.add_mul _ _ _
  rw [hexp, pow_add, div_eq_mul_inv, mul_inv, mul_assoc]
  have hcancel : (q : ℝ) ^ ((v - w) * (u - v)) *
      (((q : ℝ) ^ ((v - w) * (u - v)))⁻¹ * ((q : ℝ) ^ (w * (u - v)))⁻¹) =
      ((q : ℝ) ^ (w * (u - v)))⁻¹ := by
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq0.ne'), one_mul]
  rw [hcancel]

/-- **Section 4.1, Case 1 (`main.tex` line 299)**:
For $n \ge 1$, the linear-system overdetermination inequality $n t' \le m(n - k)$ holds if and
only if $t' \le \lfloor m(n - k) / n \rfloor = m - \lceil km / n \rceil$ (when $k \le n$). -/
theorem rsd_case1_overdetermined_iff {m n k t' : ℕ} (hn : 1 ≤ n) :
    n * t' ≤ m * (n - k) ↔ t' ≤ (m * (n - k)) / n := by
  rw [mul_comm n t']
  exact (Nat.le_div_iff_mul_le hn).symm

/-- **Section 4.1, Case 2 (`main.tex` line 301)**:
For $m \ge 1$, the linear-system overdetermination inequality $m t' \le m(n - k)$ holds if and
only if $t' \le n - k$. -/
theorem rsd_case2_overdetermined_iff {m n k t' : ℕ} (hm : 1 ≤ m) :
    m * t' ≤ m * (n - k) ↔ t' ≤ n - k :=
  Nat.mul_le_mul_left_iff hm

/-- **Section 4.2 (MinRank problem, `main.tex` line 305)**:
A vector $\bm{x} \in F^{\mathrm{Fin}\ k}$ is a solution to the MinRank instance
$(M_1, \dots, M_k; t)$ over $F$ if $\mathrm{Rank}(\sum_{i=1}^k x_i M_i) \le t$. -/
def IsMinRankSolution {F : Type*} [Field F] {m n k : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) F) (t : ℕ) (x : Fin k → F) : Prop :=
  (∑ i : Fin k, x i • M i).rank ≤ t

/-- Definitional unfolding of `IsMinRankSolution`. -/
@[simp, grind =]
theorem isMinRankSolution_iff {F : Type*} [Field F] {m n k : ℕ}
    {M : Fin k → Matrix (Fin m) (Fin n) F} {t : ℕ} {x : Fin k → F} :
    IsMinRankSolution M t x ↔ (∑ i : Fin k, x i • M i).rank ≤ t := Iff.rfl

/-- **Table 1 (`main.tex` line 319)**:
Parameters $A = k \binom{n}{t}$ and $B = m \binom{n}{t + 1}$ in the Kipnis–Shamir / minors
algebraic attack on MinRank. -/
@[expose] def minRankAttackAB (m n k t : ℕ) : ℕ × ℕ :=
  (k * n.choose t, m * n.choose (t + 1))

/-- Definitional unfolding of `minRankAttackAB`. -/
theorem minRankAttackAB_def (m n k t : ℕ) :
    minRankAttackAB m n k t = (k * n.choose t, m * n.choose (t + 1)) := rfl

/-- **Table 1 (`main.tex` line 321)**:
Support-minors parameters $A_b, B_b$ over fields $q > b$ at degree $b$. -/
@[expose] def minRankSupportMinorsLargeQ (m n k t b : ℕ) : ℕ × ℤ :=
  (n.choose t * (k + b - 1).choose b,
    ∑ i ∈ Finset.Icc 1 b,
      (-1 : ℤ) ^ (i + 1) *
        (n.choose (t + i) * (m + i - 1).choose i * (k + b - i - 1).choose (b - i) : ℕ))

/-- Definitional unfolding of `minRankSupportMinorsLargeQ`. -/
theorem minRankSupportMinorsLargeQ_def (m n k t b : ℕ) :
    minRankSupportMinorsLargeQ m n k t b =
      (n.choose t * (k + b - 1).choose b,
        ∑ i ∈ Finset.Icc 1 b,
          (-1 : ℤ) ^ (i + 1) *
            (n.choose (t + i) * (m + i - 1).choose i * (k + b - i - 1).choose (b - i) : ℕ)) :=
  rfl

/-- **Table 1 (`main.tex` line 323)**:
Support-minors parameters $A_b, B_b$ over $\mathbb{F}_2$ ($q = 2$) at degree $b$. -/
@[expose] def minRankSupportMinorsBinary (m n k t b : ℕ) : ℕ × ℤ :=
  (∑ j ∈ Finset.Icc 1 b, n.choose t * k.choose j,
    ∑ j ∈ Finset.Icc 1 b, ∑ i ∈ Finset.Icc 1 j,
      (-1 : ℤ) ^ (i + 1) *
        (n.choose (t + i) * (m + i - 1).choose i * k.choose (j - i) : ℕ))

/-- Definitional unfolding of `minRankSupportMinorsBinary`. -/
theorem minRankSupportMinorsBinary_def (m n k t b : ℕ) :
    minRankSupportMinorsBinary m n k t b =
      (∑ j ∈ Finset.Icc 1 b, n.choose t * k.choose j,
        ∑ j ∈ Finset.Icc 1 b, ∑ i ∈ Finset.Icc 1 j,
          (-1 : ℤ) ^ (i + 1) *
            (n.choose (t + i) * (m + i - 1).choose i * k.choose (j - i) : ℕ)) :=
  rfl

end HardProblems

/-! ### 2. Section 5.1: Proposal I and decryption correctness -/

section Proposal1

variable {F : Type*} [Field F]

/-- **Section 5.1 (`main.tex` line 335)**:
Index embedding $S = \bigcup_{j=0}^{n-1} I_j \hookrightarrow \mathrm{Fin}\ n \times \mathrm{Fin}\ m$
selecting the first $\lambda$ coordinates inside each of the $n$ blocks of size $m$. -/
@[expose] def proposal1IndexEmbed {n m lam : ℕ} (hlam : lam ≤ m) :
    Fin n × Fin lam ↪ Fin n × Fin m where
  toFun p := (p.1, Fin.castLT p.2 (p.2.is_lt.trans_le hlam))
  inj' p₁ p₂ h := by
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    have h2' : p₁.2.1 = p₂.2.1 := congrArg (Fin.val : Fin m → ℕ) h2
    exact Prod.ext h1 (Fin.ext h2')

/-- Entry formula for `proposal1IndexEmbed`. -/
@[simp, grind =]
theorem proposal1IndexEmbed_apply {n m lam : ℕ} (hlam : lam ≤ m) (j : Fin n) (i : Fin lam) :
    proposal1IndexEmbed hlam (j, i) = (j, Fin.castLT i (i.is_lt.trans_le hlam)) := rfl

/-- **Section 5.1 (`main.tex` line 339)**:
The shortened parity-check submatrix $\widehat{H}_S$ obtained by restricting the columns of
$\widehat{H}$ to $S$. -/
@[expose] def proposal1ParityCheckSubmatrix {ι : Type*} {n m lam : ℕ} (hlam : lam ≤ m)
    (Hhat : Matrix ι (Fin n × Fin m) F) :
    Matrix ι (Fin n × Fin lam) F :=
  Hhat.submatrix id (proposal1IndexEmbed hlam)

omit [Field F] in
/-- Definitional unfolding of `proposal1ParityCheckSubmatrix`. -/
theorem proposal1ParityCheckSubmatrix_def {ι : Type*} {n m lam : ℕ} (hlam : lam ≤ m)
    (Hhat : Matrix ι (Fin n × Fin m) F) :
    proposal1ParityCheckSubmatrix hlam Hhat =
      Hhat.submatrix id (proposal1IndexEmbed hlam) := rfl

omit [Field F] in
/-- Entry formula for `proposal1ParityCheckSubmatrix`. -/
@[simp, grind =]
theorem proposal1ParityCheckSubmatrix_apply {ι : Type*} {n m lam : ℕ} (hlam : lam ≤ m)
    (Hhat : Matrix ι (Fin n × Fin m) F) (r : ι) (p : Fin n × Fin lam) :
    proposal1ParityCheckSubmatrix hlam Hhat r p = Hhat r (proposal1IndexEmbed hlam p) := rfl

/-- Zero-padding a vector $\bm{e}' \in F^{\mathrm{Fin}\ n \times \mathrm{Fin}\ \lambda}$ to
$\bm{e}'' \in F^{\mathrm{Fin}\ n \times \mathrm{Fin}\ m}$ by appending $m - \lambda$ zeros to
each block (`main.tex` line 350). -/
@[expose] def proposal1ZeroPad {n m lam : ℕ} (e' : Fin n × Fin lam → F) :
    Fin n × Fin m → F :=
  fun p ↦ if h : p.2.1 < lam then e' (p.1, ⟨p.2.1, h⟩) else 0

/-- Definitional unfolding of `proposal1ZeroPad`. -/
theorem proposal1ZeroPad_def {n m lam : ℕ} (e' : Fin n × Fin lam → F) :
    proposal1ZeroPad (m := m) e' =
      fun p ↦ if h : p.2.1 < lam then e' (p.1, ⟨p.2.1, h⟩) else 0 := rfl

/-- Pointwise evaluation of `proposal1ZeroPad`. -/
theorem proposal1ZeroPad_apply {n m lam : ℕ} (e' : Fin n × Fin lam → F)
    (p : Fin n × Fin m) :
    proposal1ZeroPad (m := m) e' p =
      if h : p.2.1 < lam then e' (p.1, ⟨p.2.1, h⟩) else 0 := rfl

/-- Inside $S$ ($i < \lambda$), `proposal1ZeroPad e'` agrees with `e'`. -/
theorem proposal1ZeroPad_apply_lt {n m lam : ℕ} (e' : Fin n × Fin lam → F)
    (j : Fin n) {i : Fin m} (hi : i.1 < lam) :
    proposal1ZeroPad (m := m) e' (j, i) = e' (j, ⟨i.1, hi⟩) :=
  dite_eq_left hi

/-- Outside $S$ ($\lambda \le i$), `proposal1ZeroPad e'` vanishes. -/
@[simp]
theorem proposal1ZeroPad_apply_of_le {n m lam : ℕ} (e' : Fin n × Fin lam → F)
    (j : Fin n) {i : Fin m} (hi : lam ≤ i.1) :
    proposal1ZeroPad (m := m) e' (j, i) = 0 :=
  dite_eq_right (not_lt.mpr hi)

/-- Restricting `proposal1ZeroPad e'` back to $S$ recovers `e'`. -/
@[simp]
theorem proposal1ZeroPad_comp_embed {n m lam : ℕ} (hlam : lam ≤ m)
    (e' : Fin n × Fin lam → F) (p : Fin n × Fin lam) :
    proposal1ZeroPad (m := m) e' (proposal1IndexEmbed hlam p) = e' p := by
  rw [proposal1IndexEmbed_apply, proposal1ZeroPad]
  dsimp only
  have hp : (Fin.castLT p.2 (p.2.is_lt.trans_le hlam)).1 < lam := p.2.is_lt
  rw [dite_eq_left hp]
  rfl

/-- Syndrome equality $\widehat{H} *ᵥ \bm{e}'' = \widehat{H}_S *ᵥ \bm{e}'$ (`main.tex` line 358). -/
theorem mulVec_proposal1ZeroPad {ι : Type*} {n m lam : ℕ} (hlam : lam ≤ m)
    (Hhat : Matrix ι (Fin n × Fin m) F) (e' : Fin n × Fin lam → F) :
    Hhat *ᵥ proposal1ZeroPad (m := m) e' =
      proposal1ParityCheckSubmatrix hlam Hhat *ᵥ e' := by
  ext r
  simp only [Matrix.mulVec, dotProduct, proposal1ParityCheckSubmatrix, Matrix.submatrix_apply,
    id_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun i : Fin lam ↦
      Fin.castLT i (i.is_lt.trans_le hlam))) (Finset.subset_univ _)]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [proposal1ZeroPad, i.is_lt]
    · intro i₁ _ i₂ _ hEq
      have hval : i₁.1 = i₂.1 := congrArg (Fin.val : Fin m → ℕ) hEq
      exact Fin.ext hval
  · intro l _ hl
    have hge : ¬ l.1 < lam := by
      intro hlt
      apply hl
      refine Finset.mem_image.mpr ⟨⟨l.1, hlt⟩, Finset.mem_univ _, ?_⟩
      exact Fin.ext rfl
    simp [proposal1ZeroPad, hge]

/-- **Section 5.1 (`main.tex` line 339)**:
Membership in the shortened code $\widehat{\mathcal{G}}_S = \langle \widehat{H}_S \rangle^\perp$
is equivalent to membership of the zero-padded vector in $\widehat{\mathcal{G}}$
(so $\widehat{\mathcal{G}}_S = \mathrm{shorten}(\widehat{\mathcal{G}}, \mathrm{range}(S))$). -/
theorem mem_checkedBy_proposal1ParityCheckSubmatrix_iff {ι : Type*} {n m lam : ℕ}
    (hlam : lam ≤ m) {Chat : LinearCode F (Fin n × Fin m)}
    {Hhat : Matrix ι (Fin n × Fin m) F}
    (hH : Chat.IsParityCheckMatrix Hhat) (z : Fin n × Fin lam → F) :
    z ∈ (proposal1ParityCheckSubmatrix hlam Hhat).checkedBy ↔
      proposal1ZeroPad (m := m) z ∈ Chat := by
  rw [Matrix.mem_checkedBy_iff, ← mulVec_proposal1ZeroPad hlam,
    LinearCode.isParityCheckMatrix_iff_mem.mp hH]

/-- Dimension lower bound for $\widehat{\mathcal{G}}_S$ (`main.tex` line 335):
when $\widehat{H} \in \mathcal{M}_{m(n-k), nm}(F)$,
$\dim_F \widehat{\mathcal{G}}_S \ge \lambda n - m(n - k) = K$. -/
theorem le_finrank_checkedBy_proposal1 {σ n m lam : ℕ} (hlam : lam ≤ m)
    (Hhat : Matrix (Fin σ) (Fin n × Fin m) F) :
    lam * n - σ ≤ Module.finrank F (proposal1ParityCheckSubmatrix hlam Hhat).checkedBy := by
  rw [Matrix.finrank_checkedBy, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    mul_comm n lam]
  have hrk : (proposal1ParityCheckSubmatrix hlam Hhat).rank ≤ σ :=
    (proposal1ParityCheckSubmatrix hlam Hhat).rank_le_card_height.trans (by simp)
  omega

/-- **Section 5.1 (`main.tex` line 339)**:
The block-diagonal column scrambler
$T = I_n \otimes A \in \mathcal{M}_{n \times \lambda, n \times \lambda}(F)$
constructed from $A \in \mathcal{M}_{\lambda, \lambda}(F)$. -/
@[expose] def proposal1Scrambler {n lam : ℕ} [DecidableEq (Fin n)]
    (A : Matrix (Fin lam) (Fin lam) F) :
    Matrix (Fin n × Fin lam) (Fin n × Fin lam) F :=
  Matrix.kronecker (1 : Matrix (Fin n) (Fin n) F) A

/-- Definitional unfolding of `proposal1Scrambler`. -/
theorem proposal1Scrambler_def {n lam : ℕ} [DecidableEq (Fin n)]
    (A : Matrix (Fin lam) (Fin lam) F) :
    proposal1Scrambler (n := n) A =
      Matrix.kronecker (1 : Matrix (Fin n) (Fin n) F) A := rfl

/-- Entry formula for `proposal1Scrambler`. -/
@[simp, grind =]
theorem proposal1Scrambler_apply {n lam : ℕ} [DecidableEq (Fin n)]
    (A : Matrix (Fin lam) (Fin lam) F) (j₁ j₂ : Fin n) (i₁ i₂ : Fin lam) :
    proposal1Scrambler A (j₁, i₁) (j₂, i₂) = if j₁ = j₂ then A i₁ i₂ else 0 := by
  simp [proposal1Scrambler, Matrix.one_apply]

/-- Invertibility of $T = I_n \otimes A$ when $A \in GL_\lambda(F)$ (`main.tex` line 339). -/
theorem isUnit_proposal1Scrambler {n lam : ℕ} [DecidableEq (Fin n)]
    {A : Matrix (Fin lam) (Fin lam) F} (hA : IsUnit A) :
    IsUnit (proposal1Scrambler (n := n) A) :=
  Matrix.IsUnit.kronecker isUnit_one hA

/-- Explicit inverse $(I_n \otimes A) (I_n \otimes A^{-1}) = 1$ (`main.tex` line 347). -/
theorem proposal1Scrambler_mul_inv {n lam : ℕ} [DecidableEq (Fin n)] [DecidableEq (Fin lam)]
    {A : Matrix (Fin lam) (Fin lam) F} (hA : IsUnit A) :
    proposal1Scrambler (n := n) A * proposal1Scrambler (n := n) A⁻¹ = 1 := by
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [proposal1Scrambler_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    rw [Finset.sum_eq_single j₁]
    · simp only [↓reduceIte]
      have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv A hA_det) i₁) i₂
      simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
    · intro j' _ hj'
      simp [Ne.symm hj']
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ j₁))
  · simp [hj]

/-- Flattening an $n \times \lambda$ error matrix $E$ into a row vector
$\bm{e} \in F^{\mathrm{Fin}\ n \times \mathrm{Fin}\ \lambda}$ (`main.tex` line 341). -/
@[expose] def flattenBlockMatrix {n s : ℕ} (E : Matrix (Fin n) (Fin s) F) : Fin n × Fin s → F :=
  fun p ↦ E p.1 p.2

omit [Field F] in
/-- Entry formula for `flattenBlockMatrix`. -/
@[simp, grind =]
theorem flattenBlockMatrix_apply {n s : ℕ} (E : Matrix (Fin n) (Fin s) F)
    (j : Fin n) (i : Fin s) :
    flattenBlockMatrix E (j, i) = E j i := rfl

/-- Right multiplication by $T = I_n \otimes A$ transforms $E$ into $E A$
(`main.tex` lines 350–353):
$\mathrm{flatten}(E) \, (I_n \otimes A) = \mathrm{flatten}(E A)$. -/
theorem flattenBlockMatrix_vecMul_proposal1Scrambler {n lam : ℕ} [DecidableEq (Fin n)]
    (E : Matrix (Fin n) (Fin lam) F) (A : Matrix (Fin lam) (Fin lam) F) :
    flattenBlockMatrix E ᵥ* proposal1Scrambler A = flattenBlockMatrix (E * A) := by
  ext ⟨j, i⟩
  rw [Matrix.vecMul_apply, dotProduct, Fintype.sum_prod_type, flattenBlockMatrix_apply,
    Matrix.mul_apply]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Matrix.col_apply, flattenBlockMatrix_apply, proposal1Scrambler_apply, ↓reduceIte]
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [hj']
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ j))

/-- Zero-padding $E' \in \mathcal{M}_{n, \lambda}(F)$ to $E'' = [E' \mid 0_{n \times (m - \lambda)}]
\in \mathcal{M}_{n, m}(F)$ preserves matrix rank: $\mathrm{Rank}(E'') = \mathrm{Rank}(E')$
(`main.tex` line 356). -/
theorem rank_errorMatrix_proposal1ZeroPad {n m lam : ℕ} (hlam : lam ≤ m)
    (E' : Matrix (Fin n) (Fin lam) F) :
    (errorMatrix (proposal1ZeroPad (m := m) (flattenBlockMatrix E'))).rank = E'.rank := by
  let E'' := errorMatrix (proposal1ZeroPad (m := m) (flattenBlockMatrix E'))
  have hsub : E'.col = fun i : Fin lam ↦ E''.col (Fin.castLT i (i.is_lt.trans_le hlam)) := by
    ext i j
    simp [E'', Matrix.col_apply, proposal1ZeroPad, flattenBlockMatrix_apply, i.is_lt]
  have hrange : LinearMap.range E''.mulVecLin = LinearMap.range E'.mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, hsub]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      by_cases hlt : l.1 < lam
      · exact Submodule.subset_span ⟨⟨l.1, hlt⟩, by ext j; simp [E'', proposal1ZeroPad, hlt]⟩
      · have hcol0 : E''.col l = 0 := by
          ext j
          simp [E'', proposal1ZeroPad, hlt]
        rw [hcol0]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨Fin.castLT i (i.is_lt.trans_le hlam), rfl⟩
  simp only [Matrix.rank]
  exact congrArg (fun S : Submodule F (Fin n → F) ↦ Module.finrank F S) hrange

/-- A matrix $G_{pub} \in \mathcal{M}_{K, N}(F)$ ($K \le N$) is in **systematic form** if its
first $K$ columns form the $K \times K$ identity matrix (`main.tex` lines 339, 372). -/
@[expose] def IsSystematicGenMatrix {K N : ℕ} (hKN : K ≤ N)
    (Gpub : Matrix (Fin K) (Fin N) F) : Prop :=
  ∀ (i j : Fin K), Gpub i (Fin.castLE hKN j) = if i = j then 1 else 0

/-- Definitional unfolding of `IsSystematicGenMatrix`. -/
theorem isSystematicGenMatrix_iff {K N : ℕ} {hKN : K ≤ N}
    {Gpub : Matrix (Fin K) (Fin N) F} :
    IsSystematicGenMatrix hKN Gpub ↔
      ∀ (i j : Fin K), Gpub i (Fin.castLE hKN j) = if i = j then 1 else 0 := Iff.rfl

/-- Constructor for `IsSystematicGenMatrix`. -/
theorem isSystematicGenMatrix_of_eq {K N : ℕ} (hKN : K ≤ N) (Gpub : Matrix (Fin K) (Fin N) F)
    (h : ∀ (i j : Fin K), Gpub i (Fin.castLE hKN j) = if i = j then 1 else 0) :
    IsSystematicGenMatrix hKN Gpub := h

/-- Entry evaluation from `IsSystematicGenMatrix`. -/
theorem IsSystematicGenMatrix.apply {K N : ℕ} {hKN : K ≤ N}
    {Gpub : Matrix (Fin K) (Fin N) F} (h : IsSystematicGenMatrix hKN Gpub) (i j : Fin K) :
    Gpub i (Fin.castLE hKN j) = if i = j then 1 else 0 := h i j

/-- The $K \times K$ identity matrix is systematic. -/
theorem isSystematicGenMatrix_one (K : ℕ) :
    IsSystematicGenMatrix (le_refl K) (1 : Matrix (Fin K) (Fin K) F) := by
  intro i j
  simp [Matrix.one_apply]

/-- Restricting a codeword $\bm{x} G_{pub}$ of a systematic generator matrix to the first $K$
coordinates recovers the plaintext $\bm{x}$ (`main.tex` lines 347, 387). -/
theorem vecMul_systematicGenMatrix_first_coords {K N : ℕ} {hKN : K ≤ N}
    {Gpub : Matrix (Fin K) (Fin N) F} (hsys : IsSystematicGenMatrix hKN Gpub)
    (x : Fin K → F) (j : Fin K) :
    (x ᵥ* Gpub) (Fin.castLE hKN j) = x j := by
  rw [Matrix.vecMul_apply, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp [hsys j j]
  · intro i _ hne
    simp [hsys i j, hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ j))

/-- **Section 5.1 (Correctness of Decryption for Proposal I, `main.tex` lines 343–359)**:
Let $\widehat{\mathcal{G}} = \phi_{\mathcal{B}}(\mathrm{Gab}_{n, k}(\bm{g}))$ ($w_R(\bm{g}) = n$,
$k \le n$), let $\widehat{H} = \Phi_{\mathcal{B}}(H^T)^T$ be its normal parity-check matrix,
$\widehat{H}_S$ its restriction to $S$, $\widehat{G}_S$ a generator matrix of
$\widehat{\mathcal{G}}_S = \langle \widehat{H}_S \rangle^\perp$, $A \in GL_\lambda(F)$,
$T = I_n \otimes A$, and $G_{pub} = M \widehat{G}_S T^{-1}$ systematic on the first $K$ columns
(under any coordinate bijection $e_{coord} : \mathrm{Fin}\ N \simeq \mathrm{Fin}\ n \times
\mathrm{Fin}\ \lambda$). For any plaintext $\bm{x} \in F^K$ and error matrix
$E \in \mathcal{M}_{n, \lambda}(F)$ with $\mathrm{Rank}(E) \le \lfloor (n - k) / 2 \rfloor$,
setting $\bm{e} = \mathrm{flatten}(E)$ and $\bm{y} = \bm{x} G_{pub} + \bm{e}$:
1. The unscrambled error $\bm{e}' = \bm{e} T = \mathrm{flatten}(E A)$ satisfies
   $\widehat{H}_S *ᵥ (\bm{y} T) = \widehat{H}_S *ᵥ \bm{e}'$.
2. Its zero-padding $\bm{e}'' \in F^{\mathrm{Fin}\ n \times \mathrm{Fin}\ m}$ satisfies the
   decodable condition $\mathrm{Rank}(E'') = \mathrm{Rank}(E) \le \lfloor (n - k) / 2 \rfloor$
   and $\widehat{H} *ᵥ \bm{e}'' = \widehat{H}_S *ᵥ \bm{e}'$, so the expanded Gabidulin decoder
   uniquely recovers $\bm{e}''$ from $\widehat{H}_S *ᵥ (\bm{y} T)$.
3. Restricting $\bm{e}''$ to $S$ yields $\bm{e}'$, multiplying by $T^{-1}$ recovers $\bm{e}$,
   and taking the first $K$ coordinates of $\bm{y} - \bm{e}$ recovers $\bm{x}$. -/
theorem proposal1_decryption_correct
    {E : Type*} [Field E] [Algebra F E] {m : ℕ} (B : Module.Basis (Fin m) F E)
    {n k lam K N σ : ℕ} (hlam : lam ≤ m) (hKN : K ≤ N)
    (eCoord : Fin N ≃ Fin n × Fin lam)
    {H : Matrix (Fin σ) (Fin n) E}
    {GhatS : Matrix (Fin K) (Fin n × Fin lam) F}
    (hGhatS :
      (proposal1ParityCheckSubmatrix hlam (phiMatMatBasis B Hᵀ)ᵀ).checkedBy.IsGeneratorMatrix
        GhatS)
    {A : Matrix (Fin lam) (Fin lam) F} (hA : IsUnit A)
    (M : Matrix (Fin K) (Fin K) F)
    {Gpub : Matrix (Fin K) (Fin N) F}
    (hGpub_eq : ∀ (r : Fin K) (c : Fin N),
      Gpub r c = (M * GhatS * proposal1Scrambler (n := n) A⁻¹) r (eCoord c))
    (hGpub_sys : IsSystematicGenMatrix hKN Gpub)
    (x : Fin K → F) {Emat : Matrix (Fin n) (Fin lam) F} (hE : Emat.rank ≤ (n - k) / 2) :
    let T := proposal1Scrambler (n := n) A
    let Tinv := proposal1Scrambler (n := n) A⁻¹
    let eBlock : Fin n × Fin lam → F := flattenBlockMatrix Emat
    let eVec : Fin N → F := fun c ↦ eBlock (eCoord c)
    let yVec : Fin N → F := x ᵥ* Gpub + eVec
    let yBlock : Fin n × Fin lam → F := fun p ↦ yVec (eCoord.symm p)
    let e' : Fin n × Fin lam → F := eBlock ᵥ* T
    let e'' : Fin n × Fin m → F := proposal1ZeroPad (m := m) e'
    let syn : Fin σ × Fin m → F :=
      proposal1ParityCheckSubmatrix hlam (phiMatMatBasis B Hᵀ)ᵀ *ᵥ (yBlock ᵥ* T)
    IsDecodableExpandedError k n e'' ∧
      (phiMatMatBasis B Hᵀ)ᵀ *ᵥ e'' = syn ∧
      (∀ p : Fin n × Fin lam, e'' (proposal1IndexEmbed hlam p) = e' p) ∧
      e' ᵥ* Tinv = eBlock ∧
      (∀ j : Fin K, (yVec - eVec) (Fin.castLE hKN j) = x j) := by
  intro T Tinv eBlock eVec yVec yBlock e' e'' syn
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hTinv_mul : Tinv * T = 1 := by
    have hAinv : IsUnit A⁻¹ := IsUnit.of_mul_eq_one A (Matrix.nonsing_inv_mul A hA_det)
    simpa [Tinv, T, Matrix.nonsing_inv_nonsing_inv A hA_det] using
      proposal1Scrambler_mul_inv (n := n) hAinv
  have hT_mul_inv : T * Tinv = 1 := proposal1Scrambler_mul_inv (n := n) hA
  have hy_decomp : yBlock = ((x ᵥ* M) ᵥ* GhatS) ᵥ* Tinv + eBlock := by
    ext p
    have hcw : (x ᵥ* Gpub) (eCoord.symm p) = (((x ᵥ* M) ᵥ* GhatS) ᵥ* Tinv) p := by
      rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc]
      simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply,
        hGpub_eq, eCoord.apply_symm_apply]
      rfl
    simp [yBlock, yVec, eVec, hcw]
  have hyT : yBlock ᵥ* T = ((x ᵥ* M) ᵥ* GhatS) + e' := by
    rw [hy_decomp, Matrix.add_vecMul, Matrix.vecMul_vecMul, hTinv_mul, Matrix.vecMul_one]
  have hsyn_eq : syn = proposal1ParityCheckSubmatrix hlam (phiMatMatBasis B Hᵀ)ᵀ *ᵥ e' := by
    have hmem : ((x ᵥ* M) ᵥ* GhatS) ∈
        (proposal1ParityCheckSubmatrix hlam (phiMatMatBasis B Hᵀ)ᵀ).checkedBy :=
      (LinearCode.isGeneratorMatrix_iff_forall.mp hGhatS).2 (x ᵥ* M)
    rw [Matrix.mem_checkedBy_iff] at hmem
    dsimp [syn]
    rw [hyT, Matrix.mulVec_add, hmem, zero_add]
  have hEA_rank : (Emat * A).rank = Emat.rank := by
    apply le_antisymm (Matrix.rank_mul_le_left Emat A)
    have h1 : Emat * A * A⁻¹ = Emat := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA_det, Matrix.mul_one]
    conv_lhs => rw [← h1]
    exact Matrix.rank_mul_le_left (Emat * A) A⁻¹
  have hdec : IsDecodableExpandedError k n e'' := by
    rw [isDecodableExpandedError_iff]
    have he' : e' = flattenBlockMatrix (Emat * A) :=
      flattenBlockMatrix_vecMul_proposal1Scrambler Emat A
    dsimp [e'']
    rw [he', rank_errorMatrix_proposal1ZeroPad hlam (Emat * A), hEA_rank]
    exact hE
  refine ⟨hdec, ?_, fun p ↦ proposal1ZeroPad_comp_embed hlam e' p, ?_, ?_⟩
  · rw [hsyn_eq]
    exact mulVec_proposal1ZeroPad hlam (phiMatMatBasis B Hᵀ)ᵀ e'
  · dsimp [e']
    rw [Matrix.vecMul_vecMul, hT_mul_inv, Matrix.vecMul_one]
  · intro j
    have hsub : yVec - eVec = x ᵥ* Gpub := add_sub_cancel_right _ _
    rw [hsub]
    exact vecMul_systematicGenMatrix_first_coords hGpub_sys x j

end Proposal1

/-! ### 3. Section 5.2: Proposition 4, Proposal II, and decryption correctness -/

section Proposal2

variable {F : Type*} [Field F]

/-- Horizontal concatenation $M = [M_0, \dots, M_{\lambda - 1}] \in \mathcal{M}_{u, \lambda v}(F)$
of $\lambda$ matrices $M_0, \dots, M_{\lambda - 1} \in \mathcal{M}_{u, v}(F)$
(`main.tex` line 393). -/
@[expose] def horizontalBlockMatrix {lam u v : ℕ} (M : Fin lam → Matrix (Fin u) (Fin v) F) :
    Matrix (Fin u) (Fin lam × Fin v) F :=
  Matrix.of fun i p ↦ M p.1 i p.2

omit [Field F] in
/-- Definitional unfolding of `horizontalBlockMatrix`. -/
theorem horizontalBlockMatrix_def {lam u v : ℕ} (M : Fin lam → Matrix (Fin u) (Fin v) F) :
    horizontalBlockMatrix M = Matrix.of fun i p ↦ M p.1 i p.2 := rfl

omit [Field F] in
/-- Entry formula for `horizontalBlockMatrix`. -/
@[simp, grind =]
theorem horizontalBlockMatrix_apply {lam u v : ℕ} (M : Fin lam → Matrix (Fin u) (Fin v) F)
    (i : Fin u) (l : Fin lam) (j : Fin v) :
    horizontalBlockMatrix M i (l, j) = M l i j := rfl

/-- Vertical stacking $M' = [M_0^T, \dots, M_{\lambda - 1}^T]^T \in \mathcal{M}_{\lambda u, v}(F)$
of $\lambda$ matrices $M_0, \dots, M_{\lambda - 1} \in \mathcal{M}_{u, v}(F)$
(`main.tex` line 395). -/
@[expose] def verticalBlockMatrix {lam u v : ℕ} (M : Fin lam → Matrix (Fin u) (Fin v) F) :
    Matrix (Fin lam × Fin u) (Fin v) F :=
  Matrix.of fun p j ↦ M p.1 p.2 j

omit [Field F] in
/-- Definitional unfolding of `verticalBlockMatrix`. -/
theorem verticalBlockMatrix_def {lam u v : ℕ} (M : Fin lam → Matrix (Fin u) (Fin v) F) :
    verticalBlockMatrix M = Matrix.of fun p j ↦ M p.1 p.2 j := rfl

omit [Field F] in
/-- Entry formula for `verticalBlockMatrix`. -/
@[simp, grind =]
theorem verticalBlockMatrix_apply {lam u v : ℕ} (M : Fin lam → Matrix (Fin u) (Fin v) F)
    (l : Fin lam) (i : Fin u) (j : Fin v) :
    verticalBlockMatrix M (l, i) j = M l i j := rfl

/-- Each block $M_l$ satisfies $\mathrm{Rank}(M_l) \le \mathrm{Rank}([M_0, \dots, M_{\lambda - 1}])$
(`main.tex` line 407). -/
theorem rank_le_horizontalBlockMatrix {lam u v : ℕ}
    (M : Fin lam → Matrix (Fin u) (Fin v) F) (l : Fin lam) :
    (M l).rank ≤ (horizontalBlockMatrix M).rank := by
  have hle : LinearMap.range (M l).mulVecLin ≤
      LinearMap.range (horizontalBlockMatrix M).mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨(l, j), rfl⟩
  exact Submodule.finrank_mono hle

/-- **Proposition 4 (`main.tex` lines 390–408)**:
Given $\lambda$ matrices $M_1, \dots, M_\lambda \in \mathcal{M}_{u, v}(F)$, if
$\mathrm{Rank}([M_1, \dots, M_\lambda]) \le t$, then
$\mathrm{Rank}([M_1^T, \dots, M_\lambda^T]^T) \le \lambda t$. -/
theorem rank_verticalBlocks_le_mul_rank_horizontalBlocks {lam u v t : ℕ}
    (M : Fin lam → Matrix (Fin u) (Fin v) F)
    (ht : (horizontalBlockMatrix M).rank ≤ t) :
    (verticalBlockMatrix M).rank ≤ lam * t := by
  have hsum : (verticalBlockMatrix M).rank ≤ ∑ l : Fin lam, (M l).rank := by
    rw [← Matrix.rank_transpose (verticalBlockMatrix M)]
    have hrange : LinearMap.range (verticalBlockMatrix M)ᵀ.mulVecLin ≤
        ((⨆ l ∈ (Finset.univ : Finset (Fin lam)), LinearMap.range (M l)ᵀ.mulVecLin) :
          Submodule F (Fin v → F)) := by
      rw [Matrix.range_mulVecLin, Submodule.span_le]
      rintro _ ⟨⟨l, i⟩, rfl⟩
      refine Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem (Finset.mem_univ l) ?_)
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨i, rfl⟩
    have hfin_sup : ∀ s : Finset (Fin lam),
        Module.finrank F
          ((⨆ l ∈ s, LinearMap.range (M l)ᵀ.mulVecLin) : Submodule F (Fin v → F)) ≤
          ∑ l ∈ s, (M l).rank := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => simp
      | @insert l s hl ih =>
        rw [Finset.iSup_insert, Finset.sum_insert hl]
        have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
          (LinearMap.range (M l)ᵀ.mulVecLin)
          ((⨆ l' ∈ s, LinearMap.range (M l')ᵀ.mulVecLin) : Submodule F (Fin v → F))
        have hlr : Module.finrank F (LinearMap.range (M l)ᵀ.mulVecLin) = (M l).rank := by
          rw [← Matrix.rank_transpose (M l)]
          rfl
        omega
    calc Module.finrank F (LinearMap.range (verticalBlockMatrix M)ᵀ.mulVecLin)
        ≤ Module.finrank F
            ((⨆ l ∈ (Finset.univ : Finset (Fin lam)),
              LinearMap.range (M l)ᵀ.mulVecLin) : Submodule F (Fin v → F)) :=
          Submodule.finrank_mono hrange
      _ ≤ ∑ l : Fin lam, (M l).rank := hfin_sup Finset.univ
  calc (verticalBlockMatrix M).rank
      ≤ ∑ l : Fin lam, (M l).rank := hsum
    _ ≤ ∑ _l : Fin lam, t :=
        Finset.sum_le_sum fun l _ ↦ (rank_le_horizontalBlockMatrix M l).trans ht
    _ = lam * t := by simp

/-- Block-coordinate embedding $\mathrm{Fin}\ n \hookrightarrow \mathrm{Fin}\ u_c \times
\mathrm{Fin}\ \lambda$ (where $u_c = \lceil n / \lambda \rceil$) mapping block index $j$ to
$(\lfloor j / \lambda \rfloor, j \bmod \lambda)$ (`main.tex` line 376). -/
@[expose] def proposal2BlockEmbed {lam : ℕ} (hlam : 1 ≤ lam) (n : ℕ) :
    Fin n ↪ Fin ((n + lam - 1) / lam) × Fin lam where
  toFun j :=
    (⟨j.1 / lam, Nat.div_lt_of_lt_mul (by
        have hdiv := Nat.div_add_mod (n + lam - 1) lam
        have hmod := Nat.mod_lt (n + lam - 1) hlam
        omega)⟩,
      ⟨j.1 % lam, Nat.mod_lt j.1 hlam⟩)
  inj' j₁ j₂ h := by
    rcases Prod.mk.inj h with ⟨hq, hr⟩
    have hq' : j₁.1 / lam = j₂.1 / lam := congrArg Fin.val hq
    have hr' : j₁.1 % lam = j₂.1 % lam := congrArg Fin.val hr
    apply Fin.ext
    have h1 := Nat.div_add_mod j₁.1 lam
    have h2 := Nat.div_add_mod j₂.1 lam
    rw [hq'] at h1
    omega

/-- Entry formula for `proposal2BlockEmbed`. -/
@[simp]
theorem proposal2BlockEmbed_apply {lam : ℕ} (hlam : 1 ≤ lam) (n : ℕ) (j : Fin n) :
    ((proposal2BlockEmbed hlam n j).1.1, (proposal2BlockEmbed hlam n j).2.1) =
      (j.1 / lam, j.1 % lam) := rfl

/-- Extracting the $n$-block error vector $\bm{e} \in F^{\mathrm{Fin}\ n \times \mathrm{Fin}\ m}$
from the $u_c \times m\lambda$ matrix $E$ (`main.tex` line 384). -/
@[expose] def proposal2ExtractVec {lam m : ℕ} (hlam : 1 ≤ lam) (n : ℕ)
    (E : Matrix (Fin ((n + lam - 1) / lam)) (Fin lam × Fin m) F) :
    Fin n × Fin m → F :=
  fun p ↦ E (proposal2BlockEmbed hlam n p.1).1 ((proposal2BlockEmbed hlam n p.1).2, p.2)

omit [Field F] in
/-- Definitional unfolding of `proposal2ExtractVec`. -/
theorem proposal2ExtractVec_def {lam m : ℕ} (hlam : 1 ≤ lam) (n : ℕ)
    (E : Matrix (Fin ((n + lam - 1) / lam)) (Fin lam × Fin m) F) :
    proposal2ExtractVec hlam n E =
      fun p ↦ E (proposal2BlockEmbed hlam n p.1).1 ((proposal2BlockEmbed hlam n p.1).2, p.2) :=
  rfl

omit [Field F] in
/-- Entry formula for `proposal2ExtractVec`. -/
@[simp, grind =]
theorem proposal2ExtractVec_apply {lam m : ℕ} (hlam : 1 ≤ lam) (n : ℕ)
    (E : Matrix (Fin ((n + lam - 1) / lam)) (Fin lam × Fin m) F)
    (j : Fin n) (i : Fin m) :
    proposal2ExtractVec hlam n E (j, i) =
      E (proposal2BlockEmbed hlam n j).1 ((proposal2BlockEmbed hlam n j).2, i) := rfl

/-- Extracting from the zero matrix yields the zero vector. -/
@[simp]
theorem proposal2ExtractVec_zero {lam m : ℕ} (hlam : 1 ≤ lam) (n : ℕ) :
    proposal2ExtractVec hlam n
      (0 : Matrix (Fin ((n + lam - 1) / lam)) (Fin lam × Fin m) F) = 0 := by
  ext ⟨j, i⟩
  rfl

/-- Zero-padding condition (Equation (3), `main.tex` lines 375–382): in the last row of $E$, any
block position $(q, r)$ with $q \lambda + r \ge n$ is zero. -/
@[expose] def IsProposal2ErrorMatrix {lam m : ℕ} (n : ℕ)
    (E : Matrix (Fin ((n + lam - 1) / lam)) (Fin lam × Fin m) F) : Prop :=
  ∀ (q : Fin ((n + lam - 1) / lam)) (r : Fin lam) (i : Fin m),
    n ≤ q.1 * lam + r.1 → E q (r, i) = 0

/-- Definitional unfolding of `IsProposal2ErrorMatrix`. -/
theorem isProposal2ErrorMatrix_iff {lam m : ℕ} {n : ℕ}
    {E : Matrix (Fin ((n + lam - 1) / lam)) (Fin lam × Fin m) F} :
    IsProposal2ErrorMatrix n E ↔
      ∀ (q : Fin ((n + lam - 1) / lam)) (r : Fin lam) (i : Fin m),
        n ≤ q.1 * lam + r.1 → E q (r, i) = 0 := Iff.rfl

/-- Constructor for `IsProposal2ErrorMatrix`. -/
theorem isProposal2ErrorMatrix_of_eq {lam m : ℕ} (n : ℕ)
    (E : Matrix (Fin ((n + lam - 1) / lam)) (Fin lam × Fin m) F)
    (h : ∀ (q : Fin ((n + lam - 1) / lam)) (r : Fin lam) (i : Fin m),
      n ≤ q.1 * lam + r.1 → E q (r, i) = 0) :
    IsProposal2ErrorMatrix n E := h

/-- Entry evaluation from `IsProposal2ErrorMatrix`. -/
theorem IsProposal2ErrorMatrix.apply {lam m : ℕ} {n : ℕ}
    {E : Matrix (Fin ((n + lam - 1) / lam)) (Fin lam × Fin m) F}
    (h : IsProposal2ErrorMatrix n E)
    (q : Fin ((n + lam - 1) / lam)) (r : Fin lam) (i : Fin m)
    (hqr : n ≤ q.1 * lam + r.1) :
    E q (r, i) = 0 := h q r i hqr

/-- The zero matrix satisfies `IsProposal2ErrorMatrix`. -/
@[simp]
theorem isProposal2ErrorMatrix_zero (lam m n : ℕ) :
    IsProposal2ErrorMatrix n
      (0 : Matrix (Fin ((n + lam - 1) / lam)) (Fin lam × Fin m) F) :=
  fun _ _ _ _ ↦ rfl

/-- When $\lambda \mid n$ (Remark 3, `main.tex` line 439), every error matrix satisfies
`IsProposal2ErrorMatrix n E` without zero padding. -/
theorem isProposal2ErrorMatrix_of_dvd {lam m n : ℕ} (hlam : 1 ≤ lam) (hdvd : lam ∣ n)
    (E : Matrix (Fin ((n + lam - 1) / lam)) (Fin lam × Fin m) F) :
    IsProposal2ErrorMatrix n E := by
  intro q r i hqr
  exfalso
  rcases hdvd with ⟨k, rfl⟩
  have hq_lt : q.1 < k := by
    have h1 : lam * k + lam - 1 = (lam - 1) + lam * k := by omega
    have hdiv : (lam * k + lam - 1) / lam = k := by
      rw [h1, Nat.add_mul_div_left _ _ hlam, Nat.div_eq_of_lt (by omega), zero_add]
    exact lt_of_lt_of_eq q.is_lt hdiv
  have hr_lt : r.1 < lam := r.is_lt
  nlinarith

/-- **Section 5.2 (`main.tex` lines 366–371 & Remark 3 line 439)**:
The block-diagonal column scrambler $T = \mathrm{diag}(I_{u_f} \otimes A, A_{sub}) \in
\mathcal{M}_{n \times m, n \times m}(F)$, acting by $A$ on each of the
$u_f = \lfloor n / \lambda \rfloor$ full super-blocks of $\lambda$ blocks and by the top-left
$v \times v$ submatrix $A_{sub}$ ($v = n \bmod \lambda$) on the trailing remainder blocks
(and reducing to $I_{u_f} \otimes A$ when $\lambda \mid n$, i.e. $v = 0$). -/
@[expose] def proposal2Scrambler {lam m n : ℕ} (hlam : 1 ≤ lam)
    (A : Matrix (Fin lam × Fin m) (Fin lam × Fin m) F)
    (Asub : Matrix (Fin (n % lam) × Fin m) (Fin (n % lam) × Fin m) F) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) F :=
  Matrix.of fun p₁ p₂ ↦
    if h₁ : p₁.1.1 < lam * (n / lam) then
      if h₂ : p₂.1.1 < lam * (n / lam) then
        if p₁.1.1 / lam = p₂.1.1 / lam then
          A (⟨p₁.1.1 % lam, Nat.mod_lt _ hlam⟩, p₁.2)
            (⟨p₂.1.1 % lam, Nat.mod_lt _ hlam⟩, p₂.2)
        else 0
      else 0
    else
      if h₂ : p₂.1.1 < lam * (n / lam) then 0
      else
        Asub (⟨p₁.1.1 - lam * (n / lam), by
              have hdiv := Nat.div_add_mod n lam
              omega⟩, p₁.2)
             (⟨p₂.1.1 - lam * (n / lam), by
              have hdiv := Nat.div_add_mod n lam
              omega⟩, p₂.2)

/-- Definitional unfolding of `proposal2Scrambler`. -/
theorem proposal2Scrambler_def {lam m n : ℕ} (hlam : 1 ≤ lam)
    (A : Matrix (Fin lam × Fin m) (Fin lam × Fin m) F)
    (Asub : Matrix (Fin (n % lam) × Fin m) (Fin (n % lam) × Fin m) F) :
    proposal2Scrambler hlam A Asub =
      Matrix.of fun p₁ p₂ ↦
        if _h₁ : p₁.1.1 < lam * (n / lam) then
          if _h₂ : p₂.1.1 < lam * (n / lam) then
            if p₁.1.1 / lam = p₂.1.1 / lam then
              A (⟨p₁.1.1 % lam, Nat.mod_lt _ hlam⟩, p₁.2)
                (⟨p₂.1.1 % lam, Nat.mod_lt _ hlam⟩, p₂.2)
            else 0
          else 0
        else
          if _h₂ : p₂.1.1 < lam * (n / lam) then 0
          else
            Asub (⟨p₁.1.1 - lam * (n / lam), by
                  have hdiv := Nat.div_add_mod n lam
                  omega⟩, p₁.2)
                 (⟨p₂.1.1 - lam * (n / lam), by
                  have hdiv := Nat.div_add_mod n lam
                  omega⟩, p₂.2) := rfl

/-- Entry formula for `proposal2Scrambler` inside the full super-blocks. -/
theorem proposal2Scrambler_apply_lt {lam m n : ℕ} (hlam : 1 ≤ lam)
    (A : Matrix (Fin lam × Fin m) (Fin lam × Fin m) F)
    (Asub : Matrix (Fin (n % lam) × Fin m) (Fin (n % lam) × Fin m) F)
    {j₁ j₂ : Fin n} (hj₁ : j₁.1 < lam * (n / lam)) (hj₂ : j₂.1 < lam * (n / lam))
    (i₁ i₂ : Fin m) :
    proposal2Scrambler hlam A Asub (j₁, i₁) (j₂, i₂) =
      if j₁.1 / lam = j₂.1 / lam then
        A (⟨j₁.1 % lam, Nat.mod_lt _ hlam⟩, i₁)
          (⟨j₂.1 % lam, Nat.mod_lt _ hlam⟩, i₂)
      else 0 := by
  simp [proposal2Scrambler, hj₁, hj₂]

/-- Entry formula for `proposal2Scrambler` in the trailing remainder super-block. -/
theorem proposal2Scrambler_apply_of_le {lam m n : ℕ} (hlam : 1 ≤ lam)
    (A : Matrix (Fin lam × Fin m) (Fin lam × Fin m) F)
    (Asub : Matrix (Fin (n % lam) × Fin m) (Fin (n % lam) × Fin m) F)
    {j₁ j₂ : Fin n} (hj₁ : lam * (n / lam) ≤ j₁.1) (hj₂ : lam * (n / lam) ≤ j₂.1)
    (i₁ i₂ : Fin m) :
    proposal2Scrambler hlam A Asub (j₁, i₁) (j₂, i₂) =
      Asub (⟨j₁.1 - lam * (n / lam), by
            have hdiv := Nat.div_add_mod n lam
            omega⟩, i₁)
           (⟨j₂.1 - lam * (n / lam), by
            have hdiv := Nat.div_add_mod n lam
            omega⟩, i₂) := by
  simp [proposal2Scrambler, not_lt.mpr hj₁, not_lt.mpr hj₂]

/-- Off-diagonal zero entry of `proposal2Scrambler` between full super-blocks and remainder. -/
theorem proposal2Scrambler_apply_lt_le {lam m n : ℕ} (hlam : 1 ≤ lam)
    (A : Matrix (Fin lam × Fin m) (Fin lam × Fin m) F)
    (Asub : Matrix (Fin (n % lam) × Fin m) (Fin (n % lam) × Fin m) F)
    {j₁ j₂ : Fin n} (hj₁ : j₁.1 < lam * (n / lam)) (hj₂ : lam * (n / lam) ≤ j₂.1)
    (i₁ i₂ : Fin m) :
    proposal2Scrambler hlam A Asub (j₁, i₁) (j₂, i₂) = 0 := by
  simp [proposal2Scrambler, hj₁, not_lt.mpr hj₂]

/-- Off-diagonal zero entry of `proposal2Scrambler` between remainder and full super-blocks. -/
theorem proposal2Scrambler_apply_le_lt {lam m n : ℕ} (hlam : 1 ≤ lam)
    (A : Matrix (Fin lam × Fin m) (Fin lam × Fin m) F)
    (Asub : Matrix (Fin (n % lam) × Fin m) (Fin (n % lam) × Fin m) F)
    {j₁ j₂ : Fin n} (hj₁ : lam * (n / lam) ≤ j₁.1) (hj₂ : j₂.1 < lam * (n / lam))
    (i₁ i₂ : Fin m) :
    proposal2Scrambler hlam A Asub (j₁, i₁) (j₂, i₂) = 0 := by
  simp [proposal2Scrambler, not_lt.mpr hj₁, hj₂]

/-- Multiplication of `proposal2Scrambler A Asub` with `proposal2Scrambler A⁻¹ Asub⁻¹` is `1`
when $A$ and $A_{sub}$ are invertible (`main.tex` line 387). -/
theorem proposal2Scrambler_mul_inv {lam m n : ℕ} (hlam : 1 ≤ lam)
    {A : Matrix (Fin lam × Fin m) (Fin lam × Fin m) F} (hA : IsUnit A)
    {Asub : Matrix (Fin (n % lam) × Fin m) (Fin (n % lam) × Fin m) F} (hAsub : IsUnit Asub) :
    proposal2Scrambler (n := n) hlam A Asub * proposal2Scrambler (n := n) hlam A⁻¹ Asub⁻¹ = 1 := by
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAsub_det : IsUnit Asub.det := (Matrix.isUnit_iff_isUnit_det Asub).mp hAsub
  ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hj₁ : j₁.1 < lam * (n / lam)
  · by_cases hj₂ : j₂.1 < lam * (n / lam)
    · by_cases hq : j₁.1 / lam = j₂.1 / lam
      · have hmulA := congrFun (congrFun (Matrix.mul_nonsing_inv A hA_det)
          (⟨j₁.1 % lam, Nat.mod_lt _ hlam⟩, i₁)) (⟨j₂.1 % lam, Nat.mod_lt _ hlam⟩, i₂)
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at hmulA
        have hsum :
            (∑ j : Fin n, ∑ i : Fin m,
              proposal2Scrambler (n := n) hlam A Asub (j₁, i₁) (j, i) *
                proposal2Scrambler (n := n) hlam A⁻¹ Asub⁻¹ (j, i) (j₂, i₂)) =
            ∑ r : Fin lam, ∑ i : Fin m,
              A (⟨j₁.1 % lam, Nat.mod_lt _ hlam⟩, i₁) (r, i) *
                A⁻¹ (r, i) (⟨j₂.1 % lam, Nat.mod_lt _ hlam⟩, i₂) := by
          let emb : Fin lam → Fin n :=
            fun r ↦ ⟨lam * (j₁.1 / lam) + r.1, by
              have hq_lt : j₁.1 / lam < n / lam :=
                (Nat.div_lt_iff_lt_mul hlam).mpr (by rw [mul_comm]; exact hj₁)
              have h1 : lam * (j₁.1 / lam + 1) ≤ lam * (n / lam) :=
                Nat.mul_le_mul_left lam (Nat.succ_le_of_lt hq_lt)
              have h2 : lam * (j₁.1 / lam) + r.1 < lam * (j₁.1 / lam + 1) := by
                rw [Nat.mul_add, mul_one]
                exact Nat.add_lt_add_left r.2 _
              exact Nat.lt_of_lt_of_le (h2.trans_le h1) (Nat.mul_div_le n lam)⟩
          rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
          · rw [Finset.sum_image (fun r₁ _ r₂ _ hEq ↦ Fin.ext (by
              have hv := congrArg Fin.val hEq
              dsimp [emb] at hv
              exact Nat.add_left_cancel hv))]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            have hemb_lt : (emb r).1 < lam * (n / lam) := by
              have hq_lt : j₁.1 / lam < n / lam :=
                (Nat.div_lt_iff_lt_mul hlam).mpr (by rw [mul_comm]; exact hj₁)
              have h1 : lam * (j₁.1 / lam + 1) ≤ lam * (n / lam) :=
                Nat.mul_le_mul_left lam (Nat.succ_le_of_lt hq_lt)
              have h2 : lam * (j₁.1 / lam) + r.1 < lam * (j₁.1 / lam + 1) := by
                rw [Nat.mul_add, mul_one]
                exact Nat.add_lt_add_left r.2 _
              exact h2.trans_le h1
            have hemb_div : (emb r).1 / lam = j₁.1 / lam := by
              dsimp [emb]
              rw [Nat.mul_add_div hlam, Nat.div_eq_of_lt r.2, add_zero]
            have hemb_mod : (emb r).1 % lam = r.1 := by
              dsimp [emb]
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
            have hr_eq : (⟨(emb r).1 % lam, Nat.mod_lt _ hlam⟩ : Fin lam) = r :=
              Fin.ext hemb_mod
            simp [proposal2Scrambler, hj₁, hj₂, hemb_lt, hemb_div, hq, hr_eq]
          · intro j _ hj_not
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            by_cases hj_lt : j.1 < lam * (n / lam)
            · have hdiv_ne : j₁.1 / lam ≠ j.1 / lam := by
                intro hdiv
                apply hj_not
                refine Finset.mem_image.mpr ⟨⟨j.1 % lam, Nat.mod_lt _ hlam⟩, Finset.mem_univ _, ?_⟩
                apply Fin.ext
                dsimp [emb]
                rw [hdiv]
                exact Nat.div_add_mod j.1 lam
              simp [proposal2Scrambler, hj₁, hj_lt, hdiv_ne]
            · simp [proposal2Scrambler, hj₁, hj_lt]
        rw [hsum, hmulA]
        by_cases hEq : (j₁, i₁) = (j₂, i₂)
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          simp
        · simp only [hEq, ↓reduceIte]
          apply ite_eq_right_iff.mpr
          intro hPair
          exfalso
          apply hEq
          rcases Prod.mk.inj hPair with ⟨hmod, hi⟩
          have hmod' : j₁.1 % lam = j₂.1 % lam := congrArg Fin.val hmod
          have hj_eq : j₁ = j₂ := Fin.ext (by
            have d₁ := Nat.div_add_mod j₁.1 lam
            have d₂ := Nat.div_add_mod j₂.1 lam
            rw [hq] at d₁
            exact d₁.symm.trans ((congrArg (lam * (j₂.1 / lam) + ·) hmod').trans d₂))
          exact Prod.ext hj_eq hi
      · have hne : (j₁, i₁) ≠ (j₂, i₂) := fun h ↦ hq (congrArg (fun p ↦ p.1.1 / lam) h)
        simp only [hne, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hj : j.1 < lam * (n / lam)
        · by_cases hq₁ : j₁.1 / lam = j.1 / lam
          · have hq₂ : j.1 / lam ≠ j₂.1 / lam := fun h ↦ hq (hq₁.trans h)
            simp [proposal2Scrambler, hj₁, hj₂, hj, hq₁, hq₂]
          · simp [proposal2Scrambler, hj₁, hj, hq₁]
        · simp [proposal2Scrambler, hj₁, hj]
    · have hne : (j₁, i₁) ≠ (j₂, i₂) := fun h ↦ hj₂ (congrArg (fun p ↦ p.1.1) h ▸ hj₁)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hj : j.1 < lam * (n / lam)
      · simp [proposal2Scrambler, hj₂, hj]
      · simp [proposal2Scrambler, hj₁, hj]
  · by_cases hj₂ : j₂.1 < lam * (n / lam)
    · have hne : (j₁, i₁) ≠ (j₂, i₂) := fun h ↦ hj₁ (congrArg (fun p ↦ p.1.1) h ▸ hj₂)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hj : j.1 < lam * (n / lam)
      · simp [proposal2Scrambler, hj₁, hj]
      · simp [proposal2Scrambler, hj₂, hj]
    · have hmulSub := congrFun (congrFun (Matrix.mul_nonsing_inv Asub hAsub_det)
        (⟨j₁.1 - lam * (n / lam), by have := Nat.div_add_mod n lam; omega⟩, i₁))
        (⟨j₂.1 - lam * (n / lam), by have := Nat.div_add_mod n lam; omega⟩, i₂)
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at hmulSub
      let emb : Fin (n % lam) → Fin n :=
        fun s ↦ ⟨lam * (n / lam) + s.1, by
          have := Nat.div_add_mod n lam
          omega⟩
      have hsum :
          (∑ j : Fin n, ∑ i : Fin m,
            proposal2Scrambler (n := n) hlam A Asub (j₁, i₁) (j, i) *
              proposal2Scrambler (n := n) hlam A⁻¹ Asub⁻¹ (j, i) (j₂, i₂)) =
          ∑ s : Fin (n % lam), ∑ i : Fin m,
            Asub (⟨j₁.1 - lam * (n / lam), by have := Nat.div_add_mod n lam; omega⟩, i₁) (s, i) *
              Asub⁻¹ (s, i)
                (⟨j₂.1 - lam * (n / lam), by have := Nat.div_add_mod n lam; omega⟩, i₂) := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun s₁ _ s₂ _ hEq ↦ Fin.ext (by
            have hv := congrArg Fin.val hEq
            dsimp [emb] at hv
            exact Nat.add_left_cancel hv))]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          have hemb_ge : ¬ (emb s).1 < lam * (n / lam) :=
            Nat.not_lt.mpr (Nat.le_add_right _ _)
          have hs_eq : (⟨(emb s).1 - lam * (n / lam), by
              have := Nat.div_add_mod n lam
              omega⟩ : Fin (n % lam)) = s :=
            Fin.ext (Nat.add_sub_cancel_left _ _)
          simp [proposal2Scrambler, hj₁, hj₂, hemb_ge, hs_eq]
        · intro j _ hj_not
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hj_lt : j.1 < lam * (n / lam)
          · simp [proposal2Scrambler, hj₁, hj_lt]
          · exfalso
            apply hj_not
            refine Finset.mem_image.mpr ⟨⟨j.1 - lam * (n / lam), by
                have := Nat.div_add_mod n lam
                omega⟩, Finset.mem_univ _, ?_⟩
            apply Fin.ext
            exact Nat.add_sub_of_le (Nat.not_lt.mp hj_lt)
      rw [hsum, hmulSub]
      by_cases hEq : (j₁, i₁) = (j₂, i₂)
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        simp
      · simp only [hEq, ↓reduceIte]
        apply ite_eq_right_iff.mpr
        intro hPair
        exfalso
        apply hEq
        rcases Prod.mk.inj hPair with ⟨hs, hi⟩
        have hs' : j₁.1 - lam * (n / lam) = j₂.1 - lam * (n / lam) := congrArg Fin.val hs
        have hj_eq : j₁ = j₂ := Fin.ext
          ((Nat.sub_add_cancel (Nat.not_lt.mp hj₁)).symm.trans
            ((congrArg (· + lam * (n / lam)) hs').trans
              (Nat.sub_add_cancel (Nat.not_lt.mp hj₂))))
        exact Prod.ext hj_eq hi

/-- Action of `proposal2Scrambler` on a padded error matrix $E$ (`main.tex` line 417):
when $A_{sub}$ is the top-left $(n \bmod \lambda) \times (n \bmod \lambda)$ block submatrix of $A$
and $E$ satisfies `IsProposal2ErrorMatrix n E`,
$\mathrm{extract}(E) \, T = \mathrm{extract}(E \cdot A)$. -/
theorem proposal2ExtractVec_vecMul_scrambler {lam m n : ℕ} (hlam : 1 ≤ lam)
    {E : Matrix (Fin ((n + lam - 1) / lam)) (Fin lam × Fin m) F}
    (hE_pad : IsProposal2ErrorMatrix n E)
    (A : Matrix (Fin lam × Fin m) (Fin lam × Fin m) F)
    (Asub : Matrix (Fin (n % lam) × Fin m) (Fin (n % lam) × Fin m) F)
    (hAsub_eq : ∀ (s₁ s₂ : Fin (n % lam)) (i₁ i₂ : Fin m),
      Asub (s₁, i₁) (s₂, i₂) =
        A (⟨s₁.1, s₁.2.trans_le (Nat.mod_lt n hlam).le⟩, i₁)
          (⟨s₂.1, s₂.2.trans_le (Nat.mod_lt n hlam).le⟩, i₂)) :
    proposal2ExtractVec hlam n E ᵥ* proposal2Scrambler (n := n) hlam A Asub =
      proposal2ExtractVec hlam n (E * A) := by
  ext ⟨j, i⟩
  rw [Matrix.vecMul_apply, dotProduct, Fintype.sum_prod_type, proposal2ExtractVec,
    Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hj : j.1 < lam * (n / lam)
  · let emb : Fin lam → Fin n :=
      fun r ↦ ⟨lam * (j.1 / lam) + r.1, by
        have hq_lt : j.1 / lam < n / lam :=
          (Nat.div_lt_iff_lt_mul hlam).mpr (by rw [mul_comm]; exact hj)
        have h1 : lam * (j.1 / lam + 1) ≤ lam * (n / lam) :=
          Nat.mul_le_mul_left lam (Nat.succ_le_of_lt hq_lt)
        have h2 : lam * (j.1 / lam) + r.1 < lam * (j.1 / lam + 1) := by
          rw [Nat.mul_add, mul_one]
          exact Nat.add_lt_add_left r.2 _
        exact Nat.lt_of_lt_of_le (h2.trans_le h1) (Nat.mul_div_le n lam)⟩
    rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun r₁ _ r₂ _ hEq ↦ Fin.ext (by
        have hv := congrArg Fin.val hEq
        dsimp [emb] at hv
        exact Nat.add_left_cancel hv))]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hemb_lt : (emb r).1 < lam * (n / lam) := by
        have hq_lt : j.1 / lam < n / lam :=
          (Nat.div_lt_iff_lt_mul hlam).mpr (by rw [mul_comm]; exact hj)
        have h1 : lam * (j.1 / lam + 1) ≤ lam * (n / lam) :=
          Nat.mul_le_mul_left lam (Nat.succ_le_of_lt hq_lt)
        have h2 : lam * (j.1 / lam) + r.1 < lam * (j.1 / lam + 1) := by
          rw [Nat.mul_add, mul_one]
          exact Nat.add_lt_add_left r.2 _
        exact h2.trans_le h1
      have hemb_div : (emb r).1 / lam = j.1 / lam := by
        dsimp [emb]
        rw [Nat.mul_add_div hlam, Nat.div_eq_of_lt r.2, add_zero]
      have hemb_mod : (emb r).1 % lam = r.1 := by
        dsimp [emb]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      have hr_eq : (⟨(emb r).1 % lam, Nat.mod_lt _ hlam⟩ : Fin lam) = r := Fin.ext hemb_mod
      have hq_emb : (proposal2BlockEmbed hlam n (emb r)).1 = (proposal2BlockEmbed hlam n j).1 :=
        Fin.ext hemb_div
      have hr_emb : (proposal2BlockEmbed hlam n (emb r)).2 = r := hr_eq
      dsimp [proposal2ExtractVec, proposal2Scrambler]
      rw [dite_eq_left hemb_lt, ite_eq_left hj, ite_eq_left hemb_div, hr_eq, hq_emb, hr_emb]
      rfl
    · intro j' _ hj'_not
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hj'_lt : j'.1 < lam * (n / lam)
      · have hdiv_ne : j'.1 / lam ≠ j.1 / lam := by
          intro hdiv
          apply hj'_not
          refine Finset.mem_image.mpr ⟨⟨j'.1 % lam, Nat.mod_lt _ hlam⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext
          dsimp [emb]
          rw [← hdiv]
          exact Nat.div_add_mod j'.1 lam
        simp [proposal2Scrambler, hj, hj'_lt, hdiv_ne]
      · simp [proposal2Scrambler, hj, hj'_lt]
  · have hq_eq : j.1 / lam = n / lam := by
      have h1 : n / lam ≤ j.1 / lam :=
        (Nat.le_div_iff_mul_le hlam).mpr (by rw [mul_comm]; omega)
      have h2 : j.1 / lam ≤ n / lam := Nat.div_le_div_right j.2.le
      omega
    have hr_lt : j.1 % lam < n % lam := by
      have d₁ := Nat.div_add_mod j.1 lam
      have d₂ := Nat.div_add_mod n lam
      rw [hq_eq] at d₁
      omega
    let emb : Fin (n % lam) → Fin n :=
      fun s ↦ ⟨lam * (n / lam) + s.1, by
        have := Nat.div_add_mod n lam
        omega⟩
    rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun s₁ _ s₂ _ hEq ↦ Fin.ext (by
        have hv := congrArg Fin.val hEq
        dsimp [emb] at hv
        exact Nat.add_left_cancel hv))]
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun s : Fin (n % lam) ↦
          (⟨s.1, s.2.trans_le (Nat.mod_lt n hlam).le⟩ : Fin lam))) (Finset.subset_univ _)]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          have hemb_ge : ¬ (emb s).1 < lam * (n / lam) :=
            Nat.not_lt.mpr (Nat.le_add_right _ _)
          have hs_eq : (⟨(emb s).1 - lam * (n / lam), by
              have := Nat.div_add_mod n lam
              omega⟩ : Fin (n % lam)) = s :=
            Fin.ext (Nat.add_sub_cancel_left _ _)
          have hj_sub : (⟨j.1 - lam * (n / lam), by
              have := Nat.div_add_mod n lam
              omega⟩ : Fin (n % lam)) = ⟨j.1 % lam, hr_lt⟩ := by
            apply Fin.ext
            have d₁ := Nat.div_add_mod j.1 lam
            rw [hq_eq] at d₁
            exact (congrArg (· - lam * (n / lam)) d₁.symm).trans (Nat.add_sub_cancel_left _ _)
          have hs_lt_lam : s.1 < lam := s.2.trans (Nat.mod_lt n hlam)
          have hq_emb :
              (proposal2BlockEmbed hlam n (emb s)).1 = (proposal2BlockEmbed hlam n j).1 := by
            apply Fin.ext
            have h1 := (Prod.mk.inj (proposal2BlockEmbed_apply hlam n (emb s))).1
            have h2 := (Prod.mk.inj (proposal2BlockEmbed_apply hlam n j)).1
            rw [h1, h2]
            dsimp [emb]
            rw [Nat.mul_add_div hlam, Nat.div_eq_of_lt hs_lt_lam, add_zero, hq_eq]
          have hr_emb : (proposal2BlockEmbed hlam n (emb s)).2 =
              ⟨s.1, s.2.trans_le (Nat.mod_lt n hlam).le⟩ := by
            apply Fin.ext
            have h1 := (Prod.mk.inj (proposal2BlockEmbed_apply hlam n (emb s))).2
            rw [h1]
            dsimp [emb]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs_lt_lam]
          dsimp [proposal2ExtractVec, proposal2Scrambler]
          rw [dite_eq_right hemb_ge, dite_eq_right hj, hs_eq, hj_sub, hAsub_eq, hq_emb, hr_emb]
          rfl
        · intro s₁ _ s₂ _ hEq
          dsimp at hEq
          exact Fin.ext (congrArg (Fin.val : Fin lam → ℕ) hEq)
      · intro r _ hr_not
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hr_ge : n % lam ≤ r.1 := by
          by_contra hlt
          apply hr_not
          exact Finset.mem_image.mpr ⟨⟨r.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
        have hzero : E (proposal2BlockEmbed hlam n j).1 (r, l) = 0 := by
          apply hE_pad
          have h1 := (Prod.mk.inj (proposal2BlockEmbed_apply hlam n j)).1
          rw [h1, hq_eq, Nat.mul_comm]
          have := Nat.div_add_mod n lam
          omega
        simp [hzero]
    · intro j' _ hj'_not
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hj'_lt : j'.1 < lam * (n / lam)
      · simp [proposal2Scrambler, hj, hj'_lt]
      · exfalso
        apply hj'_not
        refine Finset.mem_image.mpr ⟨⟨j'.1 - lam * (n / lam), by
            have := Nat.div_add_mod n lam
            omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        exact Nat.add_sub_of_le (Nat.not_lt.mp hj'_lt)

/-- **Section 5.2 (`main.tex` lines 421–437)**:
For $E' = E A$ with $\mathrm{Rank}(E') \le t$ and $\lambda t \le \lfloor (n - k) / 2 \rfloor$,
the extracted error vector $\bm{e}' = \mathrm{extract}(E') \in F^{\mathrm{Fin}\ n \times
\mathrm{Fin}\ m}$ satisfies the decodable condition
$\mathrm{Rank}(\mathrm{errorMatrix}(\bm{e}')) \le \lfloor (n - k) / 2 \rfloor$. -/
theorem proposal2_decodable_of_errorMatrix_rank {lam m n k t : ℕ} (hlam : 1 ≤ lam)
    (E' : Matrix (Fin ((n + lam - 1) / lam)) (Fin lam × Fin m) F)
    (hE' : E'.rank ≤ t) (ht : lam * t ≤ (n - k) / 2) :
    IsDecodableExpandedError k n (proposal2ExtractVec hlam n E') := by
  rw [isDecodableExpandedError_iff]
  let M : Fin lam → Matrix (Fin ((n + lam - 1) / lam)) (Fin m) F :=
    fun r ↦ Matrix.of fun q i ↦ E' q (r, i)
  have hhoriz : horizontalBlockMatrix M = E' := by
    ext q ⟨r, i⟩
    rfl
  have hprop4 : (verticalBlockMatrix M).rank ≤ lam * t :=
    rank_verticalBlocks_le_mul_rank_horizontalBlocks M (hhoriz.symm ▸ hE')
  have hrow_sub : (errorMatrix (proposal2ExtractVec hlam n E')).rank ≤
      (verticalBlockMatrix M).rank := by
    rw [← Matrix.rank_transpose (errorMatrix (proposal2ExtractVec hlam n E')),
      ← Matrix.rank_transpose (verticalBlockMatrix M)]
    have hle : LinearMap.range (errorMatrix (proposal2ExtractVec hlam n E'))ᵀ.mulVecLin ≤
        LinearMap.range (verticalBlockMatrix M)ᵀ.mulVecLin := by
      rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span
        ⟨((proposal2BlockEmbed hlam n j).2, (proposal2BlockEmbed hlam n j).1), rfl⟩
    exact Submodule.finrank_mono hle
  exact hrow_sub.trans (hprop4.trans ht)

/-- **Section 5.2 (Correctness of Decryption for Proposal II, `main.tex` lines 387–441)**:
For any plaintext $\bm{x} \in F^K$ and padded error matrix $E$ with $\mathrm{Rank}(E) \le t$
where $\lambda t \le \lfloor (n - k) / 2 \rfloor$, setting $\bm{e} = \mathrm{extract}(E)$ and
$\bm{y} = \bm{x} G_{pub} + \bm{e}$ with $G_{pub} = M \widehat{G} T^{-1}$ systematic on the
first $K$ columns:
1. $\bm{e}' = \bm{e} T = \mathrm{extract}(E A)$ satisfies $\widehat{H} *ᵥ (\bm{y} T) =
   \widehat{H} *ᵥ \bm{e}'$ and the decodable condition
   $\mathrm{Rank}(\mathrm{errorMatrix}(\bm{e}')) \le \lambda t \le \lfloor (n - k) / 2 \rfloor$.
2. Multiplying $\bm{e}'$ by $T^{-1}$ recovers $\bm{e}$, and taking the first $K$ coordinates
   of $\bm{y} - \bm{e}$ recovers $\bm{x}$. -/
theorem proposal2_decryption_correct
    {E : Type*} [Field E] [Algebra F E] {m : ℕ} (B : Module.Basis (Fin m) F E)
    {n k lam K N σ : ℕ} (hlam : 1 ≤ lam) (hKN : K ≤ N)
    (eCoord : Fin N ≃ Fin n × Fin m)
    {H : Matrix (Fin σ) (Fin n) E}
    {Ghat : Matrix (Fin K) (Fin n × Fin m) F}
    (hGhat : (expandedCode B (H.checkedBy)).IsGeneratorMatrix Ghat)
    {A : Matrix (Fin lam × Fin m) (Fin lam × Fin m) F} (hA : IsUnit A)
    {Asub : Matrix (Fin (n % lam) × Fin m) (Fin (n % lam) × Fin m) F} (hAsub : IsUnit Asub)
    (hAsub_eq : ∀ (s₁ s₂ : Fin (n % lam)) (i₁ i₂ : Fin m),
      Asub (s₁, i₁) (s₂, i₂) =
        A (⟨s₁.1, s₁.2.trans_le (Nat.mod_lt n hlam).le⟩, i₁)
          (⟨s₂.1, s₂.2.trans_le (Nat.mod_lt n hlam).le⟩, i₂))
    (M : Matrix (Fin K) (Fin K) F)
    {Gpub : Matrix (Fin K) (Fin N) F}
    (hGpub_eq : ∀ (r : Fin K) (c : Fin N),
      Gpub r c = (M * Ghat * proposal2Scrambler (n := n) hlam A⁻¹ Asub⁻¹) r (eCoord c))
    (hGpub_sys : IsSystematicGenMatrix hKN Gpub)
    (x : Fin K → F)
    {Emat : Matrix (Fin ((n + lam - 1) / lam)) (Fin lam × Fin m) F}
    (hE_pad : IsProposal2ErrorMatrix n Emat)
    {t : ℕ} (hE_rk : Emat.rank ≤ t) (ht : lam * t ≤ (n - k) / 2) :
    let T := proposal2Scrambler (n := n) hlam A Asub
    let Tinv := proposal2Scrambler (n := n) hlam A⁻¹ Asub⁻¹
    let eBlock : Fin n × Fin m → F := proposal2ExtractVec hlam n Emat
    let eVec : Fin N → F := fun c ↦ eBlock (eCoord c)
    let yVec : Fin N → F := x ᵥ* Gpub + eVec
    let yBlock : Fin n × Fin m → F := fun p ↦ yVec (eCoord.symm p)
    let e' : Fin n × Fin m → F := eBlock ᵥ* T
    IsDecodableExpandedError k n e' ∧
      (phiMatMatBasis B Hᵀ)ᵀ *ᵥ (yBlock ᵥ* T) = (phiMatMatBasis B Hᵀ)ᵀ *ᵥ e' ∧
      e' ᵥ* Tinv = eBlock ∧
      (∀ j : Fin K, (yVec - eVec) (Fin.castLE hKN j) = x j) := by
  intro T Tinv eBlock eVec yVec yBlock e'
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hT_mul_inv : T * Tinv = 1 := proposal2Scrambler_mul_inv (n := n) hlam hA hAsub
  have hT_det : IsUnit T.det := IsUnit.of_mul_eq_one Tinv.det
    (by rw [← Matrix.det_mul, hT_mul_inv, Matrix.det_one])
  have hTinv_eq : T⁻¹ = Tinv := Matrix.inv_eq_right_inv hT_mul_inv
  have hTinv_mul : Tinv * T = 1 := hTinv_eq ▸ Matrix.nonsing_inv_mul T hT_det
  have hy_decomp : yBlock = ((x ᵥ* M) ᵥ* Ghat) ᵥ* Tinv + eBlock := by
    ext p
    have hcw : (x ᵥ* Gpub) (eCoord.symm p) = (((x ᵥ* M) ᵥ* Ghat) ᵥ* Tinv) p := by
      rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
      simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply,
        hGpub_eq, eCoord.apply_symm_apply]
      dsimp [Tinv]
      rw [Matrix.mul_assoc]
    simp [yBlock, yVec, eVec, hcw]
  have hyT : yBlock ᵥ* T = ((x ᵥ* M) ᵥ* Ghat) + e' := by
    rw [hy_decomp, Matrix.add_vecMul, Matrix.vecMul_vecMul, hTinv_mul, Matrix.vecMul_one]
  have he' : e' = proposal2ExtractVec hlam n (Emat * A) :=
    proposal2ExtractVec_vecMul_scrambler hlam hE_pad A Asub hAsub_eq
  have hEA_rank : (Emat * A).rank = Emat.rank := by
    apply le_antisymm (Matrix.rank_mul_le_left Emat A)
    have h1 : Emat * A * A⁻¹ = Emat := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA_det, Matrix.mul_one]
    conv_lhs => rw [← h1]
    exact Matrix.rank_mul_le_left (Emat * A) A⁻¹
  have hdec : IsDecodableExpandedError k n e' := by
    rw [he']
    exact proposal2_decodable_of_errorMatrix_rank hlam (Emat * A) (hEA_rank.symm ▸ hE_rk) ht
  refine ⟨hdec, ?_, ?_, ?_⟩
  · have hmem : ((x ᵥ* M) ᵥ* Ghat) ∈ expandedCode B (H.checkedBy) :=
      (LinearCode.isGeneratorMatrix_iff_forall.mp hGhat).2 (x ᵥ* M)
    have hHhat := isParityCheckMatrix_phiMatMatBasis B (Matrix.isParityCheckMatrix_checkedBy H)
    rw [LinearCode.isParityCheckMatrix_iff_mem] at hHhat
    rw [hyT, Matrix.mulVec_add, (hHhat _).mp hmem, zero_add]
  · dsimp [e']
    rw [Matrix.vecMul_vecMul, hT_mul_inv, Matrix.vecMul_one]
  · intro j
    have hsub : yVec - eVec = x ᵥ* Gpub := add_sub_cancel_right _ _
    rw [hsub]
    exact vecMul_systematicGenMatrix_first_coords hGpub_sys x j

end Proposal2

end Papers.arxiv_2107_01610

end
