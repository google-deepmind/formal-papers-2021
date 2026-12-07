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

public import Papers.arxiv_2101_08081.Defs
public import Papers.arxiv_2101_08081.Marginalization
public import Papers.arxiv_2101_08081.SectionCodes

/-!
# Extended Kernel Codes, Final LLR Extraction, and Composite Branch Table Reuse

This module formalizes Section III-A ("Extended kernel codes") and the first part of
Section III-B ("Recursive processing of polarization kernels" and "Reusing the CBTs") of
Peter Trifonov, *Recursive Trellis Processing of Large Polarization Kernels*
(`arXiv:2101.08081v2`).

## Main declarations

- `Papers.«arxiv-2101.08081».kernelLastRows`, `Papers.«arxiv-2101.08081».kernelTopRows`,
  `Papers.«arxiv-2101.08081».kernelSubcode`, `Papers.«arxiv-2101.08081».finrank_kernelSubcode`:
  the $(l - i) \times l$ bottom submatrix of $K$, the $i \times l$ top submatrix
  $K_{0,\dots,i-1}$, and the $(l, l - i)$ kernel subcode $\mathcal{C}^{(i)}$.
- `Papers.«arxiv-2101.08081».extendedGeneratorMatrix`,
  `Papers.«arxiv-2101.08081».extendedKernelCode`,
  `Papers.«arxiv-2101.08081».finrank_extendedKernelCode`:
  the $(l - i) \times (l + 1)$ extended generator matrix $G^{(i)}$ and the extended
  $(l + 1, l - i)$ linear code $\overline{\mathcal{C}}^{(i)}$.
- `Papers.«arxiv-2101.08081».extendedGeneratorMatrix_arikanKernel_zero`,
  `Papers.«arxiv-2101.08081».extendedGeneratorMatrix_arikanKernel_one`:
  Example 1 ($G^{(0)}$ and $G^{(1)}$ for `InformationTheory.arikanKernel`).
- `Papers.«arxiv-2101.08081».puncturedSectionCode_extendedKernelCode_eq`,
  `Papers.«arxiv-2101.08081».shortenedSectionCode_extendedKernelCode_eq`:
  for $[x, y) \subseteq [0, l)$,
  $p_{x,y}(\overline{\mathcal{C}}^{(i)}) = p_{x,y}(\mathcal{C}^{(i)})$
  and $s_{x,y}(\overline{\mathcal{C}}^{(i)}) = s_{x,y}(\mathcal{C}^{(i+1)})$.
- `Papers.«arxiv-2101.08081».sectionQuotient_extendedKernelCode_zero_l_equiv`,
  `Papers.«arxiv-2101.08081».kernelMaxLogLLR_eq_half_extendedCBT_sub`:
  the two-coset isomorphism $p_{0,l}(\overline{\mathcal{C}}^{(i)}) /
  s_{0,l}(\overline{\mathcal{C}}^{(i)}) \simeq_{\mathbb{F}_2} \mathbb{F}_2$ and Equation (6)
  (`\label{mFinalLLR}`), $S_1^{(i)}(u_0^{i-1}, r_0^{l-1}) = \frac{T_{0,l}[0].q - T_{0,l}[1].q}{2}$.
- `Papers.«arxiv-2101.08081».puncturedSectionCode_extendedKernelCode_succ_le`,
  `Papers.«arxiv-2101.08081».shortenedSectionCode_extendedKernelCode_succ_le`,
  `Papers.«arxiv-2101.08081».kernelRowSection_mem_of_punctured_eq`,
  `Papers.«arxiv-2101.08081».translatedSectionCoset_family_eq_of_sectionCodes_eq`,
  `Papers.«arxiv-2101.08081».extendedCBTEntryQ_succ_eq_of_sectionCodes_eq`,
  `Papers.«arxiv-2101.08081».shortenedSectionCode_extendedKernelCode_eq_of_k''_eq`,
  `Papers.«arxiv-2101.08081».sectionQuotient_injective_of_shortened_eq`,
  `Papers.«arxiv-2101.08081».subtable_extendedCBTEntryQ_of_shortened_eq`:
  monotonicity, Lemma 1 (CBT reuse), and subvector CBT reduction.

## Source correspondence

- Section III-A (lines 157–166), Example 1: `extendedGeneratorMatrix`, `extendedKernelCode`,
  `finrank_extendedKernelCode`, `extendedGeneratorMatrix_arikanKernel_zero`,
  `extendedGeneratorMatrix_arikanKernel_one`, `puncturedSectionCode_extendedKernelCode_eq`,
  `shortenedSectionCode_extendedKernelCode_eq`
- Section III-B, Equation (6) (`\label{mFinalLLR}`, lines 223–232):
  `sectionQuotient_extendedKernelCode_zero_l_equiv`, `kernelMaxLogLLR_eq_half_extendedCBT_sub`
- Section III-B.1, Lemma 1 (lines 237–248): `puncturedSectionCode_extendedKernelCode_succ_le`,
  `shortenedSectionCode_extendedKernelCode_succ_le`, `kernelRowSection_mem_of_punctured_eq`,
  `translatedSectionCoset_family_eq_of_sectionCodes_eq`,
  `extendedCBTEntryQ_succ_eq_of_sectionCodes_eq`
- Section III-B.1, Subvector CBT reduction (lines 257–258):
  `shortenedSectionCode_extendedKernelCode_eq_of_k''_eq`,
  `sectionQuotient_injective_of_shortened_eq`, `subtable_extendedCBTEntryQ_of_shortened_eq`

## Formalization notes

Example 1 on line 163 of `rkp.tex` prints `$G^{(0)}=\begin{pmatrix}1&1&1\end{pmatrix}$` for the
second matrix, which is $G^{(1)}$ for $\overline{\mathcal{C}}^{(1)}$; see
`Papers/arxiv-2101.08081/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_08081

open Matrix BigOperators Finset
open TauCeti (LinearCode)
open InformationTheory (arikanKernel)

/-! ### Section III-A: Extended kernel codes $\overline{\mathcal{C}}^{(i)}$ -/

/-- The $(l - i) \times l$ submatrix consisting of the $l - i$ last rows (rows $i, \dots, l - 1$)
of an $l \times l$ polarization kernel $K$. -/
def kernelLastRows {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (i : ℕ) (hi : i ≤ l) : Matrix (Fin (l - i)) (Fin l) (ZMod 2) :=
  Matrix.of fun (r : Fin (l - i)) (c : Fin l) ↦ K ⟨i + r.val, by omega⟩ c

/-- Entry evaluation of `kernelLastRows`. -/
@[simp]
theorem kernelLastRows_apply {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (i : ℕ) (hi : i ≤ l) (r : Fin (l - i)) (c : Fin l) :
    kernelLastRows K i hi r c = K ⟨i + r.val, by omega⟩ c := by rfl

/-- The $i \times l$ submatrix $K_{0,\dots,i-1}$ consisting of the $i$ top rows of an $l \times l$
polarization kernel $K$. -/
def kernelTopRows {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (i : ℕ) (hi : i ≤ l) : Matrix (Fin i) (Fin l) (ZMod 2) :=
  Matrix.of fun (r : Fin i) (c : Fin l) ↦ K ⟨r.val, by omega⟩ c

/-- Entry evaluation of `kernelTopRows`. -/
@[simp]
theorem kernelTopRows_apply {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (i : ℕ) (hi : i ≤ l) (r : Fin i) (c : Fin l) :
    kernelTopRows K i hi r c = K ⟨r.val, by omega⟩ c := by rfl

/-- The linear code $\mathcal{C}^{(i)} \le \mathbb{F}_2^l$ generated by the $l - i$ last rows of
kernel $K$. -/
def kernelSubcode {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (i : ℕ) (hi : i ≤ l) : LinearCode (ZMod 2) (Fin l) :=
  (kernelLastRows K i hi).generatedBy

/-- Membership in `kernelSubcode`: $c \in \mathcal{C}^{(i)}$ if and only if $c = a G_{\ge i}$ for
some coefficient vector $a \in \mathbb{F}_2^{l-i}$. -/
@[simp]
theorem mem_kernelSubcode_iff {l : ℕ} {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    {i : ℕ} {hi : i ≤ l} {c : Fin l → ZMod 2} :
    c ∈ kernelSubcode K i hi ↔ ∃ a : Fin (l - i) → ZMod 2, a ᵥ* kernelLastRows K i hi = c := by
  simp [kernelSubcode, Matrix.mem_generatedBy_iff]

/-- The kernel subcodes are nested across phases: $\mathcal{C}^{(i+1)} \le \mathcal{C}^{(i)}$. -/
theorem kernelSubcode_succ_le {l i : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (hi : i + 1 ≤ l) :
    kernelSubcode K (i + 1) hi ≤ kernelSubcode K i (by omega) := by
  rw [kernelSubcode, Matrix.generatedBy_le_iff]
  intro r
  rw [mem_kernelSubcode_iff]
  refine ⟨Pi.single ⟨r.val + 1, by omega⟩ 1, ?_⟩
  ext c
  simp only [Matrix.vecMul, dotProduct]
  rw [Fintype.sum_eq_single ⟨r.val + 1, by omega⟩]
  · simp [Matrix.row, kernelLastRows, Nat.add_right_comm, Nat.add_assoc]
  · intro x hx
    simp [Pi.single_eq_of_ne hx]

/-- For a non-singular kernel $K$, the rows of `kernelLastRows K i hi` are linearly independent
over $\mathbb{F}_2$. -/
theorem linearIndependent_kernelLastRows_row {l i : ℕ}
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K) (hi : i ≤ l) :
    LinearIndependent (ZMod 2) (kernelLastRows K i hi).row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  let aFull : Fin l → ZMod 2 := fun r ↦
    if hge : i ≤ r.val then a ⟨r.val - i, by omega⟩ else 0
  have hvec : aFull ᵥ* K = 0 := by
    ext c
    have hc := congr_fun ha c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row, kernelLastRows_apply,
      Pi.zero_apply] at hc
    rw [Pi.zero_apply, ← hc]
    simp only [Matrix.vecMul, dotProduct]
    let e : Fin i ⊕ Fin (l - i) ≃ Fin l :=
      { toFun := fun
          | Sum.inl r => ⟨r.val, by omega⟩
          | Sum.inr r => ⟨i + r.val, by omega⟩
        invFun := fun k ↦
          if hlt : k.val < i then Sum.inl ⟨k.val, hlt⟩ else Sum.inr ⟨k.val - i, by omega⟩
        left_inv := fun
          | Sum.inl r => by dsimp; simp [r.isLt]
          | Sum.inr r => by
            dsimp
            have hnot : ¬ (i + r.val < i) := by omega
            simp [hnot]
        right_inv := fun k ↦ by
          dsimp
          by_cases hlt : k.val < i
          · simp [hlt]
          · simp only [hlt, ↓reduceDIte]; ext; dsimp; omega }
    rw [← e.sum_comp, Fintype.sum_sum_type]
    have hleft : ∑ r : Fin i, aFull (e (Sum.inl r)) * K (e (Sum.inl r)) c = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hnot : ¬ (i ≤ r.val) := by omega
      simp [aFull, e, hnot]
    rw [hleft, zero_add]
    refine Fintype.sum_congr _ _ fun r ↦ ?_
    have hge : i ≤ i + r.val := by omega
    simp [aFull, e, hge]
  rcases hK with ⟨u, rfl⟩
  have haFull : aFull = 0 := by
    calc aFull = aFull ᵥ* (u.val * u.inv) := by simp
      _ = (aFull ᵥ* u.val) ᵥ* u.inv := (Matrix.vecMul_vecMul _ _ _).symm
      _ = 0 := by rw [hvec, Matrix.zero_vecMul]
  intro r
  have hr := congr_fun haFull ⟨i + r.val, by omega⟩
  have hge : i ≤ i + r.val := by omega
  simpa [aFull, hge] using hr

/-- For a non-singular $l \times l$ kernel $K$, the subcode $\mathcal{C}^{(i)}$ has dimension
$l - i$. -/
theorem finrank_kernelSubcode {l i : ℕ}
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K) (hi : i ≤ l) :
    Module.finrank (ZMod 2) (kernelSubcode K i hi) = l - i := by
  have hgen : (kernelSubcode K i hi).IsGeneratorMatrix (kernelLastRows K i hi) :=
    (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mpr rfl
  have hcard := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    hgen (linearIndependent_kernelLastRows_row hK hi)
  simpa using hcard.symm

/-- The $(l - i) \times (l + 1)$ generator matrix $G^{(i)}$ of the extended kernel code
$\overline{\mathcal{C}}^{(i)}$: its first $l$ columns are the $l - i$ last rows of $K$, and its
last column (column $l$) has $1$ in the $0$-th row and $0$ in all remaining rows. -/
def extendedGeneratorMatrix {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (i : ℕ) (hi : i ≤ l) : Matrix (Fin (l - i)) (Fin (l + 1)) (ZMod 2) :=
  Matrix.of fun (r : Fin (l - i)) (c : Fin (l + 1)) ↦
    if hlt : c.val < l then
      K ⟨i + r.val, by omega⟩ ⟨c.val, hlt⟩
    else if r.val = 0 then
      1
    else
      0

/-- Evaluation of `extendedGeneratorMatrix` on the first $l$ columns ($c < l$). -/
@[simp]
theorem extendedGeneratorMatrix_apply_lt {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (i : ℕ) (hi : i ≤ l) (r : Fin (l - i)) (c : Fin (l + 1)) (hlt : c.val < l) :
    extendedGeneratorMatrix K i hi r c = K ⟨i + r.val, by omega⟩ ⟨c.val, hlt⟩ := by
  simp [extendedGeneratorMatrix, hlt]

/-- Evaluation of `extendedGeneratorMatrix` on the last column ($c = l$). -/
@[simp]
theorem extendedGeneratorMatrix_apply_last {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (i : ℕ) (hi : i ≤ l) (r : Fin (l - i)) :
    extendedGeneratorMatrix K i hi r (Fin.last l) = if r.val = 0 then 1 else 0 := by
  simp [extendedGeneratorMatrix, Fin.last]

/-- The extended $(l + 1, l - i)$ kernel code $\overline{\mathcal{C}}^{(i)} \le \mathbb{F}_2^{l+1}$
generated by $G^{(i)}$. -/
def extendedKernelCode {l : ℕ} (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (i : ℕ) (hi : i ≤ l) : LinearCode (ZMod 2) (Fin (l + 1)) :=
  (extendedGeneratorMatrix K i hi).generatedBy

/-- Membership in `extendedKernelCode`: $c \in \overline{\mathcal{C}}^{(i)}$ if and only if
$c = a G^{(i)}$ for some message vector $a \in \mathbb{F}_2^{l-i}$. -/
@[simp]
theorem mem_extendedKernelCode_iff {l : ℕ} {K : Matrix (Fin l) (Fin l) (ZMod 2)}
    {i : ℕ} {hi : i ≤ l} {c : Fin (l + 1) → ZMod 2} :
    c ∈ extendedKernelCode K i hi ↔
      ∃ a : Fin (l - i) → ZMod 2, a ᵥ* extendedGeneratorMatrix K i hi = c := by
  simp [extendedKernelCode, Matrix.mem_generatedBy_iff]

/-- For $i < l$ and any message vector $a : \mathrm{Fin}\ (l - i) \to \mathbb{F}_2$, the last
coordinate (at index $l$) of $a G^{(i)}$ is $a_0$ (the bit $u_i$ multiplying row $i$ of $K$). -/
@[simp]
theorem vecMul_extendedGeneratorMatrix_last {l i : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (hi : i < l)
    (a : Fin (l - i) → ZMod 2) :
    (a ᵥ* extendedGeneratorMatrix K i hi.le) (Fin.last l) = a ⟨0, by omega⟩ := by
  simp only [Matrix.vecMul, dotProduct]
  rw [Fintype.sum_eq_single (⟨0, by omega⟩ : Fin (l - i))]
  · simp [extendedGeneratorMatrix, Fin.last]
  · intro r hr
    have hr0 : r.val ≠ 0 := fun h ↦ hr (Fin.ext h)
    simp [extendedGeneratorMatrix, Fin.last, hr0]

/-- For any message vector $a : \mathrm{Fin}\ (l - i) \to \mathbb{F}_2$ and coordinate $j < l$,
the $j$-th coordinate of $a G^{(i)}$ agrees with $(a \cdot K_{i..l-1})_j$. -/
@[simp]
theorem vecMul_extendedGeneratorMatrix_castSucc {l i : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (hi : i ≤ l)
    (a : Fin (l - i) → ZMod 2) (j : Fin l) :
    (a ᵥ* extendedGeneratorMatrix K i hi) j.castSucc =
      (a ᵥ* kernelLastRows K i hi) j := by
  simp only [Matrix.vecMul, dotProduct, Fin.val_castSucc, j.isLt,
    extendedGeneratorMatrix_apply_lt, Fin.eta, kernelLastRows_apply]

/-- For a non-singular kernel $K$, the rows of $G^{(i)}$ are linearly independent. -/
theorem linearIndependent_extendedGeneratorMatrix_row {l i : ℕ}
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K) (hi : i ≤ l) :
    LinearIndependent (ZMod 2) (extendedGeneratorMatrix K i hi).row := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hproj : ∑ r : Fin (l - i), a r • (kernelLastRows K i hi).row r = 0 := by
    ext j
    have hj := congr_fun ha j.castSucc
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row, Fin.val_castSucc,
      j.isLt] using hj
  exact Fintype.linearIndependent_iff.mp (linearIndependent_kernelLastRows_row hK hi) a hproj

/-- **Section III-A (line 158)**: For a non-singular $l \times l$ kernel $K$, the extended kernel
code $\overline{\mathcal{C}}^{(i)} \le \mathbb{F}_2^{l+1}$ is an $(l + 1, l - i)$ linear code. -/
theorem finrank_extendedKernelCode {l i : ℕ}
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K) (hi : i ≤ l) :
    Module.finrank (ZMod 2) (extendedKernelCode K i hi) = l - i := by
  have hgen : (extendedKernelCode K i hi).IsGeneratorMatrix (extendedGeneratorMatrix K i hi) :=
    (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mpr rfl
  have hcard := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    hgen (linearIndependent_extendedGeneratorMatrix_row hK hi)
  simpa using hcard.symm

/-! ### Example 1: Extended generator matrices for the Arikan kernel $F_2$ -/

/-- The canonical $2 \times 2$ Arikan polarization kernel $F_2 = \begin{pmatrix} 1 & 0 \\ 1 & 1
\end{pmatrix}$ is invertible over $\mathbb{F}_2$ ($F_2^2 = I_2$). -/
theorem isUnit_arikanKernel : IsUnit arikanKernel := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  refine ⟨⟨arikanKernel, arikanKernel, ?_, ?_⟩, rfl⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, InformationTheory.arikanKernel_apply, Fin.sum_univ_two, h2]

/-- **Example 1 ($i = 0$)**: For the Arikan kernel $F_2 = \begin{pmatrix} 1 & 0 \\ 1 & 1
\end{pmatrix}$, the extended generator matrix at phase $i = 0$ is
$G^{(0)} = \begin{pmatrix} 1 & 0 & 1 \\ 1 & 1 & 0 \end{pmatrix}$. -/
theorem extendedGeneratorMatrix_arikanKernel_zero :
    extendedGeneratorMatrix arikanKernel 0 (by decide) =
      Matrix.of (fun (r : Fin 2) (c : Fin 3) ↦
        if r = 0 then
          if c = 1 then 0 else 1
        else
          if c = 2 then 0 else 1) := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [extendedGeneratorMatrix, InformationTheory.arikanKernel_apply]

/-- **Example 1 ($i = 1$)**: For the Arikan kernel $F_2 = \begin{pmatrix} 1 & 0 \\ 1 & 1
\end{pmatrix}$, the extended generator matrix at phase $i = 1$ is
$G^{(1)} = \begin{pmatrix} 1 & 1 & 1 \end{pmatrix}$. -/
theorem extendedGeneratorMatrix_arikanKernel_one :
    extendedGeneratorMatrix arikanKernel 1 (by decide) =
      Matrix.of (fun (_ : Fin 1) (_ : Fin 3) ↦ (1 : ZMod 2)) := by
  ext r c
  fin_cases r
  fin_cases c <;> simp [extendedGeneratorMatrix, InformationTheory.arikanKernel_apply]

/-! ### Section codes of $\overline{\mathcal{C}}^{(i)}$ on $[x, y) \subseteq [0, l)$ -/

/-- For any section $[x, y)$ with $y \le l$, puncturing the extended kernel code
$\overline{\mathcal{C}}^{(i)}$ to $[x, y)$ yields the punctured section code of
$\mathcal{C}^{(i)}$:
$p_{x,y}(\overline{\mathcal{C}}^{(i)}) = p_{x,y}(\mathcal{C}^{(i)})$. -/
theorem puncturedSectionCode_extendedKernelCode_eq {l i x y : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (hi : i ≤ l) (hy : y ≤ l) :
    puncturedSectionCode (extendedKernelCode K i hi) x y (by omega) =
      puncturedSectionCode (kernelSubcode K i hi) x y hy := by
  ext w
  simp only [mem_puncturedSectionCode_iff, mem_extendedKernelCode_iff, mem_kernelSubcode_iff]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, hw⟩
    refine ⟨a ᵥ* kernelLastRows K i hi, ⟨a, rfl⟩, fun j ↦ ?_⟩
    have hcast : (⟨x + j.val, by omega⟩ : Fin (l + 1)) =
        (⟨x + j.val, by omega⟩ : Fin l).castSucc := rfl
    rw [← hw j, hcast, vecMul_extendedGeneratorMatrix_castSucc]
  · rintro ⟨_, ⟨a, rfl⟩, hw⟩
    refine ⟨a ᵥ* extendedGeneratorMatrix K i hi, ⟨a, rfl⟩, fun j ↦ ?_⟩
    have hcast : (⟨x + j.val, by omega⟩ : Fin (l + 1)) =
        (⟨x + j.val, by omega⟩ : Fin l).castSucc := rfl
    rw [hcast, vecMul_extendedGeneratorMatrix_castSucc, hw j]

/-- Splits a message vector $a : \mathrm{Fin}\ (l - i) \to \mathbb{F}_2$ (for $i < l$) into its
tail vector $a_{\mathrm{tail}} : \mathrm{Fin}\ (l - (i + 1)) \to \mathbb{F}_2$. -/
def tailMessage {l i : ℕ} (a : Fin (l - i) → ZMod 2) (r : Fin (l - (i + 1))) : ZMod 2 :=
  a ⟨r.val + 1, by omega⟩

/-- Extends a tail message vector $a_{\mathrm{tail}} : \mathrm{Fin}\ (l - (i + 1)) \to \mathbb{F}_2$
by prepending $b \in \mathbb{F}_2$ at index $0$. -/
def consMessage {l i : ℕ} (b : ZMod 2)
    (aTail : Fin (l - (i + 1)) → ZMod 2) (r : Fin (l - i)) : ZMod 2 :=
  if h : r.val = 0 then b else aTail ⟨r.val - 1, by omega⟩

@[simp]
theorem consMessage_zero {l i : ℕ} (hi : i < l) (b : ZMod 2)
    (aTail : Fin (l - (i + 1)) → ZMod 2) :
    consMessage b aTail ⟨0, by omega⟩ = b := by
  simp [consMessage]

@[simp]
theorem consMessage_succ {l i : ℕ} (b : ZMod 2)
    (aTail : Fin (l - (i + 1)) → ZMod 2) (r : Fin (l - (i + 1))) :
    consMessage b aTail ⟨r.val + 1, by omega⟩ = aTail r := by
  simp [consMessage]

@[simp]
theorem consMessage_tailMessage {l i : ℕ} (hi : i < l)
    (a : Fin (l - i) → ZMod 2) :
    consMessage (a ⟨0, by omega⟩) (tailMessage a) = a := by
  ext ⟨r, hr⟩
  rcases r with _ | r
  · simp [consMessage]
  · simp [consMessage, tailMessage]

/-- Multiplying `consMessage b aTail` by `kernelLastRows K i hi.le` decomposes as
$b \cdot K_{i,-} + a_{\mathrm{tail}} K_{i+1..l-1}$. -/
theorem consMessage_vecMul_kernelLastRows {l i : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (hi : i < l)
    (b : ZMod 2) (aTail : Fin (l - (i + 1)) → ZMod 2) :
    (consMessage b aTail ᵥ* kernelLastRows K i hi.le) =
      (fun c ↦ b * K ⟨i, hi⟩ c) + (aTail ᵥ* kernelLastRows K (i + 1) hi) := by
  ext c
  simp only [Matrix.vecMul, dotProduct, Pi.add_apply]
  let e : Option (Fin (l - (i + 1))) ≃ Fin (l - i) :=
    { toFun := fun
        | none => ⟨0, by omega⟩
        | some r => ⟨r.val + 1, by omega⟩
      invFun := fun r =>
        if h : r.val = 0 then none else some ⟨r.val - 1, by omega⟩
      left_inv := fun
        | none => rfl
        | some r => by simp
      right_inv := fun ⟨r, hr⟩ => by
        rcases r with _ | r
        · rfl
        · simp }
  rw [← e.sum_comp, Fintype.sum_option]
  congr 1
  refine Fintype.sum_congr _ _ fun r ↦ ?_
  have hidx : i + (r.val + 1) = i + 1 + r.val := by omega
  simp only [e, Equiv.coe_fn_mk, consMessage_succ, kernelLastRows_apply]
  congr 2
  ext
  exact hidx

@[simp]
theorem consMessage_zero_vecMul_kernelLastRows {l i : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (hi : i < l)
    (aTail : Fin (l - (i + 1)) → ZMod 2) :
    (consMessage 0 aTail ᵥ* kernelLastRows K i hi.le) =
      (aTail ᵥ* kernelLastRows K (i + 1) hi) := by
  ext c
  rw [consMessage_vecMul_kernelLastRows K hi]
  simp

/-- For any section $[x, y)$ with $y \le l$ and phase $i < l$, shortening the extended kernel code
$\overline{\mathcal{C}}^{(i)}$ on $[x, y)$ yields the shortened section code of
$\mathcal{C}^{(i+1)}$:
$s_{x,y}(\overline{\mathcal{C}}^{(i)}) = s_{x,y}(\mathcal{C}^{(i+1)})$.
Because coordinate $l \notin [x, y)$, every codeword of $\overline{\mathcal{C}}^{(i)}$ supported in
$[x, y)$ has last symbol $u_i = 0$ and therefore belongs to $\mathcal{C}^{(i+1)}$. -/
theorem shortenedSectionCode_extendedKernelCode_eq {l i x y : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (hi : i < l) (hy : y ≤ l) :
    shortenedSectionCode (extendedKernelCode K i hi.le) x y (by omega) =
      shortenedSectionCode (kernelSubcode K (i + 1) hi) x y hy := by
  ext w
  simp only [mem_shortenedSectionCode_iff, mem_extendedKernelCode_iff, mem_kernelSubcode_iff]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, h0, hw⟩
    have hlast_out : (Fin.last l) ∉ sectionSet (l + 1) x y := by
      simp [Fin.last]
      omega
    have ha0 : a ⟨0, by omega⟩ = 0 := by
      have h := h0 (Fin.last l) hlast_out
      rwa [vecMul_extendedGeneratorMatrix_last K hi a] at h
    have hsplit : a ᵥ* kernelLastRows K i hi.le =
        tailMessage a ᵥ* kernelLastRows K (i + 1) hi := by
      conv_lhs => rw [← consMessage_tailMessage hi a, ha0]
      exact consMessage_zero_vecMul_kernelLastRows K hi (tailMessage a)
    refine ⟨tailMessage a ᵥ* kernelLastRows K (i + 1) hi, ⟨tailMessage a, rfl⟩, ?_, ?_⟩
    · intro j hj
      have hj' : j.castSucc ∉ sectionSet (l + 1) x y := by
        simpa using hj
      have hval := h0 j.castSucc hj'
      rw [vecMul_extendedGeneratorMatrix_castSucc, hsplit] at hval
      exact hval
    · intro j
      have hcast : (⟨x + j.val, by omega⟩ : Fin (l + 1)) =
          (⟨x + j.val, by omega⟩ : Fin l).castSucc := rfl
      rw [← hw j, hcast, vecMul_extendedGeneratorMatrix_castSucc, hsplit]
  · rintro ⟨_, ⟨aTail, rfl⟩, h0, hw⟩
    let a : Fin (l - i) → ZMod 2 := consMessage 0 aTail
    have hsplit : a ᵥ* kernelLastRows K i hi.le =
        aTail ᵥ* kernelLastRows K (i + 1) hi :=
      consMessage_zero_vecMul_kernelLastRows K hi aTail
    refine ⟨a ᵥ* extendedGeneratorMatrix K i hi.le, ⟨a, rfl⟩, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun j₀ hj₀ ↦ ?_) j
      · intro _
        simp [a, vecMul_extendedGeneratorMatrix_last K hi, consMessage_zero hi]
      · rw [vecMul_extendedGeneratorMatrix_castSucc, hsplit]
        exact h0 j₀ (by simpa using hj₀)
    · intro j
      have hcast : (⟨x + j.val, by omega⟩ : Fin (l + 1)) =
          (⟨x + j.val, by omega⟩ : Fin l).castSucc := rfl
      rw [hcast, vecMul_extendedGeneratorMatrix_castSucc, hsplit, hw j]

/-! ### Section III-B: Extended cosets $\overline{\mathcal{C}}(u_0^{i-1})$ and Equation (6) -/

/-- The prior-decision shift vector $u_0^{i-1} K_{0,\dots,i-1} \in \mathbb{F}_2^l$ on the $l$
kernel coordinates. -/
def priorDecisionWord {l i : ℕ} (hi : i ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (uPrev : Fin i → ZMod 2) :
    Fin l → ZMod 2 :=
  uPrev ᵥ* kernelTopRows K i hi

/-- Unfolding lemma for `priorDecisionWord`. -/
theorem priorDecisionWord_def {l i : ℕ} (hi : i ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (uPrev : Fin i → ZMod 2) :
    priorDecisionWord hi K uPrev = uPrev ᵥ* kernelTopRows K i hi := by rfl

/-- The extended prior-decision offset $w = (u_0^{i-1} K_{0,\dots,i-1}, 0) \in \mathbb{F}_2^{l+1}$
defining the coset $\overline{\mathcal{C}}(u_0^{i-1}) = w + \overline{\mathcal{C}}^{(i)}$. -/
def extendedPriorOffset {l i : ℕ} (hi : i ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (uPrev : Fin i → ZMod 2) :
    Fin (l + 1) → ZMod 2 :=
  Fin.lastCases 0 (priorDecisionWord hi K uPrev)

@[simp]
theorem extendedPriorOffset_castSucc {l i : ℕ} (hi : i ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (uPrev : Fin i → ZMod 2) (j : Fin l) :
    extendedPriorOffset hi K uPrev j.castSucc = priorDecisionWord hi K uPrev j := by
  simp [extendedPriorOffset]

@[simp]
theorem extendedPriorOffset_last {l i : ℕ} (hi : i ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (uPrev : Fin i → ZMod 2) :
    extendedPriorOffset hi K uPrev (Fin.last l) = 0 := by
  simp [extendedPriorOffset]

/-- Decomposition of an encoded full input vector $(u_0^{i-1} \bullet b \bullet u_{i+1}^{l-1})K$
into the prior-decision word $u_0^{i-1} K_{0,\dots,i-1}$ plus the extended kernel message
$(b, u_{i+1}^{l-1}) K_{i,\dots,l-1}$. -/
theorem assembleInput_vecMul_eq_priorDecisionWord_add {l i : ℕ} (hi : i < l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (uPrev : Fin i → ZMod 2) (b : ZMod 2) (uFut : Fin (l - (i + 1)) → ZMod 2) :
    (assembleInput uPrev b uFut ᵥ* K) =
      priorDecisionWord hi.le K uPrev +
        (consMessage b uFut ᵥ* kernelLastRows K i hi.le) := by
  ext c
  simp only [Matrix.vecMul, dotProduct, Pi.add_apply, priorDecisionWord,
    kernelTopRows_apply, kernelLastRows_apply]
  let e : Fin i ⊕ Fin (l - i) ≃ Fin l :=
    { toFun := fun
        | Sum.inl r => ⟨r.val, by omega⟩
        | Sum.inr r => ⟨i + r.val, by omega⟩
      invFun := fun k =>
        if hlt : k.val < i then
          Sum.inl ⟨k.val, hlt⟩
        else
          Sum.inr ⟨k.val - i, by omega⟩
      left_inv := fun
        | Sum.inl r => by dsimp; simp [r.isLt]
        | Sum.inr r => by
          dsimp
          have hnotlt : ¬ (i + r.val < i) := by omega
          simp [hnotlt]
      right_inv := fun k => by
        dsimp
        by_cases hlt : k.val < i
        · simp [hlt]
        · simp only [hlt, ↓reduceDIte]
          ext
          dsimp
          omega }
  rw [← e.sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Fintype.sum_congr _ _ fun r ↦ ?_
    have hlt : (e (Sum.inl r)).val < i := r.isLt
    rw [assembleInput_lt uPrev b uFut (e (Sum.inl r)) hlt]
    rfl
  · refine Fintype.sum_congr _ _ fun r ↦ ?_
    by_cases hr0 : r.val = 0
    · have heq : (e (Sum.inr r)).val = i := by
        dsimp [e]
        omega
      rw [assembleInput_eq uPrev b uFut (e (Sum.inr r)) heq]
      simp [e, consMessage, hr0]
    · have hgt : i < (e (Sum.inr r)).val := by
        dsimp [e]
        omega
      rw [assembleInput_gt uPrev b uFut (e (Sum.inr r)) hgt]
      have hsub : i + r.val - (i + 1) = r.val - 1 := by omega
      simp only [e, Equiv.coe_fn_mk, consMessage, hr0, ↓reduceDIte]
      congr 2
      ext
      exact hsub

/-- The translated section coset $D(u_0^{i-1}) = \{f + w_x^{y-1} \mid f \in D\}$ for a section
coset $D \subseteq \mathbb{F}_2^{y-x}$ and prior decisions $u_0^{i-1}$. -/
def translatedSectionCoset {l i x y : ℕ} (hi : i ≤ l) (hy : y ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (uPrev : Fin i → ZMod 2)
    (D : Finset (Fin (y - x) → ZMod 2)) : Finset (Fin (y - x) → ZMod 2) :=
  D.image fun f ↦ f + sectionRestrictLinear hy (priorDecisionWord hi K uPrev)

/-- Membership in `translatedSectionCoset`: $c \in D(u_0^{i-1})$ if and only if
$c - w_x^{y-1} \in D$ (where in $\mathbb{F}_2$, $c - w = c + w$). -/
@[simp]
theorem mem_translatedSectionCoset_iff {l i x y : ℕ} {hi : i ≤ l} {hy : y ≤ l}
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} {uPrev : Fin i → ZMod 2}
    {D : Finset (Fin (y - x) → ZMod 2)} {c : Fin (y - x) → ZMod 2} :
    c ∈ translatedSectionCoset hi hy K uPrev D ↔
      c - sectionRestrictLinear hy (priorDecisionWord hi K uPrev) ∈ D := by
  simp only [translatedSectionCoset, mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    simpa using hf
  · intro hc
    refine ⟨c - sectionRestrictLinear hy (priorDecisionWord hi K uPrev), hc, ?_⟩
    abel

/-- `translatedSectionCoset` preserves nonemptiness. -/
theorem translatedSectionCoset_nonempty {l i x y : ℕ} (hi : i ≤ l) (hy : y ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (uPrev : Fin i → ZMod 2)
    {D : Finset (Fin (y - x) → ZMod 2)} (hD : D.Nonempty) :
    (translatedSectionCoset hi hy K uPrev D).Nonempty :=
  hD.image _

/-- The CBT correlation value $T_{x,y}[D].q$ for a coset
$D \in p_{x,y}(\overline{\mathcal{C}}^{(i)}) / s_{x,y}(\overline{\mathcal{C}}^{(i)})$
translated by prior decisions $u_0^{i-1}$. -/
def extendedCBTEntryQ {l i x y : ℕ} (hi : i ≤ l) (hy : y ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (uPrev : Fin i → ZMod 2)
    (cRep : Fin (y - x) → ZMod 2) (s : Fin l → ℝ) : ℝ :=
  cosetMaxCorrelation hy
    (translatedSectionCoset hi hy K uPrev
      (sectionCosetOfRep (extendedKernelCode K i hi) (by omega) cRep))
    (translatedSectionCoset_nonempty hi hy K uPrev
      (sectionCosetOfRep_nonempty (extendedKernelCode K i hi) (by omega) cRep))
    s

/-- Unfolding lemma for `extendedCBTEntryQ`. -/
theorem extendedCBTEntryQ_def {l i x y : ℕ} (hi : i ≤ l) (hy : y ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (uPrev : Fin i → ZMod 2)
    (cRep : Fin (y - x) → ZMod 2) (s : Fin l → ℝ) :
    extendedCBTEntryQ hi hy K uPrev cRep s =
      cosetMaxCorrelation hy
        (translatedSectionCoset hi hy K uPrev
          (sectionCosetOfRep (extendedKernelCode K i hi) (by omega) cRep))
        (translatedSectionCoset_nonempty hi hy K uPrev
          (sectionCosetOfRep_nonempty (extendedKernelCode K i hi) (by omega) cRep))
        s := by rfl

/-- The representative of the $b$-th coset ($b \in \mathbb{F}_2$, corresponding to $u_i = b$) of
$p_{0,l}(\overline{\mathcal{C}}^{(i)}) / s_{0,l}(\overline{\mathcal{C}}^{(i)})$ on $[0, l)$:
$b \cdot K_{i,-}$. -/
def fullKernelCosetRep {l i : ℕ} (hi : i < l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (b : ZMod 2) (j : Fin (l - 0)) : ZMod 2 :=
  b * K ⟨i, hi⟩ ⟨j.val, by omega⟩

@[simp]
theorem fullKernelCosetRep_apply {l i : ℕ} (hi : i < l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (b : ZMod 2) (j : Fin (l - 0)) :
    fullKernelCosetRep hi K b j = b * K ⟨i, hi⟩ ⟨j.val, by omega⟩ := by rfl

/-- `fullKernelCosetRep hi K b` always lies in $p_{0,l}(\overline{\mathcal{C}}^{(i)})$. -/
theorem fullKernelCosetRep_mem_punctured {l i : ℕ} (hi : i < l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (b : ZMod 2) :
    fullKernelCosetRep hi K b ∈
      puncturedSectionCode (extendedKernelCode K i hi.le) 0 l (by omega) := by
  rw [puncturedSectionCode_extendedKernelCode_eq K hi.le le_rfl, mem_puncturedSectionCode_iff]
  refine ⟨consMessage b 0 ᵥ* kernelLastRows K i hi.le,
    mem_kernelSubcode_iff.mpr ⟨consMessage b 0, rfl⟩, fun j ↦ ?_⟩
  rw [consMessage_vecMul_kernelLastRows K hi b 0, Matrix.zero_vecMul, add_zero]
  simp [fullKernelCosetRep]

/-- **Section III-B (lines 225–226)**: For a non-singular $l \times l$ kernel $K$ and $i < l$,
the section quotient $p_{0,l}(\overline{\mathcal{C}}^{(i)}) / s_{0,l}(\overline{\mathcal{C}}^{(i)})$
is linearly isomorphic to $\mathbb{F}_2$, with its two cosets represented by
`fullKernelCosetRep hi K 0` ($u_i = 0$) and `fullKernelCosetRep hi K 1` ($u_i = 1$). -/
def sectionQuotient_extendedKernelCode_zero_l_equiv {l i : ℕ}
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K) (hi : i < l) :
    ZMod 2 ≃ₗ[ZMod 2] SectionQuotient (extendedKernelCode K i hi.le) 0 l (by omega) :=
  LinearEquiv.ofBijective
    { toFun := fun b ↦
        Submodule.Quotient.mk
          ⟨fullKernelCosetRep hi K b, fullKernelCosetRep_mem_punctured hi K b⟩
      map_add' := fun b₁ b₂ ↦ by
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; ext j; simp [add_mul]
      map_smul' := fun c b ↦ by
        simp only [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; ext j; simp [mul_assoc] }
    ⟨fun b₁ b₂ h ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk] at h
      rw [Submodule.Quotient.eq] at h
      simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub] at h
      rw [shortenedSectionCode_extendedKernelCode_eq K hi le_rfl,
        mem_shortenedSectionCode_iff] at h
      rcases h with ⟨c, hc, _, hcw⟩
      rcases mem_kernelSubcode_iff.mp hc with ⟨aTail, rfl⟩
      have hdiff : consMessage (b₁ - b₂) (-aTail) ᵥ* kernelLastRows K i hi.le = 0 := by
        rw [consMessage_vecMul_kernelLastRows K hi, Matrix.neg_vecMul]
        ext j
        have hj := hcw ⟨j.val, by omega⟩
        simp only [Nat.zero_add, Pi.sub_apply, fullKernelCosetRep_apply, Fin.eta] at hj
        simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
        rw [hj]
        ring
      have hli := Fintype.linearIndependent_iff.mp (linearIndependent_kernelLastRows_row hK hi.le)
      have h0 := hli (consMessage (b₁ - b₂) (-aTail)) (by
        ext j
        simpa [Matrix.vecMul, dotProduct, Matrix.row, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] using congr_fun hdiff j) ⟨0, by omega⟩
      rw [consMessage_zero hi] at h0
      exact sub_eq_zero.mp h0,
     fun q ↦ by
      refine Quotient.inductionOn' q fun ⟨w, hw⟩ ↦ ?_
      rw [puncturedSectionCode_extendedKernelCode_eq K hi.le le_rfl,
        mem_puncturedSectionCode_iff] at hw
      rcases hw with ⟨c, hc, hwa⟩
      rcases mem_kernelSubcode_iff.mp hc with ⟨a, rfl⟩
      refine ⟨a ⟨0, by omega⟩, ?_⟩
      change Submodule.Quotient.mk
          (⟨fullKernelCosetRep hi K (a ⟨0, by omega⟩),
            fullKernelCosetRep_mem_punctured hi K _⟩ :
            puncturedSectionCode (extendedKernelCode K i hi.le) 0 l (by omega)) =
        Submodule.Quotient.mk (⟨w, _⟩ :
            puncturedSectionCode (extendedKernelCode K i hi.le) 0 l (by omega))
      rw [Submodule.Quotient.eq]
      simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub]
      rw [shortenedSectionCode_extendedKernelCode_eq K hi le_rfl,
        mem_shortenedSectionCode_iff]
      refine ⟨(-tailMessage a) ᵥ* kernelLastRows K (i + 1) hi,
        mem_kernelSubcode_iff.mpr ⟨-tailMessage a, rfl⟩, ?_, fun j ↦ ?_⟩
      · intro j hj; simp [sectionSet_zero_self] at hj
      · have hsplit : a ᵥ* kernelLastRows K i hi.le =
            (fun c ↦ a ⟨0, by omega⟩ * K ⟨i, hi⟩ c) +
              (tailMessage a ᵥ* kernelLastRows K (i + 1) hi) := by
          conv_lhs => rw [← consMessage_tailMessage hi a]
          exact consMessage_vecMul_kernelLastRows K hi (a ⟨0, by omega⟩) (tailMessage a)
        have hj := hwa j
        have hsp := congr_fun hsplit ⟨j.val, by omega⟩
        simp only [Nat.zero_add, Pi.add_apply] at hj hsp
        simp only [Nat.zero_add, Matrix.neg_vecMul, Pi.neg_apply, Pi.sub_apply,
          fullKernelCosetRep_apply]
        rw [← hj, hsp]
        abel⟩

/-- For a non-singular kernel $K$ and $i < l$, $p_{0,l}(\overline{\mathcal{C}}^{(i)}) /
s_{0,l}(\overline{\mathcal{C}}^{(i)})$ contains exactly $2$ cosets. -/
theorem card_sectionQuotient_extendedKernelCode_zero_l {l i : ℕ}
    {K : Matrix (Fin l) (Fin l) (ZMod 2)} (hK : IsUnit K) (hi : i < l) :
    Nat.card (SectionQuotient (extendedKernelCode K i hi.le) 0 l (by omega)) = 2 := by
  rw [← Nat.card_congr (sectionQuotient_extendedKernelCode_zero_l_equiv hK hi).toEquiv]
  simp

/-- The translated full-kernel coset $D_b(u_0^{i-1})$ on $[0, l)$ for $b \in \mathbb{F}_2$ consists
precisely of the encoded words $(u_0^{i-1} \bullet b \bullet u_{i+1}^{l-1})K$ as $u_{i+1}^{l-1}$
ranges over $\mathbb{F}_2^{l-i-1}$. -/
theorem mem_translatedSectionCoset_fullKernelCosetRep_iff {l i : ℕ} (hi : i < l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (uPrev : Fin i → ZMod 2) (b : ZMod 2)
    (c : Fin (l - 0) → ZMod 2) :
    c ∈ translatedSectionCoset hi.le le_rfl K uPrev
        (sectionCosetOfRep (extendedKernelCode K i hi.le) (by omega)
          (fullKernelCosetRep hi K b)) ↔
      ∃ uFut : Fin (l - (i + 1)) → ZMod 2,
        (fun j : Fin (l - 0) ↦ (assembleInput uPrev b uFut ᵥ* K) ⟨j.val, by omega⟩) = c := by
  rw [mem_translatedSectionCoset_iff, mem_sectionCosetOfRep_iff,
    shortenedSectionCode_extendedKernelCode_eq K hi le_rfl,
    mem_shortenedSectionCode_iff]
  simp only [sectionSet_zero_self, Set.mem_univ, not_true_eq_false, IsEmpty.forall_iff,
    implies_true, true_and, mem_kernelSubcode_iff]
  constructor
  · rintro ⟨_, ⟨uFut, rfl⟩, hcw⟩
    refine ⟨uFut, ?_⟩
    ext j
    have hj := hcw j
    simp only [Nat.zero_add, Pi.sub_apply, sectionRestrictLinear_apply,
      fullKernelCosetRep_apply] at hj
    have hdecomp := congr_fun (assembleInput_vecMul_eq_priorDecisionWord_add hi K uPrev b uFut)
      ⟨j.val, by omega⟩
    rw [hdecomp, consMessage_vecMul_kernelLastRows K hi]
    simp only [Pi.add_apply]
    rw [hj]
    abel
  · rintro ⟨uFut, rfl⟩
    refine ⟨uFut ᵥ* kernelLastRows K (i + 1) hi, ⟨uFut, rfl⟩, fun j ↦ ?_⟩
    simp only [Nat.zero_add, Pi.sub_apply, sectionRestrictLinear_apply,
      fullKernelCosetRep_apply]
    have hdecomp := congr_fun (assembleInput_vecMul_eq_priorDecisionWord_add hi K uPrev b uFut)
      ⟨j.val, by omega⟩
    rw [hdecomp, consMessage_vecMul_kernelLastRows K hi]
    simp only [Pi.add_apply]
    abel

private lemma sectionCorrelation_zero_self_eq_correlation {l : ℕ}
    (w : Fin l → ZMod 2) (s : Fin l → ℝ) :
    sectionCorrelation le_rfl (fun j : Fin (l - 0) ↦ w ⟨j.val, by omega⟩) s =
      correlation w s := by
  rw [sectionCorrelation_def, correlation_def]
  let e : Fin (l - 0) ≃ Fin l :=
    { toFun := fun j ↦ ⟨j.val, by omega⟩
      invFun := fun j ↦ ⟨j.val, by omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.sum_comp]
  refine Fintype.sum_congr _ _ fun j ↦ ?_
  simp [e]

/-- At section $[0, l)$, the CBT entry `extendedCBTEntryQ` for coset representative
`fullKernelCosetRep hi K b` equals `maxKernelCorrelation K s uPrev b`. -/
theorem extendedCBTEntryQ_fullKernelCosetRep_eq_maxKernelCorrelation
    {l i : ℕ} (hi : i < l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (uPrev : Fin i → ZMod 2)
    (s : Fin l → ℝ) (b : ZMod 2) :
    extendedCBTEntryQ hi.le le_rfl K uPrev (fullKernelCosetRep hi K b) s =
      maxKernelCorrelation K s uPrev b := by
  rw [extendedCBTEntryQ_def, maxKernelCorrelation_def]
  apply le_antisymm
  · rw [cosetMaxCorrelation_le_iff]
    intro c hc
    rcases (mem_translatedSectionCoset_fullKernelCosetRep_iff hi K uPrev b c).mp hc with
      ⟨uFut, rfl⟩
    rw [sectionCorrelation_zero_self_eq_correlation]
    exact le_univMax (fun uFut' : Fin (l - (i + 1)) → ZMod 2 ↦
      correlation (assembleInput uPrev b uFut' ᵥ* K) s) uFut
  · apply (univMax_le_iff _ _).mpr
    intro uFut
    rw [← sectionCorrelation_zero_self_eq_correlation (assembleInput uPrev b uFut ᵥ* K) s]
    apply sectionCorrelation_le_cosetMaxCorrelation
    exact (mem_translatedSectionCoset_fullKernelCosetRep_iff hi K uPrev b _).mpr ⟨uFut, rfl⟩

/-- **Equation (6) (`\label{mFinalLLR}`)**: The single-kernel max-log LLR
$S_1^{(i)}(u_0^{i-1}, r_0^{l-1})$ is given by
$S_1^{(i)}(u_0^{i-1}, r_0^{l-1}) = \frac{T_{0,l}[0].q - T_{0,l}[1].q}{2}$,
where $T_{0,l}[0].q$ and $T_{0,l}[1].q$ are the composite branch table entries for the two cosets
($u_i = 0$ and $u_i = 1$) of $\overline{\mathcal{C}}(u_0^{i-1})$ on $[0, l)$. -/
theorem kernelMaxLogLLR_eq_half_extendedCBT_sub
    {l i : ℕ} (hi : i < l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2))
    (W₀ : Fin l → ZMod 2 → ℝ)
    (hW₀ : ∀ j b, 0 < W₀ j b)
    (uPrev : Fin i → ZMod 2) :
    let s := fun j ↦ channelLLR (W₀ j)
    kernelMaxLogLLR K W₀ uPrev =
      (extendedCBTEntryQ hi.le le_rfl K uPrev (fullKernelCosetRep hi K 0) s -
        extendedCBTEntryQ hi.le le_rfl K uPrev (fullKernelCosetRep hi K 1) s) / 2 := by
  intro s
  rw [kernelMaxLogLLR_eq_half_max_correlation_sub K W₀ hW₀ uPrev,
    extendedCBTEntryQ_fullKernelCosetRep_eq_maxKernelCorrelation hi K uPrev s 0,
    extendedCBTEntryQ_fullKernelCosetRep_eq_maxKernelCorrelation hi K uPrev s 1]
  ring

/-! ### Section III-B.1: Monotonicity, Lemma 1 (Reusing the CBTs), and Subvector Reduction -/

/-- Section punctured codes of $\overline{\mathcal{C}}^{(i)}$ are monotone decreasing in $i$:
$p_{x,y}(\overline{\mathcal{C}}^{(i+1)}) \le p_{x,y}(\overline{\mathcal{C}}^{(i)})$ for all
$i + 1 \le l$ and $0 \le x, y \le l$. -/
theorem puncturedSectionCode_extendedKernelCode_succ_le {l i x y : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (hi : i + 1 ≤ l) (hy : y ≤ l) :
    puncturedSectionCode (extendedKernelCode K (i + 1) hi) x y (by omega) ≤
      puncturedSectionCode (extendedKernelCode K i (by omega)) x y (by omega) := by
  rw [puncturedSectionCode_extendedKernelCode_eq K hi hy,
    puncturedSectionCode_extendedKernelCode_eq K (by omega) hy]
  exact puncturedSectionCode_mono (kernelSubcode_succ_le K hi) x y hy

/-- Section shortened codes of $\overline{\mathcal{C}}^{(i)}$ are monotone decreasing in $i$:
$s_{x,y}(\overline{\mathcal{C}}^{(i+1)}) \le s_{x,y}(\overline{\mathcal{C}}^{(i)})$ for all
$i + 1 \le l$ and $0 \le x, y \le l$. -/
theorem shortenedSectionCode_extendedKernelCode_succ_le {l i x y : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (hi : i + 1 ≤ l) (hy : y ≤ l) :
    shortenedSectionCode (extendedKernelCode K (i + 1) hi) x y (by omega) ≤
      shortenedSectionCode (extendedKernelCode K i (by omega)) x y (by omega) := by
  by_cases hlt : i + 1 < l
  · rw [shortenedSectionCode_extendedKernelCode_eq K hlt hy,
      shortenedSectionCode_extendedKernelCode_eq K (by omega) hy]
    exact shortenedSectionCode_mono (kernelSubcode_succ_le K hlt) x y hy
  · have heq : l - (i + 1) = 0 := by omega
    intro w hw
    rcases (mem_shortenedSectionCode_iff).mp hw with ⟨c, hc, _, hcw⟩
    rcases mem_extendedKernelCode_iff.mp hc with ⟨a, rfl⟩
    have ha : a = 0 := by
      ext r
      exact absurd r.isLt (by omega)
    have hw0 : w = 0 := by
      ext j
      rw [← hcw j, ha, Matrix.zero_vecMul]
      rfl
    rw [hw0]
    exact Submodule.zero_mem _

/-- The restriction $\kappa = (K_{i,x}, \dots, K_{i,y-1}) \in \mathbb{F}_2^{y-x}$ of row $i$ of
kernel $K$ to section $[x, y)$. -/
def kernelRowSection {l i x y : ℕ} (hi : i < l) (hy : y ≤ l)
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (j : Fin (y - x)) : ZMod 2 :=
  K ⟨i, hi⟩ ⟨x + j.val, by omega⟩

/-- The section restriction $\kappa = (K_{i,x}, \dots, K_{i,y-1})$ always belongs to
$p_{x,y}(\overline{\mathcal{C}}^{(i)})$. -/
theorem kernelRowSection_mem_puncturedSectionCode {l i x y : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (hi : i < l) (hy : y ≤ l) :
    kernelRowSection hi hy K ∈
      puncturedSectionCode (extendedKernelCode K i hi.le) x y (by omega) := by
  rw [puncturedSectionCode_extendedKernelCode_eq K hi.le hy, mem_puncturedSectionCode_iff]
  refine ⟨Pi.single ⟨0, by omega⟩ 1 ᵥ* kernelLastRows K i hi.le,
    mem_kernelSubcode_iff.mpr ⟨Pi.single ⟨0, by omega⟩ 1, rfl⟩, fun j ↦ ?_⟩
  simp only [Matrix.vecMul, dotProduct]
  rw [Fintype.sum_eq_single (⟨0, by omega⟩ : Fin (l - i))]
  · simp [kernelLastRows, kernelRowSection]
  · intro r hr
    simp [Pi.single_eq_of_ne hr]

/-- **Key step of Lemma 1**: If $p_{x,y}(\overline{\mathcal{C}}^{(i+1)}) =
p_{x,y}(\overline{\mathcal{C}}^{(i)})$, then $\kappa = (K_{i,x}, \dots, K_{i,y-1}) \in
p_{x,y}(\overline{\mathcal{C}}^{(i+1)})$. -/
theorem kernelRowSection_mem_of_punctured_eq {l i x y : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (hi : i + 1 ≤ l) (hy : y ≤ l)
    (hp : puncturedSectionCode (extendedKernelCode K (i + 1) hi) x y (by omega) =
      puncturedSectionCode (extendedKernelCode K i (by omega)) x y (by omega)) :
    kernelRowSection (by omega : i < l) hy K ∈
      puncturedSectionCode (extendedKernelCode K (i + 1) hi) x y (by omega) := by
  rw [hp]
  exact kernelRowSection_mem_puncturedSectionCode K (by omega) hy

/-- Extending a prior decision vector $u_0^{i-1} : \mathrm{Fin}\ i \to \mathbb{F}_2$ by a decision
$u_i \in \mathbb{F}_2$ at index $i$ to obtain $u_0^i : \mathrm{Fin}\ (i + 1) \to \mathbb{F}_2$. -/
def snocDecision {i : ℕ} (uPrev : Fin i → ZMod 2) (ui : ZMod 2) : Fin (i + 1) → ZMod 2 :=
  Fin.snoc uPrev ui

/-- Restricted to a section $[x, y)$, the prior-decision word for $u_0^i = u_0^{i-1} \bullet u_i$
equals the prior-decision word for $u_0^{i-1}$ plus $u_i \kappa$. -/
theorem sectionRestrictLinear_priorDecisionWord_snoc {l i x y : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (hi : i + 1 ≤ l) (hy : y ≤ l)
    (uPrev : Fin i → ZMod 2) (ui : ZMod 2) :
    sectionRestrictLinear (x := x) hy (priorDecisionWord hi K (snocDecision uPrev ui)) =
      sectionRestrictLinear (x := x) hy (priorDecisionWord (by omega) K uPrev) +
        ui • kernelRowSection (x := x) (by omega : i < l) hy K := by
  ext j
  simp only [sectionRestrictLinear_apply, priorDecisionWord, Matrix.vecMul, dotProduct,
    Fin.sum_univ_castSucc, snocDecision, Fin.snoc_castSucc, Fin.snoc_last,
    kernelTopRows_apply, Fin.val_castSucc, Fin.val_last, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, kernelRowSection]

/-- **Lemma 1 (Translated Coset & CBT Identity)**:
If $s_{x,y}(\overline{\mathcal{C}}^{(i+1)}) = s_{x,y}(\overline{\mathcal{C}}^{(i)})$, then for any
$u_i \in \mathbb{F}_2$ and any coset representative $c$, the translated coset of $c$ at phase
$i + 1$ for $u_0^i = u_0^{i-1} \bullet u_i$ is identical to the translated coset of
$c + u_i \kappa$ at phase $i$ for $u_0^{i-1}$, and their CBT correlation entries are identical:
$T_{x,y}'[c].q = T_{x,y}[c + u_i \kappa].q$. -/
theorem extendedCBTEntryQ_succ_eq_of_sectionCodes_eq {l i x y : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (hi : i + 1 ≤ l) (hy : y ≤ l)
    (hs : shortenedSectionCode (extendedKernelCode K (i + 1) hi) x y (by omega) =
      shortenedSectionCode (extendedKernelCode K i (by omega)) x y (by omega))
    (uPrev : Fin i → ZMod 2) (ui : ZMod 2)
    (c : Fin (y - x) → ZMod 2) (s : Fin l → ℝ) :
    extendedCBTEntryQ hi hy K (snocDecision uPrev ui) c s =
      extendedCBTEntryQ (by omega) hy K uPrev
        (c + ui • kernelRowSection (by omega : i < l) hy K) s := by
  rw [extendedCBTEntryQ_def, extendedCBTEntryQ_def]
  apply cosetMaxCorrelation_congr_set
  ext w
  rw [mem_translatedSectionCoset_iff, mem_translatedSectionCoset_iff,
    mem_sectionCosetOfRep_iff, mem_sectionCosetOfRep_iff, hs,
    sectionRestrictLinear_priorDecisionWord_snoc K hi hy uPrev ui]
  have hsub :
      w - (sectionRestrictLinear hy (priorDecisionWord (by omega) K uPrev) +
          ui • kernelRowSection (by omega : i < l) hy K) - c =
        w - sectionRestrictLinear hy (priorDecisionWord (by omega) K uPrev) -
          (c + ui • kernelRowSection (by omega : i < l) hy K) := by
    abel
  rw [hsub]

/-- **Lemma 1 (Equality of the Full Family of Section Cosets and CBT Values)**:
If $p_{x,y}(\overline{\mathcal{C}}^{(i+1)}) = p_{x,y}(\overline{\mathcal{C}}^{(i)})$ and
$s_{x,y}(\overline{\mathcal{C}}^{(i+1)}) = s_{x,y}(\overline{\mathcal{C}}^{(i)})$, then for any
$u_i \in \mathbb{F}_2$, the set of translated section cosets (and hence the set of CBT entries)
constructed for $\overline{\mathcal{C}}(u_0^i)$ at phase $i + 1$ is identical to the set of
translated section cosets constructed for $\overline{\mathcal{C}}(u_0^{i-1})$ at phase $i$. -/
theorem translatedSectionCoset_family_eq_of_sectionCodes_eq {l i x y : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (hi : i + 1 ≤ l) (hy : y ≤ l)
    (hp : puncturedSectionCode (extendedKernelCode K (i + 1) hi) x y (by omega) =
      puncturedSectionCode (extendedKernelCode K i (by omega)) x y (by omega))
    (hs : shortenedSectionCode (extendedKernelCode K (i + 1) hi) x y (by omega) =
      shortenedSectionCode (extendedKernelCode K i (by omega)) x y (by omega))
    (uPrev : Fin i → ZMod 2) (ui : ZMod 2) :
    {D : Finset (Fin (y - x) → ZMod 2) |
      ∃ c ∈ puncturedSectionCode (extendedKernelCode K (i + 1) hi) x y (by omega),
        D = translatedSectionCoset hi hy K (snocDecision uPrev ui)
          (sectionCosetOfRep (extendedKernelCode K (i + 1) hi) (by omega) c)} =
    {D : Finset (Fin (y - x) → ZMod 2) |
      ∃ c ∈ puncturedSectionCode (extendedKernelCode K i (by omega)) x y (by omega),
        D = translatedSectionCoset (by omega) hy K uPrev
          (sectionCosetOfRep (extendedKernelCode K i (by omega)) (by omega) c)} := by
  have hκ : ui • kernelRowSection (by omega : i < l) hy K ∈
      puncturedSectionCode (extendedKernelCode K i (by omega)) x y (by omega) :=
    Submodule.smul_mem _ ui (kernelRowSection_mem_puncturedSectionCode K (by omega) hy)
  have hcoset_eq : ∀ c : Fin (y - x) → ZMod 2,
      translatedSectionCoset hi hy K (snocDecision uPrev ui)
        (sectionCosetOfRep (extendedKernelCode K (i + 1) hi) (by omega) c) =
      translatedSectionCoset (by omega) hy K uPrev
        (sectionCosetOfRep (extendedKernelCode K i (by omega)) (by omega)
          (c + ui • kernelRowSection (by omega : i < l) hy K)) := by
    intro c
    ext w
    rw [mem_translatedSectionCoset_iff, mem_translatedSectionCoset_iff,
      mem_sectionCosetOfRep_iff, mem_sectionCosetOfRep_iff, hs,
      sectionRestrictLinear_priorDecisionWord_snoc K hi hy uPrev ui]
    have hsub :
        w - (sectionRestrictLinear hy (priorDecisionWord (by omega) K uPrev) +
            ui • kernelRowSection (by omega : i < l) hy K) - c =
          w - sectionRestrictLinear hy (priorDecisionWord (by omega) K uPrev) -
            (c + ui • kernelRowSection (by omega : i < l) hy K) := by
      abel
    rw [hsub]
  ext D
  simp only [Set.mem_ofPred_eq, hp]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c + ui • kernelRowSection (by omega : i < l) hy K,
      Submodule.add_mem _ hc hκ, hcoset_eq c⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c - ui • kernelRowSection (by omega : i < l) hy K,
      Submodule.sub_mem _ hc hκ, ?_⟩
    rw [hcoset_eq, sub_add_cancel]

/-- **Section III-B.1 Dimension Criterion for Subvector CBT Reduction (lines 257–258)**:
Under Condition (7) ($s_{x,z}$ and $s_{z,y}$ unchanged from phase $i$ to $i + 1$), if
$k_{i+1,x,y}'' = k_{i,x,y}''$ in `SplitSectionBasis` decompositions at phases $i$ and $i + 1$,
then $s_{x,y}(\overline{\mathcal{C}}^{(i+1)}) = s_{x,y}(\overline{\mathcal{C}}^{(i)})$. -/
theorem shortenedSectionCode_extendedKernelCode_eq_of_k''_eq
    {l i x z y kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀' kSL₁ kSR₁ kCL₁ kCR₁ k₁'' k₁' : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (hi : i + 1 ≤ l)
    (hxz : x ≤ z) (hzy : z ≤ y) (hy : y ≤ l)
    (B₀ : SplitSectionBasis (extendedKernelCode K i (by omega)) hxz hzy (by omega)
      kSL₀ kSR₀ kCL₀ kCR₀ k₀'' k₀')
    (B₁ : SplitSectionBasis (extendedKernelCode K (i + 1) hi) hxz hzy (by omega)
      kSL₁ kSR₁ kCL₁ kCR₁ k₁'' k₁')
    (hL : shortenedSectionCode (extendedKernelCode K (i + 1) hi) x z (by omega) =
      shortenedSectionCode (extendedKernelCode K i (by omega)) x z (by omega))
    (hR : shortenedSectionCode (extendedKernelCode K (i + 1) hi) z y (by omega) =
      shortenedSectionCode (extendedKernelCode K i (by omega)) z y (by omega))
    (hk'' : k₁'' = k₀'') :
    shortenedSectionCode (extendedKernelCode K (i + 1) hi) x y (by omega) =
      shortenedSectionCode (extendedKernelCode K i (by omega)) x y (by omega) := by
  apply Submodule.eq_of_le_of_finrank_eq
    (shortenedSectionCode_extendedKernelCode_succ_le K hi hy)
  have hdimL : kSL₁ = kSL₀ := by
    rw [B₁.BL.dim_shortened, B₀.BL.dim_shortened, hL]
  have hdimR : kSR₁ = kSR₀ := by
    rw [B₁.BR.dim_shortened, B₀.BR.dim_shortened, hR]
  rw [← B₁.dim_shortened_split, ← B₀.dim_shortened_split, hdimL, hdimR, hk'']

/-- **Section III-B.1 Quotient Inclusion ($\mathcal{F}_{x,y}(\overline{\mathcal{C}}^{(i+1)})
\hookrightarrow \mathcal{F}_{x,y}(\overline{\mathcal{C}}^{(i)})$)**:
When $s_{x,y}(\overline{\mathcal{C}}^{(i+1)}) = s_{x,y}(\overline{\mathcal{C}}^{(i)})$, the
natural map from the phase-$(i+1)$ section quotient to the phase-$i$ section quotient is
injective, embedding the phase-$(i+1)$ CBT as a subvector of the phase-$i$ CBT. -/
theorem sectionQuotient_injective_of_shortened_eq {l i x y : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (hi : i + 1 ≤ l) (hy : y ≤ l)
    (hs : shortenedSectionCode (extendedKernelCode K (i + 1) hi) x y (by omega) =
      shortenedSectionCode (extendedKernelCode K i (by omega)) x y (by omega)) :
    ∃ f : SectionQuotient (extendedKernelCode K (i + 1) hi) x y (by omega) →ₗ[ZMod 2]
        SectionQuotient (extendedKernelCode K i (by omega)) x y (by omega),
      Function.Injective f ∧
      ∀ (w : puncturedSectionCode (extendedKernelCode K (i + 1) hi) x y (by omega)),
        f (Submodule.Quotient.mk w) =
          Submodule.Quotient.mk
            ⟨w.val, puncturedSectionCode_extendedKernelCode_succ_le K hi hy w.property⟩ := by
  let incl : puncturedSectionCode (extendedKernelCode K (i + 1) hi) x y (by omega) →ₗ[ZMod 2]
      puncturedSectionCode (extendedKernelCode K i (by omega)) x y (by omega) :=
    Submodule.inclusion (puncturedSectionCode_extendedKernelCode_succ_le K hi hy)
  let qmap : puncturedSectionCode (extendedKernelCode K (i + 1) hi) x y (by omega) →ₗ[ZMod 2]
      SectionQuotient (extendedKernelCode K i (by omega)) x y (by omega) :=
    (Submodule.mkQ _).comp incl
  have hker : Submodule.comap (Submodule.subtype _)
      (shortenedSectionCode (extendedKernelCode K (i + 1) hi) x y (by omega)) ≤
      LinearMap.ker qmap := by
    intro w hw
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    simpa [incl, hs] using hw
  let f := Submodule.liftQ _ qmap hker
  refine ⟨f, ?_, fun w ↦ rfl⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  refine Quotient.inductionOn' q (fun w hw ↦ ?_) hq
  change qmap w = 0 at hw
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hw
  change Submodule.Quotient.mk w = 0
  rw [Submodule.Quotient.mk_eq_zero]
  simpa [incl, hs] using hw

/-- **Section III-B.1 Subvector CBT Reduction**: When the shortened section code is unchanged
($s_{x,y}(\overline{\mathcal{C}}^{(i+1)}) = s_{x,y}(\overline{\mathcal{C}}^{(i)})$), for
$u_0^i = 0$ every coset representative $c \in p_{x,y}(\overline{\mathcal{C}}^{(i+1)})$ is already
in $p_{x,y}(\overline{\mathcal{C}}^{(i)})$ with identical CBT entry, so the phase-$(i+1)$ CBT is
a subvector of the phase-$i$ CBT. -/
theorem subtable_extendedCBTEntryQ_of_shortened_eq {l i x y : ℕ}
    (K : Matrix (Fin l) (Fin l) (ZMod 2)) (hi : i + 1 ≤ l) (hy : y ≤ l)
    (hs : shortenedSectionCode (extendedKernelCode K (i + 1) hi) x y (by omega) =
      shortenedSectionCode (extendedKernelCode K i (by omega)) x y (by omega))
    (c : Fin (y - x) → ZMod 2)
    (hc : c ∈ puncturedSectionCode (extendedKernelCode K (i + 1) hi) x y (by omega))
    (s : Fin l → ℝ) :
    c ∈ puncturedSectionCode (extendedKernelCode K i (by omega)) x y (by omega) ∧
      extendedCBTEntryQ hi hy K (0 : Fin (i + 1) → ZMod 2) c s =
        extendedCBTEntryQ (by omega) hy K (0 : Fin i → ZMod 2) c s := by
  refine ⟨puncturedSectionCode_extendedKernelCode_succ_le K hi hy hc, ?_⟩
  have hsnoc0 : snocDecision (0 : Fin i → ZMod 2) 0 = (0 : Fin (i + 1) → ZMod 2) := by
    ext j
    refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp [snocDecision]
  rw [← hsnoc0, extendedCBTEntryQ_succ_eq_of_sectionCodes_eq K hi hy hs 0 0 c s]
  simp

end Papers.arxiv_2101_08081

end
