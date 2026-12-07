module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Yumi Yamada, "The
   distribution of roots of Ehrhart polynomials for the dual of root polytopes of type C",
   arXiv:2105.11677, https://arxiv.org/abs/2105.11677, DOI:
   https://doi.org/10.1007/s00373-023-02679-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11677.DualTypeCEhrhartBijection
public import Papers.arxiv_2105_11677.PowerSumRoots
public import PaperLib.Combinatorics.LatticePolytope.IntegralEquiv

/-!
# Main Theorems: Ehrhart Polynomial, Canonical-Line Property, and Interlacing for $C_d^*$

This module proves the two main theorems of Akihiro Higashitani and Yumi Yamada, *The
distribution of roots of Ehrhart polynomials for the dual of root polytopes of type C*
(`arXiv:2105.11677v3`), verified under standard Lean axioms in
`namespace Papers.arxiv_2105_11677`:

1. **Theorem 1**: For every dimension $d \ge 1$ and every dilation $k \in
   \mathbb{N}$, the dual polytope $C_d^*$ of the type $C$ root polytope $C_d$ satisfies
   $|k C_d^* \cap \mathbb{Z}^d| = (k + 1)^d + k^d$, with canonical Ehrhart polynomial
   $E_{C_d^*}(X) = (X + 1)^d + X^d$.
2. **Theorem 2**: For every $d \ge 1$, all complex roots of $E_{C_d^*}$ have
   real part equal to $-1 / 2$ (so $C_d^*$ is a canonical-line polytope), and the sequence
   $\{E_{C_d^*}\}_{d \ge 1}$ satisfies the interlacing property along the canonical line
   $\mathrm{Re}(z) = -1 / 2$.

## Main declarations

- `ehrCount_typeCDualRootPolytope`, `isEhrhartPoly_typeCDualRootPolytope`,
  `isEhrhartPoly_typeCDualRootPolytope_iff`, `ehrhartPoly_typeCDualRootPolytope`,
  `natDegree_ehrhartPoly_typeCDualRootPolytope`: Ehrhart lattice-point count
  $|k C_d^* \cap \mathbb{Z}^d| = (k + 1)^d + k^d$, canonical Ehrhart polynomial
  `ehrhartPoly` identification $E_{C_d^*}(X) = (X + 1)^d + X^d$, and degree $\deg E_{C_d^*} = d$
  for $d \ge 1$.
- `re_eq_neg_half_of_isRoot_isEhrhartPoly_typeCDualRootPolytope`,
  `re_eq_neg_half_of_isRoot_ehrhartPoly_typeCDualRootPolytope`,
  `isCLPolytope_typeCDualRootPolytope`, `isCLPolytope_typeADualRootPolytope`: every complex root of
  any Ehrhart polynomial (and in particular `ehrhartPoly`) of $C_d^*$ lies on
  $\mathrm{Re}(z) = -1 / 2$, establishing that $C_d^*$ is a CL-polytope for $d \ge 1$ (and
  likewise $A_d^*$ for all $d$).
- `isLineInterlacedBy_of_isEhrhartPoly_typeCDualRootPolytope`,
  `isLineInterlacedBy_ehrhartPoly_typeCDualRootPolytope`,
  `isLineInterlacedBy_of_isEhrhartPoly_typeCDualRootPolytope_of_complexLine_eq`,
  `isLineInterlacedBy_ehrhartPoly_typeCDualRootPolytope_of_complexLine_eq`,
  `isLineInterlacingSeq_of_isEhrhartPoly_typeCDualRootPolytope`,
  `isLineInterlacingSeq_ehrhartPoly_typeCDualRootPolytope`,
  `isLineInterlacingSeq_of_isEhrhartPoly_typeCDualRootPolytope_of_complexLine_eq`,
  `isLineInterlacingSeq_ehrhartPoly_typeCDualRootPolytope_of_complexLine_eq`: complex-line
  interlacing of $E_{C_{d + 1}^*}$ by $E_{C_d^*}$ for all $d \ge 1$ along any parameterization of
  $\mathrm{Re}(z) = -1 / 2$.

## Source correspondence

`main.tex`:
- Section 1 (`lines 120–123`): `isCLPolytope_typeADualRootPolytope`.
- Section 1, Theorem 1 (`\label{thm1}`, `lines 141–144`) and Section 2.1 (`lines 207–220`):
  `ehrCount_typeCDualRootPolytope`, `isEhrhartPoly_typeCDualRootPolytope`,
  `isEhrhartPoly_typeCDualRootPolytope_iff`, `ehrhartPoly_typeCDualRootPolytope`,
  `natDegree_ehrhartPoly_typeCDualRootPolytope`.
- Section 1, Theorem 2 (`\label{thm2}`, `lines 146–149`) and Section 3 (`\label{sec:proof2}`,
  `lines 597–630`): `re_eq_neg_half_of_isRoot_isEhrhartPoly_typeCDualRootPolytope`,
  `re_eq_neg_half_of_isRoot_ehrhartPoly_typeCDualRootPolytope`,
  `isCLPolytope_typeCDualRootPolytope`,
  `isLineInterlacedBy_of_isEhrhartPoly_typeCDualRootPolytope`,
  `isLineInterlacedBy_ehrhartPoly_typeCDualRootPolytope`,
  `isLineInterlacedBy_of_isEhrhartPoly_typeCDualRootPolytope_of_complexLine_eq`,
  `isLineInterlacedBy_ehrhartPoly_typeCDualRootPolytope_of_complexLine_eq`,
  `isLineInterlacingSeq_of_isEhrhartPoly_typeCDualRootPolytope`,
  `isLineInterlacingSeq_ehrhartPoly_typeCDualRootPolytope`,
  `isLineInterlacingSeq_of_isEhrhartPoly_typeCDualRootPolytope_of_complexLine_eq`,
  `isLineInterlacingSeq_ehrhartPoly_typeCDualRootPolytope_of_complexLine_eq`.

## Formalization Notes

None in this module; see `TypeCRootPolytope.lean` (`line 338`) and
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2105_11677

open LatticePolytope Polynomial
open PaperLib.LatticePolytope

/-! ### Theorem 1: Ehrhart polynomial of the dual type C root polytope $C_d^*$ -/

section TheoremOne

private lemma sum_Icc_sub_pow {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    1 + ∑ j ∈ Finset.Icc 1 k, ((j + 1) ^ d - (j - 1) ^ d) = (k + 1) ^ d + k ^ d := by
  induction k with
  | zero =>
    have hzero : (0 : ℕ) ^ d = 0 := Nat.zero_pow (by omega)
    simp [hzero]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    have hle : m ^ d ≤ (m + 2) ^ d := Nat.pow_le_pow_left (by omega) d
    have h12 : m + 1 + 1 = m + 2 := by omega
    rw [hIcc, Finset.sum_insert hnotmem, Nat.add_sub_cancel, h12]
    omega

/-- For every dimension $d \ge 1$ and dilation $k \in \mathbb{N}$, the Ehrhart lattice-point count
of the dual type $C$ root polytope $C_d^*$ is $|k C_d^* \cap \mathbb{Z}^d| = (k + 1)^d + k^d$. -/
theorem ehrCount_typeCDualRootPolytope {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    ehrCount (WithLp.ofLp '' typeCDualRootPolytope d) k = (k + 1) ^ d + k ^ d := by
  rw [ehrCount_eq_one_add_sum_frontierEhrCount (isReflexivePolytope_typeCDualRootPolytope hd) k]
  have hsum : ∑ j ∈ Finset.Icc 1 k, frontierEhrCount (typeCDualRootPolytope d) j =
      ∑ j ∈ Finset.Icc 1 k, ((j + 1) ^ d - (j - 1) ^ d) :=
    Finset.sum_congr rfl fun j hj ↦
      frontierEhrCount_typeCDualRootPolytope hd (Finset.mem_Icc.mp hj).1
  rw [hsum, sum_Icc_sub_pow hd k]

/-- For every $d \ge 1$, the polynomial $(X + 1)^d + X^d$ (`shiftedPowerSumPoly d`) satisfies
`IsEhrhartPoly` for the dual type $C$ root polytope $C_d^*$. -/
theorem isEhrhartPoly_typeCDualRootPolytope {d : ℕ} (hd : 1 ≤ d) :
    IsEhrhartPoly (WithLp.ofLp '' typeCDualRootPolytope d) (shiftedPowerSumPoly d) := by
  have hdim : affineDim (WithLp.ofLp '' typeCDualRootPolytope d) = d :=
    affineDim_image_ofLp_of_nonempty_interior
      ⟨0, (isReflexivePolytope_typeCDualRootPolytope hd).zero_mem_interior⟩
  refine ⟨by rw [hdim, natDegree_shiftedPowerSumPoly], fun k ↦ ?_⟩
  rw [ehrCount_typeCDualRootPolytope hd k, eval_shiftedPowerSumPoly]
  push_cast
  rfl

/-- Characterization of the Ehrhart polynomial of $C_d^*$ for $d \ge 1$: a polynomial $p \in
\mathbb{R}[X]$ satisfies `LatticePolytope.IsEhrhartPoly` for $C_d^*$ if and only if
$p = (X + 1)^d + X^d$. -/
theorem isEhrhartPoly_typeCDualRootPolytope_iff {d : ℕ} (hd : 1 ≤ d) {p : ℝ[X]} :
    IsEhrhartPoly (WithLp.ofLp '' typeCDualRootPolytope d) p ↔
      p = shiftedPowerSumPoly d :=
  ⟨fun hp ↦ hp.unique (isEhrhartPoly_typeCDualRootPolytope hd),
    fun h ↦ h ▸ isEhrhartPoly_typeCDualRootPolytope hd⟩

/-- For every $d \ge 1$, the canonical Ehrhart polynomial `LatticePolytope.ehrhartPoly` of
$C_d^*$ equals $(X + 1)^d + X^d$ (`shiftedPowerSumPoly d`). -/
theorem ehrhartPoly_typeCDualRootPolytope {d : ℕ} (hd : 1 ≤ d) :
    ehrhartPoly (WithLp.ofLp '' typeCDualRootPolytope d) = shiftedPowerSumPoly d :=
  (ehrhartPoly_unique (isEhrhartPoly_typeCDualRootPolytope hd).hasEhrhartRationalSeries
    fun q ↦ ((isEhrhartPoly_typeCDualRootPolytope hd).2 q).symm).symm

/-- For every $d \ge 1$, the canonical Ehrhart polynomial of $C_d^*$ has natural degree $d$. -/
theorem natDegree_ehrhartPoly_typeCDualRootPolytope {d : ℕ} (hd : 1 ≤ d) :
    (ehrhartPoly (WithLp.ofLp '' typeCDualRootPolytope d)).natDegree = d := by
  rw [ehrhartPoly_typeCDualRootPolytope hd, natDegree_shiftedPowerSumPoly]

end TheoremOne

/-! ### Theorem 2: CL-polytope property and interlacing for $\{E_{C_d^*}\}_{d \ge 1}$ -/

section TheoremTwo

private lemma isEhrhartPoly_ehrhartPoly_typeCDualRootPolytope {d : ℕ} (hd : 1 ≤ d) :
    IsEhrhartPoly (WithLp.ofLp '' typeCDualRootPolytope d)
      (ehrhartPoly (WithLp.ofLp '' typeCDualRootPolytope d)) :=
  (ehrhartPoly_typeCDualRootPolytope hd).symm ▸ isEhrhartPoly_typeCDualRootPolytope hd

/-- Every complex root of any Ehrhart polynomial $p$ of $C_d^*$ ($d \ge 1$) has real part
$-1 / 2$. -/
theorem re_eq_neg_half_of_isRoot_isEhrhartPoly_typeCDualRootPolytope {d : ℕ} (hd : 1 ≤ d)
    {p : ℝ[X]} (hp : IsEhrhartPoly (WithLp.ofLp '' typeCDualRootPolytope d) p) {z : ℂ}
    (hz : (p.map Complex.ofRealHom).IsRoot z) :
    z.re = -1 / 2 := by
  rw [hp.unique (isEhrhartPoly_typeCDualRootPolytope hd)] at hz
  exact re_eq_neg_half_of_isRoot_shiftedPowerSumPoly hz

/-- Every complex root of the canonical Ehrhart polynomial `LatticePolytope.ehrhartPoly` of
$C_d^*$ ($d \ge 1$) has real part $-1 / 2$. -/
theorem re_eq_neg_half_of_isRoot_ehrhartPoly_typeCDualRootPolytope {d : ℕ} (hd : 1 ≤ d)
    {z : ℂ}
    (hz : ((ehrhartPoly (WithLp.ofLp '' typeCDualRootPolytope d)).map
      Complex.ofRealHom).IsRoot z) :
    z.re = -1 / 2 :=
  re_eq_neg_half_of_isRoot_isEhrhartPoly_typeCDualRootPolytope hd
    (isEhrhartPoly_ehrhartPoly_typeCDualRootPolytope hd) hz

/-- For every $d \ge 1$, the dual type $C$ root polytope $C_d^*$ is a canonical-line polytope
(`IsCLPolytope`). -/
theorem isCLPolytope_typeCDualRootPolytope {d : ℕ} (hd : 1 ≤ d) :
    IsCLPolytope (typeCDualRootPolytope d) :=
  ⟨isReflexivePolytope_typeCDualRootPolytope hd, shiftedPowerSumPoly d,
    isEhrhartPoly_typeCDualRootPolytope hd,
    fun _ hz ↦ mem_canonicalLine_iff.mpr (re_eq_neg_half_of_isRoot_shiftedPowerSumPoly hz)⟩

/-- For every $d \in \mathbb{N}$, the dual type $A$ root polytope $A_d^*$ is a canonical-line
polytope (`IsCLPolytope`). -/
theorem isCLPolytope_typeADualRootPolytope (d : ℕ) :
    IsCLPolytope (typeADualRootPolytope d) :=
  ⟨isReflexivePolytope_typeADualRootPolytope d, shiftedPowerDiffPoly d,
    isEhrhartPoly_typeADualRootPolytope d,
    fun _ hz ↦ mem_canonicalLine_iff.mpr (re_eq_neg_half_of_isRoot_shiftedPowerDiffPoly d hz)⟩

/-- For every $d \ge 1$ and any Ehrhart polynomials $p_1$ of $C_{d + 1}^*$ and $p_0$ of $C_d^*$,
$p_1$ is interlaced along the canonical line $\mathrm{Re}(z) = -1 / 2$ by $p_0$. -/
theorem isLineInterlacedBy_of_isEhrhartPoly_typeCDualRootPolytope {d : ℕ} (hd : 1 ≤ d)
    {p₁ p₀ : ℝ[X]}
    (hp₁ : IsEhrhartPoly (WithLp.ofLp '' typeCDualRootPolytope (d + 1)) p₁)
    (hp₀ : IsEhrhartPoly (WithLp.ofLp '' typeCDualRootPolytope d) p₀) :
    Polynomial.IsLineInterlacedBy (-1 / 2) Complex.I
      (p₁.map Complex.ofRealHom) (p₀.map Complex.ofRealHom) := by
  rw [hp₁.unique (isEhrhartPoly_typeCDualRootPolytope (by omega)),
    hp₀.unique (isEhrhartPoly_typeCDualRootPolytope hd)]
  exact isLineInterlacedBy_shiftedPowerSumPoly hd

/-- For every $d \ge 1$, the canonical Ehrhart polynomial of $C_{d + 1}^*$ is interlaced along
the canonical line $\mathrm{Re}(z) = -1 / 2$ by the canonical Ehrhart polynomial of $C_d^*$. -/
theorem isLineInterlacedBy_ehrhartPoly_typeCDualRootPolytope {d : ℕ} (hd : 1 ≤ d) :
    Polynomial.IsLineInterlacedBy (-1 / 2) Complex.I
      ((ehrhartPoly (WithLp.ofLp '' typeCDualRootPolytope (d + 1))).map Complex.ofRealHom)
      ((ehrhartPoly (WithLp.ofLp '' typeCDualRootPolytope d)).map Complex.ofRealHom) :=
  isLineInterlacedBy_of_isEhrhartPoly_typeCDualRootPolytope hd
    (isEhrhartPoly_ehrhartPoly_typeCDualRootPolytope (by omega))
    (isEhrhartPoly_ehrhartPoly_typeCDualRootPolytope hd)

/-- For every $d \ge 1$ and any Ehrhart polynomials $p_1$ of $C_{d + 1}^*$ and $p_0$ of $C_d^*$,
$p_1$ is interlaced along every affine parameterization `complexLine β γ` (`γ ≠ 0`) of
$\mathrm{Re}(z) = -1 / 2$ by $p_0$. -/
theorem isLineInterlacedBy_of_isEhrhartPoly_typeCDualRootPolytope_of_complexLine_eq
    {β γ : ℂ} (hγ : γ ≠ 0) (hL : Polynomial.complexLine β γ = {z : ℂ | z.re = -1 / 2})
    {d : ℕ} (hd : 1 ≤ d) {p₁ p₀ : ℝ[X]}
    (hp₁ : IsEhrhartPoly (WithLp.ofLp '' typeCDualRootPolytope (d + 1)) p₁)
    (hp₀ : IsEhrhartPoly (WithLp.ofLp '' typeCDualRootPolytope d) p₀) :
    Polynomial.IsLineInterlacedBy β γ (p₁.map Complex.ofRealHom) (p₀.map Complex.ofRealHom) := by
  rw [hp₁.unique (isEhrhartPoly_typeCDualRootPolytope (by omega)),
    hp₀.unique (isEhrhartPoly_typeCDualRootPolytope hd)]
  exact (Polynomial.isLineInterlacingSeq_iff _ _ _ |>.mp
    (isLineInterlacingSeq_shiftedPowerSumPoly_of_complexLine_eq hγ hL)).2 d hd

/-- For every $d \ge 1$, the canonical Ehrhart polynomial of $C_{d + 1}^*$ is interlaced along
every affine parameterization `complexLine β γ` (`γ ≠ 0`) of $\mathrm{Re}(z) = -1 / 2$ by the
canonical Ehrhart polynomial of $C_d^*$. -/
theorem isLineInterlacedBy_ehrhartPoly_typeCDualRootPolytope_of_complexLine_eq
    {β γ : ℂ} (hγ : γ ≠ 0) (hL : Polynomial.complexLine β γ = {z : ℂ | z.re = -1 / 2})
    {d : ℕ} (hd : 1 ≤ d) :
    Polynomial.IsLineInterlacedBy β γ
      ((ehrhartPoly (WithLp.ofLp '' typeCDualRootPolytope (d + 1))).map Complex.ofRealHom)
      ((ehrhartPoly (WithLp.ofLp '' typeCDualRootPolytope d)).map Complex.ofRealHom) :=
  isLineInterlacedBy_of_isEhrhartPoly_typeCDualRootPolytope_of_complexLine_eq hγ hL hd
    (isEhrhartPoly_ehrhartPoly_typeCDualRootPolytope (by omega))
    (isEhrhartPoly_ehrhartPoly_typeCDualRootPolytope hd)

/-- Any sequence $\{E_d\}_{d \ge 1}$ of Ehrhart polynomials of $C_d^*$ satisfies the interlacing
property along the canonical line `complexLine (-1 / 2) Complex.I`. -/
theorem isLineInterlacingSeq_of_isEhrhartPoly_typeCDualRootPolytope
    {E : ℕ → ℝ[X]}
    (hE : ∀ d : ℕ, 1 ≤ d → IsEhrhartPoly (WithLp.ofLp '' typeCDualRootPolytope d) (E d)) :
    Polynomial.IsLineInterlacingSeq (-1 / 2) Complex.I
      (fun d ↦ (E d).map Complex.ofRealHom) := by
  rw [Polynomial.isLineInterlacingSeq_iff]
  refine ⟨fun d hd ↦ ?_,
    fun d hd ↦ isLineInterlacedBy_of_isEhrhartPoly_typeCDualRootPolytope hd
      (hE (d + 1) (by omega)) (hE d hd)⟩
  rw [(hE d hd).unique (isEhrhartPoly_typeCDualRootPolytope hd)]
  exact (Polynomial.isLineInterlacingSeq_iff _ _ _ |>.mp
    isLineInterlacingSeq_shiftedPowerSumPoly).1 d hd

/-- The sequence of canonical Ehrhart polynomials of $C_d^*$ satisfies the interlacing property
along the canonical line `complexLine (-1 / 2) Complex.I`. -/
theorem isLineInterlacingSeq_ehrhartPoly_typeCDualRootPolytope :
    Polynomial.IsLineInterlacingSeq (-1 / 2) Complex.I
      (fun d ↦ (ehrhartPoly (WithLp.ofLp '' typeCDualRootPolytope d)).map Complex.ofRealHom) :=
  isLineInterlacingSeq_of_isEhrhartPoly_typeCDualRootPolytope
    fun _ hd ↦ isEhrhartPoly_ehrhartPoly_typeCDualRootPolytope hd

/-- Any sequence $\{E_d\}_{d \ge 1}$ of Ehrhart polynomials of $C_d^*$ satisfies the interlacing
property along every affine parameterization `complexLine β γ` (`γ ≠ 0`) of the canonical line
$\{z \in \mathbb{C} \mid \mathrm{Re}(z) = -1 / 2\}$. -/
theorem isLineInterlacingSeq_of_isEhrhartPoly_typeCDualRootPolytope_of_complexLine_eq
    {β γ : ℂ} (hγ : γ ≠ 0) (hL : Polynomial.complexLine β γ = {z : ℂ | z.re = -1 / 2})
    {E : ℕ → ℝ[X]}
    (hE : ∀ d : ℕ, 1 ≤ d → IsEhrhartPoly (WithLp.ofLp '' typeCDualRootPolytope d) (E d)) :
    Polynomial.IsLineInterlacingSeq β γ
      (fun d ↦ (E d).map Complex.ofRealHom) := by
  have hseq :=
    Polynomial.isLineInterlacingSeq_iff _ _ _ |>.mp
      (isLineInterlacingSeq_shiftedPowerSumPoly_of_complexLine_eq hγ hL)
  rw [Polynomial.isLineInterlacingSeq_iff]
  refine ⟨fun d hd ↦ ?_, fun d hd ↦ ?_⟩
  · rw [(hE d hd).unique (isEhrhartPoly_typeCDualRootPolytope hd)]
    exact hseq.1 d hd
  · rw [(hE (d + 1) (by omega)).unique (isEhrhartPoly_typeCDualRootPolytope (by omega)),
      (hE d hd).unique (isEhrhartPoly_typeCDualRootPolytope hd)]
    exact hseq.2 d hd

/-- The sequence of canonical Ehrhart polynomials of $C_d^*$ satisfies the interlacing property
along every affine parameterization `complexLine β γ` (`γ ≠ 0`) of the canonical line
$\{z \in \mathbb{C} \mid \mathrm{Re}(z) = -1 / 2\}$. -/
theorem isLineInterlacingSeq_ehrhartPoly_typeCDualRootPolytope_of_complexLine_eq
    {β γ : ℂ} (hγ : γ ≠ 0) (hL : Polynomial.complexLine β γ = {z : ℂ | z.re = -1 / 2}) :
    Polynomial.IsLineInterlacingSeq β γ
      (fun d ↦ (ehrhartPoly (WithLp.ofLp '' typeCDualRootPolytope d)).map Complex.ofRealHom) :=
  isLineInterlacingSeq_of_isEhrhartPoly_typeCDualRootPolytope_of_complexLine_eq hγ hL
    fun _ hd ↦ isEhrhartPoly_ehrhartPoly_typeCDualRootPolytope hd

end TheoremTwo

end Papers.arxiv_2105_11677
