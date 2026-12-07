module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Darbon, Gabriel P. Langlois,
   "Efficient and robust high-dimensional sparse logistic regression via nonlinear primal-dual
   hybrid gradient algorithms", arXiv:2111.15426, https://arxiv.org/abs/2111.15426. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2111_15426.Problem
public import Papers.arxiv_2111_15426.SaddlePoint
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Optimization.FirstOrder.GroupSparse
import PaperLib.Statistics.HighDimensional.SoftThresholding
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Explicit Nonlinear PDHG Steps, Proximal Equivalence, and One-Step Variational Bounds

Formalizes the nonlinear Bregman primal–dual hybrid gradient (PDHG) proximal updates
(Eq. (6), Eq. (13)), the explicit closed-form updates
using the sigmoid and soft-thresholding operators (Eq. (10),
Eq. (14)), the rigorous derivation in Section 5, the
dual-variable and primal-variable step variational inequalities, and the basic three-point
saddle-gap one-step recurrence for both the elastic-net and Lasso schemes.

## Main declarations

- `Papers.arxiv_2111_15426.dualProxObj`, `Papers.arxiv_2111_15426.primalProxObj`:
  the Bregman dual maximization objective (Eq. (6) line 1) and quadratic
  primal minimization objective (Eq. (6) line 2).
- `Papers.arxiv_2111_15426.explicitDualNext`,
  `Papers.arxiv_2111_15426.explicitDualLogit_eq_aux`,
  `Papers.arxiv_2111_15426.explicitPrimalNext`:
  closed-form explicit updates (Eq. (10), Eq. (14)):
  logit-space extrapolation (and `(u, v)` recurrence) followed by componentwise sigmoid, and
  gradient step followed by componentwise soft thresholding.
- `Papers.arxiv_2111_15426.isMaxOn_dualProxObj_iff_eq_explicitDualNext`,
  `Papers.arxiv_2111_15426.isMaxOn_Ioo_dualProxObj_iff_eq_explicitDualNext`,
  `Papers.arxiv_2111_15426.isMinOn_primalProxObj_iff_eq_explicitPrimalNext`:
  unique optimality of the explicit sigmoid and soft-thresholding updates for the implicit
  proximal subproblems (over `[0, 1]^m`, `(0, 1)^m`, and `\mathbb{R}^n`).
- `Papers.arxiv_2111_15426.elasticNetSeq`, `Papers.arxiv_2111_15426.lassoStepParams`,
  `Papers.arxiv_2111_15426.lassoSeq`: explicit state sequences for the elastic-net and
  Lasso nonlinear PDHG algorithms.
- `Papers.arxiv_2111_15426.dualStep_variational`,
  `Papers.arxiv_2111_15426.primalStep_variational`,
  `Papers.arxiv_2111_15426.oneStep_saddle_gap_le`: exact variational inequalities and one-step
  Bregman–quadratic saddle-gap inequality for general positive step sizes.

## Source correspondence

- `2_methodology.tex`, Section 3:
  Eq. (6) (`dualProxObj`, `primalProxObj`,
  `isMaxOn_Ioo_dualProxObj_iff_eq_explicitDualNext`),
  Eq. (10) (`explicitDualNext`, `explicitDualLogit_eq_aux`,
  `explicitPrimalNext`, `elasticNetSeq`),
  Eq. (13) & Eq. (14) (`lassoStepParams`, `lassoSeq`).
- `5_Material-and-Methods.tex`, Section 5:
  derivation of Eq. (10) from Eq. (6)
  (`isMaxOn_dualProxObj_iff_eq_explicitDualNext`,
  `isMaxOn_Ioo_dualProxObj_iff_eq_explicitDualNext`,
  `isMinOn_primalProxObj_iff_eq_explicitPrimalNext`).

## Formalization Notes

This module isolates the general step-size variational bounds; the scaling corrections required
on the paper's specific parameter choices (`4/m` Pinsker factor and `1/m` primal coupling) are
formalized in `Papers/arxiv_2111_15426/Convergence.lean`. See `README.md#formalization-notes`.
-/

public section

open Filter Matrix Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2111_15426

section ExplicitAlgorithm

/-! ### 1. Dual Bregman proximal subproblem and explicit sigmoid update -/

/-- Dual maximization objective from line 1 of Eq. (6) /
Eq. (13) (evaluated on $s \in [0, 1]^m$ given $s^{(k)} \in (0, 1)^m$):
$s \mapsto -\psi(s) + \langle s, A\tilde{\theta}\rangle - \frac{1}{\sigma} D_H(s, s^{(k)})$. -/
@[expose] noncomputable def dualProxObj (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ) (sPrev : EuclideanSpace ℝ (Fin m)) (θBar : EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin m)) : ℝ :=
  -psiFunReal m s + @inner ℝ (EuclideanSpace ℝ (Fin m)) _ s (A.toEuclideanLin θBar) -
    σ⁻¹ * klBregmanDivReal m s sPrev

lemma dualProxObj_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ) (sPrev : EuclideanSpace ℝ (Fin m)) (θBar : EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin m)) :
    dualProxObj m n A σ sPrev θBar s =
      -psiFunReal m s + @inner ℝ (EuclideanSpace ℝ (Fin m)) _ s (A.toEuclideanLin θBar) -
        σ⁻¹ * klBregmanDivReal m s sPrev := rfl

/-- Explicit logit-space update Eq. (10) (lines 1–2):
$v^{(k+1)} = \frac{1}{1+\sigma}(\sigma A\tilde{\theta} + \nabla\psi(s^{(k)}))$ and
$s^{(k+1)}_i = \sigma_{\mathrm{sig}}(v^{(k+1)}_i)$. -/
@[expose] noncomputable def explicitDualLogit (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ) (sPrev : EuclideanSpace ℝ (Fin m)) (θBar : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  (1 + σ)⁻¹ • (σ • A.toEuclideanLin θBar + gradPsi m sPrev)

lemma explicitDualLogit_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ) (sPrev : EuclideanSpace ℝ (Fin m)) (θBar : EuclideanSpace ℝ (Fin n)) :
    explicitDualLogit m n A σ sPrev θBar =
      (1 + σ)⁻¹ • (σ • A.toEuclideanLin θBar + gradPsi m sPrev) := rfl

@[simp, grind =]
lemma explicitDualLogit_apply (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ) (sPrev : EuclideanSpace ℝ (Fin m)) (θBar : EuclideanSpace ℝ (Fin n))
    (i : Fin m) :
    explicitDualLogit m n A σ sPrev θBar i =
      (1 + σ)⁻¹ * (σ * A.toEuclideanLin θBar i + gradPsi m sPrev i) := rfl

/-- Auxiliary-variable form of `explicitDualLogit` (Eq. (10) line 1,
Eq. (14) line 1): with $u^{(k)} = A\theta^{(k)}$, $u^{(k-1)} = A\theta^{(k-1)}$, and
$v^{(k)} = \nabla\psi(s^{(k)})$,
$v^{(k+1)} = \frac{1}{1+\sigma}(\sigma u^{(k)} + \sigma\rho(u^{(k)} - u^{(k-1)}) + v^{(k)})$. -/
lemma explicitDualLogit_eq_aux {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ σ : ℝ) (sCurr : EuclideanSpace ℝ (Fin m))
    (θPrev θCurr : EuclideanSpace ℝ (Fin n)) :
    explicitDualLogit m n A σ sCurr (θCurr + ρ • (θCurr - θPrev)) =
      (1 + σ)⁻¹ • (σ • A.toEuclideanLin θCurr +
        (σ * ρ) • (A.toEuclideanLin θCurr - A.toEuclideanLin θPrev) +
        gradPsi m sCurr) := by
  rw [explicitDualLogit_def, map_add, map_smul, map_sub, smul_add, smul_smul]
  module

/-- Explicit dual iterate $s^{(k+1)}$ in $(0, 1)^m$:
$s^{(k+1)}_i = (1 + \exp(-v^{(k+1)}_i))^{-1}$. -/
@[expose] noncomputable def explicitDualNext (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ) (sPrev : EuclideanSpace ℝ (Fin m)) (θBar : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦
    Real.sigmoid (explicitDualLogit m n A σ sPrev θBar i))

lemma explicitDualNext_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ) (sPrev : EuclideanSpace ℝ (Fin m)) (θBar : EuclideanSpace ℝ (Fin n)) :
    explicitDualNext m n A σ sPrev θBar =
      WithLp.toLp 2 (fun i : Fin m ↦
        Real.sigmoid (explicitDualLogit m n A σ sPrev θBar i)) := rfl

@[simp, grind =]
lemma explicitDualNext_apply (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ) (sPrev : EuclideanSpace ℝ (Fin m)) (θBar : EuclideanSpace ℝ (Fin n))
    (i : Fin m) :
    explicitDualNext m n A σ sPrev θBar i =
      Real.sigmoid (explicitDualLogit m n A σ sPrev θBar i) := rfl

/-- Every coordinate of `explicitDualNext` lies strictly in $(0, 1)$. -/
lemma explicitDualNext_mem_Ioo (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ) (sPrev : EuclideanSpace ℝ (Fin m)) (θBar : EuclideanSpace ℝ (Fin n)) :
    ∀ i : Fin m, explicitDualNext m n A σ sPrev θBar i ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦
  ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- Gradient identity for `explicitDualNext`:
$\nabla\psi(s^{(k+1)}) = \frac{\sigma}{1+\sigma} A\tilde{\theta} +
\frac{1}{1+\sigma}\nabla\psi(s^{(k)})$. -/
lemma gradPsi_explicitDualNext (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ) (sPrev : EuclideanSpace ℝ (Fin m)) (θBar : EuclideanSpace ℝ (Fin n)) :
    gradPsi m (explicitDualNext m n A σ sPrev θBar) =
      explicitDualLogit m n A σ sPrev θBar := by
  ext i
  rw [gradPsi_apply, explicitDualNext_apply, Real.log_sigmoid_div_one_sub]

/-- Rearranged form of `dualProxObj`:
for $s \in [0, 1]^m$ and $s_{\mathrm{prev}} \in (0, 1)^m$,
$-\psi(s) + \langle s, A\tilde{\theta}\rangle - \frac{1}{\sigma} D_H(s, s_{\mathrm{prev}}) =
-(1 + \sigma^{-1})\psi(s) +
\langle s, A\tilde{\theta} + \sigma^{-1}\nabla\psi(s_{\mathrm{prev}})\rangle +
\sigma^{-1}(\psi(s_{\mathrm{prev}}) -
\langle s_{\mathrm{prev}}, \nabla\psi(s_{\mathrm{prev}})\rangle)$. -/
lemma dualProxObj_eq_rearranged {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ) {sPrev s : EuclideanSpace ℝ (Fin m)} (θBar : EuclideanSpace ℝ (Fin n))
    (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1) (hsPrev : ∀ i, sPrev i ∈ Set.Ioo (0 : ℝ) 1) :
    dualProxObj m n A σ sPrev θBar s =
      -((1 + σ⁻¹) * psiFunReal m s) +
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ s
          (A.toEuclideanLin θBar + σ⁻¹ • gradPsi m sPrev) +
        σ⁻¹ * (psiFunReal m sPrev -
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ sPrev (gradPsi m sPrev)) := by
  rw [dualProxObj_def, klBregmanDivReal_eq_bregman hs hsPrev, inner_sub_left,
    inner_add_right, real_inner_smul_right]
  ring

private lemma dualProxObj_add_kl_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {σ : ℝ} (hσ : 0 < σ) {sPrev s : EuclideanSpace ℝ (Fin m)} (θBar : EuclideanSpace ℝ (Fin n))
    (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1) (hsPrev : ∀ i, sPrev i ∈ Set.Ioo (0 : ℝ) 1) :
    let sStar := explicitDualNext m n A σ sPrev θBar
    dualProxObj m n A σ sPrev θBar s + (1 + σ⁻¹) * klBregmanDivReal m s sStar =
      dualProxObj m n A σ sPrev θBar sStar := by
  intro sStar
  have hsStar_oo : ∀ i, sStar i ∈ Set.Ioo (0 : ℝ) 1 := explicitDualNext_mem_Ioo m n A σ sPrev θBar
  have hsStar_cc : ∀ i, sStar i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    Set.Ioo_subset_Icc_self (hsStar_oo i)
  have hgradStar : (1 + σ⁻¹) • gradPsi m sStar =
      A.toEuclideanLin θBar + σ⁻¹ • gradPsi m sPrev := by
    rw [show sStar = explicitDualNext m n A σ sPrev θBar from rfl,
      gradPsi_explicitDualNext, explicitDualLogit_def]
    ext i
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    have h1σ : 1 + σ ≠ 0 := by linarith
    field_simp [hσ.ne', h1σ]
    ring
  rw [dualProxObj_eq_rearranged A σ θBar hs hsPrev,
    dualProxObj_eq_rearranged A σ θBar hsStar_cc hsPrev,
    klBregmanDivReal_eq_bregman hs hsStar_oo, ← hgradStar, real_inner_smul_right,
    real_inner_smul_right, inner_sub_left]
  ring

/-- **Dual proximal optimality characterization** (Section 5, lines 5–21):
for $\sigma > 0$ and $s^{(k)} \in (0, 1)^m$, `sNext = explicitDualNext m n A σ sPrev θBar` is the
unique global maximizer of `dualProxObj` on $[0, 1]^m$ (and on $(0, 1)^m$). -/
theorem isMaxOn_dualProxObj_iff_eq_explicitDualNext {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {σ : ℝ} (hσ : 0 < σ) {sPrev : EuclideanSpace ℝ (Fin m)}
    (hsPrev : ∀ i : Fin m, sPrev i ∈ Set.Ioo (0 : ℝ) 1)
    (θBar : EuclideanSpace ℝ (Fin n)) {sNext : EuclideanSpace ℝ (Fin m)}
    (hsNext : ∀ i : Fin m, sNext i ∈ Set.Icc (0 : ℝ) 1) :
    IsMaxOn (dualProxObj m n A σ sPrev θBar)
        {s : EuclideanSpace ℝ (Fin m) | ∀ i, s i ∈ Set.Icc (0 : ℝ) 1} sNext ↔
      sNext = explicitDualNext m n A σ sPrev θBar := by
  let sStar := explicitDualNext m n A σ sPrev θBar
  have hsStar_oo : ∀ i, sStar i ∈ Set.Ioo (0 : ℝ) 1 := explicitDualNext_mem_Ioo m n A σ sPrev θBar
  have hsStar_cc : ∀ i, sStar i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    Set.Ioo_subset_Icc_self (hsStar_oo i)
  constructor
  · intro hmax
    have hle : dualProxObj m n A σ sPrev θBar sStar ≤
        dualProxObj m n A σ sPrev θBar sNext := hmax hsStar_cc
    have hid := dualProxObj_add_kl_eq A hσ θBar hsNext hsPrev
    dsimp only at hid
    have hkl_le : (1 + σ⁻¹) * klBregmanDivReal m sNext sStar ≤ 0 := by linarith
    have hc_pos : 0 < 1 + σ⁻¹ := by positivity
    have hkl_nonneg : 0 ≤ klBregmanDivReal m sNext sStar := klBregmanDivReal_nonneg m sNext sStar
    have hkl0 : klBregmanDivReal m sNext sStar = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hkl_le hc_pos) hkl_nonneg
    have hfin : klBregmanDiv m sNext sStar ≠ ⊤ := klBregmanDiv_ne_top_of_mem_Ioo hsNext hsStar_oo
    have hkl_enn : klBregmanDiv m sNext sStar = 0 := by
      rw [klBregmanDivReal_def] at hkl0
      exact (ENNReal.toReal_eq_zero_iff _).mp hkl0 |>.resolve_right hfin
    exact (klBregmanDiv_eq_zero_iff hsNext hsStar_cc).mp hkl_enn
  · rintro rfl s hs
    change dualProxObj m n A σ sPrev θBar s ≤ dualProxObj m n A σ sPrev θBar sStar
    have hid := dualProxObj_add_kl_eq A hσ θBar hs hsPrev
    dsimp only at hid
    have hkl_nn : 0 ≤ (1 + σ⁻¹) * klBregmanDivReal m s sStar :=
      mul_nonneg (by positivity) (klBregmanDivReal_nonneg m s sStar)
    linarith

/-- **Dual proximal optimality characterization on $(0, 1)^m$** (Eq. (6) line 1):
for $\sigma > 0$ and $s^{(k)} \in (0, 1)^m$, `explicitDualNext m n A σ sPrev θBar` is the
unique global maximizer of `dualProxObj` over $s \in (0, 1)^m$. -/
theorem isMaxOn_Ioo_dualProxObj_iff_eq_explicitDualNext {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {σ : ℝ} (hσ : 0 < σ) {sPrev : EuclideanSpace ℝ (Fin m)}
    (hsPrev : ∀ i : Fin m, sPrev i ∈ Set.Ioo (0 : ℝ) 1)
    (θBar : EuclideanSpace ℝ (Fin n)) {sNext : EuclideanSpace ℝ (Fin m)}
    (hsNext : ∀ i : Fin m, sNext i ∈ Set.Ioo (0 : ℝ) 1) :
    IsMaxOn (dualProxObj m n A σ sPrev θBar)
        {s : EuclideanSpace ℝ (Fin m) | ∀ i, s i ∈ Set.Ioo (0 : ℝ) 1} sNext ↔
      sNext = explicitDualNext m n A σ sPrev θBar := by
  have hsNext_cc : ∀ i, sNext i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    Set.Ioo_subset_Icc_self (hsNext i)
  constructor
  · intro hmax
    have hsStar_oo : ∀ i, explicitDualNext m n A σ sPrev θBar i ∈ Set.Ioo (0 : ℝ) 1 :=
      explicitDualNext_mem_Ioo m n A σ sPrev θBar
    have hle : dualProxObj m n A σ sPrev θBar (explicitDualNext m n A σ sPrev θBar) ≤
        dualProxObj m n A σ sPrev θBar sNext := hmax hsStar_oo
    have hid := dualProxObj_add_kl_eq A hσ θBar hsNext_cc hsPrev
    dsimp only at hid
    have hkl_le :
        (1 + σ⁻¹) * klBregmanDivReal m sNext (explicitDualNext m n A σ sPrev θBar) ≤ 0 := by
      linarith
    have hc_pos : 0 < 1 + σ⁻¹ := by positivity
    have hkl0 : klBregmanDivReal m sNext (explicitDualNext m n A σ sPrev θBar) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hkl_le hc_pos) (klBregmanDivReal_nonneg m _ _)
    have hfin : klBregmanDiv m sNext (explicitDualNext m n A σ sPrev θBar) ≠ ⊤ :=
      klBregmanDiv_ne_top_of_mem_Ioo hsNext_cc hsStar_oo
    have hkl_enn : klBregmanDiv m sNext (explicitDualNext m n A σ sPrev θBar) = 0 := by
      rw [klBregmanDivReal_def] at hkl0
      exact (ENNReal.toReal_eq_zero_iff _).mp hkl0 |>.resolve_right hfin
    exact (klBregmanDiv_eq_zero_iff hsNext_cc
      (fun i ↦ Set.Ioo_subset_Icc_self (hsStar_oo i))).mp hkl_enn
  · intro heq s hs
    exact (isMaxOn_dualProxObj_iff_eq_explicitDualNext A hσ hsPrev θBar hsNext_cc).mpr heq
      (fun i ↦ Set.Ioo_subset_Icc_self (hs i))

/-- Strengthened dual step variational equality (Eq. (6) line 1) retaining the
$(1 + \sigma)$ Bregman contraction factor:
$\sigma (\psi(s^{(k+1)}) - \psi(s)) + (1 + \sigma) D_H(s, s^{(k+1)}) - D_H(s, s^{(k)}) +
D_H(s^{(k+1)}, s^{(k)}) = \sigma \langle s^{(k+1)} - s, A\tilde{\theta}\rangle$. -/
theorem dualStep_variational_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {σ : ℝ} (hσ : 0 < σ) {sPrev : EuclideanSpace ℝ (Fin m)}
    (hsPrev : ∀ i : Fin m, sPrev i ∈ Set.Ioo (0 : ℝ) 1)
    (θBar : EuclideanSpace ℝ (Fin n))
    {s : EuclideanSpace ℝ (Fin m)} (hs : ∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1) :
    σ * (psiFunReal m (explicitDualNext m n A σ sPrev θBar) - psiFunReal m s) +
        (1 + σ) * klBregmanDivReal m s (explicitDualNext m n A σ sPrev θBar) -
        klBregmanDivReal m s sPrev +
        klBregmanDivReal m (explicitDualNext m n A σ sPrev θBar) sPrev =
      σ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _
        (explicitDualNext m n A σ sPrev θBar - s) (A.toEuclideanLin θBar) := by
  let sNext := explicitDualNext m n A σ sPrev θBar
  have hid := dualProxObj_add_kl_eq A hσ θBar hs hsPrev
  dsimp only at hid
  rw [dualProxObj_def, dualProxObj_def] at hid
  have hmul := congrArg (fun r : ℝ ↦ σ * r) hid
  rw [inner_sub_left]
  have hinv : σ * σ⁻¹ = 1 := mul_inv_cancel₀ hσ.ne'
  calc
    σ * (psiFunReal m sNext - psiFunReal m s) +
          (1 + σ) * klBregmanDivReal m s sNext -
          klBregmanDivReal m s sPrev +
          klBregmanDivReal m sNext sPrev
        = σ * (psiFunReal m sNext - psiFunReal m s) +
            (σ + σ * σ⁻¹) * klBregmanDivReal m s sNext -
            (σ * σ⁻¹) * klBregmanDivReal m s sPrev +
            (σ * σ⁻¹) * klBregmanDivReal m sNext sPrev := by rw [hinv]; ring
    _ = σ * (-psiFunReal m s +
            @inner ℝ (EuclideanSpace ℝ (Fin m)) _ s (A.toEuclideanLin θBar) -
            σ⁻¹ * klBregmanDivReal m s sPrev +
            (1 + σ⁻¹) * klBregmanDivReal m s sNext) -
          σ * (-psiFunReal m sNext +
            @inner ℝ (EuclideanSpace ℝ (Fin m)) _ sNext (A.toEuclideanLin θBar) -
            σ⁻¹ * klBregmanDivReal m sNext sPrev) +
          σ * (@inner ℝ (EuclideanSpace ℝ (Fin m)) _ sNext (A.toEuclideanLin θBar) -
            @inner ℝ (EuclideanSpace ℝ (Fin m)) _ s (A.toEuclideanLin θBar)) := by ring
    _ = σ * (@inner ℝ (EuclideanSpace ℝ (Fin m)) _ sNext (A.toEuclideanLin θBar) -
            @inner ℝ (EuclideanSpace ℝ (Fin m)) _ s (A.toEuclideanLin θBar)) := by
          rw [hmul]; ring

/-- Variational inequality for the dual Bregman proximal step (Eq. (6) line 1):
for $\sigma > 0$, $s^{(k)} \in (0, 1)^m$, $s^{(k+1)} = \mathrm{explicitDualNext}(\dots)$, and any
$s \in [0, 1]^m$,
$\sigma \langle s^{(k+1)} - s, A\tilde{\theta}\rangle \ge
\sigma (\psi(s^{(k+1)}) - \psi(s)) + D_H(s, s^{(k+1)}) - D_H(s, s^{(k)}) +
D_H(s^{(k+1)}, s^{(k)})$. -/
theorem dualStep_variational {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {σ : ℝ} (hσ : 0 < σ) {sPrev : EuclideanSpace ℝ (Fin m)}
    (hsPrev : ∀ i : Fin m, sPrev i ∈ Set.Ioo (0 : ℝ) 1)
    (θBar : EuclideanSpace ℝ (Fin n))
    {s : EuclideanSpace ℝ (Fin m)} (hs : ∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1) :
    σ * (psiFunReal m (explicitDualNext m n A σ sPrev θBar) - psiFunReal m s) +
        klBregmanDivReal m s (explicitDualNext m n A σ sPrev θBar) -
        klBregmanDivReal m s sPrev +
        klBregmanDivReal m (explicitDualNext m n A σ sPrev θBar) sPrev ≤
      σ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _
        (explicitDualNext m n A σ sPrev θBar - s) (A.toEuclideanLin θBar) := by
  have heq := dualStep_variational_eq A hσ hsPrev θBar hs
  have hkl_nn : 0 ≤ σ * klBregmanDivReal m s (explicitDualNext m n A σ sPrev θBar) :=
    mul_nonneg hσ.le (klBregmanDivReal_nonneg m _ _)
  linarith

/-! ### 2. Primal quadratic proximal subproblem and explicit soft-thresholding update -/

/-- Primal minimization objective from line 2 of Eq. (6) /
Eq. (13):
$\theta \mapsto \lambda_1\|\theta\|_1 + \frac{\lambda_2}{2}\|\theta\|_2^2 +
\langle s_{\mathrm{next}} - y, A\theta\rangle +
\frac{1}{2\tau}\|\theta - \theta_{\mathrm{prev}}\|_2^2$. -/
@[expose] noncomputable def primalProxObj (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam1 lam2 τ : ℝ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lam1 * l1Norm θ + (lam2 / 2) * ‖θ‖ ^ 2 +
    @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin θ) +
    (2 * τ)⁻¹ * ‖θ - θPrev‖ ^ 2

lemma primalProxObj_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam1 lam2 τ : ℝ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n)) :
    primalProxObj m n A y lam1 lam2 τ θPrev sNext θ =
      lam1 * l1Norm θ + (lam2 / 2) * ‖θ‖ ^ 2 +
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin θ) +
        (2 * τ)⁻¹ * ‖θ - θPrev‖ ^ 2 := rfl

/-- Explicit gradient step Eq. (10) line 3 / Eq. (14) line 3:
$\hat{\theta}^{(k+1)} = \theta^{(k)} - \tau A^T(s^{(k+1)} - y)$. -/
@[expose] noncomputable def explicitPrimalPreThresh (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (τ : ℝ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  θPrev - τ • Aᵀ.toEuclideanLin (sNext - y)

lemma explicitPrimalPreThresh_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (τ : ℝ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m)) :
    explicitPrimalPreThresh m n A y τ θPrev sNext =
      θPrev - τ • Aᵀ.toEuclideanLin (sNext - y) := rfl

/-- Explicit soft-thresholding update Eq. (10) line 4 (and
Eq. (14) line 4 when $\lambda_2 = 0$):
$\theta^{(k+1)}_j = S_{\frac{\lambda_1\tau}{1+\lambda_2\tau}}
\left(\frac{\hat{\theta}^{(k+1)}_j}{1+\lambda_2\tau}\right)$. -/
@[expose] noncomputable def explicitPrimalNext (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam1 lam2 τ : ℝ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.softThreshold ((lam1 * τ) / (1 + lam2 * τ))
    ((1 + lam2 * τ)⁻¹ • explicitPrimalPreThresh m n A y τ θPrev sNext)

lemma explicitPrimalNext_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam1 lam2 τ : ℝ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m)) :
    explicitPrimalNext m n A y lam1 lam2 τ θPrev sNext =
      EuclideanSpace.softThreshold ((lam1 * τ) / (1 + lam2 * τ))
        ((1 + lam2 * τ)⁻¹ • explicitPrimalPreThresh m n A y τ θPrev sNext) := rfl

/-- Coordinate formula matching Eq. (10) line 4:
$\theta^{(k+1)}_j = \mathrm{sign}(\hat{\theta}^{(k+1)}_j)
\max\!\left(0, \frac{|\hat{\theta}^{(k+1)}_j| - \lambda_1\tau}{1 + \lambda_2\tau}\right)$
for $1 + \lambda_2\tau > 0$ and $\lambda_1\tau \ge 0$. -/
lemma explicitPrimalNext_apply_eq_sign_max {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {lam1 lam2 τ : ℝ}
    (hlam1τ : 0 ≤ lam1 * τ) (hdenom : 0 < 1 + lam2 * τ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    explicitPrimalNext m n A y lam1 lam2 τ θPrev sNext j =
      Real.sign (explicitPrimalPreThresh m n A y τ θPrev sNext j) *
        max 0 ((|explicitPrimalPreThresh m n A y τ θPrev sNext j| - lam1 * τ) /
          (1 + lam2 * τ)) := by
  let tHat := explicitPrimalPreThresh m n A y τ θPrev sNext j
  rw [explicitPrimalNext_def, EuclideanSpace.softThreshold_apply]
  change Real.softThreshold ((lam1 * τ) / (1 + lam2 * τ)) ((1 + lam2 * τ)⁻¹ * tHat) =
    Real.sign tHat * max 0 ((|tHat| - lam1 * τ) / (1 + lam2 * τ))
  have hthresh : 0 ≤ (lam1 * τ) / (1 + lam2 * τ) := div_nonneg hlam1τ hdenom.le
  by_cases h0 : tHat = 0
  · simp [h0, Real.softThreshold_zero_right_of_nonneg hthresh]
  · have hlt_or_gt := lt_or_gt_of_ne h0
    rcases hlt_or_gt with hneg | hpos
    · have hsgn : Real.sign tHat = -1 := Real.sign_of_neg hneg
      rw [hsgn]
      by_cases hband : |tHat| ≤ lam1 * τ
      · have hband' : |(1 + lam2 * τ)⁻¹ * tHat| ≤ (lam1 * τ) / (1 + lam2 * τ) := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hdenom), inv_mul_eq_div]
          exact div_le_div_of_nonneg_right hband hdenom.le
        have hdiv_np : (|tHat| - lam1 * τ) / (1 + lam2 * τ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hband) hdenom.le
        rw [Real.softThreshold_of_abs_le hband', max_eq_left hdiv_np, mul_zero]
      · push Not at hband
        have hlt_neg : (1 + lam2 * τ)⁻¹ * tHat ≤ -((lam1 * τ) / (1 + lam2 * τ)) := by
          have habs : -tHat = |tHat| := (abs_of_neg hneg).symm
          rw [inv_mul_eq_div, ← neg_div]
          exact div_le_div_of_nonneg_right (by linarith) hdenom.le
        rw [Real.softThreshold_of_le_neg hthresh hlt_neg,
          max_eq_right (div_nonneg (by linarith) hdenom.le)]
        have habs : |tHat| = -tHat := abs_of_neg hneg
        rw [habs]
        field_simp [hdenom.ne']
        ring
    · have hsgn : Real.sign tHat = 1 := Real.sign_of_pos hpos
      rw [hsgn]
      by_cases hband : |tHat| ≤ lam1 * τ
      · have hband' : |(1 + lam2 * τ)⁻¹ * tHat| ≤ (lam1 * τ) / (1 + lam2 * τ) := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hdenom), inv_mul_eq_div]
          exact div_le_div_of_nonneg_right hband hdenom.le
        have hdiv_np : (|tHat| - lam1 * τ) / (1 + lam2 * τ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hband) hdenom.le
        rw [Real.softThreshold_of_abs_le hband', max_eq_left hdiv_np, mul_zero]
      · push Not at hband
        have hge : (lam1 * τ) / (1 + lam2 * τ) ≤ (1 + lam2 * τ)⁻¹ * tHat := by
          have habs : tHat = |tHat| := (abs_of_pos hpos).symm
          rw [inv_mul_eq_div]
          exact div_le_div_of_nonneg_right (by linarith) hdenom.le
        rw [Real.softThreshold_of_ge hthresh hge,
          max_eq_right (div_nonneg (by linarith) hdenom.le)]
        have habs : |tHat| = tHat := abs_of_pos hpos
        rw [habs]
        field_simp [hdenom.ne']

/-- Completing-the-square identity (lines 23–25):
for $\tau > 0$ and $1 + \lambda_2\tau > 0$, multiplying `primalProxObj` by
$\tau / (1 + \lambda_2\tau)$ gives the exact proximal $\ell_1$ objective around
$\hat{\theta}/(1+\lambda_2\tau)$ up to a $\theta$-independent constant. -/
lemma primalProxObj_eq_proximal_l1 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam1 lam2 : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hdenom : 0 < 1 + lam2 * τ)
    (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n)) :
    (τ / (1 + lam2 * τ)) * primalProxObj m n A y lam1 lam2 τ θPrev sNext θ =
      (1 / 2 : ℝ) * ‖((1 + lam2 * τ)⁻¹ • explicitPrimalPreThresh m n A y τ θPrev sNext) - θ‖ ^ 2 +
        ((lam1 * τ) / (1 + lam2 * τ)) * l1Norm θ +
        (τ / (1 + lam2 * τ)) * ((2 * τ)⁻¹ * ‖θPrev‖ ^ 2 -
          ((1 + lam2 * τ) / (2 * τ)) *
            ‖(1 + lam2 * τ)⁻¹ • explicitPrimalPreThresh m n A y τ θPrev sNext‖ ^ 2) := by
  have hadj_eq : LinearMap.adjoint A.toEuclideanLin = Aᵀ.toEuclideanLin := by
    have h0 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h0.symm
  have hadj : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin θ) =
      @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin (sNext - y)) θ := by
    have h2 : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (A.toEuclideanLin θ) (sNext - y) =
        @inner ℝ (EuclideanSpace ℝ (Fin n)) _ θ (LinearMap.adjoint A.toEuclideanLin (sNext - y)) :=
      (LinearMap.adjoint_inner_right A.toEuclideanLin θ (sNext - y)).symm
    rw [real_inner_comm, h2, hadj_eq, real_inner_comm]
  let θHat := explicitPrimalPreThresh m n A y τ θPrev sNext
  let z := (1 + lam2 * τ)⁻¹ • θHat
  have hz_norm :
      ‖z - θ‖ ^ 2 = ‖z‖ ^ 2 - 2 * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ z θ + ‖θ‖ ^ 2 := by
    simpa [real_inner_comm] using norm_sub_sq_real z θ
  have hdiff_norm :
      ‖θ - θPrev‖ ^ 2 =
        ‖θ‖ ^ 2 - 2 * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ θPrev θ + ‖θPrev‖ ^ 2 := by
    simpa [real_inner_comm] using norm_sub_sq_real θ θPrev
  have hz_inner : @inner ℝ (EuclideanSpace ℝ (Fin n)) _ z θ =
      (1 + lam2 * τ)⁻¹ * (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ θPrev θ -
        τ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin (sNext - y)) θ) := by
    have hθHat : θHat = θPrev - τ • Aᵀ.toEuclideanLin (sNext - y) := rfl
    dsimp only [z]
    rw [hθHat, real_inner_smul_left, inner_sub_left, real_inner_smul_left]
  rw [primalProxObj_def, hadj, hdiff_norm]
  change (τ / (1 + lam2 * τ)) *
      (lam1 * l1Norm θ + lam2 / 2 * ‖θ‖ ^ 2 +
        @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin (sNext - y)) θ +
        (2 * τ)⁻¹ * (‖θ‖ ^ 2 - 2 * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ θPrev θ + ‖θPrev‖ ^ 2)) =
      (1 / 2 : ℝ) * ‖z - θ‖ ^ 2 + ((lam1 * τ) / (1 + lam2 * τ)) * l1Norm θ +
        (τ / (1 + lam2 * τ)) * ((2 * τ)⁻¹ * ‖θPrev‖ ^ 2 -
          ((1 + lam2 * τ) / (2 * τ)) * ‖z‖ ^ 2)
  rw [hz_norm, hz_inner]
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have hd_ne : 1 + lam2 * τ ≠ 0 := hdenom.ne'
  have hd_ne' : 1 + τ * lam2 ≠ 0 := by linarith
  have heq_cancel :
      (τ / (1 + lam2 * τ)) * (((1 + lam2 * τ) / (2 * τ)) * ‖z‖ ^ 2) = (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
    field_simp [hτ_ne, hd_ne, hd_ne']
  have heq_quad :
      (τ / (1 + lam2 * τ)) * (lam2 / 2 * ‖θ‖ ^ 2 + (2 * τ)⁻¹ * ‖θ‖ ^ 2) =
        (1 / 2 : ℝ) * ‖θ‖ ^ 2 := by
    field_simp [hτ_ne, hd_ne, hd_ne']
    ring
  calc
    (τ / (1 + lam2 * τ)) *
        (lam1 * l1Norm θ + lam2 / 2 * ‖θ‖ ^ 2 +
          @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin (sNext - y)) θ +
          (2 * τ)⁻¹ * (‖θ‖ ^ 2 - 2 * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ θPrev θ + ‖θPrev‖ ^ 2))
        = (τ / (1 + lam2 * τ)) * (lam2 / 2 * ‖θ‖ ^ 2 + (2 * τ)⁻¹ * ‖θ‖ ^ 2) +
            ((lam1 * τ) / (1 + lam2 * τ)) * l1Norm θ +
            (τ / (1 + lam2 * τ)) *
              (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin (sNext - y)) θ -
                (2 * τ)⁻¹ * 2 * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ θPrev θ) +
            (τ / (1 + lam2 * τ)) * ((2 * τ)⁻¹ * ‖θPrev‖ ^ 2) := by ring
    _ = (1 / 2 : ℝ) * ‖θ‖ ^ 2 + ((lam1 * τ) / (1 + lam2 * τ)) * l1Norm θ +
          (τ / (1 + lam2 * τ)) *
            (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin (sNext - y)) θ -
              (2 * τ)⁻¹ * 2 * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ θPrev θ) +
          (τ / (1 + lam2 * τ)) * ((2 * τ)⁻¹ * ‖θPrev‖ ^ 2) := by rw [heq_quad]
    _ = (1 / 2 : ℝ) * (‖z‖ ^ 2 - 2 * ((1 + lam2 * τ)⁻¹ *
            (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ θPrev θ -
              τ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (Aᵀ.toEuclideanLin (sNext - y)) θ)) +
            ‖θ‖ ^ 2) +
          ((lam1 * τ) / (1 + lam2 * τ)) * l1Norm θ +
          ((τ / (1 + lam2 * τ)) * ((2 * τ)⁻¹ * ‖θPrev‖ ^ 2) -
            (τ / (1 + lam2 * τ)) * (((1 + lam2 * τ) / (2 * τ)) * ‖z‖ ^ 2)) := by
          rw [heq_cancel]
          field_simp [hτ_ne, hd_ne, hd_ne']
          ring
    _ = _ := by ring

/-- **Primal proximal optimality characterization** (Eq. (6) line 2,
Section 5 lines 23–35):
for $\tau > 0$, $\lambda_1 \ge 0$, $\lambda_2 \ge 0$, `explicitPrimalNext` is the unique global
minimizer of `primalProxObj` on $\mathbb{R}^n$. -/
theorem isMinOn_primalProxObj_iff_eq_explicitPrimalNext {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {lam1 lam2 τ : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hτ : 0 < τ) (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m))
    (θNext : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (primalProxObj m n A y lam1 lam2 τ θPrev sNext) Set.univ θNext ↔
      θNext = explicitPrimalNext m n A y lam1 lam2 τ θPrev sNext := by
  have hdenom : 0 < 1 + lam2 * τ := by nlinarith
  have hscale : 0 < τ / (1 + lam2 * τ) := div_pos hτ hdenom
  have hthresh : 0 ≤ (lam1 * τ) / (1 + lam2 * τ) := div_nonneg (mul_nonneg hlam1 hτ.le) hdenom.le
  let z := (1 + lam2 * τ)⁻¹ • explicitPrimalPreThresh m n A y τ θPrev sNext
  let c := (τ / (1 + lam2 * τ)) * ((2 * τ)⁻¹ * ‖θPrev‖ ^ 2 -
    ((1 + lam2 * τ) / (2 * τ)) * ‖z‖ ^ 2)
  have hiff_univ : IsMinOn (primalProxObj m n A y lam1 lam2 τ θPrev sNext) Set.univ θNext ↔
      ∀ θ : EuclideanSpace ℝ (Fin n),
        (1 / 2 : ℝ) * ‖z - θNext‖ ^ 2 + ((lam1 * τ) / (1 + lam2 * τ)) * l1Norm θNext ≤
          (1 / 2 : ℝ) * ‖z - θ‖ ^ 2 + ((lam1 * τ) / (1 + lam2 * τ)) * l1Norm θ := by
    rw [isMinOn_univ_iff]
    refine forall_congr' fun θ ↦ ?_
    have h1 := primalProxObj_eq_proximal_l1 A y lam1 lam2 hτ hdenom θPrev sNext θNext
    have h2 := primalProxObj_eq_proximal_l1 A y lam1 lam2 hτ hdenom θPrev sNext θ
    dsimp only [z, c] at h1 h2 ⊢
    constructor
    · intro hle
      have hmul := mul_le_mul_of_nonneg_left hle hscale.le
      linarith
    · intro hle
      have hmul : (τ / (1 + lam2 * τ)) * primalProxObj m n A y lam1 lam2 τ θPrev sNext θNext ≤
          (τ / (1 + lam2 * τ)) * primalProxObj m n A y lam1 lam2 τ θPrev sNext θ := by linarith
      exact le_of_mul_le_mul_left hmul hscale
  rw [hiff_univ]
  simp only [l1Norm_def]
  exact EuclideanSpace.proximal_le_forall_iff_eq_softThreshold hthresh z θNext

/-- **Strong-convexity primal step inequality** (Eq. (6) line 2):
for $\tau > 0$, $\lambda_1 \ge 0$, $\lambda_2 \ge 0$, and any $\theta \in \mathbb{R}^n$,
$\lambda_1 \|\theta^{(k+1)}\|_1 + \frac{\lambda_2}{2}\|\theta^{(k+1)}\|_2^2 +
\langle s^{(k+1)} - y, A(\theta^{(k+1)} - \theta)\rangle +
\frac{1 + \lambda_2\tau}{2\tau}\|\theta - \theta^{(k+1)}\|_2^2 -
\frac{1}{2\tau}\|\theta - \theta^{(k)}\|_2^2 + \frac{1}{2\tau}\|\theta^{(k+1)} - \theta^{(k)}\|_2^2
\le \lambda_1 \|\theta\|_1 + \frac{\lambda_2}{2}\|\theta\|_2^2$. -/
theorem primalStep_variational {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {lam1 lam2 τ : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hτ : 0 < τ) (θPrev : EuclideanSpace ℝ (Fin n)) (sNext : EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n)) :
    let θNext := explicitPrimalNext m n A y lam1 lam2 τ θPrev sNext
    lam1 * l1Norm θNext + (lam2 / 2) * ‖θNext‖ ^ 2 +
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin (θNext - θ)) +
        ((1 + lam2 * τ) / (2 * τ)) * ‖θ - θNext‖ ^ 2 -
        (2 * τ)⁻¹ * ‖θ - θPrev‖ ^ 2 +
        (2 * τ)⁻¹ * ‖θNext - θPrev‖ ^ 2 ≤
      lam1 * l1Norm θ + (lam2 / 2) * ‖θ‖ ^ 2 := by
  intro θNext
  have hdenom : 0 < 1 + lam2 * τ := by nlinarith
  have hthresh : 0 ≤ (lam1 * τ) / (1 + lam2 * τ) := div_nonneg (mul_nonneg hlam1 hτ.le) hdenom.le
  let z := (1 + lam2 * τ)⁻¹ • explicitPrimalPreThresh m n A y τ θPrev sNext
  have hgap := EuclideanSpace.proximal_gap_softThreshold hthresh z θ
  change (1 / 2 : ℝ) * ‖z - θNext‖ ^ 2 +
      ((lam1 * τ) / (1 + lam2 * τ)) * (∑ j : Fin n, |θNext j|) +
      (1 / 2 : ℝ) * ‖θ - θNext‖ ^ 2 ≤
    (1 / 2 : ℝ) * ‖z - θ‖ ^ 2 +
      ((lam1 * τ) / (1 + lam2 * τ)) * (∑ j : Fin n, |θ j|) at hgap
  simp only [← l1Norm_def] at hgap
  have h1 := primalProxObj_eq_proximal_l1 A y lam1 lam2 hτ hdenom θPrev sNext θNext
  have h2 := primalProxObj_eq_proximal_l1 A y lam1 lam2 hτ hdenom θPrev sNext θ
  have hgap_p :
      (τ / (1 + lam2 * τ)) * primalProxObj m n A y lam1 lam2 τ θPrev sNext θNext +
          (1 / 2 : ℝ) * ‖θ - θNext‖ ^ 2 ≤
        (τ / (1 + lam2 * τ)) * primalProxObj m n A y lam1 lam2 τ θPrev sNext θ := by
    dsimp only [z] at hgap
    linarith
  have hscale : 0 < (1 + lam2 * τ) / τ := div_pos hdenom hτ
  have hgap_scaled := mul_le_mul_of_nonneg_left hgap_p hscale.le
  have hcancel : ((1 + lam2 * τ) / τ) * (τ / (1 + lam2 * τ)) = 1 := by
    field_simp [hτ.ne', hdenom.ne']
  have hmul1 : ((1 + lam2 * τ) / τ) *
      ((τ / (1 + lam2 * τ)) * primalProxObj m n A y lam1 lam2 τ θPrev sNext θNext +
        (1 / 2 : ℝ) * ‖θ - θNext‖ ^ 2) =
      primalProxObj m n A y lam1 lam2 τ θPrev sNext θNext +
        ((1 + lam2 * τ) / (2 * τ)) * ‖θ - θNext‖ ^ 2 := by
    calc
      ((1 + lam2 * τ) / τ) *
          ((τ / (1 + lam2 * τ)) * primalProxObj m n A y lam1 lam2 τ θPrev sNext θNext +
            (1 / 2 : ℝ) * ‖θ - θNext‖ ^ 2)
          = (((1 + lam2 * τ) / τ) * (τ / (1 + lam2 * τ))) *
              primalProxObj m n A y lam1 lam2 τ θPrev sNext θNext +
              ((1 + lam2 * τ) / (2 * τ)) * ‖θ - θNext‖ ^ 2 := by ring
      _ = _ := by rw [hcancel, one_mul]
  have hmul2 : ((1 + lam2 * τ) / τ) *
      ((τ / (1 + lam2 * τ)) * primalProxObj m n A y lam1 lam2 τ θPrev sNext θ) =
      primalProxObj m n A y lam1 lam2 τ θPrev sNext θ := by
    rw [← mul_assoc, hcancel, one_mul]
  rw [hmul1, hmul2, primalProxObj_def, primalProxObj_def] at hgap_scaled
  have hinner_diff :
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin (θNext - θ)) =
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin θNext) -
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (sNext - y) (A.toEuclideanLin θ) := by
    rw [map_sub, inner_sub_right]
  rw [hinner_diff]
  linarith

/-! ### 3. Algorithm sequences and unified one-step saddle-gap inequality -/

/-- State of the elastic-net / Lasso nonlinear PDHG iteration: `(θPrev, θCurr, sCurr)` representing
$(\theta^{(k-1)}, \theta^{(k)}, s^{(k)})$. -/
@[ext]
structure PDHGState (m n : ℕ) where
  /-- Previous primal iterate $\theta^{(k-1)} \in \mathbb{R}^n$. -/
  θPrev : EuclideanSpace ℝ (Fin n)
  /-- Current primal iterate $\theta^{(k)} \in \mathbb{R}^n$. -/
  θCurr : EuclideanSpace ℝ (Fin n)
  /-- Current dual iterate $s^{(k)} \in (0, 1)^m$. -/
  sCurr : EuclideanSpace ℝ (Fin m)

/-- One step of the nonlinear PDHG algorithm with parameters `(ρ, σ, τ)` and regularization
weights `(lam1, lam2)` (Eq. (6), Eq. (10)):
1. Extrapolate $\tilde{\theta} = \theta^{(k)} + \rho(\theta^{(k)} - \theta^{(k-1)})$.
2. Dual update $s^{(k+1)} = \mathrm{explicitDualNext}(A, \sigma, s^{(k)}, \tilde{\theta})$.
3. Primal update $\theta^{(k+1)} = \mathrm{explicitPrimalNext}(A, y, \lambda_1, \lambda_2, \tau,
   \theta^{(k)}, s^{(k+1)})$. -/
@[expose] noncomputable def pdhgStep (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam1 lam2 ρ σ τ : ℝ)
    (st : PDHGState m n) : PDHGState m n :=
  let θBar := st.θCurr + ρ • (st.θCurr - st.θPrev)
  let sNext := explicitDualNext m n A σ st.sCurr θBar
  let θNext := explicitPrimalNext m n A y lam1 lam2 τ st.θCurr sNext
  ⟨st.θCurr, θNext, sNext⟩

@[simp, grind =]
lemma pdhgStep_θPrev (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam1 lam2 ρ σ τ : ℝ)
    (st : PDHGState m n) :
    (pdhgStep m n A y lam1 lam2 ρ σ τ st).θPrev = st.θCurr := rfl

@[simp, grind =]
lemma pdhgStep_sCurr (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam1 lam2 ρ σ τ : ℝ)
    (st : PDHGState m n) :
    (pdhgStep m n A y lam1 lam2 ρ σ τ st).sCurr =
      explicitDualNext m n A σ st.sCurr (st.θCurr + ρ • (st.θCurr - st.θPrev)) := rfl

@[simp, grind =]
lemma pdhgStep_θCurr (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam1 lam2 ρ σ τ : ℝ)
    (st : PDHGState m n) :
    (pdhgStep m n A y lam1 lam2 ρ σ τ st).θCurr =
      explicitPrimalNext m n A y lam1 lam2 τ st.θCurr
        (pdhgStep m n A y lam1 lam2 ρ σ τ st).sCurr := rfl

/-- Constant-stepsize elastic-net PDHG sequence (Eq. (10)) starting from
$\theta^{(-1)} = \theta^{(0)}$ and $s^{(0)}$. -/
@[expose] noncomputable def elasticNetSeq (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam1 lam2 ρ σ τ : ℝ)
    (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m)) : ℕ → PDHGState m n
  | 0 => ⟨θ0, θ0, s0⟩
  | k + 1 => pdhgStep m n A y lam1 lam2 ρ σ τ (elasticNetSeq m n A y lam1 lam2 ρ σ τ θ0 s0 k)

@[simp, grind =]
lemma elasticNetSeq_zero (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam1 lam2 ρ σ τ : ℝ)
    (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m)) :
    elasticNetSeq m n A y lam1 lam2 ρ σ τ θ0 s0 0 = ⟨θ0, θ0, s0⟩ := rfl

@[simp, grind =]
lemma elasticNetSeq_succ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam1 lam2 ρ σ τ : ℝ)
    (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    elasticNetSeq m n A y lam1 lam2 ρ σ τ θ0 s0 (k + 1) =
      pdhgStep m n A y lam1 lam2 ρ σ τ (elasticNetSeq m n A y lam1 lam2 ρ σ τ θ0 s0 k) := rfl

lemma elasticNetSeq_sCurr_mem_Ioo {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam1 lam2 ρ σ τ : ℝ)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    ∀ i : Fin m, (elasticNetSeq m n A y lam1 lam2 ρ σ τ θ0 s0 k).sCurr i ∈ Set.Ioo (0 : ℝ) 1 := by
  cases k with
  | zero => exact hs0
  | succ k' => exact explicitDualNext_mem_Ioo m n A σ _ _

/-- Adaptive step-size tuple $(\rho^{(k)}, \sigma^{(k)}, \tau^{(k)})$ for the Lasso PDHG
algorithm (Eq. (13), Eq. (14)):
$\rho^{(k+1)} = (1 + \sigma^{(k)})^{-1/2}$, $\sigma^{(k+1)} = \rho^{(k+1)}\sigma^{(k)}$,
$\tau^{(k+1)} = \tau^{(k)} / \rho^{(k+1)}$. -/
@[expose] noncomputable def lassoStepParams (ρ0 σ0 τ0 : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (ρ0, σ0, τ0)
  | k + 1 =>
    let (_, σk, τk) := lassoStepParams ρ0 σ0 τ0 k
    let ρNext := (Real.sqrt (1 + σk))⁻¹
    (ρNext, ρNext * σk, τk / ρNext)

@[simp, grind =]
lemma lassoStepParams_zero (ρ0 σ0 τ0 : ℝ) :
    lassoStepParams ρ0 σ0 τ0 0 = (ρ0, σ0, τ0) := rfl

@[simp, grind =]
lemma lassoStepParams_succ (ρ0 σ0 τ0 : ℝ) (k : ℕ) :
    lassoStepParams ρ0 σ0 τ0 (k + 1) =
      let (_, σk, τk) := lassoStepParams ρ0 σ0 τ0 k
      let ρNext := (Real.sqrt (1 + σk))⁻¹
      (ρNext, ρNext * σk, τk / ρNext) := rfl

/-- Adaptive Lasso nonlinear PDHG sequence (Eq. (14)) starting from
$\theta^{(-1)} = \theta^{(0)}$ and $s^{(0)}$. -/
@[expose] noncomputable def lassoSeq (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam1 ρ0 σ0 τ0 : ℝ)
    (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m)) : ℕ → PDHGState m n
  | 0 => ⟨θ0, θ0, s0⟩
  | k + 1 =>
    let (ρk, σk, τk) := lassoStepParams ρ0 σ0 τ0 k
    pdhgStep m n A y lam1 0 ρk σk τk (lassoSeq m n A y lam1 ρ0 σ0 τ0 θ0 s0 k)

@[simp, grind =]
lemma lassoSeq_zero (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam1 ρ0 σ0 τ0 : ℝ)
    (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m)) :
    lassoSeq m n A y lam1 ρ0 σ0 τ0 θ0 s0 0 = ⟨θ0, θ0, s0⟩ := rfl

@[simp, grind =]
lemma lassoSeq_succ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam1 ρ0 σ0 τ0 : ℝ)
    (θ0 : EuclideanSpace ℝ (Fin n)) (s0 : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    lassoSeq m n A y lam1 ρ0 σ0 τ0 θ0 s0 (k + 1) =
      let (ρk, σk, τk) := lassoStepParams ρ0 σ0 τ0 k
      pdhgStep m n A y lam1 0 ρk σk τk
        (lassoSeq m n A y lam1 ρ0 σ0 τ0 θ0 s0 k) := rfl

lemma lassoSeq_sCurr_mem_Ioo {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (lam1 ρ0 σ0 τ0 : ℝ)
    (θ0 : EuclideanSpace ℝ (Fin n)) {s0 : EuclideanSpace ℝ (Fin m)}
    (hs0 : ∀ i : Fin m, s0 i ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    ∀ i : Fin m, (lassoSeq m n A y lam1 ρ0 σ0 τ0 θ0 s0 k).sCurr i ∈ Set.Ioo (0 : ℝ) 1 := by
  cases k with
  | zero => exact hs0
  | succ k' => exact explicitDualNext_mem_Ioo m n A _ _ _

/-- **Unified one-step saddle-gap inequality** for `pdhgStep` (Eq. (6) /
Eq. (13)):
for $\lambda_1, \lambda_2 \ge 0$, $\sigma, \tau > 0$, $\rho \in \mathbb{R}$, $s^{(k)} \in (0, 1)^m$,
and any reference point $(\theta, s) \in \mathbb{R}^n \times [0, 1]^m$, letting
$\lambda_1 = m \lambda \alpha$, $\lambda_2 = m \lambda (1 - \alpha)$, and
$(s^{(k+1)}, \theta^{(k+1)})$ be the updated iterate, we have
$$m (L(\theta^{(k+1)}, s) - L(\theta, s^{(k+1)})) + \frac{1 + \lambda_2\tau}{2\tau}
\|\theta - \theta^{(k+1)}\|_2^2 + \frac{1 + \sigma}{\sigma} D_H(s, s^{(k+1)}) \le
\frac{1}{2\tau}\|\theta - \theta^{(k)}\|_2^2 + \frac{1}{\sigma} D_H(s, s^{(k)}) -
\frac{1}{2\tau}\|\theta^{(k+1)} - \theta^{(k)}\|_2^2 - \frac{1}{\sigma} D_H(s^{(k+1)}, s^{(k)})
- \langle s^{(k+1)} - s, A(\theta^{(k+1)} - \theta^{(k)} - \rho(\theta^{(k)} - \theta^{(k-1)}))
\rangle.$$
Both the elastic-net linear convergence theorem and the Lasso $O(1/k^2)$ convergence theorem
follow directly from this one-step bound. -/
theorem oneStep_saddle_gap_le {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {α lam ρ σ τ : ℝ}
    (hlam : 0 ≤ lam) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hσ : 0 < σ) (hτ : 0 < τ)
    (st : PDHGState m n) (hsCurr : ∀ i : Fin m, st.sCurr i ∈ Set.Ioo (0 : ℝ) 1)
    (θ : EuclideanSpace ℝ (Fin n)) {s : EuclideanSpace ℝ (Fin m)}
    (hs : ∀ i : Fin m, s i ∈ Set.Icc (0 : ℝ) 1) :
    let lam1 := (m : ℝ) * lam * α
    let lam2 := (m : ℝ) * lam * (1 - α)
    let stNext := pdhgStep m n A y lam1 lam2 ρ σ τ st
    (m : ℝ) * (saddleLagrangian m n A y α lam stNext.θCurr s -
        saddleLagrangian m n A y α lam θ stNext.sCurr) +
        ((1 + lam2 * τ) / (2 * τ)) * ‖θ - stNext.θCurr‖ ^ 2 +
        ((1 + σ) / σ) * klBregmanDivReal m s stNext.sCurr ≤
      (2 * τ)⁻¹ * ‖θ - st.θCurr‖ ^ 2 +
        σ⁻¹ * klBregmanDivReal m s st.sCurr -
        (2 * τ)⁻¹ * ‖stNext.θCurr - st.θCurr‖ ^ 2 -
        σ⁻¹ * klBregmanDivReal m stNext.sCurr st.sCurr -
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s)
          (A.toEuclideanLin (stNext.θCurr - st.θCurr - ρ • (st.θCurr - st.θPrev))) := by
  intro lam1 lam2 stNext
  have hlam1 : 0 ≤ lam1 := by positivity
  have hlam2 : 0 ≤ lam2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hlam) (sub_nonneg.mpr hα1)
  let θBar := st.θCurr + ρ • (st.θCurr - st.θPrev)
  have hsNext_eq : stNext.sCurr = explicitDualNext m n A σ st.sCurr θBar := rfl
  have hθNext_eq : stNext.θCurr = explicitPrimalNext m n A y lam1 lam2 τ st.θCurr stNext.sCurr :=
    rfl
  have hdual := dualStep_variational_eq A hσ hsCurr θBar hs
  rw [← hsNext_eq] at hdual
  have hinv : σ⁻¹ * σ = 1 := inv_mul_cancel₀ hσ.ne'
  have hdual' : psiFunReal m stNext.sCurr - psiFunReal m s +
      ((1 + σ) / σ) * klBregmanDivReal m s stNext.sCurr -
      σ⁻¹ * klBregmanDivReal m s st.sCurr +
      σ⁻¹ * klBregmanDivReal m stNext.sCurr st.sCurr =
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s) (A.toEuclideanLin θBar) := by
    calc
      psiFunReal m stNext.sCurr - psiFunReal m s +
            ((1 + σ) / σ) * klBregmanDivReal m s stNext.sCurr -
            σ⁻¹ * klBregmanDivReal m s st.sCurr +
            σ⁻¹ * klBregmanDivReal m stNext.sCurr st.sCurr
          = (σ⁻¹ * σ) * (psiFunReal m stNext.sCurr - psiFunReal m s) +
              σ⁻¹ * ((1 + σ) * klBregmanDivReal m s stNext.sCurr -
                klBregmanDivReal m s st.sCurr + klBregmanDivReal m stNext.sCurr st.sCurr) := by
            rw [hinv]; ring
      _ = σ⁻¹ * (σ * (psiFunReal m stNext.sCurr - psiFunReal m s) +
              (1 + σ) * klBregmanDivReal m s stNext.sCurr -
              klBregmanDivReal m s st.sCurr +
              klBregmanDivReal m stNext.sCurr st.sCurr) := by ring
      _ = σ⁻¹ * (σ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _
              (stNext.sCurr - s) (A.toEuclideanLin θBar)) := by rw [hdual]
      _ = @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s) (A.toEuclideanLin θBar) := by
            rw [← mul_assoc, hinv, one_mul]
  have hprimal := primalStep_variational A y hlam1 hlam2 hτ st.θCurr stNext.sCurr θ
  rw [← hθNext_eq] at hprimal
  dsimp only at hprimal
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_inv : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hm_pos.ne'
  have hgap_alg :
      (m : ℝ) * (saddleLagrangian m n A y α lam stNext.θCurr s -
          saddleLagrangian m n A y α lam θ stNext.sCurr) =
        (psiFunReal m stNext.sCurr - psiFunReal m s) +
          (lam1 * l1Norm stNext.θCurr + (lam2 / 2) * ‖stNext.θCurr‖ ^ 2 -
            (lam1 * l1Norm θ + (lam2 / 2) * ‖θ‖ ^ 2)) +
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - y)
            (A.toEuclideanLin (stNext.θCurr - θ)) -
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s)
            (A.toEuclideanLin stNext.θCurr) := by
    rw [saddleLagrangian_def, saddleLagrangian_def, elasticNetPenalty_def, elasticNetPenalty_def]
    have h_in1 : @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin stNext.θCurr) -
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - stNext.sCurr) (A.toEuclideanLin θ) =
        @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s) (A.toEuclideanLin stNext.θCurr) -
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - y)
            (A.toEuclideanLin (stNext.θCurr - θ)) := by
      simp only [inner_sub_left, map_sub, inner_sub_right]
      ring
    calc
      (m : ℝ) * ((-(m : ℝ)⁻¹ * psiFunReal m s -
              (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s)
                (A.toEuclideanLin stNext.θCurr) +
              lam * (α * l1Norm stNext.θCurr + (1 - α) / 2 * ‖stNext.θCurr‖ ^ 2)) -
            (-(m : ℝ)⁻¹ * psiFunReal m stNext.sCurr -
              (m : ℝ)⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - stNext.sCurr)
                (A.toEuclideanLin θ) +
              lam * (α * l1Norm θ + (1 - α) / 2 * ‖θ‖ ^ 2)))
          = ((m : ℝ) * (m : ℝ)⁻¹) * (psiFunReal m stNext.sCurr - psiFunReal m s) -
              ((m : ℝ) * (m : ℝ)⁻¹) *
                (@inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin stNext.θCurr) -
                  @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - stNext.sCurr) (A.toEuclideanLin θ)) +
              (lam1 * l1Norm stNext.θCurr + (lam2 / 2) * ‖stNext.θCurr‖ ^ 2 -
                (lam1 * l1Norm θ + (lam2 / 2) * ‖θ‖ ^ 2)) := by
            dsimp only [lam1, lam2]; ring
      _ = (psiFunReal m stNext.sCurr - psiFunReal m s) -
              (@inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - s) (A.toEuclideanLin stNext.θCurr) -
                @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (y - stNext.sCurr) (A.toEuclideanLin θ)) +
              (lam1 * l1Norm stNext.θCurr + (lam2 / 2) * ‖stNext.θCurr‖ ^ 2 -
                (lam1 * l1Norm θ + (lam2 / 2) * ‖θ‖ ^ 2)) := by
            rw [hm_inv, one_mul, one_mul]
      _ = _ := by rw [h_in1]; ring
  have h_in_diff :
      @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s) (A.toEuclideanLin θBar) -
          @inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s)
            (A.toEuclideanLin stNext.θCurr) =
        -@inner ℝ (EuclideanSpace ℝ (Fin m)) _ (stNext.sCurr - s)
          (A.toEuclideanLin (stNext.θCurr - st.θCurr - ρ • (st.θCurr - st.θPrev))) := by
    have hvec : θBar - stNext.θCurr =
        -(stNext.θCurr - st.θCurr - ρ • (st.θCurr - st.θPrev)) := by
      dsimp only [θBar]; abel
    rw [← inner_sub_right, ← map_sub, hvec, map_neg, inner_neg_right]
  linarith [hdual', hprimal, hgap_alg, h_in_diff]

end ExplicitAlgorithm

end Papers.arxiv_2111_15426
