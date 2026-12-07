module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifu Tang, Claudia Kirch, Jeong Eun Lee,
   Renate Meyer, "Posterior consistency for the spectral density of non-Gaussian stationary time
   series", arXiv:2103.01357, https://arxiv.org/abs/2103.01357. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.BernsteinMixture
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Lipschitz Parameter Space and Bernstein--Kantorovich Approximation

This module formalizes Section 3.3 and Appendix B of Tang, Kirch, Lee, and Meyer
(`arXiv:2103.01357v3`), establishing compactness of the spectral-density parameter space under the
supremum metric, Lipschitz norm calculus, uniform and Lipschitz bounds for Bernstein--Beta
polynomials, and uniform as well as $C^1$ Lipschitz-norm convergence of Kantorovich-type
Bernstein polynomial approximations on $[0, 1]$.

## Main declarations

- `Papers.«arxiv-2103.01357».elipConst`, `Papers.«arxiv-2103.01357».IsLip`,
  `Papers.«arxiv-2103.01357».lipConst`, `Papers.«arxiv-2103.01357».elipNorm`,
  `Papers.«arxiv-2103.01357».lipNorm`,
  `Papers.«arxiv-2103.01357».lipschitzWith_of_forall_abs_sub_le`: extended and real-valued
  Lipschitz constants and Lipschitz norms on $C([0, 1], \mathbb{R})$.
- `Papers.«arxiv-2103.01357».ParamSpace`, `Papers.«arxiv-2103.01357».ballParam`,
  `Papers.«arxiv-2103.01357».complBallParam`, `Papers.«arxiv-2103.01357».proposition_3_1`,
  `Papers.«arxiv-2103.01357».nonempty_paramSpace`: compact metric and Borel parameter space
  $\Theta = \{\varphi \in C([0, 1], \mathbb{R}) : \|\varphi\|_{\mathrm{Lip}} \le M,\,
  \inf \varphi \ge m\}$.
- `Papers.«arxiv-2103.01357».invC`, `Papers.«arxiv-2103.01357».rpowC`,
  `Papers.«arxiv-2103.01357».proposition_B_1_a_inv`,
  `Papers.«arxiv-2103.01357».proposition_B_1_a_rpow`,
  `Papers.«arxiv-2103.01357».proposition_B_1_b`,
  `Papers.«arxiv-2103.01357».lipNorm_one_eq_one`,
  `Papers.«arxiv-2103.01357».lipNorm_sub_le_of_deriv_bound`: Lipschitz algebra and calculus for
  reciprocals, fractional powers $f^\delta$ ($0 \le \delta \le 1$), products, and $C^1$ bounds.
- `Papers.«arxiv-2103.01357».bernsteinBetaPoly`,
  `Papers.«arxiv-2103.01357».bernsteinBetaPoly_eq_betaPDFReal`,
  `Papers.«arxiv-2103.01357».proposition_B_2_a`,
  `Papers.«arxiv-2103.01357».proposition_B_2_b`: Bernstein--Beta polynomials and sup-norm /
  Lipschitz bounds.
- `Papers.«arxiv-2103.01357».projUnit`, `Papers.«arxiv-2103.01357».kantorovichCDF`,
  `Papers.«arxiv-2103.01357».kantorovichWeights`,
  `Papers.«arxiv-2103.01357».proposition_B_3_a`,
  `Papers.«arxiv-2103.01357».proposition_B_3_b`,
  `Papers.«arxiv-2103.01357».proposition_B_3_c`: Kantorovich--Bernstein polynomial weights,
  $O(n^{-1/2})$ uniform approximation, $C^1$ convergence in Lipschitz norm, and Lipschitz-norm
  contraction.

## Source correspondence

- `JTSA_arxiv.tex` (`arXiv:2103.01357v3`):
  - Section 3.3 (`\label{eq_param_space}`, `\label{proposition:3.1}`): Lipschitz norm, parameter
    space $\Theta$, sup-norm balls, and compactness of $(\Theta, d_\infty)$.
  - Appendix B (`\label{appendix:B}`): proof of `\label{proposition:3.1}`,
    `\label{proposition:B.1}` (`\label{proposition:B.1(a)}`, `\label{proposition:B.1(b)}`),
    `\label{proposition:B.2}` (`\label{proposition:B.2(a)}`, `\label{proposition:B.2(b)}`), and
    `\label{proposition:B.3}` (`\label{proposition:B.3(a)}`, `\label{proposition:B.3(b)}`,
    `\label{proposition:B.3(c)}`).

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory
open Set (Icc Ioo Ici)
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2103_01357

/-! ### Lipschitz Constant, Lipschitz Norm, and Compact Parameter Space -/

section LipschitzNorm

/-- Extended non-negative Lipschitz constant `⨅ K : ℝ≥0, ⨅ (_ : LipschitzWith K φ), K`. -/
noncomputable def elipConst (φ : C(I, ℝ)) : ℝ≥0∞ :=
  ⨅ (K : ℝ≥0) (_ : LipschitzWith K φ), (K : ℝ≥0∞)

theorem elipConst_def (φ : C(I, ℝ)) :
    elipConst φ = ⨅ (K : ℝ≥0) (_ : LipschitzWith K φ), (K : ℝ≥0∞) := rfl

/-- Predicate expressing that `φ : C(I, ℝ)` is Lipschitz continuous. -/
def IsLip (φ : C(I, ℝ)) : Prop := elipConst φ < ⊤

theorem isLip_def (φ : C(I, ℝ)) : IsLip φ ↔ elipConst φ < ⊤ := Iff.rfl

/-- Real-valued Lipschitz constant of `φ : C(I, ℝ)` (totalized to `0` when `elipConst φ = ⊤`). -/
noncomputable def lipConst (φ : C(I, ℝ)) : ℝ := (elipConst φ).toReal

theorem lipConst_def (φ : C(I, ℝ)) : lipConst φ = (elipConst φ).toReal := rfl

/-- Extended non-negative Lipschitz norm `‖φ‖₊ + elipConst φ` on `C(I, ℝ)`. -/
noncomputable def elipNorm (φ : C(I, ℝ)) : ℝ≥0∞ := (‖φ‖₊ : ℝ≥0∞) + elipConst φ

theorem elipNorm_def (φ : C(I, ℝ)) : elipNorm φ = (‖φ‖₊ : ℝ≥0∞) + elipConst φ := rfl

/-- Real-valued Lipschitz norm `‖φ‖ + lipConst φ` on `C(I, ℝ)`. -/
noncomputable def lipNorm (φ : C(I, ℝ)) : ℝ := ‖φ‖ + lipConst φ

theorem lipNorm_def (φ : C(I, ℝ)) : lipNorm φ = ‖φ‖ + lipConst φ := rfl

theorem lipConst_nonneg (φ : C(I, ℝ)) : 0 ≤ lipConst φ := ENNReal.toReal_nonneg

theorem lipNorm_nonneg (φ : C(I, ℝ)) : 0 ≤ lipNorm φ :=
  add_nonneg (norm_nonneg φ) (lipConst_nonneg φ)

theorem norm_le_lipNorm (φ : C(I, ℝ)) : ‖φ‖ ≤ lipNorm φ :=
  le_add_of_nonneg_right (lipConst_nonneg φ)

theorem lipConst_le_lipNorm (φ : C(I, ℝ)) : lipConst φ ≤ lipNorm φ :=
  le_add_of_nonneg_left (norm_nonneg φ)

theorem isLip_iff_exists_lipschitzWith (φ : C(I, ℝ)) :
    IsLip φ ↔ ∃ K : ℝ≥0, LipschitzWith K φ := by
  constructor
  · intro hφ
    by_contra hnone
    push Not at hnone
    exact hφ.ne (eq_top_iff.mpr (le_iInf₂ fun K hK ↦ False.elim (hnone K hK)))
  · rintro ⟨K, hK⟩
    exact (iInf₂_le K hK).trans_lt ENNReal.coe_lt_top

theorem lipschitzWith_of_forall_abs_sub_le {φ : C(I, ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y : I, |φ x - φ y| ≤ C * dist x y) : LipschitzWith ⟨C, hC⟩ φ :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by rw [Real.dist_eq]; exact h x y

private lemma nonneg_of_forall_abs_sub_le {φ : C(I, ℝ)} {C : ℝ}
    (h : ∀ x y : I, |φ x - φ y| ≤ C * dist x y) : 0 ≤ C := by
  have h01 := h 0 1
  have hd : dist (0 : I) (1 : I) = 1 := by simp [Subtype.dist_eq, Real.dist_eq]
  rw [hd, mul_one] at h01
  exact (abs_nonneg _).trans h01

theorem isLip_of_forall_abs_sub_le {φ : C(I, ℝ)} {C : ℝ}
    (h : ∀ x y : I, |φ x - φ y| ≤ C * dist x y) : IsLip φ :=
  (isLip_iff_exists_lipschitzWith φ).mpr
    ⟨⟨C, nonneg_of_forall_abs_sub_le h⟩, lipschitzWith_of_forall_abs_sub_le _ h⟩

theorem lipConst_le_of_forall_abs_sub_le {φ : C(I, ℝ)} {C : ℝ}
    (h : ∀ x y : I, |φ x - φ y| ≤ C * dist x y) : lipConst φ ≤ C := by
  have hC := nonneg_of_forall_abs_sub_le h
  let K : ℝ≥0 := ⟨C, hC⟩
  have helip : elipConst φ ≤ K := iInf₂_le K (lipschitzWith_of_forall_abs_sub_le hC h)
  exact ENNReal.toReal_mono ENNReal.coe_ne_top helip

theorem abs_sub_le_lipConst_mul_dist {φ : C(I, ℝ)} (hφ : IsLip φ) (x y : I) :
    |φ x - φ y| ≤ lipConst φ * dist x y := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hd : 0 < dist x y := dist_pos.mpr hxy
    have hle : ENNReal.ofReal (|φ x - φ y| / dist x y) ≤ elipConst φ := by
      refine le_iInf₂ fun K hK ↦ ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ hd, ← Real.dist_eq]
      exact hK.dist_le_mul x y
    exact (div_le_iff₀ hd).mp ((ENNReal.ofReal_le_iff_le_toReal hφ.ne).mp hle)

theorem lipschitzWith_lipConst {φ : C(I, ℝ)} (hφ : IsLip φ) :
    LipschitzWith ⟨lipConst φ, lipConst_nonneg φ⟩ φ :=
  lipschitzWith_of_forall_abs_sub_le (lipConst_nonneg φ) (abs_sub_le_lipConst_mul_dist hφ)

theorem elipConst_le_iff (φ : C(I, ℝ)) (K : ℝ≥0) :
    elipConst φ ≤ K ↔ LipschitzWith K φ := by
  constructor
  · intro hK
    have hφ : IsLip φ := hK.trans_lt ENNReal.coe_lt_top
    have hle : (⟨lipConst φ, lipConst_nonneg φ⟩ : ℝ≥0) ≤ K :=
      Subtype.mk_le_mk.mpr (ENNReal.toReal_mono ENNReal.coe_ne_top hK)
    exact (lipschitzWith_lipConst hφ).weaken hle
  · intro hK
    exact iInf₂_le K hK

theorem lipConst_le_iff {φ : C(I, ℝ)} (hφ : IsLip φ) (K : ℝ≥0) :
    lipConst φ ≤ K ↔ LipschitzWith K φ := by
  rw [← elipConst_le_iff φ K]
  refine ⟨fun hle ↦ ?_, fun hK ↦ ENNReal.toReal_mono ENNReal.coe_ne_top hK⟩
  calc elipConst φ = ENNReal.ofReal (lipConst φ) := (ENNReal.ofReal_toReal hφ.ne).symm
    _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal hle
    _ = K := ENNReal.ofReal_coe_nnreal

theorem elipNorm_eq_ofReal_lipNorm {φ : C(I, ℝ)} (hφ : IsLip φ) :
    elipNorm φ = ENNReal.ofReal (lipNorm φ) := by
  rw [elipNorm_def, lipNorm_def, lipConst_def,
    ENNReal.ofReal_add (norm_nonneg φ) ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_coe_nnreal (p := ‖φ‖₊), coe_nnNorm, ENNReal.ofReal_toReal hφ.ne]

theorem isLip_of_elipNorm_le {φ : C(I, ℝ)} {M : ℝ} (h : elipNorm φ ≤ ENNReal.ofReal M) :
    IsLip φ :=
  (le_add_self.trans h).trans_lt ENNReal.ofReal_lt_top

theorem elipNorm_le_ofReal_iff (φ : C(I, ℝ)) {M : ℝ} (hM : 0 ≤ M) :
    elipNorm φ ≤ ENNReal.ofReal M ↔ IsLip φ ∧ lipNorm φ ≤ M := by
  constructor
  · intro h
    have hφ := isLip_of_elipNorm_le h
    refine ⟨hφ, ?_⟩
    rw [elipNorm_eq_ofReal_lipNorm hφ] at h
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp h
  · rintro ⟨hφ, hle⟩
    rw [elipNorm_eq_ofReal_lipNorm hφ]
    exact ENNReal.ofReal_le_ofReal hle

theorem lipNorm_le_of_elipNorm_le {φ : C(I, ℝ)} {M : ℝ} (hM : 0 ≤ M)
    (h : elipNorm φ ≤ ENNReal.ofReal M) : lipNorm φ ≤ M :=
  ((elipNorm_le_ofReal_iff φ hM).mp h).2

end LipschitzNorm

section ParameterSpace

/-- Spectral-density parameter space `Θ = {φ ∈ C([0, 1], ℝ) : ‖φ‖_Lip ≤ M ∧ ∀ x, m ≤ φ x}`. -/
def ParamSpace (m M : ℝ) : Type :=
  {φ : C(I, ℝ) // elipNorm φ ≤ ENNReal.ofReal M ∧ ∀ x : I, m ≤ φ x}

@[ext]
theorem ParamSpace.ext {m M : ℝ} {φ ψ : ParamSpace m M} (h : φ.1 = ψ.1) : φ = ψ :=
  Subtype.ext h

noncomputable instance (m M : ℝ) : MetricSpace (ParamSpace m M) :=
  inferInstanceAs (MetricSpace {φ : C(I, ℝ) // elipNorm φ ≤ ENNReal.ofReal M ∧ ∀ x : I, m ≤ φ x})

noncomputable instance (m M : ℝ) : MeasurableSpace (ParamSpace m M) :=
  borel (ParamSpace m M)

instance (m M : ℝ) : BorelSpace (ParamSpace m M) :=
  ⟨rfl⟩

/-- Open supremum-norm ball `{φ ∈ ParamSpace m M | dist φ φ₀ < r}` in `ParamSpace m M`. -/
def ballParam (m M : ℝ) (φ₀ : ParamSpace m M) (r : ℝ) : Set (ParamSpace m M) :=
  {φ | dist φ φ₀ < r}

theorem ballParam_def (m M : ℝ) (φ₀ : ParamSpace m M) (r : ℝ) :
    ballParam m M φ₀ r = {φ | dist φ φ₀ < r} :=
  rfl

@[simp, grind =]
theorem mem_ballParam_iff {m M : ℝ} {φ₀ φ : ParamSpace m M} {r : ℝ} :
    φ ∈ ballParam m M φ₀ r ↔ dist φ φ₀ < r :=
  Iff.rfl

/-- Complement `{φ ∈ ParamSpace m M | r ≤ dist φ φ₀}` of an open sup-norm ball in `ParamSpace`. -/
def complBallParam (m M : ℝ) (φ₀ : ParamSpace m M) (r : ℝ) : Set (ParamSpace m M) :=
  (ballParam m M φ₀ r)ᶜ

theorem complBallParam_def (m M : ℝ) (φ₀ : ParamSpace m M) (r : ℝ) :
    complBallParam m M φ₀ r = (ballParam m M φ₀ r)ᶜ :=
  rfl

@[simp, grind =]
theorem mem_complBallParam_iff {m M : ℝ} {φ₀ φ : ParamSpace m M} {r : ℝ} :
    φ ∈ complBallParam m M φ₀ r ↔ r ≤ dist φ φ₀ := by
  rw [complBallParam_def, Set.mem_compl_iff, mem_ballParam_iff, not_lt]

private lemma continuous_eval_unitInterval (x : I) :
    Continuous (fun φ : C(I, ℝ) ↦ φ x) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun φ ψ ↦ by
    simpa using ContinuousMap.dist_apply_le_dist (f := φ) (g := ψ) x).continuous

private lemma isClosed_elipNorm_le (M : ℝ) :
    IsClosed {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M} := by
  by_cases hM : 0 ≤ M
  · have heq : {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M} =
        {φ : C(I, ℝ) | ‖φ‖ ≤ M} ∩
          ⋂ (x : I) (y : I), {φ : C(I, ℝ) | |φ x - φ y| ≤ (M - ‖φ‖) * dist x y} := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro h
        have hφ := isLip_of_elipNorm_le h
        have hnorm : ‖φ‖ ≤ M := (norm_le_lipNorm φ).trans (lipNorm_le_of_elipNorm_le hM h)
        refine ⟨hnorm, fun x y ↦ ?_⟩
        have hsub : lipConst φ ≤ M - ‖φ‖ := by
          linarith [lipNorm_def φ, lipNorm_le_of_elipNorm_le hM h]
        exact (abs_sub_le_lipConst_mul_dist hφ x y).trans
          (mul_le_mul_of_nonneg_right hsub dist_nonneg)
      · rintro ⟨hnorm, hlip⟩
        let K : ℝ≥0 := ⟨M - ‖φ‖, sub_nonneg.mpr hnorm⟩
        have helip : elipConst φ ≤ K := iInf₂_le K (lipschitzWith_of_forall_abs_sub_le K.2 hlip)
        rw [elipNorm_def]
        calc (‖φ‖₊ : ℝ≥0∞) + elipConst φ
            ≤ (‖φ‖₊ : ℝ≥0∞) + K := add_le_add_right helip _
          _ = ENNReal.ofReal ‖φ‖ + ENNReal.ofReal (M - ‖φ‖) := by
            rw [← ENNReal.ofReal_coe_nnreal (p := ‖φ‖₊), ← ENNReal.ofReal_coe_nnreal (p := K)]
            rfl
          _ = ENNReal.ofReal M := by
            rw [← ENNReal.ofReal_add (norm_nonneg φ) (sub_nonneg.mpr hnorm), add_sub_cancel]
    rw [heq]
    refine (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_le ?_ ?_)
    · exact ((continuous_eval_unitInterval x).sub (continuous_eval_unitInterval y)).abs
    · exact (continuous_const.sub continuous_norm).mul continuous_const
  · push Not at hM
    have heq : {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M} = {0} := by
      ext φ
      simp only [Set.mem_ofPred_eq, ENNReal.ofReal_of_nonpos hM.le, nonpos_iff_eq_zero,
        Set.mem_singleton_iff, elipNorm_def, add_eq_zero, ENNReal.coe_eq_zero, nnNorm_eq_zero]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
      rw [h, elipConst_def]
      exact le_antisymm (iInf₂_le (0 : ℝ≥0) (LipschitzWith.const 0)) bot_le
    rw [heq]
    exact isClosed_singleton

/-- Compactness of `ParamSpace m M` under the supremum metric (`Proposition 3.1`). -/
theorem proposition_3_1 (m M : ℝ) : CompactSpace (ParamSpace m M) := by
  let S : Set C(I, ℝ) := {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M ∧ ∀ x : I, m ≤ φ x}
  have hS_eq : S = {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M} ∩
      ⋂ x : I, {φ : C(I, ℝ) | m ≤ φ x} := by ext φ; simp [S]
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact (isClosed_elipNorm_le M).inter
      (isClosed_iInter fun x ↦ isClosed_le
        (continuous_const : Continuous fun _ : C(I, ℝ) ↦ m) (continuous_eval_unitInterval x))
  let B : ℝ := max M 0
  let K : ℝ≥0 := Real.toNNReal M
  have hM_le_K : ENNReal.ofReal M ≤ K := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (Real.le_coe_toNNReal M)
  have hS_bound : ∀ φ ∈ S, ∀ x : I, φ x ∈ Icc (-B) B := by
    rintro φ ⟨hMφ, _⟩ x
    have hnorm : (‖φ‖₊ : ℝ≥0∞) ≤ K := (le_self_add.trans hMφ).trans hM_le_K
    have hnorm_real : ‖φ‖ ≤ B := by
      have h1 : (‖φ‖₊ : ℝ) ≤ (K : ℝ) := NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hnorm)
      simpa [B, K] using h1
    have hx := (ContinuousMap.norm_coe_le_norm φ x).trans hnorm_real
    rw [Real.norm_eq_abs, abs_le] at hx
    exact hx
  have hS_lip : ∀ φ ∈ S, LipschitzWith K φ := by
    rintro φ ⟨hMφ, _⟩
    exact (elipConst_le_iff φ K).mp ((le_add_self.trans hMφ).trans hM_le_K)
  let e := ContinuousMap.isometryEquivBoundedOfCompact I ℝ
  have hA_closed : IsClosed (e '' S) := e.toHomeomorph.isClosed_image.mpr hS_closed
  have hA_compact : IsCompact (e '' S) := by
    refine BoundedContinuousFunction.arzela_ascoli₂ (Icc (-B) B) isCompact_Icc (e '' S) hA_closed
      ?_ ?_
    · rintro g x ⟨φ, hφ, hg⟩; rw [← hg]; exact hS_bound φ hφ x
    · intro x₀
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      refine ⟨ε / ((K : ℝ) + 1), div_pos hε (by positivity), fun x hxy g ↦ ?_⟩
      rcases g.2 with ⟨φ, hφ, hg⟩
      rw [← hg]
      calc dist (e φ x₀) (e φ x) = dist (φ x₀) (φ x) := rfl
        _ ≤ (K : ℝ) * dist x₀ x := (hS_lip φ hφ).dist_le_mul x₀ x
        _ = (K : ℝ) * dist x x₀ := by rw [dist_comm]
        _ ≤ (K : ℝ) * (ε / ((K : ℝ) + 1)) := mul_le_mul_of_nonneg_left hxy.le K.coe_nonneg
        _ < ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one (K : ℝ)) (div_pos hε (by positivity))
        _ = ε := mul_div_cancel₀ ε (by positivity)
  have hS_compact : IsCompact S := by
    rw [← e.symm_image_image S]
    exact hA_compact.image e.symm.continuous
  exact isCompact_iff_compactSpace.mp hS_compact

/-- Nonemptiness of `ParamSpace m M` whenever `0 ≤ m ≤ M`. -/
theorem nonempty_paramSpace {m M : ℝ} (hm : 0 ≤ m) (hmM : m ≤ M) :
    Nonempty (ParamSpace m M) := by
  refine ⟨⟨ContinuousMap.const I m, ?_, fun _ ↦ le_rfl⟩⟩
  have helip0 : elipConst (ContinuousMap.const I m) = 0 :=
    le_antisymm (iInf₂_le (0 : ℝ≥0) (LipschitzWith.const m)) bot_le
  have hnorm : ‖ContinuousMap.const I m‖ ≤ m :=
    ContinuousMap.norm_le _ hm |>.mpr fun _ ↦ by simp [Real.norm_eq_abs, abs_of_nonneg hm]
  rw [elipNorm_def, helip0, add_zero]
  calc (‖ContinuousMap.const I m‖₊ : ℝ≥0∞)
      = ENNReal.ofReal ‖ContinuousMap.const I m‖ := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal m := ENNReal.ofReal_le_ofReal hnorm
    _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hmM

end ParameterSpace

/-! ### Lipschitz Calculus (`Proposition B.1`) -/

section LipschitzCalculus

/-- Reciprocal of a nowhere-vanishing continuous function on `[0, 1]` (totalized to `0`). -/
noncomputable def invC (f : C(I, ℝ)) : C(I, ℝ) := by
  classical
  exact if h : ∀ x : I, f x ≠ 0 then ⟨fun x ↦ (f x)⁻¹, f.continuous.inv₀ h⟩ else 0

theorem invC_def (f : C(I, ℝ)) :
    invC f = by classical exact if h : ∀ x : I, f x ≠ 0 then
      ⟨fun x ↦ (f x)⁻¹, f.continuous.inv₀ h⟩ else 0 :=
  rfl

@[simp, grind =]
theorem invC_apply {f : C(I, ℝ)} (hf : ∀ x : I, f x ≠ 0) (x : I) :
    invC f x = (f x)⁻¹ := by
  classical
  rw [invC_def, dite_eq_left hf]
  rfl

theorem invC_pos {f : C(I, ℝ)} (hpos : ∀ x : I, 0 < f x) (x : I) : 0 < invC f x := by
  rw [invC_apply fun y ↦ (hpos y).ne']
  exact inv_pos.mpr (hpos x)

/-- Real power `x ↦ (f x) ^ δ` on `C(I, ℝ)` when `f` is nowhere zero or `0 ≤ δ`. -/
noncomputable def rpowC (f : C(I, ℝ)) (δ : ℝ) : C(I, ℝ) := by
  classical
  exact if h : (∀ x : I, f x ≠ 0) ∨ 0 ≤ δ then
    ⟨fun x ↦ (f x) ^ δ, f.continuous.rpow_const fun x ↦ h.imp (fun hf ↦ hf x) id⟩
  else 0

theorem rpowC_def (f : C(I, ℝ)) (δ : ℝ) :
    rpowC f δ = by classical exact if h : (∀ x : I, f x ≠ 0) ∨ 0 ≤ δ then
      ⟨fun x ↦ (f x) ^ δ, f.continuous.rpow_const fun x ↦ h.imp (fun hf ↦ hf x) id⟩
    else 0 :=
  rfl

@[simp, grind =]
theorem rpowC_apply_of_pos {f : C(I, ℝ)} (hpos : ∀ x : I, 0 < f x) (δ : ℝ) (x : I) :
    rpowC f δ x = (f x) ^ δ := by
  classical
  rw [rpowC_def, dite_eq_left (Or.inl fun y ↦ (hpos y).ne')]
  rfl

@[simp, grind =]
theorem rpowC_apply_of_nonneg (f : C(I, ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) (x : I) :
    rpowC f δ x = (f x) ^ δ := by
  classical
  rw [rpowC_def, dite_eq_left (Or.inr hδ)]
  rfl

theorem rpowC_pos {f : C(I, ℝ)} (hpos : ∀ x : I, 0 < f x) (δ : ℝ) (x : I) :
    0 < rpowC f δ x := by
  rw [rpowC_apply_of_pos hpos]
  exact Real.rpow_pos_of_pos (hpos x) δ

private lemma exists_min_on_unitInterval {f : C(I, ℝ)} (hpos : ∀ x : I, 0 < f x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : I, c ≤ f x := by
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty f.continuous.continuousOn
  exact ⟨f x₀, hpos x₀, fun x ↦ hx₀ (Set.mem_univ x)⟩

/-- Reciprocal of a strictly positive Lipschitz function on `[0, 1]` is Lipschitz
(`Proposition B.1(a)`). -/
theorem proposition_B_1_a_inv {f : C(I, ℝ)} (hf : IsLip f) (hpos : ∀ x : I, 0 < f x) :
    IsLip (invC f) := by
  obtain ⟨c, hc, hcf⟩ := exists_min_on_unitInterval hpos
  have hne : ∀ x : I, f x ≠ 0 := fun x ↦ (hpos x).ne'
  refine isLip_of_forall_abs_sub_le (C := lipConst f / c ^ 2) fun x y ↦ ?_
  rw [invC_apply hne, invC_apply hne, inv_sub_inv (hne x) (hne y), abs_div,
    abs_of_pos (mul_pos (hpos x) (hpos y))]
  have hden : c ^ 2 ≤ f x * f y := by rw [sq]; exact mul_le_mul (hcf x) (hcf y) hc.le (hpos x).le
  have hnum : |f y - f x| ≤ lipConst f * dist x y := by
    rw [abs_sub_comm]; exact abs_sub_le_lipConst_mul_dist hf x y
  calc |f y - f x| / (f x * f y)
      ≤ |f y - f x| / c ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hc) hden
    _ ≤ (lipConst f * dist x y) / c ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg c)
    _ = (lipConst f / c ^ 2) * dist x y := by ring

/-- Fractional power `f ^ δ` (`0 ≤ δ ≤ 1`) of a strictly positive Lipschitz function on `[0, 1]`
is Lipschitz (`Proposition B.1(a)`). -/
theorem proposition_B_1_a_rpow {f : C(I, ℝ)} (hf : IsLip f) (hpos : ∀ x : I, 0 < f x)
    {δ : ℝ} (hδ : 0 ≤ δ ∧ δ ≤ 1) : IsLip (rpowC f δ) := by
  obtain ⟨c, hc, hcf⟩ := exists_min_on_unitInterval hpos
  refine isLip_of_forall_abs_sub_le (C := δ * c ^ (δ - 1) * lipConst f) fun x y ↦ ?_
  rw [rpowC_apply_of_pos hpos, rpowC_apply_of_pos hpos]
  have hmvt : |(f x) ^ δ - (f y) ^ δ| ≤ (δ * c ^ (δ - 1)) * |f x - f y| := by
    simpa only [Real.norm_eq_abs] using (convex_Ici c).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ ↦ t ^ δ) (f' := fun t : ℝ ↦ δ * t ^ (δ - 1))
      (fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl (hc.trans_le ht).ne')).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hδ.1,
          abs_of_nonneg (Real.rpow_nonneg (hc.trans_le ht).le _)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hc ht (sub_nonpos.mpr hδ.2)) hδ.1)
      (hcf y) (hcf x)
  calc |(f x) ^ δ - (f y) ^ δ|
      ≤ (δ * c ^ (δ - 1)) * |f x - f y| := hmvt
    _ ≤ (δ * c ^ (δ - 1)) * (lipConst f * dist x y) :=
      mul_le_mul_of_nonneg_left (abs_sub_le_lipConst_mul_dist hf x y)
        (mul_nonneg hδ.1 (Real.rpow_nonneg hc.le _))
    _ = (δ * c ^ (δ - 1) * lipConst f) * dist x y := by ring

/-- Submultiplicativity of `lipNorm` on `C(I, ℝ)` (`Proposition B.1(b)`). -/
theorem proposition_B_1_b {f g : C(I, ℝ)} (hf : IsLip f) (hg : IsLip g) :
    IsLip (f * g) ∧ lipNorm (f * g) ≤ lipNorm f * lipNorm g := by
  have hmul_lip : ∀ x y : I,
      |(f * g) x - (f * g) y| ≤ (‖f‖ * lipConst g + lipConst f * ‖g‖) * dist x y := by
    intro x y
    have hfx : |f x| ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f x
    have hgy : |g y| ≤ ‖g‖ := ContinuousMap.norm_coe_le_norm g y
    calc |(f * g) x - (f * g) y|
        = |f x * (g x - g y) + (f x - f y) * g y| := by simp only [ContinuousMap.mul_apply]; ring_nf
      _ ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
      _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by rw [abs_mul, abs_mul]
      _ ≤ ‖f‖ * (lipConst g * dist x y) + (lipConst f * dist x y) * ‖g‖ :=
        add_le_add
          (mul_le_mul hfx (abs_sub_le_lipConst_mul_dist hg x y) (abs_nonneg _) (norm_nonneg f))
          (mul_le_mul (abs_sub_le_lipConst_mul_dist hf x y) hgy (abs_nonneg _)
            (mul_nonneg (lipConst_nonneg f) dist_nonneg))
      _ = (‖f‖ * lipConst g + lipConst f * ‖g‖) * dist x y := by ring
  refine ⟨isLip_of_forall_abs_sub_le hmul_lip, ?_⟩
  have hlc : lipConst (f * g) ≤ ‖f‖ * lipConst g + lipConst f * ‖g‖ :=
    lipConst_le_of_forall_abs_sub_le hmul_lip
  have hnorm : ‖f * g‖ ≤ ‖f‖ * ‖g‖ := ContinuousMap.norm_le _ (by positivity) |>.mpr fun x ↦ by
    simpa [ContinuousMap.mul_apply, Real.norm_eq_abs, abs_mul] using
      mul_le_mul (ContinuousMap.norm_coe_le_norm f x) (ContinuousMap.norm_coe_le_norm g x)
        (abs_nonneg _) (norm_nonneg f)
  rw [lipNorm_def, lipNorm_def, lipNorm_def]
  nlinarith [lipConst_nonneg f, lipConst_nonneg g]

theorem lipNorm_one_eq_one : lipNorm (1 : C(I, ℝ)) = 1 := by
  have hnorm : ‖(1 : C(I, ℝ))‖ = 1 := by
    refine le_antisymm (ContinuousMap.norm_le _ zero_le_one |>.mpr fun _ ↦ by simp) ?_
    simp
  have hlip : lipConst (1 : C(I, ℝ)) = 0 :=
    le_antisymm (lipConst_le_of_forall_abs_sub_le fun _ _ ↦ by simp) (lipConst_nonneg _)
  rw [lipNorm_def, hnorm, hlip, add_zero]

/-- Canonical projection of `ℝ` onto `[0, 1]` (`Set.projIcc 0 1 zero_le_one`). -/
noncomputable def projUnit (t : ℝ) : I :=
  Set.projIcc 0 1 zero_le_one t

theorem projUnit_def (t : ℝ) : projUnit t = Set.projIcc 0 1 zero_le_one t := rfl

@[simp, grind =]
theorem projUnit_coe (x : I) : projUnit (x : ℝ) = x := Set.projIcc_of_mem zero_le_one x.2

theorem projUnit_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : projUnit t = ⟨t, ht⟩ :=
  Set.projIcc_of_mem zero_le_one ht

theorem coe_projUnit_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (projUnit t : ℝ) = t := by
  simp [projUnit_of_mem ht]

theorem continuous_projUnit : Continuous projUnit := continuous_projIcc (h := zero_le_one)

theorem lipConst_le_of_hasDerivWithinAt_bound {f : C(I, ℝ)} {f' : ℝ → ℝ} {D : ℝ} (_hD : 0 ≤ D)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ f (projUnit t)) (f' x) (Icc 0 1) x)
    (hbound : ∀ x ∈ Icc (0 : ℝ) 1, |f' x| ≤ D) : IsLip f ∧ lipConst f ≤ D := by
  have hlip : ∀ x y : I, |f x - f y| ≤ D * dist x y := by
    intro x y
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hf (fun z hz ↦ by simpa only [Real.norm_eq_abs] using hbound z hz) y.2 x.2
    simpa [Subtype.dist_eq, Real.dist_eq] using hmvt
  exact ⟨isLip_of_forall_abs_sub_le hlip, lipConst_le_of_forall_abs_sub_le hlip⟩

theorem lipConst_le_of_hasDerivAt_bound {f : C(I, ℝ)} {F F' : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hF : ∀ x : I, f x = F x)
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt F (F' x) x)
    (hbound : ∀ x ∈ Icc (0 : ℝ) 1, |F' x| ≤ D) : IsLip f ∧ lipConst f ≤ D := by
  refine lipConst_le_of_hasDerivWithinAt_bound hD (fun x hx ↦ ?_) hbound
  refine (hderiv x hx).hasDerivWithinAt.congr_of_mem (fun t ht ↦ ?_) hx
  rw [hF (projUnit t), coe_projUnit_of_mem ht]

theorem lipNorm_le_of_deriv_bound {f f' : C(I, ℝ)}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ f (projUnit t)) (f' (projUnit x)) (Icc 0 1) x) :
    lipNorm f ≤ ‖f‖ + ‖f'‖ := by
  have hlc := (lipConst_le_of_hasDerivWithinAt_bound (norm_nonneg f') hf fun x _ ↦
    ContinuousMap.norm_coe_le_norm f' (projUnit x)).2
  rw [lipNorm_def]
  exact add_le_add_right hlc ‖f‖

/-- MVT Lipschitz-norm bound for differences of continuously differentiable functions
on `[0, 1]`. -/
theorem lipNorm_sub_le_of_deriv_bound {f g f' g' : C(I, ℝ)}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ f (projUnit t)) (f' (projUnit x)) (Icc 0 1) x)
    (hg : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ g (projUnit t)) (g' (projUnit x)) (Icc 0 1) x) :
    lipNorm (f - g) ≤ ‖f - g‖ + ‖f' - g'‖ :=
  lipNorm_le_of_deriv_bound (f := f - g) (f' := f' - g') fun x hx ↦
    (hf x hx).sub (hg x hx)

end LipschitzCalculus

/-! ### Bernstein--Beta Polynomials and Kantorovich Approximation (`Propositions B.2 & B.3`) -/

section BernsteinBetaPoly

/-- Real-valued Bernstein--Beta polynomial
`b(x; n, w) = ∑ j, w j * β(x; j + 1, n - j)` on `ℝ`. -/
noncomputable def bernsteinBetaPolyReal (n : ℕ) (w : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin n, w j * ProbabilityTheory.bernsteinBetaPDFReal (n - 1) j x

theorem bernsteinBetaPolyReal_def (n : ℕ) (w : Fin n → ℝ) (x : ℝ) :
    bernsteinBetaPolyReal n w x =
      ∑ j : Fin n, w j * ProbabilityTheory.bernsteinBetaPDFReal (n - 1) j x := rfl

lemma continuous_bernsteinBetaPoly_aux (n : ℕ) (w : Fin n → ℝ) :
    Continuous fun x : I ↦
      ∑ j : Fin n, w j * ProbabilityTheory.bernsteinBetaPDFReal (n - 1) j x := by
  refine Finset.univ.induction_on (by simp [continuous_const]) fun j s hj ih ↦ ?_
  simp only [Finset.sum_insert hj]
  exact (continuous_const.mul
    ((ProbabilityTheory.contDiff_bernsteinBetaPDFReal (n - 1) j 0).continuous.comp
      continuous_subtype_val)).add ih

/-- General `n`-th order Bernstein--Beta polynomial `b(·; n, w)` as an element of `C(I, ℝ)`. -/
noncomputable def bernsteinBetaPoly (n : ℕ) (w : Fin n → ℝ) : C(I, ℝ) where
  toFun x := bernsteinBetaPolyReal n w x
  continuous_toFun := continuous_bernsteinBetaPoly_aux n w

theorem bernsteinBetaPoly_def (n : ℕ) (w : Fin n → ℝ) :
    bernsteinBetaPoly n w =
      ⟨fun x ↦ ∑ j : Fin n, w j * ProbabilityTheory.bernsteinBetaPDFReal (n - 1) j x,
        continuous_bernsteinBetaPoly_aux n w⟩ :=
  rfl

@[simp, grind =]
theorem bernsteinBetaPoly_apply (n : ℕ) (w : Fin n → ℝ) (x : I) :
    bernsteinBetaPoly n w x =
      ∑ j : Fin n, w j * ProbabilityTheory.bernsteinBetaPDFReal (n - 1) j x :=
  rfl

/-- Bridge expressing `bernsteinBetaPoly n w` via `ProbabilityTheory.betaPDFReal` on `(0, 1)`. -/
theorem bernsteinBetaPoly_eq_betaPDFReal {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℝ) {x : I}
    (hx : (x : ℝ) ∈ Ioo (0 : ℝ) 1) :
    bernsteinBetaPoly n w x =
      ∑ j : Fin n,
        w j * ProbabilityTheory.betaPDFReal ((j : ℝ) + 1) ((n : ℝ) - ((j : ℝ) + 1) + 1) x := by
  rw [bernsteinBetaPoly_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjm : (j : ℕ) ≤ n - 1 := Nat.le_pred_of_lt j.isLt
  rw [ProbabilityTheory.bernsteinBetaPDFReal_eq_betaPDFReal hjm hx, Nat.cast_pred hn]
  congr 2; ring

private lemma bernsteinBetaPDFReal_pred_eq_bernstein {n : ℕ} (hn : 1 ≤ n) (j : Fin n) (x : I) :
    ProbabilityTheory.bernsteinBetaPDFReal (n - 1) j x = (n : ℝ) * bernstein (n - 1) j x := by
  rw [ProbabilityTheory.bernsteinBetaPDFReal_coe_unitInterval, Nat.cast_pred hn, sub_add_cancel]

private lemma sum_univ_bernsteinBetaPDFReal_pred {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ∑ j : Fin n, ProbabilityTheory.bernsteinBetaPDFReal (n - 1) j t = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using ProbabilityTheory.sum_univ_bernsteinBetaPDFReal m t

theorem norm_bernsteinBetaPoly_le {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℝ) {B : ℝ}
    (hB : ∀ j, |w j| ≤ B) : ‖bernsteinBetaPoly n w‖ ≤ (n : ℝ) * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ⟨0, hn⟩)
  refine ContinuousMap.norm_le _ (mul_nonneg (Nat.cast_nonneg n) hB0) |>.mpr fun x ↦ ?_
  rw [Real.norm_eq_abs, bernsteinBetaPoly_apply]
  calc |∑ j : Fin n, w j * ProbabilityTheory.bernsteinBetaPDFReal (n - 1) j x|
      ≤ ∑ j : Fin n, |w j * ProbabilityTheory.bernsteinBetaPDFReal (n - 1) j x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |w j| * ProbabilityTheory.bernsteinBetaPDFReal (n - 1) j x :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (ProbabilityTheory.bernsteinBetaPDFReal_nonneg _ _ x.2)]
    _ ≤ ∑ j : Fin n, B * ProbabilityTheory.bernsteinBetaPDFReal (n - 1) j x :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hB j)
          (ProbabilityTheory.bernsteinBetaPDFReal_nonneg _ _ x.2)
    _ = (n : ℝ) * B := by rw [← Finset.mul_sum, sum_univ_bernsteinBetaPDFReal_pred hn, mul_comm]

/-- Uniform sup-norm bound on `bernsteinBetaPoly n w` (`Proposition B.2(a)`). -/
theorem proposition_B_2_a {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℝ) :
    ‖bernsteinBetaPoly n w‖ ≤ (n : ℝ) * (⨆ j : Fin n, |w j|) :=
  norm_bernsteinBetaPoly_le hn w fun j ↦
    le_ciSup (Finite.bddAbove_range (fun j : Fin n ↦ |w j|)) j

lemma continuous_bernsteinBetaPolyDeriv_aux (n : ℕ) (w : Fin n → ℝ) :
    Continuous fun x : I ↦ (n : ℝ) * ∑ k : Fin (n - 1),
      (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩) *
        ProbabilityTheory.bernsteinBetaPDFReal (n - 2) k x := by
  refine continuous_const.mul ?_
  refine Finset.univ.induction_on (by simp [continuous_const]) fun k s hk ih ↦ ?_
  simp only [Finset.sum_insert hk]
  exact (continuous_const.mul
    ((ProbabilityTheory.contDiff_bernsteinBetaPDFReal (n - 2) k 0).continuous.comp
      continuous_subtype_val)).add ih

/-- Derivative of `bernsteinBetaPoly n w` on `[0, 1]`. -/
noncomputable def bernsteinBetaPolyDeriv (n : ℕ) (w : Fin n → ℝ) : C(I, ℝ) where
  toFun x := (n : ℝ) * ∑ k : Fin (n - 1),
    (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩) *
      ProbabilityTheory.bernsteinBetaPDFReal (n - 2) k x
  continuous_toFun := continuous_bernsteinBetaPolyDeriv_aux n w

@[simp, grind =]
theorem bernsteinBetaPolyDeriv_apply (n : ℕ) (w : Fin n → ℝ) (x : I) :
    bernsteinBetaPolyDeriv n w x = (n : ℝ) * ∑ k : Fin (n - 1),
      (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩) *
        ProbabilityTheory.bernsteinBetaPDFReal (n - 2) k x :=
  rfl

private lemma hasDerivAt_bernsteinBetaPolyReal (n : ℕ) (w : Fin n → ℝ) (x : ℝ) :
    HasDerivAt (bernsteinBetaPolyReal n w)
      ((n : ℝ) * ∑ k : Fin (n - 1),
        (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩) *
          ProbabilityTheory.bernsteinBetaPDFReal (n - 2) k x) x := by
  rcases n with _ | _ | m
  · have hfn : bernsteinBetaPolyReal 0 w = fun _ ↦ 0 := by ext y; simp [bernsteinBetaPolyReal_def]
    rw [hfn]; simpa using hasDerivAt_const x (0 : ℝ)
  · have hfn : bernsteinBetaPolyReal 1 w = fun _ ↦ w 0 := by
      ext y
      rw [bernsteinBetaPolyReal_def, Fin.sum_univ_one]
      simp
    rw [hfn]
    refine (hasDerivAt_const x (w 0)).congr_deriv ?_
    have hempty : (Finset.univ : Finset (Fin (0 + 1 - 1))) = ∅ := rfl
    rw [hempty, Finset.sum_empty, mul_zero]
  · have hfn : bernsteinBetaPolyReal (m + 2) w = fun y ↦
        ∑ j : Fin (m + 2), w j * ProbabilityTheory.bernsteinBetaPDFReal (m + 1) j y := rfl
    rw [hfn]
    refine (HasDerivAt.fun_sum fun (j : Fin (m + 2)) _ ↦
      (ProbabilityTheory.hasDerivAt_bernsteinBetaPDFReal (m + 1) j x).const_mul (w j)).congr_deriv
      ?_
    rw [Fin.sum_univ_succ]
    simp only [Nat.add_sub_cancel, bernsteinPolynomial.derivative_zero,
      bernsteinPolynomial.derivative_succ, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_add, Polynomial.eval_natCast, Polynomial.eval_one, Polynomial.eval_sub,
      Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hsplit : (∑ k : Fin (m + 1), w k.succ * (((m : ℝ) + 1 + 1) *
        (((m : ℝ) + 1) * ((bernsteinPolynomial ℝ m k.1).eval x -
          (bernsteinPolynomial ℝ m (k.1 + 1)).eval x)))) =
        (∑ k : Fin (m + 1), w k.succ * (((m : ℝ) + 2) *
          ProbabilityTheory.bernsteinBetaPDFReal m k.1 x)) -
        (∑ k : Fin (m + 1), w k.succ * (((m : ℝ) + 2) *
          ProbabilityTheory.bernsteinBetaPDFReal m (k.1 + 1) x)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ProbabilityTheory.bernsteinBetaPDFReal_eq_mul_eval_bernsteinPolynomial,
        ProbabilityTheory.bernsteinBetaPDFReal_eq_mul_eval_bernsteinPolynomial]
      ring
    rw [hsplit]
    have hshift : (∑ k : Fin (m + 1), w k.succ * (((m : ℝ) + 2) *
        ProbabilityTheory.bernsteinBetaPDFReal m (k.1 + 1) x)) =
        (∑ k : Fin (m + 1), w k.castSucc * (((m : ℝ) + 2) *
          ProbabilityTheory.bernsteinBetaPDFReal m k.1 x)) -
        w 0 * (((m : ℝ) + 2) * ProbabilityTheory.bernsteinBetaPDFReal m 0 x) := by
      conv_lhs => rw [Fin.sum_univ_castSucc]
      conv_rhs => arg 1; rw [Fin.sum_univ_succ]
      have hlast : ProbabilityTheory.bernsteinBetaPDFReal m (m + 1) x = 0 :=
        ProbabilityTheory.bernsteinBetaPDFReal_of_lt (Nat.lt_succ_self m) x
      simp only [Fin.val_last, hlast, mul_zero, add_zero, Fin.val_zero, Fin.val_succ,
        Fin.val_castSucc, Fin.castSucc_zero, Fin.succ_castSucc]
      exact (add_sub_cancel_left _ _).symm
    rw [hshift, ProbabilityTheory.bernsteinBetaPDFReal_eq_mul_eval_bernsteinPolynomial m 0 x]
    have hsub : (∑ k : Fin (m + 1), (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩) *
        ProbabilityTheory.bernsteinBetaPDFReal m k.1 x) =
        (∑ k : Fin (m + 1), w k.succ * ProbabilityTheory.bernsteinBetaPDFReal m k.1 x) -
        (∑ k : Fin (m + 1), w k.castSucc * ProbabilityTheory.bernsteinBetaPDFReal m k.1 x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (w k.succ - w k.castSucc) * ProbabilityTheory.bernsteinBetaPDFReal m k.1 x = _
      ring
    have hS₁ : (∑ k : Fin (m + 1), w k.succ * (((m : ℝ) + 2) *
        ProbabilityTheory.bernsteinBetaPDFReal m k.1 x)) = ((m : ℝ) + 2) *
        ∑ k : Fin (m + 1), w k.succ * ProbabilityTheory.bernsteinBetaPDFReal m k.1 x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hS₂ : (∑ k : Fin (m + 1), w k.castSucc * (((m : ℝ) + 2) *
        ProbabilityTheory.bernsteinBetaPDFReal m k.1 x)) = ((m : ℝ) + 2) *
        ∑ k : Fin (m + 1), w k.castSucc * ProbabilityTheory.bernsteinBetaPDFReal m k.1 x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    change _ = ((m : ℝ) + 1 + 1) * ∑ k : Fin (m + 1),
      (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩) *
        ProbabilityTheory.bernsteinBetaPDFReal m k.1 x
    rw [hS₁, hS₂, hsub]
    ring

private lemma abs_deriv_bernsteinBetaPolyReal_le {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℝ) {D : ℝ}
    (hD : ∀ k : Fin (n - 1), |w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩| ≤ D)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |(n : ℝ) * ∑ k : Fin (n - 1), (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩) *
      ProbabilityTheory.bernsteinBetaPDFReal (n - 2) k x| ≤ (n : ℝ) * ((n : ℝ) - 1) * D := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hn1 : 1 ≤ n - 1 := by omega
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc (n : ℝ) * |∑ k : Fin (n - 1), (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩) *
            ProbabilityTheory.bernsteinBetaPDFReal (n - 2) k x|
        ≤ (n : ℝ) * ∑ k : Fin (n - 1),
            |(w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩) *
              ProbabilityTheory.bernsteinBetaPDFReal (n - 2) k x| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg n)
      _ ≤ (n : ℝ) * ∑ k : Fin (n - 1),
            D * ProbabilityTheory.bernsteinBetaPDFReal (n - 2) k x := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (Nat.cast_nonneg n)
          rw [abs_mul, abs_of_nonneg (ProbabilityTheory.bernsteinBetaPDFReal_nonneg _ _ hx)]
          exact mul_le_mul_of_nonneg_right (hD k)
            (ProbabilityTheory.bernsteinBetaPDFReal_nonneg _ _ hx)
      _ = (n : ℝ) * ((n : ℝ) - 1) * D := by
          rw [← Finset.mul_sum,
            show ∑ k : Fin (n - 1), ProbabilityTheory.bernsteinBetaPDFReal (n - 2) k x =
              ((n - 1 : ℕ) : ℝ) from sum_univ_bernsteinBetaPDFReal_pred hn1 x,
            Nat.cast_pred hn]
          ring

theorem lipConst_bernsteinBetaPoly_le {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℝ) {D : ℝ}
    (hD : ∀ k : Fin (n - 1), |w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩| ≤ D) :
    lipConst (bernsteinBetaPoly n w) ≤ (n : ℝ) * ((n : ℝ) - 1) * D := by
  have hD0 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * D := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp
    · have h0 : 0 ≤ D := (abs_nonneg _).trans (hD ⟨0, by omega⟩)
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
      positivity
  exact (lipConst_le_of_hasDerivAt_bound hD0 (fun _ ↦ rfl)
    (fun x _ ↦ hasDerivAt_bernsteinBetaPolyReal n w x)
    fun _ hx ↦ abs_deriv_bernsteinBetaPolyReal_le hn w hD hx).2

/-- Lipschitz constant bound `L(b(·; n, w)) ≤ 2 n^2 max_j |w_j|` (`Proposition B.2(b)`). -/
theorem proposition_B_2_b {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℝ) :
    lipConst (bernsteinBetaPoly n w) ≤ 2 * (n : ℝ) ^ 2 * (⨆ j : Fin n, |w j|) := by
  let M : ℝ := ⨆ j : Fin n, |w j|
  have hM0 : 0 ≤ M := (abs_nonneg (w ⟨0, hn⟩)).trans
    (le_ciSup (Finite.bddAbove_range (fun j : Fin n ↦ |w j|)) ⟨0, hn⟩)
  have hdiff : ∀ k : Fin (n - 1), |w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩| ≤ 2 * M := fun k ↦
    (abs_sub _ _).trans (by
      linarith [le_ciSup (Finite.bddAbove_range (fun j : Fin n ↦ |w j|))
          (⟨k.1 + 1, by omega⟩ : Fin n),
        le_ciSup (Finite.bddAbove_range (fun j : Fin n ↦ |w j|))
          (⟨k.1, by omega⟩ : Fin n)])
  have h1 := lipConst_bernsteinBetaPoly_le hn w hdiff
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn_le : (n : ℝ) - 1 ≤ n := sub_le_self _ zero_le_one
  calc lipConst (bernsteinBetaPoly n w)
      ≤ (n : ℝ) * ((n : ℝ) - 1) * (2 * M) := h1
    _ ≤ (n : ℝ) * (n : ℝ) * (2 * M) := by gcongr
    _ = 2 * (n : ℝ) ^ 2 * M := by ring

theorem isLip_bernsteinBetaPoly (n : ℕ) (w : Fin n → ℝ) : IsLip (bernsteinBetaPoly n w) := by
  rcases eq_zero_or_pos n with rfl | hn
  · exact isLip_of_forall_abs_sub_le (C := 0) fun _ _ ↦ by simp
  · let M : ℝ := ⨆ j : Fin n, |w j|
    have hM0 : 0 ≤ M := (abs_nonneg (w ⟨0, hn⟩)).trans
      (le_ciSup (Finite.bddAbove_range (fun j : Fin n ↦ |w j|)) ⟨0, hn⟩)
    have hdiff : ∀ k : Fin (n - 1), |w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩| ≤ 2 * M :=
      fun k ↦ (abs_sub _ _).trans (by
        linarith [le_ciSup (Finite.bddAbove_range (fun j : Fin n ↦ |w j|))
            (⟨k.1 + 1, by omega⟩ : Fin n),
          le_ciSup (Finite.bddAbove_range (fun j : Fin n ↦ |w j|))
            (⟨k.1, by omega⟩ : Fin n)])
    refine (lipConst_le_of_hasDerivAt_bound (D := 2 * (n : ℝ) ^ 2 * M) (by positivity)
      (fun _ ↦ rfl) (fun x _ ↦ hasDerivAt_bernsteinBetaPolyReal n w x) fun x hx ↦ ?_).1
    refine (abs_deriv_bernsteinBetaPolyReal_le hn w hdiff hx).trans ?_
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hn_le : (n : ℝ) - 1 ≤ n := sub_le_self _ zero_le_one
    nlinarith

end BernsteinBetaPoly

section KantorovichApproximation

/-- Cumulative integral `F(x) = ∫ t in 0..x, f(projUnit t)` associated with `f : C(I, ℝ)`. -/
noncomputable def kantorovichCDF (f : C(I, ℝ)) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, f (projUnit t)

theorem kantorovichCDF_def (f : C(I, ℝ)) (x : ℝ) :
    kantorovichCDF f x = ∫ t in (0 : ℝ)..x, f (projUnit t) := rfl

@[simp, grind =]
theorem kantorovichCDF_apply (f : C(I, ℝ)) (x : ℝ) :
    kantorovichCDF f x = ∫ t in (0 : ℝ)..x, f (projUnit t) := rfl

/-- Kantorovich Bernstein weights `w_j = ∫ t in (j/n)..((j+1)/n), f(projUnit t)` for `j : Fin n`. -/
noncomputable def kantorovichWeights (f : C(I, ℝ)) (n : ℕ) : Fin n → ℝ :=
  fun j ↦ ∫ t in ((j : ℝ) / n)..(((j : ℝ) + 1) / n), f (projUnit t)

theorem kantorovichWeights_def (f : C(I, ℝ)) (n : ℕ) :
    kantorovichWeights f n =
      fun j : Fin n ↦ ∫ t in ((j : ℝ) / n)..(((j : ℝ) + 1) / n), f (projUnit t) := rfl

@[simp, grind =]
theorem kantorovichWeights_apply (f : C(I, ℝ)) (n : ℕ) (j : Fin n) :
    kantorovichWeights f n j = ∫ t in ((j : ℝ) / n)..(((j : ℝ) + 1) / n), f (projUnit t) := rfl

theorem kantorovichWeights_eq_sub_kantorovichCDF (f : C(I, ℝ)) (n : ℕ) (j : Fin n) :
    kantorovichWeights f n j =
      kantorovichCDF f (((j : ℝ) + 1) / n) - kantorovichCDF f ((j : ℝ) / n) := by
  have hc : Continuous (fun t : ℝ ↦ f (projUnit t)) := f.continuous.comp continuous_projUnit
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 ((j : ℝ) / n))
    (hc.intervalIntegrable (μ := volume) ((j : ℝ) / n) (((j : ℝ) + 1) / n))
  rw [kantorovichWeights_apply, kantorovichCDF_apply, kantorovichCDF_apply]
  linarith

private lemma abs_integral_le_of_abs_le_const {a b C : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Set.Ioc a b, |g t| ≤ C) : |∫ t in a..b, g t| ≤ C * (b - a) := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C)
    (f := g) fun t ht ↦ by
      rw [Set.uIoc_of_le hab] at ht
      simpa only [Real.norm_eq_abs] using h t ht
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h1

private lemma kantorovichWeights_sub_eq (f : C(I, ℝ)) (n : ℕ) (k : Fin (n - 1)) :
    kantorovichWeights f n ⟨k.1 + 1, by omega⟩ - kantorovichWeights f n ⟨k.1, by omega⟩ =
      ∫ s in ((k : ℝ) / n)..(((k : ℝ) + 1) / n),
        (f (projUnit (s + 1 / (n : ℝ))) - f (projUnit s)) := by
  have hc : Continuous (fun t : ℝ ↦ f (projUnit t)) := f.continuous.comp continuous_projUnit
  have hc_shift : Continuous (fun s : ℝ ↦ f (projUnit (s + 1 / (n : ℝ)))) :=
    hc.comp (continuous_id.add continuous_const)
  simp only [kantorovichWeights_apply]
  have h1 : (((⟨k.1 + 1, by omega⟩ : Fin n) : ℝ) / n) = ((k : ℝ) / n) + 1 / (n : ℝ) := by
    push_cast; ring
  have h2 : ((((⟨k.1 + 1, by omega⟩ : Fin n) : ℝ) + 1) / n) =
      (((k : ℝ) + 1) / n) + 1 / (n : ℝ) := by
    push_cast; ring
  rw [h1, h2, ← intervalIntegral.integral_comp_add_right
      (fun t ↦ f (projUnit t)) (1 / (n : ℝ)),
    intervalIntegral.integral_sub (hc_shift.intervalIntegrable (μ := volume) _ _)
      (hc.intervalIntegrable (μ := volume) _ _)]

private lemma subinterval_subset_unitInterval {n : ℕ} (hn : 1 ≤ n) (j : Fin n) {t : ℝ}
    (ht : t ∈ Icc ((j : ℝ) / n) (((j : ℝ) + 1) / n)) : t ∈ Icc (0 : ℝ) 1 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨(div_nonneg (Nat.cast_nonneg j) hn0.le).trans ht.1, ht.2.trans ?_⟩
  rw [div_le_one hn0]
  exact_mod_cast j.isLt

private lemma grid_point_mem_subinterval {m : ℕ} (j : Fin ((m + 1) + 1)) :
    ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) ∈
      Icc ((j : ℝ) / ((m + 2 : ℕ) : ℝ)) (((j : ℝ) + 1) / ((m + 2 : ℕ) : ℝ)) := by
  have hn0 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have hm0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  constructor
  · exact div_le_div_of_nonneg_left (Nat.cast_nonneg j) hm0 (by push_cast; linarith)
  · rw [div_le_div_iff₀ hm0 hn0]
    have hj : (j : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    push_cast at hj ⊢; nlinarith

/-- Uniform $O(n^{-1/2})$ convergence rate of Kantorovich--Bernstein approximations
(`Proposition B.3(a)`). -/
theorem proposition_B_3_a {f : C(I, ℝ)} (hf : IsLip f) {n : ℕ} (hn : 1 ≤ n) :
    ‖f - bernsteinBetaPoly n (kantorovichWeights f n)‖ ≤ 3 * lipConst f / Real.sqrt n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  refine ContinuousMap.norm_le _ (by positivity [lipConst_nonneg f]) |>.mpr fun x ↦ ?_
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs, bernsteinBetaPoly_apply]
  have hc : Continuous (fun t : ℝ ↦ f (projUnit t)) := f.continuous.comp continuous_projUnit
  have hlen : ∀ j : Fin n, (((j : ℝ) + 1) / n) - ((j : ℝ) / n) = 1 / (n : ℝ) := fun j ↦ by ring
  have hfx_rep : f x = ∑ j : Fin n,
      (∫ _t in ((j : ℝ) / n)..(((j : ℝ) + 1) / n), f x) *
        ProbabilityTheory.bernsteinBetaPDFReal (n - 1) j x := by
    simp_rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
    have hsum : (∑ j : Fin n, (1 / (n : ℝ)) * f x *
        ProbabilityTheory.bernsteinBetaPDFReal (n - 1) j x) =
        ((1 / (n : ℝ)) * f x) * ∑ j : Fin n,
          ProbabilityTheory.bernsteinBetaPDFReal (n - 1) j x := (Finset.mul_sum _ _ _).symm
    rw [hsum, sum_univ_bernsteinBetaPDFReal_pred hn, mul_comm (1 / (n : ℝ)) (f x), mul_assoc,
      one_div_mul_cancel hn0.ne', mul_one]
  have hdiff_eq : f x - ∑ j : Fin n, kantorovichWeights f n j *
        ProbabilityTheory.bernsteinBetaPDFReal (n - 1) j x =
      ∑ j : Fin n, (∫ t in ((j : ℝ) / n)..(((j : ℝ) + 1) / n), f x - f (projUnit t)) *
        ProbabilityTheory.bernsteinBetaPDFReal (n - 1) j x := by
    conv_lhs => rw [hfx_rep]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [kantorovichWeights_apply, ← sub_mul, ← intervalIntegral.integral_sub
      intervalIntegrable_const (hc.intervalIntegrable (μ := volume) _ _)]
  rw [hdiff_eq]
  have hle_ab : ∀ j : Fin n, ((j : ℝ) / n) ≤ (((j : ℝ) + 1) / n) := fun j ↦
    div_le_div_of_nonneg_right (by linarith) hn0.le
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hterm : ∀ j : Fin 1,
        |(∫ t in ((j : ℝ) / (1 : ℕ))..(((j : ℝ) + 1) / (1 : ℕ)), f x - f (projUnit t)) *
          ProbabilityTheory.bernsteinBetaPDFReal (1 - 1) j x| ≤
        lipConst f * ProbabilityTheory.bernsteinBetaPDFReal (1 - 1) j x := fun j ↦ by
      rw [abs_mul, abs_of_nonneg (ProbabilityTheory.bernsteinBetaPDFReal_nonneg _ _ x.2)]
      refine mul_le_mul_of_nonneg_right ?_ (ProbabilityTheory.bernsteinBetaPDFReal_nonneg _ _ x.2)
      have hint := abs_integral_le_of_abs_le_const (hle_ab j) (C := lipConst f)
        (g := fun t ↦ f x - f (projUnit t)) fun t ht ↦ by
          have htI := subinterval_subset_unitInterval le_rfl j ⟨ht.1.le, ht.2⟩
          rw [projUnit_of_mem htI]
          have hdist : dist x ⟨t, htI⟩ ≤ 1 := by
            rw [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
            constructor <;> linarith [x.2.1, x.2.2, htI.1, htI.2]
          exact (abs_sub_le_lipConst_mul_dist hf x ⟨t, htI⟩).trans
            ((mul_le_mul_of_nonneg_left hdist (lipConst_nonneg f)).trans_eq (mul_one _))
      rw [hlen j] at hint; simpa using hint
    calc |∑ j : Fin 1, (∫ t in ((j : ℝ) / (1 : ℕ))..(((j : ℝ) + 1) / (1 : ℕ)),
            f x - f (projUnit t)) * ProbabilityTheory.bernsteinBetaPDFReal (1 - 1) j x|
        ≤ ∑ j : Fin 1, |(∫ t in ((j : ℝ) / (1 : ℕ))..(((j : ℝ) + 1) / (1 : ℕ)),
            f x - f (projUnit t)) * ProbabilityTheory.bernsteinBetaPDFReal (1 - 1) j x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 1, lipConst f * ProbabilityTheory.bernsteinBetaPDFReal (1 - 1) j x :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = lipConst f := by
          rw [← Finset.mul_sum, sum_univ_bernsteinBetaPDFReal_pred le_rfl]
          norm_num
      _ ≤ 3 * lipConst f / Real.sqrt (1 : ℕ) := by
          simp only [Nat.cast_one, Real.sqrt_one, div_one]; linarith [lipConst_nonneg f]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
    have hn' : 1 ≤ m + 2 := by omega
    have hpdf_eq : ∀ j : Fin (m + 2),
        ProbabilityTheory.bernsteinBetaPDFReal (m + 1) j x =
          ((m + 2 : ℕ) : ℝ) * bernstein (m + 1) j x := fun j ↦ by
      simpa using bernsteinBetaPDFReal_pred_eq_bernstein hn' j x
    have hterm : ∀ j : Fin (m + 2),
        |(∫ t in ((j : ℝ) / ((m + 2 : ℕ) : ℝ))..(((j : ℝ) + 1) / ((m + 2 : ℕ) : ℝ)),
            f x - f (projUnit t)) *
          ProbabilityTheory.bernsteinBetaPDFReal (m + 1) j x| ≤
        lipConst f * (|(x : ℝ) - (bernstein.z j : ℝ)| + 1 / ((m + 2 : ℕ) : ℝ)) *
          bernstein (m + 1) j x := by
      intro j
      rw [abs_mul, abs_of_nonneg (ProbabilityTheory.bernsteinBetaPDFReal_nonneg _ _ x.2)]
      have hint : |∫ t in ((j : ℝ) / ((m + 2 : ℕ) : ℝ))..(((j : ℝ) + 1) / ((m + 2 : ℕ) : ℝ)),
          f x - f (projUnit t)| ≤
          (lipConst f * (|(x : ℝ) - (bernstein.z j : ℝ)| + 1 / ((m + 2 : ℕ) : ℝ))) *
            (1 / ((m + 2 : ℕ) : ℝ)) := by
        have h1 := abs_integral_le_of_abs_le_const (hle_ab j)
          (g := fun t ↦ f x - f (projUnit t))
          (C := lipConst f * (|(x : ℝ) - (bernstein.z j : ℝ)| + 1 / ((m + 2 : ℕ) : ℝ)))
          fun t ht ↦ ?_
        · exact h1.trans_eq (by rw [hlen j])
        · have htI : t ∈ Icc ((j : ℝ) / ((m + 2 : ℕ) : ℝ))
              (((j : ℝ) + 1) / ((m + 2 : ℕ) : ℝ)) := ⟨ht.1.le, ht.2⟩
          have ht01 := subinterval_subset_unitInterval hn' j htI
          have hzI := grid_point_mem_subinterval j
          have hz_eq : (bernstein.z j : ℝ) = ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
            simp [bernstein.z]
          have htz : |t - (bernstein.z j : ℝ)| ≤ 1 / ((m + 2 : ℕ) : ℝ) := by
            rw [hz_eq, abs_sub_le_iff]
            constructor <;> linarith [htI.1, htI.2, hzI.1, hzI.2, hlen j]
          rw [projUnit_of_mem ht01]
          have hdist : dist x ⟨t, ht01⟩ ≤
              |(x : ℝ) - (bernstein.z j : ℝ)| + 1 / ((m + 2 : ℕ) : ℝ) := by
            rw [Subtype.dist_eq, Real.dist_eq]
            calc |(x : ℝ) - t|
                = |((x : ℝ) - (bernstein.z j : ℝ)) + ((bernstein.z j : ℝ) - t)| := by ring_nf
              _ ≤ |(x : ℝ) - (bernstein.z j : ℝ)| + |(bernstein.z j : ℝ) - t| := abs_add_le _ _
              _ ≤ |(x : ℝ) - (bernstein.z j : ℝ)| + 1 / ((m + 2 : ℕ) : ℝ) := by
                rw [abs_sub_comm (bernstein.z j : ℝ) t]; exact add_le_add_right htz _
          exact (abs_sub_le_lipConst_mul_dist hf x ⟨t, ht01⟩).trans
            (mul_le_mul_of_nonneg_left hdist (lipConst_nonneg f))
      calc |∫ t in ((j : ℝ) / ((m + 2 : ℕ) : ℝ))..(((j : ℝ) + 1) / ((m + 2 : ℕ) : ℝ)),
              f x - f (projUnit t)| *
            ProbabilityTheory.bernsteinBetaPDFReal (m + 1) j x
          ≤ ((lipConst f * (|(x : ℝ) - (bernstein.z j : ℝ)| + 1 / ((m + 2 : ℕ) : ℝ))) *
              (1 / ((m + 2 : ℕ) : ℝ))) * (((m + 2 : ℕ) : ℝ) * bernstein (m + 1) j x) := by
            rw [hpdf_eq j]
            exact mul_le_mul hint le_rfl (by positivity) (by positivity [lipConst_nonneg f])
        _ = lipConst f * (|(x : ℝ) - (bernstein.z j : ℝ)| + 1 / ((m + 2 : ℕ) : ℝ)) *
              bernstein (m + 1) j x := by
            have hn_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hn_ne]
    have hcs : (∑ j : Fin (m + 2), |(x : ℝ) - (bernstein.z j : ℝ)| * bernstein (m + 1) j x) ^ 2 ≤
        1 / (4 * ((m + 1 : ℕ) : ℝ)) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : Fin (m + 2) ↦ Real.sqrt (bernstein (m + 1) j x))
        (fun j : Fin (m + 2) ↦
          Real.sqrt (bernstein (m + 1) j x) * |(x : ℝ) - (bernstein.z j : ℝ)|)
      have hL : (∑ j : Fin (m + 2), Real.sqrt (bernstein (m + 1) j x) *
          (Real.sqrt (bernstein (m + 1) j x) * |(x : ℝ) - (bernstein.z j : ℝ)|)) =
          ∑ j : Fin (m + 2), |(x : ℝ) - (bernstein.z j : ℝ)| * bernstein (m + 1) j x :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [← mul_assoc, Real.mul_self_sqrt bernstein_nonneg, mul_comm]
      have hR1 : (∑ j : Fin (m + 2), Real.sqrt (bernstein (m + 1) j x) ^ 2) = 1 := by
        simp_rw [Real.sq_sqrt bernstein_nonneg, bernstein.probability]
      have hR2 : (∑ j : Fin (m + 2),
          (Real.sqrt (bernstein (m + 1) j x) * |(x : ℝ) - (bernstein.z j : ℝ)|) ^ 2) =
          (x : ℝ) * (1 - x) / ((m + 1 : ℕ) : ℝ) := by
        have hrew : (∑ j : Fin (m + 2),
            (Real.sqrt (bernstein (m + 1) j x) * |(x : ℝ) - (bernstein.z j : ℝ)|) ^ 2) =
            ∑ j : Fin (m + 2), ((x : ℝ) - (bernstein.z j : ℝ)) ^ 2 * bernstein (m + 1) j x :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [mul_pow, Real.sq_sqrt bernstein_nonneg, sq_abs, mul_comm]
        rw [hrew, bernstein.variance (Nat.succ_ne_zero m) x]
      rw [hL, hR1, hR2, one_mul] at hsq
      have hx_prod : (x : ℝ) * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg ((x : ℝ) - 1 / 2)]
      calc (∑ j : Fin (m + 2), |(x : ℝ) - (bernstein.z j : ℝ)| * bernstein (m + 1) j x) ^ 2
          ≤ (x : ℝ) * (1 - x) / ((m + 1 : ℕ) : ℝ) := hsq
        _ ≤ (1 / 4) / ((m + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hx_prod (by positivity)
        _ = 1 / (4 * ((m + 1 : ℕ) : ℝ)) := by ring
    have hfirst : (∑ j : Fin (m + 2),
        |(x : ℝ) - (bernstein.z j : ℝ)| * bernstein (m + 1) j x) ≤
        1 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
      have h1 := Real.le_sqrt_of_sq_le hcs
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num), h4] at h1
    have hsum_bound : (∑ j : Fin (m + 2),
        lipConst f * (|(x : ℝ) - (bernstein.z j : ℝ)| + 1 / ((m + 2 : ℕ) : ℝ)) *
          bernstein (m + 1) j x) ≤
        lipConst f * (1 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) + 1 / ((m + 2 : ℕ) : ℝ)) := by
      have hsplit : (∑ j : Fin (m + 2),
          lipConst f * (|(x : ℝ) - (bernstein.z j : ℝ)| + 1 / ((m + 2 : ℕ) : ℝ)) *
            bernstein (m + 1) j x) =
          lipConst f * (∑ j : Fin (m + 2),
            |(x : ℝ) - (bernstein.z j : ℝ)| * bernstein (m + 1) j x) +
          lipConst f * (1 / ((m + 2 : ℕ) : ℝ)) * (∑ j : Fin (m + 2), bernstein (m + 1) j x) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsplit, bernstein.probability, mul_one, ← mul_add]
      exact mul_le_mul_of_nonneg_left (add_le_add_left hfirst _) (lipConst_nonneg f)
    have hrate : 1 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) + 1 / ((m + 2 : ℕ) : ℝ) ≤
        3 / Real.sqrt ((m + 2 : ℕ) : ℝ) := by
      have hm_ge : ((m + 2 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
        have : m + 2 ≤ 2 * (m + 1) := by omega
        exact_mod_cast this
      have hsqrt_le : Real.sqrt ((m + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        calc Real.sqrt ((m + 2 : ℕ) : ℝ)
            ≤ Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) := Real.sqrt_le_sqrt hm_ge
          _ = Real.sqrt 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_mul (by norm_num) _
          _ ≤ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
            exact Real.sqrt_le_sqrt (by norm_num)
      have h1 : 1 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤ 1 / Real.sqrt ((m + 2 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le hsqrt hsqrt_le
      have h2 : 1 / ((m + 2 : ℕ) : ℝ) ≤ 1 / Real.sqrt ((m + 2 : ℕ) : ℝ) := by
        refine one_div_le_one_div_of_le hsqrt ?_
        calc Real.sqrt ((m + 2 : ℕ) : ℝ) ≤ Real.sqrt (((m + 2 : ℕ) : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (le_self_pow₀ (by exact_mod_cast hn') (by norm_num))
          _ = ((m + 2 : ℕ) : ℝ) := Real.sqrt_sq hn0.le
      calc 1 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) + 1 / ((m + 2 : ℕ) : ℝ)
          ≤ 1 / Real.sqrt ((m + 2 : ℕ) : ℝ) + 1 / Real.sqrt ((m + 2 : ℕ) : ℝ) := add_le_add h1 h2
        _ = 2 / Real.sqrt ((m + 2 : ℕ) : ℝ) := by ring
        _ ≤ 3 / Real.sqrt ((m + 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    calc |∑ j : Fin (m + 2),
            (∫ t in ((j : ℝ) / ((m + 2 : ℕ) : ℝ))..(((j : ℝ) + 1) / ((m + 2 : ℕ) : ℝ)),
              f x - f (projUnit t)) *
            ProbabilityTheory.bernsteinBetaPDFReal (m + 1) j x|
        ≤ ∑ j : Fin (m + 2),
            |(∫ t in ((j : ℝ) / ((m + 2 : ℕ) : ℝ))..(((j : ℝ) + 1) / ((m + 2 : ℕ) : ℝ)),
              f x - f (projUnit t)) *
              ProbabilityTheory.bernsteinBetaPDFReal (m + 1) j x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (m + 2),
            lipConst f * (|(x : ℝ) - (bernstein.z j : ℝ)| + 1 / ((m + 2 : ℕ) : ℝ)) *
              bernstein (m + 1) j x :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ ≤ lipConst f * (1 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) + 1 / ((m + 2 : ℕ) : ℝ)) :=
          hsum_bound
      _ ≤ lipConst f * (3 / Real.sqrt ((m + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hrate (lipConst_nonneg f)
      _ = 3 * lipConst f / Real.sqrt ((m + 2 : ℕ) : ℝ) := by ring

private lemma tendsto_deriv_kantorovich {f f' : C(I, ℝ)}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ f (projUnit t)) (f' (projUnit x)) (Icc 0 1) x) :
    Tendsto (fun n : ℕ ↦ bernsteinBetaPolyDeriv n (kantorovichWeights f n)) atTop (𝓝 f') := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε₁ : ℝ := ε / 3
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (bernsteinApproximation_uniform f') ε₁ hε₁
  obtain ⟨M₂, hM₂⟩ :=
    Metric.tendsto_atTop.mp (tendsto_const_div_atTop_nhds_zero_nat ‖f'‖) ε₁ hε₁
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f'.continuous) ε₁ hε₁
  obtain ⟨M₃, hM₃⟩ := exists_nat_one_div_lt (by positivity : 0 < δ / 4)
  refine ⟨max (M₁ + 3) (max M₂ (M₃ + 4)), fun n hn ↦ ?_⟩
  have hnM₁ : M₁ ≤ n - 2 := by omega
  have hnM₂ : M₂ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnM₃ : M₃ + 1 ≤ n := by omega
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  have hn0 : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hM₃' : 4 / ((m + 3 : ℕ) : ℝ) < δ := by
    have hle : ((M₃ + 1 : ℕ) : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast hnM₃
    have hM₃'' : 1 / ((M₃ + 1 : ℕ) : ℝ) < δ / 4 := by
      simpa [Nat.cast_add, Nat.cast_one] using hM₃
    calc 4 / ((m + 3 : ℕ) : ℝ) = 4 * (1 / ((m + 3 : ℕ) : ℝ)) := by ring
      _ ≤ 4 * (1 / ((M₃ + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hle) (by norm_num)
      _ < 4 * (δ / 4) := mul_lt_mul_of_pos_left hM₃'' (by norm_num)
      _ = δ := by ring
  refine ContinuousMap.dist_lt_of_nonempty fun x ↦ ?_
  rw [Real.dist_eq, bernsteinBetaPolyDeriv_apply]
  let w := kantorovichWeights f (m + 3)
  have hderiv_rew : ((m + 3 : ℕ) : ℝ) * ∑ k : Fin (m + 2),
      (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩) *
        ProbabilityTheory.bernsteinBetaPDFReal (m + 1) k x =
      ((m + 2 : ℕ) : ℝ) * ∑ k : Fin (m + 2),
        (((m + 3 : ℕ) : ℝ) * (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩)) *
          bernstein (m + 1) k x := by
    have hpdf : ∀ k : Fin (m + 2),
        ProbabilityTheory.bernsteinBetaPDFReal (m + 1) k x =
          ((m + 2 : ℕ) : ℝ) * bernstein (m + 1) k x := fun k ↦ by
      rw [ProbabilityTheory.bernsteinBetaPDFReal_coe_unitInterval]; push_cast; ring
    simp_rw [hpdf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have happrox_rew : (((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) *
      bernsteinApproximation (m + 1) f' x =
      ((m + 2 : ℕ) : ℝ) * ∑ k : Fin (m + 2),
        ((1 / ((m + 3 : ℕ) : ℝ)) * f' (bernstein.z k)) * bernstein (m + 1) k x := by
    rw [bernsteinApproximation.apply, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [smul_eq_mul]; ring
  have hdiff_k : ∀ k : Fin (m + 2),
      |((m + 3 : ℕ) : ℝ) * (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩) -
        (1 / ((m + 3 : ℕ) : ℝ)) * f' (bernstein.z k)| ≤ ε₁ / ((m + 3 : ℕ) : ℝ) := by
    intro k
    have hc : Continuous (fun t : ℝ ↦ f (projUnit t)) := f.continuous.comp continuous_projUnit
    have hc_diff : Continuous
        (fun s : ℝ ↦ f (projUnit (s + 1 / ((m + 3 : ℕ) : ℝ))) - f (projUnit s)) :=
      (hc.comp (continuous_id.add continuous_const)).sub hc
    have hconst_int : (1 / ((m + 3 : ℕ) : ℝ) ^ 2) * f' (bernstein.z k) =
        ∫ _s in ((k : ℝ) / ((m + 3 : ℕ) : ℝ))..(((k : ℝ) + 1) / ((m + 3 : ℕ) : ℝ)),
          (1 / ((m + 3 : ℕ) : ℝ)) * f' (bernstein.z k) := by
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show (((k : ℝ) + 1) / ((m + 3 : ℕ) : ℝ)) - ((k : ℝ) / ((m + 3 : ℕ) : ℝ)) =
          1 / ((m + 3 : ℕ) : ℝ) by ring]
      ring
    have hab : ((k : ℝ) / ((m + 3 : ℕ) : ℝ)) ≤ (((k : ℝ) + 1) / ((m + 3 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) hn0.le
    have hint_bound : |(w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩) -
        (1 / ((m + 3 : ℕ) : ℝ) ^ 2) * f' (bernstein.z k)| ≤
        ε₁ / ((m + 3 : ℕ) : ℝ) ^ 2 := by
      rw [kantorovichWeights_sub_eq f (m + 3) k, hconst_int, ← intervalIntegral.integral_sub
        (hc_diff.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const]
      have h1 := abs_integral_le_of_abs_le_const hab (C := ε₁ / ((m + 3 : ℕ) : ℝ))
        (g := fun s ↦ (f (projUnit (s + 1 / ((m + 3 : ℕ) : ℝ))) - f (projUnit s)) -
          (1 / ((m + 3 : ℕ) : ℝ)) * f' (bernstein.z k)) fun s hs ↦ ?_
      · exact h1.trans_eq (by ring)
      · have hsub01 : Icc ((k : ℝ) / ((m + 3 : ℕ) : ℝ)) (((k : ℝ) + 2) / ((m + 3 : ℕ) : ℝ)) ⊆
            Icc (0 : ℝ) 1 := by
          intro u hu
          refine ⟨(div_nonneg (Nat.cast_nonneg k) hn0.le).trans hu.1, hu.2.trans ?_⟩
          rw [div_le_one hn0]
          have : k.1 + 2 ≤ m + 3 := by omega
          exact_mod_cast this
        let g : ℝ → ℝ := fun u ↦ f (projUnit u) - f' (bernstein.z k) * u
        have hg_deriv : ∀ u ∈ Icc ((k : ℝ) / ((m + 3 : ℕ) : ℝ))
              (((k : ℝ) + 2) / ((m + 3 : ℕ) : ℝ)),
            HasDerivWithinAt g (f' (projUnit u) - f' (bernstein.z k))
              (Icc ((k : ℝ) / ((m + 3 : ℕ) : ℝ)) (((k : ℝ) + 2) / ((m + 3 : ℕ) : ℝ))) u :=
          fun u hu ↦ ((hf u (hsub01 hu)).mono hsub01).sub
            (((hasDerivAt_id u).const_mul (f' (bernstein.z k))).hasDerivWithinAt.congr_deriv
              (by ring))
        have hg_bound : ∀ u ∈ Icc ((k : ℝ) / ((m + 3 : ℕ) : ℝ))
              (((k : ℝ) + 2) / ((m + 3 : ℕ) : ℝ)),
            ‖f' (projUnit u) - f' (bernstein.z k)‖ ≤ ε₁ := by
          intro u hu
          rw [Real.norm_eq_abs]
          refine (hunif ?_).le
          rw [Subtype.dist_eq, Real.dist_eq, coe_projUnit_of_mem (hsub01 hu)]
          have hz_eq : (bernstein.z k : ℝ) = (k : ℝ) / ((m + 1 : ℕ) : ℝ) := by simp [bernstein.z]
          have hk_le : (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
          have hk_diff : |(k : ℝ) / ((m + 3 : ℕ) : ℝ) - (k : ℝ) / ((m + 1 : ℕ) : ℝ)| ≤
              2 / ((m + 3 : ℕ) : ℝ) := by
            have heq : (k : ℝ) / ((m + 3 : ℕ) : ℝ) - (k : ℝ) / ((m + 1 : ℕ) : ℝ) =
                -(2 * ((k : ℝ) / ((m + 1 : ℕ) : ℝ))) / ((m + 3 : ℕ) : ℝ) := by
              field_simp [hn0.ne', hm1_pos.ne']; push_cast; ring
            rw [heq, abs_div, abs_neg, abs_of_pos hn0, abs_of_nonneg (by positivity)]
            exact div_le_div_of_nonneg_right (by linarith [(div_le_one hm1_pos).mpr hk_le]) hn0.le
          have hu_diff : |u - (k : ℝ) / ((m + 3 : ℕ) : ℝ)| ≤ 2 / ((m + 3 : ℕ) : ℝ) := by
            rw [abs_sub_le_iff]
            constructor <;> linarith [hu.1, hu.2,
              show (((k : ℝ) + 2) / ((m + 3 : ℕ) : ℝ)) - ((k : ℝ) / ((m + 3 : ℕ) : ℝ)) =
                2 / ((m + 3 : ℕ) : ℝ) by ring]
          calc |u - (bernstein.z k : ℝ)|
              = |(u - (k : ℝ) / ((m + 3 : ℕ) : ℝ)) +
                  ((k : ℝ) / ((m + 3 : ℕ) : ℝ) - (k : ℝ) / ((m + 1 : ℕ) : ℝ))| := by
                rw [hz_eq]; ring_nf
            _ ≤ |u - (k : ℝ) / ((m + 3 : ℕ) : ℝ)| +
                  |(k : ℝ) / ((m + 3 : ℕ) : ℝ) - (k : ℝ) / ((m + 1 : ℕ) : ℝ)| := abs_add_le _ _
            _ ≤ 2 / ((m + 3 : ℕ) : ℝ) + 2 / ((m + 3 : ℕ) : ℝ) := add_le_add hu_diff hk_diff
            _ = 4 / ((m + 3 : ℕ) : ℝ) := by ring
            _ < δ := hM₃'
        have hs1 : s ∈ Icc ((k : ℝ) / ((m + 3 : ℕ) : ℝ)) (((k : ℝ) + 2) / ((m + 3 : ℕ) : ℝ)) :=
          ⟨hs.1.le, hs.2.trans (div_le_div_of_nonneg_right (by linarith) hn0.le)⟩
        have hs2 : s + 1 / ((m + 3 : ℕ) : ℝ) ∈
            Icc ((k : ℝ) / ((m + 3 : ℕ) : ℝ)) (((k : ℝ) + 2) / ((m + 3 : ℕ) : ℝ)) := by
          constructor
          · linarith [hs.1, show (0 : ℝ) ≤ 1 / ((m + 3 : ℕ) : ℝ) by positivity]
          · calc s + 1 / ((m + 3 : ℕ) : ℝ)
                ≤ (((k : ℝ) + 1) / ((m + 3 : ℕ) : ℝ)) + 1 / ((m + 3 : ℕ) : ℝ) :=
                  add_le_add_left hs.2 _
              _ = (((k : ℝ) + 2) / ((m + 3 : ℕ) : ℝ)) := by ring
        have hmvt := (convex_Icc ((k : ℝ) / ((m + 3 : ℕ) : ℝ))
          (((k : ℝ) + 2) / ((m + 3 : ℕ) : ℝ))).norm_image_sub_le_of_norm_hasDerivWithin_le
          hg_deriv hg_bound hs1 hs2
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
        have hg_sub : g (s + 1 / ((m + 3 : ℕ) : ℝ)) - g s =
            (f (projUnit (s + 1 / ((m + 3 : ℕ) : ℝ))) - f (projUnit s)) -
              (1 / ((m + 3 : ℕ) : ℝ)) * f' (bernstein.z k) := by simp only [g]; ring
        have hs_sub : |(s + 1 / ((m + 3 : ℕ) : ℝ)) - s| = 1 / ((m + 3 : ℕ) : ℝ) := by
          rw [add_sub_cancel_left, abs_of_pos (by positivity)]
        rw [← hg_sub]
        exact hmvt.trans_eq (by rw [hs_sub]; ring)
    calc |((m + 3 : ℕ) : ℝ) * (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩) -
          (1 / ((m + 3 : ℕ) : ℝ)) * f' (bernstein.z k)|
        = |((m + 3 : ℕ) : ℝ) * ((w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩) -
            (1 / ((m + 3 : ℕ) : ℝ) ^ 2) * f' (bernstein.z k))| := by
          congr 1; field_simp [hn0.ne']
      _ = ((m + 3 : ℕ) : ℝ) * |(w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩) -
            (1 / ((m + 3 : ℕ) : ℝ) ^ 2) * f' (bernstein.z k)| := by
          rw [abs_mul, abs_of_pos hn0]
      _ ≤ ((m + 3 : ℕ) : ℝ) * (ε₁ / ((m + 3 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hint_bound hn0.le
      _ = ε₁ / ((m + 3 : ℕ) : ℝ) := by field_simp [hn0.ne']
  have hn1_nonneg : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by positivity
  have hn1_le : ((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hn0]; push_cast; linarith
  have hpart1 : |((m + 3 : ℕ) : ℝ) * ∑ k : Fin (m + 2),
        (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩) *
          ProbabilityTheory.bernsteinBetaPDFReal (m + 1) k x -
      (((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) * bernsteinApproximation (m + 1) f' x| ≤ ε₁ := by
    rw [hderiv_rew, happrox_rew, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg hn1_nonneg]
    calc ((m + 2 : ℕ) : ℝ) * |∑ k : Fin (m + 2),
            ((((m + 3 : ℕ) : ℝ) * (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩)) *
                bernstein (m + 1) k x -
              ((1 / ((m + 3 : ℕ) : ℝ)) * f' (bernstein.z k)) * bernstein (m + 1) k x)|
        ≤ ((m + 2 : ℕ) : ℝ) * ∑ k : Fin (m + 2),
            |(((m + 3 : ℕ) : ℝ) * (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩) -
              (1 / ((m + 3 : ℕ) : ℝ)) * f' (bernstein.z k)) * bernstein (m + 1) k x| := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
            hn1_nonneg
          exact Finset.sum_congr rfl fun k _ ↦ by rw [← sub_mul]
      _ ≤ ((m + 2 : ℕ) : ℝ) * ∑ k : Fin (m + 2),
            (ε₁ / ((m + 3 : ℕ) : ℝ)) * bernstein (m + 1) k x := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hn1_nonneg
          rw [abs_mul, abs_of_nonneg bernstein_nonneg]
          exact mul_le_mul_of_nonneg_right (hdiff_k k) bernstein_nonneg
      _ = (((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) * ε₁ := by
          rw [← Finset.mul_sum, bernstein.probability, mul_one]; ring
      _ ≤ 1 * ε₁ := mul_le_mul_of_nonneg_right hn1_le hε₁.le
      _ = ε₁ := one_mul ε₁
  have hpart2 : |(((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) *
      bernsteinApproximation (m + 1) f' x -
      (((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) * f' x| < ε₁ := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg hn1_nonneg hn0.le)]
    have hdist : |bernsteinApproximation (m + 1) f' x - f' x| < ε₁ := by
      simpa only [Real.dist_eq] using
        (ContinuousMap.dist_apply_le_dist x).trans_lt (hM₁ (m + 1) (by omega))
    have hpos_coef : 0 < ((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ) := div_pos (by positivity) hn0
    calc (((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) * |bernsteinApproximation (m + 1) f' x - f' x|
        < (((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) * ε₁ := mul_lt_mul_of_pos_left hdist hpos_coef
      _ ≤ 1 * ε₁ := mul_le_mul_of_nonneg_right hn1_le hε₁.le
      _ = ε₁ := one_mul ε₁
  have hpart3 : |(((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) * f' x - f' x| < ε₁ := by
    have heq : (((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) * f' x - f' x =
        -(f' x / ((m + 3 : ℕ) : ℝ)) := by field_simp [hn0.ne']; push_cast; ring
    rw [heq, abs_neg, abs_div, abs_of_pos hn0]
    have hfx : |f' x| ≤ ‖f'‖ := ContinuousMap.norm_coe_le_norm f' x
    have hdiv : ‖f'‖ / ((m + 3 : ℕ) : ℝ) < ε₁ := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg f') hn0.le)] using
        hM₂ (m + 3) hnM₂
    exact (div_le_div_of_nonneg_right hfx hn0.le).trans_lt hdiv
  calc |((m + 3 : ℕ) : ℝ) * ∑ k : Fin (m + 2),
          (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩) *
            ProbabilityTheory.bernsteinBetaPDFReal (m + 1) k x - f' x|
      = |(((m + 3 : ℕ) : ℝ) * ∑ k : Fin (m + 2),
            (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩) *
              ProbabilityTheory.bernsteinBetaPDFReal (m + 1) k x -
          (((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) * bernsteinApproximation (m + 1) f' x) +
        ((((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) * bernsteinApproximation (m + 1) f' x -
          (((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) * f' x) +
        ((((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) * f' x - f' x)| := by ring_nf
    _ ≤ |((m + 3 : ℕ) : ℝ) * ∑ k : Fin (m + 2),
            (w ⟨k.1 + 1, by omega⟩ - w ⟨k.1, by omega⟩) *
              ProbabilityTheory.bernsteinBetaPDFReal (m + 1) k x -
          (((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) * bernsteinApproximation (m + 1) f' x| +
        |(((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) * bernsteinApproximation (m + 1) f' x -
          (((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) * f' x| +
        |(((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)) * f' x - f' x| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ < ε₁ + ε₁ + ε₁ := add_lt_add (add_lt_add_of_le_of_lt hpart1 hpart2) hpart3
    _ = ε := by ring

/-- Convergence in Lipschitz norm of Kantorovich--Bernstein approximations for continuously
differentiable functions on `[0, 1]` (`Proposition B.3(b)`). -/
theorem proposition_B_3_b {f f' : C(I, ℝ)}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ f (projUnit t)) (f' (projUnit x)) (Icc 0 1) x) :
    Tendsto (fun n : ℕ ↦ lipNorm (f - bernsteinBetaPoly n (kantorovichWeights f n)))
      atTop (𝓝 0) := by
  have hlip : IsLip f :=
    (lipConst_le_of_hasDerivWithinAt_bound (norm_nonneg f') hf fun x _ ↦
      ContinuousMap.norm_coe_le_norm f' (projUnit x)).1
  have h_unif : Tendsto (fun n : ℕ ↦ ‖f - bernsteinBetaPoly n (kantorovichWeights f n)‖)
      atTop (𝓝 0) := by
    have hsqrt_inv : Tendsto (fun n : ℕ ↦ 3 * lipConst f / Real.sqrt n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using h1.const_mul (3 * lipConst f)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_inv
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact proposition_B_3_a hlip hn
  have h_deriv : Tendsto
      (fun n : ℕ ↦ ‖f' - bernsteinBetaPolyDeriv n (kantorovichWeights f n)‖)
      atTop (𝓝 0) := by
    have hsub : Tendsto
        (fun n : ℕ ↦ ‖f' - bernsteinBetaPolyDeriv n (kantorovichWeights f n)‖)
        atTop (𝓝 ‖f' - f'‖) :=
      (continuous_const.sub continuous_id).norm.continuousAt.tendsto.comp
        (tendsto_deriv_kantorovich hf)
    simpa only [sub_self, norm_zero] using hsub
  have h_sum : Tendsto (fun n : ℕ ↦
      ‖f - bernsteinBetaPoly n (kantorovichWeights f n)‖ +
        ‖f' - bernsteinBetaPolyDeriv n (kantorovichWeights f n)‖)
      atTop (𝓝 (0 + 0)) := h_unif.add h_deriv
  rw [add_zero] at h_sum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_sum
    (Eventually.of_forall fun _ ↦ lipNorm_nonneg _)
    (Eventually.of_forall fun n ↦ lipNorm_sub_le_of_deriv_bound hf fun x hx ↦ ?_)
  have hd :=
    (hasDerivAt_bernsteinBetaPolyReal n (kantorovichWeights f n) x).hasDerivWithinAt (s := Icc 0 1)
  have hval : ((n : ℝ) * ∑ k : Fin (n - 1),
      (kantorovichWeights f n ⟨k.1 + 1, by omega⟩ - kantorovichWeights f n ⟨k.1, by omega⟩) *
        ProbabilityTheory.bernsteinBetaPDFReal (n - 2) k x) =
      bernsteinBetaPolyDeriv n (kantorovichWeights f n) (projUnit x) := by
    rw [bernsteinBetaPolyDeriv_apply, coe_projUnit_of_mem hx]
  rw [hval] at hd
  refine hd.congr_of_mem (fun t ht ↦ ?_) hx
  simp only [bernsteinBetaPoly_apply, bernsteinBetaPolyReal_def, coe_projUnit_of_mem ht]

/-- Contraction of `lipNorm` under Kantorovich--Bernstein approximation (`Proposition B.3(c)`). -/
theorem proposition_B_3_c {f : C(I, ℝ)} (hf : IsLip f) {n : ℕ} (hn : 1 ≤ n) :
    lipNorm (bernsteinBetaPoly n (kantorovichWeights f n)) ≤ lipNorm f := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hab : ∀ k : Fin (n - 1), ((k : ℝ) / n) ≤ (((k : ℝ) + 1) / n) := fun k ↦
    div_le_div_of_nonneg_right (by linarith) hn0.le
  have hw_bound : ∀ j : Fin n, |kantorovichWeights f n j| ≤ ‖f‖ / n := by
    intro j
    rw [kantorovichWeights_apply]
    have h1 := abs_integral_le_of_abs_le_const
      (div_le_div_of_nonneg_right (by linarith) hn0.le : ((j : ℝ) / n) ≤ (((j : ℝ) + 1) / n))
      (g := fun t ↦ f (projUnit t)) (C := ‖f‖)
      fun t _ ↦ ContinuousMap.norm_coe_le_norm f (projUnit t)
    exact h1.trans_eq (by ring)
  have hnorm : ‖bernsteinBetaPoly n (kantorovichWeights f n)‖ ≤ ‖f‖ :=
    (norm_bernsteinBetaPoly_le hn (kantorovichWeights f n) hw_bound).trans_eq
      (mul_div_cancel₀ ‖f‖ hn0.ne')
  have hdiff_bound : ∀ k : Fin (n - 1),
      |kantorovichWeights f n ⟨k.1 + 1, by omega⟩ - kantorovichWeights f n ⟨k.1, by omega⟩| ≤
        lipConst f / (n : ℝ) ^ 2 := by
    intro k
    rw [kantorovichWeights_sub_eq f n k]
    have h1 := abs_integral_le_of_abs_le_const (hab k) (C := lipConst f / n)
      (g := fun s ↦ f (projUnit (s + 1 / (n : ℝ))) - f (projUnit s)) fun s hs ↦ ?_
    · exact h1.trans_eq (by ring)
    · have hs1 : s ∈ Icc (0 : ℝ) 1 := by
        refine ⟨(div_nonneg (Nat.cast_nonneg k) hn0.le).trans hs.1.le, hs.2.trans ?_⟩
        rw [div_le_one hn0]
        exact_mod_cast (by omega : k.1 + 1 ≤ n)
      have hs2 : s + 1 / (n : ℝ) ∈ Icc (0 : ℝ) 1 := by
        refine ⟨add_nonneg hs1.1 (by positivity), ?_⟩
        calc s + 1 / (n : ℝ) ≤ (((k : ℝ) + 1) / n) + 1 / (n : ℝ) := add_le_add_left hs.2 _
          _ = (((k : ℝ) + 2) / n) := by ring
          _ ≤ 1 := by
            rw [div_le_one hn0]
            exact_mod_cast (by omega : k.1 + 2 ≤ n)
      rw [projUnit_of_mem hs2, projUnit_of_mem hs1]
      have hdist : dist (⟨s + 1 / (n : ℝ), hs2⟩ : I) ⟨s, hs1⟩ = 1 / (n : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      exact (abs_sub_le_lipConst_mul_dist hf ⟨s + 1 / (n : ℝ), hs2⟩ ⟨s, hs1⟩).trans_eq
        (by rw [hdist, mul_one_div])
  have hlip_bound : lipConst (bernsteinBetaPoly n (kantorovichWeights f n)) ≤ lipConst f := by
    refine (lipConst_bernsteinBetaPoly_le hn (kantorovichWeights f n) hdiff_bound).trans ?_
    have heq : (n : ℝ) * ((n : ℝ) - 1) * (lipConst f / (n : ℝ) ^ 2) =
        (((n : ℝ) - 1) / n) * lipConst f := by field_simp [hn0.ne']
    rw [heq]
    have hn1_le : ((n : ℝ) - 1) / n ≤ 1 := (div_le_one hn0).mpr (sub_le_self _ zero_le_one)
    exact (mul_le_mul_of_nonneg_right hn1_le (lipConst_nonneg f)).trans_eq (one_mul _)
  rw [lipNorm_def, lipNorm_def]
  exact add_le_add hnorm hlip_bound

end KantorovichApproximation

/-! ### Non-Vacuity Witness on `ParamSpace` -/

section Witnesses

/-- Non-constant intended-domain witness in `ParamSpace 1 3`: `φ(x) = 1 + x` on `[0, 1]`. -/
theorem exists_nonconst_paramSpace :
    ∃ φ : ParamSpace 1 3, φ.1 0 ≠ φ.1 1 := by
  let f : C(I, ℝ) := ⟨fun x ↦ 1 + (x : ℝ), continuous_const.add continuous_subtype_val⟩
  have hlip : IsLip f := isLip_of_forall_abs_sub_le (C := 1) fun x y ↦ by
    simp only [f, ContinuousMap.coe_mk, add_sub_add_left_eq_sub, one_mul, Subtype.dist_eq,
      Real.dist_eq, le_rfl]
  have hlc : lipConst f ≤ 1 := lipConst_le_of_forall_abs_sub_le fun x y ↦ by
    simp only [f, ContinuousMap.coe_mk, add_sub_add_left_eq_sub, one_mul, Subtype.dist_eq,
      Real.dist_eq, le_rfl]
  have hnorm : ‖f‖ ≤ 2 := ContinuousMap.norm_le _ (by norm_num) |>.mpr fun x ↦ by
    have hx0 : (0 : ℝ) ≤ (x : ℝ) := x.2.1
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by simp [f]; linarith)]
    simp only [f, ContinuousMap.coe_mk]; linarith
  have helip : elipNorm f ≤ ENNReal.ofReal 3 :=
    (elipNorm_le_ofReal_iff f (by norm_num)).mpr ⟨hlip, by rw [lipNorm_def]; linarith⟩
  exact ⟨⟨f, helip, fun x ↦ by simp [f, x.2.1]⟩, by simp [f]⟩

end Witnesses

end Papers.arxiv_2103_01357
