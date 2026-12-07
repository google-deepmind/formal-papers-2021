module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Photios A. Stavrou, Serkan Sarıtaş, Mikael
   Skoglund, "Privacy signaling games with binary alphabets", arXiv:2111.05947 (v2),
   https://arxiv.org/abs/2111.05947. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05947.Model

import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Analytical Characterization of Mutual Information and Hamming Distortion

Formalizes the closed-form characterization of mutual information, expected Hamming distortion, and
player objectives in Stavrou, Sarıtaş, and Skoglund (`arXiv:2111.05947v2`) under standard Lean
axioms, expressing $I(Y; \hat{Y})$, $\mathbb{E}[d_H(X, \hat{X})]$, $J^e$, and $J^d$ explicitly in
terms of the prior $(a, b, c, d)$ and transition probabilities
$(\kappa_1, \kappa_2, \kappa_3, \kappa_4)$, $(\delta_1, \delta_2)$, $(\epsilon_1, \epsilon_2)$
without requiring encoder symmetry, together with symmetric-encoder specializations and the
marginal entropy upper bound $I(Y; \hat{Y}) \le H_b(q_1)$.

## Main declarations

- `Papers.arxiv_2111_05947.binEntropyBits`: base-$2$ binary entropy $H_b(p) =
  -p \log_2 p - (1 - p) \log_2(1 - p)$.
- `Papers.arxiv_2111_05947.effYProb00`, `effYProb01`, `effYProb10`, `effYProb11`
  ($t_1, \dots, t_4$), `Papers.arxiv_2111_05947.jointYYhat00`, `jointYYhat10` ($P_1, P_2$), and
  `Papers.arxiv_2111_05947.effXProb00`, `effXProb01`, `effXProb10`, `effXProb11`
  ($n_1, \dots, n_4$).
- `Papers.arxiv_2111_05947.mutualInfoY_eq_formula`,
  `Papers.arxiv_2111_05947.hammingLossX_eq_formula`,
  `Papers.arxiv_2111_05947.encoderObj_eq_formula`,
  `Papers.arxiv_2111_05947.decoderObj_eq_formula`.
- `Papers.arxiv_2111_05947.symmMutualInfoFun`, `Papers.arxiv_2111_05947.symmHammingFun`,
  `Papers.arxiv_2111_05947.mutualInfoY_le_binEntropyBits_publicZeroProb`.

## Source correspondence

- `ecc2022_ps_arxivVersion.tex` (`arXiv:2111.05947v2`), Section III, Lemma 3.1
  (``, `\eqref{reform_obj_enc}`, `\eqref{reform_obj_dec}`,
  `\eqref{char_mutual_info}`, `\eqref{eq:hammingLoss}`).
- `ecc2022_ps_arxivVersion.tex` (`arXiv:2111.05947v2`), Appendix A
  (``,
  `\eqref{mutual_information}`–`\eqref{comput_marginal_output}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2111_05947

/-! ### Base-2 binary entropy -/

section BinaryEntropy

/-- Base-$2$ binary entropy function $H_b(p) = (-p \log p - (1 - p) \log(1 - p)) / \log 2$. -/
def binEntropyBits (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

/-- Definitional unfolding of `binEntropyBits`. -/
lemma binEntropyBits_def (p : ℝ) : binEntropyBits p = Real.binEntropy p / Real.log 2 := by
  rfl

@[simp]
theorem binEntropyBits_zero : binEntropyBits 0 = 0 := by
  simp [binEntropyBits_def]

@[simp]
theorem binEntropyBits_one : binEntropyBits 1 = 0 := by
  simp [binEntropyBits_def]

theorem binEntropyBits_eq_negMulLog_add (p : ℝ) :
    binEntropyBits p = (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2 := by
  rw [binEntropyBits_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

theorem binEntropyBits_symm (p : ℝ) : binEntropyBits (1 - p) = binEntropyBits p := by
  rw [binEntropyBits_eq_negMulLog_add, binEntropyBits_eq_negMulLog_add, sub_sub_cancel, add_comm]

theorem binEntropyBits_eq_logb (p : ℝ) :
    binEntropyBits p = -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p)) := by
  rw [binEntropyBits_eq_negMulLog_add]
  simp only [Real.negMulLog_def, Real.logb]
  ring

private theorem pmfShannonEntropyReal_mkBoolPMF {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    pmfShannonEntropyReal (mkBoolPMF p hp0 hp1) = Real.binEntropy p := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_bool, toReal_mkBoolPMF_true, toReal_mkBoolPMF_false,
    add_comm, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

theorem binEntropyBits_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEntropyBits p := by
  rw [binEntropyBits_def, ← pmfShannonEntropyReal_mkBoolPMF hp0 hp1]
  exact div_nonneg (pmfShannonEntropyReal_nonneg _) (Real.log_pos (by norm_num)).le

theorem binEntropyBits_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : binEntropyBits p ≤ 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [binEntropyBits_def, div_le_one hlog, ← pmfShannonEntropyReal_mkBoolPMF hp0 hp1]
  simpa using pmfShannonEntropyReal_le_log_card (mkBoolPMF p hp0 hp1)

end BinaryEntropy

/-! ### Lemma 3.1 transition quantities and closed-form identities -/

section LemmaCharacterization

private lemma bool_pmf_true_toReal (p : PMF Bool) :
    (p true).toReal = 1 - (p false).toReal := by
  have h := PMF.sum_toReal_eq_one p
  rw [Fintype.sum_bool] at h
  linarith

private lemma channel_true_toReal {α : Type*} (W : DiscreteChannel α Bool) (a : α) :
    (W a true).toReal = 1 - (W a false).toReal :=
  bool_pmf_true_toReal (W a)

/-- Effective channel probability $t_1 = P(\hat{Y} = 0 \mid X = 0, Y = 0) =
\delta_1 \kappa_1 + \delta_2 (1 - \kappa_1)$. -/
def effYProb00 (γe : DiscreteChannel (Bool × Bool) Bool) (γdy : DiscreteChannel Bool Bool) : ℝ :=
  decProb0 γdy * encProb00 γe + decProb1 γdy * (1 - encProb00 γe)

/-- Effective channel probability $t_2 = P(\hat{Y} = 0 \mid X = 0, Y = 1) =
\delta_1 \kappa_2 + \delta_2 (1 - \kappa_2)$. -/
def effYProb01 (γe : DiscreteChannel (Bool × Bool) Bool) (γdy : DiscreteChannel Bool Bool) : ℝ :=
  decProb0 γdy * encProb01 γe + decProb1 γdy * (1 - encProb01 γe)

/-- Effective channel probability $t_3 = P(\hat{Y} = 0 \mid X = 1, Y = 0) =
\delta_1 \kappa_3 + \delta_2 (1 - \kappa_3)$. -/
def effYProb10 (γe : DiscreteChannel (Bool × Bool) Bool) (γdy : DiscreteChannel Bool Bool) : ℝ :=
  decProb0 γdy * encProb10 γe + decProb1 γdy * (1 - encProb10 γe)

/-- Effective channel probability $t_4 = P(\hat{Y} = 0 \mid X = 1, Y = 1) =
\delta_1 \kappa_4 + \delta_2 (1 - \kappa_4)$. -/
def effYProb11 (γe : DiscreteChannel (Bool × Bool) Bool) (γdy : DiscreteChannel Bool Bool) : ℝ :=
  decProb0 γdy * encProb11 γe + decProb1 γdy * (1 - encProb11 γe)

lemma effYProb00_def (γe : DiscreteChannel (Bool × Bool) Bool) (γdy : DiscreteChannel Bool Bool) :
    effYProb00 γe γdy = decProb0 γdy * encProb00 γe + decProb1 γdy * (1 - encProb00 γe) := by
  rfl

lemma effYProb01_def (γe : DiscreteChannel (Bool × Bool) Bool) (γdy : DiscreteChannel Bool Bool) :
    effYProb01 γe γdy = decProb0 γdy * encProb01 γe + decProb1 γdy * (1 - encProb01 γe) := by
  rfl

lemma effYProb10_def (γe : DiscreteChannel (Bool × Bool) Bool) (γdy : DiscreteChannel Bool Bool) :
    effYProb10 γe γdy = decProb0 γdy * encProb10 γe + decProb1 γdy * (1 - encProb10 γe) := by
  rfl

lemma effYProb11_def (γe : DiscreteChannel (Bool × Bool) Bool) (γdy : DiscreteChannel Bool Bool) :
    effYProb11 γe γdy = decProb0 γdy * encProb11 γe + decProb1 γdy * (1 - encProb11 γe) := by
  rfl

private lemma convex_comb_mem_Icc {d₁ d₂ k : ℝ} (hd₁ : d₁ ∈ Icc (0 : ℝ) 1)
    (hd₂ : d₂ ∈ Icc (0 : ℝ) 1) (hk : k ∈ Icc (0 : ℝ) 1) :
    d₁ * k + d₂ * (1 - k) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by nlinarith [hd₁.1, hd₂.1, hk.1, hk.2], by nlinarith [hd₁.2, hd₂.2, hk.1, hk.2]⟩

theorem effYProb00_mem_Icc (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdy : DiscreteChannel Bool Bool) : effYProb00 γe γdy ∈ Icc (0 : ℝ) 1 :=
  convex_comb_mem_Icc (decProb0_mem_Icc γdy) (decProb1_mem_Icc γdy) (encProb00_mem_Icc γe)

theorem effYProb01_mem_Icc (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdy : DiscreteChannel Bool Bool) : effYProb01 γe γdy ∈ Icc (0 : ℝ) 1 :=
  convex_comb_mem_Icc (decProb0_mem_Icc γdy) (decProb1_mem_Icc γdy) (encProb01_mem_Icc γe)

theorem effYProb10_mem_Icc (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdy : DiscreteChannel Bool Bool) : effYProb10 γe γdy ∈ Icc (0 : ℝ) 1 :=
  convex_comb_mem_Icc (decProb0_mem_Icc γdy) (decProb1_mem_Icc γdy) (encProb10_mem_Icc γe)

theorem effYProb11_mem_Icc (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdy : DiscreteChannel Bool Bool) : effYProb11 γe γdy ∈ Icc (0 : ℝ) 1 :=
  convex_comb_mem_Icc (decProb0_mem_Icc γdy) (decProb1_mem_Icc γdy) (encProb11_mem_Icc γe)

/-- Joint probability $P_1 = P(Y = 0, \hat{Y} = 0) = a t_1 + c t_3$. -/
def jointYYhat00 (P : PMF (Bool × Bool)) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdy : DiscreteChannel Bool Bool) : ℝ :=
  prior00 P * effYProb00 γe γdy + prior10 P * effYProb10 γe γdy

/-- Joint probability $P_2 = P(Y = 1, \hat{Y} = 0) = b t_2 + d t_4$. -/
def jointYYhat10 (P : PMF (Bool × Bool)) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdy : DiscreteChannel Bool Bool) : ℝ :=
  prior01 P * effYProb01 γe γdy + prior11 P * effYProb11 γe γdy

lemma jointYYhat00_def (P : PMF (Bool × Bool)) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdy : DiscreteChannel Bool Bool) :
    jointYYhat00 P γe γdy = prior00 P * effYProb00 γe γdy + prior10 P * effYProb10 γe γdy := by
  rfl

lemma jointYYhat10_def (P : PMF (Bool × Bool)) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdy : DiscreteChannel Bool Bool) :
    jointYYhat10 P γe γdy = prior01 P * effYProb01 γe γdy + prior11 P * effYProb11 γe γdy := by
  rfl

theorem jointYYhat00_nonneg (P : PMF (Bool × Bool)) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdy : DiscreteChannel Bool Bool) : 0 ≤ jointYYhat00 P γe γdy := by
  rw [jointYYhat00_def]
  exact add_nonneg (mul_nonneg (prior00_nonneg P) (effYProb00_mem_Icc γe γdy).1)
    (mul_nonneg (prior10_nonneg P) (effYProb10_mem_Icc γe γdy).1)

theorem jointYYhat00_le_publicZeroProb (P : PMF (Bool × Bool))
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdy : DiscreteChannel Bool Bool) :
    jointYYhat00 P γe γdy ≤ publicZeroProb P := by
  rw [jointYYhat00_def, publicZeroProb_def]
  nlinarith [prior00_nonneg P, prior10_nonneg P,
    (effYProb00_mem_Icc γe γdy).2, (effYProb10_mem_Icc γe γdy).2]

theorem jointYYhat10_nonneg (P : PMF (Bool × Bool)) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdy : DiscreteChannel Bool Bool) : 0 ≤ jointYYhat10 P γe γdy := by
  rw [jointYYhat10_def]
  exact add_nonneg (mul_nonneg (prior01_nonneg P) (effYProb01_mem_Icc γe γdy).1)
    (mul_nonneg (prior11_nonneg P) (effYProb11_mem_Icc γe γdy).1)

theorem jointYYhat10_le_one_sub_publicZeroProb (P : PMF (Bool × Bool))
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdy : DiscreteChannel Bool Bool) :
    jointYYhat10 P γe γdy ≤ 1 - publicZeroProb P := by
  rw [jointYYhat10_def, one_sub_publicZeroProb]
  nlinarith [prior01_nonneg P, prior11_nonneg P,
    (effYProb01_mem_Icc γe γdy).2, (effYProb11_mem_Icc γe γdy).2]

theorem jointYYhat00_add_jointYYhat10_mem_Icc (P : PMF (Bool × Bool))
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdy : DiscreteChannel Bool Bool) :
    jointYYhat00 P γe γdy + jointYYhat10 P γe γdy ∈ Icc (0 : ℝ) 1 := by
  refine ⟨add_nonneg (jointYYhat00_nonneg P γe γdy) (jointYYhat10_nonneg P γe γdy), ?_⟩
  linarith [jointYYhat00_le_publicZeroProb P γe γdy,
    jointYYhat10_le_one_sub_publicZeroProb P γe γdy]

/-- Effective private estimation probability $n_1 = P(\hat{X} = 0 \mid X = 0, Y = 0) =
\epsilon_1 \kappa_1 + \epsilon_2 (1 - \kappa_1)$. -/
def effXProb00 (γe : DiscreteChannel (Bool × Bool) Bool) (γdx : DiscreteChannel Bool Bool) : ℝ :=
  decProb0 γdx * encProb00 γe + decProb1 γdx * (1 - encProb00 γe)

/-- Effective private estimation probability $n_2 = P(\hat{X} = 0 \mid X = 0, Y = 1) =
\epsilon_1 \kappa_2 + \epsilon_2 (1 - \kappa_2)$. -/
def effXProb01 (γe : DiscreteChannel (Bool × Bool) Bool) (γdx : DiscreteChannel Bool Bool) : ℝ :=
  decProb0 γdx * encProb01 γe + decProb1 γdx * (1 - encProb01 γe)

/-- Effective private estimation probability $n_3 = P(\hat{X} = 0 \mid X = 1, Y = 0) =
\epsilon_1 \kappa_3 + \epsilon_2 (1 - \kappa_3)$. -/
def effXProb10 (γe : DiscreteChannel (Bool × Bool) Bool) (γdx : DiscreteChannel Bool Bool) : ℝ :=
  decProb0 γdx * encProb10 γe + decProb1 γdx * (1 - encProb10 γe)

/-- Effective private estimation probability $n_4 = P(\hat{X} = 0 \mid X = 1, Y = 1) =
\epsilon_1 \kappa_4 + \epsilon_2 (1 - \kappa_4)$. -/
def effXProb11 (γe : DiscreteChannel (Bool × Bool) Bool) (γdx : DiscreteChannel Bool Bool) : ℝ :=
  decProb0 γdx * encProb11 γe + decProb1 γdx * (1 - encProb11 γe)

lemma effXProb00_def (γe : DiscreteChannel (Bool × Bool) Bool) (γdx : DiscreteChannel Bool Bool) :
    effXProb00 γe γdx = decProb0 γdx * encProb00 γe + decProb1 γdx * (1 - encProb00 γe) := by
  rfl

lemma effXProb01_def (γe : DiscreteChannel (Bool × Bool) Bool) (γdx : DiscreteChannel Bool Bool) :
    effXProb01 γe γdx = decProb0 γdx * encProb01 γe + decProb1 γdx * (1 - encProb01 γe) := by
  rfl

lemma effXProb10_def (γe : DiscreteChannel (Bool × Bool) Bool) (γdx : DiscreteChannel Bool Bool) :
    effXProb10 γe γdx = decProb0 γdx * encProb10 γe + decProb1 γdx * (1 - encProb10 γe) := by
  rfl

lemma effXProb11_def (γe : DiscreteChannel (Bool × Bool) Bool) (γdx : DiscreteChannel Bool Bool) :
    effXProb11 γe γdx = decProb0 γdx * encProb11 γe + decProb1 γdx * (1 - encProb11 γe) := by
  rfl

private lemma jointYYhat_apply_toReal (P : PMF (Bool × Bool))
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdy : DiscreteChannel Bool Bool) (y yh : Bool) :
    (jointYYhat P γe γdy (y, yh)).toReal =
      ∑ xy : Bool × Bool, (P xy).toReal *
        ((γe xy false).toReal * (γdy false yh).toReal +
          (γe xy true).toReal * (γdy true yh).toReal) *
        if xy.2 = y then 1 else 0 := by
  rw [jointYYhat_def, PMF.bind_apply, tsum_fintype]
  have hterm : ∀ xy : Bool × Bool,
      ((P xy) * ((γe xy).bind fun z ↦ (γdy z).map fun yh' ↦ (xy.2, yh')) (y, yh)).toReal =
        (P xy).toReal *
          ((γe xy false).toReal * (γdy false yh).toReal +
            (γe xy true).toReal * (γdy true yh).toReal) *
          if xy.2 = y then 1 else 0 := fun xy ↦ by
    rw [ENNReal.toReal_mul, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
      ENNReal.toReal_add (ENNReal.mul_ne_top ((γe xy).apply_ne_top _)
        (((γdy true).map _).apply_ne_top _))
        (ENNReal.mul_ne_top ((γe xy).apply_ne_top _) (((γdy false).map _).apply_ne_top _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hmap : ∀ z : Bool, (((γdy z).map fun yh' ↦ (xy.2, yh')) (y, yh)).toReal =
        if xy.2 = y then (γdy z yh).toReal else 0 := fun z ↦ by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      cases xy.2 <;> cases y <;> cases yh <;> simp
    rw [hmap false, hmap true]
    by_cases hy : xy.2 = y <;> simp [hy, add_comm]
  rw [ENNReal.toReal_sum fun xy _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top P xy) (PMF.apply_ne_top (PMF.bind _ _) _)]
  exact Finset.sum_congr rfl fun xy _ ↦ hterm xy

@[simp]
theorem toReal_jointYYhat_false_false (P : PMF (Bool × Bool))
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdy : DiscreteChannel Bool Bool) :
    (jointYYhat P γe γdy (false, false)).toReal = jointYYhat00 P γe γdy := by
  rw [jointYYhat_apply_toReal, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  simp only [Bool.true_eq_false, ↓reduceIte, channel_true_toReal]
  rw [jointYYhat00_def, effYProb00_def, effYProb10_def, prior00_def, prior10_def,
    encProb00_def, encProb10_def, decProb0_def, decProb1_def]
  ring

@[simp]
theorem toReal_jointYYhat_true_false (P : PMF (Bool × Bool))
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdy : DiscreteChannel Bool Bool) :
    (jointYYhat P γe γdy (true, false)).toReal = jointYYhat10 P γe γdy := by
  rw [jointYYhat_apply_toReal, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, channel_true_toReal]
  rw [jointYYhat10_def, effYProb01_def, effYProb11_def, prior01_def, prior11_def,
    encProb01_def, encProb11_def, decProb0_def, decProb1_def]
  ring

@[simp]
theorem toReal_jointYYhat_false_true (P : PMF (Bool × Bool))
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdy : DiscreteChannel Bool Bool) :
    (jointYYhat P γe γdy (false, true)).toReal = publicZeroProb P - jointYYhat00 P γe γdy := by
  rw [jointYYhat_apply_toReal, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  simp only [Bool.true_eq_false, ↓reduceIte, channel_true_toReal]
  rw [publicZeroProb_def, jointYYhat00_def, effYProb00_def, effYProb10_def, prior00_def,
    prior10_def, encProb00_def, encProb10_def, decProb0_def, decProb1_def]
  ring

@[simp]
theorem toReal_jointYYhat_true_true (P : PMF (Bool × Bool))
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdy : DiscreteChannel Bool Bool) :
    (jointYYhat P γe γdy (true, true)).toReal =
      1 - publicZeroProb P - jointYYhat10 P γe γdy := by
  rw [jointYYhat_apply_toReal, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, channel_true_toReal]
  rw [one_sub_publicZeroProb, jointYYhat10_def, effYProb01_def, effYProb11_def, prior01_def,
    prior11_def, encProb01_def, encProb11_def, decProb0_def, decProb1_def]
  ring

private lemma jointXXhat_apply_toReal (P : PMF (Bool × Bool))
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdx : DiscreteChannel Bool Bool) (x xh : Bool) :
    (jointXXhat P γe γdx (x, xh)).toReal =
      ∑ xy : Bool × Bool, (P xy).toReal *
        ((γe xy false).toReal * (γdx false xh).toReal +
          (γe xy true).toReal * (γdx true xh).toReal) *
        if xy.1 = x then 1 else 0 := by
  rw [jointXXhat_def, PMF.bind_apply, tsum_fintype]
  have hterm : ∀ xy : Bool × Bool,
      ((P xy) * ((γe xy).bind fun z ↦ (γdx z).map fun xh' ↦ (xy.1, xh')) (x, xh)).toReal =
        (P xy).toReal *
          ((γe xy false).toReal * (γdx false xh).toReal +
            (γe xy true).toReal * (γdx true xh).toReal) *
          if xy.1 = x then 1 else 0 := fun xy ↦ by
    rw [ENNReal.toReal_mul, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
      ENNReal.toReal_add (ENNReal.mul_ne_top ((γe xy).apply_ne_top _)
        (((γdx true).map _).apply_ne_top _))
        (ENNReal.mul_ne_top ((γe xy).apply_ne_top _) (((γdx false).map _).apply_ne_top _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hmap : ∀ z : Bool, (((γdx z).map fun xh' ↦ (xy.1, xh')) (x, xh)).toReal =
        if xy.1 = x then (γdx z xh).toReal else 0 := fun z ↦ by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      cases xy.1 <;> cases x <;> cases xh <;> simp
    rw [hmap false, hmap true]
    by_cases hx : xy.1 = x <;> simp [hx, add_comm]
  rw [ENNReal.toReal_sum fun xy _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top P xy) (PMF.apply_ne_top (PMF.bind _ _) _)]
  exact Finset.sum_congr rfl fun xy _ ↦ hterm xy

private lemma measureReal_fst_jointYYhat (P : PMF (Bool × Bool))
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdy : DiscreteChannel Bool Bool) (y : Bool) :
    (jointYYhat P γe γdy).toMeasure.fst.real {y} =
      (jointYYhat P γe γdy (y, false)).toReal + (jointYYhat P γe γdy (y, true)).toReal := by
  rw [Measure.real, Measure.fst_apply (measurableSet_singleton y),
    show Prod.fst ⁻¹' ({y} : Set Bool) = ({(y, false)} ∪ {(y, true)} : Set (Bool × Bool)) by
      ext ⟨a, b⟩; cases b <;> simp [eq_comm],
    measure_union (by simp) (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ENNReal.toReal_add (PMF.apply_ne_top (jointYYhat P γe γdy) _)
      (PMF.apply_ne_top (jointYYhat P γe γdy) _)]

private lemma measureReal_snd_jointYYhat (P : PMF (Bool × Bool))
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdy : DiscreteChannel Bool Bool) (yh : Bool) :
    (jointYYhat P γe γdy).toMeasure.snd.real {yh} =
      (jointYYhat P γe γdy (false, yh)).toReal + (jointYYhat P γe γdy (true, yh)).toReal := by
  rw [Measure.real, Measure.snd_apply (measurableSet_singleton yh),
    show Prod.snd ⁻¹' ({yh} : Set Bool) = ({(false, yh)} ∪ {(true, yh)} : Set (Bool × Bool)) by
      ext ⟨a, b⟩; cases a <;> simp [eq_comm],
    measure_union (by simp) (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ENNReal.toReal_add (PMF.apply_ne_top (jointYYhat P γe γdy) _)
      (PMF.apply_ne_top (jointYYhat P γe γdy) _)]

/-- Closed-form mutual information formula for general stochastic encoder and decoder channels
without requiring encoder symmetry:
$I(Y; \hat{Y}) = H_b(q_1) + H_b(P_1 + P_2) + P_1 \log_2 P_1 + P_2 \log_2 P_2 +
(q_1 - P_1)\log_2(q_1 - P_1) + (1 - q_1 - P_2)\log_2(1 - q_1 - P_2)$. -/
theorem mutualInfoY_eq_formula (P : PMF (Bool × Bool)) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdy : DiscreteChannel Bool Bool) :
    mutualInfoY P γe γdy =
      binEntropyBits (publicZeroProb P) +
        binEntropyBits (jointYYhat00 P γe γdy + jointYYhat10 P γe γdy) +
        jointYYhat00 P γe γdy * Real.logb 2 (jointYYhat00 P γe γdy) +
        jointYYhat10 P γe γdy * Real.logb 2 (jointYYhat10 P γe γdy) +
        (publicZeroProb P - jointYYhat00 P γe γdy) *
          Real.logb 2 (publicZeroProb P - jointYYhat00 P γe γdy) +
        (1 - publicZeroProb P - jointYYhat10 P γe γdy) *
          Real.logb 2 (1 - publicZeroProb P - jointYYhat10 P γe γdy) := by
  set μ := (jointYYhat P γe γdy).toMeasure
  have hfst : shannonEntropyReal μ.fst =
      Real.negMulLog (publicZeroProb P) + Real.negMulLog (1 - publicZeroProb P) := by
    rw [shannonEntropyReal_def, Fintype.sum_bool, measureReal_fst_jointYYhat P γe γdy false,
      measureReal_fst_jointYYhat P γe γdy true, toReal_jointYYhat_false_false,
      toReal_jointYYhat_false_true, toReal_jointYYhat_true_false, toReal_jointYYhat_true_true]
    ring_nf
  have hsnd : shannonEntropyReal μ.snd =
      Real.negMulLog (jointYYhat00 P γe γdy + jointYYhat10 P γe γdy) +
        Real.negMulLog (1 - (jointYYhat00 P γe γdy + jointYYhat10 P γe γdy)) := by
    rw [shannonEntropyReal_def, Fintype.sum_bool, measureReal_snd_jointYYhat P γe γdy false,
      measureReal_snd_jointYYhat P γe γdy true, toReal_jointYYhat_false_false,
      toReal_jointYYhat_true_false, toReal_jointYYhat_false_true, toReal_jointYYhat_true_true]
    ring_nf
  have hjoint : shannonEntropyReal μ =
      Real.negMulLog (jointYYhat00 P γe γdy) + Real.negMulLog (jointYYhat10 P γe γdy) +
        Real.negMulLog (publicZeroProb P - jointYYhat00 P γe γdy) +
        Real.negMulLog (1 - publicZeroProb P - jointYYhat10 P γe γdy) := by
    rw [shannonEntropyReal_def, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool]
    simp only [μ, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rw [toReal_jointYYhat_false_false, toReal_jointYYhat_false_true,
      toReal_jointYYhat_true_false, toReal_jointYYhat_true_true]
    ring
  rw [mutualInfoY_def, toReal_mutualInfo_eq μ, hfst, hsnd, hjoint,
    binEntropyBits_eq_negMulLog_add, binEntropyBits_eq_negMulLog_add]
  simp only [Real.negMulLog_def, Real.logb]
  ring

/-- Marginal entropy upper bound: for all priors `P`, encoders `γe`, and decoders `γdy`,
$I(Y; \hat{Y}) \le H_b(q_1)$. -/
theorem mutualInfoY_le_binEntropyBits_publicZeroProb (P : PMF (Bool × Bool))
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdy : DiscreteChannel Bool Bool) :
    mutualInfoY P γe γdy ≤ binEntropyBits (publicZeroProb P) := by
  set μ := (jointYYhat P γe γdy).toMeasure
  have hfst : shannonEntropyReal μ.fst = Real.binEntropy (publicZeroProb P) := by
    rw [shannonEntropyReal_def, Fintype.sum_bool, measureReal_fst_jointYYhat P γe γdy false,
      measureReal_fst_jointYYhat P γe γdy true, toReal_jointYYhat_false_false,
      toReal_jointYYhat_false_true, toReal_jointYYhat_true_false, toReal_jointYYhat_true_true,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    ring_nf
  have hle : (InformationTheory.mutualInfo μ).toReal ≤ Real.binEntropy (publicZeroProb P) := by
    linarith [toReal_mutualInfo_eq μ, shannonEntropyReal_eq_snd_add_condEntropyReal μ,
      condEntropyReal_nonneg μ, hfst]
  rw [mutualInfoY_def, binEntropyBits_def]
  exact div_le_div_of_nonneg_right hle (Real.log_pos (by norm_num)).le

/-- Closed-form expected Hamming distortion formula for general stochastic encoder and decoder
channels without requiring encoder symmetry:
$\mathbb{E}[d_H(X, \hat{X})] = a(1 - n_1) + b(1 - n_2) + c n_3 + d n_4$. -/
theorem hammingLossX_eq_formula (P : PMF (Bool × Bool)) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdx : DiscreteChannel Bool Bool) :
    hammingLossX P γe γdx =
      prior00 P * (1 - effXProb00 γe γdx) + prior01 P * (1 - effXProb01 γe γdx) +
        prior10 P * effXProb10 γe γdx + prior11 P * effXProb11 γe γdx := by
  rw [hammingLossX_eq_sum_ne, jointXXhat_apply_toReal, jointXXhat_apply_toReal]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
    Bool.true_eq_false, channel_true_toReal]
  rw [effXProb00_def, effXProb01_def, effXProb10_def, effXProb11_def,
    prior00_def, prior01_def, prior10_def, prior11_def,
    encProb00_def, encProb01_def, encProb10_def, encProb11_def, decProb0_def, decProb1_def]
  ring

/-- Closed-form encoder objective formula for general stochastic encoder and decoder channels. -/
theorem encoderObj_eq_formula (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool) :
    encoderObj P ρ γe γdx γdy =
      (binEntropyBits (publicZeroProb P) +
        binEntropyBits (jointYYhat00 P γe γdy + jointYYhat10 P γe γdy) +
        jointYYhat00 P γe γdy * Real.logb 2 (jointYYhat00 P γe γdy) +
        jointYYhat10 P γe γdy * Real.logb 2 (jointYYhat10 P γe γdy) +
        (publicZeroProb P - jointYYhat00 P γe γdy) *
          Real.logb 2 (publicZeroProb P - jointYYhat00 P γe γdy) +
        (1 - publicZeroProb P - jointYYhat10 P γe γdy) *
          Real.logb 2 (1 - publicZeroProb P - jointYYhat10 P γe γdy)) +
      ρ * (prior00 P * (1 - effXProb00 γe γdx) + prior01 P * (1 - effXProb01 γe γdx) +
        prior10 P * effXProb10 γe γdx + prior11 P * effXProb11 γe γdx) := by
  rw [encoderObj_def, mutualInfoY_eq_formula, hammingLossX_eq_formula]

/-- Closed-form decoder objective formula for general stochastic encoder and decoder channels. -/
theorem decoderObj_eq_formula (P : PMF (Bool × Bool)) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdx γdy : DiscreteChannel Bool Bool) :
    decoderObj P γe γdx γdy =
      (binEntropyBits (publicZeroProb P) +
        binEntropyBits (jointYYhat00 P γe γdy + jointYYhat10 P γe γdy) +
        jointYYhat00 P γe γdy * Real.logb 2 (jointYYhat00 P γe γdy) +
        jointYYhat10 P γe γdy * Real.logb 2 (jointYYhat10 P γe γdy) +
        (publicZeroProb P - jointYYhat00 P γe γdy) *
          Real.logb 2 (publicZeroProb P - jointYYhat00 P γe γdy) +
        (1 - publicZeroProb P - jointYYhat10 P γe γdy) *
          Real.logb 2 (1 - publicZeroProb P - jointYYhat10 P γe γdy)) -
      (prior00 P * (1 - effXProb00 γe γdx) + prior01 P * (1 - effXProb01 γe γdx) +
        prior10 P * effXProb10 γe γdx + prior11 P * effXProb11 γe γdx) := by
  rw [decoderObj_def, mutualInfoY_eq_formula, hammingLossX_eq_formula]

end LemmaCharacterization

/-! ### Symmetric-encoder real-coordinate formulas -/

section SymmetricFormulas

/-- Closed-form base-$2$ mutual information $I(Y; \hat{Y})$ for a symmetric encoder as a real
function of $(\delta_1, \delta_2, \kappa_1, \kappa_2) \in \mathbb{R}^4$. -/
def symmMutualInfoFun (P : PMF (Bool × Bool)) (δ₁ δ₂ κ₁ κ₂ : ℝ) : ℝ :=
  let t₁ := δ₁ * κ₁ + δ₂ * (1 - κ₁)
  let t₂ := δ₁ * κ₂ + δ₂ * (1 - κ₂)
  let t₃ := δ₁ * (1 - κ₂) + δ₂ * κ₂
  let t₄ := δ₁ * (1 - κ₁) + δ₂ * κ₁
  let q₁ := publicZeroProb P
  let p₁ := prior00 P * t₁ + prior10 P * t₃
  let p₂ := prior01 P * t₂ + prior11 P * t₄
  binEntropyBits q₁ + binEntropyBits (p₁ + p₂) +
    p₁ * Real.logb 2 p₁ + p₂ * Real.logb 2 p₂ +
    (q₁ - p₁) * Real.logb 2 (q₁ - p₁) + (1 - q₁ - p₂) * Real.logb 2 (1 - q₁ - p₂)

lemma symmMutualInfoFun_def (P : PMF (Bool × Bool)) (δ₁ δ₂ κ₁ κ₂ : ℝ) :
    symmMutualInfoFun P δ₁ δ₂ κ₁ κ₂ =
      let t₁ := δ₁ * κ₁ + δ₂ * (1 - κ₁)
      let t₂ := δ₁ * κ₂ + δ₂ * (1 - κ₂)
      let t₃ := δ₁ * (1 - κ₂) + δ₂ * κ₂
      let t₄ := δ₁ * (1 - κ₁) + δ₂ * κ₁
      let q₁ := publicZeroProb P
      let p₁ := prior00 P * t₁ + prior10 P * t₃
      let p₂ := prior01 P * t₂ + prior11 P * t₄
      binEntropyBits q₁ + binEntropyBits (p₁ + p₂) +
        p₁ * Real.logb 2 p₁ + p₂ * Real.logb 2 p₂ +
        (q₁ - p₁) * Real.logb 2 (q₁ - p₁) +
        (1 - q₁ - p₂) * Real.logb 2 (1 - q₁ - p₂) := by rfl

/-- Closed-form expected Hamming distortion $\mathbb{E}[d_H(X, \hat{X})]$ for a symmetric encoder
as a real function of $(\epsilon_1, \epsilon_2, \kappa_1, \kappa_2) \in \mathbb{R}^4$. -/
def symmHammingFun (P : PMF (Bool × Bool)) (ε₁ ε₂ κ₁ κ₂ : ℝ) : ℝ :=
  let θ := κ₁ * agreeProb P + κ₂ * disagreeProb P
  privateZeroProb P + ε₁ * (privateOneProb P - θ) + ε₂ * (θ - privateZeroProb P)

lemma symmHammingFun_def (P : PMF (Bool × Bool)) (ε₁ ε₂ κ₁ κ₂ : ℝ) :
    symmHammingFun P ε₁ ε₂ κ₁ κ₂ =
      let θ := κ₁ * agreeProb P + κ₂ * disagreeProb P
      privateZeroProb P + ε₁ * (privateOneProb P - θ) + ε₂ * (θ - privateZeroProb P) := by rfl

@[simp]
theorem mutualInfoY_mkSymmetricEncoder (P : PMF (Bool × Bool))
    {κ₁ κ₂ δ₁ δ₂ : ℝ} (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1)
    (hδ₁ : δ₁ ∈ Icc (0 : ℝ) 1) (hδ₂ : δ₂ ∈ Icc (0 : ℝ) 1) :
    mutualInfoY P (mkSymmetricEncoder κ₁ κ₂ hκ₁ hκ₂) (mkDecoder δ₁ δ₂ hδ₁ hδ₂) =
      symmMutualInfoFun P δ₁ δ₂ κ₁ κ₂ := by
  rw [mutualInfoY_eq_formula, symmMutualInfoFun_def, jointYYhat00_def, jointYYhat10_def,
    effYProb00_def, effYProb01_def, effYProb10_def, effYProb11_def]
  simp only [encProb00_mkSymmetricEncoder, encProb01_mkSymmetricEncoder,
    encProb10_mkSymmetricEncoder, encProb11_mkSymmetricEncoder,
    decProb0_mkDecoder, decProb1_mkDecoder, sub_sub_cancel]

@[simp]
theorem hammingLossX_mkSymmetricEncoder (P : PMF (Bool × Bool))
    {κ₁ κ₂ ε₁ ε₂ : ℝ} (hκ₁ : κ₁ ∈ Icc (0 : ℝ) 1) (hκ₂ : κ₂ ∈ Icc (0 : ℝ) 1)
    (hε₁ : ε₁ ∈ Icc (0 : ℝ) 1) (hε₂ : ε₂ ∈ Icc (0 : ℝ) 1) :
    hammingLossX P (mkSymmetricEncoder κ₁ κ₂ hκ₁ hκ₂) (mkDecoder ε₁ ε₂ hε₁ hε₂) =
      symmHammingFun P ε₁ ε₂ κ₁ κ₂ := by
  rw [hammingLossX_eq_formula, symmHammingFun_def, effXProb00_def, effXProb01_def,
    effXProb10_def, effXProb11_def, privateZeroProb_def, privateOneProb_def,
    agreeProb_def, disagreeProb_def]
  simp only [encProb00_mkSymmetricEncoder, encProb01_mkSymmetricEncoder,
    encProb10_mkSymmetricEncoder, encProb11_mkSymmetricEncoder,
    decProb0_mkDecoder, decProb1_mkDecoder]
  ring

end SymmetricFormulas

end Papers.arxiv_2111_05947
