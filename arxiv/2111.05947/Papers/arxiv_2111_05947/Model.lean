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

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.Optimization.GameTheory.Basic
public import TauCeti.InformationTheory.Hamming

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Binary Privacy Signaling Game: Model, Channels, Objectives, and Equilibria

Formalizes the binary-alphabet privacy signaling game of Stavrou, Sarıtaş, and Skoglund
(`arXiv:2111.05947v2`) under standard Lean axioms:

- Correlated binary source $(X, Y) \in \{0, 1\}^2$ (`Bool × Bool`) modeled as a `PMF (Bool × Bool)`
  with cell probabilities $(a, b, c, d)$ summing to $1$.
- Stochastic encoder $\gamma^e : \{0, 1\}^2 \to \mathrm{PMF}(\{0, 1\})$ parameterized by
  $(\kappa_1, \kappa_2, \kappa_3, \kappa_4) \in [0, 1]^4$, and symmetric encoder restriction
  `IsSymmetricEncoder` ($\kappa_3 = 1 - \kappa_2$, $\kappa_4 = 1 - \kappa_1$).
- Stochastic decoders $\gamma^{d_y}, \gamma^{d_x} : \{0, 1\} \to \mathrm{PMF}(\{0, 1\})$
  parameterized by $(\delta_1, \delta_2), (\epsilon_1, \epsilon_2) \in [0, 1]^2$.
- Base-$2$ mutual information $I(Y; \hat{Y})$ (`mutualInfoY`), expected Hamming distortion
  $\mathbb{E}[d_H(X, \hat{X})]$ (`hammingLossX`), encoder objective $J^e = I(Y; \hat{Y}) +
  \rho \mathbb{E}[d_H(X, \hat{X})]$, decoder objective $J^d = I(Y; \hat{Y}) -
  \mathbb{E}[d_H(X, \hat{X})]$, and Nash and Stackelberg equilibrium predicates.

## Main declarations

- `Papers.arxiv_2111_05947.mkBoolPMF`, `Papers.arxiv_2111_05947.mkSourcePMF`,
  `Papers.arxiv_2111_05947.prior00`, `prior01`, `prior10`, `prior11`, `publicZeroProb`,
  `privateZeroProb`, `privateOneProb`, `agreeProb`, `disagreeProb`.
- `Papers.arxiv_2111_05947.mkEncoder`, `Papers.arxiv_2111_05947.IsSymmetricEncoder`,
  `Papers.arxiv_2111_05947.mkSymmetricEncoder`, `Papers.arxiv_2111_05947.mkDecoder`,
  `Papers.arxiv_2111_05947.IsPureSymmetricEncoder`, `Papers.arxiv_2111_05947.IsPureDecoder`,
  `Papers.arxiv_2111_05947.IsPureAntiDiagDecoder`.
- `Papers.arxiv_2111_05947.jointYYhat`, `Papers.arxiv_2111_05947.jointXXhat`,
  `Papers.arxiv_2111_05947.mutualInfoY`, `Papers.arxiv_2111_05947.hammingLossX`,
  `Papers.arxiv_2111_05947.encoderObj`, `Papers.arxiv_2111_05947.decoderObj`.
- `Papers.arxiv_2111_05947.IsPrivacyNashEquilibrium`,
  `Papers.arxiv_2111_05947.IsSymmetricPrivacyNashEquilibrium`,
  `Papers.arxiv_2111_05947.IsPurePrivacyNashEquilibrium`,
  `Papers.arxiv_2111_05947.IsPrivacyStackelbergEquilibrium`,
  `Papers.arxiv_2111_05947.IsPrivacyStackelbergEquilibrium.isSymmetric`,
  `Papers.arxiv_2111_05947.IsSymmetricPrivacyStackelbergEquilibrium`,
  `Papers.arxiv_2111_05947.IsStrongSymmetricPrivacyStackelbergEquilibrium`.

## Source correspondence

- `ecc2022_ps_arxivVersion.tex` (`arXiv:2111.05947v2`), Section II (``):
  joint source prior `\eqref{joint_prob_input_messages}`, encoder objective `\eqref{obj_fun_enc}`,
  Hamming distortion `\eqref{distortion_function}`, decoder objective `\eqref{obj_fun_dec}`,
  Nash equilibrium `\eqref{eq:nashEquilibrium}`, and Stackelberg equilibrium (lines 250–256).
- `ecc2022_ps_arxivVersion.tex` (`arXiv:2111.05947v2`), Section III (``):
  transition probability matrices `\eqref{trans_prob_enc}`, `\eqref{trans_prob_dec_1}`,
  `\eqref{trans_prob_dec_2}`, and Assumption 3.1 (``).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2111_05947

/-! ### Binary probability mass functions and correlated source distributions -/

section Distributions

/-- Constructs a binary `PMF Bool` assigning mass `p` to `false` ($0$) and `1 - p` to `true` ($1$)
for `p ∈ [0, 1]`. -/
def mkBoolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal (1 - p) else ENNReal.ofReal p) (by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_add (sub_nonneg.2 hp1) hp0, sub_add_cancel, ENNReal.ofReal_one])

/-- Definitional unfolding of `mkBoolPMF`. -/
lemma mkBoolPMF_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    mkBoolPMF p hp0 hp1 =
      PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal (1 - p) else ENNReal.ofReal p) (by
        rw [Fintype.sum_bool]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← ENNReal.ofReal_add (sub_nonneg.2 hp1) hp0, sub_add_cancel,
          ENNReal.ofReal_one]) := by rfl

/-- Evaluation of `mkBoolPMF p` at `false` ($0$). -/
@[simp, grind =]
theorem mkBoolPMF_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    mkBoolPMF p hp0 hp1 false = ENNReal.ofReal p := by
  simp [mkBoolPMF_def]

/-- Evaluation of `mkBoolPMF p` at `true` ($1$). -/
@[simp, grind =]
theorem mkBoolPMF_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    mkBoolPMF p hp0 hp1 true = ENNReal.ofReal (1 - p) := by
  simp [mkBoolPMF_def]

/-- Real-valued mass of `mkBoolPMF p` at `false`. -/
theorem toReal_mkBoolPMF_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (mkBoolPMF p hp0 hp1 false).toReal = p := by
  simp [hp0]

/-- Real-valued mass of `mkBoolPMF p` at `true`. -/
theorem toReal_mkBoolPMF_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (mkBoolPMF p hp0 hp1 true).toReal = 1 - p := by
  simp [sub_nonneg.2 hp1]

/-- Extensionality for `PMF Bool` by checking `false` and `true`. -/
theorem pmf_bool_ext {p q : PMF Bool} (h0 : p false = q false) (h1 : p true = q true) :
    p = q := by
  ext b
  cases b <;> assumption

private lemma pmf_apply_toReal_le_one {α : Type*} (p : PMF α) (x : α) :
    (p x).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p x)

/-- Any `p : PMF Bool` equals `mkBoolPMF (p false).toReal ...`. -/
theorem eq_mkBoolPMF (p : PMF Bool) :
    p = mkBoolPMF (p false).toReal ENNReal.toReal_nonneg
      (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p false)) := by
  refine pmf_bool_ext ?_ ?_
  · rw [mkBoolPMF_false, ENNReal.ofReal_toReal (PMF.apply_ne_top p false)]
  · have hsum : (p false).toReal + (p true).toReal = 1 := by
      have h := PMF.sum_toReal_eq_one p
      rwa [Fintype.sum_bool, add_comm] at h
    rw [mkBoolPMF_true, show 1 - (p false).toReal = (p true).toReal by linarith,
      ENNReal.ofReal_toReal (PMF.apply_ne_top p true)]

/-- Constructs a joint `PMF (Bool × Bool)` on `(X, Y)` from cell probabilities `(a, b, c, d)`
with $a = P(0, 0)$, $b = P(0, 1)$, $c = P(1, 0)$, and $d = P(1, 1)$. -/
def mkSourcePMF (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsum : a + b + c + d = 1) : PMF (Bool × Bool) :=
  PMF.ofFintype (fun xy : Bool × Bool ↦
    match xy with
    | (false, false) => ENNReal.ofReal a
    | (false, true) => ENNReal.ofReal b
    | (true, false) => ENNReal.ofReal c
    | (true, true) => ENNReal.ofReal d) (by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    dsimp only
    rw [← ENNReal.ofReal_add hb ha, ← ENNReal.ofReal_add hd hc,
      ← ENNReal.ofReal_add (add_nonneg hd hc) (add_nonneg hb ha)]
    rw [show d + c + (b + a) = a + b + c + d by ring, hsum, ENNReal.ofReal_one])

/-- Definitional unfolding of `mkSourcePMF`. -/
lemma mkSourcePMF_def (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsum : a + b + c + d = 1) :
    mkSourcePMF a b c d ha hb hc hd hsum =
      PMF.ofFintype (fun xy : Bool × Bool ↦
        match xy with
        | (false, false) => ENNReal.ofReal a
        | (false, true) => ENNReal.ofReal b
        | (true, false) => ENNReal.ofReal c
        | (true, true) => ENNReal.ofReal d) (by
        rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
        dsimp only
        rw [← ENNReal.ofReal_add hb ha, ← ENNReal.ofReal_add hd hc,
          ← ENNReal.ofReal_add (add_nonneg hd hc) (add_nonneg hb ha)]
        rw [show d + c + (b + a) = a + b + c + d by ring, hsum, ENNReal.ofReal_one]) := by rfl

/-- Prior probability $a = P(X = 0, Y = 0)$. -/
def prior00 (P : PMF (Bool × Bool)) : ℝ := (P (false, false)).toReal

/-- Prior probability $b = P(X = 0, Y = 1)$. -/
def prior01 (P : PMF (Bool × Bool)) : ℝ := (P (false, true)).toReal

/-- Prior probability $c = P(X = 1, Y = 0)$. -/
def prior10 (P : PMF (Bool × Bool)) : ℝ := (P (true, false)).toReal

/-- Prior probability $d = P(X = 1, Y = 1)$. -/
def prior11 (P : PMF (Bool × Bool)) : ℝ := (P (true, true)).toReal

/-- Definitional unfolding of `prior00`. -/
lemma prior00_def (P : PMF (Bool × Bool)) : prior00 P = (P (false, false)).toReal := by rfl

/-- Definitional unfolding of `prior01`. -/
lemma prior01_def (P : PMF (Bool × Bool)) : prior01 P = (P (false, true)).toReal := by rfl

/-- Definitional unfolding of `prior10`. -/
lemma prior10_def (P : PMF (Bool × Bool)) : prior10 P = (P (true, false)).toReal := by rfl

/-- Definitional unfolding of `prior11`. -/
lemma prior11_def (P : PMF (Bool × Bool)) : prior11 P = (P (true, true)).toReal := by rfl

@[simp, grind =]
theorem prior00_mkSourcePMF (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsum : a + b + c + d = 1) :
    prior00 (mkSourcePMF a b c d ha hb hc hd hsum) = a := by
  simp [prior00_def, mkSourcePMF_def, ha]

@[simp, grind =]
theorem prior01_mkSourcePMF (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsum : a + b + c + d = 1) :
    prior01 (mkSourcePMF a b c d ha hb hc hd hsum) = b := by
  simp [prior01_def, mkSourcePMF_def, hb]

@[simp, grind =]
theorem prior10_mkSourcePMF (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsum : a + b + c + d = 1) :
    prior10 (mkSourcePMF a b c d ha hb hc hd hsum) = c := by
  simp [prior10_def, mkSourcePMF_def, hc]

@[simp, grind =]
theorem prior11_mkSourcePMF (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsum : a + b + c + d = 1) :
    prior11 (mkSourcePMF a b c d ha hb hc hd hsum) = d := by
  simp [prior11_def, mkSourcePMF_def, hd]

theorem prior00_nonneg (P : PMF (Bool × Bool)) : 0 ≤ prior00 P := ENNReal.toReal_nonneg
theorem prior01_nonneg (P : PMF (Bool × Bool)) : 0 ≤ prior01 P := ENNReal.toReal_nonneg
theorem prior10_nonneg (P : PMF (Bool × Bool)) : 0 ≤ prior10 P := ENNReal.toReal_nonneg
theorem prior11_nonneg (P : PMF (Bool × Bool)) : 0 ≤ prior11 P := ENNReal.toReal_nonneg

theorem prior00_le_one (P : PMF (Bool × Bool)) : prior00 P ≤ 1 :=
  pmf_apply_toReal_le_one P _
theorem prior01_le_one (P : PMF (Bool × Bool)) : prior01 P ≤ 1 :=
  pmf_apply_toReal_le_one P _
theorem prior10_le_one (P : PMF (Bool × Bool)) : prior10 P ≤ 1 :=
  pmf_apply_toReal_le_one P _
theorem prior11_le_one (P : PMF (Bool × Bool)) : prior11 P ≤ 1 :=
  pmf_apply_toReal_le_one P _

/-- Normalization identity $a + b + c + d = 1$ for any `P : PMF (Bool × Bool)`. -/
theorem prior_sum_eq_one (P : PMF (Bool × Bool)) :
    prior00 P + prior01 P + prior10 P + prior11 P = 1 := by
  have h := PMF.sum_toReal_eq_one P
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at h
  rw [prior00_def, prior01_def, prior10_def, prior11_def]
  linarith

/-- Complement identity $d = 1 - (a + b + c)$. -/
theorem prior11_eq_one_sub (P : PMF (Bool × Bool)) :
    prior11 P = 1 - (prior00 P + prior01 P + prior10 P) := by
  linarith [prior_sum_eq_one P]

/-- Marginal public message probability $q_1 = P(Y = 0) = a + c$. -/
def publicZeroProb (P : PMF (Bool × Bool)) : ℝ := prior00 P + prior10 P

/-- Definitional unfolding of `publicZeroProb`. -/
lemma publicZeroProb_def (P : PMF (Bool × Bool)) :
    publicZeroProb P = prior00 P + prior10 P := by rfl

theorem publicZeroProb_nonneg (P : PMF (Bool × Bool)) : 0 ≤ publicZeroProb P :=
  add_nonneg (prior00_nonneg P) (prior10_nonneg P)

theorem publicZeroProb_le_one (P : PMF (Bool × Bool)) : publicZeroProb P ≤ 1 := by
  rw [publicZeroProb_def]
  linarith [prior_sum_eq_one P, prior01_nonneg P, prior11_nonneg P]

theorem one_sub_publicZeroProb (P : PMF (Bool × Bool)) :
    1 - publicZeroProb P = prior01 P + prior11 P := by
  rw [publicZeroProb_def]
  linarith [prior_sum_eq_one P]

/-- Marginal private message probability $P(X = 0) = a + b$. -/
def privateZeroProb (P : PMF (Bool × Bool)) : ℝ := prior00 P + prior01 P

/-- Marginal private message probability $P(X = 1) = c + d$. -/
def privateOneProb (P : PMF (Bool × Bool)) : ℝ := prior10 P + prior11 P

/-- Diagonal agreement probability $P(X = Y) = a + d$. -/
def agreeProb (P : PMF (Bool × Bool)) : ℝ := prior00 P + prior11 P

/-- Anti-diagonal disagreement probability $P(X \neq Y) = b + c$. -/
def disagreeProb (P : PMF (Bool × Bool)) : ℝ := prior01 P + prior10 P

lemma privateZeroProb_def (P : PMF (Bool × Bool)) :
    privateZeroProb P = prior00 P + prior01 P := by rfl

lemma privateOneProb_def (P : PMF (Bool × Bool)) :
    privateOneProb P = prior10 P + prior11 P := by rfl

lemma agreeProb_def (P : PMF (Bool × Bool)) :
    agreeProb P = prior00 P + prior11 P := by rfl

lemma disagreeProb_def (P : PMF (Bool × Bool)) :
    disagreeProb P = prior01 P + prior10 P := by rfl

theorem privateZeroProb_add_privateOneProb (P : PMF (Bool × Bool)) :
    privateZeroProb P + privateOneProb P = 1 := by
  rw [privateZeroProb_def, privateOneProb_def]
  linarith [prior_sum_eq_one P]

theorem agreeProb_add_disagreeProb (P : PMF (Bool × Bool)) :
    agreeProb P + disagreeProb P = 1 := by
  rw [agreeProb_def, disagreeProb_def]
  linarith [prior_sum_eq_one P]

end Distributions

/-! ### Stochastic encoder and decoder channels and symmetric encoder assumption -/

section Channels

/-- Encoder probability $\kappa_1 = P^e(Z = 0 \mid X = 0, Y = 0)$. -/
def encProb00 (γe : DiscreteChannel (Bool × Bool) Bool) : ℝ := (γe (false, false) false).toReal

/-- Encoder probability $\kappa_2 = P^e(Z = 0 \mid X = 0, Y = 1)$. -/
def encProb01 (γe : DiscreteChannel (Bool × Bool) Bool) : ℝ := (γe (false, true) false).toReal

/-- Encoder probability $\kappa_3 = P^e(Z = 0 \mid X = 1, Y = 0)$. -/
def encProb10 (γe : DiscreteChannel (Bool × Bool) Bool) : ℝ := (γe (true, false) false).toReal

/-- Encoder probability $\kappa_4 = P^e(Z = 0 \mid X = 1, Y = 1)$. -/
def encProb11 (γe : DiscreteChannel (Bool × Bool) Bool) : ℝ := (γe (true, true) false).toReal

lemma encProb00_def (γe : DiscreteChannel (Bool × Bool) Bool) :
    encProb00 γe = (γe (false, false) false).toReal := by rfl

lemma encProb01_def (γe : DiscreteChannel (Bool × Bool) Bool) :
    encProb01 γe = (γe (false, true) false).toReal := by rfl

lemma encProb10_def (γe : DiscreteChannel (Bool × Bool) Bool) :
    encProb10 γe = (γe (true, false) false).toReal := by rfl

lemma encProb11_def (γe : DiscreteChannel (Bool × Bool) Bool) :
    encProb11 γe = (γe (true, true) false).toReal := by rfl

theorem encProb00_mem_Icc (γe : DiscreteChannel (Bool × Bool) Bool) :
    encProb00 γe ∈ Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, pmf_apply_toReal_le_one (γe _) _⟩

theorem encProb01_mem_Icc (γe : DiscreteChannel (Bool × Bool) Bool) :
    encProb01 γe ∈ Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, pmf_apply_toReal_le_one (γe _) _⟩

theorem encProb10_mem_Icc (γe : DiscreteChannel (Bool × Bool) Bool) :
    encProb10 γe ∈ Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, pmf_apply_toReal_le_one (γe _) _⟩

theorem encProb11_mem_Icc (γe : DiscreteChannel (Bool × Bool) Bool) :
    encProb11 γe ∈ Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, pmf_apply_toReal_le_one (γe _) _⟩

/-- Constructs a general stochastic encoder `DiscreteChannel (Bool × Bool) Bool` from
$(\kappa_1, \kappa_2, \kappa_3, \kappa_4) \in [0, 1]^4$. -/
def mkEncoder (κ₁ κ₂ κ₃ κ₄ : ℝ) (h₁ : κ₁ ∈ Icc (0 : ℝ) 1) (h₂ : κ₂ ∈ Icc (0 : ℝ) 1)
    (h₃ : κ₃ ∈ Icc (0 : ℝ) 1) (h₄ : κ₄ ∈ Icc (0 : ℝ) 1) : DiscreteChannel (Bool × Bool) Bool
  | (false, false) => mkBoolPMF κ₁ h₁.1 h₁.2
  | (false, true) => mkBoolPMF κ₂ h₂.1 h₂.2
  | (true, false) => mkBoolPMF κ₃ h₃.1 h₃.2
  | (true, true) => mkBoolPMF κ₄ h₄.1 h₄.2

lemma mkEncoder_def (κ₁ κ₂ κ₃ κ₄ : ℝ) (h₁ : κ₁ ∈ Icc (0 : ℝ) 1) (h₂ : κ₂ ∈ Icc (0 : ℝ) 1)
    (h₃ : κ₃ ∈ Icc (0 : ℝ) 1) (h₄ : κ₄ ∈ Icc (0 : ℝ) 1) :
    mkEncoder κ₁ κ₂ κ₃ κ₄ h₁ h₂ h₃ h₄ = fun xy : Bool × Bool ↦
      match xy with
      | (false, false) => mkBoolPMF κ₁ h₁.1 h₁.2
      | (false, true) => mkBoolPMF κ₂ h₂.1 h₂.2
      | (true, false) => mkBoolPMF κ₃ h₃.1 h₃.2
      | (true, true) => mkBoolPMF κ₄ h₄.1 h₄.2 := by
  funext xy
  rcases xy with ⟨_ | _, _ | _⟩ <;> rfl

@[simp, grind =]
theorem mkEncoder_false_false (κ₁ κ₂ κ₃ κ₄ : ℝ) (h₁ : κ₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : κ₂ ∈ Icc (0 : ℝ) 1) (h₃ : κ₃ ∈ Icc (0 : ℝ) 1) (h₄ : κ₄ ∈ Icc (0 : ℝ) 1) :
    mkEncoder κ₁ κ₂ κ₃ κ₄ h₁ h₂ h₃ h₄ (false, false) = mkBoolPMF κ₁ h₁.1 h₁.2 := by rfl

@[simp, grind =]
theorem mkEncoder_false_true (κ₁ κ₂ κ₃ κ₄ : ℝ) (h₁ : κ₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : κ₂ ∈ Icc (0 : ℝ) 1) (h₃ : κ₃ ∈ Icc (0 : ℝ) 1) (h₄ : κ₄ ∈ Icc (0 : ℝ) 1) :
    mkEncoder κ₁ κ₂ κ₃ κ₄ h₁ h₂ h₃ h₄ (false, true) = mkBoolPMF κ₂ h₂.1 h₂.2 := by rfl

@[simp, grind =]
theorem mkEncoder_true_false (κ₁ κ₂ κ₃ κ₄ : ℝ) (h₁ : κ₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : κ₂ ∈ Icc (0 : ℝ) 1) (h₃ : κ₃ ∈ Icc (0 : ℝ) 1) (h₄ : κ₄ ∈ Icc (0 : ℝ) 1) :
    mkEncoder κ₁ κ₂ κ₃ κ₄ h₁ h₂ h₃ h₄ (true, false) = mkBoolPMF κ₃ h₃.1 h₃.2 := by rfl

@[simp, grind =]
theorem mkEncoder_true_true (κ₁ κ₂ κ₃ κ₄ : ℝ) (h₁ : κ₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : κ₂ ∈ Icc (0 : ℝ) 1) (h₃ : κ₃ ∈ Icc (0 : ℝ) 1) (h₄ : κ₄ ∈ Icc (0 : ℝ) 1) :
    mkEncoder κ₁ κ₂ κ₃ κ₄ h₁ h₂ h₃ h₄ (true, true) = mkBoolPMF κ₄ h₄.1 h₄.2 := by rfl

@[simp, grind =]
theorem encProb00_mkEncoder (κ₁ κ₂ κ₃ κ₄ : ℝ) (h₁ : κ₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : κ₂ ∈ Icc (0 : ℝ) 1) (h₃ : κ₃ ∈ Icc (0 : ℝ) 1) (h₄ : κ₄ ∈ Icc (0 : ℝ) 1) :
    encProb00 (mkEncoder κ₁ κ₂ κ₃ κ₄ h₁ h₂ h₃ h₄) = κ₁ := by
  rw [encProb00_def, mkEncoder_false_false, toReal_mkBoolPMF_false]

@[simp, grind =]
theorem encProb01_mkEncoder (κ₁ κ₂ κ₃ κ₄ : ℝ) (h₁ : κ₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : κ₂ ∈ Icc (0 : ℝ) 1) (h₃ : κ₃ ∈ Icc (0 : ℝ) 1) (h₄ : κ₄ ∈ Icc (0 : ℝ) 1) :
    encProb01 (mkEncoder κ₁ κ₂ κ₃ κ₄ h₁ h₂ h₃ h₄) = κ₂ := by
  rw [encProb01_def, mkEncoder_false_true, toReal_mkBoolPMF_false]

@[simp, grind =]
theorem encProb10_mkEncoder (κ₁ κ₂ κ₃ κ₄ : ℝ) (h₁ : κ₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : κ₂ ∈ Icc (0 : ℝ) 1) (h₃ : κ₃ ∈ Icc (0 : ℝ) 1) (h₄ : κ₄ ∈ Icc (0 : ℝ) 1) :
    encProb10 (mkEncoder κ₁ κ₂ κ₃ κ₄ h₁ h₂ h₃ h₄) = κ₃ := by
  rw [encProb10_def, mkEncoder_true_false, toReal_mkBoolPMF_false]

@[simp, grind =]
theorem encProb11_mkEncoder (κ₁ κ₂ κ₃ κ₄ : ℝ) (h₁ : κ₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : κ₂ ∈ Icc (0 : ℝ) 1) (h₃ : κ₃ ∈ Icc (0 : ℝ) 1) (h₄ : κ₄ ∈ Icc (0 : ℝ) 1) :
    encProb11 (mkEncoder κ₁ κ₂ κ₃ κ₄ h₁ h₂ h₃ h₄) = κ₄ := by
  rw [encProb11_def, mkEncoder_true_true, toReal_mkBoolPMF_false]

/-- Every general encoder `γe` equals `mkEncoder` applied to its four transition probabilities. -/
theorem eq_mkEncoder (γe : DiscreteChannel (Bool × Bool) Bool) :
    γe = mkEncoder (encProb00 γe) (encProb01 γe) (encProb10 γe) (encProb11 γe)
      (encProb00_mem_Icc γe) (encProb01_mem_Icc γe)
      (encProb10_mem_Icc γe) (encProb11_mem_Icc γe) := by
  funext ⟨x, y⟩
  cases x <;> cases y
  · exact eq_mkBoolPMF (γe (false, false))
  · exact eq_mkBoolPMF (γe (false, true))
  · exact eq_mkBoolPMF (γe (true, false))
  · exact eq_mkBoolPMF (γe (true, true))

/-- Structural symmetry condition on a binary encoder channel:
$\kappa_3 = 1 - \kappa_2$ and $\kappa_4 = 1 - \kappa_1$. -/
def IsSymmetricEncoder (γe : DiscreteChannel (Bool × Bool) Bool) : Prop :=
  encProb10 γe = 1 - encProb01 γe ∧ encProb11 γe = 1 - encProb00 γe

/-- Definitional unfolding of `IsSymmetricEncoder`. -/
lemma isSymmetricEncoder_def (γe : DiscreteChannel (Bool × Bool) Bool) :
    IsSymmetricEncoder γe =
      (encProb10 γe = 1 - encProb01 γe ∧ encProb11 γe = 1 - encProb00 γe) := by rfl

/-- Logical characterization of `IsSymmetricEncoder`. -/
@[simp, grind =]
theorem isSymmetricEncoder_iff (γe : DiscreteChannel (Bool × Bool) Bool) :
    IsSymmetricEncoder γe ↔ encProb10 γe = 1 - encProb01 γe ∧ encProb11 γe = 1 - encProb00 γe := by
  rfl

/-- Constructs a symmetric stochastic encoder from $(\kappa_1, \kappa_2) \in [0, 1]^2$, setting
$\kappa_3 = 1 - \kappa_2$ and $\kappa_4 = 1 - \kappa_1$. -/
def mkSymmetricEncoder (κ₁ κ₂ : ℝ) (h₁ : κ₁ ∈ Icc (0 : ℝ) 1) (h₂ : κ₂ ∈ Icc (0 : ℝ) 1) :
    DiscreteChannel (Bool × Bool) Bool :=
  mkEncoder κ₁ κ₂ (1 - κ₂) (1 - κ₁) h₁ h₂
    ⟨sub_nonneg.2 h₂.2, sub_le_self 1 h₂.1⟩ ⟨sub_nonneg.2 h₁.2, sub_le_self 1 h₁.1⟩

/-- Definitional unfolding of `mkSymmetricEncoder`. -/
lemma mkSymmetricEncoder_def (κ₁ κ₂ : ℝ) (h₁ : κ₁ ∈ Icc (0 : ℝ) 1) (h₂ : κ₂ ∈ Icc (0 : ℝ) 1) :
    mkSymmetricEncoder κ₁ κ₂ h₁ h₂ =
      mkEncoder κ₁ κ₂ (1 - κ₂) (1 - κ₁) h₁ h₂
        ⟨sub_nonneg.2 h₂.2, sub_le_self 1 h₂.1⟩ ⟨sub_nonneg.2 h₁.2, sub_le_self 1 h₁.1⟩ := by rfl

@[simp, grind =]
theorem mkSymmetricEncoder_false_false (κ₁ κ₂ : ℝ) (h₁ : κ₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : κ₂ ∈ Icc (0 : ℝ) 1) :
    mkSymmetricEncoder κ₁ κ₂ h₁ h₂ (false, false) = mkBoolPMF κ₁ h₁.1 h₁.2 := by rfl

@[simp, grind =]
theorem mkSymmetricEncoder_false_true (κ₁ κ₂ : ℝ) (h₁ : κ₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : κ₂ ∈ Icc (0 : ℝ) 1) :
    mkSymmetricEncoder κ₁ κ₂ h₁ h₂ (false, true) = mkBoolPMF κ₂ h₂.1 h₂.2 := by rfl

@[simp, grind =]
theorem mkSymmetricEncoder_true_false (κ₁ κ₂ : ℝ) (h₁ : κ₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : κ₂ ∈ Icc (0 : ℝ) 1) :
    mkSymmetricEncoder κ₁ κ₂ h₁ h₂ (true, false) =
      mkBoolPMF (1 - κ₂) (sub_nonneg.2 h₂.2) (sub_le_self 1 h₂.1) := by rfl

@[simp, grind =]
theorem mkSymmetricEncoder_true_true (κ₁ κ₂ : ℝ) (h₁ : κ₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : κ₂ ∈ Icc (0 : ℝ) 1) :
    mkSymmetricEncoder κ₁ κ₂ h₁ h₂ (true, true) =
      mkBoolPMF (1 - κ₁) (sub_nonneg.2 h₁.2) (sub_le_self 1 h₁.1) := by rfl

@[simp, grind =]
theorem encProb00_mkSymmetricEncoder (κ₁ κ₂ : ℝ) (h₁ : κ₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : κ₂ ∈ Icc (0 : ℝ) 1) :
    encProb00 (mkSymmetricEncoder κ₁ κ₂ h₁ h₂) = κ₁ := by
  rw [encProb00_def, mkSymmetricEncoder_false_false, toReal_mkBoolPMF_false]

@[simp, grind =]
theorem encProb01_mkSymmetricEncoder (κ₁ κ₂ : ℝ) (h₁ : κ₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : κ₂ ∈ Icc (0 : ℝ) 1) :
    encProb01 (mkSymmetricEncoder κ₁ κ₂ h₁ h₂) = κ₂ := by
  rw [encProb01_def, mkSymmetricEncoder_false_true, toReal_mkBoolPMF_false]

@[simp, grind =]
theorem encProb10_mkSymmetricEncoder (κ₁ κ₂ : ℝ) (h₁ : κ₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : κ₂ ∈ Icc (0 : ℝ) 1) :
    encProb10 (mkSymmetricEncoder κ₁ κ₂ h₁ h₂) = 1 - κ₂ := by
  rw [encProb10_def, mkSymmetricEncoder_true_false, toReal_mkBoolPMF_false]

@[simp, grind =]
theorem encProb11_mkSymmetricEncoder (κ₁ κ₂ : ℝ) (h₁ : κ₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : κ₂ ∈ Icc (0 : ℝ) 1) :
    encProb11 (mkSymmetricEncoder κ₁ κ₂ h₁ h₂) = 1 - κ₁ := by
  rw [encProb11_def, mkSymmetricEncoder_true_true, toReal_mkBoolPMF_false]

/-- Every encoder constructed by `mkSymmetricEncoder` satisfies `IsSymmetricEncoder`. -/
theorem isSymmetricEncoder_mkSymmetricEncoder (κ₁ κ₂ : ℝ) (h₁ : κ₁ ∈ Icc (0 : ℝ) 1)
    (h₂ : κ₂ ∈ Icc (0 : ℝ) 1) :
    IsSymmetricEncoder (mkSymmetricEncoder κ₁ κ₂ h₁ h₂) := by
  simp [isSymmetricEncoder_iff]

private lemma bool_pmf_sum_toReal (p : PMF Bool) :
    (p false).toReal + (p true).toReal = 1 := by
  have h := PMF.sum_toReal_eq_one p
  rwa [Fintype.sum_bool, add_comm] at h

/-- Every symmetric encoder equals `mkSymmetricEncoder (encProb00 γe) (encProb01 γe)`. -/
theorem eq_mkSymmetricEncoder_of_isSymmetricEncoder {γe : DiscreteChannel (Bool × Bool) Bool}
    (hsym : IsSymmetricEncoder γe) :
    γe = mkSymmetricEncoder (encProb00 γe) (encProb01 γe)
      (encProb00_mem_Icc γe) (encProb01_mem_Icc γe) := by
  funext ⟨x, y⟩
  have h10 : encProb10 γe = 1 - encProb01 γe := hsym.1
  have h11 : encProb11 γe = 1 - encProb00 γe := hsym.2
  cases x <;> cases y
  · exact eq_mkBoolPMF (γe (false, false))
  · exact eq_mkBoolPMF (γe (false, true))
  · refine pmf_bool_ext ?_ ?_
    · rw [mkSymmetricEncoder_true_false, mkBoolPMF_false, ← h10, encProb10_def,
        ENNReal.ofReal_toReal (PMF.apply_ne_top _ false)]
    · rw [mkSymmetricEncoder_true_false, mkBoolPMF_true, ← h10]
      have hsum := bool_pmf_sum_toReal (γe (true, false))
      rw [show 1 - encProb10 γe = (γe (true, false) true).toReal by rw [encProb10_def]; linarith,
        ENNReal.ofReal_toReal (PMF.apply_ne_top _ true)]
  · refine pmf_bool_ext ?_ ?_
    · rw [mkSymmetricEncoder_true_true, mkBoolPMF_false, ← h11, encProb11_def,
        ENNReal.ofReal_toReal (PMF.apply_ne_top _ false)]
    · rw [mkSymmetricEncoder_true_true, mkBoolPMF_true, ← h11]
      have hsum := bool_pmf_sum_toReal (γe (true, true))
      rw [show 1 - encProb11 γe = (γe (true, true) true).toReal by rw [encProb11_def]; linarith,
        ENNReal.ofReal_toReal (PMF.apply_ne_top _ true)]

/-- Decoder probability $P^d(\hat{u} = 0 \mid Z = 0)$. -/
def decProb0 (γd : DiscreteChannel Bool Bool) : ℝ := (γd false false).toReal

/-- Decoder probability $P^d(\hat{u} = 0 \mid Z = 1)$. -/
def decProb1 (γd : DiscreteChannel Bool Bool) : ℝ := (γd true false).toReal

lemma decProb0_def (γd : DiscreteChannel Bool Bool) :
    decProb0 γd = (γd false false).toReal := by rfl
lemma decProb1_def (γd : DiscreteChannel Bool Bool) :
    decProb1 γd = (γd true false).toReal := by rfl

theorem decProb0_mem_Icc (γd : DiscreteChannel Bool Bool) : decProb0 γd ∈ Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, pmf_apply_toReal_le_one (γd _) _⟩

theorem decProb1_mem_Icc (γd : DiscreteChannel Bool Bool) : decProb1 γd ∈ Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, pmf_apply_toReal_le_one (γd _) _⟩

/-- Constructs a stochastic decoder `DiscreteChannel Bool Bool` from $(p_1, p_2) \in [0, 1]^2$. -/
def mkDecoder (p₁ p₂ : ℝ) (h₁ : p₁ ∈ Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Icc (0 : ℝ) 1) :
    DiscreteChannel Bool Bool
  | false => mkBoolPMF p₁ h₁.1 h₁.2
  | true => mkBoolPMF p₂ h₂.1 h₂.2

lemma mkDecoder_def (p₁ p₂ : ℝ) (h₁ : p₁ ∈ Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Icc (0 : ℝ) 1) :
    mkDecoder p₁ p₂ h₁ h₂ = fun z : Bool ↦
      match z with
      | false => mkBoolPMF p₁ h₁.1 h₁.2
      | true => mkBoolPMF p₂ h₂.1 h₂.2 := by
  funext z
  cases z <;> rfl

@[simp, grind =]
theorem mkDecoder_false (p₁ p₂ : ℝ) (h₁ : p₁ ∈ Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Icc (0 : ℝ) 1) :
    mkDecoder p₁ p₂ h₁ h₂ false = mkBoolPMF p₁ h₁.1 h₁.2 := by rfl

@[simp, grind =]
theorem mkDecoder_true (p₁ p₂ : ℝ) (h₁ : p₁ ∈ Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Icc (0 : ℝ) 1) :
    mkDecoder p₁ p₂ h₁ h₂ true = mkBoolPMF p₂ h₂.1 h₂.2 := by rfl

@[simp, grind =]
theorem decProb0_mkDecoder (p₁ p₂ : ℝ) (h₁ : p₁ ∈ Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Icc (0 : ℝ) 1) :
    decProb0 (mkDecoder p₁ p₂ h₁ h₂) = p₁ := by
  rw [decProb0_def, mkDecoder_false, toReal_mkBoolPMF_false]

@[simp, grind =]
theorem decProb1_mkDecoder (p₁ p₂ : ℝ) (h₁ : p₁ ∈ Icc (0 : ℝ) 1) (h₂ : p₂ ∈ Icc (0 : ℝ) 1) :
    decProb1 (mkDecoder p₁ p₂ h₁ h₂) = p₂ := by
  rw [decProb1_def, mkDecoder_true, toReal_mkBoolPMF_false]

/-- Every decoder `γd : DiscreteChannel Bool Bool` equals `mkDecoder (decProb0 γd) (decProb1 γd)`.
-/
theorem eq_mkDecoder (γd : DiscreteChannel Bool Bool) :
    γd = mkDecoder (decProb0 γd) (decProb1 γd) (decProb0_mem_Icc γd) (decProb1_mem_Icc γd) := by
  funext z
  cases z
  · exact eq_mkBoolPMF (γd false)
  · exact eq_mkBoolPMF (γd true)

/-- Deterministic (pure) symmetric encoder predicate: $(\kappa_1, \kappa_2) \in \{0, 1\}^2$. -/
def IsPureSymmetricEncoder (γe : DiscreteChannel (Bool × Bool) Bool) : Prop :=
  IsSymmetricEncoder γe ∧ (encProb00 γe = 0 ∨ encProb00 γe = 1) ∧
    (encProb01 γe = 0 ∨ encProb01 γe = 1)

lemma isPureSymmetricEncoder_def (γe : DiscreteChannel (Bool × Bool) Bool) :
    IsPureSymmetricEncoder γe =
      (IsSymmetricEncoder γe ∧ (encProb00 γe = 0 ∨ encProb00 γe = 1) ∧
        (encProb01 γe = 0 ∨ encProb01 γe = 1)) := by rfl

@[simp, grind =]
theorem isPureSymmetricEncoder_iff (γe : DiscreteChannel (Bool × Bool) Bool) :
    IsPureSymmetricEncoder γe ↔
      IsSymmetricEncoder γe ∧ (encProb00 γe = 0 ∨ encProb00 γe = 1) ∧
        (encProb01 γe = 0 ∨ encProb01 γe = 1) := by rfl

/-- Deterministic (pure) decoder predicate: $(p_1, p_2) \in \{0, 1\}^2$. -/
def IsPureDecoder (γd : DiscreteChannel Bool Bool) : Prop :=
  (decProb0 γd = 0 ∨ decProb0 γd = 1) ∧ (decProb1 γd = 0 ∨ decProb1 γd = 1)

lemma isPureDecoder_def (γd : DiscreteChannel Bool Bool) :
    IsPureDecoder γd =
      ((decProb0 γd = 0 ∨ decProb0 γd = 1) ∧ (decProb1 γd = 0 ∨ decProb1 γd = 1)) := by rfl

@[simp, grind =]
theorem isPureDecoder_iff (γd : DiscreteChannel Bool Bool) :
    IsPureDecoder γd ↔
      (decProb0 γd = 0 ∨ decProb0 γd = 1) ∧ (decProb1 γd = 0 ∨ decProb1 γd = 1) := by rfl

/-- Anti-diagonal deterministic decoder predicate: $\delta_1\delta_2 \in \{01, 10\}$. -/
def IsPureAntiDiagDecoder (γd : DiscreteChannel Bool Bool) : Prop :=
  (decProb0 γd = 0 ∧ decProb1 γd = 1) ∨ (decProb0 γd = 1 ∧ decProb1 γd = 0)

lemma isPureAntiDiagDecoder_def (γd : DiscreteChannel Bool Bool) :
    IsPureAntiDiagDecoder γd =
      ((decProb0 γd = 0 ∧ decProb1 γd = 1) ∨ (decProb0 γd = 1 ∧ decProb1 γd = 0)) := by rfl

@[simp, grind =]
theorem isPureAntiDiagDecoder_iff (γd : DiscreteChannel Bool Bool) :
    IsPureAntiDiagDecoder γd ↔
      (decProb0 γd = 0 ∧ decProb1 γd = 1) ∨ (decProb0 γd = 1 ∧ decProb1 γd = 0) := by rfl

theorem IsPureAntiDiagDecoder.isPureDecoder {γd : DiscreteChannel Bool Bool}
    (h : IsPureAntiDiagDecoder γd) : IsPureDecoder γd := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]

end Channels

/-! ### Induced joint laws, information/privacy objectives, and game equilibria -/

section ObjectivesAndEquilibria

/-- Induced joint distribution of $(Y, \hat{Y})$ under prior `P`, encoder `γe`, and decoder `γdy`.
-/
def jointYYhat (P : PMF (Bool × Bool)) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdy : DiscreteChannel Bool Bool) : PMF (Bool × Bool) :=
  P.bind fun xy ↦ (γe xy).bind fun z ↦ (γdy z).map fun yh ↦ (xy.2, yh)

/-- Definitional unfolding of `jointYYhat`. -/
lemma jointYYhat_def (P : PMF (Bool × Bool)) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdy : DiscreteChannel Bool Bool) :
    jointYYhat P γe γdy =
      P.bind fun xy ↦ (γe xy).bind fun z ↦ (γdy z).map fun yh ↦ (xy.2, yh) := by rfl

/-- Induced joint distribution of $(X, \hat{X})$ under prior `P`, encoder `γe`, and decoder `γdx`.
-/
def jointXXhat (P : PMF (Bool × Bool)) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdx : DiscreteChannel Bool Bool) : PMF (Bool × Bool) :=
  P.bind fun xy ↦ (γe xy).bind fun z ↦ (γdx z).map fun xh ↦ (xy.1, xh)

/-- Definitional unfolding of `jointXXhat`. -/
lemma jointXXhat_def (P : PMF (Bool × Bool)) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdx : DiscreteChannel Bool Bool) :
    jointXXhat P γe γdx =
      P.bind fun xy ↦ (γe xy).bind fun z ↦ (γdx z).map fun xh ↦ (xy.1, xh) := by rfl

/-- Base-$2$ mutual information $I(Y; \hat{Y})$ between public message $Y$ and estimate $\hat{Y}$.
-/
def mutualInfoY (P : PMF (Bool × Bool)) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdy : DiscreteChannel Bool Bool) : ℝ :=
  (InformationTheory.mutualInfo (jointYYhat P γe γdy).toMeasure).toReal / Real.log 2

/-- Definitional unfolding of `mutualInfoY`. -/
lemma mutualInfoY_def (P : PMF (Bool × Bool)) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdy : DiscreteChannel Bool Bool) :
    mutualInfoY P γe γdy =
      (InformationTheory.mutualInfo (jointYYhat P γe γdy).toMeasure).toReal / Real.log 2 := by rfl

/-- Base-$2$ mutual information $I(Y; \hat{Y})$ is always nonnegative. -/
theorem mutualInfoY_nonneg (P : PMF (Bool × Bool)) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdy : DiscreteChannel Bool Bool) : 0 ≤ mutualInfoY P γe γdy := by
  rw [mutualInfoY_def]
  exact div_nonneg ENNReal.toReal_nonneg (Real.log_pos (by norm_num)).le

/-- Expected Hamming distortion $\mathbb{E}[d_H(X, \hat{X})]$ between private message $X$ and
receiver estimate $\hat{X}$. -/
def hammingLossX (P : PMF (Bool × Bool)) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdx : DiscreteChannel Bool Bool) : ℝ :=
  ∑ xx : Bool × Bool,
    (jointXXhat P γe γdx xx).toReal *
      (hammingDist (fun _ : Unit ↦ xx.1) (fun _ : Unit ↦ xx.2) : ℝ)

/-- Definitional unfolding of `hammingLossX`. -/
lemma hammingLossX_def (P : PMF (Bool × Bool)) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdx : DiscreteChannel Bool Bool) :
    hammingLossX P γe γdx =
      ∑ xx : Bool × Bool,
        (jointXXhat P γe γdx xx).toReal *
          (hammingDist (fun _ : Unit ↦ xx.1) (fun _ : Unit ↦ xx.2) : ℝ) := by rfl

private lemma hammingDist_unit_bool (a b : Bool) :
    hammingDist (fun _ : Unit ↦ a) (fun _ : Unit ↦ b) = if a = b then 0 else 1 := by
  cases a <;> cases b <;> decide

/-- Evaluation of `hammingLossX` as the sum of off-diagonal error probabilities
$P(X = 0, \hat{X} = 1) + P(X = 1, \hat{X} = 0)$. -/
theorem hammingLossX_eq_sum_ne (P : PMF (Bool × Bool)) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdx : DiscreteChannel Bool Bool) :
    hammingLossX P γe γdx =
      (jointXXhat P γe γdx (false, true)).toReal +
        (jointXXhat P γe γdx (true, false)).toReal := by
  rw [hammingLossX_def, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  simp only [hammingDist_unit_bool, ↓reduceIte, CharP.cast_eq_zero, mul_zero,
    Bool.false_eq_true, Nat.cast_one, mul_one, Bool.true_eq_false]
  ring

/-- Encoder objective $J^e(\gamma^e, \gamma^{d_x}, \gamma^{d_y}) = I(Y; \hat{Y}) +
\rho \, \mathbb{E}[d_H(X, \hat{X})]$. -/
def encoderObj (P : PMF (Bool × Bool)) (ρ : ℝ) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdx γdy : DiscreteChannel Bool Bool) : ℝ :=
  mutualInfoY P γe γdy + ρ * hammingLossX P γe γdx

/-- Definitional unfolding of `encoderObj`. -/
lemma encoderObj_def (P : PMF (Bool × Bool)) (ρ : ℝ) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdx γdy : DiscreteChannel Bool Bool) :
    encoderObj P ρ γe γdx γdy = mutualInfoY P γe γdy + ρ * hammingLossX P γe γdx := by rfl

/-- Decoder objective $J^d(\gamma^e, \gamma^{d_x}, \gamma^{d_y}) = I(Y; \hat{Y}) -
\mathbb{E}[d_H(X, \hat{X})]$. -/
def decoderObj (P : PMF (Bool × Bool)) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdx γdy : DiscreteChannel Bool Bool) : ℝ :=
  mutualInfoY P γe γdy - hammingLossX P γe γdx

/-- Definitional unfolding of `decoderObj`. -/
lemma decoderObj_def (P : PMF (Bool × Bool)) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdx γdy : DiscreteChannel Bool Bool) :
    decoderObj P γe γdx γdy = mutualInfoY P γe γdy - hammingLossX P γe γdx := by rfl

/-- General stochastic Nash equilibrium over all stochastic encoder and decoder policies. -/
def IsPrivacyNashEquilibrium (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool) : Prop :=
  (∀ γe' : DiscreteChannel (Bool × Bool) Bool,
      encoderObj P ρ γe' γdx γdy ≤ encoderObj P ρ γe γdx γdy) ∧
    (∀ γdx' γdy' : DiscreteChannel Bool Bool,
      decoderObj P γe γdx' γdy' ≤ decoderObj P γe γdx γdy)

lemma isPrivacyNashEquilibrium_def (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool) :
    IsPrivacyNashEquilibrium P ρ γe γdx γdy =
      ((∀ γe' : DiscreteChannel (Bool × Bool) Bool,
          encoderObj P ρ γe' γdx γdy ≤ encoderObj P ρ γe γdx γdy) ∧
        (∀ γdx' γdy' : DiscreteChannel Bool Bool,
          decoderObj P γe γdx' γdy' ≤ decoderObj P γe γdx γdy)) := by rfl

@[simp, grind =]
theorem isPrivacyNashEquilibrium_iff (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool) :
    IsPrivacyNashEquilibrium P ρ γe γdx γdy ↔
      (∀ γe' : DiscreteChannel (Bool × Bool) Bool,
          encoderObj P ρ γe' γdx γdy ≤ encoderObj P ρ γe γdx γdy) ∧
        (∀ γdx' γdy' : DiscreteChannel Bool Bool,
          decoderObj P γe γdx' γdy' ≤ decoderObj P γe γdx γdy) := by rfl

/-- Equivalence between `IsPrivacyNashEquilibrium` and unconstrained two-player strategic Nash
equilibrium `GameTheory.IsNashEquilibrium`. -/
theorem isPrivacyNashEquilibrium_iff_isNashEquilibrium
    (P : PMF (Bool × Bool)) (ρ : ℝ) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdx γdy : DiscreteChannel Bool Bool) :
    IsPrivacyNashEquilibrium P ρ γe γdx γdy ↔
      GameTheory.IsNashEquilibrium
        (X := fun b : Bool ↦
          Bool.rec (DiscreteChannel (Bool × Bool) Bool)
            (DiscreteChannel Bool Bool × DiscreteChannel Bool Bool) b)
        (fun b prof ↦ match b with
          | false => encoderObj P ρ (prof false) (prof true).1 (prof true).2
          | true => decoderObj P (prof false) (prof true).1 (prof true).2)
        (fun b ↦ match b with
          | false => γe
          | true => (γdx, γdy)) := by
  rw [isPrivacyNashEquilibrium_iff, GameTheory.isNashEquilibrium_iff]
  constructor
  · rintro ⟨he, hd⟩ b y
    cases b
    · simpa using he y
    · simpa using hd y.1 y.2
  · intro h
    refine ⟨fun γe' ↦ ?_, fun γdx' γdy' ↦ ?_⟩
    · simpa using h false γe'
    · simpa using h true (γdx', γdy')

/-- Symmetric-encoder stochastic Nash equilibrium over all symmetric encoder policies and all
stochastic decoder policies. -/
def IsSymmetricPrivacyNashEquilibrium (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool) : Prop :=
  IsSymmetricEncoder γe ∧
    (∀ γe' : DiscreteChannel (Bool × Bool) Bool, IsSymmetricEncoder γe' →
      encoderObj P ρ γe' γdx γdy ≤ encoderObj P ρ γe γdx γdy) ∧
    (∀ γdx' γdy' : DiscreteChannel Bool Bool,
      decoderObj P γe γdx' γdy' ≤ decoderObj P γe γdx γdy)

lemma isSymmetricPrivacyNashEquilibrium_def (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool) :
    IsSymmetricPrivacyNashEquilibrium P ρ γe γdx γdy =
      (IsSymmetricEncoder γe ∧
        (∀ γe' : DiscreteChannel (Bool × Bool) Bool, IsSymmetricEncoder γe' →
          encoderObj P ρ γe' γdx γdy ≤ encoderObj P ρ γe γdx γdy) ∧
        (∀ γdx' γdy' : DiscreteChannel Bool Bool,
          decoderObj P γe γdx' γdy' ≤ decoderObj P γe γdx γdy)) := by rfl

@[simp, grind =]
theorem isSymmetricPrivacyNashEquilibrium_iff (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool) :
    IsSymmetricPrivacyNashEquilibrium P ρ γe γdx γdy ↔
      IsSymmetricEncoder γe ∧
        (∀ γe' : DiscreteChannel (Bool × Bool) Bool, IsSymmetricEncoder γe' →
          encoderObj P ρ γe' γdx γdy ≤ encoderObj P ρ γe γdx γdy) ∧
        (∀ γdx' γdy' : DiscreteChannel Bool Bool,
          decoderObj P γe γdx' γdy' ≤ decoderObj P γe γdx γdy) := by rfl

/-- Every general Nash equilibrium with a symmetric encoder is a symmetric Nash equilibrium. -/
theorem IsPrivacyNashEquilibrium.isSymmetric {P : PMF (Bool × Bool)} {ρ : ℝ}
    {γe : DiscreteChannel (Bool × Bool) Bool} {γdx γdy : DiscreteChannel Bool Bool}
    (hne : IsPrivacyNashEquilibrium P ρ γe γdx γdy) (hsym : IsSymmetricEncoder γe) :
    IsSymmetricPrivacyNashEquilibrium P ρ γe γdx γdy :=
  ⟨hsym, fun γe' _ ↦ hne.1 γe', hne.2⟩

/-- Pure-strategy Nash equilibrium over deterministic symmetric encoders and deterministic
decoders. -/
def IsPurePrivacyNashEquilibrium (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool) : Prop :=
  IsPureSymmetricEncoder γe ∧ IsPureDecoder γdx ∧ IsPureDecoder γdy ∧
    (∀ γe' : DiscreteChannel (Bool × Bool) Bool, IsPureSymmetricEncoder γe' →
      encoderObj P ρ γe' γdx γdy ≤ encoderObj P ρ γe γdx γdy) ∧
    (∀ γdx' γdy' : DiscreteChannel Bool Bool, IsPureDecoder γdx' → IsPureDecoder γdy' →
      decoderObj P γe γdx' γdy' ≤ decoderObj P γe γdx γdy)

lemma isPurePrivacyNashEquilibrium_def (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool) :
    IsPurePrivacyNashEquilibrium P ρ γe γdx γdy =
      (IsPureSymmetricEncoder γe ∧ IsPureDecoder γdx ∧ IsPureDecoder γdy ∧
        (∀ γe' : DiscreteChannel (Bool × Bool) Bool, IsPureSymmetricEncoder γe' →
          encoderObj P ρ γe' γdx γdy ≤ encoderObj P ρ γe γdx γdy) ∧
        (∀ γdx' γdy' : DiscreteChannel Bool Bool, IsPureDecoder γdx' → IsPureDecoder γdy' →
          decoderObj P γe γdx' γdy' ≤ decoderObj P γe γdx γdy)) := by rfl

@[simp, grind =]
theorem isPurePrivacyNashEquilibrium_iff (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool) :
    IsPurePrivacyNashEquilibrium P ρ γe γdx γdy ↔
      IsPureSymmetricEncoder γe ∧ IsPureDecoder γdx ∧ IsPureDecoder γdy ∧
        (∀ γe' : DiscreteChannel (Bool × Bool) Bool, IsPureSymmetricEncoder γe' →
          encoderObj P ρ γe' γdx γdy ≤ encoderObj P ρ γe γdx γdy) ∧
        (∀ γdx' γdy' : DiscreteChannel Bool Bool, IsPureDecoder γdx' → IsPureDecoder γdy' →
          decoderObj P γe γdx' γdy' ≤ decoderObj P γe γdx γdy) := by rfl

/-- Equivalence between `IsSymmetricPrivacyNashEquilibrium` and constrained two-player strategic
Nash equilibrium `GameTheory.IsNashEquilibriumOn`. -/
theorem isSymmetricPrivacyNashEquilibrium_iff_isNashEquilibriumOn
    (P : PMF (Bool × Bool)) (ρ : ℝ) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdx γdy : DiscreteChannel Bool Bool) :
    IsSymmetricPrivacyNashEquilibrium P ρ γe γdx γdy ↔
      GameTheory.IsNashEquilibriumOn
        (X := fun b : Bool ↦
          Bool.rec (DiscreteChannel (Bool × Bool) Bool)
            (DiscreteChannel Bool Bool × DiscreteChannel Bool Bool) b)
        (fun b ↦ match b with
          | false => {e | IsSymmetricEncoder e}
          | true => Set.univ)
        (fun b prof ↦ match b with
          | false => encoderObj P ρ (prof false) (prof true).1 (prof true).2
          | true => decoderObj P (prof false) (prof true).1 (prof true).2)
        (fun b ↦ match b with
          | false => γe
          | true => (γdx, γdy)) := by
  rw [isSymmetricPrivacyNashEquilibrium_iff, GameTheory.isNashEquilibriumOn_iff]
  constructor
  · rintro ⟨hsym, he, hd⟩
    refine ⟨fun b ↦ ?_, fun b y hy ↦ ?_⟩
    · cases b <;> [exact hsym; exact Set.mem_univ _]
    · cases b
      · simpa using he y hy
      · simpa using hd y.1 y.2
  · rintro ⟨hmem, hopt⟩
    refine ⟨hmem false, fun γe' hsym' ↦ ?_, fun γdx' γdy' ↦ ?_⟩
    · simpa using hopt false γe' hsym'
    · simpa using hopt true (γdx', γdy') (Set.mem_univ _)

/-- Equivalence between `IsPurePrivacyNashEquilibrium` and constrained two-player strategic Nash
equilibrium `GameTheory.IsNashEquilibriumOn` restricted to deterministic symmetric encoders and
deterministic decoders. -/
theorem isPurePrivacyNashEquilibrium_iff_isNashEquilibriumOn
    (P : PMF (Bool × Bool)) (ρ : ℝ) (γe : DiscreteChannel (Bool × Bool) Bool)
    (γdx γdy : DiscreteChannel Bool Bool) :
    IsPurePrivacyNashEquilibrium P ρ γe γdx γdy ↔
      GameTheory.IsNashEquilibriumOn
        (X := fun b : Bool ↦
          Bool.rec (DiscreteChannel (Bool × Bool) Bool)
            (DiscreteChannel Bool Bool × DiscreteChannel Bool Bool) b)
        (fun b ↦ match b with
          | false => {e | IsPureSymmetricEncoder e}
          | true => {d | IsPureDecoder d.1 ∧ IsPureDecoder d.2})
        (fun b prof ↦ match b with
          | false => encoderObj P ρ (prof false) (prof true).1 (prof true).2
          | true => decoderObj P (prof false) (prof true).1 (prof true).2)
        (fun b ↦ match b with
          | false => γe
          | true => (γdx, γdy)) := by
  rw [isPurePrivacyNashEquilibrium_iff, GameTheory.isNashEquilibriumOn_iff]
  constructor
  · rintro ⟨he_p, hdx_p, hdy_p, he, hd⟩
    refine ⟨fun b ↦ ?_, fun b y hy ↦ ?_⟩
    · cases b <;> [exact he_p; exact ⟨hdx_p, hdy_p⟩]
    · cases b
      · simpa using he y hy
      · simpa using hd y.1 y.2 hy.1 hy.2
  · rintro ⟨hmem, hopt⟩
    refine ⟨hmem false, (hmem true).1, (hmem true).2, fun γe' hp' ↦ ?_,
      fun γdx' γdy' hdx' hdy' ↦ ?_⟩
    · simpa using hopt false γe' hp'
    · simpa using hopt true (γdx', γdy') ⟨hdx', hdy'⟩

/-- General Stackelberg equilibrium over all stochastic encoder and decoder policies: there exists
a follower best-response map assigning to each encoder `γe'` an optimal decoder pair
`(γdx'(γe'), γdy'(γe'))` such that `γe` maximizes the resulting leader objective. -/
def IsPrivacyStackelbergEquilibrium (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool) : Prop :=
  ∃ br : DiscreteChannel (Bool × Bool) Bool →
      DiscreteChannel Bool Bool × DiscreteChannel Bool Bool,
    br γe = (γdx, γdy) ∧
    (∀ γe' : DiscreteChannel (Bool × Bool) Bool,
      ∀ γdx' γdy' : DiscreteChannel Bool Bool,
        decoderObj P γe' γdx' γdy' ≤ decoderObj P γe' (br γe').1 (br γe').2) ∧
    (∀ γe' : DiscreteChannel (Bool × Bool) Bool,
      encoderObj P ρ γe' (br γe').1 (br γe').2 ≤ encoderObj P ρ γe γdx γdy)

lemma isPrivacyStackelbergEquilibrium_def (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool) :
    IsPrivacyStackelbergEquilibrium P ρ γe γdx γdy =
      (∃ br : DiscreteChannel (Bool × Bool) Bool →
          DiscreteChannel Bool Bool × DiscreteChannel Bool Bool,
        br γe = (γdx, γdy) ∧
        (∀ γe' : DiscreteChannel (Bool × Bool) Bool,
          ∀ γdx' γdy' : DiscreteChannel Bool Bool,
            decoderObj P γe' γdx' γdy' ≤ decoderObj P γe' (br γe').1 (br γe').2) ∧
        (∀ γe' : DiscreteChannel (Bool × Bool) Bool,
          encoderObj P ρ γe' (br γe').1 (br γe').2 ≤ encoderObj P ρ γe γdx γdy)) := by rfl

@[simp, grind =]
theorem isPrivacyStackelbergEquilibrium_iff (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool) :
    IsPrivacyStackelbergEquilibrium P ρ γe γdx γdy ↔
      ∃ br : DiscreteChannel (Bool × Bool) Bool →
          DiscreteChannel Bool Bool × DiscreteChannel Bool Bool,
        br γe = (γdx, γdy) ∧
        (∀ γe' : DiscreteChannel (Bool × Bool) Bool,
          ∀ γdx' γdy' : DiscreteChannel Bool Bool,
            decoderObj P γe' γdx' γdy' ≤ decoderObj P γe' (br γe').1 (br γe').2) ∧
        (∀ γe' : DiscreteChannel (Bool × Bool) Bool,
          encoderObj P ρ γe' (br γe').1 (br γe').2 ≤ encoderObj P ρ γe γdx γdy) := by rfl

/-- Symmetric-encoder Stackelberg equilibrium: there exists a follower best-response policy
mapping each symmetric encoder `γe'` to an optimal decoder pair `(γdx'(γe'), γdy'(γe'))` such
that `γe` maximizes the resulting leader objective over all symmetric encoders. -/
def IsSymmetricPrivacyStackelbergEquilibrium (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool) : Prop :=
  IsSymmetricEncoder γe ∧
    ∃ br : DiscreteChannel (Bool × Bool) Bool →
        DiscreteChannel Bool Bool × DiscreteChannel Bool Bool,
      br γe = (γdx, γdy) ∧
      (∀ γe' : DiscreteChannel (Bool × Bool) Bool, IsSymmetricEncoder γe' →
        ∀ γdx' γdy' : DiscreteChannel Bool Bool,
          decoderObj P γe' γdx' γdy' ≤ decoderObj P γe' (br γe').1 (br γe').2) ∧
      (∀ γe' : DiscreteChannel (Bool × Bool) Bool, IsSymmetricEncoder γe' →
        encoderObj P ρ γe' (br γe').1 (br γe').2 ≤ encoderObj P ρ γe γdx γdy)

lemma isSymmetricPrivacyStackelbergEquilibrium_def (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool) :
    IsSymmetricPrivacyStackelbergEquilibrium P ρ γe γdx γdy =
      (IsSymmetricEncoder γe ∧
        ∃ br : DiscreteChannel (Bool × Bool) Bool →
             DiscreteChannel Bool Bool × DiscreteChannel Bool Bool,
          br γe = (γdx, γdy) ∧
          (∀ γe' : DiscreteChannel (Bool × Bool) Bool, IsSymmetricEncoder γe' →
            ∀ γdx' γdy' : DiscreteChannel Bool Bool,
              decoderObj P γe' γdx' γdy' ≤ decoderObj P γe' (br γe').1 (br γe').2) ∧
          (∀ γe' : DiscreteChannel (Bool × Bool) Bool, IsSymmetricEncoder γe' →
            encoderObj P ρ γe' (br γe').1 (br γe').2 ≤ encoderObj P ρ γe γdx γdy)) := by rfl

@[simp, grind =]
theorem isSymmetricPrivacyStackelbergEquilibrium_iff (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool) :
    IsSymmetricPrivacyStackelbergEquilibrium P ρ γe γdx γdy ↔
      IsSymmetricEncoder γe ∧
        ∃ br : DiscreteChannel (Bool × Bool) Bool →
            DiscreteChannel Bool Bool × DiscreteChannel Bool Bool,
          br γe = (γdx, γdy) ∧
          (∀ γe' : DiscreteChannel (Bool × Bool) Bool, IsSymmetricEncoder γe' →
            ∀ γdx' γdy' : DiscreteChannel Bool Bool,
              decoderObj P γe' γdx' γdy' ≤ decoderObj P γe' (br γe').1 (br γe').2) ∧
          (∀ γe' : DiscreteChannel (Bool × Bool) Bool, IsSymmetricEncoder γe' →
            encoderObj P ρ γe' (br γe').1 (br γe').2 ≤ encoderObj P ρ γe γdx γdy) := by rfl

/-- Every general Stackelberg equilibrium with a symmetric encoder is a symmetric-encoder
Stackelberg equilibrium. -/
theorem IsPrivacyStackelbergEquilibrium.isSymmetric {P : PMF (Bool × Bool)} {ρ : ℝ}
    {γe : DiscreteChannel (Bool × Bool) Bool} {γdx γdy : DiscreteChannel Bool Bool}
    (hst : IsPrivacyStackelbergEquilibrium P ρ γe γdx γdy) (hsym : IsSymmetricEncoder γe) :
    IsSymmetricPrivacyStackelbergEquilibrium P ρ γe γdx γdy := by
  rcases hst with ⟨br, hbreq, hbr_opt, hlead_opt⟩
  exact ⟨hsym, br, hbreq, fun γe' _ ↦ hbr_opt γe', fun γe' _ ↦ hlead_opt γe'⟩

/-- Tie-independent (strong) symmetric-encoder Stackelberg equilibrium: `(γdx, γdy)` is a
follower best response to `γe`, and `γe` beats every symmetric encoder `γe'` under *all* follower
best responses to `γe'`. -/
def IsStrongSymmetricPrivacyStackelbergEquilibrium (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool) : Prop :=
  IsSymmetricEncoder γe ∧
    (∀ γdx' γdy' : DiscreteChannel Bool Bool,
      decoderObj P γe γdx' γdy' ≤ decoderObj P γe γdx γdy) ∧
    (∀ γe' : DiscreteChannel (Bool × Bool) Bool, IsSymmetricEncoder γe' →
      ∀ γdx' γdy' : DiscreteChannel Bool Bool,
        (∀ γdx'' γdy'' : DiscreteChannel Bool Bool,
          decoderObj P γe' γdx'' γdy'' ≤ decoderObj P γe' γdx' γdy') →
        encoderObj P ρ γe' γdx' γdy' ≤ encoderObj P ρ γe γdx γdy)

lemma isStrongSymmetricPrivacyStackelbergEquilibrium_def (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool) :
    IsStrongSymmetricPrivacyStackelbergEquilibrium P ρ γe γdx γdy =
      (IsSymmetricEncoder γe ∧
        (∀ γdx' γdy' : DiscreteChannel Bool Bool,
          decoderObj P γe γdx' γdy' ≤ decoderObj P γe γdx γdy) ∧
        (∀ γe' : DiscreteChannel (Bool × Bool) Bool, IsSymmetricEncoder γe' →
          ∀ γdx' γdy' : DiscreteChannel Bool Bool,
            (∀ γdx'' γdy'' : DiscreteChannel Bool Bool,
              decoderObj P γe' γdx'' γdy'' ≤ decoderObj P γe' γdx' γdy') →
            encoderObj P ρ γe' γdx' γdy' ≤ encoderObj P ρ γe γdx γdy)) := by rfl

@[simp, grind =]
theorem isStrongSymmetricPrivacyStackelbergEquilibrium_iff (P : PMF (Bool × Bool)) (ρ : ℝ)
    (γe : DiscreteChannel (Bool × Bool) Bool) (γdx γdy : DiscreteChannel Bool Bool) :
    IsStrongSymmetricPrivacyStackelbergEquilibrium P ρ γe γdx γdy ↔
      IsSymmetricEncoder γe ∧
        (∀ γdx' γdy' : DiscreteChannel Bool Bool,
          decoderObj P γe γdx' γdy' ≤ decoderObj P γe γdx γdy) ∧
        (∀ γe' : DiscreteChannel (Bool × Bool) Bool, IsSymmetricEncoder γe' →
          ∀ γdx' γdy' : DiscreteChannel Bool Bool,
            (∀ γdx'' γdy'' : DiscreteChannel Bool Bool,
              decoderObj P γe' γdx'' γdy'' ≤ decoderObj P γe' γdx' γdy') →
            encoderObj P ρ γe' γdx' γdy' ≤ encoderObj P ρ γe γdx γdy) := by rfl

end ObjectivesAndEquilibria

end Papers.arxiv_2111_05947
