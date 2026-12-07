module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran and Aslan Tchamkerten,
   "Zero-Error Sum Modulo Two with a Common Observation", arXiv:2102.00697 (v2),
   https://arxiv.org/abs/2102.00697. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2102_00697.CouplingAndMainResult

/-!
# Theorem 2 (``)

Formalizes Section V (``) of Milad Sefidgaran and Aslan Tchamkerten,
*"Zero-Error Sum Modulo Two with a Common Observation"* (`arXiv:2102.00697v2`):

- **Feasible domain and objective (`GeneralDef`)**: `GeneralFeasibleParams` bundling
  $(w, u_1, u_2, u_3, u_4, v_1, v_2, v_3, v_4)$ subject to `\eqref{eq:uvRange}` and
  `\eqref{eq:uvLinearC}`, `generalInnerObj` (using $2 w$ in place of the `2 g` typo at
  `main.tex:321,323`), `generalMaxTerm`, `generalL`, and `generalLStar`.
- **Theorem 2 (``) (`GeneralProof`)**: non-asymptotic proof
  `generalMainResult_lower_bound_block` (via single-letter coordinate decomposition and
  perspective concavity, without needing asymptotic typicality), asymptotic corollary
  `generalMainResult_lower_bound`, and joint non-vacuity `generalMainResult_nonvacuous`.
  (The specialization to `\eqref{eq:probDist}` and the three tightness regimes of `main.tex:338–340`
  are formalized in `GeneralReduction.lean` and `GeneralTightness.lean`.)

## Main declarations

- `Papers.arxiv_2102_00697.GeneralFeasibleParams`
- `Papers.arxiv_2102_00697.generalInnerObj`
- `Papers.arxiv_2102_00697.generalMaxTerm`
- `Papers.arxiv_2102_00697.generalL`
- `Papers.arxiv_2102_00697.generalLStar`
- `Papers.arxiv_2102_00697.generalMainResult_lower_bound_block`
- `Papers.arxiv_2102_00697.generalMainResult_lower_bound`
- `Papers.arxiv_2102_00697.generalMainResult_nonvacuous`

## Source correspondence

- ``, `\eqref{eq:generalBound}`, `\eqref{eq:LDefinition}`,
  `\eqref{eq:uvRange}`, `\eqref{eq:uvLinearC}` (Theorem 2, lines 306–336):
  `GeneralFeasibleParams`, `generalInnerObj`, `generalMaxTerm`, `generalL`, `generalLStar`,
  `generalMainResult_lower_bound_block`, `generalMainResult_lower_bound`

## Formalization notes

- `main.tex:321,323` print `2 g h_b(u_2 / w)` and `2 g h_b(v_2 / w)` in `\eqref{eq:LDefinition}`,
  whereas `w` is the scalar variable ($0 \le w \le d/2$) defined in line 325 and matching line 370
  (and `g` denotes the function `g(\mathbf{Z}, \tilde{\mathbf{Z}})` from Lemma 2). Both terms in
  `generalInnerObj` use `2 * w`; see `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_00697

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

/-! ### Feasible parameter space and objective for Theorem 2 (``) -/

section GeneralDef

/-- Feasible parameter tuple $(w, \mathbf{u}, \mathbf{v})$ at coupling distance $d \in \mathbb{R}$
for a binary source $\mu : \mathrm{PMF}\,(\mathrm{Bool} \times \mathrm{Bool} \times \mathrm{Bool})$
with $p = P(Z = 0)$, $d' = d/2$, satisfying `\eqref{eq:uvRange}` and `\eqref{eq:uvLinearC}`.
Nonnegativity $0 \le u_i, v_i$ and $0 \le w \le d/2$ (hence $0 \le d$) are part of the implicit
probability-weight domain in the paper, where $u_i, v_i, w$ represent coordinate marginals. -/
@[ext] structure GeneralFeasibleParams (μ : PMF (Bool × Bool × Bool)) (d : ℝ) where
  /-- Coupling weight $w = P(Z = 0, \tilde{Z} = 1, G = 0) \in [0, d/2]$. -/
  w : ℝ
  /-- Marginal coordinate weight $u_1 = P(X = 0, Z = 0, \tilde{Z} = 0)$. -/
  u₁ : ℝ
  /-- Marginal coordinate weight $u_2 = P(X = 0, Z = 0, \tilde{Z} = 1, G = 0)$. -/
  u₂ : ℝ
  /-- Marginal coordinate weight $u_3 = P(X = 0, Z = 0, \tilde{Z} = 1, G = 1)$. -/
  u₃ : ℝ
  /-- Marginal coordinate weight $u_4 = P(X = 0, Z = 1, \tilde{Z} = 1)$. -/
  u₄ : ℝ
  /-- Marginal coordinate weight $v_1 = P(Y = 0, Z = 0, \tilde{Z} = 0)$. -/
  v₁ : ℝ
  /-- Marginal coordinate weight $v_2 = P(Y = 0, Z = 0, \tilde{Z} = 1, G = 0)$. -/
  v₂ : ℝ
  /-- Marginal coordinate weight $v_3 = P(Y = 0, Z = 0, \tilde{Z} = 1, G = 1)$. -/
  v₃ : ℝ
  /-- Marginal coordinate weight $v_4 = P(Y = 0, Z = 1, \tilde{Z} = 1)$. -/
  v₄ : ℝ
  /-- Nonnegativity $0 \le w$. -/
  hw0 : 0 ≤ w
  /-- Upper bound $w \le d / 2$. -/
  hwd : w ≤ d / 2
  /-- Nonnegativity of $u_1$. -/
  hu₁0 : 0 ≤ u₁
  /-- Nonnegativity of $u_2$. -/
  hu₂0 : 0 ≤ u₂
  /-- Nonnegativity of $u_3$. -/
  hu₃0 : 0 ≤ u₃
  /-- Nonnegativity of $u_4$. -/
  hu₄0 : 0 ≤ u₄
  /-- Nonnegativity of $v_1$. -/
  hv₁0 : 0 ≤ v₁
  /-- Nonnegativity of $v_2$. -/
  hv₂0 : 0 ≤ v₂
  /-- Nonnegativity of $v_3$. -/
  hv₃0 : 0 ≤ v₃
  /-- Nonnegativity of $v_4$. -/
  hv₄0 : 0 ≤ v₄
  /-- Range constraint $u_1 \le p - d/2$ (`\eqref{eq:uvRange}`). -/
  hu₁_le : u₁ ≤ (μ.map sourceZ false).toReal - d / 2
  /-- Range constraint $u_2 \le w$ (`\eqref{eq:uvRange}`). -/
  hu₂_le : u₂ ≤ w
  /-- Range constraint $u_3 \le d/2 - w$ (`\eqref{eq:uvRange}`). -/
  hu₃_le : u₃ ≤ d / 2 - w
  /-- Range constraint $u_4 \le \bar{p} - d/2$ (`\eqref{eq:uvRange}`). -/
  hu₄_le : u₄ ≤ (1 - (μ.map sourceZ false).toReal) - d / 2
  /-- Range constraint $v_1 \le p - d/2$ (`\eqref{eq:uvRange}`). -/
  hv₁_le : v₁ ≤ (μ.map sourceZ false).toReal - d / 2
  /-- Range constraint $v_2 \le w$ (`\eqref{eq:uvRange}`). -/
  hv₂_le : v₂ ≤ w
  /-- Range constraint $v_3 \le d/2 - w$ (`\eqref{eq:uvRange}`). -/
  hv₃_le : v₃ ≤ d / 2 - w
  /-- Range constraint $v_4 \le \bar{p} - d/2$ (`\eqref{eq:uvRange}`). -/
  hv₄_le : v₄ ≤ (1 - (μ.map sourceZ false).toReal) - d / 2
  /-- Linear marginal constraint $u_1 + u_2 + u_3 = P(X = 0, Z = 0)$ (`\eqref{eq:uvLinearC}`). -/
  hu_sum0 : u₁ + u₂ + u₃ = (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, false)).toReal
  /-- Linear marginal constraint $u_2 - u_3 + u_4 = P(X = 0, Z = 1) + w - d/2$
  (`\eqref{eq:uvLinearC}`). -/
  hu_sum1 : u₂ - u₃ + u₄ =
    (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, true)).toReal + w - d / 2
  /-- Linear marginal constraint $v_1 + v_2 + v_3 = P(Y = 0, Z = 0)$ (`\eqref{eq:uvLinearC}`). -/
  hv_sum0 : v₁ + v₂ + v₃ = (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, false)).toReal
  /-- Linear marginal constraint $v_2 - v_3 + v_4 = P(Y = 0, Z = 1) + w - d/2$
  (`\eqref{eq:uvLinearC}`). -/
  hv_sum1 : v₂ - v₃ + v₄ =
    (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, true)).toReal + w - d / 2

/-- Inner bracketed objective in `\eqref{eq:LDefinition}` (lines 320–323, using `2 * w` in place of
the typographical `2 g` in lines 321 and 323):
$$(p - d') h_b\!\left(\frac{u_1}{p - d'}\right)
  + (\bar{p} - d') h_b\!\left(\frac{u_4}{\bar{p} - d'}\right)
  + 2 w h_b\!\left(\frac{u_2}{w}\right) + 2 (d' - w) h_b\!\left(\frac{u_3}{d' - w}\right)$$
plus the matching `v` terms, written via `perspectiveBinEntropy`. -/
def generalInnerObj (μ : PMF (Bool × Bool × Bool)) (d : ℝ)
    (P : GeneralFeasibleParams μ d) : ℝ :=
  let p := (μ.map sourceZ false).toReal
  let d' := d / 2
  perspectiveBinEntropy (p - d') P.u₁ + perspectiveBinEntropy (1 - p - d') P.u₄ +
    2 * perspectiveBinEntropy P.w P.u₂ + 2 * perspectiveBinEntropy (d' - P.w) P.u₃ +
    (perspectiveBinEntropy (p - d') P.v₁ + perspectiveBinEntropy (1 - p - d') P.v₄ +
      2 * perspectiveBinEntropy P.w P.v₂ + 2 * perspectiveBinEntropy (d' - P.w) P.v₃)

lemma generalInnerObj_def (μ : PMF (Bool × Bool × Bool)) (d : ℝ)
    (P : GeneralFeasibleParams μ d) :
    generalInnerObj μ d P =
      perspectiveBinEntropy ((μ.map sourceZ false).toReal - d / 2) P.u₁ +
        perspectiveBinEntropy (1 - (μ.map sourceZ false).toReal - d / 2) P.u₄ +
        2 * perspectiveBinEntropy P.w P.u₂ + 2 * perspectiveBinEntropy (d / 2 - P.w) P.u₃ +
        (perspectiveBinEntropy ((μ.map sourceZ false).toReal - d / 2) P.v₁ +
          perspectiveBinEntropy (1 - (μ.map sourceZ false).toReal - d / 2) P.v₄ +
          2 * perspectiveBinEntropy P.w P.v₂ +
          2 * perspectiveBinEntropy (d / 2 - P.w) P.v₃) := by rfl

lemma generalInnerObj_le (μ : PMF (Bool × Bool × Bool)) {d : ℝ}
    (P : GeneralFeasibleParams μ d) :
    generalInnerObj μ d P ≤ 2 := by
  have h1 : perspectiveBinEntropy ((μ.map sourceZ false).toReal - d / 2) P.u₁ ≤
      (μ.map sourceZ false).toReal - d / 2 :=
    perspectiveBinEntropy_le_fst (P.hu₁0.trans P.hu₁_le) P.u₁
  have h4 : perspectiveBinEntropy (1 - (μ.map sourceZ false).toReal - d / 2) P.u₄ ≤
      1 - (μ.map sourceZ false).toReal - d / 2 :=
    perspectiveBinEntropy_le_fst (P.hu₄0.trans P.hu₄_le) P.u₄
  have h2 : perspectiveBinEntropy P.w P.u₂ ≤ P.w :=
    perspectiveBinEntropy_le_fst P.hw0 P.u₂
  have h3 : perspectiveBinEntropy (d / 2 - P.w) P.u₃ ≤ d / 2 - P.w :=
    perspectiveBinEntropy_le_fst (sub_nonneg.2 P.hwd) P.u₃
  have h1v : perspectiveBinEntropy ((μ.map sourceZ false).toReal - d / 2) P.v₁ ≤
      (μ.map sourceZ false).toReal - d / 2 :=
    perspectiveBinEntropy_le_fst (P.hv₁0.trans P.hv₁_le) P.v₁
  have h4v : perspectiveBinEntropy (1 - (μ.map sourceZ false).toReal - d / 2) P.v₄ ≤
      1 - (μ.map sourceZ false).toReal - d / 2 :=
    perspectiveBinEntropy_le_fst (P.hv₄0.trans P.hv₄_le) P.v₄
  have h2v : perspectiveBinEntropy P.w P.v₂ ≤ P.w :=
    perspectiveBinEntropy_le_fst P.hw0 P.v₂
  have h3v : perspectiveBinEntropy (d / 2 - P.w) P.v₃ ≤ d / 2 - P.w :=
    perspectiveBinEntropy_le_fst (sub_nonneg.2 P.hwd) P.v₃
  rw [generalInnerObj_def]
  linarith

lemma generalInnerObj_nonneg (μ : PMF (Bool × Bool × Bool)) {d : ℝ}
    (P : GeneralFeasibleParams μ d) :
    0 ≤ generalInnerObj μ d P := by
  rw [generalInnerObj_def]
  have h1 := perspectiveBinEntropy_nonneg P.hu₁0 P.hu₁_le
  have h4 := perspectiveBinEntropy_nonneg P.hu₄0 P.hu₄_le
  have h2 := perspectiveBinEntropy_nonneg P.hu₂0 P.hu₂_le
  have h3 := perspectiveBinEntropy_nonneg P.hu₃0 P.hu₃_le
  have h1v := perspectiveBinEntropy_nonneg P.hv₁0 P.hv₁_le
  have h4v := perspectiveBinEntropy_nonneg P.hv₄0 P.hv₄_le
  have h2v := perspectiveBinEntropy_nonneg P.hv₂0 P.hv₂_le
  have h3v := perspectiveBinEntropy_nonneg P.hv₃0 P.hv₃_le
  linarith

/-- Supremum $\sup_{\mathbf{u}, \mathbf{v}, w} [\dots]$ over `GeneralFeasibleParams μ d` in
`\eqref{eq:LDefinition}`. -/
def generalMaxTerm (μ : PMF (Bool × Bool × Bool)) (d : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ P : GeneralFeasibleParams μ d, r = generalInnerObj μ d P }

lemma generalMaxTerm_def (μ : PMF (Bool × Bool × Bool)) (d : ℝ) :
    generalMaxTerm μ d =
      sSup { r : ℝ | ∃ P : GeneralFeasibleParams μ d, r = generalInnerObj μ d P } := by rfl

lemma generalInnerObj_le_generalMaxTerm (μ : PMF (Bool × Bool × Bool)) (d : ℝ)
    (P : GeneralFeasibleParams μ d) :
    generalInnerObj μ d P ≤ generalMaxTerm μ d := by
  have hbdd : BddAbove { r : ℝ | ∃ Q : GeneralFeasibleParams μ d, r = generalInnerObj μ d Q } := by
    refine ⟨2, ?_⟩
    rintro r ⟨Q, rfl⟩
    exact generalInnerObj_le μ Q
  exact le_csSup hbdd ⟨P, rfl⟩

/-- Auxiliary function $L(p, d)$ of Theorem 2 (``,
`\eqref{eq:LDefinition}`):
$$L(p, d) \triangleq H_2(X, Y, Z) - p h_b\!\left(\frac{d/2}{p}\right)
  - \bar{p} h_b\!\left(\frac{d/2}{\bar{p}}\right) - \mathrm{generalMaxTerm}\,\mu\,d.$$ -/
def generalL (μ : PMF (Bool × Bool × Bool)) (d : ℝ) : ℝ :=
  let p := (μ.map sourceZ false).toReal
  pmfEntropyBase 2 μ -
    (perspectiveBinEntropy p (d / 2) + perspectiveBinEntropy (1 - p) (d / 2)) -
    generalMaxTerm μ d

lemma generalL_def (μ : PMF (Bool × Bool × Bool)) (d : ℝ) :
    generalL μ d = pmfEntropyBase 2 μ -
      (perspectiveBinEntropy ((μ.map sourceZ false).toReal) (d / 2) +
        perspectiveBinEntropy (1 - (μ.map sourceZ false).toReal) (d / 2)) -
      generalMaxTerm μ d := by rfl

/-- Minimum $L^*(p) = \inf_{0 \le d \le 2p(1-p),\, \mathrm{feasible}(d)} L(p, d)$ in Theorem 2
(``, line 313).

The explicit constraints $0 \le d$ and `Nonempty (GeneralFeasibleParams μ d)` faithfully match
the paper's domain (`\eqref{eq:uvRange}`–`\eqref{eq:uvLinearC}`): $0 \le w \le d/2$ forces
$0 \le d$, and in the paper an infeasible $d$ gives $\max_{\mathbf{u}, \mathbf{v}, w} \emptyset
= -\infty$ in `\eqref{eq:LDefinition}`, hence $L(p, d) = +\infty$ which is automatically
excluded from $\min_d L(p, d)$. Filtering out empty `GeneralFeasibleParams μ d` (for example,
when $X \equiv x_0$ and $Y = Z$ makes `GeneralFeasibleParams μ d` empty for every $d > 0$)
prevents Lean's totalized `sSup ∅ = 0` junk value from creating spurious finite $L(p, d)$
candidates. -/
def generalLStar (μ : PMF (Bool × Bool × Bool)) : ℝ :=
  let p := (μ.map sourceZ false).toReal
  sInf { r : ℝ | ∃ d : ℝ, 0 ≤ d ∧ d ≤ 2 * p * (1 - p) ∧
    Nonempty (GeneralFeasibleParams μ d) ∧ r = generalL μ d }

lemma generalLStar_def (μ : PMF (Bool × Bool × Bool)) :
    generalLStar μ =
      sInf { r : ℝ | ∃ d : ℝ, 0 ≤ d ∧
        d ≤ 2 * (μ.map sourceZ false).toReal * (1 - (μ.map sourceZ false).toReal) ∧
        Nonempty (GeneralFeasibleParams μ d) ∧
        r = generalL μ d } := by rfl

lemma map_sourceZ_false_le_one (μ : PMF (Bool × Bool × Bool)) :
    (μ.map sourceZ false).toReal ≤ 1 := by
  let pZ := μ.map sourceZ
  have h1 : pZ false + pZ true = 1 := by
    simpa [Fintype.sum_bool, add_comm] using (tsum_fintype pZ).symm.trans pZ.tsum_coe
  have hsum : (pZ false).toReal + (pZ true).toReal = 1 := by
    rw [← ENNReal.toReal_add (pZ.apply_ne_top _) (pZ.apply_ne_top _), h1, ENNReal.toReal_one]
  change (pZ false).toReal ≤ 1
  linarith [ENNReal.toReal_nonneg (a := pZ true)]

lemma map_sourceZ_true_eq (μ : PMF (Bool × Bool × Bool)) :
    (μ.map sourceZ true).toReal = 1 - (μ.map sourceZ false).toReal := by
  let pZ := μ.map sourceZ
  have h1 : pZ false + pZ true = 1 := by
    simpa [Fintype.sum_bool, add_comm] using (tsum_fintype pZ).symm.trans pZ.tsum_coe
  have hsum : (pZ false).toReal + (pZ true).toReal = 1 := by
    rw [← ENNReal.toReal_add (pZ.apply_ne_top _) (pZ.apply_ne_top _), h1, ENNReal.toReal_one]
  change (pZ true).toReal = 1 - (pZ false).toReal
  linarith

private lemma map_fst_snd_le_snd (μ : PMF (Bool × Bool × Bool))
    (f : Bool × Bool × Bool → Bool) (z : Bool) :
    (μ.map (fun ω ↦ (f ω, sourceZ ω)) (false, z)).toReal ≤ (μ.map sourceZ z).toReal := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (congrArg Prod.snd h1) h2
  · exact zero_le
  · exact le_rfl

lemma nonempty_generalFeasibleParams_zero (μ : PMF (Bool × Bool × Bool)) :
    Nonempty (GeneralFeasibleParams μ 0) := by
  refine ⟨
    { w := 0
      u₁ := (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, false)).toReal
      u₂ := 0
      u₃ := 0
      u₄ := (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, true)).toReal
      v₁ := (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, false)).toReal
      v₂ := 0
      v₃ := 0
      v₄ := (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, true)).toReal
      hw0 := le_rfl
      hwd := by norm_num
      hu₁0 := ENNReal.toReal_nonneg
      hu₂0 := le_rfl
      hu₃0 := le_rfl
      hu₄0 := ENNReal.toReal_nonneg
      hv₁0 := ENNReal.toReal_nonneg
      hv₂0 := le_rfl
      hv₃0 := le_rfl
      hv₄0 := ENNReal.toReal_nonneg
      hu₁_le := by
        simpa using map_fst_snd_le_snd μ sourceX false
      hu₂_le := le_rfl
      hu₃_le := by norm_num
      hu₄_le := by
        rw [← map_sourceZ_true_eq μ]
        simpa using map_fst_snd_le_snd μ sourceX true
      hv₁_le := by
        simpa using map_fst_snd_le_snd μ sourceY false
      hv₂_le := le_rfl
      hv₃_le := by norm_num
      hv₄_le := by
        rw [← map_sourceZ_true_eq μ]
        simpa using map_fst_snd_le_snd μ sourceY true
      hu_sum0 := by ring
      hu_sum1 := by ring
      hv_sum0 := by ring
      hv_sum1 := by ring }⟩

lemma generalLStar_le (μ : PMF (Bool × Bool × Bool)) {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 2 * (μ.map sourceZ false).toReal *
      (1 - (μ.map sourceZ false).toReal))
    (hne : Nonempty (GeneralFeasibleParams μ d)) :
    generalLStar μ ≤ generalL μ d := by
  have hp0 : 0 ≤ (μ.map sourceZ false).toReal := ENNReal.toReal_nonneg
  have hp1 : (μ.map sourceZ false).toReal ≤ 1 := map_sourceZ_false_le_one μ
  have hbdd : BddBelow { r : ℝ | ∃ d' : ℝ, 0 ≤ d' ∧
      d' ≤ 2 * (μ.map sourceZ false).toReal * (1 - (μ.map sourceZ false).toReal) ∧
      Nonempty (GeneralFeasibleParams μ d') ∧
      r = generalL μ d' } := by
    refine ⟨pmfEntropyBase 2 μ - 4, ?_⟩
    rintro r ⟨d', hd0', hd1', _, rfl⟩
    rw [generalL_def]
    have hp_le : perspectiveBinEntropy ((μ.map sourceZ false).toReal) (d' / 2) +
        perspectiveBinEntropy (1 - (μ.map sourceZ false).toReal) (d' / 2) ≤ 1 := by
      have h1 := perspectiveBinEntropy_le_fst hp0 (d' / 2)
      have h2 := perspectiveBinEntropy_le_fst (sub_nonneg.2 hp1) (d' / 2)
      linarith
    have hm_le : generalMaxTerm μ d' ≤ 2 := by
      rcases Set.eq_empty_or_nonempty
          { r : ℝ | ∃ P : GeneralFeasibleParams μ d', r = generalInnerObj μ d' P } with
        hemp | hne'
      · simp [generalMaxTerm_def, hemp]
      · refine csSup_le hne' ?_
        rintro s ⟨P, rfl⟩
        exact generalInnerObj_le μ P
    linarith
  exact csInf_le hbdd ⟨d, hd0, hd1, hne, rfl⟩

end GeneralDef

/-! ### Non-asymptotic proof of Theorem 2 (``) -/

section GeneralProof

private lemma coupledBlockPMF_swap_apply {Z : Type*} (μ : PMF (Bool × Z × Bool)) {n : ℕ}
    (S : XorCodingScheme Z n) (q : (Fin n → (Bool × Z × Bool)) × (Fin n → (Bool × Z × Bool))) :
    coupledBlockPMF μ S q.swap = coupledBlockPMF μ S q := by
  rcases q with ⟨ω₁, ω₂⟩
  change coupledBlockPMF μ S (ω₂, ω₁) = coupledBlockPMF μ S (ω₁, ω₂)
  rw [coupledBlockPMF_apply, coupledBlockPMF_apply]
  by_cases h : S.rvPair ω₁ = S.rvPair ω₂
  · simp only [h, ↓reduceIte]
    rw [mul_comm (blockSourcePMF μ n ω₁)]
  · simp only [h, Ne.symm h, ↓reduceIte]

private lemma coupledBlockPMF_coord_fst_marginal (μ : PMF (Bool × Bool × Bool)) {n : ℕ}
    (S : XorCodingScheme Bool n) (i : Fin n) :
    (coupledBlockPMF μ S).map (fun q ↦ q.1 i) = μ := by
  have hcomp : (coupledBlockPMF μ S).map (fun q ↦ q.1 i) =
      ((blockSourcePMF μ n).map (fun ω (j : Fin n) ↦ id (ω j))).map (fun f ↦ f i) := by
    have h1 : (coupledBlockPMF μ S).map (fun q ↦ q.1 i) =
        (((coupledBlockPMF μ S).map Prod.fst).map (fun ω (j : Fin n) ↦ id (ω j))).map
          (fun f ↦ f i) := by
      rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [h1, coupledBlockPMF_map_fst]
  rw [hcomp, blockSourcePMF_map_pi, pmf_pi_map_eval, PMF.map_id]

private lemma coupledBlockPMF_coord_snd_marginal (μ : PMF (Bool × Bool × Bool)) {n : ℕ}
    (S : XorCodingScheme Bool n) (i : Fin n) :
    (coupledBlockPMF μ S).map (fun q ↦ q.2 i) = μ := by
  have hcomp : (coupledBlockPMF μ S).map (fun q ↦ q.2 i) =
      ((coupledBlockPMF μ S).map (fun q ↦ q.1 i)) := by
    have h1 : (coupledBlockPMF μ S).map (fun q ↦ q.2 i) =
        ((coupledBlockPMF μ S).map Prod.swap).map (fun q ↦ q.1 i) := by
      rw [PMF.map_comp]; rfl
    rw [h1, coupledBlockPMF_symm]
  rw [hcomp, coupledBlockPMF_coord_fst_marginal]

private lemma coupledBlockPMF_map_swap_eq (μ : PMF (Bool × Bool × Bool)) {n : ℕ}
    (S : XorCodingScheme Bool n) {α : Type*} (f : _ → α) (y₁ y₂ : α)
    (hiff : ∀ a b, (a, b) ∈ (coupledBlockPMF μ S).support → (y₁ = f (a, b) ↔ y₂ = f (b, a))) :
    (coupledBlockPMF μ S).map f y₁ = (coupledBlockPMF μ S).map f y₂ := by
  classical
  let c := coupledBlockPMF μ S
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  have hbij : ∀ q : (Fin n → (Bool × Bool × Bool)) × (Fin n → (Bool × Bool × Bool)),
      (if y₁ = f q then c q else 0) = (if y₂ = f q.swap then c q.swap else 0) := by
    rintro ⟨a, b⟩
    by_cases hq : c (a, b) = 0
    · have hqs : c (b, a) = 0 := by
        simpa [Prod.swap] using (coupledBlockPMF_swap_apply μ S (a, b)).trans hq
      simp [Prod.swap, hq, hqs]
    · have hqmem : (a, b) ∈ c.support := (c.mem_support_iff (a, b)).2 hq
      have hcond := hiff a b hqmem
      have hswap : c (b, a) = c (a, b) := coupledBlockPMF_swap_apply μ S (a, b)
      by_cases hL : y₁ = f (a, b)
      · have hR := hcond.1 hL
        simp only [Prod.swap, hL, hR, ↓reduceIte, hswap]
      · have hR : ¬ (y₂ = f (b, a)) := fun hr ↦ hL (hcond.2 hr)
        simp only [Prod.swap, hL, hR, ↓reduceIte]
  let f2 : (Fin n → (Bool × Bool × Bool)) × (Fin n → (Bool × Bool × Bool)) → ℝ≥0∞ :=
    fun q ↦ if y₂ = f q then c q else 0
  have hsum : (∑ q, f2 ((Equiv.prodComm _ _) q)) = ∑ q, f2 q := (Equiv.prodComm _ _).sum_comp f2
  convert (Finset.sum_congr rfl fun q _ ↦ hbij q).trans hsum

private lemma coupledBlockPMF_coord_symm (μ : PMF (Bool × Bool × Bool)) {n : ℕ}
    (S : XorCodingScheme Bool n) (i : Fin n) (x z₁ z₂ : Bool)
    (g : (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool))
    (hg : ∀ q ∈ (coupledBlockPMF μ S).support,
      vecXor (blockX q.1) (blockX q.2) = g (blockZ q.1) (blockZ q.2) ∧
        vecXor (blockY q.1) (blockY q.2) = g (blockZ q.1) (blockZ q.2)) :
    (coupledBlockPMF μ S).map (fun q ↦ (blockZ q.1 i, blockZ q.2 i,
        g (blockZ q.1) (blockZ q.2) i)) (z₁, z₂, x) =
      (coupledBlockPMF μ S).map (fun q ↦ (blockZ q.1 i, blockZ q.2 i,
          g (blockZ q.1) (blockZ q.2) i)) (z₂, z₁, x) := by
  refine coupledBlockPMF_map_swap_eq μ S _ _ _ fun a b hqmem ↦ ?_
  have hqs_mem : (b, a) ∈ (coupledBlockPMF μ S).support := by
    rw [PMF.mem_support_iff] at hqmem ⊢
    simpa [Prod.swap] using (coupledBlockPMF_swap_apply μ S (a, b)) ▸ hqmem
  have hg_sw : g (blockZ a) (blockZ b) = g (blockZ b) (blockZ a) := by
    rw [← (hg (a, b) hqmem).1, ← (hg (b, a) hqs_mem).1]
    exact vecXor_comm (blockX a) (blockX b)
  simp only [← hg_sw, Prod.ext_iff]
  tauto

private lemma coupledBlockPMF_coord_symm_X (μ : PMF (Bool × Bool × Bool)) {n : ℕ}
    (S : XorCodingScheme Bool n) (i : Fin n) (z₁ z₂ gval xval : Bool)
    (g : (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool))
    (hg : ∀ q ∈ (coupledBlockPMF μ S).support,
      vecXor (blockX q.1) (blockX q.2) = g (blockZ q.1) (blockZ q.2) ∧
        vecXor (blockY q.1) (blockY q.2) = g (blockZ q.1) (blockZ q.2)) :
    (coupledBlockPMF μ S).map (fun q ↦ (blockX q.1 i, (blockZ q.1 i, blockZ q.2 i,
        g (blockZ q.1) (blockZ q.2) i))) (xval, (z₁, z₂, gval)) =
      (coupledBlockPMF μ S).map (fun q ↦ (blockX q.1 i, (blockZ q.1 i, blockZ q.2 i,
          g (blockZ q.1) (blockZ q.2) i))) (bne xval gval, (z₂, z₁, gval)) := by
  refine coupledBlockPMF_map_swap_eq μ S _ _ _ fun a b hqmem ↦ ?_
  have hqs_mem : (b, a) ∈ (coupledBlockPMF μ S).support := by
    rw [PMF.mem_support_iff] at hqmem ⊢
    simpa [Prod.swap] using (coupledBlockPMF_swap_apply μ S (a, b)) ▸ hqmem
  have hX_eq := congrFun (hg (a, b) hqmem).1 i
  simp only [vecXor_apply] at hX_eq
  have hg_sw : g (blockZ a) (blockZ b) = g (blockZ b) (blockZ a) := by
    rw [← (hg (a, b) hqmem).1, ← (hg (b, a) hqs_mem).1]
    exact vecXor_comm (blockX a) (blockX b)
  simp only [← hg_sw, Prod.ext_iff]
  constructor
  · rintro ⟨hx, hz1, hz2, hgv⟩
    refine ⟨?_, hz2, hz1, hgv⟩
    rw [hx, hgv, ← hX_eq]
    cases ha : (a i).1 <;> cases hb : (b i).1 <;> simp [ha, hb]
  · rintro ⟨hx, hz2, hz1, hgv⟩
    refine ⟨?_, hz1, hz2, hgv⟩
    rw [hgv, ← hX_eq] at hx
    cases ha : (a i).1 <;> cases hb : (b i).1 <;> cases xval <;> simp_all

private lemma coupledBlockPMF_coord_symm_Y (μ : PMF (Bool × Bool × Bool)) {n : ℕ}
    (S : XorCodingScheme Bool n) (i : Fin n) (z₁ z₂ gval yval : Bool)
    (g : (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool))
    (hg : ∀ q ∈ (coupledBlockPMF μ S).support,
      vecXor (blockX q.1) (blockX q.2) = g (blockZ q.1) (blockZ q.2) ∧
        vecXor (blockY q.1) (blockY q.2) = g (blockZ q.1) (blockZ q.2)) :
    (coupledBlockPMF μ S).map (fun q ↦ (blockY q.1 i, (blockZ q.1 i, blockZ q.2 i,
        g (blockZ q.1) (blockZ q.2) i))) (yval, (z₁, z₂, gval)) =
      (coupledBlockPMF μ S).map (fun q ↦ (blockY q.1 i, (blockZ q.1 i, blockZ q.2 i,
          g (blockZ q.1) (blockZ q.2) i))) (bne yval gval, (z₂, z₁, gval)) := by
  refine coupledBlockPMF_map_swap_eq μ S _ _ _ fun a b hqmem ↦ ?_
  have hqs_mem : (b, a) ∈ (coupledBlockPMF μ S).support := by
    rw [PMF.mem_support_iff] at hqmem ⊢
    simpa [Prod.swap] using (coupledBlockPMF_swap_apply μ S (a, b)) ▸ hqmem
  have hY_eq := congrFun (hg (a, b) hqmem).2 i
  simp only [vecXor_apply] at hY_eq
  have hg_sw : g (blockZ a) (blockZ b) = g (blockZ b) (blockZ a) := by
    rw [← (hg (a, b) hqmem).2, ← (hg (b, a) hqs_mem).2]
    exact vecXor_comm (blockY a) (blockY b)
  simp only [← hg_sw, Prod.ext_iff]
  constructor
  · rintro ⟨hy, hz1, hz2, hgv⟩
    refine ⟨?_, hz2, hz1, hgv⟩
    rw [hy, hgv, ← hY_eq]
    cases ha : (a i).2.2 <;> cases hb : (b i).2.2 <;> simp [ha, hb]
  · rintro ⟨hy, hz2, hz1, hgv⟩
    refine ⟨?_, hz1, hz2, hgv⟩
    rw [hgv, ← hY_eq] at hy
    cases ha : (a i).2.2 <;> cases hb : (b i).2.2 <;> cases yval <;> simp_all

private lemma coord_generalParams {μ : PMF (Bool × Bool × Bool)}
    {n : ℕ} (S : XorCodingScheme Bool n)
    (g : (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool))
    (hg : ∀ q ∈ (coupledBlockPMF μ S).support,
      vecXor (blockX q.1) (blockX q.2) = g (blockZ q.1) (blockZ q.2) ∧
        vecXor (blockY q.1) (blockY q.2) = g (blockZ q.1) (blockZ q.2))
    (i : Fin n) :
    ∃ Pi : GeneralFeasibleParams μ (coordZDist μ S i),
      condEntropyRVBits (coupledBlockPMF μ S) (fun q ↦ blockX q.1 i)
          (fun q ↦ (blockZ q.1 i, blockZ q.2 i, g (blockZ q.1) (blockZ q.2) i)) +
        condEntropyRVBits (coupledBlockPMF μ S) (fun q ↦ blockY q.1 i)
          (fun q ↦ (blockZ q.1 i, blockZ q.2 i, g (blockZ q.1) (blockZ q.2) i)) ≤
        generalInnerObj μ (coordZDist μ S i) Pi := by
  let c := coupledBlockPMF μ S
  let K : (Fin n → (Bool × Bool × Bool)) × (Fin n → (Bool × Bool × Bool)) →
      Bool × Bool × Bool :=
    fun q ↦ (blockZ q.1 i, blockZ q.2 i, g (blockZ q.1) (blockZ q.2) i)
  let QZ := c.map (fun q ↦ (blockZ q.1 i, blockZ q.2 i))
  let QK := c.map K
  let QXK := c.map (fun q ↦ (blockX q.1 i, K q))
  let QYK := c.map (fun q ↦ (blockY q.1 i, K q))
  let d := coordZDist μ S i
  let p := (μ.map sourceZ false).toReal
  have hpair := coordZDist_bool_eq_two_mul_offdiag μ S i
  have h01_val : (QZ (false, true)).toReal = d / 2 := by
    have := hpair.1
    change d = 2 * (QZ (false, true)).toReal at this
    linarith
  have h10_val : (QZ (true, false)).toReal = d / 2 := by
    have h1 := hpair.2
    change (QZ (false, true)).toReal = (QZ (true, false)).toReal at h1
    linarith
  have hZ1_marg : ∀ z : Bool, (c.map (fun q ↦ blockZ q.1 i) z).toReal =
      (μ.map sourceZ z).toReal := fun z ↦ by
    have hmap : c.map (fun q ↦ blockZ q.1 i) = μ.map sourceZ := by
      have hcomp : c.map (fun q ↦ blockZ q.1 i) =
          (c.map (fun q ↦ q.1 i)).map sourceZ := by
        rw [PMF.map_comp]; rfl
      rw [hcomp, coupledBlockPMF_coord_fst_marginal]
    rw [hmap]
  have hZ_diag : (QZ (false, false)).toReal = p - d / 2 ∧
      (QZ (true, true)).toReal = 1 - p - d / 2 := by
    have hcomp : c.map (fun q ↦ blockZ q.1 i) = QZ.map Prod.fst := by
      dsimp only [QZ]; rw [PMF.map_comp]; rfl
    have hf : c.map (fun q ↦ blockZ q.1 i) false = QZ (false, false) + QZ (false, true) := by
      rw [hcomp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool]
      simp [add_comm]
    have ht : c.map (fun q ↦ blockZ q.1 i) true = QZ (true, false) + QZ (true, true) := by
      rw [hcomp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool]
      simp [add_comm]
    have hf_r := congrArg ENNReal.toReal hf
    have ht_r := congrArg ENNReal.toReal ht
    rw [ENNReal.toReal_add (QZ.apply_ne_top _) (QZ.apply_ne_top _), hZ1_marg false] at hf_r
    rw [ENNReal.toReal_add (QZ.apply_ne_top _) (QZ.apply_ne_top _), hZ1_marg true,
      map_sourceZ_true_eq] at ht_r
    exact ⟨by linarith [h01_val], by linarith [h10_val]⟩
  have hQK_sum : ∀ z₁ z₂ : Bool, (QK (z₁, z₂, false)).toReal + (QK (z₁, z₂, true)).toReal =
      (QZ (z₁, z₂)).toReal := fun z₁ z₂ ↦ by
    have hcomp : QZ = QK.map (fun t ↦ (t.1, t.2.1)) := by
      dsimp only [QZ, QK, K]; rw [PMF.map_comp]; rfl
    have hm : QZ (z₁, z₂) = QK (z₁, z₂, false) + QK (z₁, z₂, true) := by
      rw [hcomp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
      cases z₁ <;> cases z₂ <;> simp [add_comm]
    have hmr := congrArg ENNReal.toReal hm
    rw [ENNReal.toReal_add (QK.apply_ne_top _) (QK.apply_ne_top _)] at hmr
    exact hmr.symm
  have hQK_symm : ∀ z₁ z₂ b : Bool, (QK (z₁, z₂, b)).toReal = (QK (z₂, z₁, b)).toReal :=
    fun z₁ z₂ b ↦ congrArg ENNReal.toReal (coupledBlockPMF_coord_symm μ S i b z₁ z₂ g hg)
  let w : ℝ := (QK (false, true, false)).toReal
  have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
  have hwd : w ≤ d / 2 := by
    have h1 := hQK_sum false true
    have h2 : 0 ≤ (QK (false, true, true)).toReal := ENNReal.toReal_nonneg
    linarith [h01_val]
  have hQK_01t : (QK (false, true, true)).toReal = d / 2 - w := by
    linarith [hQK_sum false true, h01_val]
  have hQK_10f : (QK (true, false, false)).toReal = w := by
    rw [hQK_symm true false false]
  have hQK_10t : (QK (true, false, true)).toReal = d / 2 - w := by
    rw [hQK_symm true false true, hQK_01t]
  have hQ_le : ∀ (U : _ → Bool) (z₁ z₂ b : Bool),
      ((c.map (fun q ↦ (U q, K q)) (false, (z₁, z₂, b))).toReal) ≤
        (QK (z₁, z₂, b)).toReal := fun U z₁ z₂ b ↦ by
    have hle : c.map (fun q ↦ (U q, K q)) (false, (z₁, z₂, b)) ≤ QK (z₁, z₂, b) := by
      rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact False.elim (h2 (congrArg Prod.snd h1))
      · exact zero_le
      · exact zero_le
    exact ENNReal.toReal_mono (QK.apply_ne_top _) hle
  have hQ_sum : ∀ (U : _ → Bool) (z₁ z₂ : Bool),
      (c.map (fun q ↦ (U q, K q)) (false, (z₁, z₂, false))).toReal +
        (c.map (fun q ↦ (U q, K q)) (false, (z₁, z₂, true))).toReal =
      (c.map (fun q ↦ (U q, blockZ q.1 i, blockZ q.2 i)) (false, (z₁, z₂))).toReal := by
    intro U z₁ z₂
    let QUZ := c.map (fun q ↦ (U q, blockZ q.1 i, blockZ q.2 i))
    let QUK := c.map (fun q ↦ (U q, K q))
    have hcomp : QUZ = QUK.map (fun t ↦ (t.1, (t.2.1, t.2.2.1))) := by
      dsimp only [QUZ, QUK, K]; rw [PMF.map_comp]; rfl
    have hm : QUZ (false, (z₁, z₂)) = QUK (false, (z₁, z₂, false)) +
        QUK (false, (z₁, z₂, true)) := by
      rw [hcomp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
      cases z₁ <;> cases z₂ <;> simp [add_comm]
    have hmr := congrArg ENNReal.toReal hm
    rw [ENNReal.toReal_add (QUK.apply_ne_top _) (QUK.apply_ne_top _)] at hmr
    exact hmr.symm
  have hQ_margin_X : ∀ z : Bool,
      (c.map (fun q ↦ (blockX q.1 i, blockZ q.1 i, blockZ q.2 i)) (false, (z, false))).toReal +
        (c.map (fun q ↦ (blockX q.1 i, blockZ q.1 i, blockZ q.2 i)) (false, (z, true))).toReal =
      (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, z)).toReal := fun z ↦ by
    let QXZZ := c.map (fun q ↦ (blockX q.1 i, blockZ q.1 i, blockZ q.2 i))
    let QXZ := c.map (fun q ↦ (blockX q.1 i, blockZ q.1 i))
    have hcomp1 : QXZ = QXZZ.map (fun t ↦ (t.1, t.2.1)) := by
      dsimp only [QXZ, QXZZ]; rw [PMF.map_comp]; rfl
    have hcomp2 : QXZ = μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) := by
      have h1 : QXZ = (c.map (fun q ↦ q.1 i)).map (fun ω ↦ (sourceX ω, sourceZ ω)) := by
        dsimp only [QXZ]; rw [PMF.map_comp]; rfl
      rw [h1, coupledBlockPMF_coord_fst_marginal]
    have hm : QXZ (false, z) = QXZZ (false, (z, false)) + QXZZ (false, (z, true)) := by
      rw [hcomp1, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
      cases z <;> simp [add_comm]
    have hmr := congrArg ENNReal.toReal hm
    rw [ENNReal.toReal_add (QXZZ.apply_ne_top _) (QXZZ.apply_ne_top _), hcomp2] at hmr
    exact hmr.symm
  have hQ_margin_Y : ∀ z : Bool,
      (c.map (fun q ↦ (blockY q.1 i, blockZ q.1 i, blockZ q.2 i)) (false, (z, false))).toReal +
        (c.map (fun q ↦ (blockY q.1 i, blockZ q.1 i, blockZ q.2 i)) (false, (z, true))).toReal =
      (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, z)).toReal := fun z ↦ by
    let QYZZ := c.map (fun q ↦ (blockY q.1 i, blockZ q.1 i, blockZ q.2 i))
    let QYZ := c.map (fun q ↦ (blockY q.1 i, blockZ q.1 i))
    have hcomp1 : QYZ = QYZZ.map (fun t ↦ (t.1, t.2.1)) := by
      dsimp only [QYZ, QYZZ]; rw [PMF.map_comp]; rfl
    have hcomp2 : QYZ = μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) := by
      have h1 : QYZ = (c.map (fun q ↦ q.1 i)).map (fun ω ↦ (sourceY ω, sourceZ ω)) := by
        dsimp only [QYZ]; rw [PMF.map_comp]; rfl
      rw [h1, coupledBlockPMF_coord_fst_marginal]
    have hm : QYZ (false, z) = QYZZ (false, (z, false)) + QYZZ (false, (z, true)) := by
      rw [hcomp1, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
      cases z <;> simp [add_comm]
    have hmr := congrArg ENNReal.toReal hm
    rw [ENNReal.toReal_add (QYZZ.apply_ne_top _) (QYZZ.apply_ne_top _), hcomp2] at hmr
    exact hmr.symm
  have hQX_10 : (QXK (false, (true, false, false))).toReal =
      (QXK (false, (false, true, false))).toReal ∧
      (QXK (false, (true, false, true))).toReal =
        (QK (false, true, true)).toReal - (QXK (false, (false, true, true))).toReal := by
    have hf := congrArg ENNReal.toReal
      (coupledBlockPMF_coord_symm_X μ S i false true false false g hg)
    have ht := congrArg ENNReal.toReal
      (coupledBlockPMF_coord_symm_X μ S i true false true false g hg)
    change (QXK (false, (false, true, false))).toReal =
      (QXK (false, (true, false, false))).toReal at hf
    change (QXK (false, (true, false, true))).toReal =
      (QXK (true, (false, true, true))).toReal at ht
    have hsum_t : (QXK (false, (false, true, true))).toReal +
        (QXK (true, (false, true, true))).toReal =
        (QK (false, true, true)).toReal := by
      have hcomp : QK = QXK.map Prod.snd := by
        dsimp only [QK, QXK]; rw [PMF.map_comp]; rfl
      have hm : QK (false, true, true) = QXK (false, (false, true, true)) +
          QXK (true, (false, true, true)) := by
        rw [hcomp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool]
        rw [Finset.sum_eq_single (false, true, true), Finset.sum_eq_single (false, true, true)]
        · simp [add_comm]
        · intro k _ hk; simp [hk.symm]
        · intro hk; exact False.elim (hk (Finset.mem_univ _))
        · intro k _ hk; simp [hk.symm]
        · intro hk; exact False.elim (hk (Finset.mem_univ _))
      have hmr := congrArg ENNReal.toReal hm
      rw [ENNReal.toReal_add (QXK.apply_ne_top _) (QXK.apply_ne_top _)] at hmr
      linarith
    exact ⟨hf.symm, by linarith⟩
  have hQY_10 : (QYK (false, (true, false, false))).toReal =
      (QYK (false, (false, true, false))).toReal ∧
      (QYK (false, (true, false, true))).toReal =
        (QK (false, true, true)).toReal - (QYK (false, (false, true, true))).toReal := by
    have hf := congrArg ENNReal.toReal
      (coupledBlockPMF_coord_symm_Y μ S i false true false false g hg)
    have ht := congrArg ENNReal.toReal
      (coupledBlockPMF_coord_symm_Y μ S i true false true false g hg)
    change (QYK (false, (false, true, false))).toReal =
      (QYK (false, (true, false, false))).toReal at hf
    change (QYK (false, (true, false, true))).toReal =
      (QYK (true, (false, true, true))).toReal at ht
    have hsum_t : (QYK (false, (false, true, true))).toReal +
        (QYK (true, (false, true, true))).toReal =
        (QK (false, true, true)).toReal := by
      have hcomp : QK = QYK.map Prod.snd := by
        dsimp only [QK, QYK]; rw [PMF.map_comp]; rfl
      have hm : QK (false, true, true) = QYK (false, (false, true, true)) +
          QYK (true, (false, true, true)) := by
        rw [hcomp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool]
        rw [Finset.sum_eq_single (false, true, true), Finset.sum_eq_single (false, true, true)]
        · simp [add_comm]
        · intro k _ hk; simp [hk.symm]
        · intro hk; exact False.elim (hk (Finset.mem_univ _))
        · intro k _ hk; simp [hk.symm]
        · intro hk; exact False.elim (hk (Finset.mem_univ _))
      have hmr := congrArg ENNReal.toReal hm
      rw [ENNReal.toReal_add (QYK.apply_ne_top _) (QYK.apply_ne_top _)] at hmr
      linarith
    exact ⟨hf.symm, by linarith⟩
  let u₁ : ℝ := (c.map (fun q ↦ (blockX q.1 i, blockZ q.1 i, blockZ q.2 i))
    (false, (false, false))).toReal
  let u₂ : ℝ := (QXK (false, (false, true, false))).toReal
  let u₃ : ℝ := (QXK (false, (false, true, true))).toReal
  let u₄ : ℝ := (c.map (fun q ↦ (blockX q.1 i, blockZ q.1 i, blockZ q.2 i))
    (false, (true, true))).toReal
  let v₁ : ℝ := (c.map (fun q ↦ (blockY q.1 i, blockZ q.1 i, blockZ q.2 i))
    (false, (false, false))).toReal
  let v₂ : ℝ := (QYK (false, (false, true, false))).toReal
  let v₃ : ℝ := (QYK (false, (false, true, true))).toReal
  let v₄ : ℝ := (c.map (fun q ↦ (blockY q.1 i, blockZ q.1 i, blockZ q.2 i))
    (false, (true, true))).toReal
  have hQX00 := hQ_sum (fun q ↦ blockX q.1 i) false false
  have hQX11 := hQ_sum (fun q ↦ blockX q.1 i) true true
  have hQX01 := hQ_sum (fun q ↦ blockX q.1 i) false true
  have hQX10 := hQ_sum (fun q ↦ blockX q.1 i) true false
  have hQY00 := hQ_sum (fun q ↦ blockY q.1 i) false false
  have hQY11 := hQ_sum (fun q ↦ blockY q.1 i) true true
  have hQY01 := hQ_sum (fun q ↦ blockY q.1 i) false true
  have hQY10 := hQ_sum (fun q ↦ blockY q.1 i) true false
  have hu₁_le : u₁ ≤ p - d / 2 := by
    have h1 := hQ_le (fun q ↦ blockX q.1 i) false false false
    have h2 := hQ_le (fun q ↦ blockX q.1 i) false false true
    linarith [hQK_sum false false, hZ_diag.1]
  have hu₄_le : u₄ ≤ (1 - p) - d / 2 := by
    have h1 := hQ_le (fun q ↦ blockX q.1 i) true true false
    have h2 := hQ_le (fun q ↦ blockX q.1 i) true true true
    linarith [hQK_sum true true, hZ_diag.2]
  have hv₁_le : v₁ ≤ p - d / 2 := by
    have h1 := hQ_le (fun q ↦ blockY q.1 i) false false false
    have h2 := hQ_le (fun q ↦ blockY q.1 i) false false true
    linarith [hQK_sum false false, hZ_diag.1]
  have hv₄_le : v₄ ≤ (1 - p) - d / 2 := by
    have h1 := hQ_le (fun q ↦ blockY q.1 i) true true false
    have h2 := hQ_le (fun q ↦ blockY q.1 i) true true true
    linarith [hQK_sum true true, hZ_diag.2]
  have hu₂_le : u₂ ≤ w := hQ_le (fun q ↦ blockX q.1 i) false true false
  have hu₃_le : u₃ ≤ d / 2 - w := by
    have := hQ_le (fun q ↦ blockX q.1 i) false true true
    linarith [hQK_01t]
  have hv₂_le : v₂ ≤ w := hQ_le (fun q ↦ blockY q.1 i) false true false
  have hv₃_le : v₃ ≤ d / 2 - w := by
    have := hQ_le (fun q ↦ blockY q.1 i) false true true
    linarith [hQK_01t]
  let Pi : GeneralFeasibleParams μ d :=
    { w := w
      u₁ := u₁
      u₂ := u₂
      u₃ := u₃
      u₄ := u₄
      v₁ := v₁
      v₂ := v₂
      v₃ := v₃
      v₄ := v₄
      hw0 := hw0
      hwd := hwd
      hu₁0 := ENNReal.toReal_nonneg
      hu₂0 := ENNReal.toReal_nonneg
      hu₃0 := ENNReal.toReal_nonneg
      hu₄0 := ENNReal.toReal_nonneg
      hv₁0 := ENNReal.toReal_nonneg
      hv₂0 := ENNReal.toReal_nonneg
      hv₃0 := ENNReal.toReal_nonneg
      hv₄0 := ENNReal.toReal_nonneg
      hu₁_le := hu₁_le
      hu₂_le := hu₂_le
      hu₃_le := hu₃_le
      hu₄_le := hu₄_le
      hv₁_le := hv₁_le
      hv₂_le := hv₂_le
      hv₃_le := hv₃_le
      hv₄_le := hv₄_le
      hu_sum0 := by linarith [hQ_margin_X false]
      hu_sum1 := by linarith [hQ_margin_X true, hQX_10.1, hQX_10.2, hQK_01t]
      hv_sum0 := by linarith [hQ_margin_Y false]
      hv_sum1 := by linarith [hQ_margin_Y true, hQY_10.1, hQY_10.2, hQK_01t] }
  refine ⟨Pi, ?_⟩
  have hX_ent : condEntropyRVBits c (fun q ↦ blockX q.1 i) K ≤
      perspectiveBinEntropy (p - d / 2) u₁ + perspectiveBinEntropy (1 - p - d / 2) u₄ +
        2 * perspectiveBinEntropy w u₂ + 2 * perspectiveBinEntropy (d / 2 - w) u₃ := by
    rw [condEntropyRVBits_bool_eq_sum_perspectiveBinEntropy, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have h00 : perspectiveBinEntropy ((QK (false, false, false)).toReal)
          ((QXK (false, (false, false, false))).toReal) +
        perspectiveBinEntropy ((QK (false, false, true)).toReal)
          ((QXK (false, (false, false, true))).toReal) ≤
        perspectiveBinEntropy (p - d / 2) u₁ := by
      have h := perspectiveBinEntropy_add_le
        (ENNReal.toReal_nonneg : 0 ≤ (QXK (false, (false, false, false))).toReal)
        (hQ_le (fun q ↦ blockX q.1 i) false false false)
        (ENNReal.toReal_nonneg : 0 ≤ (QXK (false, (false, false, true))).toReal)
        (hQ_le (fun q ↦ blockX q.1 i) false false true)
      have ha : (QK (false, false, false)).toReal + (QK (false, false, true)).toReal =
          p - d / 2 := by
        linarith [hQK_sum false false, hZ_diag.1]
      have hb : (QXK (false, (false, false, false))).toReal +
          (QXK (false, (false, false, true))).toReal = u₁ := hQX00
      rwa [ha, hb] at h
    have h11 : perspectiveBinEntropy ((QK (true, true, false)).toReal)
          ((QXK (false, (true, true, false))).toReal) +
        perspectiveBinEntropy ((QK (true, true, true)).toReal)
          ((QXK (false, (true, true, true))).toReal) ≤
        perspectiveBinEntropy (1 - p - d / 2) u₄ := by
      have h := perspectiveBinEntropy_add_le
        (ENNReal.toReal_nonneg : 0 ≤ (QXK (false, (true, true, false))).toReal)
        (hQ_le (fun q ↦ blockX q.1 i) true true false)
        (ENNReal.toReal_nonneg : 0 ≤ (QXK (false, (true, true, true))).toReal)
        (hQ_le (fun q ↦ blockX q.1 i) true true true)
      have ha : (QK (true, true, false)).toReal + (QK (true, true, true)).toReal =
          1 - p - d / 2 := by
        linarith [hQK_sum true true, hZ_diag.2]
      have hb : (QXK (false, (true, true, false))).toReal +
          (QXK (false, (true, true, true))).toReal = u₄ := hQX11
      rwa [ha, hb] at h
    have h10f : perspectiveBinEntropy ((QK (true, false, false)).toReal)
          ((QXK (false, (true, false, false))).toReal) = perspectiveBinEntropy w u₂ := by
      rw [hQK_10f, hQX_10.1]
    have h10t : perspectiveBinEntropy ((QK (true, false, true)).toReal)
          ((QXK (false, (true, false, true))).toReal) = perspectiveBinEntropy (d / 2 - w) u₃ := by
      rw [hQK_10t, hQX_10.2, hQK_01t, perspectiveBinEntropy_sub_self]
    have h01t : perspectiveBinEntropy ((QK (false, true, true)).toReal) u₃ =
        perspectiveBinEntropy (d / 2 - w) u₃ := by
      rw [hQK_01t]
    rw [h10f, h10t, h01t]
    linarith [h00, h11]
  have hY_ent : condEntropyRVBits c (fun q ↦ blockY q.1 i) K ≤
      perspectiveBinEntropy (p - d / 2) v₁ + perspectiveBinEntropy (1 - p - d / 2) v₄ +
        2 * perspectiveBinEntropy w v₂ + 2 * perspectiveBinEntropy (d / 2 - w) v₃ := by
    rw [condEntropyRVBits_bool_eq_sum_perspectiveBinEntropy, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have h00 : perspectiveBinEntropy ((QK (false, false, false)).toReal)
          ((QYK (false, (false, false, false))).toReal) +
        perspectiveBinEntropy ((QK (false, false, true)).toReal)
          ((QYK (false, (false, false, true))).toReal) ≤
        perspectiveBinEntropy (p - d / 2) v₁ := by
      have h := perspectiveBinEntropy_add_le
        (ENNReal.toReal_nonneg : 0 ≤ (QYK (false, (false, false, false))).toReal)
        (hQ_le (fun q ↦ blockY q.1 i) false false false)
        (ENNReal.toReal_nonneg : 0 ≤ (QYK (false, (false, false, true))).toReal)
        (hQ_le (fun q ↦ blockY q.1 i) false false true)
      have ha : (QK (false, false, false)).toReal + (QK (false, false, true)).toReal =
          p - d / 2 := by
        linarith [hQK_sum false false, hZ_diag.1]
      have hb : (QYK (false, (false, false, false))).toReal +
          (QYK (false, (false, false, true))).toReal = v₁ := hQY00
      rwa [ha, hb] at h
    have h11 : perspectiveBinEntropy ((QK (true, true, false)).toReal)
          ((QYK (false, (true, true, false))).toReal) +
        perspectiveBinEntropy ((QK (true, true, true)).toReal)
          ((QYK (false, (true, true, true))).toReal) ≤
        perspectiveBinEntropy (1 - p - d / 2) v₄ := by
      have h := perspectiveBinEntropy_add_le
        (ENNReal.toReal_nonneg : 0 ≤ (QYK (false, (true, true, false))).toReal)
        (hQ_le (fun q ↦ blockY q.1 i) true true false)
        (ENNReal.toReal_nonneg : 0 ≤ (QYK (false, (true, true, true))).toReal)
        (hQ_le (fun q ↦ blockY q.1 i) true true true)
      have ha : (QK (true, true, false)).toReal + (QK (true, true, true)).toReal =
          1 - p - d / 2 := by
        linarith [hQK_sum true true, hZ_diag.2]
      have hb : (QYK (false, (true, true, false))).toReal +
          (QYK (false, (true, true, true))).toReal = v₄ := hQY11
      rwa [ha, hb] at h
    have h10f : perspectiveBinEntropy ((QK (true, false, false)).toReal)
          ((QYK (false, (true, false, false))).toReal) = perspectiveBinEntropy w v₂ := by
      rw [hQK_10f, hQY_10.1]
    have h10t : perspectiveBinEntropy ((QK (true, false, true)).toReal)
          ((QYK (false, (true, false, true))).toReal) = perspectiveBinEntropy (d / 2 - w) v₃ := by
      rw [hQK_10t, hQY_10.2, hQK_01t, perspectiveBinEntropy_sub_self]
    have h01t : perspectiveBinEntropy ((QK (false, true, true)).toReal) v₃ =
        perspectiveBinEntropy (d / 2 - w) v₃ := by
      rw [hQK_01t]
    rw [h10f, h10t, h01t]
    linarith [h00, h11]
  rw [generalInnerObj_def]
  change condEntropyRVBits c (fun q ↦ blockX q.1 i) K +
      condEntropyRVBits c (fun q ↦ blockY q.1 i) K ≤ _
  linarith

private lemma sum_generalInnerObj_le {μ : PMF (Bool × Bool × Bool)} {n : ℕ}
    (hn : 0 < n) (d : Fin n → ℝ) (P : ∀ i : Fin n, GeneralFeasibleParams μ (d i)) :
    ∃ Pbar : GeneralFeasibleParams μ ((∑ i : Fin n, d i) / (n : ℝ)),
      ∑ i : Fin n, generalInnerObj μ (d i) (P i) ≤
        (n : ℝ) * generalInnerObj μ ((∑ i : Fin n, d i) / (n : ℝ)) Pbar := by
  let dbar : ℝ := (∑ i : Fin n, d i) / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let p := (μ.map sourceZ false).toReal
  let wbar : ℝ := (∑ i : Fin n, (P i).w) / (n : ℝ)
  let u1bar : ℝ := (∑ i : Fin n, (P i).u₁) / (n : ℝ)
  let u2bar : ℝ := (∑ i : Fin n, (P i).u₂) / (n : ℝ)
  let u3bar : ℝ := (∑ i : Fin n, (P i).u₃) / (n : ℝ)
  let u4bar : ℝ := (∑ i : Fin n, (P i).u₄) / (n : ℝ)
  let v1bar : ℝ := (∑ i : Fin n, (P i).v₁) / (n : ℝ)
  let v2bar : ℝ := (∑ i : Fin n, (P i).v₂) / (n : ℝ)
  let v3bar : ℝ := (∑ i : Fin n, (P i).v₃) / (n : ℝ)
  let v4bar : ℝ := (∑ i : Fin n, (P i).v₄) / (n : ℝ)
  let Pbar : GeneralFeasibleParams μ dbar :=
    { w := wbar
      u₁ := u1bar
      u₂ := u2bar
      u₃ := u3bar
      u₄ := u4bar
      v₁ := v1bar
      v₂ := v2bar
      v₃ := v3bar
      v₄ := v4bar
      hw0 := div_nonneg (Finset.sum_nonneg fun i _ ↦ (P i).hw0) hn_pos.le
      hwd := by
        rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
        have hs : ∑ i : Fin n, (P i).w ≤ ∑ i : Fin n, d i / 2 :=
          Finset.sum_le_sum fun i _ ↦ (P i).hwd
        rw [← Finset.sum_div] at hs
        have hdiv : dbar * (n : ℝ) = ∑ i : Fin n, d i := div_mul_cancel₀ _ hn_ne
        linarith
      hu₁0 := div_nonneg (Finset.sum_nonneg fun i _ ↦ (P i).hu₁0) hn_pos.le
      hu₂0 := div_nonneg (Finset.sum_nonneg fun i _ ↦ (P i).hu₂0) hn_pos.le
      hu₃0 := div_nonneg (Finset.sum_nonneg fun i _ ↦ (P i).hu₃0) hn_pos.le
      hu₄0 := div_nonneg (Finset.sum_nonneg fun i _ ↦ (P i).hu₄0) hn_pos.le
      hv₁0 := div_nonneg (Finset.sum_nonneg fun i _ ↦ (P i).hv₁0) hn_pos.le
      hv₂0 := div_nonneg (Finset.sum_nonneg fun i _ ↦ (P i).hv₂0) hn_pos.le
      hv₃0 := div_nonneg (Finset.sum_nonneg fun i _ ↦ (P i).hv₃0) hn_pos.le
      hv₄0 := div_nonneg (Finset.sum_nonneg fun i _ ↦ (P i).hv₄0) hn_pos.le
      hu₁_le := by
        rw [div_le_iff₀ hn_pos]
        have hs : ∑ i : Fin n, (P i).u₁ ≤ ∑ i : Fin n, (p - d i / 2) :=
          Finset.sum_le_sum fun i _ ↦ (P i).hu₁_le
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.sum_div] at hs
        change ∑ i : Fin n, (P i).u₁ ≤ (p - dbar / 2) * n
        have : (p - dbar / 2) * n = n * p - (∑ i : Fin n, d i) / 2 := by
          dsimp only [dbar]; field_simp [hn_ne]
        linarith
      hu₂_le := div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ (P i).hu₂_le) hn_pos.le
      hu₃_le := by
        rw [div_le_iff₀ hn_pos]
        have hs : ∑ i : Fin n, (P i).u₃ ≤ ∑ i : Fin n, (d i / 2 - (P i).w) :=
          Finset.sum_le_sum fun i _ ↦ (P i).hu₃_le
        rw [Finset.sum_sub_distrib, ← Finset.sum_div] at hs
        have : (dbar / 2 - wbar) * n = (∑ i : Fin n, d i) / 2 - ∑ i : Fin n, (P i).w := by
          dsimp only [dbar, wbar]; field_simp [hn_ne]
        linarith
      hu₄_le := by
        rw [div_le_iff₀ hn_pos]
        have hs : ∑ i : Fin n, (P i).u₄ ≤ ∑ i : Fin n, (1 - p - d i / 2) :=
          Finset.sum_le_sum fun i _ ↦ (P i).hu₄_le
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.sum_div] at hs
        change ∑ i : Fin n, (P i).u₄ ≤ (1 - p - dbar / 2) * n
        have : (1 - p - dbar / 2) * n = n * (1 - p) - (∑ i : Fin n, d i) / 2 := by
          dsimp only [dbar]; field_simp [hn_ne]
        linarith
      hv₁_le := by
        rw [div_le_iff₀ hn_pos]
        have hs : ∑ i : Fin n, (P i).v₁ ≤ ∑ i : Fin n, (p - d i / 2) :=
          Finset.sum_le_sum fun i _ ↦ (P i).hv₁_le
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.sum_div] at hs
        change ∑ i : Fin n, (P i).v₁ ≤ (p - dbar / 2) * n
        have : (p - dbar / 2) * n = n * p - (∑ i : Fin n, d i) / 2 := by
          dsimp only [dbar]; field_simp [hn_ne]
        linarith
      hv₂_le := div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ (P i).hv₂_le) hn_pos.le
      hv₃_le := by
        rw [div_le_iff₀ hn_pos]
        have hs : ∑ i : Fin n, (P i).v₃ ≤ ∑ i : Fin n, (d i / 2 - (P i).w) :=
          Finset.sum_le_sum fun i _ ↦ (P i).hv₃_le
        rw [Finset.sum_sub_distrib, ← Finset.sum_div] at hs
        have : (dbar / 2 - wbar) * n = (∑ i : Fin n, d i) / 2 - ∑ i : Fin n, (P i).w := by
          dsimp only [dbar, wbar]; field_simp [hn_ne]
        linarith
      hv₄_le := by
        rw [div_le_iff₀ hn_pos]
        have hs : ∑ i : Fin n, (P i).v₄ ≤ ∑ i : Fin n, (1 - p - d i / 2) :=
          Finset.sum_le_sum fun i _ ↦ (P i).hv₄_le
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.sum_div] at hs
        change ∑ i : Fin n, (P i).v₄ ≤ (1 - p - dbar / 2) * n
        have : (1 - p - dbar / 2) * n = n * (1 - p) - (∑ i : Fin n, d i) / 2 := by
          dsimp only [dbar]; field_simp [hn_ne]
        linarith
      hu_sum0 := by
        have hs : ∑ i : Fin n, ((P i).u₁ + (P i).u₂ + (P i).u₃) =
            ∑ _ : Fin n, (μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, false)).toReal :=
          Finset.sum_congr rfl fun i _ ↦ (P i).hu_sum0
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hs
        dsimp only [u1bar, u2bar, u3bar]
        field_simp [hn_ne]
        linarith
      hu_sum1 := by
        have hs : ∑ i : Fin n, ((P i).u₂ - (P i).u₃ + (P i).u₄) =
            ∑ i : Fin n, ((μ.map (fun ω ↦ (sourceX ω, sourceZ ω)) (false, true)).toReal +
              (P i).w - d i / 2) :=
          Finset.sum_congr rfl fun i _ ↦ (P i).hu_sum1
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, ← Finset.sum_div] at hs
        dsimp only [u2bar, u3bar, u4bar, wbar, dbar]
        field_simp [hn_ne]
        linarith
      hv_sum0 := by
        have hs : ∑ i : Fin n, ((P i).v₁ + (P i).v₂ + (P i).v₃) =
            ∑ _ : Fin n, (μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, false)).toReal :=
          Finset.sum_congr rfl fun i _ ↦ (P i).hv_sum0
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hs
        dsimp only [v1bar, v2bar, v3bar]
        field_simp [hn_ne]
        linarith
      hv_sum1 := by
        have hs : ∑ i : Fin n, ((P i).v₂ - (P i).v₃ + (P i).v₄) =
            ∑ i : Fin n, ((μ.map (fun ω ↦ (sourceY ω, sourceZ ω)) (false, true)).toReal +
              (P i).w - d i / 2) :=
          Finset.sum_congr rfl fun i _ ↦ (P i).hv_sum1
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, ← Finset.sum_div] at hs
        dsimp only [v2bar, v3bar, v4bar, wbar, dbar]
        field_simp [hn_ne]
        linarith }
  refine ⟨Pbar, ?_⟩
  have hphi : ∀ (a b : Fin n → ℝ) (A B : ℝ),
      (∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ b i) →
      (∀ i ∈ (Finset.univ : Finset (Fin n)), b i ≤ a i) →
      ∑ i : Fin n, a i = (n : ℝ) * A →
      ∑ i : Fin n, b i = (n : ℝ) * B →
      ∑ i : Fin n, perspectiveBinEntropy (a i) (b i) ≤ (n : ℝ) * perspectiveBinEntropy A B := by
    intro a b A B hb0 hba hA hB
    have h := sum_perspectiveBinEntropy_le (Finset.univ : Finset (Fin n)) hb0 hba
    rwa [hA, hB, perspectiveBinEntropy_mul_left] at h
  have hs_d : ∑ i : Fin n, d i / 2 = (n : ℝ) * (dbar / 2) := by
    rw [← Finset.sum_div]; dsimp only [dbar]; field_simp [hn_ne]
  have hs_w : ∑ i : Fin n, (P i).w = (n : ℝ) * Pbar.w := by
    dsimp only [Pbar, wbar]; field_simp [hn_ne]
  have hs_dw : ∑ i : Fin n, (d i / 2 - (P i).w) = (n : ℝ) * (dbar / 2 - Pbar.w) := by
    rw [Finset.sum_sub_distrib, hs_d, hs_w]; ring
  have hs_p : ∑ i : Fin n, (p - d i / 2) = (n : ℝ) * (p - dbar / 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hs_d]; ring
  have hs_pbar : ∑ i : Fin n, (1 - p - d i / 2) = (n : ℝ) * (1 - p - dbar / 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hs_d]; ring
  have h1 := hphi (fun i ↦ p - d i / 2) (fun i ↦ (P i).u₁) (p - dbar / 2) Pbar.u₁
    (fun i _ ↦ (P i).hu₁0) (fun i _ ↦ (P i).hu₁_le) hs_p
    (by dsimp only [Pbar, u1bar]; field_simp [hn_ne])
  have h4 := hphi (fun i ↦ 1 - p - d i / 2) (fun i ↦ (P i).u₄) (1 - p - dbar / 2) Pbar.u₄
    (fun i _ ↦ (P i).hu₄0) (fun i _ ↦ (P i).hu₄_le) hs_pbar
    (by dsimp only [Pbar, u4bar]; field_simp [hn_ne])
  have h2 := hphi (fun i ↦ (P i).w) (fun i ↦ (P i).u₂) Pbar.w Pbar.u₂
    (fun i _ ↦ (P i).hu₂0) (fun i _ ↦ (P i).hu₂_le) hs_w
    (by dsimp only [Pbar, u2bar]; field_simp [hn_ne])
  have h3 := hphi (fun i ↦ d i / 2 - (P i).w) (fun i ↦ (P i).u₃) (dbar / 2 - Pbar.w) Pbar.u₃
    (fun i _ ↦ (P i).hu₃0) (fun i _ ↦ (P i).hu₃_le) hs_dw
    (by dsimp only [Pbar, u3bar]; field_simp [hn_ne])
  have h1v := hphi (fun i ↦ p - d i / 2) (fun i ↦ (P i).v₁) (p - dbar / 2) Pbar.v₁
    (fun i _ ↦ (P i).hv₁0) (fun i _ ↦ (P i).hv₁_le) hs_p
    (by dsimp only [Pbar, v1bar]; field_simp [hn_ne])
  have h4v := hphi (fun i ↦ 1 - p - d i / 2) (fun i ↦ (P i).v₄) (1 - p - dbar / 2) Pbar.v₄
    (fun i _ ↦ (P i).hv₄0) (fun i _ ↦ (P i).hv₄_le) hs_pbar
    (by dsimp only [Pbar, v4bar]; field_simp [hn_ne])
  have h2v := hphi (fun i ↦ (P i).w) (fun i ↦ (P i).v₂) Pbar.w Pbar.v₂
    (fun i _ ↦ (P i).hv₂0) (fun i _ ↦ (P i).hv₂_le) hs_w
    (by dsimp only [Pbar, v2bar]; field_simp [hn_ne])
  have h3v := hphi (fun i ↦ d i / 2 - (P i).w) (fun i ↦ (P i).v₃) (dbar / 2 - Pbar.w) Pbar.v₃
    (fun i _ ↦ (P i).hv₃0) (fun i _ ↦ (P i).hv₃_le) hs_dw
    (by dsimp only [Pbar, v3bar]; field_simp [hn_ne])
  simp_rw [generalInnerObj_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

private lemma condEntropy_blockX_add_blockY_general {μ : PMF (Bool × Bool × Bool)}
    (hμ : IsMarkovChainSource μ) {n : ℕ} (S : XorCodingScheme Bool n)
    (hS : IsZeroErrorXorScheme μ S) :
    condEntropyRVBits (coupledBlockPMF μ S) (fun q ↦ blockX q.1)
        (fun q ↦ (blockZ q.1, blockZ q.2)) +
      condEntropyRVBits (coupledBlockPMF μ S) (fun q ↦ blockY q.1)
        (fun q ↦ (blockZ q.1, blockZ q.2)) ≤
      (n : ℝ) * generalMaxTerm μ (avgZDist μ S) := by
  let c := coupledBlockPMF μ S
  obtain ⟨g, hg⟩ := exists_sameFZeroError_fn hμ S hS
  by_cases hn : n = 0
  · subst hn
    have hX0 : condEntropyRVBits c (fun q ↦ blockX q.1) (fun q ↦ (blockZ q.1, blockZ q.2)) = 0 :=
      (condEntropyRVBits_eq_zero_iff c _ _).2 fun _ _ _ _ _ ↦ Subsingleton.elim _ _
    have hY0 : condEntropyRVBits c (fun q ↦ blockY q.1) (fun q ↦ (blockZ q.1, blockZ q.2)) = 0 :=
      (condEntropyRVBits_eq_zero_iff c _ _).2 fun _ _ _ _ _ ↦ Subsingleton.elim _ _
    change condEntropyRVBits c (fun q ↦ blockX q.1) (fun q ↦ (blockZ q.1, blockZ q.2)) +
        condEntropyRVBits c (fun q ↦ blockY q.1) (fun q ↦ (blockZ q.1, blockZ q.2)) ≤ _
    rw [hX0, hY0]
    simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hpiX := condEntropyRVBits_pi_le_sum c (fun q ↦ blockX q.1)
      (fun q ↦ (blockZ q.1, blockZ q.2))
    have hpiY := condEntropyRVBits_pi_le_sum c (fun q ↦ blockY q.1)
      (fun q ↦ (blockZ q.1, blockZ q.2))
    let K : Fin n →
        ((Fin n → (Bool × Bool × Bool)) × (Fin n → (Bool × Bool × Bool))) →
        Bool × Bool × Bool :=
      fun i q ↦ (blockZ q.1 i, blockZ q.2 i, g (blockZ q.1) (blockZ q.2) i)
    have hcompX : ∀ i : Fin n,
        condEntropyRVBits c (fun q ↦ blockX q.1 i) (fun q ↦ (blockZ q.1, blockZ q.2)) ≤
          condEntropyRVBits c (fun q ↦ blockX q.1 i) (K i) := fun i ↦
      condEntropyRVBits_le_comp_right c (fun q ↦ blockX q.1 i)
        (fun q ↦ (blockZ q.1, blockZ q.2)) (fun zz ↦ (zz.1 i, zz.2 i, g zz.1 zz.2 i))
    have hcompY : ∀ i : Fin n,
        condEntropyRVBits c (fun q ↦ blockY q.1 i) (fun q ↦ (blockZ q.1, blockZ q.2)) ≤
          condEntropyRVBits c (fun q ↦ blockY q.1 i) (K i) := fun i ↦
      condEntropyRVBits_le_comp_right c (fun q ↦ blockY q.1 i)
        (fun q ↦ (blockZ q.1, blockZ q.2)) (fun zz ↦ (zz.1 i, zz.2 i, g zz.1 zz.2 i))
    have hcoord := fun i : Fin n ↦ coord_generalParams S g hg i
    choose P hP using hcoord
    obtain ⟨Pbar, hPbar⟩ := sum_generalInnerObj_le hn_pos (fun i ↦ coordZDist μ S i) P
    have havg : (∑ i : Fin n, coordZDist μ S i) / (n : ℝ) = avgZDist μ S :=
      (avgZDist_eq_sum_coordZDist μ S).symm
    have hmax :=
      generalInnerObj_le_generalMaxTerm μ ((∑ i : Fin n, coordZDist μ S i) / (n : ℝ)) Pbar
    have hX_sum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ hcompX i)
    have hY_sum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ hcompY i)
    have hXY_sum : (∑ i : Fin n, condEntropyRVBits c (fun q ↦ blockX q.1 i) (K i)) +
        (∑ i : Fin n, condEntropyRVBits c (fun q ↦ blockY q.1 i) (K i)) ≤
        ∑ i : Fin n, generalInnerObj μ (coordZDist μ S i) (P i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ hP i
    have hmul : (n : ℝ) * generalInnerObj μ ((∑ i : Fin n, coordZDist μ S i) / (n : ℝ)) Pbar ≤
        (n : ℝ) * generalMaxTerm μ (avgZDist μ S) :=
      calc
        (n : ℝ) * generalInnerObj μ ((∑ i : Fin n, coordZDist μ S i) / (n : ℝ)) Pbar
          ≤ (n : ℝ) * generalMaxTerm μ ((∑ i : Fin n, coordZDist μ S i) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg n)
        _ = (n : ℝ) * generalMaxTerm μ (avgZDist μ S) := by rw [havg]
    linarith

/-- **Non-asymptotic Theorem 2 (``, lines 306–336)**:
for any binary Markov chain source $\mu$ ($X - Z - Y$) and any zero-error coding scheme `S` of
blocklength $n$,
$$n \bigl(H_2(X \mid Z) + H_2(Y \mid Z) + L^*(p)\bigr) \le
  \mathbb{E}[l(c_1(M_1)) + l(c_2(M_2))].$$ -/
theorem generalMainResult_lower_bound_block {μ : PMF (Bool × Bool × Bool)}
    (hμ : IsMarkovChainSource μ) {n : ℕ} (S : XorCodingScheme Bool n)
    (hS : IsZeroErrorXorScheme μ S) :
    (n : ℝ) * (condEntropyRVBits μ sourceX sourceZ + condEntropyRVBits μ sourceY sourceZ +
        generalLStar μ) ≤
      expectedSchemeLength μ S := by
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, zero_mul]
    rw [expectedSchemeLength_def]
    exact add_nonneg (expectedCodeLength_nonneg _ _) (expectedCodeLength_nonneg _ _)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hcit := common_it_bounds hμ S hS
  have heq1 := condEntropy_blockZ_given_msgPair_eq hμ S hS
  have heq2 := condEntropy_msgPair_given_blockZ_pair_le μ S
  have heq3 := condEntropy_blockX_add_blockY_general hμ S hS
  have heq4 := condEntropy_blockZ_snd_given_fst_le μ S
  have hd_le := avgZDist_le μ S
  have hne : Nonempty (GeneralFeasibleParams μ (avgZDist μ S)) := by
    obtain ⟨g, hg⟩ := exists_sameFZeroError_fn hμ S hS
    have hcoord := fun i : Fin n ↦ coord_generalParams S g hg i
    choose P _ using hcoord
    obtain ⟨Pbar, _⟩ := sum_generalInnerObj_le hn_pos (fun i ↦ coordZDist μ S i) P
    have havg : (∑ i : Fin n, coordZDist μ S i) / (n : ℝ) = avgZDist μ S :=
      (avgZDist_eq_sum_coordZDist μ S).symm
    exact ⟨havg ▸ Pbar⟩
  have hLStar := generalLStar_le μ (avgZDist_nonneg μ S) hd_le hne
  have hpersp1 : perspectiveBinEntropy ((μ.map sourceZ false).toReal) (avgZDist μ S / 2) =
      (μ.map sourceZ false).toReal *
        realBinaryEntropyBits (avgZDist μ S / (2 * (μ.map sourceZ false).toReal)) := by
    rw [perspectiveBinEntropy_def, div_div, mul_comm 2 _]
  have hpersp2 : perspectiveBinEntropy (1 - (μ.map sourceZ false).toReal) (avgZDist μ S / 2) =
      (1 - (μ.map sourceZ false).toReal) *
        realBinaryEntropyBits (avgZDist μ S / (2 * (1 - (μ.map sourceZ false).toReal))) := by
    rw [perspectiveBinEntropy_def, div_div, mul_comm 2 _]
  have hZ_bnd : condEntropyRVBits (blockSourcePMF μ n) blockZ S.rvPair ≤
      (n : ℝ) * (pmfEntropyBase 2 μ - generalL μ (avgZDist μ S)) -
        ((n : ℝ) * condEntropyRVBits μ sourceX sourceZ +
          (n : ℝ) * condEntropyRVBits μ sourceY sourceZ) := by
    rw [generalL_def, hpersp1, hpersp2]
    linarith
  have hL_diff : (n : ℝ) * (pmfEntropyBase 2 μ - generalL μ (avgZDist μ S)) ≤
      (n : ℝ) * (pmfEntropyBase 2 μ - generalLStar μ) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
  linarith

/-- **Theorem 2 (``, `\eqref{eq:generalBound}`, lines 306–336)**:
for any binary Markov chain source $\mu$ ($X - Z - Y$), every achievable zero-error sum-rate
$R_1 + R_2$ satisfies
$$R_1 + R_2 \ge H_2(X \mid Z) + H_2(Y \mid Z) + L^*(p).$$ -/
theorem generalMainResult_lower_bound {μ : PMF (Bool × Bool × Bool)}
    (hμ : IsMarkovChainSource μ) {Rsum : ℝ} (hR : IsAchievableXorSumRate μ Rsum) :
    condEntropyRVBits μ sourceX sourceZ + condEntropyRVBits μ sourceY sourceZ +
      generalLStar μ ≤ Rsum := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := (isAchievableXorSumRate_iff μ Rsum).1 hR ε hε
  let n := max N 1
  have hn_ge : n ≥ N := le_max_left _ _
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (le_max_right N 1 : 1 ≤ n)
  obtain ⟨S, hzero, hlen⟩ := hN n hn_ge
  have hblock := (generalMainResult_lower_bound_block hμ S hzero).trans hlen
  exact le_of_mul_le_mul_left hblock hn_pos

/-- Joint non-vacuity of Theorem 2 (``) on a non-degenerate
general Markov source (namely `extremeSourcePMF p` for $p \in (0, 1)$, and arbitrary
`mkMarkovSource`). -/
theorem generalMainResult_nonvacuous (pZ : PMF Bool) (pX pY : Bool → PMF Bool) :
    IsMarkovChainSource (mkMarkovSource pZ pX pY) ∧
      IsAchievableXorSumRate (mkMarkovSource pZ pX pY) 2 ∧
      condEntropyRVBits (mkMarkovSource pZ pX pY) sourceX sourceZ +
        condEntropyRVBits (mkMarkovSource pZ pX pY) sourceY sourceZ +
        generalLStar (mkMarkovSource pZ pX pY) ≤ 2 :=
  ⟨isMarkovChainSource_mkMarkovSource pZ pX pY,
    isAchievableXorSumRate_two (mkMarkovSource pZ pX pY),
    generalMainResult_lower_bound (isMarkovChainSource_mkMarkovSource pZ pX pY)
      (isAchievableXorSumRate_two (mkMarkovSource pZ pX pY))⟩

end GeneralProof


end Papers.arxiv_2102_00697

end
