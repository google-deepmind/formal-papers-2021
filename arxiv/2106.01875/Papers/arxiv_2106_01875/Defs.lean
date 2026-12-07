module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Michielan, Clara Stegehuis,
   "Cliques in geometric inhomogeneous random graph", arXiv:2106.01875,
   https://arxiv.org/abs/2106.01875, DOI: https://doi.org/10.1093/comnet/cnac002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01875.CliqueCounts

/-!
# Cliques in GIRGs: Localized Regions & Asymptotics (`arxiv-2106.01875`)

This module formalizes the localized attribute regions $M_\varepsilon^{(\alpha, \beta)}$, the
scaling exponent $f(\alpha, \beta)$ and its candidate maximizers $(\boldsymbol{\alpha}^*,
\boldsymbol{\beta}^*)$, the typical clique sets $W^{\mathrm{NG}}(\varepsilon)$ and
$W^{\mathrm{G}}(\varepsilon)$, and convergence in probability and probabilistic Landau notations
($o_{\mathbb{P}}$, $O_{\mathbb{P}}$, $\Omega_{\mathbb{P}}$, $\Theta_{\mathbb{P}}$) on varying sample
spaces for `arXiv:2106.01875v3` (*Cliques in geometric inhomogeneous random graphs*, R. Michielan,
C. Stegehuis).

## Main declarations

* **Localized regions and scaling exponent**: `girgScaleInterval`, `girgScaleInterval_def`,
  `measurableSet_girgScaleInterval`, `girgScaleInterval_half`, `girgLocalizedTupleSet`,
  `girgLocalizedTupleSet_def`, `mem_girgLocalizedTupleSet`, `measurableSet_girgLocalizedTupleSet`,
  `girgLocalizedEvent`, `girgLocalizedEvent_def`, `mem_girgLocalizedEvent`,
  `measurableSet_girgLocalizedEvent`, `girgLocalizedCliqueCount`, `girgLocalizedCliqueCount_def`,
  `girgLocalizedCliqueCount_le_girgCliqueCount`, `girgExponent`, `girgExponent_def`,
  `girgExponent_of_pos`, `girgOptAlphaScalar`, `girgOptAlphaScalar_def`, `girgOptBetaScalar`,
  `girgOptBetaScalar_def`, `girgOptAlpha`, `girgOptAlpha_def`, `girgOptBeta`, `girgOptBeta_def`,
  `girgExponent_opt_ng`, `girgExponent_opt_g`.
* **Typical non-geometric and geometric clique sets**: `girgWNGTupleSet`, `girgWNGTupleSet_def`,
  `mem_girgWNGTupleSet`, `measurableSet_girgWNGTupleSet`, `girgWNGEvent`, `girgWNGEvent_def`,
  `mem_girgWNGEvent`, `measurableSet_girgWNGEvent`, `girgWNGCliqueCount`, `girgWNGCliqueCount_def`,
  `girgWNGComplCliqueCount`, `girgWNGComplCliqueCount_def`, `girgCliqueCount_eq_add_girgWNG`,
  `girgWGTupleSet`, `girgWGTupleSet_def`, `mem_girgWGTupleSet`, `measurableSet_girgWGTupleSet`,
  `girgWGEvent`, `girgWGEvent_def`, `mem_girgWGEvent`, `measurableSet_girgWGEvent`,
  `girgWGCliqueCount`, `girgWGCliqueCount_def`, `girgWGComplCliqueCount`,
  `girgWGComplCliqueCount_def`, `girgCliqueCount_eq_add_girgWG`.
* **Convergence in probability and probabilistic asymptotics**: `TendstoInProbability`,
  `tendstoInProbability_def`, `tendstoInProbability_iff_le`, `TendstoInProbability.unique`,
  `TendstoInProbability.of_mean_and_variance`, `TendstoInProbability.of_decomp_nonneg`,
  `IsLittleOInProb`, `isLittleOInProb_def`, `IsBigOInProb`, `isBigOInProb_def`,
  `IsBigOmegaInProb`, `isBigOmegaInProb_def`, `IsThetaInProb`, `isThetaInProb_def`,
  `isBigOmegaInProb_of_prob_le_tendsto`, `TendstoInProbability.isThetaInProb_of_pos`.

## Source correspondence

`main.tex` (`arXiv:2106.01875v3`):
- Section 1 (`X_n \stackrel{p}{\to} X`, $o_{\mathbb{P}}$, $O_{\mathbb{P}}$, $\Omega_{\mathbb{P}}$,
  $\Theta_{\mathbb{P}}$): `TendstoInProbability`, `IsLittleOInProb`, `IsBigOInProb`,
  `IsBigOmegaInProb`, `IsThetaInProb`.
- ``, ``, ``: `girgScaleInterval`,
  `girgLocalizedTupleSet`, `girgLocalizedCliqueCount`, `girgExponent`, `girgOptAlpha`,
  `girgOptBeta`, `girgExponent_opt_ng`, `girgExponent_opt_g`.
- Section 2.2 ($W^{\mathrm{NG}}(\varepsilon)$, $W^{\mathrm{G}}(\varepsilon)$): `girgWNGTupleSet`,
  `girgWNGCliqueCount`, `girgWGTupleSet`, `girgWGCliqueCount`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_01875

open ProbabilityTheory MeasureTheory Measure Filter Set SimpleGraph
open scoped ENNReal NNReal Topology Sym2

/-! ### 1. Localized Sets, Exponent $f(\alpha, \beta)$, and Typical Clique Sets -/

/-- Scale interval $I_\varepsilon(n^\eta) = [\varepsilon (\mu n)^\eta, (\mu n)^\eta / \varepsilon]$.
-/
def girgScaleInterval (w₀ τ : ℝ) (n : ℕ) (ε η : ℝ) : Set ℝ :=
  Set.Icc (ε * (girgMean w₀ τ * (n : ℝ)) ^ η) ((girgMean w₀ τ * (n : ℝ)) ^ η / ε)

/-- Definitional unfolding of `girgScaleInterval`. -/
theorem girgScaleInterval_def (w₀ τ : ℝ) (n : ℕ) (ε η : ℝ) :
    girgScaleInterval w₀ τ n ε η =
      Set.Icc (ε * (girgMean w₀ τ * (n : ℝ)) ^ η) ((girgMean w₀ τ * (n : ℝ)) ^ η / ε) := by rfl

/-- `girgScaleInterval` is measurable. -/
theorem measurableSet_girgScaleInterval (w₀ τ : ℝ) (n : ℕ) (ε η : ℝ) :
    MeasurableSet (girgScaleInterval w₀ τ n ε η) := by
  rw [girgScaleInterval_def]; exact measurableSet_Icc

/-- At $\eta = 1/2$, `girgScaleInterval` equals
$[\varepsilon \sqrt{\mu n}, \sqrt{\mu n} / \varepsilon]$. -/
theorem girgScaleInterval_half (w₀ τ : ℝ) (n : ℕ) (ε : ℝ) :
    girgScaleInterval w₀ τ n ε (1 / 2) = Set.Icc (ε * Real.sqrt (girgMean w₀ τ * (n : ℝ)))
      (Real.sqrt (girgMean w₀ τ * (n : ℝ)) / ε) := by
  rw [girgScaleInterval_def, ← Real.sqrt_eq_rpow]

/-- Localized $k$-tuple attribute set $M_\varepsilon^{(\alpha, \beta)}$ inside `GirgAttrSpace d k`.
-/
def girgLocalizedTupleSet (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) (α : Fin k → ℝ)
    (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) : Set (GirgAttrSpace d k) :=
  {wx | (∀ i : Fin k, wx.1 i ∈ girgScaleInterval w₀ τ n ε (α i)) ∧
    (∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d),
      ‖wx.2 i.1 h - wx.2 ⟨0, Nat.zero_lt_of_lt i.1.2⟩ h‖ ∈ girgScaleInterval w₀ τ n ε (β i h))}

/-- Definitional unfolding of `girgLocalizedTupleSet`. -/
theorem girgLocalizedTupleSet_def (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) (α : Fin k → ℝ)
    (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) :
    girgLocalizedTupleSet d w₀ τ n k ε α β =
      {wx | (∀ i : Fin k, wx.1 i ∈ girgScaleInterval w₀ τ n ε (α i)) ∧
        (∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d),
          ‖wx.2 i.1 h - wx.2 ⟨0, Nat.zero_lt_of_lt i.1.2⟩ h‖ ∈
            girgScaleInterval w₀ τ n ε (β i h))} := by rfl

@[simp, grind =]
theorem mem_girgLocalizedTupleSet {d : ℕ} {w₀ τ : ℝ} {n k : ℕ} {ε : ℝ} {α : Fin k → ℝ}
    {β : {i : Fin k // 0 < i.1} → Fin d → ℝ} {wx : GirgAttrSpace d k} :
    wx ∈ girgLocalizedTupleSet d w₀ τ n k ε α β ↔
      (∀ i : Fin k, wx.1 i ∈ girgScaleInterval w₀ τ n ε (α i)) ∧
        (∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d),
          ‖wx.2 i.1 h - wx.2 ⟨0, Nat.zero_lt_of_lt i.1.2⟩ h‖ ∈
            girgScaleInterval w₀ τ n ε (β i h)) := by rfl

private lemma measurable_coordCircleDist {d k : ℕ} (i j : Fin k) (h : Fin d) :
    Measurable (fun wx : GirgAttrSpace d k ↦ ‖wx.2 i h - wx.2 j h‖) := by
  simp_rw [← dist_eq_norm]
  exact continuous_dist.measurable.comp
    (((measurable_pi_apply h).comp ((measurable_pi_apply i).comp measurable_snd)).prodMk
      ((measurable_pi_apply h).comp ((measurable_pi_apply j).comp measurable_snd)))

/-- `girgLocalizedTupleSet` is measurable in `GirgAttrSpace d k`. -/
theorem measurableSet_girgLocalizedTupleSet (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) (α : Fin k → ℝ)
    (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) :
    MeasurableSet (girgLocalizedTupleSet d w₀ τ n k ε α β) := by
  have hEq : girgLocalizedTupleSet d w₀ τ n k ε α β =
      (⋂ i : Fin k, (fun wx : GirgAttrSpace d k ↦ wx.1 i) ⁻¹' girgScaleInterval w₀ τ n ε (α i)) ∩
        (⋂ (i : {i : Fin k // 0 < i.1}) (h : Fin d),
          (fun wx : GirgAttrSpace d k ↦ ‖wx.2 i.1 h - wx.2 ⟨0, Nat.zero_lt_of_lt i.1.2⟩ h‖) ⁻¹'
            girgScaleInterval w₀ τ n ε (β i h)) := by ext wx; simp [girgLocalizedTupleSet_def]
  rw [hEq]
  exact (MeasurableSet.iInter fun i ↦ (measurableSet_girgScaleInterval w₀ τ n ε (α i)).preimage
    ((measurable_pi_apply i).comp measurable_fst)).inter (MeasurableSet.iInter fun i ↦
      MeasurableSet.iInter fun h ↦ (measurableSet_girgScaleInterval w₀ τ n ε (β i h)).preimage
        (measurable_coordCircleDist i.1 ⟨0, Nat.zero_lt_of_lt i.1.2⟩ h))

/-- Event in `GirgSampleSpace d n` that tuple `v` lies in $M_\varepsilon^{(\alpha, \beta)}$. -/
def girgLocalizedEvent (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) (α : Fin k → ℝ)
    (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) (v : Fin k ↪ Fin n) : Set (GirgSampleSpace d n) :=
  {ω | girgTupleProj v ω.1 ∈ girgLocalizedTupleSet d w₀ τ n k ε α β}

/-- Definitional unfolding of `girgLocalizedEvent`. -/
theorem girgLocalizedEvent_def (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) (α : Fin k → ℝ)
    (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) (v : Fin k ↪ Fin n) :
    girgLocalizedEvent d w₀ τ n k ε α β v =
      {ω | girgTupleProj v ω.1 ∈ girgLocalizedTupleSet d w₀ τ n k ε α β} := by rfl

@[simp, grind =]
theorem mem_girgLocalizedEvent {d : ℕ} {w₀ τ : ℝ} {n k : ℕ} {ε : ℝ} {α : Fin k → ℝ}
    {β : {i : Fin k // 0 < i.1} → Fin d → ℝ} {v : Fin k ↪ Fin n} {ω : GirgSampleSpace d n} :
    ω ∈ girgLocalizedEvent d w₀ τ n k ε α β v ↔
      girgTupleProj v ω.1 ∈ girgLocalizedTupleSet d w₀ τ n k ε α β := by rfl

/-- `girgLocalizedEvent` is measurable in `GirgSampleSpace d n`. -/
theorem measurableSet_girgLocalizedEvent (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) (α : Fin k → ℝ)
    (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) (v : Fin k ↪ Fin n) :
    MeasurableSet (girgLocalizedEvent d w₀ τ n k ε α β v) :=
  ((measurableSet_girgLocalizedTupleSet d w₀ τ n k ε α β).preimage
    (measurable_girgTupleProj v)).preimage measurable_fst

/-- Localized $k$-clique count $N(\mathcal{K}_k, M_\varepsilon^{(\alpha, \beta)})$. -/
def girgLocalizedCliqueCount (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) (α : Fin k → ℝ)
    (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) (ω : GirgSampleSpace d n) : ℝ :=
  girgTupleCliqueCount (girgLocalizedTupleSet d w₀ τ n k ε α β) ω

/-- Definitional unfolding of `girgLocalizedCliqueCount`. -/
theorem girgLocalizedCliqueCount_def (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) (α : Fin k → ℝ)
    (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) (ω : GirgSampleSpace d n) :
    girgLocalizedCliqueCount d w₀ τ n k ε α β ω =
      girgTupleCliqueCount (girgLocalizedTupleSet d w₀ τ n k ε α β) ω := by rfl

/-- `girgLocalizedCliqueCount` never exceeds `girgCliqueCount`. -/
theorem girgLocalizedCliqueCount_le_girgCliqueCount (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ)
    (α : Fin k → ℝ) (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) (ω : GirgSampleSpace d n) :
    girgLocalizedCliqueCount d w₀ τ n k ε α β ω ≤ girgCliqueCount k ω :=
  girgTupleCliqueCount_le_girgCliqueCount _ ω

/-- Localized clique scaling exponent $f(\alpha, \beta)$ for $d > 0$ (with convention
$\beta_1 = (-\infty, \dots, -\infty)$ so pairs $(0, j)$ use $\max_h \beta_j^{(h)}$). -/
def girgExponent (d : ℕ) (τ γ : ℝ) (k : ℕ) (α : Fin k → ℝ)
    (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) : ℝ :=
  if hd : 0 < d then
    (k : ℝ) + (1 - τ) * (∑ i : Fin k, α i) + (∑ i : {i : Fin k // 0 < i.1}, ∑ h : Fin d, β i h) +
      ∑ p ∈ (girgOffDiagPairs k).attach, γ * min (α p.1.1 + α p.1.2 - 1 - (d : ℝ) *
        (if hp1 : 0 < p.1.1.1 then
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
            (fun h ↦ max (β ⟨p.1.1, hp1⟩ h)
              (β ⟨p.1.2, Nat.zero_lt_of_lt (mem_girgOffDiagPairs.mp p.2)⟩ h))
        else Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
          (fun h ↦ β ⟨p.1.2, Nat.zero_lt_of_lt (mem_girgOffDiagPairs.mp p.2)⟩ h))) 0
  else 0

/-- Definitional unfolding of `girgExponent`. -/
theorem girgExponent_def (d : ℕ) (τ γ : ℝ) (k : ℕ) (α : Fin k → ℝ)
    (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) :
    girgExponent d τ γ k α β = if hd : 0 < d then
      (k : ℝ) + (1 - τ) * (∑ i : Fin k, α i) + (∑ i : {i : Fin k // 0 < i.1}, ∑ h : Fin d, β i h) +
        ∑ p ∈ (girgOffDiagPairs k).attach, γ * min (α p.1.1 + α p.1.2 - 1 - (d : ℝ) *
          (if hp1 : 0 < p.1.1.1 then
            Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
              (fun h ↦ max (β ⟨p.1.1, hp1⟩ h)
                (β ⟨p.1.2, Nat.zero_lt_of_lt (mem_girgOffDiagPairs.mp p.2)⟩ h))
          else Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
            (fun h ↦ β ⟨p.1.2, Nat.zero_lt_of_lt (mem_girgOffDiagPairs.mp p.2)⟩ h))) 0
    else 0 := by rfl

/-- Explicit formula for `girgExponent` in positive dimension $d > 0$. -/
theorem girgExponent_of_pos {d : ℕ} (hd : 0 < d) (τ γ : ℝ) (k : ℕ) (α : Fin k → ℝ)
    (β : {i : Fin k // 0 < i.1} → Fin d → ℝ) :
    girgExponent d τ γ k α β =
      (k : ℝ) + (1 - τ) * (∑ i : Fin k, α i) + (∑ i : {i : Fin k // 0 < i.1}, ∑ h : Fin d, β i h) +
        ∑ p ∈ (girgOffDiagPairs k).attach, γ * min (α p.1.1 + α p.1.2 - 1 - (d : ℝ) *
          (if hp1 : 0 < p.1.1.1 then
            Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
              (fun h ↦ max (β ⟨p.1.1, hp1⟩ h)
                (β ⟨p.1.2, Nat.zero_lt_of_lt (mem_girgOffDiagPairs.mp p.2)⟩ h))
          else Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
            (fun h ↦ β ⟨p.1.2, Nat.zero_lt_of_lt (mem_girgOffDiagPairs.mp p.2)⟩ h))) 0 := by
  rw [girgExponent_def]; split_ifs; rfl

/-- Optimal weight scaling exponent $\alpha^*$: $1/2$ for $k > 2 / (3 - \tau)$, else $0$. -/
def girgOptAlphaScalar (τ : ℝ) (k : ℕ) : ℝ := if (k : ℝ) > 2 / (3 - τ) then 1 / 2 else 0

/-- Definitional unfolding of `girgOptAlphaScalar`. -/
theorem girgOptAlphaScalar_def (τ : ℝ) (k : ℕ) :
    girgOptAlphaScalar τ k = if (k : ℝ) > 2 / (3 - τ) then 1 / 2 else 0 := by rfl

/-- Optimal distance scaling exponent $\beta^*$: $0$ for $k > 2 / (3 - \tau)$, else $-1 / d$. -/
def girgOptBetaScalar (d : ℕ) (τ : ℝ) (k : ℕ) : ℝ :=
  if (k : ℝ) > 2 / (3 - τ) then 0 else -(1 / (d : ℝ))

/-- Definitional unfolding of `girgOptBetaScalar`. -/
theorem girgOptBetaScalar_def (d : ℕ) (τ : ℝ) (k : ℕ) :
    girgOptBetaScalar d τ k = if (k : ℝ) > 2 / (3 - τ) then 0 else -(1 / (d : ℝ)) := by rfl

/-- Constant optimal weight exponent vector $\boldsymbol{\alpha}^*$. -/
def girgOptAlpha (τ : ℝ) (k : ℕ) : Fin k → ℝ := fun _ ↦ girgOptAlphaScalar τ k

/-- Definitional unfolding of `girgOptAlpha`. -/
theorem girgOptAlpha_def (τ : ℝ) (k : ℕ) :
    girgOptAlpha τ k = fun _ ↦ girgOptAlphaScalar τ k := by rfl

/-- Constant optimal distance exponent array $\boldsymbol{\beta}^*$. -/
def girgOptBeta (d : ℕ) (τ : ℝ) (k : ℕ) : {i : Fin k // 0 < i.1} → Fin d → ℝ :=
  fun _ _ ↦ girgOptBetaScalar d τ k

/-- Definitional unfolding of `girgOptBeta`. -/
theorem girgOptBeta_def (d : ℕ) (τ : ℝ) (k : ℕ) :
    girgOptBeta d τ k = fun _ _ ↦ girgOptBetaScalar d τ k := by rfl

private lemma card_posFin (k : ℕ) : Fintype.card {i : Fin k // 0 < i.1} = k - 1 := by
  cases k with
  | zero =>
    have _ : IsEmpty {i : Fin 0 // 0 < i.1} := ⟨fun i ↦ i.1.elim0⟩
    exact Fintype.card_eq_zero
  | succ m =>
    have hequiv : Fin m ≃ {i : Fin (m + 1) // 0 < i.1} :=
      { toFun := fun j ↦ ⟨j.succ, Fin.succ_pos j⟩
        invFun := fun i ↦ i.1.pred (Fin.pos_iff_ne_zero.mp i.2)
        left_inv := fun j ↦ Fin.pred_succ j
        right_inv := fun i ↦ Subtype.ext (Fin.succ_pred i.1 (Fin.pos_iff_ne_zero.mp i.2)) }
    simpa using (Fintype.card_congr hequiv).symm

/-- In the non-geometric regime $k > 2 / (3 - \tau)$,
$f(\boldsymbol{\alpha}^*, \boldsymbol{\beta}^*) = (3 - \tau) k / 2$. -/
theorem girgExponent_opt_ng {d : ℕ} (hd : 0 < d) {τ : ℝ} (γ : ℝ) {k : ℕ}
    (hk : (k : ℝ) > 2 / (3 - τ)) :
    girgExponent d τ γ k (girgOptAlpha τ k) (girgOptBeta d τ k) = (3 - τ) * (k : ℝ) / 2 := by
  rw [girgExponent_of_pos hd, girgOptAlpha_def, girgOptBeta_def, girgOptAlphaScalar_def,
    girgOptBetaScalar_def, ite_eq_left_iff.mpr (fun hn ↦ (hn hk).elim),
    ite_eq_left_iff.mpr (fun hn ↦ (hn hk).elim)]
  have hpair : ∀ p ∈ (girgOffDiagPairs k).attach, γ * min ((1 / 2 : ℝ) + 1 / 2 - 1 - (d : ℝ) *
      (if hp1 : 0 < p.1.1.1 then
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (fun _ : Fin d ↦ max (0 : ℝ) 0)
      else Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
        (fun _ : Fin d ↦ (0 : ℝ)))) 0 = 0 := by
    intro p _; simp_rw [max_self, Finset.sup'_const]; split_ifs <;> norm_num
  rw [Finset.sum_eq_zero hpair]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, add_zero]
  ring

/-- In the geometric regime $1 \le k$ and $k < 2 / (3 - \tau)$,
$f(\boldsymbol{\alpha}^*, \boldsymbol{\beta}^*) = 1$. -/
theorem girgExponent_opt_g {d : ℕ} (hd : 0 < d) {τ : ℝ} (γ : ℝ) {k : ℕ} (hk₁ : 1 ≤ k)
    (hk : (k : ℝ) < 2 / (3 - τ)) :
    girgExponent d τ γ k (girgOptAlpha τ k) (girgOptBeta d τ k) = 1 := by
  have hnot : ¬ ((k : ℝ) > 2 / (3 - τ)) := not_lt_of_gt hk
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [girgExponent_of_pos hd, girgOptAlpha_def, girgOptBeta_def, girgOptAlphaScalar_def,
    girgOptBetaScalar_def, ite_eq_right_iff.mpr (fun hp ↦ (hnot hp).elim),
    ite_eq_right_iff.mpr (fun hp ↦ (hnot hp).elim)]
  have hpair : ∀ p ∈ (girgOffDiagPairs k).attach, γ * min ((0 : ℝ) + 0 - 1 - (d : ℝ) *
      (if hp1 : 0 < p.1.1.1 then Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
        (fun _ : Fin d ↦ max (-(1 / (d : ℝ))) (-(1 / (d : ℝ))))
      else Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
        (fun _ : Fin d ↦ -(1 / (d : ℝ))))) 0 = 0 := by
    intro p _; simp_rw [max_self, Finset.sup'_const]
    have hval : (0 : ℝ) + 0 - 1 - (d : ℝ) * (-(1 / (d : ℝ))) = 0 := by field_simp [hd_ne]; ring
    split_ifs <;> rw [hval, min_self, mul_zero]
  rw [Finset.sum_eq_zero hpair]
  simp only [Finset.sum_const_zero, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, card_posFin, nsmul_eq_mul]
  rw [Nat.cast_sub hk₁, Nat.cast_one]; field_simp [hd_ne]; ring

/-- Typical non-geometric $k$-tuple attribute set $W^{\mathrm{NG}}(\varepsilon)$. -/
def girgWNGTupleSet (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) : Set (GirgAttrSpace d k) :=
  {wx | ∀ i : Fin k, wx.1 i ∈ girgScaleInterval w₀ τ n ε (1 / 2)}

/-- Definitional unfolding of `girgWNGTupleSet`. -/
theorem girgWNGTupleSet_def (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) :
    girgWNGTupleSet d w₀ τ n k ε =
      {wx | ∀ i : Fin k, wx.1 i ∈ girgScaleInterval w₀ τ n ε (1 / 2)} := by rfl

@[simp, grind =]
theorem mem_girgWNGTupleSet {d : ℕ} {w₀ τ : ℝ} {n k : ℕ} {ε : ℝ} {wx : GirgAttrSpace d k} :
    wx ∈ girgWNGTupleSet d w₀ τ n k ε ↔
      ∀ i : Fin k, wx.1 i ∈ girgScaleInterval w₀ τ n ε (1 / 2) := by rfl

/-- `girgWNGTupleSet` is measurable in `GirgAttrSpace d k`. -/
theorem measurableSet_girgWNGTupleSet (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) :
    MeasurableSet (girgWNGTupleSet d w₀ τ n k ε) := by
  have hEq : girgWNGTupleSet d w₀ τ n k ε = ⋂ i : Fin k,
      (fun wx : GirgAttrSpace d k ↦ wx.1 i) ⁻¹' girgScaleInterval w₀ τ n ε (1 / 2) := by
    ext wx; simp [girgWNGTupleSet_def]
  rw [hEq]
  exact MeasurableSet.iInter fun i ↦ (measurableSet_girgScaleInterval w₀ τ n ε (1 / 2)).preimage
    ((measurable_pi_apply i).comp measurable_fst)

/-- Event in `GirgSampleSpace d n` that tuple `v` lies in $W^{\mathrm{NG}}(\varepsilon)$. -/
def girgWNGEvent (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) (v : Fin k ↪ Fin n) :
    Set (GirgSampleSpace d n) := {ω | girgTupleProj v ω.1 ∈ girgWNGTupleSet d w₀ τ n k ε}

/-- Definitional unfolding of `girgWNGEvent`. -/
theorem girgWNGEvent_def (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) (v : Fin k ↪ Fin n) :
    girgWNGEvent d w₀ τ n k ε v =
      {ω | girgTupleProj v ω.1 ∈ girgWNGTupleSet d w₀ τ n k ε} := by rfl

@[simp, grind =]
theorem mem_girgWNGEvent {d : ℕ} {w₀ τ : ℝ} {n k : ℕ} {ε : ℝ} {v : Fin k ↪ Fin n}
    {ω : GirgSampleSpace d n} :
    ω ∈ girgWNGEvent d w₀ τ n k ε v ↔
      girgTupleProj v ω.1 ∈ girgWNGTupleSet d w₀ τ n k ε := by rfl

/-- `girgWNGEvent` is measurable in `GirgSampleSpace d n`. -/
theorem measurableSet_girgWNGEvent (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) (v : Fin k ↪ Fin n) :
    MeasurableSet (girgWNGEvent d w₀ τ n k ε v) :=
  ((measurableSet_girgWNGTupleSet d w₀ τ n k ε).preimage
    (measurable_girgTupleProj v)).preimage measurable_fst

/-- Count of $k$-cliques whose vertex tuple lies in $W^{\mathrm{NG}}(\varepsilon)$. -/
def girgWNGCliqueCount (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) (ω : GirgSampleSpace d n) : ℝ :=
  girgTupleCliqueCount (girgWNGTupleSet d w₀ τ n k ε) ω

/-- Definitional unfolding of `girgWNGCliqueCount`. -/
theorem girgWNGCliqueCount_def (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) (ω : GirgSampleSpace d n) :
    girgWNGCliqueCount d w₀ τ n k ε ω =
      girgTupleCliqueCount (girgWNGTupleSet d w₀ τ n k ε) ω := by rfl

/-- Count of $k$-cliques whose vertex tuple lies outside $W^{\mathrm{NG}}(\varepsilon)$. -/
def girgWNGComplCliqueCount (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) (ω : GirgSampleSpace d n) : ℝ :=
  girgTupleCliqueCount (girgWNGTupleSet d w₀ τ n k ε)ᶜ ω

/-- Definitional unfolding of `girgWNGComplCliqueCount`. -/
theorem girgWNGComplCliqueCount_def (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ)
    (ω : GirgSampleSpace d n) :
    girgWNGComplCliqueCount d w₀ τ n k ε ω =
      girgTupleCliqueCount (girgWNGTupleSet d w₀ τ n k ε)ᶜ ω := by rfl

/-- Decomposition of $N(\mathcal{K}_k)$ along $W^{\mathrm{NG}}(\varepsilon)$. -/
theorem girgCliqueCount_eq_add_girgWNG (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ)
    (ω : GirgSampleSpace d n) :
    girgCliqueCount k ω =
      girgWNGCliqueCount d w₀ τ n k ε ω + girgWNGComplCliqueCount d w₀ τ n k ε ω :=
  girgCliqueCount_eq_add_girgTupleCliqueCount (girgWNGTupleSet d w₀ τ n k ε) ω

/-- Typical geometric $k$-tuple attribute set $W^{\mathrm{G}}(\varepsilon)$. -/
def girgWGTupleSet (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) : Set (GirgAttrSpace d k) :=
  {wx | ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d),
    ‖wx.2 i.1 h - wx.2 ⟨0, Nat.zero_lt_of_lt i.1.2⟩ h‖ ∈
      girgScaleInterval w₀ τ n ε (-(1 / (d : ℝ)))}

/-- Definitional unfolding of `girgWGTupleSet`. -/
theorem girgWGTupleSet_def (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) :
    girgWGTupleSet d w₀ τ n k ε = {wx | ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d),
      ‖wx.2 i.1 h - wx.2 ⟨0, Nat.zero_lt_of_lt i.1.2⟩ h‖ ∈
        girgScaleInterval w₀ τ n ε (-(1 / (d : ℝ)))} := by rfl

@[simp, grind =]
theorem mem_girgWGTupleSet {d : ℕ} {w₀ τ : ℝ} {n k : ℕ} {ε : ℝ} {wx : GirgAttrSpace d k} :
    wx ∈ girgWGTupleSet d w₀ τ n k ε ↔ ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d),
      ‖wx.2 i.1 h - wx.2 ⟨0, Nat.zero_lt_of_lt i.1.2⟩ h‖ ∈
        girgScaleInterval w₀ τ n ε (-(1 / (d : ℝ))) := by rfl

/-- `girgWGTupleSet` is measurable in `GirgAttrSpace d k`. -/
theorem measurableSet_girgWGTupleSet (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) :
    MeasurableSet (girgWGTupleSet d w₀ τ n k ε) := by
  have hEq : girgWGTupleSet d w₀ τ n k ε = ⋂ (i : {i : Fin k // 0 < i.1}) (h : Fin d),
      (fun wx : GirgAttrSpace d k ↦ ‖wx.2 i.1 h - wx.2 ⟨0, Nat.zero_lt_of_lt i.1.2⟩ h‖) ⁻¹'
        girgScaleInterval w₀ τ n ε (-(1 / (d : ℝ))) := by ext wx; simp [girgWGTupleSet_def]
  rw [hEq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun h ↦
    (measurableSet_girgScaleInterval w₀ τ n ε (-(1 / (d : ℝ)))).preimage
      (measurable_coordCircleDist i.1 ⟨0, Nat.zero_lt_of_lt i.1.2⟩ h)

/-- Event in `GirgSampleSpace d n` that tuple `v` lies in $W^{\mathrm{G}}(\varepsilon)$. -/
def girgWGEvent (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) (v : Fin k ↪ Fin n) :
    Set (GirgSampleSpace d n) := {ω | girgTupleProj v ω.1 ∈ girgWGTupleSet d w₀ τ n k ε}

/-- Definitional unfolding of `girgWGEvent`. -/
theorem girgWGEvent_def (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) (v : Fin k ↪ Fin n) :
    girgWGEvent d w₀ τ n k ε v =
      {ω | girgTupleProj v ω.1 ∈ girgWGTupleSet d w₀ τ n k ε} := by rfl

@[simp, grind =]
theorem mem_girgWGEvent {d : ℕ} {w₀ τ : ℝ} {n k : ℕ} {ε : ℝ} {v : Fin k ↪ Fin n}
    {ω : GirgSampleSpace d n} :
    ω ∈ girgWGEvent d w₀ τ n k ε v ↔
      girgTupleProj v ω.1 ∈ girgWGTupleSet d w₀ τ n k ε := by rfl

/-- `girgWGEvent` is measurable in `GirgSampleSpace d n`. -/
theorem measurableSet_girgWGEvent (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) (v : Fin k ↪ Fin n) :
    MeasurableSet (girgWGEvent d w₀ τ n k ε v) :=
  ((measurableSet_girgWGTupleSet d w₀ τ n k ε).preimage
    (measurable_girgTupleProj v)).preimage measurable_fst

/-- Count of $k$-cliques whose vertex tuple lies in $W^{\mathrm{G}}(\varepsilon)$. -/
def girgWGCliqueCount (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) (ω : GirgSampleSpace d n) : ℝ :=
  girgTupleCliqueCount (girgWGTupleSet d w₀ τ n k ε) ω

/-- Definitional unfolding of `girgWGCliqueCount`. -/
theorem girgWGCliqueCount_def (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) (ω : GirgSampleSpace d n) :
    girgWGCliqueCount d w₀ τ n k ε ω =
      girgTupleCliqueCount (girgWGTupleSet d w₀ τ n k ε) ω := by rfl

/-- Count of $k$-cliques whose vertex tuple lies outside $W^{\mathrm{G}}(\varepsilon)$. -/
def girgWGComplCliqueCount (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ) (ω : GirgSampleSpace d n) : ℝ :=
  girgTupleCliqueCount (girgWGTupleSet d w₀ τ n k ε)ᶜ ω

/-- Definitional unfolding of `girgWGComplCliqueCount`. -/
theorem girgWGComplCliqueCount_def (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ)
    (ω : GirgSampleSpace d n) :
    girgWGComplCliqueCount d w₀ τ n k ε ω =
      girgTupleCliqueCount (girgWGTupleSet d w₀ τ n k ε)ᶜ ω := by rfl

/-- Decomposition of $N(\mathcal{K}_k)$ along $W^{\mathrm{G}}(\varepsilon)$. -/
theorem girgCliqueCount_eq_add_girgWG (d : ℕ) (w₀ τ : ℝ) (n k : ℕ) (ε : ℝ)
    (ω : GirgSampleSpace d n) :
    girgCliqueCount k ω =
      girgWGCliqueCount d w₀ τ n k ε ω + girgWGComplCliqueCount d w₀ τ n k ε ω :=
  girgCliqueCount_eq_add_girgTupleCliqueCount (girgWGTupleSet d w₀ τ n k ε) ω

/-! ### 2. Convergence in Probability and Probabilistic Asymptotics -/

/-- Convergence in probability $X_i \xrightarrow{p} c$ along `l` on `(Ω i, μ i)`. -/
def TendstoInProbability {ι : Type*} (l : Filter ι) {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun i ↦ (μ i).real {ω | ε < |X i ω - c|}) l (nhds 0)

/-- Definitional unfolding of `TendstoInProbability`. -/
theorem tendstoInProbability_def {ι : Type*} (l : Filter ι) {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (c : ℝ) :
    TendstoInProbability l μ X c ↔
      ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun i ↦ (μ i).real {ω | ε < |X i ω - c|}) l (nhds 0) := by
  rfl

/-- Equivalence of strict and non-strict deviation tails for `TendstoInProbability`. -/
theorem tendstoInProbability_iff_le {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (μ i)]
    {X : ∀ i, Ω i → ℝ} {c : ℝ} :
    TendstoInProbability l μ X c ↔
      ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun i ↦ (μ i).real {ω | ε ≤ |X i ω - c|}) l (nhds 0) := by
  rw [tendstoInProbability_def]
  refine ⟨fun h ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h (ε / 2) (half_pos hε)) (fun _ ↦ measureReal_nonneg) fun i ↦
      measureReal_mono fun _ (hω : ε ≤ _) ↦ (half_lt_self hε).trans_le hω,
    fun h ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ ↦ measureReal_nonneg) fun i ↦ measureReal_mono fun _ (hω : ε < _) ↦ hω.le⟩

/-- Uniqueness of limits in probability along a nontrivial filter on probability spaces. -/
theorem TendstoInProbability.unique {ι : Type*} {l : Filter ι} [l.NeBot] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {X : ∀ i, Ω i → ℝ} {c₁ c₂ : ℝ} (h₁ : TendstoInProbability l μ X c₁)
    (h₂ : TendstoInProbability l μ X c₂) : c₁ = c₂ := by
  by_contra hne
  have hpos : 0 < |c₁ - c₂| / 3 := div_pos (abs_sub_pos.mpr hne) (by norm_num)
  have hbound : ∀ i, (1 : ℝ) ≤ (μ i).real {ω | |c₁ - c₂| / 3 < |X i ω - c₁|} +
      (μ i).real {ω | |c₁ - c₂| / 3 < |X i ω - c₂|} := fun i ↦ by
    have huniv : (Set.univ : Set (Ω i)) ⊆
        {ω | |c₁ - c₂| / 3 < |X i ω - c₁|} ∪ {ω | |c₁ - c₂| / 3 < |X i ω - c₂|} := by
      intro ω _; by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
      have htri : |c₁ - c₂| ≤ |X i ω - c₁| + |X i ω - c₂| := by
        calc |c₁ - c₂| = |(c₁ - X i ω) + (X i ω - c₂)| := by ring_nf
          _ ≤ |c₁ - X i ω| + |X i ω - c₂| := abs_add_le _ _
          _ = |X i ω - c₁| + |X i ω - c₂| := by rw [abs_sub_comm]
      linarith [hnot.1, hnot.2, abs_sub_pos.mpr hne]
    exact (by simp : (1 : ℝ) = (μ i).real Set.univ).trans_le
      ((measureReal_mono huniv).trans (measureReal_union_le _ _))
  have htend : Filter.Tendsto (fun i ↦ (μ i).real {ω | |c₁ - c₂| / 3 < |X i ω - c₁|} +
      (μ i).real {ω | |c₁ - c₂| / 3 < |X i ω - c₂|}) l (nhds 0) := by
    simpa using (h₁ _ hpos).add (h₂ _ hpos)
  linarith [ge_of_tendsto htend (Eventually.of_forall hbound)]

/-- Chebyshev second-moment criterion: if $\mathbb{E}[X_i] \to c$ and $\mathrm{Var}(X_i) \to 0$,
then $X_i \xrightarrow{p} c$. -/
theorem TendstoInProbability.of_mean_and_variance {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (μ i)]
    {X : ∀ i, Ω i → ℝ} {c : ℝ} (hX : ∀ i, MemLp (X i) 2 (μ i))
    (hmean : Filter.Tendsto (fun i ↦ ∫ ω, X i ω ∂μ i) l (nhds c))
    (hvar : Filter.Tendsto (fun i ↦ variance (X i) (μ i)) l (nhds 0)) :
    TendstoInProbability l μ X c := by
  intro ε hε
  have hupper : Filter.Tendsto (fun i ↦ variance (X i) (μ i) / (ε / 2) ^ 2) l (nhds 0) := by
    simpa using hvar.div_const ((ε / 2) ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [Metric.tendsto_nhds.mp hmean (ε / 2) (half_pos hε)] with i hi
  have hsub : {ω | ε < |X i ω - c|} ⊆ {ω | ε / 2 ≤ |X i ω - ∫ ω', X i ω' ∂μ i|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have htri : |X i ω - c| ≤ |X i ω - ∫ ω', X i ω' ∂μ i| + |(∫ ω', X i ω' ∂μ i) - c| := by
      calc |X i ω - c| = |(X i ω - ∫ ω', X i ω' ∂μ i) + ((∫ ω', X i ω' ∂μ i) - c)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [Real.dist_eq] at hi; linarith
  calc (μ i).real {ω | ε < |X i ω - c|}
      ≤ (μ i).real {ω | ε / 2 ≤ |X i ω - ∫ ω', X i ω' ∂μ i|} := measureReal_mono hsub
    _ ≤ (ENNReal.ofReal (variance (X i) (μ i) / (ε / 2) ^ 2)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq (hX i) (half_pos hε))
    _ = variance (X i) (μ i) / (ε / 2) ^ 2 :=
      ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))

/-- Truncation / nonnegative-remainder criterion for `TendstoInProbability`. -/
theorem TendstoInProbability.of_decomp_nonneg {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (μ i)]
    {X : ∀ i, Ω i → ℝ} {W R : ℝ → ∀ i, Ω i → ℝ} {c b : ℝ → ℝ} {ε₀ L : ℝ} (hε₀ : 0 < ε₀)
    (hdecomp : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ i ω, X i ω = W ε i ω + R ε i ω)
    (hR_nonneg : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ i ω, 0 ≤ R ε i ω)
    (hR_int : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ i, Integrable (R ε i) (μ i))
    (hW : ∀ ε ∈ Set.Ioo 0 ε₀, TendstoInProbability l μ (W ε) (c ε))
    (hc : Filter.Tendsto c (nhdsWithin 0 (Set.Ioi 0)) (nhds L))
    (hR : ∀ ε ∈ Set.Ioo 0 ε₀, Filter.Tendsto (fun i ↦ ∫ ω, R ε i ω ∂μ i) l (nhds (b ε)))
    (hb : Filter.Tendsto b (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    TendstoInProbability l μ X L := by
  intro δ hδ; rw [Metric.tendsto_nhds]; intro η hη
  have hδ3 : 0 < δ / 3 := by positivity
  have hmem : Set.Ioo 0 ε₀ ∩ {ε | |c ε - L| < δ / 3} ∩ {ε | |b ε - 0| < (δ / 3) * (η / 3)} ∈
      nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Filter.inter_mem (Filter.inter_mem (Ioo_mem_nhdsGT hε₀)
      (Metric.tendsto_nhds.mp hc (δ / 3) hδ3))
      (Metric.tendsto_nhds.mp hb ((δ / 3) * (η / 3)) (by positivity))
  obtain ⟨ε, ⟨hε_mem, hc_ε⟩, hb_ε⟩ := Filter.nonempty_of_mem hmem
  dsimp only [Set.mem_ofPred_eq] at hc_ε hb_ε
  have hb_lt : b ε / (δ / 3) < η / 2 := by
    rw [sub_zero] at hb_ε
    have hb2 : b ε / (δ / 3) < η / 3 :=
      (div_lt_iff₀ hδ3).mpr (by linarith [le_abs_self (b ε)])
    linarith
  have hW_ev : ∀ᶠ i in l, (μ i).real {ω | δ / 3 < |W ε i ω - c ε|} < η / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp (hW ε hε_mem (δ / 3) hδ3) (η / 2) (half_pos hη)]
      with i hi
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hi
  filter_upwards [hW_ev, (tendsto_order.mp ((hR ε hε_mem).div_const (δ / 3))).2 (η / 2) hb_lt]
    with i hiW hiR
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω | δ < |X i ω - L|} ⊆
      {ω | δ / 3 < |W ε i ω - c ε|} ∪ {ω | δ / 3 ≤ R ε i ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hnot; push Not at hnot
    have htri : |X i ω - L| ≤ |W ε i ω - c ε| + R ε i ω + |c ε - L| := by
      rw [hdecomp ε hε_mem i ω]
      calc |W ε i ω + R ε i ω - L| = |(W ε i ω - c ε) + R ε i ω + (c ε - L)| := by ring_nf
        _ ≤ |(W ε i ω - c ε) + R ε i ω| + |c ε - L| := abs_add_le _ _
        _ ≤ |W ε i ω - c ε| + |R ε i ω| + |c ε - L| := add_le_add (abs_add_le _ _) le_rfl
        _ = |W ε i ω - c ε| + R ε i ω + |c ε - L| := by rw [abs_of_nonneg (hR_nonneg ε hε_mem i ω)]
    linarith [hnot.1, hnot.2, hc_ε]
  have hmarkov : (μ i).real {ω | δ / 3 ≤ R ε i ω} ≤ (∫ ω, R ε i ω ∂μ i) / (δ / 3) := by
    rw [le_div_iff₀ hδ3, mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hR_nonneg ε hε_mem i))
      (hR_int ε hε_mem i) (δ / 3)
  calc (μ i).real {ω | δ < |X i ω - L|}
      ≤ (μ i).real ({ω | δ / 3 < |W ε i ω - c ε|} ∪ {ω | δ / 3 ≤ R ε i ω}) := measureReal_mono hsub
    _ ≤ (μ i).real {ω | δ / 3 < |W ε i ω - c ε|} + (μ i).real {ω | δ / 3 ≤ R ε i ω} :=
      measureReal_union_le _ _
    _ ≤ (μ i).real {ω | δ / 3 < |W ε i ω - c ε|} + (∫ ω, R ε i ω ∂μ i) / (δ / 3) :=
      add_le_add le_rfl hmarkov
    _ < η / 2 + η / 2 := add_lt_add hiW hiR
    _ = η := add_halves η

/-- Probabilistic little-$o$ notation $X_i = o_{\mathbb{P}}(a_i)$ along `l`:
$\lim_{i \to l} \mathbb{P}(|X_i / a_i| \ge \varepsilon) = 0$ for all $\varepsilon > 0$. -/
def IsLittleOInProb {ι : Type*} (l : Filter ι) {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (a : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun i ↦ (μ i).real {ω | ε ≤ |X i ω / a i|}) l (nhds 0)

/-- Definitional unfolding of `IsLittleOInProb`. -/
theorem isLittleOInProb_def {ι : Type*} (l : Filter ι) {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (a : ι → ℝ) :
    IsLittleOInProb l μ X a ↔
      ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun i ↦ (μ i).real {ω | ε ≤ |X i ω / a i|}) l (nhds 0) := by
  rfl

/-- Probabilistic big-$O$ notation $X_i = O_{\mathbb{P}}(a_i)$ along `l`: for every
$\varepsilon > 0$ there exists $M > 0$ such that eventually $\mathbb{P}(|X_i| / a_i \ge M) <
\varepsilon$. -/
def IsBigOInProb {ι : Type*} (l : Filter ι) {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (a : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M > 0, ∀ᶠ i in l, (μ i).real {ω | M ≤ |X i ω| / a i} < ε

/-- Definitional unfolding of `IsBigOInProb`. -/
theorem isBigOInProb_def {ι : Type*} (l : Filter ι) {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (a : ι → ℝ) :
    IsBigOInProb l μ X a ↔
      ∀ ε : ℝ, 0 < ε → ∃ M > 0, ∀ᶠ i in l, (μ i).real {ω | M ≤ |X i ω| / a i} < ε := by rfl

/-- Probabilistic big-$\Omega$ notation $X_i = \Omega_{\mathbb{P}}(a_i)$ along `l`: for every
$\varepsilon > 0$ there exists $m > 0$ such that eventually $\mathbb{P}(X_i / a_i \le m) <
\varepsilon$. -/
def IsBigOmegaInProb {ι : Type*} (l : Filter ι) {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (a : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m > 0, ∀ᶠ i in l, (μ i).real {ω | X i ω / a i ≤ m} < ε

/-- Definitional unfolding of `IsBigOmegaInProb`. -/
theorem isBigOmegaInProb_def {ι : Type*} (l : Filter ι) {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (a : ι → ℝ) :
    IsBigOmegaInProb l μ X a ↔
      ∀ ε : ℝ, 0 < ε → ∃ m > 0, ∀ᶠ i in l, (μ i).real {ω | X i ω / a i ≤ m} < ε := by rfl

/-- Probabilistic $\Theta_{\mathbb{P}}$ notation $X_i = \Theta_{\mathbb{P}}(a_i)$ along `l`: for
every $\varepsilon > 0$ there exist $m, M > 0$ such that eventually
$\mathbb{P}(|X_i| / a_i \notin [m, M]) < \varepsilon$. -/
def IsThetaInProb {ι : Type*} (l : Filter ι) {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (a : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m > 0, ∃ M > 0, ∀ᶠ i in l,
    (μ i).real {ω | |X i ω| / a i ∉ Set.Icc m M} < ε

/-- Definitional unfolding of `IsThetaInProb`. -/
theorem isThetaInProb_def {ι : Type*} (l : Filter ι) {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (a : ι → ℝ) :
    IsThetaInProb l μ X a ↔ ∀ ε : ℝ, 0 < ε → ∃ m > 0, ∃ M > 0, ∀ᶠ i in l,
      (μ i).real {ω | |X i ω| / a i ∉ Set.Icc m M} < ε := by rfl

/-- If there exists $c > 0$ with $\mathbb{P}(X_i / a_i \le c) \to 0$, then
$X_i = \Omega_{\mathbb{P}}(a_i)$. -/
theorem isBigOmegaInProb_of_prob_le_tendsto {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → ℝ} {a : ι → ℝ}
    {c : ℝ} (hc : 0 < c)
    (htend : Filter.Tendsto (fun i ↦ (μ i).real {ω | X i ω / a i ≤ c}) l (nhds 0)) :
    IsBigOmegaInProb l μ X a := fun ε hε ↦
  ⟨c, hc, (tendsto_order.mp htend).2 ε hε⟩

/-- If $X_i \ge 0$, $a_i > 0$ eventually, and $X_i / a_i \xrightarrow{p} L$ with $L > 0$, then
$X_i = \Theta_{\mathbb{P}}(a_i)$. -/
theorem TendstoInProbability.isThetaInProb_of_pos {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → ℝ} {a : ι → ℝ} {L : ℝ}
    (htend : TendstoInProbability l μ (fun i ω ↦ X i ω / a i) L) (hL : 0 < L)
    (ha : ∀ᶠ i in l, 0 < a i) (hX : ∀ i ω, 0 ≤ X i ω)
    (hfin : ∀ᶠ i in l, IsFiniteMeasure (μ i)) :
    IsThetaInProb l μ X a := by
  intro ε hε
  refine ⟨L / 2, half_pos hL, 3 * L / 2, by positivity, ?_⟩
  have htail := (tendsto_order.mp (htend (L / 2) (half_pos hL))).2 ε hε
  filter_upwards [ha, hfin, htail] with i hai hfi hi
  let _ := hfi
  refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hi
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, not_and_or, not_le,
    abs_of_nonneg (hX i ω)] at hω ⊢
  rcases hω with hlt | hgt
  · linarith [neg_le_abs (X i ω / a i - L)]
  · linarith [le_abs_self (X i ω / a i - L)]

end Papers.arxiv_2106_01875

end

end
