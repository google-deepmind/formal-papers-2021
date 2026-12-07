module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanna Okrasińska-Płociniczak, Łukasz
   Płociniczak, "Second order scheme for self-similar solutions of a time-fractional porous
   medium equation on the half-line", arXiv:2106.05138v2, https://arxiv.org/abs/2106.05138, DOI:
   https://doi.org/10.1016/j.amc.2022.127033. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05138.VolterraProfile

/-!
# Self-Similar PDE Solutions, Similarity ODE, and Theorem 1 Existence

Formalizes the canonical wetting-front formulas, compactly supported
self-similar profile $U(\eta) = (\eta^*)^{2/m} y(1 - \eta/\eta^*)$, the similarity ODE, Theorem 1
existence, PDE satisfaction, initial/boundary conditions, and two-sided power-law bounds for the
time-fractional porous medium equation across
Dirichlet, Neumann, and Robin boundary conditions, together with a refutation of the unweighted
Theorem 1 estimate. (Zero-flux interface properties, forward PDE-to-Volterra reduction, and
PDE-level Theorem 1 uniqueness are proved in `Papers.arxiv_2106_05138.PdeUniqueness`.)

## Main declarations

* `Papers.arxiv_2106_05138.neumannExponents_bounds_pos`,
  `Papers.arxiv_2106_05138.robinExponents_bounds_pos`: parameter sign and unit-interval
  bounds for `0 < α < 1` and `0 < m`.
* `Papers.arxiv_2106_05138.dirichletWettingFront`,
  `Papers.arxiv_2106_05138.neumannWettingFront`,
  `Papers.arxiv_2106_05138.neumannWettingFront_eq_derivWithin`,
  `Papers.arxiv_2106_05138.robinWettingFront`,
  `Papers.arxiv_2106_05138.robinWettingFront_eq_derivWithin`: canonical wetting fronts $\eta^*$
  with positivity theorems and Table 1 left-derivative characterizations.
* `Papers.arxiv_2106_05138.selfSimilarProfileU`,
  `Papers.arxiv_2106_05138.hasDerivWithinAt_selfSimilarProfileU_zero`,
  `Papers.arxiv_2106_05138.selfSimilarPmeSol`,
  `Papers.arxiv_2106_05138.dirichletPmeSol`,
  `Papers.arxiv_2106_05138.neumannPmeSol`,
  `Papers.arxiv_2106_05138.robinPmeSol`: compactly supported self-similar profile $U$
  and constructed PDE solutions $u(x, t)$.
* `Papers.arxiv_2106_05138.selfSimilarProfileU_eq_selfSimilarODE`: second-order
  similarity ODE for $U$ on $(0, \eta^*)$.
* `Papers.arxiv_2106_05138.theorem1_selfSimilar_fractionalPme`,
  `Papers.arxiv_2106_05138.dirichletPmeSol_theorem1`,
  `Papers.arxiv_2106_05138.neumannPmeSol_theorem1`,
  `Papers.arxiv_2106_05138.robinPmeSol_theorem1`: Theorem 1 existence, PDE satisfaction,
  initial/far-field/boundary conditions, and two-sided power-law bounds.
* `Papers.arxiv_2106_05138.not_theorem1_literal_unweighted_bound`: counterexample
  refuting the literal $t$-independent Theorem 1 bound for Neumann and Robin boundary conditions.

## Source correspondence

* `arXiv:2106.05138v2` (`main3.tex`, Section 1–2):
  - `\label{tab:AB}`: `neumannExponents_bounds_pos`, `robinExponents_bounds_pos`,
    `dirichletWettingFront`, `neumannWettingFront`, `neumannWettingFront_eq_derivWithin`,
    `robinWettingFront`, `robinWettingFront_eq_derivWithin`.
  - `\label{eqn:CompactSupport}`,
    `\label{eqn:InitialCondSelfSimilar}`: `selfSimilarProfileU`,
    `tendsto_selfSimilarProfileU_atTop_zero`, `selfSimilarPmeSol`.
  - `\label{eqn:SelfSimilarEq}`: `selfSimilarProfileU_eq_selfSimilarODE`.
  - Theorem 1: `theorem1_selfSimilar_fractionalPme`,
    `dirichletPmeSol_theorem1`, `neumannPmeSol_theorem1`, `robinPmeSol_theorem1`,
    `not_theorem1_literal_unweighted_bound`.

## Formalization Notes

* Theorem 1 (`main3.tex` line 284): the literal Theorem 1 estimate states
  $U_- (1 - x/(\eta^* t^b))^{(2-\alpha)/m} \le u(x, t) \le U_+ (1 - x/(\eta^* t^b))^{(2-\alpha)/m}$
  without the temporal factor $t^a$. While valid for the Dirichlet problem ($a = 0$), for the
  Neumann ($a = \alpha/(m+2) > 0$) and Robin ($a = \alpha/m > 0$) problems $u(0, t) = t^a U(0)$
  tends to $0$ as $t \to 0^+$ and to $+\infty$ as $t \to \infty$, refuting both unweighted bounds
  (`not_theorem1_literal_unweighted_bound`). The repaired Theorem 1 estimate includes the factor
  $t^a$ (`theorem1_selfSimilar_fractionalPme`, `neumannPmeSol_theorem1`, `robinPmeSol_theorem1`).
-/

@[expose] public section

namespace Papers.arxiv_2106_05138

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Interval

/-! ### Self-Similar Parameter Bounds for `0 < m` -/

/-- Sign and unit-interval bounds for `neumannExponents` when $0 < \alpha < 1$ and $0 < m$. -/
theorem neumannExponents_bounds_pos {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) :
    0 ≤ (neumannExponents α m).A ∧ 0 < (neumannExponents α m).B ∧
      (neumannExponents α m).B < 1 ∧ 0 ≤ (neumannExponents α m).a := by
  have hm2 : 0 < m + 2 := by linarith
  have hfrac_pos : 0 < (m + 1) / (m + 2) := div_pos (by linarith) hm2
  have hfrac_lt : (m + 1) / (m + 2) < 1 := (div_lt_one hm2).mpr (by linarith)
  have hB_lt : (m + 1) / (m + 2) * α < 1 := by nlinarith
  simp only [neumannExponents_A, neumannExponents_B, neumannExponents_a]
  exact ⟨by linarith, mul_pos hfrac_pos hα0, hB_lt, div_nonneg hα0.le hm2.le⟩

/-- Sign and unit-interval bounds for `robinExponents` when $0 < \alpha < 1$ and $0 < m$. -/
theorem robinExponents_bounds_pos {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) :
    0 ≤ (robinExponents α m).A ∧ 0 < (robinExponents α m).B ∧
      (robinExponents α m).B < 1 ∧ 0 ≤ (robinExponents α m).a := by
  have hA_eq : 1 - (m - 1) / m * α = 1 - α + α / m := by
    field_simp [hm.ne']
    ring
  have hαm : 0 < α / m := div_pos hα0 hm
  simp only [robinExponents_A, robinExponents_B, robinExponents_a]
  exact ⟨by linarith [hA_eq], hα0, hα1, hαm.le⟩

/-! ### Canonical Wetting Fronts -/

/-- Canonical Dirichlet wetting front $\eta^* = 1 / \sqrt{y(1)^m}$. -/
noncomputable def dirichletWettingFront (α m : ℝ) : ℝ :=
  1 / Real.sqrt (pmeVolterraProfile α (dirichletExponents α m).a (dirichletExponents α m).b
    m (dirichletExponents α m).A (dirichletExponents α m).B 1 ^ m)

/-- Definitional unfolding of `dirichletWettingFront`. -/
lemma dirichletWettingFront_def (α m : ℝ) :
    dirichletWettingFront α m =
      1 / Real.sqrt (pmeVolterraProfile α (dirichletExponents α m).a (dirichletExponents α m).b
        m (dirichletExponents α m).A (dirichletExponents α m).B 1 ^ m) :=
  rfl

/-- Strict positivity of `dirichletWettingFront` for $0 < \alpha < 1$ and $m > 0$. -/
theorem dirichletWettingFront_pos {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) :
    0 < dirichletWettingFront α m := by
  have hD := dirichletExponents_bounds (m := m) hα0 hα1
  have hy1 : 0 < pmeVolterraProfile α (dirichletExponents α m).a (dirichletExponents α m).b
      m (dirichletExponents α m).A (dirichletExponents α m).B 1 :=
    pmeVolterraProfile_pos hα0.le hα1 (dirichletExponents_a α m ▸ le_rfl)
      (dirichletExponents_b α m ▸ by positivity) (dirichletExponents_b α m ▸ by linarith)
      hm hD.1 hD.2.1 1 ⟨zero_lt_one, le_rfl⟩
  rw [dirichletWettingFront_def]
  positivity

/-- Canonical Neumann wetting front
$\eta^* = \bigl((m+1) / ((y^{m+1})'(1))\bigr)^{m/(m+2)}$. -/
noncomputable def neumannWettingFront (α m : ℝ) : ℝ :=
  let P := neumannExponents α m
  let y := pmeVolterraProfile α P.a P.b m P.A P.B
  let y'1 := ((P.A + P.B) * ∫ s in (0 : ℝ)..1, gAlphaOp α P.a P.b y s) / y 1 ^ m
  ((m + 1) / ((m + 1) * y 1 ^ m * y'1)) ^ (m / (m + 2))

/-- Definitional unfolding of `neumannWettingFront`. -/
lemma neumannWettingFront_def (α m : ℝ) :
    neumannWettingFront α m =
      let P := neumannExponents α m
      let y := pmeVolterraProfile α P.a P.b m P.A P.B
      let y'1 := ((P.A + P.B) * ∫ s in (0 : ℝ)..1, gAlphaOp α P.a P.b y s) / y 1 ^ m
      ((m + 1) / ((m + 1) * y 1 ^ m * y'1)) ^ (m / (m + 2)) :=
  rfl

/-- Strict positivity of `neumannWettingFront` for $0 < \alpha < 1$ and $m > 0$. -/
theorem neumannWettingFront_pos {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) :
    0 < neumannWettingFront α m := by
  obtain ⟨hA, hB0, hB1, ha⟩ := neumannExponents_bounds_pos hα0 hα1 hm
  have hc := isSelfSimilarConsistent_neumannExponents (α := α) (by linarith : m + 2 ≠ 0)
  have hb0 : 0 < (neumannExponents α m).b := hc.2.2 ▸ hB0
  have hb1 : (neumannExponents α m).b ≤ 1 := hc.2.2 ▸ hB1.le
  have hy1 : 0 < pmeVolterraProfile α (neumannExponents α m).a (neumannExponents α m).b
      m (neumannExponents α m).A (neumannExponents α m).B 1 :=
    pmeVolterraProfile_pos hα0.le hα1 ha hb0 hb1 hm hA hB0 1 ⟨zero_lt_one, le_rfl⟩
  have hy'1 : 0 < ((neumannExponents α m).A + (neumannExponents α m).B) *
      (∫ s in (0 : ℝ)..1, gAlphaOp α (neumannExponents α m).a (neumannExponents α m).b
        (pmeVolterraProfile α (neumannExponents α m).a (neumannExponents α m).b
          m (neumannExponents α m).A (neumannExponents α m).B) s) /
      pmeVolterraProfile α (neumannExponents α m).a (neumannExponents α m).b
        m (neumannExponents α m).A (neumannExponents α m).B 1 ^ m :=
    derivWithin_pmeVolterraProfile_one_pos hα0.le hα1 ha hb0 hb1 hm hA hB0
  rw [neumannWettingFront_def]
  dsimp only
  exact Real.rpow_pos_of_pos (div_pos (by linarith) (mul_pos (mul_pos (by linarith)
    (Real.rpow_pos_of_pos hy1 m)) hy'1)) _

/-- Left-derivative characterization of `neumannWettingFront` matching Table 1:
$\eta^* = \bigl((m+1) / (y^{m+1})'_-(1)\bigr)^{m/(m+2)}$ for $0 < \alpha < 1$ and $m > 0$. -/
theorem neumannWettingFront_eq_derivWithin {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) :
    let P := neumannExponents α m
    let y := pmeVolterraProfile α P.a P.b m P.A P.B
    neumannWettingFront α m =
      ((m + 1) / derivWithin (fun z ↦ y z ^ (m + 1)) (Iic 1) 1) ^ (m / (m + 2)) := by
  dsimp only
  let P := neumannExponents α m
  let y := pmeVolterraProfile α P.a P.b m P.A P.B
  obtain ⟨hA, hB0, hB1, ha⟩ := neumannExponents_bounds_pos hα0 hα1 hm
  have hc := isSelfSimilarConsistent_neumannExponents (α := α) (by linarith : m + 2 ≠ 0)
  have hb0 : 0 < P.b := hc.2.2 ▸ hB0
  have hb1 : P.b ≤ 1 := hc.2.2 ▸ hB1.le
  have hy1 : 0 < y 1 := pmeVolterraProfile_pos hα0.le hα1 ha hb0 hb1 hm hA hB0 1
    ⟨zero_lt_one, le_rfl⟩
  have hy_deriv := hasDerivWithinAt_pmeVolterraProfile_one hα0.le hα1 ha hb0 hb1 hm hA hB0
  have hderiv : derivWithin (fun z ↦ y z ^ (m + 1)) (Iic 1) 1 =
      (m + 1) * y 1 ^ m *
        (((P.A + P.B) * ∫ s in (0 : ℝ)..1, gAlphaOp α P.a P.b y s) / y 1 ^ m) := by
    rw [(hy_deriv.rpow_const (Or.inl hy1.ne')).derivWithin (uniqueDiffWithinAt_Iic 1),
      add_sub_cancel_right]
    ring
  rw [neumannWettingFront_def, hderiv]

/-- Canonical Robin wetting front $\eta^* = m / (y^m)'(1)$. -/
noncomputable def robinWettingFront (α m : ℝ) : ℝ :=
  let P := robinExponents α m
  let y := pmeVolterraProfile α P.a P.b m P.A P.B
  let y'1 := ((P.A + P.B) * ∫ s in (0 : ℝ)..1, gAlphaOp α P.a P.b y s) / y 1 ^ m
  m / (m * y 1 ^ (m - 1) * y'1)

/-- Definitional unfolding of `robinWettingFront`. -/
lemma robinWettingFront_def (α m : ℝ) :
    robinWettingFront α m =
      let P := robinExponents α m
      let y := pmeVolterraProfile α P.a P.b m P.A P.B
      let y'1 := ((P.A + P.B) * ∫ s in (0 : ℝ)..1, gAlphaOp α P.a P.b y s) / y 1 ^ m
      m / (m * y 1 ^ (m - 1) * y'1) :=
  rfl

/-- Strict positivity of `robinWettingFront` for $0 < \alpha < 1$ and $m > 0$. -/
theorem robinWettingFront_pos {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) :
    0 < robinWettingFront α m := by
  obtain ⟨hA, hB0, hB1, ha⟩ := robinExponents_bounds_pos hα0 hα1 hm
  have hc := isSelfSimilarConsistent_robinExponents (α := α) hm.ne'
  have hb0 : 0 < (robinExponents α m).b := hc.2.2 ▸ hB0
  have hb1 : (robinExponents α m).b ≤ 1 := hc.2.2 ▸ hB1.le
  have hy1 : 0 < pmeVolterraProfile α (robinExponents α m).a (robinExponents α m).b
      m (robinExponents α m).A (robinExponents α m).B 1 :=
    pmeVolterraProfile_pos hα0.le hα1 ha hb0 hb1 hm hA hB0 1 ⟨zero_lt_one, le_rfl⟩
  have hy'1 : 0 < ((robinExponents α m).A + (robinExponents α m).B) *
      (∫ s in (0 : ℝ)..1, gAlphaOp α (robinExponents α m).a (robinExponents α m).b
        (pmeVolterraProfile α (robinExponents α m).a (robinExponents α m).b
          m (robinExponents α m).A (robinExponents α m).B) s) /
      pmeVolterraProfile α (robinExponents α m).a (robinExponents α m).b
        m (robinExponents α m).A (robinExponents α m).B 1 ^ m :=
    derivWithin_pmeVolterraProfile_one_pos hα0.le hα1 ha hb0 hb1 hm hA hB0
  rw [robinWettingFront_def]
  dsimp only
  exact div_pos hm (mul_pos (mul_pos hm (Real.rpow_pos_of_pos hy1 _)) hy'1)

/-- Left-derivative characterization of `robinWettingFront` matching Table 1:
$\eta^* = m / (y^m)'_-(1)$ for $0 < \alpha < 1$ and $m > 0$. -/
theorem robinWettingFront_eq_derivWithin {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) :
    let P := robinExponents α m
    let y := pmeVolterraProfile α P.a P.b m P.A P.B
    robinWettingFront α m = m / derivWithin (fun z ↦ y z ^ m) (Iic 1) 1 := by
  dsimp only
  let P := robinExponents α m
  let y := pmeVolterraProfile α P.a P.b m P.A P.B
  obtain ⟨hA, hB0, hB1, ha⟩ := robinExponents_bounds_pos hα0 hα1 hm
  have hc := isSelfSimilarConsistent_robinExponents (α := α) hm.ne'
  have hb0 : 0 < P.b := hc.2.2 ▸ hB0
  have hb1 : P.b ≤ 1 := hc.2.2 ▸ hB1.le
  have hy1 : 0 < y 1 := pmeVolterraProfile_pos hα0.le hα1 ha hb0 hb1 hm hA hB0 1
    ⟨zero_lt_one, le_rfl⟩
  have hy_deriv := hasDerivWithinAt_pmeVolterraProfile_one hα0.le hα1 ha hb0 hb1 hm hA hB0
  have hderiv : derivWithin (fun z ↦ y z ^ m) (Iic 1) 1 =
      m * y 1 ^ (m - 1) *
        (((P.A + P.B) * ∫ s in (0 : ℝ)..1, gAlphaOp α P.a P.b y s) / y 1 ^ m) := by
    rw [(hy_deriv.rpow_const (Or.inl hy1.ne')).derivWithin (uniqueDiffWithinAt_Iic 1)]
    ring
  rw [robinWettingFront_def, hderiv]

/-! ### Self-Similar Profile `U` and Constructed PDE Solutions -/

/-- Compactly supported self-similar profile:
$U(\eta) = (\eta^*)^{2/m} y(1 - \eta/\eta^*)$ for $\eta \le \eta^*$, and $0$ for $\eta > \eta^*$. -/
noncomputable def selfSimilarProfileU (ηstar m : ℝ) (y : ℝ → ℝ) (η : ℝ) : ℝ :=
  if η ≤ ηstar then ηstar ^ (2 / m) * y (1 - η / ηstar) else 0

/-- Definitional unfolding of `selfSimilarProfileU`. -/
lemma selfSimilarProfileU_def (ηstar m : ℝ) (y : ℝ → ℝ) (η : ℝ) :
    selfSimilarProfileU ηstar m y η =
      if η ≤ ηstar then ηstar ^ (2 / m) * y (1 - η / ηstar) else 0 :=
  rfl

/-- Evaluation of `selfSimilarProfileU` inside the support $\eta \le \eta^*$. -/
@[simp] theorem selfSimilarProfileU_of_le {ηstar m : ℝ} {y : ℝ → ℝ} {η : ℝ} (hη : η ≤ ηstar) :
    selfSimilarProfileU ηstar m y η = ηstar ^ (2 / m) * y (1 - η / ηstar) := by
  simp [selfSimilarProfileU_def, hη]

/-- Vanishing of `selfSimilarProfileU` outside the support $\eta > \eta^*$. -/
@[simp] theorem selfSimilarProfileU_of_gt {ηstar m : ℝ} {y : ℝ → ℝ} {η : ℝ} (hη : ηstar < η) :
    selfSimilarProfileU ηstar m y η = 0 := by
  simp [selfSimilarProfileU_def, not_le.mpr hη]

/-- Nonnegativity of `selfSimilarProfileU` on $[0, \infty)$ when $\eta^* > 0$ and $y \ge 0$ on
$[0, 1]$. -/
theorem selfSimilarProfileU_nonneg {ηstar m : ℝ} {y : ℝ → ℝ}
    (hηstar : 0 < ηstar) (hy : ∀ z ∈ Icc 0 1, 0 ≤ y z) {η : ℝ} (hη : 0 ≤ η) :
    0 ≤ selfSimilarProfileU ηstar m y η := by
  rcases le_or_gt η ηstar with hle | hgt
  · rw [selfSimilarProfileU_of_le hle]
    have hz : 1 - η / ηstar ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr ((div_le_one hηstar).mpr hle), sub_le_self 1 (div_nonneg hη hηstar.le)⟩
    exact mul_nonneg (Real.rpow_nonneg hηstar.le _) (hy _ hz)
  · rw [selfSimilarProfileU_of_gt hgt]

/-- Continuity of `selfSimilarProfileU ηstar m y` on $[0, \infty)$ when $\eta^* > 0$,
$y$ is continuous on $[0, 1]$, and $y(0) = 0$. -/
theorem selfSimilarProfileU_continuousOn {ηstar m : ℝ} {y : ℝ → ℝ}
    (hηstar : 0 < ηstar) (hy_cont : ContinuousOn y (Icc 0 1)) (hy0 : y 0 = 0) :
    ContinuousOn (selfSimilarProfileU ηstar m y) (Ici 0) := by
  let U := selfSimilarProfileU ηstar m y
  have hleft : ContinuousOn U (Icc 0 ηstar) := by
    have hmap : MapsTo (fun η ↦ 1 - η / ηstar) (Icc 0 ηstar) (Icc 0 1) := fun η hη ↦
      ⟨sub_nonneg.mpr ((div_le_one hηstar).mpr hη.2),
        sub_le_self 1 (div_nonneg hη.1 hηstar.le)⟩
    have hcont : ContinuousOn (fun η ↦ ηstar ^ (2 / m) * y (1 - η / ηstar)) (Icc 0 ηstar) :=
      continuousOn_const.mul (hy_cont.comp (by fun_prop) hmap)
    exact hcont.congr fun η hη ↦ selfSimilarProfileU_of_le hη.2
  have hright : ContinuousOn U (Ici ηstar) := by
    have hzero : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ici ηstar) := continuousOn_const
    refine hzero.congr fun η hη ↦ ?_
    rcases eq_or_lt_of_le hη with rfl | hgt
    · dsimp only [U]
      rw [selfSimilarProfileU_of_le le_rfl, div_self hηstar.ne', sub_self, hy0, mul_zero]
    · dsimp only [U]
      rw [selfSimilarProfileU_of_gt hgt]
  have hunion : Icc (0 : ℝ) ηstar ∪ Ici ηstar = Ici 0 := by
    ext η
    simp only [mem_union, mem_Icc, mem_Ici]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ hηstar.le.trans h2),
      fun h ↦ (le_total η ηstar).elim (fun h1 ↦ Or.inl ⟨h, h1⟩) (fun h2 ↦ Or.inr h2)⟩
  rw [← hunion]
  intro η hη
  rcases lt_trichotomy η ηstar with hlt | heq | hgt
  · have hmem : Icc (0 : ℝ) ηstar ∈ 𝓝[Icc 0 ηstar ∪ Ici ηstar] η := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Iio ηstar, Iio_mem_nhds hlt, fun ξ ⟨h1, h2⟩ ↦
        ⟨h2.elim (fun h ↦ h.1) (fun h ↦ hηstar.le.trans h), h1.le⟩⟩
    exact (hleft η ⟨hη.elim (fun h ↦ h.1) (fun h ↦ hηstar.le.trans h),
      hlt.le⟩).mono_of_mem_nhdsWithin hmem
  · subst heq
    rw [ContinuousWithinAt, nhdsWithin_union]
    exact (hleft η ⟨hηstar.le, le_rfl⟩).tendsto.sup (hright η le_rfl).tendsto
  · have hmem : Ici ηstar ∈ 𝓝[Icc 0 ηstar ∪ Ici ηstar] η := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Ioi ηstar, Ioi_mem_nhds hgt, fun ξ ⟨h1, _⟩ ↦ h1.le⟩
    exact (hright η hgt.le).mono_of_mem_nhdsWithin hmem

/-- Dry far-field decay $U(\eta) \to 0$ as $\eta \to \infty$. -/
theorem tendsto_selfSimilarProfileU_atTop_zero (ηstar m : ℝ) (y : ℝ → ℝ) :
    Tendsto (selfSimilarProfileU ηstar m y) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop ηstar] with η hη
  exact (selfSimilarProfileU_of_gt hη).symm

/-- Constructed self-similar PDE solution $u(x, t) = t^a U(x t^{-b})$ associated to parameter
tuple `P`, wetting front `ηstar`, nonlinearity `m`, and Volterra profile `y`. -/
noncomputable def selfSimilarPmeSol (P : SelfSimilarExponents) (ηstar m : ℝ)
    (y : ℝ → ℝ) (x t : ℝ) : ℝ :=
  selfSimilarAnsatz P.a P.b (selfSimilarProfileU ηstar m y) x t

/-- Definitional unfolding of `selfSimilarPmeSol`. -/
lemma selfSimilarPmeSol_def (P : SelfSimilarExponents) (ηstar m : ℝ)
    (y : ℝ → ℝ) (x t : ℝ) :
    selfSimilarPmeSol P ηstar m y x t =
      selfSimilarAnsatz P.a P.b (selfSimilarProfileU ηstar m y) x t :=
  rfl

/-- Evaluation of `selfSimilarPmeSol` for $t \le 0$. -/
@[simp] theorem selfSimilarPmeSol_of_nonpos {P : SelfSimilarExponents} {ηstar m : ℝ}
    {y : ℝ → ℝ} {x t : ℝ} (ht : t ≤ 0) :
    selfSimilarPmeSol P ηstar m y x t = 0 := by
  rw [selfSimilarPmeSol_def, selfSimilarAnsatz_of_nonpos ht]

/-- Evaluation of `selfSimilarPmeSol` for $t > 0$. -/
@[simp] theorem selfSimilarPmeSol_of_pos {P : SelfSimilarExponents} {ηstar m : ℝ}
    {y : ℝ → ℝ} {x t : ℝ} (ht : 0 < t) :
    selfSimilarPmeSol P ηstar m y x t =
      t ^ P.a * selfSimilarProfileU ηstar m y (x * t ^ (-P.b)) := by
  rw [selfSimilarPmeSol_def, selfSimilarAnsatz_of_pos ht]

/-- Canonical constructed self-similar solution for the Dirichlet problem $u(0, t) = 1$. -/
noncomputable def dirichletPmeSol (α m : ℝ) (x t : ℝ) : ℝ :=
  let P := dirichletExponents α m
  selfSimilarPmeSol P (dirichletWettingFront α m) m
    (pmeVolterraProfile α P.a P.b m P.A P.B) x t

/-- Definitional unfolding of `dirichletPmeSol`. -/
lemma dirichletPmeSol_def (α m x t : ℝ) :
    dirichletPmeSol α m x t =
      let P := dirichletExponents α m
      selfSimilarPmeSol P (dirichletWettingFront α m) m
        (pmeVolterraProfile α P.a P.b m P.A P.B) x t :=
  rfl

/-- Canonical constructed self-similar solution for the Neumann problem
$u^m(0, t) u_x(0, t) = -1$. -/
noncomputable def neumannPmeSol (α m : ℝ) (x t : ℝ) : ℝ :=
  let P := neumannExponents α m
  selfSimilarPmeSol P (neumannWettingFront α m) m
    (pmeVolterraProfile α P.a P.b m P.A P.B) x t

/-- Definitional unfolding of `neumannPmeSol`. -/
lemma neumannPmeSol_def (α m x t : ℝ) :
    neumannPmeSol α m x t =
      let P := neumannExponents α m
      selfSimilarPmeSol P (neumannWettingFront α m) m
        (pmeVolterraProfile α P.a P.b m P.A P.B) x t :=
  rfl

/-- Canonical constructed self-similar solution for the Robin problem
$u^m(0, t) u_x(0, t) = -u(0, t)$. -/
noncomputable def robinPmeSol (α m : ℝ) (x t : ℝ) : ℝ :=
  let P := robinExponents α m
  selfSimilarPmeSol P (robinWettingFront α m) m
    (pmeVolterraProfile α P.a P.b m P.A P.B) x t

/-- Definitional unfolding of `robinPmeSol`. -/
lemma robinPmeSol_def (α m x t : ℝ) :
    robinPmeSol α m x t =
      let P := robinExponents α m
      selfSimilarPmeSol P (robinWettingFront α m) m
        (pmeVolterraProfile α P.a P.b m P.A P.B) x t :=
  rfl

/-! ### Similarity ODE for `selfSimilarProfileU` -/

private lemma erdelyiKoberIntegral_selfSimilarProfileU {α m ηstar : ℝ} {P : SelfSimilarExponents}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hm : 0 < m)
    (hb0 : 0 < P.b) (hb1 : P.b ≤ 1) (ha : 0 ≤ P.a) (hA : 0 ≤ P.A) (hB0 : 0 < P.B)
    (hηstar : 0 < ηstar) {ξ : ℝ} (hξ : ξ ∈ Icc 0 ηstar) :
    let y := pmeVolterraProfile α P.a P.b m P.A P.B
    let U := selfSimilarProfileU ηstar m y
    erdelyiKoberIntegral (-1 / P.b) P.a (1 - α) U ξ =
      ηstar ^ (2 / m) * gAlphaOp α P.a P.b y (1 - ξ / ηstar) := by
  intro y U
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB0
  let z : ℝ := 1 - ξ / ηstar
  have hz0 : 0 ≤ z := sub_nonneg.mpr ((div_le_one hηstar).mpr hξ.2)
  have hz1 : z ≤ 1 := sub_le_self 1 (div_nonneg hξ.1 hηstar.le)
  have hξ_eq : ηstar * (1 - z) = ξ := by dsimp only [z]; field_simp [hηstar.ne']; ring
  have hred := erdelyiKoberIntegral_selfSimilarProfile (C := ηstar ^ (2 / m)) (U := U)
    hα1 (by linarith : -1 < P.a) hb0 hηstar hz0 hz1 hy.continuousOn
    (fun η hη ↦ selfSimilarProfileU_of_gt hη) (fun η hη ↦ selfSimilarProfileU_of_le hη.2)
  rwa [hξ_eq] at hred

/-- Second-order similarity ODE on $(0, \eta^*)$ for `selfSimilarProfileU`: $U$ and
$I_{-1/b}^{a, 1 - \alpha} U$ are differentiable on $(0, \eta^*)$, $U \ge 0$, and
$(U^m U')' = A I_{-1/b}^{a, 1 - \alpha} U - B \eta (I_{-1/b}^{a, 1 - \alpha} U)'$. -/
theorem selfSimilarProfileU_eq_selfSimilarODE {α m ηstar η : ℝ} {P : SelfSimilarExponents}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hm : 0 < m)
    (hP : IsSelfSimilarConsistent α m P)
    (hA : 0 ≤ P.A) (hB0 : 0 < P.B) (hB1 : P.B ≤ 1) (ha : 0 ≤ P.a)
    (hηstar : 0 < ηstar) (hη : η ∈ Ioo 0 ηstar) :
    HasDerivAt (selfSimilarProfileU ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B))
      (-(ηstar ^ (2 / m - 1)) *
        deriv (pmeVolterraProfile α P.a P.b m P.A P.B) (1 - η / ηstar)) η ∧
    0 ≤ selfSimilarProfileU ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B) η ∧
    HasDerivAt (erdelyiKoberIntegral (-1 / P.b) P.a (1 - α)
      (selfSimilarProfileU ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B)))
      (-(ηstar ^ (2 / m - 1)) *
        deriv (gAlphaOp α P.a P.b (pmeVolterraProfile α P.a P.b m P.A P.B)) (1 - η / ηstar)) η ∧
    HasDerivAt (fun ξ ↦
        selfSimilarProfileU ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B) ξ ^ m *
          deriv (selfSimilarProfileU ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B)) ξ)
      (P.A * erdelyiKoberIntegral (-1 / P.b) P.a (1 - α)
          (selfSimilarProfileU ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B)) η -
        P.B * η * deriv (erdelyiKoberIntegral (-1 / P.b) P.a (1 - α)
          (selfSimilarProfileU ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B))) η) η := by
  let y := pmeVolterraProfile α P.a P.b m P.A P.B
  let U := selfSimilarProfileU ηstar m y
  have hb0 : 0 < P.b := hP.2.2 ▸ hB0
  have hb1 : P.b ≤ 1 := hP.2.2 ▸ hB1
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB0
  have hC_pow : ηstar ^ (2 / m) * ηstar⁻¹ = ηstar ^ (2 / m - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hηstar, sub_eq_add_neg]
  have hU_deriv : ∀ ξ ∈ Ioo 0 ηstar,
      HasDerivAt U (-(ηstar ^ (2 / m - 1)) * deriv y (1 - ξ / ηstar)) ξ := by
    intro ξ hξ
    have hz : 1 - ξ / ηstar ∈ Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.mpr ((div_lt_one hηstar).mpr hξ.2), sub_lt_self 1 (div_pos hξ.1 hηstar)⟩
    have hdy := hasDerivAt_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB0 hz
    have hdy_eq : deriv y (1 - ξ / ηstar) =
        ((P.B * (1 - (1 - ξ / ηstar)) * gAlphaOp α P.a P.b y (1 - ξ / ηstar) +
          (P.A + P.B) * ∫ s in (0 : ℝ)..(1 - ξ / ηstar), gAlphaOp α P.a P.b y s) /
            y (1 - ξ / ηstar) ^ m) :=
      hdy.deriv
    have haff : HasDerivAt (fun x : ℝ ↦ 1 - x / ηstar) (-ηstar⁻¹) ξ :=
      ((hasDerivAt_const ξ 1).sub ((hasDerivAt_id ξ).div_const ηstar)).congr_deriv
        (by ring)
    have hcomp := (hdy.comp ξ haff).const_mul (ηstar ^ (2 / m))
    refine (hcomp.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [← hdy_eq]
      calc ηstar ^ (2 / m) * (deriv y (1 - ξ / ηstar) * -ηstar⁻¹)
          = -(ηstar ^ (2 / m) * ηstar⁻¹) * deriv y (1 - ξ / ηstar) := by ring
        _ = -(ηstar ^ (2 / m - 1)) * deriv y (1 - ξ / ηstar) := by rw [hC_pow]
    · filter_upwards [Ioo_mem_nhds hξ.1 hξ.2] with x hx
      exact selfSimilarProfileU_of_le hx.2.le
  have hU_nn : 0 ≤ U η := selfSimilarProfileU_nonneg hηstar (fun w hw ↦ hy.nonneg hw) hη.1.le
  have hzη : 1 - η / ηstar ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one hηstar).mpr hη.2), sub_lt_self 1 (div_pos hη.1 hηstar)⟩
  have hG_diff := differentiableAt_gAlphaOp_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB0 hzη
  have haffη : HasDerivAt (fun x : ℝ ↦ 1 - x / ηstar) (-ηstar⁻¹) η :=
    ((hasDerivAt_const η 1).sub ((hasDerivAt_id η).div_const ηstar)).congr_deriv (by ring)
  have hEK_deriv : HasDerivAt (erdelyiKoberIntegral (-1 / P.b) P.a (1 - α) U)
      (-(ηstar ^ (2 / m - 1)) * deriv (gAlphaOp α P.a P.b y) (1 - η / ηstar)) η := by
    have hcomp := (hG_diff.hasDerivAt.comp η haffη).const_mul (ηstar ^ (2 / m))
    refine (hcomp.congr_deriv ?_).congr_of_eventuallyEq ?_
    · calc ηstar ^ (2 / m) * (deriv (gAlphaOp α P.a P.b y) (1 - η / ηstar) * -ηstar⁻¹)
          = -(ηstar ^ (2 / m) * ηstar⁻¹) * deriv (gAlphaOp α P.a P.b y) (1 - η / ηstar) := by
            ring
        _ = -(ηstar ^ (2 / m - 1)) * deriv (gAlphaOp α P.a P.b y) (1 - η / ηstar) := by
            rw [hC_pow]
    · filter_upwards [Ioo_mem_nhds hη.1 hη.2] with x hx
      exact erdelyiKoberIntegral_selfSimilarProfileU hα0 hα1 hm hb0 hb1 ha hA hB0 hηstar
        ⟨hx.1.le, hx.2.le⟩
  have hflux_y := hasDerivAt_flux_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB0 hzη
  have hflux_comp := (hflux_y.comp η haffη).const_mul (-(ηstar ^ (2 / m + 1)))
  have hC_mul_inv : -(ηstar ^ (2 / m + 1)) * (-ηstar⁻¹) = ηstar ^ (2 / m) := by
    rw [← Real.rpow_neg_one]
    calc -(ηstar ^ (2 / m + 1)) * -(ηstar ^ (-1 : ℝ))
        = ηstar ^ (2 / m + 1) * ηstar ^ (-1 : ℝ) := by ring
      _ = ηstar ^ (2 / m + 1 + -1) := (Real.rpow_add hηstar _ _).symm
      _ = ηstar ^ (2 / m) := by ring_nf
  have hflux_eq : ∀ ξ ∈ Ioo 0 ηstar,
      U ξ ^ m * deriv U ξ =
        -(ηstar ^ (2 / m + 1)) * (y (1 - ξ / ηstar) ^ m * deriv y (1 - ξ / ηstar)) := by
    intro ξ hξ
    have hz : 1 - ξ / ηstar ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr ((div_le_one hηstar).mpr hξ.2.le),
        sub_le_self 1 (div_nonneg hξ.1.le hηstar.le)⟩
    have hUξ : U ξ = ηstar ^ (2 / m) * y (1 - ξ / ηstar) :=
      selfSimilarProfileU_of_le hξ.2.le
    have hpow_m : U ξ ^ m = ηstar ^ (2 : ℝ) * y (1 - ξ / ηstar) ^ m := by
      rw [hUξ, Real.mul_rpow (Real.rpow_nonneg hηstar.le _) (hy.nonneg hz),
        ← Real.rpow_mul hηstar.le, show (2 / m) * m = 2 by (field_simp [hm.ne'])]
    have hpow_exp : ηstar ^ (2 : ℝ) * ηstar ^ (2 / m - 1) = ηstar ^ (2 / m + 1) := by
      rw [← Real.rpow_add hηstar]; congr 1; ring
    rw [hpow_m, (hU_deriv ξ hξ).deriv]
    calc (ηstar ^ (2 : ℝ) * y (1 - ξ / ηstar) ^ m) *
          (-(ηstar ^ (2 / m - 1)) * deriv y (1 - ξ / ηstar))
        = -(ηstar ^ (2 : ℝ) * ηstar ^ (2 / m - 1)) *
            (y (1 - ξ / ηstar) ^ m * deriv y (1 - ξ / ηstar)) := by ring
      _ = -(ηstar ^ (2 / m + 1)) * (y (1 - ξ / ηstar) ^ m * deriv y (1 - ξ / ηstar)) := by
          rw [hpow_exp]
  have hODE_deriv : HasDerivAt (fun ξ ↦ U ξ ^ m * deriv U ξ)
      (P.A * erdelyiKoberIntegral (-1 / P.b) P.a (1 - α) U η -
        P.B * η * deriv (erdelyiKoberIntegral (-1 / P.b) P.a (1 - α) U) η) η := by
    refine (hflux_comp.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [erdelyiKoberIntegral_selfSimilarProfileU hα0 hα1 hm hb0 hb1 ha hA hB0 hηstar
        ⟨hη.1.le, hη.2.le⟩, hEK_deriv.deriv]
      have h1z : 1 - (1 - η / ηstar) = η / ηstar := by ring
      have hB_eq : P.B * η * (-(ηstar ^ (2 / m - 1))) = -(P.B * (η / ηstar) * ηstar ^ (2 / m)) := by
        calc P.B * η * (-(ηstar ^ (2 / m - 1)))
            = -(P.B * (η / ηstar) * (ηstar * ηstar ^ (2 / m - 1))) := by
              field_simp [hηstar.ne']
          _ = -(P.B * (η / ηstar) * (ηstar ^ (1 : ℝ) * ηstar ^ (2 / m - 1))) := by
              rw [Real.rpow_one]
          _ = -(P.B * (η / ηstar) * ηstar ^ (2 / m)) := by
              rw [← Real.rpow_add hηstar]; ring_nf
      calc -(ηstar ^ (2 / m + 1)) * ((P.A * gAlphaOp α P.a P.b y (1 - η / ηstar) +
              P.B * (1 - (1 - η / ηstar)) *
                deriv (gAlphaOp α P.a P.b y) (1 - η / ηstar)) * -ηstar⁻¹)
          = (-(ηstar ^ (2 / m + 1)) * -ηstar⁻¹) *
              (P.A * gAlphaOp α P.a P.b y (1 - η / ηstar) +
                P.B * (η / ηstar) * deriv (gAlphaOp α P.a P.b y) (1 - η / ηstar)) := by
            rw [h1z]; ring
        _ = ηstar ^ (2 / m) * (P.A * gAlphaOp α P.a P.b y (1 - η / ηstar) +
              P.B * (η / ηstar) * deriv (gAlphaOp α P.a P.b y) (1 - η / ηstar)) := by
            rw [hC_mul_inv]
        _ = P.A * (ηstar ^ (2 / m) * gAlphaOp α P.a P.b y (1 - η / ηstar)) -
              P.B * η * (-(ηstar ^ (2 / m - 1)) *
                deriv (gAlphaOp α P.a P.b y) (1 - η / ηstar)) := by
            rw [← mul_assoc (P.B * η), hB_eq]; ring
    · filter_upwards [Ioo_mem_nhds hη.1 hη.2] with ξ hξ
      exact hflux_eq ξ hξ
  exact ⟨hU_deriv η hη, hU_nn, hEK_deriv, hODE_deriv⟩

/-! ### Theorem 1 -/

private lemma continuous_selfSimilarPmeSol_time {α m ηstar x : ℝ} {P : SelfSimilarExponents}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hm : 0 < m)
    (hP : IsSelfSimilarConsistent α m P)
    (hA : 0 ≤ P.A) (hB0 : 0 < P.B) (hB1 : P.B ≤ 1) (ha : 0 ≤ P.a)
    (hηstar : 0 < ηstar) (hx : 0 < x) :
    Continuous (fun s ↦ selfSimilarPmeSol P ηstar m
      (pmeVolterraProfile α P.a P.b m P.A P.B) x s) := by
  let y := pmeVolterraProfile α P.a P.b m P.A P.B
  let U := selfSimilarProfileU ηstar m y
  let u := selfSimilarPmeSol P ηstar m y
  have hb0 : 0 < P.b := hP.2.2 ▸ hB0
  have hb1 : P.b ≤ 1 := hP.2.2 ▸ hB1
  let T_lim : ℝ := (x / ηstar) ^ (1 / P.b)
  have hT_pos : 0 < T_lim := Real.rpow_pos_of_pos (div_pos hx hηstar) _
  have hcont_lt : ContinuousOn (fun s ↦ u x s) (Iio T_lim) := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun s hs ↦ ?_
    rcases le_or_gt s 0 with hs0 | hs0
    · exact selfSimilarPmeSol_of_nonpos hs0
    · have hsb_lt : s ^ P.b < x / ηstar := by
        have hpow := Real.rpow_lt_rpow hs0.le hs hb0
        dsimp only [T_lim] at hpow
        rwa [← Real.rpow_mul (div_pos hx hηstar).le, one_div_mul_cancel hb0.ne',
          Real.rpow_one] at hpow
      have hgt : ηstar < x * s ^ (-P.b) := by
        rw [Real.rpow_neg hs0.le, ← div_eq_mul_inv]
        exact (lt_div_iff₀ (Real.rpow_pos_of_pos hs0 P.b)).mpr
          (by nlinarith [(lt_div_iff₀ hηstar).mp hsb_lt])
      dsimp only [u]
      rw [selfSimilarPmeSol_of_pos hs0, selfSimilarProfileU_of_gt hgt, mul_zero]
  have hy_cont : ContinuousOn y (Icc 0 1) :=
    (isPowerVolterraSolOn_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB0).continuousOn
  have hU_cont : ContinuousOn U (Ici 0) :=
    selfSimilarProfileU_continuousOn hηstar hy_cont (pmeVolterraProfile_zero α P.a P.b m P.A P.B)
  have hcont_gt : ContinuousOn (fun s ↦ u x s) (Ioi 0) := by
    have hpow : ContinuousOn (fun s : ℝ ↦ s ^ P.a) (Ioi 0) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne'
    have harg : ContinuousOn (fun s : ℝ ↦ x * s ^ (-P.b)) (Ioi 0) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne')
    have hmap : MapsTo (fun s : ℝ ↦ x * s ^ (-P.b)) (Ioi 0) (Ici 0) := fun s hs ↦
      mul_nonneg hx.le (Real.rpow_nonneg (mem_Ioi.mp hs).le _)
    exact (hpow.mul (hU_cont.comp harg hmap)).congr fun s hs ↦ selfSimilarPmeSol_of_pos hs
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_or_ge s T_lim with hs | hs
  · exact hcont_lt.continuousAt (isOpen_Iio.mem_nhds hs)
  · exact hcont_gt.continuousAt (isOpen_Ioi.mem_nhds (hT_pos.trans_le hs))

private lemma isFractionalPmeSolAt_selfSimilarPmeSol {α m ηstar x t : ℝ} {P : SelfSimilarExponents}
    (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m)
    (hP : IsSelfSimilarConsistent α m P)
    (hA : 0 ≤ P.A) (hB0 : 0 < P.B) (hB1 : P.B ≤ 1) (ha : 0 ≤ P.a)
    (hηstar : 0 < ηstar) (hx : 0 < x) (ht : 0 < t) (hne : x ≠ ηstar * t ^ P.b) :
    IsFractionalPmeSolAt α m
      (selfSimilarPmeSol P ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B)) x t := by
  let y := pmeVolterraProfile α P.a P.b m P.A P.B
  let U := selfSimilarProfileU ηstar m y
  let u := selfSimilarPmeSol P ηstar m y
  have hb0 : 0 < P.b := hP.2.2 ▸ hB0
  have htb_pos : 0 < t ^ P.b := Real.rpow_pos_of_pos ht P.b
  have hrl_int : ∀ᶠ τ in 𝓝 t, RiemannLiouvilleIntegrable (1 - α) 0 (fun s ↦ u x s) τ :=
    Eventually.of_forall fun τ ↦
      (continuous_selfSimilarPmeSol_time hα0.le hα1 hm hP hA hB0 hB1 ha hηstar
        hx).continuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hα1)
  rw [isFractionalPmeSolAt_iff]
  rcases lt_or_gt_of_ne hne with hx_lt | hx_gt
  · let η : ℝ := x * t ^ (-P.b)
    have hη_mem : η ∈ Ioo 0 ηstar := by
      refine ⟨mul_pos hx (Real.rpow_pos_of_pos ht _), ?_⟩
      dsimp only [η]
      rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
      exact (div_lt_iff₀ htb_pos).mpr hx_lt
    have hODE (ξ : ℝ) (hξ : ξ ∈ Ioo 0 ηstar) :=
      selfSimilarProfileU_eq_selfSimilarODE hα0.le hα1 hm hP hA hB0 hB1 ha hηstar hξ
    have hODE_η := hODE η hη_mem
    have hU_nn : ∀ᶠ η' in 𝓝 η, 0 ≤ U η' := by
      filter_upwards [Ioo_mem_nhds hη_mem.1 hη_mem.2] with η' hη'
      exact (hODE η' hη').2.1
    have hcont_aff : ContinuousAt (fun ξ : ℝ ↦ ξ * t ^ (-P.b)) x :=
      continuousAt_id.mul continuousAt_const
    have hU_deriv_ev : ∀ᶠ ξ in 𝓝 x,
        HasDerivAt U (deriv U (ξ * t ^ (-P.b))) (ξ * t ^ (-P.b)) := by
      filter_upwards [hcont_aff.tendsto.eventually (Ioo_mem_nhds hη_mem.1 hη_mem.2)] with ξ hξ
      exact (hODE _ hξ).1.differentiableAt.hasDerivAt
    have hu_nn_diff_ev : ∀ᶠ ξ in 𝓝 x,
        0 ≤ u ξ t ∧ DifferentiableAt ℝ (fun ζ ↦ u ζ t) ξ := by
      filter_upwards [hcont_aff.tendsto.eventually (Ioo_mem_nhds hη_mem.1 hη_mem.2)] with ξ hξ
      refine ⟨?_, ?_⟩
      · dsimp only [u]; rw [selfSimilarPmeSol_of_pos ht]
        exact mul_nonneg (Real.rpow_nonneg ht.le _) (hODE _ hξ).2.1
      · have hd_aff : HasDerivAt (fun ζ : ℝ ↦ ζ * t ^ (-P.b)) (1 * t ^ (-P.b)) ξ :=
          (hasDerivAt_id ξ).mul_const (t ^ (-P.b))
        have hcomp := (((hODE _ hξ).1.differentiableAt.hasDerivAt).comp ξ hd_aff).const_mul
          (t ^ P.a)
        exact (hcomp.congr_of_eventuallyEq
          (Eventually.of_forall fun ζ ↦ selfSimilarPmeSol_of_pos ht)).differentiableAt
    have hd_flux : HasDerivAt (fun ξ ↦ u ξ t ^ m * deriv (fun ζ ↦ u ζ t) ξ)
        (t ^ (P.a * (m + 1) - 2 * P.b) *
          (P.A * erdelyiKoberIntegral (-1 / P.b) P.a (1 - α) U η -
            P.B * η * deriv (erdelyiKoberIntegral (-1 / P.b) P.a (1 - α) U) η)) x := by
      simpa only [u, selfSimilarPmeSol_def] using
        hasDerivAt_flux_selfSimilarAnsatz ht hU_nn hU_deriv_ev hODE_η.2.2.2
    have hrhs := hd_flux.deriv
    let E := erdelyiKoberIntegral (-1 / P.b) P.a (1 - α) U
    have hd_pow : HasDerivAt (fun τ : ℝ ↦ τ ^ (P.a - α + 1))
        ((P.a - α + 1) * t ^ (P.a - α)) t := by
      have hd := Real.hasDerivAt_rpow_const (p := P.a - α + 1) (Or.inl ht.ne')
      simpa only [add_sub_cancel_right] using hd
    have hd_arg : HasDerivAt (fun τ : ℝ ↦ x * τ ^ (-P.b))
        (x * (-P.b * t ^ (-P.b - 1))) t :=
      (Real.hasDerivAt_rpow_const (p := -P.b) (Or.inl ht.ne')).const_mul x
    have hE_d : HasDerivAt (fun ξ ↦ E ξ) (deriv E η) η :=
      hODE_η.2.2.1.differentiableAt.hasDerivAt
    have hd_E : HasDerivAt (E ∘ fun τ ↦ x * τ ^ (-P.b))
        (deriv E η * (x * (-P.b * t ^ (-P.b - 1)))) t :=
      hE_d.comp t hd_arg
    have hd_prod : HasDerivAt (fun τ ↦ τ ^ (P.a - α + 1) * E (x * τ ^ (-P.b)))
        ((P.a - α + 1) * t ^ (P.a - α) * E η +
          t ^ (P.a - α + 1) * (deriv E η * (x * (-P.b * t ^ (-P.b - 1))))) t :=
      hd_pow.mul hd_E
    have hev_rl : riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ u x s) =ᶠ[𝓝 t]
        fun τ ↦ τ ^ (P.a - α + 1) * E (x * τ ^ (-P.b)) := by
      filter_upwards [Ioi_mem_nhds ht] with τ hτ
      simpa only [u, selfSimilarPmeSol_def] using
        riemannLiouvilleIntegral_selfSimilarProfile hb0 (mem_Ioi.mp hτ)
    have hd_rl := hd_prod.congr_of_eventuallyEq hev_rl
    have hlhs : riemannLiouvilleDeriv α 0 (fun s ↦ u x s) t =
        (P.a - α + 1) * t ^ (P.a - α) * E η +
          t ^ (P.a - α + 1) * (deriv E η * (x * (-P.b * t ^ (-P.b - 1)))) := by
      rw [riemannLiouvilleDeriv_def]
      exact hd_rl.deriv
    have hexp1 : t ^ (P.a - α + 1) * t ^ (-P.b - 1) = t ^ (P.a - α) * t ^ (-P.b) := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
    have hexp2 : P.a * (m + 1) - 2 * P.b = P.a - α := by
      linarith [hP.1]
    have hA_eq : P.a - α + 1 = P.A := by linarith [hP.2.1]
    have hB_eq : P.b = P.B := hP.2.2.symm
    refine ⟨hrl_int, hd_rl.differentiableAt, hu_nn_diff_ev, hd_flux.differentiableAt, ?_⟩
    rw [hlhs, hrhs, hexp2]
    calc (P.a - α + 1) * t ^ (P.a - α) * E η +
          t ^ (P.a - α + 1) * (deriv E η * (x * (-P.b * t ^ (-P.b - 1))))
        = P.A * t ^ (P.a - α) * E η -
            P.B * x * (t ^ (P.a - α + 1) * t ^ (-P.b - 1)) * deriv E η := by
          rw [hA_eq, hB_eq]; ring
      _ = P.A * t ^ (P.a - α) * E η -
            P.B * x * (t ^ (P.a - α) * t ^ (-P.b)) * deriv E η := by rw [hexp1]
      _ = t ^ (P.a - α) * (P.A * E η - P.B * η * deriv E η) := by dsimp only [η]; ring
  · let Sx : Set ℝ := Ioi (ηstar * t ^ P.b)
    have hSx_mem : Sx ∈ 𝓝 x := isOpen_Ioi.mem_nhds hx_gt
    have hzero_on : ∀ ξ ∈ Sx, u ξ t = 0 := fun ξ hξ ↦ by
      have hgt : ηstar < ξ * t ^ (-P.b) := by
        rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
        exact (lt_div_iff₀ htb_pos).mpr hξ
      simp only [u, selfSimilarPmeSol_of_pos ht]
      rw [selfSimilarProfileU_of_gt hgt, mul_zero]
    have hu_nn_diff_ev : ∀ᶠ ξ in 𝓝 x,
        0 ≤ u ξ t ∧ DifferentiableAt ℝ (fun ζ ↦ u ζ t) ξ := by
      filter_upwards [hSx_mem] with ξ hξ
      have hev : (fun ζ ↦ u ζ t) =ᶠ[𝓝 ξ] 0 := by
        filter_upwards [isOpen_Ioi.mem_nhds hξ] with ζ hζ
        exact hzero_on ζ hζ
      exact ⟨(hzero_on ξ hξ).symm.le,
        ((hasDerivAt_const ξ 0).congr_of_eventuallyEq hev).differentiableAt⟩
    have hrhs_ev : (fun ξ ↦ u ξ t ^ m * deriv (fun ζ ↦ u ζ t) ξ) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hSx_mem] with ξ hξ
      have hdz : deriv (fun ζ ↦ u ζ t) ξ = 0 := by
        have hev : (fun ζ ↦ u ζ t) =ᶠ[𝓝 ξ] 0 := by
          filter_upwards [isOpen_Ioi.mem_nhds hξ] with ζ hζ
          exact hzero_on ζ hζ
        exact ((hasDerivAt_const ξ 0).congr_of_eventuallyEq hev).deriv
      rw [hzero_on ξ hξ, hdz, mul_zero]; rfl
    have hd_rhs0 := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hrhs_ev
    have hrhs : deriv (fun ξ ↦ u ξ t ^ m * deriv (fun ζ ↦ u ζ t) ξ) x = 0 := hd_rhs0.deriv
    let T_lim : ℝ := (x / ηstar) ^ (1 / P.b)
    have ht_lt_lim : t < T_lim := by
      have htb_lt : t ^ P.b < x / ηstar := (lt_div_iff₀ hηstar).mpr (by linarith)
      have hpow := Real.rpow_lt_rpow htb_pos.le htb_lt (one_div_pos.mpr hb0)
      simpa only [← Real.rpow_mul ht.le, mul_one_div_cancel hb0.ne', Real.rpow_one] using hpow
    have hlhs_ev : riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ u x s) =ᶠ[𝓝 t] 0 := by
      filter_upwards [Ioo_mem_nhds ht ht_lt_lim] with τ hτ
      have hcongr : EqOn (fun s ↦ u x s) 0 (Ioo 0 τ) := fun s hs ↦ by
        have hs_lt_lim : s < T_lim := hs.2.trans hτ.2
        have hsb_lt : s ^ P.b < x / ηstar := by
          have hpow := Real.rpow_lt_rpow hs.1.le hs_lt_lim hb0
          dsimp only [T_lim] at hpow
          rwa [← Real.rpow_mul (div_pos hx hηstar).le, one_div_mul_cancel hb0.ne',
            Real.rpow_one] at hpow
        have hgt : ηstar < x * s ^ (-P.b) := by
          rw [Real.rpow_neg hs.1.le, ← div_eq_mul_inv]
          exact (lt_div_iff₀ (Real.rpow_pos_of_pos hs.1 P.b)).mpr
            (by nlinarith [(lt_div_iff₀ hηstar).mp hsb_lt])
        simp only [u, selfSimilarPmeSol_of_pos hs.1, Pi.zero_apply]
        rw [selfSimilarProfileU_of_gt hgt, mul_zero]
      rw [riemannLiouvilleIntegral_congr hcongr, riemannLiouvilleIntegral_zero]; rfl
    have hd_lhs0 := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hlhs_ev
    have hlhs : riemannLiouvilleDeriv α 0 (fun s ↦ u x s) t = 0 := by
      rw [riemannLiouvilleDeriv_def]
      exact hd_lhs0.deriv
    refine ⟨hrl_int, hd_lhs0.differentiableAt, hu_nn_diff_ev, hd_rhs0.differentiableAt, ?_⟩
    rw [hlhs, hrhs]

private lemma pmeVolterraProfile_global_bounds {α a b m A B : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hm : 0 < m) (hA : 0 ≤ A) (hB : 0 < B) :
    ∃ c_lo > 0, ∃ c_hi > 0, ∀ z ∈ Icc (0 : ℝ) 1,
      c_lo * z ^ ((2 - α) / m) ≤ pmeVolterraProfile α a b m A B z ∧
        pmeVolterraProfile α a b m A B z ≤ c_hi * z ^ ((2 - α) / m) := by
  let y := pmeVolterraProfile α a b m A B
  let p : ℝ := (2 - α) / m
  have hp : 0 < p := div_pos (by linarith) hm
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB
  have hy_mono : MonotoneOn y (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hy.continuousOn ?_ ?_
    · intro z hz
      rw [interior_Icc] at hz
      exact (hasDerivAt_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB
        hz).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      exact (deriv_pmeVolterraProfile_pos hα0 hα1 ha hb0 hb1 hm hA hB hz).le
  let c_half : ℝ :=
    (powerVolterraBetaConst (pmeKernelLowerPaper α a b m B (1 / 2)) (1 - α) m) ^ (1 / m)
  have hc_half : 0 < c_half := Real.rpow_pos_of_pos (powerVolterraBetaConst_pos
    (pmeKernelLowerPaper_pos hα1 hm hB (by norm_num)) (sub_nonneg.mpr hα1.le) hm) _
  let c_lo : ℝ := c_half * (1 / 2 : ℝ) ^ p
  have hc_lo : 0 < c_lo := mul_pos hc_half (Real.rpow_pos_of_pos (by norm_num) _)
  let c_hi : ℝ :=
    (powerVolterraBetaConst (pmeKernelUpperUnif α b m A B) (1 - α) m) ^ (1 / m)
  have hc_hi : 0 < c_hi := Real.rpow_pos_of_pos (powerVolterraBetaConst_pos
    (pmeKernelUpperUnif_pos hα1 hm (by linarith)) (sub_nonneg.mpr hα1.le) hm) _
  refine ⟨c_lo, hc_lo, c_hi, hc_hi, fun z hz ↦ ⟨?_, ?_⟩⟩
  · rcases le_or_gt z (1 / 2) with hz_le | hz_gt
    · have hbd := (pmeVolterraProfile_bounds_on_Icc hα0 hα1 ha hb0 hb1 hm hA hB (1 / 2)
        ⟨by norm_num, by norm_num⟩ z ⟨hz.1, hz_le⟩).1
      have hhalf : (1 / 2 : ℝ) ^ p ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hp.le
      have hc_le : c_lo ≤ c_half := mul_le_of_le_one_right hc_half.le hhalf
      exact (mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg hz.1 _)).trans hbd
    · have hbd_half := (pmeVolterraProfile_bounds_on_Icc hα0 hα1 ha hb0 hb1 hm hA hB (1 / 2)
        ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, le_rfl⟩).1
      have hzp : z ^ p ≤ 1 := Real.rpow_le_one hz.1 hz.2 hp.le
      calc c_lo * z ^ p ≤ c_lo * 1 := mul_le_mul_of_nonneg_left hzp hc_lo.le
        _ = c_half * (1 / 2 : ℝ) ^ p := mul_one _
        _ ≤ y (1 / 2) := hbd_half
        _ ≤ y z := hy_mono ⟨by norm_num, by norm_num⟩ hz hz_gt.le
  · exact pmeVolterraProfile_le_unif hα0 hα1 ha hb0 hb1 hm hA hB z hz

private lemma selfSimilarPmeSol_global_bounds {α m ηstar : ℝ} {P : SelfSimilarExponents}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hm : 0 < m)
    (hb0 : 0 < P.b) (hb1 : P.b ≤ 1) (ha : 0 ≤ P.a) (hA : 0 ≤ P.A) (hB0 : 0 < P.B)
    (hηstar : 0 < ηstar) :
    ∃ U_minus > 0, ∃ U_plus > 0, ∀ t > 0, ∀ x, 0 ≤ x → x ≤ ηstar * t ^ P.b →
      U_minus * t ^ P.a * (1 - x / (ηstar * t ^ P.b)) ^ ((2 - α) / m) ≤
        selfSimilarPmeSol P ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B) x t ∧
      selfSimilarPmeSol P ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B) x t ≤
        U_plus * t ^ P.a * (1 - x / (ηstar * t ^ P.b)) ^ ((2 - α) / m) := by
  obtain ⟨c_lo, hc_lo, c_hi, hc_hi, hbd⟩ :=
    pmeVolterraProfile_global_bounds hα0 hα1 ha hb0 hb1 hm hA hB0
  have hC : 0 < ηstar ^ (2 / m) := Real.rpow_pos_of_pos hηstar _
  refine ⟨ηstar ^ (2 / m) * c_lo, mul_pos hC hc_lo, ηstar ^ (2 / m) * c_hi,
    mul_pos hC hc_hi, fun t ht x hx0 hx_le ↦ ?_⟩
  have htb : 0 < t ^ P.b := Real.rpow_pos_of_pos ht P.b
  have hta : 0 ≤ t ^ P.a := (Real.rpow_pos_of_pos ht P.a).le
  have hη_le : x * t ^ (-P.b) ≤ ηstar := by
    rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
    exact (div_le_iff₀ htb).mpr hx_le
  have hη_nn : 0 ≤ x * t ^ (-P.b) := mul_nonneg hx0 (Real.rpow_pos_of_pos ht _).le
  have hz_eq : 1 - x * t ^ (-P.b) / ηstar = 1 - x / (ηstar * t ^ P.b) := by
    rw [Real.rpow_neg ht.le]; field_simp [hηstar.ne', htb.ne']
  have hz_mem : 1 - x / (ηstar * t ^ P.b) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one (mul_pos hηstar htb)).mpr hx_le),
      sub_le_self 1 (div_nonneg hx0 (mul_pos hηstar htb).le)⟩
  obtain ⟨hlo, hhi⟩ := hbd _ hz_mem
  rw [selfSimilarPmeSol_of_pos ht, selfSimilarProfileU_of_le hη_le, hz_eq]
  constructor
  · calc (ηstar ^ (2 / m) * c_lo) * t ^ P.a * (1 - x / (ηstar * t ^ P.b)) ^ ((2 - α) / m)
        = t ^ P.a * (ηstar ^ (2 / m) * (c_lo * (1 - x / (ηstar * t ^ P.b)) ^ ((2 - α) / m))) := by
          ring
      _ ≤ t ^ P.a * (ηstar ^ (2 / m) *
            pmeVolterraProfile α P.a P.b m P.A P.B (1 - x / (ηstar * t ^ P.b))) := by
          gcongr
  · calc t ^ P.a * (ηstar ^ (2 / m) *
            pmeVolterraProfile α P.a P.b m P.A P.B (1 - x / (ηstar * t ^ P.b)))
        ≤ t ^ P.a * (ηstar ^ (2 / m) * (c_hi * (1 - x / (ηstar * t ^ P.b)) ^ ((2 - α) / m))) := by
          gcongr
      _ = (ηstar ^ (2 / m) * c_hi) * t ^ P.a * (1 - x / (ηstar * t ^ P.b)) ^ ((2 - α) / m) := by
          ring

/-- Self-similar PDE existence and power-law bounds: for $0 < \alpha < 1$, $m > 0$, a consistent
parameter tuple `P` with $A \ge 0$, $0 < B \le 1$, $a \ge 0$, and any $\eta^* > 0$, the constructed
function `selfSimilarPmeSol P ηstar m (pmeVolterraProfile ...)` satisfies vanishing initial and
far-field conditions, solves the time-fractional porous medium PDE pointwise at every $(x, t)$ off
the free boundary $x = \eta^* t^b$, and satisfies two-sided power-law bounds with temporal factor
$t^a$. -/
theorem theorem1_selfSimilar_fractionalPme {α m ηstar : ℝ} {P : SelfSimilarExponents}
    (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m)
    (hP : IsSelfSimilarConsistent α m P)
    (hA : 0 ≤ P.A) (hB0 : 0 < P.B) (hB1 : P.B ≤ 1) (ha : 0 ≤ P.a)
    (hηstar : 0 < ηstar) :
    VanishingFarFieldAndIC
      (selfSimilarPmeSol P ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B)) ∧
    (∀ x t, 0 < x → 0 < t → x ≠ ηstar * t ^ P.b →
      IsFractionalPmeSolAt α m
        (selfSimilarPmeSol P ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B)) x t) ∧
    (∃ U_minus > 0, ∃ U_plus > 0, ∀ t > 0, ∀ x, 0 ≤ x → x ≤ ηstar * t ^ P.b →
      U_minus * t ^ P.a * (1 - x / (ηstar * t ^ P.b)) ^ ((2 - α) / m) ≤
        selfSimilarPmeSol P ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B) x t ∧
      selfSimilarPmeSol P ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B) x t ≤
        U_plus * t ^ P.a * (1 - x / (ηstar * t ^ P.b)) ^ ((2 - α) / m)) := by
  have hb0 : 0 < P.b := hP.2.2 ▸ hB0
  have hb1 : P.b ≤ 1 := hP.2.2 ▸ hB1
  refine ⟨?_, ?_, ?_⟩
  · have hu_eq : selfSimilarPmeSol P ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B) =
        selfSimilarAnsatz P.a P.b
          (selfSimilarProfileU ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B)) := by
      ext x t
      exact selfSimilarPmeSol_def P ηstar m _ x t
    rw [hu_eq]
    exact vanishingFarFieldAndIC_selfSimilarAnsatz ha hb0
      (tendsto_selfSimilarProfileU_atTop_zero ηstar m _)
  · exact fun x t hx ht hne ↦ isFractionalPmeSolAt_selfSimilarPmeSol hα0 hα1 hm hP
      hA hB0 hB1 ha hηstar hx ht hne
  · exact selfSimilarPmeSol_global_bounds hα0.le hα1 hm hb0 hb1 ha hA hB0 hηstar

/-- Right-hand differentiability of `selfSimilarProfileU ηstar m y` at $\eta = 0$ when
$\eta^* > 0$ and $y$ has left derivative `y'1` at $z = 1$. -/
theorem hasDerivWithinAt_selfSimilarProfileU_zero {ηstar m y'1 : ℝ} {y : ℝ → ℝ}
    (hηstar : 0 < ηstar) (hy_deriv : HasDerivWithinAt y y'1 (Iic 1) 1) :
    HasDerivWithinAt (selfSimilarProfileU ηstar m y)
      (ηstar ^ (2 / m) * (y'1 * (-ηstar⁻¹))) (Ici 0) 0 := by
  have hmap : MapsTo (fun η : ℝ ↦ 1 - η / ηstar) (Icc 0 ηstar) (Iic 1) := fun η hη ↦
    sub_le_self 1 (div_nonneg hη.1 hηstar.le)
  have haff : HasDerivWithinAt (fun η : ℝ ↦ 1 - η / ηstar) (-ηstar⁻¹) (Icc 0 ηstar) 0 :=
    (((hasDerivAt_const (0 : ℝ) 1).sub
      ((hasDerivAt_id (0 : ℝ)).div_const ηstar)).congr_deriv (by ring)).hasDerivWithinAt
  have hy_deriv' : HasDerivWithinAt y y'1 (Iic 1) (1 - 0 / ηstar) := by
    simpa only [zero_div, sub_zero] using hy_deriv
  have hcomp : HasDerivWithinAt (fun η ↦ ηstar ^ (2 / m) * y (1 - η / ηstar))
      (ηstar ^ (2 / m) * (y'1 * (-ηstar⁻¹))) (Icc 0 ηstar) 0 :=
    (hy_deriv'.comp (0 : ℝ) haff hmap).const_mul (ηstar ^ (2 / m))
  have hIcc_mem : Icc 0 ηstar ∈ 𝓝[Ici (0 : ℝ)] 0 := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Iio ηstar, Iio_mem_nhds hηstar, fun η ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩
  refine (hcomp.mono_of_mem_nhdsWithin hIcc_mem).congr_of_eventuallyEq ?_
    (selfSimilarProfileU_of_le hηstar.le)
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds hηstar] with η hη_lt hη_ge
  exact selfSimilarProfileU_of_le hη_lt.le

/-- Self-similar PDE existence and bounds for the Dirichlet problem: `dirichletPmeSol α m`
satisfies `DirichletBC`, `VanishingFarFieldAndIC`, the time-fractional porous medium PDE
off $x = \eta^* t^{\alpha/2}$, global two-sided bounds, and localized bounds on
$[(1 - X)\eta^* t^{\alpha/2}, \eta^* t^{\alpha/2}]$ with $U_\pm = C_\pm(X)^{1/m} / y(1)$. -/
theorem dirichletPmeSol_theorem1 {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) :
    DirichletBC (dirichletPmeSol α m) ∧
    VanishingFarFieldAndIC (dirichletPmeSol α m) ∧
    (∀ x t, 0 < x → 0 < t → x ≠ dirichletWettingFront α m * t ^ (dirichletExponents α m).b →
      IsFractionalPmeSolAt α m (dirichletPmeSol α m) x t) ∧
    (∃ U_minus > 0, ∃ U_plus > 0, ∀ t > 0, ∀ x, 0 ≤ x →
      x ≤ dirichletWettingFront α m * t ^ (dirichletExponents α m).b →
        U_minus * (1 - x / (dirichletWettingFront α m * t ^ (dirichletExponents α m).b)) ^
            ((2 - α) / m) ≤ dirichletPmeSol α m x t ∧
        dirichletPmeSol α m x t ≤
          U_plus * (1 - x / (dirichletWettingFront α m * t ^ (dirichletExponents α m).b)) ^
            ((2 - α) / m)) ∧
    (∀ X ∈ Ioo (0 : ℝ) 1,
      let K_minus := (m + 1) / Real.Gamma (2 - α) * (α / 2) * (1 - X) ^ 2
      let K_plus := (m + 1) / Real.Gamma (2 - α) * ((α / 2) * (1 - X)) ^ (α - 1)
      let C_minus := K_minus * ProbabilityTheory.beta (2 - α) (1 + (2 - α) / m)
      let C_plus := K_plus * ProbabilityTheory.beta (2 - α) (1 + (2 - α) / m)
      let U_minus := C_minus ^ (1 / m) /
        pmeVolterraProfile α (dirichletExponents α m).a (dirichletExponents α m).b
          m (dirichletExponents α m).A (dirichletExponents α m).B 1
      let U_plus := C_plus ^ (1 / m) /
        pmeVolterraProfile α (dirichletExponents α m).a (dirichletExponents α m).b
          m (dirichletExponents α m).A (dirichletExponents α m).B 1
      0 < U_minus ∧ 0 < U_plus ∧
      ∀ t > 0, ∀ x,
        (1 - X) * dirichletWettingFront α m * t ^ (dirichletExponents α m).b ≤ x →
        x ≤ dirichletWettingFront α m * t ^ (dirichletExponents α m).b →
          U_minus * (1 - x / (dirichletWettingFront α m * t ^ (dirichletExponents α m).b)) ^
              ((2 - α) / m) ≤ dirichletPmeSol α m x t ∧
          dirichletPmeSol α m x t ≤
            U_plus * (1 - x / (dirichletWettingFront α m * t ^ (dirichletExponents α m).b)) ^
              ((2 - α) / m)) := by
  let P := dirichletExponents α m
  let ηstar := dirichletWettingFront α m
  let y := pmeVolterraProfile α P.a P.b m P.A P.B
  have hP := isSelfSimilarConsistent_dirichletExponents α m
  obtain ⟨hA, hB0, hB1⟩ := dirichletExponents_bounds (m := m) hα0 hα1
  have ha : 0 ≤ P.a := dirichletExponents_a α m ▸ le_rfl
  have hb0 : 0 < P.b := hP.2.2 ▸ hB0
  have hb1 : P.b ≤ 1 := hP.2.2 ▸ hB1.le
  have hηstar : 0 < ηstar := dirichletWettingFront_pos hα0 hα1 hm
  have hy1 : 0 < y 1 := pmeVolterraProfile_pos hα0.le hα1 ha hb0 hb1 hm hA hB0 1
    ⟨zero_lt_one, le_rfl⟩
  obtain ⟨hvan, hpde, U_minus, hUm, U_plus, hUp, hglob⟩ :=
    theorem1_selfSimilar_fractionalPme hα0 hα1 hm hP hA hB0 hB1.le ha hηstar
  have hU0_eq : ηstar ^ (2 / m) * y 1 = 1 :=
    (dirichlet_wettingFront_bc hm hηstar hy1).mpr (dirichletWettingFront_def α m)
  have hC_eq : ηstar ^ (2 / m) = 1 / y 1 := by
    field_simp [hy1.ne']
    exact hU0_eq
  refine ⟨?_, hvan, hpde, ⟨U_minus, hUm, U_plus, hUp, fun t ht x hx0 hx_le ↦ ?_⟩, ?_⟩
  · rw [dirichletBC_iff]
    intro t ht
    have hta_one : t ^ P.a = 1 := by simp [P]
    rw [dirichletPmeSol_def, selfSimilarPmeSol_of_pos ht, zero_mul,
      selfSimilarProfileU_of_le hηstar.le, zero_div, sub_zero, hta_one, one_mul]
    exact hU0_eq
  · obtain ⟨h1, h2⟩ := hglob t ht x hx0 hx_le
    rw [dirichletPmeSol_def]
    simpa only [P, dirichletExponents_a, Real.rpow_zero, mul_one] using And.intro h1 h2
  · intro X hX K_minus K_plus C_minus C_plus U_minus_X U_plus_X
    have hKm_eq : pmeKernelLowerPaper α P.a P.b m P.B X = K_minus :=
      pmeKernelLowerPaper_dirichlet α m X
    have hKp_eq : pmeKernelUpperPaper α P.b m P.A P.B X = K_plus :=
      pmeKernelUpperPaper_dirichlet hα0 hX.2
    have hCm_eq : powerVolterraBetaConst (pmeKernelLowerPaper α P.a P.b m P.B X) (1 - α) m =
        C_minus := by
      rw [powerVolterraBetaConst_def, hKm_eq]
      congr 2 <;> ring
    have hCp_eq : powerVolterraBetaConst (pmeKernelUpperPaper α P.b m P.A P.B X) (1 - α) m =
        C_plus := by
      rw [powerVolterraBetaConst_def, hKp_eq]
      congr 2 <;> ring
    have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
    have h1X : 0 < 1 - X := sub_pos.mpr hX.2
    have hKm_pos : 0 < K_minus :=
      mul_pos (mul_pos (div_pos (by linarith) hG2) (by linarith)) (pow_pos h1X 2)
    have hKp_pos : 0 < K_plus :=
      mul_pos (div_pos (by linarith) hG2) (Real.rpow_pos_of_pos (mul_pos (by linarith) h1X) _)
    have hCm_pos : 0 < C_minus :=
      mul_pos hKm_pos (ProbabilityTheory.beta_pos (by linarith)
        (add_pos one_pos (div_pos (by linarith) hm)))
    have hCp_pos : 0 < C_plus :=
      mul_pos hKp_pos (ProbabilityTheory.beta_pos (by linarith)
        (add_pos one_pos (div_pos (by linarith) hm)))
    refine ⟨div_pos (Real.rpow_pos_of_pos hCm_pos _) hy1,
      div_pos (Real.rpow_pos_of_pos hCp_pos _) hy1, fun t ht x hx_lo hx_hi ↦ ?_⟩
    have htb : 0 < t ^ P.b := Real.rpow_pos_of_pos ht P.b
    have hη_le : x * t ^ (-P.b) ≤ ηstar := by
      rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
      exact (div_le_iff₀ htb).mpr hx_hi
    have hz_mem : 1 - x / (ηstar * t ^ P.b) ∈ Icc (0 : ℝ) X := by
      refine ⟨sub_nonneg.mpr ((div_le_one (mul_pos hηstar htb)).mpr hx_hi), ?_⟩
      have hdiv : 1 - X ≤ x / (ηstar * t ^ P.b) := by
        rw [le_div_iff₀ (mul_pos hηstar htb)]
        linarith
      linarith
    have hbd := pmeVolterraProfile_bounds_on_Icc hα0.le hα1 ha hb0 hb1 hm hA hB0 X hX
      (1 - x / (ηstar * t ^ P.b)) hz_mem
    rw [hCm_eq, hCp_eq] at hbd
    have hz_eq : 1 - x * t ^ (-P.b) / ηstar = 1 - x / (ηstar * t ^ P.b) := by
      rw [Real.rpow_neg ht.le]; field_simp [hηstar.ne', htb.ne']
    have hta_one : t ^ P.a = 1 := by simp [P]
    have hu_eq : dirichletPmeSol α m x t = (1 / y 1) * y (1 - x / (ηstar * t ^ P.b)) := by
      rw [dirichletPmeSol_def, selfSimilarPmeSol_of_pos ht, hta_one, one_mul,
        selfSimilarProfileU_of_le hη_le, hz_eq, hC_eq]
    rw [hu_eq]
    constructor
    · calc U_minus_X * (1 - x / (ηstar * t ^ P.b)) ^ ((2 - α) / m)
          = (1 / y 1) * (C_minus ^ (1 / m) * (1 - x / (ηstar * t ^ P.b)) ^ ((2 - α) / m)) := by
            dsimp only [U_minus_X]; ring
        _ ≤ (1 / y 1) * y (1 - x / (ηstar * t ^ P.b)) :=
            mul_le_mul_of_nonneg_left hbd.1 (one_div_nonneg.mpr hy1.le)
    · calc (1 / y 1) * y (1 - x / (ηstar * t ^ P.b))
          ≤ (1 / y 1) * (C_plus ^ (1 / m) * (1 - x / (ηstar * t ^ P.b)) ^ ((2 - α) / m)) :=
            mul_le_mul_of_nonneg_left hbd.2 (one_div_nonneg.mpr hy1.le)
        _ = U_plus_X * (1 - x / (ηstar * t ^ P.b)) ^ ((2 - α) / m) := by
            dsimp only [U_plus_X]; ring

private lemma selfSimilarProfileU_boundary_data {α m ηstar : ℝ} {P : SelfSimilarExponents}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hm : 0 < m)
    (ha : 0 ≤ P.a) (hb0 : 0 < P.b) (hb1 : P.b ≤ 1) (hA : 0 ≤ P.A) (hB0 : 0 < P.B)
    (hηstar : 0 < ηstar) :
    let y := pmeVolterraProfile α P.a P.b m P.A P.B
    let y'1 := ((P.A + P.B) * ∫ s in (0 : ℝ)..1, gAlphaOp α P.a P.b y s) / y 1 ^ m
    0 < y 1 ∧ 0 < y'1 ∧ HasDerivWithinAt y y'1 (Iic 1) 1 ∧
    0 ≤ selfSimilarProfileU ηstar m y 0 ∧
    HasDerivWithinAt (selfSimilarProfileU ηstar m y)
      (ηstar ^ (2 / m) * (y'1 * (-ηstar⁻¹))) (Ici 0) 0 := by
  let y := pmeVolterraProfile α P.a P.b m P.A P.B
  have hy := isPowerVolterraSolOn_pmeVolterraProfile hα0 hα1 ha hb0 hb1 hm hA hB0
  have hy1 : 0 < y 1 := pmeVolterraProfile_pos hα0 hα1 ha hb0 hb1 hm hA hB0 1
    ⟨zero_lt_one, le_rfl⟩
  have hy'1_pos := derivWithin_pmeVolterraProfile_one_pos hα0 hα1 ha hb0 hb1 hm hA hB0
  have hy_deriv := hasDerivWithinAt_pmeVolterraProfile_one hα0 hα1 ha hb0 hb1 hm hA hB0
  have hU_deriv := hasDerivWithinAt_selfSimilarProfileU_zero (m := m) hηstar hy_deriv
  have hU0 : 0 ≤ selfSimilarProfileU ηstar m y 0 :=
    selfSimilarProfileU_nonneg hηstar (fun w hw ↦ hy.nonneg hw) le_rfl
  exact ⟨hy1, hy'1_pos, hy_deriv, hU0, hU_deriv⟩

/-- Self-similar PDE existence and bounds for the Neumann problem: `neumannPmeSol α m`
satisfies `NeumannBC m`, `VanishingFarFieldAndIC`, the time-fractional porous medium PDE
off $x = \eta^* t^b$, and two-sided power-law bounds with temporal factor $t^a$. -/
theorem neumannPmeSol_theorem1 {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) :
    NeumannBC m (neumannPmeSol α m) ∧
    VanishingFarFieldAndIC (neumannPmeSol α m) ∧
    (∀ x t, 0 < x → 0 < t → x ≠ neumannWettingFront α m * t ^ (neumannExponents α m).b →
      IsFractionalPmeSolAt α m (neumannPmeSol α m) x t) ∧
    (∃ U_minus > 0, ∃ U_plus > 0, ∀ t > 0, ∀ x, 0 ≤ x →
      x ≤ neumannWettingFront α m * t ^ (neumannExponents α m).b →
        U_minus * t ^ (neumannExponents α m).a *
            (1 - x / (neumannWettingFront α m * t ^ (neumannExponents α m).b)) ^ ((2 - α) / m) ≤
          neumannPmeSol α m x t ∧
        neumannPmeSol α m x t ≤
          U_plus * t ^ (neumannExponents α m).a *
            (1 - x / (neumannWettingFront α m * t ^ (neumannExponents α m).b)) ^
              ((2 - α) / m)) := by
  let P := neumannExponents α m
  let ηstar := neumannWettingFront α m
  let u := neumannPmeSol α m
  have hm2 : m + 2 ≠ 0 := by linarith
  have hP := isSelfSimilarConsistent_neumannExponents (α := α) hm2
  obtain ⟨hA, hB0, hB1, ha⟩ := neumannExponents_bounds_pos hα0 hα1 hm
  have hb0 : 0 < P.b := hP.2.2 ▸ hB0
  have hb1 : P.b ≤ 1 := hP.2.2 ▸ hB1.le
  have hηstar : 0 < ηstar := neumannWettingFront_pos hα0 hα1 hm
  let y := pmeVolterraProfile α P.a P.b m P.A P.B
  let U := selfSimilarProfileU ηstar m y
  obtain ⟨hy1, hy'1_pos, hy_deriv, hU0, hU_deriv⟩ :=
    selfSimilarProfileU_boundary_data hα0.le hα1 hm ha hb0 hb1 hA hB0 hηstar
  have hflux_bc : U 0 ^ m * derivWithin U (Ici 0) 0 = -1 :=
    (neumann_wettingFront_bc hm hηstar hy1 hy'1_pos rfl hy_deriv
      (fun η hη ↦ selfSimilarProfileU_of_le hη.2)).mpr (neumannWettingFront_def α m)
  rw [hU_deriv.derivWithin (uniqueDiffWithinAt_Ici 0)] at hflux_bc
  have hbc : NeumannBC m u :=
    (neumannBC_selfSimilarAnsatz hm2 hU0 hU_deriv).mpr hflux_bc
  obtain ⟨hvan, hpde, hbds⟩ :=
    theorem1_selfSimilar_fractionalPme hα0 hα1 hm hP hA hB0 hB1.le ha hηstar
  exact ⟨hbc, hvan, hpde, hbds⟩

/-- Self-similar PDE existence and bounds for the Robin problem: `robinPmeSol α m`
satisfies `RobinBC m`, `VanishingFarFieldAndIC`, the time-fractional porous medium PDE
off $x = \eta^* t^b$, and two-sided power-law bounds with temporal factor $t^a$. -/
theorem robinPmeSol_theorem1 {α m : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) :
    RobinBC m (robinPmeSol α m) ∧
    VanishingFarFieldAndIC (robinPmeSol α m) ∧
    (∀ x t, 0 < x → 0 < t → x ≠ robinWettingFront α m * t ^ (robinExponents α m).b →
      IsFractionalPmeSolAt α m (robinPmeSol α m) x t) ∧
    (∃ U_minus > 0, ∃ U_plus > 0, ∀ t > 0, ∀ x, 0 ≤ x →
      x ≤ robinWettingFront α m * t ^ (robinExponents α m).b →
        U_minus * t ^ (robinExponents α m).a *
            (1 - x / (robinWettingFront α m * t ^ (robinExponents α m).b)) ^ ((2 - α) / m) ≤
          robinPmeSol α m x t ∧
        robinPmeSol α m x t ≤
          U_plus * t ^ (robinExponents α m).a *
            (1 - x / (robinWettingFront α m * t ^ (robinExponents α m).b)) ^ ((2 - α) / m)) := by
  let P := robinExponents α m
  let ηstar := robinWettingFront α m
  let u := robinPmeSol α m
  have hP := isSelfSimilarConsistent_robinExponents (α := α) hm.ne'
  obtain ⟨hA, hB0, hB1, ha⟩ := robinExponents_bounds_pos hα0 hα1 hm
  have hb0 : 0 < P.b := hP.2.2 ▸ hB0
  have hb1 : P.b ≤ 1 := hP.2.2 ▸ hB1.le
  have hηstar : 0 < ηstar := robinWettingFront_pos hα0 hα1 hm
  let y := pmeVolterraProfile α P.a P.b m P.A P.B
  let U := selfSimilarProfileU ηstar m y
  obtain ⟨hy1, hy'1_pos, hy_deriv, hU0, hU_deriv⟩ :=
    selfSimilarProfileU_boundary_data hα0.le hα1 hm ha hb0 hb1 hA hB0 hηstar
  have hflux_bc : U 0 ^ m * derivWithin U (Ici 0) 0 = -U 0 :=
    (robin_wettingFront_bc hm hηstar hy1 hy'1_pos rfl hy_deriv
      (fun η hη ↦ selfSimilarProfileU_of_le hη.2)).mpr (robinWettingFront_def α m)
  rw [hU_deriv.derivWithin (uniqueDiffWithinAt_Ici 0)] at hflux_bc
  have hbc : RobinBC m u :=
    (robinBC_selfSimilarAnsatz hm.ne' hU0 hU_deriv).mpr hflux_bc
  obtain ⟨hvan, hpde, hbds⟩ :=
    theorem1_selfSimilar_fractionalPme hα0 hα1 hm hP hA hB0 hB1.le ha hηstar
  exact ⟨hbc, hvan, hpde, hbds⟩

/-! ### Source Erratum Witness for Unweighted Power-Law Bound -/

private lemma not_literal_unweighted_lower_and_upper_of_a_pos {α m ηstar : ℝ}
    {P : SelfSimilarExponents} (ha : 0 < P.a) (hηstar : 0 < ηstar)
    (hy1 : 0 < pmeVolterraProfile α P.a P.b m P.A P.B 1) :
    (¬ ∃ U_minus > 0, ∀ t > 0, ∀ x, 0 ≤ x → x ≤ ηstar * t ^ P.b →
      U_minus * (1 - x / (ηstar * t ^ P.b)) ^ ((2 - α) / m) ≤
        selfSimilarPmeSol P ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B) x t) ∧
    (¬ ∃ U_plus > 0, ∀ t > 0, ∀ x, 0 ≤ x → x ≤ ηstar * t ^ P.b →
      selfSimilarPmeSol P ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B) x t ≤
        U_plus * (1 - x / (ηstar * t ^ P.b)) ^ ((2 - α) / m)) := by
  let C₀ : ℝ := ηstar ^ (2 / m) * pmeVolterraProfile α P.a P.b m P.A P.B 1
  have hC₀ : 0 < C₀ := mul_pos (Real.rpow_pos_of_pos hηstar _) hy1
  have eval_zero : ∀ t > 0,
      selfSimilarPmeSol P ηstar m (pmeVolterraProfile α P.a P.b m P.A P.B) 0 t =
        t ^ P.a * C₀ := fun t ht ↦ by
    rw [selfSimilarPmeSol_of_pos ht, zero_mul, selfSimilarProfileU_of_le hηstar.le,
      zero_div, sub_zero]
  constructor
  · rintro ⟨U_minus, hUm, hbd⟩
    let t₀ : ℝ := (U_minus / (2 * C₀)) ^ (1 / P.a)
    have ht₀ : 0 < t₀ := Real.rpow_pos_of_pos (div_pos hUm (mul_pos two_pos hC₀)) _
    have ht₀_a : t₀ ^ P.a = U_minus / (2 * C₀) := by
      dsimp only [t₀]
      rw [← Real.rpow_mul (div_pos hUm (mul_pos two_pos hC₀)).le,
        one_div_mul_cancel ha.ne', Real.rpow_one]
    have hx_le : (0 : ℝ) ≤ ηstar * t₀ ^ P.b :=
      mul_nonneg hηstar.le (Real.rpow_pos_of_pos ht₀ _).le
    have h0 := hbd t₀ ht₀ 0 le_rfl hx_le
    rw [zero_div, sub_zero, Real.one_rpow, mul_one, eval_zero t₀ ht₀, ht₀_a] at h0
    have hu0 : U_minus / (2 * C₀) * C₀ = U_minus / 2 := by field_simp [hC₀.ne']
    linarith
  · rintro ⟨U_plus, hUp, hbd⟩
    let t₁ : ℝ := (2 * U_plus / C₀) ^ (1 / P.a)
    have ht₁ : 0 < t₁ := Real.rpow_pos_of_pos (div_pos (mul_pos two_pos hUp) hC₀) _
    have ht₁_a : t₁ ^ P.a = 2 * U_plus / C₀ := by
      dsimp only [t₁]
      rw [← Real.rpow_mul (div_pos (mul_pos two_pos hUp) hC₀).le,
        one_div_mul_cancel ha.ne', Real.rpow_one]
    have hx_le : (0 : ℝ) ≤ ηstar * t₁ ^ P.b :=
      mul_nonneg hηstar.le (Real.rpow_pos_of_pos ht₁ _).le
    have h0 := hbd t₁ ht₁ 0 le_rfl hx_le
    rw [zero_div, sub_zero, Real.one_rpow, mul_one, eval_zero t₁ ht₁, ht₁_a] at h0
    have hu0 : 2 * U_plus / C₀ * C₀ = 2 * U_plus := by field_simp [hC₀.ne']
    linarith

/-- Counterexample refuting the $t$-independent power-law estimate
$U_- (1 - x/(\eta^* t^b))^{(2-\alpha)/m} \le u(x, t) \le U_+ (1 - x/(\eta^* t^b))^{(2-\alpha)/m}$
for both `neumannPmeSol` ($a = \alpha/(m+2) > 0$) and `robinPmeSol` ($a = \alpha/m > 0$) at
$x = 0$ (refuting the lower bound as $t \to 0^+$ and the upper bound as $t \to \infty$) when
$0 < \alpha < 1$ and $m > 0$. -/
theorem not_theorem1_literal_unweighted_bound {α m : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hm : 0 < m) :
    (¬ ∃ U_minus > 0, ∃ U_plus > 0, ∀ t > 0, ∀ x, 0 ≤ x →
        x ≤ neumannWettingFront α m * t ^ (neumannExponents α m).b →
        U_minus * (1 - x / (neumannWettingFront α m * t ^ (neumannExponents α m).b)) ^
            ((2 - α) / m) ≤ neumannPmeSol α m x t ∧
          neumannPmeSol α m x t ≤
            U_plus * (1 - x / (neumannWettingFront α m * t ^ (neumannExponents α m).b)) ^
              ((2 - α) / m)) ∧
    (¬ ∃ U_minus > 0, ∃ U_plus > 0, ∀ t > 0, ∀ x, 0 ≤ x →
        x ≤ robinWettingFront α m * t ^ (robinExponents α m).b →
        U_minus * (1 - x / (robinWettingFront α m * t ^ (robinExponents α m).b)) ^
            ((2 - α) / m) ≤ robinPmeSol α m x t ∧
          robinPmeSol α m x t ≤
            U_plus * (1 - x / (robinWettingFront α m * t ^ (robinExponents α m).b)) ^
              ((2 - α) / m)) := by
  constructor
  · obtain ⟨hA, hB0, hB1, _⟩ := neumannExponents_bounds_pos hα0 hα1 hm
    have hc := isSelfSimilarConsistent_neumannExponents (α := α) (by linarith : m + 2 ≠ 0)
    have ha : 0 < (neumannExponents α m).a := by
      rw [neumannExponents_a]; exact div_pos hα0 (by linarith)
    have hb0 : 0 < (neumannExponents α m).b := hc.2.2 ▸ hB0
    have hb1 : (neumannExponents α m).b ≤ 1 := hc.2.2 ▸ hB1.le
    have hy1 : 0 < pmeVolterraProfile α (neumannExponents α m).a (neumannExponents α m).b
        m (neumannExponents α m).A (neumannExponents α m).B 1 :=
      pmeVolterraProfile_pos hα0.le hα1 ha.le hb0 hb1 hm hA hB0 1 ⟨zero_lt_one, le_rfl⟩
    have hfail := (not_literal_unweighted_lower_and_upper_of_a_pos ha
      (neumannWettingFront_pos hα0 hα1 hm) hy1).1
    rintro ⟨U_minus, hUm, U_plus, _, hbd⟩
    exact hfail ⟨U_minus, hUm, fun t ht x hx0 hx_le ↦ by
      simpa only [neumannPmeSol_def] using (hbd t ht x hx0 hx_le).1⟩
  · obtain ⟨hA, hB0, hB1, _⟩ := robinExponents_bounds_pos hα0 hα1 hm
    have hc := isSelfSimilarConsistent_robinExponents (α := α) hm.ne'
    have ha : 0 < (robinExponents α m).a := by rw [robinExponents_a]; exact div_pos hα0 hm
    have hb0 : 0 < (robinExponents α m).b := hc.2.2 ▸ hB0
    have hb1 : (robinExponents α m).b ≤ 1 := hc.2.2 ▸ hB1.le
    have hy1 : 0 < pmeVolterraProfile α (robinExponents α m).a (robinExponents α m).b
        m (robinExponents α m).A (robinExponents α m).B 1 :=
      pmeVolterraProfile_pos hα0.le hα1 ha.le hb0 hb1 hm hA hB0 1 ⟨zero_lt_one, le_rfl⟩
    have hfail := (not_literal_unweighted_lower_and_upper_of_a_pos ha
      (robinWettingFront_pos hα0 hα1 hm) hy1).2
    rintro ⟨U_minus, _, U_plus, hUp, hbd⟩
    exact hfail ⟨U_plus, hUp, fun t ht x hx0 hx_le ↦ by
      simpa only [robinPmeSol_def] using (hbd t ht x hx0 hx_le).2⟩

end Papers.arxiv_2106_05138
