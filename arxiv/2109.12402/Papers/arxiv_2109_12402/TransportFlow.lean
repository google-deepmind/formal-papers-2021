module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchit Chaturvedi, Jonathan Luk, "Phase
   mixing for solutions to 1D transport equation in a confining potential", arXiv:2109.12402,
   https://arxiv.org/abs/2109.12402, DOI: https://doi.org/10.3934/krm.2022002. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2109_12402.ActionAngle
public import Papers.arxiv_2109_12402.CommutingField

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Action-Angle Pullback, Characteristic Flow, Transport Well-Posedness, and Uniform Estimates

Formalization of the action-angle pullback transformation (`\eqref{e.VP_Q_H_lin}`), global
characteristic flow, global existence, uniqueness, nonnegativity, and energy-shell support
preservation for the 1D confining linear transport equation (`\eqref{eq:transport}`,
`\label{thm:main}`), and the uniform $L^\infty$ commuting-field estimate
(`\label{lem:infinity-est}`) from Sanchit Chaturvedi and Jonathan Luk, *Phase mixing for
solutions to 1D transport equation in a confining potential* (`arXiv:2109.12402v2`,
`Glassey.VP.210924.tex`), under standard Lean axioms.

## Main declarations

- **Action-angle pullback and transformed transport PDE (`\eqref{e.VP_Q_H_lin}`)**:
  - `Papers.«arxiv-2109.12402».actionAnglePullback`,
  `Papers.«arxiv-2109.12402».actionAnglePullback_def`,
    `Papers.«arxiv-2109.12402».actionAnglePullback_apply`,
    `Papers.«arxiv-2109.12402».phaseFromActionAngle_add_two_pi`,
    `Papers.«arxiv-2109.12402».phaseFromActionAngle_add_two_pi_mul_int`,
    `Papers.«arxiv-2109.12402».periodic_actionAnglePullback`,
    `Papers.«arxiv-2109.12402».contDiffOn_actionAnglePullback`,
    `Papers.«arxiv-2109.12402».transportOp_actionAnglePullback_eq`,
    `Papers.«arxiv-2109.12402».transportOp_actionAnglePullback_eq_zero`.
- **Characteristic flow and global transport well-posedness (`\eqref{eq:transport}`,
  `\label{thm:main}`)**:
  - `Papers.«arxiv-2109.12402».characteristicFlow`,
  `Papers.«arxiv-2109.12402».characteristicFlow_def`,
    `Papers.«arxiv-2109.12402».characteristicFlow_apply`,
    `Papers.«arxiv-2109.12402».characteristicFlow_zero_pt`,
    `Papers.«arxiv-2109.12402».characteristicFlow_zero`,
    `Papers.«arxiv-2109.12402».characteristicFlow_phaseFromActionAngle`,
    `Papers.«arxiv-2109.12402».hamiltonian_characteristicFlow`,
    `Papers.«arxiv-2109.12402».characteristicFlow_ne_zero_iff`,
    `Papers.«arxiv-2109.12402».characteristicFlow_mem_energyShell_iff`,
    `Papers.«arxiv-2109.12402».characteristicFlow_add`,
    `Papers.«arxiv-2109.12402».contDiffOn_characteristicFlow`.
  - `Papers.«arxiv-2109.12402».transportSolution`,
  `Papers.«arxiv-2109.12402».transportSolution_def`,
    `Papers.«arxiv-2109.12402».transportSolution_apply`,
    `Papers.«arxiv-2109.12402».transportSolution_zero`,
    `Papers.«arxiv-2109.12402».transportSolution_nonneg`,
    `Papers.«arxiv-2109.12402».transportSolution_eq_zero_of_notMem_energyShell`,
    `Papers.«arxiv-2109.12402».tsupport_transportSolution_subset`,
    `Papers.«arxiv-2109.12402».isLinearTransportSolution_transportSolution`,
    `Papers.«arxiv-2109.12402».isLinearTransportSolution_eq_transportSolution`,
    `Papers.«arxiv-2109.12402».tsupport_isLinearTransportSolution_subset`,
    `Papers.«arxiv-2109.12402».isLinearTransportSolution_nonneg`,
    `Papers.«arxiv-2109.12402».exists_unique_isLinearTransportSolution_of_energyShell`,
    `Papers.«arxiv-2109.12402».energyShell_uniform_support_bound`,
    `Papers.«arxiv-2109.12402».actionAnglePullback_eq_zero_of_not_mem_Icc`.
- **Uniform commuting-field bound (`\label{lem:infinity-est}`)**:
  - `Papers.«arxiv-2109.12402».lem_infinity_est`.

## Source correspondence

- `Glassey.VP.210924.tex`:
  - Section 3.2 (`\eqref{e.VP_Q_H_lin}`, lines 416–419):
    `Papers.«arxiv-2109.12402».actionAnglePullback`,
    `Papers.«arxiv-2109.12402».transportOp_actionAnglePullback_eq_zero`.
  - Section 1 (`\eqref{eq:transport}`, `\label{thm:main}`, lines 219–243):
    `Papers.«arxiv-2109.12402».characteristicFlow`, `Papers.«arxiv-2109.12402».transportSolution`,
    `Papers.«arxiv-2109.12402».isLinearTransportSolution_transportSolution`,
    `Papers.«arxiv-2109.12402».isLinearTransportSolution_eq_transportSolution`,
    `Papers.«arxiv-2109.12402».exists_unique_isLinearTransportSolution_of_energyShell`,
    `Papers.«arxiv-2109.12402».energyShell_uniform_support_bound`.
  - Section 4, Lemma 4.2 (`\label{lem:infinity-est}`, lines 456–464):
    `Papers.«arxiv-2109.12402».lem_infinity_est`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped ContDiff Topology

namespace Papers.arxiv_2109_12402

/-! ### 1. Action-Angle Pullback and Transformed Transport PDE -/

section ActionAnglePullback

/-- Action-angle pullback $\bar{f}(t, Q, K) = f(t, x_\varepsilon(Q, K), v_\varepsilon(Q, K))$.
-/
def actionAnglePullback (ε : ℝ) (f : ℝ → ℝ × ℝ → ℝ) (t Q K : ℝ) : ℝ :=
  f t (phaseFromActionAngle ε (Q, K))

/-- Definitional unfolding of `actionAnglePullback`. -/
theorem actionAnglePullback_def (ε : ℝ) (f : ℝ → ℝ × ℝ → ℝ) (t Q K : ℝ) :
    actionAnglePullback ε f t Q K = f t (phaseFromActionAngle ε (Q, K)) := rfl

@[simp, grind =]
theorem actionAnglePullback_apply (ε : ℝ) (f : ℝ → ℝ × ℝ → ℝ) (t Q K : ℝ) :
    actionAnglePullback ε f t Q K = f t (phaseFromActionAngle ε (Q, K)) := rfl

/-- $2\pi$-periodicity of `phaseFromActionAngle ε` in $Q$ for $\varepsilon \ge 0$ and $K > 0$. -/
theorem phaseFromActionAngle_add_two_pi {ε : ℝ} (hε : 0 ≤ ε) (Q : ℝ) {K : ℝ} (hK : 0 < K) :
    phaseFromActionAngle ε (Q + 2 * Real.pi, K) = phaseFromActionAngle ε (Q, K) := by
  simp only [phaseFromActionAngle_apply, xFromQK_add_two_pi hε Q hK, vFromQK_add_two_pi hε Q hK]

/-- Integer $2\pi$-shift invariance of `phaseFromActionAngle ε` in $Q$ for $\varepsilon \ge 0$ and
$K > 0$. -/
theorem phaseFromActionAngle_add_two_pi_mul_int {ε : ℝ} (hε : 0 ≤ ε) (Q : ℝ) {K : ℝ} (hK : 0 < K)
    (m : ℤ) :
    phaseFromActionAngle ε (Q + m * (2 * Real.pi), K) = phaseFromActionAngle ε (Q, K) := by
  have hper : Function.Periodic (fun q ↦ phaseFromActionAngle ε (q, K)) (2 * Real.pi) :=
    fun q ↦ phaseFromActionAngle_add_two_pi hε q hK
  simpa [zsmul_eq_mul] using hper.zsmul m Q

/-- $2\pi$-periodicity in $Q$ of `actionAnglePullback ε f` for $\varepsilon \ge 0$ and $K > 0$.
-/
theorem periodic_actionAnglePullback {ε : ℝ} (hε : 0 ≤ ε) (f : ℝ → ℝ × ℝ → ℝ) (t : ℝ)
    {K : ℝ} (hK : 0 < K) :
    Function.Periodic (fun Q ↦ actionAnglePullback ε f t Q K) (2 * Real.pi) := fun Q ↦ by
  simp only [actionAnglePullback_apply, phaseFromActionAngle_add_two_pi hε Q hK]

/-- Joint smoothness of `actionAnglePullback ε f` on $\mathbb{R} \times \mathbb{R} \times
(0, \infty)$ when $f$ is smooth and $\varepsilon \ge 0$. -/
theorem contDiffOn_actionAnglePullback {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) ↦ f q.1 q.2)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ actionAnglePullback ε f p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) := by
  have hphase : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ × ℝ ↦ (p.1, phaseFromActionAngle ε (p.2.1, p.2.2)))
      (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) :=
    contDiffOn_fst.prodMk
      ((contDiffOn_phaseFromActionAngle hε (n := ⊤)).comp
        (contDiff_snd.contDiffOn) fun _ hp ↦ ⟨Set.mem_univ _, hp.2.2⟩)
  exact (hf.comp_contDiffOn hphase).congr fun _ _ ↦ rfl

private lemma partialX_eq_fderiv_dir {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (p : ℝ × ℝ) :
    partialX g p.1 p.2 = fderiv ℝ g p (1, 0) := by
  have hpath : HasDerivAt (fun y : ℝ ↦ (y, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact ((hg p).hasFDerivAt.comp_hasDerivAt p.1 hpath).deriv

private lemma partialV_eq_fderiv_dir {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (p : ℝ × ℝ) :
    partialV g p.1 p.2 = fderiv ℝ g p (0, 1) := by
  have hpath : HasDerivAt (fun w : ℝ ↦ (p.1, w)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact ((hg p).hasFDerivAt.comp_hasDerivAt p.2 hpath).deriv

/-- Exact identity relating the action-angle transport operator on `actionAnglePullback ε g` to
the phase-space transport PDE on any smooth function $g$. -/
theorem transportOp_actionAnglePullback_eq {ε : ℝ} (hε : 0 ≤ ε) {g : ℝ → ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) ↦ g q.1 q.2)) (t Q : ℝ) {K : ℝ} (hK : 0 < K) :
    transportOp (frequency ε) (actionAnglePullback ε g) t Q K =
      deriv (fun s ↦ g s (xFromQK ε Q K, vFromQK ε Q K)) t +
        vFromQK ε Q K * partialX (g t) (xFromQK ε Q K) (vFromQK ε Q K) -
        confiningPotentialDeriv ε (xFromQK ε Q K) *
          partialV (g t) (xFromQK ε Q K) (vFromQK ε Q K) := by
  let x := xFromQK ε Q K
  let v := vFromQK ε Q K
  let c := frequency ε K
  have hgt_cd : ContDiff ℝ ∞ (g t) := hg.comp (contDiff_const.prodMk contDiff_id)
  have hgt_diff : Differentiable ℝ (g t) := hgt_cd.differentiable (by simp)
  have hpath : HasDerivAt (fun q ↦ phaseFromActionAngle ε (q, K))
      (-v / c, confiningPotentialDeriv ε x / c) Q := by
    simpa only [phaseFromActionAngle_apply] using
      (hasDerivAt_Q_xFromQK hε Q hK).prodMk (hasDerivAt_Q_vFromQK hε Q hK)
  have hQ_deriv : deriv (fun q ↦ g t (phaseFromActionAngle ε (q, K))) Q =
      fderiv ℝ (g t) (x, v) (-v / c, confiningPotentialDeriv ε x / c) := by
    have hcomp := (hgt_diff (x, v)).hasFDerivAt.comp_hasDerivAt Q hpath
    exact hcomp.deriv
  have hvec : (-v / c, confiningPotentialDeriv ε x / c) =
      (-v / c) • ((1 : ℝ), (0 : ℝ)) + (confiningPotentialDeriv ε x / c) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← partialX_eq_fderiv_dir hgt_diff (x, v), ← partialV_eq_fderiv_dir hgt_diff (x, v)] at hQ_deriv
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (one_le_frequency hε K)
  have hc_ne : c ≠ 0 := hc_pos.ne'
  simp only [transportOp_apply, actionAnglePullback_apply, phaseFromActionAngle_apply]
  rw [show deriv (fun q ↦ g t (xFromQK ε q K, vFromQK ε q K)) Q =
      (-v / c) * partialX (g t) x v + (confiningPotentialDeriv ε x / c) * partialV (g t) x v
    from hQ_deriv]
  change deriv (fun s ↦ g s (x, v)) t -
      c * ((-v / c) * partialX (g t) x v +
        (confiningPotentialDeriv ε x / c) * partialV (g t) x v) =
    deriv (fun s ↦ g s (x, v)) t + v * partialX (g t) x v -
      confiningPotentialDeriv ε x * partialV (g t) x v
  field_simp [hc_ne]
  ring

/-- Action-angle transport equation `\eqref{e.VP_Q_H_lin}`: if $f$ solves the linear transport
equation, then its pullback $\bar{f}(t, Q, K)$ satisfies $(\partial_t - c_\varepsilon(K)
\partial_Q) \bar{f} = 0$ for $K > 0$. -/
theorem transportOp_actionAnglePullback_eq_zero {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ × ℝ → ℝ}
    (hf : IsLinearTransportSolution ε f) (t Q : ℝ) {K : ℝ} (hK : 0 < K) :
    transportOp (frequency ε) (actionAnglePullback ε f) t Q K = 0 := by
  rw [transportOp_actionAnglePullback_eq hε hf.contDiff t Q hK]
  exact hf.pde_eq t (xFromQK ε Q K) (vFromQK ε Q K)

end ActionAnglePullback

/-! ### 2. Characteristic Flow -/

section CharacteristicFlow

/-- Backward characteristic flow $\Phi_\varepsilon^{-t}(x, v)$ of the 1D linear transport
equation, equal to $(0, 0)$ at the origin and shifting the angle coordinate by
$c_\varepsilon(H_\varepsilon(x, v)) t$ away from $(0, 0)$. -/
def characteristicFlow (ε t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if p = (0, 0) then (0, 0)
  else phaseFromActionAngle ε
    (angleFromXV ε p + frequency ε (hamiltonian ε p.1 p.2) * t, hamiltonian ε p.1 p.2)

/-- Definitional unfolding of `characteristicFlow`. -/
theorem characteristicFlow_def (ε t : ℝ) (p : ℝ × ℝ) :
    characteristicFlow ε t p =
      if p = (0, 0) then (0, 0)
      else phaseFromActionAngle ε
        (angleFromXV ε p + frequency ε (hamiltonian ε p.1 p.2) * t, hamiltonian ε p.1 p.2) :=
  rfl

@[simp, grind =]
theorem characteristicFlow_apply (ε t : ℝ) (p : ℝ × ℝ) :
    characteristicFlow ε t p =
      if p = (0, 0) then (0, 0)
      else phaseFromActionAngle ε
        (angleFromXV ε p + frequency ε (hamiltonian ε p.1 p.2) * t, hamiltonian ε p.1 p.2) :=
  rfl

/-- Fixed-point property of the characteristic flow at the origin. -/
theorem characteristicFlow_zero_pt (ε t : ℝ) : characteristicFlow ε t (0, 0) = (0, 0) := by
  simp

/-- Identity property at $t = 0$: $\Phi_\varepsilon^0(p) = p$ for $\varepsilon \ge 0$. -/
theorem characteristicFlow_zero {ε : ℝ} (hε : 0 ≤ ε) (p : ℝ × ℝ) :
    characteristicFlow ε 0 p = p := by
  by_cases hp : p = (0, 0)
  · simp [hp]
  · rw [characteristicFlow_apply]
    simp only [hp, ↓reduceIte, mul_zero, add_zero]
    exact phaseFromActionAngle_angleFromXV hε hp

/-- Evaluation of `characteristicFlow` in action-angle coordinates for $\varepsilon \ge 0$ and
$K > 0$. -/
theorem characteristicFlow_phaseFromActionAngle {ε : ℝ} (hε : 0 ≤ ε) (t Q : ℝ) {K : ℝ}
    (hK : 0 < K) :
    characteristicFlow ε t (phaseFromActionAngle ε (Q, K)) =
      phaseFromActionAngle ε (Q + frequency ε K * t, K) := by
  have hham : hamiltonian ε (phaseFromActionAngle ε (Q, K)).1
      (phaseFromActionAngle ε (Q, K)).2 = K :=
    hamiltonian_phaseFromActionAngle hε Q hK.le
  have hp_ne : phaseFromActionAngle ε (Q, K) ≠ (0, 0) := by
    intro hzero
    have hpos : 0 < hamiltonian ε (phaseFromActionAngle ε (Q, K)).1
        (phaseFromActionAngle ε (Q, K)).2 := by rwa [hham]
    rw [hzero] at hpos
    simp at hpos
  obtain ⟨m, hm⟩ := exists_int_angleFromXV_phaseFromActionAngle hε Q hK
  rw [characteristicFlow_apply]
  simp only [hp_ne, ↓reduceIte, hham, hm]
  have hshift : Q + m * (2 * Real.pi) + frequency ε K * t =
      (Q + frequency ε K * t) + m * (2 * Real.pi) := by ring
  rw [hshift, phaseFromActionAngle_add_two_pi_mul_int hε (Q + frequency ε K * t) hK m]

/-- Conservation of the Hamiltonian along characteristics for $\varepsilon \ge 0$. -/
theorem hamiltonian_characteristicFlow {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) (p : ℝ × ℝ) :
    hamiltonian ε (characteristicFlow ε t p).1 (characteristicFlow ε t p).2 =
      hamiltonian ε p.1 p.2 := by
  by_cases hp : p = (0, 0)
  · simp [hp]
  · rw [characteristicFlow_apply]
    simp only [hp, ↓reduceIte, phaseFromActionAngle_apply]
    exact hamiltonian_phaseFromActionAngle hε _ (hamiltonian_nonneg hε p.1 p.2)

/-- Non-origin preservation under `characteristicFlow` for $\varepsilon \ge 0$. -/
theorem characteristicFlow_ne_zero_iff {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) {p : ℝ × ℝ} :
    characteristicFlow ε t p ≠ (0, 0) ↔ p ≠ (0, 0) := by
  rw [← hamiltonian_pos_iff hε, hamiltonian_characteristicFlow hε, hamiltonian_pos_iff hε]

/-- Energy-shell preservation under `characteristicFlow` for $\varepsilon \ge 0$. -/
theorem characteristicFlow_mem_energyShell_iff {ε : ℝ} (hε : 0 ≤ ε) (cₛ t : ℝ) (p : ℝ × ℝ) :
    characteristicFlow ε t p ∈ energyShell ε cₛ ↔ p ∈ energyShell ε cₛ := by
  simp only [mem_energyShell_iff, hamiltonian_characteristicFlow hε]

/-- Group/flow composition law $\Phi_\varepsilon^{-(s+t)}(p) =
\Phi_\varepsilon^{-t}(\Phi_\varepsilon^{-s}(p))$ for $\varepsilon \ge 0$. -/
theorem characteristicFlow_add {ε : ℝ} (hε : 0 ≤ ε) (s t : ℝ) (p : ℝ × ℝ) :
    characteristicFlow ε (s + t) p =
      characteristicFlow ε t (characteristicFlow ε s p) := by
  by_cases hp : p = (0, 0)
  · simp [hp]
  · have hK : 0 < hamiltonian ε p.1 p.2 :=
      (hamiltonian_pos_iff hε p.1 p.2).mpr (fun h ↦ hp (by simpa [Prod.ext_iff] using h))
    have hrt : p = phaseFromActionAngle ε (angleFromXV ε p, hamiltonian ε p.1 p.2) :=
      (phaseFromActionAngle_angleFromXV hε hp).symm
    conv_lhs => rw [hrt]
    conv_rhs => rw [hrt]
    rw [characteristicFlow_phaseFromActionAngle hε (s + t) _ hK,
      characteristicFlow_phaseFromActionAngle hε s _ hK,
      characteristicFlow_phaseFromActionAngle hε t _ hK]
    congr 1
    ext <;> [ring; rfl]

/-- Joint $C^n$ smoothness of $(t, p) \mapsto \Phi_\varepsilon^{-t}(p)$ away from the origin on
$\mathbb{R} \times (\mathbb{R}^2 \setminus \{(0, 0)\})$ for $\varepsilon \ge 0$. -/
theorem contDiffOn_characteristicFlow {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ∞} :
    ContDiffOn ℝ n (fun q : ℝ × (ℝ × ℝ) ↦ characteristicFlow ε q.1 q.2)
      (Set.univ ×ˢ ({(0, 0)}ᶜ : Set (ℝ × ℝ))) := by
  let m : ℕ∞ := max n 1
  have hm_ge : 1 ≤ m := le_max_right n 1
  have hn_le : (n : WithTop ℕ∞) ≤ m := by exact_mod_cast le_max_left n 1
  intro q₀ hq₀
  rcases q₀ with ⟨t₀, p₀⟩
  have hp₀ : p₀ ≠ (0, 0) := hq₀.2
  have hK₀ : 0 < hamiltonian ε p₀.1 p₀.2 :=
    (hamiltonian_pos_iff hε p₀.1 p₀.2).mpr (fun h ↦ hp₀ (by simpa [Prod.ext_iff] using h))
  obtain ⟨Θ, hΘ, hQK_src, hΘ_src, hΘ_symm⟩ :=
    exists_openPartialHomeomorph_phaseFromActionAngle hε (Q₀ := angleFromXV ε p₀) hK₀ hm_ge
  have hp₀_tgt : p₀ ∈ Θ.target := by
    have hmap : Θ (angleFromXV ε p₀, hamiltonian ε p₀.1 p₀.2) = p₀ := by
      rw [hΘ]
      exact phaseFromActionAngle_angleFromXV hε hp₀
    rw [← hmap]
    exact Θ.map_source hQK_src
  let W : Set (ℝ × (ℝ × ℝ)) := Set.univ ×ˢ Θ.target
  have hW_open : IsOpen W := isOpen_univ.prod Θ.open_target
  have hW_mem : (t₀, p₀) ∈ W := ⟨Set.mem_univ t₀, hp₀_tgt⟩
  let G : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun q ↦
    phaseFromActionAngle ε
      ((Θ.symm q.2).1 + frequency ε (Θ.symm q.2).2 * q.1, (Θ.symm q.2).2)
  have hG_cd : ContDiffOn ℝ m G W := by
    have hsymm_snd : ContDiffOn ℝ m (fun q : ℝ × (ℝ × ℝ) ↦ Θ.symm q.2) W :=
      hΘ_symm.comp contDiffOn_snd fun _ hq ↦ hq.2
    have hq1 : ContDiffOn ℝ m (fun q : ℝ × (ℝ × ℝ) ↦ (Θ.symm q.2).1) W :=
      contDiffOn_fst.comp hsymm_snd fun _ _ ↦ Set.mem_univ _
    have hk : ContDiffOn ℝ m (fun q : ℝ × (ℝ × ℝ) ↦ (Θ.symm q.2).2) W :=
      contDiffOn_snd.comp hsymm_snd fun _ _ ↦ Set.mem_univ _
    have hk_pos : ∀ q ∈ W, (Θ.symm q.2).2 ∈ Set.Ioi (0 : ℝ) := fun q hq ↦
      (hΘ_src (Θ.map_target hq.2)).2
    have hfreq : ContDiffOn ℝ m (fun q : ℝ × (ℝ × ℝ) ↦ frequency ε (Θ.symm q.2).2) W :=
      (contDiffOn_frequency hε (n := m)).comp hk hk_pos
    have harg : ContDiffOn ℝ m (fun q : ℝ × (ℝ × ℝ) ↦
        ((Θ.symm q.2).1 + frequency ε (Θ.symm q.2).2 * q.1, (Θ.symm q.2).2)) W :=
      (hq1.add (hfreq.mul contDiffOn_fst)).prodMk hk
    exact (contDiffOn_phaseFromActionAngle hε (n := m)).comp harg
      fun q hq ↦ ⟨Set.mem_univ _, hk_pos q hq⟩
  have hev : (fun q : ℝ × (ℝ × ℝ) ↦ characteristicFlow ε q.1 q.2) =ᶠ[𝓝 (t₀, p₀)] G := by
    filter_upwards [hW_open.mem_nhds hW_mem] with q hq
    have hsrc := hΘ_src (Θ.map_target hq.2)
    have hrt : phaseFromActionAngle ε (Θ.symm q.2) = q.2 := by
      rw [← hΘ]
      exact Θ.right_inv hq.2
    calc characteristicFlow ε q.1 q.2
        = characteristicFlow ε q.1 (phaseFromActionAngle ε ((Θ.symm q.2).1, (Θ.symm q.2).2)) := by
          rw [show ((Θ.symm q.2).1, (Θ.symm q.2).2) = Θ.symm q.2 from rfl, hrt]
      _ = G q := characteristicFlow_phaseFromActionAngle hε q.1 (Θ.symm q.2).1 hsrc.2
  have hG_at : ContDiffAt ℝ m G (t₀, p₀) := hG_cd.contDiffAt (hW_open.mem_nhds hW_mem)
  exact ((hG_at.congr_of_eventuallyEq hev).of_le hn_le).contDiffWithinAt

end CharacteristicFlow

/-! ### 3. Global Existence, Uniqueness, Support, and Nonnegativity -/

section TransportWellPosedness

/-- Candidate solution to the 1D linear transport equation constructed via `characteristicFlow`:
`transportSolution ε f₀ t p = f₀ (characteristicFlow ε t p)`. -/
def transportSolution (ε : ℝ) (f₀ : ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  f₀ (characteristicFlow ε t p)

/-- Definitional unfolding of `transportSolution`. -/
theorem transportSolution_def (ε : ℝ) (f₀ : ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    transportSolution ε f₀ t p = f₀ (characteristicFlow ε t p) := rfl

@[simp, grind =]
theorem transportSolution_apply (ε : ℝ) (f₀ : ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    transportSolution ε f₀ t p = f₀ (characteristicFlow ε t p) := rfl

/-- Initial condition recovery `transportSolution ε f₀ 0 = f₀` for $\varepsilon \ge 0$. -/
theorem transportSolution_zero {ε : ℝ} (hε : 0 ≤ ε) (f₀ : ℝ × ℝ → ℝ) :
    transportSolution ε f₀ 0 = f₀ := by
  ext p
  rw [transportSolution_apply, characteristicFlow_zero hε]

/-- Nonnegativity preservation along `transportSolution`. -/
theorem transportSolution_nonneg (ε : ℝ) {f₀ : ℝ × ℝ → ℝ} (hf₀ : ∀ q, 0 ≤ f₀ q)
    (t : ℝ) (p : ℝ × ℝ) : 0 ≤ transportSolution ε f₀ t p :=
  hf₀ _

/-- Vanishing of `transportSolution ε f₀ t` outside `energyShell ε cₛ` when
`tsupport f₀ ⊆ energyShell ε cₛ` and $\varepsilon \ge 0$. -/
theorem transportSolution_eq_zero_of_notMem_energyShell {ε cₛ : ℝ} (hε : 0 ≤ ε)
    {f₀ : ℝ × ℝ → ℝ} (hf₀_supp : tsupport f₀ ⊆ energyShell ε cₛ) (t : ℝ) {p : ℝ × ℝ}
    (hp : p ∉ energyShell ε cₛ) :
    transportSolution ε f₀ t p = 0 := by
  have hflow_not : characteristicFlow ε t p ∉ energyShell ε cₛ := by
    rwa [characteristicFlow_mem_energyShell_iff hε]
  have hnot_tsupp : characteristicFlow ε t p ∉ tsupport f₀ :=
    fun hmem ↦ hflow_not (hf₀_supp hmem)
  rw [transportSolution_apply]
  exact image_eq_zero_of_notMem_tsupport hnot_tsupp

private lemma isClosed_energyShell (ε cₛ : ℝ) : IsClosed (energyShell ε cₛ) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ hamiltonian ε p.1 p.2) :=
    (contDiff_hamiltonian ε (n := ∞)).continuous
  exact (isClosed_Ici.preimage hcont).inter (isClosed_Iic.preimage hcont)

/-- Support preservation `tsupport (transportSolution ε f₀ t) ⊆ energyShell ε cₛ` for all
$t \in \mathbb{R}$ when $\varepsilon \ge 0$ and `tsupport f₀ ⊆ energyShell ε cₛ`. -/
theorem tsupport_transportSolution_subset {ε cₛ : ℝ} (hε : 0 ≤ ε) {f₀ : ℝ × ℝ → ℝ}
    (hf₀_supp : tsupport f₀ ⊆ energyShell ε cₛ) (t : ℝ) :
    tsupport (transportSolution ε f₀ t) ⊆ energyShell ε cₛ := by
  refine closure_minimal (fun p hp ↦ ?_) (isClosed_energyShell ε cₛ)
  by_contra hnot
  exact hp (transportSolution_eq_zero_of_notMem_energyShell hε hf₀_supp t hnot)

private lemma contDiff_transportSolution {ε cₛ : ℝ} (hε : 0 ≤ ε) (hc : 0 < cₛ)
    {f₀ : ℝ × ℝ → ℝ} (hf₀_cd : ContDiff ℝ ∞ f₀) (hf₀_supp : tsupport f₀ ⊆ energyShell ε cₛ) :
    ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) ↦ transportSolution ε f₀ q.1 q.2) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t₀, p₀⟩
  by_cases hp₀ : p₀ = (0, 0)
  · subst hp₀
    let U₀ : Set (ℝ × (ℝ × ℝ)) := Set.univ ×ˢ {p : ℝ × ℝ | hamiltonian ε p.1 p.2 < cₛ}
    have hU₀_open : IsOpen U₀ :=
      isOpen_univ.prod (isOpen_Iio.preimage (contDiff_hamiltonian ε (n := ∞)).continuous)
    have hmem : (t₀, ((0 : ℝ), (0 : ℝ))) ∈ U₀ := by
      refine ⟨Set.mem_univ _, ?_⟩
      simpa [hamiltonian_apply, confiningPotential_zero] using hc
    have hev : (fun q : ℝ × (ℝ × ℝ) ↦ transportSolution ε f₀ q.1 q.2) =ᶠ[𝓝 (t₀, (0, 0))]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hU₀_open.mem_nhds hmem] with q hq
      have hlt : hamiltonian ε q.2.1 q.2.2 < cₛ := hq.2
      have hnot : q.2 ∉ energyShell ε cₛ := fun hm ↦ by
        rw [mem_energyShell_iff] at hm
        linarith [hlt, hm.1]
      exact transportSolution_eq_zero_of_notMem_energyShell hε hf₀_supp q.1 hnot
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hflow_cd : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) ↦ characteristicFlow ε q.1 q.2)
        (t₀, p₀) :=
      (contDiffOn_characteristicFlow hε (n := ⊤)).contDiffAt
        ((isOpen_univ.prod isOpen_compl_singleton).mem_nhds ⟨Set.mem_univ t₀, hp₀⟩)
    exact hf₀_cd.contDiffAt.comp (t₀, p₀) hflow_cd

/-- Global existence: if $\varepsilon \ge 0$, $c_s > 0$, $f_0 \in C^\infty(\mathbb{R}^2)$, and
$\mathrm{supp}(f_0) \subseteq \mathcal{E}_\varepsilon(c_s)$, then `transportSolution ε f₀` solves
`\eqref{eq:transport}`. -/
theorem isLinearTransportSolution_transportSolution {ε cₛ : ℝ} (hε : 0 ≤ ε) (hc : 0 < cₛ)
    {f₀ : ℝ × ℝ → ℝ} (hf₀_cd : ContDiff ℝ ∞ f₀) (hf₀_supp : tsupport f₀ ⊆ energyShell ε cₛ) :
    IsLinearTransportSolution ε (transportSolution ε f₀) := by
  have hg_cd : ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) ↦ transportSolution ε f₀ q.1 q.2) :=
    contDiff_transportSolution hε hc hf₀_cd hf₀_supp
  refine ⟨hg_cd, fun t x v ↦ ?_⟩
  by_cases hp : (x, v) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    have hconst : (fun s ↦ transportSolution ε f₀ s (0, 0)) = fun _ ↦ f₀ (0, 0) := by
      ext s
      simp [transportSolution_apply]
    rw [hconst, deriv_const]
    simp [confiningPotentialDeriv_apply]
  · let Q₀ := angleFromXV ε (x, v)
    let K₀ := hamiltonian ε x v
    have hK₀ : 0 < K₀ :=
      (hamiltonian_pos_iff hε x v).mpr (fun h ↦ hp (by simpa [Prod.ext_iff] using h))
    have hrt : phaseFromActionAngle ε (Q₀, K₀) = (x, v) := phaseFromActionAngle_angleFromXV hε hp
    have hp_eq : (xFromQK ε Q₀ K₀, vFromQK ε Q₀ K₀) = (x, v) := by
      simpa only [phaseFromActionAngle_apply] using hrt
    obtain ⟨hx_eq, hv_eq⟩ := Prod.mk.inj hp_eq
    have htrans := transportOp_actionAnglePullback_eq hε hg_cd t Q₀ hK₀
    rw [hx_eq, hv_eq] at htrans
    rw [← htrans, transportOp_apply]
    let φ : ℝ → ℝ := fun q ↦ f₀ (phaseFromActionAngle ε (q, K₀))
    have hφ_cd : ContDiff ℝ ∞ φ := by
      have hphase : ContDiff ℝ ∞ (fun q : ℝ ↦ phaseFromActionAngle ε (q, K₀)) :=
        contDiffOn_univ.mp ((contDiffOn_phaseFromActionAngle hε (n := ⊤)).comp
          (contDiff_id.prodMk contDiff_const).contDiffOn fun q _ ↦ ⟨Set.mem_univ _, hK₀⟩)
      exact hf₀_cd.comp hphase
    have hpull : ∀ s q : ℝ,
        actionAnglePullback ε (transportSolution ε f₀) s q K₀ =
          φ (q + frequency ε K₀ * s) := fun s q ↦ by
      simp only [actionAnglePullback_apply, transportSolution_apply,
        characteristicFlow_phaseFromActionAngle hε s q hK₀, φ]
    have ht_fun : (fun s ↦ actionAnglePullback ε (transportSolution ε f₀) s Q₀ K₀) =
        fun s ↦ φ (Q₀ + frequency ε K₀ * s) := funext fun s ↦ hpull s Q₀
    have hq_fun : (fun q ↦ actionAnglePullback ε (transportSolution ε f₀) t q K₀) =
        fun q ↦ φ (q + frequency ε K₀ * t) := funext fun q ↦ hpull t q
    have hdt : HasDerivAt (fun s ↦ φ (Q₀ + frequency ε K₀ * s))
        (deriv φ (Q₀ + frequency ε K₀ * t) * frequency ε K₀) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ Q₀ + frequency ε K₀ * s) (frequency ε K₀) t := by
        simpa using ((hasDerivAt_id t).const_mul (frequency ε K₀)).const_add Q₀
      exact (hφ_cd.differentiable (by simp) _).hasDerivAt.comp t hlin
    have hdq : HasDerivAt (fun q ↦ φ (q + frequency ε K₀ * t))
        (deriv φ (Q₀ + frequency ε K₀ * t)) Q₀ := by
      have hlin : HasDerivAt (fun q : ℝ ↦ q + frequency ε K₀ * t) 1 Q₀ := by
        simpa using (hasDerivAt_id Q₀).add_const (frequency ε K₀ * t)
      have hcomp := (hφ_cd.differentiable (by simp) _).hasDerivAt.comp Q₀ hlin
      simpa [Function.comp_def] using hcomp
    rw [ht_fun, hq_fun, hdt.deriv, hdq.deriv]
    ring

/-- Uniqueness along characteristics: any smooth solution to `\eqref{eq:transport}` satisfies
$f(t, p) = f(0, \Phi_\varepsilon^{-t}(p))$ for $\varepsilon \ge 0$. -/
theorem isLinearTransportSolution_eq_transportSolution {ε : ℝ} (hε : 0 ≤ ε)
    {f : ℝ → ℝ × ℝ → ℝ} (hf : IsLinearTransportSolution ε f) (t : ℝ) (p : ℝ × ℝ) :
    f t p = transportSolution ε (f 0) t p := by
  by_cases hp : p = (0, 0)
  · subst hp
    have hdiff : Differentiable ℝ (fun s ↦ f s (0, 0)) :=
      (hf.contDiff.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
    have hzero : ∀ s : ℝ, deriv (fun r ↦ f r (0, 0)) s = 0 := fun s ↦ by
      have hpde := hf.pde_eq s 0 0
      simp only [confiningPotentialDeriv_apply] at hpde
      linarith
    rw [transportSolution_apply, characteristicFlow_zero_pt]
    exact is_const_of_deriv_eq_zero hdiff hzero t 0
  · let Q := angleFromXV ε p
    let K := hamiltonian ε p.1 p.2
    have hK : 0 < K :=
      (hamiltonian_pos_iff hε p.1 p.2).mpr (fun h ↦ hp (by simpa [Prod.ext_iff] using h))
    have hF_cd : ContDiffOn ℝ 1
        (fun q : ℝ × ℝ × ℝ ↦ actionAnglePullback ε f q.1 q.2.1 q.2.2)
        (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) :=
      (contDiffOn_actionAnglePullback hε hf.contDiff).of_le (by simp)
    have htrans : ∀ s q k, k ∈ Set.Ioi (0 : ℝ) →
        transportOp (frequency ε) (actionAnglePullback ε f) s q k = 0 :=
      fun s q k hk ↦ transportOp_actionAnglePullback_eq_zero hε hf s q hk
    have hchar := eq_at_zero_of_transportOp_eq_zero isOpen_Ioi hF_cd htrans (t := t) (Q := Q) hK
    have hp_eq : phaseFromActionAngle ε (Q, K) = p := phaseFromActionAngle_angleFromXV hε hp
    calc f t p
        = actionAnglePullback ε f t Q K := by rw [actionAnglePullback_apply, hp_eq]
      _ = actionAnglePullback ε f 0 (Q + frequency ε K * t) K := hchar
      _ = transportSolution ε (f 0) t p := by
          rw [actionAnglePullback_apply, transportSolution_apply, characteristicFlow_apply]
          simp only [hp, ↓reduceIte, Q, K]

/-- Energy-shell support preservation for any smooth solution to `\eqref{eq:transport}` with
$\varepsilon \ge 0$. -/
theorem tsupport_isLinearTransportSolution_subset {ε cₛ : ℝ} (hε : 0 ≤ ε)
    {f : ℝ → ℝ × ℝ → ℝ} (hf : IsLinearTransportSolution ε f)
    (hf₀_supp : tsupport (f 0) ⊆ energyShell ε cₛ) (t : ℝ) :
    tsupport (f t) ⊆ energyShell ε cₛ := by
  have heq : f t = transportSolution ε (f 0) t :=
    funext (isLinearTransportSolution_eq_transportSolution hε hf t)
  rw [heq]
  exact tsupport_transportSolution_subset hε hf₀_supp t

/-- Nonnegativity preservation for any smooth solution to `\eqref{eq:transport}` with
$\varepsilon \ge 0$. -/
theorem isLinearTransportSolution_nonneg {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ × ℝ → ℝ}
    (hf : IsLinearTransportSolution ε f) (hf₀_nonneg : ∀ q, 0 ≤ f 0 q) (t : ℝ) (p : ℝ × ℝ) :
    0 ≤ f t p := by
  rw [isLinearTransportSolution_eq_transportSolution hε hf t p]
  exact transportSolution_nonneg ε hf₀_nonneg t p

/-- Well-posedness of `\eqref{eq:transport}` (`\label{thm:main}`): for $\varepsilon \ge 0$,
$c_s > 0$, $f_0 \in C^\infty(\mathbb{R}^2)$ supported in `energyShell ε cₛ`, there exists a
unique classical solution $f$ with $f(0) = f_0$. -/
theorem exists_unique_isLinearTransportSolution_of_energyShell {ε cₛ : ℝ} (hε : 0 ≤ ε)
    (hc : 0 < cₛ) {f₀ : ℝ × ℝ → ℝ} (hf₀_cd : ContDiff ℝ ∞ f₀)
    (hf₀_supp : tsupport f₀ ⊆ energyShell ε cₛ) :
    ∃! f : ℝ → ℝ × ℝ → ℝ, IsLinearTransportSolution ε f ∧ f 0 = f₀ := by
  refine ⟨transportSolution ε f₀,
    ⟨isLinearTransportSolution_transportSolution hε hc hf₀_cd hf₀_supp,
      transportSolution_zero hε f₀⟩, ?_⟩
  rintro f ⟨hf_sol, hf_init⟩
  ext t p
  rw [isLinearTransportSolution_eq_transportSolution hε hf_sol t p, hf_init]

/-- Uniform spatial and velocity support bound for `hasDerivAt_time_poissonPotential` when
`f` solves `\eqref{eq:transport}` with initial support inside `energyShell ε cₛ` and
$\varepsilon \ge 0$. -/
theorem energyShell_uniform_support_bound {ε cₛ : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ × ℝ → ℝ}
    (hf : IsLinearTransportSolution ε f) (hf₀_supp : tsupport (f 0) ⊆ energyShell ε cₛ) :
    ∀ T : ℝ, 0 ≤ T → ∃ R : ℝ,
      ∀ t ∈ Set.Icc (-T) T, ∀ x v : ℝ, R < |x| ∨ R < |v| → f t (x, v) = 0 := by
  intro T _
  refine ⟨Real.sqrt (2 * cₛ⁻¹), fun t _ x v hxv ↦ ?_⟩
  have hnot_shell : (x, v) ∉ energyShell ε cₛ := fun hmem ↦ by
    rcases hxv with hx | hv
    · linarith [abs_fst_le_of_mem_energyShell hε hmem]
    · linarith [abs_snd_le_of_mem_energyShell hε hmem]
  have hnot_tsupp : (x, v) ∉ tsupport (f t) :=
    fun hmem ↦ hnot_shell (tsupport_isLinearTransportSolution_subset hε hf hf₀_supp t hmem)
  exact image_eq_zero_of_notMem_tsupport hnot_tsupp

/-- Support vanishing of the action-angle pullback outside $K \in [c_s, c_s^{-1}]$ when
$\varepsilon \ge 0$, $c_s > 0$, and $\mathrm{supp}(f(0)) \subseteq \mathcal{E}_\varepsilon(c_s)$.
-/
theorem actionAnglePullback_eq_zero_of_not_mem_Icc {ε cₛ : ℝ} (hε : 0 ≤ ε) (hc : 0 < cₛ)
    {f : ℝ → ℝ × ℝ → ℝ} (hf : IsLinearTransportSolution ε f)
    (hf₀_supp : tsupport (f 0) ⊆ energyShell ε cₛ) {t Q K : ℝ} (hK : K ∉ Set.Icc cₛ cₛ⁻¹) :
    actionAnglePullback ε f t Q K = 0 := by
  have hnot_shell : phaseFromActionAngle ε (Q, K) ∉ energyShell ε cₛ := by
    intro hmem
    by_cases hK₀ : 0 ≤ K
    · rw [mem_energyShell_iff, phaseFromActionAngle_apply,
        hamiltonian_phaseFromActionAngle hε Q hK₀] at hmem
      exact hK hmem
    · push Not at hK₀
      have hsq : Real.sqrt (2 * K) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
      have hp0 : phaseFromActionAngle ε (Q, K) = (0, 0) := by
        simp [phaseFromActionAngle_apply, xFromChiH_apply, vFromChiH_apply, hsq]
      rw [hp0, mem_energyShell_iff, hamiltonian_apply, confiningPotential_zero] at hmem
      linarith [hmem.1]
  have hnot_tsupp : phaseFromActionAngle ε (Q, K) ∉ tsupport (f t) :=
    fun hmem ↦ hnot_shell (tsupport_isLinearTransportSolution_subset hε hf hf₀_supp t hmem)
  rw [actionAnglePullback_apply]
  exact image_eq_zero_of_notMem_tsupport hnot_tsupp

end TransportWellPosedness

/-! ### 4. Uniform L∞ Commuting-Field Estimate (Lemma 4.2) -/

section UniformInfinityEstimate

private lemma periodic_deriv_K_and_iteratedDeriv_two_bound {Φ : ℝ × ℝ → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ (Set.univ ×ˢ Set.Ioi 0))
    (hper : ∀ K ∈ Set.Ioi (0 : ℝ), Function.Periodic (fun q ↦ Φ (q, K)) (2 * Real.pi))
    {cₛ : ℝ} (hc : 0 < cₛ) :
    ∃ M ≥ 0, ∀ q : ℝ, ∀ K ∈ Set.Icc (cₛ / 2) (2 * cₛ⁻¹),
      |deriv (fun k ↦ Φ (q, k)) K| ≤ M ∧ |iteratedDeriv 2 (fun k ↦ Φ (q, k)) K| ≤ M := by
  let U : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioi (0 : ℝ)
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioi
  let D₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ Φ p (0, 1)
  let D₂ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ D₁ p (0, 1)
  have hD₁_cd : ContDiffOn ℝ ∞ D₁ U :=
    (hΦ.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const
  have hD₂_cd : ContDiffOn ℝ ∞ D₂ U :=
    (hD₁_cd.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const
  have hD₁_eq : ∀ q : ℝ, ∀ K ∈ Set.Ioi (0 : ℝ),
      deriv (fun k ↦ Φ (q, k)) K = D₁ (q, K) := by
    intro q K hK
    have hdiff : DifferentiableAt ℝ Φ (q, K) :=
      (hΦ.contDiffAt (hU.mem_nhds ⟨Set.mem_univ _, hK⟩)).differentiableAt (by simp)
    have hpath : HasDerivAt (fun k : ℝ ↦ (q, k)) (0, 1) K :=
      (hasDerivAt_const K q).prodMk (hasDerivAt_id K)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt K hpath).deriv
  have hD₂_eq : ∀ q : ℝ, ∀ K ∈ Set.Ioi (0 : ℝ),
      iteratedDeriv 2 (fun k ↦ Φ (q, k)) K = D₂ (q, K) := by
    intro q K hK
    have hev : (fun k ↦ deriv (fun r ↦ Φ (q, r)) k) =ᶠ[𝓝 K] fun k ↦ D₁ (q, k) := by
      filter_upwards [isOpen_Ioi.mem_nhds hK] with k hk
      exact hD₁_eq q k hk
    have hdiff : DifferentiableAt ℝ D₁ (q, K) :=
      (hD₁_cd.contDiffAt (hU.mem_nhds ⟨Set.mem_univ _, hK⟩)).differentiableAt (by simp)
    have hpath : HasDerivAt (fun k : ℝ ↦ (q, k)) (0, 1) K :=
      (hasDerivAt_const K q).prodMk (hasDerivAt_id K)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    exact (hdiff.hasFDerivAt.comp_hasDerivAt K hpath).deriv
  let Kset : Set (ℝ × ℝ) := Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (cₛ / 2) (2 * cₛ⁻¹)
  have hKset_cpt : IsCompact Kset := isCompact_Icc.prod isCompact_Icc
  have hKset_sub : Kset ⊆ U := by
    rintro ⟨u, k⟩ ⟨_, hk⟩
    exact ⟨Set.mem_univ u, Set.mem_Ioi.mpr (by linarith [hc, hk.1])⟩
  obtain ⟨M₁, hM₁⟩ := hKset_cpt.exists_bound_of_continuousOn (hD₁_cd.continuousOn.mono hKset_sub)
  obtain ⟨M₂, hM₂⟩ := hKset_cpt.exists_bound_of_continuousOn (hD₂_cd.continuousOn.mono hKset_sub)
  refine ⟨max (max M₁ M₂) 0, le_max_right _ _, fun q K hK ↦ ?_⟩
  have hK_pos : K ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [hc, hK.1])
  have hper_D₁ : Function.Periodic (fun u ↦ D₁ (u, K)) (2 * Real.pi) := fun u ↦ by
    dsimp only
    have hev : (fun k ↦ Φ (u + 2 * Real.pi, k)) =ᶠ[𝓝 K] fun k ↦ Φ (u, k) := by
      filter_upwards [isOpen_Ioi.mem_nhds hK_pos] with k hk
      exact hper k hk u
    rw [← hD₁_eq (u + 2 * Real.pi) K hK_pos, ← hD₁_eq u K hK_pos, hev.deriv_eq]
  have hper_D₂ : Function.Periodic (fun u ↦ D₂ (u, K)) (2 * Real.pi) := fun u ↦ by
    dsimp only
    have hev : (fun k ↦ Φ (u + 2 * Real.pi, k)) =ᶠ[𝓝 K] fun k ↦ Φ (u, k) := by
      filter_upwards [isOpen_Ioi.mem_nhds hK_pos] with k hk
      exact hper k hk u
    rw [← hD₂_eq (u + 2 * Real.pi) K hK_pos, ← hD₂_eq u K hK_pos, hev.iteratedDeriv_eq]
  let q₀ : ℝ := Int.fract (q / (2 * Real.pi)) * (2 * Real.pi)
  have hq₀ : q₀ ∈ Set.Ico 0 (2 * Real.pi) :=
    Int.fract_div_mul_self_mem_Ico (2 * Real.pi) q Real.two_pi_pos
  have hq_eq : q = q₀ + ⌊q / (2 * Real.pi)⌋ • (2 * Real.pi) :=
    (Int.fract_div_mul_self_add_zsmul_eq (2 * Real.pi) q Real.two_pi_pos.ne').symm
  have hmem : (q₀, K) ∈ Kset := ⟨Set.Ico_subset_Icc_self hq₀, hK⟩
  rw [hD₁_eq q K hK_pos, hD₂_eq q K hK_pos, hq_eq]
  change |(fun u ↦ D₁ (u, K)) (q₀ + ⌊q / (2 * Real.pi)⌋ • (2 * Real.pi))| ≤ max (max M₁ M₂) 0 ∧
    |(fun u ↦ D₂ (u, K)) (q₀ + ⌊q / (2 * Real.pi)⌋ • (2 * Real.pi))| ≤ max (max M₁ M₂) 0
  rw [(hper_D₁.zsmul ⌊q / (2 * Real.pi)⌋) q₀, (hper_D₂.zsmul ⌊q / (2 * Real.pi)⌋) q₀]
  exact ⟨(Real.norm_eq_abs _ ▸ hM₁ (q₀, K) hmem).trans
      ((le_max_left _ _).trans (le_max_left _ _)),
    (Real.norm_eq_abs _ ▸ hM₂ (q₀, K) hmem).trans
      ((le_max_right _ _).trans (le_max_left _ _))⟩

private lemma fderiv_fderiv_eval_basis {f₀ : ℝ × ℝ → ℝ} (hf₀ : ContDiff ℝ ∞ f₀) (p : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ f₀) p (1, 0) (1, 0) = partialDerivXY 2 0 f₀ p ∧
      fderiv ℝ (fderiv ℝ f₀) p (1, 0) (0, 1) = partialDerivXY 1 1 f₀ p ∧
      fderiv ℝ (fderiv ℝ f₀) p (0, 1) (1, 0) = partialDerivXY 1 1 f₀ p ∧
      fderiv ℝ (fderiv ℝ f₀) p (0, 1) (0, 1) = partialDerivXY 0 2 f₀ p := by
  have hdiff : Differentiable ℝ f₀ := hf₀.differentiable (by simp)
  have hDf_cd : ContDiff ℝ ∞ (fderiv ℝ f₀) := hf₀.fderiv_right (m := ∞) (by simp)
  have hX_cd : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ partialX f₀ z.1 z.2) := by
    have heq : (fun z : ℝ × ℝ ↦ partialX f₀ z.1 z.2) = fun z ↦ fderiv ℝ f₀ z (1, 0) :=
      funext (partialX_eq_fderiv_dir hdiff)
    rw [heq]
    exact hDf_cd.clm_apply contDiff_const
  have hV_cd : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ partialV f₀ z.1 z.2) := by
    have heq : (fun z : ℝ × ℝ ↦ partialV f₀ z.1 z.2) = fun z ↦ fderiv ℝ f₀ z (0, 1) :=
      funext (partialV_eq_fderiv_dir hdiff)
    rw [heq]
    exact hDf_cd.clm_apply contDiff_const
  have hX_diff : Differentiable ℝ (fun z : ℝ × ℝ ↦ partialX f₀ z.1 z.2) :=
    hX_cd.differentiable (by simp)
  have hV_diff : Differentiable ℝ (fun z : ℝ × ℝ ↦ partialV f₀ z.1 z.2) :=
    hV_cd.differentiable (by simp)
  have hflip : ∀ u v : ℝ × ℝ,
      fderiv ℝ (fderiv ℝ f₀) p u v = fderiv ℝ (fun y ↦ fderiv ℝ f₀ y v) p u := fun u v ↦ by
    have hD := ((hf₀.contDiffAt (x := p)).hasFDerivAt_fderiv_apply (n := ∞) (by simp) v).fderiv
    simpa [ContinuousLinearMap.flip_apply] using (DFunLike.congr_fun hD u).symm
  have hsymm : fderiv ℝ (fderiv ℝ f₀) p (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ f₀) p (1, 0) (0, 1) :=
    (hf₀.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hX_fn : (fun y : ℝ × ℝ ↦ fderiv ℝ f₀ y (1, 0)) = fun y ↦ partialX f₀ y.1 y.2 :=
    funext fun y ↦ (partialX_eq_fderiv_dir hdiff y).symm
  have hV_fn : (fun y : ℝ × ℝ ↦ fderiv ℝ f₀ y (0, 1)) = fun y ↦ partialV f₀ y.1 y.2 :=
    funext fun y ↦ (partialV_eq_fderiv_dir hdiff y).symm
  have h20 : fderiv ℝ (fderiv ℝ f₀) p (1, 0) (1, 0) = partialDerivXY 2 0 f₀ p := by
    rw [hflip, hX_fn, ← partialX_eq_fderiv_dir hX_diff p]
    simp [partialDerivXY_succ_left, partialDerivXY_zero_zero]
  have h11 : fderiv ℝ (fderiv ℝ f₀) p (1, 0) (0, 1) = partialDerivXY 1 1 f₀ p := by
    rw [hflip, hV_fn, ← partialX_eq_fderiv_dir hV_diff p]
    simp [partialDerivXY_succ_left, partialDerivXY_zero_succ, partialDerivXY_zero_zero]
  have h02 : fderiv ℝ (fderiv ℝ f₀) p (0, 1) (0, 1) = partialDerivXY 0 2 f₀ p := by
    rw [hflip, hV_fn, ← partialV_eq_fderiv_dir hV_diff p]
    simp [partialDerivXY_zero_succ, partialDerivXY_zero_zero]
  exact ⟨h20, h11, hsymm.trans h11, h02⟩

private lemma fderiv_eval_pair {f₀ : ℝ × ℝ → ℝ} (hf₀ : ContDiff ℝ ∞ f₀) (p : ℝ × ℝ)
    (u₁ u₂ : ℝ) :
    fderiv ℝ f₀ p (u₁, u₂) = u₁ * partialDerivXY 1 0 f₀ p + u₂ * partialDerivXY 0 1 f₀ p := by
  have hdiff : Differentiable ℝ f₀ := hf₀.differentiable (by simp)
  have hsplit : (u₁, u₂) = u₁ • ((1 : ℝ), (0 : ℝ)) + u₂ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← partialX_eq_fderiv_dir hdiff p, ← partialV_eq_fderiv_dir hdiff p]
  simp [partialDerivXY_succ_left, partialDerivXY_zero_succ, partialDerivXY_zero_zero]

private lemma abs_iteratedDeriv_two_comp_pair_le {x v : ℝ → ℝ} {M K : ℝ} (hM0 : 0 ≤ M) (hK : 0 < K)
    (hx_cd : ContDiffOn ℝ ∞ x (Set.Ioi 0)) (hv_cd : ContDiffOn ℝ ∞ v (Set.Ioi 0))
    (hMx : |deriv x K| ≤ M ∧ |iteratedDeriv 2 x K| ≤ M)
    (hMv : |deriv v K| ≤ M ∧ |iteratedDeriv 2 v K| ≤ M)
    {f₀ : ℝ × ℝ → ℝ} (hf₀_cs : HasCompactSupport f₀) (hf₀_cd : ContDiff ℝ ∞ f₀) :
    |iteratedDeriv 2 (fun k ↦ f₀ (x k, v k)) K| ≤
      (1 + 2 * M + 4 * M ^ 2) * c2SupNorm f₀ := by
  let γ : ℝ → ℝ × ℝ := fun k ↦ (x k, v k)
  let p : ℝ × ℝ := γ K
  have hsup_nonneg : 0 ≤ c2SupNorm f₀ := c2SupNorm_nonneg f₀
  have hγ_cd : ContDiffOn ℝ ∞ γ (Set.Ioi 0) := hx_cd.prodMk hv_cd
  have hx_diff : DifferentiableAt ℝ x K :=
    (hx_cd.contDiffAt (isOpen_Ioi.mem_nhds hK)).differentiableAt (by simp)
  have hv_diff : DifferentiableAt ℝ v K :=
    (hv_cd.contDiffAt (isOpen_Ioi.mem_nhds hK)).differentiableAt (by simp)
  have hγ_at : ContDiffAt ℝ 2 γ K :=
    (hγ_cd.of_le (by simp)).contDiffAt (isOpen_Ioi.mem_nhds hK)
  have hf₀_at : ContDiffAt ℝ 2 f₀ p := (hf₀_cd.contDiffAt (x := p)).of_le (by simp)
  change |iteratedDeriv 2 (f₀ ∘ γ) K| ≤ _
  rw [TauCeti.iteratedDeriv_two_comp (f := f₀) (γ := γ) (t := K) hf₀_at hγ_at]
  have hderiv_γ : deriv γ K = (deriv x K, deriv v K) :=
    (hx_diff.hasDerivAt.prodMk hv_diff.hasDerivAt).deriv
  have hderiv_γ_ev : deriv γ =ᶠ[𝓝 K] fun k ↦ (deriv x k, deriv v k) := by
    filter_upwards [isOpen_Ioi.mem_nhds hK] with k hk
    have hxk : DifferentiableAt ℝ x k :=
      (hx_cd.contDiffAt (isOpen_Ioi.mem_nhds hk)).differentiableAt (by simp)
    have hvk : DifferentiableAt ℝ v k :=
      (hv_cd.contDiffAt (isOpen_Ioi.mem_nhds hk)).differentiableAt (by simp)
    exact (hxk.hasDerivAt.prodMk hvk.hasDerivAt).deriv
  have hx'_diff : DifferentiableAt ℝ (deriv x) K :=
    ((hx_cd.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)).contDiffAt
      (isOpen_Ioi.mem_nhds hK)).differentiableAt (by simp)
  have hv'_diff : DifferentiableAt ℝ (deriv v) K :=
    ((hv_cd.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)).contDiffAt
      (isOpen_Ioi.mem_nhds hK)).differentiableAt (by simp)
  have hiter2_γ : iteratedDeriv 2 γ K = (iteratedDeriv 2 x K, iteratedDeriv 2 v K) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_γ_ev.deriv_eq,
      (hx'_diff.hasDerivAt.prodMk hv'_diff.hasDerivAt).deriv,
      ← iteratedDeriv_one (f := x), ← iteratedDeriv_succ,
      ← iteratedDeriv_one (f := v), ← iteratedDeriv_succ]
  rw [hderiv_γ, hiter2_γ, fderiv_eval_pair hf₀_cd p]
  obtain ⟨h20, h11, h11', h02⟩ := fderiv_fderiv_eval_basis hf₀_cd p
  have hbilin : fderiv ℝ (fderiv ℝ f₀) p (deriv x K, deriv v K) (deriv x K, deriv v K) =
      deriv x K * deriv x K * partialDerivXY 2 0 f₀ p +
      deriv x K * deriv v K * partialDerivXY 1 1 f₀ p +
      deriv v K * deriv x K * partialDerivXY 1 1 f₀ p +
      deriv v K * deriv v K * partialDerivXY 0 2 f₀ p := by
    have hsplit : (deriv x K, deriv v K) =
        deriv x K • ((1 : ℝ), (0 : ℝ)) + deriv v K • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hsplit]
    simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, h20, h11, h11', h02]
    ring
  rw [hbilin]
  have hb10 : |partialDerivXY 1 0 f₀ p| ≤ c2SupNorm f₀ :=
    abs_le_c2SupNorm hf₀_cs hf₀_cd (by norm_num) p
  have hb01 : |partialDerivXY 0 1 f₀ p| ≤ c2SupNorm f₀ :=
    abs_le_c2SupNorm hf₀_cs hf₀_cd (by norm_num) p
  have hb20 : |partialDerivXY 2 0 f₀ p| ≤ c2SupNorm f₀ :=
    abs_le_c2SupNorm hf₀_cs hf₀_cd (by norm_num) p
  have hb11 : |partialDerivXY 1 1 f₀ p| ≤ c2SupNorm f₀ :=
    abs_le_c2SupNorm hf₀_cs hf₀_cd (by norm_num) p
  have hb02 : |partialDerivXY 0 2 f₀ p| ≤ c2SupNorm f₀ :=
    abs_le_c2SupNorm hf₀_cs hf₀_cd (by norm_num) p
  have hprod_bound : ∀ a b t : ℝ, |a| ≤ M → |b| ≤ M → |t| ≤ c2SupNorm f₀ →
      |a * b * t| ≤ M ^ 2 * c2SupNorm f₀ := fun a b t ha hb ht ↦ by
    rw [abs_mul, abs_mul]
    calc |a| * |b| * |t| ≤ M * M * c2SupNorm f₀ :=
          mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hM0) ht (abs_nonneg _) (by positivity)
      _ = M ^ 2 * c2SupNorm f₀ := by ring
  have haa := hprod_bound _ _ _ hMx.1 hMx.1 hb20
  have hab := hprod_bound _ _ _ hMx.1 hMv.1 hb11
  have hba := hprod_bound _ _ _ hMv.1 hMx.1 hb11
  have hbb := hprod_bound _ _ _ hMv.1 hMv.1 hb02
  have hc1 : |iteratedDeriv 2 x K * partialDerivXY 1 0 f₀ p| ≤ M * c2SupNorm f₀ := by
    rw [abs_mul]
    exact mul_le_mul hMx.2 hb10 (abs_nonneg _) hM0
  have hc2 : |iteratedDeriv 2 v K * partialDerivXY 0 1 f₀ p| ≤ M * c2SupNorm f₀ := by
    rw [abs_mul]
    exact mul_le_mul hMv.2 hb01 (abs_nonneg _) hM0
  have hquad_tri : |deriv x K * deriv x K * partialDerivXY 2 0 f₀ p +
        deriv x K * deriv v K * partialDerivXY 1 1 f₀ p +
        deriv v K * deriv x K * partialDerivXY 1 1 f₀ p +
        deriv v K * deriv v K * partialDerivXY 0 2 f₀ p| ≤ 4 * M ^ 2 * c2SupNorm f₀ := by
    calc |deriv x K * deriv x K * partialDerivXY 2 0 f₀ p +
          deriv x K * deriv v K * partialDerivXY 1 1 f₀ p +
          deriv v K * deriv x K * partialDerivXY 1 1 f₀ p +
          deriv v K * deriv v K * partialDerivXY 0 2 f₀ p|
        ≤ |deriv x K * deriv x K * partialDerivXY 2 0 f₀ p +
            deriv x K * deriv v K * partialDerivXY 1 1 f₀ p +
            deriv v K * deriv x K * partialDerivXY 1 1 f₀ p| +
          |deriv v K * deriv v K * partialDerivXY 0 2 f₀ p| := abs_add_le _ _
      _ ≤ (|deriv x K * deriv x K * partialDerivXY 2 0 f₀ p +
            deriv x K * deriv v K * partialDerivXY 1 1 f₀ p| +
          |deriv v K * deriv x K * partialDerivXY 1 1 f₀ p|) +
          |deriv v K * deriv v K * partialDerivXY 0 2 f₀ p| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (|deriv x K * deriv x K * partialDerivXY 2 0 f₀ p| +
            |deriv x K * deriv v K * partialDerivXY 1 1 f₀ p| +
          |deriv v K * deriv x K * partialDerivXY 1 1 f₀ p|) +
          |deriv v K * deriv v K * partialDerivXY 0 2 f₀ p| :=
          add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ (M ^ 2 * c2SupNorm f₀ + M ^ 2 * c2SupNorm f₀ + M ^ 2 * c2SupNorm f₀) +
          M ^ 2 * c2SupNorm f₀ :=
          add_le_add (add_le_add (add_le_add haa hab) hba) hbb
      _ = 4 * M ^ 2 * c2SupNorm f₀ := by ring
  have hlin_tri : |iteratedDeriv 2 x K * partialDerivXY 1 0 f₀ p +
        iteratedDeriv 2 v K * partialDerivXY 0 1 f₀ p| ≤ 2 * M * c2SupNorm f₀ := by
    calc |iteratedDeriv 2 x K * partialDerivXY 1 0 f₀ p +
          iteratedDeriv 2 v K * partialDerivXY 0 1 f₀ p|
        ≤ |iteratedDeriv 2 x K * partialDerivXY 1 0 f₀ p| +
          |iteratedDeriv 2 v K * partialDerivXY 0 1 f₀ p| := abs_add_le _ _
      _ ≤ M * c2SupNorm f₀ + M * c2SupNorm f₀ := add_le_add hc1 hc2
      _ = 2 * M * c2SupNorm f₀ := by ring
  calc |deriv x K * deriv x K * partialDerivXY 2 0 f₀ p +
        deriv x K * deriv v K * partialDerivXY 1 1 f₀ p +
        deriv v K * deriv x K * partialDerivXY 1 1 f₀ p +
        deriv v K * deriv v K * partialDerivXY 0 2 f₀ p +
        (iteratedDeriv 2 x K * partialDerivXY 1 0 f₀ p +
          iteratedDeriv 2 v K * partialDerivXY 0 1 f₀ p)|
      ≤ 4 * M ^ 2 * c2SupNorm f₀ + 2 * M * c2SupNorm f₀ :=
        (abs_add_le _ _).trans (add_le_add hquad_tri hlin_tri)
    _ ≤ (1 + 2 * M + 4 * M ^ 2) * c2SupNorm f₀ := by linarith

private lemma abs_iteratedDeriv_comp_pair_le {x v : ℝ → ℝ} {M K : ℝ} (hM0 : 0 ≤ M) (hK : 0 < K)
    (hx_cd : ContDiffOn ℝ ∞ x (Set.Ioi 0)) (hv_cd : ContDiffOn ℝ ∞ v (Set.Ioi 0))
    (hMx : |deriv x K| ≤ M ∧ |iteratedDeriv 2 x K| ≤ M)
    (hMv : |deriv v K| ≤ M ∧ |iteratedDeriv 2 v K| ≤ M)
    {f₀ : ℝ × ℝ → ℝ} (hf₀_cs : HasCompactSupport f₀) (hf₀_cd : ContDiff ℝ ∞ f₀)
    {ℓ : ℕ} (hℓ : ℓ ≤ 2) :
    |iteratedDeriv ℓ (fun k ↦ f₀ (x k, v k)) K| ≤
      (1 + 2 * M + 4 * M ^ 2) * c2SupNorm f₀ := by
  let γ : ℝ → ℝ × ℝ := fun k ↦ (x k, v k)
  let p : ℝ × ℝ := γ K
  have hC_ge_one : 1 ≤ 1 + 2 * M + 4 * M ^ 2 := by nlinarith [sq_nonneg M]
  have hsup_nonneg : 0 ≤ c2SupNorm f₀ := c2SupNorm_nonneg f₀
  rcases Nat.le_succ_iff.mp hℓ with hℓ1 | rfl
  · rcases Nat.le_succ_iff.mp hℓ1 with hℓ0 | rfl
    · have : ℓ = 0 := Nat.le_zero.mp hℓ0
      subst this
      rw [iteratedDeriv_zero]
      have h00 : f₀ p = partialDerivXY 0 0 f₀ p := by simp [partialDerivXY_zero_zero]
      change |f₀ p| ≤ _
      rw [h00]
      exact (abs_le_c2SupNorm hf₀_cs hf₀_cd (by norm_num) p).trans
        (le_mul_of_one_le_left hsup_nonneg hC_ge_one)
    · change |iteratedDeriv 1 (f₀ ∘ γ) K| ≤ _
      rw [iteratedDeriv_one]
      have hdiff : Differentiable ℝ f₀ := hf₀_cd.differentiable (by simp)
      have hx_diff : DifferentiableAt ℝ x K :=
        (hx_cd.contDiffAt (isOpen_Ioi.mem_nhds hK)).differentiableAt (by simp)
      have hv_diff : DifferentiableAt ℝ v K :=
        (hv_cd.contDiffAt (isOpen_Ioi.mem_nhds hK)).differentiableAt (by simp)
      have hcomp := (hdiff p).hasFDerivAt.comp_hasDerivAt K
        (hx_diff.hasDerivAt.prodMk hv_diff.hasDerivAt)
      rw [hcomp.deriv, fderiv_eval_pair hf₀_cd p]
      have hb10 : |partialDerivXY 1 0 f₀ p| ≤ c2SupNorm f₀ :=
        abs_le_c2SupNorm hf₀_cs hf₀_cd (by norm_num) p
      have hb01 : |partialDerivXY 0 1 f₀ p| ≤ c2SupNorm f₀ :=
        abs_le_c2SupNorm hf₀_cs hf₀_cd (by norm_num) p
      have h1 : |deriv x K * partialDerivXY 1 0 f₀ p| ≤ M * c2SupNorm f₀ := by
        rw [abs_mul]
        exact mul_le_mul hMx.1 hb10 (abs_nonneg _) hM0
      have h2 : |deriv v K * partialDerivXY 0 1 f₀ p| ≤ M * c2SupNorm f₀ := by
        rw [abs_mul]
        exact mul_le_mul hMv.1 hb01 (abs_nonneg _) hM0
      have hsum : |deriv x K * partialDerivXY 1 0 f₀ p + deriv v K * partialDerivXY 0 1 f₀ p| ≤
          (2 * M) * c2SupNorm f₀ :=
        (abs_add_le _ _).trans (by linarith)
      have hle : 2 * M ≤ 1 + 2 * M + 4 * M ^ 2 := by nlinarith [sq_nonneg M]
      exact hsum.trans (mul_le_mul_of_nonneg_right hle hsup_nonneg)
  · exact abs_iteratedDeriv_two_comp_pair_le hM0 hK hx_cd hv_cd hMx hMv hf₀_cs hf₀_cd

private lemma xFromQK_deriv_K_bound {ε cₛ : ℝ} (hε : 0 ≤ ε) (hc : 0 < cₛ) :
    ∃ Mx ≥ 0, ∀ q : ℝ, ∀ K ∈ Set.Icc (cₛ / 2) (2 * cₛ⁻¹),
      |deriv (fun k ↦ xFromQK ε q k) K| ≤ Mx ∧
        |iteratedDeriv 2 (fun k ↦ xFromQK ε q k) K| ≤ Mx := by
  obtain ⟨Mx, hMx0, hMx⟩ := periodic_deriv_K_and_iteratedDeriv_two_bound
    (contDiffOn_xFromQK hε (n := ⊤)) (fun K hK q ↦ xFromQK_add_two_pi hε q hK) hc
  refine ⟨Mx, hMx0, fun q K hK ↦ ?_⟩
  simpa only using hMx q K hK

private lemma vFromQK_deriv_K_bound {ε cₛ : ℝ} (hε : 0 ≤ ε) (hc : 0 < cₛ) :
    ∃ Mv ≥ 0, ∀ q : ℝ, ∀ K ∈ Set.Icc (cₛ / 2) (2 * cₛ⁻¹),
      |deriv (fun k ↦ vFromQK ε q k) K| ≤ Mv ∧
        |iteratedDeriv 2 (fun k ↦ vFromQK ε q k) K| ≤ Mv := by
  obtain ⟨Mv, hMv0, hMv⟩ := periodic_deriv_K_and_iteratedDeriv_two_bound
    (contDiffOn_vFromQK hε (n := ⊤)) (fun K hK q ↦ vFromQK_add_two_pi hε q hK) hc
  refine ⟨Mv, hMv0, fun q K hK ↦ ?_⟩
  simpa only using hMv q K hK

private lemma abs_commutingField_actionAnglePullback_eq {ε : ℝ} (hε : 0 ≤ ε)
    {f : ℝ → ℝ × ℝ → ℝ} (hf : IsLinearTransportSolution ε f)
    (ℓ : ℕ) (t Q : ℝ) {K : ℝ} (hK : 0 < K) :
    |((commutingField (deriv (frequency ε)))^[ℓ] (actionAnglePullback ε f)) t Q K| =
      |iteratedDeriv ℓ (fun k ↦ actionAnglePullback ε f 0 (Q + frequency ε K * t) k) K| := by
  have hK_pos : K ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr hK
  have hc_cd : ContDiffOn ℝ ∞ (frequency ε) (Set.Ioi 0) := contDiffOn_frequency hε (n := ⊤)
  have hF_cd : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ × ℝ ↦ actionAnglePullback ε f p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) :=
    contDiffOn_actionAnglePullback hε hf.contDiff
  have htrans : ∀ s q k, k ∈ Set.Ioi (0 : ℝ) →
      transportOp (frequency ε) (actionAnglePullback ε f) s q k = 0 :=
    fun s q k hk ↦ transportOp_actionAnglePullback_eq_zero hε hf s q hk
  exact abs_commutingField_iterate_eq_at_zero isOpen_Ioi hc_cd hF_cd htrans ℓ hK_pos

private lemma contDiffOn_xFromQK_slice {ε : ℝ} (hε : 0 ≤ ε) (q : ℝ) :
    ContDiffOn ℝ ∞ (fun k ↦ xFromQK ε q k) (Set.Ioi 0) :=
  ((contDiffOn_xFromQK hε (n := ⊤)).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ hk ↦ ⟨Set.mem_univ _, hk⟩).congr fun _ _ ↦ rfl

private lemma contDiffOn_vFromQK_slice {ε : ℝ} (hε : 0 ≤ ε) (q : ℝ) :
    ContDiffOn ℝ ∞ (fun k ↦ vFromQK ε q k) (Set.Ioi 0) :=
  ((contDiffOn_vFromQK hε (n := ⊤)).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ hk ↦ ⟨Set.mem_univ _, hk⟩).congr fun _ _ ↦ rfl

private lemma abs_iteratedDeriv_f0_phase_at_q {ε cₛ M : ℝ} (hε : 0 ≤ ε) (hc : 0 < cₛ)
    (hM0 : 0 ≤ M)
    (hMx : ∀ q : ℝ, ∀ K ∈ Set.Icc (cₛ / 2) (2 * cₛ⁻¹),
      |deriv (fun k ↦ xFromQK ε q k) K| ≤ M ∧
        |iteratedDeriv 2 (fun k ↦ xFromQK ε q k) K| ≤ M)
    (hMv : ∀ q : ℝ, ∀ K ∈ Set.Icc (cₛ / 2) (2 * cₛ⁻¹),
      |deriv (fun k ↦ vFromQK ε q k) K| ≤ M ∧
        |iteratedDeriv 2 (fun k ↦ vFromQK ε q k) K| ≤ M)
    {f₀ : ℝ × ℝ → ℝ} (hf₀_cd : ContDiff ℝ ∞ f₀) (hf₀_supp : tsupport f₀ ⊆ energyShell ε cₛ)
    {ℓ : ℕ} (hℓ : ℓ ≤ 2) (q : ℝ) {K : ℝ} (hK : K ∈ Set.Icc (cₛ / 2) (2 * cₛ⁻¹)) :
    |iteratedDeriv ℓ (fun k ↦ f₀ (phaseFromActionAngle ε (q, k))) K| ≤
      (1 + 2 * M + 4 * M ^ 2) * c2SupNorm f₀ := by
  have hK_pos : 0 < K := by linarith [hc, hK.1]
  have hf₀_cs : HasCompactSupport f₀ :=
    (isCompact_energyShell hε hc).of_isClosed_subset (isClosed_tsupport f₀) hf₀_supp
  have hfn : (fun k ↦ f₀ (phaseFromActionAngle ε (q, k))) =
      fun k ↦ f₀ (xFromQK ε q k, vFromQK ε q k) := by
    ext k
    simp only [phaseFromActionAngle_apply]
  rw [hfn]
  exact abs_iteratedDeriv_comp_pair_le (x := fun k ↦ xFromQK ε q k) (v := fun k ↦ vFromQK ε q k)
    hM0 hK_pos (contDiffOn_xFromQK_slice hε q) (contDiffOn_vFromQK_slice hε q)
    (hMx q K hK) (hMv q K hK) hf₀_cs hf₀_cd hℓ

/-- Uniform $L^\infty$ commuting-field estimate (`\label{lem:infinity-est}`): for
$\varepsilon \ge 0$ and $c_s > 0$, there exists $C_\infty > 0$ depending only on $\varepsilon$ and
$c_s$ such that for any $f_0 \in C^\infty(\mathbb{R}^2)$ with $\mathrm{supp}(f_0) \subseteq
\mathcal{E}_\varepsilon(c_s)$ and any linear transport solution $f$ with $f(0) = f_0$,
$$|Y^\ell \bar{f}(t, Q, K)| \le C_\infty \|f_0\|_{C^2}$$
for all $\ell \le 2$, $t, Q \in \mathbb{R}$, and $K \in [c_s / 2, 2 c_s^{-1}]$. -/
theorem lem_infinity_est {ε cₛ : ℝ} (hε : 0 ≤ ε) (hc : 0 < cₛ) :
    ∃ C_inf > 0, ∀ {f₀ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f₀ →
      tsupport f₀ ⊆ energyShell ε cₛ →
      ∀ {f : ℝ → ℝ × ℝ → ℝ}, IsLinearTransportSolution ε f → f 0 = f₀ →
        ∀ ℓ ≤ 2, ∀ t Q : ℝ, ∀ K ∈ Set.Icc (cₛ / 2) (2 * cₛ⁻¹),
          |((commutingField (deriv (frequency ε)))^[ℓ] (actionAnglePullback ε f)) t Q K| ≤
            C_inf * c2SupNorm f₀ := by
  obtain ⟨Mx, hMx0, hMx⟩ := xFromQK_deriv_K_bound hε hc
  obtain ⟨Mv, hMv0, hMv⟩ := vFromQK_deriv_K_bound hε hc
  let M : ℝ := max Mx Mv
  have hM0 : 0 ≤ M := le_trans hMx0 (le_max_left _ _)
  have hC_pos : 0 < 1 + 2 * M + 4 * M ^ 2 := by nlinarith [sq_nonneg M]
  have hMx' : ∀ q : ℝ, ∀ K ∈ Set.Icc (cₛ / 2) (2 * cₛ⁻¹),
      |deriv (fun k ↦ xFromQK ε q k) K| ≤ M ∧
        |iteratedDeriv 2 (fun k ↦ xFromQK ε q k) K| ≤ M := fun q K hK ↦
    ⟨(hMx q K hK).1.trans (le_max_left _ _), (hMx q K hK).2.trans (le_max_left _ _)⟩
  have hMv' : ∀ q : ℝ, ∀ K ∈ Set.Icc (cₛ / 2) (2 * cₛ⁻¹),
      |deriv (fun k ↦ vFromQK ε q k) K| ≤ M ∧
        |iteratedDeriv 2 (fun k ↦ vFromQK ε q k) K| ≤ M := fun q K hK ↦
    ⟨(hMv q K hK).1.trans (le_max_right _ _), (hMv q K hK).2.trans (le_max_right _ _)⟩
  refine ⟨1 + 2 * M + 4 * M ^ 2, hC_pos,
    fun {f₀} hf₀_cd hf₀_supp {f} hf hf_init ℓ hℓ t Q K hK ↦ ?_⟩
  have hK_pos : 0 < K := by linarith [hc, hK.1]
  rw [abs_commutingField_actionAnglePullback_eq hε hf ℓ t Q hK_pos]
  have hfn : (fun k ↦ actionAnglePullback ε f 0 (Q + frequency ε K * t) k) =
      fun k ↦ f₀ (phaseFromActionAngle ε (Q + frequency ε K * t, k)) := by
    ext k
    simp only [actionAnglePullback_apply, hf_init]
  rw [hfn]
  exact abs_iteratedDeriv_f0_phase_at_q hε hc hM0 hMx' hMv' hf₀_cd hf₀_supp hℓ
    (Q + frequency ε K * t) hK

end UniformInfinityEstimate

end Papers.arxiv_2109_12402
