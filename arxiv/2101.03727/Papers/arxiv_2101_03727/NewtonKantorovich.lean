module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuefeng Liu, Mitsuhiro T. Nakao, Shin'ichi
   Oishi, "Computer-assisted proof for the stationary solution existence of the Navier-Stokes
   equation over 3D domains", arXiv:2101.03727v2, https://arxiv.org/abs/2101.03727v2, DOI:
   https://doi.org/10.1016/j.cnsns.2021.106223. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SecondOrder.NewtonKantorovich
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Hilbert-Space Newton–Kantorovich Verification Theorem

Formalization in Lean under standard Lean axioms of the Hilbert-space Newton–Kantorovich
verification theorem and the $(K, \delta, G)$ quantitative existence-uniqueness reduction from
Section 2.1 (lines 194–231) of Xuefeng Liu, Mitsuhiro T. Nakao, and Shin'ichi Oishi,
*Computer-assisted proof for the stationary solution existence of the Navier--Stokes equation over
3D domains* (`arXiv:2101.03727v2`), together with an infinite-dimensional $\ell^2(\mathbb{N})$
nonlinear witness.

## Main declarations

* `Papers.arxiv_2101_03727.kantorovichVerificationRadius`,
  `Papers.arxiv_2101_03727.kantorovichVerificationRadius_def`,
  `Papers.arxiv_2101_03727.kantorovichVerificationRadius_zero_left`,
  `Papers.arxiv_2101_03727.kantorovichVerificationRadius_eq_kantorovichSmallerRoot`,
  `Papers.arxiv_2101_03727.le_kantorovichVerificationRadius`,
  `Papers.arxiv_2101_03727.kantorovichVerificationRadius_nonneg`,
  `Papers.arxiv_2101_03727.kantorovichVerificationRadius_le_two_mul`: verification ball radius
  $\rho = (1 - \sqrt{1 - 2 \alpha \omega}) / \omega$.
* `Papers.arxiv_2101_03727.newton_kantorovich_hilbert_dual_nonneg`,
  `Papers.arxiv_2101_03727.newton_kantorovich_hilbert_dual`: Hilbert-space dual
  Newton–Kantorovich existence, closed-ball uniqueness, and Newton-iterate convergence to
  `PaperLib.Optimization.kantorovichLimit`.
* `Papers.arxiv_2101_03727.newton_kantorovich_of_K_delta_G`: quantitative $(K, \delta, G)$
  verification corollary under $K^2 G \delta \le 1 / 2$.
* `Papers.arxiv_2101_03727.exists_hilbert_dual_newton_kantorovich_witness`: infinite-dimensional
  $\ell^2(\mathbb{N})$ nonlinear instantiation.

## Source correspondence

Read against `manuscript.tex` (`arXiv:2101.03727v2`), Section 2.1
(lines 194–231):
* Theorem 2 (lines 200–216):
  `kantorovichVerificationRadius`, `newton_kantorovich_hilbert_dual_nonneg`,
  `newton_kantorovich_hilbert_dual`.
* $(K, \delta, G)$ verification reduction (lines 218–231): `newton_kantorovich_of_K_delta_G`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2101_03727

/-! ### Section 1: Verification Ball Radius $\rho(\alpha, \omega)$ -/

section VerificationRadius

/-- The Newton–Kantorovich verification ball radius
$\rho(\alpha, \omega) = \frac{1 - \sqrt{1 - 2 \alpha \omega}}{\omega}$. -/
noncomputable def kantorovichVerificationRadius (α ω : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 2 * α * ω)) / ω

/-- Defining formula for `kantorovichVerificationRadius`. -/
theorem kantorovichVerificationRadius_def (α ω : ℝ) :
    kantorovichVerificationRadius α ω = (1 - Real.sqrt (1 - 2 * α * ω)) / ω := by
  unfold kantorovichVerificationRadius; rfl

@[simp, grind =]
theorem kantorovichVerificationRadius_zero_left (ω : ℝ) :
    kantorovichVerificationRadius 0 ω = 0 := by
  simp [kantorovichVerificationRadius_def]

/-- Bridge identifying `kantorovichVerificationRadius α ω` with
`PaperLib.Optimization.kantorovichSmallerRoot α ω` up to factor commutativity inside the
discriminant. -/
theorem kantorovichVerificationRadius_eq_kantorovichSmallerRoot (α ω : ℝ) :
    kantorovichVerificationRadius α ω = PaperLib.Optimization.kantorovichSmallerRoot α ω := by
  rw [kantorovichVerificationRadius_def, PaperLib.Optimization.kantorovichSmallerRoot_def]
  ring_nf

/-- Lower bound $\alpha \le \rho(\alpha, \omega)$ when $\alpha \ge 0$, $\omega > 0$, and
$\alpha \omega \le 1 / 2$. -/
theorem le_kantorovichVerificationRadius {α ω : ℝ} (hα : 0 ≤ α) (hω : 0 < ω)
    (hαω : α * ω ≤ 1 / 2) :
    α ≤ kantorovichVerificationRadius α ω := by
  rw [kantorovichVerificationRadius_eq_kantorovichSmallerRoot]
  exact PaperLib.Optimization.eta_le_kantorovichSmallerRoot hα hω (by linarith)

/-- Nonnegativity $0 \le \rho(\alpha, \omega)$ when $\alpha \ge 0$, $\omega > 0$, and
$\alpha \omega \le 1 / 2$. -/
theorem kantorovichVerificationRadius_nonneg {α ω : ℝ} (hα : 0 ≤ α) (hω : 0 < ω)
    (hαω : α * ω ≤ 1 / 2) :
    0 ≤ kantorovichVerificationRadius α ω :=
  hα.trans (le_kantorovichVerificationRadius hα hω hαω)

/-- Upper bound $\rho(\alpha, \omega) \le 2 \alpha$ when $\alpha \ge 0$, $\omega > 0$, and
$\alpha \omega \le 1 / 2$. -/
theorem kantorovichVerificationRadius_le_two_mul {α ω : ℝ} (hα : 0 ≤ α) (hω : 0 < ω)
    (hαω : α * ω ≤ 1 / 2) :
    kantorovichVerificationRadius α ω ≤ 2 * α := by
  rw [kantorovichVerificationRadius_eq_kantorovichSmallerRoot]
  exact PaperLib.Optimization.kantorovichSmallerRoot_le_two_mul_eta hα hω (by linarith)

end VerificationRadius

/-! ### Section 2: Hilbert-Space Dual Newton–Kantorovich Theorem & $(K, \delta, G)$ Corollary -/

section HilbertNewtonKantorovich

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- **Hilbert-space dual Newton–Kantorovich theorem ($\alpha \ge 0$ form)**: for a nonlinear map
$\mathcal{F} : V \to V^\ast$ on a real Hilbert space $V$ differentiable on an open ball
$B(c, r) \supseteq \overline{B}(\hat{u}, 2\alpha)$ with invertible Fréchet derivative at $\hat{u}$,
initial Newton step bound $\|\mathcal{F}'[\hat{u}]^{-1} \mathcal{F}[\hat{u}]\|_V \le \alpha$,
affine-covariant Lipschitz constant $\omega > 0$ on $B(c, r)$, and $\alpha \omega \le 1 / 2$, there
exists a unique root $u \in \overline{B}(\hat{u}, \rho(\alpha, \omega))$ of $\mathcal{F}(u) = 0$,
realized as the limit `PaperLib.Optimization.kantorovichLimit ℱ uHat` of
`PaperLib.Optimization.newtonIter ℱ uHat`. -/
theorem newton_kantorovich_hilbert_dual_nonneg {ℱ : V → StrongDual ℝ V} {uHat c : V}
    {r α ω : ℝ} (hInv : (fderiv ℝ ℱ uHat).IsInvertible) (hα : 0 ≤ α) (hω : 0 < ω)
    (hBall : Metric.closedBall uHat (2 * α) ⊆ Metric.ball c r)
    (hDiff : ∀ v ∈ Metric.ball c r, DifferentiableAt ℝ ℱ v)
    (hRes : ‖(fderiv ℝ ℱ uHat).inverse (ℱ uHat)‖ ≤ α)
    (hLip : ∀ v ∈ Metric.ball c r, ∀ w ∈ Metric.ball c r,
      ‖(fderiv ℝ ℱ uHat).inverse.comp (fderiv ℝ ℱ v - fderiv ℝ ℱ w)‖ ≤ ω * ‖v - w‖)
    (hKanto : α * ω ≤ 1 / 2) :
    (∃! u : V, u ∈ Metric.closedBall uHat (kantorovichVerificationRadius α ω) ∧ ℱ u = 0) ∧
      PaperLib.Optimization.kantorovichLimit ℱ uHat ∈
        Metric.closedBall uHat (kantorovichVerificationRadius α ω) ∧
      ℱ (PaperLib.Optimization.kantorovichLimit ℱ uHat) = 0 ∧
      Tendsto (PaperLib.Optimization.newtonIter ℱ uHat) atTop
        (𝓝 (PaperLib.Optimization.kantorovichLimit ℱ uHat)) := by
  obtain ⟨L₀, hL₀⟩ := hInv
  have hInvEq : (fderiv ℝ ℱ uHat).inverse = (L₀.symm : StrongDual ℝ V →L[ℝ] V) := by
    rw [← hL₀, ContinuousLinearMap.inverse_equiv]
  have hωα : ω * α ≤ 1 / 2 := by linarith
  have hSubSmall :
      Metric.closedBall uHat (PaperLib.Optimization.kantorovichSmallerRoot α ω) ⊆ Metric.ball c r :=
    (Metric.closedBall_subset_closedBall
      (PaperLib.Optimization.kantorovichSmallerRoot_le_two_mul_eta hα hω hωα)).trans hBall
  have huHatMem : uHat ∈ Metric.ball c r :=
    hBall (Metric.mem_closedBall_self (by positivity))
  have hk : PaperLib.Optimization.HasKantorovichConditionOn (Metric.ball c r) uHat L₀ α ω ℱ := by
    refine ⟨convex_ball c r, huHatMem, hα, hω, hωα, hSubSmall, hDiff, hL₀.symm, ?_, ?_⟩
    · simpa [hInvEq] using hRes
    · intro x hx y hy
      simpa [hInvEq] using hLip y hy x hx
  have hMem : PaperLib.Optimization.kantorovichLimit ℱ uHat ∈
      Metric.closedBall uHat (kantorovichVerificationRadius α ω) := by
    rw [kantorovichVerificationRadius_eq_kantorovichSmallerRoot]
    exact hk.kantorovichLimit_mem_closedBall
  have hZero : ℱ (PaperLib.Optimization.kantorovichLimit ℱ uHat) = 0 := hk.apply_kantorovichLimit
  have hTend : Tendsto (PaperLib.Optimization.newtonIter ℱ uHat) atTop
      (𝓝 (PaperLib.Optimization.kantorovichLimit ℱ uHat)) :=
    hk.tendsto_newtonIter
  have hUniq : ∀ u : V,
      u ∈ Metric.closedBall uHat (kantorovichVerificationRadius α ω) ∧ ℱ u = 0 →
        u = PaperLib.Optimization.kantorovichLimit ℱ uHat := by
    rintro u ⟨huBall, huZero⟩
    rw [kantorovichVerificationRadius_eq_kantorovichSmallerRoot] at huBall
    rcases lt_or_eq_of_le hωα with hlt | heq
    · have hSqrtPos : 0 < Real.sqrt (1 - 2 * ω * α) := Real.sqrt_pos.mpr (by linarith)
      have hSmallLtLarge :
          PaperLib.Optimization.kantorovichSmallerRoot α ω <
            PaperLib.Optimization.kantorovichLargerRoot α ω := by
        rw [PaperLib.Optimization.kantorovichSmallerRoot_def,
          PaperLib.Optimization.kantorovichLargerRoot_def]
        exact div_lt_div_of_pos_right (by linarith) hω
      have hNormLt : ‖u - uHat‖ < PaperLib.Optimization.kantorovichLargerRoot α ω :=
        ((dist_eq_norm u uHat).symm.trans_le (Metric.mem_closedBall.mp huBall)).trans_lt
          hSmallLtLarge
      exact hk.eq_kantorovichLimit_of_apply_eq_zero (hSubSmall huBall) huZero hNormLt
    · exact hk.eq_kantorovichLimit_of_mem_closedBall_of_mul_eq_half heq huBall huZero
  exact ⟨⟨PaperLib.Optimization.kantorovichLimit ℱ uHat, ⟨hMem, hZero⟩, hUniq⟩,
    hMem, hZero, hTend⟩

/-- **Hilbert-space dual Newton–Kantorovich theorem ($\alpha > 0$ form)**: under the strict step
bound $\alpha > 0$, $\omega > 0$, $\overline{B}(\hat{u}, 2\alpha) \subseteq B(c, r)$, and
$\alpha \omega \le 1 / 2$, $\mathcal{F}(u) = 0$ admits a unique solution in
$\overline{B}(\hat{u}, \rho(\alpha, \omega))$, given by
`PaperLib.Optimization.kantorovichLimit ℱ uHat` as the limit of
`PaperLib.Optimization.newtonIter ℱ uHat`. -/
theorem newton_kantorovich_hilbert_dual {ℱ : V → StrongDual ℝ V} {uHat c : V}
    {r α ω : ℝ} (hInv : (fderiv ℝ ℱ uHat).IsInvertible) (hα : 0 < α) (hω : 0 < ω)
    (hBall : Metric.closedBall uHat (2 * α) ⊆ Metric.ball c r)
    (hDiff : ∀ v ∈ Metric.ball c r, DifferentiableAt ℝ ℱ v)
    (hRes : ‖(fderiv ℝ ℱ uHat).inverse (ℱ uHat)‖ ≤ α)
    (hLip : ∀ v ∈ Metric.ball c r, ∀ w ∈ Metric.ball c r,
      ‖(fderiv ℝ ℱ uHat).inverse.comp (fderiv ℝ ℱ v - fderiv ℝ ℱ w)‖ ≤ ω * ‖v - w‖)
    (hKanto : α * ω ≤ 1 / 2) :
    (∃! u : V, u ∈ Metric.closedBall uHat (kantorovichVerificationRadius α ω) ∧ ℱ u = 0) ∧
      PaperLib.Optimization.kantorovichLimit ℱ uHat ∈
        Metric.closedBall uHat (kantorovichVerificationRadius α ω) ∧
      ℱ (PaperLib.Optimization.kantorovichLimit ℱ uHat) = 0 ∧
      Tendsto (PaperLib.Optimization.newtonIter ℱ uHat) atTop
        (𝓝 (PaperLib.Optimization.kantorovichLimit ℱ uHat)) :=
  newton_kantorovich_hilbert_dual_nonneg hInv hα.le hω hBall hDiff hRes hLip hKanto

/-- **Quantitative $(K, \delta, G)$ Newton–Kantorovich verification corollary**: if
$\|\mathcal{F}'[\hat{u}]^{-1}\|_{V^\ast, V} \le K$, $\|\mathcal{F}[\hat{u}]\|_{V^\ast} \le \delta$,
$\|\mathcal{F}'[v] - \mathcal{F}'[w]\|_{V, V^\ast} \le G \|v - w\|_V$ on $B(c, r) \supseteq
\overline{B}(\hat{u}, 2 K \delta)$, and $K^2 G \delta \le 1 / 2$, then $\mathcal{F}(u) = 0$ has a
unique solution in $\overline{B}(\hat{u}, \rho(K \delta, K G))$. -/
theorem newton_kantorovich_of_K_delta_G {ℱ : V → StrongDual ℝ V} {uHat c : V}
    {r K δ G : ℝ} (hInv : (fderiv ℝ ℱ uHat).IsInvertible) (hK : 0 < K) (hδ : 0 ≤ δ)
    (hG : 0 < G) (hBall : Metric.closedBall uHat (2 * (K * δ)) ⊆ Metric.ball c r)
    (hDiff : ∀ v ∈ Metric.ball c r, DifferentiableAt ℝ ℱ v)
    (hInvNorm : ‖(fderiv ℝ ℱ uHat).inverse‖ ≤ K) (hRes : ‖ℱ uHat‖ ≤ δ)
    (hLip : ∀ v ∈ Metric.ball c r, ∀ w ∈ Metric.ball c r,
      ‖fderiv ℝ ℱ v - fderiv ℝ ℱ w‖ ≤ G * ‖v - w‖)
    (hKanto : K ^ 2 * G * δ ≤ 1 / 2) :
    ∃! u : V,
      u ∈ Metric.closedBall uHat (kantorovichVerificationRadius (K * δ) (K * G)) ∧ ℱ u = 0 := by
  refine (newton_kantorovich_hilbert_dual_nonneg hInv (mul_nonneg hK.le hδ) (mul_pos hK hG)
    hBall hDiff ?_ ?_ (by linarith)).1
  · exact ((fderiv ℝ ℱ uHat).inverse.le_opNorm (ℱ uHat)).trans
      (mul_le_mul hInvNorm hRes (norm_nonneg _) hK.le)
  · intro v hv w hw
    calc ‖(fderiv ℝ ℱ uHat).inverse.comp (fderiv ℝ ℱ v - fderiv ℝ ℱ w)‖
        ≤ ‖(fderiv ℝ ℱ uHat).inverse‖ * ‖fderiv ℝ ℱ v - fderiv ℝ ℱ w‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ K * (G * ‖v - w‖) :=
          mul_le_mul hInvNorm (hLip v hv w hw)
            (norm_nonneg (fderiv ℝ ℱ v - fderiv ℝ ℱ w)) hK.le
      _ = (K * G) * ‖v - w‖ := by ring

end HilbertNewtonKantorovich

/-! ### Section 3: Infinite-Dimensional Hilbert-Space Nonlinear Witness -/

section NonlinearWitness

/-- **Infinite-dimensional Hilbert-space witness for `newton_kantorovich_hilbert_dual`**: on the
real Hilbert space $\ell^2(\mathbb{N}) = \mathrm{lp}\ (\mathrm{fun}\ \_ : \mathbb{N} \mapsto
\mathbb{R})\ 2$, the genuinely nonlinear quadratic operator
$\mathcal{F}(u) = \mathrm{toDual}\bigl(u + \frac{1}{4}\langle e_0, u \rangle^2 e_0 -
\frac{1}{8} e_0\bigr)$ satisfies all hypotheses of `newton_kantorovich_hilbert_dual` around
$\hat{u} = 0$ on $B(0, 1)$ with $\alpha = 1 / 8 > 0$ and $\omega = 1 / 2 > 0$, yielding a unique
nonzero solution $u_\star \in \overline{B}(0, \rho(1 / 8, 1 / 2))$ to which Newton's iteration
converges. -/
theorem exists_hilbert_dual_newton_kantorovich_witness :
    ∃ (ℱ : lp (fun _ : ℕ ↦ ℝ) 2 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (c : lp (fun _ : ℕ ↦ ℝ) 2) (r α ω : ℝ) (u_star : lp (fun _ : ℕ ↦ ℝ) 2),
      0 < α ∧ 0 < ω ∧ α * ω < 1 / 2 ∧
      (fderiv ℝ ℱ 0).IsInvertible ∧
      Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) (2 * α) ⊆ Metric.ball c r ∧
      (∀ v ∈ Metric.ball c r, DifferentiableAt ℝ ℱ v) ∧
      ‖(fderiv ℝ ℱ 0).inverse (ℱ 0)‖ ≤ α ∧
      (∀ v ∈ Metric.ball c r, ∀ w ∈ Metric.ball c r,
        ‖(fderiv ℝ ℱ 0).inverse.comp (fderiv ℝ ℱ v - fderiv ℝ ℱ w)‖ ≤ ω * ‖v - w‖) ∧
      ℱ 0 ≠ 0 ∧ u_star ≠ 0 ∧ fderiv ℝ ℱ u_star ≠ fderiv ℝ ℱ 0 ∧
      u_star ∈ Metric.closedBall 0 (kantorovichVerificationRadius α ω) ∧
      ℱ u_star = 0 ∧
      (∃! u : lp (fun _ : ℕ ↦ ℝ) 2,
        u ∈ Metric.closedBall 0 (kantorovichVerificationRadius α ω) ∧ ℱ u = 0) ∧
      Tendsto (PaperLib.Optimization.newtonIter ℱ 0) atTop (𝓝 u_star) := by
  let J : lp (fun _ : ℕ ↦ ℝ) 2 ≃L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).toContinuousLinearEquiv
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp [e₀]; rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2)]; norm_num
  have he₀_ne : e₀ ≠ 0 := by intro h; simp [h] at he₀_norm
  let coord₀ : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ := innerSL ℝ e₀
  have hcoord₀_e₀ : coord₀ e₀ = 1 := by
    change ⟪e₀, e₀⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, he₀_norm]
    norm_num
  have hcoord₀_norm : ∀ v : lp (fun _ : ℕ ↦ ℝ) 2, |coord₀ v| ≤ ‖v‖ := fun v ↦ by
    simpa [coord₀, Real.norm_eq_abs, he₀_norm] using norm_inner_le_norm (𝕜 := ℝ) e₀ v
  let g : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 :=
    fun u ↦ u + ((1 / 4 : ℝ) * (coord₀ u) ^ 2 - (1 / 8 : ℝ)) • e₀
  let ℱ : lp (fun _ : ℕ ↦ ℝ) 2 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun u ↦ J (g u)
  let dg : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := fun u ↦
    ContinuousLinearMap.id ℝ _ + ((1 / 2 : ℝ) * coord₀ u) • coord₀.smulRight e₀
  have hg_fderiv : ∀ u : lp (fun _ : ℕ ↦ ℝ) 2, HasFDerivAt g (dg u) u := fun u ↦ by
    have hsq : HasFDerivAt (fun v ↦ (coord₀ v) ^ 2) ((2 * coord₀ u) • coord₀) u := by
      refine ((hasDerivAt_pow 2 (coord₀ u)).comp_hasFDerivAt u coord₀.hasFDerivAt).congr_fderiv ?_
      ext v; simp [mul_comm]
    have hsc : HasFDerivAt (fun v ↦ (1 / 4 : ℝ) * (coord₀ v) ^ 2 - (1 / 8 : ℝ))
        (((1 / 2 : ℝ) * coord₀ u) • coord₀) u := by
      refine ((hsq.const_mul (1 / 4 : ℝ)).sub_const (1 / 8 : ℝ)).congr_fderiv ?_
      ext v; simp; ring
    refine ((hasFDerivAt_id u).add (hsc.smul_const e₀)).congr_fderiv ?_
    ext v; simp [dg, smul_smul]
  have hℱ_fderiv : ∀ u : lp (fun _ : ℕ ↦ ℝ) 2,
      HasFDerivAt ℱ
        ((J : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).comp (dg u)) u :=
    fun u ↦
      (J : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).hasFDerivAt.comp u
        (hg_fderiv u)
  have hdg0 : dg 0 = ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by ext v; simp [dg]
  have hfderiv0 :
      fderiv ℝ ℱ 0 = (J : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
    rw [(hℱ_fderiv 0).fderiv, hdg0, ContinuousLinearMap.comp_id]
  have hInv : (fderiv ℝ ℱ 0).IsInvertible := by
    rw [hfderiv0]; exact ContinuousLinearMap.isInvertible_equiv
  have hg0_eq : g 0 = (-(1 / 8 : ℝ)) • e₀ := by simp [g, coord₀]
  have hℱ0_ne : ℱ 0 ≠ 0 := by
    intro h0
    have hg0 : g 0 = 0 := J.map_eq_zero_iff.mp h0
    have hpair : ⟪e₀, g 0⟫_ℝ = 0 := by rw [hg0, inner_zero_right]
    have hval : ⟪e₀, g 0⟫_ℝ = -(1 / 8 : ℝ) := by
      rw [hg0_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm]; norm_num
    linarith
  have hRes : ‖(fderiv ℝ ℱ 0).inverse (ℱ 0)‖ ≤ (1 / 8 : ℝ) := by
    dsimp only [ℱ]
    rw [hfderiv0, ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
      J.symm_apply_apply, hg0_eq, norm_smul, he₀_norm]
    norm_num
  have hLip : ∀ v ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1,
      ∀ w ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1,
      ‖(fderiv ℝ ℱ 0).inverse.comp (fderiv ℝ ℱ v - fderiv ℝ ℱ w)‖ ≤ (1 / 2 : ℝ) * ‖v - w‖ := by
    intro v _ w _
    rw [hfderiv0, ContinuousLinearMap.inverse_equiv, (hℱ_fderiv v).fderiv, (hℱ_fderiv w).fderiv]
    have hcomp : (J.symm : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2).comp
        ((J : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).comp (dg v) -
          (J : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).comp (dg w)) =
        dg v - dg w := by ext z; simp
    rw [hcomp]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    have hsub : (dg v - dg w) z = ((1 / 2 : ℝ) * coord₀ (v - w) * coord₀ z) • e₀ := by
      simp only [dg, sub_apply, add_apply, ContinuousLinearMap.id_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, map_sub, smul_smul]
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      exact congrArg (· • e₀) (by ring)
    have hhalf_abs : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [hsub, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_mul, hhalf_abs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hcoord₀_norm (v - w)) (by positivity))
      (hcoord₀_norm z) (abs_nonneg _) (by positivity)
  have hBall : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) (2 * (1 / 8 : ℝ)) ⊆
      Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := Metric.closedBall_subset_ball (by norm_num)
  have hpos_α : (0 : ℝ) < 1 / 8 := by norm_num
  have hpos_ω : (0 : ℝ) < 1 / 2 := by norm_num
  have hprod_lt : (1 / 8 : ℝ) * (1 / 2) < 1 / 2 := by norm_num
  have hDiff : ∀ v ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1, DifferentiableAt ℝ ℱ v :=
    fun v _ ↦ (hℱ_fderiv v).differentiableAt
  rcases newton_kantorovich_hilbert_dual hInv hpos_α hpos_ω hBall hDiff hRes hLip hprod_lt.le with
    ⟨hUniq, hMem, hZero, hTend⟩
  have hu_ne : PaperLib.Optimization.kantorovichLimit ℱ 0 ≠ 0 := fun h0 ↦ hℱ0_ne (h0 ▸ hZero)
  have hcoord₀_ne : coord₀ (PaperLib.Optimization.kantorovichLimit ℱ 0) ≠ 0 := by
    intro h0
    have hg_zero : g (PaperLib.Optimization.kantorovichLimit ℱ 0) = 0 :=
      J.map_eq_zero_iff.mp hZero
    have hval := congrArg coord₀ hg_zero
    simp only [g, map_add, map_smul, smul_eq_mul, h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_sub, hcoord₀_e₀, mul_one, map_zero] at hval
    norm_num at hval
  have hfderiv_ne : fderiv ℝ ℱ (PaperLib.Optimization.kantorovichLimit ℱ 0) ≠ fderiv ℝ ℱ 0 := by
    intro heq
    have happly := congrArg (fun T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ]
        StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ↦ J.symm (T e₀)) heq
    rw [(hℱ_fderiv (PaperLib.Optimization.kantorovichLimit ℱ 0)).fderiv, hfderiv0] at happly
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, dg, add_apply, ContinuousLinearMap.id_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, hcoord₀_e₀, smul_smul, mul_one,
      add_eq_left] at happly
    have hcoef0 : (1 / 2 : ℝ) * coord₀ (PaperLib.Optimization.kantorovichLimit ℱ 0) = 0 :=
      (smul_eq_zero.mp happly).resolve_right he₀_ne
    exact hcoord₀_ne (by linarith)
  exact ⟨ℱ, 0, 1, 1 / 8, 1 / 2, PaperLib.Optimization.kantorovichLimit ℱ 0, hpos_α, hpos_ω,
    hprod_lt, hInv, hBall, hDiff, hRes, hLip, hℱ0_ne, hu_ne, hfderiv_ne, hMem, hZero, hUniq, hTend⟩

end NonlinearWitness

end Papers.arxiv_2101_03727
