module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, Siva Theja Maguluri, Sanjay
   Shakkottai, Karthikeyan Shanmugam, "A Lyapunov Theory for Finite-Sample Guarantees of
   Asynchronous Q-Learning and TD-Learning Variants", arXiv:2102.01567 (v4),
   https://arxiv.org/abs/2102.01567. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Generalized Moreau Envelope and Lyapunov Drift Constants

Generalized Moreau Envelope on `EuclideanSpace ℝ ι`, Baillon–Haddad gradient Lipschitzness,
contraction drift, `(p - 1)`-smoothness of `(1 / 2) * ‖·‖_p ^ 2`, and Lyapunov constants.

## Main declarations
* `l2Seminorm`, `linftySeminorm`, `lpSeminorm`, `dualSeminorm`, `IsSmoothWrtNorm`,
  `dualSeminorm_gradient_sub_le`, `moreauEnvelope`, `moreauSeminorm`,
  `isSmoothWrtNorm_moreauEnvelope`, `mul_inner_gradient_moreauEnvelope_le`,
  `isSmoothWrtNorm_half_l2_sq`, `isSmoothWrtNorm_half_lp_sq`, `moreauPhi1`, `moreauPhi2`,
  `moreauPhi3`, `exists_l2_moreau_constants`, `exists_linfty_moreau_constants`.

## Source correspondence
* `arXiv:2102.01567v4`: `\label{eq:def:constants}`, `\label{prop:Moreau}`, `\label{le:T1}`,
  `\label{le:constants}`, `\label{pf:le:constants}` (with explicit `2 ≤ d` where `log d > 0`).
-/
@[expose] public section
namespace Papers.arxiv_2102_01567
open Filter Set
open scoped InnerProductSpace Topology
private abbrev Euc (ι : Type*) := EuclideanSpace ℝ ι
private noncomputable abbrev halfSq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) (z : E) : ℝ :=
  (1 / 2 : ℝ) * (p z) ^ 2
private lemma cont_sn {ι : Type*} [Finite ι] (p : Seminorm ℝ (Euc ι)) : Continuous p :=
  let _ := Fintype.ofFinite ι; Seminorm.continuous_of_finiteDimensional p
section SeminormsInit
variable (ι : Type*) [Fintype ι]
/-- Canonical Euclidean (`ℓ_2`) seminorm on `EuclideanSpace ℝ ι`. -/
noncomputable def l2Seminorm : Seminorm ℝ (EuclideanSpace ℝ ι) := normSeminorm ℝ _
/-- Evaluation of `l2Seminorm` as the Euclidean norm. -/
@[simp] theorem l2Seminorm_apply (x : EuclideanSpace ℝ ι) : l2Seminorm ι x = ‖x‖ := rfl
/-- Canonical supremum (`ℓ_∞`) seminorm on `EuclideanSpace ℝ ι`. -/
noncomputable def linftySeminorm : Seminorm ℝ (EuclideanSpace ℝ ι) := (normSeminorm ℝ (ι → ℝ)).comp
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap
/-- Evaluation of `linftySeminorm` as the supremum norm on `WithLp.ofLp x`. -/
@[simp] theorem linftySeminorm_apply (x : EuclideanSpace ℝ ι) : linftySeminorm ι x = ‖WithLp.ofLp
    x‖ := rfl
/-- Canonical `ℓ_p` seminorm (`1 ≤ p`) on `EuclideanSpace ℝ ι` transported from `PiLp`. -/
noncomputable def lpSeminorm (p : ℝ) (hp : 1 ≤ p) : Seminorm ℝ (EuclideanSpace ℝ ι) :=
  let _inst : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  (normSeminorm ℝ (PiLp (ENNReal.ofReal p) (fun _ : ι ↦ ℝ))).comp
    ((WithLp.linearEquiv (ENNReal.ofReal p) ℝ (ι → ℝ)).symm.toLinearMap.comp
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap)
/-- Evaluation of `lpSeminorm` as `(∑ i, |x_i|^p)^(1/p)`. -/
@[simp] theorem lpSeminorm_apply (p : ℝ) (hp : 1 ≤ p) (x : EuclideanSpace ℝ ι) : lpSeminorm ι p hp
    x = (∑ i, |x.ofLp i| ^ p) ^ (1 / p) := by
  let _inst : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩; have hp0 : 0 < p :=
    (by linarith); have hto := ENNReal.toReal_ofReal hp0.le; change ‖(WithLp.toLp (ENNReal.ofReal
    p) x.ofLp : PiLp (ENNReal.ofReal p) (fun _ : ι ↦ ℝ))‖ = _; rw [PiLp.norm_eq_sum
    (by rw [hto]; exact hp0), hto]; rfl
end SeminormsInit
section SeminormsSmooth
variable {ι : Type*} [Fintype ι]
/-- Definiteness of `l2Seminorm`. -/
theorem eq_zero_of_l2Seminorm_eq_zero {x : EuclideanSpace ℝ ι} (hx : l2Seminorm ι x = 0) : x = 0 :=
    norm_eq_zero.mp hx
/-- Definiteness of `linftySeminorm`. -/
theorem eq_zero_of_linftySeminorm_eq_zero {x : EuclideanSpace ℝ ι} (hx : linftySeminorm ι x = 0) :
    x = 0 := (WithLp.ofLp_injective 2) (norm_eq_zero.mp hx)
/-- Coordinate magnitude bound under `linftySeminorm`. -/
theorem abs_ofLp_le_linftySeminorm (x : EuclideanSpace ℝ ι) (i : ι) : |x.ofLp i| ≤ linftySeminorm ι
    x := norm_le_pi_norm x.ofLp i
/-- Pointwise characterization of upper bounds on `linftySeminorm`. -/
theorem linftySeminorm_le_iff {x : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 ≤ r) : linftySeminorm ι x ≤
    r ↔ ∀ i, |x.ofLp i| ≤ r := pi_norm_le_iff_of_nonneg hr
/-- Definiteness of `lpSeminorm` for `1 ≤ p`. -/
theorem eq_zero_of_lpSeminorm_eq_zero {p : ℝ} (hp : 1 ≤ p) {x : EuclideanSpace ℝ ι} (hx :
    lpSeminorm ι p hp x = 0) : x = 0 := by
  let _inst : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩; change ‖(WithLp.toLp
    (ENNReal.ofReal p) x.ofLp : PiLp (ENNReal.ofReal p) (fun _ : ι ↦ ℝ))‖ = 0 at hx; exact
    (WithLp.ofLp_injective 2) ((WithLp.toLp_eq_zero _).mp (norm_eq_zero.mp hx))
/-- Upper comparison `(card ι)^(-1/p) * ‖x‖_p ≤ ‖x‖_∞` on nonempty finite index sets. -/
theorem rpow_neg_inv_card_mul_lpSeminorm_le_linftySeminorm [Nonempty ι] {p : ℝ} (hp : 1 ≤ p) (x :
    EuclideanSpace ℝ ι) : (Fintype.card ι : ℝ) ^ (-(1 / p)) * lpSeminorm ι p hp x ≤ linftySeminorm
    ι x := by
  have hp0 : 0 < p := (by linarith); set d := (Fintype.card ι : ℝ); set m := linftySeminorm ι x;
    have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos; have hm : 0 ≤ m := apply_nonneg _ x; have
    hsum : ∑ i, |x.ofLp i| ^ p ≤ d * m ^ p := (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow
    (abs_nonneg _) (abs_ofLp_le_linftySeminorm x i) hp0.le).trans_eq
    (by simp [d, m, Finset.sum_const, nsmul_eq_mul]); have hlp : lpSeminorm ι p hp x ≤ d ^ (1 / p)
    * m := (by
    rw [lpSeminorm_apply]; refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) hsum (by positivity)).trans_eq ?_; rw [Real.mul_rpow
      hd.le (Real.rpow_nonneg hm _), ← Real.rpow_mul hm, mul_one_div_cancel hp0.ne',
      Real.rpow_one]); exact (mul_le_mul_of_nonneg_left hlp (by positivity)).trans_eq
    (by rw [← mul_assoc, ← Real.rpow_add hd, neg_add_cancel, Real.rpow_zero, one_mul])
/-- Lower comparison `‖x‖_∞ ≤ ‖x‖_p` for `1 ≤ p`. -/
theorem linftySeminorm_le_lpSeminorm {p : ℝ} (hp : 1 ≤ p) (x : EuclideanSpace ℝ ι) : linftySeminorm
    ι x ≤ lpSeminorm ι p hp x := by
  have hp0 : 0 < p := (by linarith); rw [linftySeminorm_le_iff (apply_nonneg _ x)]; intro i; rw
    [lpSeminorm_apply]; refine (?_ : |x.ofLp i| = (|x.ofLp i| ^ p) ^ (1 / p)).trans_le
    (Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Finset.single_le_sum (fun _ _ ↦
    Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i)) (by positivity))
  rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
private lemma exists_pos_le_seminorm (p : Seminorm ℝ (Euc ι)) (hp : ∀ x, p x = 0 → x = 0) : ∃ c >
    0, ∀ x, c * ‖x‖ ≤ p x := by
  classical
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι; obtain ⟨u, hu_m, hu_min⟩ := (isCompact_sphere (0 : Euc ι) 1).exists_isMinOn
      ⟨EuclideanSpace.single i₀ 1, by simp⟩ (cont_sn p).continuousOn; have hu1 : ‖u‖ = 1 :=
      (by simpa using hu_m); refine ⟨p u, lt_of_le_of_ne (apply_nonneg p u) fun h ↦
      by simp [hp u h.symm] at hu1, fun x ↦ ?_⟩
    by_cases hx : x = 0; · simp [hx]
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx; have hle : p u ≤ p (‖x‖⁻¹ • x) := hu_min
      (by simp [norm_smul, inv_mul_cancel₀ hxn.ne']); rw [map_smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hxn)] at hle; exact mul_comm ‖x‖ (p u) ▸ (le_inv_mul_iff₀ hxn).mp hle
  · rw [not_nonempty_iff] at hι; exact ⟨1, zero_lt_one, fun x ↦ by simp [Subsingleton.elim x 0]⟩
/-- Dual norm `‖g‖_s^* = sup_{‖v‖_s ≤ 1} ⟪g, v⟫` associated with a definite seminorm `normS`. -/
noncomputable def dualSeminorm (normS : Seminorm ℝ (EuclideanSpace ℝ ι)) (_hs : ∀ x, normS x = 0 →
    x = 0) (g : EuclideanSpace ℝ ι) : ℝ := sSup {r : ℝ | ∃ v, normS v ≤ 1 ∧ r = ⟪g, v⟫_ℝ}
private lemma bddAbove_dualSet (normS : Seminorm ℝ (Euc ι)) (hs : ∀ x, normS x = 0 → x = 0) (g :
    Euc ι) : BddAbove {r : ℝ | ∃ v, normS v ≤ 1 ∧ r = ⟪g, v⟫_ℝ} := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_le_seminorm normS hs; refine ⟨‖g‖ / c, fun _ ⟨v, hv, hr⟩
    ↦ hr ▸ (real_inner_le_norm g v).trans ?_⟩
  have hvn : ‖v‖ ≤ 1 / c := (le_div_iff₀ hc_pos).mpr (by linarith [hc_le v]); exact mul_one_div ‖g‖
    c ▸ (by gcongr)
section DualProps
variable (normS : Seminorm ℝ (EuclideanSpace ℝ ι)) (hs : ∀ x, normS x = 0 → x = 0)
/-- Nonnegativity of `dualSeminorm`. -/
theorem dualSeminorm_nonneg (g : EuclideanSpace ℝ ι) : 0 ≤ dualSeminorm normS hs g := le_csSup
    (bddAbove_dualSet normS hs g) ⟨0, by simp, by simp⟩
/-- Evaluation of `dualSeminorm` at zero. -/
@[simp] theorem dualSeminorm_zero : dualSeminorm normS hs 0 = 0 := le_antisymm (csSup_le ⟨0, 0,
    by simp, by simp⟩ fun _ ⟨_, _, hr⟩ ↦ by simp [hr]) (dualSeminorm_nonneg normS hs 0)
/-- Generalized Cauchy–Schwarz pairing bound `⟪g, x⟫ ≤ ‖g‖_s^* * ‖x‖_s`. -/
theorem inner_le_dualSeminorm_mul (g x : EuclideanSpace ℝ ι) : ⟪g, x⟫_ℝ ≤ dualSeminorm normS hs g *
    normS x := by
  by_cases hx : normS x = 0; · rw [hx, hs x hx, inner_zero_right, mul_zero]
  have hpos : 0 < normS x := lt_of_le_of_ne (apply_nonneg normS x) (Ne.symm hx); have hv : normS
    ((normS x)⁻¹ • x) ≤ 1 := (by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀
      hpos.ne']); have hsup := le_csSup (bddAbove_dualSet normS hs g) ⟨(normS x)⁻¹ • x, hv, rfl⟩;
    rwa [inner_smul_right, ← div_eq_inv_mul, div_le_iff₀ hpos] at hsup
/-- Two-sided pairing bound `|⟪g, x⟫| ≤ ‖g‖_s^* * ‖x‖_s`. -/
theorem abs_inner_le_dualSeminorm_mul (g x : EuclideanSpace ℝ ι) : |⟪g, x⟫_ℝ| ≤ dualSeminorm normS
    hs g * normS x := by
  refine abs_le.mpr ⟨?_, inner_le_dualSeminorm_mul normS hs g x⟩
  have h := inner_le_dualSeminorm_mul normS hs g (-x); rw [inner_neg_right, map_neg_eq_map] at h;
    linarith
end DualProps
section SmoothDefs
variable (normS : Seminorm ℝ (EuclideanSpace ℝ ι)) (L : ℝ) (h : EuclideanSpace ℝ ι → ℝ)
/-- Convexity, differentiability, and `L`-smoothness of `h` with respect to `normS`. -/
def IsSmoothWrtNorm : Prop := ConvexOn ℝ Set.univ h ∧ Differentiable ℝ h ∧ ∀ x y, h y ≤ h x +
    ⟪gradient h x, y - x⟫_ℝ + (L / 2) * (normS (y - x)) ^ 2
/-- Definitional unfolding equality for `IsSmoothWrtNorm`. -/
theorem isSmoothWrtNorm_def : IsSmoothWrtNorm normS L h = (ConvexOn ℝ Set.univ h ∧ Differentiable ℝ
    h ∧ ∀ x y, h y ≤ h x + ⟪gradient h x, y - x⟫_ℝ + (L / 2) * (normS (y - x)) ^ 2) := rfl
/-- Characterization of `IsSmoothWrtNorm` via convexity, differentiability, and smoothness. -/
@[simp] theorem isSmoothWrtNorm_iff : IsSmoothWrtNorm normS L h ↔ ConvexOn ℝ Set.univ h ∧
    Differentiable ℝ h ∧ ∀ x y, h y ≤ h x + ⟪gradient h x, y - x⟫_ℝ + (L / 2) * (normS (y - x)) ^ 2
    := Iff.rfl
end SmoothDefs
private lemma fderiv_grad (h : Euc ι → ℝ) (x v) : fderiv ℝ h x v = ⟪gradient h x, v⟫_ℝ := by
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
private lemma hasDerivAt_line_zero {h : Euc ι → ℝ} (hd : Differentiable ℝ h) (x d : Euc ι) :
    HasDerivAt (fun t : ℝ ↦ h (x + t • d)) ⟪gradient h x, d⟫_ℝ 0 := by
  have hp : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := (((hasDerivAt_id (0 : ℝ)).smul_const
    d).const_add x).congr_deriv (by simp); have hf : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • d)
    := (by simpa using (hd x).hasFDerivAt); exact (hf.comp_hasDerivAt 0 hp).congr_deriv
    (fderiv_grad h x d)
private lemma inner_grad_smul {g : Euc ι → ℝ} {d : Euc ι} {s r : ℝ} (hd : DifferentiableAt ℝ g (s •
    d)) (hg : ∀ t, g (t • d) = (1 / 2) * t ^ 2 * r) : ⟪gradient g (s • d), d⟫_ℝ = s * r := by
  have hp : HasDerivAt (fun t : ℝ ↦ t • d) d s := ((hasDerivAt_id s).smul_const d).congr_deriv
    (one_smul ℝ d); have h1 : HasDerivAt (fun t : ℝ ↦ g (t • d)) ⟪gradient g (s • d), d⟫_ℝ s :=
    (hd.hasFDerivAt.comp_hasDerivAt s hp).congr_deriv (fderiv_grad g (s • d) d); rw [funext hg]
    at h1; exact h1.unique ((((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).mul_const r).congr_deriv
    (by ring))
private lemma hasGrad_of_bounds {f : Euc ι → ℝ} {x v : Euc ι} {B : ℝ} (hlo : ∀ y, f x + ⟪v, y -
    x⟫_ℝ ≤ f y) (hhi : ∀ y, f y ≤ f x + ⟪v, y - x⟫_ℝ + B * ‖y - x‖ ^ 2) : HasGradientAt f v x := by
  have hB : 0 ≤ max B 0 := le_max_right _ _; have hc : Continuous fun y ↦ max B 0 * ‖y - x‖ :=
    continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const)); refine
    hasGradientAt_iff_tendsto.mpr (squeeze_zero (g := fun y ↦ max B 0 * ‖y - x‖)
    (fun _ ↦ by positivity) (fun y ↦ ?_) (by simpa using hc.tendsto x))
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hlo y])]; have hsub : f y - f x - ⟪v, y - x⟫_ℝ
    ≤ max B 0 * ‖y - x‖ ^ 2 :=
    (by linarith [hhi y, mul_le_mul_of_nonneg_right (le_max_left B 0) (sq_nonneg ‖y - x‖)])
  by_cases hyx : ‖y - x‖ = 0; · simp [hyx]
  exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq (by field_simp)
private lemma convex_tangent {h : Euc ι → ℝ} (hc : ConvexOn ℝ Set.univ h) (hd : Differentiable ℝ h)
    (x z : Euc ι) : h x + ⟪gradient h x, z - x⟫_ℝ ≤ h z := by
  let γ : ℝ → ℝ := fun t ↦ h (x + t • (z - x))
  have hγc : ConvexOn ℝ Set.univ γ := ⟨convex_univ, fun a _ b _ s t hs ht hst ↦ by
    have hpt : x + (s • a + t • b) • (z - x) = s • (x + a • (z - x)) + t • (x + b • (z - x)) :=
      (by rw [show t = 1 - s by linarith]; simp only [smul_eq_mul]; module); change h (x + (s • a +
      t • b) • (z - x)) ≤ _; rw [hpt]; exact hc.2 trivial trivial hs ht hst⟩
  have hslope := hγc.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one
    (hasDerivAt_line_zero hd x (z - x)); linarith [show slope γ 0 1 = h z - h x
    by simp [γ, slope_def_field]]
/-- Baillon–Haddad dual-norm Lipschitz continuity of the gradient for `IsSmoothWrtNorm`. -/
theorem dualSeminorm_gradient_sub_le (normS : Seminorm ℝ (EuclideanSpace ℝ ι)) (hs : ∀ x, normS x =
    0 → x = 0) {L : ℝ} (hL : 0 < L) {h : EuclideanSpace ℝ ι → ℝ} (hh : IsSmoothWrtNorm normS L h)
    (x y : EuclideanSpace ℝ ι) : dualSeminorm normS hs (gradient h x - gradient h y) ≤ L * normS (x
    - y) := by
  rcases hh with ⟨hc, hd, hsm⟩; by_cases hxy : normS (x - y) = 0
  · rw [hxy, sub_eq_zero.mp (hs _ hxy), sub_self, dualSeminorm_zero, mul_zero]
  · set t := normS (x - y); have ht : 0 < t := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hxy);
      refine csSup_le ⟨0, 0, by simp, by simp⟩ fun _ ⟨v, hv, hr⟩ ↦ hr ▸ ?_
    have hnw : (normS (t • v)) ^ 2 ≤ t ^ 2 := (by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht]; exact pow_le_pow_left₀
        (by positivity) (mul_le_of_le_one_right ht.le hv) 2); have h1 := convex_tangent hc hd x (y
      + t • v); have h2 := hsm y (y + t • v); have h3 := hsm x y; rw [show (y + t • v) - x = (y -
      x) + t • v by abel, inner_add_right, inner_smul_right] at h1; rw [add_sub_cancel_left,
      inner_smul_right] at h2; rw [map_sub_rev normS y x] at h3; have hmul : t * ⟪gradient h x -
      gradient h y, v⟫_ℝ ≤ t * (L * t) := (by
      rw [inner_sub_left, mul_sub]; linarith [mul_le_mul_of_nonneg_left hnw
        (by positivity : 0 ≤ L / 2), show (L / 2) * t ^ 2 + (L / 2) * t ^ 2 = t * (L * t)
        by ring]); exact le_of_mul_le_mul_left hmul ht
end SeminormsSmooth
private lemma convexOn_half_sq {E : Type*} [AddCommGroup E] [Module ℝ E] (p : Seminorm ℝ E) :
    ConvexOn ℝ Set.univ (halfSq p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have htri : p (a • x + b • y) ≤ a * p x + b * p y := (map_add_le_add p _ _).trans_eq
    (by simp [map_smul_eq_mul, abs_of_nonneg ha, abs_of_nonneg hb]); have hsq1 := pow_le_pow_left₀
    (apply_nonneg p _) htri 2; have hb_eq : b = 1 - a := (by linarith); have hdiff : a * (p x) ^ 2
    + b * (p y) ^ 2 - (a * p x + b * p y) ^ 2 = a * b * (p x - p y) ^ 2 := (by subst hb_eq; ring);
    simp only [halfSq, smul_eq_mul]; linarith [show 0 ≤ a * b * (p x - p y) ^ 2 by positivity]
section MoreauBasic
variable {ι : Type*} (normC normS : Seminorm ℝ (EuclideanSpace ℝ ι))
/-- Generalized Moreau Envelope `inf_u { (1 / 2) * ‖u‖_c^2 + (1 / (2 * θ)) * ‖x - u‖_s^2 }`. -/
noncomputable def moreauEnvelope (θ : ℝ) (x : EuclideanSpace ℝ ι) : ℝ := sInf ((fun u ↦ (1 / 2 : ℝ)
    * (normC u) ^ 2 + (1 / (2 * θ)) * (normS (x - u)) ^ 2) '' Set.univ)
/-- Nonnegativity of `moreauEnvelope` for `0 ≤ θ`. -/
theorem moreauEnvelope_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (x : EuclideanSpace ℝ ι) : 0 ≤ moreauEnvelope
    normC normS θ x := by
  exact le_csInf ⟨_, 0, trivial, rfl⟩ fun _ ⟨_, _, h⟩ ↦ h ▸ by positivity
/-- Pointwise infimum bound `M(x) ≤ (1 / 2) * ‖u‖_c^2 + (1 / (2 * θ)) * ‖x - u‖_s^2`. -/
theorem moreauEnvelope_le_apply {θ : ℝ} (hθ : 0 ≤ θ) (x u : EuclideanSpace ℝ ι) : moreauEnvelope
    normC normS θ x ≤ (1 / 2 : ℝ) * (normC u) ^ 2 + (1 / (2 * θ)) * (normS (x - u)) ^ 2 := csInf_le
    ⟨0, by rintro _ ⟨v, _, rfl⟩; positivity⟩ ⟨u, trivial, rfl⟩
/-- Evaluation of `moreauEnvelope` at zero. -/
@[simp] theorem moreauEnvelope_zero {θ : ℝ} (hθ : 0 ≤ θ) : moreauEnvelope normC normS θ 0 = 0 :=
    le_antisymm (by simpa using moreauEnvelope_le_apply normC normS hθ 0 0) (moreauEnvelope_nonneg
    normC normS hθ 0)
/-- Global minimizer attainment for `moreauEnvelope` when `0 < θ` and `normC` is definite. -/
theorem exists_moreauEnvelope_minimizer [Finite ι] {θ : ℝ} (hθ : 0 < θ) (hc : ∀ z, normC z = 0 → z
    = 0) (x : EuclideanSpace ℝ ι) : ∃ u : EuclideanSpace ℝ ι, moreauEnvelope normC normS θ x = (1 /
    2 : ℝ) * (normC u) ^ 2 + (1 / (2 * θ)) * (normS (x - u)) ^ 2 ∧ ∀ v, (1 / 2 : ℝ) * (normC u) ^ 2
    + (1 / (2 * θ)) * (normS (x - u)) ^ 2 ≤ (1 / 2 : ℝ) * (normC v) ^ 2 + (1 / (2 * θ)) * (normS (x
    - v)) ^ 2 := by
  let _fintype := Fintype.ofFinite ι; obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_le_seminorm normC hc;
    let ψ : Euc ι → ℝ := fun u ↦ (1 / 2 : ℝ) * (normC u) ^ 2 + (1 / (2 * θ)) * (normS (x - u)) ^ 2;
    have hψ0 : 0 ≤ ψ 0 := (by dsimp [ψ]; positivity); let R := Real.sqrt (2 * ψ 0 + 1) / c; have
    hR0 : 0 ≤ R := div_nonneg (Real.sqrt_nonneg _) hc_pos.le; have hcont : Continuous ψ :=
    (continuous_const.mul ((cont_sn normC).pow 2)).add (continuous_const.mul (((cont_sn normS).comp
    ((continuous_const (y := x)).sub continuous_id)).pow 2)); obtain ⟨u₀, _, hu₀_min⟩ :=
    (isCompact_closedBall (0 : Euc ι) R).exists_isMinOn ⟨0, Metric.mem_closedBall_self hR0⟩
    hcont.continuousOn
  have hmin_all : ∀ v, ψ u₀ ≤ ψ v := fun v ↦ by
    by_cases hv : v ∈ Metric.closedBall (0 : Euc ι) R; · exact hu₀_min hv
    have hcv : Real.sqrt (2 * ψ 0 + 1) < normC v :=
      (by linarith [(div_lt_iff₀ hc_pos).mp (by simpa [Metric.mem_closedBall] using hv), hc_le v]);
      have hsq : 2 * ψ 0 + 1 < (normC v) ^ 2 := (by
      simpa [Real.mul_self_sqrt (by positivity : 0 ≤ 2 * ψ 0 + 1), sq] using mul_self_lt_mul_self
        (Real.sqrt_nonneg _) hcv); refine (hu₀_min (Metric.mem_closedBall_self hR0)).trans ?_
    have hnn : 0 ≤ (1 / (2 * θ)) * (normS (x - v)) ^ 2 := (by positivity); linarith [show ψ v = (1
      / 2 : ℝ) * (normC v) ^ 2 + (1 / (2 * θ)) * (normS (x - v)) ^ 2 from rfl]
  exact ⟨u₀, le_antisymm (moreauEnvelope_le_apply normC normS hθ.le x u₀) (le_csInf ⟨ψ 0, 0,
    trivial, rfl⟩ fun _ ⟨v, _, hv⟩ ↦ hv ▸ hmin_all v), hmin_all⟩
private lemma moreau_smul {θ : ℝ} (hθ : 0 < θ) (a : ℝ) (x : Euc ι) : moreauEnvelope normC normS θ
    (a • x) = a ^ 2 * moreauEnvelope normC normS θ x := by
  by_cases ha : a = 0; · simp [ha, moreauEnvelope_zero normC normS hθ.le]
  have hle : ∀ (b : ℝ), b ≠ 0 → ∀ z, moreauEnvelope normC normS θ (b • z) ≤ b ^ 2 * moreauEnvelope
    normC normS θ z := (by
    intro b hb z; have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb; rw [← div_le_iff₀' hb2]; refine
      le_csInf ⟨_, 0, trivial, rfl⟩ ?_; rintro _ ⟨u, _, rfl⟩; rw [div_le_iff₀' hb2]; refine
      (moreauEnvelope_le_apply normC normS hθ.le _ (b • u)).trans_eq ?_; rw [← smul_sub,
      map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs]; ring_nf; rw [sq_abs]; ring); refine
    le_antisymm (hle a ha x) ?_; have hinv := hle a⁻¹ (inv_ne_zero ha) (a • x)
  rw [inv_smul_smul₀ ha, inv_pow] at hinv; exact (le_inv_mul_iff₀ (sq_pos_of_ne_zero ha)).mp hinv
private lemma le_sqrt_moreau {θ : ℝ} (hθ : 0 < θ) {c : ℝ} (x) (h : ∀ u, c ≤ Real.sqrt ((normC u) ^
    2 + (normS (x - u)) ^ 2 / θ)) : c ≤ Real.sqrt (2 * moreauEnvelope normC normS θ x) := by
  by_cases hc : c ≤ 0; · exact hc.trans (Real.sqrt_nonneg _)
  push Not at hc; refine Real.le_sqrt_of_sq_le ((div_le_iff₀' zero_lt_two).mp ?_)
  refine le_csInf ⟨_, 0, trivial, rfl⟩ ?_; rintro _ ⟨u, _, rfl⟩; rw [div_le_iff₀' zero_lt_two]
  exact (pow_le_pow_left₀ hc.le (h u) 2).trans ((Real.sq_sqrt (by positivity)).le.trans_eq
    (by ring))
/-- Norm `‖x‖_m = √(2 * M(x))` induced by the Generalized Moreau Envelope for `0 < θ`. -/
noncomputable def moreauSeminorm (θ : ℝ) (hθ : 0 < θ) : Seminorm ℝ (EuclideanSpace ℝ ι) :=
  Seminorm.of (fun x ↦ Real.sqrt (2 * moreauEnvelope normC normS θ x)) (fun x y ↦ by
      let M := moreauEnvelope normC normS θ
      suffices h1 : ∀ v, Real.sqrt (2 * M (x + y)) -
          Real.sqrt ((normC v) ^ 2 + (normS (y - v)) ^ 2 / θ) ≤ Real.sqrt (2 * M x) by
        linarith [le_sqrt_moreau normC normS hθ (c := Real.sqrt (2 * M (x + y)) - Real.sqrt (2 * M
          x)) y fun v ↦ by linarith [h1 v]]
      intro v; refine le_sqrt_moreau normC normS hθ x fun u ↦ ?_
      set a₁ := normC u; set s₁ := normS (x - u); set a₂ := normC v; set s₂ := normS (y - v); set X
        := a₁ ^ 2 + s₁ ^ 2 / θ; set Y := a₂ ^ 2 + s₂ ^ 2 / θ; have ha₁ := apply_nonneg normC u;
        have hs₁ := apply_nonneg normS (x - u); have ha₂ := apply_nonneg normC v; have hs₂ :=
        apply_nonneg normS (y - v); set sxy := normS ((x + y) - (u + v)); have hsq2 : sxy ^ 2 / θ ≤
        (s₁ + s₂) ^ 2 / θ := (by
        dsimp [sxy]; rw [show (x + y) - (u + v) = (x - u) + (y - v) by abel]; exact
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (apply_nonneg _ _) (map_add_le_add normS _
          _) 2) hθ.le); have hsum : 2 * M (x + y) ≤ (a₁ + a₂) ^ 2 + (s₁ + s₂) ^ 2 / θ := (by
        linarith [moreauEnvelope_le_apply normC normS hθ.le (x + y) (u + v), pow_le_pow_left₀
          (apply_nonneg _ _) (map_add_le_add normC u v) 2, show (1 / (2 * θ)) * sxy ^ 2 = (sxy ^
          2 / θ) / 2 by ring]); have hcs : a₁ * a₂ + s₁ * s₂ / θ ≤ Real.sqrt X * Real.sqrt Y := (by
        rw [← Real.sqrt_mul (by positivity)]; exact Real.le_sqrt_of_sq_le
          (by dsimp [X, Y]; field_simp; nlinarith [sq_nonneg (a₁ * s₂ - a₂ * s₁)])); have hmink :
        (a₁ + a₂) ^ 2 + (s₁ + s₂) ^ 2 / θ ≤ (Real.sqrt X + Real.sqrt Y) ^ 2 := (by
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ X), Real.sq_sqrt (by positivity : 0 ≤ Y),
          show (s₁ + s₂) ^ 2 / θ = s₁ ^ 2 / θ + s₂ ^ 2 / θ + 2 * (s₁ * s₂ / θ) by ring]); linarith
        [Real.sqrt_le_iff.mpr ⟨by positivity, hsum.trans hmink⟩])
    (fun a x ↦ by
      let M := moreauEnvelope normC normS θ x; rw [moreau_smul normC normS hθ a x, show 2 * (a ^ 2
        * M) = a ^ 2 * (2 * M) by ring, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs,
        Real.norm_eq_abs])
/-- Evaluation of `moreauSeminorm` as `√(2 * moreauEnvelope)`. -/
@[simp] theorem moreauSeminorm_apply (θ : ℝ) (hθ : 0 < θ) (x : EuclideanSpace ℝ ι) : moreauSeminorm
    normC normS θ hθ x = Real.sqrt (2 * moreauEnvelope normC normS θ x) := rfl
/-- Representation `M(x) = (1 / 2) * ‖x‖_m^2` of the Generalized Moreau Envelope. -/
theorem moreauEnvelope_eq_half_sq {θ : ℝ} (hθ : 0 < θ) (x : EuclideanSpace ℝ ι) : moreauEnvelope
    normC normS θ x = (1 / 2 : ℝ) * (moreauSeminorm normC normS θ hθ x) ^ 2 := by
  rw [moreauSeminorm_apply, Real.sq_sqrt
    (by have := moreauEnvelope_nonneg normC normS hθ.le x; positivity)]; ring
/-- Definiteness of `moreauSeminorm` when both `normC` and `normS` are definite. -/
theorem eq_zero_of_moreauSeminorm_eq_zero [Finite ι] {θ : ℝ} (hθ : 0 < θ) (hc : ∀ z, normC z = 0 →
    z = 0) (hs : ∀ z, normS z = 0 → z = 0) {x : EuclideanSpace ℝ ι} (hx : moreauSeminorm normC
    normS θ hθ x = 0) : x = 0 := by
  obtain ⟨u, hu, _⟩ := exists_moreauEnvelope_minimizer normC normS hθ hc x; rw
    [moreauEnvelope_eq_half_sq normC normS hθ x, hx] at hu; have h2 : 0 < 1 / (2 * θ) :=
    (by positivity); have hcu : normC u = 0 := sq_eq_zero_iff.mp
    (by nlinarith [sq_nonneg (normS (x - u))]); simpa [hc u hcu] using hs (x - u)
    (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (normC u)]))
/-- Lower norm-equivalence bound `√(1 + θ * ℓ_cs^2) * ‖x‖_m ≤ ‖x‖_c` when `ℓ_cs * ‖·‖_s ≤ ‖·‖_c`. -/
theorem mul_moreauSeminorm_le_normC {θ ℓ_cs : ℝ} (hθ : 0 < θ) (hℓ : 0 < ℓ_cs) (hℓ_le : ∀ z, ℓ_cs *
    normS z ≤ normC z) (x : EuclideanSpace ℝ ι) : Real.sqrt (1 + θ * ℓ_cs ^ 2) * moreauSeminorm
    normC normS θ hθ x ≤ normC x := by
  set α := 1 + θ * ℓ_cs ^ 2; set c := normC x; have h1α : 0 < α := (by positivity); set t := 1 / α;
    set s := (θ * ℓ_cs ^ 2) / α; have ht0 : 0 ≤ t := (by positivity); have hs0 : 0 ≤ s :=
    (by positivity); have hsub : x - t • x = s • x :=
    (by rw [show s = 1 - t by dsimp [t, s, α]; field_simp; ring, sub_smul, one_smul]); have hs_le :
    (normS (x - t • x)) ^ 2 ≤ s ^ 2 * c ^ 2 / ℓ_cs ^ 2 := (by
    rw [hsub, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hs0, mul_pow, le_div_iff₀
      (sq_pos_of_pos hℓ)]; nlinarith [pow_le_pow_left₀
      (by have := apply_nonneg normS x; positivity) (hℓ_le x) 2]); have h1 :=
    moreauEnvelope_le_apply normC normS hθ.le x (t • x); rw [map_smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg ht0, mul_pow] at h1; have h2 : 2 * moreauEnvelope normC normS θ x ≤ t ^ 2 * c ^ 2
    + (1 / θ) * (s ^ 2 * c ^ 2 / ℓ_cs ^ 2) := (by
    linarith [mul_le_mul_of_nonneg_left hs_le (by positivity : 0 ≤ 1 / θ), show (1 / (2 * θ)) *
      (normS (x - t • x)) ^ 2 = ((1 / θ) * (normS (x - t • x)) ^ 2) / 2 by ring]); have hM :=
    h2.trans_eq (show t ^ 2 * c ^ 2 + (1 / θ) * (s ^ 2 * c ^ 2 / ℓ_cs ^ 2) = c ^ 2 / α
    by dsimp [t, s, α]; field_simp); have hnn := moreauEnvelope_nonneg normC normS hθ.le x; exact
    le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt h1α.le, moreauSeminorm_apply,
      Real.sq_sqrt (by positivity)]; exact (le_div_iff₀' h1α).mp hM) (apply_nonneg _ x)
/-- Upper norm-equivalence bound `‖x‖_c ≤ √(1 + θ * u_cs^2) * ‖x‖_m` when `‖·‖_c ≤ u_cs * ‖·‖_s`. -/
theorem normC_le_mul_moreauSeminorm {θ u_cs : ℝ} (hθ : 0 < θ) (hu : 0 < u_cs) (hu_le : ∀ z, normC z
    ≤ u_cs * normS z) (x : EuclideanSpace ℝ ι) : normC x ≤ Real.sqrt (1 + θ * u_cs ^ 2) *
    moreauSeminorm normC normS θ hθ x := by
  set α := θ * u_cs ^ 2; have hα : 0 < α := (by positivity); have h1α : 0 < 1 + α := (by positivity)
  have hbound : (normC x) ^ 2 / (2 * (1 + α)) ≤ moreauEnvelope normC normS θ x := by
    refine le_csInf ⟨_, 0, trivial, rfl⟩ ?_; rintro _ ⟨u, _, rfl⟩; rw [div_le_iff₀ (by positivity)]
    set a := normC u; set b := normC (x - u); have htri := pow_le_pow_left₀ (apply_nonneg normC x)
      (by simpa [a, b] using map_add_le_add normC u (x - u)) 2; have hcs : (a + b) ^ 2 ≤ (1 + α) *
      (a ^ 2 + b ^ 2 / α) := sub_nonneg.mp <| (show (1 + α) * (a ^ 2 + b ^ 2 / α) - (a + b) ^ 2 =
      (α * a - b) ^ 2 / α by field_simp; ring).symm ▸ (by positivity); have hs_ge : b ^ 2 / α ≤ (1
      / θ) * (normS (x - u)) ^ 2 := (by
      dsimp [α, b]; rw [div_le_iff₀ (by positivity)]; exact (pow_le_pow_left₀ (apply_nonneg normC
        _) (hu_le (x - u)) 2).trans_eq (by rw [mul_pow]; field_simp)); exact htri.trans (hcs.trans
      ((mul_le_mul_of_nonneg_left (add_le_add_right hs_ge _) h1α.le).trans_eq (by ring)))
  have hnn := moreauEnvelope_nonneg normC normS hθ.le x; refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt h1α.le, moreauSeminorm_apply, Real.sq_sqrt (by positivity)]; linarith
    [(div_le_iff₀ (show 0 < 2 * (1 + α) by positivity)).mp hbound]
end MoreauBasic
section MoreauSmooth
variable {ι : Type*} [Fintype ι] (normC normS : Seminorm ℝ (EuclideanSpace ℝ ι))
/-- `(L / θ)`-smoothness of `moreauEnvelope normC normS θ` with respect to `normS`. -/
theorem isSmoothWrtNorm_moreauEnvelope {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hc : ∀ z, normC z = 0 →
    z = 0) (hg : IsSmoothWrtNorm normS L (fun z ↦ (1 / 2 : ℝ) * (normS z) ^ 2)) : IsSmoothWrtNorm
    normS (L / θ) (moreauEnvelope normC normS θ) := by
  let f := halfSq normC; let g := halfSq normS; change IsSmoothWrtNorm normS L g at hg; let M :=
    moreauEnvelope normC normS θ; have hM_conv : ConvexOn ℝ Set.univ M := (by
    rw [show M = _ from funext (moreauEnvelope_eq_half_sq normC normS hθ)]; exact
      convexOn_half_sq _); obtain ⟨C, _, hC_le⟩ := normS.bound_of_continuous_normedSpace (cont_sn
    normS); let Up (x vx : Euc ι) := ∀ y, M y ≤ M x + ⟪vx, y - x⟫_ℝ + ((L / θ) / 2) * (normS (y -
    x)) ^ 2
  have hex_grad : ∀ x, ∃ vx, HasGradientAt M vx x ∧ Up x vx := fun x ↦ by
    obtain ⟨ux, hux_eq, hux_min⟩ := exists_moreauEnvelope_minimizer normC normS hθ hc x; let vx :=
      (1 / θ) • gradient g (x - ux); have hvx : ∀ w, (1 / θ) * ⟪gradient g (x - ux), w⟫_ℝ = ⟪vx,
      w⟫_ℝ := (fun w ↦ by simp [vx, inner_smul_left]); have hψ : ∀ y u, (1 / 2 : ℝ) * (normC u) ^ 2
      + (1 / (2 * θ)) * (normS (y - u)) ^ 2 = f u + (1 / θ) * g (y - u) :=
      (fun _ _ ↦ by dsimp [f, g, halfSq]; ring); have hMx : M x = f ux + (1 / θ) * g (x - ux) := hψ
      x ux ▸ hux_eq
    have hupper : Up x vx := fun y ↦ by
      have hMy := hψ y ux ▸ moreauEnvelope_le_apply normC normS hθ.le y ux; have hg_up : g (y -
        ux) ≤ g (x - ux) + ⟪gradient g (x - ux), y - x⟫_ℝ + (L / 2) * (normS (y - x)) ^ 2 :=
        (by simpa [sub_sub_sub_cancel_right] using hg.2.2 (x - ux) (y - ux)); linarith
        [mul_le_mul_of_nonneg_left hg_up (show 0 ≤ 1 / θ by positivity), hvx (y - x), show (1 / θ) *
        ((L / 2) * (normS (y - x)) ^ 2) = ((L / θ) / 2) * (normS (y - x)) ^ 2 by ring]
    have hvar : ∀ u, ⟪vx, u - ux⟫_ℝ ≤ f u - f ux := (fun u ↦ le_of_forall_pos_le_add fun ε hε ↦ (by
      set d := u - ux; set q := (L / (2 * θ)) * (normS d) ^ 2; have hq1 : 0 < q + 1 :=
        (by positivity); set t := min (1 / 2 : ℝ) (ε / (q + 1)); set ut := (1 - t) • ux + t • u;
        have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε hq1); have ht1 : t ≤ 1 :=
        (min_le_left _ _).trans (by norm_num); have hopt : f ux + (1 / θ) * g (x - ux) ≤ f ut +
        (1 / θ) * g (x - ut) := (by simp_rw [← hψ]; exact hux_min ut); have hcc : f ut ≤ (1 - t)
        * f ux + t * f u := (convexOn_half_sq normC).2 (mem_univ ux) (mem_univ u) (sub_nonneg.mpr
        ht1) ht0.le (sub_add_cancel 1 t); have hsm := hg.2.2 (x - ux) (x - ut); rw [show (x - ut)
        - (x - ux) = -(t • d) by dsimp [ut, d]; module, inner_neg_right, inner_smul_right,
        map_neg_eq_map, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht0, mul_pow] at hsm; have
        htK : t * q ≤ ε := (mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (div_pos
        hε hq1).le).trans_eq (div_mul_cancel₀ ε hq1.ne'); nlinarith [mul_le_mul_of_nonneg_left
        hsm (show 0 ≤ 1 / θ by positivity), hvx d, show (1 / θ) * (t ^ 2 * ((L / 2) * (normS d) ^
        2)) = t ^ 2 * q by dsimp [q]; ring]))
    have hlower : ∀ y, M x + ⟪vx, y - x⟫_ℝ ≤ M y := fun y ↦ by
      obtain ⟨uy, huy_eq, _⟩ := exists_moreauEnvelope_minimizer normC normS hθ hc y; have h2 :=
        mul_le_mul_of_nonneg_left (convex_tangent hg.1 hg.2.1 (x - ux) (y - uy)) (show 0 ≤ 1 / θ
        by positivity); rw [show y - x = (uy - ux) + ((y - uy) - (x - ux)) by abel, inner_add_right]
      linarith [hψ y uy ▸ huy_eq, hvar uy, hvx ((y - uy) - (x - ux)),
        mul_add (1 / θ) (g (x - ux)) ⟪gradient g (x - ux), (y - uy) - (x - ux)⟫_ℝ]
    refine ⟨vx, hasGrad_of_bounds (B := ((L / θ) / 2) * C ^ 2) hlower fun y ↦ ?_, hupper⟩
    have hns := mul_pow C ‖y - x‖ 2 ▸ pow_le_pow_left₀ (apply_nonneg _ _) (hC_le (y - x)) 2;
      linarith [hupper y, mul_le_mul_of_nonneg_left hns (show 0 ≤ (L / θ) / 2 by positivity)]
  refine ⟨hM_conv, fun x ↦ (hex_grad x).choose_spec.1.differentiableAt, fun x y ↦ ?_⟩
  obtain ⟨vx, hvx_grad, hvx_up⟩ := hex_grad x; exact hvx_grad.gradient ▸ hvx_up y
private lemma inner_grad_self {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hc : ∀ z, normC z = 0 → z = 0)
    (hg : IsSmoothWrtNorm normS L (halfSq normS)) (z : Euc ι) : ⟪gradient (moreauEnvelope normC
    normS θ) z, z⟫_ℝ = 2 * moreauEnvelope normC normS θ z := by
  simpa [one_smul, one_mul] using inner_grad_smul (s := 1) (r := 2 * moreauEnvelope normC normS θ z)
    (by simpa using (isSmoothWrtNorm_moreauEnvelope normC normS hθ hL hc hg).2.1 z)
    fun t ↦ by rw [moreau_smul normC normS hθ]; ring
private lemma inner_grad_le_mul {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hc : ∀ z, normC z = 0 → z = 0)
    (hg : IsSmoothWrtNorm normS L (halfSq normS)) (z w : Euc ι) : ⟪gradient (moreauEnvelope normC
    normS θ) z, w⟫_ℝ ≤ moreauSeminorm normC normS θ hθ z * moreauSeminorm normC normS θ hθ w := by
  have hM := isSmoothWrtNorm_moreauEnvelope normC normS hθ hL hc hg; set a := moreauSeminorm normC
    normS θ hθ z with ha_def; set b := moreauSeminorm normC normS θ hθ w with hb_def; set c :=
    ⟪gradient (moreauEnvelope normC normS θ) z, w⟫_ℝ; have hquad : ∀ s : ℝ, 2 * s * c ≤ a ^ 2 + s ^
    2 * b ^ 2 := (fun s ↦ (by
    have htan := convex_tangent hM.1 hM.2.1 z (s • w); rw [inner_sub_right, inner_smul_right,
      inner_grad_self normC normS hθ hL hc hg z, moreau_smul normC normS hθ s w,
      moreauEnvelope_eq_half_sq normC normS hθ z, moreauEnvelope_eq_half_sq normC normS hθ w, ←
      ha_def, ← hb_def] at htan; linarith))
  by_contra! hlt; have hab0 : 0 ≤ a * b := mul_nonneg (apply_nonneg _ z) (apply_nonneg _ w)
  have hc0 : 0 < c := hab0.trans_lt hlt; by_cases hb : b = 0
  · have h1 := hquad (a ^ 2 / c + 1); rw [hb, zero_pow two_ne_zero, mul_zero, add_zero] at h1;
      linarith [sq_nonneg a, show 2 * (a ^ 2 / c + 1) * c = 2 * a ^ 2 + 2 * c by field_simp]
  · have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb; have h1 := mul_le_mul_of_nonneg_right (hquad (c /
      b ^ 2)) hb2.le; have h2 : (2 * (c / b ^ 2) * c) * b ^ 2 = 2 * c ^ 2 := (by field_simp); have
      h3 : (a ^ 2 + (c / b ^ 2) ^ 2 * b ^ 2) * b ^ 2 = (a * b) ^ 2 + c ^ 2 := (by field_simp);
      nlinarith [mul_self_lt_mul_self hab0 hlt]
/-- Vanishing of the gradient of `moreauEnvelope` at zero. -/
theorem gradient_moreauEnvelope_zero {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hc : ∀ z, normC z
    = 0 → z = 0) (hg : IsSmoothWrtNorm normS L (fun z ↦ (1 / 2 : ℝ) * (normS z) ^ 2)) : gradient
    (moreauEnvelope normC normS θ) 0 = 0 := by
  have h := inner_grad_le_mul normC normS hθ hL hc hg 0 (gradient (moreauEnvelope normC normS θ) 0)
  rw [map_zero, zero_mul] at h; exact inner_self_eq_zero.mp (le_antisymm h real_inner_self_nonneg)
/-- Dual-norm linear growth bound `‖∇M(x)‖_s^* ≤ (L / θ) * ‖x‖_s` for `moreauEnvelope`. -/
theorem dualSeminorm_gradient_moreauEnvelope_le {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hc : ∀ z,
    normC z = 0 → z = 0) (hs : ∀ z, normS z = 0 → z = 0) (hg : IsSmoothWrtNorm normS L (fun z ↦ (1
    / 2 : ℝ) * (normS z) ^ 2)) (x : EuclideanSpace ℝ ι) : dualSeminorm normS hs (gradient
    (moreauEnvelope normC normS θ) x) ≤ (L / θ) * normS x := by
  simpa [gradient_moreauEnvelope_zero normC normS hθ hL hc hg] using dualSeminorm_gradient_sub_le
    normS hs (div_pos hL hθ) (isSmoothWrtNorm_moreauEnvelope normC normS hθ hL hc hg) x 0
/-- Negative Lyapunov drift inequality for `moreauEnvelope` under a `β`-contraction `barF`. -/
theorem mul_inner_gradient_moreauEnvelope_le {θ L ℓ_cs u_cs β α_k : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hℓ : 0 < ℓ_cs) (hu : 0 < u_cs) (hα : 0 ≤ α_k) (hc : ∀ z, normC z = 0 → z = 0) (hℓ_le : ∀ z,
    ℓ_cs * normS z ≤ normC z) (hu_le : ∀ z, normC z ≤ u_cs * normS z) (hg : IsSmoothWrtNorm normS L
    (fun z ↦ (1 / 2 : ℝ) * (normS z) ^ 2)) {barF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {xStar
    : EuclideanSpace ℝ ι} (hfix : barF xStar = xStar) (hcon : ∀ x₁ x₂, normC (barF x₁ - barF x₂) ≤
    β * normC (x₁ - x₂)) (x : EuclideanSpace ℝ ι) : α_k * ⟪gradient (moreauEnvelope normC normS θ)
    (x - xStar), barF x - x⟫_ℝ ≤ -2 * (1 - β * (Real.sqrt (1 + θ * u_cs ^ 2) / Real.sqrt (1 + θ *
    ℓ_cs ^ 2))) * α_k * moreauEnvelope normC normS θ (x - xStar) := by
  set z := x - xStar; set w := barF x - xStar; let M := moreauEnvelope normC normS θ; let mN :=
    moreauSeminorm normC normS θ hθ; set ℓ_cm := Real.sqrt (1 + θ * ℓ_cs ^ 2); set u_cm :=
    Real.sqrt (1 + θ * u_cs ^ 2); have hℓ_cm_pos : 0 < ℓ_cm := Real.sqrt_pos.mpr (by positivity);
    have hg0 := gradient_moreauEnvelope_zero normC normS hθ hL hc hg
  by_cases hcz : normC z = 0; · simp [hc z hcz, hg0, hθ.le]
  have hcz_pos : 0 < normC z := lt_of_le_of_ne (apply_nonneg _ z) (Ne.symm hcz); have hβ_nn :=
    nonneg_of_mul_nonneg_left ((apply_nonneg normC _).trans (hcon x xStar)) hcz_pos; have hw_bound
    : mN w ≤ β * (u_cm / ℓ_cm) * mN z := (by
    rw [show β * (u_cm / ℓ_cm) * mN z = (β * (u_cm * mN z)) / ℓ_cm by ring, le_div_iff₀'
      hℓ_cm_pos]; have hw_le : ℓ_cm * mN w ≤ normC (barF x - barF xStar) :=
      (by rw [hfix]; exact mul_moreauSeminorm_le_normC normC normS hθ hℓ hℓ_le w); exact
      hw_le.trans ((hcon x xStar).trans (mul_le_mul_of_nonneg_left (normC_le_mul_moreauSeminorm
      normC normS hθ hu hu_le z) hβ_nn)))
  have hinner : ⟪gradient M z, barF x - x⟫_ℝ ≤ -2 * (1 - β * (u_cm / ℓ_cm)) * M z := by
    dsimp [M]; rw [show barF x - x = w - z by dsimp [w, z]; abel, inner_sub_right, inner_grad_self
      normC normS hθ hL hc hg z]
    linarith [inner_grad_le_mul normC normS hθ hL hc hg z w,
      mul_le_mul_of_nonneg_left hw_bound (apply_nonneg mN z),
      show mN z * (β * (u_cm / ℓ_cm) * mN z) - 2 * M z = -2 * (1 - β * (u_cm / ℓ_cm)) * M z by
        rw [show M z = (1 / 2 : ℝ) * (mN z) ^ 2 from moreauEnvelope_eq_half_sq normC normS hθ z];
          ring]
  linarith [mul_le_mul_of_nonneg_left hinner hα]
end MoreauSmooth
/-- `1`-smoothness of `z ↦ (1 / 2) * ‖z‖_2^2` with respect to `l2Seminorm`. -/
theorem isSmoothWrtNorm_half_l2_sq (ι : Type*) [Fintype ι] : IsSmoothWrtNorm (l2Seminorm ι) 1 (fun
    z ↦ (1 / 2 : ℝ) * (l2Seminorm ι z) ^ 2) := by
  refine ⟨convexOn_half_sq (l2Seminorm ι), fun x ↦ ?_, fun x y ↦ ?_⟩
  · simpa using (TauCeti.hasGradientAt_mul_norm_sq_add 1 0 x).differentiableAt
  · have hg : HasGradientAt (fun z : Euc ι ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x :=
      (by simpa using TauCeti.hasGradientAt_mul_norm_sq_add (E := Euc ι) 1 0 x)
    simp only [l2Seminorm_apply]; rw [hg.gradient]; have hexp := norm_add_sq_real x (y - x); rw
      [add_sub_cancel] at hexp; linarith
section LpSmoothness
variable {ι : Type*} [Fintype ι]
private lemma lp_two_eq : lpSeminorm ι 2 (by norm_num) = l2Seminorm ι := by
  ext x; rw [lpSeminorm_apply, l2Seminorm_apply, EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, Real.rpow_two]
private lemma abs_rpow_sq (s q : ℝ) : |s| ^ q = (s ^ 2) ^ (q / 2) := by
  rw [← sq_abs, ← Real.rpow_natCast |s| 2, ← Real.rpow_mul (abs_nonneg s)]; congr 1; ring
private lemma deriv_abs_rpow {p : ℝ} (hp : 2 < p) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * t
    * |t| ^ (p - 2)) t := by
  simp_rw [abs_rpow_sq _ p]; exact ((hasDerivAt_pow 2 t).rpow_const (Or.inr
    (by linarith))).congr_deriv
    (by rw [abs_rpow_sq t (p - 2), show p / 2 - 1 = (p - 2) / 2 by ring]; ring)
private lemma deriv_sgn_rpow {p : ℝ} (hp : 2 < p) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ p * s * |s| ^
    (p - 2)) (p * (p - 1) * |t| ^ (p - 2)) t := by
  have hq : 0 < p - 2 := (by linarith); by_cases ht : t = 0
  · subst ht; rw [hasDerivAt_iff_tendsto]; have hc : Continuous fun s : ℝ ↦ p * |s| ^ (p - 2) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hq.le); refine squeeze_zero (g
      := fun s : ℝ ↦ p * |s| ^ (p - 2)) (fun _ ↦ by positivity) (fun s ↦ ?_)
      (by simpa [Real.zero_rpow hq.ne'] using hc.tendsto 0)
    simp only [sub_zero, abs_zero, Real.zero_rpow hq.ne', mul_zero, smul_eq_mul, Real.norm_eq_abs]
    by_cases hs : s = 0; · simp [hs, Real.zero_rpow hq.ne']
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ p by linarith), abs_of_nonneg (Real.rpow_nonneg
      (abs_nonneg s) _)]; have hpos := abs_ne_zero.mpr hs; exact
      (by field_simp : |s|⁻¹ * (p * |s| * |s| ^ (p - 2)) = p * |s| ^ (p - 2)).le
  · simp_rw [abs_rpow_sq _ (p - 2)]; have h1 : HasDerivAt (fun s : ℝ ↦ p * s) p t :=
      ((hasDerivAt_id t).const_mul p).congr_deriv (mul_one p); have h2 := (hasDerivAt_pow 2
      t).rpow_const (p := (p - 2) / 2) (Or.inl (pow_ne_zero 2 ht)); refine (h1.mul h2).congr_deriv
      ?_
    have hpow : (t ^ 2) ^ ((p - 2) / 2) = t ^ 2 * (t ^ 2) ^ ((p - 2) / 2 - 1) := by
      conv_lhs => rw [show (p - 2) / 2 = 1 + ((p - 2) / 2 - 1) by ring]
      rw [Real.rpow_add (sq_pos_of_ne_zero ht), Real.rpow_one]
    rw [hpow]; ring
private lemma le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hf : ∀ t, HasDerivAt f
    (f' t) t) (hf' : ∀ t ∈ Set.Ioo 0 b, 0 ≤ f' t) : f 0 ≤ f b := monotoneOn_of_deriv_nonneg
    (convex_Icc 0 b) (fun t _ ↦ (hf t).continuousAt.continuousWithinAt) (fun t _ ↦ (hf
    t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [interior_Icc] at ht; rw [(hf t).deriv]; exact hf' t ht) (left_mem_Icc.mpr
    hb) (right_mem_Icc.mpr hb) hb
private lemma quad_upper_of_deriv2_le {γ γ₁ γ₂ : ℝ → ℝ} {M : ℝ} (hγ : ∀ t, HasDerivAt γ (γ₁ t) t)
    (hγ₁ : ∀ t, HasDerivAt γ₁ (γ₂ t) t) (hle : ∀ t, γ₂ t ≤ M) : γ 1 ≤ γ 0 + γ₁ 0 + M / 2 := by
  have hψ₁ : ∀ s, HasDerivAt (fun r ↦ M * r - γ₁ r) (M - γ₂ s) s := fun s ↦ (((hasDerivAt_id
    s).const_mul M).congr_deriv (mul_one M)).sub (hγ₁ s); have hψ₀ : ∀ t, HasDerivAt (fun s ↦ γ₁ 0
    * s + (M / 2) * s ^ 2 - γ s) (γ₁ 0 + M * t - γ₁ t) t := fun t ↦ ((((hasDerivAt_id t).const_mul
    (γ₁ 0)).congr_deriv (mul_one _)).add (((hasDerivAt_pow 2 t).const_mul (M / 2)).congr_deriv
    (by ring))).sub (hγ t); have h01 := (le_of_hasDerivAt_nonneg zero_le_one hψ₀ fun t ht ↦ (by
    linarith [le_of_hasDerivAt_nonneg ht.1.le hψ₁ fun s _ ↦ sub_nonneg.mpr (hle s)])); linarith
private noncomputable def lpSum (p : ℝ) (z : Euc ι) : ℝ := ∑ i, |z.ofLp i| ^ p
private lemma lpSum_eq {p : ℝ} (hp1 : 1 ≤ p) (z) : lpSum p z = (lpSeminorm ι p hp1 z) ^ p := by
  have hp0 : 0 < p := (by linarith); rw [lpSum, lpSeminorm_apply, ← Real.rpow_mul
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p), one_div_mul_cancel hp0.ne',
    Real.rpow_one]
private lemma halfSq_lp_eq {p : ℝ} (hp1 : 1 ≤ p) (z) : halfSq (lpSeminorm ι p hp1) z = (1 / 2 : ℝ)
    * (lpSum p z) ^ (2 / p) := by
  have hp0 : 0 < p := (by linarith); dsimp [halfSq]; rw [lpSum_eq hp1, ← Real.rpow_natCast _ 2, ←
    Real.rpow_mul (apply_nonneg _ _)]; congr 2; field_simp; norm_num
private lemma lpSum_pos {p : ℝ} (hp1 : 1 ≤ p) {z : Euc ι} (hz : z ≠ 0) : 0 < lpSum p z := (lpSum_eq
    hp1 z).symm ▸ Real.rpow_pos_of_pos (lt_of_le_of_ne (apply_nonneg _ z) fun h ↦ hz
    (eq_zero_of_lpSeminorm_eq_zero hp1 h.symm)) p
private lemma diff_half_lp_sq {p : ℝ} (hp2 : 2 < p) :
    Differentiable ℝ (halfSq (lpSeminorm ι p (by linarith))) := fun z ↦ by
  have hp1 : 1 ≤ p := (by linarith); let N := lpSeminorm ι p hp1; let g := halfSq N
  change DifferentiableAt ℝ g z; by_cases hz : z = 0
  · subst hz; obtain ⟨C, _, hC_le⟩ := N.bound_of_continuous_normedSpace (cont_sn N); have hg0 : g 0
      = 0 := (by simp [g, halfSq]); refine (hasGrad_of_bounds (B := (1 / 2 : ℝ) * C ^ 2)
      (fun y ↦ by rw [hg0, inner_zero_left, add_zero]; dsimp [g, halfSq]; positivity) fun y ↦
      ?_).differentiableAt
    have hsq := mul_pow C ‖y‖ 2 ▸ pow_le_pow_left₀ (apply_nonneg _ _) (hC_le y) 2; rw [hg0,
      inner_zero_left, sub_zero, zero_add, zero_add]; dsimp [g, halfSq]; linarith
  · have hS_fd : HasFDerivAt (lpSum p) (∑ i, (p * z.ofLp i * |z.ofLp i| ^ (p - 2)) •
        (EuclideanSpace.proj i : Euc ι →L[ℝ] ℝ)) z := by
      rw [show lpSum p = ∑ i : ι, fun w : Euc ι ↦ |w.ofLp i| ^ p by ext w; simp [lpSum]]; refine
        HasFDerivAt.sum fun i _ ↦ ?_
      have h := (deriv_abs_rpow hp2 (z.ofLp i)).comp_hasFDerivAt z (EuclideanSpace.proj i : Euc ι
        →L[ℝ] ℝ).hasFDerivAt; exact h
    have hrpow := ((hasDerivAt_id (lpSum p z)).rpow_const (p := 2 / p) (Or.inl (lpSum_pos hp1
      hz).ne')).const_mul (1 / 2 : ℝ); rw [show g = fun w ↦ (1 / 2 : ℝ) * (lpSum p w) ^ (2 / p)
      from funext (halfSq_lp_eq hp1)]; exact (hrpow.comp_hasFDerivAt z hS_fd).differentiableAt
end LpSmoothness
/-- `(p - 1)`-smoothness of `z ↦ (1 / 2) * ‖z‖_p^2` with respect to `lpSeminorm` for `2 ≤ p`. -/
theorem isSmoothWrtNorm_half_lp_sq (ι : Type*) [Fintype ι] {p : ℝ} (hp : 2 ≤ p) : IsSmoothWrtNorm
    (lpSeminorm ι p (by linarith)) (p - 1)
    (fun z ↦ (1 / 2 : ℝ) * (lpSeminorm ι p (by linarith) z) ^ 2) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [lp_two_eq, show (2 : ℝ) - 1 = 1 by norm_num]; exact isSmoothWrtNorm_half_l2_sq ι
  · have hp1 : 1 ≤ p := (by linarith); have hp0 : 0 < p := (by linarith); let N := lpSeminorm ι p
      hp1; let g := halfSq N; change IsSmoothWrtNorm N (p - 1) g; have hd : Differentiable ℝ g :=
      diff_half_lp_sq hp2; refine ⟨convexOn_half_sq N, hd, fun x y ↦ ?_⟩; set d := y - x
    by_cases h0 : ∃ t₀ : ℝ, x + t₀ • d = 0
    · obtain ⟨t₀, ht₀⟩ := h0; set r := (N d) ^ 2; have hr : 0 ≤ r := sq_nonneg _; have hx : x =
        (-t₀) • d := (by rw [show x = (x + t₀ • d) - t₀ • d by abel, ht₀]; module); have hy : y =
        (1 - t₀) • d := (by rw [show y = x + d by dsimp [d]; abel, hx]; module); have hgs : ∀ s :
        ℝ, g (s • d) = (1 / 2 : ℝ) * s ^ 2 * r := (fun s ↦ (by
        dsimp [g, halfSq, r]; rw [map_smul_eq_mul, Real.norm_eq_abs, mul_pow, sq_abs]; ring));
        change g y ≤ g x + ⟪gradient g x, d⟫_ℝ + ((p - 1) / 2) * r; rw [hx, hy, inner_grad_smul (hd
        _) hgs, hgs (-t₀), hgs (1 - t₀)]; nlinarith [show (1 / 2 : ℝ) * (1 - t₀) ^ 2 * r - ((1 / 2
        : ℝ) * (-t₀) ^ 2 * r + (-t₀) * r) = (1 / 2 : ℝ) * r by ring]
    · push Not at h0; let zt (s : ℝ) (i : ι) : ℝ := x.ofLp i + s * d.ofLp i; let σ : ℝ → ℝ := fun s
        ↦ ∑ i, |zt s i| ^ p; let σ₁ : ℝ → ℝ := fun s ↦ ∑ i, p * zt s i * |zt s i| ^ (p - 2) *
        d.ofLp i; let σ₂ : ℝ → ℝ := fun s ↦ ∑ i, p * (p - 1) * |zt s i| ^ (p - 2) * (d.ofLp i) ^ 2;
        have hσ_eq : ∀ s, σ s = lpSum p (x + s • d) := fun s ↦ Finset.sum_congr rfl fun i _ ↦
        (by simp [zt, smul_eq_mul]); let γ : ℝ → ℝ := fun t ↦ g (x + t • d); let γ₁ : ℝ → ℝ := fun
        s ↦ (1 / p) * (σ s) ^ (2 / p - 1) * σ₁ s; let γ₂ : ℝ → ℝ := fun s ↦ (1 / p) * (σ₁ s * (2 /
        p - 1) * (σ s) ^ (2 / p - 1 - 1)) * σ₁ s + (1 / p) * (σ s) ^ (2 / p - 1) * σ₂ s; have hγ_S
        : γ = fun s ↦ (1 / 2 : ℝ) * (σ s) ^ (2 / p) := funext fun s ↦ (halfSq_lp_eq hp1 (x + s •
        d)).trans (by rw [hσ_eq]); have hlin : ∀ t i, HasDerivAt (fun r : ℝ ↦ zt r i) (d.ofLp i) t
        := fun t i ↦ (((hasDerivAt_id t).mul_const (d.ofLp i)).const_add _).congr_deriv (by simp);
        have hdσ : ∀ t, HasDerivAt σ (σ₁ t) t := (fun t ↦ HasDerivAt.fun_sum fun i _ ↦ (by
        have h := (deriv_abs_rpow hp2 (zt t i)).comp t (hlin t i); exact h)); have hσp : ∀ t, 0 < σ
        t := fun t ↦ (hσ_eq t).symm ▸ lpSum_pos hp1 (h0 t); have hdγ : ∀ t, HasDerivAt γ (γ₁ t) t
        := (fun t ↦ (by
        rw [hγ_S]; exact (((hdσ t).rpow_const (p := 2 / p) (Or.inl (hσp t).ne')).const_mul (1 / 2
          : ℝ)).congr_deriv (by dsimp [γ₁]; field_simp)))
      have hdγ₁ : ∀ t, HasDerivAt γ₁ (γ₂ t) t := fun t ↦ by
        have hdσ₁ : HasDerivAt σ₁ (σ₂ t) t := (HasDerivAt.fun_sum fun i _ ↦ (by
          have h := ((deriv_sgn_rpow hp2 (zt t i)).comp t (hlin t i)).mul_const (d.ofLp i);
            exact h.congr_deriv (by ring))); exact (((hdσ t).rpow_const (p := 2 / p - 1) (Or.inl
          (hσp t).ne')).const_mul (1 / p)).mul hdσ₁
      set Md := (p - 1) * (N d) ^ 2
      have hγ₂_le : ∀ t, γ₂ t ≤ Md := fun t ↦ by
        have ht1 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((div_le_one hp0).mpr hp2.le))
          (show 0 ≤ (1 / p) * (σ t) ^ (2 / p - 1 - 1) * (σ₁ t) ^ 2 by positivity); let q := p / (p
          - 2); let u (i : ι) := |zt t i| ^ (p - 2); let v (i : ι) := (d.ofLp i) ^ 2; have hpq :
          Real.HolderConjugate q (p / 2) := Real.holderConjugate_iff.mpr ⟨(one_lt_div
          (by linarith)).mpr (by linarith), by dsimp [q]; field_simp; ring⟩; have hhold :=
          Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := u) (g := v) hpq (fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) _) (fun _ _ ↦ sq_nonneg _); have hfu : ∑ i, u i ^ q = σ t
          := (Finset.sum_congr rfl fun i _ ↦ (by
          dsimp [u, q]; rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; field_simp)); have hf_eq : (∑
          i, u i ^ q) ^ (1 / q) = (σ t) ^ (1 - 2 / p) :=
          (by rw [hfu]; congr 1; dsimp [q]; field_simp); have hgv : ∑ i, v i ^ (p / 2) = lpSum p d
          := Finset.sum_congr rfl fun i _ ↦ (abs_rpow_sq (d.ofLp i) p).symm; have hg_eq : (∑ i, v i
          ^ (p / 2)) ^ (1 / (p / 2)) = (N d) ^ 2 := (by
          rw [hgv, lpSum_eq hp1 d, ← Real.rpow_mul (apply_nonneg N d), show p * (1 / (p / 2)) = 2
            by field_simp, Real.rpow_two]); rw [hf_eq, hg_eq] at hhold; have hσ₂ : (1 / p) * (σ t)
          ^ (2 / p - 1) * σ₂ t = (p - 1) * (σ t) ^ (2 / p - 1) * ∑ i, u i * v i := (by
          dsimp [σ₂, u, v]; rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _
            _ ↦ (by field_simp)); have hrp : (σ t) ^ (2 / p - 1) * (σ t) ^ (1 - 2 / p) = 1 := (by
          rw [← Real.rpow_add (hσp t), show (2 / p - 1) + (1 - 2 / p) = 0 by ring,
            Real.rpow_zero]); have ht2 : (1 / p) * (σ t) ^ (2 / p - 1) * σ₂ t ≤ Md := hσ₂ ▸
          (mul_le_mul_of_nonneg_left hhold (by positivity)).trans_eq
          (by dsimp [Md]; linear_combination (p - 1) * (N d) ^ 2 * hrp); dsimp [γ₂]; linarith [show
          (1 / p) * (σ₁ t * (2 / p - 1) * (σ t) ^ (2 / p - 1 - 1)) * σ₁ t = (2 / p - 1) * ((1 / p)
          * (σ t) ^ (2 / p - 1 - 1) * (σ₁ t) ^ 2) by ring]
      have hγ₁0 := (hdγ 0).unique (hasDerivAt_line_zero hd x d); have hq := quad_upper_of_deriv2_le
        hdγ hdγ₁ hγ₂_le; have hγ0 : γ 0 = g x := (by simp [γ]); have hγ1 : γ 1 = g y :=
        (by simp [γ, d]); linarith [show Md / 2 = ((p - 1) / 2) * (N d) ^ 2 by dsimp [Md]; ring]
/-- First Lyapunov constant `φ₁ = (1 + θ * u^2) / (1 + θ * ℓ^2)`. -/
noncomputable def moreauPhi1 (θ ℓ u : ℝ) : ℝ := (1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2)
/-- Definitional unfolding equality for `moreauPhi1`. -/
theorem moreauPhi1_def (θ ℓ u : ℝ) : moreauPhi1 θ ℓ u = (1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2) := rfl
/-- Second Lyapunov constant `φ₂ = 1 - β * √φ₁`. -/
noncomputable def moreauPhi2 (β θ ℓ u : ℝ) : ℝ := 1 - β * Real.sqrt (moreauPhi1 θ ℓ u)
/-- Definitional unfolding equality for `moreauPhi2`. -/
theorem moreauPhi2_def (β θ ℓ u : ℝ) : moreauPhi2 β θ ℓ u = 1 - β * Real.sqrt (moreauPhi1 θ ℓ u) :=
    rfl
/-- Third Lyapunov constant `φ₃ = 114 * L * (1 + θ * u^2) / (θ * ℓ^2)`. -/
noncomputable def moreauPhi3 (L θ ℓ u : ℝ) : ℝ := 114 * L * (1 + θ * u ^ 2) / (θ * ℓ ^ 2)
/-- Definitional unfolding equality for `moreauPhi3`. -/
theorem moreauPhi3_def (L θ ℓ u : ℝ) : moreauPhi3 L θ ℓ u = 114 * L * (1 + θ * u ^ 2) / (θ * ℓ ^ 2)
    := rfl
/-- Compatibility identity `√(1 + θ * u^2) / √(1 + θ * ℓ^2) = √(moreauPhi1 θ ℓ u)`. -/
theorem sqrt_div_sqrt_eq_sqrt_moreauPhi1 {θ ℓ u : ℝ} (hθ : 0 ≤ θ) :
    Real.sqrt (1 + θ * u ^ 2) / Real.sqrt (1 + θ * ℓ ^ 2) =
      Real.sqrt (moreauPhi1 θ ℓ u) := by rw [moreauPhi1_def, Real.sqrt_div (by positivity)]
/-- Membership `φ₂ ∈ (0, 1)` when `β ∈ (0, 1)`, `0 < θ`, `0 < u`, and `β^2 < 1 / φ₁`. -/
theorem moreauPhi2_mem_Ioo {β θ ℓ u : ℝ} (hβ : β ∈ Set.Ioo 0 1) (hθ : 0 < θ) (hu : 0 < u) (hβ_lt :
    β ^ 2 < (1 + θ * ℓ ^ 2) / (1 + θ * u ^ 2)) : moreauPhi2 β θ ℓ u ∈ Set.Ioo 0 1 := by
  have hden : 0 < 1 + θ * ℓ ^ 2 := (by positivity); have hnum : 0 < 1 + θ * u ^ 2 :=
    (by positivity); have hφ1 : 0 < moreauPhi1 θ ℓ u := div_pos hnum hden; have hprod : β ^ 2 *
    moreauPhi1 θ ℓ u < 1 :=
    (by rw [moreauPhi1_def, mul_div_assoc', div_lt_one hden]; exact (lt_div_iff₀ hnum).mp hβ_lt);
    have hsq : (β * Real.sqrt (moreauPhi1 θ ℓ u)) ^ 2 < 1 ^ 2 :=
    (by rw [mul_pow, Real.sq_sqrt hφ1.le, one_pow]; exact hprod); rw [moreauPhi2_def]; exact ⟨by
    nlinarith, by linarith [mul_pos hβ.1 (Real.sqrt_pos.mpr hφ1)]⟩
/-- Exact evaluation `φ₁ = 1`, `φ₂ = 1 - β`, `φ₃ = 228` at `(L, θ, ℓ_cs, u_cs) = (1, 1, 1, 1)`. -/
theorem l2_moreauPhi_eq (β : ℝ) : moreauPhi1 1 1 1 = 1 ∧ moreauPhi2 β 1 1 1 = 1 - β ∧ moreauPhi3 1
    1 1 1 = 228 := ⟨by norm_num [moreauPhi1], by simp [moreauPhi2, moreauPhi1],
    by norm_num [moreauPhi3]⟩
/-- Explicit Lyapunov smoothing parameters for `ℓ_2`-contractions (`normC = l2Seminorm ι`). -/
theorem exists_l2_moreau_constants (ι : Type*) [Fintype ι] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) : ∃
    (normS : Seminorm ℝ (EuclideanSpace ℝ ι)) (L θ ℓ_cs u_cs : ℝ), (∀ z, normS z = 0 → z = 0) ∧ 0 <
    L ∧ 0 < θ ∧ 0 < ℓ_cs ∧ 0 < u_cs ∧ IsSmoothWrtNorm normS L (fun z ↦ (1 / 2 : ℝ) * (normS z) ^ 2)
    ∧ (∀ z, ℓ_cs * normS z ≤ l2Seminorm ι z) ∧ (∀ z, l2Seminorm ι z ≤ u_cs * normS z) ∧ moreauPhi2
    β θ ℓ_cs u_cs ∈ Set.Ioo 0 1 ∧ moreauPhi1 θ ℓ_cs u_cs = 1 ∧ moreauPhi2 β θ ℓ_cs u_cs = 1 - β ∧
    moreauPhi3 L θ ℓ_cs u_cs = 228 := by
  refine ⟨l2Seminorm ι, 1, 1, 1, 1, fun _ ↦ eq_zero_of_l2Seminorm_eq_zero, zero_lt_one,
    zero_lt_one, zero_lt_one, zero_lt_one, isSmoothWrtNorm_half_l2_sq ι, fun z ↦ by simp, fun z ↦
    by simp, ?_, l2_moreauPhi_eq β⟩
  rw [(l2_moreauPhi_eq β).2.1]; exact ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
/-- Explicit Lyapunov smoothing parameters for `ℓ_∞`-contractions (`2 ≤ Fintype.card ι`). -/
theorem exists_linfty_moreau_constants (ι : Type*) [Fintype ι] (hd : 2 ≤ Fintype.card ι) {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) : ∃ (normS : Seminorm ℝ (EuclideanSpace ℝ ι)) (L θ ℓ_cs u_cs : ℝ), (∀ z,
    normS z = 0 → z = 0) ∧ 0 < L ∧ 0 < θ ∧ 0 < ℓ_cs ∧ 0 < u_cs ∧ IsSmoothWrtNorm normS L (fun z ↦
    (1 / 2 : ℝ) * (normS z) ^ 2) ∧ (∀ z, ℓ_cs * normS z ≤ linftySeminorm ι z) ∧ (∀ z,
    linftySeminorm ι z ≤ u_cs * normS z) ∧ moreauPhi2 β θ ℓ_cs u_cs ∈ Set.Ioo 0 1 ∧ moreauPhi1 θ
    ℓ_cs u_cs ≤ 3 ∧ (1 - β) / 2 < moreauPhi2 β θ ℓ_cs u_cs ∧ (1 - β) / 2 ≤ moreauPhi2 β θ ℓ_cs u_cs
    ∧ (1 + 1 / 10) * (1 - β) ≤ 2 * moreauPhi2 β θ ℓ_cs u_cs ∧ moreauPhi3 L θ ℓ_cs u_cs ≤ 228 *
    Real.exp 1 * Real.log (Fintype.card ι) / (1 - β) ∧ moreauPhi3 L θ ℓ_cs u_cs ≤ 456 * Real.exp 1
    * Real.log (Fintype.card ι) / (1 - β) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega); let dR : ℝ := Fintype.card ι; have
    hd2_real : 2 ≤ dR := Nat.ofNat_le_cast.mpr hd; have hd0 : 0 < dR := (by linarith); have hlog2 :
    (1 / 2 : ℝ) < Real.log dR := lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log
    zero_lt_two hd2_real); set p := max 2 (2 * Real.log dR); have hp2 : 2 ≤ p := le_max_left _ _;
    have hp1 : 1 ≤ p := (by linarith); set ℓ_cs := dR ^ (-(1 / p)); set B := 228 * Real.exp 1 *
    Real.log dR; have hB : 0 ≤ B := (by positivity); have hℓ_exp : ℓ_cs ^ 2 = Real.exp (Real.log dR
    * (-(1 / p) * 2)) := (by
    dsimp [ℓ_cs]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le, Real.rpow_def_of_pos hd0];
      push_cast; rfl); have hℓ_ge : (Real.exp 1)⁻¹ ≤ ℓ_cs ^ 2 := (by
    rw [hℓ_exp, ← Real.exp_neg]; refine Real.exp_le_exp.mpr ?_; have hdiv :=
      one_div_le_one_div_of_le (by linarith) (le_max_right 2 (2 * Real.log dR)); have hm :=
      mul_le_mul_of_nonneg_left hdiv (by linarith : 0 ≤ 2 * Real.log dR); rw [mul_one_div_cancel
      (by linarith)] at hm; linarith); have hℓ_sq : 1 / 3 < ℓ_cs ^ 2 := lt_of_lt_of_le
    (((div_lt_div_iff₀ (by norm_num) (Real.exp_pos 1)).mpr (by linarith [Real.exp_one_lt_three])
    ).trans_eq (one_div _)) hℓ_ge; have hp_le : p - 1 ≤ 2 * Real.log dR := (by
    linarith [max_le (by linarith : 2 ≤ 2 * Real.log dR + 1) (le_add_of_nonneg_right
      zero_le_one)]); have hLℓ : 114 * (p - 1) / ℓ_cs ^ 2 ≤ B := (div_le_div₀ (show 0 ≤ 228 *
    Real.log dR by linarith) (by linarith) (inv_pos.mpr (Real.exp_pos 1)) hℓ_ge).trans_eq
    (by rw [div_inv_eq_mul]; dsimp [B]; ring); rcases hβ with ⟨hβ0, hβ1⟩; have hsub : 0 < 1 - β :=
    sub_pos.mpr hβ1; set θ := ((1 + β) / (2 * β)) ^ 2 - 1; have hθ_eq : θ = (1 - β) * (1 + 3 * β) /
    (4 * β ^ 2) := (by dsimp [θ]; field_simp; ring); have hθ_pos : 0 < θ :=
    (by rw [hθ_eq]; positivity); have h1θ : 1 + θ = (1 + β) ^ 2 / (4 * β ^ 2) :=
    (by dsimp [θ]; field_simp; ring); have hratio : (1 + θ) / θ ≤ 1 / (1 - β) := (by
    rw [h1θ, hθ_eq, show ((1 + β) ^ 2 / (4 * β ^ 2)) / ((1 - β) * (1 + 3 * β) / (4 * β ^ 2)) = (1
      + β) ^ 2 / ((1 - β) * (1 + 3 * β)) by field_simp, div_le_div_iff₀ (by positivity) hsub];
      nlinarith [mul_pos hβ0 hsub]); have hd3p : 0 < 1 + θ / 3 := (by positivity); set φ1 :=
    moreauPhi1 θ ℓ_cs 1; set D := 1 + 2 * β + 9 * β ^ 2; let Q := (9 + 11 * β) / 20; have hφ1_lt :
    φ1 < (1 + θ) / (1 + θ / 3) := (by
    dsimp [φ1]; rw [moreauPhi1_def, one_pow, mul_one]; exact div_lt_div_of_pos_left
      (by positivity) hd3p (by nlinarith)); have hφ1_le3 : φ1 ≤ 3 := (hφ1_lt.trans ((div_lt_iff₀
    hd3p).mpr (by linarith))).le; have hfr : (1 + θ) / (1 + θ / 3) = 3 * (1 + β) ^ 2 / D :=
    (by dsimp [D]; rw [h1θ, hθ_eq]; field_simp; ring); have hpoly : 3 * β ^ 2 * (1 + β) ^ 2 / D < Q
    ^ 2 := (by
    rw [div_lt_iff₀ (by dsimp [D]; positivity), ← sub_pos, show Q ^ 2 * D - 3 * β ^ 2 * (1 + β) ^
      2 = (1 - β) * (81 + 441 * β + 487 * β ^ 2 + 111 * β ^ 3) / 400 by dsimp [Q, D]; ring];
      positivity); have hφ1_pos : 0 < φ1 := (by dsimp [φ1]; rw [moreauPhi1_def]; positivity); have
    hsq_lt : (β * Real.sqrt φ1) ^ 2 < Q ^ 2 := (by
    rw [mul_pow, Real.sq_sqrt hφ1_pos.le]; exact (mul_lt_mul_of_pos_left (hφ1_lt.trans_eq hfr)
      (sq_pos_of_pos hβ0)).trans
      ((by ring : β ^ 2 * (3 * (1 + β) ^ 2 / D) = 3 * β ^ 2 * (1 + β) ^ 2 / D) ▸ hpoly)); have
    hβ_sqrt := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt; have hgap : (1 + 1 / 10) * (1 - β)
    ≤ 2 * moreauPhi2 β θ ℓ_cs 1 := (by rw [moreauPhi2_def]; dsimp [Q, φ1] at hβ_sqrt; linarith)
  have hφ3 : moreauPhi3 (p - 1) θ ℓ_cs 1 ≤ B / (1 - β) :=
    ((by rw [moreauPhi3_def, div_mul_div_comm]; ring :
      moreauPhi3 (p - 1) θ ℓ_cs 1 = (114 * (p - 1) / ℓ_cs ^ 2) * ((1 + θ) / θ)) ▸
      mul_le_mul hLℓ hratio (by positivity) hB).trans_eq (mul_one_div B _)
  exact ⟨lpSeminorm ι p hp1, p - 1, θ, ℓ_cs, 1, fun _ ↦ eq_zero_of_lpSeminorm_eq_zero hp1,
    by linarith, hθ_pos, by positivity, zero_lt_one, isSmoothWrtNorm_half_lp_sq ι hp2,
    rpow_neg_inv_card_mul_lpSeminorm_le_linftySeminorm hp1, fun z ↦
    by simpa using linftySeminorm_le_lpSeminorm hp1 z, ⟨by linarith,
    by rw [moreauPhi2_def]; nlinarith [Real.sqrt_pos.mpr hφ1_pos]⟩, hφ1_le3, by linarith,
    by linarith, hgap, hφ3, hφ3.trans (div_le_div_of_nonneg_right (by dsimp [B]; linarith)
    hsub.le)⟩
end Papers.arxiv_2102_01567
