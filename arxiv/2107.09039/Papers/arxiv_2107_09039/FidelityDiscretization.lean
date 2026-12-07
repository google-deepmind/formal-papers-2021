module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Mera, Tomoki Ozawa, "Engineering
   geometrically flat Chern bands with Fubini-Study K\"ahler structure", arXiv:2107.09039 (v2),
   https://arxiv.org/abs/2107.09039, DOI: https://doi.org/10.1103/PhysRevB.104.115160. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09039.BergmanPrescription
public import Papers.arxiv_2107_09039.KahlerBands
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Fidelity Discretization and Second-Order Link Expansions

Formalization of the Bloch inner-product geometry and Appendix B fidelity discretization formulas
of Mera and Ozawa (*Engineering geometrically flat Chern bands with Fubini–Study Kähler structure*,
`arXiv:2107.09039v2`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Bloch inner product & rank-one projector**: `blochInner`, `rankOneProj`, derivative
   identities from unit normalization `⟨Ψ(k) | Ψ(k)⟩ = 1`, and rank-one `quantumMetric` /
   `berryCurvature` formulas.
2. **Second-order Taylor and fidelity expansions**: `taylor2Poly`, `contDiff_taylor2_coords`,
   `normSq_blochInner_shift_taylor2`, `neg_log_one_sub_compose`, and `fidelity_sq_asymptotics`
   (`|⟨Ψ(k) | Ψ(k + ε v)⟩|² = 1 - g_{ij}(k) v_i v_j ε² + o(ε²)`).
-/

public section
noncomputable section

open Asymptotics ComplexConjugate Filter Finset Matrix
open scoped ContDiff Matrix.Norms.Elementwise Topology UpperHalfPlane

namespace Papers.arxiv_2107_09039

/-! ### 1. Bloch Inner Product and Rank-One Projector Identities -/

/-- Complex bra-ket inner product `⟨u | v⟩ = ∑_j \overline{u_j} v_j` on `ℂ^n`. -/
def blochInner {n : ℕ} (u v : Fin n → ℂ) : ℂ := ∑ j : Fin n, star (u j) * v j

theorem blochInner_def {n : ℕ} :
    blochInner (n := n) = fun u v ↦ ∑ j : Fin n, star (u j) * v j := by
  unfold blochInner; rfl

@[simp] theorem blochInner_apply {n : ℕ} (u v : Fin n → ℂ) :
    blochInner u v = ∑ j : Fin n, star (u j) * v j := by
  unfold blochInner; rfl

/-- Rank-one Hermitian projector `P_Ψ(k) = |Ψ(k)⟩⟨Ψ(k)| / ⟨Ψ(k)|Ψ(k)⟩` associated with `Ψ`. -/
def rankOneProj {n : ℕ} (Ψ : (Fin 2 → ℝ) → Fin n → ℂ) (k : Fin 2 → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  TauCeti.rankOneHermitianProjector (Ψ k)

theorem rankOneProj_def {n : ℕ} :
    rankOneProj (n := n) = fun Ψ k ↦ TauCeti.rankOneHermitianProjector (Ψ k) := by
  unfold rankOneProj; rfl

@[simp] theorem rankOneProj_apply {n : ℕ} (Ψ : (Fin 2 → ℝ) → Fin n → ℂ) (k : Fin 2 → ℝ) :
    rankOneProj Ψ k = TauCeti.rankOneHermitianProjector (Ψ k) := by
  unfold rankOneProj; rfl

private lemma blochInner_eq_fsHinner {n : ℕ} (u v : Fin n → ℂ) :
    blochInner u v = TauCeti.fsHinner v u := by
  rw [blochInner_apply, TauCeti.fsHinner_def]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Conjugate symmetry `star ⟨u | v⟩ = ⟨v | u⟩`. -/
theorem star_blochInner {n : ℕ} (u v : Fin n → ℂ) :
    star (blochInner u v) = blochInner v u := by
  simp only [blochInner_apply, star_sum, star_mul', star_star, mul_comm]

/-- Left additivity of `blochInner`. -/
theorem blochInner_add_left {n : ℕ} (u₁ u₂ v : Fin n → ℂ) :
    blochInner (u₁ + u₂) v = blochInner u₁ v + blochInner u₂ v := by
  simp [blochInner_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `blochInner`. -/
theorem blochInner_add_right {n : ℕ} (u v₁ v₂ : Fin n → ℂ) :
    blochInner u (v₁ + v₂) = blochInner u v₁ + blochInner u v₂ := by
  simp [blochInner_apply, mul_add, Finset.sum_add_distrib]

/-- Real scalar homogeneity in the left argument of `blochInner`. -/
theorem blochInner_smul_left {n : ℕ} (r : ℝ) (u v : Fin n → ℂ) :
    blochInner (r • u) v = (r : ℂ) * blochInner u v := by
  simp [blochInner_apply, Complex.real_smul, Finset.mul_sum, mul_assoc]

/-- Real scalar homogeneity in the right argument of `blochInner`. -/
theorem blochInner_smul_right {n : ℕ} (r : ℝ) (u v : Fin n → ℂ) :
    blochInner u (r • v) = (r : ℂ) * blochInner u v := by
  simp [blochInner_apply, Complex.real_smul, Finset.mul_sum, mul_left_comm]

/-- Left subtraction of `blochInner`. -/
theorem blochInner_sub_left {n : ℕ} (u₁ u₂ v : Fin n → ℂ) :
    blochInner (u₁ - u₂) v = blochInner u₁ v - blochInner u₂ v := by
  rw [sub_eq_add_neg, blochInner_add_left,
    show -u₂ = (-1 : ℝ) • u₂ by simp, blochInner_smul_left]
  simp [sub_eq_add_neg]

/-- Right subtraction of `blochInner`. -/
theorem blochInner_sub_right {n : ℕ} (u v₁ v₂ : Fin n → ℂ) :
    blochInner u (v₁ - v₂) = blochInner u v₁ - blochInner u v₂ := by
  rw [sub_eq_add_neg, blochInner_add_right,
    show -v₂ = (-1 : ℝ) • v₂ by simp, blochInner_smul_right]
  simp [sub_eq_add_neg]

private lemma norm_blochInner_le {n : ℕ} (u v : Fin n → ℂ) :
    ‖blochInner u v‖ ≤ (n : ℝ) * ‖u‖ * ‖v‖ := by
  rw [blochInner_apply]
  calc ‖∑ j : Fin n, star (u j) * v j‖
      ≤ ∑ j : Fin n, ‖star (u j) * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul, norm_star]
        exact mul_le_mul (norm_le_pi_norm u j) (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)
    _ = (n : ℝ) * ‖u‖ * ‖v‖ := by simp [mul_assoc]

/-- Left little-o bound for `blochInner` against a bounded right sequence. -/
theorem blochInner_isLittleO_left {n : ℕ} {α : Type*} {l : Filter α}
    {u v : α → Fin n → ℂ} {s : α → ℝ} {M : ℝ}
    (hu : u =o[l] s) (hv : ∀ᶠ x in l, ‖v x‖ ≤ M) :
    (fun x ↦ blochInner (u x) (v x)) =o[l] s := by
  rw [Asymptotics.isLittleO_iff] at hu ⊢; intro c hc
  set B := (n : ℝ) * max M 0 + 1
  have hB : 0 < B := by positivity
  filter_upwards [hu (show 0 < c / B by positivity), hv] with x hx hvx
  have hvB : (n : ℝ) * ‖v x‖ ≤ B := by
    dsimp only [B]; nlinarith [le_max_left M 0, Nat.cast_nonneg (α := ℝ) n, norm_nonneg (v x)]
  calc ‖blochInner (u x) (v x)‖
      ≤ ‖u x‖ * ((n : ℝ) * ‖v x‖) := by nlinarith [norm_blochInner_le (u x) (v x)]
    _ ≤ (c / B * ‖s x‖) * B := mul_le_mul hx hvB (by positivity) (by positivity)
    _ = c * ‖s x‖ := by field_simp [hB.ne']

/-- Right little-o bound for `blochInner` against a bounded left sequence. -/
theorem blochInner_isLittleO_right {n : ℕ} {α : Type*} {l : Filter α}
    {u v : α → Fin n → ℂ} {s : α → ℝ} {M : ℝ}
    (hv : v =o[l] s) (hu : ∀ᶠ x in l, ‖u x‖ ≤ M) :
    (fun x ↦ blochInner (u x) (v x)) =o[l] s := by
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [Asymptotics.isLittleO_iff.mp (blochInner_isLittleO_left hv hu) hc] with x hx
  rwa [← star_blochInner, norm_star] at hx

/-- Basic regularity and projector-locus properties for a `C^2` unit-normalized state `Ψ`. -/
theorem rankOneProj_unit_props {n : ℕ} {Ψ : (Fin 2 → ℝ) → Fin n → ℂ}
    (hΨ : ContDiff ℝ 2 Ψ) (hnorm : ∀ x, blochInner (Ψ x) (Ψ x) = 1) (k : Fin 2 → ℝ) :
    DifferentiableAt ℝ Ψ k ∧ Ψ k ≠ 0 ∧
      (∀ x, rankOneProj Ψ x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ) ∧
      DifferentiableAt ℝ (rankOneProj Ψ) k := by
  have hdiff : DifferentiableAt ℝ Ψ k :=
    (hΨ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero k
  have hne : Ψ k ≠ 0 := by intro h0; have hn := hnorm k; simp [h0] at hn
  have hP : ∀ x, rankOneProj Ψ x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ := fun x ↦ by
    refine TauCeti.rankOneHermitianProjector_mem_hermitianProjectorLocus ?_
    rw [dotProduct, show (∑ i, star (Ψ x) i * Ψ x i) = blochInner (Ψ x) (Ψ x) from rfl, hnorm x]
    exact one_ne_zero
  have hP_diff : DifferentiableAt ℝ (rankOneProj Ψ) k := by
    refine differentiableAt_pi.2 fun a ↦ differentiableAt_pi.2 fun b ↦ ?_
    have heq : (fun x ↦ rankOneProj Ψ x a b) = fun x ↦ Ψ x a * star (Ψ x b) := funext fun x ↦ by
      rw [rankOneProj_apply, TauCeti.rankOneHermitianProjector_apply, dotProduct,
        show (∑ i, star (Ψ x) i * Ψ x i) = blochInner (Ψ x) (Ψ x) from rfl, hnorm x, div_one]
    rw [heq]
    exact ((differentiableAt_pi.mp hdiff) a).mul
      (Complex.conjCLE.differentiableAt.comp k ((differentiableAt_pi.mp hdiff) b))
  exact ⟨hdiff, hne, hP, hP_diff⟩

/-! ### 2. Second-Order Taylor Polynomial and Bloch Derivative Identities -/

private lemma contDiff_taylor2_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 2 → ℝ) → E} (hf : ContDiff ℝ 2 f) (k : Fin 2 → ℝ) :
    (fun h : Fin 2 → ℝ ↦
      f (k + h) - (f k + fderiv ℝ f k h + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) k h h))
      =o[nhds (0 : Fin 2 → ℝ)] fun h : Fin 2 → ℝ ↦ ‖h‖ ^ 2 := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hfd1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdiff_f (x : Fin 2 → ℝ) : HasFDerivAt f (fderiv ℝ f x) x :=
    (hf1.differentiable one_ne_zero x).hasFDerivAt
  have hdiff_fd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) k) k :=
    (hfd1.differentiable one_ne_zero k).hasFDerivAt
  rw [Asymptotics.isLittleO_iff]; intro c hc
  have hfd_o := Asymptotics.isLittleO_iff.mp hdiff_fd.isLittleO hc
  rw [Metric.eventually_nhds_iff] at hfd_o
  obtain ⟨r, hr_pos, hr⟩ := hfd_o
  refine Metric.eventually_nhds_iff.mpr ⟨r, hr_pos, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  set g : ℝ → E := fun t ↦
    f (k + t • h) - (f k + t • fderiv ℝ f k h + ((1 / 2 : ℝ) * t ^ 2) • fderiv ℝ (fderiv ℝ f) k h h)
  set g' : ℝ → E := fun t ↦
    (fderiv ℝ f (k + t • h) - fderiv ℝ f k - fderiv ℝ (fderiv ℝ f) k (t • h)) h
  have hg_deriv (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt g (g' t) (Set.Icc 0 1) t := by
    have hline : HasDerivAt (fun s : ℝ ↦ k + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add k
    have h1 : HasDerivAt (fun s : ℝ ↦ f (k + s • h)) (fderiv ℝ f (k + t • h) h) t := by
      simpa [Function.comp_def] using (hdiff_f (k + t • h)).comp_hasDerivAt t hline
    have hp : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
      convert ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)) using 1
      ring
    have hlin : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ f k h) (fderiv ℝ f k h) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ f k h)
    have hquad :
        HasDerivAt (fun s : ℝ ↦ ((1 / 2 : ℝ) * s ^ 2) • fderiv ℝ (fderiv ℝ f) k h h)
          (t • fderiv ℝ (fderiv ℝ f) k h h) t := by
      simpa using hp.smul_const (fderiv ℝ (fderiv ℝ f) k h h)
    convert (h1.sub (((hasDerivAt_const t (f k)).add hlin).add hquad)).hasDerivWithinAt using 1
    dsimp only [g']
    simp only [sub_apply, map_smul, smul_apply]
    module
  have hg_bound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖g' t‖ ≤ c * ‖h‖ ^ 2 := by
    have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hth_norm : ‖t • h‖ ≤ ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg h) ht_abs
    have hstep := hr (by rw [dist_eq_norm, add_sub_cancel_left]; exact lt_of_le_of_lt hth_norm hh)
    rw [add_sub_cancel_left] at hstep
    calc ‖g' t‖
        ≤ ‖fderiv ℝ f (k + t • h) - fderiv ℝ f k - fderiv ℝ (fderiv ℝ f) k (t • h)‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ h
      _ ≤ (c * ‖t • h‖) * ‖h‖ := mul_le_mul_of_nonneg_right hstep (norm_nonneg h)
      _ ≤ (c * ‖h‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hth_norm hc.le) (norm_nonneg h)
      _ = c * ‖h‖ ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
    (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 :
      g 1 = f (k + h) - (f k + fderiv ℝ f k h + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) k h h) := by
    simp [g]
  rw [hg0, sub_zero, hg1, sub_zero, norm_one, mul_one] at hmvt
  rwa [Real.norm_of_nonneg (sq_nonneg _)]

/-- Second-order coordinate Taylor polynomial of `f : (Fin 2 → ℝ) → E` at `k` evaluated at `h`. -/
def taylor2Poly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 2 → ℝ) → E) (k h : Fin 2 → ℝ) : E :=
  f k + h 0 • vecDeriv f 0 k + h 1 • vecDeriv f 1 k +
    ((1 / 2 : ℝ) * h 0 ^ 2) • vecDeriv (vecDeriv f 0) 0 k +
    (h 0 * h 1) • vecDeriv (vecDeriv f 1) 0 k +
    ((1 / 2 : ℝ) * h 1 ^ 2) • vecDeriv (vecDeriv f 1) 1 k

theorem taylor2Poly_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    taylor2Poly (E := E) = fun f k h ↦
      f k + h 0 • vecDeriv f 0 k + h 1 • vecDeriv f 1 k +
        ((1 / 2 : ℝ) * h 0 ^ 2) • vecDeriv (vecDeriv f 0) 0 k +
        (h 0 * h 1) • vecDeriv (vecDeriv f 1) 0 k +
        ((1 / 2 : ℝ) * h 1 ^ 2) • vecDeriv (vecDeriv f 1) 1 k := by
  unfold taylor2Poly; rfl

@[simp] theorem taylor2Poly_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 2 → ℝ) → E) (k h : Fin 2 → ℝ) :
    taylor2Poly f k h =
      f k + h 0 • vecDeriv f 0 k + h 1 • vecDeriv f 1 k +
        ((1 / 2 : ℝ) * h 0 ^ 2) • vecDeriv (vecDeriv f 0) 0 k +
        (h 0 * h 1) • vecDeriv (vecDeriv f 1) 0 k +
        ((1 / 2 : ℝ) * h 1 ^ 2) • vecDeriv (vecDeriv f 1) 1 k := by
  unfold taylor2Poly; rfl

/-- Second-order coordinate Taylor expansion for `C^2` maps `(Fin 2 → ℝ) → E`. -/
theorem contDiff_taylor2_coords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 2 → ℝ) → E} (hf : ContDiff ℝ 2 f) (k : Fin 2 → ℝ) :
    (fun h : Fin 2 → ℝ ↦ f (k + h) - taylor2Poly f k h)
      =o[nhds (0 : Fin 2 → ℝ)] fun h : Fin 2 → ℝ ↦ h 0 ^ 2 + h 1 ^ 2 := by
  have hsymm : fderiv ℝ (fderiv ℝ f) k (Pi.single 0 1) (Pi.single 1 1) =
      fderiv ℝ (fderiv ℝ f) k (Pi.single 1 1) (Pi.single 0 1) :=
    (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  have hsecond (i j : Fin 2) :
      fderiv ℝ (fderiv ℝ f) k (Pi.single i 1) (Pi.single j 1) = vecDeriv (vecDeriv f j) i k := by
    have heq : vecDeriv f j = fun x ↦ fderiv ℝ f x (Pi.single j 1) :=
      funext fun x ↦ vecDeriv_apply f j x
    rw [vecDeriv_apply, heq]
    have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ f) k :=
      (hf.fderiv_right (by norm_num)).differentiable one_ne_zero k
    rw [fderiv_clm_apply hdiff_fd (differentiableAt_const (Pi.single j 1))]; simp
  have hexpand (h : Fin 2 → ℝ) :
      f k + fderiv ℝ f k h + (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) k h h = taylor2Poly f k h := by
    have hh : h = h 0 • Pi.single 0 1 + h 1 • Pi.single 1 1 := by ext i; fin_cases i <;> simp
    conv_lhs => rw [hh]
    dsimp only [taylor2Poly]
    simp only [map_add, map_smul, add_apply, smul_apply]
    rw [← hsymm]
    simp only [hsecond]
    simp only [← vecDeriv_apply, smul_add, smul_smul]
    have hs0 : (1 / 2 : ℝ) * (h 0 * h 0) = (1 / 2 : ℝ) * h 0 ^ 2 := by ring
    have hs1 : (1 / 2 : ℝ) * (h 1 * h 1) = (1 / 2 : ℝ) * h 1 ^ 2 := by ring
    have hs01 : (1 / 2 : ℝ) * (h 1 * h 0) = (1 / 2 : ℝ) * (h 0 * h 1) := by ring
    rw [hs0, hs1, hs01]
    module
  have hdom : (fun h : Fin 2 → ℝ ↦ ‖h‖ ^ 2) =O[nhds (0 : Fin 2 → ℝ)]
      fun h : Fin 2 → ℝ ↦ h 0 ^ 2 + h 1 ^ 2 := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h ↦ ?_)
    have hsq : ‖h‖ ≤ Real.sqrt (h 0 ^ 2 + h 1 ^ 2) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i; fin_cases i
      · exact Real.le_sqrt_of_sq_le (by
          rw [Real.norm_eq_abs, sq_abs]
          change h 0 ^ 2 ≤ h 0 ^ 2 + h 1 ^ 2
          nlinarith [sq_nonneg (h 1)])
      · exact Real.le_sqrt_of_sq_le (by
          rw [Real.norm_eq_abs, sq_abs]
          change h 1 ^ 2 ≤ h 0 ^ 2 + h 1 ^ 2
          nlinarith [sq_nonneg (h 0)])
    have hn : ‖h‖ ^ 2 ≤ h 0 ^ 2 + h 1 ^ 2 := by
      calc ‖h‖ ^ 2 ≤ (Real.sqrt (h 0 ^ 2 + h 1 ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsq 2
        _ = h 0 ^ 2 + h 1 ^ 2 := Real.sq_sqrt (by positivity)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity), one_mul]; exact hn
  refine ((contDiff_taylor2_norm hf k).trans_isBigO hdom).congr'
    (Filter.Eventually.of_forall fun h ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only; rw [← hexpand]

private lemma fderiv_blochInner {n : ℕ} {u v : (Fin 2 → ℝ) → Fin n → ℂ} {k w : Fin 2 → ℝ}
    (hu : DifferentiableAt ℝ u k) (hv : DifferentiableAt ℝ v k) :
    fderiv ℝ (fun x ↦ blochInner (u x) (v x)) k w =
      blochInner (fderiv ℝ u k w) (v k) + blochInner (u k) (fderiv ℝ v k w) := by
  have hterm (j : Fin n) :
      HasFDerivAt (fun x ↦ star (u x j) * v x j)
        (v k j • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (fun x ↦ u x j) k)) +
          star (u k j) • fderiv ℝ (fun x ↦ v x j) k) k :=
    ((Complex.conjCLE.hasFDerivAt.comp k
      ((differentiableAt_pi.mp hu) j).hasFDerivAt).mul
      ((differentiableAt_pi.mp hv) j).hasFDerivAt).congr_fderiv
      (by ext w'; simp [add_comm])
  have hval :=
    DFunLike.congr_fun (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j).fderiv w
  have heval (f : (Fin 2 → ℝ) → Fin n → ℂ) (hf : DifferentiableAt ℝ f k) (j : Fin n) :
      fderiv ℝ (fun x ↦ f x j) k w = fderiv ℝ f k w j := by
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] using
      DFunLike.congr_fun (fderiv_apply hf j) w
  simpa [blochInner_apply, heval u hu, heval v hv, Finset.sum_add_distrib, smul_eq_mul,
    mul_comm] using hval

/-- First- and second-order inner-product derivative identities for a `C^2` unit-normalized
state. -/
theorem normalized_bloch_deriv_identities {n : ℕ} {Ψ : (Fin 2 → ℝ) → Fin n → ℂ}
    (hΨ : ContDiff ℝ 2 Ψ) (hnorm : ∀ x, blochInner (Ψ x) (Ψ x) = 1) (k : Fin 2 → ℝ) :
    let ψ := Ψ k
    let ψ₁ := vecDeriv Ψ 0 k
    let ψ₂ := vecDeriv Ψ 1 k
    let ψ₁₁ := vecDeriv (vecDeriv Ψ 0) 0 k
    let ψ₁₂ := vecDeriv (vecDeriv Ψ 1) 0 k
    let ψ₂₂ := vecDeriv (vecDeriv Ψ 1) 1 k
    blochInner ψ ψ₁ + blochInner ψ₁ ψ = 0 ∧
    blochInner ψ ψ₂ + blochInner ψ₂ ψ = 0 ∧
    blochInner ψ ψ₁₁ + 2 * blochInner ψ₁ ψ₁ + blochInner ψ₁₁ ψ = 0 ∧
    blochInner ψ ψ₂₂ + 2 * blochInner ψ₂ ψ₂ + blochInner ψ₂₂ ψ = 0 ∧
    blochInner ψ ψ₁₂ + blochInner ψ₁ ψ₂ + blochInner ψ₂ ψ₁ + blochInner ψ₁₂ ψ = 0 := by
  intro ψ ψ₁ ψ₂ ψ₁₁ ψ₁₂ ψ₂₂
  have hdiff_Ψ (x : Fin 2 → ℝ) : DifferentiableAt ℝ Ψ x :=
    (hΨ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero x
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ Ψ) k :=
    (hΨ.fderiv_right (by norm_num)).differentiable one_ne_zero k
  have hfirst (x w : Fin 2 → ℝ) :
      blochInner (fderiv ℝ Ψ x w) (Ψ x) + blochInner (Ψ x) (fderiv ℝ Ψ x w) = 0 := by
    have h0 : fderiv ℝ (fun y ↦ blochInner (Ψ y) (Ψ y)) x w = 0 := by
      rw [show (fun y ↦ blochInner (Ψ y) (Ψ y)) = fun _ ↦ (1 : ℂ) from funext hnorm]; simp
    rwa [fderiv_blochInner (hdiff_Ψ x) (hdiff_Ψ x)] at h0
  have hsecond (u w : Fin 2 → ℝ) :
      blochInner (fderiv ℝ (fderiv ℝ Ψ) k u w) (Ψ k) +
        blochInner (fderiv ℝ Ψ k w) (fderiv ℝ Ψ k u) +
        blochInner (fderiv ℝ Ψ k u) (fderiv ℝ Ψ k w) +
        blochInner (Ψ k) (fderiv ℝ (fderiv ℝ Ψ) k u w) = 0 := by
    have hdiff_w : DifferentiableAt ℝ (fun x ↦ fderiv ℝ Ψ x w) k :=
      hdiff_fd.clm_apply (differentiableAt_const w)
    have heval_w : fderiv ℝ (fun x ↦ fderiv ℝ Ψ x w) k u = fderiv ℝ (fderiv ℝ Ψ) k u w := by
      rw [fderiv_clm_apply hdiff_fd (differentiableAt_const w)]; simp
    have h0 : fderiv ℝ (fun x ↦ blochInner (fderiv ℝ Ψ x w) (Ψ x) +
        blochInner (Ψ x) (fderiv ℝ Ψ x w)) k u = 0 := by
      rw [show (fun x ↦ blochInner (fderiv ℝ Ψ x w) (Ψ x) + blochInner (Ψ x) (fderiv ℝ Ψ x w)) =
        fun _ ↦ (0 : ℂ) from funext fun x ↦ hfirst x w]; simp
    have hd1 : DifferentiableAt ℝ (fun x ↦ blochInner (fderiv ℝ Ψ x w) (Ψ x)) k :=
      DifferentiableAt.fun_sum fun j _ ↦
        (Complex.conjCLE.differentiableAt.comp k ((differentiableAt_pi.mp hdiff_w) j)).mul
          ((differentiableAt_pi.mp (hdiff_Ψ k)) j)
    have hd2 : DifferentiableAt ℝ (fun x ↦ blochInner (Ψ x) (fderiv ℝ Ψ x w)) k :=
      DifferentiableAt.fun_sum fun j _ ↦
        (Complex.conjCLE.differentiableAt.comp k ((differentiableAt_pi.mp (hdiff_Ψ k)) j)).mul
          ((differentiableAt_pi.mp hdiff_w) j)
    change (fderiv ℝ ((fun x ↦ blochInner (fderiv ℝ Ψ x w) (Ψ x)) +
      (fun x ↦ blochInner (Ψ x) (fderiv ℝ Ψ x w))) k) u = 0 at h0
    rw [fderiv_add hd1 hd2, add_apply,
      fderiv_blochInner hdiff_w (hdiff_Ψ k), fderiv_blochInner (hdiff_Ψ k) hdiff_w, heval_w] at h0
    linear_combination h0
  have hsec_eq (i j : Fin 2) :
      fderiv ℝ (fderiv ℝ Ψ) k (Pi.single i 1) (Pi.single j 1) = vecDeriv (vecDeriv Ψ j) i k := by
    have heq : vecDeriv Ψ j = fun x ↦ fderiv ℝ Ψ x (Pi.single j 1) :=
      funext fun x ↦ vecDeriv_apply Ψ j x
    rw [vecDeriv_apply, heq, fderiv_clm_apply hdiff_fd (differentiableAt_const (Pi.single j 1))]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := hfirst k (Pi.single 0 1); simp only [ψ, ψ₁, vecDeriv_apply]; linear_combination h
  · have h := hfirst k (Pi.single 1 1); simp only [ψ, ψ₂, vecDeriv_apply]; linear_combination h
  · have h := hsecond (Pi.single 0 1) (Pi.single 0 1); rw [hsec_eq 0 0] at h
    simp only [ψ, ψ₁, ψ₁₁, vecDeriv_apply] at h ⊢; linear_combination h
  · have h := hsecond (Pi.single 1 1) (Pi.single 1 1); rw [hsec_eq 1 1] at h
    simp only [ψ, ψ₂, ψ₂₂, vecDeriv_apply] at h ⊢; linear_combination h
  · have h := hsecond (Pi.single 0 1) (Pi.single 1 1); rw [hsec_eq 0 1] at h
    simp only [ψ, ψ₁, ψ₂, ψ₁₂, vecDeriv_apply] at h ⊢; linear_combination h

/-- Quantum metric formula for a `C^2` unit-normalized state `Ψ`. -/
theorem quantumMetric_rankOne_unit {n : ℕ} {Ψ : (Fin 2 → ℝ) → Fin n → ℂ}
    (hΨ : ContDiff ℝ 2 Ψ) (hnorm : ∀ x, blochInner (Ψ x) (Ψ x) = 1) (k : Fin 2 → ℝ)
    (i j : Fin 2) :
    quantumMetric (rankOneProj Ψ) k i j =
      (blochInner (vecDeriv Ψ i k) (vecDeriv Ψ j k) -
        blochInner (Ψ k) (vecDeriv Ψ j k) * blochInner (vecDeriv Ψ i k) (Ψ k)).re := by
  obtain ⟨hdiff, hne, hP, hP_diff⟩ := rankOneProj_unit_props hΨ hnorm k
  rw [← quantumGeomTensor_re_eq_quantumMetric hP_diff hP i j]
  change (quantumGeomTensor (fun x ↦ TauCeti.rankOneHermitianProjector (Ψ x)) i j k).re = _
  rw [quantumGeomTensor_rankOne hdiff hne i j]
  have h11 : TauCeti.fsHinner (Ψ k) (Ψ k) = 1 := by rw [← blochInner_eq_fsHinner, hnorm k]
  simp only [h11, div_one, one_pow, ← blochInner_eq_fsHinner]

/-- Berry curvature formula for a `C^2` unit-normalized state `Ψ`. -/
theorem berryCurvature_rankOne_unit {n : ℕ} {Ψ : (Fin 2 → ℝ) → Fin n → ℂ}
    (hΨ : ContDiff ℝ 2 Ψ) (hnorm : ∀ x, blochInner (Ψ x) (Ψ x) = 1) (k : Fin 2 → ℝ) :
    berryCurvature (rankOneProj Ψ) k =
      blochInner (vecDeriv Ψ 0 k) (vecDeriv Ψ 1 k) -
        blochInner (vecDeriv Ψ 1 k) (vecDeriv Ψ 0 k) := by
  obtain ⟨hdiff, hne, _, _⟩ := rankOneProj_unit_props hΨ hnorm k
  obtain ⟨id1, id2, _, _, _⟩ := normalized_bloch_deriv_identities hΨ hnorm k
  have hF : berryCurvature (rankOneProj Ψ) k =
      quantumGeomTensor (rankOneProj Ψ) 0 1 k - quantumGeomTensor (rankOneProj Ψ) 1 0 k := by
    simp [berryCurvature_apply, mul_sub, Matrix.mul_assoc]
  rw [hF]
  change quantumGeomTensor (fun x ↦ TauCeti.rankOneHermitianProjector (Ψ x)) 0 1 k -
    quantumGeomTensor (fun x ↦ TauCeti.rankOneHermitianProjector (Ψ x)) 1 0 k = _
  rw [quantumGeomTensor_rankOne hdiff hne 0 1, quantumGeomTensor_rankOne hdiff hne 1 0]
  have h11 : TauCeti.fsHinner (Ψ k) (Ψ k) = 1 := by rw [← blochInner_eq_fsHinner, hnorm k]
  simp only [h11, div_one, one_pow, ← blochInner_eq_fsHinner]
  linear_combination -blochInner (Ψ k) (vecDeriv Ψ 1 k) * id1 +
    blochInner (Ψ k) (vecDeriv Ψ 0 k) * id2

/-! ### 3. Fidelity and Logarithmic Link Asymptotics -/

/-- Second-order bivariate Taylor expansion of `|⟨Ψ(k) | Ψ(k + h)⟩|²`. -/
theorem normSq_blochInner_shift_taylor2 {n : ℕ} {Ψ : (Fin 2 → ℝ) → Fin n → ℂ}
    (hΨ : ContDiff ℝ 2 Ψ) (hnorm : ∀ x, blochInner (Ψ x) (Ψ x) = 1) (k : Fin 2 → ℝ) :
    (fun h : Fin 2 → ℝ ↦
      Complex.normSq (blochInner (Ψ k) (Ψ (k + h))) -
        (1 - (quantumMetric (rankOneProj Ψ) k 0 0 * h 0 ^ 2 +
          2 * quantumMetric (rankOneProj Ψ) k 0 1 * h 0 * h 1 +
          quantumMetric (rankOneProj Ψ) k 1 1 * h 1 ^ 2)))
      =o[nhds (0 : Fin 2 → ℝ)] fun h : Fin 2 → ℝ ↦ h 0 ^ 2 + h 1 ^ 2 := by
  obtain ⟨id1, id2, id11, id22, id12⟩ := normalized_bloch_deriv_identities hΨ hnorm k
  set ψ := Ψ k; set ψ₁ := vecDeriv Ψ 0 k; set ψ₂ := vecDeriv Ψ 1 k
  set ψ₁₁ := vecDeriv (vecDeriv Ψ 0) 0 k; set ψ₁₂ := vecDeriv (vecDeriv Ψ 1) 0 k
  set ψ₂₂ := vecDeriv (vecDeriv Ψ 1) 1 k
  set L : (Fin 2 → ℝ) → ℂ := fun h ↦ (h 0 : ℂ) * blochInner ψ ψ₁ + (h 1 : ℂ) * blochInner ψ ψ₂
  set Q : (Fin 2 → ℝ) → ℂ := fun h ↦
    ((1 / 2 : ℝ) * h 0 ^ 2 : ℝ) * blochInner ψ ψ₁₁ +
      (h 0 * h 1 : ℝ) * blochInner ψ ψ₁₂ + ((1 / 2 : ℝ) * h 1 ^ 2 : ℝ) * blochInner ψ ψ₂₂
  set A : (Fin 2 → ℝ) → ℂ := fun h ↦ 1 + L h + Q h
  have hA_eq (h : Fin 2 → ℝ) : blochInner ψ (taylor2Poly Ψ k h) = A h := by
    have h0 : blochInner ψ (Ψ k) = 1 := hnorm k
    simp only [A, L, Q, taylor2Poly_apply, blochInner_add_right, blochInner_smul_right, h0]
    push_cast; ring
  have hA_o : (fun h : Fin 2 → ℝ ↦ blochInner ψ (Ψ (k + h)) - A h)
      =o[nhds (0 : Fin 2 → ℝ)] fun h : Fin 2 → ℝ ↦ h 0 ^ 2 + h 1 ^ 2 := by
    refine (blochInner_isLittleO_right (u := fun _ : Fin 2 → ℝ ↦ ψ) (M := ‖ψ‖)
      (contDiff_taylor2_coords hΨ k) (Filter.Eventually.of_forall fun _ ↦ le_rfl)).congr'
      (Filter.Eventually.of_forall fun h ↦ ?_) Filter.EventuallyEq.rfl
    dsimp only; rw [← hA_eq h, blochInner_sub_right]
  have h_ns : (fun h : Fin 2 → ℝ ↦ Complex.normSq (blochInner ψ (Ψ (k + h))) - Complex.normSq (A h))
      =o[nhds (0 : Fin 2 → ℝ)] fun h : Fin 2 → ℝ ↦ h 0 ^ 2 + h 1 ^ 2 := by
    have hdiff (h : Fin 2 → ℝ) :
        Complex.normSq (blochInner ψ (Ψ (k + h))) - Complex.normSq (A h) =
          Complex.normSq (blochInner ψ (Ψ (k + h)) - A h) +
            2 * ((blochInner ψ (Ψ (k + h)) - A h) * star (A h)).re := by
      conv_lhs => rw [show blochInner ψ (Ψ (k + h)) = (blochInner ψ (Ψ (k + h)) - A h) + A h from
        (sub_add_cancel _ _).symm, Complex.normSq_add]
      simp [Complex.mul_re]; ring
    have ho_sq : (fun h : Fin 2 → ℝ ↦ Complex.normSq (blochInner ψ (Ψ (k + h)) - A h))
        =o[nhds (0 : Fin 2 → ℝ)] fun h : Fin 2 → ℝ ↦ h 0 ^ 2 + h 1 ^ 2 := by
      rw [Asymptotics.isLittleO_iff]; intro c hc
      filter_upwards [Asymptotics.isLittleO_iff.mp hA_o (show 0 < min 1 (c / 2) by positivity),
        Metric.ball_mem_nhds (0 : Fin 2 → ℝ) zero_lt_one] with h hh hball
      rw [Metric.mem_ball, dist_zero_right] at hball
      have h0 : |h 0| ≤ 1 :=
        le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm h 0) hball.le
      have h1 : |h 1| ≤ 1 :=
        le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm h 1) hball.le
      have h0sq : h 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [h0, abs_nonneg (h 0)]
      have h1sq : h 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [h1, abs_nonneg (h 1)]
      have hs : ‖h 0 ^ 2 + h 1 ^ 2‖ ≤ 2 := by
        rw [Real.norm_of_nonneg (by positivity)]; linarith
      rw [Complex.normSq_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)]
      have hb1 := le_trans hh (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
      have hb2 := le_trans hh (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
      nlinarith [norm_nonneg (blochInner ψ (Ψ (k + h)) - A h), norm_nonneg (h 0 ^ 2 + h 1 ^ 2)]
    have ho_cross : (fun h : Fin 2 → ℝ ↦ 2 * ((blochInner ψ (Ψ (k + h)) - A h) * star (A h)).re)
        =o[nhds (0 : Fin 2 → ℝ)] fun h : Fin 2 → ℝ ↦ h 0 ^ 2 + h 1 ^ 2 := by
      rw [Asymptotics.isLittleO_iff]; intro c hc
      have hA_cont : Continuous A := by dsimp only [A, L, Q]; fun_prop
      have hM : ∀ᶠ h : Fin 2 → ℝ in nhds 0, ‖A h‖ ≤ 2 := by
        have hlim : Tendsto (fun h : Fin 2 → ℝ ↦ ‖A h‖) (nhds 0) (nhds ‖A 0‖) :=
          hA_cont.norm.tendsto 0
        rw [show A 0 = 1 by simp [A, L, Q], norm_one] at hlim
        exact (hlim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun _ h ↦ h.le
      filter_upwards [Asymptotics.isLittleO_iff.mp hA_o (show 0 < c / 4 by positivity), hM] with
          h hh hAh
      calc ‖2 * ((blochInner ψ (Ψ (k + h)) - A h) * star (A h)).re‖
          ≤ 2 * (‖blochInner ψ (Ψ (k + h)) - A h‖ * ‖A h‖) := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
            have hre := Complex.abs_re_le_norm ((blochInner ψ (Ψ (k + h)) - A h) * star (A h))
            rw [norm_mul, norm_star] at hre; exact mul_le_mul_of_nonneg_left hre zero_le_two
        _ ≤ 2 * ((c / 4 * ‖h 0 ^ 2 + h 1 ^ 2‖) * 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hh hAh (norm_nonneg _) (by positivity)) zero_le_two
        _ = c * ‖h 0 ^ 2 + h 1 ^ 2‖ := by ring
    refine (ho_sq.add ho_cross).congr'
      (Filter.Eventually.of_forall fun h ↦ ?_) Filter.EventuallyEq.rfl
    exact (hdiff h).symm
  have hstarL (h : Fin 2 → ℝ) : star (L h) = -L h := by
    simp only [L, star_add, star_mul', star_blochInner]
    simp only [Complex.star_def, Complex.conj_ofReal]
    linear_combination (h 0 : ℂ) * id1 + (h 1 : ℂ) * id2
  have hnsA_id (h : Fin 2 → ℝ) :
      Complex.normSq (A h) -
        (1 - (quantumMetric (rankOneProj Ψ) k 0 0 * h 0 ^ 2 +
          2 * quantumMetric (rankOneProj Ψ) k 0 1 * h 0 * h 1 +
          quantumMetric (rankOneProj Ψ) k 1 1 * h 1 ^ 2)) =
      2 * (L h * star (Q h)).re + Complex.normSq (Q h) := by
    have hnsA : Complex.normSq (A h) = (A h * star (A h)).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hprodA : A h * star (A h) =
        1 - L h * L h + (Q h + star (Q h)) +
          (L h * star (Q h) - Q h * L h + Q h * star (Q h)) := by
      dsimp only [A]; rw [star_add, star_add, star_one, hstarL]; ring
    have hQ_sum : (Q h + star (Q h)).re =
        -(h 0 ^ 2 * (blochInner ψ₁ ψ₁).re + 2 * h 0 * h 1 * (blochInner ψ₁ ψ₂).re +
          h 1 ^ 2 * (blochInner ψ₂ ψ₂).re) := by
      have hq : Q h + star (Q h) =
          ((1 / 2 : ℝ) * h 0 ^ 2 : ℝ) * (blochInner ψ ψ₁₁ + blochInner ψ₁₁ ψ) +
          (h 0 * h 1 : ℝ) * (blochInner ψ ψ₁₂ + blochInner ψ₁₂ ψ) +
          ((1 / 2 : ℝ) * h 1 ^ 2 : ℝ) * (blochInner ψ ψ₂₂ + blochInner ψ₂₂ ψ) := by
        simp only [Q, star_add, star_mul', star_blochInner]
        simp only [Complex.star_def, Complex.conj_ofReal]; ring
      rw [hq, show blochInner ψ ψ₁₁ + blochInner ψ₁₁ ψ = ((-2 : ℝ) : ℂ) * blochInner ψ₁ ψ₁ by
          push_cast; linear_combination id11,
        show blochInner ψ ψ₂₂ + blochInner ψ₂₂ ψ = ((-2 : ℝ) : ℂ) * blochInner ψ₂ ψ₂ by
          push_cast; linear_combination id22,
        show blochInner ψ ψ₁₂ + blochInner ψ₁₂ ψ = -(blochInner ψ₁ ψ₂ + blochInner ψ₂ ψ₁) by
          linear_combination id12]
      have hsym12 : (blochInner ψ₂ ψ₁).re = (blochInner ψ₁ ψ₂).re := by
        rw [← star_blochInner ψ₁ ψ₂, Complex.star_def, Complex.conj_re]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.neg_re, hsym12]; ring
    have hcross : (blochInner ψ ψ₂ * blochInner ψ₁ ψ).re =
        (blochInner ψ ψ₁ * blochInner ψ₂ ψ).re := by
      rw [← star_blochInner ψ ψ₁, ← star_blochInner ψ ψ₂, Complex.star_def,
        Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_re, Complex.conj_im,
        Complex.conj_im]; ring
    have hL_sq : (L h * L h).re =
        -(h 0 ^ 2 * (blochInner ψ ψ₁ * blochInner ψ₁ ψ).re +
          2 * h 0 * h 1 * (blochInner ψ ψ₁ * blochInner ψ₂ ψ).re +
          h 1 ^ 2 * (blochInner ψ ψ₂ * blochInner ψ₂ ψ).re) := by
      have hll : -(L h * L h) =
          (h 0 ^ 2 : ℝ) * (blochInner ψ ψ₁ * blochInner ψ₁ ψ) +
          (h 0 * h 1 : ℝ) *
            (blochInner ψ ψ₁ * blochInner ψ₂ ψ + blochInner ψ ψ₂ * blochInner ψ₁ ψ) +
          (h 1 ^ 2 : ℝ) * (blochInner ψ ψ₂ * blochInner ψ₂ ψ) := by
        dsimp only [L]; push_cast
        linear_combination -((h 0 : ℂ) * blochInner ψ ψ₁ + (h 1 : ℂ) * blochInner ψ ψ₂) *
          ((h 0 : ℂ) * id1 + (h 1 : ℂ) * id2)
      have hneg : -(L h * L h).re =
          h 0 ^ 2 * (blochInner ψ ψ₁ * blochInner ψ₁ ψ).re +
          2 * h 0 * h 1 * (blochInner ψ ψ₁ * blochInner ψ₂ ψ).re +
          h 1 ^ 2 * (blochInner ψ ψ₂ * blochInner ψ₂ ψ).re := by
        rw [← Complex.neg_re, hll]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hcross]
        ring
      linarith
    have hQL : (Q h * L h).re = -(L h * star (Q h)).re := by
      have hconj : star (L h * star (Q h)) = -(Q h * L h) := by
        rw [star_mul', star_star, hstarL]; ring
      have hre : (L h * star (Q h)).re = -(Q h * L h).re := by
        rw [← Complex.conj_re (L h * star (Q h)), ← Complex.star_def, hconj, Complex.neg_re]
      linarith
    have hQQ : (Q h * star (Q h)).re = Complex.normSq (Q h) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hnsA, hprodA]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, hQL, hQQ, hQ_sum, hL_sq,
      quantumMetric_rankOne_unit hΨ hnorm k 0 0, quantumMetric_rankOne_unit hΨ hnorm k 0 1,
      quantumMetric_rankOne_unit hΨ hnorm k 1 1]
    dsimp only [ψ, ψ₁, ψ₂]; rw [hcross]; ring
  have ho_rem : (fun h : Fin 2 → ℝ ↦ 2 * (L h * star (Q h)).re + Complex.normSq (Q h))
      =o[nhds (0 : Fin 2 → ℝ)] fun h : Fin 2 → ℝ ↦ h 0 ^ 2 + h 1 ^ 2 := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    set CL := ‖blochInner ψ ψ₁‖ + ‖blochInner ψ ψ₂‖ + 1
    set CQ := ‖blochInner ψ ψ₁₁‖ + ‖blochInner ψ ψ₁₂‖ + ‖blochInner ψ ψ₂₂‖ + 1
    set K := 2 * CL * CQ + 2 * CQ ^ 2 + 1
    have hK : 0 < K := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℝ) (by positivity : 0 < min 1 (c / K))] with
        h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hh0 : |h 0| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h 0
    have hh1 : |h 1| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h 1
    have hn1 : ‖h‖ ≤ 1 := (lt_of_lt_of_le hh (min_le_left _ _)).le
    have hnc : ‖h‖ ≤ c / K := (lt_of_lt_of_le hh (min_le_right _ _)).le
    have hS : 0 ≤ h 0 ^ 2 + h 1 ^ 2 := by positivity
    have hL_bd : ‖L h‖ ≤ CL * ‖h‖ := by
      have hm0 := mul_le_mul_of_nonneg_right hh0 (norm_nonneg (blochInner ψ ψ₁))
      have hm1 := mul_le_mul_of_nonneg_right hh1 (norm_nonneg (blochInner ψ ψ₂))
      calc ‖L h‖ ≤ |h 0| * ‖blochInner ψ ψ₁‖ + |h 1| * ‖blochInner ψ ψ₂‖ := by
            refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_) <;>
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ CL * ‖h‖ := by dsimp only [CL]; nlinarith [norm_nonneg h]
    have hQ_bd : ‖Q h‖ ≤ CQ * (h 0 ^ 2 + h 1 ^ 2) := by
      have hab : |h 0| * |h 1| ≤ h 0 ^ 2 + h 1 ^ 2 := by
        nlinarith [sq_abs (h 0), sq_abs (h 1), sq_nonneg (|h 0| - |h 1|)]
      have htri : ‖Q h‖ ≤ (1 / 2) * |h 0| ^ 2 * ‖blochInner ψ ψ₁₁‖ +
          |h 0| * |h 1| * ‖blochInner ψ ψ₁₂‖ + (1 / 2) * |h 1| ^ 2 * ‖blochInner ψ ψ₂₂‖ := by
        have h1 : ‖Q h‖ ≤ ‖((1 / 2 : ℝ) * h 0 ^ 2 : ℝ) * blochInner ψ ψ₁₁‖ +
            ‖(h 0 * h 1 : ℝ) * blochInner ψ ψ₁₂‖ +
            ‖((1 / 2 : ℝ) * h 1 ^ 2 : ℝ) * blochInner ψ ψ₂₂‖ :=
          le_trans (norm_add_le _ _) (add_le_add_left (norm_add_le _ _) _)
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sq, sq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using h1
      dsimp only [CQ]; nlinarith [sq_abs (h 0), sq_abs (h 1), norm_nonneg (blochInner ψ ψ₁₁),
        norm_nonneg (blochInner ψ ψ₁₂), norm_nonneg (blochInner ψ ψ₂₂)]
    have hQ_le1 : ‖Q h‖ ≤ 2 * CQ * ‖h‖ := by
      have h0sq : h 0 ^ 2 ≤ ‖h‖ := by
        rw [← sq_abs, sq]
        exact (mul_le_mul (hh0.trans hn1) hh0 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h1sq : h 1 ^ 2 ≤ ‖h‖ := by
        rw [← sq_abs, sq]
        exact (mul_le_mul (hh1.trans hn1) hh1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hS_le : h 0 ^ 2 + h 1 ^ 2 ≤ 2 * ‖h‖ := by linarith
      calc ‖Q h‖ ≤ CQ * (h 0 ^ 2 + h 1 ^ 2) := hQ_bd
        _ ≤ CQ * (2 * ‖h‖) := mul_le_mul_of_nonneg_left hS_le (by positivity)
        _ = 2 * CQ * ‖h‖ := by ring
    calc ‖2 * (L h * star (Q h)).re + Complex.normSq (Q h)‖
        ≤ 2 * (‖L h‖ * ‖Q h‖) + ‖Q h‖ * ‖Q h‖ := by
          refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
          · rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
            have hre := Complex.abs_re_le_norm (L h * star (Q h))
            rw [norm_mul, norm_star] at hre; exact mul_le_mul_of_nonneg_left hre zero_le_two
          · rw [Complex.normSq_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _), sq]
      _ ≤ 2 * ((CL * ‖h‖) * (CQ * (h 0 ^ 2 + h 1 ^ 2))) +
            (2 * CQ * ‖h‖) * (CQ * (h 0 ^ 2 + h 1 ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left
            (mul_le_mul hL_bd hQ_bd (norm_nonneg _) (by positivity)) zero_le_two)
            (mul_le_mul hQ_le1 hQ_bd (norm_nonneg _) (by positivity))
      _ ≤ ‖h‖ * K * (h 0 ^ 2 + h 1 ^ 2) := by dsimp only [K]; nlinarith [norm_nonneg h]
      _ ≤ (c / K) * K * (h 0 ^ 2 + h 1 ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnc hK.le) hS
      _ = c * ‖h 0 ^ 2 + h 1 ^ 2‖ := by rw [Real.norm_of_nonneg hS]; field_simp [hK.ne']
  simpa using h_ns.add (ho_rem.congr' (Filter.Eventually.of_forall fun h ↦ (hnsA_id h).symm)
    Filter.EventuallyEq.rfl)

/-- Composition lemma converting `u = 1 - q + o(s)` into `-log u = q + o(s)`. -/
theorem neg_log_one_sub_compose {α : Type*} {l : Filter α} {u q s : α → ℝ}
    (hs_tendsto : Tendsto s l (nhds 0)) (hq_bigO : q =O[l] s)
    (hu_sub : (fun x ↦ u x - (1 - q x)) =o[l] s) :
    (fun x ↦ -Real.log (u x) - q x) =o[l] s := by
  have hlog : (fun t : ℝ ↦ -Real.log (1 - t) - t) =o[nhds (0 : ℝ)] fun t : ℝ ↦ t := by
    have h2 := (Real.hasDerivAt_log (by norm_num : (1 - (0 : ℝ)) ≠ 0)).comp (0 : ℝ)
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1)
    have hd : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - t)) 1 0 := by
      convert h2.neg using 1
      · ext t; simp [Function.comp_def]
      · norm_num
    simpa using hd.isLittleO
  let δ : α → ℝ := fun x ↦ 1 - u x
  have hδ_sub : (fun x ↦ δ x - q x) =o[l] s :=
    hu_sub.neg_left.congr' (Filter.Eventually.of_forall fun x ↦ by dsimp [δ]; ring)
      Filter.EventuallyEq.rfl
  have hδ_bigO : δ =O[l] s := by
    rw [show δ = fun x ↦ (δ x - q x) + q x from funext fun x ↦ (sub_add_cancel _ _).symm]
    exact hδ_sub.isBigO.add hq_bigO
  have hcomp : (fun x ↦ -Real.log (u x) - δ x) =o[l] s := by
    refine ((hlog.comp_tendsto (hδ_bigO.trans_tendsto hs_tendsto)).trans_isBigO hδ_bigO).congr'
      (Filter.Eventually.of_forall fun x ↦ ?_) Filter.EventuallyEq.rfl
    dsimp [δ]; ring_nf
  exact (hcomp.add hδ_sub).congr'
    (Filter.Eventually.of_forall fun x ↦ by ring) Filter.EventuallyEq.rfl

/-- Second-order fidelity expansion `|⟨Ψ(k) | Ψ(k + ε v)⟩|² = 1 - g_{ij}(k) v_i v_j ε² + o(ε²)`
(`main.tex:673`). -/
theorem fidelity_sq_asymptotics {n : ℕ} {Ψ : (Fin 2 → ℝ) → Fin n → ℂ}
    (hΨ : ContDiff ℝ 2 Ψ) (hnorm : ∀ x, blochInner (Ψ x) (Ψ x) = 1)
    (k v : Fin 2 → ℝ) :
    (fun ε : ℝ ↦
      Complex.normSq (blochInner (Ψ k) (Ψ (k + ε • v))) -
        (1 - (∑ i : Fin 2, ∑ j : Fin 2, v i * v j * quantumMetric (rankOneProj Ψ) k i j) * ε ^ 2))
      =o[nhds (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
  obtain ⟨_, _, hP, hP_diff⟩ := rankOneProj_unit_props hΨ hnorm k
  have hsymm : quantumMetric (rankOneProj Ψ) k 1 0 = quantumMetric (rankOneProj Ψ) k 0 1 :=
    (congr_fun (congr_fun (quantumMetric_isSymm hP_diff hP) 1) 0).symm
  have hcomp := (normSq_blochInner_shift_taylor2 hΨ hnorm k).comp_tendsto
    (by simpa using ((tendsto_id : Tendsto id (nhds (0 : ℝ)) (nhds 0)).smul_const v))
  have hdom : (fun ε : ℝ ↦ (ε • v) 0 ^ 2 + (ε • v) 1 ^ 2) =O[nhds (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (v 0 ^ 2 + v 1 ^ 2) (Filter.Eventually.of_forall fun ε ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul,
      Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      Real.norm_of_nonneg (sq_nonneg ε)]
    rw [show (ε * v 0) ^ 2 + (ε * v 1) ^ 2 = (v 0 ^ 2 + v 1 ^ 2) * ε ^ 2 by ring]
  refine (hcomp.trans_isBigO hdom).congr'
    (Filter.Eventually.of_forall fun ε ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only [Function.comp_def]
  have hquad : quantumMetric (rankOneProj Ψ) k 0 0 * (ε • v) 0 ^ 2 +
      2 * quantumMetric (rankOneProj Ψ) k 0 1 * (ε • v) 0 * (ε • v) 1 +
      quantumMetric (rankOneProj Ψ) k 1 1 * (ε • v) 1 ^ 2 =
    (∑ i : Fin 2, ∑ j : Fin 2, v i * v j * quantumMetric (rankOneProj Ψ) k i j) * ε ^ 2 := by
    simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, hsymm]; ring
  rw [hquad]

end Papers.arxiv_2107_09039
