module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias C. Caro, Elies Gil-Fuster,
   Johannes Jakob Meyer, Jens Eisert, Ryan Sweke, "Encoding-dependent generalization bounds for
   parametrized quantum circuits", arXiv:2106.03880 (v3), https://arxiv.org/abs/2106.03880, DOI:
   https://doi.org/10.22331/q-2021-11-17-582. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.RademacherGeneralization
public import Papers.arxiv_2106_03880.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Rademacher Complexity and Generalization Bounds for Generalized Trigonometric Polynomials

Empirical Rademacher complexity monotonicity, affine-layer progression, layered neural network
bounds, Massart's finite-class lemma, coordinate-wise Talagrand contraction, and explicit
Rademacher complexity, PAC generalization, sample complexity, and $\ell^p$-coefficient bounds for
generalized trigonometric polynomial (GTP) classes developed under standard Lean axioms.

## Main declarations

- `empiricalRademacherComplexity_subset_le`, `empiricalRademacherComplexity_affineProgression`,
  `empiricalRademacherComplexity_affineProgression_symm`,
  `rademacherComplexity_finset_euclideanBall_le`, `rademacherComplexity_coordLipschitz_comp_le`,
  `empiricalRademacherComplexity_lossClass_le`.
- `signedCoordClass`, `layeredNetworkClass`, `empiricalRademacherComplexity_signedCoordClass_le`,
  `empiricalRademacherComplexity_layeredNetworkClass_le`,
  `empiricalRademacherComplexity_layeredNetworkClass_one_lipschitz_le`,
  `exists_counterexample_layeredNetwork_missing_lipschitz`,
  `exists_counterexample_one_hidden_layer_depth`.
- `l2BoundedGtpClass_subset_sineNeuronClass`, `empiricalRademacherComplexity_sineNeuronClass_le`,
  `empiricalRademacherComplexity_l2BoundedGtpClass_le_sqrt`,
  `empiricalRademacherComplexity_l2BoundedGtpClass_version1`, `monomialLinearClass`,
  `l2BoundedGtpClass_subset_monomialLinearClass`,
  `empiricalRademacherComplexity_trigMonomialClass_le`,
  `empiricalRademacherComplexity_monomialLinearClass_le`,
  `empiricalRademacherComplexity_l2BoundedGtpClass_version2`,
  `empiricalRademacherComplexity_l2BoundedGtpClass_le_min`.
- `gtpCoeffL1Norm_le_mul_gtpCoeffLpNorm`,
  `gtpCoeffL1Norm_le_mul_gtpCoeffLpNorm_of_holderConjugate`,
  `empiricalRademacherComplexity_lpBoundedGtpClass_le`,
  `hasCountablePointwiseDense_lossClass_lpBoundedGtpClass`,
  `hasCountablePointwiseDense_lossClass_l2BoundedGtpClass`, `rademacher_generalization_bound_gtp`,
  `rademacher_generalization_bound_gtp_sqrt`, `rademacher_sample_complexity_gtp`,
  `rademacher_generalization_bound_lpBoundedGtpClass`.

## Source correspondence

- `draft.tex` Section 5 (``, L594) and Appendix A
  (``, ``, ``,
  ``, ``).
- `draft.tex` Section 5.1 (``,
  ``, ``, ``,
  ``,
  ``,
  ``).

## Formalization Notes

- In `draft.tex` Appendix A (``, Eq. (63), L1379–1391), the display
  omits the activation Lipschitz constant $L$ and indexes $\delta$ by hidden layers rather than
  total affine-activation layers; counterexamples are proved in
  `exists_counterexample_layeredNetwork_missing_lipschitz` and
  `exists_counterexample_one_hidden_layer_depth`, and the sharp repair is proved in
  `empiricalRademacherComplexity_layeredNetworkClass_le`.
-/

public section

namespace Papers.arxiv_2106_03880

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### Monotonicity, Progression, Massart, and Talagrand Contraction -/

/-- Subset monotonicity of empirical Rademacher complexity on sample-bounded function classes. -/
theorem empiricalRademacherComplexity_subset_le {𝒵 : Type*} {m : ℕ} {ℱ 𝒢 : Set (𝒵 → ℝ)}
    (hsub : ℱ ⊆ 𝒢) (S : Fin m → 𝒵) (hbdd : ∃ C, ∀ g ∈ 𝒢, ∀ i : Fin m, |g (S i)| ≤ C) :
    ProbabilityTheory.empiricalRademacherComplexity ℱ S ≤
      ProbabilityTheory.empiricalRademacherComplexity 𝒢 S :=
  ProbabilityTheory.empiricalRademacherComplexity_mono hsub hbdd

/-- One-layer empirical Rademacher progression for an $L$-Lipschitz activation over a base class
$\mathcal{F}_0$ containing $0$, with bias bound $a$ and $\ell^1$ weight bound $b$. -/
theorem empiricalRademacherComplexity_affineProgression {𝒳 ι : Type*} [Fintype ι] {m : ℕ}
    (hm : 0 < m) {σ : ℝ → ℝ} {a b L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (hσ : ∀ u₁ u₂, |σ u₁ - σ u₂| ≤ L * |u₁ - u₂|) {ℱ₀ : Set (𝒳 → ℝ)}
    (h0 : (0 : 𝒳 → ℝ) ∈ ℱ₀) (x : Fin m → 𝒳) (hbdd : ∃ C, ∀ f ∈ ℱ₀, ∀ i : Fin m, |f (x i)| ≤ C) :
    ProbabilityTheory.empiricalRademacherComplexity
        (ProbabilityTheory.affineActivationClass (ι := ι) σ a b ℱ₀) x ≤
      L * (a / √(m : ℝ) + 2 * b * ProbabilityTheory.empiricalRademacherComplexity ℱ₀ x) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  simpa [Fintype.card_fin] using
    ProbabilityTheory.empiricalRademacherComplexity_affineActivationClass_le
      (ι := ι) ha hb hL hσ h0 x hbdd

/-- Sharpened one-layer empirical Rademacher progression for a nonempty negation-symmetric base
class ($-\mathcal{F}_0 = \mathcal{F}_0$), dropping the factor of $2$ on $b$. -/
theorem empiricalRademacherComplexity_affineProgression_symm {𝒳 ι : Type*} [Fintype ι] {m : ℕ}
    (hm : 0 < m) {σ : ℝ → ℝ} {a b L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (hσ : ∀ u₁ u₂, |σ u₁ - σ u₂| ≤ L * |u₁ - u₂|) {ℱ₀ : Set (𝒳 → ℝ)}
    (hsym : (-·) '' ℱ₀ = ℱ₀) (hne : ℱ₀.Nonempty) (x : Fin m → 𝒳)
    (hbdd : ∃ C, ∀ f ∈ ℱ₀, ∀ i : Fin m, |f (x i)| ≤ C) :
    ProbabilityTheory.empiricalRademacherComplexity
        (ProbabilityTheory.affineActivationClass (ι := ι) σ a b ℱ₀) x ≤
      L * (a / √(m : ℝ) + b * ProbabilityTheory.empiricalRademacherComplexity ℱ₀ x) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  simpa [Fintype.card_fin] using
    ProbabilityTheory.empiricalRademacherComplexity_affineActivationClass_le_of_neg_eq (ι := ι)
      ha hb hL hσ hsym hne x hbdd

/-- Massart's finite-class Rademacher bound for a nonempty finite subset $A \subseteq \mathbb{R}^m$
contained in the Euclidean ball of radius $r \ge 0$. -/
theorem rademacherComplexity_finset_euclideanBall_le {m : ℕ} (hm : 0 < m)
    (A : Finset (Fin m → ℝ)) (hA : A.Nonempty) {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ a ∈ A, √(∑ i : Fin m, (a i) ^ 2) ≤ r) :
    ProbabilityTheory.rademacherComplexity (A : Set (Fin m → ℝ)) ≤
      r * √(2 * Real.log (A.card : ℝ)) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hle := ProbabilityTheory.rademacherComplexity_finset_le A hA hr ha
  rw [Fintype.card_fin] at hle; exact (le_div_iff₀ hm_pos).mpr ((le_div_iff₀ hm_pos).mp hle)

/-- Coordinate-dependent Ledoux–Talagrand contraction for $m$ $L$-Lipschitz scalar maps composed
with a sample-bounded class $\mathcal{F}$ on $z_1, \dots, z_m$. -/
theorem rademacherComplexity_coordLipschitz_comp_le {𝒵 : Type*} {m : ℕ} {ℱ : Set (𝒵 → ℝ)}
    (z : Fin m → 𝒵) (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : Fin m, |f (z i)| ≤ C) {L : ℝ} (hL : 0 ≤ L)
    (ℓ : Fin m → ℝ → ℝ) (hℓ : ∀ i u₁ u₂, |ℓ i u₁ - ℓ i u₂| ≤ L * |u₁ - u₂|) :
    ProbabilityTheory.rademacherComplexity ((fun f i ↦ ℓ i (f (z i))) '' ℱ) ≤
      L * ProbabilityTheory.empiricalRademacherComplexity ℱ z :=
  ProbabilityTheory.empiricalRademacherComplexity_coord_lipschitz_le hbdd hL ℓ hℓ

/-- Talagrand contraction for the supervised loss class `lossClass ℓ ℱ` on a labeled sample $S$
with respect to unlabeled inputs `sampleInputs S`. -/
theorem empiricalRademacherComplexity_lossClass_le {𝒳 𝒴 : Type*} {m : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (S : Fin m → 𝒳 × 𝒴) (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : Fin m, |f (sampleInputs S i)| ≤ C)
    {L : ℝ} (hL : 0 ≤ L) (ℓ : 𝒴 → ℝ → ℝ) (hℓ : ∀ y u₁ u₂, |ℓ y u₁ - ℓ y u₂| ≤ L * |u₁ - u₂|) :
    ProbabilityTheory.empiricalRademacherComplexity (lossClass ℓ ℱ) S ≤
      L * ProbabilityTheory.empiricalRademacherComplexity ℱ (sampleInputs S) := by
  simp only [sampleInputs_apply] at hbdd; rw [lossClass_def, sampleInputs_def]
  exact ProbabilityTheory.empiricalRademacherComplexity_lossComp_le S hbdd hL ℓ hℓ

/-! ### Layered Feedforward Neural Networks: Repaired Bound and Counterexamples -/

/-- Signed coordinate projection class $\{\pm(x \mapsto x_i) \mid i \in \mathrm{Fin}\,d\}$
serving as the input feature layer of a feedforward network on $\mathbb{R}^d$. -/
def signedCoordClass (d : ℕ) : Set ((Fin d → ℝ) → ℝ) :=
  {f | ∃ i : Fin d, f = (fun x ↦ x i) ∨ f = (fun x ↦ -x i)}
/-- Definitional expansion of `signedCoordClass`. -/
theorem signedCoordClass_def (d : ℕ) :
    signedCoordClass d = {f | ∃ i : Fin d, f = (fun x ↦ x i) ∨ f = (fun x ↦ -x i)} := by rfl
/-- Membership characterization for `signedCoordClass`. -/
@[simp] theorem mem_signedCoordClass_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ} :
    f ∈ signedCoordClass d ↔ ∃ i : Fin d, f = (fun x ↦ x i) ∨ f = (fun x ↦ -x i) := by rfl

/-- Recursive $\delta$-layer feedforward neural network class on $\mathbb{R}^d$ with layer widths
`width`, scalar activation $\sigma$, bias bound $a$, and $\ell^1$ weight bound $b$. -/
def layeredNetworkClass (d : ℕ) (width : ℕ → ℕ) (σ : ℝ → ℝ) (a b : ℝ) : ℕ → Set ((Fin d → ℝ) → ℝ)
  | 0 => signedCoordClass d
  | δ + 1 => ProbabilityTheory.affineActivationClass (ι := Fin (width δ)) σ a b
      (layeredNetworkClass d width σ a b δ)
/-- Base layer ($\delta = 0$) of `layeredNetworkClass` equals `signedCoordClass d`. -/
@[simp] theorem layeredNetworkClass_zero (d : ℕ) (width : ℕ → ℕ) (σ : ℝ → ℝ) (a b : ℝ) :
    layeredNetworkClass d width σ a b 0 = signedCoordClass d := by rfl
/-- Step layer ($\delta + 1$) of `layeredNetworkClass` applies `affineActivationClass`. -/
@[simp] theorem layeredNetworkClass_succ (d : ℕ) (width : ℕ → ℕ) (σ : ℝ → ℝ) (a b : ℝ) (δ : ℕ) :
    layeredNetworkClass d width σ a b (δ + 1) = ProbabilityTheory.affineActivationClass
      (ι := Fin (width δ)) σ a b (layeredNetworkClass d width σ a b δ) := by rfl
/-- Definitional recursion of `layeredNetworkClass`. -/
theorem layeredNetworkClass_def (d : ℕ) (width : ℕ → ℕ) (σ : ℝ → ℝ) (a b : ℝ) (δ : ℕ) :
    layeredNetworkClass d width σ a b δ = Nat.rec (signedCoordClass d) (fun k cls ↦
      ProbabilityTheory.affineActivationClass (ι := Fin (width k)) σ a b cls) δ := by
  induction δ <;> simp_all

private lemma neg_image_layeredNetworkClass (d : ℕ) (width : ℕ → ℕ) {σ : ℝ → ℝ}
    (hodd : ∀ u : ℝ, σ (-u) = -σ u) (a b : ℝ) (δ : ℕ) :
    (-·) '' layeredNetworkClass d width σ a b δ = layeredNetworkClass d width σ a b δ := by
  induction δ with
  | zero =>
    ext g; simp only [layeredNetworkClass_zero, Set.mem_image, mem_signedCoordClass_iff]
    exact ⟨by rintro ⟨_, ⟨i, rfl | rfl⟩, rfl⟩; · exact ⟨i, Or.inr rfl⟩
              · exact ⟨i, Or.inl (by ext x; simp)⟩,
      by rintro ⟨i, rfl | rfl⟩; · exact ⟨fun x ↦ -x i, ⟨i, Or.inr rfl⟩, by ext x; simp⟩
         · exact ⟨fun x ↦ x i, ⟨i, Or.inl rfl⟩, rfl⟩⟩
  | succ k _ =>
    have hs (v : ℝ) (w : Fin (width k) → ℝ) (f : Fin (width k) → (Fin d → ℝ) → ℝ) (x) :
        -v + ∑ j, (-w) j * f j x = -(v + ∑ j, w j * f j x) := by
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]; ring
    ext g; simp only [layeredNetworkClass_succ, Set.mem_image,
      ProbabilityTheory.mem_affineActivationClass_iff]
    exact ⟨by rintro ⟨_, ⟨v, w, f, hv, hw, hf, rfl⟩, rfl⟩
              exact ⟨-v, -w, f, by simpa using hv, by simpa using hw, hf,
                by ext x; rw [Pi.neg_apply, hs, hodd]⟩,
      by rintro ⟨v, w, f, hv, hw, hf, rfl⟩
         exact ⟨fun x ↦ σ (-v + ∑ j, (-w) j * f j x),
           ⟨-v, -w, f, by simpa using hv, by simpa using hw, hf, rfl⟩,
           by ext x; rw [Pi.neg_apply, hs, hodd, neg_neg]⟩⟩

private lemma nonempty_layeredNetworkClass {d : ℕ} (hd : 0 < d) (width : ℕ → ℕ) (σ : ℝ → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (δ : ℕ) :
    (layeredNetworkClass d width σ a b δ).Nonempty := by
  induction δ with
  | zero => exact ⟨fun x ↦ x ⟨0, hd⟩, ⟨0, hd⟩, Or.inl rfl⟩
  | succ _ ih =>
    obtain ⟨f₀, hf₀⟩ := ih; exact ⟨fun _ ↦ σ 0, ProbabilityTheory.mem_affineActivationClass_iff.mpr
      ⟨0, 0, fun _ ↦ f₀, by simpa using ha, by simpa using hb, fun _ ↦ hf₀, by ext; simp⟩⟩

private lemma bdd_layeredNetworkClass (d : ℕ) (width : ℕ → ℕ) {σ : ℝ → ℝ} {a b L C : ℝ}
    (hL : 0 ≤ L) (hσ : ∀ u₁ u₂ : ℝ, |σ u₁ - σ u₂| ≤ L * |u₁ - u₂|)
    (hodd : ∀ u : ℝ, σ (-u) = -σ u) {m : ℕ} (x : Fin m → Fin d → ℝ)
    (hx : ∀ r : Fin m, ∀ i : Fin d, |x r i| ≤ C) (δ : ℕ) :
    ∃ M : ℝ, ∀ f ∈ layeredNetworkClass d width σ a b δ, ∀ r : Fin m, |f (x r)| ≤ M := by
  have hσ0 : σ 0 = 0 := by have h := hodd 0; rw [neg_zero] at h; linarith
  have habs_σ : ∀ u : ℝ, |σ u| ≤ L * |u| := fun u ↦ by simpa [hσ0] using hσ u 0
  induction δ with
  | zero =>
    exact ⟨C, fun f hf r ↦ by
      obtain ⟨i, rfl | rfl⟩ := mem_signedCoordClass_iff.mp hf <;> simpa using hx r i⟩
  | succ k ih =>
    obtain ⟨M₀, hM₀⟩ := ih
    refine ⟨L * (a + b * max M₀ 0), fun g hg r ↦ ?_⟩
    obtain ⟨v, w, f, hv, hw, hf, rfl⟩ := ProbabilityTheory.mem_affineActivationClass_iff.mp hg
    refine (habs_σ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    refine (abs_add_le _ _).trans ((add_le_add hv ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
        ((hM₀ (f j) (hf j) r).trans (le_max_left M₀ 0)) (abs_nonneg _))))).trans ?_)
    rw [← Finset.sum_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hw (le_max_right M₀ 0))

private lemma sqrt_div_self_eq_one_div_sqrt {x : ℝ} (hx : 0 < x) : √x / x = 1 / √x := by
  have : √x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  calc √x / x = √x / (√x ^ 2) := by rw [Real.sq_sqrt hx.le]
    _ = 1 / √x := by field_simp

/-- Massart empirical Rademacher bound for the signed coordinate base class `signedCoordClass d`
on $\ell^\infty$-bounded inputs $\|x_r\|_\infty \le C$. -/
theorem empiricalRademacherComplexity_signedCoordClass_le {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {C : ℝ} (hC : 0 ≤ C) (x : Fin m → Fin d → ℝ) (hx : ∀ r : Fin m, ∀ i : Fin d, |x r i| ≤ C) :
    ProbabilityTheory.empiricalRademacherComplexity (signedCoordClass d) x ≤
      (1 / √(m : ℝ)) * (C * √(2 * Real.log (2 * (d : ℝ)))) := by
  classical
  let A : Finset (Fin m → ℝ) := (Finset.univ : Finset (Fin d)).image (fun i r ↦ x r i) ∪
    (Finset.univ : Finset (Fin d)).image (fun i r ↦ -x r i)
  have hA_ne : A.Nonempty :=
    ⟨fun r ↦ x r ⟨0, hd⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  have hA_eq : ((fun f r ↦ f (x r)) '' signedCoordClass d) = (A : Set (Fin m → ℝ)) := by
    ext v; simp only [Set.mem_image, mem_signedCoordClass_iff, A, Finset.coe_union,
      Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_union, Set.mem_range]
    exact ⟨by rintro ⟨_, ⟨i, rfl | rfl⟩, rfl⟩ <;> [exact Or.inl ⟨i, rfl⟩; exact Or.inr ⟨i, rfl⟩],
      by rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;>
         [exact ⟨fun y ↦ y i, ⟨i, Or.inl rfl⟩, rfl⟩; exact ⟨fun y ↦ -y i, ⟨i, Or.inr rfl⟩, rfl⟩]⟩
  have hA_card : (A.card : ℝ) ≤ 2 * (d : ℝ) := by
    exact_mod_cast (Finset.card_union_le _ _).trans ((add_le_add
      (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp))).trans_eq
      (two_mul d).symm)
  have hA_ball : ∀ a ∈ A, √(∑ r : Fin m, (a r) ^ 2) ≤ C * √(m : ℝ) := fun a ha ↦ by
    have hc : ∀ r : Fin m, |a r| ≤ C := fun r ↦ by
      rcases Finset.mem_union.mp ha with _ | _ <;>
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ‹_›; simpa using hx r i
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (Finset.sum_le_sum (g := fun _ ↦ C ^ 2) fun r _ ↦
      (sq_abs (a r)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hc r) 2)).trans_eq ?_⟩
    simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), mul_comm]
  rw [ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity, hA_eq]
  have hmass := rademacherComplexity_finset_euclideanBall_le hm A hA_ne (by positivity) hA_ball
  have hsqrt : √(2 * Real.log (A.card : ℝ)) ≤ √(2 * Real.log (2 * (d : ℝ))) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (Real.log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr hA_ne)) hA_card) zero_le_two)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact hmass.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsqrt (by positivity)) hm_pos.le).trans_eq
    (by rw [← sqrt_div_self_eq_one_div_sqrt hm_pos]; ring))

/-- Sharp empirical Rademacher complexity bound for a $\delta$-layer feedforward network class with
an odd $L$-Lipschitz activation $\sigma$, bias bound $a$, $\ell^1$ weight bound $b$, and inputs
satisfying $\|x_r\|_\infty \le C$. -/
theorem empiricalRademacherComplexity_layeredNetworkClass_le {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (width : ℕ → ℕ) {σ : ℝ → ℝ} {C a b L : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hL : 0 ≤ L) (hσ : ∀ u₁ u₂ : ℝ, |σ u₁ - σ u₂| ≤ L * |u₁ - u₂|)
    (hodd : ∀ u : ℝ, σ (-u) = -σ u) (x : Fin m → Fin d → ℝ)
    (hx : ∀ r : Fin m, ∀ i : Fin d, |x r i| ≤ C) (δ : ℕ) :
    ProbabilityTheory.empiricalRademacherComplexity (layeredNetworkClass d width σ a b δ) x ≤
      (1 / √(m : ℝ)) * (C * (L * b) ^ δ * √(2 * Real.log (2 * (d : ℝ))) +
        L * a * ∑ i ∈ Finset.range δ, (L * b) ^ i) := by
  induction δ with
  | zero => simpa using empiricalRademacherComplexity_signedCoordClass_le hd hm hC x hx
  | succ δ ih =>
    rw [layeredNetworkClass_succ]
    have hstep := empiricalRademacherComplexity_affineProgression_symm (ι := Fin (width δ))
      (σ := σ) hm ha hb hL hσ (neg_image_layeredNetworkClass d width hodd a b δ)
      (nonempty_layeredNetworkClass hd width σ ha hb δ) x
      (bdd_layeredNetworkClass d width hL hσ hodd x hx δ)
    refine hstep.trans ((mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hb)) hL).trans_eq ?_)
    have hsum : (∑ i ∈ Finset.range (δ + 1), (L * b) ^ i) =
        1 + (L * b) * ∑ i ∈ Finset.range δ, (L * b) ^ i := by
      rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
      exact congrArg (1 + ·) (Finset.sum_congr rfl fun i _ ↦ pow_succ' (L * b) i)
    rw [hsum]; ring

/-- Specialization of `empiricalRademacherComplexity_layeredNetworkClass_le` to $1$-Lipschitz odd
activations ($L = 1$). -/
theorem empiricalRademacherComplexity_layeredNetworkClass_one_lipschitz_le {d m : ℕ}
    (hd : 0 < d) (hm : 0 < m) (width : ℕ → ℕ) {σ : ℝ → ℝ} {C a b : ℝ} (hC : 0 ≤ C)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : ∀ u₁ u₂ : ℝ, |σ u₁ - σ u₂| ≤ |u₁ - u₂|)
    (hodd : ∀ u : ℝ, σ (-u) = -σ u) (x : Fin m → Fin d → ℝ)
    (hx : ∀ r : Fin m, ∀ i : Fin d, |x r i| ≤ C) (δ : ℕ) :
    ProbabilityTheory.empiricalRademacherComplexity (layeredNetworkClass d width σ a b δ) x ≤
      (1 / √(m : ℝ)) *
        (C * b ^ δ * √(2 * Real.log (2 * (d : ℝ))) + a * ∑ i ∈ Finset.range δ, b ^ i) := by
  simpa using empiricalRademacherComplexity_layeredNetworkClass_le hd hm width hC ha hb
    zero_le_one (fun u₁ u₂ ↦ by simpa using hσ u₁ u₂) hodd x hx δ

private lemma empiricalRademacherComplexity_fin_eq {α : Type*} {m : ℕ} (ℱ : Set (α → ℝ))
    (x : Fin m → α) : ProbabilityTheory.empiricalRademacherComplexity ℱ x =
      𝔼 ε : Fin m → ℤˣ,
        sSup ((fun f ↦ (m : ℝ)⁻¹ * ∑ r : Fin m, ((ε r : ℤ) : ℝ) * f (x r)) '' ℱ) := by
  have huniv : ∀ (i₁ i₂ : Fintype (Fin m → ℤˣ)),
      @Finset.univ (Fin m → ℤˣ) i₁ = @Finset.univ (Fin m → ℤˣ) i₂ := fun i₁ i₂ ↦ by
    cases Subsingleton.elim i₁ i₂; rfl
  rw [ProbabilityTheory.empiricalRademacherComplexity_def, huniv _ inferInstance, Fintype.card_fin]

private lemma le_empiricalRademacherComplexity_fin_one {α : Type*} {ℱ : Set (α → ℝ)}
    (x : Fin 1 → α) {B M : ℝ} (hbd : ∀ g ∈ ℱ, |g (x 0)| ≤ B)
    (hwit : ∀ u : ℤˣ, ∃ g ∈ ℱ, ((u : ℤ) : ℝ) * g (x 0) = M) :
    M ≤ ProbabilityTheory.empiricalRademacherComplexity ℱ x := by
  rw [empiricalRademacherComplexity_fin_eq]
  let rad (ε : Fin 1 → ℤˣ) (g : α → ℝ) : ℝ :=
    ((1 : ℕ) : ℝ)⁻¹ * ∑ r : Fin 1, ((ε r : ℤ) : ℝ) * g (x r)
  have hBdd (ε : Fin 1 → ℤˣ) : BddAbove (rad ε '' ℱ) := ⟨B, by
    rintro _ ⟨g, hg, rfl⟩; have := abs_le.mp (hbd g hg)
    rcases Int.units_eq_one_or (ε 0) with hε | hε <;>
      · simp only [rad, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, hε, Units.val_one,
          Units.val_neg, Int.cast_one, Int.cast_neg, neg_one_mul]; linarith⟩
  refine (Finset.expect_const (s := (Finset.univ : Finset (Fin 1 → ℤˣ)))
    Finset.univ_nonempty M).symm.le.trans (Finset.expect_le_expect fun ε _ ↦ ?_)
  obtain ⟨g, hg, hval⟩ := hwit (ε 0)
  exact (show rad ε g = M by simpa [rad, Fin.sum_univ_one] using hval) ▸
    le_csSup (hBdd ε) (Set.mem_image_of_mem _ hg)

/-- Genuine counterexample showing that omitting the Lipschitz constant $L$ from the layered
network Rademacher bound fails already at a single affine-activation layer ($\delta = 1$) when
$L > 1$. -/
theorem exists_counterexample_layeredNetwork_missing_lipschitz :
    ∃ (d m : ℕ) (width : ℕ → ℕ) (σ : ℝ → ℝ) (C a b L : ℝ) (x : Fin m → Fin d → ℝ),
      0 < d ∧ 0 < m ∧ 0 < C ∧ 0 < a ∧ 0 < b ∧ 0 < L ∧
      (∀ u₁ u₂ : ℝ, |σ u₁ - σ u₂| ≤ L * |u₁ - u₂|) ∧ (∀ u : ℝ, σ (-u) = -σ u) ∧
      (∀ r : Fin m, ∀ i : Fin d, |x r i| ≤ C) ∧
      (1 / √(m : ℝ)) *
          (C * b ^ 1 * √(2 * Real.log (2 * (d : ℝ))) + a * ∑ i ∈ Finset.range 1, b ^ i) <
        ProbabilityTheory.empiricalRademacherComplexity
          (layeredNetworkClass d width σ a b 1) x := by
  let x₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  refine ⟨1, 1, fun _ ↦ 1, fun u ↦ 4 * u, 1, 1, 1, 4, x₀, Nat.one_pos, Nat.one_pos, zero_lt_one,
    zero_lt_one, zero_lt_one, by norm_num, fun u₁ u₂ ↦ by rw [← mul_sub, abs_mul]; norm_num,
    fun u ↦ by ring, fun _ _ ↦ by norm_num [x₀], ?_⟩
  have hemp : 8 ≤ ProbabilityTheory.empiricalRademacherComplexity
      (layeredNetworkClass 1 (fun _ ↦ 1) (fun u ↦ 4 * u) 1 1 1) x₀ := by
    refine le_empiricalRademacherComplexity_fin_one x₀ (B := 8) ?_ ?_
    · intro g hg
      rw [layeredNetworkClass_succ, layeredNetworkClass_zero,
        ProbabilityTheory.mem_affineActivationClass_iff] at hg
      obtain ⟨v, w, f, hv, hw, hf, rfl⟩ := hg
      have hf0 : |f 0 (x₀ 0)| ≤ 1 := by
        obtain ⟨i, h_eq | h_eq⟩ := mem_signedCoordClass_iff.mp (hf 0) <;>
          · rw [h_eq]; norm_num [x₀]
      have hprod : |w 0 * f 0 (x₀ 0)| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hf0).trans (by simpa using hw)
      dsimp only; rw [Fin.sum_univ_one, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      linarith [abs_add_le v (w 0 * f 0 (x₀ 0))]
    · intro u; let s : ℝ := ((u : ℤ) : ℝ)
      have hs_abs : |s| = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [s]
      have hs_sq : s * s = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [s]
      refine ⟨fun z ↦ 4 * (s + s * z 0), ?_, ?_⟩
      · rw [layeredNetworkClass_succ, layeredNetworkClass_zero,
          ProbabilityTheory.mem_affineActivationClass_iff]
        exact ⟨s, fun _ ↦ s, fun _ z ↦ z 0, hs_abs.le, by simpa using hs_abs.le,
          fun _ ↦ ⟨0, Or.inl rfl⟩, by ext z; simp⟩
      · change s * (4 * (s + s * 1)) = 8; linear_combination 8 * hs_sq
  have hsqrt : √(2 * Real.log 2) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.log_two_lt_d9]⟩
  refine lt_of_lt_of_le ?_ hemp
  simp only [Nat.cast_one, Real.sqrt_one, div_one, mul_one, one_mul, pow_one,
    Finset.sum_range_one, pow_zero]; linarith

/-- Genuine counterexample showing that even for a $1$-Lipschitz odd activation ($\sigma = \sin$),
a feedforward network with one hidden layer plus one output neuron (`layeredNetworkClass ... 2`)
violates the bound when the exponent $\delta$ counts only hidden layers ($\delta = 1$). -/
theorem exists_counterexample_one_hidden_layer_depth :
    ∃ (d m : ℕ) (width : ℕ → ℕ) (σ : ℝ → ℝ) (C a b : ℝ) (x : Fin m → Fin d → ℝ),
      0 < d ∧ 0 < m ∧ 0 < C ∧ 0 < a ∧ 0 < b ∧
      (∀ u₁ u₂ : ℝ, |σ u₁ - σ u₂| ≤ |u₁ - u₂|) ∧ (∀ u : ℝ, σ (-u) = -σ u) ∧
      (∀ r : Fin m, ∀ i : Fin d, |x r i| ≤ C) ∧
      (1 / √(m : ℝ)) *
          (C * b ^ 1 * √(2 * Real.log (2 * (d : ℝ))) + a * ∑ i ∈ Finset.range 1, b ^ i) <
        ProbabilityTheory.empiricalRademacherComplexity
          (layeredNetworkClass d width σ a b 2) x := by
  let x₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1 / 20
  refine ⟨1, 1, fun _ ↦ 1, Real.sin, 1 / 20, 1 / 20, 10, x₀, Nat.one_pos, Nat.one_pos,
    by norm_num, by norm_num, by norm_num, Real.abs_sin_sub_sin_le, Real.sin_neg,
    fun _ _ ↦ by norm_num [x₀], ?_⟩
  have hsin_gt : (1 / 3 : ℝ) < Real.sin (1 / 2) := by
    linarith [Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsin_pos : 0 < Real.sin (1 / 2) := by linarith
  let w_out : ℝ := (Real.pi / 2) / Real.sin (1 / 2)
  have hw_le : |w_out| ≤ 10 := by
    rw [abs_of_pos (div_pos (by positivity) hsin_pos)]
    have hlt : w_out < 6 := (div_lt_iff₀ hsin_pos).mpr (by nlinarith [Real.pi_lt_four])
    linarith
  have hhid : (fun z : Fin 1 → ℝ ↦ Real.sin (10 * z 0)) ∈
      layeredNetworkClass 1 (fun _ ↦ 1) Real.sin (1 / 20) 10 1 := by
    rw [layeredNetworkClass_succ, layeredNetworkClass_zero,
      ProbabilityTheory.mem_affineActivationClass_iff]
    exact ⟨0, fun _ ↦ 10, fun _ z ↦ z 0, by norm_num, by norm_num,
      fun _ ↦ ⟨0, Or.inl rfl⟩, by ext z; simp⟩
  have hemp : 1 ≤ ProbabilityTheory.empiricalRademacherComplexity
      (layeredNetworkClass 1 (fun _ ↦ 1) Real.sin (1 / 20) 10 2) x₀ := by
    refine le_empiricalRademacherComplexity_fin_one x₀ (B := 1) ?_ ?_
    · intro g hg
      rw [layeredNetworkClass_succ, ProbabilityTheory.mem_affineActivationClass_iff] at hg
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hg; exact Real.abs_sin_le_one _
    · intro u; let s : ℝ := ((u : ℤ) : ℝ)
      have hs_abs : |s| = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [s]
      refine ⟨fun z ↦ Real.sin ((s * w_out) * Real.sin (10 * z 0)), ?_, ?_⟩
      · rw [layeredNetworkClass_succ, ProbabilityTheory.mem_affineActivationClass_iff]
        exact ⟨0, fun _ ↦ s * w_out, fun _ z ↦ Real.sin (10 * z 0), by norm_num,
          by simpa [abs_mul, hs_abs] using hw_le, fun _ ↦ hhid, by ext z; simp⟩
      · have harg : w_out * Real.sin (1 / 2) = Real.pi / 2 := div_mul_cancel₀ _ hsin_pos.ne'
        change s * Real.sin ((s * w_out) * Real.sin (10 * (1 / 20 : ℝ))) = 1
        rw [show (10 : ℝ) * (1 / 20 : ℝ) = 1 / 2 by norm_num, mul_assoc, harg]
        rcases Int.units_eq_one_or u with rfl | rfl <;> simp [s, Real.sin_pi_div_two]
  have hsqrt : √(2 * Real.log 2) ≤ 3 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.log_two_lt_d9]⟩
  refine lt_of_lt_of_le ?_ hemp
  simp only [Nat.cast_one, Real.sqrt_one, div_one, mul_one, one_mul, pow_one,
    Finset.sum_range_one, pow_zero]; linarith

/-! ### Sinusoidal Neural Network Embedding and First GTP Rademacher Bound -/

/-- Every $\ell^2$-bounded generalized trigonometric polynomial in `l2BoundedGtpClass Ωpos Btilde`
belongs to the single-hidden-layer sinusoidal network class `sineNeuronClass Ωpos Btilde`. -/
theorem l2BoundedGtpClass_subset_sineNeuronClass {d : ℕ} (Ωpos : Finset (Fin d → ℝ))
    (Btilde : ℝ) : l2BoundedGtpClass Ωpos Btilde ⊆ sineNeuronClass Ωpos Btilde := by
  intro f hf; obtain ⟨a₀, a, b, hnorm, hfEq⟩ := mem_l2BoundedGtpClass_iff.mp hf
  let z (ω : Fin d → ℝ) : ℂ := (b ω : ℂ) + (a ω : ℂ) * Complex.I
  let dCoeff (ω : Fin d → ℝ) : ℝ := ‖z ω‖
  let γ (ω : Fin d → ℝ) : ℝ := if Complex.arg (z ω) = Real.pi then -Real.pi else Complex.arg (z ω)
  have hd_sq (ω : Fin d → ℝ) : dCoeff ω ^ 2 = a ω ^ 2 + b ω ^ 2 := by
    dsimp only [dCoeff, z]; rw [Complex.norm_add_mul_I, Real.sq_sqrt (by positivity), add_comm]
  refine mem_sineNeuronClass_iff.mpr ⟨a₀, dCoeff, id, γ, by simpa [hd_sq] using hnorm,
    fun ω hω i ↦ abs_le_coordMaxFreq hω i, fun ω _ ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [γ]; split_ifs with hpi
    · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
    · exact ⟨(Complex.neg_pi_lt_arg _).le, lt_of_le_of_ne (Complex.arg_le_pi _) hpi⟩
  · rw [hfEq x]; refine congrArg (a₀ / 2 + ·) (Finset.sum_congr rfl fun ω _ ↦ ?_)
    have hcos : Real.cos (γ ω) = Real.cos (Complex.arg (z ω)) := by
      dsimp only [γ]; split_ifs with hpi <;> simp [hpi]
    have hsin : Real.sin (γ ω) = Real.sin (Complex.arg (z ω)) := by
      dsimp only [γ]; split_ifs with hpi <;> simp [hpi]
    have hre : dCoeff ω * Real.cos (Complex.arg (z ω)) = b ω := by
      have h := Complex.norm_mul_cos_arg (z ω); simp [dCoeff, z] at h ⊢
    have him : dCoeff ω * Real.sin (Complex.arg (z ω)) = a ω := by
      have h := Complex.norm_mul_sin_arg (z ω); simp [dCoeff, z] at h ⊢
    rw [id_eq, Real.sin_add, hcos, hsin]
    linear_combination Real.sin (freqDot ω x.1) * hre.symm + Real.cos (freqDot ω x.1) * him.symm

private lemma sum_abs_le_sqrt_card_mul_sqrt_sum_sq {ι : Type*} (s : Finset ι) (v : ι → ℝ) :
    (∑ i ∈ s, |v i|) ≤ √(s.card : ℝ) * √(∑ i ∈ s, v i ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ |v i|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  rw [← Real.sqrt_mul (Nat.cast_nonneg s.card)]; exact Real.le_sqrt_of_sq_le hcs

private lemma bdd_affine_id_of_le_one {α ι : Type*} [Fintype ι] {a b : ℝ} {ℱ₀ : Set (α → ℝ)}
    (h0 : ∀ h ∈ ℱ₀, ∀ x : α, |h x| ≤ 1) {m : ℕ} (z : Fin m → α) :
    ∃ M : ℝ, ∀ g ∈ ProbabilityTheory.affineActivationClass (ι := ι) id a b ℱ₀,
      ∀ r : Fin m, |g (z r)| ≤ M :=
  ⟨a + b, fun _ hg r ↦ by
    obtain ⟨v, w, f, hv, hw, hf, rfl⟩ := ProbabilityTheory.mem_affineActivationClass_iff.mp hg
    exact (abs_add_le _ _).trans ((add_le_add hv ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ (abs_mul _ _).trans_le
        (mul_le_of_le_one_right (abs_nonneg _) (h0 _ (hf j) _))))).trans (add_le_add le_rfl hw))⟩

/-- Explicit empirical Rademacher complexity bound for the single-hidden-layer sinusoidal neural
network class `sineNeuronClass Ωpos Btilde` on $[0, 2\pi)^d$. -/
theorem empiricalRademacherComplexity_sineNeuronClass_le {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (Ωpos : Finset (Fin d → ℝ)) {Btilde : ℝ} (hB : 0 ≤ Btilde)
    (S : Fin m → InputDomain d × ℝ) :
    ProbabilityTheory.empiricalRademacherComplexity (sineNeuronClass Ωpos Btilde) (sampleInputs S) ≤
      (Btilde / √(m : ℝ)) * (1 / 2 + √(Ωpos.card : ℝ) *
        (2 * Real.pi * freqL1Bound Ωpos * √(2 * Real.log (2 * (d : ℝ))) + Real.pi)) := by
  let ℱsin : Set ((Fin d → ℝ) → ℝ) :=
    layeredNetworkClass d (fun _ ↦ d) Real.sin Real.pi (freqL1Bound Ωpos) 1
  let ℱhid : Set (InputDomain d → ℝ) := (fun g (x : InputDomain d) ↦ g x.1) '' ℱsin
  have hℱsin_sym : (-·) '' ℱsin = ℱsin :=
    neg_image_layeredNetworkClass d (fun _ ↦ d) Real.sin_neg Real.pi (freqL1Bound Ωpos) 1
  have hℱhid_sym : (-·) '' ℱhid = ℱhid := by
    let res : ((Fin d → ℝ) → ℝ) → (InputDomain d → ℝ) := fun g x ↦ g x.1
    change (-·) '' (res '' ℱsin) = res '' ℱsin
    rw [← Set.image_comp, show ((-·) ∘ res) = res ∘ (-·) from rfl, Set.image_comp, hℱsin_sym]
  have hℱhid_ne : ℱhid.Nonempty := (nonempty_layeredNetworkClass hd (fun _ ↦ d) Real.sin
    Real.pi_pos.le (freqL1Bound_nonneg Ωpos) 1).image _
  have hℱhid_bdd : ∀ h ∈ ℱhid, ∀ x : InputDomain d, |h x| ≤ 1 := by
    rintro _ ⟨g, hg, rfl⟩ x; dsimp only [ℱsin] at hg
    rw [layeredNetworkClass_succ, ProbabilityTheory.mem_affineActivationClass_iff] at hg
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hg; exact Real.abs_sin_le_one _
  have hsub : sineNeuronClass Ωpos Btilde ⊆ ProbabilityTheory.affineActivationClass (ι := ↥Ωpos)
      id (Btilde / 2) (Btilde * √(Ωpos.card : ℝ)) ℱhid := by
    intro f hf; obtain ⟨d₀, dCoeff, α, γ, hnorm, hα, hγ, hfEq⟩ := mem_sineNeuronClass_iff.mp hf
    have hd₀ : |d₀ / 2| ≤ Btilde / 2 := by
      have habs : |d₀| ≤ Btilde := (Real.sqrt_sq_eq_abs d₀).symm.trans_le ((Real.sqrt_le_sqrt
        ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
          (Real.sqrt_le_iff.mp hnorm).2)).trans_eq (Real.sqrt_sq hB))
      rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right habs zero_le_two
    have hd_sum : (∑ ω : ↥Ωpos, |dCoeff ω.1|) ≤ Btilde * √(Ωpos.card : ℝ) := by
      rw [Finset.univ_eq_attach, Finset.sum_attach Ωpos (fun ω ↦ |dCoeff ω|)]
      exact (sum_abs_le_sqrt_card_mul_sqrt_sum_sq Ωpos dCoeff).trans ((mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg d₀))).trans hnorm)
        (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))
    have hneuron (ω : ↥Ωpos) :
        (fun x : InputDomain d ↦ Real.sin (freqDot (α ω.1) x.1 + γ ω.1)) ∈ ℱhid := by
      refine ⟨fun y : Fin d → ℝ ↦ Real.sin (γ ω.1 + ∑ i : Fin d, α ω.1 i * y i), ?_,
        by ext x; simp [freqDot_def, add_comm]⟩
      dsimp only [ℱsin]; rw [layeredNetworkClass_succ, layeredNetworkClass_zero,
        ProbabilityTheory.mem_affineActivationClass_iff]
      refine ⟨γ ω.1, fun i ↦ α ω.1 i, fun i y ↦ y i,
        abs_le.mpr ⟨(hγ ω.1 ω.2).1, (hγ ω.1 ω.2).2.le⟩, ?_, fun i ↦ ⟨i, Or.inl rfl⟩, rfl⟩
      rw [freqL1Bound_def]; exact Finset.sum_le_sum fun i _ ↦ hα ω.1 ω.2 i
    refine ProbabilityTheory.mem_affineActivationClass_iff.mpr
      ⟨d₀ / 2, fun ω ↦ dCoeff ω.1, fun ω x ↦ Real.sin (freqDot (α ω.1) x.1 + γ ω.1),
        hd₀, hd_sum, hneuron, ?_⟩
    ext x; rw [hfEq x, id_eq, Finset.univ_eq_attach,
      Finset.sum_attach Ωpos (fun ω ↦ dCoeff ω * Real.sin (freqDot (α ω) x.1 + γ ω))]
  have hhid_eq : ProbabilityTheory.empiricalRademacherComplexity ℱhid (sampleInputs S) =
      ProbabilityTheory.empiricalRademacherComplexity ℱsin (fun r ↦ (sampleInputs S r).1) := by
    simp only [ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity]
    congr 1; ext v; simp [ℱhid]
  have hhid_le : ProbabilityTheory.empiricalRademacherComplexity ℱhid (sampleInputs S) ≤
      (1 / √(m : ℝ)) *
        (2 * Real.pi * freqL1Bound Ωpos * √(2 * Real.log (2 * (d : ℝ))) + Real.pi) := by
    rw [hhid_eq]; simpa only [pow_one, Finset.sum_range_one, pow_zero, mul_one] using
      empiricalRademacherComplexity_layeredNetworkClass_one_lipschitz_le hd hm (fun _ ↦ d)
        (by positivity) Real.pi_pos.le (freqL1Bound_nonneg Ωpos) Real.abs_sin_sub_sin_le
        Real.sin_neg (fun r ↦ (sampleInputs S r).1)
        (fun r i ↦ (sampleInputs S r).abs_coord_le_two_pi i) 1
  have hmono := empiricalRademacherComplexity_subset_le hsub (sampleInputs S)
    (bdd_affine_id_of_le_one hℱhid_bdd (sampleInputs S))
  have hprog := empiricalRademacherComplexity_affineProgression_symm (ι := ↥Ωpos) (σ := id)
    (a := Btilde / 2) (b := Btilde * √(Ωpos.card : ℝ)) (L := 1) hm
    (div_nonneg hB zero_le_two) (mul_nonneg hB (Real.sqrt_nonneg _)) zero_le_one
    (fun u₁ u₂ ↦ by simp) hℱhid_sym hℱhid_ne (sampleInputs S)
    ⟨1, fun h hh r ↦ hℱhid_bdd h hh (sampleInputs S r)⟩
  have hmul := mul_le_mul_of_nonneg_left hhid_le (mul_nonneg hB (Real.sqrt_nonneg (Ωpos.card : ℝ)))
  have hrew : (1 : ℝ) * (Btilde / 2 / √(m : ℝ) + Btilde * √(Ωpos.card : ℝ) *
        ((1 / √(m : ℝ)) * (2 * Real.pi * freqL1Bound Ωpos * √(2 * Real.log (2 * (d : ℝ))) +
          Real.pi))) =
      (Btilde / √(m : ℝ)) * (1 / 2 + √(Ωpos.card : ℝ) *
        (2 * Real.pi * freqL1Bound Ωpos * √(2 * Real.log (2 * (d : ℝ))) + Real.pi)) := by ring
  exact hmono.trans (hprog.trans (by linarith))

private lemma expect_rad_linear_sq {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) :
    (𝔼 ε : Fin m → ℤˣ, ((m : ℝ)⁻¹ * ∑ r : Fin m, ((ε r : ℤ) : ℝ) * v r) ^ 2) =
      (m : ℝ)⁻¹ ^ 2 * ∑ r : Fin m, (v r) ^ 2 := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hsign (r s : Fin m) :
      (𝔼 ε : Fin m → ℤˣ, ((ε r : ℤ) : ℝ) * ((ε s : ℤ) : ℝ)) = if r = s then 1 else 0 := by
    split_ifs with hrs
    · subst hrs
      have hsq (ε : Fin m → ℤˣ) : ((ε r : ℤ) : ℝ) * ((ε r : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (ε r) with h | h <;> simp [h]
      simp_rw [hsq]; exact Finset.expect_const Finset.univ_nonempty 1
    · let flip : (Fin m → ℤˣ) ≃ (Fin m → ℤˣ) :=
        ⟨fun ε ↦ Function.update ε r (-ε r), fun ε ↦ Function.update ε r (-ε r),
          fun ε ↦ by ext k; by_cases hk : k = r <;> simp [hk],
          fun ε ↦ by ext k; by_cases hk : k = r <;> simp [hk]⟩
      have hneg : (𝔼 ε : Fin m → ℤˣ, ((ε r : ℤ) : ℝ) * ((ε s : ℤ) : ℝ)) =
          -(𝔼 ε : Fin m → ℤˣ, ((ε r : ℤ) : ℝ) * ((ε s : ℤ) : ℝ)) := by
        rw [← Finset.expect_neg_distrib]; exact (Fintype.expect_equiv flip _ _ fun ε ↦ by
          simp [flip, Function.update_of_ne (Ne.symm hrs)]).symm
      linarith
  have hexp (ε : Fin m → ℤˣ) : ((m : ℝ)⁻¹ * ∑ r : Fin m, ((ε r : ℤ) : ℝ) * v r) ^ 2 =
      (m : ℝ)⁻¹ ^ 2 *
        ∑ r : Fin m, ∑ s : Fin m, v r * v s * (((ε r : ℤ) : ℝ) * ((ε s : ℤ) : ℝ)) := by
    rw [mul_pow, sq (∑ r : Fin m, _), Finset.sum_mul_sum]; exact congrArg ((m : ℝ)⁻¹ ^ 2 * ·)
      (Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring)
  simp_rw [hexp, ← Finset.mul_expect, Finset.expect_sum_comm, ← Finset.mul_expect, hsign]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single r (fun s _ hrs ↦ by simp [Ne.symm hrs]) (by simp)]; simp [sq]

/-- Sharp dimension-free Euclidean empirical Rademacher complexity bound
$\widehat{\mathcal{R}}_{S|_x}(\mathcal{H}_\Omega^{\tilde{B}}) \le \tilde{B} \sqrt{|\Omega| / (2 m)}$
for `l2BoundedGtpClass`. -/
theorem empiricalRademacherComplexity_l2BoundedGtpClass_le_sqrt {d m : ℕ}
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos) (hm : 0 < m) {Btilde : ℝ}
    (hB : 0 ≤ Btilde) (S : Fin m → InputDomain d × ℝ) :
    ProbabilityTheory.empiricalRademacherComplexity (l2BoundedGtpClass Ωpos Btilde)
        (sampleInputs S) ≤ Btilde * √((Ω.card : ℝ) / (2 * (m : ℝ))) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hΩ_pos : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr hHalf.isSymmetricSpectrum.card_pos
  let x := sampleInputs S
  let Φ : Option (↥Ωpos ⊕ ↥Ωpos) → InputDomain d → ℝ
    | none => fun _ ↦ 1 / 2
    | some (Sum.inl ω) => fun y ↦ Real.cos (freqDot ω.1 y.1)
    | some (Sum.inr ω) => fun y ↦ Real.sin (freqDot ω.1 y.1)
  let rad (ε : Fin m → ℤˣ) (f : InputDomain d → ℝ) : ℝ :=
    (m : ℝ)⁻¹ * ∑ r : Fin m, ((ε r : ℤ) : ℝ) * f (x r)
  let Q (ε : Fin m → ℤˣ) : ℝ := ∑ u : Option (↥Ωpos ⊕ ↥Ωpos), (rad ε (Φ u)) ^ 2
  have hQ_nn (ε : Fin m → ℤˣ) : 0 ≤ Q ε := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h0_mem : (0 : InputDomain d → ℝ) ∈ l2BoundedGtpClass Ωpos Btilde :=
    mem_l2BoundedGtpClass_iff.mpr ⟨0, 0, 0, by simpa using hB, fun _ ↦ by simp⟩
  have hpt_sup (ε : Fin m → ℤˣ) :
      sSup (rad ε '' l2BoundedGtpClass Ωpos Btilde) ≤ Btilde * √(Q ε) := by
    refine csSup_le ⟨rad ε 0, Set.mem_image_of_mem _ h0_mem⟩ ?_
    rintro _ ⟨f, hf, rfl⟩; obtain ⟨a₀, a, b, hnorm, hfEq⟩ := mem_l2BoundedGtpClass_iff.mp hf
    let C : Option (↥Ωpos ⊕ ↥Ωpos) → ℝ
      | none => a₀ | some (Sum.inl ω) => a ω.1 | some (Sum.inr ω) => b ω.1
    have hf_sum (y : InputDomain d) : f y = ∑ u : Option (↥Ωpos ⊕ ↥Ωpos), C u * Φ u y := by
      rw [hfEq y]; simp only [Fintype.sum_option, Fintype.sum_sum_type, C, Φ, Finset.univ_eq_attach,
        ← Finset.sum_add_distrib, Finset.sum_attach Ωpos
          (fun ω ↦ a ω * Real.cos (freqDot ω y.1) + b ω * Real.sin (freqDot ω y.1))]; ring
    have hexpand : rad ε f = ∑ u : Option (↥Ωpos ⊕ ↥Ωpos), C u * rad ε (Φ u) := by
      dsimp only [rad]; simp_rw [hf_sum, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hC_sq : (∑ u : Option (↥Ωpos ⊕ ↥Ωpos), C u ^ 2) ≤ Btilde ^ 2 := by
      have hsum : (∑ u : Option (↥Ωpos ⊕ ↥Ωpos), C u ^ 2) =
          a₀ ^ 2 + ∑ ω ∈ Ωpos, (a ω ^ 2 + b ω ^ 2) := by
        simp only [Fintype.sum_option, Fintype.sum_sum_type, C, Finset.univ_eq_attach,
          ← Finset.sum_add_distrib, Finset.sum_attach Ωpos (fun ω ↦ a ω ^ 2 + b ω ^ 2)]
      exact hsum ▸ (Real.sqrt_le_iff.mp hnorm).2
    have hsq_le : (rad ε f) ^ 2 ≤ (Btilde * √(Q ε)) ^ 2 := by
      rw [hexpand, mul_pow, Real.sq_sqrt (hQ_nn ε)]
      exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ C (fun u ↦ rad ε (Φ u))).trans
        (mul_le_mul_of_nonneg_right hC_sq (hQ_nn ε))
    exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le
      ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))))
  have hexp_Q : (𝔼 ε : Fin m → ℤˣ, Q ε) ≤ (Ω.card : ℝ) / (2 * (m : ℝ)) := by
    dsimp only [Q, rad]; rw [Finset.expect_sum_comm]; simp_rw [expect_rad_linear_sq hm]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hpt_r (r : Fin m) : (∑ u : Option (↥Ωpos ⊕ ↥Ωpos), (Φ u (x r)) ^ 2) =
        1 / 4 + (Ωpos.card : ℝ) := by
      simp only [Fintype.sum_option, Fintype.sum_sum_type, Φ, ← Finset.sum_add_distrib,
        Real.cos_sq_add_sin_sq, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      ring
    simp_rw [hpt_r]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcard : (Ω.card : ℝ) = 2 * (Ωpos.card : ℝ) + 1 := by exact_mod_cast hHalf.card_eq
    rw [hcard]; field_simp; linarith
  let R : ℝ := √((Ω.card : ℝ) / (2 * (m : ℝ)))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hamgm (ε : Fin m → ℤˣ) : √(Q ε) ≤ (2 * R)⁻¹ * (Q ε + R ^ 2) := by
    have hexp : 0 ≤ Q ε - 2 * R * √(Q ε) + R ^ 2 := by
      have h0 : 0 ≤ (√(Q ε) - R) ^ 2 := sq_nonneg _
      rw [sub_sq, Real.sq_sqrt (hQ_nn ε)] at h0; linarith
    exact (le_inv_mul_iff₀ (by positivity : 0 < 2 * R)).mpr (by linarith)
  have hexp_sqrt : (𝔼 ε : Fin m → ℤˣ, √(Q ε)) ≤ R := by
    have hle := Finset.expect_le_expect (s := (Finset.univ : Finset (Fin m → ℤˣ)))
      fun ε _ ↦ hamgm ε
    rw [← Finset.mul_expect, Finset.expect_add_distrib,
      Finset.expect_const Finset.univ_nonempty] at hle
    have hR_sq : R ^ 2 = (Ω.card : ℝ) / (2 * (m : ℝ)) := Real.sq_sqrt (by positivity)
    refine hle.trans ((mul_le_mul_of_nonneg_left (add_le_add (hR_sq ▸ hexp_Q) le_rfl)
      (by positivity)).trans_eq ?_)
    have := hR_pos.ne'; field_simp; ring
  rw [empiricalRademacherComplexity_fin_eq]
  have hsup_exp := Finset.expect_le_expect (s := (Finset.univ : Finset (Fin m → ℤˣ)))
    fun ε _ ↦ hpt_sup ε
  rw [← Finset.mul_expect] at hsup_exp
  exact hsup_exp.trans (mul_le_mul_of_nonneg_left hexp_sqrt hB)

/-- Coordinate-frequency Rademacher complexity bound (Version 1) on `l2BoundedGtpClass`:
$\widehat{\mathcal{R}}_{S|_x}(\mathcal{H}_\Omega^{\tilde{B}}) \le \frac{1}{\sqrt{m}}
\max\{K, \tilde{B}\sqrt{|\Omega|}\} \sqrt{\log(2 d)}$. -/
theorem empiricalRademacherComplexity_l2BoundedGtpClass_version1 {d m : ℕ}
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos) (hd : 0 < d) (hm : 0 < m)
    {Btilde : ℝ} (hB : 0 ≤ Btilde) (S : Fin m → InputDomain d × ℝ) :
    ProbabilityTheory.empiricalRademacherComplexity (l2BoundedGtpClass Ωpos Btilde)
        (sampleInputs S) ≤
      (1 / √(m : ℝ)) * max (freqL1Bound Ωpos) (Btilde * √(Ω.card : ℝ)) *
        √(Real.log (2 * (d : ℝ))) := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hlog2 : 1 / 2 ≤ Real.log (2 * (d : ℝ)) :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log zero_lt_two (by linarith))
  have hsqrt_log : 1 / √(2 : ℝ) ≤ √(Real.log (2 * (d : ℝ))) := by
    rw [one_div, ← Real.sqrt_inv]; exact Real.sqrt_le_sqrt (by simpa [one_div] using hlog2)
  refine (empiricalRademacherComplexity_l2BoundedGtpClass_le_sqrt hHalf hm hB S).trans ?_
  have hrew : Btilde * √((Ω.card : ℝ) / (2 * (m : ℝ))) =
      (1 / √(m : ℝ)) * (Btilde * √(Ω.card : ℝ)) * (1 / √(2 : ℝ)) := by
    rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_mul zero_le_two]; ring
  rw [hrew]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hsqrt_log
    (by positivity) (mul_nonneg (by positivity)
      ((by positivity : 0 ≤ Btilde * √(Ω.card : ℝ)).trans (le_max_right _ _)))

/-! ### Trigonometric Monomial Linear Class and Combined GTP Rademacher Bound -/

/-- Auxiliary linear-combination class $\tilde{\mathcal{H}}_\Omega^{\tilde{B}}$ of $|\Omega|$
generalized trigonometric monomials from `trigMonomialClass Ωpos` with Euclidean-bounded bias and
weights $\sqrt{b_0^2 + \sum_j w_j^2} \le \tilde{B}$. -/
def monomialLinearClass {d : ℕ} (Ω Ωpos : Finset (Fin d → ℝ)) (Btilde : ℝ) :
    Set (InputDomain d → ℝ) :=
  {f | ∃ (b₀ : ℝ) (w : Fin Ω.card → ℝ) (h : Fin Ω.card → InputDomain d → ℝ),
    √(b₀ ^ 2 + ∑ j : Fin Ω.card, w j ^ 2) ≤ Btilde ∧
    (∀ j : Fin Ω.card, h j ∈ trigMonomialClass Ωpos) ∧
    ∀ x : InputDomain d, f x = b₀ + ∑ j : Fin Ω.card, w j * h j x}
/-- Definitional expansion of `monomialLinearClass`. -/
theorem monomialLinearClass_def {d : ℕ} (Ω Ωpos : Finset (Fin d → ℝ)) (Btilde : ℝ) :
    monomialLinearClass Ω Ωpos Btilde =
      {f | ∃ (b₀ : ℝ) (w : Fin Ω.card → ℝ) (h : Fin Ω.card → InputDomain d → ℝ),
        √(b₀ ^ 2 + ∑ j : Fin Ω.card, w j ^ 2) ≤ Btilde ∧
        (∀ j : Fin Ω.card, h j ∈ trigMonomialClass Ωpos) ∧
        ∀ x : InputDomain d, f x = b₀ + ∑ j : Fin Ω.card, w j * h j x} := by rfl
/-- Membership characterization for `monomialLinearClass`. -/
@[simp] theorem mem_monomialLinearClass_iff {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)} {Btilde : ℝ}
    {f : InputDomain d → ℝ} :
    f ∈ monomialLinearClass Ω Ωpos Btilde ↔
      ∃ (b₀ : ℝ) (w : Fin Ω.card → ℝ) (h : Fin Ω.card → InputDomain d → ℝ),
        √(b₀ ^ 2 + ∑ j : Fin Ω.card, w j ^ 2) ≤ Btilde ∧
        (∀ j : Fin Ω.card, h j ∈ trigMonomialClass Ωpos) ∧
        ∀ x : InputDomain d, f x = b₀ + ∑ j : Fin Ω.card, w j * h j x := by rfl

private noncomputable def halfSpectrumSlotEquiv {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) : Option (↥Ωpos ⊕ ↥Ωpos) ≃ Fin Ω.card :=
  (Fintype.equivFin (Option (↥Ωpos ⊕ ↥Ωpos))).trans (finCongr (by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_coe, hHalf.card_eq]; omega))

private lemma exists_trigMonomial_decomp {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) (a b : (Fin d → ℝ) → ℝ) :
    ∃ (w : Fin Ω.card → ℝ) (h : Fin Ω.card → InputDomain d → ℝ),
      (∀ j : Fin Ω.card, h j ∈ trigMonomialClass Ωpos) ∧
      (∑ j : Fin Ω.card, w j ^ 2) = ∑ ω ∈ Ωpos, (a ω ^ 2 + b ω ^ 2) ∧
      (∑ j : Fin Ω.card, |w j|) = ∑ ω ∈ Ωpos, (|a ω| + |b ω|) ∧
      ∀ x : InputDomain d, ∑ j : Fin Ω.card, w j * h j x =
        ∑ ω ∈ Ωpos, (a ω * Real.cos (freqDot ω x.1) + b ω * Real.sin (freqDot ω x.1)) := by
  let e := halfSpectrumSlotEquiv hHalf
  let W : Option (↥Ωpos ⊕ ↥Ωpos) → ℝ
    | none => 0 | some (Sum.inl ω) => a ω.1 | some (Sum.inr ω) => b ω.1
  let H : Option (↥Ωpos ⊕ ↥Ωpos) → InputDomain d → ℝ
    | none => 0
    | some (Sum.inl ω) => fun x ↦ Real.cos (freqDot ω.1 x.1)
    | some (Sum.inr ω) => fun x ↦ Real.sin (freqDot ω.1 x.1)
  refine ⟨fun j ↦ W (e.symm j), fun j ↦ H (e.symm j), fun j ↦ ?_, ?_, ?_, fun x ↦ ?_⟩
  · dsimp only; rcases e.symm j with _ | (ω | ω)
    · exact zero_mem_trigMonomialClass Ωpos
    · exact cos_mem_trigMonomialClass ω.2
    · exact sin_mem_trigMonomialClass ω.2
  · rw [Equiv.sum_comp e.symm (fun u ↦ W u ^ 2)]
    simp only [Fintype.sum_option, Fintype.sum_sum_type, W, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add, Finset.univ_eq_attach, ← Finset.sum_add_distrib,
      Finset.sum_attach Ωpos (fun ω ↦ a ω ^ 2 + b ω ^ 2)]
  · rw [Equiv.sum_comp e.symm (fun u ↦ |W u|)]
    simp only [Fintype.sum_option, Fintype.sum_sum_type, W, abs_zero, zero_add,
      Finset.univ_eq_attach, ← Finset.sum_add_distrib,
      Finset.sum_attach Ωpos (fun ω ↦ |a ω| + |b ω|)]
  · rw [Equiv.sum_comp e.symm (fun u ↦ W u * H u x)]
    simp only [Fintype.sum_option, Fintype.sum_sum_type, W, H, zero_mul, zero_add,
      Finset.univ_eq_attach, ← Finset.sum_add_distrib, Finset.sum_attach Ωpos
        (fun ω ↦ a ω * Real.cos (freqDot ω x.1) + b ω * Real.sin (freqDot ω x.1))]

/-- Inclusion $\mathcal{H}_\Omega^{\tilde{B}} \subseteq \tilde{\mathcal{H}}_\Omega^{\tilde{B}}$ of
`l2BoundedGtpClass` into `monomialLinearClass` over any half-spectrum. -/
theorem l2BoundedGtpClass_subset_monomialLinearClass {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) (Btilde : ℝ) :
    l2BoundedGtpClass Ωpos Btilde ⊆ monomialLinearClass Ω Ωpos Btilde := by
  intro f hf; obtain ⟨a₀, a, b, hnorm, hfEq⟩ := mem_l2BoundedGtpClass_iff.mp hf
  obtain ⟨w, h, hh, hw_sq, _, hsum⟩ := exists_trigMonomial_decomp hHalf a b
  refine mem_monomialLinearClass_iff.mpr ⟨a₀ / 2, w, h, ?_, hh, fun x ↦ by rw [hfEq x, hsum x]⟩
  exact (Real.sqrt_le_sqrt (by rw [hw_sq]; exact add_le_add (by nlinarith) le_rfl)).trans hnorm

private lemma abs_trigMonomialClass_le_one {d : ℕ} {Ωpos : Finset (Fin d → ℝ)}
    {h : InputDomain d → ℝ} (hh : h ∈ trigMonomialClass Ωpos) (x : InputDomain d) : |h x| ≤ 1 := by
  rcases mem_trigMonomialClass_iff.mp hh with (rfl | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
  · simp
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

/-- Massart empirical Rademacher complexity bound for the finite trigonometric monomial class
`trigMonomialClass Ωpos`: $\widehat{\mathcal{R}}_{S|_x}(\mathcal{M}_\Omega) \le
\sqrt{2 \log |\Omega|} / \sqrt{m}$. -/
theorem empiricalRademacherComplexity_trigMonomialClass_le {d m : ℕ}
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos) (hm : 0 < m)
    (S : Fin m → InputDomain d × ℝ) :
    ProbabilityTheory.empiricalRademacherComplexity (trigMonomialClass Ωpos) (sampleInputs S) ≤
      √(2 * Real.log (Ω.card : ℝ)) / √(m : ℝ) := by
  classical
  let x := sampleInputs S
  let Acos : Finset (Fin m → ℝ) := Ωpos.image (fun ω r ↦ Real.cos (freqDot ω (x r).1))
  let Asin : Finset (Fin m → ℝ) := Ωpos.image (fun ω r ↦ Real.sin (freqDot ω (x r).1))
  let A0 : Finset (Fin m → ℝ) := {0}
  let A : Finset (Fin m → ℝ) := A0 ∪ Acos ∪ Asin
  have hA_ne : A.Nonempty :=
    ⟨0, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 0))⟩
  have hA_eq : ((fun h r ↦ h (x r)) '' trigMonomialClass Ωpos) = (A : Set (Fin m → ℝ)) := by
    ext v; simp only [Set.mem_image, mem_trigMonomialClass_iff, A, A0, Acos, Asin,
      Finset.coe_union, Finset.coe_singleton, Finset.coe_image, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_image]
    exact ⟨by rintro ⟨_, (rfl | ⟨ω, hω, rfl⟩) | ⟨ω, hω, rfl⟩, rfl⟩
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr ⟨ω, hω, rfl⟩)
              · exact Or.inr ⟨ω, hω, rfl⟩,
      by rintro ((rfl | ⟨ω, hω, rfl⟩) | ⟨ω, hω, rfl⟩)
         · exact ⟨0, Or.inl (Or.inl rfl), rfl⟩
         · exact ⟨fun y ↦ Real.cos (freqDot ω y.1), Or.inl (Or.inr ⟨ω, hω, rfl⟩), rfl⟩
         · exact ⟨fun y ↦ Real.sin (freqDot ω y.1), Or.inr ⟨ω, hω, rfl⟩, rfl⟩⟩
  have hA_card : (A.card : ℝ) ≤ (Ω.card : ℝ) := by
    have hcard := hHalf.card_eq
    have hnat : A.card ≤ Ω.card := calc
      A.card ≤ (A0 ∪ Acos).card + Asin.card := Finset.card_union_le _ _
      _ ≤ (A0.card + Acos.card) + Asin.card := add_le_add (Finset.card_union_le _ _) le_rfl
      _ ≤ (1 + Ωpos.card) + Ωpos.card := add_le_add
          (add_le_add (Finset.card_singleton (0 : Fin m → ℝ)).le Finset.card_image_le)
          Finset.card_image_le
      _ = Ω.card := by omega
    exact_mod_cast hnat
  have hA_ball : ∀ v ∈ A, √(∑ r : Fin m, (v r) ^ 2) ≤ √(m : ℝ) := fun v hv ↦ by
    obtain ⟨h, hh, rfl⟩ : v ∈ ((fun h r ↦ h (x r)) '' trigMonomialClass Ωpos) :=
      hA_eq.symm ▸ (hv : v ∈ (A : Set (Fin m → ℝ)))
    refine Real.sqrt_le_sqrt ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun r _ ↦ ?_).trans_eq
      (by simp))
    have := abs_trigMonomialClass_le_one hh (x r)
    exact (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) this 2).trans_eq (one_pow 2))
  rw [ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity, hA_eq]
  have hmass := rademacherComplexity_finset_euclideanBall_le hm A hA_ne (Real.sqrt_nonneg _) hA_ball
  have hsqrt : √(2 * Real.log (A.card : ℝ)) ≤ √(2 * Real.log (Ω.card : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (Real.log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr hA_ne)) hA_card) zero_le_two)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact hmass.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)) hm_pos.le).trans_eq
    (by rw [mul_div_right_comm, sqrt_div_self_eq_one_div_sqrt hm_pos, one_div_mul_eq_div]))

private lemma empiricalRademacherComplexity_sub_affine_trigMonomial_le {d m : ℕ}
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos) (hm : 0 < m)
    {Btilde bWeight : ℝ} (hB : 0 ≤ Btilde) (hbW : 0 ≤ bWeight) {ℱ : Set (InputDomain d → ℝ)}
    (hsub : ℱ ⊆ ProbabilityTheory.affineActivationClass (ι := Fin Ω.card) id Btilde bWeight
      (trigMonomialClass Ωpos)) (S : Fin m → InputDomain d × ℝ) :
    ProbabilityTheory.empiricalRademacherComplexity ℱ (sampleInputs S) ≤
      Btilde / √(m : ℝ) + 2 * bWeight * (√(2 * Real.log (Ω.card : ℝ)) / √(m : ℝ)) := by
  have hmono := empiricalRademacherComplexity_subset_le hsub (sampleInputs S)
    (bdd_affine_id_of_le_one (fun _ ↦ abs_trigMonomialClass_le_one) (sampleInputs S))
  have hprog := empiricalRademacherComplexity_affineProgression (ι := Fin Ω.card) (σ := id)
    (a := Btilde) (b := bWeight) (L := 1) hm hB hbW zero_le_one (fun u₁ u₂ ↦ by simp)
    (zero_mem_trigMonomialClass Ωpos) (sampleInputs S)
    ⟨1, fun _ hh r ↦ abs_trigMonomialClass_le_one hh (sampleInputs S r)⟩
  have hmul := mul_le_mul_of_nonneg_left
    (empiricalRademacherComplexity_trigMonomialClass_le hHalf hm S)
    (by positivity : 0 ≤ 2 * bWeight)
  exact hmono.trans (hprog.trans (by linarith))

private lemma monomialLinearClass_subset_affine {d : ℕ} (Ω Ωpos : Finset (Fin d → ℝ))
    {Btilde : ℝ} (hB : 0 ≤ Btilde) : monomialLinearClass Ω Ωpos Btilde ⊆
      ProbabilityTheory.affineActivationClass (ι := Fin Ω.card) id Btilde
        (Btilde * √(Ω.card : ℝ)) (trigMonomialClass Ωpos) := by
  intro f hf; obtain ⟨b₀, w, h, hnorm, hh, hfEq⟩ := mem_monomialLinearClass_iff.mp hf
  have hb₀ : |b₀| ≤ Btilde := (Real.sqrt_sq_eq_abs b₀).symm.trans_le ((Real.sqrt_le_sqrt
    ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
      (Real.sqrt_le_iff.mp hnorm).2)).trans_eq (Real.sqrt_sq hB))
  have hw_sum : (∑ j : Fin Ω.card, |w j|) ≤ Btilde * √(Ω.card : ℝ) := by
    have hcs := sum_abs_le_sqrt_card_mul_sqrt_sum_sq (Finset.univ : Finset (Fin Ω.card)) w
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    exact hcs.trans ((mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg b₀))).trans hnorm)
      (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))
  exact ProbabilityTheory.mem_affineActivationClass_iff.mpr ⟨b₀, w, h, hb₀, hw_sum, hh, funext hfEq⟩

/-- Empirical Rademacher complexity bound for the trigonometric monomial linear class
`monomialLinearClass Ω Ωpos Btilde`. -/
theorem empiricalRademacherComplexity_monomialLinearClass_le {d m : ℕ}
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos) (hm : 0 < m) {Btilde : ℝ}
    (hB : 0 ≤ Btilde) (S : Fin m → InputDomain d × ℝ) :
    ProbabilityTheory.empiricalRademacherComplexity (monomialLinearClass Ω Ωpos Btilde)
        (sampleInputs S) ≤
      (Btilde / √(m : ℝ)) * (1 + 2 * √(2 : ℝ) * √((Ω.card : ℝ) * Real.log (Ω.card : ℝ))) := by
  have hle := empiricalRademacherComplexity_sub_affine_trigMonomial_le hHalf hm hB
    (by positivity) (monomialLinearClass_subset_affine Ω Ωpos hB) S
  have hsqrt_prod : √(Ω.card : ℝ) * √(2 * Real.log (Ω.card : ℝ)) =
      √(2 : ℝ) * √((Ω.card : ℝ) * Real.log (Ω.card : ℝ)) := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul (Nat.cast_nonneg _)]; ring
  refine hle.trans_eq ?_
  calc Btilde / √(m : ℝ) +
        2 * (Btilde * √(Ω.card : ℝ)) * (√(2 * Real.log (Ω.card : ℝ)) / √(m : ℝ))
      = (Btilde / √(m : ℝ)) * (1 + 2 * (√(Ω.card : ℝ) * √(2 * Real.log (Ω.card : ℝ)))) := by ring
    _ = (Btilde / √(m : ℝ)) *
          (1 + 2 * √(2 : ℝ) * √((Ω.card : ℝ) * Real.log (Ω.card : ℝ))) := by rw [hsqrt_prod]; ring

/-- Spectrum-cardinality empirical Rademacher complexity bound (Version 2) on
`l2BoundedGtpClass`. -/
theorem empiricalRademacherComplexity_l2BoundedGtpClass_version2 {d m : ℕ}
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos) (hm : 0 < m) {Btilde : ℝ}
    (hB : 0 ≤ Btilde) (S : Fin m → InputDomain d × ℝ) :
    ProbabilityTheory.empiricalRademacherComplexity (l2BoundedGtpClass Ωpos Btilde)
        (sampleInputs S) ≤
      (Btilde / √(m : ℝ)) * (1 + 2 * √(2 : ℝ) * √((Ω.card : ℝ) * Real.log (Ω.card : ℝ))) := by
  obtain ⟨M, hM⟩ := bdd_affine_id_of_le_one (ι := Fin Ω.card) (a := Btilde)
    (b := Btilde * √(Ω.card : ℝ)) (fun _ ↦ abs_trigMonomialClass_le_one) (sampleInputs S)
  exact (empiricalRademacherComplexity_subset_le
    (l2BoundedGtpClass_subset_monomialLinearClass hHalf Btilde) (sampleInputs S)
    ⟨M, fun g hg ↦ hM g (monomialLinearClass_subset_affine Ω Ωpos hB hg)⟩).trans
    (empiricalRademacherComplexity_monomialLinearClass_le hHalf hm hB S)

/-- Combined empirical Rademacher complexity bound on `l2BoundedGtpClass` taking the minimum of
the coordinate-frequency bound and the spectrum-cardinality bound. -/
theorem empiricalRademacherComplexity_l2BoundedGtpClass_le_min {d m : ℕ}
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos) (hd : 0 < d) (hm : 0 < m)
    {Btilde : ℝ} (hB : 0 ≤ Btilde) (S : Fin m → InputDomain d × ℝ) :
    ProbabilityTheory.empiricalRademacherComplexity (l2BoundedGtpClass Ωpos Btilde)
        (sampleInputs S) ≤
      min ((1 / √(m : ℝ)) * max (freqL1Bound Ωpos) (Btilde * √(Ω.card : ℝ)) *
          √(Real.log (2 * (d : ℝ))))
        ((Btilde / √(m : ℝ)) * (1 + 2 * √(2 : ℝ) * √((Ω.card : ℝ) * Real.log (Ω.card : ℝ)))) :=
  le_min (empiricalRademacherComplexity_l2BoundedGtpClass_version1 hHalf hd hm hB S)
    (empiricalRademacherComplexity_l2BoundedGtpClass_version2 hHalf hm hB S)

/-! ### Hölder $\ell^p$ Coefficient Bounds, PAC Generalization, and Sample Complexity -/

/-- Hölder inequality relating the $\ell^1$ and $\ell^p$ Fourier coefficient norms of a real GTP
over any half-spectrum for $1 \le p \le \infty$:
$\|(a_0, a, b)\|_1 \le |\Omega|^{1 - 1 / p} \|(a_0, a, b)\|_p$. -/
theorem gtpCoeffL1Norm_le_mul_gtpCoeffLpNorm {d : ℕ} {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) (a₀ : ℝ) (a b : (Fin d → ℝ) → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    gtpCoeffL1Norm Ωpos a₀ a b ≤
      (Ω.card : ℝ) ^ (1 - 1 / p.toReal) * gtpCoeffLpNorm Ωpos a₀ a b p := by
  have hcard : (Ω.card : ℝ) = 2 * (Ωpos.card : ℝ) + 1 := by exact_mod_cast hHalf.card_eq
  rcases eq_or_lt_of_le hp with rfl | hp_gt1
  · simp
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simp only [ENNReal.toReal_top, div_zero, sub_zero, Real.rpow_one, gtpCoeffLpNorm_top,
      gtpCoeffL1Norm_apply]
    split_ifs with hne
    · let M : ℝ := max |a₀| (Ωpos.sup' hne (fun ω ↦ max |a ω| |b ω|))
      have hab : ∀ ω ∈ Ωpos, |a ω| + |b ω| ≤ 2 * M := fun ω hω ↦ by
        have hsup : max |a ω| |b ω| ≤ M :=
          (Finset.le_sup' (fun ν : Fin d → ℝ ↦ max |a ν| |b ν|) hω).trans (le_max_right _ _)
        linarith [le_max_left |a ω| |b ω|, le_max_right |a ω| |b ω|]
      exact (add_le_add (le_max_left _ _) (Finset.sum_le_sum hab)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hcard ⊢; simp [hcard]
  · have hp0 : p ≠ 0 := (zero_lt_one.trans hp_gt1).ne'
    have hpr_gt1 : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp_gt1
    let pr : ℝ := p.toReal
    let qr : ℝ := pr / (pr - 1)
    have hpr_ne : pr ≠ 0 := (zero_lt_one.trans hpr_gt1).ne'
    have hsub_ne : pr - 1 ≠ 0 := (sub_pos.mpr hpr_gt1).ne'
    have hpq : pr.HolderConjugate qr := by
      rw [Real.holderConjugate_iff]; refine ⟨hpr_gt1, ?_⟩; dsimp only [qr]; field_simp; ring
    let F : Option (↥Ωpos ⊕ ↥Ωpos) → ℝ
      | none => |a₀| | some (Sum.inl ω) => |a ω.1| | some (Sum.inr ω) => |b ω.1|
    have hF_nn : ∀ u ∈ (Finset.univ : Finset (Option (↥Ωpos ⊕ ↥Ωpos))), 0 ≤ F u := by
      rintro (_ | (_ | _)) _ <;> exact abs_nonneg _
    have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg
      (s := (Finset.univ : Finset (Option (↥Ωpos ⊕ ↥Ωpos)))) hpq hF_nn (fun _ _ ↦ zero_le_one)
    have hsum1 : (∑ u : Option (↥Ωpos ⊕ ↥Ωpos), F u * 1) = gtpCoeffL1Norm Ωpos a₀ a b := by
      simp only [mul_one, Fintype.sum_option, Fintype.sum_sum_type, F, Finset.univ_eq_attach,
        ← Finset.sum_add_distrib, Finset.sum_attach Ωpos (fun ω ↦ |a ω| + |b ω|),
        gtpCoeffL1Norm_apply]
    have hsump : (∑ u : Option (↥Ωpos ⊕ ↥Ωpos), F u ^ pr) ^ (1 / pr) =
        gtpCoeffLpNorm Ωpos a₀ a b p := by
      rw [gtpCoeffLpNorm_of_ne Ωpos a₀ a b hp0 hpt]; congr 1
      simp only [Fintype.sum_option, Fintype.sum_sum_type, F, Finset.univ_eq_attach,
        ← Finset.sum_add_distrib, Finset.sum_attach Ωpos (fun ω ↦ |a ω| ^ pr + |b ω| ^ pr), pr]
    have hsumq : (∑ _u : Option (↥Ωpos ⊕ ↥Ωpos), (1 : ℝ) ^ qr) ^ (1 / qr) =
        (Ω.card : ℝ) ^ (1 - 1 / p.toReal) := by
      have hexp : 1 / qr = 1 - 1 / pr := by dsimp only [qr]; field_simp
      rw [Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hexp]
      congr 1; simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_coe]
      push_cast; linarith
    rw [hsum1, hsump, hsumq, mul_comm] at hhold; exact hhold

/-- Reformulation of `gtpCoeffL1Norm_le_mul_gtpCoeffLpNorm` in terms of an explicit extended-real
Hölder conjugate exponent $q \in [1, \infty]$ satisfying $1 / p + 1 / q = 1$. -/
theorem gtpCoeffL1Norm_le_mul_gtpCoeffLpNorm_of_holderConjugate {d : ℕ}
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos) (a₀ : ℝ)
    (a b : (Fin d → ℝ) → ℝ) {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) :
    gtpCoeffL1Norm Ωpos a₀ a b ≤
      (Ω.card : ℝ) ^ (1 / q.toReal) * gtpCoeffLpNorm Ωpos a₀ a b p := by
  have _ : p.HolderConjugate q := hpq
  have hinv : p⁻¹ + q⁻¹ = 1 := ENNReal.holderConjugate_iff.mp hpq
  have hp0 : p ≠ 0 := ENNReal.HolderConjugate.ne_zero p q
  have hq0 : q ≠ 0 := by intro h0; simp [h0] at hinv
  have hreal : (p⁻¹ + q⁻¹).toReal = (1 : ℝ≥0∞).toReal := congrArg ENNReal.toReal hinv
  rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at hreal
  have hconj : 1 / q.toReal = 1 - 1 / p.toReal := by simp only [one_div]; linarith
  rw [hconj]; exact gtpCoeffL1Norm_le_mul_gtpCoeffLpNorm hHalf a₀ a b
    (ENNReal.HolderConjugate.one_le p q)

private lemma abs_a0_le_gtpCoeffLpNorm {d : ℕ} (Ωpos : Finset (Fin d → ℝ)) (a₀ : ℝ)
    (a b : (Fin d → ℝ) → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    |a₀| ≤ gtpCoeffLpNorm Ωpos a₀ a b p := by
  rcases eq_or_ne p ⊤ with rfl | hpt
  · rw [gtpCoeffLpNorm_top]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hpr_pos : 0 < p.toReal := zero_lt_one.trans_le (by simpa using ENNReal.toReal_mono hpt hp)
    rw [gtpCoeffLpNorm_of_ne Ωpos a₀ a b hp0 hpt]
    have hle : |a₀| ^ p.toReal ≤
        |a₀| ^ p.toReal + ∑ ω ∈ Ωpos, (|a ω| ^ p.toReal + |b ω| ^ p.toReal) :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
        add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
    calc |a₀| = (|a₀| ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul (abs_nonneg a₀), mul_one_div_cancel hpr_pos.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hle (by positivity)

/-- Empirical Rademacher complexity bound for the general $\ell^p$-bounded GTP class
`lpBoundedGtpClass Ωpos Btilde p` ($1 \le p \le \infty$):
$\widehat{\mathcal{R}}_{S|_x}(\mathcal{H}_\Omega^{\tilde{B}, p}) \le \frac{\tilde{B}}{\sqrt{m}}
\bigl(1 + 2 |\Omega|^{1 - 1 / p} \sqrt{2 \log |\Omega|}\bigr)$. -/
theorem empiricalRademacherComplexity_lpBoundedGtpClass_le {d m : ℕ}
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos) (hm : 0 < m) {Btilde : ℝ}
    (hB : 0 ≤ Btilde) {p : ℝ≥0∞} (hp : 1 ≤ p) (S : Fin m → InputDomain d × ℝ) :
    ProbabilityTheory.empiricalRademacherComplexity (lpBoundedGtpClass Ωpos Btilde p)
        (sampleInputs S) ≤
      (Btilde / √(m : ℝ)) *
        (1 + 2 * (Ω.card : ℝ) ^ (1 - 1 / p.toReal) * √(2 * Real.log (Ω.card : ℝ))) := by
  let bWeight : ℝ := Btilde * (Ω.card : ℝ) ^ (1 - 1 / p.toReal)
  have hsub : lpBoundedGtpClass Ωpos Btilde p ⊆ ProbabilityTheory.affineActivationClass
      (ι := Fin Ω.card) id Btilde bWeight (trigMonomialClass Ωpos) := by
    intro f hf; obtain ⟨a₀, a, b, hnorm, hfEq⟩ := mem_lpBoundedGtpClass_iff.mp hf
    obtain ⟨w, h, hh, _, hw_abs, hsum⟩ := exists_trigMonomial_decomp hHalf a b
    have hb₀ : |a₀ / 2| ≤ Btilde := by
      have ha₀ := (abs_a0_le_gtpCoeffLpNorm Ωpos a₀ a b hp).trans hnorm
      rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; linarith
    have hw : (∑ j : Fin Ω.card, |w j|) ≤ bWeight := by
      have hl1 : ∑ ω ∈ Ωpos, (|a ω| + |b ω|) ≤ gtpCoeffL1Norm Ωpos a₀ a b := by
        rw [gtpCoeffL1Norm_apply]; linarith [abs_nonneg a₀]
      exact (hw_abs.trans_le hl1).trans ((gtpCoeffL1Norm_le_mul_gtpCoeffLpNorm hHalf a₀ a b
        hp).trans ((mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg (Nat.cast_nonneg _)
          _)).trans_eq (mul_comm _ _)))
    exact ProbabilityTheory.mem_affineActivationClass_iff.mpr
      ⟨a₀ / 2, w, h, hb₀, hw, hh, funext fun x ↦ by rw [hfEq x, id_eq, hsum x]⟩
  exact (empiricalRademacherComplexity_sub_affine_trigMonomial_le hHalf hm hB
    (mul_nonneg hB (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hsub S).trans_eq (by ring)

/-- Pointwise separability (`HasCountablePointwiseDense`) of the loss class associated with
`lpBoundedGtpClass Ωpos Btilde p` for any Lipschitz loss function $\ell$. -/
theorem hasCountablePointwiseDense_lossClass_lpBoundedGtpClass {d : ℕ}
    (Ωpos : Finset (Fin d → ℝ)) (Btilde : ℝ) (p : ℝ≥0∞) {ℓ : ℝ → ℝ → ℝ} {L : ℝ}
    (hℓ_lip : ∀ y u₁ u₂ : ℝ, |ℓ y u₁ - ℓ y u₂| ≤ L * |u₁ - u₂|) :
    ProbabilityTheory.HasCountablePointwiseDense
      (lossClass ℓ (lpBoundedGtpClass Ωpos Btilde p)) := by
  let Θ := ℝ × (↥Ωpos → ℝ) × (↥Ωpos → ℝ)
  let Φ (θ : Θ) (z : InputDomain d × ℝ) : ℝ := ℓ z.2 (θ.1 / 2 + ∑ ω : ↥Ωpos,
    (θ.2.1 ω * Real.cos (freqDot ω.1 z.1.1) + θ.2.2 ω * Real.sin (freqDot ω.1 z.1.1)))
  let T : Set Θ := {θ : Θ | ∃ (a b : (Fin d → ℝ) → ℝ),
    (∀ ω : ↥Ωpos, a ω.1 = θ.2.1 ω ∧ b ω.1 = θ.2.2 ω) ∧ gtpCoeffLpNorm Ωpos θ.1 a b p ≤ Btilde}
  have hcont_ℓ (y : ℝ) : Continuous (ℓ y) := Metric.continuous_iff.mpr fun u ε hε ↦ by
    let K : ℝ := max L 0 + 1
    have hK_pos : 0 < K := by positivity
    refine ⟨ε / K, div_pos hε hK_pos, fun u' hu' ↦ ?_⟩; rw [Real.dist_eq] at hu' ⊢
    exact ((hℓ_lip y u' u).trans (mul_le_mul_of_nonneg_right
      ((le_max_left L 0).trans (by linarith)) (abs_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_left hu' hK_pos).trans_eq (mul_div_cancel₀ ε hK_pos.ne'))
  have hcont_Φ (z : InputDomain d × ℝ) : Continuous (fun θ : Θ ↦ Φ θ z) := by
    have hEq : (fun θ : Θ ↦ ∑ ω : ↥Ωpos,
        (θ.2.1 ω * Real.cos (freqDot ω.1 z.1.1) + θ.2.2 ω * Real.sin (freqDot ω.1 z.1.1))) =
        ∑ ω : ↥Ωpos, fun θ : Θ ↦
          θ.2.1 ω * Real.cos (freqDot ω.1 z.1.1) + θ.2.2 ω * Real.sin (freqDot ω.1 z.1.1) := by
      ext θ; simp
    refine (hcont_ℓ z.2).comp ((continuous_fst.div_const 2).add (hEq ▸ ?_))
    exact Finset.sum_induction _ Continuous (fun _ _ h₁ h₂ ↦ h₁.add h₂) continuous_zero fun ω _ ↦
      (((continuous_apply ω).comp (continuous_fst.comp continuous_snd)).mul continuous_const).add
      (((continuous_apply ω).comp (continuous_snd.comp continuous_snd)).mul continuous_const)
  have himg : Φ '' T = lossClass ℓ (lpBoundedGtpClass Ωpos Btilde p) := by
    ext g; simp only [Set.mem_image, mem_lossClass_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨θ, ⟨a, b, hab, hnorm⟩, rfl⟩
      refine ⟨fun x ↦ realGtp Ωpos θ.1 a b x.1,
        by rw [lpBoundedGtpClass_def]; exact ⟨θ.1, a, b, hnorm, fun _ ↦ rfl⟩, ?_⟩
      ext z; dsimp only [Φ]; rw [realGtp_apply]; congr 2
      rw [← Finset.sum_attach Ωpos
        (fun ω ↦ a ω * Real.cos (freqDot ω z.1.1) + b ω * Real.sin (freqDot ω z.1.1)),
        Finset.univ_eq_attach]
      exact Finset.sum_congr rfl fun ω _ ↦ by rw [(hab ω).1, (hab ω).2]
    · rintro ⟨f, hf, rfl⟩; obtain ⟨a₀, a, b, hnorm, hfEq⟩ := mem_lpBoundedGtpClass_iff.mp hf
      refine ⟨(a₀, fun ω ↦ a ω.1, fun ω ↦ b ω.1), ⟨a, b, fun _ ↦ ⟨rfl, rfl⟩, hnorm⟩, ?_⟩
      ext z; dsimp only [Φ]; rw [hfEq z.1]; congr 2
      rw [Finset.univ_eq_attach, Finset.sum_attach Ωpos
        (fun ω ↦ a ω * Real.cos (freqDot ω z.1.1) + b ω * Real.sin (freqDot ω z.1.1))]
  rw [← himg]; exact ProbabilityTheory.hasCountablePointwiseDense_image_of_continuous T Φ hcont_Φ

/-- Pointwise separability (`HasCountablePointwiseDense`) of the loss class associated with
`l2BoundedGtpClass Ωpos Btilde` for any bounded Lipschitz loss. -/
theorem hasCountablePointwiseDense_lossClass_l2BoundedGtpClass {d : ℕ}
    (Ωpos : Finset (Fin d → ℝ)) (Btilde : ℝ) {ℓ : ℝ → ℝ → ℝ} {c L : ℝ}
    (hℓ : IsBoundedLipschitzLoss ℓ c L) :
    ProbabilityTheory.HasCountablePointwiseDense
      (lossClass ℓ (l2BoundedGtpClass Ωpos Btilde)) := by
  rw [← lpBoundedGtpClass_two]
  exact hasCountablePointwiseDense_lossClass_lpBoundedGtpClass Ωpos Btilde 2 hℓ.abs_sub_le

private lemma rademacher_pac_of_lpBoundedGtpClass {d m : ℕ}
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hm : 0 < m)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {c L Btilde : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L)
    {ℓ : ℝ → ℝ → ℝ} (hℓ : IsBoundedLipschitzLoss ℓ c L)
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos) {p : ℝ≥0∞} (hp : 1 ≤ p) {R : ℝ}
    (hRad : ∀ S : Fin m → InputDomain d × ℝ,
      ProbabilityTheory.empiricalRademacherComplexity (lpBoundedGtpClass Ωpos Btilde p)
        (sampleInputs S) ≤ R) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ lpBoundedGtpClass Ωpos Btilde p, generalizationGap P S ℓ f ≤
        2 * L * R + 3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  let ℱ := lpBoundedGtpClass Ωpos Btilde p
  let 𝒢 := lossClass ℓ ℱ
  have hsep := hasCountablePointwiseDense_lossClass_lpBoundedGtpClass Ωpos Btilde p hℓ.abs_sub_le
  have hmeas (g : InputDomain d × ℝ → ℝ) (hg : g ∈ 𝒢) : Measurable g := by
    obtain ⟨f, hf, rfl⟩ := mem_lossClass_iff.mp hg
    obtain ⟨a₀, a, b, _, hfEq⟩ := mem_lpBoundedGtpClass_iff.mp hf
    have hf_eq : f = (realGtpBoundedContinuous Ωpos a₀ a b : InputDomain d → ℝ) := by
      ext x; rw [coe_realGtpBoundedContinuous]; dsimp only; rw [realGtp_apply, hfEq x]
    have hf_meas : Measurable f :=
      hf_eq ▸ (realGtpBoundedContinuous Ωpos a₀ a b).continuous.measurable
    exact hℓ.measurable.comp (measurable_snd.prodMk (hf_meas.comp measurable_fst))
  have hbdd_𝒢 (g : InputDomain d × ℝ → ℝ) (hg : g ∈ 𝒢) (z : InputDomain d × ℝ) :
      g z ∈ Set.Icc 0 c := by
    obtain ⟨f, _, rfl⟩ := mem_lossClass_iff.mp hg; exact ⟨hℓ.nonneg _ _, hℓ.le_bound _ _⟩
  have hbdd_ℱ (S : Fin m → InputDomain d × ℝ) :
      ∃ M : ℝ, ∀ f ∈ ℱ, ∀ r : Fin m, |f (sampleInputs S r)| ≤ M := by
    refine ⟨(Ω.card : ℝ) ^ (1 - 1 / p.toReal) * max Btilde 0, fun f hf r ↦ ?_⟩
    obtain ⟨a₀, a, b, hnorm, hfEq⟩ := mem_lpBoundedGtpClass_iff.mp hf
    have hf_abs : |f (sampleInputs S r)| ≤ gtpCoeffL1Norm Ωpos a₀ a b := by
      rw [hfEq, gtpCoeffL1Norm_apply]
      refine (abs_add_le _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun ω _ ↦ (abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
          (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))))))
      rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; linarith [abs_nonneg a₀]
    exact hf_abs.trans ((gtpCoeffL1Norm_le_mul_gtpCoeffLpNorm hHalf a₀ a b hp).trans
      (mul_le_mul_of_nonneg_left (hnorm.trans (le_max_left Btilde 0))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  have hpac :=
    ProbabilityTheory.measureReal_forall_integral_sub_empiricalExpectation_le_empiricalRademacher_ge
      P hm hsep hmeas hc hbdd_𝒢 hδ.1 hδ.2.le
  refine hpac.trans (MeasureTheory.measureReal_mono fun S hS f hf ↦ ?_)
  have hgap := hS _ (lossFunction_mem_lossClass ℓ hf)
  have hrad_le : ProbabilityTheory.empiricalRademacherComplexity 𝒢 S ≤ L * R :=
    (empiricalRademacherComplexity_lossClass_le S (hbdd_ℱ S) hL ℓ hℓ.abs_sub_le).trans
      (mul_le_mul_of_nonneg_left (hRad S) hL)
  rw [generalizationGap_def, trueRisk_def, empiricalRisk_def]; linarith

/-- High-probability Rademacher generalization error bound for `l2BoundedGtpClass` combining the
coordinate-frequency and spectrum-cardinality Rademacher bounds under any $[0, c]$-valued
$L$-Lipschitz loss. -/
theorem rademacher_generalization_bound_gtp {d m : ℕ}
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hd : 0 < d) (hm : 0 < m)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {c L Btilde : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hB : 0 ≤ Btilde) {ℓ : ℝ → ℝ → ℝ} (hℓ : IsBoundedLipschitzLoss ℓ c L)
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ l2BoundedGtpClass Ωpos Btilde, generalizationGap P S ℓ f ≤
        2 * L * min ((1 / √(m : ℝ)) * max (freqL1Bound Ωpos) (Btilde * √(Ω.card : ℝ)) *
            √(Real.log (2 * (d : ℝ))))
          ((Btilde / √(m : ℝ)) * (1 + 2 * √(2 : ℝ) * √((Ω.card : ℝ) * Real.log (Ω.card : ℝ)))) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  simpa only [lpBoundedGtpClass_two] using rademacher_pac_of_lpBoundedGtpClass (Btilde := Btilde)
    P hm hδ hc hL hℓ hHalf (p := 2) (by norm_num) fun S ↦ by
      rw [lpBoundedGtpClass_two]
      exact empiricalRademacherComplexity_l2BoundedGtpClass_le_min hHalf hd hm hB S

/-- Dimension-free sharp Euclidean Rademacher generalization error bound for `l2BoundedGtpClass`,
valid in every ambient dimension $d \in \mathbb{N}$. -/
theorem rademacher_generalization_bound_gtp_sqrt {d m : ℕ}
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hm : 0 < m)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {c L Btilde : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hB : 0 ≤ Btilde) {ℓ : ℝ → ℝ → ℝ} (hℓ : IsBoundedLipschitzLoss ℓ c L)
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ l2BoundedGtpClass Ωpos Btilde, generalizationGap P S ℓ f ≤
        2 * L * (Btilde * √((Ω.card : ℝ) / (2 * (m : ℝ)))) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} := by
  simpa only [lpBoundedGtpClass_two] using rademacher_pac_of_lpBoundedGtpClass (Btilde := Btilde)
    P hm hδ hc hL hℓ hHalf (p := 2) (by norm_num) fun S ↦ by
      rw [lpBoundedGtpClass_two]
      exact empiricalRademacherComplexity_l2BoundedGtpClass_le_sqrt hHalf hm hB S

/-- Sample complexity bound via Rademacher complexity: for any $\varepsilon, \delta \in (0, 1)$,
whenever the sample size $m \ge 1$ exceeds the explicit $O(\varepsilon^{-2})$ threshold matching
the squared Rademacher and confidence terms, the generalization gap over `l2BoundedGtpClass` is at
most $\varepsilon$ with probability at least $1 - \delta$. -/
theorem rademacher_sample_complexity_gtp {d m : ℕ}
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hd : 0 < d) (hm : 0 < m)
    {ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {c L Btilde : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (hB : 0 ≤ Btilde)
    {ℓ : ℝ → ℝ → ℝ} (hℓ : IsBoundedLipschitzLoss ℓ c L)
    {Ω Ωpos : Finset (Fin d → ℝ)} (hHalf : IsHalfSpectrum Ω Ωpos)
    (hm_ge : 16 * L ^ 2 * min
        (max (freqL1Bound Ωpos ^ 2) (Btilde ^ 2 * (Ω.card : ℝ)) * Real.log (2 * (d : ℝ)))
        (Btilde ^ 2 * (1 + 2 * √(2 : ℝ) * √((Ω.card : ℝ) * Real.log (Ω.card : ℝ))) ^ 2) / ε ^ 2 +
      18 * c ^ 2 * Real.log (2 / δ) / ε ^ 2 ≤ (m : ℝ)) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ l2BoundedGtpClass Ωpos Btilde, generalizationGap P S ℓ f ≤ ε} := by
  refine (rademacher_generalization_bound_gtp P hd hm hδ hc hL hB hℓ hHalf).trans
    (MeasureTheory.measureReal_mono fun S hS f hf ↦ (hS f hf).trans ?_)
  have hsqrt_m_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hε_pos : 0 < ε := hε.1
  have hlog2d_nn : 0 ≤ Real.log (2 * (d : ℝ)) :=
    Real.log_nonneg (by have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; linarith)
  have hlogδ_nn : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ.1).mpr (by linarith [hδ.2]))
  let U₁ : ℝ := max (freqL1Bound Ωpos) (Btilde * √(Ω.card : ℝ)) * √(Real.log (2 * (d : ℝ)))
  let U₂ : ℝ := Btilde * (1 + 2 * √(2 : ℝ) * √((Ω.card : ℝ) * Real.log (Ω.card : ℝ)))
  have hU₁_nn : 0 ≤ U₁ :=
    mul_nonneg ((freqL1Bound_nonneg Ωpos).trans (le_max_left _ _)) (Real.sqrt_nonneg _)
  have hU₂_nn : 0 ≤ U₂ := by positivity
  have hU₁_sq : U₁ ^ 2 = max (freqL1Bound Ωpos ^ 2) (Btilde ^ 2 * (Ω.card : ℝ)) *
      Real.log (2 * (d : ℝ)) := by
    dsimp only [U₁]; rw [mul_pow, Real.sq_sqrt hlog2d_nn]; congr 1
    have hBsq : (Btilde * √(Ω.card : ℝ)) ^ 2 = Btilde ^ 2 * (Ω.card : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rcases le_total (freqL1Bound Ωpos) (Btilde * √(Ω.card : ℝ)) with hle | hle
    · rw [max_eq_right hle, hBsq,
        max_eq_right (hBsq ▸ pow_le_pow_left₀ (freqL1Bound_nonneg Ωpos) hle 2)]
    · rw [max_eq_left hle, max_eq_left (hBsq ▸ pow_le_pow_left₀ (by positivity) hle 2)]
  have hU₂_sq : U₂ ^ 2 = Btilde ^ 2 *
      (1 + 2 * √(2 : ℝ) * √((Ω.card : ℝ) * Real.log (Ω.card : ℝ))) ^ 2 := by dsimp only [U₂]; ring
  have hmin_sq : (min U₁ U₂) ^ 2 = min (U₁ ^ 2) (U₂ ^ 2) := by
    rcases le_total U₁ U₂ with hle | hle <;>
      [rw [min_eq_left hle, min_eq_left (pow_le_pow_left₀ hU₁_nn hle 2)];
       rw [min_eq_right hle, min_eq_right (pow_le_pow_left₀ hU₂_nn hle 2)]]
  rw [← hU₁_sq, ← hU₂_sq, ← hmin_sq] at hm_ge
  have hT₁_nn : 0 ≤ 16 * L ^ 2 * (min U₁ U₂) ^ 2 / ε ^ 2 := by positivity
  have hT₂_nn : 0 ≤ 18 * c ^ 2 * Real.log (2 / δ) / ε ^ 2 := by positivity
  have hm_ge₁ : (4 * L * min U₁ U₂ / ε) ^ 2 ≤ (m : ℝ) :=
    (by ring : (4 * L * min U₁ U₂ / ε) ^ 2 = 16 * L ^ 2 * (min U₁ U₂) ^ 2 / ε ^ 2).trans_le
      (by linarith)
  have hm_ge₂ : 18 * c ^ 2 * Real.log (2 / δ) / ε ^ 2 ≤ (m : ℝ) := by linarith
  have hpart₁ : 2 * L * (min U₁ U₂ / √(m : ℝ)) ≤ ε / 2 := by
    have hnn : 0 ≤ 4 * L * min U₁ U₂ / ε :=
      div_nonneg (mul_nonneg (by positivity) (le_min hU₁_nn hU₂_nn)) hε_pos.le
    have hmul := (div_le_iff₀ hε_pos).mp ((Real.sqrt_sq hnn) ▸ Real.sqrt_le_sqrt hm_ge₁)
    rw [← mul_div_assoc, div_le_div_iff₀ hsqrt_m_pos zero_lt_two]; linarith
  have hpart₂ : 3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ))) ≤ ε / 2 := by
    have hsq : (3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))) ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hlogδ_nn (by positivity))]
      have hmul := (div_le_iff₀ (sq_pos_of_pos hε_pos)).mp hm_ge₂
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ))]; linarith
    exact (Real.sqrt_sq (by positivity)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))
  have hlhs_eq : 2 * L * min ((1 / √(m : ℝ)) * max (freqL1Bound Ωpos) (Btilde * √(Ω.card : ℝ)) *
        √(Real.log (2 * (d : ℝ))))
      ((Btilde / √(m : ℝ)) * (1 + 2 * √(2 : ℝ) * √((Ω.card : ℝ) * Real.log (Ω.card : ℝ)))) =
      2 * L * (min U₁ U₂ / √(m : ℝ)) := by
    have h1 : (1 / √(m : ℝ)) * max (freqL1Bound Ωpos) (Btilde * √(Ω.card : ℝ)) *
        √(Real.log (2 * (d : ℝ))) = (1 / √(m : ℝ)) * U₁ := by dsimp only [U₁]; ring
    have h2 : (Btilde / √(m : ℝ)) *
        (1 + 2 * √(2 : ℝ) * √((Ω.card : ℝ) * Real.log (Ω.card : ℝ))) =
        (1 / √(m : ℝ)) * U₂ := by dsimp only [U₂]; ring
    rw [h1, h2, ← mul_min_of_nonneg U₁ U₂ (by positivity), one_div_mul_eq_div]
  rw [hlhs_eq]; linarith

/-- High-probability Rademacher generalization error bound for the general $\ell^p$-bounded GTP
class `lpBoundedGtpClass Ωpos Btilde p` ($1 \le p \le \infty$) under any $[0, c]$-valued
$L$-Lipschitz loss. -/
theorem rademacher_generalization_bound_lpBoundedGtpClass {d m : ℕ}
    (P : Measure (InputDomain d × ℝ)) [IsProbabilityMeasure P] (hm : 0 < m)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {c L Btilde : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hB : 0 ≤ Btilde) {p : ℝ≥0∞} (hp : 1 ≤ p) {ℓ : ℝ → ℝ → ℝ}
    (hℓ : IsBoundedLipschitzLoss ℓ c L) {Ω Ωpos : Finset (Fin d → ℝ)}
    (hHalf : IsHalfSpectrum Ω Ωpos) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ P).real {S : Fin m → InputDomain d × ℝ |
      ∀ f ∈ lpBoundedGtpClass Ωpos Btilde p, generalizationGap P S ℓ f ≤
        2 * L * ((Btilde / √(m : ℝ)) *
          (1 + 2 * (Ω.card : ℝ) ^ (1 - 1 / p.toReal) * √(2 * Real.log (Ω.card : ℝ)))) +
          3 * c * √(Real.log (2 / δ) / (2 * (m : ℝ)))} :=
  rademacher_pac_of_lpBoundedGtpClass P hm hδ hc hL hℓ hHalf hp
    (empiricalRademacherComplexity_lpBoundedGtpClass_le hHalf hm hB hp)

end Papers.arxiv_2106_03880
