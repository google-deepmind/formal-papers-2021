module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sina Rezaei Aghdam, Ehsan Amid, Marija
   Furdek, Alexandre Graell i Amat, "Privacy-Preserving Wireless Federated Learning Exploiting
   Inherent Hardware Impairments", arXiv:2102.10639 (v2), https://arxiv.org/abs/2102.10639.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Federated Learning Protocol and Over-the-Air Uplink Signaling

This module formalizes Sections II-A and II-B (and the signaling definitions of Section II-C) of
Sina Rezaei Aghdam, Ehsan Amid, Marija Furdek, and Alexandre Graell i Amat
(`arXiv:2102.10639v2`), covering the federated empirical risk objective, Fréchet gradient bridges,
adaptive $T$-round distributed stochastic gradient descent trajectories, and over-the-air fading
uplink signaling with power-dependent hardware distortion.

## Main declarations

- `Papers.«arxiv-2102.10639».localLoss`, `globalLoss`, `localGrad`, `scaledLocalGrad`,
  `globalGrad`, `sgdStep`, `hasGradientAt_localLoss`, `hasGradientAt_globalLoss`,
  `scaledLocalGrad_eq_sum`: empirical losses, gradients, Fréchet gradient bridges, and SGD step.
- `Papers.«arxiv-2102.10639».recoveredGradient`, `recoveredGradient_eq_inv_mul`,
  `sgdModelTrajectory`, `sgdLocalGradSeq`: normalized server gradient estimator and concrete
  adaptive $T$-round SGD model and local-gradient trajectories.
- `Papers.«arxiv-2102.10639».FadingUplinkChannel`, `FadingUplinkChannel.ofComplex`:
  over-the-air fading channel with transmit powers $\rho_k^{(t)}$, channel gain magnitudes
  $\lvert h_k^{(t)} \rvert$ (including complex fading coefficients $h_k^{(t)} \in \mathbb{C}$),
  hardware impairment coefficients $\kappa_k \in [0, 1)$, and receiver noise variance $N_0 > 0$.
- `Papers.«arxiv-2102.10639».amplitudeScale`, `transmittedSignal`, `receivedSignal`,
  `effectiveNoise`, `receivedSignal_eq_signal_plus_effectiveNoise`, `effectiveNoiseStd`:
  analog amplitude modulation, superposed server reception, effective thermal-plus-distortion noise,
  and per-coordinate noise standard deviation $\sigma^{(t)}$.

## Source correspondence

From `CAMAD_v1.tex` (`arXiv:2102.10639v2`, Section II,
compiled Eqs. (1)–(10)):

- Eqs. (1)–(5) (`\label{eq:dataset}`, `\label{eq:min_global}`, line 223, `\label{eq:local_grad}`,
  `\label{eq:model_update}`, lines 213–242): `localLoss`, `globalLoss`, `localGrad`,
  `scaledLocalGrad`, `scaledLocalGrad_eq_sum`, `globalGrad`, `hasGradientAt_localLoss`,
  `hasGradientAt_globalLoss`, `sgdStep`, `recoveredGradient`, `recoveredGradient_eq_inv_mul`,
  `sgdModelTrajectory`, `sgdLocalGradSeq`.
- Eqs. (6)–(10) (`\label{eq:x_t}`, `\label{eq:y_t}`, `\label{eq:y_t_2}`, `\label{eq:b_k^t}`,
  `\label{eq:std}`, lines 205, 265–299, 498): `FadingUplinkChannel`,
  `FadingUplinkChannel.ofComplex`, `amplitudeScale`, `amplitudeScale_mul_norm`,
  `norm_amplitudeScale_smul`, `transmittedSignal`, `receivedSignal`, `effectiveNoise`,
  `receivedSignal_eq_signal_plus_effectiveNoise`, `effectiveNoiseStd`, `effectiveNoiseStd_pos`,
  `effectiveNoiseStd_sq`.

## Formalization notes

None in Sections II-A–II-C (see `## Formalization Notes` in `Papers/arxiv-2102.10639/README.md`
for Sections III–IV).
-/

open MeasureTheory Filter
open scoped RealInnerProductSpace

namespace Papers.arxiv_2102_10639

public section

/-! ### Federated learning objective and distributed SGD -/

section LearningProtocol

variable {K d : ℕ} {Sample : Type*}

/-- Local empirical loss $F_k(\boldsymbol{\theta}) = \frac{1}{\lvert \mathcal{B}_k \rvert}
\sum_{z \in \mathcal{B}_k} f(\boldsymbol{\theta}, z)$ at edge device $k$. -/
@[expose] noncomputable def localLoss (f : EuclideanSpace ℝ (Fin d) → Sample → ℝ)
    (B : Finset Sample) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (B.card : ℝ)⁻¹ * ∑ z ∈ B, f θ z

/-- Unfolding formula for `localLoss`. -/
lemma localLoss_def (f : EuclideanSpace ℝ (Fin d) → Sample → ℝ)
    (B : Finset Sample) (θ : EuclideanSpace ℝ (Fin d)) :
    localLoss f B θ = (B.card : ℝ)⁻¹ * ∑ z ∈ B, f θ z := rfl

/-- Global empirical loss $F(\boldsymbol{\theta}) = \frac{1}{K}
\sum_{k=1}^K F_k(\boldsymbol{\theta})$ across $K$ edge devices. -/
@[expose] noncomputable def globalLoss (f : EuclideanSpace ℝ (Fin d) → Sample → ℝ)
    (D : Fin K → Finset Sample) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, localLoss f (D k) θ

/-- Unfolding formula for `globalLoss`. -/
lemma globalLoss_def (f : EuclideanSpace ℝ (Fin d) → Sample → ℝ)
    (D : Fin K → Finset Sample) (θ : EuclideanSpace ℝ (Fin d)) :
    globalLoss f D θ = (K : ℝ)⁻¹ * ∑ k : Fin K, localLoss f (D k) θ := rfl

/-- Local empirical gradient $\nabla F_k(\boldsymbol{\theta}) =
\frac{1}{\lvert \mathcal{B}_k \rvert} \sum_{z \in \mathcal{B}_k} \nabla f(\boldsymbol{\theta}, z)$
computed at edge device $k$. -/
@[expose] noncomputable def localGrad
    (gradF : EuclideanSpace ℝ (Fin d) → Sample → EuclideanSpace ℝ (Fin d))
    (B : Finset Sample) (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (B.card : ℝ)⁻¹ • ∑ z ∈ B, gradF θ z

/-- Unfolding formula for `localGrad`. -/
lemma localGrad_def
    (gradF : EuclideanSpace ℝ (Fin d) → Sample → EuclideanSpace ℝ (Fin d))
    (B : Finset Sample) (θ : EuclideanSpace ℝ (Fin d)) :
    localGrad gradF B θ = (B.card : ℝ)⁻¹ • ∑ z ∈ B, gradF θ z := rfl

/-- Dataset-size-scaled local gradient $\boldsymbol{g}_k^{(t)} = \lvert \mathcal{B}_k \rvert
\nabla F_k(\boldsymbol{\theta}^{(t)})$ modulated by edge device $k$. -/
@[expose] noncomputable def scaledLocalGrad
    (gradF : EuclideanSpace ℝ (Fin d) → Sample → EuclideanSpace ℝ (Fin d))
    (B : Finset Sample) (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (B.card : ℝ) • localGrad gradF B θ

/-- Unfolding formula for `scaledLocalGrad`. -/
lemma scaledLocalGrad_def
    (gradF : EuclideanSpace ℝ (Fin d) → Sample → EuclideanSpace ℝ (Fin d))
    (B : Finset Sample) (θ : EuclideanSpace ℝ (Fin d)) :
    scaledLocalGrad gradF B θ = (B.card : ℝ) • localGrad gradF B θ := rfl

/-- The scaled local gradient equals the unnormalized sum of sample gradients
$\sum_{z \in \mathcal{B}_k} \nabla f(\boldsymbol{\theta}, z)$ (including when
$\mathcal{B}_k = \emptyset$, where both sides vanish). -/
lemma scaledLocalGrad_eq_sum
    (gradF : EuclideanSpace ℝ (Fin d) → Sample → EuclideanSpace ℝ (Fin d))
    (B : Finset Sample) (θ : EuclideanSpace ℝ (Fin d)) :
    scaledLocalGrad gradF B θ = ∑ z ∈ B, gradF θ z := by
  by_cases hB : B.Nonempty
  · have hcard : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
    simp [scaledLocalGrad, localGrad, smul_smul, mul_inv_cancel₀ hcard]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB]
    simp [scaledLocalGrad, localGrad]

/-- Ground-truth global gradient $\nabla F(\boldsymbol{\theta}) = \frac{1}{K} \sum_{k=1}^K
\nabla F_k(\boldsymbol{\theta})$. -/
@[expose] noncomputable def globalGrad
    (gradF : EuclideanSpace ℝ (Fin d) → Sample → EuclideanSpace ℝ (Fin d))
    (D : Fin K → Finset Sample) (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (K : ℝ)⁻¹ • ∑ k : Fin K, localGrad gradF (D k) θ

/-- Unfolding formula for `globalGrad`. -/
lemma globalGrad_def
    (gradF : EuclideanSpace ℝ (Fin d) → Sample → EuclideanSpace ℝ (Fin d))
    (D : Fin K → Finset Sample) (θ : EuclideanSpace ℝ (Fin d)) :
    globalGrad gradF D θ = (K : ℝ)⁻¹ • ∑ k : Fin K, localGrad gradF (D k) θ := rfl

/-- When each sample loss $f(\cdot, z)$ has gradient `gradF θ z` at $\boldsymbol{\theta}$, the
local empirical loss `localLoss f B` has gradient `localGrad gradF B θ` at $\boldsymbol{\theta}$. -/
theorem hasGradientAt_localLoss
    {f : EuclideanSpace ℝ (Fin d) → Sample → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → Sample → EuclideanSpace ℝ (Fin d)}
    {B : Finset Sample} {θ : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ z ∈ B, HasGradientAt (fun x ↦ f x z) (gradF θ z) θ) :
    HasGradientAt (localLoss f B) (localGrad gradF B θ) θ := by
  classical
  have hsum : ∀ s : Finset Sample, (∀ z ∈ s, HasGradientAt (fun x ↦ f x z) (gradF θ z) θ) →
      HasGradientAt (fun x ↦ ∑ z ∈ s, f x z) (∑ z ∈ s, gradF θ z) θ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simpa using (hasGradientAt_const (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin d)) θ (0 : ℝ))
    | @insert a s ha ih =>
      intro hs
      rw [hasGradientAt_iff_isLittleO]
      have ha_g := hasGradientAt_iff_isLittleO.mp (hs a (Finset.mem_insert_self a s))
      have hs_g := hasGradientAt_iff_isLittleO.mp
        (ih fun z hz ↦ hs z (Finset.mem_insert_of_mem hz))
      have hadd := ha_g.add hs_g
      refine hadd.congr' (Eventually.of_forall fun x' ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      simp only [Finset.sum_insert ha, inner_add_left]
      ring
  have hB := hasGradientAt_iff_isLittleO.mp (hsum B hf)
  rw [hasGradientAt_iff_isLittleO]
  have hcmul := hB.const_mul_left (B.card : ℝ)⁻¹
  refine hcmul.congr' (Eventually.of_forall fun x' ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp only [localLoss, localGrad, inner_smul_left, RCLike.conj_to_real]
  ring

/-- When each sample loss $f(\cdot, z)$ has gradient `gradF θ z` at $\boldsymbol{\theta}$, the
global empirical loss `globalLoss f D` has gradient `globalGrad gradF D θ` at
$\boldsymbol{\theta}$. -/
theorem hasGradientAt_globalLoss
    {f : EuclideanSpace ℝ (Fin d) → Sample → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → Sample → EuclideanSpace ℝ (Fin d)}
    {D : Fin K → Finset Sample} {θ : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ (k : Fin K), ∀ z ∈ D k, HasGradientAt (fun x ↦ f x z) (gradF θ z) θ) :
    HasGradientAt (globalLoss f D) (globalGrad gradF D θ) θ := by
  have hloc : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasGradientAt (fun x ↦ localLoss f (D k) x) (localGrad gradF (D k) θ) θ :=
    fun k _ ↦ hasGradientAt_localLoss (hf k)
  have hglob := hasGradientAt_localLoss
    (f := fun x k ↦ localLoss f (D k) x)
    (gradF := fun x k ↦ localGrad gradF (D k) x)
    (B := Finset.univ) (θ := θ) hloc
  have hfun : localLoss (fun x k ↦ localLoss f (D k) x) (Finset.univ : Finset (Fin K)) =
      globalLoss f D := by
    funext x
    simp [localLoss, globalLoss]
  have hgrad : localGrad (fun x k ↦ localGrad gradF (D k) x) (Finset.univ : Finset (Fin K)) θ =
      globalGrad gradF D θ := by
    simp [localGrad, globalGrad]
  rwa [hfun, hgrad] at hglob

/-- Server global model update $\boldsymbol{\theta} - \eta \widehat{\nabla F}(\boldsymbol{\theta})$
with learning rate $\eta$. -/
@[expose] noncomputable def sgdStep (η : ℝ) (θ gradHat : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  θ - η • gradHat

/-- Unfolding formula for `sgdStep`. -/
lemma sgdStep_def (η : ℝ) (θ gradHat : EuclideanSpace ℝ (Fin d)) :
    sgdStep η θ gradHat = θ - η • gradHat := rfl

/-- Server's normalized global gradient estimator
$\widehat{\nabla F}(\boldsymbol{\theta}^{(t)}) = \frac{1}{K \xi^{(t)}} \boldsymbol{y}^{(t)}$
with normalization factor $\xi^{(t)}$. -/
@[expose] noncomputable def recoveredGradient (K d : ℕ) (ξ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (K : ℝ)⁻¹ • (ξ⁻¹ • y)

/-- Unfolding formula for `recoveredGradient`. -/
lemma recoveredGradient_def (K d : ℕ) (ξ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    recoveredGradient K d ξ y = (K : ℝ)⁻¹ • (ξ⁻¹ • y) := rfl

/-- Equivalent single-scalar form $\widehat{\nabla F}(\boldsymbol{\theta}^{(t)}) =
(K \xi^{(t)})^{-1} \boldsymbol{y}^{(t)}$ of `recoveredGradient`. -/
lemma recoveredGradient_eq_inv_mul (K d : ℕ) (ξ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    recoveredGradient K d ξ y = ((K : ℝ) * ξ)⁻¹ • y := by
  rw [recoveredGradient_def, smul_smul, mul_inv]

/-- Server global model parameter $\boldsymbol{\theta}^{(t)}$ after $t$ over-the-air SGD rounds
starting from initial broadcast model $\boldsymbol{\theta}_0$, learning rate $\eta$, and server
normalization schedule $\xi$. -/
@[expose] noncomputable def sgdModelTrajectory (K d : ℕ) (η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ {t : ℕ}, (Fin t → ℝ) → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)
  | 0, _, _ => θ₀
  | t + 1, ξ, hist =>
    sgdStep η
      (sgdModelTrajectory K d η θ₀ (fun s ↦ ξ s.castSucc) (fun s ↦ hist s.castSucc))
      (recoveredGradient K d (ξ (Fin.last t)) (hist (Fin.last t)))

/-- Base case $t = 0$ of `sgdModelTrajectory`. -/
@[simp] lemma sgdModelTrajectory_zero (K d : ℕ) (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (ξ : Fin 0 → ℝ) (hist : Fin 0 → EuclideanSpace ℝ (Fin d)) :
    sgdModelTrajectory K d η θ₀ ξ hist = θ₀ := rfl

/-- Step $t + 1$ of `sgdModelTrajectory`. -/
@[simp] lemma sgdModelTrajectory_succ (K d : ℕ) (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ξ : Fin (t + 1) → ℝ) (hist : Fin (t + 1) → EuclideanSpace ℝ (Fin d)) :
    sgdModelTrajectory K d η θ₀ ξ hist =
      sgdStep η
        (sgdModelTrajectory K d η θ₀ (fun s ↦ ξ s.castSucc) (fun s ↦ hist s.castSucc))
        (recoveredGradient K d (ξ (Fin.last t)) (hist (Fin.last t))) := rfl

/-- Measurability of `sgdModelTrajectory` in the server observation history `hist`. -/
lemma measurable_sgdModelTrajectory (K d : ℕ) (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ {t : ℕ} (ξ : Fin t → ℝ),
      Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦
        sgdModelTrajectory K d η θ₀ ξ hist)
  | 0, _ => measurable_const
  | t + 1, ξ => by
    simp only [sgdModelTrajectory_succ, sgdStep_def, recoveredGradient_def]
    have hm_prev : Measurable (fun hist : Fin (t + 1) → EuclideanSpace ℝ (Fin d) ↦
        sgdModelTrajectory K d η θ₀ (fun s ↦ ξ s.castSucc) (fun s ↦ hist s.castSucc)) := by
      refine (measurable_sgdModelTrajectory K d η θ₀ (fun s ↦ ξ s.castSucc)).comp ?_
      exact Measurable.of_eval fun s : Fin t ↦ measurable_pi_apply s.castSucc
    have hm_last : Measurable (fun hist : Fin (t + 1) → EuclideanSpace ℝ (Fin d) ↦
        hist (Fin.last t)) := measurable_pi_apply (Fin.last t)
    exact hm_prev.sub (((hm_last.const_smul (ξ (Fin.last t))⁻¹).const_smul (K : ℝ)⁻¹).const_smul η)

/-- Concrete adaptive local-gradient map induced by distributed SGD: at round $t$, given past
server observations `hist`, device $k$ evaluates `scaledLocalGrad gradF (D k)` at the broadcast
model iterate `sgdModelTrajectory K d η θ₀ (fun s : Fin t ↦ ξ ⟨s.1, lt_trans s.2 t.2⟩) hist`. -/
@[expose] noncomputable def sgdLocalGradSeq {K T d : ℕ} {Sample : Type*}
    (gradF : EuclideanSpace ℝ (Fin d) → Sample → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (ξ : Fin T → ℝ)
    (D : Fin K → Finset Sample) (t : Fin T)
    (hist : Fin t → EuclideanSpace ℝ (Fin d)) (k : Fin K) : EuclideanSpace ℝ (Fin d) :=
  scaledLocalGrad gradF (D k)
    (sgdModelTrajectory K d η θ₀ (fun s : Fin t ↦ ξ ⟨s.1, lt_trans s.2 t.2⟩) hist)

/-- Unfolding formula for `sgdLocalGradSeq`. -/
lemma sgdLocalGradSeq_def {K T d : ℕ} {Sample : Type*}
    (gradF : EuclideanSpace ℝ (Fin d) → Sample → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (ξ : Fin T → ℝ)
    (D : Fin K → Finset Sample) (t : Fin T)
    (hist : Fin t → EuclideanSpace ℝ (Fin d)) (k : Fin K) :
    sgdLocalGradSeq gradF η θ₀ ξ D t hist k =
      scaledLocalGrad gradF (D k)
        (sgdModelTrajectory K d η θ₀ (fun s : Fin t ↦ ξ ⟨s.1, lt_trans s.2 t.2⟩) hist) := rfl

/-- Measurability of `sgdLocalGradSeq` in the observation history whenever each sample gradient
$\boldsymbol{\theta} \mapsto \nabla f(\boldsymbol{\theta}, z)$ is Borel-measurable. -/
lemma measurable_sgdLocalGradSeq {K T d : ℕ} {Sample : Type*}
    {gradF : EuclideanSpace ℝ (Fin d) → Sample → EuclideanSpace ℝ (Fin d)}
    (hGradMeas : ∀ z : Sample, Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ gradF θ z))
    (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (ξ : Fin T → ℝ)
    (D : Fin K → Finset Sample) (t : Fin T) (k : Fin K) :
    Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦
      sgdLocalGradSeq gradF η θ₀ ξ D t hist k) := by
  simp only [sgdLocalGradSeq_def, scaledLocalGrad_def, localGrad_def]
  have hm_traj := measurable_sgdModelTrajectory K d η θ₀
    (fun s : Fin t ↦ ξ ⟨s.1, lt_trans s.2 t.2⟩)
  have hm_sum : Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦
      ∑ z ∈ D k, gradF (sgdModelTrajectory K d η θ₀
        (fun s : Fin t ↦ ξ ⟨s.1, lt_trans s.2 t.2⟩) hist) z) :=
    Finset.measurable_sum (D k) fun z _ ↦ (hGradMeas z).comp hm_traj
  exact (hm_sum.const_smul ((D k).card : ℝ)⁻¹).const_smul ((D k).card : ℝ)

/-- Locality of `sgdLocalGradSeq`: at fixed observation history `hist`, device $k$'s transmitted
gradient depends on the global dataset `D` exclusively through its own local dataset `D k`. -/
lemma sgdLocalGradSeq_eq_of_eq {K T d : ℕ} {Sample : Type*}
    (gradF : EuclideanSpace ℝ (Fin d) → Sample → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (ξ : Fin T → ℝ)
    (D' D'' : Fin K → Finset Sample) (t : Fin T)
    (hist : Fin t → EuclideanSpace ℝ (Fin d)) (k : Fin K)
    (hk : D' k = D'' k) :
    sgdLocalGradSeq gradF η θ₀ ξ D' t hist k = sgdLocalGradSeq gradF η θ₀ ξ D'' t hist k := by
  simp only [sgdLocalGradSeq_def, hk]

end LearningProtocol

/-! ### Over-the-air communication and hardware-impairment channel -/

section CommunicationModel

/-- Over-the-air fading uplink channel across $K$ edge devices and $T$ communication rounds,
carrying transmit powers $\rho_k^{(t)} \ge 0$, channel magnitudes $\lvert h_k^{(t)} \rvert \ge 0$,
hardware impairment proportionality factors $\kappa_k \in [0, 1)$, and receiver thermal noise
variance $N_0 > 0$. -/
@[ext] structure FadingUplinkChannel (K T : ℕ) where
  /-- Transmit power $\rho_k^{(t)}$ of device $k$ at round $t$. -/
  ρ : Fin T → Fin K → ℝ
  /-- Fading channel magnitude $\lvert h_k^{(t)} \rvert$ of device $k$ at round $t$. -/
  hAbs : Fin T → Fin K → ℝ
  /-- Hardware impairment proportionality coefficient $\kappa_k \in [0, 1)$ of device $k$. -/
  κ : Fin K → ℝ
  /-- Receiver additive white Gaussian noise variance $N_0 > 0$. -/
  N₀ : ℝ
  /-- Nonnegativity of transmit powers $\rho_k^{(t)} \ge 0$. -/
  hρ_nonneg : ∀ t k, 0 ≤ ρ t k
  /-- Nonnegativity of channel gain magnitudes $\lvert h_k^{(t)} \rvert \ge 0$. -/
  hhAbs_nonneg : ∀ t k, 0 ≤ hAbs t k
  /-- Nonnegativity of hardware impairment coefficients $\kappa_k \ge 0$. -/
  hκ_nonneg : ∀ k, 0 ≤ κ k
  /-- Strict sub-unity bound $\kappa_k < 1$ on hardware impairment coefficients. -/
  hκ_lt_one : ∀ k, κ k < 1
  /-- Positivity of receiver thermal noise variance $N_0 > 0$. -/
  hN₀_pos : 0 < N₀

/-- Construct a `FadingUplinkChannel` from complex fading coefficients $h_k^{(t)} \in \mathbb{C}$
with phase-compensated magnitudes $\lvert h_k^{(t)} \rvert = \lVert h_k^{(t)} \rVert$. -/
@[expose] noncomputable def FadingUplinkChannel.ofComplex {K T : ℕ}
    (ρ : Fin T → Fin K → ℝ) (h : Fin T → Fin K → ℂ) (κ : Fin K → ℝ) (N₀ : ℝ)
    (hρ_nonneg : ∀ t k, 0 ≤ ρ t k) (hκ_nonneg : ∀ k, 0 ≤ κ k)
    (hκ_lt_one : ∀ k, κ k < 1) (hN₀_pos : 0 < N₀) : FadingUplinkChannel K T where
  ρ := ρ
  hAbs := fun t k ↦ ‖h t k‖
  κ := κ
  N₀ := N₀
  hρ_nonneg := hρ_nonneg
  hhAbs_nonneg := fun _ _ ↦ norm_nonneg _
  hκ_nonneg := hκ_nonneg
  hκ_lt_one := hκ_lt_one
  hN₀_pos := hN₀_pos

@[simp] lemma FadingUplinkChannel.ofComplex_ρ {K T : ℕ}
    (ρ : Fin T → Fin K → ℝ) (h : Fin T → Fin K → ℂ) (κ : Fin K → ℝ) (N₀ : ℝ)
    (hρ_nonneg : ∀ t k, 0 ≤ ρ t k) (hκ_nonneg : ∀ k, 0 ≤ κ k)
    (hκ_lt_one : ∀ k, κ k < 1) (hN₀_pos : 0 < N₀) (t : Fin T) (k : Fin K) :
    (FadingUplinkChannel.ofComplex ρ h κ N₀ hρ_nonneg hκ_nonneg hκ_lt_one hN₀_pos).ρ t k =
      ρ t k := rfl

@[simp] lemma FadingUplinkChannel.ofComplex_hAbs {K T : ℕ}
    (ρ : Fin T → Fin K → ℝ) (h : Fin T → Fin K → ℂ) (κ : Fin K → ℝ) (N₀ : ℝ)
    (hρ_nonneg : ∀ t k, 0 ≤ ρ t k) (hκ_nonneg : ∀ k, 0 ≤ κ k)
    (hκ_lt_one : ∀ k, κ k < 1) (hN₀_pos : 0 < N₀) (t : Fin T) (k : Fin K) :
    (FadingUplinkChannel.ofComplex ρ h κ N₀ hρ_nonneg hκ_nonneg hκ_lt_one hN₀_pos).hAbs t k =
      ‖h t k‖ := rfl

@[simp] lemma FadingUplinkChannel.ofComplex_κ {K T : ℕ}
    (ρ : Fin T → Fin K → ℝ) (h : Fin T → Fin K → ℂ) (κ : Fin K → ℝ) (N₀ : ℝ)
    (hρ_nonneg : ∀ t k, 0 ≤ ρ t k) (hκ_nonneg : ∀ k, 0 ≤ κ k)
    (hκ_lt_one : ∀ k, κ k < 1) (hN₀_pos : 0 < N₀) (k : Fin K) :
    (FadingUplinkChannel.ofComplex ρ h κ N₀ hρ_nonneg hκ_nonneg hκ_lt_one hN₀_pos).κ k =
      κ k := rfl

@[simp] lemma FadingUplinkChannel.ofComplex_N₀ {K T : ℕ}
    (ρ : Fin T → Fin K → ℝ) (h : Fin T → Fin K → ℂ) (κ : Fin K → ℝ) (N₀ : ℝ)
    (hρ_nonneg : ∀ t k, 0 ≤ ρ t k) (hκ_nonneg : ∀ k, 0 ≤ κ k)
    (hκ_lt_one : ∀ k, κ k < 1) (hN₀_pos : 0 < N₀) :
    (FadingUplinkChannel.ofComplex ρ h κ N₀ hρ_nonneg hκ_nonneg hκ_lt_one hN₀_pos).N₀ = N₀ := rfl

/-- Analog amplitude-modulation scaling factor
$b_k^{(t)} = \sqrt{\rho_k^{(t)} / \lVert \boldsymbol{g}_k^{(t)} \rVert^2}$. -/
@[expose] noncomputable def amplitudeScale (ρ_kt gNorm : ℝ) : ℝ :=
  Real.sqrt (ρ_kt / gNorm ^ 2)

/-- Unfolding formula for `amplitudeScale`. -/
lemma amplitudeScale_def (ρ_kt gNorm : ℝ) :
    amplitudeScale ρ_kt gNorm = Real.sqrt (ρ_kt / gNorm ^ 2) := rfl

/-- For $\rho_k^{(t)} \ge 0$ and $\lVert \boldsymbol{g}_k^{(t)} \rVert > 0$,
$b_k^{(t)} \lVert \boldsymbol{g}_k^{(t)} \rVert = \sqrt{\rho_k^{(t)}}$. -/
lemma amplitudeScale_mul_norm {ρ_kt gNorm : ℝ} (hρ : 0 ≤ ρ_kt) (hg : 0 < gNorm) :
    amplitudeScale ρ_kt gNorm * gNorm = Real.sqrt ρ_kt := by
  rw [amplitudeScale, Real.sqrt_div hρ, Real.sqrt_sq hg.le, div_mul_cancel₀ _ hg.ne']

/-- For $\rho_k^{(t)} \ge 0$ and $\boldsymbol{g}_k^{(t)} \neq \mathbf{0}$, the useful transmitted
signal component has Euclidean norm $\sqrt{\rho_k^{(t)}}$. -/
lemma norm_amplitudeScale_smul {d : ℕ} {ρ_kt : ℝ} (hρ : 0 ≤ ρ_kt)
    {g : EuclideanSpace ℝ (Fin d)} (hg : g ≠ 0) :
    ‖amplitudeScale ρ_kt ‖g‖ • g‖ = Real.sqrt ρ_kt := by
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hb : 0 ≤ amplitudeScale ρ_kt ‖g‖ := Real.sqrt_nonneg _
  rw [norm_smul, Real.norm_of_nonneg hb, amplitudeScale_mul_norm hρ hgn]

/-- Transmitted signal $\boldsymbol{x}_k^{(t)} = b_k^{(t)} \boldsymbol{g}_k^{(t)} +
\boldsymbol{e}_k^{(t)}$ from edge device $k$. -/
@[expose] noncomputable def transmittedSignal {d : ℕ} (ρ_kt : ℝ)
    (g e : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  amplitudeScale ρ_kt ‖g‖ • g + e

/-- Unfolding formula for `transmittedSignal`. -/
lemma transmittedSignal_def {d : ℕ} (ρ_kt : ℝ) (g e : EuclideanSpace ℝ (Fin d)) :
    transmittedSignal ρ_kt g e = amplitudeScale ρ_kt ‖g‖ • g + e := rfl

/-- Over-the-air superposed signal $\boldsymbol{y}^{(t)} = \sum_{k=1}^K \lvert h_k^{(t)} \rvert
\boldsymbol{x}_k^{(t)} + \boldsymbol{w}^{(t)}$ received at the parameter server. -/
@[expose] noncomputable def receivedSignal {K d : ℕ} (hAbs_t : Fin K → ℝ)
    (x : Fin K → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (∑ k : Fin K, hAbs_t k • x k) + w

/-- Unfolding formula for `receivedSignal`. -/
lemma receivedSignal_def {K d : ℕ} (hAbs_t : Fin K → ℝ)
    (x : Fin K → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    receivedSignal hAbs_t x w = (∑ k : Fin K, hAbs_t k • x k) + w := rfl

/-- Effective additive noise $\boldsymbol{w}_{\mathrm{eff}}^{(t)} = \boldsymbol{w}^{(t)} +
\sum_{k=1}^K \lvert h_k^{(t)} \rvert \boldsymbol{e}_k^{(t)}$ combining receiver thermal noise and
hardware distortion noise. -/
@[expose] noncomputable def effectiveNoise {K d : ℕ} (hAbs_t : Fin K → ℝ)
    (e : Fin K → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  w + ∑ k : Fin K, hAbs_t k • e k

/-- Unfolding formula for `effectiveNoise`. -/
lemma effectiveNoise_def {K d : ℕ} (hAbs_t : Fin K → ℝ)
    (e : Fin K → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    effectiveNoise hAbs_t e w = w + ∑ k : Fin K, hAbs_t k • e k := rfl

/-- Decomposition of the received server signal into coherent gradient superposition plus
effective noise: $\boldsymbol{y}^{(t)} = \sum_{k=1}^K b_k^{(t)} \lvert h_k^{(t)} \rvert
\boldsymbol{g}_k^{(t)} + \boldsymbol{w}_{\mathrm{eff}}^{(t)}$. -/
theorem receivedSignal_eq_signal_plus_effectiveNoise {K d : ℕ}
    (ρ_t hAbs_t : Fin K → ℝ) (g_t e_t : Fin K → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    receivedSignal hAbs_t (fun k ↦ transmittedSignal (ρ_t k) (g_t k) (e_t k)) w =
      (∑ k : Fin K, (amplitudeScale (ρ_t k) ‖g_t k‖ * hAbs_t k) • g_t k) +
        effectiveNoise hAbs_t e_t w := by
  simp only [receivedSignal, transmittedSignal, effectiveNoise, smul_add, Finset.sum_add_distrib]
  have hswap :
      (∑ k : Fin K, hAbs_t k • (amplitudeScale (ρ_t k) ‖g_t k‖ • g_t k)) =
        ∑ k : Fin K, (amplitudeScale (ρ_t k) ‖g_t k‖ * hAbs_t k) • g_t k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, mul_comm]
  rw [hswap]
  abel

/-- Effective noise standard deviation
$\sigma^{(t)} = \sqrt{N_0 + \sum_{k=1}^K \kappa_k \rho_k^{(t)} \lvert h_k^{(t)} \rvert^2}$. -/
@[expose] noncomputable def effectiveNoiseStd {K T : ℕ}
    (C : FadingUplinkChannel K T) (t : Fin T) : ℝ :=
  Real.sqrt (C.N₀ + ∑ k : Fin K, C.κ k * C.ρ t k * (C.hAbs t k) ^ 2)

/-- Unfolding formula for `effectiveNoiseStd`. -/
lemma effectiveNoiseStd_def {K T : ℕ} (C : FadingUplinkChannel K T) (t : Fin T) :
    effectiveNoiseStd C t =
      Real.sqrt (C.N₀ + ∑ k : Fin K, C.κ k * C.ρ t k * (C.hAbs t k) ^ 2) := rfl

/-- Positivity of $\sigma^{(t)} > 0$ under $N_0 > 0$, $\kappa_k \ge 0$, and
$\rho_k^{(t)} \ge 0$. -/
lemma effectiveNoiseStd_pos {K T : ℕ} (C : FadingUplinkChannel K T) (t : Fin T) :
    0 < effectiveNoiseStd C t := by
  refine Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg C.hN₀_pos ?_)
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (C.hκ_nonneg k) (C.hρ_nonneg t k)) (sq_nonneg _)

/-- Squared effective noise standard deviation
$(\sigma^{(t)})^2 = N_0 + \sum_{k=1}^K \kappa_k \rho_k^{(t)} \lvert h_k^{(t)} \rvert^2$. -/
lemma effectiveNoiseStd_sq {K T : ℕ} (C : FadingUplinkChannel K T) (t : Fin T) :
    (effectiveNoiseStd C t) ^ 2 =
      C.N₀ + ∑ k : Fin K, C.κ k * C.ρ t k * (C.hAbs t k) ^ 2 := by
  refine Real.sq_sqrt (add_nonneg C.hN₀_pos.le ?_)
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (C.hκ_nonneg k) (C.hρ_nonneg t k)) (sq_nonneg _)

end CommunicationModel

end

end Papers.arxiv_2102_10639
