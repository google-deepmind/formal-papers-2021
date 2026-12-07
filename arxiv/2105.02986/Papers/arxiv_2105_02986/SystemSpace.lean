module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bayan Al-Nahhas, Mohanad Obeed, Anas
   Chaaban, Md. Jahangir Hossain, "RIS-Aided Cell-Free Massive MIMO: Performance Analysis and
   Competitiveness", arXiv:2105.02986 (v2), https://arxiv.org/abs/2105.02986. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02986.DownlinkRate

import Mathlib.Probability.Independence.Integration

/-!
# Canonical Product Probability Space for RIS-Aided Cell-Free Massive MIMO

This module constructs the canonical product probability space `RisSystemSpace` and product
probability measure `risSystemMeasure` carrying all five independent stochastic families of
`arXiv:2105.02986v2`: user-to-RIS Rayleigh channels $\mathbf{h}_{2,k}^s$, direct channels
$h_{d,k}^m$, uplink pilot additive noise $\mathbf{w}_m$, downlink user data symbols $s_k$, and
downlink receiver noise $n_k$, together with their canonical `HasLaw`, `iIndepFun`, `IndepFun`,
and second-moment identities under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2105.02986».RisSystemSpace`, `Papers.«arxiv-2105.02986».risSystemMeasure`,
  `Papers.«arxiv-2105.02986».isProbabilityMeasure_risSystemMeasure`:
  canonical product sample space and probability measure.
* `Papers.«arxiv-2105.02986».sysH2`, `Papers.«arxiv-2105.02986».sysHd`,
  `Papers.«arxiv-2105.02986».sysW`, `Papers.«arxiv-2105.02986».sysS`,
  `Papers.«arxiv-2105.02986».sysN`:
  coordinate projections for $(\mathbf{h}_{2,k}^s, h_{d,k}^m, \mathbf{w}_m, s_k, n_k)$.
* `Papers.«arxiv-2105.02986».hasLaw_sysH2`, `Papers.«arxiv-2105.02986».hasLaw_sysHd`,
  `Papers.«arxiv-2105.02986».hasLaw_sysW`, `Papers.«arxiv-2105.02986».hasLaw_sysS`,
  `Papers.«arxiv-2105.02986».hasLaw_sysN`, `Papers.«arxiv-2105.02986».iIndepFun_sysH2`,
  `Papers.«arxiv-2105.02986».iIndepFun_sysHd`, `Papers.«arxiv-2105.02986».iIndepFun_sysW`,
  `Papers.«arxiv-2105.02986».indepFun_sysH2_sysHd`, `Papers.«arxiv-2105.02986».indepFun_sysH_sysW`,
  `Papers.«arxiv-2105.02986».iIndepFun_sysS`, `Papers.«arxiv-2105.02986».indepFun_sysHW_sysS`,
  `Papers.«arxiv-2105.02986».indepFun_sysHWS_sysN`, `Papers.«arxiv-2105.02986».memLp_sysS`,
  `Papers.«arxiv-2105.02986».integral_sysS`, `Papers.«arxiv-2105.02986».integral_norm_sq_sysS`:
  marginal laws, family independence, and unit-variance data-symbol moment lemmas.

## Source correspondence

* Sections II–IV (`ICC_B_arxiv.tex`, lines 90–148): canonical
  stochastic realization of all independent channel, pilot-noise, data-symbol, and receiver-noise
  assumptions.

-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ComplexOrder Matrix

namespace Papers.arxiv_2105_02986

/-! ### Canonical product probability space for the RIS-CF-mMIMO system -/

/-- Canonical product sample space carrying all five independent stochastic families of
`arXiv:2105.02986v2`: user-to-RIS links $\mathbf{h}_{2,k}^s$, direct links $h_{d,k}^m$, uplink
pilot noise $\mathbf{w}_m$, message symbols $s_k$, and receiver noise $n_k$. -/
abbrev RisSystemSpace (M K S N τc : ℕ) : Type :=
  (((Fin S × Fin K → Fin N → ℂ) × (Fin M × Fin K → ℂ)) × (Fin M → Fin τc → ℂ)) ×
    ((Fin K → ℂ) × (Fin K → ℂ))

/-- Canonical product probability measure `risSystemMeasure β₂ βd` on `RisSystemSpace M K S N τc`,
giving independent $\mathcal{CN}(\mathbf{0}, \beta_{2,k}^s I_N)$, $\mathcal{CN}(0, \beta_{d,k}^m)$,
$\mathcal{CN}(\mathbf{0}, I_{\tau_c})$, $\mathcal{CN}(0, 1)$, and $\mathcal{CN}(0, 1)$ laws. -/
noncomputable def risSystemMeasure {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ)
    (βd : Fin M → Fin K → ℝ) : Measure (RisSystemSpace M K S N τc) :=
  let μh₂ : Measure (Fin S × Fin K → Fin N → ℂ) :=
    Measure.pi fun p ↦ properComplexGaussianMeasure 0 ((β₂ p.1 p.2 : ℂ) • 1)
  let μhd : Measure (Fin M × Fin K → ℂ) :=
    Measure.pi fun p ↦ complexGaussian1D 0 (βd p.1 p.2)
  let μw : Measure (Fin M → Fin τc → ℂ) :=
    Measure.pi fun _ ↦ properComplexGaussianMeasure 0 1
  let μs : Measure (Fin K → ℂ) := Measure.pi fun _ ↦ complexGaussian1D 0 1
  let μn : Measure (Fin K → ℂ) := Measure.pi fun _ ↦ complexGaussian1D 0 1
  ((μh₂.prod μhd).prod μw).prod (μs.prod μn)

instance isProbabilityMeasure_risSystemMeasure {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ)
    (βd : Fin M → Fin K → ℝ) :
    IsProbabilityMeasure
      (risSystemMeasure (M := M) (K := K) (S := S) (N := N) (τc := τc) β₂ βd) := by
  unfold risSystemMeasure
  infer_instance

/-- User-to-RIS channel coordinate $\mathbf{h}_{2,k}^s$ on `RisSystemSpace`. -/
@[expose] def sysH2 {M K S N τc : ℕ} (s : Fin S) (k : Fin K)
    (ω : RisSystemSpace M K S N τc) : Fin N → ℂ := ω.1.1.1 (s, k)

/-- Direct AP-to-user channel coordinate $h_{d,k}^m$ on `RisSystemSpace`. -/
@[expose] def sysHd {M K S N τc : ℕ} (m : Fin M) (k : Fin K)
    (ω : RisSystemSpace M K S N τc) : ℂ := ω.1.1.2 (m, k)

/-- Access-point uplink pilot noise coordinate $\mathbf{w}_m$ on `RisSystemSpace`. -/
@[expose] def sysW {M K S N τc : ℕ} (m : Fin M)
    (ω : RisSystemSpace M K S N τc) : Fin τc → ℂ := ω.1.2 m

/-- Downlink user message symbol coordinate $s_k$ on `RisSystemSpace`. -/
@[expose] def sysS {M K S N τc : ℕ} (k : Fin K)
    (ω : RisSystemSpace M K S N τc) : ℂ := ω.2.1 k

/-- Downlink receiver noise coordinate $n_k$ on `RisSystemSpace`. -/
@[expose] def sysN {M K S N τc : ℕ} (k : Fin K)
    (ω : RisSystemSpace M K S N τc) : ℂ := ω.2.2 k

@[simp, grind =] theorem sysH2_apply {M K S N τc : ℕ} (s : Fin S) (k : Fin K)
    (ω : RisSystemSpace M K S N τc) : sysH2 s k ω = ω.1.1.1 (s, k) := rfl

@[simp, grind =] theorem sysHd_apply {M K S N τc : ℕ} (m : Fin M) (k : Fin K)
    (ω : RisSystemSpace M K S N τc) : sysHd m k ω = ω.1.1.2 (m, k) := rfl

@[simp, grind =] theorem sysW_apply {M K S N τc : ℕ} (m : Fin M)
    (ω : RisSystemSpace M K S N τc) : sysW m ω = ω.1.2 m := rfl

@[simp, grind =] theorem sysS_apply {M K S N τc : ℕ} (k : Fin K)
    (ω : RisSystemSpace M K S N τc) : sysS k ω = ω.2.1 k := rfl

@[simp, grind =] theorem sysN_apply {M K S N τc : ℕ} (k : Fin K)
    (ω : RisSystemSpace M K S N τc) : sysN k ω = ω.2.2 k := rfl

section CanonicalLaws

private lemma mp_hw {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (βd : Fin M → Fin K → ℝ) :
    MeasurePreserving (fun ω : RisSystemSpace M K S N τc ↦ ω.1) (risSystemMeasure β₂ βd)
      (((Measure.pi fun p : Fin S × Fin K ↦
            properComplexGaussianMeasure 0 ((β₂ p.1 p.2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))).prod
          (Measure.pi fun p : Fin M × Fin K ↦ complexGaussian1D 0 (βd p.1 p.2))).prod
        (Measure.pi fun _ : Fin M ↦
          properComplexGaussianMeasure 0 (1 : Matrix (Fin τc) (Fin τc) ℂ))) :=
  measurePreserving_fst

private lemma mp_sn {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (βd : Fin M → Fin K → ℝ) :
    MeasurePreserving (fun ω : RisSystemSpace M K S N τc ↦ ω.2) (risSystemMeasure β₂ βd)
      ((Measure.pi fun _ : Fin K ↦ complexGaussian1D 0 1).prod
        (Measure.pi fun _ : Fin K ↦ complexGaussian1D 0 1)) :=
  measurePreserving_snd

private lemma mp_hhd {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (βd : Fin M → Fin K → ℝ) :
    MeasurePreserving (fun ω : RisSystemSpace M K S N τc ↦ ω.1.1) (risSystemMeasure β₂ βd)
      ((Measure.pi fun p : Fin S × Fin K ↦
          properComplexGaussianMeasure 0 ((β₂ p.1 p.2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))).prod
        (Measure.pi fun p : Fin M × Fin K ↦ complexGaussian1D 0 (βd p.1 p.2))) :=
  measurePreserving_fst.comp (mp_hw β₂ βd)

private lemma mp_h₂ {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (βd : Fin M → Fin K → ℝ) :
    MeasurePreserving (fun ω : RisSystemSpace M K S N τc ↦ ω.1.1.1) (risSystemMeasure β₂ βd)
      (Measure.pi fun p : Fin S × Fin K ↦
        properComplexGaussianMeasure 0 ((β₂ p.1 p.2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) :=
  measurePreserving_fst.comp (mp_hhd β₂ βd)

private lemma mp_hd {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (βd : Fin M → Fin K → ℝ) :
    MeasurePreserving (fun ω : RisSystemSpace M K S N τc ↦ ω.1.1.2) (risSystemMeasure β₂ βd)
      (Measure.pi fun p : Fin M × Fin K ↦ complexGaussian1D 0 (βd p.1 p.2)) :=
  measurePreserving_snd.comp (mp_hhd β₂ βd)

private lemma mp_w {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (βd : Fin M → Fin K → ℝ) :
    MeasurePreserving (fun ω : RisSystemSpace M K S N τc ↦ ω.1.2) (risSystemMeasure β₂ βd)
      (Measure.pi fun _ : Fin M ↦
        properComplexGaussianMeasure 0 (1 : Matrix (Fin τc) (Fin τc) ℂ)) :=
  measurePreserving_snd.comp (mp_hw β₂ βd)

private lemma mp_s {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (βd : Fin M → Fin K → ℝ) :
    MeasurePreserving (fun ω : RisSystemSpace M K S N τc ↦ ω.2.1) (risSystemMeasure β₂ βd)
      (Measure.pi fun _ : Fin K ↦ complexGaussian1D 0 1) :=
  measurePreserving_fst.comp (mp_sn β₂ βd)

private lemma mp_n {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (βd : Fin M → Fin K → ℝ) :
    MeasurePreserving (fun ω : RisSystemSpace M K S N τc ↦ ω.2.2) (risSystemMeasure β₂ βd)
      (Measure.pi fun _ : Fin K ↦ complexGaussian1D 0 1) :=
  measurePreserving_snd.comp (mp_sn β₂ βd)

private lemma mp_hw_s {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (βd : Fin M → Fin K → ℝ) :
    MeasurePreserving (fun ω : RisSystemSpace M K S N τc ↦ (ω.1, ω.2.1))
      (risSystemMeasure β₂ βd)
      ((((Measure.pi fun p : Fin S × Fin K ↦
            properComplexGaussianMeasure 0 ((β₂ p.1 p.2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))).prod
          (Measure.pi fun p : Fin M × Fin K ↦ complexGaussian1D 0 (βd p.1 p.2))).prod
          (Measure.pi fun _ : Fin M ↦
            properComplexGaussianMeasure 0 (1 : Matrix (Fin τc) (Fin τc) ℂ))).prod
        (Measure.pi fun _ : Fin K ↦ complexGaussian1D 0 1)) := by
  change MeasurePreserving (Prod.map id Prod.fst) (risSystemMeasure β₂ βd) _
  unfold risSystemMeasure
  exact MeasureTheory.MeasurePreserving.prod (MeasurePreserving.id _) measurePreserving_fst

/-- Marginal law of user-to-RIS channel `sysH2 s k` on `RisSystemSpace`. -/
theorem hasLaw_sysH2 {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (βd : Fin M → Fin K → ℝ)
    (s : Fin S) (k : Fin K) :
    HasLaw (sysH2 (M := M) (K := K) (S := S) (N := N) (τc := τc) s k)
      (properComplexGaussianMeasure 0 ((β₂ s k : ℂ) • 1)) (risSystemMeasure β₂ βd) :=
  ((measurePreserving_eval _ (s, k)).comp (mp_h₂ β₂ βd)).hasLaw

/-- Marginal law of direct link `sysHd m k` on `RisSystemSpace`. -/
theorem hasLaw_sysHd {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (βd : Fin M → Fin K → ℝ)
    (m : Fin M) (k : Fin K) :
    HasLaw (sysHd (M := M) (K := K) (S := S) (N := N) (τc := τc) m k)
      (complexGaussian1D 0 (βd m k)) (risSystemMeasure β₂ βd) :=
  ((measurePreserving_eval _ (m, k)).comp (mp_hd β₂ βd)).hasLaw

/-- Marginal law of uplink pilot noise `sysW m` on `RisSystemSpace`. -/
theorem hasLaw_sysW {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (βd : Fin M → Fin K → ℝ)
    (m : Fin M) :
    HasLaw (sysW (M := M) (K := K) (S := S) (N := N) (τc := τc) m)
      (properComplexGaussianMeasure 0 1) (risSystemMeasure β₂ βd) :=
  ((measurePreserving_eval _ m).comp (mp_w β₂ βd)).hasLaw

/-- Marginal law of downlink message symbol `sysS k` on `RisSystemSpace`. -/
theorem hasLaw_sysS {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (βd : Fin M → Fin K → ℝ)
    (k : Fin K) :
    HasLaw (sysS (M := M) (K := K) (S := S) (N := N) (τc := τc) k)
      (complexGaussian1D 0 1) (risSystemMeasure β₂ βd) :=
  ((measurePreserving_eval _ k).comp (mp_s β₂ βd)).hasLaw

/-- Marginal law of downlink receiver noise `sysN k` on `RisSystemSpace`. -/
theorem hasLaw_sysN {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (βd : Fin M → Fin K → ℝ)
    (k : Fin K) :
    HasLaw (sysN (M := M) (K := K) (S := S) (N := N) (τc := τc) k)
      (complexGaussian1D 0 1) (risSystemMeasure β₂ βd) :=
  ((measurePreserving_eval _ k).comp (mp_n β₂ βd)).hasLaw

/-- Mutual independence of user-to-RIS links `sysH2` across all `(s, k)` on `RisSystemSpace`. -/
theorem iIndepFun_sysH2 {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (βd : Fin M → Fin K → ℝ) :
    iIndepFun (fun p : Fin S × Fin K ↦
        sysH2 (M := M) (K := K) (S := S) (N := N) (τc := τc) p.1 p.2)
      (risSystemMeasure β₂ βd) :=
  (iIndepFun_iff_hasLaw_pi_pi (fun p : Fin S × Fin K ↦ hasLaw_sysH2 β₂ βd p.1 p.2)).mpr
    (mp_h₂ β₂ βd).hasLaw

/-- Mutual independence of direct links `sysHd` across all `(m, k)` on `RisSystemSpace`. -/
theorem iIndepFun_sysHd {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (βd : Fin M → Fin K → ℝ) :
    iIndepFun (fun p : Fin M × Fin K ↦
        sysHd (M := M) (K := K) (S := S) (N := N) (τc := τc) p.1 p.2)
      (risSystemMeasure β₂ βd) :=
  (iIndepFun_iff_hasLaw_pi_pi (fun p : Fin M × Fin K ↦ hasLaw_sysHd β₂ βd p.1 p.2)).mpr
    (mp_hd β₂ βd).hasLaw

/-- Mutual independence of AP pilot noise vectors `sysW` on `RisSystemSpace`. -/
theorem iIndepFun_sysW {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (βd : Fin M → Fin K → ℝ) :
    iIndepFun (sysW (M := M) (K := K) (S := S) (N := N) (τc := τc)) (risSystemMeasure β₂ βd) :=
  (iIndepFun_iff_hasLaw_pi_pi (hasLaw_sysW β₂ βd)).mpr (mp_w β₂ βd).hasLaw

/-- Mutual independence of downlink message symbols `sysS` on `RisSystemSpace`. -/
theorem iIndepFun_sysS {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (βd : Fin M → Fin K → ℝ) :
    iIndepFun (sysS (M := M) (K := K) (S := S) (N := N) (τc := τc)) (risSystemMeasure β₂ βd) :=
  (iIndepFun_iff_hasLaw_pi_pi (hasLaw_sysS β₂ βd)).mpr (mp_s β₂ βd).hasLaw

/-- Independence between user-to-RIS links `sysH2` and direct links `sysHd`. -/
theorem indepFun_sysH2_sysHd {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ)
    (βd : Fin M → Fin K → ℝ) :
    (fun ω (p : Fin S × Fin K) ↦
        sysH2 (M := M) (K := K) (S := S) (N := N) (τc := τc) p.1 p.2 ω)
      ⟂ᵢ[risSystemMeasure β₂ βd]
      (fun ω (p : Fin M × Fin K) ↦ sysHd p.1 p.2 ω) :=
  (indepFun_iff_hasLaw_prodMk_prod (mp_h₂ β₂ βd).hasLaw (mp_hd β₂ βd).hasLaw).mpr
    (mp_hhd β₂ βd).hasLaw

/-- Independence between fading links `(sysH2, sysHd)` and uplink pilot noise `sysW`. -/
theorem indepFun_sysH_sysW {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (βd : Fin M → Fin K → ℝ) :
    (fun ω ↦ (fun p : Fin S × Fin K ↦
        sysH2 (M := M) (K := K) (S := S) (N := N) (τc := τc) p.1 p.2 ω,
        fun p : Fin M × Fin K ↦ sysHd p.1 p.2 ω))
      ⟂ᵢ[risSystemMeasure β₂ βd] (fun ω m ↦ sysW m ω) :=
  (indepFun_iff_hasLaw_prodMk_prod (mp_hhd β₂ βd).hasLaw (mp_w β₂ βd).hasLaw).mpr
    (mp_hw β₂ βd).hasLaw

/-- Independence between channel/pilot-noise variables and downlink data symbols `sysS`. -/
theorem indepFun_sysHW_sysS {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ)
    (βd : Fin M → Fin K → ℝ) :
    (fun ω ↦ ((fun p : Fin S × Fin K ↦
        sysH2 (M := M) (K := K) (S := S) (N := N) (τc := τc) p.1 p.2 ω,
        fun p : Fin M × Fin K ↦ sysHd p.1 p.2 ω), fun m ↦ sysW m ω))
      ⟂ᵢ[risSystemMeasure β₂ βd] (fun ω k' ↦ sysS k' ω) :=
  (indepFun_iff_hasLaw_prodMk_prod (mp_hw β₂ βd).hasLaw (mp_s β₂ βd).hasLaw).mpr
    (mp_hw_s β₂ βd).hasLaw

/-- Independence between `((sysH2, sysHd, sysW), sysS)` and downlink receiver noise `sysN k`. -/
theorem indepFun_sysHWS_sysN {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ)
    (βd : Fin M → Fin K → ℝ) (k : Fin K) :
    (fun ω ↦ (((fun p : Fin S × Fin K ↦
        sysH2 (M := M) (K := K) (S := S) (N := N) (τc := τc) p.1 p.2 ω,
        fun p : Fin M × Fin K ↦ sysHd p.1 p.2 ω), fun m ↦ sysW m ω), fun k' ↦ sysS k' ω))
      ⟂ᵢ[risSystemMeasure β₂ βd] sysN k := by
  let μh₂ : Measure (Fin S × Fin K → Fin N → ℂ) :=
    Measure.pi fun p ↦ properComplexGaussianMeasure 0 ((β₂ p.1 p.2 : ℂ) • 1)
  let μhd : Measure (Fin M × Fin K → ℂ) :=
    Measure.pi fun p ↦ complexGaussian1D 0 (βd p.1 p.2)
  let μw : Measure (Fin M → Fin τc → ℂ) :=
    Measure.pi fun _ ↦ properComplexGaussianMeasure 0 1
  let μhw := (μh₂.prod μhd).prod μw
  let μs : Measure (Fin K → ℂ) := Measure.pi fun _ ↦ complexGaussian1D 0 1
  let μn : Measure (Fin K → ℂ) := Measure.pi fun _ ↦ complexGaussian1D 0 1
  have hmp_assoc : HasLaw (fun ω : RisSystemSpace M K S N τc ↦ ((ω.1, ω.2.1), ω.2.2))
      ((μhw.prod μs).prod μn) (risSystemMeasure β₂ βd) := by
    have hm := (measurePreserving_prodAssoc μhw μs μn).symm
    change MeasurePreserving _ (risSystemMeasure β₂ βd) _ at hm
    exact hm.hasLaw
  exact ((indepFun_iff_hasLaw_prodMk_prod (mp_hw_s β₂ βd).hasLaw (mp_n β₂ βd).hasLaw).mpr
    hmp_assoc).comp measurable_id (measurable_pi_apply k)

/-- Every message symbol `sysS k'` belongs to $L^2(\mathrm{risSystemMeasure}\;\beta_2\;\beta_d)$. -/
theorem memLp_sysS {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (βd : Fin M → Fin K → ℝ)
    (k' : Fin K) :
    MemLp (sysS (M := M) (K := K) (S := S) (N := N) (τc := τc) k') 2
      (risSystemMeasure β₂ βd) :=
  (hasLaw_sysS β₂ βd k').memLp (memLp_id_complexGaussian1D 0 1 2 (by simp))

/-- Every message symbol `sysS k'` has zero mean on `RisSystemSpace`. -/
theorem integral_sysS {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ) (βd : Fin M → Fin K → ℝ)
    (k' : Fin K) :
    ∫ ω, sysS (M := M) (K := K) (S := S) (N := N) (τc := τc) k' ω ∂risSystemMeasure β₂ βd =
      0 := by
  rw [(hasLaw_sysS β₂ βd k').integral_eq, integral_id_complexGaussian1D]

/-- Every message symbol `sysS k'` has unit second moment $\mathbb{E}[\|s_{k'}\|^2] = 1$. -/
theorem integral_norm_sq_sysS {M K S N τc : ℕ} (β₂ : Fin S → Fin K → ℝ)
    (βd : Fin M → Fin K → ℝ) (k' : Fin K) :
    ∫ ω, ‖sysS (M := M) (K := K) (S := S) (N := N) (τc := τc) k' ω‖ ^ 2
      ∂risSystemMeasure β₂ βd = 1 := by
  simpa [Function.comp_def] using
    ((hasLaw_sysS β₂ βd k').integral_comp (f := fun z : ℂ ↦ ‖z‖ ^ 2)
      (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ 2).aestronglyMeasurable).trans
    (integral_norm_sq_complexGaussian1D zero_le_one)

end CanonicalLaws

end Papers.arxiv_2105_02986
