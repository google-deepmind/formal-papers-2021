module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyu Chen, Hau-Tieng Wu, "Disentangling
   modes with crossover instantaneous frequencies by synchrosqueezed chirplet transforms, from
   theory to application", arXiv:2112.01857 (v2), https://arxiv.org/abs/2112.01857, DOI:
   https://doi.org/10.1016/j.acha.2022.08.004. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2112_01857.ChirpletTransform
public import Papers.arxiv_2112_01857.IntrinsicChirpTypeFirstDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second-Order Time-Derivative Approximation and Uniform Bounds on Resonant Zones

This module formalizes Appendix Lemma 4 (`norm_iteratedDeriv_two_chirpletTransform_approx`) and
global uniform upper bounds on the chirplet transform and its first time derivative for
superpositions of well-separated $\epsilon$-ICT components under standard Lean axioms.

## Main declarations

* `ictBoundF`, `ictOmega2`, `ictBoundB2`: second-order derivative approximation bounds
  `F_{l, n}(t)`, `Ω_2`, and `B_{k, 2}(t)`.
* `norm_iteratedDeriv_two_chirpletTransform_approx`: Appendix Lemma 4 (`arxiv.tex:1322-1409`).
* `norm_chirpletTransform_ictSuperposition_bdd`,
  `norm_deriv_t_chirpletTransform_ictSuperposition_bdd`: uniform global bounds independent of
  `(t, ξ, λ)`.

## Source correspondence

* `arxiv.tex` (`arXiv:2112.01857v2`), Appendix A.2
  (`\label{section:supp}`, `arxiv.tex:1322-1409`): Lemma 6 (`\label{lemma:4}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2112_01857

open Complex Filter MeasureTheory SchwartzMap Topology
open scoped Real

/-! ### Appendix Lemma 4: Second time-derivative approximation on $Z_k$ -/

/-- The auxiliary first-derivative component bound `F_{l, n}(t)` (`arxiv.tex:1336`). -/
def ictBoundF (g : 𝓢(ℝ, ℂ)) (G : Fin 3 → ℝ) (A φ : ℝ → ℝ) (n : Fin 2) (t : ℝ) : ℝ :=
  supNormReal (deriv φ) *
      (windowMoment g n.1 + Real.pi * supNormReal A * windowMoment g (n.1 + 2)) +
    2 * Real.pi * (deriv φ t * ictErrorE g G A φ ⟨n.1, by omega⟩ t +
      |iteratedDeriv 2 φ t| * ictErrorE g G A φ ⟨n.1 + 1, by omega⟩ t)

/-- Definitional equation for `ictBoundF`. -/
theorem ictBoundF_def (g : 𝓢(ℝ, ℂ)) (G : Fin 3 → ℝ) (A φ : ℝ → ℝ) (n : Fin 2) (t : ℝ) :
    ictBoundF g G A φ n t =
      supNormReal (deriv φ) *
          (windowMoment g n.1 + Real.pi * supNormReal A * windowMoment g (n.1 + 2)) +
        2 * Real.pi * (deriv φ t * ictErrorE g G A φ ⟨n.1, by omega⟩ t +
          |iteratedDeriv 2 φ t| * ictErrorE g G A φ ⟨n.1 + 1, by omega⟩ t) := by
  rw [ictBoundF]

/-- Nonnegativity of `ictBoundF`. -/
theorem ictBoundF_nonneg {ε : ℝ} {A φ : ℝ → ℝ} (hICT : IsEpsICT ε A φ)
    {g : 𝓢(ℝ, ℂ)} {G : Fin 3 → ℝ} (hG : HasWindowDecay g G) (n : Fin 2) (t : ℝ) :
    0 ≤ ictBoundF g G A φ n t := by
  rw [ictBoundF_def]
  have h1 := supNormReal_nonneg (deriv φ)
  have h2 := windowMoment_nonneg g n.1
  have h3 := supNormReal_nonneg A
  have h4 := windowMoment_nonneg g (n.1 + 2)
  have h5 := (hICT.deriv_phi_pos t).le
  have h6 := ictErrorE_nonneg hICT hG ⟨n.1, by omega⟩ t
  have h7 := ictErrorE_nonneg hICT hG ⟨n.1 + 1, by omega⟩ t
  positivity

/-- Uniform upper bound on `ictBoundF g G A φ n t` independent of `t`. -/
theorem ictBoundF_bdd {ε : ℝ} {A φ : ℝ → ℝ} (hICT : IsEpsICT ε A φ)
    {g : 𝓢(ℝ, ℂ)} {G : Fin 3 → ℝ} (hG : HasWindowDecay g G) (n : Fin 2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ictBoundF g G A φ n t ≤ M := by
  rcases ictErrorE_bdd hICT hG ⟨n.1, by omega⟩ with ⟨ME0, hME0_nn, hME0⟩
  rcases ictErrorE_bdd hICT hG ⟨n.1 + 1, by omega⟩ with ⟨ME1, hME1_nn, hME1⟩
  rcases hICT.bdd_iteratedDeriv_two_phi with ⟨Mφ2, hMφ2⟩
  refine ⟨supNormReal (deriv φ) *
      (windowMoment g n.1 + Real.pi * supNormReal A * windowMoment g (n.1 + 2)) +
      2 * Real.pi * (supNormReal (deriv φ) * ME0 + max Mφ2 0 * ME1), ?_, fun t ↦ ?_⟩
  · have h1 := supNormReal_nonneg (deriv φ)
    have h2 := windowMoment_nonneg g n.1
    have h3 := supNormReal_nonneg A
    have h4 := windowMoment_nonneg g (n.1 + 2)
    positivity
  · rw [ictBoundF_def]
    have hφ : deriv φ t ≤ supNormReal (deriv φ) :=
      (le_abs_self _).trans (abs_le_supNormReal hICT.bdd_deriv_phi t)
    have hφ2 : |iteratedDeriv 2 φ t| ≤ max Mφ2 0 := (hMφ2 t).trans (le_max_left _ _)
    have he0 := hME0 t
    have he1 := hME1 t
    have he0_nn := ictErrorE_nonneg hICT hG ⟨n.1, by omega⟩ t
    have he1_nn := ictErrorE_nonneg hICT hG ⟨n.1 + 1, by omega⟩ t
    have hφ_nn := (hICT.deriv_phi_pos t).le
    have hmul0 : deriv φ t * ictErrorE g G A φ ⟨n.1, by omega⟩ t ≤ supNormReal (deriv φ) * ME0 :=
      mul_le_mul hφ he0 he0_nn (supNormReal_nonneg _)
    have hmul1 : |iteratedDeriv 2 φ t| * ictErrorE g G A φ ⟨n.1 + 1, by omega⟩ t ≤
        max Mφ2 0 * ME1 :=
      mul_le_mul hφ2 he1 he1_nn (le_max_right _ _)
    have h2pi : 2 * Real.pi * (deriv φ t * ictErrorE g G A φ ⟨n.1, by omega⟩ t +
        |iteratedDeriv 2 φ t| * ictErrorE g G A φ ⟨n.1 + 1, by omega⟩ t) ≤
        2 * Real.pi * (supNormReal (deriv φ) * ME0 + max Mφ2 0 * ME1) :=
      mul_le_mul_of_nonneg_left (add_le_add hmul0 hmul1) (by positivity)
    linarith

/-- The uniform second-derivative remainder constant `Ω_2` (`arxiv.tex:1333`). -/
def ictOmega2 {K : ℕ} (g : 𝓢(ℝ, ℂ)) (A φ : Fin K → ℝ → ℝ) : ℝ :=
  ∑ j : Fin K,
    (supNormReal (deriv (φ j)) * windowMoment g 0 +
      2 * Real.pi * supNormReal (A j) * supNormReal (deriv (φ j)) * windowMoment g 1 +
      2 * Real.pi * supNormReal (deriv (φ j)) ^ 2 * windowMoment g 0 +
      Real.pi * supNormReal (deriv (φ j)) *
        (supNormReal (deriv (A j)) + 2 * Real.pi * supNormReal (deriv (φ j)) * supNormReal (A j)) *
        windowMoment g 2)

/-- Definitional equation for `ictOmega2`. -/
theorem ictOmega2_def {K : ℕ} (g : 𝓢(ℝ, ℂ)) (A φ : Fin K → ℝ → ℝ) :
    ictOmega2 g A φ =
      ∑ j : Fin K,
        (supNormReal (deriv (φ j)) * windowMoment g 0 +
          2 * Real.pi * supNormReal (A j) * supNormReal (deriv (φ j)) * windowMoment g 1 +
          2 * Real.pi * supNormReal (deriv (φ j)) ^ 2 * windowMoment g 0 +
          Real.pi * supNormReal (deriv (φ j)) *
            (supNormReal (deriv (A j)) +
              2 * Real.pi * supNormReal (deriv (φ j)) * supNormReal (A j)) *
            windowMoment g 2) := by
  rw [ictOmega2]

/-- Nonnegativity of `ictOmega2`. -/
theorem ictOmega2_nonneg {K : ℕ} (g : 𝓢(ℝ, ℂ)) (A φ : Fin K → ℝ → ℝ) :
    0 ≤ ictOmega2 g A φ := by
  rw [ictOmega2_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have h1 := supNormReal_nonneg (deriv (φ j))
  have h2 := supNormReal_nonneg (A j)
  have h3 := supNormReal_nonneg (deriv (A j))
  have hm0 := windowMoment_nonneg g 0
  have hm1 := windowMoment_nonneg g 1
  have hm2 := windowMoment_nonneg g 2
  positivity

/-- The second-order derivative approximation bound `B_{k, 2}(t)` (`arxiv.tex:1329-1330`). -/
def ictBoundB2 {K : ℕ} (g : 𝓢(ℝ, ℂ)) (G : Fin 3 → ℝ) (A φ : Fin K → ℝ → ℝ)
    (k : Fin K) (t : ℝ) : ℝ :=
  ictOmega2 g A φ +
    2 * Real.pi * ∑ l ∈ Finset.univ.erase k,
      (|iteratedDeriv 2 (φ l) t| * ictErrorE g G (A l) (φ l) 0 t +
        deriv (φ l) t * ictBoundF g G (A l) (φ l) 0 t +
        |iteratedDeriv 2 (φ l) t| * ictBoundF g G (A l) (φ l) 1 t) +
    2 * Real.pi *
      (|iteratedDeriv 2 (φ k) t| * ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 0 t +
        deriv (φ k) t * ∑ l ∈ Finset.univ.erase k, ictBoundF g G (A l) (φ l) 0 t +
        |iteratedDeriv 2 (φ k) t| * ∑ l ∈ Finset.univ.erase k, ictBoundF g G (A l) (φ l) 1 t)

/-- Definitional equation for `ictBoundB2`. -/
theorem ictBoundB2_def {K : ℕ} (g : 𝓢(ℝ, ℂ)) (G : Fin 3 → ℝ) (A φ : Fin K → ℝ → ℝ)
    (k : Fin K) (t : ℝ) :
    ictBoundB2 g G A φ k t =
      ictOmega2 g A φ +
        2 * Real.pi * ∑ l ∈ Finset.univ.erase k,
          (|iteratedDeriv 2 (φ l) t| * ictErrorE g G (A l) (φ l) 0 t +
            deriv (φ l) t * ictBoundF g G (A l) (φ l) 0 t +
            |iteratedDeriv 2 (φ l) t| * ictBoundF g G (A l) (φ l) 1 t) +
        2 * Real.pi *
          (|iteratedDeriv 2 (φ k) t| * ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 0 t +
            deriv (φ k) t * ∑ l ∈ Finset.univ.erase k, ictBoundF g G (A l) (φ l) 0 t +
            |iteratedDeriv 2 (φ k) t| *
              ∑ l ∈ Finset.univ.erase k, ictBoundF g G (A l) (φ l) 1 t) := by
  rw [ictBoundB2]

/-- Nonnegativity of `ictBoundB2`. -/
theorem ictBoundB2_nonneg {K : ℕ} {ε Δ : ℝ} {A φ : Fin K → ℝ → ℝ}
    (hWS : IsWellSeparatedICTSuperposition ε Δ A φ) {g : 𝓢(ℝ, ℂ)} {G : Fin 3 → ℝ}
    (hG : HasWindowDecay g G) (k : Fin K) (t : ℝ) :
    0 ≤ ictBoundB2 g G A φ k t := by
  rw [ictBoundB2_def]
  have h0 := ictOmega2_nonneg g A φ
  have hs1 : 0 ≤ ∑ l ∈ Finset.univ.erase k,
      (|iteratedDeriv 2 (φ l) t| * ictErrorE g G (A l) (φ l) 0 t +
        deriv (φ l) t * ictBoundF g G (A l) (φ l) 0 t +
        |iteratedDeriv 2 (φ l) t| * ictBoundF g G (A l) (φ l) 1 t) := by
    refine Finset.sum_nonneg fun l _ ↦ ?_
    have h1 := ictErrorE_nonneg (hWS.ict l) hG 0 t
    have h2 := ((hWS.ict l).deriv_phi_pos t).le
    have h3 := ictBoundF_nonneg (hWS.ict l) hG 0 t
    have h4 := ictBoundF_nonneg (hWS.ict l) hG 1 t
    positivity
  have hs2 : 0 ≤ ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 0 t :=
    Finset.sum_nonneg fun l _ ↦ ictErrorE_nonneg (hWS.ict l) hG 0 t
  have hs3 : 0 ≤ ∑ l ∈ Finset.univ.erase k, ictBoundF g G (A l) (φ l) 0 t :=
    Finset.sum_nonneg fun l _ ↦ ictBoundF_nonneg (hWS.ict l) hG 0 t
  have hs4 : 0 ≤ ∑ l ∈ Finset.univ.erase k, ictBoundF g G (A l) (φ l) 1 t :=
    Finset.sum_nonneg fun l _ ↦ ictBoundF_nonneg (hWS.ict l) hG 1 t
  have hk1 := ((hWS.ict k).deriv_phi_pos t).le
  positivity

/-- Uniform upper bound on `ictBoundB2 g G A φ k t` independent of `t`. -/
theorem ictBoundB2_bdd {K : ℕ} {ε Δ : ℝ} {A φ : Fin K → ℝ → ℝ}
    (hWS : IsWellSeparatedICTSuperposition ε Δ A φ) {g : 𝓢(ℝ, ℂ)} {G : Fin 3 → ℝ}
    (hG : HasWindowDecay g G) (k : Fin K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ictBoundB2 g G A φ k t ≤ M := by
  choose ME0 hME0_nn hME0 using fun l : Fin K ↦ ictErrorE_bdd (hWS.ict l) hG 0
  choose MF0 hMF0_nn hMF0 using fun l : Fin K ↦ ictBoundF_bdd (hWS.ict l) hG 0
  choose MF1 hMF1_nn hMF1 using fun l : Fin K ↦ ictBoundF_bdd (hWS.ict l) hG 1
  choose Mφ2 hMφ2 using fun l : Fin K ↦ (hWS.ict l).bdd_iteratedDeriv_two_phi
  let M : ℝ :=
    ictOmega2 g A φ +
      2 * Real.pi * ∑ l ∈ Finset.univ.erase k,
        (max (Mφ2 l) 0 * ME0 l + supNormReal (deriv (φ l)) * MF0 l + max (Mφ2 l) 0 * MF1 l) +
      2 * Real.pi *
        (max (Mφ2 k) 0 * ∑ l ∈ Finset.univ.erase k, ME0 l +
          supNormReal (deriv (φ k)) * ∑ l ∈ Finset.univ.erase k, MF0 l +
          max (Mφ2 k) 0 * ∑ l ∈ Finset.univ.erase k, MF1 l)
  refine ⟨M, ?_, fun t ↦ ?_⟩
  · have h0 := ictOmega2_nonneg g A φ
    have hs1 : 0 ≤ ∑ l ∈ Finset.univ.erase k,
        (max (Mφ2 l) 0 * ME0 l + supNormReal (deriv (φ l)) * MF0 l + max (Mφ2 l) 0 * MF1 l) := by
      refine Finset.sum_nonneg fun l _ ↦ ?_
      have h1 := hME0_nn l
      have h2 := supNormReal_nonneg (deriv (φ l))
      have h3 := hMF0_nn l
      have h4 := hMF1_nn l
      positivity
    have hs2 : 0 ≤ ∑ l ∈ Finset.univ.erase k, ME0 l := Finset.sum_nonneg fun l _ ↦ hME0_nn l
    have hs3 : 0 ≤ ∑ l ∈ Finset.univ.erase k, MF0 l := Finset.sum_nonneg fun l _ ↦ hMF0_nn l
    have hs4 : 0 ≤ ∑ l ∈ Finset.univ.erase k, MF1 l := Finset.sum_nonneg fun l _ ↦ hMF1_nn l
    have hk := supNormReal_nonneg (deriv (φ k))
    positivity
  · rw [ictBoundB2_def]
    have hsum1 : ∑ l ∈ Finset.univ.erase k,
        (|iteratedDeriv 2 (φ l) t| * ictErrorE g G (A l) (φ l) 0 t +
          deriv (φ l) t * ictBoundF g G (A l) (φ l) 0 t +
          |iteratedDeriv 2 (φ l) t| * ictBoundF g G (A l) (φ l) 1 t) ≤
        ∑ l ∈ Finset.univ.erase k,
          (max (Mφ2 l) 0 * ME0 l + supNormReal (deriv (φ l)) * MF0 l + max (Mφ2 l) 0 * MF1 l) := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hφl : deriv (φ l) t ≤ supNormReal (deriv (φ l)) :=
        (le_abs_self _).trans (abs_le_supNormReal (hWS.ict l).bdd_deriv_phi t)
      have hφ2l : |iteratedDeriv 2 (φ l) t| ≤ max (Mφ2 l) 0 := (hMφ2 l t).trans (le_max_left _ _)
      have hm1 := mul_le_mul hφ2l (hME0 l t)
        (ictErrorE_nonneg (hWS.ict l) hG 0 t) (le_max_right _ _)
      have hm2 := mul_le_mul hφl (hMF0 l t)
        (ictBoundF_nonneg (hWS.ict l) hG 0 t) (supNormReal_nonneg _)
      have hm3 := mul_le_mul hφ2l (hMF1 l t)
        (ictBoundF_nonneg (hWS.ict l) hG 1 t) (le_max_right _ _)
      linarith
    have hsum_e0 : ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 0 t ≤
        ∑ l ∈ Finset.univ.erase k, ME0 l := Finset.sum_le_sum fun l _ ↦ hME0 l t
    have hsum_f0 : ∑ l ∈ Finset.univ.erase k, ictBoundF g G (A l) (φ l) 0 t ≤
        ∑ l ∈ Finset.univ.erase k, MF0 l := Finset.sum_le_sum fun l _ ↦ hMF0 l t
    have hsum_f1 : ∑ l ∈ Finset.univ.erase k, ictBoundF g G (A l) (φ l) 1 t ≤
        ∑ l ∈ Finset.univ.erase k, MF1 l := Finset.sum_le_sum fun l _ ↦ hMF1 l t
    have hφk : deriv (φ k) t ≤ supNormReal (deriv (φ k)) :=
      (le_abs_self _).trans (abs_le_supNormReal (hWS.ict k).bdd_deriv_phi t)
    have hφ2k : |iteratedDeriv 2 (φ k) t| ≤ max (Mφ2 k) 0 := (hMφ2 k t).trans (le_max_left _ _)
    have hm_k1 := mul_le_mul hφ2k hsum_e0
      (Finset.sum_nonneg fun l _ ↦ ictErrorE_nonneg (hWS.ict l) hG 0 t) (le_max_right _ _)
    have hm_k2 := mul_le_mul hφk hsum_f0
      (Finset.sum_nonneg fun l _ ↦ ictBoundF_nonneg (hWS.ict l) hG 0 t) (supNormReal_nonneg _)
    have hm_k3 := mul_le_mul hφ2k hsum_f1
      (Finset.sum_nonneg fun l _ ↦ ictBoundF_nonneg (hWS.ict l) hG 1 t) (le_max_right _ _)
    have h2pi1 : 2 * Real.pi * ∑ l ∈ Finset.univ.erase k,
        (|iteratedDeriv 2 (φ l) t| * ictErrorE g G (A l) (φ l) 0 t +
          deriv (φ l) t * ictBoundF g G (A l) (φ l) 0 t +
          |iteratedDeriv 2 (φ l) t| * ictBoundF g G (A l) (φ l) 1 t) ≤
        2 * Real.pi * ∑ l ∈ Finset.univ.erase k,
          (max (Mφ2 l) 0 * ME0 l + supNormReal (deriv (φ l)) * MF0 l +
            max (Mφ2 l) 0 * MF1 l) :=
      mul_le_mul_of_nonneg_left hsum1 (by positivity)
    have h2pi2 : 2 * Real.pi *
        (|iteratedDeriv 2 (φ k) t| * ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 0 t +
          deriv (φ k) t * ∑ l ∈ Finset.univ.erase k, ictBoundF g G (A l) (φ l) 0 t +
          |iteratedDeriv 2 (φ k) t| *
            ∑ l ∈ Finset.univ.erase k, ictBoundF g G (A l) (φ l) 1 t) ≤
        2 * Real.pi *
          (max (Mφ2 k) 0 * ∑ l ∈ Finset.univ.erase k, ME0 l +
            supNormReal (deriv (φ k)) * ∑ l ∈ Finset.univ.erase k, MF0 l +
            max (Mφ2 k) 0 * ∑ l ∈ Finset.univ.erase k, MF1 l) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hm_k1 hm_k2) hm_k3) (by positivity)
    dsimp only [M]
    linarith

/-- Off-zone bound on `‖∂_t T_{f_l}^{(x^m g)}(t, ξ, λ)‖ ≤ ε * F_{l, m}(t)` for `m = 0, 1`
(`arxiv.tex:1384-1391`). -/
private theorem norm_deriv_t_ictComponent_off_zone {ε Δ : ℝ} {A φ : ℝ → ℝ}
    (hICT : IsEpsICT ε A φ) {g : 𝓢(ℝ, ℂ)} {G : Fin 3 → ℝ} (hG : HasWindowDecay g G)
    (hΔ : Real.sqrt Δ = ε⁻¹) (m : Fin 2) {t ξ lam : ℝ}
    (hoff : (t, ξ, lam) ∉ resonantZone φ Δ) :
    ‖deriv (fun s : ℝ ↦
        chirpletTransform (ictComponentDistribution hICT) (ictMulXSchwartz m.1 g) s ξ lam) t‖ ≤
      ε * ictBoundF g G A φ m t := by
  have h1 := norm_deriv_t_component_approx hICT g m.1 t ξ lam
  have he0 := norm_chirpletTransform_ictComponent_off_zone hICT hG hΔ ⟨m.1, by omega⟩ hoff
  have he1 := norm_chirpletTransform_ictComponent_off_zone hICT hG hΔ ⟨m.1 + 1, by omega⟩ hoff
  let R : ℂ := deriv (fun s : ℝ ↦
      chirpletTransform (ictComponentDistribution hICT) (ictMulXSchwartz m.1 g) s ξ lam) t -
    2 * Real.pi * Complex.I *
      (((deriv φ t : ℝ) : ℂ) *
          chirpletTransform (ictComponentDistribution hICT) (ictMulXSchwartz m.1 g) t ξ lam +
        ((iteratedDeriv 2 φ t : ℝ) : ℂ) *
          chirpletTransform (ictComponentDistribution hICT)
            (ictMulXSchwartz (m.1 + 1) g) t ξ lam)
  let M : ℂ := 2 * Real.pi * Complex.I *
    (((deriv φ t : ℝ) : ℂ) *
        chirpletTransform (ictComponentDistribution hICT) (ictMulXSchwartz m.1 g) t ξ lam +
      ((iteratedDeriv 2 φ t : ℝ) : ℂ) *
        chirpletTransform (ictComponentDistribution hICT)
          (ictMulXSchwartz (m.1 + 1) g) t ξ lam)
  have heq : deriv (fun s : ℝ ↦
      chirpletTransform (ictComponentDistribution hICT) (ictMulXSchwartz m.1 g) s ξ lam) t =
      R + M := by dsimp only [R, M]; ring
  have hM : ‖M‖ ≤ ε * (2 * Real.pi * (deriv φ t * ictErrorE g G A φ ⟨m.1, by omega⟩ t +
      |iteratedDeriv 2 φ t| * ictErrorE g G A φ ⟨m.1 + 1, by omega⟩ t)) := by
    dsimp only [M]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      mul_left_comm ε (2 * Real.pi)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hICT.deriv_phi_pos t).le,
      Complex.norm_real, Real.norm_eq_abs]
    have ha := mul_le_mul_of_nonneg_left he0 (hICT.deriv_phi_pos t).le
    have hb := mul_le_mul_of_nonneg_left he1 (abs_nonneg (iteratedDeriv 2 φ t))
    linarith [show ε * (deriv φ t * ictErrorE g G A φ ⟨m.1, by omega⟩ t +
        |iteratedDeriv 2 φ t| * ictErrorE g G A φ ⟨m.1 + 1, by omega⟩ t) =
      deriv φ t * (ε * ictErrorE g G A φ ⟨m.1, by omega⟩ t) +
        |iteratedDeriv 2 φ t| * (ε * ictErrorE g G A φ ⟨m.1 + 1, by omega⟩ t) by ring]
  rw [heq, ictBoundF_def]
  refine (norm_add_le R M).trans ?_
  linarith [show ε * (supNormReal (deriv φ) *
      (windowMoment g m.1 + Real.pi * supNormReal A * windowMoment g (m.1 + 2)) +
      2 * Real.pi * (deriv φ t * ictErrorE g G A φ ⟨m.1, by omega⟩ t +
        |iteratedDeriv 2 φ t| * ictErrorE g G A φ ⟨m.1 + 1, by omega⟩ t)) =
    ε * supNormReal (deriv φ) *
      (windowMoment g m.1 + Real.pi * supNormReal A * windowMoment g (m.1 + 2)) +
      ε * (2 * Real.pi * (deriv φ t * ictErrorE g G A φ ⟨m.1, by omega⟩ t +
        |iteratedDeriv 2 φ t| * ictErrorE g G A φ ⟨m.1 + 1, by omega⟩ t)) by ring]

/-- Component-wise second-order time-derivative remainder estimate (`arxiv.tex:1342-1374`). -/
private theorem norm_iteratedDeriv_two_component_approx {ε : ℝ} {A φ : ℝ → ℝ}
    (hICT : IsEpsICT ε A φ) (g : 𝓢(ℝ, ℂ)) (t ξ lam : ℝ) :
    ‖iteratedDeriv 2 (fun s : ℝ ↦ chirpletTransform (ictComponentDistribution hICT) g s ξ lam) t -
      2 * Real.pi * Complex.I *
        (((iteratedDeriv 2 φ t : ℝ) : ℂ) *
            chirpletTransform (ictComponentDistribution hICT) g t ξ lam +
          ((deriv φ t : ℝ) : ℂ) *
            deriv (fun s : ℝ ↦ chirpletTransform (ictComponentDistribution hICT) g s ξ lam) t +
          ((iteratedDeriv 2 φ t : ℝ) : ℂ) *
            deriv (fun s : ℝ ↦
              chirpletTransform (ictComponentDistribution hICT) (ictMulXSchwartz 1 g) s ξ lam) t)‖ ≤
      ε * (supNormReal (deriv φ) * windowMoment g 0 +
        2 * Real.pi * supNormReal A * supNormReal (deriv φ) * windowMoment g 1 +
        2 * Real.pi * supNormReal (deriv φ) ^ 2 * windowMoment g 0 +
        Real.pi * supNormReal (deriv φ) *
          (supNormReal (deriv A) + 2 * Real.pi * supNormReal (deriv φ) * supNormReal A) *
          windowMoment g 2) := by
  rw [iteratedDeriv_two_chirpletTransform_ictComponent_t hICT g t ξ lam,
    (hasDerivAt_chirpletTransform_ictComponent_t hICT g t ξ lam).deriv,
    (hasDerivAt_chirpletTransform_ictComponent_t hICT (ictMulXSchwartz 1 g) t ξ lam).deriv,
    chirpletTransform_ictComponentDistribution_apply]
  have hε_nn : 0 ≤ ε := hICT.eps_pos.le
  have hsupφ_nn : 0 ≤ supNormReal (deriv φ) := supNormReal_nonneg (deriv φ)
  have hsupA_nn : 0 ≤ supNormReal A := supNormReal_nonneg A
  have hsupdA_nn : 0 ≤ supNormReal (deriv A) := supNormReal_nonneg (deriv A)
  have hA_cont : Continuous A := hICT.contDiff_A.continuous
  have hφ_cont : Continuous φ := hICT.contDiff_phi.continuous
  have hφ3 : ContDiff ℝ (2 + 1) φ := by
    rw [show (2 + 1 : WithTop ℕ∞) = 3 by norm_num]
    exact hICT.contDiff_phi
  have hdφ : ContDiff ℝ 2 (deriv φ) := hφ3.deriv'
  have hdφ_cont : Continuous (deriv φ) := hdφ.continuous
  have hd2φ : ContDiff ℝ 1 (iteratedDeriv 2 φ) := by
    have heq : iteratedDeriv 2 φ = deriv (deriv φ) := by
      ext y; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [heq]
    have hdφ2 : ContDiff ℝ (1 + 1) (deriv φ) := by
      rw [show (1 + 1 : WithTop ℕ∞) = 2 by norm_num]; exact hdφ
    exact hdφ2.deriv'
  have hd2φ1 : Differentiable ℝ (iteratedDeriv 2 φ) := hd2φ.differentiable one_ne_zero
  have hd2φ_cont : Continuous (iteratedDeriv 2 φ) := hd2φ.continuous
  have hdA_cont : Continuous (deriv A) := hICT.contDiff_A.continuous_deriv (by norm_num)
  have hd2A_cont : Continuous (iteratedDeriv 2 A) :=
    hICT.contDiff_A.continuous_iteratedDeriv (m := 2) le_rfl
  let R₁ : ℝ → ℂ := fun x : ℝ ↦
    ((iteratedDeriv 2 A x : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * φ x)
  let R₂ : ℝ → ℂ := fun x : ℝ ↦
    2 * Real.pi * Complex.I * ((iteratedDeriv 2 φ x - iteratedDeriv 2 φ t : ℝ) : ℂ) * (A x : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * φ x)
  let R₃ : ℝ → ℂ := fun x : ℝ ↦
    2 * Real.pi * Complex.I * ((deriv φ x : ℝ) : ℂ) * ((deriv A x : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * φ x)
  let R₄ : ℝ → ℂ := fun x : ℝ ↦
    2 * Real.pi * Complex.I *
      ((deriv φ x - deriv φ t - iteratedDeriv 2 φ t * (x - t) : ℝ) : ℂ) *
      ictComponentDeriv A φ x
  have hR₁_cont : Continuous R₁ := by unfold R₁; fun_prop
  have hR₂_cont : Continuous R₂ := by unfold R₂; fun_prop
  have hR₃_cont : Continuous R₃ := by unfold R₃; fun_prop
  have hR₄_cont : Continuous R₄ := by
    unfold R₄
    exact (continuous_const.mul (Complex.continuous_ofReal.comp
      ((hdφ_cont.sub continuous_const).sub
        (continuous_const.mul (continuous_id.sub continuous_const))))).mul
      (continuous_ictComponentDeriv hICT)
  have hR₁_bnd : ∀ x : ℝ, ‖R₁ x‖ ≤ (ε * supNormReal (deriv φ)) * |x - t| ^ 0 := by
    intro x
    dsimp only [R₁]
    rw [norm_mul]
    rw [norm_exp_two_pi_I_mul_real, mul_one, pow_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (hICT.abs_iteratedDeriv_two_A_le x).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_le_supNormReal hICT.bdd_deriv_phi x)) hICT.eps_pos.le)
  have hR₂_bnd : ∀ x : ℝ,
      ‖R₂ x‖ ≤ (2 * Real.pi * ε * supNormReal A * supNormReal (deriv φ)) * |x - t| ^ 1 := by
    intro x
    dsimp only [R₂]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp]
    have hre : (2 * Real.pi * Complex.I * (φ x : ℂ)).re = 0 := by
      have h1 : (2 * Real.pi * Complex.I * (φ x : ℂ) : ℂ) =
          ((2 * Real.pi * φ x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    simp only [hre, Real.exp_zero, mul_one, pow_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
      Real.norm_eq_abs, Real.norm_of_nonneg (hICT.A_pos x).le]
    have hmvt : |iteratedDeriv 2 φ x - iteratedDeriv 2 φ t| ≤
        (ε * supNormReal (deriv φ)) * |x - t| := by
      refine abs_sub_le_of_abs_deriv_le hd2φ1 (fun y ↦ ?_) t x
      rw [← iteratedDeriv_succ]
      exact (hICT.abs_iteratedDeriv_three_phi_le y).trans (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (abs_le_supNormReal hICT.bdd_deriv_phi y)) hICT.eps_pos.le)
    have hAx : A x ≤ supNormReal A := (le_abs_self _).trans (abs_le_supNormReal hICT.bdd_A x)
    calc 2 * Real.pi * |iteratedDeriv 2 φ x - iteratedDeriv 2 φ t| * A x
        ≤ 2 * Real.pi * (ε * supNormReal (deriv φ) * |x - t|) * supNormReal A := by
          have h2 := mul_le_mul_of_nonneg_left hmvt (by positivity : 0 ≤ 2 * Real.pi)
          exact mul_le_mul h2 hAx (hICT.A_pos x).le (by positivity)
      _ = (2 * Real.pi * ε * supNormReal A * supNormReal (deriv φ)) * |x - t| := by ring
  have hR₃_bnd : ∀ x : ℝ,
      ‖R₃ x‖ ≤ (2 * Real.pi * ε * supNormReal (deriv φ) ^ 2) * |x - t| ^ 0 := by
    intro x
    dsimp only [R₃]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp]
    have hre : (2 * Real.pi * Complex.I * (φ x : ℂ)).re = 0 := by
      have h1 : (2 * Real.pi * Complex.I * (φ x : ℂ) : ℂ) =
          ((2 * Real.pi * φ x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    simp only [hre, Real.exp_zero, mul_one, pow_zero, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
      Real.norm_eq_abs]
    have hφx : |deriv φ x| ≤ supNormReal (deriv φ) := abs_le_supNormReal hICT.bdd_deriv_phi x
    have hAx : |deriv A x| ≤ ε * supNormReal (deriv φ) :=
      (hICT.abs_deriv_A_le x).trans (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans hφx) hICT.eps_pos.le)
    calc 2 * Real.pi * |deriv φ x| * |deriv A x|
        ≤ 2 * Real.pi * supNormReal (deriv φ) * (ε * supNormReal (deriv φ)) := by
          have h2 := mul_le_mul_of_nonneg_left hφx (by positivity : 0 ≤ 2 * Real.pi)
          exact mul_le_mul h2 hAx (abs_nonneg _) (by positivity)
      _ = 2 * Real.pi * ε * supNormReal (deriv φ) ^ 2 := by ring
  have hR₄_bnd : ∀ x : ℝ,
      ‖R₄ x‖ ≤ (Real.pi * ε * supNormReal (deriv φ) *
        (supNormReal (deriv A) + 2 * Real.pi * supNormReal (deriv φ) * supNormReal A)) *
        |x - t| ^ 2 := by
    intro x
    dsimp only [R₄]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Real.norm_eq_abs]
    have hdφ3 : ∀ y : ℝ, |iteratedDeriv 2 (deriv φ) y| ≤ ε * supNormReal (deriv φ) := by
      intro y
      rw [← iteratedDeriv_succ']
      exact (hICT.abs_iteratedDeriv_three_phi_le y).trans (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (abs_le_supNormReal hICT.bdd_deriv_phi y)) hICT.eps_pos.le)
    have htay := abs_sub_sub_deriv_mul_le hdφ hdφ3 t x
    have heq_d2 : deriv (deriv φ) t = iteratedDeriv 2 φ t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [heq_d2] at htay
    have hf'_bnd : ‖ictComponentDeriv A φ x‖ ≤
        supNormReal (deriv A) + 2 * Real.pi * supNormReal (deriv φ) * supNormReal A := by
      rw [ictComponentDeriv_apply, norm_mul, Complex.norm_exp]
      have hre : (2 * Real.pi * Complex.I * (φ x : ℂ)).re = 0 := by
        have h1 : (2 * Real.pi * Complex.I * (φ x : ℂ) : ℂ) =
            ((2 * Real.pi * φ x : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h1, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      rw [hre, Real.exp_zero, mul_one]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_le_supNormReal hICT.bdd_deriv_A x
      · simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Real.norm_eq_abs,
          Real.norm_of_nonneg (hICT.A_pos x).le]
        have h1 := abs_le_supNormReal hICT.bdd_deriv_phi x
        have h2 : A x ≤ supNormReal A := (le_abs_self _).trans (abs_le_supNormReal hICT.bdd_A x)
        have hprod : |deriv φ x| * A x ≤ supNormReal (deriv φ) * supNormReal A :=
          mul_le_mul h1 h2 (hICT.A_pos x).le hsupφ_nn
        rw [mul_assoc (2 * Real.pi) |deriv φ x| (A x),
          mul_assoc (2 * Real.pi) (supNormReal (deriv φ)) (supNormReal A)]
        exact mul_le_mul_of_nonneg_left hprod (by positivity)
    calc 2 * Real.pi * |deriv φ x - deriv φ t - iteratedDeriv 2 φ t * (x - t)| *
            ‖ictComponentDeriv A φ x‖
        ≤ 2 * Real.pi * (ε * supNormReal (deriv φ) / 2 * |x - t| ^ 2) *
            (supNormReal (deriv A) + 2 * Real.pi * supNormReal (deriv φ) * supNormReal A) := by
          have h2 := mul_le_mul_of_nonneg_left htay (by positivity : 0 ≤ 2 * Real.pi)
          exact mul_le_mul h2 hf'_bnd (norm_nonneg _) (by positivity)
      _ = (Real.pi * ε * supNormReal (deriv φ) *
            (supNormReal (deriv A) + 2 * Real.pi * supNormReal (deriv φ) * supNormReal A)) *
            |x - t| ^ 2 := by ring
  let W : ℝ → ℂ := fun x : ℝ ↦ star (g (x - t)) *
    Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
      Real.pi * Complex.I * lam * (x - t) ^ 2)
  have hg0 : ictMulXSchwartz 0 g = g := by ext x; simp [ictMulXSchwartz_apply]
  have hg1 : ictMulXSchwartz 0 (ictMulXSchwartz 1 g) = ictMulXSchwartz 1 g := by
    ext x; simp [ictMulXSchwartz_apply]
  have hint_2nd : Integrable (fun x : ℝ ↦
      ictComponentSecondDeriv A φ x * star (g (x - t)) *
        Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
          Real.pi * Complex.I * lam * (x - t) ^ 2)) volume := by
    have h := integrable_mul_chirpWindow_of_bound (continuous_ictComponentSecondDeriv hICT)
      t (fun x ↦ by
        rw [pow_zero, mul_one]
        exact (bdd_ictComponentSecondDeriv hICT).choose_spec x) g 0 ξ lam
    rwa [hg0] at h
  have hint_a : Integrable (fun x : ℝ ↦
      ictComponent A φ x * star (g (x - t)) *
        Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
          Real.pi * Complex.I * lam * (x - t) ^ 2)) volume := by
    rcases hICT.bdd_A with ⟨M_A, hM_A⟩
    have h := integrable_mul_chirpWindow_of_bound (continuous_ictComponent hICT) t
      (fun x ↦ by
        rw [norm_ictComponent_of_pos (hICT.A_pos x), pow_zero, mul_one]
        exact (le_abs_self _).trans (hM_A x)) g 0 ξ lam
    rwa [hg0] at h
  have hint_b : Integrable (fun x : ℝ ↦
      ictComponentDeriv A φ x * star (g (x - t)) *
        Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
          Real.pi * Complex.I * lam * (x - t) ^ 2)) volume := by
    have h := integrable_mul_chirpWindow_of_bound (continuous_ictComponentDeriv hICT)
      t (fun x ↦ by
        rw [pow_zero, mul_one]
        exact (bdd_ictComponentDeriv hICT).choose_spec x) g 0 ξ lam
    rwa [hg0] at h
  have hint_c : Integrable (fun x : ℝ ↦
      ictComponentDeriv A φ x * star (ictMulXSchwartz 1 g (x - t)) *
        Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
          Real.pi * Complex.I * lam * (x - t) ^ 2)) volume := by
    have h := integrable_mul_chirpWindow_of_bound (continuous_ictComponentDeriv hICT)
      t (fun x ↦ by
        rw [pow_zero, mul_one]
        exact (bdd_ictComponentDeriv hICT).choose_spec x) (ictMulXSchwartz 1 g) 0 ξ lam
    rwa [hg1] at h
  have hint_R₁ : Integrable (fun x : ℝ ↦ R₁ x * W x) volume := by
    dsimp only [W]; simp_rw [← mul_assoc]
    have h := integrable_mul_chirpWindow_of_bound hR₁_cont t hR₁_bnd g 0 ξ lam
    rwa [hg0] at h
  have hint_R₂ : Integrable (fun x : ℝ ↦ R₂ x * W x) volume := by
    dsimp only [W]; simp_rw [← mul_assoc]
    have h := integrable_mul_chirpWindow_of_bound hR₂_cont t hR₂_bnd g 0 ξ lam
    rwa [hg0] at h
  have hint_R₃ : Integrable (fun x : ℝ ↦ R₃ x * W x) volume := by
    dsimp only [W]; simp_rw [← mul_assoc]
    have h := integrable_mul_chirpWindow_of_bound hR₃_cont t hR₃_bnd g 0 ξ lam
    rwa [hg0] at h
  have hint_R₄ : Integrable (fun x : ℝ ↦ R₄ x * W x) volume := by
    dsimp only [W]; simp_rw [← mul_assoc]
    have h := integrable_mul_chirpWindow_of_bound hR₄_cont t hR₄_bnd g 0 ξ lam
    rwa [hg0] at h
  have hdiff_eq :
      (∫ x : ℝ, ictComponentSecondDeriv A φ x * star (g (x - t)) *
          Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
            Real.pi * Complex.I * lam * (x - t) ^ 2)) -
        2 * Real.pi * Complex.I *
          (((iteratedDeriv 2 φ t : ℝ) : ℂ) *
              (∫ x : ℝ, ictComponent A φ x * star (g (x - t)) *
                Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
                  Real.pi * Complex.I * lam * (x - t) ^ 2)) +
            ((deriv φ t : ℝ) : ℂ) *
              (∫ x : ℝ, ictComponentDeriv A φ x * star (g (x - t)) *
                Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
                  Real.pi * Complex.I * lam * (x - t) ^ 2)) +
            ((iteratedDeriv 2 φ t : ℝ) : ℂ) *
              (∫ x : ℝ, ictComponentDeriv A φ x * star (ictMulXSchwartz 1 g (x - t)) *
                Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
                  Real.pi * Complex.I * lam * (x - t) ^ 2))) =
      (∫ x : ℝ, R₁ x * W x) + (∫ x : ℝ, R₂ x * W x) +
        (∫ x : ℝ, R₃ x * W x) + (∫ x : ℝ, R₄ x * W x) := by
    let cA : ℂ := ((iteratedDeriv 2 φ t : ℝ) : ℂ)
    let cB : ℂ := ((deriv φ t : ℝ) : ℂ)
    have hint_A : Integrable (fun x : ℝ ↦ cA * (ictComponent A φ x * star (g (x - t)) *
        Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
          Real.pi * Complex.I * lam * (x - t) ^ 2))) volume := hint_a.const_mul cA
    have hint_B : Integrable (fun x : ℝ ↦ cB * (ictComponentDeriv A φ x * star (g (x - t)) *
        Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
          Real.pi * Complex.I * lam * (x - t) ^ 2))) volume := hint_b.const_mul cB
    have hint_C : Integrable (fun x : ℝ ↦
        cA * (ictComponentDeriv A φ x * star (ictMulXSchwartz 1 g (x - t)) *
          Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
            Real.pi * Complex.I * lam * (x - t) ^ 2))) volume := hint_c.const_mul cA
    have hint_AB : Integrable (fun x : ℝ ↦
        cA * (ictComponent A φ x * star (g (x - t)) *
            Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
              Real.pi * Complex.I * lam * (x - t) ^ 2)) +
          cB * (ictComponentDeriv A φ x * star (g (x - t)) *
            Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
              Real.pi * Complex.I * lam * (x - t) ^ 2))) volume := hint_A.add hint_B
    have hint_ABC : Integrable (fun x : ℝ ↦
        cA * (ictComponent A φ x * star (g (x - t)) *
            Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
              Real.pi * Complex.I * lam * (x - t) ^ 2)) +
          cB * (ictComponentDeriv A φ x * star (g (x - t)) *
            Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
              Real.pi * Complex.I * lam * (x - t) ^ 2)) +
          cA * (ictComponentDeriv A φ x * star (ictMulXSchwartz 1 g (x - t)) *
            Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
              Real.pi * Complex.I * lam * (x - t) ^ 2))) volume := hint_AB.add hint_C
    have hlin : 2 * Real.pi * Complex.I *
          (cA * (∫ x : ℝ, ictComponent A φ x * star (g (x - t)) *
                Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
                  Real.pi * Complex.I * lam * (x - t) ^ 2)) +
            cB * (∫ x : ℝ, ictComponentDeriv A φ x * star (g (x - t)) *
                Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
                  Real.pi * Complex.I * lam * (x - t) ^ 2)) +
            cA * (∫ x : ℝ, ictComponentDeriv A φ x * star (ictMulXSchwartz 1 g (x - t)) *
                Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
                  Real.pi * Complex.I * lam * (x - t) ^ 2))) =
        ∫ x : ℝ, 2 * Real.pi * Complex.I *
          (cA * (ictComponent A φ x * star (g (x - t)) *
                Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
                  Real.pi * Complex.I * lam * (x - t) ^ 2)) +
            cB * (ictComponentDeriv A φ x * star (g (x - t)) *
                Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
                  Real.pi * Complex.I * lam * (x - t) ^ 2)) +
            cA * (ictComponentDeriv A φ x * star (ictMulXSchwartz 1 g (x - t)) *
                Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
                  Real.pi * Complex.I * lam * (x - t) ^ 2))) := by
      rw [← integral_const_mul cA, ← integral_const_mul cB, ← integral_const_mul cA,
        ← integral_add hint_A hint_B, ← integral_add hint_AB hint_C,
        ← integral_const_mul (2 * Real.pi * Complex.I)]
    change (∫ x : ℝ, ictComponentSecondDeriv A φ x * star (g (x - t)) *
          Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
            Real.pi * Complex.I * lam * (x - t) ^ 2)) -
        2 * Real.pi * Complex.I *
          (cA * (∫ x : ℝ, ictComponent A φ x * star (g (x - t)) *
                Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
                  Real.pi * Complex.I * lam * (x - t) ^ 2)) +
            cB * (∫ x : ℝ, ictComponentDeriv A φ x * star (g (x - t)) *
                Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
                  Real.pi * Complex.I * lam * (x - t) ^ 2)) +
            cA * (∫ x : ℝ, ictComponentDeriv A φ x * star (ictMulXSchwartz 1 g (x - t)) *
                Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
                  Real.pi * Complex.I * lam * (x - t) ^ 2))) = _
    have hint_R₁₂ : Integrable (fun x : ℝ ↦ R₁ x * W x + R₂ x * W x) volume :=
      hint_R₁.add hint_R₂
    have hint_R₁₂₃ : Integrable
        (fun x : ℝ ↦ R₁ x * W x + R₂ x * W x + R₃ x * W x) volume :=
      hint_R₁₂.add hint_R₃
    rw [hlin, ← integral_sub hint_2nd (hint_ABC.const_mul (2 * Real.pi * Complex.I)),
      ← integral_add hint_R₁ hint_R₂, ← integral_add hint_R₁₂ hint_R₃,
      ← integral_add hint_R₁₂₃ hint_R₄]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [R₁, R₂, R₃, R₄, W, cA, cB]
    simp only [ictComponentSecondDeriv_apply, ictComponentDeriv_apply,
      ictComponent_apply, ictMulXSchwartz_apply, pow_one, Complex.ofReal_sub,
      Complex.ofReal_mul, star_mul, Complex.star_def, map_sub, Complex.conj_ofReal]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hdiff_eq]
  simp only [W, ← mul_assoc]
  have hb1 := norm_integral_mul_chirpWindow_le hR₁_cont t hR₁_bnd g 0 ξ lam
  have hb2 := norm_integral_mul_chirpWindow_le hR₂_cont t hR₂_bnd g 0 ξ lam
  have hb3 := norm_integral_mul_chirpWindow_le hR₃_cont t hR₃_bnd g 0 ξ lam
  have hb4 := norm_integral_mul_chirpWindow_le hR₄_cont t hR₄_bnd g 0 ξ lam
  rw [hg0, zero_add] at hb1 hb2 hb3 hb4
  have htri : ‖(∫ x : ℝ, R₁ x * (star (g (x - t)) *
          Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
            Real.pi * Complex.I * lam * (x - t) ^ 2))) +
        (∫ x : ℝ, R₂ x * (star (g (x - t)) *
          Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
            Real.pi * Complex.I * lam * (x - t) ^ 2))) +
        (∫ x : ℝ, R₃ x * (star (g (x - t)) *
          Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
            Real.pi * Complex.I * lam * (x - t) ^ 2))) +
        (∫ x : ℝ, R₄ x * (star (g (x - t)) *
          Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
            Real.pi * Complex.I * lam * (x - t) ^ 2)))‖ ≤
      ‖∫ x : ℝ, R₁ x * (star (g (x - t)) *
          Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
            Real.pi * Complex.I * lam * (x - t) ^ 2))‖ +
        ‖∫ x : ℝ, R₂ x * (star (g (x - t)) *
          Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
            Real.pi * Complex.I * lam * (x - t) ^ 2))‖ +
        ‖∫ x : ℝ, R₃ x * (star (g (x - t)) *
          Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
            Real.pi * Complex.I * lam * (x - t) ^ 2))‖ +
        ‖∫ x : ℝ, R₄ x * (star (g (x - t)) *
          Complex.exp (-2 * Real.pi * Complex.I * ξ * (x - t) -
            Real.pi * Complex.I * lam * (x - t) ^ 2))‖ :=
    (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  simp only [← mul_assoc] at htri
  refine htri.trans ?_
  linarith [show ε * (supNormReal (deriv φ) * windowMoment g 0 +
      2 * Real.pi * supNormReal A * supNormReal (deriv φ) * windowMoment g 1 +
      2 * Real.pi * supNormReal (deriv φ) ^ 2 * windowMoment g 0 +
      Real.pi * supNormReal (deriv φ) *
        (supNormReal (deriv A) + 2 * Real.pi * supNormReal (deriv φ) * supNormReal A) *
        windowMoment g 2) =
    (ε * supNormReal (deriv φ)) * windowMoment g 0 +
      (2 * Real.pi * ε * supNormReal A * supNormReal (deriv φ)) * windowMoment g 1 +
      (2 * Real.pi * ε * supNormReal (deriv φ) ^ 2) * windowMoment g 0 +
      (Real.pi * ε * supNormReal (deriv φ) *
        (supNormReal (deriv A) + 2 * Real.pi * supNormReal (deriv φ) * supNormReal A)) *
        windowMoment g 2 by ring]

/-- Appendix Lemma 4 (`arxiv.tex:1322-1409`): for `(t, ξ, λ) ∈ Z_k` and `√Δ = ε⁻¹`,
`‖∂_{tt}^2 T_f^{(g)}(t, ξ, λ) - 2π i (φ_k''(t) T_f^{(g)}(t, ξ, λ) +`
`φ_k'(t) ∂_t T_f^{(g)}(t, ξ, λ) + φ_k''(t) ∂_t T_f^{(xg)}(t, ξ, λ))‖ ≤ ε * B_{k, 2}(t)`. -/
theorem norm_iteratedDeriv_two_chirpletTransform_approx {K : ℕ} {ε Δ : ℝ}
    {A φ : Fin K → ℝ → ℝ} (hWS : IsWellSeparatedICTSuperposition ε Δ A φ)
    {g : 𝓢(ℝ, ℂ)} {G : Fin 3 → ℝ} (hG : HasWindowDecay g G)
    (hΔ : Real.sqrt Δ = ε⁻¹) {k : Fin K} {t ξ lam : ℝ}
    (hin : (t, ξ, lam) ∈ resonantZone (φ k) Δ) :
    ‖iteratedDeriv 2 (fun s : ℝ ↦
          chirpletTransform (ictSuperpositionDistribution hWS) g s ξ lam) t -
        2 * Real.pi * Complex.I *
          (((iteratedDeriv 2 (φ k) t : ℝ) : ℂ) *
              chirpletTransform (ictSuperpositionDistribution hWS) g t ξ lam +
            ((deriv (φ k) t : ℝ) : ℂ) *
              deriv (fun s : ℝ ↦
                chirpletTransform (ictSuperpositionDistribution hWS) g s ξ lam) t +
            ((iteratedDeriv 2 (φ k) t : ℝ) : ℂ) *
              deriv (fun s : ℝ ↦
                chirpletTransform (ictSuperpositionDistribution hWS)
                  (ictMulXSchwartz 1 g) s ξ lam) t)‖ ≤
      ε * ictBoundB2 g G A φ k t := by
  have hg0 : ictMulXSchwartz 0 g = g := by ext x; simp [ictMulXSchwartz_apply]
  have hderiv_sum : ∀ ψ : 𝓢(ℝ, ℂ),
      deriv (fun s : ℝ ↦ chirpletTransform (ictSuperpositionDistribution hWS) ψ s ξ lam) t =
        ∑ j : Fin K, deriv (fun s : ℝ ↦
          chirpletTransform (ictComponentDistribution (hWS.ict j)) ψ s ξ lam) t := by
    intro ψ
    have hfun : (fun s : ℝ ↦ chirpletTransform (ictSuperpositionDistribution hWS) ψ s ξ lam) =
        ∑ j : Fin K, fun s : ℝ ↦
          chirpletTransform (ictComponentDistribution (hWS.ict j)) ψ s ξ lam := by
      ext s; rw [chirpletTransform_ictSuperpositionDistribution_eq_sum, Finset.sum_apply]
    rw [hfun]
    exact deriv_sum fun j _ ↦
      (hasDerivAt_chirpletTransform_ictComponent_t (hWS.ict j) ψ t ξ lam).differentiableAt
  have hd2_sum :
      iteratedDeriv 2 (fun s : ℝ ↦
          chirpletTransform (ictSuperpositionDistribution hWS) g s ξ lam) t =
        ∑ j : Fin K, iteratedDeriv 2 (fun s : ℝ ↦
          chirpletTransform (ictComponentDistribution (hWS.ict j)) g s ξ lam) t := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    have hfun : deriv (fun u : ℝ ↦
          chirpletTransform (ictSuperpositionDistribution hWS) g u ξ lam) =
        ∑ j : Fin K, deriv (fun u : ℝ ↦
          chirpletTransform (ictComponentDistribution (hWS.ict j)) g u ξ lam) := by
      ext s
      have hs : (fun u : ℝ ↦ chirpletTransform (ictSuperpositionDistribution hWS) g u ξ lam) =
          ∑ j : Fin K, fun u : ℝ ↦
            chirpletTransform (ictComponentDistribution (hWS.ict j)) g u ξ lam := by
        ext u; rw [chirpletTransform_ictSuperpositionDistribution_eq_sum, Finset.sum_apply]
      rw [hs, Finset.sum_apply]
      exact deriv_sum fun j _ ↦
        (hasDerivAt_chirpletTransform_ictComponent_t (hWS.ict j) g s ξ lam).differentiableAt
    rw [hfun, deriv_sum fun j _ ↦
      (hasDerivAt_deriv_t_chirpletTransform_ictComponent (hWS.ict j) g t ξ lam).differentiableAt]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_succ', iteratedDeriv_one]
  let T_all : ℂ :=
    iteratedDeriv 2 (fun s : ℝ ↦
        chirpletTransform (ictSuperpositionDistribution hWS) g s ξ lam) t -
      2 * Real.pi * Complex.I * ∑ j : Fin K,
        (((iteratedDeriv 2 (φ j) t : ℝ) : ℂ) *
            chirpletTransform (ictComponentDistribution (hWS.ict j)) g t ξ lam +
          ((deriv (φ j) t : ℝ) : ℂ) *
            deriv (fun s : ℝ ↦
              chirpletTransform (ictComponentDistribution (hWS.ict j)) g s ξ lam) t +
          ((iteratedDeriv 2 (φ j) t : ℝ) : ℂ) *
            deriv (fun s : ℝ ↦
              chirpletTransform (ictComponentDistribution (hWS.ict j))
                (ictMulXSchwartz 1 g) s ξ lam) t)
  let T_off : ℂ := 2 * Real.pi * Complex.I * ∑ l ∈ Finset.univ.erase k,
    (((iteratedDeriv 2 (φ l) t : ℝ) : ℂ) *
        chirpletTransform (ictComponentDistribution (hWS.ict l)) g t ξ lam +
      ((deriv (φ l) t : ℝ) : ℂ) *
        deriv (fun s : ℝ ↦
          chirpletTransform (ictComponentDistribution (hWS.ict l)) g s ξ lam) t +
      ((iteratedDeriv 2 (φ l) t : ℝ) : ℂ) *
        deriv (fun s : ℝ ↦
          chirpletTransform (ictComponentDistribution (hWS.ict l))
            (ictMulXSchwartz 1 g) s ξ lam) t)
  let T_tail : ℂ := 2 * Real.pi * Complex.I *
    (((iteratedDeriv 2 (φ k) t : ℝ) : ℂ) *
        (chirpletTransform (ictComponentDistribution (hWS.ict k)) g t ξ lam -
          chirpletTransform (ictSuperpositionDistribution hWS) g t ξ lam) +
      ((deriv (φ k) t : ℝ) : ℂ) *
        (deriv (fun s : ℝ ↦
            chirpletTransform (ictComponentDistribution (hWS.ict k)) g s ξ lam) t -
          deriv (fun s : ℝ ↦
            chirpletTransform (ictSuperpositionDistribution hWS) g s ξ lam) t) +
      ((iteratedDeriv 2 (φ k) t : ℝ) : ℂ) *
        (deriv (fun s : ℝ ↦
            chirpletTransform (ictComponentDistribution (hWS.ict k))
              (ictMulXSchwartz 1 g) s ξ lam) t -
          deriv (fun s : ℝ ↦
            chirpletTransform (ictSuperpositionDistribution hWS)
              (ictMulXSchwartz 1 g) s ξ lam) t))
  have hsplit :
      iteratedDeriv 2 (fun s : ℝ ↦
          chirpletTransform (ictSuperpositionDistribution hWS) g s ξ lam) t -
        2 * Real.pi * Complex.I *
          (((iteratedDeriv 2 (φ k) t : ℝ) : ℂ) *
              chirpletTransform (ictSuperpositionDistribution hWS) g t ξ lam +
            ((deriv (φ k) t : ℝ) : ℂ) *
              deriv (fun s : ℝ ↦
                chirpletTransform (ictSuperpositionDistribution hWS) g s ξ lam) t +
            ((iteratedDeriv 2 (φ k) t : ℝ) : ℂ) *
              deriv (fun s : ℝ ↦
                chirpletTransform (ictSuperpositionDistribution hWS)
                  (ictMulXSchwartz 1 g) s ξ lam) t) =
      T_all + T_off + T_tail := by
    dsimp only [T_all, T_off, T_tail]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    ring
  have hb_all : ‖T_all‖ ≤ ε * ictOmega2 g A φ := by
    dsimp only [T_all]
    rw [hd2_sum, ictOmega2_def, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    exact norm_iteratedDeriv_two_component_approx (hWS.ict j) g t ξ lam
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hb_off : ‖T_off‖ ≤ ε * (2 * Real.pi * ∑ l ∈ Finset.univ.erase k,
      (|iteratedDeriv 2 (φ l) t| * ictErrorE g G (A l) (φ l) 0 t +
        deriv (φ l) t * ictBoundF g G (A l) (φ l) 0 t +
        |iteratedDeriv 2 (φ l) t| * ictBoundF g G (A l) (φ l) 1 t)) := by
    dsimp only [T_off]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      mul_left_comm ε (2 * Real.pi), Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_))
      h2pi
    have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
    have hoff : (t, ξ, lam) ∉ resonantZone (φ l) Δ :=
      Set.disjoint_left.mp (resonantZone_disjoint hWS hlk.symm) hin
    have he0 := norm_chirpletTransform_ictComponent_off_zone (hWS.ict l) hG hΔ 0 hoff
    have hf0 := norm_deriv_t_ictComponent_off_zone (hWS.ict l) hG hΔ 0 hoff
    have hf1 := norm_deriv_t_ictComponent_off_zone (hWS.ict l) hG hΔ 1 hoff
    simp only [Fin.val_zero] at he0 hf0
    simp only [Fin.val_one] at hf1
    rw [hg0] at he0 hf0
    have htri : ‖((iteratedDeriv 2 (φ l) t : ℝ) : ℂ) *
          chirpletTransform (ictComponentDistribution (hWS.ict l)) g t ξ lam +
        ((deriv (φ l) t : ℝ) : ℂ) *
          deriv (fun s : ℝ ↦
            chirpletTransform (ictComponentDistribution (hWS.ict l)) g s ξ lam) t +
        ((iteratedDeriv 2 (φ l) t : ℝ) : ℂ) *
          deriv (fun s : ℝ ↦
            chirpletTransform (ictComponentDistribution (hWS.ict l))
              (ictMulXSchwartz 1 g) s ξ lam) t‖ ≤
        |iteratedDeriv 2 (φ l) t| * (ε * ictErrorE g G (A l) (φ l) 0 t) +
          deriv (φ l) t * (ε * ictBoundF g G (A l) (φ l) 0 t) +
          |iteratedDeriv 2 (φ l) t| * (ε * ictBoundF g G (A l) (φ l) 1 t) := by
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ((hWS.ict l).deriv_phi_pos t).le]
      have h1 := mul_le_mul_of_nonneg_left he0 (abs_nonneg (iteratedDeriv 2 (φ l) t))
      have h2 := mul_le_mul_of_nonneg_left hf0 ((hWS.ict l).deriv_phi_pos t).le
      have h3 := mul_le_mul_of_nonneg_left hf1 (abs_nonneg (iteratedDeriv 2 (φ l) t))
      linarith
    linarith [show ε * (|iteratedDeriv 2 (φ l) t| * ictErrorE g G (A l) (φ l) 0 t +
        deriv (φ l) t * ictBoundF g G (A l) (φ l) 0 t +
        |iteratedDeriv 2 (φ l) t| * ictBoundF g G (A l) (φ l) 1 t) =
      |iteratedDeriv 2 (φ l) t| * (ε * ictErrorE g G (A l) (φ l) 0 t) +
        deriv (φ l) t * (ε * ictBoundF g G (A l) (φ l) 0 t) +
        |iteratedDeriv 2 (φ l) t| * (ε * ictBoundF g G (A l) (φ l) 1 t) by ring]
  have hb_tail : ‖T_tail‖ ≤ ε * (2 * Real.pi *
      (|iteratedDeriv 2 (φ k) t| * ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 0 t +
        deriv (φ k) t * ∑ l ∈ Finset.univ.erase k, ictBoundF g G (A l) (φ l) 0 t +
        |iteratedDeriv 2 (φ k) t| * ∑ l ∈ Finset.univ.erase k, ictBoundF g G (A l) (φ l) 1 t)) := by
    dsimp only [T_tail]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      mul_left_comm ε (2 * Real.pi)]
    have hsub_e0 := norm_chirpletTransform_ictSuperposition_sub_component hWS hG hΔ 0 hin
    simp only [Fin.val_zero] at hsub_e0
    rw [hg0, norm_sub_rev] at hsub_e0
    have hsub_f0 : ‖deriv (fun s : ℝ ↦
          chirpletTransform (ictComponentDistribution (hWS.ict k)) g s ξ lam) t -
        deriv (fun s : ℝ ↦
          chirpletTransform (ictSuperpositionDistribution hWS) g s ξ lam) t‖ ≤
        ε * ∑ l ∈ Finset.univ.erase k, ictBoundF g G (A l) (φ l) 0 t := by
      rw [norm_sub_rev, hderiv_sum g,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), add_sub_cancel_left,
        Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
      have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
      have hoff : (t, ξ, lam) ∉ resonantZone (φ l) Δ :=
        Set.disjoint_left.mp (resonantZone_disjoint hWS hlk.symm) hin
      have hf0 := norm_deriv_t_ictComponent_off_zone (hWS.ict l) hG hΔ 0 hoff
      simp only [Fin.val_zero] at hf0
      rwa [hg0] at hf0
    have hsub_f1 : ‖deriv (fun s : ℝ ↦
          chirpletTransform (ictComponentDistribution (hWS.ict k))
            (ictMulXSchwartz 1 g) s ξ lam) t -
        deriv (fun s : ℝ ↦
          chirpletTransform (ictSuperpositionDistribution hWS)
            (ictMulXSchwartz 1 g) s ξ lam) t‖ ≤
        ε * ∑ l ∈ Finset.univ.erase k, ictBoundF g G (A l) (φ l) 1 t := by
      rw [norm_sub_rev, hderiv_sum (ictMulXSchwartz 1 g),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), add_sub_cancel_left,
        Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
      have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
      have hoff : (t, ξ, lam) ∉ resonantZone (φ l) Δ :=
        Set.disjoint_left.mp (resonantZone_disjoint hWS hlk.symm) hin
      have hf1 := norm_deriv_t_ictComponent_off_zone (hWS.ict l) hG hΔ 1 hoff
      simp only [Fin.val_one] at hf1
      exact hf1
    refine mul_le_mul_of_nonneg_left ?_ h2pi
    have htri : ‖((iteratedDeriv 2 (φ k) t : ℝ) : ℂ) *
          (chirpletTransform (ictComponentDistribution (hWS.ict k)) g t ξ lam -
            chirpletTransform (ictSuperpositionDistribution hWS) g t ξ lam) +
        ((deriv (φ k) t : ℝ) : ℂ) *
          (deriv (fun s : ℝ ↦
              chirpletTransform (ictComponentDistribution (hWS.ict k)) g s ξ lam) t -
            deriv (fun s : ℝ ↦
              chirpletTransform (ictSuperpositionDistribution hWS) g s ξ lam) t) +
        ((iteratedDeriv 2 (φ k) t : ℝ) : ℂ) *
          (deriv (fun s : ℝ ↦
              chirpletTransform (ictComponentDistribution (hWS.ict k))
                (ictMulXSchwartz 1 g) s ξ lam) t -
            deriv (fun s : ℝ ↦
              chirpletTransform (ictSuperpositionDistribution hWS)
                (ictMulXSchwartz 1 g) s ξ lam) t)‖ ≤
        |iteratedDeriv 2 (φ k) t| * (ε * ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 0 t) +
          deriv (φ k) t * (ε * ∑ l ∈ Finset.univ.erase k, ictBoundF g G (A l) (φ l) 0 t) +
          |iteratedDeriv 2 (φ k) t| *
            (ε * ∑ l ∈ Finset.univ.erase k, ictBoundF g G (A l) (φ l) 1 t) := by
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ((hWS.ict k).deriv_phi_pos t).le]
      have h1 := mul_le_mul_of_nonneg_left hsub_e0 (abs_nonneg (iteratedDeriv 2 (φ k) t))
      have h2 := mul_le_mul_of_nonneg_left hsub_f0 ((hWS.ict k).deriv_phi_pos t).le
      have h3 := mul_le_mul_of_nonneg_left hsub_f1 (abs_nonneg (iteratedDeriv 2 (φ k) t))
      linarith
    linarith [show ε * (|iteratedDeriv 2 (φ k) t| *
          ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 0 t +
        deriv (φ k) t * ∑ l ∈ Finset.univ.erase k, ictBoundF g G (A l) (φ l) 0 t +
        |iteratedDeriv 2 (φ k) t| * ∑ l ∈ Finset.univ.erase k, ictBoundF g G (A l) (φ l) 1 t) =
      |iteratedDeriv 2 (φ k) t| * (ε * ∑ l ∈ Finset.univ.erase k, ictErrorE g G (A l) (φ l) 0 t) +
        deriv (φ k) t * (ε * ∑ l ∈ Finset.univ.erase k, ictBoundF g G (A l) (φ l) 0 t) +
        |iteratedDeriv 2 (φ k) t| *
          (ε * ∑ l ∈ Finset.univ.erase k, ictBoundF g G (A l) (φ l) 1 t) by ring]
  rw [hsplit, ictBoundB2_def]
  have htri : ‖T_all + T_off + T_tail‖ ≤ ‖T_all‖ + ‖T_off‖ + ‖T_tail‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-! ### Uniform global bounds on CT and its time derivative for `ictSuperpositionDistribution` -/

/-- Uniform global upper bound on `‖chirpletTransform (ictSuperpositionDistribution hWS) ψ t ξ lam‖`
independent of `(t, ξ, lam)` (`arxiv.tex:1436`, `1459`). -/
theorem norm_chirpletTransform_ictSuperposition_bdd {K : ℕ} {ε Δ : ℝ}
    {A φ : Fin K → ℝ → ℝ} (hWS : IsWellSeparatedICTSuperposition ε Δ A φ)
    (ψ : 𝓢(ℝ, ℂ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ξ lam : ℝ,
      ‖chirpletTransform (ictSuperpositionDistribution hWS) ψ t ξ lam‖ ≤ M := by
  have hψ0 : ictMulXSchwartz 0 ψ = ψ := by ext x; simp [ictMulXSchwartz_apply]
  refine ⟨(∑ k : Fin K, supNormReal (A k)) * windowMoment ψ 0, ?_, fun t ξ lam ↦ ?_⟩
  · have h1 : 0 ≤ ∑ k : Fin K, supNormReal (A k) :=
      Finset.sum_nonneg fun k _ ↦ supNormReal_nonneg (A k)
    have h2 := windowMoment_nonneg ψ 0
    positivity
  · rw [chirpletTransform_ictSuperpositionDistribution_eq_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [chirpletTransform_ictComponentDistribution_apply]
    have h := norm_integral_mul_chirpWindow_le (continuous_ictComponent (hWS.ict k)) t
      (fun x ↦ by
        rw [norm_ictComponent_of_pos ((hWS.ict k).A_pos x), pow_zero, mul_one]
        exact (le_abs_self _).trans (abs_le_supNormReal (hWS.ict k).bdd_A x)) ψ 0 ξ lam
    rwa [hψ0, zero_add] at h

/-- Uniform global upper bound on
`‖deriv (fun s : ℝ ↦ chirpletTransform (ictSuperpositionDistribution hWS) ψ s ξ lam) t‖`
independent of `(t, ξ, lam)` (`arxiv.tex:1436`). -/
theorem norm_deriv_t_chirpletTransform_ictSuperposition_bdd {K : ℕ} {ε Δ : ℝ}
    {A φ : Fin K → ℝ → ℝ} (hWS : IsWellSeparatedICTSuperposition ε Δ A φ)
    (ψ : 𝓢(ℝ, ℂ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ξ lam : ℝ,
      ‖deriv (fun s : ℝ ↦
          chirpletTransform (ictSuperpositionDistribution hWS) ψ s ξ lam) t‖ ≤ M := by
  have hψ0 : ictMulXSchwartz 0 ψ = ψ := by ext x; simp [ictMulXSchwartz_apply]
  refine ⟨(∑ k : Fin K, (supNormReal (deriv (A k)) +
      2 * Real.pi * supNormReal (deriv (φ k)) * supNormReal (A k))) * windowMoment ψ 0,
    ?_, fun t ξ lam ↦ ?_⟩
  · have h1 : 0 ≤ ∑ k : Fin K, (supNormReal (deriv (A k)) +
        2 * Real.pi * supNormReal (deriv (φ k)) * supNormReal (A k)) := by
      refine Finset.sum_nonneg fun k _ ↦ ?_
      have ha := supNormReal_nonneg (deriv (A k))
      have hb := supNormReal_nonneg (deriv (φ k))
      have hc := supNormReal_nonneg (A k)
      positivity
    have h2 := windowMoment_nonneg ψ 0
    positivity
  · have hfun : (fun s : ℝ ↦ chirpletTransform (ictSuperpositionDistribution hWS) ψ s ξ lam) =
        ∑ k : Fin K, fun s : ℝ ↦
          chirpletTransform (ictComponentDistribution (hWS.ict k)) ψ s ξ lam := by
      ext s; rw [chirpletTransform_ictSuperpositionDistribution_eq_sum, Finset.sum_apply]
    rw [hfun, deriv_sum fun k _ ↦
      (hasDerivAt_chirpletTransform_ictComponent_t (hWS.ict k) ψ t ξ lam).differentiableAt,
      Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [(hasDerivAt_chirpletTransform_ictComponent_t (hWS.ict k) ψ t ξ lam).deriv]
    have hbnd : ∀ x : ℝ, ‖ictComponentDeriv (A k) (φ k) x‖ ≤
        (supNormReal (deriv (A k)) +
          2 * Real.pi * supNormReal (deriv (φ k)) * supNormReal (A k)) * |x - t| ^ 0 := by
      intro x
      rw [ictComponentDeriv_apply, norm_mul, Complex.norm_exp]
      have hre : (2 * Real.pi * Complex.I * (φ k x : ℂ)).re = 0 := by
        have h1 : (2 * Real.pi * Complex.I * (φ k x : ℂ) : ℂ) =
            ((2 * Real.pi * φ k x : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h1, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      rw [hre, Real.exp_zero, mul_one, pow_zero, mul_one]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_le_supNormReal (hWS.ict k).bdd_deriv_A x
      · simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Real.norm_eq_abs,
          Real.norm_of_nonneg ((hWS.ict k).A_pos x).le]
        have h1 := abs_le_supNormReal (hWS.ict k).bdd_deriv_phi x
        have h2 : A k x ≤ supNormReal (A k) :=
          (le_abs_self _).trans (abs_le_supNormReal (hWS.ict k).bdd_A x)
        have h3 := supNormReal_nonneg (deriv (φ k))
        have hprod : |deriv (φ k) x| * A k x ≤ supNormReal (deriv (φ k)) * supNormReal (A k) :=
          mul_le_mul h1 h2 ((hWS.ict k).A_pos x).le h3
        rw [mul_assoc (2 * Real.pi) |deriv (φ k) x| (A k x),
          mul_assoc (2 * Real.pi) (supNormReal (deriv (φ k))) (supNormReal (A k))]
        exact mul_le_mul_of_nonneg_left hprod (by positivity)
    have h := norm_integral_mul_chirpWindow_le (continuous_ictComponentDeriv (hWS.ict k)) t
      hbnd ψ 0 ξ lam
    rwa [hψ0, zero_add] at h

end Papers.arxiv_2112_01857
