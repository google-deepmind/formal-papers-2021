module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Boldizsár Kalmár,
"Some approximate solutions to the spread of influenza A virus infection",
arXiv:2110.02790 (v2), https://arxiv.org/abs/2110.02790. Original paper copyright (c) 2021
Boldizsár Kalmár, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Compartment Transition Matrix and Characteristic Polynomial

This file formalizes the compartment transition rates, index embeddings, constant-$T$ hyperplane
slice matrix $A$, associated linear endomorphism $\varphi$, $n_E = 0$ specialization, and
characteristic polynomial formulas for the within-host influenza A virus infection system studied
by Boldizsár Kalmár (`arXiv:2110.02790v2`).

For $n_E$ eclipse-phase age classes $E_1, \dots, E_{n_E}$ with mean duration $\tau_E$, $n_I$
infectious-phase age classes $I_1, \dots, I_{n_I}$ with mean duration $\tau_I$, extracellular
viral concentration $V$, and spatial viral gradient $W = \partial_x V$, fixing the uninfected
target-cell fraction $T \in \mathbb{R}$ yields a linear map
$\varphi : \mathbb{R}^{n_E + n_I + 2} \to \mathbb{R}^{n_E + n_I + 2}$ represented by a
bordered bidiagonal compartment matrix $A$. Expanding along the terminal gradient row and solving
the resulting Hessenberg cofactor recurrence yields an unconditional closed form for
$(-1)^{n_E + n_I} \det(A - \mu I)$ and for the characteristic polynomial of $\varphi$, together
with the eclipse-free ($n_E = 0$) specialization on $\mathbb{R}^{n_I + 2}$.

## Main declarations

* `eclipseRate`, `infectiousRate`: compartment transition rates $c_E = n_E / \tau_E$ and
  $c_I = n_I / \tau_I$.
* `eclipseIdx`, `infectiousIdx`, `viralIdx`, `gradIdx`: canonical compartment index embeddings
  into `Fin (n_E + n_I + 2)`.
* `noEclipseInfIdx`, `noEclipseViralIdx`, `noEclipseGradIdx`: canonical compartment index
  embeddings into `Fin (n_I + 2)` for the eclipse-free regime $n_E = 0$.
* `influenzaMatrix`, `influenzaSliceEndo`: the $(n_E + n_I + 2) \times (n_E + n_I + 2)$ hyperplane
  slice matrix $A$ and its linear endomorphism $\varphi$.
* `noEclipseMatrix`, `noEclipseEndo`, `noEclipseEquiv`: the $(n_I + 2) \times (n_I + 2)$
  eclipse-free matrix, linear endomorphism, and canonical coordinate equivalence intertwining
  `influenzaSliceEndo 0 n_I` with `noEclipseEndo n_I`.
* `det_influenzaMatrix_sub_smul`, `det_influenzaMatrix_sub_smul_eq_sum`: closed-form and
  geometric-sum formulas for $(-1)^{n_E + n_I} \det(A - \mu I)$.
* `charpoly_influenzaMatrix`, `charpoly_influenzaSliceEndo`: closed-form characteristic polynomial
  of $A$ and $\varphi$.
* `det_noEclipseMatrix_sub_smul`, `charpoly_noEclipseEndo`, `hasEigenvalue_noEclipseEndo_iff`,
  `hasEigenvalue_noEclipseEndo_zero`: eclipse-free determinant, characteristic polynomial, and
  eigenvalue characterization.

## Source correspondence

* `virus2.tex` (`arXiv:2110.02790v2`), Section 1 (line 186):
  compartment transition rates `eclipseRate` and `infectiousRate`.
* `virus2.tex`, Section 2 (lines 303–349): hyperplane slice matrix
  `influenzaMatrix` and linear map `influenzaSliceEndo`.
* `virus2.tex`, Section 2, Lemma 2.1 (lines 390–483):
  `det_influenzaMatrix_sub_smul`, `det_influenzaMatrix_sub_smul_eq_sum`,
  `charpoly_influenzaMatrix`, and `charpoly_influenzaSliceEndo`.
* `virus2.tex`, Section 2, Corollary 2.2 (`\label{kov2}`,
  lines 515–522) and Section 3.1 (lines 533–541): `det_influenzaMatrix_zero_sub_smul`,
  `det_noEclipseMatrix_sub_smul`, `charpoly_noEclipseMatrix`, `charpoly_noEclipseEndo`,
  `eval_charpoly_noEclipseEndo`, `hasEigenvalue_noEclipseEndo_iff`, and
  `hasEigenvalue_noEclipseEndo_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_02790

open Polynomial

/-! ### Compartment transition rates -/

/-- Transition rate $c_E = n_E / \tau_E$ across the $n_E$ eclipse-phase age compartments over mean
eclipse duration $\tau_E$. -/
noncomputable def eclipseRate (n_E : ℕ) (τ_E : ℝ) : ℝ := (n_E : ℝ) / τ_E

lemma eclipseRate_def (n_E : ℕ) (τ_E : ℝ) : eclipseRate n_E τ_E = (n_E : ℝ) / τ_E := rfl
@[simp, grind =] lemma eclipseRate_zero (τ_E : ℝ) : eclipseRate 0 τ_E = 0 := by simp [eclipseRate]

/-- The eclipse transition rate $n_E / \tau_E$ is strictly positive when $n_E > 0$ and
$\tau_E > 0$. -/
lemma eclipseRate_pos {n_E : ℕ} {τ_E : ℝ} (hn : 0 < n_E) (hτ : 0 < τ_E) :
    0 < eclipseRate n_E τ_E := div_pos (Nat.cast_pos.mpr hn) hτ

/-- The eclipse transition rate $n_E / \tau_E$ is nonzero when $n_E \neq 0$ and
$\tau_E \neq 0$. -/
lemma eclipseRate_ne_zero {n_E : ℕ} {τ_E : ℝ} (hn : n_E ≠ 0) (hτ : τ_E ≠ 0) :
    eclipseRate n_E τ_E ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hn) hτ

/-- Multiplying the eclipse transition rate $n_E / \tau_E$ by a nonzero $\tau_E$ recovers $n_E$. -/
lemma eclipseRate_mul_eq {n_E : ℕ} {τ_E : ℝ} (hτ : τ_E ≠ 0) :
    eclipseRate n_E τ_E * τ_E = (n_E : ℝ) := div_mul_cancel₀ (n_E : ℝ) hτ

/-- Dividing a nonzero compartment count $n_E$ by $c_E = n_E / \tau_E$ for nonzero $\tau_E$
recovers $\tau_E$. -/
lemma natCast_div_eclipseRate {n_E : ℕ} {τ_E : ℝ} (hn : n_E ≠ 0) (hτ : τ_E ≠ 0) :
    (n_E : ℝ) / eclipseRate n_E τ_E = τ_E := by
  rw [div_eq_iff (eclipseRate_ne_zero hn hτ), mul_comm]; exact (eclipseRate_mul_eq hτ).symm

/-- Transition rate $c_I = n_I / \tau_I$ across the $n_I$ infectious-phase age compartments over
mean infectious duration $\tau_I$. -/
noncomputable def infectiousRate (n_I : ℕ) (τ_I : ℝ) : ℝ := (n_I : ℝ) / τ_I

lemma infectiousRate_def (n_I : ℕ) (τ_I : ℝ) : infectiousRate n_I τ_I = (n_I : ℝ) / τ_I := rfl
@[simp, grind =] lemma infectiousRate_zero (τ_I : ℝ) : infectiousRate 0 τ_I = 0 := by
  simp [infectiousRate]

/-- The infectious transition rate $n_I / \tau_I$ is strictly positive when $n_I > 0$ and
$\tau_I > 0$. -/
lemma infectiousRate_pos {n_I : ℕ} {τ_I : ℝ} (hn : 0 < n_I) (hτ : 0 < τ_I) :
    0 < infectiousRate n_I τ_I := div_pos (Nat.cast_pos.mpr hn) hτ

/-- The infectious transition rate $n_I / \tau_I$ is nonzero when $n_I \neq 0$ and
$\tau_I \neq 0$. -/
lemma infectiousRate_ne_zero {n_I : ℕ} {τ_I : ℝ} (hn : n_I ≠ 0) (hτ : τ_I ≠ 0) :
    infectiousRate n_I τ_I ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hn) hτ

/-- Multiplying the infectious transition rate $n_I / \tau_I$ by a nonzero $\tau_I$ recovers
$n_I$. -/
lemma infectiousRate_mul_eq {n_I : ℕ} {τ_I : ℝ} (hτ : τ_I ≠ 0) :
    infectiousRate n_I τ_I * τ_I = (n_I : ℝ) := div_mul_cancel₀ (n_I : ℝ) hτ

/-- Dividing a nonzero compartment count $n_I$ by $c_I = n_I / \tau_I$ for nonzero $\tau_I$
recovers $\tau_I$. -/
lemma natCast_div_infectiousRate {n_I : ℕ} {τ_I : ℝ} (hn : n_I ≠ 0) (hτ : τ_I ≠ 0) :
    (n_I : ℝ) / infectiousRate n_I τ_I = τ_I := by
  rw [div_eq_iff (infectiousRate_ne_zero hn hτ), mul_comm]; exact (infectiousRate_mul_eq hτ).symm

/-! ### Canonical compartment index embeddings -/

/-- Embedding of the $i$-th eclipse-phase compartment $E_{i+1}$ into the $(n_E + n_I + 2)$-state
hyperplane vector $(E_1, \dots, E_{n_E}, I_1, \dots, I_{n_I}, V, W)$. -/
def eclipseIdx {n_E n_I : ℕ} (i : Fin n_E) : Fin (n_E + n_I + 2) := ⟨i.1, by omega⟩

/-- Embedding of the $j$-th infectious-phase compartment $I_{j+1}$ into the $(n_E + n_I + 2)$-state
hyperplane vector $(E_1, \dots, E_{n_E}, I_1, \dots, I_{n_I}, V, W)$. -/
def infectiousIdx {n_E n_I : ℕ} (j : Fin n_I) : Fin (n_E + n_I + 2) := ⟨n_E + j.1, by omega⟩

/-- Coordinate index of the viral concentration $V$ in `Fin (n_E + n_I + 2)`. -/
def viralIdx (n_E n_I : ℕ) : Fin (n_E + n_I + 2) := ⟨n_E + n_I, by omega⟩

/-- Coordinate index of the spatial viral gradient $W = \partial_x V$ in `Fin (n_E + n_I + 2)`. -/
def gradIdx (n_E n_I : ℕ) : Fin (n_E + n_I + 2) := ⟨n_E + n_I + 1, by omega⟩

lemma eclipseIdx_def {n_E n_I : ℕ} (i : Fin n_E) :
    eclipseIdx (n_I := n_I) i = ⟨i.1, by omega⟩ := rfl
lemma infectiousIdx_def {n_E n_I : ℕ} (j : Fin n_I) :
    infectiousIdx (n_E := n_E) j = ⟨n_E + j.1, by omega⟩ := rfl
lemma viralIdx_def (n_E n_I : ℕ) : viralIdx n_E n_I = ⟨n_E + n_I, by omega⟩ := rfl
lemma gradIdx_def (n_E n_I : ℕ) : gradIdx n_E n_I = ⟨n_E + n_I + 1, by omega⟩ := rfl

@[simp, grind =] lemma val_eclipseIdx {n_E n_I : ℕ} (i : Fin n_E) :
    (eclipseIdx (n_I := n_I) i : ℕ) = i := rfl
@[simp, grind =] lemma val_infectiousIdx {n_E n_I : ℕ} (j : Fin n_I) :
    (infectiousIdx (n_E := n_E) j : ℕ) = n_E + j := rfl
@[simp, grind =] lemma val_viralIdx (n_E n_I : ℕ) : (viralIdx n_E n_I : ℕ) = n_E + n_I := rfl
@[simp, grind =] lemma val_gradIdx (n_E n_I : ℕ) : (gradIdx n_E n_I : ℕ) = n_E + n_I + 1 := rfl

/-- The eclipse compartment index embedding `eclipseIdx` is injective. -/
lemma eclipseIdx_injective {n_E n_I : ℕ} :
    Function.Injective (eclipseIdx (n_E := n_E) (n_I := n_I)) := by
  intro i₁ i₂ h; ext; simpa using congrArg Fin.val h

@[simp, grind =] lemma eclipseIdx_inj {n_E n_I : ℕ} {i₁ i₂ : Fin n_E} :
    eclipseIdx (n_I := n_I) i₁ = eclipseIdx i₂ ↔ i₁ = i₂ :=
  (eclipseIdx_injective (n_E := n_E) (n_I := n_I)).eq_iff

/-- The infectious compartment index embedding `infectiousIdx` is injective. -/
lemma infectiousIdx_injective {n_E n_I : ℕ} :
    Function.Injective (infectiousIdx (n_E := n_E) (n_I := n_I)) := by
  intro j₁ j₂ h; ext
  have hv := congrArg Fin.val h; simp only [val_infectiousIdx] at hv; omega

@[simp, grind =] lemma infectiousIdx_inj {n_E n_I : ℕ} {j₁ j₂ : Fin n_I} :
    infectiousIdx (n_E := n_E) j₁ = infectiousIdx j₂ ↔ j₁ = j₂ :=
  (infectiousIdx_injective (n_E := n_E) (n_I := n_I)).eq_iff

@[simp] lemma eclipseIdx_ne_infectiousIdx {n_E n_I : ℕ} (i : Fin n_E) (j : Fin n_I) :
    eclipseIdx i ≠ infectiousIdx j := by simp [Fin.ext_iff]; omega
@[simp] lemma infectiousIdx_ne_eclipseIdx {n_E n_I : ℕ} (j : Fin n_I) (i : Fin n_E) :
    infectiousIdx j ≠ eclipseIdx i := (eclipseIdx_ne_infectiousIdx i j).symm
@[simp] lemma eclipseIdx_ne_viralIdx {n_E n_I : ℕ} (i : Fin n_E) :
    eclipseIdx i ≠ viralIdx n_E n_I := by simp [Fin.ext_iff]; omega
@[simp] lemma viralIdx_ne_eclipseIdx {n_E n_I : ℕ} (i : Fin n_E) :
    viralIdx n_E n_I ≠ eclipseIdx i := (eclipseIdx_ne_viralIdx i).symm
@[simp] lemma eclipseIdx_ne_gradIdx {n_E n_I : ℕ} (i : Fin n_E) :
    eclipseIdx i ≠ gradIdx n_E n_I := by simp [Fin.ext_iff]; omega
@[simp] lemma gradIdx_ne_eclipseIdx {n_E n_I : ℕ} (i : Fin n_E) :
    gradIdx n_E n_I ≠ eclipseIdx i := (eclipseIdx_ne_gradIdx i).symm
@[simp] lemma infectiousIdx_ne_viralIdx {n_E n_I : ℕ} (j : Fin n_I) :
    infectiousIdx j ≠ viralIdx n_E n_I := by simp [Fin.ext_iff]; omega
@[simp] lemma viralIdx_ne_infectiousIdx {n_E n_I : ℕ} (j : Fin n_I) :
    viralIdx n_E n_I ≠ infectiousIdx j := (infectiousIdx_ne_viralIdx j).symm
@[simp] lemma infectiousIdx_ne_gradIdx {n_E n_I : ℕ} (j : Fin n_I) :
    infectiousIdx j ≠ gradIdx n_E n_I := by simp [Fin.ext_iff]; omega
@[simp] lemma gradIdx_ne_infectiousIdx {n_E n_I : ℕ} (j : Fin n_I) :
    gradIdx n_E n_I ≠ infectiousIdx j := (infectiousIdx_ne_gradIdx j).symm
@[simp] lemma viralIdx_ne_gradIdx (n_E n_I : ℕ) :
    viralIdx n_E n_I ≠ gradIdx n_E n_I := by simp [Fin.ext_iff]
@[simp] lemma gradIdx_ne_viralIdx (n_E n_I : ℕ) :
    gradIdx n_E n_I ≠ viralIdx n_E n_I := (viralIdx_ne_gradIdx n_E n_I).symm

/-- Decomposition of a finite sum over `Fin (n_E + n_I + 2)` into eclipse compartments, infectious
compartments, viral load, and spatial viral gradient. -/
lemma sum_fin_compartment {M : Type*} [AddCommMonoid M] (n_E n_I : ℕ)
    (f : Fin (n_E + n_I + 2) → M) :
    (∑ k : Fin (n_E + n_I + 2), f k) =
      (∑ i : Fin n_E, f (eclipseIdx i)) + (∑ j : Fin n_I, f (infectiousIdx j)) +
        f (viralIdx n_E n_I) + f (gradIdx n_E n_I) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_add]; rfl

/-- Embedding of the $j$-th infectious-phase compartment $I_{j+1}$ into the $(n_I + 2)$-state
hyperplane vector $(I_1, \dots, I_{n_I}, V, W)$ in the eclipse-free regime $n_E = 0$. -/
def noEclipseInfIdx {n_I : ℕ} (j : Fin n_I) : Fin (n_I + 2) := ⟨j.1, by omega⟩

/-- Coordinate index of the viral concentration $V$ in `Fin (n_I + 2)` for $n_E = 0$. -/
def noEclipseViralIdx (n_I : ℕ) : Fin (n_I + 2) := ⟨n_I, by omega⟩

/-- Coordinate index of the spatial viral gradient $W = \partial_x V$ in `Fin (n_I + 2)` for
$n_E = 0$. -/
def noEclipseGradIdx (n_I : ℕ) : Fin (n_I + 2) := ⟨n_I + 1, by omega⟩

lemma noEclipseInfIdx_def {n_I : ℕ} (j : Fin n_I) : noEclipseInfIdx j = ⟨j.1, by omega⟩ := rfl
lemma noEclipseViralIdx_def (n_I : ℕ) : noEclipseViralIdx n_I = ⟨n_I, by omega⟩ := rfl
lemma noEclipseGradIdx_def (n_I : ℕ) : noEclipseGradIdx n_I = ⟨n_I + 1, by omega⟩ := rfl

@[simp, grind =] lemma val_noEclipseInfIdx {n_I : ℕ} (j : Fin n_I) :
    (noEclipseInfIdx j : ℕ) = j := rfl
@[simp, grind =] lemma val_noEclipseViralIdx (n_I : ℕ) : (noEclipseViralIdx n_I : ℕ) = n_I := rfl
@[simp, grind =] lemma val_noEclipseGradIdx (n_I : ℕ) :
    (noEclipseGradIdx n_I : ℕ) = n_I + 1 := rfl

/-- The eclipse-free infectious compartment index embedding `noEclipseInfIdx` is injective. -/
lemma noEclipseInfIdx_injective {n_I : ℕ} :
    Function.Injective (noEclipseInfIdx (n_I := n_I)) := by
  intro j₁ j₂ h; ext; simpa using congrArg Fin.val h

@[simp, grind =] lemma noEclipseInfIdx_inj {n_I : ℕ} {j₁ j₂ : Fin n_I} :
    noEclipseInfIdx j₁ = noEclipseInfIdx j₂ ↔ j₁ = j₂ :=
  (noEclipseInfIdx_injective (n_I := n_I)).eq_iff

@[simp] lemma noEclipseInfIdx_ne_viralIdx {n_I : ℕ} (j : Fin n_I) :
    noEclipseInfIdx j ≠ noEclipseViralIdx n_I := by simp [Fin.ext_iff]; omega
@[simp] lemma noEclipseViralIdx_ne_infIdx {n_I : ℕ} (j : Fin n_I) :
    noEclipseViralIdx n_I ≠ noEclipseInfIdx j := (noEclipseInfIdx_ne_viralIdx j).symm
@[simp] lemma noEclipseInfIdx_ne_gradIdx {n_I : ℕ} (j : Fin n_I) :
    noEclipseInfIdx j ≠ noEclipseGradIdx n_I := by simp [Fin.ext_iff]; omega
@[simp] lemma noEclipseGradIdx_ne_infIdx {n_I : ℕ} (j : Fin n_I) :
    noEclipseGradIdx n_I ≠ noEclipseInfIdx j := (noEclipseInfIdx_ne_gradIdx j).symm
@[simp] lemma noEclipseViralIdx_ne_gradIdx (n_I : ℕ) :
    noEclipseViralIdx n_I ≠ noEclipseGradIdx n_I := by simp [Fin.ext_iff]
@[simp] lemma noEclipseGradIdx_ne_viralIdx (n_I : ℕ) :
    noEclipseGradIdx n_I ≠ noEclipseViralIdx n_I := (noEclipseViralIdx_ne_gradIdx n_I).symm

/-- Decomposition of a finite sum over `Fin (n_I + 2)` into infectious compartments, viral load,
and spatial viral gradient. -/
lemma sum_fin_noEclipse {M : Type*} [AddCommMonoid M] (n_I : ℕ) (f : Fin (n_I + 2) → M) :
    (∑ k : Fin (n_I + 2), f k) =
      (∑ j : Fin n_I, f (noEclipseInfIdx j)) +
        f (noEclipseViralIdx n_I) + f (noEclipseGradIdx n_I) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl

/-! ### General hyperplane slice matrix $A$ and linear endomorphism $\varphi$ -/

/-- The $(n_E + n_I + 2) \times (n_E + n_I + 2)$ constant-$T$ hyperplane slice matrix $A$ for the
influenza A compartment system with $n_E$ eclipse compartments, $n_I$ infectious compartments,
infection rate $\beta$, target-cell fraction $T$, transition rates $c_E$ and $c_I$, virion
production rate $p$, clearance rate $c$, and periciliary advection speed $v_a$. -/
def influenzaMatrix (n_E n_I : ℕ) (β T c_E c_I p c v_a : ℝ) :
    Matrix (Fin (n_E + n_I + 2)) (Fin (n_E + n_I + 2)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 < n_E + n_I then
      if j.1 = i.1 then if i.1 < n_E then -c_E else -c_I
      else if i.1 = j.1 + 1 then if j.1 < n_E then c_E else c_I
      else if i.1 = 0 ∧ j.1 = n_E + n_I then β * T
      else 0
    else if i.1 = n_E + n_I then
      if n_E ≤ j.1 ∧ j.1 < n_E + n_I then p
      else if j.1 = n_E + n_I then -c
      else if j.1 = n_E + n_I + 1 then v_a
      else 0
    else 0

lemma influenzaMatrix_def (n_E n_I : ℕ) (β T c_E c_I p c v_a : ℝ) :
    influenzaMatrix n_E n_I β T c_E c_I p c v_a =
      Matrix.of fun i j ↦
        if i.1 < n_E + n_I then
          if j.1 = i.1 then if i.1 < n_E then -c_E else -c_I
          else if i.1 = j.1 + 1 then if j.1 < n_E then c_E else c_I
          else if i.1 = 0 ∧ j.1 = n_E + n_I then β * T
          else 0
        else if i.1 = n_E + n_I then
          if n_E ≤ j.1 ∧ j.1 < n_E + n_I then p
          else if j.1 = n_E + n_I then -c
          else if j.1 = n_E + n_I + 1 then v_a
          else 0
        else 0 := rfl

@[simp, grind =] lemma influenzaMatrix_eclipse_diag {n_E n_I : ℕ} (i : Fin n_E)
    (β T c_E c_I p c v_a : ℝ) :
    influenzaMatrix n_E n_I β T c_E c_I p c v_a (eclipseIdx i) (eclipseIdx i) = -c_E := by
  have hi := i.2; dsimp [influenzaMatrix, eclipseIdx]; split_ifs <;> first | rfl | omega
@[simp, grind =] lemma influenzaMatrix_eclipse_subdiag {n_E n_I : ℕ} (k : ℕ) (hk : k + 1 < n_E)
    (β T c_E c_I p c v_a : ℝ) :
    influenzaMatrix n_E n_I β T c_E c_I p c v_a
      (eclipseIdx ⟨k + 1, hk⟩) (eclipseIdx ⟨k, by omega⟩) = c_E := by
  dsimp [influenzaMatrix, eclipseIdx]; split_ifs <;> first | rfl | omega
@[simp, grind =] lemma influenzaMatrix_eclipse_zero_viral {n_E n_I : ℕ} (hE : 0 < n_E)
    (β T c_E c_I p c v_a : ℝ) :
    influenzaMatrix n_E n_I β T c_E c_I p c v_a
      (eclipseIdx ⟨0, hE⟩) (viralIdx n_E n_I) = β * T := by
  have hpos : 0 < n_E + n_I := by omega
  simp [influenzaMatrix, eclipseIdx, viralIdx, hpos, hE.ne']
@[simp, grind =] lemma influenzaMatrix_infectious_diag {n_E n_I : ℕ} (j : Fin n_I)
    (β T c_E c_I p c v_a : ℝ) :
    influenzaMatrix n_E n_I β T c_E c_I p c v_a (infectiousIdx j) (infectiousIdx j) = -c_I := by
  have hj := j.2; dsimp [influenzaMatrix, infectiousIdx]; split_ifs <;> first | rfl | omega
@[simp, grind =] lemma influenzaMatrix_infectious_zero_eclipse_last {n_E n_I : ℕ} (hE : 0 < n_E)
    (hI : 0 < n_I) (β T c_E c_I p c v_a : ℝ) :
    influenzaMatrix n_E n_I β T c_E c_I p c v_a
      (infectiousIdx ⟨0, hI⟩) (eclipseIdx ⟨n_E - 1, by omega⟩) = c_E := by
  dsimp [influenzaMatrix, infectiousIdx, eclipseIdx]; split_ifs <;> first | rfl | omega
@[simp, grind =] lemma influenzaMatrix_infectious_zero_viral_of_zero {n_I : ℕ} (hI : 0 < n_I)
    (β T c_E c_I p c v_a : ℝ) :
    influenzaMatrix 0 n_I β T c_E c_I p c v_a
      (infectiousIdx (n_E := 0) ⟨0, hI⟩) (viralIdx 0 n_I) = β * T := by
  simp [influenzaMatrix, infectiousIdx, viralIdx, hI, hI.ne']
@[simp, grind =] lemma influenzaMatrix_infectious_subdiag {n_E n_I : ℕ} (k : ℕ) (hk : k + 1 < n_I)
    (β T c_E c_I p c v_a : ℝ) :
    influenzaMatrix n_E n_I β T c_E c_I p c v_a
      (infectiousIdx ⟨k + 1, hk⟩) (infectiousIdx ⟨k, by omega⟩) = c_I := by
  dsimp [influenzaMatrix, infectiousIdx]; split_ifs <;> first | rfl | omega
@[simp, grind =] lemma influenzaMatrix_viral_eclipse {n_E n_I : ℕ} (i : Fin n_E)
    (β T c_E c_I p c v_a : ℝ) :
    influenzaMatrix n_E n_I β T c_E c_I p c v_a (viralIdx n_E n_I) (eclipseIdx i) = 0 := by
  have hi := i.2; dsimp [influenzaMatrix, viralIdx, eclipseIdx]; split_ifs <;> first | rfl | omega
@[simp, grind =] lemma influenzaMatrix_viral_infectious {n_E n_I : ℕ} (j : Fin n_I)
    (β T c_E c_I p c v_a : ℝ) :
    influenzaMatrix n_E n_I β T c_E c_I p c v_a (viralIdx n_E n_I) (infectiousIdx j) = p := by
  have hj := j.2
  dsimp [influenzaMatrix, viralIdx, infectiousIdx]; split_ifs <;> first | rfl | omega
@[simp, grind =] lemma influenzaMatrix_viral_viral (n_E n_I : ℕ) (β T c_E c_I p c v_a : ℝ) :
    influenzaMatrix n_E n_I β T c_E c_I p c v_a (viralIdx n_E n_I) (viralIdx n_E n_I) = -c := by
  simp [influenzaMatrix]
@[simp, grind =] lemma influenzaMatrix_viral_grad (n_E n_I : ℕ) (β T c_E c_I p c v_a : ℝ) :
    influenzaMatrix n_E n_I β T c_E c_I p c v_a (viralIdx n_E n_I) (gradIdx n_E n_I) = v_a := by
  dsimp [influenzaMatrix, viralIdx, gradIdx]; split_ifs <;> first | rfl | omega
@[simp, grind =] lemma influenzaMatrix_grad_row (n_E n_I : ℕ) (β T c_E c_I p c v_a : ℝ)
    (j : Fin (n_E + n_I + 2)) :
    influenzaMatrix n_E n_I β T c_E c_I p c v_a (gradIdx n_E n_I) j = 0 := by
  dsimp [influenzaMatrix, gradIdx]; split_ifs <;> first | rfl | omega

/-- When $n_E = 0$, the compartment matrix `influenzaMatrix 0 n_I` does not depend on the eclipse
transition rate parameter $c_E$. -/
theorem influenzaMatrix_zero_indep_c_E (n_I : ℕ) (β T c_E₁ c_E₂ c_I p c v_a : ℝ) :
    influenzaMatrix 0 n_I β T c_E₁ c_I p c v_a = influenzaMatrix 0 n_I β T c_E₂ c_I p c v_a := by
  ext i j; simp [influenzaMatrix]

/-- The linear endomorphism $\varphi : \mathbb{R}^{n_E + n_I + 2} \to \mathbb{R}^{n_E + n_I + 2}$
induced by multiplication with `influenzaMatrix n_E n_I β T c_E c_I p c v_a` on a constant-$T$
hyperplane. -/
noncomputable def influenzaSliceEndo (n_E n_I : ℕ) (β T c_E c_I p c v_a : ℝ) :
    Module.End ℝ (Fin (n_E + n_I + 2) → ℝ) :=
  Matrix.toLin' (influenzaMatrix n_E n_I β T c_E c_I p c v_a)

lemma influenzaSliceEndo_def (n_E n_I : ℕ) (β T c_E c_I p c v_a : ℝ) :
    influenzaSliceEndo n_E n_I β T c_E c_I p c v_a =
      Matrix.toLin' (influenzaMatrix n_E n_I β T c_E c_I p c v_a) := rfl

/-- When $n_E = 0$, the hyperplane slice endomorphism `influenzaSliceEndo 0 n_I` does not depend
on $c_E$. -/
theorem influenzaSliceEndo_zero_indep_c_E (n_I : ℕ) (β T c_E₁ c_E₂ c_I p c v_a : ℝ) :
    influenzaSliceEndo 0 n_I β T c_E₁ c_I p c v_a =
      influenzaSliceEndo 0 n_I β T c_E₂ c_I p c v_a := by
  rw [influenzaSliceEndo_def, influenzaSliceEndo_def, influenzaMatrix_zero_indep_c_E]

private lemma influenzaSliceEndo_apply_eq_add {n_E n_I : ℕ} {β T c_E c_I p c v_a : ℝ}
    (x : Fin (n_E + n_I + 2) → ℝ) (i j₁ j₂ : Fin (n_E + n_I + 2)) (hne : j₁ ≠ j₂)
    (hzero : ∀ k : Fin (n_E + n_I + 2), k ≠ j₁ → k ≠ j₂ →
      influenzaMatrix n_E n_I β T c_E c_I p c v_a i k = 0) :
    influenzaSliceEndo n_E n_I β T c_E c_I p c v_a x i =
      influenzaMatrix n_E n_I β T c_E c_I p c v_a i j₁ * x j₁ +
        influenzaMatrix n_E n_I β T c_E c_I p c v_a i j₂ * x j₂ := by
  rw [influenzaSliceEndo_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_eq_add j₁ j₂ hne]
  rintro k ⟨hk1, hk2⟩; rw [hzero k hk1 hk2, zero_mul]

/-- Coordinate action of $\varphi$ on the first eclipse compartment $E_1$ when $n_E > 0$:
$(\varphi x)_{E_1} = \beta T V - c_E E_1$. -/
theorem influenzaSliceEndo_apply_eclipse_zero {n_E n_I : ℕ} (hE : 0 < n_E)
    (β T c_E c_I p c v_a : ℝ) (x : Fin (n_E + n_I + 2) → ℝ) :
    influenzaSliceEndo n_E n_I β T c_E c_I p c v_a x (eclipseIdx ⟨0, hE⟩) =
      β * T * x (viralIdx n_E n_I) - c_E * x (eclipseIdx ⟨0, hE⟩) := by
  rw [influenzaSliceEndo_apply_eq_add x _ (viralIdx n_E n_I) (eclipseIdx ⟨0, hE⟩)
    (viralIdx_ne_eclipseIdx _)]
  · rw [influenzaMatrix_eclipse_zero_viral, influenzaMatrix_eclipse_diag]; ring
  · intro k hkV hk0
    have hkv : k.1 ≠ n_E + n_I := fun h ↦ hkV (Fin.ext h)
    have hk0v : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
    have hpos : 0 < n_E + n_I := by omega
    simp [influenzaMatrix, eclipseIdx, hpos, hk0v, hkv]

/-- Coordinate action of $\varphi$ on subsequent eclipse compartments $E_{i+2}$ ($i + 1 < n_E$):
$(\varphi x)_{E_{i+2}} = c_E E_{i+1} - c_E E_{i+2}$. -/
theorem influenzaSliceEndo_apply_eclipse_succ {n_E n_I : ℕ} (i : ℕ) (hi : i + 1 < n_E)
    (β T c_E c_I p c v_a : ℝ) (x : Fin (n_E + n_I + 2) → ℝ) :
    influenzaSliceEndo n_E n_I β T c_E c_I p c v_a x (eclipseIdx ⟨i + 1, hi⟩) =
      c_E * x (eclipseIdx ⟨i, by omega⟩) - c_E * x (eclipseIdx ⟨i + 1, hi⟩) := by
  rw [influenzaSliceEndo_apply_eq_add x _ (eclipseIdx ⟨i, by omega⟩) (eclipseIdx ⟨i + 1, hi⟩)
    (by simp)]
  · rw [influenzaMatrix_eclipse_subdiag, influenzaMatrix_eclipse_diag]; ring
  · intro k hki hki1
    have hkv : k.1 ≠ i := fun h ↦ hki (Fin.ext h)
    have hk1v : k.1 ≠ i + 1 := fun h ↦ hki1 (Fin.ext h)
    dsimp [influenzaMatrix, eclipseIdx]; split_ifs <;> first | rfl | omega

/-- Coordinate action of $\varphi$ on the first infectious compartment $I_1$ when $n_E > 0$:
$(\varphi x)_{I_1} = c_E E_{n_E} - c_I I_1$. -/
theorem influenzaSliceEndo_apply_infectious_zero_of_pos {n_E n_I : ℕ} (hE : 0 < n_E)
    (hI : 0 < n_I) (β T c_E c_I p c v_a : ℝ) (x : Fin (n_E + n_I + 2) → ℝ) :
    influenzaSliceEndo n_E n_I β T c_E c_I p c v_a x (infectiousIdx ⟨0, hI⟩) =
      c_E * x (eclipseIdx ⟨n_E - 1, by omega⟩) - c_I * x (infectiousIdx ⟨0, hI⟩) := by
  rw [influenzaSliceEndo_apply_eq_add x _ (eclipseIdx ⟨n_E - 1, by omega⟩) (infectiousIdx ⟨0, hI⟩)
    (eclipseIdx_ne_infectiousIdx _ _)]
  · rw [influenzaMatrix_infectious_zero_eclipse_last hE hI, influenzaMatrix_infectious_diag]; ring
  · intro k hke hki
    have hkev : k.1 ≠ n_E - 1 := fun h ↦ hke (Fin.ext h)
    have hkiv : k.1 ≠ n_E := fun h ↦ hki (Fin.ext (by simpa using h))
    dsimp [influenzaMatrix, infectiousIdx]; split_ifs <;> first | rfl | omega

/-- Coordinate action of $\varphi$ on the first infectious compartment $I_1$ when $n_E = 0$:
$(\varphi x)_{I_1} = \beta T V - c_I I_1$. -/
theorem influenzaSliceEndo_apply_infectious_zero_of_zero {n_I : ℕ} (hI : 0 < n_I)
    (β T c_E c_I p c v_a : ℝ) (x : Fin (0 + n_I + 2) → ℝ) :
    influenzaSliceEndo 0 n_I β T c_E c_I p c v_a x (infectiousIdx (n_E := 0) ⟨0, hI⟩) =
      β * T * x (viralIdx 0 n_I) - c_I * x (infectiousIdx (n_E := 0) ⟨0, hI⟩) := by
  rw [influenzaSliceEndo_apply_eq_add x _ (viralIdx 0 n_I) (infectiousIdx (n_E := 0) ⟨0, hI⟩)
    (viralIdx_ne_infectiousIdx _)]
  · rw [influenzaMatrix_infectious_zero_viral_of_zero, influenzaMatrix_infectious_diag]; ring
  · intro k hkV hk0
    have hkv : k.1 ≠ n_I := fun h ↦ hkV (Fin.ext (by simpa using h))
    have hk0v : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext (by simpa using h))
    simp [influenzaMatrix, infectiousIdx, hI, hk0v, hkv]

/-- Coordinate action of $\varphi$ on subsequent infectious compartments $I_{j+2}$
($j + 1 < n_I$): $(\varphi x)_{I_{j+2}} = c_I I_{j+1} - c_I I_{j+2}$. -/
theorem influenzaSliceEndo_apply_infectious_succ {n_E n_I : ℕ} (j : ℕ) (hj : j + 1 < n_I)
    (β T c_E c_I p c v_a : ℝ) (x : Fin (n_E + n_I + 2) → ℝ) :
    influenzaSliceEndo n_E n_I β T c_E c_I p c v_a x (infectiousIdx ⟨j + 1, hj⟩) =
      c_I * x (infectiousIdx ⟨j, by omega⟩) - c_I * x (infectiousIdx ⟨j + 1, hj⟩) := by
  rw [influenzaSliceEndo_apply_eq_add x _ (infectiousIdx ⟨j, by omega⟩) (infectiousIdx ⟨j + 1, hj⟩)
    (by simp)]
  · rw [influenzaMatrix_infectious_subdiag, influenzaMatrix_infectious_diag]; ring
  · intro k hkj hkj1
    have hkv : k.1 ≠ n_E + j := fun h ↦ hkj (Fin.ext h)
    have hk1v : k.1 ≠ n_E + (j + 1) := fun h ↦ hkj1 (Fin.ext h)
    dsimp [influenzaMatrix, infectiousIdx]; split_ifs <;> first | rfl | omega

/-- Coordinate action of $\varphi$ on the viral concentration $V$:
$(\varphi x)_V = p \sum_{j=1}^{n_I} I_j - c V + v_a W$. -/
theorem influenzaSliceEndo_apply_viral (n_E n_I : ℕ) (β T c_E c_I p c v_a : ℝ)
    (x : Fin (n_E + n_I + 2) → ℝ) :
    influenzaSliceEndo n_E n_I β T c_E c_I p c v_a x (viralIdx n_E n_I) =
      p * (∑ j : Fin n_I, x (infectiousIdx j)) - c * x (viralIdx n_E n_I) +
        v_a * x (gradIdx n_E n_I) := by
  rw [influenzaSliceEndo_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, sum_fin_compartment]
  simp only [influenzaMatrix_viral_eclipse, zero_mul, Finset.sum_const_zero, zero_add,
    influenzaMatrix_viral_infectious, ← Finset.mul_sum, influenzaMatrix_viral_viral,
    influenzaMatrix_viral_grad]
  ring

/-- Coordinate action of $\varphi$ on the spatial viral gradient $W$ vanishes identically:
$(\varphi x)_W = 0$. -/
@[simp, grind =]
theorem influenzaSliceEndo_apply_grad (n_E n_I : ℕ) (β T c_E c_I p c v_a : ℝ)
    (x : Fin (n_E + n_I + 2) → ℝ) :
    influenzaSliceEndo n_E n_I β T c_E c_I p c v_a x (gradIdx n_E n_I) = 0 := by
  rw [influenzaSliceEndo_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]; simp

/-! ### Eclipse-free ($n_E = 0$) specialization on `Fin (n_I + 2)` -/

/-- The $(n_I + 2) \times (n_I + 2)$ constant-$T$ hyperplane slice matrix $A$ in the eclipse-free
regime $n_E = 0$, obtained by reindexing `influenzaMatrix 0 n_I` along `0 + n_I + 2 = n_I + 2`. -/
def noEclipseMatrix (n_I : ℕ) (β T c_I p c v_a : ℝ) :
    Matrix (Fin (n_I + 2)) (Fin (n_I + 2)) ℝ :=
  Matrix.reindex (finCongr (by omega : 0 + n_I + 2 = n_I + 2))
    (finCongr (by omega : 0 + n_I + 2 = n_I + 2))
    (influenzaMatrix 0 n_I β T 0 c_I p c v_a)

lemma noEclipseMatrix_def (n_I : ℕ) (β T c_I p c v_a : ℝ) :
    noEclipseMatrix n_I β T c_I p c v_a =
      Matrix.reindex (finCongr (by omega : 0 + n_I + 2 = n_I + 2))
        (finCongr (by omega : 0 + n_I + 2 = n_I + 2))
        (influenzaMatrix 0 n_I β T 0 c_I p c v_a) := rfl

/-- Reindexing `influenzaMatrix 0 n_I` with any eclipse rate parameter $c_E$ yields
`noEclipseMatrix n_I`. -/
lemma noEclipseMatrix_eq_reindex (n_I : ℕ) (β T c_E c_I p c v_a : ℝ) :
    Matrix.reindex (finCongr (by omega : 0 + n_I + 2 = n_I + 2))
        (finCongr (by omega : 0 + n_I + 2 = n_I + 2))
        (influenzaMatrix 0 n_I β T c_E c_I p c v_a) =
      noEclipseMatrix n_I β T c_I p c v_a := by
  rw [noEclipseMatrix_def, influenzaMatrix_zero_indep_c_E n_I β T c_E 0 c_I p c v_a]

/-- The linear endomorphism $\varphi : \mathbb{R}^{n_I + 2} \to \mathbb{R}^{n_I + 2}$ induced by
`noEclipseMatrix n_I` in the eclipse-free regime $n_E = 0$. -/
noncomputable def noEclipseEndo (n_I : ℕ) (β T c_I p c v_a : ℝ) :
    Module.End ℝ (Fin (n_I + 2) → ℝ) :=
  Matrix.toLin' (noEclipseMatrix n_I β T c_I p c v_a)

lemma noEclipseEndo_def (n_I : ℕ) (β T c_I p c v_a : ℝ) :
    noEclipseEndo n_I β T c_I p c v_a = Matrix.toLin' (noEclipseMatrix n_I β T c_I p c v_a) := rfl

/-- Canonical linear equivalence `(Fin (0 + n_I + 2) → ℝ) ≃ₗ[ℝ] (Fin (n_I + 2) → ℝ)` identifying
the $n_E = 0$ state space with `Fin (n_I + 2) → ℝ`. -/
def noEclipseEquiv (n_I : ℕ) : (Fin (0 + n_I + 2) → ℝ) ≃ₗ[ℝ] (Fin (n_I + 2) → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ (finCongr (by omega : 0 + n_I + 2 = n_I + 2)).symm

lemma noEclipseEquiv_def (n_I : ℕ) :
    noEclipseEquiv n_I =
      LinearEquiv.funCongrLeft ℝ ℝ (finCongr (by omega : 0 + n_I + 2 = n_I + 2)).symm := rfl
@[simp, grind =] lemma noEclipseEquiv_apply (n_I : ℕ) (x : Fin (0 + n_I + 2) → ℝ)
    (i : Fin (n_I + 2)) : noEclipseEquiv n_I x i = x ⟨i.1, by omega⟩ := rfl
@[simp, grind =] lemma noEclipseEquiv_symm_apply (n_I : ℕ) (y : Fin (n_I + 2) → ℝ)
    (i : Fin (0 + n_I + 2)) : (noEclipseEquiv n_I).symm y i = y ⟨i.1, by omega⟩ := rfl

/-- Conjugating `influenzaSliceEndo 0 n_I` by `noEclipseEquiv n_I` yields `noEclipseEndo n_I`. -/
theorem noEclipseEquiv_conj_influenzaSliceEndo (n_I : ℕ) (β T c_E c_I p c v_a : ℝ) :
    (noEclipseEquiv n_I).conj (influenzaSliceEndo 0 n_I β T c_E c_I p c v_a) =
      noEclipseEndo n_I β T c_I p c v_a := by
  rw [noEclipseEndo_def, ← noEclipseMatrix_eq_reindex n_I β T c_E c_I p c v_a,
    Matrix.toLin'_reindex, influenzaSliceEndo_def, noEclipseEquiv_def]
  ext x i; simp

/-- The canonical coordinate equivalence `noEclipseEquiv n_I` intertwines
`influenzaSliceEndo 0 n_I` with `noEclipseEndo n_I`. -/
theorem noEclipseEquiv_influenzaSliceEndo (n_I : ℕ) (β T c_E c_I p c v_a : ℝ)
    (x : Fin (0 + n_I + 2) → ℝ) :
    noEclipseEquiv n_I (influenzaSliceEndo 0 n_I β T c_E c_I p c v_a x) =
      noEclipseEndo n_I β T c_I p c v_a (noEclipseEquiv n_I x) := by
  rw [← noEclipseEquiv_conj_influenzaSliceEndo n_I β T c_E c_I p c v_a]
  simp [LinearEquiv.conj_apply]

/-- Inverse intertwining relation between `noEclipseEndo n_I` and `influenzaSliceEndo 0 n_I`. -/
theorem noEclipseEquiv_symm_noEclipseEndo (n_I : ℕ) (β T c_E c_I p c v_a : ℝ)
    (y : Fin (n_I + 2) → ℝ) :
    (noEclipseEquiv n_I).symm (noEclipseEndo n_I β T c_I p c v_a y) =
      influenzaSliceEndo 0 n_I β T c_E c_I p c v_a ((noEclipseEquiv n_I).symm y) := by
  apply (noEclipseEquiv n_I).injective; simp [noEclipseEquiv_influenzaSliceEndo]

/-- Under `noEclipseEquiv n_I`, the $\mu$-eigenspace of `influenzaSliceEndo 0 n_I` maps onto the
$\mu$-eigenspace of `noEclipseEndo n_I`. -/
lemma eigenspace_noEclipseEndo_eq_map (n_I : ℕ) (β T c_E c_I p c v_a μ : ℝ) :
    Module.End.eigenspace (noEclipseEndo n_I β T c_I p c v_a) μ =
      (Module.End.eigenspace (influenzaSliceEndo 0 n_I β T c_E c_I p c v_a) μ).map
        (noEclipseEquiv n_I).toLinearMap := by
  ext y
  simp only [Module.End.mem_eigenspace_iff, Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · intro hy
    refine ⟨(noEclipseEquiv n_I).symm y, ?_, (noEclipseEquiv n_I).apply_symm_apply y⟩
    rw [← noEclipseEquiv_symm_noEclipseEndo, hy, map_smul]
  · rintro ⟨x, hx, rfl⟩; rw [← noEclipseEquiv_influenzaSliceEndo, hx, map_smul]

/-- `influenzaSliceEndo 0 n_I` and `noEclipseEndo n_I` have the exact same eigenvalues. -/
theorem hasEigenvalue_influenzaSliceEndo_zero_iff (n_I : ℕ) (β T c_E c_I p c v_a μ : ℝ) :
    Module.End.HasEigenvalue (influenzaSliceEndo 0 n_I β T c_E c_I p c v_a) μ ↔
      Module.End.HasEigenvalue (noEclipseEndo n_I β T c_I p c v_a) μ := by
  rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff,
    eigenspace_noEclipseEndo_eq_map n_I β T c_E c_I p c v_a μ]
  simp

/-- `influenzaSliceEndo 0 n_I` and `noEclipseEndo n_I` have equal geometric multiplicities at
every scalar $\mu \in \mathbb{R}$. -/
theorem finrank_eigenspace_influenzaSliceEndo_zero_eq (n_I : ℕ) (β T c_E c_I p c v_a μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (influenzaSliceEndo 0 n_I β T c_E c_I p c v_a) μ) =
      Module.finrank ℝ (Module.End.eigenspace (noEclipseEndo n_I β T c_I p c v_a) μ) := by
  rw [eigenspace_noEclipseEndo_eq_map n_I β T c_E c_I p c v_a μ]
  exact (Submodule.equivMapOfInjective (noEclipseEquiv n_I).toLinearMap
    (noEclipseEquiv n_I).injective _).finrank_eq

/-- `influenzaSliceEndo 0 n_I` and `noEclipseEndo n_I` have identical characteristic
polynomials. -/
theorem charpoly_influenzaSliceEndo_zero_eq (n_I : ℕ) (β T c_E c_I p c v_a : ℝ) :
    (influenzaSliceEndo 0 n_I β T c_E c_I p c v_a).charpoly =
      (noEclipseEndo n_I β T c_I p c v_a).charpoly := by
  rw [← noEclipseEquiv_conj_influenzaSliceEndo n_I β T c_E c_I p c v_a, LinearEquiv.charpoly_conj]

/-- Coordinate action of `noEclipseEndo n_I` on the first infectious compartment $I_1$ ($n_I > 0$):
$(\varphi x)_{I_1} = \beta T V - c_I I_1$. -/
theorem noEclipseEndo_apply_zero {n_I : ℕ} (hI : 0 < n_I) (β T c_I p c v_a : ℝ)
    (x : Fin (n_I + 2) → ℝ) :
    noEclipseEndo n_I β T c_I p c v_a x ⟨0, by omega⟩ =
      β * T * x (noEclipseViralIdx n_I) - c_I * x ⟨0, by omega⟩ := by
  have h := influenzaSliceEndo_apply_infectious_zero_of_zero hI β T 0 c_I p c v_a
    ((noEclipseEquiv n_I).symm x)
  rw [← noEclipseEquiv_symm_noEclipseEndo] at h
  simpa [infectiousIdx, viralIdx, noEclipseViralIdx] using h

/-- Coordinate action of `noEclipseEndo n_I` on subsequent infectious compartments $I_{j+2}$
($j + 1 < n_I$): $(\varphi x)_{I_{j+2}} = c_I I_{j+1} - c_I I_{j+2}$. -/
theorem noEclipseEndo_apply_succ {n_I : ℕ} (j : ℕ) (hj : j + 1 < n_I) (β T c_I p c v_a : ℝ)
    (x : Fin (n_I + 2) → ℝ) :
    noEclipseEndo n_I β T c_I p c v_a x ⟨j + 1, by omega⟩ =
      c_I * x ⟨j, by omega⟩ - c_I * x ⟨j + 1, by omega⟩ := by
  have h := influenzaSliceEndo_apply_infectious_succ (n_E := 0) j hj β T 0 c_I p c v_a
    ((noEclipseEquiv n_I).symm x)
  rw [← noEclipseEquiv_symm_noEclipseEndo] at h; simpa [infectiousIdx] using h

/-- Coordinate action of `noEclipseEndo n_I` on the viral concentration $V$:
$(\varphi x)_V = p \sum_{j=1}^{n_I} I_j - c V + v_a W$. -/
theorem noEclipseEndo_apply_viral (n_I : ℕ) (β T c_I p c v_a : ℝ) (x : Fin (n_I + 2) → ℝ) :
    noEclipseEndo n_I β T c_I p c v_a x (noEclipseViralIdx n_I) =
      p * (∑ j : Fin n_I, x (noEclipseInfIdx j)) - c * x (noEclipseViralIdx n_I) +
        v_a * x (noEclipseGradIdx n_I) := by
  have h := influenzaSliceEndo_apply_viral 0 n_I β T 0 c_I p c v_a ((noEclipseEquiv n_I).symm x)
  rw [← noEclipseEquiv_symm_noEclipseEndo] at h
  simpa [infectiousIdx, noEclipseInfIdx, viralIdx, noEclipseViralIdx, gradIdx,
    noEclipseGradIdx] using h

/-- Coordinate action of `noEclipseEndo n_I` on the spatial viral gradient $W$ vanishes
identically: $(\varphi x)_W = 0$. -/
@[simp, grind =] theorem noEclipseEndo_apply_grad (n_I : ℕ) (β T c_I p c v_a : ℝ)
    (x : Fin (n_I + 2) → ℝ) : noEclipseEndo n_I β T c_I p c v_a x (noEclipseGradIdx n_I) = 0 := by
  have h := influenzaSliceEndo_apply_grad 0 n_I β T 0 c_I p c v_a ((noEclipseEquiv n_I).symm x)
  rw [← noEclipseEquiv_symm_noEclipseEndo] at h; simpa [gradIdx, noEclipseGradIdx] using h

/-! ### Determinant and characteristic polynomial formulas -/

section DetHelpers

private lemma det_of_last_row_eq_single {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (hlast : ∀ j : Fin (m + 1), j ≠ Fin.last m → M (Fin.last m) j = 0) :
    M.det = M (Fin.last m) (Fin.last m) * (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row M (Fin.last m), Fintype.sum_eq_single (Fin.last m)]
  · have heven : (-1 : R) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 :=
      Even.neg_one_pow ⟨m, rfl⟩
    rw [heven, one_mul, Fin.succAbove_last]
  · intro j hj; rw [hlast j hj, mul_zero, zero_mul]

private def hessenbergBot {R : Type*} [Zero R] (m : ℕ) (sub diag bot : ℕ → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦
    if i.1 < m then
      if j.1 = i.1 then sub j.1
      else if j.1 = i.1 + 1 then diag (i.1 + 1)
      else 0
    else bot j.1

private lemma det_hessenbergBot {R : Type*} [CommRing R] (m : ℕ) (sub diag bot : ℕ → R) :
    (hessenbergBot m sub diag bot).det =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : R) ^ (m - k) * bot k * (∏ r ∈ Finset.range k, sub r) *
          (∏ s ∈ Finset.Ico (k + 1) (m + 1), diag s) := by
  induction m generalizing sub diag bot with
  | zero => rw [Matrix.det_fin_one]; simp [hessenbergBot]
  | succ m ih =>
    let Q := hessenbergBot (m + 1) sub diag bot
    change Q.det = _; rw [Matrix.det_succ_column_zero Q]
    have h0_ne_last : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]
    rw [Fintype.sum_eq_add 0 (Fin.last (m + 1)) h0_ne_last]
    · have hQ00 : Q 0 0 = sub 0 := by simp [Q, hessenbergBot]
      have hQlast0 : Q (Fin.last (m + 1)) 0 = bot 0 := by simp [Q, hessenbergBot]
      have hsub1 : Q.submatrix (0 : Fin (m + 2)).succAbove Fin.succ =
          hessenbergBot m (fun k ↦ sub (k + 1)) (fun k ↦ diag (k + 1)) (fun k ↦ bot (k + 1)) := by
        ext i j; simp only [Matrix.submatrix_apply, Fin.zero_succAbove, Fin.val_succ, Q,
          hessenbergBot, Matrix.of_apply, add_lt_add_iff_right, add_left_inj]
      have htri : (Q.submatrix (Fin.last (m + 1)).succAbove Fin.succ).IsLowerTriangular := by
        intro i j hij; have hij' : i.1 < j.1 := hij; have hj_lt := j.2
        simp only [Q, hessenbergBot, Matrix.submatrix_apply, Fin.succAbove_last,
          Fin.val_castSucc, Fin.val_succ, Matrix.of_apply]
        split_ifs <;> first | rfl | omega
      have hdet2 : (Q.submatrix (Fin.last (m + 1)).succAbove Fin.succ).det =
          ∏ r ∈ Finset.range (m + 1), diag (r + 1) := by
        rw [Matrix.det_of_isLowerTriangular _ htri,
          ← Fin.prod_univ_eq_prod_range (fun r ↦ diag (r + 1))]
        refine Finset.prod_congr rfl fun i _ ↦ ?_; have hi_lt := i.2
        simp only [Q, hessenbergBot, Matrix.submatrix_apply, Fin.succAbove_last,
          Fin.val_castSucc, Fin.val_succ, Matrix.of_apply]
        split_ifs <;> first | rfl | omega
      rw [Fin.val_zero, pow_zero, one_mul, hQ00, hsub1, ih, Fin.val_last, hQlast0, hdet2,
        Finset.sum_range_succ' _ (m + 1)]
      have hterm0 : (-1 : R) ^ (m + 1 - 0) * bot 0 * (∏ r ∈ Finset.range 0, sub r) *
          (∏ s ∈ Finset.Ico (0 + 1) (m + 1 + 1), diag s) =
            (-1 : R) ^ (m + 1) * bot 0 * ∏ r ∈ Finset.range (m + 1), diag (r + 1) := by
        have hIco : ∏ s ∈ Finset.Ico 1 (m + 2), diag s =
            ∏ r ∈ Finset.range (m + 1), diag (r + 1) := by
          rw [← Nat.Ico_zero_eq_range]; exact (Finset.prod_Ico_add' diag 0 (m + 1) 1).symm
        simp [hIco]
      rw [hterm0]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hdiag_prod := (Finset.prod_Ico_add' diag (k + 1) (m + 1) 1).symm
      rw [Finset.prod_range_succ' sub k, hdiag_prod, Nat.succ_sub_succ m k]; ring
    · rintro i ⟨hi0, hilast⟩
      have hiv0 : (0 : ℕ) ≠ i.1 := fun h ↦ hi0 (Fin.ext h.symm)
      have hnlt : ¬ (m < i.1) := by
        have := i.2; have : i.1 ≠ m + 1 := fun h ↦ hilast (Fin.ext h); omega
      have hQi0 : Q i 0 = 0 := by simp [Q, hessenbergBot, hnlt, hiv0]
      rw [hQi0, mul_zero, zero_mul]

private def borderedBidiag {R : Type*} [Zero R] (N : ℕ) (diag sub bot : ℕ → R) (α d : R) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun i j ↦
    if i.1 < N then
      if j.1 = i.1 then diag i.1
      else if i.1 = j.1 + 1 then sub j.1
      else if i.1 = 0 ∧ j.1 = N then α
      else 0
    else if j.1 < N then bot j.1
    else d

private lemma det_borderedBidiag_succ {R : Type*} [CommRing R] (m : ℕ) (diag sub bot : ℕ → R)
    (α d : R) :
    (borderedBidiag (m + 1) diag sub bot α d).det =
      (∏ k ∈ Finset.range (m + 1), diag k) * d + (-1 : R) ^ (m + 1) * α *
        ∑ k ∈ Finset.range (m + 1), (-1 : R) ^ (m - k) * bot k *
          (∏ r ∈ Finset.range k, sub r) * (∏ s ∈ Finset.Ico (k + 1) (m + 1), diag s) := by
  let M := borderedBidiag (m + 1) diag sub bot α d
  change M.det = _; rw [Matrix.det_succ_row_zero M]
  have h0_ne_last : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]
  rw [Fintype.sum_eq_add 0 (Fin.last (m + 1)) h0_ne_last]
  · have hM00 : M 0 0 = diag 0 := by simp [M, borderedBidiag]
    have hM0last : M 0 (Fin.last (m + 1)) = α := by simp [M, borderedBidiag]
    have htri : (M.submatrix Fin.succ (0 : Fin (m + 2)).succAbove).IsLowerTriangular := by
      intro i j hij
      have hij' : i.1 < j.1 := hij; have hj_lt := j.2
      have hi_m : i.1 < m := by omega
      have hji : j.1 ≠ i.1 := by omega
      have hij1 : i.1 ≠ j.1 + 1 := by omega
      simp [M, borderedBidiag, hi_m, hji, hij1]
    have hdet1 : (M.submatrix Fin.succ (0 : Fin (m + 2)).succAbove).det =
        (∏ k ∈ Finset.range m, diag (k + 1)) * d := by
      rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_castSucc,
        ← Fin.prod_univ_eq_prod_range (fun k ↦ diag (k + 1))]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi_lt := i.2
        simp only [M, borderedBidiag, Matrix.submatrix_apply, Fin.zero_succAbove,
          Fin.val_succ, Fin.val_castSucc, Matrix.of_apply]
        split_ifs <;> first | rfl | omega
      · simp [M, borderedBidiag]
    have hsub2 : M.submatrix Fin.succ (Fin.last (m + 1)).succAbove =
        hessenbergBot m sub diag bot := by
      ext i j; have hi_lt := i.2; have hj_lt := j.2
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.val_succ, Fin.val_castSucc,
        M, borderedBidiag, hessenbergBot, Matrix.of_apply]
      split_ifs <;> first | rfl | omega
    rw [Fin.val_zero, pow_zero, one_mul, hM00, hdet1, Fin.val_last, hM0last, hsub2,
      det_hessenbergBot, Finset.prod_range_succ' diag m]; ring
  · rintro j ⟨hj0, hjlast⟩
    have hjv0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    have hjvl : j.1 ≠ m + 1 := fun h ↦ hjlast (Fin.ext h)
    have hM0j : M 0 j = 0 := by simp [M, borderedBidiag, hjv0, hjvl]
    rw [hM0j, mul_zero, zero_mul]

private lemma submatrix_influenzaMatrix_sub_smul (n_E n_I : ℕ) (β T c_E c_I p c v_a μ : ℝ) :
    (influenzaMatrix n_E n_I β T c_E c_I p c v_a - μ • 1).submatrix Fin.castSucc Fin.castSucc =
      borderedBidiag (n_E + n_I)
        (fun k ↦ if k < n_E then -c_E - μ else -c_I - μ)
        (fun k ↦ if k < n_E then c_E else c_I)
        (fun k ↦ if n_E ≤ k then p else 0) (β * T) (-c - μ) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Fin.ext_iff, smul_eq_mul, mul_boole, Fin.val_castSucc, influenzaMatrix, borderedBidiag,
    Matrix.of_apply]
  split_ifs <;> first | omega | ring1

private lemma neg_one_pow_mul_prod_diag (n_E n_I : ℕ) (c_E c_I μ : ℝ) :
    (-1 : ℝ) ^ (n_E + n_I) *
        (∏ k ∈ Finset.range (n_E + n_I), if k < n_E then -c_E - μ else -c_I - μ) =
      (c_E + μ) ^ n_E * (c_I + μ) ^ n_I := by
  have hneg1 : (-1 : ℝ) ^ (n_E + n_I) = ∏ _k ∈ Finset.range (n_E + n_I), (-1 : ℝ) := by simp
  rw [hneg1, ← Finset.prod_mul_distrib]
  have hflip :
      (∏ k ∈ Finset.range (n_E + n_I), (-1 : ℝ) * (if k < n_E then -c_E - μ else -c_I - μ)) =
        ∏ k ∈ Finset.range (n_E + n_I), if k < n_E then c_E + μ else c_I + μ := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_; split_ifs <;> ring
  rw [hflip, Finset.prod_range_add]; congr 1
  · trans ∏ _k ∈ Finset.range n_E, (c_E + μ)
    · refine Finset.prod_congr rfl fun k hk ↦ ?_; simp [Finset.mem_range.mp hk]
    · simp
  · trans ∏ _j ∈ Finset.range n_I, (c_I + μ)
    · refine Finset.prod_congr rfl fun j _ ↦ ?_; simp
    · simp

private lemma prod_sub_add (n_E j : ℕ) (c_E c_I : ℝ) :
    (∏ r ∈ Finset.range (n_E + j), if r < n_E then c_E else c_I) = c_E ^ n_E * c_I ^ j := by
  rw [Finset.prod_range_add]; congr 1
  · trans ∏ _r ∈ Finset.range n_E, c_E
    · refine Finset.prod_congr rfl fun r hr ↦ ?_; simp [Finset.mem_range.mp hr]
    · simp
  · trans ∏ _u ∈ Finset.range j, c_I
    · refine Finset.prod_congr rfl fun u _ ↦ ?_; simp
    · simp

private lemma neg_one_pow_mul_prod_diag_Ico (n_E n_I j : ℕ) (hj : j < n_I) (c_E c_I μ : ℝ) :
    (-1 : ℝ) ^ (n_E + n_I - 1 - (n_E + j)) *
        (∏ s ∈ Finset.Ico (n_E + j + 1) (n_E + n_I), if s < n_E then -c_E - μ else -c_I - μ) =
      (c_I + μ) ^ (n_I - 1 - j) := by
  have hprod :
      (∏ s ∈ Finset.Ico (n_E + j + 1) (n_E + n_I), if s < n_E then -c_E - μ else -c_I - μ) =
        (-(c_I + μ)) ^ (n_I - 1 - j) := by
    trans ∏ _s ∈ Finset.Ico (n_E + j + 1) (n_E + n_I), (-(c_I + μ))
    · refine Finset.prod_congr rfl fun s hs ↦ ?_
      have hs' : ¬ (s < n_E) := by rw [Finset.mem_Ico] at hs; omega
      simp only [hs', ↓reduceIte]; ring
    · simp only [Finset.prod_const, Nat.card_Ico]; congr 1; omega
  have hexp : n_E + n_I - 1 - (n_E + j) = n_I - 1 - j := by omega
  rw [hprod, hexp, ← mul_pow]; congr 1; ring

end DetHelpers

/-- Geometric-sum formula for $(-1)^{n_E + n_I} \det(A - \mu I)$ over all compartment counts
$n_E, n_I \in \mathbb{N}$ and all real parameters. -/
theorem det_influenzaMatrix_sub_smul_eq_sum (n_E n_I : ℕ) (β T c_E c_I p c v_a μ : ℝ) :
    (-1 : ℝ) ^ (n_E + n_I) * (influenzaMatrix n_E n_I β T c_E c_I p c v_a - μ • 1).det =
      (c_E + μ) ^ n_E * (c_I + μ) ^ n_I * (c + μ) * μ +
        β * T * c_E ^ n_E * p * (-μ) *
          ∑ j ∈ Finset.range n_I, c_I ^ j * (c_I + μ) ^ (n_I - 1 - j) := by
  let A := influenzaMatrix n_E n_I β T c_E c_I p c v_a
  have hlast : ∀ j : Fin (n_E + n_I + 2), j ≠ Fin.last (n_E + n_I + 1) →
      (A - μ • 1) (Fin.last (n_E + n_I + 1)) j = 0 := by
    intro j hj
    have hgrad : Fin.last (n_E + n_I + 1) = gradIdx n_E n_I := rfl
    have hj' : gradIdx n_E n_I ≠ j := fun h ↦ hj h.symm
    simp [A, hgrad, Matrix.sub_apply, hj']
  have hexp := det_of_last_row_eq_single (m := n_E + n_I + 1) (A - μ • 1) hlast
  have hlast_diag : (A - μ • 1) (Fin.last (n_E + n_I + 1)) (Fin.last (n_E + n_I + 1)) = -μ := by
    have hgrad : Fin.last (n_E + n_I + 1) = gradIdx n_E n_I := rfl
    simp [A, hgrad]
  rw [hexp, hlast_diag, submatrix_influenzaMatrix_sub_smul]
  rcases Nat.eq_zero_or_pos (n_E + n_I) with hN0 | hNpos
  · obtain ⟨rfl, rfl⟩ : n_E = 0 ∧ n_I = 0 := by omega
    rw [Matrix.det_fin_one]
    simp only [borderedBidiag, Matrix.of_apply, Fin.val_zero, lt_self_iff_false, ↓reduceIte,
      add_zero, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, mul_zero]; ring
  · obtain ⟨m, hm⟩ : ∃ m, n_E + n_I = m + 1 := ⟨n_E + n_I - 1, by omega⟩
    let diag : ℕ → ℝ := fun k ↦ if k < n_E then -c_E - μ else -c_I - μ
    let sub : ℕ → ℝ := fun k ↦ if k < n_E then c_E else c_I
    let bot : ℕ → ℝ := fun k ↦ if n_E ≤ k then p else 0
    have hdet : (borderedBidiag (n_E + n_I) diag sub bot (β * T) (-c - μ)).det =
        (∏ k ∈ Finset.range (n_E + n_I), diag k) * (-c - μ) + (-1 : ℝ) ^ (n_E + n_I) * (β * T) *
          ∑ k ∈ Finset.range (n_E + n_I), (-1 : ℝ) ^ (m - k) * bot k *
            (∏ r ∈ Finset.range k, sub r) * (∏ s ∈ Finset.Ico (k + 1) (n_E + n_I), diag s) := by
      rw [hm]; exact det_borderedBidiag_succ m diag sub bot (β * T) (-c - μ)
    have hprod := neg_one_pow_mul_prod_diag n_E n_I c_E c_I μ
    have hsum : (∑ k ∈ Finset.range (n_E + n_I), (-1 : ℝ) ^ (m - k) * bot k *
        (∏ r ∈ Finset.range k, sub r) * (∏ s ∈ Finset.Ico (k + 1) (n_E + n_I), diag s)) =
          p * c_E ^ n_E * ∑ j ∈ Finset.range n_I, c_I ^ j * (c_I + μ) ^ (n_I - 1 - j) := by
      rw [Finset.sum_range_add]
      have hsumE : (∑ k ∈ Finset.range n_E, (-1 : ℝ) ^ (m - k) * bot k *
          (∏ r ∈ Finset.range k, sub r) * (∏ s ∈ Finset.Ico (k + 1) (n_E + n_I), diag s)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk' : ¬ (n_E ≤ k) := by have := Finset.mem_range.mp hk; omega
        have hbot0 : bot k = 0 := by simp [bot, hk']
        rw [hbot0]; ring
      rw [hsumE, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < n_I := Finset.mem_range.mp hj
      have hm_eq : m = n_E + n_I - 1 := by omega
      have hbot_eq : bot (n_E + j) = p := by simp [bot]
      have hsub_eq := prod_sub_add n_E j c_E c_I
      have hdiag_eq : (-1 : ℝ) ^ (m - (n_E + j)) *
          (∏ s ∈ Finset.Ico (n_E + j + 1) (n_E + n_I), diag s) = (c_I + μ) ^ (n_I - 1 - j) := by
        rw [hm_eq]; exact neg_one_pow_mul_prod_diag_Ico n_E n_I j hj' c_E c_I μ
      calc (-1 : ℝ) ^ (m - (n_E + j)) * bot (n_E + j) * (∏ r ∈ Finset.range (n_E + j), sub r) *
            (∏ s ∈ Finset.Ico (n_E + j + 1) (n_E + n_I), diag s)
          = bot (n_E + j) * (∏ r ∈ Finset.range (n_E + j), sub r) * ((-1 : ℝ) ^ (m - (n_E + j)) *
              (∏ s ∈ Finset.Ico (n_E + j + 1) (n_E + n_I), diag s)) := by ring
        _ = p * (c_E ^ n_E * c_I ^ j) * (c_I + μ) ^ (n_I - 1 - j) := by
            rw [hbot_eq, hsub_eq, hdiag_eq]
        _ = p * c_E ^ n_E * (c_I ^ j * (c_I + μ) ^ (n_I - 1 - j)) := by ring
    have hsign_sq : (-1 : ℝ) ^ (n_E + n_I) * (-1 : ℝ) ^ (n_E + n_I) = 1 := by
      rw [← mul_pow]; norm_num
    rw [hdet, hsum]
    calc (-1 : ℝ) ^ (n_E + n_I) * ((-μ) * ((∏ k ∈ Finset.range (n_E + n_I), diag k) * (-c - μ) +
            (-1 : ℝ) ^ (n_E + n_I) * (β * T) *
              (p * c_E ^ n_E * ∑ j ∈ Finset.range n_I, c_I ^ j * (c_I + μ) ^ (n_I - 1 - j))))
        = ((-1 : ℝ) ^ (n_E + n_I) * ∏ k ∈ Finset.range (n_E + n_I), diag k) * ((-c - μ) * (-μ)) +
            ((-1 : ℝ) ^ (n_E + n_I) * (-1 : ℝ) ^ (n_E + n_I)) * (β * T * c_E ^ n_E * p * (-μ) *
              ∑ j ∈ Finset.range n_I, c_I ^ j * (c_I + μ) ^ (n_I - 1 - j)) := by ring
      _ = (c_E + μ) ^ n_E * (c_I + μ) ^ n_I * ((-c - μ) * (-μ)) +
            1 * (β * T * c_E ^ n_E * p * (-μ) *
              ∑ j ∈ Finset.range n_I, c_I ^ j * (c_I + μ) ^ (n_I - 1 - j)) := by
          rw [hprod, hsign_sq]
      _ = (c_E + μ) ^ n_E * (c_I + μ) ^ n_I * (c + μ) * μ +
            β * T * c_E ^ n_E * p * (-μ) *
              ∑ j ∈ Finset.range n_I, c_I ^ j * (c_I + μ) ^ (n_I - 1 - j) := by ring

/-- Closed-form determinant identity for the influenza compartment matrix $A$:
$$(-1)^{n_E + n_I} \det(A - \mu I) =
  (c_E + \mu)^{n_E} (c_I + \mu)^{n_I} (c + \mu) \mu +
  \beta T c_E^{n_E} p \bigl(c_I^{n_I} - (c_I + \mu)^{n_I}\bigr)$$
for all $n_E, n_I \in \mathbb{N}$ and all real parameters. -/
theorem det_influenzaMatrix_sub_smul (n_E n_I : ℕ) (β T c_E c_I p c v_a μ : ℝ) :
    (-1 : ℝ) ^ (n_E + n_I) * (influenzaMatrix n_E n_I β T c_E c_I p c v_a - μ • 1).det =
      (c_E + μ) ^ n_E * (c_I + μ) ^ n_I * (c + μ) * μ +
        β * T * c_E ^ n_E * p * (c_I ^ n_I - (c_I + μ) ^ n_I) := by
  rw [det_influenzaMatrix_sub_smul_eq_sum]
  have hgeom : (-μ) * (∑ j ∈ Finset.range n_I, c_I ^ j * (c_I + μ) ^ (n_I - 1 - j)) =
      c_I ^ n_I - (c_I + μ) ^ n_I := by
    rw [show -μ = c_I - (c_I + μ) by ring]; exact (Commute.all c_I (c_I + μ)).mul_geom_sum₂ n_I
  rw [mul_assoc (β * T * c_E ^ n_E * p), hgeom]

/-- Closed-form characteristic polynomial of `influenzaMatrix n_E n_I β T c_E c_I p c v_a`. -/
theorem charpoly_influenzaMatrix (n_E n_I : ℕ) (β T c_E c_I p c v_a : ℝ) :
    (influenzaMatrix n_E n_I β T c_E c_I p c v_a).charpoly =
      (C c_E + X) ^ n_E * (C c_I + X) ^ n_I * (C c + X) * X +
        C (β * T * c_E ^ n_E * p) * (C (c_I ^ n_I) - (C c_I + X) ^ n_I) := by
  apply Polynomial.funext; intro μ; rw [Matrix.eval_charpoly]
  have hmat : Matrix.scalar (Fin (n_E + n_I + 2)) μ - influenzaMatrix n_E n_I β T c_E c_I p c v_a =
      -(influenzaMatrix n_E n_I β T c_E c_I p c v_a - μ • 1) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_boole]
    split_ifs <;> ring
  have hpow : (-1 : ℝ) ^ (n_E + n_I + 2) = (-1 : ℝ) ^ (n_E + n_I) := by rw [pow_add]; norm_num
  rw [hmat, Matrix.det_neg, Fintype.card_fin, hpow, det_influenzaMatrix_sub_smul]; simp

/-- Closed-form characteristic polynomial of `influenzaSliceEndo n_E n_I β T c_E c_I p c v_a`. -/
theorem charpoly_influenzaSliceEndo (n_E n_I : ℕ) (β T c_E c_I p c v_a : ℝ) :
    (influenzaSliceEndo n_E n_I β T c_E c_I p c v_a).charpoly =
      (C c_E + X) ^ n_E * (C c_I + X) ^ n_I * (C c + X) * X +
        C (β * T * c_E ^ n_E * p) * (C (c_I ^ n_I) - (C c_I + X) ^ n_I) := by
  rw [influenzaSliceEndo_def, Matrix.charpoly_toLin', charpoly_influenzaMatrix]

/-- Evaluation of the characteristic polynomial of `influenzaSliceEndo` at any scalar
$\mu \in \mathbb{R}$. -/
theorem eval_charpoly_influenzaSliceEndo (n_E n_I : ℕ) (β T c_E c_I p c v_a μ : ℝ) :
    (influenzaSliceEndo n_E n_I β T c_E c_I p c v_a).charpoly.eval μ =
      (c_E + μ) ^ n_E * (c_I + μ) ^ n_I * (c + μ) * μ +
        β * T * c_E ^ n_E * p * (c_I ^ n_I - (c_I + μ) ^ n_I) := by
  rw [charpoly_influenzaSliceEndo]; simp

/-! ### Eclipse-free ($n_E = 0$) characteristic polynomial and eigenvalues -/

/-- Closed-form determinant identity for `influenzaMatrix 0 n_I` ($n_E = 0$):
$$(-1)^{n_I} \det(A - \mu I) =
  (c_I + \mu)^{n_I} (c + \mu) \mu + \beta T p \bigl(c_I^{n_I} - (c_I + \mu)^{n_I}\bigr).$$ -/
theorem det_influenzaMatrix_zero_sub_smul (n_I : ℕ) (β T c_E c_I p c v_a μ : ℝ) :
    (-1 : ℝ) ^ n_I * (influenzaMatrix 0 n_I β T c_E c_I p c v_a - μ • 1).det =
      (c_I + μ) ^ n_I * (c + μ) * μ + β * T * p * (c_I ^ n_I - (c_I + μ) ^ n_I) := by
  simpa using det_influenzaMatrix_sub_smul 0 n_I β T c_E c_I p c v_a μ

/-- Closed-form determinant identity for `noEclipseMatrix n_I` on `Fin (n_I + 2)`:
$$(-1)^{n_I} \det(A - \mu I) =
  (c_I + \mu)^{n_I} (c + \mu) \mu + \beta T p \bigl(c_I^{n_I} - (c_I + \mu)^{n_I}\bigr).$$ -/
theorem det_noEclipseMatrix_sub_smul (n_I : ℕ) (β T c_I p c v_a μ : ℝ) :
    (-1 : ℝ) ^ n_I * (noEclipseMatrix n_I β T c_I p c v_a - μ • 1).det =
      (c_I + μ) ^ n_I * (c + μ) * μ + β * T * p * (c_I ^ n_I - (c_I + μ) ^ n_I) := by
  let e := finCongr (by omega : 0 + n_I + 2 = n_I + 2)
  have hre : noEclipseMatrix n_I β T c_I p c v_a - μ • 1 =
      Matrix.reindex e e (influenzaMatrix 0 n_I β T 0 c_I p c v_a - μ • 1) := by
    ext i j; simp [noEclipseMatrix_def, e, Matrix.sub_apply, Matrix.one_apply]
  rw [hre, Matrix.det_reindex_self, det_influenzaMatrix_zero_sub_smul]

/-- Characteristic polynomial of `noEclipseMatrix n_I`. -/
theorem charpoly_noEclipseMatrix (n_I : ℕ) (β T c_I p c v_a : ℝ) :
    (noEclipseMatrix n_I β T c_I p c v_a).charpoly =
      (C c_I + X) ^ n_I * (C c + X) * X + C (β * T * p) * (C (c_I ^ n_I) - (C c_I + X) ^ n_I) := by
  rw [noEclipseMatrix_def, Matrix.charpoly_reindex, charpoly_influenzaMatrix]; simp

/-- Characteristic polynomial of `noEclipseEndo n_I`. -/
theorem charpoly_noEclipseEndo (n_I : ℕ) (β T c_I p c v_a : ℝ) :
    (noEclipseEndo n_I β T c_I p c v_a).charpoly =
      (C c_I + X) ^ n_I * (C c + X) * X + C (β * T * p) * (C (c_I ^ n_I) - (C c_I + X) ^ n_I) := by
  rw [noEclipseEndo_def, Matrix.charpoly_toLin', charpoly_noEclipseMatrix]

/-- Evaluation of the characteristic polynomial of `noEclipseEndo n_I` at $\mu \in \mathbb{R}$. -/
theorem eval_charpoly_noEclipseEndo (n_I : ℕ) (β T c_I p c v_a μ : ℝ) :
    (noEclipseEndo n_I β T c_I p c v_a).charpoly.eval μ =
      (c_I + μ) ^ n_I * (c + μ) * μ + β * T * p * (c_I ^ n_I - (c_I + μ) ^ n_I) := by
  rw [charpoly_noEclipseEndo]; simp

/-- A real number $\mu$ is an eigenvalue of `noEclipseEndo n_I` if and only if
$$(c_I + \mu)^{n_I} (c + \mu) \mu + \beta T p \bigl(c_I^{n_I} - (c_I + \mu)^{n_I}\bigr) = 0.$$ -/
theorem hasEigenvalue_noEclipseEndo_iff (n_I : ℕ) (β T c_I p c v_a μ : ℝ) :
    Module.End.HasEigenvalue (noEclipseEndo n_I β T c_I p c v_a) μ ↔
      (c_I + μ) ^ n_I * (c + μ) * μ + β * T * p * (c_I ^ n_I - (c_I + μ) ^ n_I) = 0 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    eval_charpoly_noEclipseEndo]

/-- Zero is unconditionally an eigenvalue of `noEclipseEndo n_I` for all $n_I \in \mathbb{N}$. -/
theorem hasEigenvalue_noEclipseEndo_zero (n_I : ℕ) (β T c_I p c v_a : ℝ) :
    Module.End.HasEigenvalue (noEclipseEndo n_I β T c_I p c v_a) 0 := by
  rw [hasEigenvalue_noEclipseEndo_iff]; ring

end Papers.arxiv_2110_02790
