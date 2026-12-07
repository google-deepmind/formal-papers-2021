/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Baseilhac, "Freidel-Maillet type
   presentations of $U_q(sl_2)$", arXiv:2106.11715, https://arxiv.org/abs/2106.11715, DOI:
   https://doi.org/10.1016/j.nuclphysb.2022.115682. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11715.SpectralLax

import Mathlib.Tactic

/-!
# Spectral Freidel--Maillet Algebra $\mathcal{A}$ and Universal $K$-Operator

This module formalizes the four-generator associative algebra $\mathcal{A}$, its conditional
relation-redundancy theorems, the universal spectral $K$-operator $\tilde{\mathcal{K}}_g(u)$, and
the complete equivalence between the spectral Freidel--Maillet equation and the defining relations
of $\mathcal{A}$ from Section 4 (`\label{sec4}`, `main.tex` lines
1515--1588) of Pascal Baseilhac, *Freidel--Maillet type presentations of $U_q(sl_2)$*
(`arXiv:2106.11715v2`) under standard Lean axioms.

## Main declarations

* `SpectralGen`, `SpectralRel`, `SpectralAlg`, `specW0`, `specW1`, `specZ1`, `specZ1Tilde`,
  `spectral_relations`, `spectralLift`, `spectral_hom_ext`, `spectral_induction`,
  `spectral_commute_of_commute_generators`: the associative algebra $\mathcal{A}$, its universal
  property, and algebraic induction and centrality criteria.
* `spectral_adwg_of_wg1_wg3`, `spectral_wg1_of_wg2_adwg`: sharp conditional derivations of the
  commutator relations `(4.10)` and `(4.7)` under $k_+ \ne 0 \lor k_- \ne 0$ and
  $\bar{\epsilon}_+ \ne 0 \lor \bar{\epsilon}_- \ne 0$.
* `kGenMat`, `kSpectralGen`, `leg1_mul_rZero_mul_leg2_apply`, `mul_of_qComm_eq_neg`,
  `isFreidelMailletPair_kGenMat_of_relations`, `isFreidelMailletPair_kSpectralGen`,
  `relations_of_isFreidelMailletPair_kGenMat_at`, `isFreidelMailletPair_kGenMat_iff`: Lemma 4.1
  forward and converse equivalence between the spectral Freidel--Maillet equation and the defining
  relations `(4.7)`--`(4.10)` of $\mathcal{A}$.

## Source correspondence

Corresponds to `main.tex` lines 1523--1578:

* `\label{wg1}`--`\label{adwg}` (`main.tex:1523--1533`): `SpectralGen`, `SpectralRel`,
  `SpectralAlg`, `specW0`, `specW1`, `specZ1`, `specZ1Tilde`, `specW0_mul_specW1_sub`,
  `spec_qComm_w0_z1`, `spec_qComm_z1Tilde_w0`, `spec_qComm_w1_z1Tilde`, `spec_qComm_z1_w1`,
  `specZ1_mul_specZ1Tilde_sub`, `spectral_relations`, `spectralLift`, `spectral_hom_ext`,
  `spectral_induction`, `spectral_adwg_of_wg1_wg3`, `spectral_wg1_of_wg2_adwg`.
* Lemma 4.1 (`\label{lem:Kg}`, `main.tex:1534--1578`): `kGenMat`,
  `kSpectralGen`, `isFreidelMailletPair_kGenMat_of_relations`,
  `isFreidelMailletPair_kSpectralGen`, `relations_of_isFreidelMailletPair_kGenMat_at`,
  `isFreidelMailletPair_kGenMat_iff`.

## Formalization Notes

* Redundancy remark after `(4.10)` (`main.tex:1531--1532`): the prose states without parameter
  side-conditions that `(4.10)` follows from `(4.7)`--`(4.9)` and conversely `(4.7)` follows from
  `(4.8)`--`(4.10)`. At $(k_+, k_-) = (0, 0)$ (as in $\varphi_c$ of Table 1), `(4.7)`--`(4.9)`
  do not imply `(4.10)`, and at $(\bar{\epsilon}_+, \bar{\epsilon}_-) = (0, 0)$ (as in
  $\varphi'_c$ of Table 1), `(4.8)`--`(4.10)` do not imply `(4.7)`. Accordingly `SpectralAlg`
  imposes all six relations `(4.7)`--`(4.10)`, while `spectral_adwg_of_wg1_wg3` and
  `spectral_wg1_of_wg2_adwg` prove the sharp conditional derivations under
  $k_+ \ne 0 \lor k_- \ne 0$ and $\bar{\epsilon}_+ \ne 0 \lor \bar{\epsilon}_- \ne 0$
  respectively.
-/

public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2106_11715

open QuantumGroup QuantumGroup.UqGl2

private lemma fin2_cases_alg (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-! ### 1. The spectral Freidel--Maillet algebra $\mathcal{A}$ and conditional redundancy -/

/-- The four generator labels $\{\mathcal{W}_0, \mathcal{W}_1, \mathcal{Z}_1,
\tilde{\mathcal{Z}}_1\}$ of the spectral Freidel--Maillet algebra $\mathcal{A}$. -/
inductive SpectralGen
  | w0
  | w1
  | z1
  | z1Tilde
  deriving DecidableEq

/-- Defining commutator and $q$-commutator relations of the spectral Freidel--Maillet algebra
$\mathcal{A}$ on `FreeAlgebra 𝕜 SpectralGen`. -/
inductive SpectralRel {𝕜 : Type*} [Field 𝕜] (q kPlus kMinus epsPlus epsMinus : 𝕜) :
    FreeAlgebra 𝕜 SpectralGen → FreeAlgebra 𝕜 SpectralGen → Prop
  | wg1 : SpectralRel q kPlus kMinus epsPlus epsMinus
      (FreeAlgebra.ι 𝕜 .w0 * FreeAlgebra.ι 𝕜 .w1 - FreeAlgebra.ι 𝕜 .w1 * FreeAlgebra.ι 𝕜 .w0)
      (kPlus • FreeAlgebra.ι 𝕜 .z1Tilde - kMinus • FreeAlgebra.ι 𝕜 .z1)
  | wg2a : SpectralRel q kPlus kMinus epsPlus epsMinus
      (q • (FreeAlgebra.ι 𝕜 .w0 * FreeAlgebra.ι 𝕜 .z1) -
        q⁻¹ • (FreeAlgebra.ι 𝕜 .z1 * FreeAlgebra.ι 𝕜 .w0))
      (-(kPlus * epsPlus) • 1)
  | wg2b : SpectralRel q kPlus kMinus epsPlus epsMinus
      (q • (FreeAlgebra.ι 𝕜 .z1Tilde * FreeAlgebra.ι 𝕜 .w0) -
        q⁻¹ • (FreeAlgebra.ι 𝕜 .w0 * FreeAlgebra.ι 𝕜 .z1Tilde))
      (-(kMinus * epsPlus) • 1)
  | wg3a : SpectralRel q kPlus kMinus epsPlus epsMinus
      (q • (FreeAlgebra.ι 𝕜 .w1 * FreeAlgebra.ι 𝕜 .z1Tilde) -
        q⁻¹ • (FreeAlgebra.ι 𝕜 .z1Tilde * FreeAlgebra.ι 𝕜 .w1))
      (-(kMinus * epsMinus) • 1)
  | wg3b : SpectralRel q kPlus kMinus epsPlus epsMinus
      (q • (FreeAlgebra.ι 𝕜 .z1 * FreeAlgebra.ι 𝕜 .w1) -
        q⁻¹ • (FreeAlgebra.ι 𝕜 .w1 * FreeAlgebra.ι 𝕜 .z1))
      (-(kPlus * epsMinus) • 1)
  | adwg : SpectralRel q kPlus kMinus epsPlus epsMinus
      (FreeAlgebra.ι 𝕜 .z1 * FreeAlgebra.ι 𝕜 .z1Tilde -
        FreeAlgebra.ι 𝕜 .z1Tilde * FreeAlgebra.ι 𝕜 .z1)
      ((q - q⁻¹) • (epsPlus • FreeAlgebra.ι 𝕜 .w1 - epsMinus • FreeAlgebra.ι 𝕜 .w0))

/-- The associative algebra $\mathcal{A}$ generated by
$\{\mathcal{W}_0, \mathcal{W}_1, \mathcal{Z}_1, \tilde{\mathcal{Z}}_1\}$ modulo `SpectralRel`. -/
@[expose] def SpectralAlg (𝕜 : Type*) [Field 𝕜] (q kPlus kMinus epsPlus epsMinus : 𝕜) : Type _ :=
  RingQuot (SpectralRel (𝕜 := 𝕜) q kPlus kMinus epsPlus epsMinus)

instance instRingSpectralAlg (𝕜 : Type*) [Field 𝕜] (q kPlus kMinus epsPlus epsMinus : 𝕜) :
    Ring (SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus) :=
  inferInstanceAs (Ring (RingQuot (SpectralRel (𝕜 := 𝕜) q kPlus kMinus epsPlus epsMinus)))

instance instAlgebraSpectralAlg (𝕜 : Type*) [Field 𝕜] (q kPlus kMinus epsPlus epsMinus : 𝕜) :
    Algebra 𝕜 (SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus) :=
  inferInstanceAs (Algebra 𝕜 (RingQuot (SpectralRel (𝕜 := 𝕜) q kPlus kMinus epsPlus epsMinus)))

section SpectralAlgAPI

variable {𝕜 : Type*} [Field 𝕜]

/-- Canonical quotient map from `FreeAlgebra 𝕜 SpectralGen` to `SpectralAlg`. -/
def spectralMkAlgHom (q kPlus kMinus epsPlus epsMinus : 𝕜) :
    FreeAlgebra 𝕜 SpectralGen →ₐ[𝕜] SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus :=
  RingQuot.mkAlgHom 𝕜 (SpectralRel (𝕜 := 𝕜) q kPlus kMinus epsPlus epsMinus)

/-- Image of a generator label in `SpectralAlg`. -/
def specGenerator (q kPlus kMinus epsPlus epsMinus : 𝕜) (g : SpectralGen) :
    SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus :=
  spectralMkAlgHom q kPlus kMinus epsPlus epsMinus (FreeAlgebra.ι 𝕜 g)

/-- Definitional unfolding of `specGenerator` via `spectralMkAlgHom`. -/
theorem specGenerator_def (q kPlus kMinus epsPlus epsMinus : 𝕜) (g : SpectralGen) :
    specGenerator q kPlus kMinus epsPlus epsMinus g =
      spectralMkAlgHom q kPlus kMinus epsPlus epsMinus (FreeAlgebra.ι 𝕜 g) := by rfl

/-- Evaluation of `spectralMkAlgHom` on a free-algebra generator. -/
@[simp] theorem spectralMkAlgHom_ι (q kPlus kMinus epsPlus epsMinus : 𝕜) (g : SpectralGen) :
    spectralMkAlgHom q kPlus kMinus epsPlus epsMinus (FreeAlgebra.ι 𝕜 g) =
      specGenerator q kPlus kMinus epsPlus epsMinus g := by rfl

/-- Generator $\mathcal{W}_0$ of `SpectralAlg`. -/
abbrev specW0 (q kPlus kMinus epsPlus epsMinus : 𝕜) :
    SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus :=
  specGenerator q kPlus kMinus epsPlus epsMinus .w0

/-- Generator $\mathcal{W}_1$ of `SpectralAlg`. -/
abbrev specW1 (q kPlus kMinus epsPlus epsMinus : 𝕜) :
    SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus :=
  specGenerator q kPlus kMinus epsPlus epsMinus .w1

/-- Generator $\mathcal{Z}_1$ of `SpectralAlg`. -/
abbrev specZ1 (q kPlus kMinus epsPlus epsMinus : 𝕜) :
    SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus :=
  specGenerator q kPlus kMinus epsPlus epsMinus .z1

/-- Generator $\tilde{\mathcal{Z}}_1$ of `SpectralAlg`. -/
abbrev specZ1Tilde (q kPlus kMinus epsPlus epsMinus : 𝕜) :
    SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus :=
  specGenerator q kPlus kMinus epsPlus epsMinus .z1Tilde

private lemma spectral_rel {q kPlus kMinus epsPlus epsMinus : 𝕜}
    {a b : FreeAlgebra 𝕜 SpectralGen}
    (h : SpectralRel (𝕜 := 𝕜) q kPlus kMinus epsPlus epsMinus a b) :
    spectralMkAlgHom q kPlus kMinus epsPlus epsMinus a =
      spectralMkAlgHom q kPlus kMinus epsPlus epsMinus b :=
  RingQuot.mkAlgHom_rel 𝕜 h

/-- Commutator relation
$[\mathcal{W}_0, \mathcal{W}_1] = k_+ \tilde{\mathcal{Z}}_1 - k_- \mathcal{Z}_1$ in `SpectralAlg`.
-/
theorem specW0_mul_specW1_sub (q kPlus kMinus epsPlus epsMinus : 𝕜) :
    specW0 q kPlus kMinus epsPlus epsMinus * specW1 q kPlus kMinus epsPlus epsMinus -
      specW1 q kPlus kMinus epsPlus epsMinus * specW0 q kPlus kMinus epsPlus epsMinus =
      kPlus • specZ1Tilde q kPlus kMinus epsPlus epsMinus -
        kMinus • specZ1 q kPlus kMinus epsPlus epsMinus := by
  simpa only [map_sub, map_mul, map_smul, spectralMkAlgHom_ι] using
    spectral_rel (.wg1 : SpectralRel q kPlus kMinus epsPlus epsMinus _ _)

/-- The $q$-commutator relation $[\mathcal{W}_0, \mathcal{Z}_1]_q = -k_+ \bar{\epsilon}_+$ in
`SpectralAlg`. -/
theorem spec_qComm_w0_z1 (q kPlus kMinus epsPlus epsMinus : 𝕜) :
    qComm q (specW0 q kPlus kMinus epsPlus epsMinus) (specZ1 q kPlus kMinus epsPlus epsMinus) =
      -(kPlus * epsPlus) • 1 := by
  rw [qComm_def]
  simpa only [map_sub, map_mul, map_smul, map_one, spectralMkAlgHom_ι] using
    spectral_rel (.wg2a : SpectralRel q kPlus kMinus epsPlus epsMinus _ _)

/-- The $q$-commutator relation $[\tilde{\mathcal{Z}}_1, \mathcal{W}_0]_q = -k_- \bar{\epsilon}_+$
in `SpectralAlg`. -/
theorem spec_qComm_z1Tilde_w0 (q kPlus kMinus epsPlus epsMinus : 𝕜) :
    qComm q (specZ1Tilde q kPlus kMinus epsPlus epsMinus)
      (specW0 q kPlus kMinus epsPlus epsMinus) = -(kMinus * epsPlus) • 1 := by
  rw [qComm_def]
  simpa only [map_sub, map_mul, map_smul, map_one, spectralMkAlgHom_ι] using
    spectral_rel (.wg2b : SpectralRel q kPlus kMinus epsPlus epsMinus _ _)

/-- The $q$-commutator relation $[\mathcal{W}_1, \tilde{\mathcal{Z}}_1]_q = -k_- \bar{\epsilon}_-$
in `SpectralAlg`. -/
theorem spec_qComm_w1_z1Tilde (q kPlus kMinus epsPlus epsMinus : 𝕜) :
    qComm q (specW1 q kPlus kMinus epsPlus epsMinus)
      (specZ1Tilde q kPlus kMinus epsPlus epsMinus) = -(kMinus * epsMinus) • 1 := by
  rw [qComm_def]
  simpa only [map_sub, map_mul, map_smul, map_one, spectralMkAlgHom_ι] using
    spectral_rel (.wg3a : SpectralRel q kPlus kMinus epsPlus epsMinus _ _)

/-- The $q$-commutator relation $[\mathcal{Z}_1, \mathcal{W}_1]_q = -k_+ \bar{\epsilon}_-$ in
`SpectralAlg`. -/
theorem spec_qComm_z1_w1 (q kPlus kMinus epsPlus epsMinus : 𝕜) :
    qComm q (specZ1 q kPlus kMinus epsPlus epsMinus)
      (specW1 q kPlus kMinus epsPlus epsMinus) = -(kPlus * epsMinus) • 1 := by
  rw [qComm_def]
  simpa only [map_sub, map_mul, map_smul, map_one, spectralMkAlgHom_ι] using
    spectral_rel (.wg3b : SpectralRel q kPlus kMinus epsPlus epsMinus _ _)

/-- Commutator relation
$[\mathcal{Z}_1, \tilde{\mathcal{Z}}_1] = (q - q^{-1})(\bar{\epsilon}_+ \mathcal{W}_1 -
\bar{\epsilon}_- \mathcal{W}_0)$ in `SpectralAlg`. -/
theorem specZ1_mul_specZ1Tilde_sub (q kPlus kMinus epsPlus epsMinus : 𝕜) :
    specZ1 q kPlus kMinus epsPlus epsMinus * specZ1Tilde q kPlus kMinus epsPlus epsMinus -
      specZ1Tilde q kPlus kMinus epsPlus epsMinus * specZ1 q kPlus kMinus epsPlus epsMinus =
      (q - q⁻¹) • (epsPlus • specW1 q kPlus kMinus epsPlus epsMinus -
        epsMinus • specW0 q kPlus kMinus epsPlus epsMinus) := by
  simpa only [map_sub, map_mul, map_smul, spectralMkAlgHom_ι] using
    spectral_rel (.adwg : SpectralRel q kPlus kMinus epsPlus epsMinus _ _)

/-- Conjunction of all six defining relations of `SpectralAlg`. -/
theorem spectral_relations (q kPlus kMinus epsPlus epsMinus : 𝕜) :
    (specW0 q kPlus kMinus epsPlus epsMinus * specW1 q kPlus kMinus epsPlus epsMinus -
      specW1 q kPlus kMinus epsPlus epsMinus * specW0 q kPlus kMinus epsPlus epsMinus =
      kPlus • specZ1Tilde q kPlus kMinus epsPlus epsMinus -
        kMinus • specZ1 q kPlus kMinus epsPlus epsMinus) ∧
    qComm q (specW0 q kPlus kMinus epsPlus epsMinus)
      (specZ1 q kPlus kMinus epsPlus epsMinus) = -(kPlus * epsPlus) • 1 ∧
    qComm q (specZ1Tilde q kPlus kMinus epsPlus epsMinus)
      (specW0 q kPlus kMinus epsPlus epsMinus) = -(kMinus * epsPlus) • 1 ∧
    qComm q (specW1 q kPlus kMinus epsPlus epsMinus)
      (specZ1Tilde q kPlus kMinus epsPlus epsMinus) = -(kMinus * epsMinus) • 1 ∧
    qComm q (specZ1 q kPlus kMinus epsPlus epsMinus)
      (specW1 q kPlus kMinus epsPlus epsMinus) = -(kPlus * epsMinus) • 1 ∧
    (specZ1 q kPlus kMinus epsPlus epsMinus * specZ1Tilde q kPlus kMinus epsPlus epsMinus -
      specZ1Tilde q kPlus kMinus epsPlus epsMinus * specZ1 q kPlus kMinus epsPlus epsMinus =
      (q - q⁻¹) • (epsPlus • specW1 q kPlus kMinus epsPlus epsMinus -
        epsMinus • specW0 q kPlus kMinus epsPlus epsMinus)) :=
  ⟨specW0_mul_specW1_sub .., spec_qComm_w0_z1 .., spec_qComm_z1Tilde_w0 ..,
   spec_qComm_w1_z1Tilde .., spec_qComm_z1_w1 .., specZ1_mul_specZ1Tilde_sub ..⟩

/-- Universal property of `SpectralAlg`: four elements in a `𝕜`-algebra `B` satisfying the six
defining relations induce a `𝕜`-algebra homomorphism `SpectralAlg →ₐ[𝕜] B`. -/
def spectralLift {B : Type*} [Ring B] [Algebra 𝕜 B] (q kPlus kMinus epsPlus epsMinus : 𝕜)
    (vw0 vw1 vz1 vz1t : B)
    (hw01 : vw0 * vw1 - vw1 * vw0 = kPlus • vz1t - kMinus • vz1)
    (hw0z1 : qComm q vw0 vz1 = -(kPlus * epsPlus) • 1)
    (hz1tw0 : qComm q vz1t vw0 = -(kMinus * epsPlus) • 1)
    (hw1z1t : qComm q vw1 vz1t = -(kMinus * epsMinus) • 1)
    (hz1w1 : qComm q vz1 vw1 = -(kPlus * epsMinus) • 1)
    (hz1z1t : vz1 * vz1t - vz1t * vz1 = (q - q⁻¹) • (epsPlus • vw1 - epsMinus • vw0)) :
    SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus →ₐ[𝕜] B :=
  RingQuot.liftAlgHom 𝕜 ⟨FreeAlgebra.lift 𝕜
    (fun | .w0 => vw0 | .w1 => vw1 | .z1 => vz1 | .z1Tilde => vz1t), by
    rintro _ _ (h | h | h | h | h | h)
    · simpa only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply] using hw01
    · simpa only [qComm_def, map_sub, map_mul, map_smul, map_one, FreeAlgebra.lift_ι_apply]
        using hw0z1
    · simpa only [qComm_def, map_sub, map_mul, map_smul, map_one, FreeAlgebra.lift_ι_apply]
        using hz1tw0
    · simpa only [qComm_def, map_sub, map_mul, map_smul, map_one, FreeAlgebra.lift_ι_apply]
        using hw1z1t
    · simpa only [qComm_def, map_sub, map_mul, map_smul, map_one, FreeAlgebra.lift_ι_apply]
        using hz1w1
    · simpa only [map_sub, map_mul, map_smul, FreeAlgebra.lift_ι_apply] using hz1z1t⟩

/-- Image of `specW0` under `spectralLift`. -/
@[simp] theorem spectralLift_w0 {B : Type*} [Ring B] [Algebra 𝕜 B]
    (q kPlus kMinus epsPlus epsMinus : 𝕜) (vw0 vw1 vz1 vz1t : B)
    (hw01 hw0z1 hz1tw0 hw1z1t hz1w1 hz1z1t) :
    spectralLift q kPlus kMinus epsPlus epsMinus vw0 vw1 vz1 vz1t
      hw01 hw0z1 hz1tw0 hw1z1t hz1w1 hz1z1t (specW0 q kPlus kMinus epsPlus epsMinus) = vw0 :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Image of `specW1` under `spectralLift`. -/
@[simp] theorem spectralLift_w1 {B : Type*} [Ring B] [Algebra 𝕜 B]
    (q kPlus kMinus epsPlus epsMinus : 𝕜) (vw0 vw1 vz1 vz1t : B)
    (hw01 hw0z1 hz1tw0 hw1z1t hz1w1 hz1z1t) :
    spectralLift q kPlus kMinus epsPlus epsMinus vw0 vw1 vz1 vz1t
      hw01 hw0z1 hz1tw0 hw1z1t hz1w1 hz1z1t (specW1 q kPlus kMinus epsPlus epsMinus) = vw1 :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Image of `specZ1` under `spectralLift`. -/
@[simp] theorem spectralLift_z1 {B : Type*} [Ring B] [Algebra 𝕜 B]
    (q kPlus kMinus epsPlus epsMinus : 𝕜) (vw0 vw1 vz1 vz1t : B)
    (hw01 hw0z1 hz1tw0 hw1z1t hz1w1 hz1z1t) :
    spectralLift q kPlus kMinus epsPlus epsMinus vw0 vw1 vz1 vz1t
      hw01 hw0z1 hz1tw0 hw1z1t hz1w1 hz1z1t (specZ1 q kPlus kMinus epsPlus epsMinus) = vz1 :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Image of `specZ1Tilde` under `spectralLift`. -/
@[simp] theorem spectralLift_z1Tilde {B : Type*} [Ring B] [Algebra 𝕜 B]
    (q kPlus kMinus epsPlus epsMinus : 𝕜) (vw0 vw1 vz1 vz1t : B)
    (hw01 hw0z1 hz1tw0 hw1z1t hz1w1 hz1z1t) :
    spectralLift q kPlus kMinus epsPlus epsMinus vw0 vw1 vz1 vz1t
      hw01 hw0z1 hz1tw0 hw1z1t hz1w1 hz1z1t (specZ1Tilde q kPlus kMinus epsPlus epsMinus) =
      vz1t :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Two `𝕜`-algebra homomorphisms out of `SpectralAlg` agreeing on all four generators are equal.
-/
@[ext]
theorem spectral_hom_ext {B : Type*} [Ring B] [Algebra 𝕜 B]
    {q kPlus kMinus epsPlus epsMinus : 𝕜}
    {F G : SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus →ₐ[𝕜] B}
    (hw0 : F (specW0 q kPlus kMinus epsPlus epsMinus) =
      G (specW0 q kPlus kMinus epsPlus epsMinus))
    (hw1 : F (specW1 q kPlus kMinus epsPlus epsMinus) =
      G (specW1 q kPlus kMinus epsPlus epsMinus))
    (hz1 : F (specZ1 q kPlus kMinus epsPlus epsMinus) =
      G (specZ1 q kPlus kMinus epsPlus epsMinus))
    (hz1t : F (specZ1Tilde q kPlus kMinus epsPlus epsMinus) =
      G (specZ1Tilde q kPlus kMinus epsPlus epsMinus)) : F = G := by
  apply RingQuot.ringQuot_ext' 𝕜 F G; apply FreeAlgebra.hom_ext; funext g; cases g <;> assumption

/-- The four generators generate `SpectralAlg` as a `𝕜`-algebra. -/
theorem spectral_adjoin_range_generator (q kPlus kMinus epsPlus epsMinus : 𝕜) :
    Algebra.adjoin 𝕜 (Set.range (specGenerator (𝕜 := 𝕜) q kPlus kMinus epsPlus epsMinus)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift]
  have h : FreeAlgebra.lift 𝕜 (specGenerator (𝕜 := 𝕜) q kPlus kMinus epsPlus epsMinus) =
      spectralMkAlgHom q kPlus kMinus epsPlus epsMinus := by
    apply FreeAlgebra.hom_ext; funext g; simp
  rw [h, AlgHom.range_eq_top]
  exact RingQuot.mkAlgHom_surjective 𝕜 (SpectralRel (𝕜 := 𝕜) q kPlus kMinus epsPlus epsMinus)

/-- Algebraic induction principle for `SpectralAlg`. -/
@[elab_as_elim]
theorem spectral_induction {q kPlus kMinus epsPlus epsMinus : 𝕜}
    {C : SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus → Prop}
    (algebraMap : ∀ c, C (algebraMap 𝕜 (SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus) c))
    (generator : ∀ g, C (specGenerator q kPlus kMinus epsPlus epsMinus g))
    (mul : ∀ a b, C a → C b → C (a * b))
    (add : ∀ a b, C a → C b → C (a + b))
    (a : SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus) : C a := by
  induction (spectral_adjoin_range_generator q kPlus kMinus epsPlus epsMinus ▸ Algebra.mem_top :
      a ∈ Algebra.adjoin 𝕜
        (Set.range (specGenerator q kPlus kMinus epsPlus epsMinus))) using
    Algebra.adjoin_induction with
  | mem _ hx => obtain ⟨g, rfl⟩ := hx; exact generator g
  | algebraMap c => exact algebraMap c
  | add _ _ _ _ hx hy => exact add _ _ hx hy
  | mul _ _ _ _ hx hy => exact mul _ _ hx hy

/-- Any element of `SpectralAlg` commuting with `specW0`, `specW1`, `specZ1`, and `specZ1Tilde`
commutes with every element of `SpectralAlg`. -/
theorem spectral_commute_of_commute_generators {q kPlus kMinus epsPlus epsMinus : 𝕜}
    {z : SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus}
    (hw0 : Commute (specW0 q kPlus kMinus epsPlus epsMinus) z)
    (hw1 : Commute (specW1 q kPlus kMinus epsPlus epsMinus) z)
    (hz1 : Commute (specZ1 q kPlus kMinus epsPlus epsMinus) z)
    (hz1t : Commute (specZ1Tilde q kPlus kMinus epsPlus epsMinus) z)
    (a : SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus) : Commute a z := by
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (R := 𝕜)
    (s := Set.range (specGenerator q kPlus kMinus epsPlus epsMinus))
    (spectral_adjoin_range_generator q kPlus kMinus epsPlus epsMinus ▸ Algebra.mem_top) ?_).symm
  rintro _ ⟨g, rfl⟩; cases g; exacts [hw0.symm, hw1.symm, hz1.symm, hz1t.symm]

/-- Sharp conditional derivation of the $[\mathcal{Z}_1, \tilde{\mathcal{Z}}_1]$ commutator: in any
`𝕜`-algebra `A` with `q ≠ 0`, if the $[\mathcal{W}_0, \mathcal{W}_1]$ commutator and the four
$q$-commutator relations hold and `kPlus ≠ 0 ∨ kMinus ≠ 0`, then
$[\mathcal{Z}_1, \tilde{\mathcal{Z}}_1] = (q - q^{-1})(\bar{\epsilon}_+ \mathcal{W}_1 -
\bar{\epsilon}_- \mathcal{W}_0)$ holds. -/
theorem spectral_adwg_of_wg1_wg3 {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q kPlus kMinus epsPlus epsMinus : 𝕜} (hq : q ≠ 0) (hk : kPlus ≠ 0 ∨ kMinus ≠ 0)
    {w0 w1 z1 z1t : A}
    (hw01 : w0 * w1 - w1 * w0 = kPlus • z1t - kMinus • z1)
    (hw0z1 : qComm q w0 z1 = -(kPlus * epsPlus) • 1)
    (hz1tw0 : qComm q z1t w0 = -(kMinus * epsPlus) • 1)
    (hw1z1t : qComm q w1 z1t = -(kMinus * epsMinus) • 1)
    (hz1w1 : qComm q z1 w1 = -(kPlus * epsMinus) • 1) :
    z1 * z1t - z1t * z1 = (q - q⁻¹) • (epsPlus • w1 - epsMinus • w0) := by
  let R1 := w0 * w1 - w1 * w0 - (kPlus • z1t - kMinus • z1)
  let R2a := q • (w0 * z1) - q⁻¹ • (z1 * w0) + (kPlus * epsPlus) • (1 : A)
  let R2b := q • (z1t * w0) - q⁻¹ • (w0 * z1t) + (kMinus * epsPlus) • (1 : A)
  let R3a := q • (w1 * z1t) - q⁻¹ • (z1t * w1) + (kMinus * epsMinus) • (1 : A)
  let R3b := q • (z1 * w1) - q⁻¹ • (w1 * z1) + (kPlus * epsMinus) • (1 : A)
  have hR1 : R1 = 0 := sub_eq_zero.mpr hw01
  have hR2a : R2a = 0 := by
    dsimp [R2a]; rw [← qComm_def, hw0z1, neg_smul, neg_add_cancel]
  have hR2b : R2b = 0 := by
    dsimp [R2b]; rw [← qComm_def, hz1tw0, neg_smul, neg_add_cancel]
  have hR3a : R3a = 0 := by
    dsimp [R3a]; rw [← qComm_def, hw1z1t, neg_smul, neg_add_cancel]
  have hR3b : R3b = 0 := by
    dsimp [R3b]; rw [← qComm_def, hz1w1, neg_smul, neg_add_cancel]
  rcases hk with hkp | hkm
  · have hId : kPlus • (z1 * z1t - z1t * z1 - (q - q⁻¹) • (epsPlus • w1 - epsMinus • w0)) =
        R1 * z1 - z1 * R1 + q • (w0 * R3b) - q⁻¹ • (R3b * w0) +
          q⁻¹ • (w1 * R2a) - q • (R2a * w1) := by
      dsimp only [R1, R2a, R3b]
      simp only [sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
        smul_sub, smul_smul, one_mul, mul_one, mul_assoc]
      match_scalars <;> field_simp [hq] <;> ring
    rw [hR1, hR2a, hR3b] at hId
    simp only [zero_mul, mul_zero, smul_zero, add_zero, sub_zero] at hId
    exact sub_eq_zero.mp ((smul_eq_zero.mp hId).resolve_left hkp)
  · have hId : kMinus • (z1 * z1t - z1t * z1 - (q - q⁻¹) • (epsPlus • w1 - epsMinus • w0)) =
        R1 * z1t - z1t * R1 - q⁻¹ • (w0 * R3a) + q • (R3a * w0) -
          q • (w1 * R2b) + q⁻¹ • (R2b * w1) := by
      dsimp only [R1, R2b, R3a]
      simp only [sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
        smul_sub, smul_smul, one_mul, mul_one, mul_assoc]
      match_scalars <;> field_simp [hq] <;> ring
    rw [hR1, hR2b, hR3a] at hId
    simp only [zero_mul, mul_zero, smul_zero, add_zero, sub_zero] at hId
    exact sub_eq_zero.mp ((smul_eq_zero.mp hId).resolve_left hkm)

/-- Sharp conditional derivation of the $[\mathcal{W}_0, \mathcal{W}_1]$ commutator: in any
`𝕜`-algebra `A` with `q ≠ 0` and `q - q⁻¹ ≠ 0`, if the four $q$-commutator relations and the
$[\mathcal{Z}_1, \tilde{\mathcal{Z}}_1]$ commutator hold and `epsPlus ≠ 0 ∨ epsMinus ≠ 0`, then
$[\mathcal{W}_0, \mathcal{W}_1] = k_+ \tilde{\mathcal{Z}}_1 - k_- \mathcal{Z}_1$ holds. -/
theorem spectral_wg1_of_wg2_adwg {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q kPlus kMinus epsPlus epsMinus : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (heps : epsPlus ≠ 0 ∨ epsMinus ≠ 0) {w0 w1 z1 z1t : A}
    (hw0z1 : qComm q w0 z1 = -(kPlus * epsPlus) • 1)
    (hz1tw0 : qComm q z1t w0 = -(kMinus * epsPlus) • 1)
    (hw1z1t : qComm q w1 z1t = -(kMinus * epsMinus) • 1)
    (hz1w1 : qComm q z1 w1 = -(kPlus * epsMinus) • 1)
    (hz1z1t : z1 * z1t - z1t * z1 = (q - q⁻¹) • (epsPlus • w1 - epsMinus • w0)) :
    w0 * w1 - w1 * w0 = kPlus • z1t - kMinus • z1 := by
  let R2a := q • (w0 * z1) - q⁻¹ • (z1 * w0) + (kPlus * epsPlus) • (1 : A)
  let R2b := q • (z1t * w0) - q⁻¹ • (w0 * z1t) + (kMinus * epsPlus) • (1 : A)
  let R3a := q • (w1 * z1t) - q⁻¹ • (z1t * w1) + (kMinus * epsMinus) • (1 : A)
  let R3b := q • (z1 * w1) - q⁻¹ • (w1 * z1) + (kPlus * epsMinus) • (1 : A)
  let R4 := z1 * z1t - z1t * z1 - (q - q⁻¹) • (epsPlus • w1 - epsMinus • w0)
  have hR2a : R2a = 0 := by
    dsimp [R2a]; rw [← qComm_def, hw0z1, neg_smul, neg_add_cancel]
  have hR2b : R2b = 0 := by
    dsimp [R2b]; rw [← qComm_def, hz1tw0, neg_smul, neg_add_cancel]
  have hR3a : R3a = 0 := by
    dsimp [R3a]; rw [← qComm_def, hw1z1t, neg_smul, neg_add_cancel]
  have hR3b : R3b = 0 := by
    dsimp [R3b]; rw [← qComm_def, hz1w1, neg_smul, neg_add_cancel]
  have hR4 : R4 = 0 := sub_eq_zero.mpr hz1z1t
  rcases heps with hep | hem
  · have hId : ((q - q⁻¹) * epsPlus) • (w0 * w1 - w1 * w0 - (kPlus • z1t - kMinus • z1)) =
        R4 * w0 - w0 * R4 - q⁻¹ • (z1 * R2b) + q • (R2b * z1) -
          q • (z1t * R2a) + q⁻¹ • (R2a * z1t) := by
      dsimp only [R4, R2a, R2b]
      simp only [sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
        smul_sub, smul_smul, one_mul, mul_one, mul_assoc]
      match_scalars <;> field_simp [hq] <;> ring
    rw [hR4, hR2a, hR2b] at hId
    simp only [zero_mul, mul_zero, smul_zero, add_zero, sub_zero] at hId
    exact sub_eq_zero.mp ((smul_eq_zero.mp hId).resolve_left (mul_ne_zero hqd hep))
  · have hId : ((q - q⁻¹) * epsMinus) • (w0 * w1 - w1 * w0 - (kPlus • z1t - kMinus • z1)) =
        R4 * w1 - w1 * R4 + q • (z1 * R3a) - q⁻¹ • (R3a * z1) +
          q⁻¹ • (z1t * R3b) - q • (R3b * z1t) := by
      dsimp only [R4, R3a, R3b]
      simp only [sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
        smul_sub, smul_smul, one_mul, mul_one, mul_assoc]
      match_scalars <;> field_simp [hq] <;> ring
    rw [hR4, hR3a, hR3b] at hId
    simp only [zero_mul, mul_zero, smul_zero, add_zero, sub_zero] at hId
    exact sub_eq_zero.mp ((smul_eq_zero.mp hId).resolve_left (mul_ne_zero hqd hem))

end SpectralAlgAPI

/-! ### 2. Spectral $K$-operator $\tilde{\mathcal{K}}_g(u)$ and Freidel--Maillet equivalence -/

section Lemma41

variable {𝕜 : Type*} [Field 𝕜]

/-- General $2 \times 2$ spectral $K$-operator $\tilde{\mathcal{K}}_g(u)$ associated with a
quadruple `(w0, w1, z1, z1t)` in a `𝕜`-algebra `A`. -/
def kGenMat {A : Type*} [Ring A] [Algebra 𝕜 A] (q kPlus kMinus epsPlus epsMinus : 𝕜)
    (w0 w1 z1 z1t : A) (u : 𝕜) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (u * q) • w0 - (u⁻¹ * epsPlus) • 1
    | 0, 1 => z1 + (kPlus * q * u ^ 2 / (q - q⁻¹)) • 1
    | 1, 0 => z1t + (kMinus * q * u ^ 2 / (q - q⁻¹)) • 1
    | 1, 1 => (u * q) • w1 - (u⁻¹ * epsMinus) • 1

/-- Definitional unfolding of `kGenMat` as an explicit $2 \times 2$ matrix. -/
theorem kGenMat_def {A : Type*} [Ring A] [Algebra 𝕜 A] (q kPlus kMinus epsPlus epsMinus : 𝕜)
    (w0 w1 z1 z1t : A) (u : 𝕜) :
    kGenMat q kPlus kMinus epsPlus epsMinus w0 w1 z1 z1t u = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (u * q) • w0 - (u⁻¹ * epsPlus) • 1
      | 0, 1 => z1 + (kPlus * q * u ^ 2 / (q - q⁻¹)) • 1
      | 1, 0 => z1t + (kMinus * q * u ^ 2 / (q - q⁻¹)) • 1
      | 1, 1 => (u * q) • w1 - (u⁻¹ * epsMinus) • 1 := by rfl

/-- The `(0, 0)` entry of `kGenMat`. -/
@[simp] theorem kGenMat_00 {A : Type*} [Ring A] [Algebra 𝕜 A]
    (q kPlus kMinus epsPlus epsMinus : 𝕜) (w0 w1 z1 z1t : A) (u : 𝕜) :
    kGenMat q kPlus kMinus epsPlus epsMinus w0 w1 z1 z1t u 0 0 =
      (u * q) • w0 - (u⁻¹ * epsPlus) • 1 := by rfl

/-- The `(0, 1)` entry of `kGenMat`. -/
@[simp] theorem kGenMat_01 {A : Type*} [Ring A] [Algebra 𝕜 A]
    (q kPlus kMinus epsPlus epsMinus : 𝕜) (w0 w1 z1 z1t : A) (u : 𝕜) :
    kGenMat q kPlus kMinus epsPlus epsMinus w0 w1 z1 z1t u 0 1 =
      z1 + (kPlus * q * u ^ 2 / (q - q⁻¹)) • 1 := by rfl

/-- The `(1, 0)` entry of `kGenMat`. -/
@[simp] theorem kGenMat_10 {A : Type*} [Ring A] [Algebra 𝕜 A]
    (q kPlus kMinus epsPlus epsMinus : 𝕜) (w0 w1 z1 z1t : A) (u : 𝕜) :
    kGenMat q kPlus kMinus epsPlus epsMinus w0 w1 z1 z1t u 1 0 =
      z1t + (kMinus * q * u ^ 2 / (q - q⁻¹)) • 1 := by rfl

/-- The `(1, 1)` entry of `kGenMat`. -/
@[simp] theorem kGenMat_11 {A : Type*} [Ring A] [Algebra 𝕜 A]
    (q kPlus kMinus epsPlus epsMinus : 𝕜) (w0 w1 z1 z1t : A) (u : 𝕜) :
    kGenMat q kPlus kMinus epsPlus epsMinus w0 w1 z1 z1t u 1 1 =
      (u * q) • w1 - (u⁻¹ * epsMinus) • 1 := by rfl

/-- `AlgHom.mapMatrix` commutes with `kGenMat`. -/
theorem mapMatrix_kGenMat {A B : Type*} [Ring A] [Algebra 𝕜 A] [Ring B] [Algebra 𝕜 B]
    (φ : A →ₐ[𝕜] B) (q kPlus kMinus epsPlus epsMinus : 𝕜) (w0 w1 z1 z1t : A) (u : 𝕜) :
    φ.mapMatrix (kGenMat q kPlus kMinus epsPlus epsMinus w0 w1 z1 z1t u) =
      kGenMat q kPlus kMinus epsPlus epsMinus (φ w0) (φ w1) (φ z1) (φ z1t) u := by
  ext i j
  rcases fin2_cases_alg i with rfl | rfl <;> rcases fin2_cases_alg j with rfl | rfl <;> simp

/-- Universal spectral $K$-operator $\tilde{\mathcal{K}}_g(u)$ over
`SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus`. -/
def kSpectralGen (q kPlus kMinus epsPlus epsMinus u : 𝕜) :
    Matrix (Fin 2) (Fin 2) (SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus) :=
  kGenMat q kPlus kMinus epsPlus epsMinus
    (specW0 q kPlus kMinus epsPlus epsMinus) (specW1 q kPlus kMinus epsPlus epsMinus)
    (specZ1 q kPlus kMinus epsPlus epsMinus) (specZ1Tilde q kPlus kMinus epsPlus epsMinus) u

/-- Definitional unfolding of `kSpectralGen` in terms of `kGenMat` on the four generators. -/
theorem kSpectralGen_def (q kPlus kMinus epsPlus epsMinus u : 𝕜) :
    kSpectralGen q kPlus kMinus epsPlus epsMinus u =
      kGenMat q kPlus kMinus epsPlus epsMinus
        (specW0 q kPlus kMinus epsPlus epsMinus) (specW1 q kPlus kMinus epsPlus epsMinus)
        (specZ1 q kPlus kMinus epsPlus epsMinus) (specZ1Tilde q kPlus kMinus epsPlus epsMinus)
        u := by rfl

/-- The `(0, 0)` entry of `kSpectralGen`. -/
@[simp] theorem kSpectralGen_00 (q kPlus kMinus epsPlus epsMinus u : 𝕜) :
    kSpectralGen q kPlus kMinus epsPlus epsMinus u 0 0 =
      (u * q) • specW0 q kPlus kMinus epsPlus epsMinus - (u⁻¹ * epsPlus) • 1 := by rfl

/-- The `(0, 1)` entry of `kSpectralGen`. -/
@[simp] theorem kSpectralGen_01 (q kPlus kMinus epsPlus epsMinus u : 𝕜) :
    kSpectralGen q kPlus kMinus epsPlus epsMinus u 0 1 =
      specZ1 q kPlus kMinus epsPlus epsMinus + (kPlus * q * u ^ 2 / (q - q⁻¹)) • 1 := by rfl

/-- The `(1, 0)` entry of `kSpectralGen`. -/
@[simp] theorem kSpectralGen_10 (q kPlus kMinus epsPlus epsMinus u : 𝕜) :
    kSpectralGen q kPlus kMinus epsPlus epsMinus u 1 0 =
      specZ1Tilde q kPlus kMinus epsPlus epsMinus + (kMinus * q * u ^ 2 / (q - q⁻¹)) • 1 := by rfl

/-- The `(1, 1)` entry of `kSpectralGen`. -/
@[simp] theorem kSpectralGen_11 (q kPlus kMinus epsPlus epsMinus u : 𝕜) :
    kSpectralGen q kPlus kMinus epsPlus epsMinus u 1 1 =
      (u * q) • specW1 q kPlus kMinus epsPlus epsMinus - (u⁻¹ * epsMinus) • 1 := by rfl

/-- Mapping `kSpectralGen` along a `𝕜`-algebra homomorphism substitutes the images of the four
generators into `kGenMat`. -/
theorem mapMatrix_kSpectralGen {B : Type*} [Ring B] [Algebra 𝕜 B]
    {q kPlus kMinus epsPlus epsMinus : 𝕜}
    (φ : SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus →ₐ[𝕜] B) (u : 𝕜) :
    φ.mapMatrix (kSpectralGen q kPlus kMinus epsPlus epsMinus u) =
      kGenMat q kPlus kMinus epsPlus epsMinus
        (φ (specW0 q kPlus kMinus epsPlus epsMinus))
        (φ (specW1 q kPlus kMinus epsPlus epsMinus))
        (φ (specZ1 q kPlus kMinus epsPlus epsMinus))
        (φ (specZ1Tilde q kPlus kMinus epsPlus epsMinus)) u :=
  mapMatrix_kGenMat φ ..

/-- Matrix-entry evaluation of `leg1 K * rZero q * leg2 K'` and `leg2 K' * rZero q * leg1 K`. -/
theorem leg1_mul_rZero_mul_leg2_apply {A : Type*} [Ring A] [Algebra 𝕜 A] (q : 𝕜)
    (K K' : Matrix (Fin 2) (Fin 2) A) (a b c d : Fin 2) :
    ((leg1 K * (algebraMap 𝕜 A).mapMatrix (rZero q) * leg2 K') (a, b) (c, d) =
        (if c = b then (1 : 𝕜) else q⁻¹) • (K a c * K' b d)) ∧
      ((leg2 K' * (algebraMap 𝕜 A).mapMatrix (rZero q) * leg1 K) (a, b) (c, d) =
        (if a = d then (1 : 𝕜) else q⁻¹) • (K' b d * K a c)) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, leg1_apply, leg2_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, rZero_apply]
  rcases fin2_cases_alg a with rfl | rfl <;> rcases fin2_cases_alg b with rfl | rfl <;>
    rcases fin2_cases_alg c with rfl | rfl <;> rcases fin2_cases_alg d with rfl | rfl <;>
    simp only [Fin.isValue, Prod.mk.injEq, and_self, and_false, false_and, zero_ne_one,
      one_ne_zero, ↓reduceIte, map_zero, map_one, mul_zero, zero_mul, mul_one, add_zero, zero_add,
      one_smul, ← Algebra.commutes q⁻¹, ← Algebra.smul_def, smul_mul_assoc]

private lemma freidelMaillet_rZero_entry_eq {A : Type*} [Ring A] [Algebra 𝕜 A] (q w : 𝕜)
    (K K' : Matrix (Fin 2) (Fin 2) A) (i₁ i₂ j₁ j₂ : Fin 2) :
    (((algebraMap 𝕜 A).mapMatrix (rMatrixSpectral q w) * leg1 K *
          (algebraMap 𝕜 A).mapMatrix (rZero q) * leg2 K') (i₁, i₂) (j₁, j₂) =
        ∑ a : Fin 2, ∑ b : Fin 2,
          (rMatrixSpectral q w (i₁, i₂) (a, b) * if j₁ = b then 1 else q⁻¹) •
            (K a j₁ * K' b j₂)) ∧
      ((leg2 K' * (algebraMap 𝕜 A).mapMatrix (rZero q) * leg1 K *
          (algebraMap 𝕜 A).mapMatrix (rMatrixSpectral q w)) (i₁, i₂) (j₁, j₂) =
        ∑ a : Fin 2, ∑ b : Fin 2,
          (rMatrixSpectral q w (a, b) (j₁, j₂) * if i₁ = b then 1 else q⁻¹) •
            (K' i₂ b * K i₁ a)) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc _ (leg1 K), Matrix.mul_assoc _ (leg1 K * _), Matrix.mul_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply,
      (leg1_mul_rZero_mul_leg2_apply q K K' a b j₁ j₂).1, ← Algebra.smul_def, smul_smul]
  · rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [(leg1_mul_rZero_mul_leg2_apply q K K' i₁ i₂ a b).2, RingHom.mapMatrix_apply,
      Matrix.map_apply, ← Algebra.commutes, ← Algebra.smul_def, smul_smul]

/-- Rewriting rules solving `qComm q x y = -c • 1` for `x * y` and `y * x` when `q ≠ 0`. -/
theorem mul_of_qComm_eq_neg {A : Type*} [Ring A] [Algebra 𝕜 A] {q c : 𝕜} (hq : q ≠ 0)
    {x y : A} (h : qComm q x y = -c • 1) :
    x * y = q⁻¹ ^ 2 • (y * x) - (q⁻¹ * c) • 1 ∧
      y * x = q ^ 2 • (x * y) + (q * c) • 1 := by
  rw [qComm_def] at h
  have h1 : q • (x * y) = q⁻¹ • (y * x) - c • (1 : A) := by
    rw [eq_add_of_sub_eq' h, neg_smul, sub_eq_add_neg, add_comm]
  have h2 : q⁻¹ • (y * x) = q • (x * y) + c • (1 : A) := by
    have := congrArg (· + c • (1 : A)) h
    rw [neg_smul, neg_add_cancel] at this
    exact eq_add_of_sub_eq' (sub_eq_zero.mp (by rw [← this]; abel)).symm
  refine ⟨?_, ?_⟩
  · have hm := congrArg (q⁻¹ • ·) h1
    simpa only [smul_sub, smul_smul, inv_mul_cancel₀ hq, one_smul, ← sq] using hm
  · have hm := congrArg (q • ·) h2
    simpa only [smul_add, smul_smul, mul_inv_cancel₀ hq, one_smul, ← sq] using hm

/-- In any `𝕜`-algebra `A` with `q ≠ 0` and `q - q⁻¹ ≠ 0`, any tuple `(w0, w1, z1, z1t)` satisfying
the six defining relations of $\mathcal{A}$ makes `kGenMat` solve the spectral Freidel--Maillet
equation for all `u, v ≠ 0`. -/
theorem isFreidelMailletPair_kGenMat_of_relations {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q kPlus kMinus epsPlus epsMinus u v : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) {w0 w1 z1 z1t : A}
    (hw01 : w0 * w1 - w1 * w0 = kPlus • z1t - kMinus • z1)
    (hw0z1 : qComm q w0 z1 = -(kPlus * epsPlus) • 1)
    (hz1tw0 : qComm q z1t w0 = -(kMinus * epsPlus) • 1)
    (hw1z1t : qComm q w1 z1t = -(kMinus * epsMinus) • 1)
    (hz1w1 : qComm q z1 w1 = -(kPlus * epsMinus) • 1)
    (hz1z1t : z1 * z1t - z1t * z1 = (q - q⁻¹) • (epsPlus • w1 - epsMinus • w0)) :
    IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrixSpectral q (u / v)))
      ((algebraMap 𝕜 A).mapMatrix (rZero q))
      (kGenMat q kPlus kMinus epsPlus epsMinus w0 w1 z1 z1t u)
      (kGenMat q kPlus kMinus epsPlus epsMinus w0 w1 z1 z1t v) := by
  have hq2' : q ^ 2 - 1 ≠ 0 := fun h ↦ hqd (by
    apply mul_left_cancel₀ hq
    rw [mul_sub, mul_inv_cancel₀ hq, mul_zero, ← sq, h])
  have hq2 : -1 + q ^ 2 ≠ 0 := by rwa [neg_add_eq_sub]
  have hw01' : w0 * w1 = w1 * w0 + (kPlus • z1t - kMinus • z1) := by
    rw [eq_add_of_sub_eq' hw01, add_comm]
  have hw0z1' := (mul_of_qComm_eq_neg hq hw0z1).1
  have hz1tw0' := (mul_of_qComm_eq_neg hq hz1tw0).1
  have hw1z1t' := (mul_of_qComm_eq_neg hq hw1z1t).1
  have hz1w1' := (mul_of_qComm_eq_neg hq hz1w1).1
  have hz1z1t' : z1 * z1t = z1t * z1 + (q - q⁻¹) • (epsPlus • w1 - epsMinus • w0) := by
    rw [eq_add_of_sub_eq' hz1z1t, add_comm]
  rw [isFreidelMailletPair_iff]; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [(freidelMaillet_rZero_entry_eq q (u / v) _ _ i₁ i₂ j₁ j₂).1,
    (freidelMaillet_rZero_entry_eq q (u / v) _ _ i₁ i₂ j₁ j₂).2]
  rcases fin2_cases_alg i₁ with rfl | rfl <;> rcases fin2_cases_alg i₂ with rfl | rfl <;>
    rcases fin2_cases_alg j₁ with rfl | rfl <;> rcases fin2_cases_alg j₂ with rfl | rfl <;>
    simp only [Fin.sum_univ_two, Fin.isValue, rMatrixSpectral_apply, kGenMat_00, kGenMat_01,
      kGenMat_10, kGenMat_11, Prod.mk.injEq, Prod.swap_prod_mk, and_self, and_false, false_and,
      zero_ne_one, one_ne_zero, ↓reduceIte, zero_mul, zero_smul, add_zero, zero_add] <;>
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one, hw01', hw0z1', hz1tw0', hw1z1t', hz1w1', hz1z1t', smul_add, smul_sub,
      smul_smul] <;>
    match_scalars <;> field_simp [hq, hqd, hq2, hq2', hu, hv] <;> ring

/-- The universal spectral $K$-operator `kSpectralGen` over `SpectralAlg` satisfies the spectral
Freidel--Maillet equation for all `u, v ≠ 0` whenever `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem isFreidelMailletPair_kSpectralGen {q kPlus kMinus epsPlus epsMinus u v : 𝕜}
    (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    IsFreidelMailletPair
      ((algebraMap 𝕜 (SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus)).mapMatrix
        (rMatrixSpectral q (u / v)))
      ((algebraMap 𝕜 (SpectralAlg 𝕜 q kPlus kMinus epsPlus epsMinus)).mapMatrix (rZero q))
      (kSpectralGen q kPlus kMinus epsPlus epsMinus u)
      (kSpectralGen q kPlus kMinus epsPlus epsMinus v) :=
  isFreidelMailletPair_kGenMat_of_relations hq hqd hu hv
    (specW0_mul_specW1_sub ..) (spec_qComm_w0_z1 ..) (spec_qComm_z1Tilde_w0 ..)
    (spec_qComm_w1_z1Tilde ..) (spec_qComm_z1_w1 ..) (specZ1_mul_specZ1Tilde_sub ..)

/-- Converse relation extraction: if `kGenMat` satisfies the spectral Freidel--Maillet equation at
`(u, 1)` for a single nonzero scalar `u` with `u ^ 2 ≠ 1` (`hq : q ≠ 0`, `hqd : q - q⁻¹ ≠ 0`), then
`(w0, w1, z1, z1t)` satisfy all six defining relations of $\mathcal{A}$. -/
theorem relations_of_isFreidelMailletPair_kGenMat_at {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q kPlus kMinus epsPlus epsMinus u : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    (hu : u ≠ 0) (husq : u ^ 2 ≠ 1) {w0 w1 z1 z1t : A}
    (h : IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrixSpectral q u))
      ((algebraMap 𝕜 A).mapMatrix (rZero q))
      (kGenMat q kPlus kMinus epsPlus epsMinus w0 w1 z1 z1t u)
      (kGenMat q kPlus kMinus epsPlus epsMinus w0 w1 z1 z1t 1)) :
    (w0 * w1 - w1 * w0 = kPlus • z1t - kMinus • z1) ∧
      qComm q w0 z1 = -(kPlus * epsPlus) • 1 ∧
      qComm q z1t w0 = -(kMinus * epsPlus) • 1 ∧
      qComm q w1 z1t = -(kMinus * epsMinus) • 1 ∧
      qComm q z1 w1 = -(kPlus * epsMinus) • 1 ∧
      (z1 * z1t - z1t * z1 = (q - q⁻¹) • (epsPlus • w1 - epsMinus • w0)) := by
  have hq2' : q ^ 2 - 1 ≠ 0 := fun hs ↦ hqd (by
    apply mul_left_cancel₀ hq
    rw [mul_sub, mul_inv_cancel₀ hq, mul_zero, ← sq, hs])
  have hq2 : -1 + q ^ 2 ≠ 0 := by rwa [neg_add_eq_sub]
  have hqu : q * (u ^ 2 - 1) ≠ 0 := mul_ne_zero hq (sub_ne_zero.mpr husq)
  have hudiff : u - u⁻¹ ≠ 0 := fun hd ↦ husq (by
    calc u ^ 2 = u * u := sq u
      _ = u * u⁻¹ := by nth_rw 2 [sub_eq_zero.mp hd]
      _ = 1 := mul_inv_cancel₀ hu)
  have hentry : ∀ i₁ i₂ j₁ j₂ : Fin 2,
      (∑ a : Fin 2, ∑ b : Fin 2,
          (rMatrixSpectral q u (i₁, i₂) (a, b) * if j₁ = b then 1 else q⁻¹) •
            (kGenMat q kPlus kMinus epsPlus epsMinus w0 w1 z1 z1t u a j₁ *
              kGenMat q kPlus kMinus epsPlus epsMinus w0 w1 z1 z1t 1 b j₂)) -
        (∑ a : Fin 2, ∑ b : Fin 2,
          (rMatrixSpectral q u (a, b) (j₁, j₂) * if i₁ = b then 1 else q⁻¹) •
            (kGenMat q kPlus kMinus epsPlus epsMinus w0 w1 z1 z1t 1 i₂ b *
              kGenMat q kPlus kMinus epsPlus epsMinus w0 w1 z1 z1t u i₁ a)) = 0 := by
    intro i₁ i₂ j₁ j₂
    have heq := congrFun (congrFun (isFreidelMailletPair_iff _ _ _ _ |>.mp h) (i₁, i₂)) (j₁, j₂)
    rw [(freidelMaillet_rZero_entry_eq q u _ _ i₁ i₂ j₁ j₂).1,
      (freidelMaillet_rZero_entry_eq q u _ _ i₁ i₂ j₁ j₂).2] at heq
    exact sub_eq_zero.mpr heq
  have h1 : (q * (u ^ 2 - 1)) • (w0 * w1 - w1 * w0 - (kPlus • z1t - kMinus • z1)) = 0 := by
    rw [← hentry 0 1 0 1]
    simp only [Fin.sum_univ_two, Fin.isValue, rMatrixSpectral_apply, kGenMat_00, kGenMat_01,
      kGenMat_10, kGenMat_11, Prod.mk.injEq, Prod.swap_prod_mk, and_self, and_false, false_and,
      zero_ne_one, one_ne_zero, ↓reduceIte, zero_mul, zero_smul, add_zero, add_mul,
      mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_sub, smul_smul]
    match_scalars <;> field_simp [hq, hqd, hq2, hq2', hu] <;> ring
  have h2 : (q * (u ^ 2 - 1)) • (qComm q w0 z1 + (kPlus * epsPlus) • (1 : A)) = 0 := by
    rw [← hentry 0 0 0 1, qComm_def]
    simp only [Fin.sum_univ_two, Fin.isValue, rMatrixSpectral_apply, kGenMat_00, kGenMat_01,
      kGenMat_10, kGenMat_11, Prod.mk.injEq, Prod.swap_prod_mk, and_self, and_false, false_and,
      zero_ne_one, one_ne_zero, ↓reduceIte, zero_mul, zero_smul, add_zero, zero_add, add_mul,
      mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_sub, smul_smul]
    match_scalars <;> field_simp [hq, hqd, hq2, hq2', hu] <;> ring
  have h3 : -(q * (u ^ 2 - 1)) • (qComm q z1t w0 + (kMinus * epsPlus) • (1 : A)) = 0 := by
    rw [← hentry 0 1 0 0, qComm_def]
    simp only [Fin.sum_univ_two, Fin.isValue, rMatrixSpectral_apply, kGenMat_00, kGenMat_01,
      kGenMat_10, kGenMat_11, Prod.mk.injEq, Prod.swap_prod_mk, and_self, and_false, false_and,
      zero_ne_one, one_ne_zero, ↓reduceIte, zero_mul, zero_smul, add_zero, zero_add, add_mul,
      mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_sub, smul_smul]
    match_scalars <;> field_simp [hq, hqd, hq2, hq2', hu] <;> ring
  have h4 : (q * (u ^ 2 - 1)) • (qComm q w1 z1t + (kMinus * epsMinus) • (1 : A)) = 0 := by
    rw [← hentry 1 1 1 0, qComm_def]
    simp only [Fin.sum_univ_two, Fin.isValue, rMatrixSpectral_apply, kGenMat_00, kGenMat_01,
      kGenMat_10, kGenMat_11, Prod.mk.injEq, Prod.swap_prod_mk, and_self, and_false, false_and,
      zero_ne_one, one_ne_zero, ↓reduceIte, zero_mul, zero_smul, add_zero, zero_add, add_mul,
      mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_sub, smul_smul]
    match_scalars <;> field_simp [hq, hqd, hq2, hq2', hu] <;> ring
  have h5 : -(q * (u ^ 2 - 1)) • (qComm q z1 w1 + (kPlus * epsMinus) • (1 : A)) = 0 := by
    rw [← hentry 1 0 1 1, qComm_def]
    simp only [Fin.sum_univ_two, Fin.isValue, rMatrixSpectral_apply, kGenMat_00, kGenMat_01,
      kGenMat_10, kGenMat_11, Prod.mk.injEq, Prod.swap_prod_mk, and_self, and_false, false_and,
      zero_ne_one, one_ne_zero, ↓reduceIte, zero_mul, zero_smul, add_zero, zero_add, add_mul,
      mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_sub, smul_smul]
    match_scalars <;> field_simp [hq, hqd, hq2, hq2', hu] <;> ring
  have h6 : (u - u⁻¹) • (z1 * z1t - z1t * z1 -
      (q - q⁻¹) • (epsPlus • w1 - epsMinus • w0)) = 0 := by
    rw [← hentry 0 1 1 0]
    simp only [Fin.sum_univ_two, Fin.isValue, rMatrixSpectral_apply, kGenMat_00, kGenMat_01,
      kGenMat_10, kGenMat_11, Prod.mk.injEq, Prod.swap_prod_mk, and_self, and_false, false_and,
      zero_ne_one, one_ne_zero, ↓reduceIte, zero_mul, zero_smul, add_zero, add_mul,
      mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_sub, smul_smul]
    match_scalars <;> field_simp [hq, hqd, hq2, hq2', hu] <;> ring
  have eq_neg_of_smul {c : 𝕜} {x : A} {d : 𝕜} (hc : c ≠ 0) (hx : c • (x + d • 1) = 0) :
      x = -d • 1 := by
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp hx).resolve_left hc)
  exact ⟨sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left hqu),
    eq_neg_of_smul hqu h2,
    eq_neg_of_smul (neg_ne_zero.mpr hqu) h3,
    eq_neg_of_smul hqu h4,
    eq_neg_of_smul (neg_ne_zero.mpr hqu) h5,
    sub_eq_zero.mp ((smul_eq_zero.mp h6).resolve_left hudiff)⟩

/-- Complete spectral Freidel--Maillet presentation equivalence: over an infinite field `𝕜` with
`q ≠ 0` and `q - q⁻¹ ≠ 0`, `kGenMat` satisfies the spectral Freidel--Maillet equation for all
`u, v ≠ 0` if and only if `(w0, w1, z1, z1t)` satisfy the six defining relations of
$\mathcal{A}$. -/
theorem isFreidelMailletPair_kGenMat_iff [Infinite 𝕜] {A : Type*} [Ring A] [Algebra 𝕜 A]
    {q kPlus kMinus epsPlus epsMinus : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    {w0 w1 z1 z1t : A} :
    (∀ u v : 𝕜, u ≠ 0 → v ≠ 0 →
        IsFreidelMailletPair ((algebraMap 𝕜 A).mapMatrix (rMatrixSpectral q (u / v)))
          ((algebraMap 𝕜 A).mapMatrix (rZero q))
          (kGenMat q kPlus kMinus epsPlus epsMinus w0 w1 z1 z1t u)
          (kGenMat q kPlus kMinus epsPlus epsMinus w0 w1 z1 z1t v)) ↔
      ((w0 * w1 - w1 * w0 = kPlus • z1t - kMinus • z1) ∧
        qComm q w0 z1 = -(kPlus * epsPlus) • 1 ∧
        qComm q z1t w0 = -(kMinus * epsPlus) • 1 ∧
        qComm q w1 z1t = -(kMinus * epsMinus) • 1 ∧
        qComm q z1 w1 = -(kPlus * epsMinus) • 1 ∧
        (z1 * z1t - z1t * z1 = (q - q⁻¹) • (epsPlus • w1 - epsMinus • w0))) := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3, h4, h5, h6⟩ u v hu hv ↦
    isFreidelMailletPair_kGenMat_of_relations hq hqd hu hv h1 h2 h3 h4 h5 h6⟩
  obtain ⟨u, hu, husq⟩ := exists_ne_zero_and_sq_ne_one (𝕜 := 𝕜)
  have hu1 := h u 1 hu one_ne_zero
  rw [div_one] at hu1
  exact relations_of_isFreidelMailletPair_kGenMat_at hq hqd hu husq hu1

end Lemma41

end Papers.arxiv_2106_11715
