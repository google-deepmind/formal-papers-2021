/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Links, "The Yang-Baxter paradox",
   arXiv:2105.02437 (v2), https://arxiv.org/abs/2105.02437, DOI:
   https://doi.org/10.1088/1751-8121/abfe48. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Jacobian.AlgebraicIndependence
public import Papers.arxiv_2105_02437.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Section 2 (Remark 1 & Subsection 2.1): Vacuum Projector and Bose–Hubbard Model

This module complements `Papers.arxiv_2105_02437.Defs` with the two concrete analytical
constructions from Section 2 of Jon Links, *The Yang-Baxter paradox* (`arXiv:2105.02437v2`):

* **Remark 1 (`main.tex` L115–122)**: `vacuumState`, `vacuumProjector`
  ($P_0 = |0\rangle\langle 0|$), its idempotence and symmetry, and
  `vacuumProjector_not_mem_range_fockRep` proving that $P_0$ does not lie in the range of
  `WeylAlgebra.fockRep σ` whenever `Nonempty σ`.
* **Subsection 2.1 (``)**: the one-dimensional periodic Bose–Hubbard Hamiltonian
  `boseHubbardHam`, proofs that it is a self-adjoint bosonic Hamiltonian with full degrees of
  freedom conserving total particle number, and complete integrability and Yang–Baxter
  integrability of the dimer ($L = 2$) with conserved pair $\{H_{BH}, N\}$.
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2105_02437

/-! ### Remark 1: Vacuum state and non-polynomiality of the vacuum projector -/

section VacuumProjector

variable {σ : Type*}

/-- The normalized Fock vacuum state $|0\rangle \in \mathrm{BargmannFockSpace}\,\sigma$, represented
by the constant polynomial $1$. -/
noncomputable def vacuumState (σ : Type*) : WeylAlgebra.BargmannFockSpace σ :=
  WeylAlgebra.ofMvPoly 1

/-- Definitional equality for `vacuumState`. -/
theorem vacuumState_def (σ : Type*) :
    vacuumState σ = WeylAlgebra.ofMvPoly 1 := by rfl

/-- Every annihilation operator $b_l$ annihilates the vacuum state $|0\rangle$. -/
@[simp] theorem fockRep_bosonAnnihilate_vacuumState (l : σ) :
    WeylAlgebra.fockRep σ (bosonAnnihilate l) (vacuumState σ) = 0 := by
  apply WeylAlgebra.BargmannFockSpace.toMvPoly_injective
  simp [bosonAnnihilate_def, vacuumState_def]

/-- **Remark 1 (`main.tex` L115–122)**: The orthogonal projection operator
$P_0 = |0\rangle\langle 0|$ onto the vacuum state in `BargmannFockSpace σ`, extracting the constant
term `((toMvPoly P).coeff 0) • |0⟩`. -/
noncomputable def vacuumProjector (σ : Type*) :
    WeylAlgebra.BargmannFockSpace σ →ₗ[ℂ] WeylAlgebra.BargmannFockSpace σ where
  toFun P := ((WeylAlgebra.toMvPoly P).coeff 0) • vacuumState σ
  map_add' P Q := by
    simp only [WeylAlgebra.BargmannFockSpace.toMvPoly_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, add_smul]
  map_smul' c P := by
    simp only [WeylAlgebra.BargmannFockSpace.toMvPoly_smul, MvPolynomial.coeff_smul,
      smul_eq_mul, mul_smul, RingHom.id_apply]

/-- `vacuumProjector` fixes the vacuum state $|0\rangle$. -/
@[simp] theorem vacuumProjector_vacuumState :
    vacuumProjector σ (vacuumState σ) = vacuumState σ := by
  classical
  dsimp only [vacuumProjector, LinearMap.coe_mk, AddHom.coe_mk]
  rw [vacuumState_def, WeylAlgebra.BargmannFockSpace.toMvPoly_ofMvPoly, MvPolynomial.coeff_one]
  simp

/-- `vacuumProjector` is idempotent: $P_0^2 = P_0$. -/
theorem vacuumProjector_idem (P : WeylAlgebra.BargmannFockSpace σ) :
    vacuumProjector σ (vacuumProjector σ P) = vacuumProjector σ P := by
  have h1 : vacuumProjector σ P = ((WeylAlgebra.toMvPoly P).coeff 0) • vacuumState σ := rfl
  rw [h1, map_smul, vacuumProjector_vacuumState]

/-- `vacuumProjector` is symmetric (`|0⟩⟨0|` is orthogonal projection onto `ℂ · |0⟩`). -/
theorem isSymmetric_vacuumProjector [Fintype σ] :
    (vacuumProjector σ).IsSymmetric := by
  classical
  intro P Q
  have hinner : ∀ R : WeylAlgebra.BargmannFockSpace σ,
      ⟪vacuumState σ, R⟫_ℂ = (WeylAlgebra.toMvPoly R).coeff 0 := by
    intro R
    have hsupp : (WeylAlgebra.toMvPoly (vacuumState σ)).support = {0} := by
      rw [vacuumState_def, WeylAlgebra.BargmannFockSpace.toMvPoly_ofMvPoly,
        ← MvPolynomial.C_1, MvPolynomial.support_C]
      simp
    rw [WeylAlgebra.BargmannFockSpace.inner_def, hsupp, Finset.sum_singleton,
      vacuumState_def, WeylAlgebra.BargmannFockSpace.toMvPoly_ofMvPoly]
    simp
  have hP : vacuumProjector σ P = ((WeylAlgebra.toMvPoly P).coeff 0) • vacuumState σ := rfl
  have hQ : vacuumProjector σ Q = ((WeylAlgebra.toMvPoly Q).coeff 0) • vacuumState σ := rfl
  rw [hP, hQ, inner_smul_left, inner_smul_right, hinner Q, ← inner_conj_symm P (vacuumState σ),
    hinner P, starRingEnd_apply]
  exact mul_comm _ _

/-- `vacuumProjector` annihilates every positive-power monomial $z_i^m$ ($m \ge 1$). -/
theorem vacuumProjector_ofMvPoly_X_pow (i : σ) {m : ℕ} (hm : 1 ≤ m) :
    vacuumProjector σ (WeylAlgebra.ofMvPoly (MvPolynomial.X i ^ m)) = 0 := by
  classical
  have hmon : (MvPolynomial.X i ^ m : MvPolynomial σ ℂ) =
      MvPolynomial.monomial (Finsupp.single i m) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  have hne : Finsupp.single i m ≠ 0 := fun h ↦ by
    have hi := congrArg (· i) h
    simp only [Finsupp.single_eq_same, Finsupp.zero_apply] at hi
    omega
  dsimp only [vacuumProjector, LinearMap.coe_mk, AddHom.coe_mk]
  rw [WeylAlgebra.BargmannFockSpace.toMvPoly_ofMvPoly, hmon, MvPolynomial.coeff_monomial]
  simp [hne]

private noncomputable def fallingPoly : ℕ → Polynomial ℂ
  | 0 => 1
  | k + 1 => fallingPoly k * (Polynomial.X - Polynomial.C (k : ℂ))

private lemma eval_fallingPoly_nat (k m : ℕ) :
    (fallingPoly k).eval (m : ℂ) = (Nat.descFactorial m k : ℂ) := by
  induction k with
  | zero => simp [fallingPoly]
  | succ k ih =>
    simp only [fallingPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, ih, Nat.descFactorial_succ, Nat.cast_mul]
    rcases lt_or_ge m k with hlt | hge
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
    · rw [Nat.cast_sub hge, mul_comm]

/-- **Remark 1 (`main.tex` L115–122)**: Whenever `Nonempty σ`, the vacuum projection operator
$P_0 = |0\rangle\langle 0|$ does not lie in the range of `WeylAlgebra.fockRep σ` (i.e., $P_0$ cannot
be written as a finite polynomial in the canonical boson creation and annihilation operators). -/
theorem vacuumProjector_not_mem_range_fockRep [Nonempty σ] :
    vacuumProjector σ ∉ Set.range (WeylAlgebra.fockRep σ) := by
  classical
  rintro ⟨w, hw⟩
  obtain ⟨i⟩ := ‹Nonempty σ›
  let r := (WeylAlgebra.universalPbwBasis ℂ σ).repr w
  let d : ℕ := r.support.sup (fun p ↦ p.2 i)
  have hp_pow : ∀ n : ℕ, MvPolynomial.pderiv i (MvPolynomial.X (R := ℂ) i ^ n) =
      (n : ℂ) • MvPolynomial.X i ^ (n - 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ihn =>
      rw [pow_succ, MvPolynomial.pderiv_mul, ihn, MvPolynomial.pderiv_X_self, mul_one,
        Nat.add_sub_cancel]
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel, smul_mul_assoc, ← pow_succ]
        push_cast
        module
  have hpderiv_act : ∀ (m : ℕ) (p : (σ →₀ ℕ) × (σ →₀ ℕ)),
      WeylAlgebra.toPolynomialEndAlgHom ℂ σ (WeylAlgebra.DMonomial ℂ p.2)
        (MvPolynomial.X i ^ m) =
        (Nat.descFactorial m (p.2 i) : ℂ) •
          if ∀ j, j ≠ i → p.2 j = 0 then MvPolynomial.X i ^ (m - p.2 i) else 0 := by
    intro m p
    by_cases hother : ∀ j, j ≠ i → p.2 j = 0
    · have hp2 : p.2 = Finsupp.single i (p.2 i) := by
        ext j; rcases eq_or_ne j i with rfl | hji
        · simp
        · simp [hji, hother j hji]
      have hif : (if ∀ j, j ≠ i → p.2 j = 0 then MvPolynomial.X (R := ℂ) i ^ (m - p.2 i) else 0) =
          MvPolynomial.X (R := ℂ) i ^ (m - p.2 i) := by split_ifs; tauto
      rw [hif, hp2, WeylAlgebra.DMonomial_single ℂ i (p.2 i),
        map_pow (WeylAlgebra.toPolynomialEndAlgHom ℂ σ)
          (WeylAlgebra.D ℂ i : WeylAlgebra ℂ σ) (p.2 i),
        WeylAlgebra.toPolynomialEndAlgHom_D]
      have hiter : ∀ k : ℕ, ((MvPolynomial.weylPderiv ℂ i ^ k) (MvPolynomial.X i ^ m)) =
          (Nat.descFactorial m k : ℂ) • MvPolynomial.X i ^ (m - k) := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.map_smul,
            MvPolynomial.weylPderiv_apply]
          rcases lt_or_ge m (k + 1) with hlt | hge
          · have hsub0 : m - k = 0 := by omega
            rw [hsub0, pow_zero, MvPolynomial.pderiv_one, smul_zero,
              Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_smul]
          · have hexp : m - k = (m - (k + 1)) + 1 := by omega
            rw [hexp, pow_succ, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, mul_one,
              hp_pow (m - (k + 1))]
            rcases eq_or_ne (m - (k + 1)) 0 with h0 | hne0
            · rw [h0]; simp [Nat.descFactorial_succ, show m - k = 1 by omega]
            · have h1 : m - (k + 1) - 1 + 1 = m - (k + 1) := by omega
              have hcast : ((m - (k + 1) : ℕ) : ℂ) + 1 = ((m - k : ℕ) : ℂ) := by
                exact_mod_cast (show (m - (k + 1)) + 1 = m - k by omega)
              rw [smul_mul_assoc, ← pow_succ, h1, Nat.descFactorial_succ, Nat.cast_mul, ← hcast]
              module
      simpa only [Finsupp.single_eq_same] using hiter (p.2 i)
    · have hif : (if ∀ j, j ≠ i → p.2 j = 0 then MvPolynomial.X (R := ℂ) i ^ (m - p.2 i) else 0) =
        0 := by
        split_ifs; tauto
      rw [hif, smul_zero]
      push Not at hother
      obtain ⟨j, hji, hj_ne⟩ := hother
      have hsplit : p.2 = (p.2 - Finsupp.single j 1) + Finsupp.single j 1 :=
        (Finsupp.sub_add_single_one_cancel hj_ne).symm
      rw [hsplit, WeylAlgebra.DMonomial_add, WeylAlgebra.DMonomial_single_one, map_mul,
        mul_apply_eq_comp, WeylAlgebra.toPolynomialEndAlgHom_D, MvPolynomial.weylPderiv_apply]
      have hpj : MvPolynomial.pderiv j (MvPolynomial.X (R := ℂ) i ^ m) = 0 := by
        have hd : MvPolynomial.pderiv j (MvPolynomial.X (R := ℂ) i) = 0 :=
          MvPolynomial.pderiv_X_of_ne hji.symm
        clear hif
        induction m with
        | zero => simp
        | succ n ihn =>
          rw [pow_succ, MvPolynomial.pderiv_mul, ihn, hd, zero_mul, mul_zero, add_zero]
      rw [hpj, map_zero]
  let Q : Polynomial ℂ :=
    ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (r (Finsupp.single i k, Finsupp.single i k)) * fallingPoly k
  have hdiag_coeff : ∀ m : ℕ,
      (WeylAlgebra.toMvPoly
        (WeylAlgebra.fockRep σ w (WeylAlgebra.ofMvPoly (MvPolynomial.X i ^ m)))).coeff
        (Finsupp.single i m) = Q.eval (m : ℂ) := by
    intro m
    have hw_sum : w = ∑ p ∈ r.support, r p • WeylAlgebra.universalPbwBasis ℂ σ p := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
        ((WeylAlgebra.universalPbwBasis ℂ σ).linearCombination_repr w).symm
    rw [WeylAlgebra.toMvPoly_fockRep, WeylAlgebra.BargmannFockSpace.toMvPoly_ofMvPoly, hw_sum,
      map_sum, LinearMap.sum_apply, ← MvPolynomial.lcoeff_apply, map_sum]
    have hterm : ∀ p ∈ r.support,
        (MvPolynomial.lcoeff ℂ (Finsupp.single i m))
          ((WeylAlgebra.toPolynomialEndAlgHom ℂ σ)
            (r p • WeylAlgebra.universalPbwBasis ℂ σ p) (MvPolynomial.X i ^ m)) =
        if p = (Finsupp.single i (p.2 i), Finsupp.single i (p.2 i)) then
          r p * (Nat.descFactorial m (p.2 i) : ℂ)
        else 0 := by
      intro p _
      change ((WeylAlgebra.toPolynomialEndAlgHom ℂ σ)
        (r p • WeylAlgebra.universalPbwBasis ℂ σ p) (MvPolynomial.X i ^ m)).coeff
        (Finsupp.single i m) = _
      rw [map_smul, LinearMap.smul_apply, MvPolynomial.coeff_smul, smul_eq_mul,
        WeylAlgebra.universalPbwBasis_apply, map_mul, mul_apply_eq_comp, hpderiv_act m p,
        LinearMap.map_smul, MvPolynomial.coeff_smul, smul_eq_mul]
      by_cases hlt : m < p.2 i
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul, mul_zero, ite_self]
      · have hp_le : p.2 i ≤ m := Nat.le_of_not_lt hlt
        by_cases hother : ∀ j, j ≠ i → p.2 j = 0
        · have hif : (if ∀ j, j ≠ i → p.2 j = 0 then
              MvPolynomial.X (R := ℂ) i ^ (m - p.2 i) else 0) =
              MvPolynomial.X (R := ℂ) i ^ (m - p.2 i) := by split_ifs; tauto
          rw [hif, WeylAlgebra.toPolynomialEndAlgHom_XMonomial,
            LinearMap.mulLeft_apply, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
          have hp2_eq : p.2 = Finsupp.single i (p.2 i) := by
            ext j; rcases eq_or_ne j i with rfl | hji
            · simp
            · simp [hji, hother j hji]
          have heq_iff : p.1 + Finsupp.single i (m - p.2 i) = Finsupp.single i m ↔
              p = (Finsupp.single i (p.2 i), Finsupp.single i (p.2 i)) := by
            refine ⟨fun h ↦ Prod.ext ?_ hp2_eq, fun h ↦ ?_⟩
            · ext j
              have hj := congrArg (· j) h
              rcases eq_or_ne j i with rfl | hji
              · simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hj ⊢
                omega
              · simpa only [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, add_zero] using hj
            · rw [congrArg Prod.fst h, ← Finsupp.single_add, Nat.add_sub_of_le hp_le]
          split_ifs with h1 h2 h2
          · simp only [mul_one]
          · exact (h2 (heq_iff.mp h1)).elim
          · exact (h1 (heq_iff.mpr h2)).elim
          · simp only [mul_zero]
        · have hp_ne : p ≠ (Finsupp.single i (p.2 i), Finsupp.single i (p.2 i)) := by
            intro heq
            push Not at hother
            obtain ⟨j, hji, hj_ne⟩ := hother
            exact hj_ne (by simpa [Finsupp.single_eq_of_ne hji] using congrArg (fun q ↦ q.2 j) heq)
          have hif : (if ∀ j, j ≠ i → p.2 j = 0 then
              MvPolynomial.X (R := ℂ) i ^ (m - p.2 i) else 0) = 0 := by
            split_ifs; tauto
          rw [hif, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
            mul_zero, mul_zero]
          simp only [hp_ne, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm]
    dsimp only [Q]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      eval_fallingPoly_nat]
    let f : ℕ → (σ →₀ ℕ) × (σ →₀ ℕ) := fun k ↦ (Finsupp.single i k, Finsupp.single i k)
    let S := (Finset.range (d + 1)).image f
    have hsub : r.support.filter (fun p ↦ p = f (p.2 i)) ⊆ S := by
      intro p hp
      obtain ⟨hpr, hpeq⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_image.mpr ⟨p.2 i, Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := fun q ↦ q.2 i) hpr)), hpeq.symm⟩
    rw [← Finset.sum_filter, Finset.sum_subset hsub]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [f]
        rw [Finsupp.single_eq_same]
      · intro a _ b _ hab
        exact Finsupp.single_injective i (congrArg Prod.fst hab)
    · intro p hpS hnot
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hpS
      have hnot_supp : f k ∉ r.support := fun hmem ↦
        hnot (Finset.mem_filter.mpr ⟨hmem, by simp [f]⟩)
      rw [Finsupp.notMem_support_iff.mp hnot_supp, zero_mul]
  have hQ0 : Q.eval (0 : ℂ) = 1 := by
    have h0 := hdiag_coeff 0
    have hX0 : (MvPolynomial.X i ^ 0 : MvPolynomial σ ℂ) = 1 := pow_zero _
    rw [hX0, ← vacuumState_def, hw, vacuumProjector_vacuumState, vacuumState_def,
      WeylAlgebra.BargmannFockSpace.toMvPoly_ofMvPoly, Finsupp.single_zero, MvPolynomial.coeff_one]
      at h0
    simpa using h0.symm
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ0
  have hQ_roots : ∀ m : ℕ, 1 ≤ m → Q.IsRoot (m : ℂ) := by
    intro m hm
    rw [Polynomial.IsRoot, ← hdiag_coeff m, hw, vacuumProjector_ofMvPoly_X_pow i hm,
      WeylAlgebra.BargmannFockSpace.toMvPoly_zero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply]
  let n : ℕ := Q.roots.card + 1
  let rootsImg : Finset ℂ := (Finset.Icc 1 n).image (fun m : ℕ ↦ (m : ℂ))
  have hcard : rootsImg.card = n := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]
    omega
  have hsub_roots : rootsImg ⊆ Q.roots.toFinset := by
    intro z hz
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
    exact hQ_roots m (Finset.mem_Icc.mp hm).1
  have hle : rootsImg.card ≤ Q.roots.card :=
    le_trans (Finset.card_le_card hsub_roots) (Multiset.toFinset_card_le Q.roots)
  omega


end VacuumProjector

/-! ### Subsection 2.1: The one-dimensional periodic Bose–Hubbard model -/

section BoseHubbard

/-- **Equation (``)**: The one-dimensional periodic Bose–Hubbard Hamiltonian on $L$ sites
($L \ge 2$), with hopping parameter $t \in \mathbb{R}$ and on-site interaction $U \in \mathbb{R}$:
$$H_{BH} = -t(b_1^\dagger b_L + b_L^\dagger b_1)
  - t \sum_{j=1}^{L-1} (b_j^\dagger b_{j+1} + b_{j+1}^\dagger b_j)
  + U \sum_{j=1}^{L} b_j^\dagger b_j^\dagger b_j b_j.$$
For $L = 2$ (dimer), the periodic boundary and chain terms combine to
$-2t(b_0^\dagger b_1 + b_1^\dagger b_0) + U \sum_{j=0}^1 (b_j^\dagger)^2 b_j^2$, matching
Eq. (`\ref{bh}`). -/
noncomputable def boseHubbardHam (L : ℕ) (hL : 2 ≤ L) (t U : ℝ) : WeylAlgebra ℂ (Fin L) :=
  (-(t : ℂ)) • (bosonCreate ⟨0, by omega⟩ * bosonAnnihilate ⟨L - 1, by omega⟩ +
      bosonCreate ⟨L - 1, by omega⟩ * bosonAnnihilate ⟨0, by omega⟩) +
    (-(t : ℂ)) • (∑ j : Fin (L - 1),
      (bosonCreate ⟨j.1, by omega⟩ * bosonAnnihilate ⟨j.1 + 1, by omega⟩ +
        bosonCreate ⟨j.1 + 1, by omega⟩ * bosonAnnihilate ⟨j.1, by omega⟩)) +
    (U : ℂ) • (∑ j : Fin L,
      bosonCreate j * bosonCreate j * bosonAnnihilate j * bosonAnnihilate j)

/-- `boseHubbardHam` is self-adjoint for all real parameters $t, U \in \mathbb{R}$. -/
theorem isSelfAdjoint_boseHubbardHam (L : ℕ) (hL : 2 ≤ L) (t U : ℝ) :
    IsSelfAdjoint (boseHubbardHam L hL t U) := by
  have hsa_hop : ∀ i j : Fin L,
      IsSelfAdjoint (bosonCreate i * bosonAnnihilate j + bosonCreate j * bosonAnnihilate i) := by
    intro i j
    simp only [isSelfAdjoint_iff, star_add, star_mul, star_bosonCreate, star_bosonAnnihilate,
      add_comm]
  have hsa_int : ∀ j : Fin L,
      IsSelfAdjoint (bosonCreate j * bosonCreate j * bosonAnnihilate j * bosonAnnihilate j) := by
    intro j
    rw [isSelfAdjoint_iff, star_mul, star_mul, star_mul, star_bosonCreate, star_bosonAnnihilate]
    noncomm_ring
  have hsa_real_smul : ∀ (r : ℝ) (w : WeylAlgebra ℂ (Fin L)),
      IsSelfAdjoint w → IsSelfAdjoint ((r : ℂ) • w) := by
    intro r w hw
    rw [isSelfAdjoint_iff, WeylAlgebra.star_smul, Complex.star_def, Complex.conj_ofReal, hw.star_eq]
  have hsa_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → WeylAlgebra ℂ (Fin L)),
      (∀ i ∈ s, IsSelfAdjoint (f i)) → IsSelfAdjoint (∑ i ∈ s, f i) := by
    intro ι s f hf
    rw [isSelfAdjoint_iff, star_sum]
    exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).star_eq
  unfold boseHubbardHam
  have h1 : IsSelfAdjoint ((-(t : ℂ)) •
      (bosonCreate (⟨0, by omega⟩ : Fin L) * bosonAnnihilate (⟨L - 1, by omega⟩ : Fin L) +
        bosonCreate (⟨L - 1, by omega⟩ : Fin L) * bosonAnnihilate (⟨0, by omega⟩ : Fin L))) := by
    rw [← Complex.ofReal_neg]
    exact hsa_real_smul (-t) _ (hsa_hop _ _)
  have h2 : IsSelfAdjoint ((-(t : ℂ)) • (∑ j : Fin (L - 1),
      (bosonCreate (⟨j.1, by omega⟩ : Fin L) * bosonAnnihilate (⟨j.1 + 1, by omega⟩ : Fin L) +
        bosonCreate (⟨j.1 + 1, by omega⟩ : Fin L) *
          bosonAnnihilate (⟨j.1, by omega⟩ : Fin L)))) := by
    rw [← Complex.ofReal_neg]
    exact hsa_real_smul (-t) _ (hsa_sum Finset.univ
      (fun j : Fin (L - 1) ↦
        bosonCreate (⟨j.1, by omega⟩ : Fin L) * bosonAnnihilate (⟨j.1 + 1, by omega⟩ : Fin L) +
          bosonCreate (⟨j.1 + 1, by omega⟩ : Fin L) * bosonAnnihilate (⟨j.1, by omega⟩ : Fin L))
      (fun j _ ↦ hsa_hop _ _))
  have h3 : IsSelfAdjoint ((U : ℂ) • (∑ j : Fin L,
      bosonCreate j * bosonCreate j * bosonAnnihilate j * bosonAnnihilate j)) :=
    hsa_real_smul U _ (hsa_sum Finset.univ
      (fun j : Fin L ↦ bosonCreate j * bosonCreate j * bosonAnnihilate j * bosonAnnihilate j)
      (fun j _ ↦ hsa_int j))
  exact (h1.add h2).add h3

/-- `boseHubbardHam` conserves total particle number (`[H_BH, N] = 0`, Definition 3). -/
theorem conservesTotalNumber_boseHubbardHam (L : ℕ) (hL : 2 ≤ L) (t U : ℝ) :
    ConservesTotalNumber (boseHubbardHam L hL t U) := by
  have hcomm_int : ∀ j : Fin L,
      Commute (bosonCreate j * bosonCreate j * bosonAnnihilate j * bosonAnnihilate j)
        (WeylAlgebra.totalNumberOp ℂ (Fin L)) := by
    intro j
    have heq : bosonCreate j * bosonCreate j * bosonAnnihilate j * bosonAnnihilate j =
        (bosonCreate j * bosonAnnihilate j) * (bosonCreate j * bosonAnnihilate j) -
          (bosonCreate j * bosonAnnihilate j) := by
      rw [bosonCreate_def, bosonAnnihilate_def]
      calc
        WeylAlgebra.X ℂ j * WeylAlgebra.X ℂ j * WeylAlgebra.D ℂ j * WeylAlgebra.D ℂ j
          = WeylAlgebra.X ℂ j * (WeylAlgebra.X ℂ j * WeylAlgebra.D ℂ j) * WeylAlgebra.D ℂ j := by
              noncomm_ring
        _ = WeylAlgebra.X ℂ j * (WeylAlgebra.D ℂ j * WeylAlgebra.X ℂ j - 1) *
              WeylAlgebra.D ℂ j := by
              rw [WeylAlgebra.D_mul_X_self j]; noncomm_ring
        _ = _ := by noncomm_ring
    rw [heq]
    have hNj : Commute (bosonCreate j * bosonAnnihilate j) (WeylAlgebra.totalNumberOp ℂ (Fin L)) :=
      commute_bosonCreate_mul_bosonAnnihilate_totalNumberOp j j
    exact (hNj.mul_left hNj).sub_left hNj
  rw [conservesTotalNumber_iff]
  unfold boseHubbardHam
  refine ((((commute_bosonCreate_mul_bosonAnnihilate_totalNumberOp _ _).add_left
    (commute_bosonCreate_mul_bosonAnnihilate_totalNumberOp _ _)).smul_left _).add_left
    ((Commute.sum_left _ _ _ fun j _ ↦
      (commute_bosonCreate_mul_bosonAnnihilate_totalNumberOp _ _).add_left
        (commute_bosonCreate_mul_bosonAnnihilate_totalNumberOp _ _)).smul_left _)).add_left
    ((Commute.sum_left _ _ _ fun j _ ↦ hcomm_int j).smul_left _)

/-- Explicit PBW expression of the Bose–Hubbard dimer ($L = 2$):
$H_{BH} = -2t(b_0^\dagger b_1 + b_1^\dagger b_0) +
U((b_0^\dagger)^2 b_0^2 + (b_1^\dagger)^2 b_1^2)$. -/
theorem boseHubbardHam_dimer_eq (t U : ℝ) :
    boseHubbardHam 2 (le_refl 2) t U =
      (-(2 * t : ℂ)) • (bosonCreate (0 : Fin 2) * bosonAnnihilate 1 +
          bosonCreate 1 * bosonAnnihilate 0) +
        (U : ℂ) • (bosonCreate (0 : Fin 2) * bosonCreate 0 * bosonAnnihilate 0 * bosonAnnihilate 0 +
          bosonCreate 1 * bosonCreate 1 * bosonAnnihilate 1 * bosonAnnihilate 1) := by
  unfold boseHubbardHam
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.val_zero, Nat.reduceSub, Nat.zero_add,
    Fin.mk_zero', Fin.mk_one]
  rw [← add_smul]
  congr 1
  congr 1
  ring

private lemma pbw_repr_single_pair {σ : Type*} (i j : σ) (a b : ℕ) :
    WeylAlgebra.X ℂ i ^ a * WeylAlgebra.D ℂ j ^ b =
      WeylAlgebra.universalPbwBasis ℂ σ (Finsupp.single i a, Finsupp.single j b) := by
  rw [WeylAlgebra.universalPbwBasis_apply, WeylAlgebra.XMonomial_single,
    WeylAlgebra.DMonomial_single]

/-- For $t \neq 0$ or $U \neq 0$, the Bose–Hubbard Hamiltonian `boseHubbardHam L hL t U` has full
degrees of freedom ($L$ degrees of freedom) and is a bosonic Hamiltonian (Definition 1). -/
theorem isBosonicHamiltonian_and_dof_boseHubbardHam (L : ℕ) (hL : 2 ≤ L) (t U : ℝ)
    (hne : t ≠ 0 ∨ U ≠ 0) :
    IsBosonicHamiltonian (boseHubbardHam L hL t U) ∧
      HasDegreesOfFreedom (boseHubbardHam L hL t U) := by
  have hsa := isSelfAdjoint_boseHubbardHam L hL t U
  have hsum_eval : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι)
      (f : ι → ((Fin L →₀ ℕ) × (Fin L →₀ ℕ)) →₀ ℂ) (x : (Fin L →₀ ℕ) × (Fin L →₀ ℕ)),
      (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
    intro ι _ s f x
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  have hdof : HasDegreesOfFreedom (boseHubbardHam L hL t U) := by
    apply hasDegreesOfFreedom_of_isSelfAdjoint_of_forall_X hsa
    intro k
    have hk_lt := k.isLt
    have hcoeff_quad : ∀ j : Fin L,
        ((WeylAlgebra.universalPbwBasis ℂ (Fin L)).repr (boseHubbardHam L hL t U))
          (Finsupp.single j 2, Finsupp.single j 2) = (U : ℂ) := by
      intro j
      have hterm_pair : ∀ (a b : Fin L),
          ((WeylAlgebra.universalPbwBasis ℂ (Fin L)).repr
            (bosonCreate a * bosonAnnihilate b))
            (Finsupp.single j 2, Finsupp.single j 2) = 0 := by
        intro a b
        have heq : bosonCreate a * bosonAnnihilate b =
            WeylAlgebra.universalPbwBasis ℂ (Fin L) (Finsupp.single a 1, Finsupp.single b 1) := by
          simp [bosonCreate_def, bosonAnnihilate_def]
        rw [heq, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
        intro h
        have hj := congrArg (fun p : (Fin L →₀ ℕ) × (Fin L →₀ ℕ) ↦ p.1 j) h
        rcases eq_or_ne a j with rfl | haj
        · simp at hj
        · simp [Finsupp.single_eq_of_ne (Ne.symm haj)] at hj
      have hterm_int : ∀ l : Fin L,
          ((WeylAlgebra.universalPbwBasis ℂ (Fin L)).repr
            (bosonCreate l * bosonCreate l * bosonAnnihilate l * bosonAnnihilate l))
            (Finsupp.single j 2, Finsupp.single j 2) = if l = j then 1 else 0 := by
        intro l
        have heq : bosonCreate l * bosonCreate l * bosonAnnihilate l * bosonAnnihilate l =
            WeylAlgebra.universalPbwBasis ℂ (Fin L) (Finsupp.single l 2, Finsupp.single l 2) := by
          simp [bosonCreate_def, bosonAnnihilate_def, sq, mul_assoc]
        rw [heq, Module.Basis.repr_self, Finsupp.single_apply]
        by_cases hlj : l = j
        · subst hlj; simp
        · have hne_pair : (Finsupp.single l (2 : ℕ), Finsupp.single l (2 : ℕ)) ≠
              (Finsupp.single j 2, Finsupp.single j 2) := by
            intro h
            have hl := congrArg (fun p : (Fin L →₀ ℕ) × (Fin L →₀ ℕ) ↦ p.1 l) h
            simp [Finsupp.single_eq_of_ne hlj] at hl
          simp only [hlj, hne_pair, ↓reduceIte]
      unfold boseHubbardHam
      simp only [map_add, map_smul, map_sum, Finsupp.coe_add, Finsupp.coe_smul,
        hsum_eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hterm_pair, hterm_int, add_zero, mul_zero, Finset.sum_const_zero, zero_add,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
    rcases hne with ht | hU
    · -- Hopping term is nonzero; pick an adjacent site `k'` of `k` in `Fin L`.
      let k' : Fin L := if h : k.1 + 1 < L then ⟨k.1 + 1, h⟩ else ⟨k.1 - 1, by omega⟩
      have hk'_ne : k ≠ k' := by
        dsimp [k']
        split_ifs with h
        · intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
        · intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
      refine ⟨(Finsupp.single k 1, Finsupp.single k' 1), ?_, by simp⟩
      have hterm_pair : ∀ (a b : Fin L),
          ((WeylAlgebra.universalPbwBasis ℂ (Fin L)).repr
            (bosonCreate a * bosonAnnihilate b))
            (Finsupp.single k 1, Finsupp.single k' 1) = if a = k ∧ b = k' then 1 else 0 := by
        intro a b
        have heq : bosonCreate a * bosonAnnihilate b =
            WeylAlgebra.universalPbwBasis ℂ (Fin L) (Finsupp.single a 1, Finsupp.single b 1) := by
          simp [bosonCreate_def, bosonAnnihilate_def]
        rw [heq, Module.Basis.repr_self, Finsupp.single_apply]
        have hiff : (Finsupp.single a (1 : ℕ), Finsupp.single b (1 : ℕ)) =
            (Finsupp.single k 1, Finsupp.single k' 1) ↔ a = k ∧ b = k' := by
          refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨rfl, rfl⟩ ↦ rfl⟩
          · by_contra hak
            have ha := congrArg (fun p : (Fin L →₀ ℕ) × (Fin L →₀ ℕ) ↦ p.1 a) h
            simp [Finsupp.single_eq_of_ne hak] at ha
          · by_contra hbk
            have hb := congrArg (fun p : (Fin L →₀ ℕ) × (Fin L →₀ ℕ) ↦ p.2 b) h
            simp [Finsupp.single_eq_of_ne hbk] at hb
        by_cases hab : a = k ∧ b = k'
        · simp [hab]
        · have hnot : ¬ (Finsupp.single a (1 : ℕ), Finsupp.single b (1 : ℕ)) =
              (Finsupp.single k 1, Finsupp.single k' 1) := fun h ↦ hab (hiff.mp h)
          simp only [hab, hnot, ↓reduceIte]
      have hterm_int : ∀ l : Fin L,
          ((WeylAlgebra.universalPbwBasis ℂ (Fin L)).repr
            (bosonCreate l * bosonCreate l * bosonAnnihilate l * bosonAnnihilate l))
            (Finsupp.single k 1, Finsupp.single k' 1) = 0 := by
        intro l
        have heq : bosonCreate l * bosonCreate l * bosonAnnihilate l * bosonAnnihilate l =
            WeylAlgebra.universalPbwBasis ℂ (Fin L) (Finsupp.single l 2, Finsupp.single l 2) := by
          simp [bosonCreate_def, bosonAnnihilate_def, sq, mul_assoc]
        rw [heq, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
        intro h
        have hl := congrArg (fun p : (Fin L →₀ ℕ) × (Fin L →₀ ℕ) ↦ p.1 l) h
        rcases eq_or_ne l k with rfl | hlk
        · simp at hl
        · simp [Finsupp.single_eq_of_ne hlk] at hl
      unfold boseHubbardHam
      simp only [map_add, map_smul, map_sum, Finsupp.coe_add, Finsupp.coe_smul,
        hsum_eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hterm_pair, hterm_int, mul_zero, Finset.sum_const_zero, add_zero]
      -- Sum of edge indicators containing `(k, k')` is positive.
      have hpos_ind :
          ∃ c : ℕ, 1 ≤ c ∧
            ((if (⟨0, by omega⟩ : Fin L) = k ∧ (⟨L - 1, by omega⟩ : Fin L) = k'
                then (1 : ℂ) else 0) +
              (if (⟨L - 1, by omega⟩ : Fin L) = k ∧ (⟨0, by omega⟩ : Fin L) = k'
                then 1 else 0)) +
              (∑ j : Fin (L - 1),
                ((if (⟨j.1, by omega⟩ : Fin L) = k ∧ (⟨j.1 + 1, by omega⟩ : Fin L) = k'
                    then 1 else 0) +
                  (if (⟨j.1 + 1, by omega⟩ : Fin L) = k ∧ (⟨j.1, by omega⟩ : Fin L) = k'
                    then 1 else 0))) =
              (c : ℂ) := by
        let f : Fin (L - 1) → ℕ := fun j ↦
          (if (⟨j.1, by omega⟩ : Fin L) = k ∧ (⟨j.1 + 1, by omega⟩ : Fin L) = k' then 1 else 0) +
          (if (⟨j.1 + 1, by omega⟩ : Fin L) = k ∧ (⟨j.1, by omega⟩ : Fin L) = k' then 1 else 0)
        let c0 : ℕ :=
          (if (⟨0, by omega⟩ : Fin L) = k ∧ (⟨L - 1, by omega⟩ : Fin L) = k' then 1 else 0) +
          (if (⟨L - 1, by omega⟩ : Fin L) = k ∧ (⟨0, by omega⟩ : Fin L) = k' then 1 else 0)
        refine ⟨c0 + ∑ j : Fin (L - 1), f j, ?_, ?_⟩
        · by_cases hlt : k.1 + 1 < L
          · let j0 : Fin (L - 1) := ⟨k.1, by omega⟩
            have hk'_eq : k' = ⟨k.1 + 1, hlt⟩ := by dsimp [k']; split_ifs; rfl
            have hf1 : 1 ≤ f j0 := by
              dsimp [f, j0]
              rw [hk'_eq]
              split_ifs <;> omega
            have hle : f j0 ≤ ∑ j : Fin (L - 1), f j :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j0)
            omega
          · let j0 : Fin (L - 1) := ⟨k.1 - 1, by omega⟩
            have hk'_eq : k' = ⟨k.1 - 1, by omega⟩ := by dsimp [k']; split_ifs; rfl
            have hk1 : (⟨k.1 - 1 + 1, by omega⟩ : Fin L) = k := by
              ext; dsimp only; omega
            have hf1 : 1 ≤ f j0 := by
              dsimp [f, j0]
              rw [hk'_eq, hk1]
              split_ifs <;> omega
            have hle : f j0 ≤ ∑ j : Fin (L - 1), f j :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j0)
            omega
        · simp only [c0, f, Nat.cast_add, Nat.cast_sum]
          congr 1
          · split_ifs <;> simp
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> simp
      obtain ⟨c, hc_pos, hc_eq⟩ := hpos_ind
      rw [← mul_add, hc_eq]
      exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht))
        (Nat.cast_ne_zero.mpr (by omega))
    · refine ⟨(Finsupp.single k 2, Finsupp.single k 2), ?_, by simp⟩
      rw [hcoeff_quad k]
      exact Complex.ofReal_ne_zero.mpr hU
  let _ : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
  exact ⟨isBosonicHamiltonian_iff.mpr ⟨hsa, isNontrivialPoly_of_hasDegreesOfFreedom hdof⟩, hdof⟩

/-- **Subsection 2.1 (`main.tex` L193–194)**: The Bose–Hubbard dimer ($L = 2$) pair $\{H_{BH}, N\}$
is functionally independent whenever $t \neq 0$ or $U \neq 0$. -/
theorem isFunctionallyIndependent_boseHubbardHam_dimer (t U : ℝ) (hne : t ≠ 0 ∨ U ≠ 0) :
    IsFunctionallyIndependent
      (![boseHubbardHam 2 (le_refl 2) t U, WeylAlgebra.totalNumberOp ℂ (Fin 2)] :
        Fin 2 → WeylAlgebra ℂ (Fin 2)) := by
  let H := boseHubbardHam 2 (le_refl 2) t U
  let N := WeylAlgebra.totalNumberOp ℂ (Fin 2)
  have hHN : Commute H N :=
    conservesTotalNumber_iff.mp (conservesTotalNumber_boseHubbardHam 2 (le_refl 2) t U)
  have hcomm_HN : ∀ i j : Fin 2, Commute ((![H, N] : Fin 2 → WeylAlgebra ℂ (Fin 2)) i)
      ((![H, N] : Fin 2 → WeylAlgebra ℂ (Fin 2)) j) := by
    intro i j; fin_cases i <;> fin_cases j
    · exact Commute.refl H
    · exact hHN
    · exact hHN.symm
    · exact Commute.refl N
  have hX_mem : ∀ i : Fin 2, WeylAlgebra.X ℂ i ∈ WeylAlgebra.pbwDegreeLE ℂ (Fin 2) 1 :=
    WeylAlgebra.X_mem_pbwDegreeLE_one ℂ
  have hD_mem : ∀ i : Fin 2, WeylAlgebra.D ℂ i ∈ WeylAlgebra.pbwDegreeLE ℂ (Fin 2) 1 :=
    WeylAlgebra.D_mem_pbwDegreeLE_one ℂ
  have hXD_mem : ∀ i j : Fin 2,
      WeylAlgebra.X ℂ i * WeylAlgebra.D ℂ j ∈ WeylAlgebra.pbwDegreeLE ℂ (Fin 2) 2 := fun i j ↦
    WeylAlgebra.mul_mem_pbwDegreeLE (hX_mem i) (hD_mem j)
  have hX2D2_mem : ∀ i : Fin 2,
      WeylAlgebra.X ℂ i * WeylAlgebra.X ℂ i * WeylAlgebra.D ℂ i * WeylAlgebra.D ℂ i ∈
        WeylAlgebra.pbwDegreeLE ℂ (Fin 2) 4 := fun i ↦ by
    have h1 := WeylAlgebra.mul_mem_pbwDegreeLE (hX_mem i) (hX_mem i)
    have h2 := WeylAlgebra.mul_mem_pbwDegreeLE h1 (hD_mem i)
    exact WeylAlgebra.mul_mem_pbwDegreeLE h2 (hD_mem i)
  have hXD_slice : ∀ i j : Fin 2,
      WeylAlgebra.sliceMvPolyEquiv ℂ (Fin 2)
        (WeylAlgebra.homogeneousSlice ℂ (Fin 2) 2 (WeylAlgebra.X ℂ i * WeylAlgebra.D ℂ j)) =
        MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) := by
    intro i j
    have heq : WeylAlgebra.X ℂ i * WeylAlgebra.D ℂ j =
        WeylAlgebra.universalPbwBasis ℂ (Fin 2) (Finsupp.single i 1, Finsupp.single j 1) := by
      simp
    rw [heq, WeylAlgebra.homogeneousSlice_universalPbwBasis]
    have hdeg : (Finsupp.single i 1).sum (fun _ n ↦ n) +
        (Finsupp.single j 1).sum (fun _ n ↦ n) = 2 := by simp
    simp only [hdeg, ↓reduceIte]
    have hmon : MvPolynomial.monomial (Finsupp.single j 1)
        (MvPolynomial.monomial (Finsupp.single i 1) (1 : ℂ)) =
        MvPolynomial.C (MvPolynomial.X i) * MvPolynomial.X j := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon, map_mul, WeylAlgebra.sliceMvPolyEquiv_C_X, WeylAlgebra.sliceMvPolyEquiv_X]
  have hX2D2_slice : ∀ i : Fin 2,
      WeylAlgebra.sliceMvPolyEquiv ℂ (Fin 2)
        (WeylAlgebra.homogeneousSlice ℂ (Fin 2) 4
          (WeylAlgebra.X ℂ i * WeylAlgebra.X ℂ i * WeylAlgebra.D ℂ i * WeylAlgebra.D ℂ i)) =
        MvPolynomial.X (Sum.inl i) ^ 2 * MvPolynomial.X (Sum.inr i) ^ 2 := by
    intro i
    have heq : WeylAlgebra.X ℂ i * WeylAlgebra.X ℂ i * WeylAlgebra.D ℂ i * WeylAlgebra.D ℂ i =
        WeylAlgebra.universalPbwBasis ℂ (Fin 2) (Finsupp.single i 2, Finsupp.single i 2) := by
      simp [sq, mul_assoc]
    rw [heq, WeylAlgebra.homogeneousSlice_universalPbwBasis]
    have hdeg : (Finsupp.single i 2).sum (fun _ n ↦ n) +
        (Finsupp.single i 2).sum (fun _ n ↦ n) = 4 := by simp
    simp only [hdeg, ↓reduceIte]
    have hmon : MvPolynomial.monomial (Finsupp.single i 2)
        (MvPolynomial.monomial (Finsupp.single i 2) (1 : ℂ)) =
        MvPolynomial.C (MvPolynomial.X i ^ 2) * MvPolynomial.X i ^ 2 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon, map_mul, map_pow, map_pow, map_pow, WeylAlgebra.sliceMvPolyEquiv_C_X,
      WeylAlgebra.sliceMvPolyEquiv_X]
  have hN_mem2 : N ∈ WeylAlgebra.pbwDegreeLE ℂ (Fin 2) 2 := by
    rw [show N = WeylAlgebra.X ℂ (0 : Fin 2) * WeylAlgebra.D ℂ 0 +
      WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 1 by
      dsimp [N]
      rw [totalNumberOp_eq_sum_modeNumberOp, Fin.sum_univ_two, modeNumberOp_def, modeNumberOp_def]]
    exact Submodule.add_mem _ (hXD_mem 0 0) (hXD_mem 1 1)
  have hN_slice2 : WeylAlgebra.sliceMvPolyEquiv ℂ (Fin 2)
      (WeylAlgebra.homogeneousSlice ℂ (Fin 2) 2 N) =
      MvPolynomial.X (Sum.inl (0 : Fin 2)) * MvPolynomial.X (Sum.inr 0) +
        MvPolynomial.X (Sum.inl (1 : Fin 2)) * MvPolynomial.X (Sum.inr 1) := by
    rw [show N = WeylAlgebra.X ℂ (0 : Fin 2) * WeylAlgebra.D ℂ 0 +
      WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 1 by
      dsimp [N]
      rw [totalNumberOp_eq_sum_modeNumberOp, Fin.sum_univ_two, modeNumberOp_def, modeNumberOp_def]]
    rw [map_add, map_add, hXD_slice 0 0, hXD_slice 1 1]
  by_cases hU : U = 0
  · have ht : t ≠ 0 := hne.resolve_right (not_not.mpr hU)
    have hH_eq : H = (-(2 * t : ℂ)) • (WeylAlgebra.X ℂ (0 : Fin 2) * WeylAlgebra.D ℂ 1 +
        WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 0) := by
      dsimp [H]; rw [boseHubbardHam_dimer_eq, hU]; simp [bosonCreate_def, bosonAnnihilate_def]
    have hH_mem2 : H ∈ WeylAlgebra.pbwDegreeLE ℂ (Fin 2) 2 := by
      rw [hH_eq]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hXD_mem 0 1) (hXD_mem 1 0))
    have hH_slice2 : WeylAlgebra.sliceMvPolyEquiv ℂ (Fin 2)
        (WeylAlgebra.homogeneousSlice ℂ (Fin 2) 2 H) =
        (-(2 * t : ℂ)) • (MvPolynomial.X (Sum.inl (0 : Fin 2)) * MvPolynomial.X (Sum.inr 1) +
          MvPolynomial.X (Sum.inl (1 : Fin 2)) * MvPolynomial.X (Sum.inr 0)) := by
      rw [hH_eq, map_smul, map_smul, map_add, map_add, hXD_slice 0 1, hXD_slice 1 0]
    have hind_slices : AlgebraicIndependent ℂ
        (fun i : Fin 2 ↦ WeylAlgebra.sliceMvPolyEquiv ℂ (Fin 2)
          (WeylAlgebra.homogeneousSlice ℂ (Fin 2) 2
            ((![H, N] : Fin 2 → WeylAlgebra ℂ (Fin 2)) i))) := by
      have hfun : (fun i : Fin 2 ↦ WeylAlgebra.sliceMvPolyEquiv ℂ (Fin 2)
            (WeylAlgebra.homogeneousSlice ℂ (Fin 2) 2
              ((![H, N] : Fin 2 → WeylAlgebra ℂ (Fin 2)) i))) =
          ![WeylAlgebra.sliceMvPolyEquiv ℂ (Fin 2) (WeylAlgebra.homogeneousSlice ℂ (Fin 2) 2 H),
            WeylAlgebra.sliceMvPolyEquiv ℂ (Fin 2)
              (WeylAlgebra.homogeneousSlice ℂ (Fin 2) 2 N)] := by
        ext i; fin_cases i <;> rfl
      rw [hfun, hH_slice2, hN_slice2]
      let a : Fin 2 ⊕ Fin 2 → ℂ := fun s ↦ match s with
        | Sum.inl 0 => 1
        | Sum.inl 1 => 0
        | Sum.inr 0 => 0
        | Sum.inr 1 => 1
      apply MvPolynomial.algebraicIndependent_finTwo_of_jacobian_eval_ne_zero _ _
        (Sum.inr (1 : Fin 2)) (Sum.inr (0 : Fin 2)) a
      simp [a, MvPolynomial.pderiv_X, smul_eq_mul, ht]
    rw [isFunctionallyIndependent_iff]
    intro f hf
    exact WeylAlgebra.mvEvalOrdered_ne_zero_of_ne_C hcomm_HN (by omega)
      (fun i ↦ by fin_cases i <;> assumption) hind_slices hf
  · have hH_mem4 : H ∈ WeylAlgebra.pbwDegreeLE ℂ (Fin 2) 4 := by
      dsimp [H]; rw [boseHubbardHam_dimer_eq]
      simp only [bosonCreate_def, bosonAnnihilate_def]
      refine Submodule.add_mem _
        (WeylAlgebra.pbwDegreeLE_mono (by omega : 2 ≤ 4)
          (Submodule.smul_mem _ _ (Submodule.add_mem _ (hXD_mem 0 1) (hXD_mem 1 0))))
        (Submodule.smul_mem _ _ (Submodule.add_mem _ (hX2D2_mem 0) (hX2D2_mem 1)))
    have hH_slice4 : WeylAlgebra.sliceMvPolyEquiv ℂ (Fin 2)
        (WeylAlgebra.homogeneousSlice ℂ (Fin 2) 4 H) =
        U • (MvPolynomial.X (Sum.inl (0 : Fin 2)) ^ 2 * MvPolynomial.X (Sum.inr 0) ^ 2 +
          MvPolynomial.X (Sum.inl (1 : Fin 2)) ^ 2 * MvPolynomial.X (Sum.inr 1) ^ 2) := by
      dsimp [H]; rw [boseHubbardHam_dimer_eq, map_add, map_add]
      have hdeg2 : (-(2 * t : ℂ)) • (bosonCreate (0 : Fin 2) * bosonAnnihilate 1 +
          bosonCreate 1 * bosonAnnihilate 0) ∈ WeylAlgebra.pbwDegreeLE ℂ (Fin 2) 2 := by
        simp only [bosonCreate_def, bosonAnnihilate_def]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hXD_mem 0 1) (hXD_mem 1 0))
      rw [WeylAlgebra.homogeneousSlice_eq_zero_of_mem_pbwDegreeLE (by omega : 2 < 4) hdeg2,
        map_zero, zero_add, map_smul, map_smul, map_add, map_add]
      simp only [bosonCreate_def, bosonAnnihilate_def, hX2D2_slice 0, hX2D2_slice 1]
      rfl
    have hN2_mem4 : N ^ 2 ∈ WeylAlgebra.pbwDegreeLE ℂ (Fin 2) 4 := by
      rw [sq]; exact WeylAlgebra.mul_mem_pbwDegreeLE hN_mem2 hN_mem2
    have hN2_slice4 : WeylAlgebra.sliceMvPolyEquiv ℂ (Fin 2)
        (WeylAlgebra.homogeneousSlice ℂ (Fin 2) 4 (N ^ 2)) =
        (MvPolynomial.X (Sum.inl (0 : Fin 2)) * MvPolynomial.X (Sum.inr 0) +
          MvPolynomial.X (Sum.inl (1 : Fin 2)) * MvPolynomial.X (Sum.inr 1)) ^ 2 := by
      rw [sq, WeylAlgebra.homogeneousSlice_mul hN_mem2 hN_mem2, map_mul, hN_slice2, sq]
    have hcomm_HN2 : ∀ i j : Fin 2, Commute ((![H, N ^ 2] : Fin 2 → WeylAlgebra ℂ (Fin 2)) i)
        ((![H, N ^ 2] : Fin 2 → WeylAlgebra ℂ (Fin 2)) j) := by
      intro i j; fin_cases i <;> fin_cases j
      · exact Commute.refl H
      · exact hHN.pow_right 2
      · exact hHN.symm.pow_left 2
      · exact Commute.refl (N ^ 2)
    have hind_slices4 : AlgebraicIndependent ℂ
        (fun i : Fin 2 ↦ WeylAlgebra.sliceMvPolyEquiv ℂ (Fin 2)
          (WeylAlgebra.homogeneousSlice ℂ (Fin 2) 4
            ((![H, N ^ 2] : Fin 2 → WeylAlgebra ℂ (Fin 2)) i))) := by
      have hfun : (fun i : Fin 2 ↦ WeylAlgebra.sliceMvPolyEquiv ℂ (Fin 2)
            (WeylAlgebra.homogeneousSlice ℂ (Fin 2) 4
              ((![H, N ^ 2] : Fin 2 → WeylAlgebra ℂ (Fin 2)) i))) =
          ![WeylAlgebra.sliceMvPolyEquiv ℂ (Fin 2) (WeylAlgebra.homogeneousSlice ℂ (Fin 2) 4 H),
            WeylAlgebra.sliceMvPolyEquiv ℂ (Fin 2)
              (WeylAlgebra.homogeneousSlice ℂ (Fin 2) 4 (N ^ 2))] := by
        ext i; fin_cases i <;> rfl
      rw [hfun, hH_slice4, hN2_slice4]
      let a : Fin 2 ⊕ Fin 2 → ℂ := fun s ↦ match s with
        | Sum.inl 0 => 1
        | Sum.inl 1 => 1
        | Sum.inr 0 => 1
        | Sum.inr 1 => 2
      apply MvPolynomial.algebraicIndependent_finTwo_of_jacobian_eval_ne_zero _ _
        (Sum.inr (0 : Fin 2)) (Sum.inr (1 : Fin 2)) a
      have hdet :
          MvPolynomial.eval a (MvPolynomial.pderiv (Sum.inr (0 : Fin 2))
            (U • (MvPolynomial.X (Sum.inl (0 : Fin 2)) ^ 2 * MvPolynomial.X (Sum.inr 0) ^ 2 +
              MvPolynomial.X (Sum.inl (1 : Fin 2)) ^ 2 * MvPolynomial.X (Sum.inr 1) ^ 2))) *
          MvPolynomial.eval a (MvPolynomial.pderiv (Sum.inr (1 : Fin 2))
            ((MvPolynomial.X (Sum.inl (0 : Fin 2)) * MvPolynomial.X (Sum.inr 0) +
              MvPolynomial.X (Sum.inl (1 : Fin 2)) * MvPolynomial.X (Sum.inr 1)) ^ 2)) -
          MvPolynomial.eval a (MvPolynomial.pderiv (Sum.inr (1 : Fin 2))
            (U • (MvPolynomial.X (Sum.inl (0 : Fin 2)) ^ 2 * MvPolynomial.X (Sum.inr 0) ^ 2 +
              MvPolynomial.X (Sum.inl (1 : Fin 2)) ^ 2 * MvPolynomial.X (Sum.inr 1) ^ 2))) *
          MvPolynomial.eval a (MvPolynomial.pderiv (Sum.inr (0 : Fin 2))
            ((MvPolynomial.X (Sum.inl (0 : Fin 2)) * MvPolynomial.X (Sum.inr 0) +
              MvPolynomial.X (Sum.inl (1 : Fin 2)) * MvPolynomial.X (Sum.inr 1)) ^ 2)) =
            -(12 : ℂ) * (U : ℂ) := by
        simp [a, sq, MvPolynomial.pderiv_X, Algebra.smul_def]
        ring
      rw [hdet]
      exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hU)
    have hind_HN2 : Function.Injective (WeylAlgebra.mvEvalCommAlgHom ![H, N ^ 2] hcomm_HN2) :=
      WeylAlgebra.mvEvalCommAlgHom_injective_of_algebraicIndependent_homogeneousSlice
        hcomm_HN2 (by omega) (fun i ↦ by fin_cases i <;> assumption) hind_slices4
    rw [isFunctionallyIndependent_iff_injective_mvEvalCommAlgHom hcomm_HN]
    rw [injective_iff_map_eq_zero]
    intro f hf0
    -- Factor out parity in `X 1` via `f = f_even(X 0, X 1^2) + X 1 * f_odd(X 0, X 1^2)`:
    -- multiply by `f(X 0, -X 1)` to get a polynomial in `X 0, X 1^2`!
    let σ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), -MvPolynomial.X (1 : Fin 2)]
    let g : MvPolynomial (Fin 2) ℂ := f * σ f
    have hg_even : σ g = g := by
      have hσσ : σ.comp σ = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [σ]
      have hσ2 : σ (σ f) = f := AlgHom.congr_fun hσσ f
      dsimp [g]; rw [map_mul, hσ2, mul_comm]
    -- Every `m ∈ g.support` has even `m 1` (since
    -- `(σ g).coeff m = (-1)^(m 1) * g.coeff m`).
    have hm_even : ∀ m ∈ g.support, Even (m 1) := by
      intro m hm
      have hcoeff_σ : ∀ (p : MvPolynomial (Fin 2) ℂ),
          (σ p).coeff m = (-1 : ℂ) ^ (m 1) * p.coeff m := by
        intro p; induction p using MvPolynomial.induction_on' with
        | monomial k c =>
          have hσk : σ (MvPolynomial.monomial k c) =
              MvPolynomial.monomial k (((-1 : ℂ) ^ (k 1)) * c) := by
            rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
              Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod, Fin.prod_univ_two,
              map_pow, map_pow]
            simp only [σ, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              neg_pow (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) (k 1),
              ← MvPolynomial.C_eq_algebraMap]
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Fin.prod_univ_two, MvPolynomial.C_mul]
            have hc1 : MvPolynomial.C ((-1 : ℂ) ^ (k 1)) =
                ((-1 : MvPolynomial (Fin 2) ℂ) ^ (k 1)) := by simp
            rw [hc1]
            ring
          rw [hσk, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
          split_ifs with hk
          · subst hk; ring
          · rw [mul_zero]
        | add p₁ p₂ ih₁ ih₂ =>
          rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂, mul_add]
      have hce := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff m) hg_even
      rw [hcoeff_σ g] at hce
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      rw [hodd.neg_one_pow] at hce
      have h2 : (2 : ℂ) * g.coeff m = 0 := by linear_combination -hce
      exact MvPolynomial.mem_support_iff.mp hm ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
    let half : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) := fun m ↦
      Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1 / 2)
    let h : MvPolynomial (Fin 2) ℂ :=
      ∑ m ∈ g.support, MvPolynomial.monomial (half m) (g.coeff m)
    let sqHom : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2) ^ 2]
    have hsq_eq : sqHom h = g := by
      rw [map_sum]
      conv_rhs => rw [← g.support_sum_monomial_coeff]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod, Fin.prod_univ_two,
        map_pow, map_pow]
      simp only [sqHom, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        half, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne zero_ne_one, Finsupp.single_eq_of_ne one_ne_zero, add_zero,
        zero_add, ← pow_mul]
      obtain ⟨k, hk⟩ := hm_even m hm
      have hmul : 2 * (m 1 / 2) = m 1 := by omega
      rw [hmul, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two, ← MvPolynomial.C_eq_algebraMap]
    have hcomp_eval :
        (WeylAlgebra.mvEvalCommAlgHom ![H, N] hcomm_HN).comp sqHom =
          WeylAlgebra.mvEvalCommAlgHom ![H, N ^ 2] hcomm_HN2 := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · simp [sqHom, WeylAlgebra.mvEvalCommAlgHom_apply]
      · rw [AlgHom.comp_apply]
        have hsq1 : sqHom (MvPolynomial.X 1) = MvPolynomial.X 1 ^ 2 := by
          simp [sqHom]
        rw [show (MvPolynomial.X ((fun i ↦ i) ⟨1, by omega⟩) : MvPolynomial (Fin 2) ℂ) =
          MvPolynomial.X 1 from rfl, hsq1, map_pow, WeylAlgebra.mvEvalCommAlgHom_apply,
          WeylAlgebra.mvEvalOrdered_X, WeylAlgebra.mvEvalCommAlgHom_apply,
          WeylAlgebra.mvEvalOrdered_X]
        rfl
    have hh0 : WeylAlgebra.mvEvalCommAlgHom ![H, N ^ 2] hcomm_HN2 h = 0 := by
      rw [← hcomp_eval, AlgHom.comp_apply, hsq_eq]
      dsimp [g]; rw [map_mul, hf0, zero_mul]
    have hh_zero : h = 0 := hind_HN2 (hh0.trans (map_zero _).symm)
    have hg_zero : g = 0 := by rw [← hsq_eq, hh_zero, map_zero]
    rcases mul_eq_zero.mp hg_zero with hf_z | hσf_z
    · exact hf_z
    · have hσσ : σ.comp σ = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [σ]
      have h2 := congrArg σ hσf_z
      have hid := AlgHom.congr_fun hσσ f
      simp only [AlgHom.comp_apply, AlgHom.id_apply] at hid
      rwa [hid, map_zero] at h2

/-- **Subsection 2.1 (`main.tex` L193–194)**: The Bose–Hubbard dimer ($L = 2$) is completely
integrable (Definition 5) with conserved pair $\{H_{BH}, N\}$ whenever $t \neq 0$ or $U \neq 0$. -/
theorem isCompletelyIntegrable_boseHubbardHam_dimer (t U : ℝ) (hne : t ≠ 0 ∨ U ≠ 0) :
    IsCompletelyIntegrable (boseHubbardHam 2 (le_refl 2) t U) := by
  have ⟨hH, hdof⟩ := isBosonicHamiltonian_and_dof_boseHubbardHam 2 (le_refl 2) t U hne
  let H := boseHubbardHam 2 (le_refl 2) t U
  let N := WeylAlgebra.totalNumberOp ℂ (Fin 2)
  have hHN : Commute H N :=
    conservesTotalNumber_iff.mp (conservesTotalNumber_boseHubbardHam 2 (le_refl 2) t U)
  have hN_nt : IsNontrivialPoly N := by
    apply isNontrivialPoly_of_pbw_coeff_ne_zero
      (p := (Finsupp.single (0 : Fin 2) 1, Finsupp.single (0 : Fin 2) 1))
      (fun h ↦ by simpa using congrArg (fun q : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) ↦ q.1 0) h)
    have h0 : modeNumberOp (0 : Fin 2) =
        WeylAlgebra.universalPbwBasis ℂ (Fin 2) (Finsupp.single 0 1, Finsupp.single 0 1) := by
      simp [modeNumberOp_def]
    have h1 : modeNumberOp (1 : Fin 2) =
        WeylAlgebra.universalPbwBasis ℂ (Fin 2) (Finsupp.single 1 1, Finsupp.single 1 1) := by
      simp [modeNumberOp_def]
    dsimp [N]
    rw [totalNumberOp_eq_sum_modeNumberOp, Fin.sum_univ_two, h0, h1, map_add, Finsupp.coe_add,
      Pi.add_apply, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne]
    · simp
    · intro h; simpa using congrArg (fun q : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) ↦ q.1 0) h
  let K : Fin (Fintype.card (Fin 2)) → WeylAlgebra ℂ (Fin 2) := ![H, N]
  have hcomm : ∀ i j : Fin (Fintype.card (Fin 2)), Commute (K i) (K j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact Commute.refl H
    · exact hHN
    · exact hHN.symm
    · exact Commute.refl N
  rw [isCompletelyIntegrable_def]
  refine ⟨hH, hdof, K, by simp, rfl, ?_, hcomm,
    isFunctionallyIndependent_boseHubbardHam_dimer t U hne⟩
  intro j; fin_cases j
  · exact hH.isConservedOperator_self
  · rw [isConservedOperator_iff]; exact ⟨hN_nt, hHN⟩

/-- **Subsection 2.1 (`main.tex` L193–194)**: The Bose–Hubbard dimer ($L = 2$) is Yang–Baxter
integrable (Definition 6) whenever $t \neq 0$ or $U \neq 0$, witnessed by the commuting linear
transfer-matrix pencil $t(u) = H_{BH} + u N$. -/
theorem isYangBaxterIntegrable_boseHubbardHam_dimer (t U : ℝ) (hne : t ≠ 0 ∨ U ≠ 0) :
    IsYangBaxterIntegrable (boseHubbardHam 2 (le_refl 2) t U) := by
  have ⟨hH, _⟩ := isBosonicHamiltonian_and_dof_boseHubbardHam 2 (le_refl 2) t U hne
  let H := boseHubbardHam 2 (le_refl 2) t U
  let N := WeylAlgebra.totalNumberOp ℂ (Fin 2)
  have hHN : Commute H N :=
    conservesTotalNumber_iff.mp (conservesTotalNumber_boseHubbardHam 2 (le_refl 2) t U)
  have hind := isFunctionallyIndependent_boseHubbardHam_dimer t U hne
  rw [isYangBaxterIntegrable_def]
  refine ⟨hH, fun u ↦ H + u • N, fun u ↦ ?_, fun u ↦ (Commute.refl H).add_right (hHN.smul_right u),
    fun u v ↦ ?_⟩
  · rw [isNontrivialPoly_iff]
    intro c hc
    let f : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.X 0 + u • MvPolynomial.X 1 - MvPolynomial.C c
    have hf_neC : ∀ z : ℂ, f ≠ MvPolynomial.C z := by
      intro z hfz
      have h0 := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff (Finsupp.single 0 1)) hfz
      have h10 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
        intro h; simpa using congrArg (fun q : Fin 2 →₀ ℕ ↦ q 1) h
      have h00 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro h; simpa using congrArg (fun q : Fin 2 →₀ ℕ ↦ q 0) h
      simp [f, MvPolynomial.coeff_X, MvPolynomial.coeff_C, h10, h00] at h0
    have hf0 : WeylAlgebra.mvEvalOrdered (![H, N] : Fin 2 → WeylAlgebra ℂ (Fin 2)) f = 0 := by
      dsimp [f]
      rw [sub_eq_add_neg, WeylAlgebra.mvEvalOrdered_add, WeylAlgebra.mvEvalOrdered_add,
        WeylAlgebra.mvEvalOrdered_X, WeylAlgebra.mvEvalOrdered_smul, WeylAlgebra.mvEvalOrdered_X,
        ← MvPolynomial.C_neg, WeylAlgebra.mvEvalOrdered_C, map_neg, hc]
      simp
    exact (isFunctionallyIndependent_iff _).mp hind f hf_neC hf0
  · exact ((Commute.refl H).add_right (hHN.smul_right v)).add_left
      ((hHN.symm.add_right ((Commute.refl N).smul_right v)).smul_left u)

end BoseHubbard

end Papers.arxiv_2105_02437
