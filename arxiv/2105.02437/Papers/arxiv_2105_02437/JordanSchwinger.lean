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

public import PaperLib.Algebra.QuantumGroup.GaudinModel.LaxTransfer
public import Papers.arxiv_2105_02437.BoseHubbard

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Section 3: Jordan–Schwinger Realization and Yang–Baxter Integrability

This module formalizes the multi-mode bosonic Hamiltonian `linksHam` (``), the
Jordan–Schwinger algebra homomorphism $\pi$ from `GaudinModel.MultiSl2UEA ℂ (Fin L)` into
`WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m)`, and all results of Section 3 up to Corollary 1 of
Jon Links, *The Yang-Baxter paradox* (`arXiv:2105.02437v2`):

* `ModeIndex`, `speciesANumberOp`, `speciesBNumberOp`, and `linksHam` (``).
* `jordanSchwingerHom`: the Jordan–Schwinger homomorphism $\pi : U(\mathfrak{sl}_2^{\oplus L})
  \to \mathrm{WeylAlgebra}\,\mathbb{C}\,(\mathrm{ModeIndex}\,m \oplus \mathrm{ModeIndex}\,m)$.
* `linksHam_eq_two_mul_U_sum_gaudinOp`: exact identity $H = 2U \sum_{j=1}^L \pi(\mathcal{T}_j)$
  for $\alpha = 0$ and $2\beta = U^{-1}$ ($U \neq 0$).
* `isYangBaxterIntegrable_linksHam_of_sq_ne`: Yang–Baxter integrability of `linksHam` for
  $U \neq 0$ and $\varepsilon_j^2 \neq \varepsilon_k^2$ ($j \neq k$) via the Gaudin transfer matrix
  $t(u) = \pi(\tau(u))$ (extended to all $U \in \mathbb{R}$ and arbitrary $\varepsilon$ in
  `ModeReduction.lean` as `isYangBaxterIntegrable_linksHam`, Proposition 1 ``).
* **Remark 5 (`main.tex` L346–348, `weylRenameEquiv_linksHam_dimer`)**: exact equivalence of the
  $L = 1, m_0 = 1$ limit with the Bose–Hubbard dimer Hamiltonian.
* **Corollary 1 (``, `linksConservedFamily`)**: the $2L$-element commuting family
  $\mathcal{C} = \{H = K_1, K_2, \dots, K_L, K_{L+1}, \dots, K_{2L}\}$ of conserved operators.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2105_02437

/-! ### Mode indexing, species number operators, and the Hamiltonian (``) -/

section LinksHamiltonian

/-- Two-level mode index `(j, μ)` with `j : Fin L` and `μ : Fin (m j)`. -/
abbrev ModeIndex {L : ℕ} (m : Fin L → ℕ) :=
  Σ j : Fin L, Fin (m j)

/-- Total number operator $N_a = \sum_{j=1}^L \sum_{\mu=1}^{m_j} a^\dagger_{(j,\mu)} a_{(j,\mu)}$
for the $a$-species modes (`Sum.inl`). -/
noncomputable def speciesANumberOp {L : ℕ} (m : Fin L → ℕ) :
    WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m) :=
  ∑ j : Fin L, ∑ μ : Fin (m j), modeNumberOp (Sum.inl ⟨j, μ⟩)

/-- Definitional equality for `speciesANumberOp`. -/
theorem speciesANumberOp_def {L : ℕ} (m : Fin L → ℕ) :
    speciesANumberOp m = ∑ j : Fin L, ∑ μ : Fin (m j), modeNumberOp (Sum.inl ⟨j, μ⟩) := by rfl

/-- Total number operator $N_b = \sum_{j=1}^L \sum_{\mu=1}^{m_j} b^\dagger_{(j,\mu)} b_{(j,\mu)}$
for the $b$-species modes (`Sum.inr`). -/
noncomputable def speciesBNumberOp {L : ℕ} (m : Fin L → ℕ) :
    WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m) :=
  ∑ j : Fin L, ∑ μ : Fin (m j), modeNumberOp (Sum.inr ⟨j, μ⟩)

/-- Definitional equality for `speciesBNumberOp`. -/
theorem speciesBNumberOp_def {L : ℕ} (m : Fin L → ℕ) :
    speciesBNumberOp m = ∑ j : Fin L, ∑ μ : Fin (m j), modeNumberOp (Sum.inr ⟨j, μ⟩) := by rfl

/-- The sum $N_a + N_b$ equals the total particle number operator $N$. -/
theorem speciesANumberOp_add_speciesBNumberOp {L : ℕ} (m : Fin L → ℕ) :
    speciesANumberOp m + speciesBNumberOp m =
      WeylAlgebra.totalNumberOp ℂ (ModeIndex m ⊕ ModeIndex m) := by
  rw [totalNumberOp_eq_sum_modeNumberOp, Fintype.sum_sum_type, speciesANumberOp, speciesBNumberOp]
  simp only [Fintype.sum_sigma]

/-- Both $N_a$ and $N_b$ are self-adjoint. -/
theorem isSelfAdjoint_speciesNumberOp {L : ℕ} (m : Fin L → ℕ) :
    IsSelfAdjoint (speciesANumberOp m) ∧ IsSelfAdjoint (speciesBNumberOp m) := by
  refine ⟨?_, ?_⟩
  · rw [speciesANumberOp, isSelfAdjoint_iff, star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ (isSelfAdjoint_modeNumberOp _).star_eq
  · rw [speciesBNumberOp, isSelfAdjoint_iff, star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ (isSelfAdjoint_modeNumberOp _).star_eq

/-- Both $N_a$ and $N_b$ commute with the total number operator $N$. -/
theorem commute_speciesNumberOp_totalNumberOp {L : ℕ} (m : Fin L → ℕ) :
    Commute (speciesANumberOp m) (WeylAlgebra.totalNumberOp ℂ (ModeIndex m ⊕ ModeIndex m)) ∧
      Commute (speciesBNumberOp m) (WeylAlgebra.totalNumberOp ℂ (ModeIndex m ⊕ ModeIndex m)) := by
  have hmode : ∀ s : ModeIndex m ⊕ ModeIndex m,
      Commute (modeNumberOp s) (WeylAlgebra.totalNumberOp ℂ (ModeIndex m ⊕ ModeIndex m)) := by
    intro s
    rw [modeNumberOp_def, ← bosonCreate_def, ← bosonAnnihilate_def]
    exact commute_bosonCreate_mul_bosonAnnihilate_totalNumberOp s s
  refine ⟨?_, ?_⟩
  · exact Commute.sum_left _ _ _ fun j _ ↦ Commute.sum_left _ _ _ fun μ _ ↦ hmode _
  · exact Commute.sum_left _ _ _ fun j _ ↦ Commute.sum_left _ _ _ fun μ _ ↦ hmode _

/-- **Equation (``)**: The multi-site two-species bosonic Hamiltonian
$$H = U(N_a - N_b)^2 + \sum_{j=1}^L \varepsilon_j \sum_{\mu=1}^{m_j}
  \left(a_{(j,\mu)}^\dagger b_{(j,\mu)} + b_{(j,\mu)}^\dagger a_{(j,\mu)}\right).$$ -/
noncomputable def linksHam {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (ε : Fin L → ℝ) :
    WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m) :=
  (U : ℂ) • ((speciesANumberOp m - speciesBNumberOp m) ^ 2) +
    ∑ j : Fin L, (ε j : ℂ) • ∑ μ : Fin (m j),
      (bosonCreate (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩) +
        bosonCreate (Sum.inr ⟨j, μ⟩) * bosonAnnihilate (Sum.inl ⟨j, μ⟩))

/-- Definitional equality for `linksHam`. -/
theorem linksHam_def {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (ε : Fin L → ℝ) :
    linksHam m U ε = (U : ℂ) • ((speciesANumberOp m - speciesBNumberOp m) ^ 2) +
      ∑ j : Fin L, (ε j : ℂ) • ∑ μ : Fin (m j),
        (bosonCreate (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩) +
          bosonCreate (Sum.inr ⟨j, μ⟩) * bosonAnnihilate (Sum.inl ⟨j, μ⟩)) := by rfl

/-- `linksHam` is self-adjoint for all $U \in \mathbb{R}$ and $\varepsilon : \mathrm{Fin}\,L \to
\mathbb{R}$. -/
theorem isSelfAdjoint_linksHam {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (ε : Fin L → ℝ) :
    IsSelfAdjoint (linksHam m U ε) := by
  let σ := ModeIndex m ⊕ ModeIndex m
  obtain ⟨hNa, hNb⟩ := isSelfAdjoint_speciesNumberOp m
  have hdiff : IsSelfAdjoint ((speciesANumberOp m - speciesBNumberOp m) ^ 2) := by
    rw [isSelfAdjoint_iff, sq, star_mul, star_sub, hNa.star_eq, hNb.star_eq]
  have h1 : IsSelfAdjoint ((U : ℂ) • ((speciesANumberOp m - speciesBNumberOp m) ^ 2)) := by
    rw [isSelfAdjoint_iff, WeylAlgebra.star_smul, Complex.star_def, Complex.conj_ofReal,
      hdiff.star_eq]
  have h2 : IsSelfAdjoint (∑ j : Fin L, (ε j : ℂ) • ∑ μ : Fin (m j),
      (bosonCreate (σ := σ) (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩) +
        bosonCreate (Sum.inr ⟨j, μ⟩) * bosonAnnihilate (Sum.inl ⟨j, μ⟩))) := by
    rw [isSelfAdjoint_iff, star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [WeylAlgebra.star_smul, Complex.star_def, Complex.conj_ofReal, star_sum]
    congr 1
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [star_add, star_mul, star_bosonCreate, star_bosonAnnihilate, add_comm]
  exact h1.add h2

/-- `linksHam` conserves total particle number (`[H, N] = 0`, Definition 3). -/
theorem conservesTotalNumber_linksHam {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (ε : Fin L → ℝ) :
    ConservesTotalNumber (linksHam m U ε) := by
  obtain ⟨hNa, hNb⟩ := commute_speciesNumberOp_totalNumberOp m
  rw [conservesTotalNumber_iff, linksHam]
  refine (((hNa.sub_left hNb).pow_left 2).smul_left _).add_left ?_
  refine Commute.sum_left _ _ _ fun j _ ↦ (Commute.sum_left _ _ _ fun μ _ ↦ ?_).smul_left _
  exact (commute_bosonCreate_mul_bosonAnnihilate_totalNumberOp _ _).add_left
    (commute_bosonCreate_mul_bosonAnnihilate_totalNumberOp _ _)

private lemma modeNumberOp_mul_modeNumberOp {σ : Type*} [DecidableEq σ] (x y : σ) :
    modeNumberOp x * modeNumberOp y =
      WeylAlgebra.universalPbwBasis ℂ σ
        (Finsupp.single x 1 + Finsupp.single y 1, Finsupp.single x 1 + Finsupp.single y 1) +
        if x = y then WeylAlgebra.X ℂ x * WeylAlgebra.D ℂ y else 0 := by
  rw [modeNumberOp_def, modeNumberOp_def]
  have hord : WeylAlgebra.X ℂ x * WeylAlgebra.D ℂ x * (WeylAlgebra.X ℂ y * WeylAlgebra.D ℂ y) =
      WeylAlgebra.X ℂ x * WeylAlgebra.X ℂ y * WeylAlgebra.D ℂ x * WeylAlgebra.D ℂ y +
        if x = y then WeylAlgebra.X ℂ x * WeylAlgebra.D ℂ y else 0 := by
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]
      calc WeylAlgebra.X ℂ x * WeylAlgebra.D ℂ x * (WeylAlgebra.X ℂ x * WeylAlgebra.D ℂ x)
          = WeylAlgebra.X ℂ x * (WeylAlgebra.D ℂ x * WeylAlgebra.X ℂ x) *
              WeylAlgebra.D ℂ x := by noncomm_ring
        _ = WeylAlgebra.X ℂ x * (WeylAlgebra.X ℂ x * WeylAlgebra.D ℂ x + 1) *
              WeylAlgebra.D ℂ x := by rw [WeylAlgebra.D_mul_X_self x]
        _ = _ := by noncomm_ring
    · simp only [hxy, ↓reduceIte, add_zero]
      calc WeylAlgebra.X ℂ x * WeylAlgebra.D ℂ x * (WeylAlgebra.X ℂ y * WeylAlgebra.D ℂ y)
          = WeylAlgebra.X ℂ x * (WeylAlgebra.D ℂ x * WeylAlgebra.X ℂ y) *
              WeylAlgebra.D ℂ y := by noncomm_ring
        _ = WeylAlgebra.X ℂ x * (WeylAlgebra.X ℂ y * WeylAlgebra.D ℂ x) *
              WeylAlgebra.D ℂ y := by rw [WeylAlgebra.D_mul_X_of_ne hxy]
        _ = _ := by noncomm_ring
  have hpbw : WeylAlgebra.X ℂ x * WeylAlgebra.X ℂ y * WeylAlgebra.D ℂ x * WeylAlgebra.D ℂ y =
      WeylAlgebra.universalPbwBasis ℂ σ
        (Finsupp.single x 1 + Finsupp.single y 1, Finsupp.single x 1 + Finsupp.single y 1) := by
    rw [WeylAlgebra.universalPbwBasis_apply, WeylAlgebra.XMonomial_add,
      WeylAlgebra.DMonomial_add, WeylAlgebra.XMonomial_single, WeylAlgebra.XMonomial_single,
      WeylAlgebra.DMonomial_single, WeylAlgebra.DMonomial_single, pow_one, pow_one, pow_one,
      pow_one]
    noncomm_ring
  rw [hord, hpbw]

/-- Whenever $L \ge 1$, every site has $m_j \ge 1$, and either $U \neq 0$ or $\varepsilon_j \neq 0$
for all $j$, `linksHam m U ε` is a bosonic Hamiltonian (`IsBosonicHamiltonian`) with full
degrees of freedom (`HasDegreesOfFreedom`, Definition 1). -/
theorem isBosonicHamiltonian_and_dof_linksHam {L : ℕ} (hL : 1 ≤ L) (m : Fin L → ℕ)
    (hm : ∀ j, 1 ≤ m j) (U : ℝ) (ε : Fin L → ℝ) (hne : U ≠ 0 ∨ ∀ j, ε j ≠ 0) :
    IsBosonicHamiltonian (linksHam m U ε) ∧ HasDegreesOfFreedom (linksHam m U ε) := by
  classical
  let σ := ModeIndex m ⊕ ModeIndex m
  have hsa := isSelfAdjoint_linksHam m U ε
  have hsum_eval : ∀ {ι : Type} (S : Finset ι)
      (f : ι → ((σ →₀ ℕ) × (σ →₀ ℕ)) →₀ ℂ) (x : (σ →₀ ℕ) × (σ →₀ ℕ)),
      (∑ i ∈ S, f i) x = ∑ i ∈ S, f i x := by
    intro ι S f x
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
  have hNa_sigma : speciesANumberOp m = ∑ p : ModeIndex m, modeNumberOp (Sum.inl p) := by
    rw [speciesANumberOp, Fintype.sum_sigma]
  have hNb_sigma : speciesBNumberOp m = ∑ p : ModeIndex m, modeNumberOp (Sum.inr p) := by
    rw [speciesBNumberOp, Fintype.sum_sigma]
  have hdof : HasDegreesOfFreedom (linksHam m U ε) := by
    apply hasDegreesOfFreedom_of_isSelfAdjoint_of_forall_X hsa
    intro s
    have hpair_coeff : ∀ (x y p q : σ),
        ((WeylAlgebra.universalPbwBasis ℂ σ).repr (bosonCreate x * bosonAnnihilate y))
          (Finsupp.single p 1, Finsupp.single q 1) = if x = p ∧ y = q then 1 else 0 := by
      intro x y p q
      have heq : bosonCreate x * bosonAnnihilate y =
          WeylAlgebra.universalPbwBasis ℂ σ (Finsupp.single x 1, Finsupp.single y 1) := by
        simp [bosonCreate_def, bosonAnnihilate_def]
      rw [heq, Module.Basis.repr_self, Finsupp.single_apply]
      have hiff : (Finsupp.single x (1 : ℕ), Finsupp.single y (1 : ℕ)) =
          (Finsupp.single p 1, Finsupp.single q 1) ↔ x = p ∧ y = q := by
        refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ by subst hx; subst hy; rfl⟩
        · by_contra hxp
          have hx := congrArg (fun r : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ r.1 x) h
          simp [Finsupp.single_eq_of_ne hxp] at hx
        · by_contra hyq
          have hy := congrArg (fun r : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ r.2 y) h
          simp [Finsupp.single_eq_of_ne hyq] at hy
      split_ifs with h1 h2 h2
      · rfl
      · exact (h2 (hiff.mp h1)).elim
      · exact (h1 (hiff.mpr h2)).elim
      · rfl
    rcases hne with hU | hε
    · refine ⟨(Finsupp.single s 2, Finsupp.single s 2), ?_, by simp⟩
      have hquad_pair : ∀ (x y : σ),
          ((WeylAlgebra.universalPbwBasis ℂ σ).repr (bosonCreate x * bosonAnnihilate y))
            (Finsupp.single s 2, Finsupp.single s 2) = 0 := by
        intro x y
        have heq : bosonCreate x * bosonAnnihilate y =
            WeylAlgebra.universalPbwBasis ℂ σ (Finsupp.single x 1, Finsupp.single y 1) := by
          simp [bosonCreate_def, bosonAnnihilate_def]
        rw [heq, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
        intro h
        have hs := congrArg (fun r : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ r.1 s) h
        rcases eq_or_ne x s with rfl | hxs
        · simp at hs
        · simp [Finsupp.single_eq_of_ne (Ne.symm hxs)] at hs
      have hquad_prod : ∀ (x y : σ),
          ((WeylAlgebra.universalPbwBasis ℂ σ).repr (modeNumberOp x * modeNumberOp y))
            (Finsupp.single s 2, Finsupp.single s 2) = if x = s ∧ y = s then 1 else 0 := by
        intro x y
        rw [modeNumberOp_mul_modeNumberOp, map_add, Finsupp.coe_add, Pi.add_apply]
        have hlin : ((WeylAlgebra.universalPbwBasis ℂ σ).repr
            (if x = y then WeylAlgebra.X ℂ x * WeylAlgebra.D ℂ y else 0))
            (Finsupp.single s 2, Finsupp.single s 2) = 0 := by
          split_ifs with hxy
          · simpa [bosonCreate_def, bosonAnnihilate_def] using hquad_pair x y
          · simp
        rw [hlin, add_zero, Module.Basis.repr_self, Finsupp.single_apply]
        have hiff : (Finsupp.single x (1 : ℕ) + Finsupp.single y 1,
            Finsupp.single x 1 + Finsupp.single y 1) =
            (Finsupp.single s 2, Finsupp.single s 2) ↔ x = s ∧ y = s := by
          refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
          · by_contra hxs
            have hx := congrArg (fun r : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ r.1 x) h
            simp [Finsupp.single_eq_of_ne hxs] at hx
          · by_contra hys
            have hy := congrArg (fun r : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ r.1 y) h
            simp [Finsupp.single_eq_of_ne hys] at hy
          · subst hx; subst hy; simp [← Finsupp.single_add]
        split_ifs with h1 h2 h2
        · rfl
        · exact (h2 (hiff.mp h1)).elim
        · exact (h1 (hiff.mpr h2)).elim
        · rfl
      have hdiff_sq :
          ((WeylAlgebra.universalPbwBasis ℂ σ).repr
            ((speciesANumberOp m - speciesBNumberOp m) ^ 2))
            (Finsupp.single s 2, Finsupp.single s 2) = 1 := by
        have hsign : speciesANumberOp m - speciesBNumberOp m =
            ∑ x : σ, (match x with | Sum.inl _ => (1 : ℂ) | Sum.inr _ => -1) • modeNumberOp x := by
          rw [Fintype.sum_sum_type, hNa_sigma, hNb_sigma, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · exact Finset.sum_congr rfl fun _ _ ↦ (one_smul _ _).symm
          · exact Finset.sum_congr rfl fun _ _ ↦ (neg_one_smul _ _).symm
        rw [hsign, sq, Finset.sum_mul_sum, map_sum, hsum_eval]
        simp_rw [map_sum, hsum_eval, smul_mul_assoc, mul_smul_comm, smul_smul, map_smul,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hquad_prod]
        have hinner : ∀ x : σ,
            (∑ y : σ, (match x with | Sum.inl _ => (1 : ℂ) | Sum.inr _ => -1) *
              (match y with | Sum.inl _ => (1 : ℂ) | Sum.inr _ => -1) *
              if x = s ∧ y = s then 1 else 0) = if x = s then 1 else 0 := by
          intro x
          rw [Finset.sum_eq_single s]
          · by_cases hxs : x = s
            · subst hxs; rcases x with _ | _ <;> simp
            · simp [hxs]
          · intro y _ hys; simp [hys]
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp_rw [hinner]
        simp [Finset.sum_ite_eq']
      rw [linksHam, map_add, Finsupp.coe_add, Pi.add_apply, map_smul, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, hdiff_sq, mul_one, map_sum, hsum_eval]
      have hhop0 : ∑ j : Fin L, (((WeylAlgebra.universalPbwBasis ℂ σ).repr ((ε j : ℂ) •
          ∑ μ : Fin (m j),
            (bosonCreate (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩) +
              bosonCreate (Sum.inr ⟨j, μ⟩) * bosonAnnihilate (Sum.inl ⟨j, μ⟩))))
          (Finsupp.single s 2, Finsupp.single s 2)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_sum, hsum_eval]
        have hinner0 : ∑ μ : Fin (m j),
            ((WeylAlgebra.universalPbwBasis ℂ σ).repr
              (bosonCreate (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩) +
                bosonCreate (Sum.inr ⟨j, μ⟩) * bosonAnnihilate (Sum.inl ⟨j, μ⟩)))
              (Finsupp.single s 2, Finsupp.single s 2) = 0 :=
          Finset.sum_eq_zero fun μ _ ↦ by
            rw [map_add, Finsupp.coe_add, Pi.add_apply, hquad_pair, hquad_pair, add_zero]
        rw [hinner0, mul_zero]
      rw [hhop0, add_zero]
      exact Complex.ofReal_ne_zero.mpr hU
    · let s' : σ := match s with
        | Sum.inl p => Sum.inr p
        | Sum.inr p => Sum.inl p
      let j₀ : Fin L := match s with
        | Sum.inl p => p.1
        | Sum.inr p => p.1
      refine ⟨(Finsupp.single s 1, Finsupp.single s' 1), ?_, by simp⟩
      have hquad_pair : ∀ (x y : σ),
          ((WeylAlgebra.universalPbwBasis ℂ σ).repr (modeNumberOp x * modeNumberOp y))
            (Finsupp.single s 1, Finsupp.single s' 1) = 0 := by
        intro x y
        rw [modeNumberOp_mul_modeNumberOp, map_add, Finsupp.coe_add, Pi.add_apply]
        have h1 : ((WeylAlgebra.universalPbwBasis ℂ σ).repr
            (WeylAlgebra.universalPbwBasis ℂ σ
              (Finsupp.single x 1 + Finsupp.single y 1, Finsupp.single x 1 + Finsupp.single y 1)))
            (Finsupp.single s 1, Finsupp.single s' 1) = 0 := by
          rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne]
          intro h
          have hsne : s ≠ s' := by cases s <;> simp [s']
          have heq_s1 := congrArg (fun r : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ r.1 s) h
          have heq_s2 := congrArg (fun r : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ r.2 s) h
          dsimp only at heq_s1 heq_s2
          rw [Finsupp.single_eq_same] at heq_s1
          rw [Finsupp.single_eq_of_ne hsne] at heq_s2
          omega
        have h2 : ((WeylAlgebra.universalPbwBasis ℂ σ).repr
            (if x = y then WeylAlgebra.X ℂ x * WeylAlgebra.D ℂ y else 0))
            (Finsupp.single s 1, Finsupp.single s' 1) = 0 := by
          split_ifs with hxy
          · subst hxy
            have h' := hpair_coeff x x s s'
            have hsne : s ≠ s' := by cases s <;> simp [s']
            simp only [bosonCreate_def, bosonAnnihilate_def] at h'
            rw [h']
            split_ifs with hss
            · exact (hsne (hss.1.symm.trans hss.2)).elim
            · rfl
          · simp
        rw [h1, h2, add_zero]
      have hdiff0 : ((WeylAlgebra.universalPbwBasis ℂ σ).repr
          ((speciesANumberOp m - speciesBNumberOp m) ^ 2))
          (Finsupp.single s 1, Finsupp.single s' 1) = 0 := by
        have hsign : speciesANumberOp m - speciesBNumberOp m =
            ∑ x : σ, (match x with | Sum.inl _ => (1 : ℂ) | Sum.inr _ => -1) • modeNumberOp x := by
          rw [Fintype.sum_sum_type, hNa_sigma, hNb_sigma, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · exact Finset.sum_congr rfl fun _ _ ↦ (one_smul _ _).symm
          · exact Finset.sum_congr rfl fun _ _ ↦ (neg_one_smul _ _).symm
        rw [hsign, sq, Finset.sum_mul_sum, map_sum, hsum_eval]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [map_sum, hsum_eval]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul, hquad_pair, mul_zero]
      rw [linksHam, map_add, Finsupp.coe_add, Pi.add_apply, map_smul, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, hdiff0, mul_zero, zero_add, map_sum, hsum_eval]
      have hhop_eq : ∑ j : Fin L, (((WeylAlgebra.universalPbwBasis ℂ σ).repr ((ε j : ℂ) •
          ∑ μ : Fin (m j),
            (bosonCreate (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩) +
              bosonCreate (Sum.inr ⟨j, μ⟩) * bosonAnnihilate (Sum.inl ⟨j, μ⟩))))
          (Finsupp.single s 1, Finsupp.single s' 1)) = (ε j₀ : ℂ) := by
        simp_rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_sum, hsum_eval,
          map_add, Finsupp.coe_add, Pi.add_apply, hpair_coeff]
        rcases s with ⟨j₀', μ₀⟩ | ⟨j₀', μ₀⟩
        · dsimp only [j₀, s']
          rw [Finset.sum_eq_single j₀']
          · rw [Finset.sum_eq_single μ₀]
            · simp
            · intro μ _ hμ
              have hne : (⟨j₀', μ⟩ : ModeIndex m) ≠ ⟨j₀', μ₀⟩ := fun h ↦
                hμ (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
              have hne_l : (Sum.inl ⟨j₀', μ⟩ : σ) ≠ Sum.inl ⟨j₀', μ₀⟩ :=
                fun h ↦ hne (Sum.inl.inj h)
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne_l),
                ite_eq_right_iff.mpr (by simp), add_zero]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro j _ hj
            have h0 : ∑ μ : Fin (m j),
                ((if (Sum.inl (⟨j, μ⟩ : ModeIndex m) : σ) = Sum.inl ⟨j₀', μ₀⟩ ∧
                    (Sum.inr (⟨j, μ⟩ : ModeIndex m) : σ) = Sum.inr ⟨j₀', μ₀⟩
                  then (1 : ℂ) else 0) +
                 (if (Sum.inr (⟨j, μ⟩ : ModeIndex m) : σ) = Sum.inl ⟨j₀', μ₀⟩ ∧
                    (Sum.inl (⟨j, μ⟩ : ModeIndex m) : σ) = Sum.inr ⟨j₀', μ₀⟩
                  then 1 else 0)) = 0 :=
              Finset.sum_eq_zero fun μ _ ↦ by
                have hne : (⟨j, μ⟩ : ModeIndex m) ≠ ⟨j₀', μ₀⟩ := fun h ↦ hj (congrArg Sigma.fst h)
                have hne_l : (Sum.inl ⟨j, μ⟩ : σ) ≠ Sum.inl ⟨j₀', μ₀⟩ :=
                  fun h ↦ hne (Sum.inl.inj h)
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne_l),
                  ite_eq_right_iff.mpr (by simp), add_zero]
            rw [h0, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · dsimp only [j₀, s']
          rw [Finset.sum_eq_single j₀']
          · rw [Finset.sum_eq_single μ₀]
            · simp
            · intro μ _ hμ
              have hne : (⟨j₀', μ⟩ : ModeIndex m) ≠ ⟨j₀', μ₀⟩ := fun h ↦
                hμ (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
              have hne_r : (Sum.inr ⟨j₀', μ⟩ : σ) ≠ Sum.inr ⟨j₀', μ₀⟩ :=
                fun h ↦ hne (Sum.inr.inj h)
              rw [ite_eq_right_iff.mpr (by simp),
                ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne_r), add_zero]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro j _ hj
            have h0 : ∑ μ : Fin (m j),
                ((if (Sum.inl (⟨j, μ⟩ : ModeIndex m) : σ) = Sum.inr ⟨j₀', μ₀⟩ ∧
                    (Sum.inr (⟨j, μ⟩ : ModeIndex m) : σ) = Sum.inl ⟨j₀', μ₀⟩
                  then (1 : ℂ) else 0) +
                 (if (Sum.inr (⟨j, μ⟩ : ModeIndex m) : σ) = Sum.inr ⟨j₀', μ₀⟩ ∧
                    (Sum.inl (⟨j, μ⟩ : ModeIndex m) : σ) = Sum.inl ⟨j₀', μ₀⟩
                  then 1 else 0)) = 0 :=
              Finset.sum_eq_zero fun μ _ ↦ by
                have hne : (⟨j, μ⟩ : ModeIndex m) ≠ ⟨j₀', μ₀⟩ := fun h ↦ hj (congrArg Sigma.fst h)
                have hne_r : (Sum.inr ⟨j, μ⟩ : σ) ≠ Sum.inr ⟨j₀', μ₀⟩ :=
                  fun h ↦ hne (Sum.inr.inj h)
                rw [ite_eq_right_iff.mpr (by simp),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne_r), add_zero]
            rw [h0, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hhop_eq]
      exact Complex.ofReal_ne_zero.mpr (hε j₀)
  let _ : Nonempty σ := ⟨Sum.inl ⟨⟨0, by omega⟩, ⟨0, by have := hm ⟨0, by omega⟩; omega⟩⟩⟩
  exact ⟨isBosonicHamiltonian_iff.mpr ⟨hsa, isNontrivialPoly_of_hasDegreesOfFreedom hdof⟩, hdof⟩

end LinksHamiltonian

/-! ### Jordan–Schwinger homomorphism $\pi : U(\mathfrak{sl}_2^{\oplus L}) \to
$\mathrm{WeylAlgebra}\,\mathbb{C}\,(\mathrm{ModeIndex}\,m \oplus \mathrm{ModeIndex}\,m)$ -/

section JordanSchwingerMap

/-- Jordan–Schwinger Cartan spin operator
$\pi(S^z_j) = \frac{1}{2} \sum_{\mu=1}^{m_j}
(a_{(j,\mu)}^\dagger a_{(j,\mu)} - b_{(j,\mu)}^\dagger b_{(j,\mu)})$. -/
noncomputable def jsSpinZ {L : ℕ} (m : Fin L → ℕ) (j : Fin L) :
    WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m) :=
  ((2 : ℂ)⁻¹) • ∑ μ : Fin (m j),
    (modeNumberOp (Sum.inl ⟨j, μ⟩) - modeNumberOp (Sum.inr ⟨j, μ⟩))

/-- Definitional equality for `jsSpinZ`. -/
theorem jsSpinZ_def {L : ℕ} (m : Fin L → ℕ) (j : Fin L) :
    jsSpinZ m j = ((2 : ℂ)⁻¹) • ∑ μ : Fin (m j),
      (modeNumberOp (Sum.inl ⟨j, μ⟩) - modeNumberOp (Sum.inr ⟨j, μ⟩)) := by rfl

/-- Jordan–Schwinger raising operator
$\pi(S^+_j) = \sum_{\mu=1}^{m_j} a_{(j,\mu)}^\dagger b_{(j,\mu)}$. -/
noncomputable def jsSpinPlus {L : ℕ} (m : Fin L → ℕ) (j : Fin L) :
    WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m) :=
  ∑ μ : Fin (m j), bosonCreate (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩)

/-- Definitional equality for `jsSpinPlus`. -/
theorem jsSpinPlus_def {L : ℕ} (m : Fin L → ℕ) (j : Fin L) :
    jsSpinPlus m j = ∑ μ : Fin (m j),
      bosonCreate (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩) := by rfl

/-- Jordan–Schwinger lowering operator
$\pi(S^-_j) = \sum_{\mu=1}^{m_j} b_{(j,\mu)}^\dagger a_{(j,\mu)}$. -/
noncomputable def jsSpinMinus {L : ℕ} (m : Fin L → ℕ) (j : Fin L) :
    WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m) :=
  ∑ μ : Fin (m j), bosonCreate (Sum.inr ⟨j, μ⟩) * bosonAnnihilate (Sum.inl ⟨j, μ⟩)

/-- Definitional equality for `jsSpinMinus`. -/
theorem jsSpinMinus_def {L : ℕ} (m : Fin L → ℕ) (j : Fin L) :
    jsSpinMinus m j = ∑ μ : Fin (m j),
      bosonCreate (Sum.inr ⟨j, μ⟩) * bosonAnnihilate (Sum.inl ⟨j, μ⟩) := by rfl

private lemma single_mode_sl2_rel {σ : Type*} (a b : σ) (hab : a ≠ b) :
    ((2 : ℂ)⁻¹ • (modeNumberOp a - modeNumberOp b)) * (bosonCreate a * bosonAnnihilate b) -
      (bosonCreate a * bosonAnnihilate b) * ((2 : ℂ)⁻¹ • (modeNumberOp a - modeNumberOp b)) =
        bosonCreate a * bosonAnnihilate b ∧
    ((2 : ℂ)⁻¹ • (modeNumberOp a - modeNumberOp b)) * (bosonCreate b * bosonAnnihilate a) -
      (bosonCreate b * bosonAnnihilate a) * ((2 : ℂ)⁻¹ • (modeNumberOp a - modeNumberOp b)) =
        -(bosonCreate b * bosonAnnihilate a) ∧
    (bosonCreate a * bosonAnnihilate b) * (bosonCreate b * bosonAnnihilate a) -
      (bosonCreate b * bosonAnnihilate a) * (bosonCreate a * bosonAnnihilate b) =
        (2 : ℂ) • ((2 : ℂ)⁻¹ • (modeNumberOp a - modeNumberOp b)) := by
  simp only [modeNumberOp_def, bosonCreate_def, bosonAnnihilate_def]
  have h1 : (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ a - WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b) *
      (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ b) -
      (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ b) *
        (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ a - WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b) =
      (2 : ℂ) • (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ b) := by
    have ha1 : WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ a * (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ b) =
        WeylAlgebra.X ℂ a * WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ a * WeylAlgebra.D ℂ b +
          WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ b := by
      calc
        WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ a * (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ b)
          = WeylAlgebra.X ℂ a * (WeylAlgebra.D ℂ a * WeylAlgebra.X ℂ a) *
              WeylAlgebra.D ℂ b := by noncomm_ring
        _ = WeylAlgebra.X ℂ a * (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ a + 1) *
              WeylAlgebra.D ℂ b := by rw [WeylAlgebra.D_mul_X_self a]
        _ = _ := by noncomm_ring
    have ha2 : WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ b * (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ a) =
        WeylAlgebra.X ℂ a * WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ a * WeylAlgebra.D ℂ b := by
      calc
        WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ b * (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ a)
          = WeylAlgebra.X ℂ a * (WeylAlgebra.D ℂ b * WeylAlgebra.X ℂ a) *
              WeylAlgebra.D ℂ a := by noncomm_ring
        _ = WeylAlgebra.X ℂ a * (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ b) *
              WeylAlgebra.D ℂ a := by rw [WeylAlgebra.D_mul_X_of_ne hab.symm]
        _ = WeylAlgebra.X ℂ a * WeylAlgebra.X ℂ a * (WeylAlgebra.D ℂ b * WeylAlgebra.D ℂ a) := by
              noncomm_ring
        _ = WeylAlgebra.X ℂ a * WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ a * WeylAlgebra.D ℂ b := by
              rw [WeylAlgebra.D_mul_D b a]; noncomm_ring
    have hb1 : WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b * (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ b) =
        WeylAlgebra.X ℂ a * WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b * WeylAlgebra.D ℂ b := by
      calc
        WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b * (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ b)
          = WeylAlgebra.X ℂ b * (WeylAlgebra.D ℂ b * WeylAlgebra.X ℂ a) *
              WeylAlgebra.D ℂ b := by noncomm_ring
        _ = WeylAlgebra.X ℂ b * (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ b) *
              WeylAlgebra.D ℂ b := by rw [WeylAlgebra.D_mul_X_of_ne hab.symm]
        _ = (WeylAlgebra.X ℂ b * WeylAlgebra.X ℂ a) * WeylAlgebra.D ℂ b *
              WeylAlgebra.D ℂ b := by noncomm_ring
        _ = WeylAlgebra.X ℂ a * WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b * WeylAlgebra.D ℂ b := by
              rw [WeylAlgebra.X_mul_X b a]
    have hb2 : WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ b * (WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b) =
        WeylAlgebra.X ℂ a * WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b * WeylAlgebra.D ℂ b +
          WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ b := by
      calc
        WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ b * (WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b)
          = WeylAlgebra.X ℂ a * (WeylAlgebra.D ℂ b * WeylAlgebra.X ℂ b) *
              WeylAlgebra.D ℂ b := by noncomm_ring
        _ = WeylAlgebra.X ℂ a * (WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b + 1) *
              WeylAlgebra.D ℂ b := by rw [WeylAlgebra.D_mul_X_self b]
        _ = _ := by noncomm_ring
    rw [sub_mul, mul_sub, ha1, ha2, hb1, hb2, two_smul]
    abel
  have h2 : (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ a - WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b) *
      (WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a) -
      (WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a) *
        (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ a - WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b) =
      -((2 : ℂ) • (WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a)) := by
    have ha1 : WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ a * (WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a) =
        WeylAlgebra.X ℂ a * WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a * WeylAlgebra.D ℂ a := by
      calc
        WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ a * (WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a)
          = WeylAlgebra.X ℂ a * (WeylAlgebra.D ℂ a * WeylAlgebra.X ℂ b) *
              WeylAlgebra.D ℂ a := by noncomm_ring
        _ = WeylAlgebra.X ℂ a * (WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a) *
              WeylAlgebra.D ℂ a := by rw [WeylAlgebra.D_mul_X_of_ne hab]
        _ = _ := by noncomm_ring
    have ha2 : WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a * (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ a) =
        WeylAlgebra.X ℂ a * WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a * WeylAlgebra.D ℂ a +
          WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a := by
      calc
        WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a * (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ a)
          = WeylAlgebra.X ℂ b * (WeylAlgebra.D ℂ a * WeylAlgebra.X ℂ a) *
              WeylAlgebra.D ℂ a := by noncomm_ring
        _ = WeylAlgebra.X ℂ b * (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ a + 1) *
              WeylAlgebra.D ℂ a := by rw [WeylAlgebra.D_mul_X_self a]
        _ = (WeylAlgebra.X ℂ b * WeylAlgebra.X ℂ a) * WeylAlgebra.D ℂ a * WeylAlgebra.D ℂ a +
              WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a := by noncomm_ring
        _ = _ := by rw [WeylAlgebra.X_mul_X b a]
    have hb1 : WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b * (WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a) =
        WeylAlgebra.X ℂ b * WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b * WeylAlgebra.D ℂ a +
          WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a := by
      calc
        WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b * (WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a)
          = WeylAlgebra.X ℂ b * (WeylAlgebra.D ℂ b * WeylAlgebra.X ℂ b) *
              WeylAlgebra.D ℂ a := by noncomm_ring
        _ = WeylAlgebra.X ℂ b * (WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b + 1) *
              WeylAlgebra.D ℂ a := by rw [WeylAlgebra.D_mul_X_self b]
        _ = _ := by noncomm_ring
    have hb2 : WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a * (WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b) =
        WeylAlgebra.X ℂ b * WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b * WeylAlgebra.D ℂ a := by
      calc
        WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a * (WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b)
          = WeylAlgebra.X ℂ b * (WeylAlgebra.D ℂ a * WeylAlgebra.X ℂ b) *
              WeylAlgebra.D ℂ b := by noncomm_ring
        _ = WeylAlgebra.X ℂ b * (WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a) *
              WeylAlgebra.D ℂ b := by rw [WeylAlgebra.D_mul_X_of_ne hab]
        _ = WeylAlgebra.X ℂ b * WeylAlgebra.X ℂ b * (WeylAlgebra.D ℂ a * WeylAlgebra.D ℂ b) := by
              noncomm_ring
        _ = WeylAlgebra.X ℂ b * WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b * WeylAlgebra.D ℂ a := by
              rw [WeylAlgebra.D_mul_D a b]; noncomm_ring
    rw [sub_mul, mul_sub, ha1, ha2, hb1, hb2, two_smul]
    abel
  have h3 : (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ b) * (WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a) -
      (WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a) * (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ b) =
      WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ a - WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b := by
    have h1' : (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ b) * (WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a) =
        WeylAlgebra.X ℂ a * WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a * WeylAlgebra.D ℂ b +
          WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ a := by
      calc
        (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ b) * (WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a)
          = WeylAlgebra.X ℂ a * (WeylAlgebra.D ℂ b * WeylAlgebra.X ℂ b) *
              WeylAlgebra.D ℂ a := by noncomm_ring
        _ = WeylAlgebra.X ℂ a * (WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b + 1) *
              WeylAlgebra.D ℂ a := by rw [WeylAlgebra.D_mul_X_self b]
        _ = WeylAlgebra.X ℂ a * WeylAlgebra.X ℂ b * (WeylAlgebra.D ℂ b * WeylAlgebra.D ℂ a) +
              WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ a := by noncomm_ring
        _ = _ := by rw [WeylAlgebra.D_mul_D b a]; noncomm_ring
    have h2' : (WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a) * (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ b) =
        WeylAlgebra.X ℂ a * WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a * WeylAlgebra.D ℂ b +
          WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b := by
      calc
        (WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ a) * (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ b)
          = WeylAlgebra.X ℂ b * (WeylAlgebra.D ℂ a * WeylAlgebra.X ℂ a) *
              WeylAlgebra.D ℂ b := by noncomm_ring
        _ = WeylAlgebra.X ℂ b * (WeylAlgebra.X ℂ a * WeylAlgebra.D ℂ a + 1) *
              WeylAlgebra.D ℂ b := by rw [WeylAlgebra.D_mul_X_self a]
        _ = (WeylAlgebra.X ℂ b * WeylAlgebra.X ℂ a) * WeylAlgebra.D ℂ a * WeylAlgebra.D ℂ b +
              WeylAlgebra.X ℂ b * WeylAlgebra.D ℂ b := by noncomm_ring
        _ = _ := by rw [WeylAlgebra.X_mul_X b a]
    rw [h1', h2']; abel
  refine ⟨?_, ?_, ?_⟩
  · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h1, smul_smul,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]
  · rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h2, smul_neg, smul_smul,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]
  · rw [h3, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]

private lemma distinct_mode_pair_commute {σ : Type*} (a b c d : σ)
    (_hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (_hbd : b ≠ d) :
    Commute (bosonCreate a * bosonAnnihilate b) (bosonCreate c * bosonAnnihilate d) :=
  ((commute_bosonCreate a c).mul_right
    (commute_bosonAnnihilate_bosonCreate_of_ne had.symm).symm).mul_left
    ((commute_bosonAnnihilate_bosonCreate_of_ne hbc).mul_right (commute_bosonAnnihilate b d))

private lemma jsSpin_self_relations {L : ℕ} (m : Fin L → ℕ) (j : Fin L) :
    jsSpinZ m j * jsSpinPlus m j - jsSpinPlus m j * jsSpinZ m j = jsSpinPlus m j ∧
    jsSpinZ m j * jsSpinMinus m j - jsSpinMinus m j * jsSpinZ m j = -jsSpinMinus m j ∧
    jsSpinPlus m j * jsSpinMinus m j - jsSpinMinus m j * jsSpinPlus m j =
      (2 : ℂ) • jsSpinZ m j := by
  let σ := ModeIndex m ⊕ ModeIndex m
  have hmode : ∀ μ ν : Fin (m j), μ ≠ ν →
      Commute ((2 : ℂ)⁻¹ • (modeNumberOp (σ := σ) (Sum.inl ⟨j, μ⟩) -
          modeNumberOp (Sum.inr ⟨j, μ⟩)))
        (bosonCreate (Sum.inl ⟨j, ν⟩) * bosonAnnihilate (Sum.inr ⟨j, ν⟩)) ∧
      Commute ((2 : ℂ)⁻¹ • (modeNumberOp (σ := σ) (Sum.inl ⟨j, μ⟩) -
          modeNumberOp (Sum.inr ⟨j, μ⟩)))
        (bosonCreate (Sum.inr ⟨j, ν⟩) * bosonAnnihilate (Sum.inl ⟨j, ν⟩)) ∧
      Commute (bosonCreate (σ := σ) (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩))
        (bosonCreate (Sum.inr ⟨j, ν⟩) * bosonAnnihilate (Sum.inl ⟨j, ν⟩)) := by
    intro μ ν hμν
    have hne : (⟨j, μ⟩ : ModeIndex m) ≠ ⟨j, ν⟩ := fun h ↦
      hμν (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    have hne_l : (Sum.inl ⟨j, μ⟩ : σ) ≠ Sum.inl ⟨j, ν⟩ := fun h ↦ hne (Sum.inl.inj h)
    have hne_r : (Sum.inr ⟨j, μ⟩ : σ) ≠ Sum.inr ⟨j, ν⟩ := fun h ↦ hne (Sum.inr.inj h)
    simp only [modeNumberOp_def, ← bosonCreate_def, ← bosonAnnihilate_def]
    refine ⟨?_, ?_, ?_⟩
    · exact ((distinct_mode_pair_commute _ _ _ _ hne_l (by simp) (hne_l) (by simp)).sub_left
        (distinct_mode_pair_commute _ _ _ _ (by simp) hne_r (by simp) hne_r)).smul_left _
    · exact ((distinct_mode_pair_commute _ _ _ _ (by simp) hne_l (by simp) hne_l).sub_left
        (distinct_mode_pair_commute _ _ _ _ hne_r (by simp) hne_r (by simp))).smul_left _
    · exact distinct_mode_pair_commute _ _ _ _ (by simp) hne_l hne_r (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rw [jsSpinZ, jsSpinPlus, Finset.smul_sum, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single ν]
    · exact (single_mode_sl2_rel _ _ (by simp)).1
    · intro μ _ hμν; exact sub_eq_zero.mpr (hmode ν μ hμν.symm).1.eq
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [jsSpinZ, jsSpinMinus, Finset.smul_sum, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single ν]
    · exact (single_mode_sl2_rel _ _ (by simp)).2.1
    · intro μ _ hμν; exact sub_eq_zero.mpr (hmode ν μ hμν.symm).2.1.eq
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [jsSpinPlus, jsSpinMinus, jsSpinZ, Finset.smul_sum, Finset.smul_sum,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single ν]
    · exact (single_mode_sl2_rel _ _ (by simp)).2.2
    · intro μ _ hμν; exact sub_eq_zero.mpr (hmode ν μ hμν.symm).2.2.eq
    · intro h; exact (h (Finset.mem_univ _)).elim

private lemma jsSpin_cross_commute {L : ℕ} (m : Fin L → ℕ) {j k : Fin L} (hjk : j ≠ k) :
    Commute (jsSpinZ m j) (jsSpinZ m k) ∧
    Commute (jsSpinZ m j) (jsSpinPlus m k) ∧
    Commute (jsSpinZ m j) (jsSpinMinus m k) ∧
    Commute (jsSpinPlus m j) (jsSpinPlus m k) ∧
    Commute (jsSpinPlus m j) (jsSpinMinus m k) ∧
    Commute (jsSpinMinus m j) (jsSpinMinus m k) := by
  have hne : ∀ (μ : Fin (m j)) (ν : Fin (m k)), (⟨j, μ⟩ : ModeIndex m) ≠ ⟨k, ν⟩ :=
    fun μ ν h ↦ hjk (congrArg Sigma.fst h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ((Commute.sum_left _ _ _ fun μ _ ↦ Commute.sum_right _ _ _ fun ν _ ↦ ?_).smul_left _
      ).smul_right _
    simp only [modeNumberOp_def, ← bosonCreate_def, ← bosonAnnihilate_def]
    exact (distinct_mode_pair_commute _ _ _ _ (by simp [hne μ ν]) (by simp [hne μ ν])
      (by simp [hne μ ν]) (by simp [hne μ ν])).sub_left
      (distinct_mode_pair_commute _ _ _ _ (by simp) (by simp) (by simp) (by simp)) |>.sub_right
      ((distinct_mode_pair_commute _ _ _ _ (by simp) (by simp) (by simp) (by simp)).sub_left
        (distinct_mode_pair_commute _ _ _ _ (by simp [hne μ ν]) (by simp [hne μ ν])
          (by simp [hne μ ν]) (by simp [hne μ ν])))
  · refine (Commute.sum_left _ _ _ fun μ _ ↦ Commute.sum_right _ _ _ fun ν _ ↦ ?_).smul_left _
    simp only [modeNumberOp_def, ← bosonCreate_def, ← bosonAnnihilate_def]
    exact (distinct_mode_pair_commute _ _ _ _ (by simp [hne μ ν]) (by simp)
      (by simp [hne μ ν]) (by simp)).sub_left
      (distinct_mode_pair_commute _ _ _ _ (by simp) (by simp [hne μ ν])
        (by simp) (by simp [hne μ ν]))
  · refine (Commute.sum_left _ _ _ fun μ _ ↦ Commute.sum_right _ _ _ fun ν _ ↦ ?_).smul_left _
    simp only [modeNumberOp_def, ← bosonCreate_def, ← bosonAnnihilate_def]
    exact (distinct_mode_pair_commute _ _ _ _ (by simp) (by simp [hne μ ν])
      (by simp) (by simp [hne μ ν])).sub_left
      (distinct_mode_pair_commute _ _ _ _ (by simp [hne μ ν]) (by simp)
        (by simp [hne μ ν]) (by simp))
  · exact Commute.sum_left _ _ _ fun μ _ ↦ Commute.sum_right _ _ _ fun ν _ ↦
      distinct_mode_pair_commute _ _ _ _ (by simp [hne μ ν]) (by simp) (by simp) (by simp [hne μ ν])
  · exact Commute.sum_left _ _ _ fun μ _ ↦ Commute.sum_right _ _ _ fun ν _ ↦
      distinct_mode_pair_commute _ _ _ _ (by simp) (by simp [hne μ ν]) (by simp [hne μ ν]) (by simp)
  · exact Commute.sum_left _ _ _ fun μ _ ↦ Commute.sum_right _ _ _ fun ν _ ↦
      distinct_mode_pair_commute _ _ _ _ (by simp [hne μ ν]) (by simp) (by simp) (by simp [hne μ ν])

/-- **Jordan–Schwinger algebra homomorphism (`main.tex` L328–336)**:
$\pi : U(\mathfrak{sl}_2^{\oplus L}) \to
\mathrm{WeylAlgebra}\,\mathbb{C}\,(\mathrm{ModeIndex}\,m \oplus \mathrm{ModeIndex}\,m)$
sending $S^z_j \mapsto \pi(S^z_j)$, $S^+_j \mapsto \pi(S^+_j)$, $S^-_j \mapsto \pi(S^-_j)$. -/
noncomputable def jordanSchwingerHom {L : ℕ} (m : Fin L → ℕ) :
    GaudinModel.MultiSl2UEA ℂ (Fin L) →ₐ[ℂ] WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m) :=
  GaudinModel.liftMultiSl2 (jsSpinZ m) (jsSpinPlus m) (jsSpinMinus m)
    (fun j ↦ (jsSpin_self_relations m j).1)
    (fun j ↦ (jsSpin_self_relations m j).2.1)
    (fun j ↦ by
      rw [← Nat.cast_smul_eq_nsmul ℂ 2, Nat.cast_ofNat]
      exact (jsSpin_self_relations m j).2.2)
    (fun _ _ hjk ↦ (jsSpin_cross_commute m hjk).1)
    (fun _ _ hjk ↦ (jsSpin_cross_commute m hjk).2.1)
    (fun _ _ hjk ↦ (jsSpin_cross_commute m hjk).2.2.1)
    (fun _ _ hjk ↦ (jsSpin_cross_commute m hjk).2.2.2.1)
    (fun _ _ hjk ↦ (jsSpin_cross_commute m hjk).2.2.2.2.1)
    (fun _ _ hjk ↦ (jsSpin_cross_commute m hjk).2.2.2.2.2)

@[simp] theorem jordanSchwingerHom_sl2Z {L : ℕ} (m : Fin L → ℕ) (j : Fin L) :
    jordanSchwingerHom m (GaudinModel.sl2Z j) = jsSpinZ m j :=
  GaudinModel.liftMultiSl2_sl2Z _ _ _ _ _ _ _ _ _ _ _ _ j

@[simp] theorem jordanSchwingerHom_sl2Plus {L : ℕ} (m : Fin L → ℕ) (j : Fin L) :
    jordanSchwingerHom m (GaudinModel.sl2Plus j) = jsSpinPlus m j :=
  GaudinModel.liftMultiSl2_sl2Plus _ _ _ _ _ _ _ _ _ _ _ _ j

@[simp] theorem jordanSchwingerHom_sl2Minus {L : ℕ} (m : Fin L → ℕ) (j : Fin L) :
    jordanSchwingerHom m (GaudinModel.sl2Minus j) = jsSpinMinus m j :=
  GaudinModel.liftMultiSl2_sl2Minus _ _ _ _ _ _ _ _ _ _ _ _ j

/-- **Main algebraic identity (`main.tex` L342)**: For $U \neq 0$, $\alpha = 0$, $2\beta = U^{-1}$,
and $\varepsilon_j^2 \neq \varepsilon_k^2$ ($j \neq k$),
$$H = 2U \sum_{j=1}^L \pi(\mathcal{T}_j).$$ -/
theorem linksHam_eq_two_mul_U_sum_gaudinOp {L : ℕ} (m : Fin L → ℕ) {U : ℝ} (hU : U ≠ 0)
    (ε : Fin L → ℝ) (hε : ∀ j k : Fin L, j ≠ k → (ε j) ^ 2 ≠ (ε k) ^ 2) :
    linksHam m U ε =
      (2 * (U : ℂ)) • ∑ j : Fin L,
        jordanSchwingerHom m (GaudinModel.gaudinOp 0 ((2 * (U : ℂ))⁻¹) (fun l ↦ (ε l : ℂ)) j) := by
  have hεC : ∀ j k : Fin L, j ≠ k → ((ε j : ℂ)) ^ 2 ≠ ((ε k : ℂ)) ^ 2 := fun j k hjk h ↦ by
    apply hε j k hjk
    exact_mod_cast h
  have hUC : (U : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU
  rw [← map_sum, GaudinModel.sum_gaudinOp 0 ((2 * (U : ℂ))⁻¹) (fun l ↦ (ε l : ℂ)) hεC,
    map_add, map_mul, map_ofNat, map_pow, map_sum]
  simp only [jordanSchwingerHom_sl2Z, map_sum, map_add, map_smul, jordanSchwingerHom_sl2Plus,
    jordanSchwingerHom_sl2Minus, mul_zero, zero_smul, zero_add]
  have hsumZ : ∑ j : Fin L, jsSpinZ m j =
      ((2 : ℂ)⁻¹) • (speciesANumberOp m - speciesBNumberOp m) := by
    simp only [jsSpinZ, ← Finset.smul_sum, Finset.sum_sub_distrib, speciesANumberOp,
      speciesBNumberOp]
  have htwo_mul : ∀ x : WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m), 2 * x = (2 : ℂ) • x :=
    fun x ↦ by rw [two_mul, two_smul]
  rw [hsumZ, smul_pow, sq ((2 : ℂ)⁻¹), htwo_mul, smul_smul, smul_add, smul_smul, Finset.smul_sum,
    linksHam]
  congr 1
  · congr 1
    field_simp
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [jsSpinPlus, jsSpinMinus, ← Finset.sum_add_distrib, smul_smul]
    congr 1
    field_simp [hUC]

end JordanSchwingerMap

/-! ### Proposition 1 (``), Remark 5, and Corollary 1 (``) -/

section YangBaxterAndCorollaries

/-- Algebraic transfer matrix $t(u) = \pi(\tau(u))$ (`main.tex` L338) at $\alpha = 0,
\beta = (2U)^{-1}$. Note that `GaudinModel.{laxT11,laxT22,transferMatrix}` and
`linksTransferMatrix` omit the central scalar term
$\sum_{j=1}^L \frac{u^2}{u^2 - \varepsilon_j^2} I$ present in `main.tex` L278–281, L308; this
shifts only the central scalar multiple of $1$ in the partial-fraction expansion while leaving all
Casimirs $C_j$, Gaudin operators $\mathcal{T}_j$, and commutators unchanged. -/
noncomputable def linksTransferMatrix {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (ε : Fin L → ℝ) (u : ℂ) :
    WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m) :=
  jordanSchwingerHom m
    (GaudinModel.transferMatrix 0 ((2 * (U : ℂ))⁻¹) (fun l ↦ (ε l : ℂ)) u)

/-- Definitional equality for `linksTransferMatrix`. -/
theorem linksTransferMatrix_def {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (ε : Fin L → ℝ) (u : ℂ) :
    linksTransferMatrix m U ε u = jordanSchwingerHom m
      (GaudinModel.transferMatrix 0 ((2 * (U : ℂ))⁻¹) (fun l ↦ (ε l : ℂ)) u) := by rfl

/-- Every image $\pi(\mathcal{T}_j)$ commutes with `linksHam m U ε` when $U \neq 0$ and
$\varepsilon_j^2 \neq \varepsilon_k^2$ ($j \neq k$). -/
theorem commute_linksHam_gaudinOp {L : ℕ} (m : Fin L → ℕ) {U : ℝ} (hU : U ≠ 0)
    (ε : Fin L → ℝ) (hε : ∀ j k : Fin L, j ≠ k → (ε j) ^ 2 ≠ (ε k) ^ 2) (k : Fin L) :
    Commute (linksHam m U ε)
      (jordanSchwingerHom m
        (GaudinModel.gaudinOp 0 ((2 * (U : ℂ))⁻¹) (fun l ↦ (ε l : ℂ)) k)) := by
  have hεC : ∀ a b : Fin L, a ≠ b → ((ε a : ℂ)) ^ 2 ≠ ((ε b : ℂ)) ^ 2 := fun a b hab h ↦
    hε a b hab (by exact_mod_cast h)
  rw [linksHam_eq_two_mul_U_sum_gaudinOp m hU ε hε]
  refine (Commute.sum_left _ _ _ fun j _ ↦ ?_).smul_left _
  exact (GaudinModel.commute_gaudinOp 0 ((2 * (U : ℂ))⁻¹) (fun l ↦ (ε l : ℂ)) hεC j k).map _

/-- Every local Casimir image $\pi(C_j)$ commutes with `linksHam m U ε` for all $U \in \mathbb{R}$
and $\varepsilon : \mathrm{Fin}\,L \to \mathbb{R}$. -/
theorem commute_linksHam_casimir {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (ε : Fin L → ℝ) (k : Fin L) :
    Commute (linksHam m U ε) (jordanSchwingerHom m (GaudinModel.casimir k)) := by
  have hcas_comm : ∀ x : GaudinModel.MultiSl2UEA ℂ (Fin L),
      Commute (jordanSchwingerHom m x) (jordanSchwingerHom m (GaudinModel.casimir k)) := fun x ↦
    (GaudinModel.commute_casimir k x).symm.map _
  have hNaNb : speciesANumberOp m - speciesBNumberOp m =
      (2 : ℂ) • ∑ j : Fin L, jordanSchwingerHom m (GaudinModel.sl2Z j) := by
    simp only [jordanSchwingerHom_sl2Z, jsSpinZ, ← Finset.smul_sum, Finset.sum_sub_distrib,
      speciesANumberOp, speciesBNumberOp, smul_smul,
      mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]
  have hhop_eq : ∀ j : Fin L,
      (∑ μ : Fin (m j),
        (bosonCreate (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩) +
          bosonCreate (Sum.inr ⟨j, μ⟩) * bosonAnnihilate (Sum.inl ⟨j, μ⟩))) =
        jordanSchwingerHom m (GaudinModel.sl2Plus j + GaudinModel.sl2Minus j) := fun j ↦ by
    rw [map_add, jordanSchwingerHom_sl2Plus, jordanSchwingerHom_sl2Minus, jsSpinPlus, jsSpinMinus,
      Finset.sum_add_distrib]
  rw [linksHam, hNaNb, ← map_sum]
  refine (((((hcas_comm _).smul_left (2 : ℂ)).pow_left 2)).smul_left _).add_left ?_
  refine Commute.sum_left _ _ _ fun j _ ↦ ?_
  rw [hhop_eq j]
  exact (hcas_comm _).smul_left _

/-- `[H, t(u)] = 0` for all $u \in \mathbb{C}$ away from the poles $u^2 = \varepsilon_j^2$. -/
theorem commute_linksHam_linksTransferMatrix {L : ℕ} (m : Fin L → ℕ) {U : ℝ} (hU : U ≠ 0)
    (ε : Fin L → ℝ) (hε : ∀ j k : Fin L, j ≠ k → (ε j) ^ 2 ≠ (ε k) ^ 2) {u : ℂ}
    (hu : ∀ j : Fin L, u ^ 2 ≠ ((ε j : ℂ)) ^ 2) :
    Commute (linksHam m U ε) (linksTransferMatrix m U ε u) := by
  have hεC : ∀ a b : Fin L, a ≠ b → ((ε a : ℂ)) ^ 2 ≠ ((ε b : ℂ)) ^ 2 := fun a b hab h ↦
    hε a b hab (by exact_mod_cast h)
  rw [linksTransferMatrix,
    GaudinModel.transferMatrix_eq_sum_gaudinOp 0 ((2 * (U : ℂ))⁻¹) (fun l ↦ (ε l : ℂ)) hεC hu,
    map_add, map_add, map_smul, map_one, map_sum, map_sum]
  have hc : ∀ (z : ℂ) (x : WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m)),
      Commute x (z • (1 : WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m))) := fun z x ↦ by
    rw [← Algebra.algebraMap_eq_smul_one]; exact Algebra.commute_algebraMap_right z x
  refine ((hc _ _).add_right (Commute.sum_right _ _ _ fun j _ ↦ ?_)).add_right
    (Commute.sum_right _ _ _ fun j _ ↦ ?_)
  · rw [map_smul]; exact (commute_linksHam_casimir m U ε j).smul_right _
  · rw [map_smul]; exact (commute_linksHam_gaudinOp m hU ε hε j).smul_right _

/-- `[t(u), t(v)] = 0` for all $u, v \in \mathbb{C}$ away from the poles $u^2 = \varepsilon_j^2$
and $v^2 = \varepsilon_j^2$. -/
theorem commute_linksTransferMatrix {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (ε : Fin L → ℝ)
    (hε : ∀ j k : Fin L, j ≠ k → (ε j) ^ 2 ≠ (ε k) ^ 2) {u v : ℂ}
    (hu : ∀ j : Fin L, u ^ 2 ≠ ((ε j : ℂ)) ^ 2) (hv : ∀ j : Fin L, v ^ 2 ≠ ((ε j : ℂ)) ^ 2) :
    Commute (linksTransferMatrix m U ε u) (linksTransferMatrix m U ε v) := by
  have hεC : ∀ a b : Fin L, a ≠ b → ((ε a : ℂ)) ^ 2 ≠ ((ε b : ℂ)) ^ 2 := fun a b hab h ↦
    hε a b hab (by exact_mod_cast h)
  exact (GaudinModel.commute_transferMatrix 0 ((2 * (U : ℂ))⁻¹)
    (fun l ↦ (ε l : ℂ)) hεC hu hv).map _

/-- Interacting Gaudin-transfer proof of Proposition 1 (``): when `linksHam m U ε` is a
bosonic Hamiltonian with $U \neq 0$ and $\varepsilon_j^2 \neq \varepsilon_k^2$ ($j \neq k$),
it is Yang–Baxter integrable via the regularized Gaudin transfer matrix. -/
theorem isYangBaxterIntegrable_linksHam_of_sq_ne {L : ℕ} (m : Fin L → ℕ) {U : ℝ} (hU : U ≠ 0)
    (ε : Fin L → ℝ) (hε : ∀ j k : Fin L, j ≠ k → (ε j) ^ 2 ≠ (ε k) ^ 2)
    (hH : IsBosonicHamiltonian (linksHam m U ε)) :
    IsYangBaxterIntegrable (linksHam m U ε) := by
  classical
  let H := linksHam m U ε
  let tRaw : ℂ → WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m) := fun u ↦
    if ∀ j : Fin L, u ^ 2 ≠ ((ε j : ℂ)) ^ 2 then linksTransferMatrix m U ε u else 0
  have hHtRaw : ∀ u : ℂ, Commute H (tRaw u) := by
    intro u; dsimp [tRaw]
    split_ifs with hu
    · exact commute_linksHam_linksTransferMatrix m hU ε hε hu
    · exact Commute.zero_right H
  have htRawComm : ∀ u v : ℂ, Commute (tRaw u) (tRaw v) := by
    intro u v; dsimp [tRaw]
    split_ifs with hu hv hv
    · exact commute_linksTransferMatrix m U ε hε hu hv
    · exact Commute.zero_right _
    · exact Commute.zero_left _
    · exact Commute.refl 0
  let γ : ℂ → ℂ := fun u ↦ if IsNontrivialPoly (H + tRaw u) then 1 else 2
  let tReg : ℂ → WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m) := fun u ↦ H + γ u • tRaw u
  have htReg_nt : ∀ u : ℂ, IsNontrivialPoly (tReg u) := by
    intro u; dsimp [tReg, γ]
    split_ifs with h1
    · simpa using h1
    · rw [isNontrivialPoly_iff]
      intro c₂ hc₂
      rw [isNontrivialPoly_iff, not_forall] at h1
      obtain ⟨c₁, hc₁⟩ := h1
      rw [not_ne_iff] at hc₁
      apply isNontrivialPoly_iff.mp (isBosonicHamiltonian_iff.mp hH).2 (2 * c₁ - c₂)
      have hH_eq :
          H = algebraMap ℂ (WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m)) (2 * c₁ - c₂) := by
        rw [map_sub, map_mul, map_ofNat, hc₁, hc₂, two_mul, two_smul]
        abel
      exact hH_eq.symm
  rw [isYangBaxterIntegrable_def]
  refine ⟨hH, tReg, htReg_nt, fun u ↦ (Commute.refl H).add_right ((hHtRaw u).smul_right _),
    fun u v ↦ ?_⟩
  dsimp [tReg]
  exact ((Commute.refl H).add_right ((hHtRaw v).smul_right _)).add_left
    (((hHtRaw u).symm.add_right ((htRawComm u v).smul_right _)).smul_left _)

/-- Mode equivalence identifying the $L = 1, m_0 = 1$ two-species mode space
`ModeIndex (![1] : Fin 1 → ℕ) ⊕ ModeIndex (![1] : Fin 1 → ℕ)` with `Fin 2`. -/
def dimerModeEquiv :
    (ModeIndex (![1] : Fin 1 → ℕ) ⊕ ModeIndex (![1] : Fin 1 → ℕ)) ≃ Fin 2 where
  toFun
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  invFun
    | ⟨0, _⟩ => Sum.inl ⟨0, ⟨0, by decide⟩⟩
    | ⟨_ + 1, _⟩ => Sum.inr ⟨0, ⟨0, by decide⟩⟩
  left_inv
    | Sum.inl ⟨⟨0, _⟩, ⟨0, _⟩⟩ => rfl
    | Sum.inr ⟨⟨0, _⟩, ⟨0, _⟩⟩ => rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

/-- **Remark 5 (`main.tex` L346–348)**: When $L = 1$ and $m_0 = 1$, under `dimerModeEquiv` and
$\varepsilon_0 = -2t$, `linksHam ![1] U ![-2 * t]` differs from the Bose–Hubbard dimer Hamiltonian
`boseHubbardHam 2 (le_refl 2) t (2 * U)` only by the central particle-number polynomial
$U(N^2 - 2N)$. -/
theorem weylRenameEquiv_linksHam_dimer (t U : ℝ) :
    boseHubbardHam 2 (le_refl 2) t (2 * U) =
      weylRenameEquiv dimerModeEquiv (linksHam (![1] : Fin 1 → ℕ) U ![-2 * t]) +
        (U : ℂ) • (WeylAlgebra.totalNumberOp ℂ (Fin 2) ^ 2 -
          (2 : ℂ) • WeylAlgebra.totalNumberOp ℂ (Fin 2)) := by
  have hren_create : ∀ s : ModeIndex (![1] : Fin 1 → ℕ) ⊕ ModeIndex (![1] : Fin 1 → ℕ),
      weylRenameEquiv dimerModeEquiv (bosonCreate s) = bosonCreate (dimerModeEquiv s) := fun s ↦ by
    simp [bosonCreate_def]
  have hren_ann : ∀ s : ModeIndex (![1] : Fin 1 → ℕ) ⊕ ModeIndex (![1] : Fin 1 → ℕ),
      weylRenameEquiv dimerModeEquiv (bosonAnnihilate s) = bosonAnnihilate (dimerModeEquiv s) :=
    fun s ↦ by simp [bosonAnnihilate_def]
  have hren_num : ∀ s : ModeIndex (![1] : Fin 1 → ℕ) ⊕ ModeIndex (![1] : Fin 1 → ℕ),
      weylRenameEquiv dimerModeEquiv (modeNumberOp s) = modeNumberOp (dimerModeEquiv s) :=
    fun s ↦ by simp [modeNumberOp_def]
  have hlinks :
      weylRenameEquiv dimerModeEquiv (linksHam (![1] : Fin 1 → ℕ) U ![-2 * t]) =
        (U : ℂ) • ((modeNumberOp (0 : Fin 2) - modeNumberOp 1) ^ 2) +
          (-(2 * t : ℂ)) • (bosonCreate (0 : Fin 2) * bosonAnnihilate 1 +
            bosonCreate 1 * bosonAnnihilate 0) := by
    have hsum1 : ∀ f : Fin ((![1] : Fin 1 → ℕ) 0) → WeylAlgebra ℂ
        (ModeIndex (![1] : Fin 1 → ℕ) ⊕ ModeIndex (![1] : Fin 1 → ℕ)),
        (∑ μ : Fin ((![1] : Fin 1 → ℕ) 0), f μ) = f ⟨0, by decide⟩ := fun f ↦
      Fin.sum_univ_one f
    have hinl : dimerModeEquiv (Sum.inl ⟨0, ⟨0, by decide⟩⟩) = 0 := rfl
    have hinr : dimerModeEquiv (Sum.inr ⟨0, ⟨0, by decide⟩⟩) = 1 := rfl
    have heps0 : (![-2 * t] : Fin 1 → ℝ) 0 = -2 * t := rfl
    rw [linksHam, speciesANumberOp, speciesBNumberOp]
    rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    rw [hsum1, hsum1, hsum1]
    rw [map_add, map_smul, map_pow, map_sub, hren_num, hren_num, map_smul, map_add, map_mul,
      map_mul, hren_create, hren_create, hren_ann, hren_ann]
    rw [hinl, hinr, heps0, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_mul]
  have hN_eq : WeylAlgebra.totalNumberOp ℂ (Fin 2) = modeNumberOp (0 : Fin 2) + modeNumberOp 1 := by
    rw [totalNumberOp_eq_sum_modeNumberOp, Fin.sum_univ_two]
  have hint0 : bosonCreate (0 : Fin 2) * bosonCreate 0 * bosonAnnihilate 0 * bosonAnnihilate 0 =
      modeNumberOp (0 : Fin 2) * modeNumberOp 0 - modeNumberOp 0 := by
    rw [modeNumberOp_def, bosonCreate_def, bosonAnnihilate_def]
    calc
      WeylAlgebra.X ℂ (0 : Fin 2) * WeylAlgebra.X ℂ 0 * WeylAlgebra.D ℂ 0 * WeylAlgebra.D ℂ 0
        = WeylAlgebra.X ℂ 0 * (WeylAlgebra.X ℂ 0 * WeylAlgebra.D ℂ 0) * WeylAlgebra.D ℂ 0 := by
            noncomm_ring
      _ = WeylAlgebra.X ℂ 0 * (WeylAlgebra.D ℂ 0 * WeylAlgebra.X ℂ 0 - 1) * WeylAlgebra.D ℂ 0 := by
            rw [WeylAlgebra.D_mul_X_self (0 : Fin 2)]; noncomm_ring
      _ = _ := by noncomm_ring
  have hint1 : bosonCreate (1 : Fin 2) * bosonCreate 1 * bosonAnnihilate 1 * bosonAnnihilate 1 =
      modeNumberOp (1 : Fin 2) * modeNumberOp 1 - modeNumberOp 1 := by
    rw [modeNumberOp_def, bosonCreate_def, bosonAnnihilate_def]
    calc
      WeylAlgebra.X ℂ (1 : Fin 2) * WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 1 * WeylAlgebra.D ℂ 1
        = WeylAlgebra.X ℂ 1 * (WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 1) * WeylAlgebra.D ℂ 1 := by
            noncomm_ring
      _ = WeylAlgebra.X ℂ 1 * (WeylAlgebra.D ℂ 1 * WeylAlgebra.X ℂ 1 - 1) * WeylAlgebra.D ℂ 1 := by
            rw [WeylAlgebra.D_mul_X_self (1 : Fin 2)]; noncomm_ring
      _ = _ := by noncomm_ring
  have hcomm01 : Commute (modeNumberOp (0 : Fin 2)) (modeNumberOp 1) := commute_modeNumberOp 0 1
  rw [boseHubbardHam_dimer_eq, hlinks, hN_eq, hint0, hint1,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hnum_id :
      ((2 : ℂ) * (U : ℂ)) •
          ((modeNumberOp (0 : Fin 2) * modeNumberOp 0 - modeNumberOp 0) +
            (modeNumberOp 1 * modeNumberOp 1 - modeNumberOp 1)) =
        (U : ℂ) • ((modeNumberOp 0 - modeNumberOp 1) ^ 2) +
          (U : ℂ) • ((modeNumberOp 0 + modeNumberOp 1) ^ 2 -
            (2 : ℂ) • (modeNumberOp 0 + modeNumberOp 1)) := by
    rw [← smul_add, mul_comm (2 : ℂ) (U : ℂ), mul_smul]
    congr 1
    rw [sq, sq, sub_mul, mul_sub, mul_sub, add_mul, mul_add, mul_add, hcomm01.eq, two_smul,
      two_smul]
    abel
  rw [hnum_id]
  abel

/-- **Corollary 1 (``)**: The $2L$-element conserved operator family
$\mathcal{C} = \{H = K_1, K_2, \dots, K_L, K_{L+1}, \dots, K_{2L}\}$ with
$K_j = \pi(\mathcal{T}_j)$ ($j = 2, \dots, L$) and $K_{L+j} = \pi(C_j)$ ($j = 1, \dots, L$). -/
noncomputable def linksConservedFamily {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (ε : Fin L → ℝ) :
    Fin (2 * L) → WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m) := fun idx ↦
  if idx.1 = 0 then
    linksHam m U ε
  else if hL : idx.1 < L then
    jordanSchwingerHom m
      (GaudinModel.gaudinOp 0 ((2 * (U : ℂ))⁻¹) (fun l ↦ (ε l : ℂ)) ⟨idx.1, hL⟩)
  else
    jordanSchwingerHom m
      (GaudinModel.casimir ⟨idx.1 - L, by omega⟩)

/-- Definitional equality for `linksConservedFamily`. -/
theorem linksConservedFamily_def {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (ε : Fin L → ℝ)
    (idx : Fin (2 * L)) :
    linksConservedFamily m U ε idx =
      if idx.1 = 0 then linksHam m U ε
      else if hL : idx.1 < L then
        jordanSchwingerHom m
          (GaudinModel.gaudinOp 0 ((2 * (U : ℂ))⁻¹) (fun l ↦ (ε l : ℂ)) ⟨idx.1, hL⟩)
      else jordanSchwingerHom m (GaudinModel.casimir ⟨idx.1 - L, by omega⟩) := by rfl

/-- All $2L$ operators in `linksConservedFamily` commute pairwise (`[K_a, K_b] = 0`). -/
theorem commute_linksConservedFamily {L : ℕ} (m : Fin L → ℕ) {U : ℝ} (hU : U ≠ 0)
    (ε : Fin L → ℝ) (hε : ∀ j k : Fin L, j ≠ k → (ε j) ^ 2 ≠ (ε k) ^ 2)
    (a b : Fin (2 * L)) :
    Commute (linksConservedFamily m U ε a) (linksConservedFamily m U ε b) := by
  have hεC : ∀ j k : Fin L, j ≠ k → ((ε j : ℂ)) ^ 2 ≠ ((ε k : ℂ)) ^ 2 := fun j k hjk h ↦
    hε j k hjk (by exact_mod_cast h)
  dsimp only [linksConservedFamily]
  split_ifs with ha0 haL hb0 hbL hb0 hbL hb0 hbL
  · exact Commute.refl _
  · exact commute_linksHam_gaudinOp m hU ε hε _
  · exact commute_linksHam_casimir m U ε _
  · exact (commute_linksHam_gaudinOp m hU ε hε _).symm
  · exact (GaudinModel.commute_gaudinOp 0 ((2 * (U : ℂ))⁻¹) (fun l ↦ (ε l : ℂ)) hεC _ _).map _
  · exact (GaudinModel.commute_casimir _ _).symm.map _
  · exact (commute_linksHam_casimir m U ε _).symm
  · exact (GaudinModel.commute_casimir _ _).map _
  · exact (GaudinModel.commute_casimir _ _).map _

private lemma pderiv_X_sq_complex {σ : Type*} [DecidableEq σ] (a b : σ) :
    MvPolynomial.pderiv a (MvPolynomial.X (R := ℂ) b ^ 2) =
      if a = b then (2 : ℂ) • MvPolynomial.X b else 0 := by
  rw [sq, MvPolynomial.pderiv_mul]
  rcases eq_or_ne a b with rfl | hab
  · simp [two_smul]
  · simp [MvPolynomial.pderiv_X_of_ne hab.symm, hab]

private lemma toPolyEnd_create_ann {σ : Type*} (a b : σ) (P : MvPolynomial σ ℂ) :
    WeylAlgebra.toPolynomialEndAlgHom ℂ σ (bosonCreate a * bosonAnnihilate b) P =
      MvPolynomial.X a * MvPolynomial.pderiv b P := by
  simp [bosonCreate_def, bosonAnnihilate_def, WeylAlgebra.toPolynomialEndAlgHom_X,
    WeylAlgebra.toPolynomialEndAlgHom_D, MvPolynomial.weylMulX_apply, MvPolynomial.weylPderiv_apply]

private lemma toPolyEnd_modeNumberOp {σ : Type*} (a : σ) (P : MvPolynomial σ ℂ) :
    WeylAlgebra.toPolynomialEndAlgHom ℂ σ (modeNumberOp a) P =
      MvPolynomial.X a * MvPolynomial.pderiv a P := by
  rw [modeNumberOp_def, ← bosonCreate_def, ← bosonAnnihilate_def, toPolyEnd_create_ann]

private lemma toPolyEnd_jsSpin_one {L : ℕ} (m : Fin L → ℕ) (k : Fin L) :
    WeylAlgebra.toPolynomialEndAlgHom ℂ (ModeIndex m ⊕ ModeIndex m) (jsSpinZ m k) 1 = 0 ∧
    WeylAlgebra.toPolynomialEndAlgHom ℂ (ModeIndex m ⊕ ModeIndex m) (jsSpinPlus m k) 1 = 0 ∧
    WeylAlgebra.toPolynomialEndAlgHom ℂ (ModeIndex m ⊕ ModeIndex m) (jsSpinMinus m k) 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [jsSpinZ, map_smul, map_sum, toPolyEnd_modeNumberOp]
  · rw [jsSpinPlus, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun μ _ ↦
      by rw [toPolyEnd_create_ann, MvPolynomial.pderiv_one, mul_zero]
  · rw [jsSpinMinus, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun μ _ ↦
      by rw [toPolyEnd_create_ann, MvPolynomial.pderiv_one, mul_zero]

private lemma toPolyEnd_jsSpin_X_sq {L : ℕ} (m : Fin L → ℕ) (hm : ∀ j, 1 ≤ m j) (j k : Fin L) :
    let p₀ : ModeIndex m := ⟨j, ⟨0, by have := hm j; omega⟩⟩
    let s₀ : ModeIndex m ⊕ ModeIndex m := Sum.inl p₀
    let s₁ : ModeIndex m ⊕ ModeIndex m := Sum.inr p₀
    WeylAlgebra.toPolynomialEndAlgHom ℂ (ModeIndex m ⊕ ModeIndex m) (jsSpinZ m k)
      (MvPolynomial.X s₀ ^ 2) = (if k = j then MvPolynomial.X s₀ ^ 2 else 0) ∧
    WeylAlgebra.toPolynomialEndAlgHom ℂ (ModeIndex m ⊕ ModeIndex m) (jsSpinPlus m k)
      (MvPolynomial.X s₀ ^ 2) = 0 ∧
    WeylAlgebra.toPolynomialEndAlgHom ℂ (ModeIndex m ⊕ ModeIndex m) (jsSpinMinus m k)
      (MvPolynomial.X s₀ ^ 2) = (if k = j then (2 : ℂ) • (MvPolynomial.X s₁ * MvPolynomial.X s₀)
        else 0) := by
  intro p₀ s₀ s₁
  refine ⟨?_, ?_, ?_⟩
  · rw [jsSpinZ, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
    simp_rw [map_sub, LinearMap.sub_apply, toPolyEnd_modeNumberOp, pderiv_X_sq_complex]
    by_cases hkj : k = j
    · subst hkj; simp only [↓reduceIte]
      rw [Finset.sum_eq_single ⟨0, by have := hm k; omega⟩]
      · simp only [s₀, p₀, ↓reduceIte]
        rw [ite_eq_right_iff.mpr (by simp), mul_zero, sub_zero, mul_smul_comm, smul_smul,
          inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul, sq]
      · intro μ _ hμ0
        have hne : (⟨k, μ⟩ : ModeIndex m) ≠ p₀ :=
          fun h ↦ hμ0 (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        have hnel : (Sum.inl ⟨k, μ⟩ : ModeIndex m ⊕ ModeIndex m) ≠ s₀ :=
          fun h ↦ hne (Sum.inl.inj h)
        simp [hnel, s₀]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hkj, ↓reduceIte]
      let σ := ModeIndex m ⊕ ModeIndex m
      have h0 : (∑ μ : Fin (m k),
          (MvPolynomial.X (R := ℂ) (Sum.inl ⟨k, μ⟩ : σ) *
              (if (Sum.inl ⟨k, μ⟩ : σ) = s₀ then (2 : ℂ) • MvPolynomial.X (R := ℂ) s₀ else 0) -
            MvPolynomial.X (R := ℂ) (Sum.inr ⟨k, μ⟩ : σ) *
              (if (Sum.inr ⟨k, μ⟩ : σ) = s₀ then
                (2 : ℂ) • MvPolynomial.X (R := ℂ) s₀ else 0))) =
          (0 : MvPolynomial σ ℂ) := by
        refine Finset.sum_eq_zero fun μ _ ↦ ?_
        have hne : (⟨k, μ⟩ : ModeIndex m) ≠ p₀ := fun h ↦ hkj (congrArg Sigma.fst h)
        have hnel : (Sum.inl ⟨k, μ⟩ : σ) ≠ s₀ := fun h ↦ hne (Sum.inl.inj h)
        have hner : (Sum.inr ⟨k, μ⟩ : σ) ≠ s₀ := by simp [s₀]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnel),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hner), mul_zero, mul_zero, sub_self]
      rw [h0, smul_zero]
  · rw [jsSpinPlus, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [toPolyEnd_create_ann, pderiv_X_sq_complex]
    simp [s₀]
  · rw [jsSpinMinus, map_sum, LinearMap.sum_apply]
    simp_rw [toPolyEnd_create_ann, pderiv_X_sq_complex]
    by_cases hkj : k = j
    · subst hkj; simp only [↓reduceIte]
      rw [Finset.sum_eq_single ⟨0, by have := hm k; omega⟩]
      · simp [s₀, s₁, p₀]
      · intro μ _ hμ0
        have hne : (⟨k, μ⟩ : ModeIndex m) ≠ p₀ :=
          fun h ↦ hμ0 (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        have hnel : (Sum.inl ⟨k, μ⟩ : ModeIndex m ⊕ ModeIndex m) ≠ s₀ :=
          fun h ↦ hne (Sum.inl.inj h)
        simp [hnel]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hkj, ↓reduceIte]
      refine Finset.sum_eq_zero fun μ _ ↦ ?_
      have hne : (⟨k, μ⟩ : ModeIndex m) ≠ p₀ := fun h ↦ hkj (congrArg Sigma.fst h)
      have hnel : (Sum.inl ⟨k, μ⟩ : ModeIndex m ⊕ ModeIndex m) ≠ s₀ :=
        fun h ↦ hne (Sum.inl.inj h)
      simp [hnel]

private lemma toPolyEnd_jsSpin_X {L : ℕ} (m : Fin L → ℕ) (hm : ∀ j, 1 ≤ m j) (j : Fin L) :
    let p₀ : ModeIndex m := ⟨j, ⟨0, by have := hm j; omega⟩⟩
    let s₀ : ModeIndex m ⊕ ModeIndex m := Sum.inl p₀
    let s₁ : ModeIndex m ⊕ ModeIndex m := Sum.inr p₀
    WeylAlgebra.toPolynomialEndAlgHom ℂ (ModeIndex m ⊕ ModeIndex m) (jsSpinZ m j)
      (MvPolynomial.X s₀) = ((2 : ℂ)⁻¹) • MvPolynomial.X s₀ ∧
    WeylAlgebra.toPolynomialEndAlgHom ℂ (ModeIndex m ⊕ ModeIndex m) (jsSpinPlus m j)
      (MvPolynomial.X s₀) = 0 ∧
    WeylAlgebra.toPolynomialEndAlgHom ℂ (ModeIndex m ⊕ ModeIndex m) (jsSpinMinus m j)
      (MvPolynomial.X s₀) = MvPolynomial.X s₁ ∧
    WeylAlgebra.toPolynomialEndAlgHom ℂ (ModeIndex m ⊕ ModeIndex m) (jsSpinPlus m j)
      (MvPolynomial.X s₁) = MvPolynomial.X s₀ := by
  intro p₀ s₀ s₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [jsSpinZ, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
    congr 1
    rw [Finset.sum_eq_single ⟨0, by have := hm j; omega⟩]
    · rw [map_sub, LinearMap.sub_apply, toPolyEnd_modeNumberOp, toPolyEnd_modeNumberOp,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by simp [s₀]),
        mul_one, mul_zero, sub_zero]
    · intro μ _ hμ0
      have hne : (⟨j, μ⟩ : ModeIndex m) ≠ p₀ :=
        fun h ↦ hμ0 (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      have hnel : (Sum.inl ⟨j, μ⟩ : ModeIndex m ⊕ ModeIndex m) ≠ s₀ := fun h ↦ hne (Sum.inl.inj h)
      rw [map_sub, LinearMap.sub_apply, toPolyEnd_modeNumberOp, toPolyEnd_modeNumberOp,
        MvPolynomial.pderiv_X_of_ne hnel.symm, MvPolynomial.pderiv_X_of_ne (by simp [s₀]),
        mul_zero, mul_zero, sub_self]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [jsSpinPlus, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [toPolyEnd_create_ann, MvPolynomial.pderiv_X_of_ne (by simp [s₀]), mul_zero]
  · rw [jsSpinMinus, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_eq_single ⟨0, by have := hm j; omega⟩]
    · rw [toPolyEnd_create_ann, MvPolynomial.pderiv_X_self, mul_one]
    · intro μ _ hμ0
      have hne : (⟨j, μ⟩ : ModeIndex m) ≠ p₀ :=
        fun h ↦ hμ0 (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      have hnel : (Sum.inl ⟨j, μ⟩ : ModeIndex m ⊕ ModeIndex m) ≠ s₀ := fun h ↦ hne (Sum.inl.inj h)
      rw [toPolyEnd_create_ann, MvPolynomial.pderiv_X_of_ne hnel.symm, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [jsSpinPlus, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_eq_single ⟨0, by have := hm j; omega⟩]
    · rw [toPolyEnd_create_ann, MvPolynomial.pderiv_X_self, mul_one]
    · intro μ _ hμ0
      have hne : (⟨j, μ⟩ : ModeIndex m) ≠ p₀ :=
        fun h ↦ hμ0 (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      have hner : (Sum.inr ⟨j, μ⟩ : ModeIndex m ⊕ ModeIndex m) ≠ s₁ := fun h ↦ hne (Sum.inr.inj h)
      rw [toPolyEnd_create_ann, MvPolynomial.pderiv_X_of_ne hner.symm, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Every Jordan–Schwinger Gaudin operator $\pi(\mathcal{T}_j)$ ($\alpha = 0$) is a nontrivial
polynomial element of `WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m)` when every $m_j \ge 1$. -/
theorem isNontrivialPoly_jordanSchwinger_gaudinOp {L : ℕ} (m : Fin L → ℕ)
    (hm : ∀ j, 1 ≤ m j) (β : ℂ) (εC : Fin L → ℂ) (j : Fin L) :
    IsNontrivialPoly
      (jordanSchwingerHom m (GaudinModel.gaudinOp 0 β εC j)) := by
  let σ := ModeIndex m ⊕ ModeIndex m
  let φ := WeylAlgebra.toPolynomialEndAlgHom ℂ σ
  let ψ : GaudinModel.MultiSl2UEA ℂ (Fin L) →ₐ[ℂ] Module.End ℂ (MvPolynomial σ ℂ) :=
    φ.comp (jordanSchwingerHom m)
  let p₀ : ModeIndex m := ⟨j, ⟨0, by have := hm j; omega⟩⟩
  let s₀ : σ := Sum.inl p₀
  let s₁ : σ := Sum.inr p₀
  have hψZ : ∀ k : Fin L, ψ (GaudinModel.sl2Z k) = φ (jsSpinZ m k) := fun k ↦ by
    rw [AlgHom.comp_apply, jordanSchwingerHom_sl2Z]
  have hψP : ∀ k : Fin L, ψ (GaudinModel.sl2Plus k) = φ (jsSpinPlus m k) := fun k ↦ by
    rw [AlgHom.comp_apply, jordanSchwingerHom_sl2Plus]
  have hψM : ∀ k : Fin L, ψ (GaudinModel.sl2Minus k) = φ (jsSpinMinus m k) := fun k ↦ by
    rw [AlgHom.comp_apply, jordanSchwingerHom_sl2Minus]
  have hgaud_op :
      ψ (GaudinModel.gaudinOp 0 β εC j) =
        (2 : Module.End ℂ (MvPolynomial σ ℂ)) * φ (jsSpinZ m j) ^ 2 +
          (β * εC j) • (φ (jsSpinPlus m j) + φ (jsSpinMinus m j)) +
          ∑ k ∈ Finset.univ.erase j, ψ (GaudinModel.gaudinTheta εC j k) := by
    rw [GaudinModel.gaudinOp_def, map_add, map_add, map_add, map_mul, map_ofNat, map_pow,
      map_smul, map_smul, map_add, map_sum, hψZ, hψP, hψM]
    simp only [mul_zero, zero_smul, add_zero]
  have htheta_op : ∀ k : Fin L,
      ψ (GaudinModel.gaudinTheta εC j k) =
        (4 * (εC j) ^ 2 / ((εC j) ^ 2 - (εC k) ^ 2)) • (φ (jsSpinZ m j) * φ (jsSpinZ m k)) +
          (2 * εC j * εC k / ((εC j) ^ 2 - (εC k) ^ 2)) •
            (φ (jsSpinPlus m j) * φ (jsSpinMinus m k) +
              φ (jsSpinMinus m j) * φ (jsSpinPlus m k)) := fun k ↦ by
    rw [GaudinModel.gaudinTheta_def, map_add, map_smul, map_smul, map_add,
      map_mul, map_mul, map_mul, hψZ j, hψZ k, hψP j, hψM k, hψM j, hψP k]
  rw [isNontrivialPoly_iff]
  intro c hc
  have hZ1 := fun k ↦ (toPolyEnd_jsSpin_one m k).1
  have hP1 := fun k ↦ (toPolyEnd_jsSpin_one m k).2.1
  have hM1 := fun k ↦ (toPolyEnd_jsSpin_one m k).2.2
  have hc0 : c = 0 := by
    have h1 := congrArg (fun w ↦ φ w 1) hc
    have hgaud1 : ψ (GaudinModel.gaudinOp 0 β εC j) 1 = 0 := by
      rw [hgaud_op, LinearMap.add_apply, LinearMap.add_apply, two_mul, LinearMap.add_apply, sq,
        mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply,
        hZ1 j, LinearMap.map_zero, add_zero, hP1 j, hM1 j, add_zero, smul_zero, add_zero,
        zero_add]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [htheta_op k, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
        hZ1 k, hM1 k, hP1 k, LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero,
        add_zero, smul_zero, smul_zero, add_zero]
    have hψeq : φ (jordanSchwingerHom m (GaudinModel.gaudinOp 0 β εC j)) =
        ψ (GaudinModel.gaudinOp 0 β εC j) := rfl
    rw [hψeq, hgaud1, AlgHom.map_algebraMap, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self] at h1
    have hc' := congrArg (fun p : MvPolynomial σ ℂ ↦ p.coeff 0) h1
    simpa [MvPolynomial.coeff_one] using hc'
  subst hc0
  rw [map_zero] at hc
  have hZX2 := fun k ↦ (toPolyEnd_jsSpin_X_sq m hm j k).1
  have hPX2 := fun k ↦ (toPolyEnd_jsSpin_X_sq m hm j k).2.1
  have hMX2 := fun k ↦ (toPolyEnd_jsSpin_X_sq m hm j k).2.2
  have hZX2_j : φ (jsSpinZ m j) (MvPolynomial.X s₀ ^ 2) = MvPolynomial.X s₀ ^ 2 := by
    simpa using hZX2 j
  have hMX2_j : φ (jsSpinMinus m j) (MvPolynomial.X s₀ ^ 2) =
      (2 : ℂ) • (MvPolynomial.X s₁ * MvPolynomial.X s₀) := by
    simpa using hMX2 j
  have hgaudX2 :
      ψ (GaudinModel.gaudinOp 0 β εC j) (MvPolynomial.X s₀ ^ 2) =
        (2 : ℂ) • (MvPolynomial.X s₀ ^ 2) +
          (β * εC j) • ((2 : ℂ) • (MvPolynomial.X s₁ * MvPolynomial.X s₀)) := by
    rw [hgaud_op, LinearMap.add_apply, LinearMap.add_apply, two_mul, LinearMap.add_apply, sq,
      mul_apply_eq_comp, hZX2_j, hZX2_j, two_smul, LinearMap.smul_apply, LinearMap.add_apply,
      hPX2 j, hMX2_j, zero_add, LinearMap.sum_apply]
    have htheta0 : ∑ k ∈ Finset.univ.erase j,
        ψ (GaudinModel.gaudinTheta εC j k) (MvPolynomial.X s₀ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hZX2_k : φ (jsSpinZ m k) (MvPolynomial.X s₀ ^ 2) = 0 := by
        simpa [φ, σ, p₀, s₀, hkj] using hZX2 k
      have hMX2_k : φ (jsSpinMinus m k) (MvPolynomial.X s₀ ^ 2) = 0 := by
        simpa [φ, σ, p₀, s₀, s₁, hkj] using hMX2 k
      rw [htheta_op k, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
        hZX2_k, hPX2 k, hMX2_k, LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero,
        add_zero, smul_zero, smul_zero, add_zero]
    rw [htheta0, add_zero]
  have h2 := congrArg (fun w ↦ (φ w (MvPolynomial.X s₀ ^ 2)).coeff (Finsupp.single s₀ 2)) hc
  have hψeq : φ (jordanSchwingerHom m (GaudinModel.gaudinOp 0 β εC j)) =
      ψ (GaudinModel.gaudinOp 0 β εC j) := rfl
  rw [map_zero, LinearMap.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
    Pi.zero_apply, hψeq, hgaudX2] at h2
  have hcoeff_s1s0 : (MvPolynomial.X s₁ * MvPolynomial.X s₀ : MvPolynomial σ ℂ).coeff
      (Finsupp.single s₀ 2) = 0 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.coeff_monomial]
    have hne : Finsupp.single s₁ (1 : ℕ) + Finsupp.single s₀ 1 ≠ Finsupp.single s₀ 2 := by
      intro h
      have hs1 := congrArg (· s₁) h
      simp at hs1
    simp [hne]
  have hcoeff_s02 : (MvPolynomial.X s₀ ^ 2 : MvPolynomial σ ℂ).coeff
      (Finsupp.single s₀ 2) = 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    simp
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    hcoeff_s02, hcoeff_s1s0, mul_one, mul_zero, mul_zero, add_zero] at h2
  norm_num at h2

/-- Every Jordan–Schwinger Casimir invariant $\pi(C_j)$ is a nontrivial polynomial element of
`WeylAlgebra ℂ (ModeIndex m ⊕ ModeIndex m)` when every $m_j \ge 1$. -/
theorem isNontrivialPoly_jordanSchwinger_casimir {L : ℕ} (m : Fin L → ℕ)
    (hm : ∀ j, 1 ≤ m j) (j : Fin L) :
    IsNontrivialPoly (jordanSchwingerHom m (GaudinModel.casimir j)) := by
  let σ := ModeIndex m ⊕ ModeIndex m
  let φ := WeylAlgebra.toPolynomialEndAlgHom ℂ σ
  let ψ : GaudinModel.MultiSl2UEA ℂ (Fin L) →ₐ[ℂ] Module.End ℂ (MvPolynomial σ ℂ) :=
    φ.comp (jordanSchwingerHom m)
  let p₀ : ModeIndex m := ⟨j, ⟨0, by have := hm j; omega⟩⟩
  let s₀ : σ := Sum.inl p₀
  let s₁ : σ := Sum.inr p₀
  have hψZ : ψ (GaudinModel.sl2Z j) = φ (jsSpinZ m j) := by
    rw [AlgHom.comp_apply, jordanSchwingerHom_sl2Z]
  have hψP : ψ (GaudinModel.sl2Plus j) = φ (jsSpinPlus m j) := by
    rw [AlgHom.comp_apply, jordanSchwingerHom_sl2Plus]
  have hψM : ψ (GaudinModel.sl2Minus j) = φ (jsSpinMinus m j) := by
    rw [AlgHom.comp_apply, jordanSchwingerHom_sl2Minus]
  have hcas_op :
      ψ (GaudinModel.casimir j) =
        (2 : Module.End ℂ (MvPolynomial σ ℂ)) * φ (jsSpinZ m j) ^ 2 +
          φ (jsSpinPlus m j) * φ (jsSpinMinus m j) +
          φ (jsSpinMinus m j) * φ (jsSpinPlus m j) := by
    rw [GaudinModel.casimir_def, map_add, map_add, map_mul, map_ofNat, map_pow, map_mul,
      map_mul, hψZ, hψP, hψM]
  rw [isNontrivialPoly_iff]
  intro c hc
  have hZ1 := (toPolyEnd_jsSpin_one m j).1
  have hP1 := (toPolyEnd_jsSpin_one m j).2.1
  have hM1 := (toPolyEnd_jsSpin_one m j).2.2
  have hc0 : c = 0 := by
    have h1 := congrArg (fun w ↦ φ w 1) hc
    have hcas1 : ψ (GaudinModel.casimir j) 1 = 0 := by
      rw [hcas_op, LinearMap.add_apply, LinearMap.add_apply, two_mul, LinearMap.add_apply, sq,
        mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, hZ1, hP1, hM1,
        LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_zero, add_zero, add_zero,
        add_zero]
    have hψeq : φ (jordanSchwingerHom m (GaudinModel.casimir j)) =
        ψ (GaudinModel.casimir j) := rfl
    rw [hψeq, hcas1, AlgHom.map_algebraMap, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self] at h1
    have hc' := congrArg (fun p : MvPolynomial σ ℂ ↦ p.coeff 0) h1
    simpa [MvPolynomial.coeff_one] using hc'
  subst hc0
  rw [map_zero] at hc
  obtain ⟨hZX, hPX, hMX, hPX1⟩ := toPolyEnd_jsSpin_X m hm j
  have hcasX : ψ (GaudinModel.casimir j) (MvPolynomial.X s₀) =
      ((2 : ℂ)⁻¹) • MvPolynomial.X s₀ + MvPolynomial.X s₀ := by
    rw [hcas_op, LinearMap.add_apply, LinearMap.add_apply, two_mul, LinearMap.add_apply, sq,
      mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
      hZX, map_smul, hZX, hMX, hPX1, hPX, LinearMap.map_zero, add_zero, smul_smul,
      ← two_smul ℂ, smul_smul]
    norm_num
    rfl
  have h2 := congrArg (fun w ↦ (φ w (MvPolynomial.X s₀)).coeff (Finsupp.single s₀ 1)) hc
  have hψeq : φ (jordanSchwingerHom m (GaudinModel.casimir j)) =
      ψ (GaudinModel.casimir j) := rfl
  have hcoeff_s0 : (MvPolynomial.X s₀ : MvPolynomial σ ℂ).coeff (Finsupp.single s₀ 1) = 1 := by
    rw [MvPolynomial.X, MvPolynomial.coeff_monomial]; simp
  rw [map_zero, LinearMap.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
    Pi.zero_apply, hψeq, hcasX, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    MvPolynomial.coeff_smul, smul_eq_mul, hcoeff_s0, mul_one] at h2
  norm_num at h2

/-- When $U \neq 0$, $m_j \ge 1$ for all $j$, and $\varepsilon_j^2 \neq \varepsilon_k^2$
($j \neq k$), every element of `linksConservedFamily` is a conserved operator of `linksHam`
(`IsConservedOperator`, Definition 2). -/
theorem isConservedOperator_linksConservedFamily {L : ℕ} (hL : 1 ≤ L) (m : Fin L → ℕ)
    (hm : ∀ j, 1 ≤ m j) {U : ℝ} (hU : U ≠ 0) (ε : Fin L → ℝ)
    (hε : ∀ j k : Fin L, j ≠ k → (ε j) ^ 2 ≠ (ε k) ^ 2) (a : Fin (2 * L)) :
    IsConservedOperator (linksHam m U ε) (linksConservedFamily m U ε a) := by
  have ⟨hH, _⟩ := isBosonicHamiltonian_and_dof_linksHam hL m hm U ε (Or.inl hU)
  have hcomm : Commute (linksHam m U ε) (linksConservedFamily m U ε a) := by
    have h0 : linksConservedFamily m U ε ⟨0, by omega⟩ = linksHam m U ε := by
      simp [linksConservedFamily]
    rw [← h0]
    exact commute_linksConservedFamily m hU ε hε ⟨0, by omega⟩ a
  rw [isConservedOperator_iff]
  refine ⟨?_, hcomm⟩
  dsimp only [linksConservedFamily]
  split_ifs with ha0 haL
  · exact (isBosonicHamiltonian_iff.mp hH).2
  · exact isNontrivialPoly_jordanSchwinger_gaudinOp m hm ((2 * (U : ℂ))⁻¹)
      (fun l ↦ (ε l : ℂ)) ⟨a.1, haL⟩
  · exact isNontrivialPoly_jordanSchwinger_casimir m hm ⟨a.1 - L, by omega⟩

end YangBaxterAndCorollaries

end Papers.arxiv_2105_02437
