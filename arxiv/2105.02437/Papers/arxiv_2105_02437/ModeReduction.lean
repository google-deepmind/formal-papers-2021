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

public import Papers.arxiv_2105_02437.JordanSchwinger

import Mathlib.Tactic.NoncommRing

/-!
# Section 3 (continued): Unitary Sign-Flip, Site Grouping, and General Proposition 1 (``)

This module proves the unitary sign-flip gauge equivalence, site-grouping equivalence for equal
$| \varepsilon_j |$, and the full unnarrowed **Proposition 1 (``)** for
`linksHam m U ε` across all $U \in \mathbb{R}$ and arbitrary real parameters
$\varepsilon : \mathrm{Fin}\,L \to \mathbb{R}$ with $U \neq 0 \lor \exists j, \varepsilon_j \neq 0$,
inside `namespace Papers.arxiv_2105_02437`:

* `isBosonicHamiltonian_linksHam`: sharp characterization under
  $U \neq 0 \lor \exists j, \varepsilon_j \neq 0$.
* `signFlipUnitary` and `linksHam_abs_eq_weylUnitaryAlgEquiv`: unitary sign-flip equivalence sending
  $\varepsilon_j \mapsto |\varepsilon_j|$.
* `exists_linksHam_grouped_of_nonneg` and `exists_linksHam_grouped_of_injective_ne_zero`: grouping
  repeated $|\varepsilon_j|$ into clusters with squared-distinct positive parameters (size 1 or 2
  when $\varepsilon$ is injective).
* **Proposition 1 (``, `isYangBaxterIntegrable_linksHam`)**: Yang–Baxter integrability
  on the full domain without $\varepsilon_j^2 \neq \varepsilon_k^2$ or
  $\forall j, \varepsilon_j \neq 0$.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2105_02437

section ModeReduction

private lemma modeNumberOp_mul_modeNumberOp' {σ : Type*} [DecidableEq σ] (x y : σ) :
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
for some $j$, `linksHam m U ε` is a bosonic Hamiltonian (`IsBosonicHamiltonian`, Definition 1). -/
theorem isBosonicHamiltonian_linksHam {L : ℕ} (hL : 1 ≤ L) (m : Fin L → ℕ)
    (hm : ∀ j, 1 ≤ m j) (U : ℝ) (ε : Fin L → ℝ) (hne : U ≠ 0 ∨ ∃ j, ε j ≠ 0) :
    IsBosonicHamiltonian (linksHam m U ε) := by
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
    rw [speciesANumberOp_def, Fintype.sum_sigma]
  have hNb_sigma : speciesBNumberOp m = ∑ p : ModeIndex m, modeNumberOp (Sum.inr p) := by
    rw [speciesBNumberOp_def, Fintype.sum_sigma]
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
  refine isBosonicHamiltonian_iff.mpr ⟨hsa, ?_⟩
  rcases hne with hU | ⟨j₀, hj₀⟩
  · let s : σ := Sum.inl ⟨⟨0, hL⟩, ⟨0, hm _⟩⟩
    apply isNontrivialPoly_of_pbw_coeff_ne_zero (p := (Finsupp.single s 2, Finsupp.single s 2))
      (fun h ↦ by simpa using congrArg (fun r : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ r.1 s) h)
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
      rw [modeNumberOp_mul_modeNumberOp', map_add, Finsupp.coe_add, Pi.add_apply]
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
      split_ifs with h1 h2 h2 <;> simp_all
    have hdiff_sq :
        ((WeylAlgebra.universalPbwBasis ℂ σ).repr ((speciesANumberOp m - speciesBNumberOp m) ^ 2))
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
          · subst hxs; simp [s]
          · simp [hxs]
        · intro y _ hys; simp [hys]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hinner]
      simp [Finset.sum_ite_eq']
    rw [linksHam_def, map_add, Finsupp.coe_add, Pi.add_apply, map_smul, Finsupp.coe_smul,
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
  · let μ₀ : Fin (m j₀) := ⟨0, hm j₀⟩
    let s : σ := Sum.inl ⟨j₀, μ₀⟩
    let s' : σ := Sum.inr ⟨j₀, μ₀⟩
    apply isNontrivialPoly_of_pbw_coeff_ne_zero (p := (Finsupp.single s 1, Finsupp.single s' 1))
      (fun h ↦ by simpa using congrArg (fun r : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ r.1 s) h)
    have hquad_pair : ∀ (x y : σ),
        ((WeylAlgebra.universalPbwBasis ℂ σ).repr (modeNumberOp x * modeNumberOp y))
          (Finsupp.single s 1, Finsupp.single s' 1) = 0 := by
      intro x y
      rw [modeNumberOp_mul_modeNumberOp', map_add, Finsupp.coe_add, Pi.add_apply]
      have h1 : ((WeylAlgebra.universalPbwBasis ℂ σ).repr
          (WeylAlgebra.universalPbwBasis ℂ σ
            (Finsupp.single x 1 + Finsupp.single y 1, Finsupp.single x 1 + Finsupp.single y 1)))
          (Finsupp.single s 1, Finsupp.single s' 1) = 0 := by
        rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne]
        intro h
        have hsne : s ≠ s' := by simp [s, s']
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
          have hsne : s ≠ s' := by simp [s, s']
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
    rw [linksHam_def, map_add, Finsupp.coe_add, Pi.add_apply, map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, hdiff0, mul_zero, zero_add, map_sum, hsum_eval]
    have hhop_eq : ∑ j : Fin L, (((WeylAlgebra.universalPbwBasis ℂ σ).repr ((ε j : ℂ) •
        ∑ μ : Fin (m j),
          (bosonCreate (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩) +
            bosonCreate (Sum.inr ⟨j, μ⟩) * bosonAnnihilate (Sum.inl ⟨j, μ⟩))))
        (Finsupp.single s 1, Finsupp.single s' 1)) = (ε j₀ : ℂ) := by
      simp_rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_sum, hsum_eval,
        map_add, Finsupp.coe_add, Pi.add_apply, hpair_coeff]
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single μ₀]
        · simp [s, s']
        · intro μ _ hμ
          have hne_m : (⟨j₀, μ⟩ : ModeIndex m) ≠ ⟨j₀, μ₀⟩ := fun h ↦
            hμ (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
          have hne_l : (Sum.inl ⟨j₀, μ⟩ : σ) ≠ s := fun h ↦ hne_m (Sum.inl.inj h)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne_l), ite_eq_right_iff.mpr (by simp),
            add_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro j _ hj
        have h0 : ∑ μ : Fin (m j),
            ((if (Sum.inl (⟨j, μ⟩ : ModeIndex m) : σ) = s ∧
                (Sum.inr (⟨j, μ⟩ : ModeIndex m) : σ) = s' then (1 : ℂ) else 0) +
             (if (Sum.inr (⟨j, μ⟩ : ModeIndex m) : σ) = s ∧
                (Sum.inl (⟨j, μ⟩ : ModeIndex m) : σ) = s' then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun μ _ ↦ by
            have hne_m : (⟨j, μ⟩ : ModeIndex m) ≠ ⟨j₀, μ₀⟩ := fun h ↦ hj (congrArg Sigma.fst h)
            have hne_l : (Sum.inl ⟨j, μ⟩ : σ) ≠ s := fun h ↦ hne_m (Sum.inl.inj h)
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne_l), ite_eq_right_iff.mpr (by simp),
              add_zero]
        rw [h0, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hhop_eq]
    exact Complex.ofReal_ne_zero.mpr hj₀

/-- Block-diagonal unitary matrix property for `Matrix.fromBlocks U₁ 0 0 U₂`. -/
theorem fromBlocks_unitary {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {U₁ U₂ : Matrix α β ℂ}
    (hU₁₁ : U₁ᴴ * U₁ = 1) (hU₁₂ : U₁ * U₁ᴴ = 1)
    (hU₂₁ : U₂ᴴ * U₂ = 1) (hU₂₂ : U₂ * U₂ᴴ = 1) :
    (Matrix.fromBlocks U₁ 0 0 U₂)ᴴ * Matrix.fromBlocks U₁ 0 0 U₂ = 1 ∧
      Matrix.fromBlocks U₁ 0 0 U₂ * (Matrix.fromBlocks U₁ 0 0 U₂)ᴴ = 1 := by
  refine ⟨?_, ?_⟩ <;>
  · rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp [hU₁₁, hU₁₂, hU₂₁, hU₂₂, ← Matrix.fromBlocks_one]

private lemma unitary_mode_sum_preserved {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq σ]
    (U : Matrix σ τ ℂ) (hUU : U * Uᴴ = 1) (f g : σ → WeylAlgebra ℂ (σ ⊕ σ)) :
    (∑ j : τ, (∑ i₁ : σ, U i₁ j • f i₁) * (∑ i₂ : σ, star (U i₂ j) • g i₂)) =
      ∑ i : σ, f i * g i := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]
  rw [Finset.sum_eq_single i₁]
  · have h1 : (∑ j : τ, U i₁ j * star (U i₁ j)) = (U * Uᴴ) i₁ i₁ := by rw [Matrix.mul_apply]; rfl
    rw [h1, hUU, Matrix.one_apply_eq, one_smul]
  · intro i₂ _ hi₂
    have h0 : (∑ j : τ, U i₁ j * star (U i₂ j)) = (U * Uᴴ) i₁ i₂ := by rw [Matrix.mul_apply]; rfl
    rw [h0, hUU, Matrix.one_apply_ne hi₂.symm, zero_smul]
  · intro hi₁; exact absurd (Finset.mem_univ i₁) hi₁

/-- Action of block-diagonal unitary Bogoliubov equivalence on creators, annihilators, and the two
species total number operators. -/
theorem weylUnitaryAlgEquiv_fromBlocks_sum_raw {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ] {U₁ U₂ : Matrix σ τ ℂ}
    (hU₁₁ : U₁ᴴ * U₁ = 1) (hU₁₂ : U₁ * U₁ᴴ = 1)
    (hU₂₁ : U₂ᴴ * U₂ = 1) (hU₂₂ : U₂ * U₂ᴴ = 1) :
    let U := Matrix.fromBlocks U₁ 0 0 U₂
    have hU := fromBlocks_unitary hU₁₁ hU₁₂ hU₂₁ hU₂₂
    let φ := WeylAlgebra.weylUnitaryAlgEquiv U hU.1 hU.2
    (∀ j : τ, φ (bosonCreate (Sum.inl j)) = ∑ i : σ, U₁ i j • bosonCreate (Sum.inl i)) ∧
    (∀ j : τ, φ (bosonAnnihilate (Sum.inl j)) =
      ∑ i : σ, star (U₁ i j) • bosonAnnihilate (Sum.inl i)) ∧
    (∀ j : τ, φ (bosonCreate (Sum.inr j)) = ∑ i : σ, U₂ i j • bosonCreate (Sum.inr i)) ∧
    (∀ j : τ, φ (bosonAnnihilate (Sum.inr j)) =
      ∑ i : σ, star (U₂ i j) • bosonAnnihilate (Sum.inr i)) ∧
    φ (∑ j : τ, modeNumberOp (Sum.inl j)) = ∑ i : σ, modeNumberOp (Sum.inl i) ∧
    φ (∑ j : τ, modeNumberOp (Sum.inr j)) = ∑ i : σ, modeNumberOp (Sum.inr i) := by
  intro U hU φ
  have hX_inl : ∀ j, φ (bosonCreate (Sum.inl j)) = ∑ i, U₁ i j • bosonCreate (Sum.inl i) :=
    fun j ↦ by
      rw [bosonCreate_def, WeylAlgebra.weylUnitaryAlgEquiv_X, Fintype.sum_sum_type]
      simp [U, bosonCreate_def]
  have hD_inl : ∀ j, φ (bosonAnnihilate (Sum.inl j)) =
      ∑ i, star (U₁ i j) • bosonAnnihilate (Sum.inl i) := fun j ↦ by
    rw [bosonAnnihilate_def, WeylAlgebra.weylUnitaryAlgEquiv_D, Fintype.sum_sum_type]
    simp [U, bosonAnnihilate_def]
  have hX_inr : ∀ j, φ (bosonCreate (Sum.inr j)) = ∑ i, U₂ i j • bosonCreate (Sum.inr i) :=
    fun j ↦ by
      rw [bosonCreate_def, WeylAlgebra.weylUnitaryAlgEquiv_X, Fintype.sum_sum_type]
      simp [U, bosonCreate_def]
  have hD_inr : ∀ j, φ (bosonAnnihilate (Sum.inr j)) =
      ∑ i, star (U₂ i j) • bosonAnnihilate (Sum.inr i) := fun j ↦ by
    rw [bosonAnnihilate_def, WeylAlgebra.weylUnitaryAlgEquiv_D, Fintype.sum_sum_type]
    simp [U, bosonAnnihilate_def]
  refine ⟨hX_inl, hD_inl, hX_inr, hD_inr, ?_, ?_⟩
  · rw [map_sum]
    simp_rw [modeNumberOp_def, ← bosonCreate_def, ← bosonAnnihilate_def, map_mul, hX_inl, hD_inl]
    exact unitary_mode_sum_preserved U₁ hU₁₂ _ _
  · rw [map_sum]
    simp_rw [modeNumberOp_def, ← bosonCreate_def, ← bosonAnnihilate_def, map_mul, hX_inr, hD_inr]
    exact unitary_mode_sum_preserved U₂ hU₂₂ _ _

/-- Diagonal sign-flip unitary matrix flipping $a_{(j,\nu)} \mapsto -a_{(j,\nu)}$ whenever
$\varepsilon_j < 0$ while keeping all $b$-modes fixed. -/
noncomputable def signFlipUnitary {L : ℕ} (m : Fin L → ℕ) (ε : Fin L → ℝ) :
    Matrix (ModeIndex m ⊕ ModeIndex m) (ModeIndex m ⊕ ModeIndex m) ℂ :=
  Matrix.fromBlocks
    (Matrix.diagonal fun p : ModeIndex m ↦ if ε p.1 < 0 then (-1 : ℂ) else 1) 0 0 1

/-- Definitional equality for `signFlipUnitary`. -/
theorem signFlipUnitary_def {L : ℕ} (m : Fin L → ℕ) (ε : Fin L → ℝ) :
    signFlipUnitary m ε = Matrix.fromBlocks
      (Matrix.diagonal fun p : ModeIndex m ↦ if ε p.1 < 0 then (-1 : ℂ) else 1) 0 0 1 := by rfl

private lemma diag_sign_unitary {α : Type*} [Fintype α] [DecidableEq α] (s : α → ℂ)
    (hs : ∀ a, s a = 1 ∨ s a = -1) :
    (Matrix.diagonal s)ᴴ * Matrix.diagonal s = 1 ∧
      Matrix.diagonal s * (Matrix.diagonal s)ᴴ = 1 := by
  refine ⟨?_, ?_⟩ <;>
  · ext p q; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    rcases eq_or_ne p q with rfl | hpq
    · rw [Matrix.one_apply_eq, Finset.sum_eq_single p]
      · rcases hs p with h | h <;> simp [h]
      · intro k _ hk; split_ifs <;> simp_all
      · intro hp; exact absurd (Finset.mem_univ p) hp
    · rw [Matrix.one_apply_ne hpq]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs <;> simp_all

/-- `signFlipUnitary m ε` satisfies `Wᴴ * W = 1`. -/
theorem signFlipUnitary_conjTranspose_mul_self {L : ℕ} (m : Fin L → ℕ) (ε : Fin L → ℝ) :
    (signFlipUnitary m ε)ᴴ * signFlipUnitary m ε = 1 :=
  have hD := diag_sign_unitary (fun p : ModeIndex m ↦ if ε p.1 < 0 then (-1 : ℂ) else 1)
    fun p ↦ by split_ifs <;> simp
  (fromBlocks_unitary hD.1 hD.2 (by simp) (by simp)).1

/-- `signFlipUnitary m ε` satisfies `W * Wᴴ = 1`. -/
theorem signFlipUnitary_mul_conjTranspose_self {L : ℕ} (m : Fin L → ℕ) (ε : Fin L → ℝ) :
    signFlipUnitary m ε * (signFlipUnitary m ε)ᴴ = 1 :=
  have hD := diag_sign_unitary (fun p : ModeIndex m ↦ if ε p.1 < 0 then (-1 : ℂ) else 1)
    fun p ↦ by split_ifs <;> simp
  (fromBlocks_unitary hD.1 hD.2 (by simp) (by simp)).2

/-- Unitary eigenvalue-sign gauge-flip equivalence: flipping $a_{(j,\nu)} \mapsto -a_{(j,\nu)}$
for all sites with $\varepsilon_j < 0$ preserves $N_a, N_b$ and replaces $\varepsilon_j$ by
$|\varepsilon_j|$ in `linksHam`. -/
theorem linksHam_abs_eq_weylUnitaryAlgEquiv {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (ε : Fin L → ℝ) :
    linksHam m U (fun j ↦ |ε j|) =
      WeylAlgebra.weylUnitaryAlgEquiv (signFlipUnitary m ε)
        (signFlipUnitary_conjTranspose_mul_self m ε)
        (signFlipUnitary_mul_conjTranspose_self m ε) (linksHam m U ε) := by
  let s : ModeIndex m → ℂ := fun p ↦ if ε p.1 < 0 then (-1 : ℂ) else 1
  have hD := diag_sign_unitary s fun p ↦ by dsimp [s]; split_ifs <;> simp
  obtain ⟨hX_inl, hD_inl, hX_inr, hD_inr, hC, hD'⟩ :=
    weylUnitaryAlgEquiv_fromBlocks_sum_raw (U₂ := (1 : Matrix (ModeIndex m) (ModeIndex m) ℂ))
      hD.1 hD.2 (by simp) (by simp)
  let φ := WeylAlgebra.weylUnitaryAlgEquiv (signFlipUnitary m ε)
    (signFlipUnitary_conjTranspose_mul_self m ε) (signFlipUnitary_mul_conjTranspose_self m ε)
  have hφ_eq : ∀ w, φ w = WeylAlgebra.weylUnitaryAlgEquiv
      (Matrix.fromBlocks (Matrix.diagonal s) 0 0 (1 : Matrix (ModeIndex m) (ModeIndex m) ℂ))
      (fromBlocks_unitary hD.1 hD.2 (by simp) (by simp)).1
      (fromBlocks_unitary hD.1 hD.2 (by simp) (by simp)).2 w := fun _ ↦ rfl
  have hNa : φ (speciesANumberOp m) = speciesANumberOp m := by
    rw [hφ_eq, speciesANumberOp_def,
      ← Fintype.sum_sigma (f := fun p : ModeIndex m ↦ modeNumberOp (Sum.inl p))]
    exact hC
  have hNb : φ (speciesBNumberOp m) = speciesBNumberOp m := by
    rw [hφ_eq, speciesBNumberOp_def,
      ← Fintype.sum_sigma (f := fun p : ModeIndex m ↦ modeNumberOp (Sum.inr p))]
    exact hD'
  change _ = φ _
  rw [linksHam_def, linksHam_def, map_add, map_smul, map_pow, map_sub, hNa, hNb]; congr 1
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner : ∀ μ : Fin (m j),
      φ (bosonCreate (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩) +
          bosonCreate (Sum.inr ⟨j, μ⟩) * bosonAnnihilate (Sum.inl ⟨j, μ⟩)) =
      s ⟨j, μ⟩ • (bosonCreate (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩) +
        bosonCreate (Sum.inr ⟨j, μ⟩) * bosonAnnihilate (Sum.inl ⟨j, μ⟩)) := fun μ ↦ by
    rw [map_add, map_mul, map_mul]
    simp_rw [hφ_eq]
    rw [hX_inl ⟨j, μ⟩, hD_inr ⟨j, μ⟩, hX_inr ⟨j, μ⟩, hD_inl ⟨j, μ⟩]
    simp only [Matrix.diagonal_apply, Matrix.one_apply, apply_ite star, star_one, star_zero,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hstar : star (s ⟨j, μ⟩) = s ⟨j, μ⟩ := by dsimp [s]; split_ifs <;> simp
    rw [hstar, smul_add, smul_mul_assoc, mul_smul_comm]
  rw [map_smul, map_sum]
  by_cases hj : ε j < 0
  · have hinner_neg : ∀ μ : Fin (m j),
        φ (bosonCreate (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩) +
            bosonCreate (Sum.inr ⟨j, μ⟩) * bosonAnnihilate (Sum.inl ⟨j, μ⟩)) =
        -(bosonCreate (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩) +
            bosonCreate (Sum.inr ⟨j, μ⟩) * bosonAnnihilate (Sum.inl ⟨j, μ⟩)) := fun μ ↦ by
      rw [hinner μ]; simp [s, hj, add_comm]
    simp_rw [hinner_neg, Finset.sum_neg_distrib, smul_neg, ← neg_smul, abs_of_neg hj,
      Complex.ofReal_neg]
  · have hinner_pos : ∀ μ : Fin (m j),
        φ (bosonCreate (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩) +
            bosonCreate (Sum.inr ⟨j, μ⟩) * bosonAnnihilate (Sum.inl ⟨j, μ⟩)) =
        bosonCreate (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩) +
          bosonCreate (Sum.inr ⟨j, μ⟩) * bosonAnnihilate (Sum.inl ⟨j, μ⟩) := fun μ ↦ by
      rw [hinner μ]; simp [s, hj]
    simp_rw [hinner_pos, abs_of_nonneg (not_lt.mp hj)]

private lemma weylRenameEquiv_linksHam_of_equiv {L L₀ : ℕ} {m : Fin L → ℕ} {m₀ : Fin L₀ → ℕ}
    (U : ℝ) {ε : Fin L → ℝ} {ε₀ : Fin L₀ → ℝ} (φ : ModeIndex m ≃ ModeIndex m₀)
    (hε : ∀ p : ModeIndex m, ε p.1 = ε₀ (φ p).1) :
    weylRenameEquiv (Equiv.sumCongr φ φ) (linksHam m U ε) = linksHam m₀ U ε₀ := by
  let e := Equiv.sumCongr φ φ
  have hren_A : weylRenameEquiv e (speciesANumberOp m) = speciesANumberOp m₀ := by
    rw [speciesANumberOp_def, speciesANumberOp_def,
      ← Fintype.sum_sigma (f := fun p : ModeIndex m ↦ modeNumberOp (Sum.inl p)),
      ← Fintype.sum_sigma (f := fun p : ModeIndex m₀ ↦ modeNumberOp (Sum.inl p)), map_sum]
    have hpt : ∀ q : ModeIndex m, weylRenameEquiv e (modeNumberOp (Sum.inl q)) =
        modeNumberOp (Sum.inl (φ q)) := fun q ↦ by
      simp [modeNumberOp_def, weylRenameEquiv_X, weylRenameEquiv_D, e]
    simp_rw [hpt]
    exact Equiv.sum_comp φ fun q ↦ modeNumberOp (Sum.inl q)
  have hren_B : weylRenameEquiv e (speciesBNumberOp m) = speciesBNumberOp m₀ := by
    rw [speciesBNumberOp_def, speciesBNumberOp_def,
      ← Fintype.sum_sigma (f := fun p : ModeIndex m ↦ modeNumberOp (Sum.inr p)),
      ← Fintype.sum_sigma (f := fun p : ModeIndex m₀ ↦ modeNumberOp (Sum.inr p)), map_sum]
    have hpt : ∀ q : ModeIndex m, weylRenameEquiv e (modeNumberOp (Sum.inr q)) =
        modeNumberOp (Sum.inr (φ q)) := fun q ↦ by
      simp [modeNumberOp_def, weylRenameEquiv_X, weylRenameEquiv_D, e]
    simp_rw [hpt]
    exact Equiv.sum_comp φ fun q ↦ modeNumberOp (Sum.inr q)
  have hren_hop : weylRenameEquiv e (∑ j : Fin L, (ε j : ℂ) • ∑ μ : Fin (m j),
      (bosonCreate (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩) +
        bosonCreate (Sum.inr ⟨j, μ⟩) * bosonAnnihilate (Sum.inl ⟨j, μ⟩))) =
      ∑ j : Fin L₀, (ε₀ j : ℂ) • ∑ μ : Fin (m₀ j),
        (bosonCreate (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩) +
          bosonCreate (Sum.inr ⟨j, μ⟩) * bosonAnnihilate (Sum.inl ⟨j, μ⟩)) := by
    have hL : (∑ j : Fin L, (ε j : ℂ) • ∑ μ : Fin (m j),
        (bosonCreate (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩) +
          bosonCreate (Sum.inr ⟨j, μ⟩) * bosonAnnihilate (Sum.inl ⟨j, μ⟩))) =
        ∑ p : ModeIndex m, (ε p.1 : ℂ) •
          (bosonCreate (Sum.inl p) * bosonAnnihilate (Sum.inr p) +
            bosonCreate (Sum.inr p) * bosonAnnihilate (Sum.inl p)) := by
      rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.smul_sum]
    have hR : (∑ j : Fin L₀, (ε₀ j : ℂ) • ∑ μ : Fin (m₀ j),
        (bosonCreate (Sum.inl ⟨j, μ⟩) * bosonAnnihilate (Sum.inr ⟨j, μ⟩) +
          bosonCreate (Sum.inr ⟨j, μ⟩) * bosonAnnihilate (Sum.inl ⟨j, μ⟩))) =
        ∑ p : ModeIndex m₀, (ε₀ p.1 : ℂ) •
          (bosonCreate (Sum.inl p) * bosonAnnihilate (Sum.inr p) +
            bosonCreate (Sum.inr p) * bosonAnnihilate (Sum.inl p)) := by
      rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.smul_sum]
    rw [hL, hR, map_sum]
    have hpt : ∀ p : ModeIndex m, weylRenameEquiv e ((ε p.1 : ℂ) •
        (bosonCreate (Sum.inl p) * bosonAnnihilate (Sum.inr p) +
          bosonCreate (Sum.inr p) * bosonAnnihilate (Sum.inl p))) =
        (ε₀ (φ p).1 : ℂ) • (bosonCreate (Sum.inl (φ p)) * bosonAnnihilate (Sum.inr (φ p)) +
          bosonCreate (Sum.inr (φ p)) * bosonAnnihilate (Sum.inl (φ p))) := fun p ↦ by
      rw [map_smul, map_add, map_mul, map_mul, hε p]
      simp [bosonCreate_def, bosonAnnihilate_def, e]
    simp_rw [hpt]
    exact Equiv.sum_comp φ fun q ↦ (ε₀ q.1 : ℂ) •
      (bosonCreate (Sum.inl q) * bosonAnnihilate (Sum.inr q) +
        bosonCreate (Sum.inr q) * bosonAnnihilate (Sum.inl q))
  rw [linksHam_def, linksHam_def, map_add, map_smul, map_pow, map_sub, hren_A, hren_B, hren_hop]

private lemma sigma_fin_ext {L : ℕ} {m : Fin L → ℕ} {j₁ j₂ : Fin L} {μ₁ : Fin (m j₁)}
    {μ₂ : Fin (m j₂)} (hj : j₁ = j₂) (hval : μ₁.1 = μ₂.1) :
    (⟨j₁, μ₁⟩ : ModeIndex m) = ⟨j₂, μ₂⟩ := by subst hj; congr 1; exact Fin.ext hval

/-- Grouping modes with equal nonnegative coupling $|\varepsilon_j|$ produces an equivalent
`linksHam` with pairwise distinct squares $\varepsilon'_a{}^2 \neq \varepsilon'_b{}^2$. -/
theorem exists_linksHam_grouped_of_nonneg {L₀ : ℕ} (hL₀ : 1 ≤ L₀) (m₀ : Fin L₀ → ℕ)
    (hm₀ : ∀ j, 1 ≤ m₀ j) (U : ℝ) (ε₀ : Fin L₀ → ℝ) (hε₀ : ∀ j, 0 ≤ ε₀ j) :
    ∃ (L : ℕ) (_ : 1 ≤ L) (m : Fin L → ℕ) (_ : ∀ j, 1 ≤ m j) (ε : Fin L → ℝ)
      (_ : ∀ j k, j ≠ k → (ε j) ^ 2 ≠ (ε k) ^ 2)
      (e : (ModeIndex m ⊕ ModeIndex m) ≃ (ModeIndex m₀ ⊕ ModeIndex m₀)),
      weylRenameEquiv e (linksHam m U ε) = linksHam m₀ U ε₀ := by
  classical
  let vals : Finset ℝ := Finset.univ.image ε₀
  have hvals_ne : vals.Nonempty := ⟨ε₀ ⟨0, hL₀⟩, Finset.mem_image_of_mem ε₀ (Finset.mem_univ _)⟩
  let L := vals.card
  let eVals : Fin L ≃ ↥vals := vals.equivFin.symm
  let ε : Fin L → ℝ := fun j ↦ (eVals j).1
  have hε_nonneg : ∀ j : Fin L, 0 ≤ ε j := fun j ↦ by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (eVals j).2; dsimp [ε]; rw [← hk]; exact hε₀ k
  have hε_sq : ∀ j k : Fin L, j ≠ k → (ε j) ^ 2 ≠ (ε k) ^ 2 := fun j k hjk hsq ↦
    hjk (eVals.injective (Subtype.ext ((sq_eq_sq₀ (hε_nonneg j) (hε_nonneg k)).mp hsq)))
  let fiber (j : Fin L) := {p : ModeIndex m₀ // ε₀ p.1 = ε j}
  have hfiber_ne : ∀ j : Fin L, Nonempty (fiber j) := fun j ↦ by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (eVals j).2; exact ⟨⟨⟨k, ⟨0, hm₀ k⟩⟩, hk⟩⟩
  let m : Fin L → ℕ := fun j ↦ Fintype.card (fiber j)
  let eFiber (j : Fin L) : Fin (m j) ≃ fiber j := (Fintype.equivFin (fiber j)).symm
  let φ : ModeIndex m ≃ ModeIndex m₀ :=
    { toFun := fun ⟨j, μ⟩ ↦ (eFiber j μ).1
      invFun := fun p ↦
        let j := eVals.symm ⟨ε₀ p.1, Finset.mem_image_of_mem ε₀ (Finset.mem_univ _)⟩
        ⟨j, (eFiber j).symm ⟨p, by simp [j, ε]⟩⟩
      left_inv := fun ⟨j, μ⟩ ↦ by
        let j' := eVals.symm ⟨ε₀ (eFiber j μ).1.1, Finset.mem_image_of_mem ε₀ (Finset.mem_univ _)⟩
        have hj : j' = j := eVals.symm_apply_eq.mpr (Subtype.ext (eFiber j μ).2)
        have hsub : ∀ (a b : Fin L) (hab : a = b) (p : fiber a) (q : fiber b) (hpq : p.1 = q.1),
            ((eFiber a).symm p).1 = ((eFiber b).symm q).1 := fun a b hab p q hpq ↦ by
          subst hab; congr 2; exact Subtype.ext hpq
        exact sigma_fin_ext hj
          (by calc ((eFiber j').symm ⟨(eFiber j μ).1, by simp [j', ε]⟩).1
              = ((eFiber j).symm (eFiber j μ)).1 := hsub j' j hj _ _ rfl
            _ = μ.1 := by simp)
      right_inv := fun p ↦ by simp }
  exact ⟨L, Finset.Nonempty.card_pos hvals_ne, m, fun j ↦ Fintype.card_pos_iff.mpr (hfiber_ne j),
    ε, hε_sq, Equiv.sumCongr φ φ,
    weylRenameEquiv_linksHam_of_equiv U φ fun ⟨j, μ⟩ ↦ (eFiber j μ).2.symm⟩

/-- Grouping modes with equal $| \varepsilon_j |$ when $m_j = 1$, $\varepsilon_j \neq 0$, and
$\varepsilon$ is injective yields clusters of size $1$ or $2$ with positive squared-distinct
couplings. -/
theorem exists_linksHam_grouped_of_injective_ne_zero {L₀ : ℕ} (hL₀ : 1 ≤ L₀) (m₀ : Fin L₀ → ℕ)
    (hm₀ : ∀ j, m₀ j = 1) (U : ℝ) (ε₀ : Fin L₀ → ℝ) (hε₀_ne0 : ∀ j, ε₀ j ≠ 0)
    (hε₀_inj : Function.Injective ε₀) :
    ∃ (L : ℕ) (_ : 1 ≤ L) (m : Fin L → ℕ) (_ : ∀ c, 1 ≤ m c) (_ : ∀ c, m c = 1 ∨ m c = 2)
      (ε : Fin L → ℝ) (_ : ∀ c, ε c ≠ 0) (_ : ∀ c d, c ≠ d → (ε c) ^ 2 ≠ (ε d) ^ 2)
      (e : (ModeIndex m ⊕ ModeIndex m) ≃ (ModeIndex m₀ ⊕ ModeIndex m₀)),
      weylRenameEquiv e (linksHam m U ε) = linksHam m₀ U (fun j ↦ |ε₀ j|) := by
  classical
  let absε : Fin L₀ → ℝ := fun j ↦ |ε₀ j|
  let vals : Finset ℝ := Finset.univ.image absε
  have hvals_ne : vals.Nonempty :=
    ⟨absε ⟨0, hL₀⟩, Finset.mem_image_of_mem absε (Finset.mem_univ _)⟩
  let L := vals.card
  let eVals : Fin L ≃ ↥vals := vals.equivFin.symm
  let ε : Fin L → ℝ := fun c ↦ (eVals c).1
  have hε_pos : ∀ c : Fin L, 0 < ε c := fun c ↦ by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (eVals c).2
    dsimp [ε]; rw [← hk]; exact abs_pos.mpr (hε₀_ne0 k)
  have hε_ne0 : ∀ c : Fin L, ε c ≠ 0 := fun c ↦ ne_of_gt (hε_pos c)
  have hε_sq : ∀ c d : Fin L, c ≠ d → (ε c) ^ 2 ≠ (ε d) ^ 2 := fun c d hcd hsq ↦
    hcd (eVals.injective (Subtype.ext
      ((sq_eq_sq₀ (le_of_lt (hε_pos c)) (le_of_lt (hε_pos d))).mp hsq)))
  let fiber (c : Fin L) := {p : ModeIndex m₀ // absε p.1 = ε c}
  have hfiber_ne : ∀ c : Fin L, Nonempty (fiber c) := fun c ↦ by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (eVals c).2
    exact ⟨⟨⟨k, ⟨0, by rw [hm₀ k]; omega⟩⟩, hk⟩⟩
  let m : Fin L → ℕ := fun c ↦ Fintype.card (fiber c)
  have hm_pos : ∀ c : Fin L, 1 ≤ m c := fun c ↦ Fintype.card_pos_iff.mpr (hfiber_ne c)
  have hm_le2 : ∀ c : Fin L, m c ≤ 2 := fun c ↦ by
    by_contra hgt
    have h3 : 2 < Fintype.card (fiber c) := Nat.lt_of_not_le hgt
    obtain ⟨a, b, hab, hc⟩ : ∃ a b : fiber c, a ≠ b ∧
        ∃ d : fiber c, d ≠ a ∧ d ≠ b := by
      have hcard : 3 ≤ (Finset.univ : Finset (fiber c)).card := by
        rw [Finset.card_univ]; omega
      have hne1 : (Finset.univ : Finset (fiber c)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨a, _⟩ := hne1
      have hcard1 : 2 ≤ ((Finset.univ : Finset (fiber c)).erase a).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a)]; omega
      have hb_pos : 0 < ((Finset.univ : Finset (fiber c)).erase a).card := by omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hb_pos
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      have hcard2 : 1 ≤ (((Finset.univ : Finset (fiber c)).erase a).erase b).card := by
        rw [Finset.card_erase_of_mem hb]; omega
      have hd_pos : 0 < (((Finset.univ : Finset (fiber c)).erase a).erase b).card := by omega
      obtain ⟨d, hd⟩ := Finset.card_pos.mp hd_pos
      have hdb : d ≠ b := (Finset.mem_erase.mp hd).1
      have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
      exact ⟨a, b, hba.symm, d, hda, hdb⟩
    obtain ⟨d, hda, hdb⟩ := hc
    have huniq : ∀ p q : fiber c, p.1.1 = q.1.1 → p = q := fun p q hpq ↦ by
      apply Subtype.ext
      exact sigma_fin_ext hpq (by
        have hp1 : p.1.2.1 = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq p.1.2.isLt (hm₀ p.1.1))
        have hq1 : q.1.2.1 = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq q.1.2.isLt (hm₀ q.1.1))
        exact hp1.trans hq1.symm)
    have ha_eq : ε₀ a.1.1 = ε c ∨ ε₀ a.1.1 = -(ε c) := abs_eq (le_of_lt (hε_pos c)) |>.mp a.2
    have hb_eq : ε₀ b.1.1 = ε c ∨ ε₀ b.1.1 = -(ε c) := abs_eq (le_of_lt (hε_pos c)) |>.mp b.2
    have hd_eq : ε₀ d.1.1 = ε c ∨ ε₀ d.1.1 = -(ε c) := abs_eq (le_of_lt (hε_pos c)) |>.mp d.2
    rcases ha_eq with ha1 | ha1 <;> rcases hb_eq with hb1 | hb1 <;>
      rcases hd_eq with hd1 | hd1
    · exact hab (huniq a b (hε₀_inj (ha1.trans hb1.symm)))
    · exact hab (huniq a b (hε₀_inj (ha1.trans hb1.symm)))
    · exact hda (huniq d a (hε₀_inj (hd1.trans ha1.symm)))
    · exact hdb (huniq d b (hε₀_inj (hd1.trans hb1.symm)))
    · exact hdb (huniq d b (hε₀_inj (hd1.trans hb1.symm)))
    · exact hda (huniq d a (hε₀_inj (hd1.trans ha1.symm)))
    · exact hab (huniq a b (hε₀_inj (ha1.trans hb1.symm)))
    · exact hab (huniq a b (hε₀_inj (ha1.trans hb1.symm)))
  have hm_12 : ∀ c : Fin L, m c = 1 ∨ m c = 2 := fun c ↦ by
    have h1 := hm_pos c; have h2 := hm_le2 c; omega
  let eFiber (c : Fin L) : Fin (m c) ≃ fiber c := (Fintype.equivFin (fiber c)).symm
  let φ : ModeIndex m ≃ ModeIndex m₀ :=
    { toFun := fun ⟨c, μ⟩ ↦ (eFiber c μ).1
      invFun := fun p ↦
        let c := eVals.symm ⟨absε p.1, Finset.mem_image_of_mem absε (Finset.mem_univ _)⟩
        ⟨c, (eFiber c).symm ⟨p, by simp [c, ε]⟩⟩
      left_inv := fun ⟨c, μ⟩ ↦ by
        let c' := eVals.symm
          ⟨absε (eFiber c μ).1.1, Finset.mem_image_of_mem absε (Finset.mem_univ _)⟩
        have hc : c' = c := eVals.symm_apply_eq.mpr (Subtype.ext (eFiber c μ).2)
        have hsub : ∀ (a b : Fin L) (hab : a = b) (p : fiber a) (q : fiber b) (hpq : p.1 = q.1),
            ((eFiber a).symm p).1 = ((eFiber b).symm q).1 := fun a b hab p q hpq ↦ by
          subst hab; congr 2; exact Subtype.ext hpq
        exact sigma_fin_ext hc
          (by calc ((eFiber c').symm ⟨(eFiber c μ).1, by simp [c', ε]⟩).1
              = ((eFiber c).symm (eFiber c μ)).1 := hsub c' c hc _ _ rfl
            _ = μ.1 := by simp)
      right_inv := fun p ↦ by simp }
  exact ⟨L, Finset.Nonempty.card_pos hvals_ne, m, hm_pos, hm_12, ε, hε_ne0, hε_sq,
    Equiv.sumCongr φ φ, weylRenameEquiv_linksHam_of_equiv U φ fun ⟨c, μ⟩ ↦ (eFiber c μ).2.symm⟩

/-- **Proposition 1 (``, `main.tex` L221–229)**: Whenever $L \ge 1$, $m_j \ge 1$ for
all $j$, and `linksHam m U ε` is a bosonic Hamiltonian
($U \neq 0 \lor \exists j, \varepsilon_j \neq 0$), `linksHam m U ε` is Yang–Baxter integrable
(`IsYangBaxterIntegrable`, Definition 6) for all $U \in \mathbb{R}$ and arbitrary
$\varepsilon : \mathrm{Fin}\,L \to \mathbb{R}$. -/
theorem isYangBaxterIntegrable_linksHam {L : ℕ} (hL : 1 ≤ L) (m : Fin L → ℕ)
    (hm : ∀ j, 1 ≤ m j) (U : ℝ) (ε : Fin L → ℝ) (hne : U ≠ 0 ∨ ∃ j, ε j ≠ 0) :
    IsYangBaxterIntegrable (linksHam m U ε) := by
  classical
  have hH := isBosonicHamiltonian_linksHam hL m hm U ε hne
  let H := linksHam m U ε
  rcases eq_or_ne U 0 with rfl | hU
  · -- Free-boson case `U = 0`: `H` commutes with the total particle number operator `N`.
    let N := WeylAlgebra.totalNumberOp ℂ (ModeIndex m ⊕ ModeIndex m)
    have hHN : Commute H N := conservesTotalNumber_iff.mp (conservesTotalNumber_linksHam m 0 ε)
    have hN_nt : IsNontrivialPoly N := by
      let s₀ : ModeIndex m ⊕ ModeIndex m := Sum.inl ⟨⟨0, hL⟩, ⟨0, hm ⟨0, hL⟩⟩⟩
      apply isNontrivialPoly_of_pbw_coeff_ne_zero
        (p := (Finsupp.single s₀ 1, Finsupp.single s₀ 1))
        (fun h ↦ by simpa using congrArg (fun q : ((ModeIndex m ⊕ ModeIndex m) →₀ ℕ) ×
          ((ModeIndex m ⊕ ModeIndex m) →₀ ℕ) ↦ q.1 s₀) h)
      have hterm : ∀ s : ModeIndex m ⊕ ModeIndex m,
          ((WeylAlgebra.universalPbwBasis ℂ (ModeIndex m ⊕ ModeIndex m)).repr (modeNumberOp s))
            (Finsupp.single s₀ 1, Finsupp.single s₀ 1) = if s = s₀ then 1 else 0 := by
        intro s
        have heq : modeNumberOp s =
            WeylAlgebra.universalPbwBasis ℂ (ModeIndex m ⊕ ModeIndex m)
              (Finsupp.single s 1, Finsupp.single s 1) := by
          simp [modeNumberOp_def]
        rw [heq, Module.Basis.repr_self, Finsupp.single_apply]
        by_cases hs : s = s₀
        · subst hs; simp
        · have hne_p : (Finsupp.single s (1 : ℕ), Finsupp.single s (1 : ℕ)) ≠
              (Finsupp.single s₀ 1, Finsupp.single s₀ 1) := fun h ↦
            hs (by
              have h1 := congrArg (fun q : ((ModeIndex m ⊕ ModeIndex m) →₀ ℕ) ×
                ((ModeIndex m ⊕ ModeIndex m) →₀ ℕ) ↦ q.1 s) h
              simp [Finsupp.single_eq_of_ne hs] at h1)
          simp only [hs, hne_p, ↓reduceIte]
      have hsum_eval : ∀ (S : Finset (ModeIndex m ⊕ ModeIndex m))
          (f : (ModeIndex m ⊕ ModeIndex m) →
            (((ModeIndex m ⊕ ModeIndex m) →₀ ℕ) ×
              ((ModeIndex m ⊕ ModeIndex m) →₀ ℕ)) →₀ ℂ)
          (x : ((ModeIndex m ⊕ ModeIndex m) →₀ ℕ) ×
            ((ModeIndex m ⊕ ModeIndex m) →₀ ℕ)),
          (∑ s ∈ S, f s) x = ∑ s ∈ S, f s x := by
        intro S f x
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha _ => simp [Finset.sum_insert ha]
      dsimp [N]
      rw [totalNumberOp_eq_sum_modeNumberOp, map_sum, hsum_eval]
      simp [hterm, Finset.sum_ite_eq', Finset.mem_univ]
    rw [isYangBaxterIntegrable_def]
    refine ⟨hH, fun u ↦ if u = 0 then H else N, fun u ↦ ?_, fun u ↦ ?_, fun u v ↦ ?_⟩
    · dsimp only; split_ifs
      · exact (isBosonicHamiltonian_iff.mp hH).2
      · exact hN_nt
    · dsimp only; split_ifs
      · exact Commute.refl H
      · exact hHN
    · dsimp only; split_ifs
      · exact Commute.refl H
      · exact hHN
      · exact hHN.symm
      · exact Commute.refl N
  · rw [← isYangBaxterIntegrable_weylUnitaryAlgEquiv (signFlipUnitary m ε)
      (signFlipUnitary_conjTranspose_mul_self m ε) (signFlipUnitary_mul_conjTranspose_self m ε),
      ← linksHam_abs_eq_weylUnitaryAlgEquiv]
    obtain ⟨L', hL', m', hm', ε', hε', eGrp, heGrp⟩ :=
      exists_linksHam_grouped_of_nonneg hL m hm U (fun j ↦ |ε j|) (fun _ ↦ abs_nonneg _)
    rw [← heGrp, isYangBaxterIntegrable_algEquiv (weylRenameEquiv eGrp) (weylRenameEquiv_star _)]
    exact isYangBaxterIntegrable_linksHam_of_sq_ne m' hU ε' hε'
      (isBosonicHamiltonian_linksHam hL' m' hm' U ε' (Or.inl hU))

end ModeReduction

end Papers.arxiv_2105_02437
