module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadiusz Bochniak, Leszek Hadasz,
   Piotr Korcyl, Błażej Ruba, "Dynamics of a lattice 2-group gauge theory model",
   arXiv:2105.05671 (v2), https://arxiv.org/abs/2105.05671, DOI: 10.1007/JHEP09(2021)068.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05671.MonteCarlo

/-!
# Shared-Carrier Counterexamples to Local Discrepancies in `arXiv:2105.05671v2`

This module provides self-contained, shared-carrier disproofs (under standard Lean axioms only) of
the three minor local typographical/index discrepancies identified in `arXiv:2105.05671v2`, paired
with the sharp repaired theorems proved in `Factorization.lean`, `Duality.lean`, and
`MonteCarlo.lean`:

1. **Site-gauge orbit count & unnormalized Wegner prefactor (`main.tex:278-281`, Eq. (2.24))**:
   The text writes $4^{N_1 - 1}$ site-gauge orbit representatives ($2^{N_1 - 1}$ even) and
   prefactor $2^{N_1 - 1}$ in Eq. (2.24), where $N_1 = D \prod_\mu L_\mu$ is the number of lattice
   links (`numLinks D L`). Because site gauge transformations $\xi(x) \in \mathbb{Z}_4$ are indexed
   by lattice sites ($N_0 = \prod_\mu L_\mu$), the true counts are $4^{N_0 - 1}$ and $2^{N_0 - 1}$
   (`card_siteGaugeOrbit`, `card_even_in_siteGaugeOrbit`, `stateSum_factorization`). Below we prove
   that for every $D \ge 2$ (including $D = 4$), $4^{N_1 - 1}$, $2^{N_1 - 1}$, and the $2^{N_1 - 1}$
   version of Eq. (2.24) strictly fail (`not_card_siteGaugeOrbit_eq_four_pow_numLinks_sub_one`,
   `not_card_even_in_siteGaugeOrbit_eq_two_pow_numLinks_sub_one`,
   `not_stateSum_factorization_with_numLinks`).

2. **Misquoted 4D Ising critical coupling in Kramers–Wannier duality (`main.tex:336-341`,
   Eqs. (2.31)–(2.32))**:
   In `main.tex:339`, Lundow–Markström's $J_{\mathrm{Ising}}^{\mathrm{crit}} = 0.1496947(5)$ is
   quoted without the digit `9` as $0.149647(5)$ and substituted into $\sinh(2 J_{\mathrm{Ising}})
   \sinh(2 J_2) = 1$ (Eq. (2.31)) to report $J_2^{\mathrm{crit}} = 0.953294(1)$ (Eq. (2.32)). Below
   we prove that for **every** $J_{\mathrm{Ising}} \in [0.149642, 0.149652]$ and **every**
   $J_2 \in [0.953293, 0.953295]$, $\sinh(2 J_{\mathrm{Ising}})\sinh(2 J_2) < 1$
   (`not_isKramersWannierDual_misquoted_ising_and_reported_j2`), whereas `dualCoupling 0.149647 >
   0.9534` (`gt_dualCoupling_misquoted_ising`), and restoring $0.1496947$ yields
   $|J_2^{\mathrm{crit}} - 0.953294| < 10^{-6}$ (`abs_j2Crit_sub_reported_lt` in `Duality.lean`).

3. **Raw-configuration reachability under local moves alone (`main.tex:382`)**:
   In `main.tex:382`, it is stated that any two fake-flat configurations (within a topological
   sector, `main.tex:394`) can be linked by a finite chain of local moves Eqs. (2.17) and (2.18).
   Because both moves preserve `linkParity`, we prove that on every torus with at least $2$ sites
   there exist two gauge-equivalent fake-flat configurations in the trivial sector that cannot be
   connected by `linkMove` and `faceMove` (`exists_same_sector_not_reachable_by_localMoves`), while
   `exists_singleMoves_on_fixedParitySlice` and `sliceExpectation_eq_sectorExpectation` in
   `MonteCarlo.lean` establish transitivity on each fixed-link-parity slice and exact equality of
   all site-gauge-invariant Boltzmann expectations.

## Main declarations

- `numLinks`, `not_card_siteGaugeOrbit_eq_four_pow_numLinks_sub_one`,
  `not_card_even_in_siteGaugeOrbit_eq_two_pow_numLinks_sub_one`,
  `not_stateSum_factorization_with_numLinks`.
- `not_isKramersWannierDual_misquoted_ising_and_reported_j2`,
  `gt_dualCoupling_misquoted_ising`.
- `exists_same_sector_not_reachable_by_localMoves`.
-/

@[expose] public section

namespace Papers.arxiv_2105_05671

/-! ### 1. Disproof of the $N_1$-Indexed Orbit Count and Prefactor (`main.tex:278-281`) -/

/-- Total number of oriented lattice links $N_1 = D \prod_\mu L_\mu$ (`main.tex:278`). -/
def numLinks (D : ℕ) (L : Fin D → ℕ) [∀ ν, NeZero (L ν)] : ℕ :=
  Fintype.card (Fin D × TorusSite D L)

@[simp]
theorem numLinks_eq_mul (D : ℕ) (L : Fin D → ℕ) [∀ ν, NeZero (L ν)] :
    numLinks D L = D * Fintype.card (TorusSite D L) := by
  simp [numLinks]

private lemma sites_sub_one_lt_links_sub_one {D : ℕ} (hD : 2 ≤ D) (L : Fin D → ℕ)
    [∀ ν, NeZero (L ν)] :
    Fintype.card (TorusSite D L) - 1 < numLinks D L - 1 := by
  rw [numLinks_eq_mul]
  have hN₀ : 1 ≤ Fintype.card (TorusSite D L) := Fintype.card_pos
  have hlt : 1 * Fintype.card (TorusSite D L) < D * Fintype.card (TorusSite D L) :=
    Nat.mul_lt_mul_of_pos_right hD Fintype.card_pos
  omega

/-- On every $D$-dimensional torus with $D \ge 2$ (in particular $D = 4$), the site-gauge orbit of
any link field $m$ never has $4^{N_1 - 1}$ elements (`main.tex:278`). -/
theorem not_card_siteGaugeOrbit_eq_four_pow_numLinks_sub_one {D : ℕ} (hD : 2 ≤ D)
    {L : Fin D → ℕ} [∀ ν, NeZero (L ν)] (m : LinkField D L) :
    (siteGaugeOrbit m).card ≠ 4 ^ (numLinks D L - 1) := by
  rw [card_siteGaugeOrbit]
  exact ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 4) (sites_sub_one_lt_links_sub_one hD L))

/-- On every $D$-dimensional torus with $D \ge 2$, the subset of even-link representatives in a
site-gauge orbit never has $2^{N_1 - 1}$ elements (`main.tex:278`). -/
theorem not_card_even_in_siteGaugeOrbit_eq_two_pow_numLinks_sub_one {D : ℕ} (hD : 2 ≤ D)
    {L : Fin D → ℕ} [∀ ν, NeZero (L ν)] {m₀ : LinkField D L} (hm₀ : IsEvenLinkField m₀) :
    ((siteGaugeOrbit m₀).filter IsEvenLinkField).card ≠ 2 ^ (numLinks D L - 1) := by
  rw [card_even_in_siteGaugeOrbit hm₀]
  exact ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (sites_sub_one_lt_links_sub_one hD L))

/-- On every $D$-dimensional torus with $D \ge 2$ (including $D = 4$), the unnormalized state-sum
formula Eq. (2.24) with prefactor $2^{N_1 - 1}$ strictly fails for $f = 1$, $O_1 = 1$, $O_2 = 1$ at
all couplings $(J_1, J_2) \in \mathbb{R}^2$ (`main.tex:280`). -/
theorem not_stateSum_factorization_with_numLinks {D : ℕ} (hD : 2 ≤ D)
    (L : Fin D → ℕ) [∀ ν, NeZero (L ν)] (J₁ J₂ : ℝ) :
    stateSum (L := L) (fun _ ↦ 1) J₁ J₂ (fun _ ↦ 1) ≠
      (2 ^ (numLinks D L - 1) : ℂ) * wegnerStateSum (L := L) (fun _ ↦ 1) J₁ *
        ∑ s : TopologicalSector D, (1 : ℂ) * sectorWeight (L := L) (fun _ ↦ 1) J₂ s := by
  have htrue := stateSum_factorization (L := L) (fun _ ↦ 1) J₁ J₂
    (O₁ := fun _ ↦ 1) (O₂ := fun _ ↦ 1) (fun _ _ _ ↦ rfl) ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  simp only [one_mul] at htrue ⊢
  rw [htrue]
  have hw1_ne : wegnerStateSum (D := D) (L := L) (fun _ ↦ 1) J₁ ≠ 0 :=
    (wegnerPartitionFn_pos (D := D) (L := L) J₁).2
  have hw2_ne : (∑ s : TopologicalSector D, sectorWeight (L := L) (fun _ ↦ 1) J₂ s) ≠ 0 := by
    have hcast : (∑ s : TopologicalSector D, sectorWeight (L := L) (fun _ ↦ 1) J₂ s) =
        ((∑ s : TopologicalSector D, realSectorPartitionWeight (L := L) J₂ s : ℝ) : ℂ) := by
      have hterm : ∀ s : TopologicalSector D,
          sectorWeight (L := L) (fun _ ↦ 1) J₂ s =
            ((realSectorPartitionWeight (L := L) J₂ s : ℝ) : ℂ) := by
        intro s
        simp only [sectorWeight_def, faceSectorWeight_def, realSectorPartitionWeight_def, mul_one,
          ← Complex.ofReal_sum]
      simp only [hterm, ← Complex.ofReal_sum]
    rw [hcast]
    have hpos : 0 < ∑ s : TopologicalSector D, realSectorPartitionWeight (L := L) J₂ s :=
      Finset.sum_pos (fun s _ ↦ realSectorPartitionWeight_pos (L := L) J₂ s) Finset.univ_nonempty
    exact_mod_cast ne_of_gt hpos
  intro heq
  have h1 := mul_right_cancel₀ hw2_ne heq
  have h2 := mul_right_cancel₀ hw1_ne h1
  have hpow_lt : 2 ^ (Fintype.card (TorusSite D L) - 1) < 2 ^ (numLinks D L - 1) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (sites_sub_one_lt_links_sub_one hD L)
  have hnat_eq : 2 ^ (Fintype.card (TorusSite D L) - 1) = 2 ^ (numLinks D L - 1) := by
    exact_mod_cast h2
  exact Nat.ne_of_lt hpow_lt hnat_eq

/-! ### 2. Disproof of Kramers–Wannier Duality for Misquoted $0.149647(5)$ (`main.tex:336-341`) -/

/-- Uniform disproof across the entire uncertainty box $[0.149642, 0.149652] \times
[0.953293, 0.953295]$ (`main.tex:339-340`): for every $J_{\mathrm{Ising}}$ in the misquoted
interval $0.149647 \pm 0.000005$ and every $J_2$ in the reported interval $0.953294 \pm 0.000001$,
$\sinh(2 J_{\mathrm{Ising}})\sinh(2 J_2) < 1$, so Eq. (2.31) cannot hold. -/
theorem not_isKramersWannierDual_misquoted_ising_and_reported_j2
    {J_ising J₂ : ℝ}
    (hJi : J_ising ∈ Set.Icc (0.149642 : ℝ) 0.149652)
    (hJ2 : J₂ ∈ Set.Icc (0.953293 : ℝ) 0.953295) :
    Real.sinh (2 * J_ising) * Real.sinh (2 * J₂) < 1 ∧ ¬ IsKramersWannierDual J_ising J₂ := by
  rcases hJi with ⟨hJi_lo, hJi_hi⟩
  rcases hJ2 with ⟨hJ2_lo, hJ2_hi⟩
  have hu_hi : Real.exp (2 * J_ising) < 1.34893 := by
    have hle : Real.exp (2 * J_ising) ≤ Real.exp 0.299304 :=
      Real.exp_le_exp.mpr (by linarith)
    have hb := (exp_bounds_11 (x := 0.299304) (by norm_num) (by norm_num)).2
    simp_rw [expPoly11_def] at hb
    linarith [show (1 : ℝ) + 0.299304 + 0.299304 ^ 2 / 2 + 0.299304 ^ 3 / 6 + 0.299304 ^ 4 / 24 +
      0.299304 ^ 5 / 120 + 0.299304 ^ 6 / 720 + 0.299304 ^ 7 / 5040 + 0.299304 ^ 8 / 40320 +
      0.299304 ^ 9 / 362880 + 0.299304 ^ 10 / 3628800 + 0.299304 ^ 11 / 36590400 <
      1.34893 by norm_num]
  have hw_hi : Real.exp J₂ < 2.594245 := by
    have hle : Real.exp J₂ ≤ Real.exp 0.953295 := Real.exp_le_exp.mpr hJ2_hi
    have hb := (exp_bounds_11 (x := 0.953295) (by norm_num) (by norm_num)).2
    simp_rw [expPoly11_def] at hb
    linarith [show (1 : ℝ) + 0.953295 + 0.953295 ^ 2 / 2 + 0.953295 ^ 3 / 6 + 0.953295 ^ 4 / 24 +
      0.953295 ^ 5 / 120 + 0.953295 ^ 6 / 720 + 0.953295 ^ 7 / 5040 + 0.953295 ^ 8 / 40320 +
      0.953295 ^ 9 / 362880 + 0.953295 ^ 10 / 3628800 + 0.953295 ^ 11 / 36590400 <
      2.594245 by norm_num]
  have hu_gt1 : 1 < Real.exp (2 * J_ising) := Real.one_lt_exp_iff.mpr (by linarith)
  have hw_gt1 : 1 < Real.exp J₂ := Real.one_lt_exp_iff.mpr (by linarith)
  have hv_hi : (Real.exp J₂) ^ 2 < 2.594245 ^ 2 := by nlinarith
  have hprod_neg :
      (Real.exp (2 * J_ising) - 1) * ((Real.exp J₂) ^ 2 - 1) - 2 < 0 := by
    have hnum : (1.34893 - 1 : ℝ) * (2.594245 ^ 2 - 1) - 2 < 0 := by norm_num
    nlinarith
  have hpos_fac : 0 < (Real.exp (2 * J_ising) + 1) * (Real.exp J₂) ^ 2 +
      (Real.exp (2 * J_ising) - 1) := by nlinarith
  have hpos_den : 0 < 4 * Real.exp (2 * J_ising) * (Real.exp J₂) ^ 2 := by positivity
  have hfac := sinh_mul_sinh_sub_one_eq J_ising J₂
  dsimp only at hfac
  have hdiv_neg :
      (((Real.exp (2 * J_ising) - 1) * ((Real.exp J₂) ^ 2 - 1) - 2) *
        ((Real.exp (2 * J_ising) + 1) * (Real.exp J₂) ^ 2 + (Real.exp (2 * J_ising) - 1))) /
        (4 * Real.exp (2 * J_ising) * (Real.exp J₂) ^ 2) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hprod_neg hpos_fac) hpos_den
  have hlt : Real.sinh (2 * J_ising) * Real.sinh (2 * J₂) < 1 := by linarith [hfac]
  exact ⟨hlt, fun hkw ↦ ne_of_lt hlt hkw⟩

/-- Evaluating `dualCoupling` at the misquoted central value `0.149647` gives a coupling strictly
greater than `0.9534`, confirming the omitted digit `9` in `main.tex:339`. -/
theorem gt_dualCoupling_misquoted_ising : (0.9534 : ℝ) < dualCoupling 0.149647 := by
  have hdual := isKramersWannierDual_dualCoupling (J := 0.149647) (by norm_num)
  rw [isKramersWannierDual_iff] at hdual
  have hu_hi : Real.exp (2 * (0.149647 : ℝ)) < 1.348916 := by
    have h2 : 2 * (0.149647 : ℝ) = 0.299294 := by norm_num
    rw [h2]
    have hb := (exp_bounds_11 (x := 0.299294) (by norm_num) (by norm_num)).2
    simp_rw [expPoly11_def] at hb
    linarith [show (1 : ℝ) + 0.299294 + 0.299294 ^ 2 / 2 + 0.299294 ^ 3 / 6 + 0.299294 ^ 4 / 24 +
      0.299294 ^ 5 / 120 + 0.299294 ^ 6 / 720 + 0.299294 ^ 7 / 5040 + 0.299294 ^ 8 / 40320 +
      0.299294 ^ 9 / 362880 + 0.299294 ^ 10 / 3628800 + 0.299294 ^ 11 / 36590400 <
      1.348916 by norm_num]
  have hw_hi : Real.exp 0.9534 < 2.59452 := by
    have hb := (exp_bounds_11 (x := 0.9534) (by norm_num) (by norm_num)).2
    simp_rw [expPoly11_def] at hb
    linarith [show (1 : ℝ) + 0.9534 + 0.9534 ^ 2 / 2 + 0.9534 ^ 3 / 6 + 0.9534 ^ 4 / 24 +
      0.9534 ^ 5 / 120 + 0.9534 ^ 6 / 720 + 0.9534 ^ 7 / 5040 + 0.9534 ^ 8 / 40320 +
      0.9534 ^ 9 / 362880 + 0.9534 ^ 10 / 3628800 + 0.9534 ^ 11 / 36590400 <
      2.59452 by norm_num]
  have hu_gt1 : 1 < Real.exp (2 * (0.149647 : ℝ)) := Real.one_lt_exp_iff.mpr (by norm_num)
  have hw_gt1 : 1 < Real.exp 0.9534 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hv_hi : (Real.exp 0.9534) ^ 2 < 2.59452 ^ 2 := by nlinarith
  have hprod_neg :
      (Real.exp (2 * (0.149647 : ℝ)) - 1) * ((Real.exp 0.9534) ^ 2 - 1) - 2 < 0 := by
    have hnum : (1.348916 - 1 : ℝ) * (2.59452 ^ 2 - 1) - 2 < 0 := by norm_num
    nlinarith
  have hpos_fac : 0 < (Real.exp (2 * (0.149647 : ℝ)) + 1) * (Real.exp 0.9534) ^ 2 +
      (Real.exp (2 * (0.149647 : ℝ)) - 1) := by nlinarith
  have hpos_den : 0 < 4 * Real.exp (2 * (0.149647 : ℝ)) * (Real.exp 0.9534) ^ 2 := by positivity
  have hfac := sinh_mul_sinh_sub_one_eq 0.149647 0.9534
  dsimp only at hfac
  have hlt1 : Real.sinh (2 * 0.149647) * Real.sinh (2 * 0.9534) <
      Real.sinh (2 * 0.149647) * Real.sinh (2 * dualCoupling 0.149647) := by
    rw [hdual]
    have hdiv_neg :
        (((Real.exp (2 * (0.149647 : ℝ)) - 1) * ((Real.exp 0.9534) ^ 2 - 1) - 2) *
          ((Real.exp (2 * (0.149647 : ℝ)) + 1) * (Real.exp 0.9534) ^ 2 +
            (Real.exp (2 * (0.149647 : ℝ)) - 1))) /
          (4 * Real.exp (2 * (0.149647 : ℝ)) * (Real.exp 0.9534) ^ 2) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hprod_neg hpos_fac) hpos_den
    linarith [hfac]
  have hs_pos : 0 < Real.sinh (2 * (0.149647 : ℝ)) := Real.sinh_pos_iff.mpr (by norm_num)
  have hs_lt : Real.sinh (2 * 0.9534) < Real.sinh (2 * dualCoupling 0.149647) :=
    lt_of_mul_lt_mul_left hlt1 (le_of_lt hs_pos)
  linarith [Real.sinh_lt_sinh.mp hs_lt]

/-! ### 3. Disproof of Raw-Configuration Reachability Without Site Gauge Transformations -/

/-- On every $D$-dimensional torus containing at least two distinct sites (e.g., $L_{\mu_0} \ge 2$),
there exist two gauge-equivalent fake-flat configurations in the same (trivial) topological sector
that cannot be connected by any combination of `linkMove` and `faceMove` (`main.tex:382`). -/
theorem exists_same_sector_not_reachable_by_localMoves {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (hcard : ∃ x : TorusSite D L, x ≠ 0) :
    ∃ cfg₁ cfg₂ : GaugeConfig D L,
      IsFakeFlat cfg₁ ∧
        IsFakeFlat cfg₂ ∧
        sectorOfLink cfg₁.m = sectorOfLink cfg₂.m ∧
        (∃ ξ : TorusSite D L → ZMod 4, siteGaugeTransform ξ cfg₁ = cfg₂) ∧
        ¬ ∃ (ψ : LinkField D L) (χ : FaceField D L), faceMove χ (linkMove ψ cfg₁) = cfg₂ := by
  rcases hcard with ⟨x₀, hx₀⟩
  let ξ : TorusSite D L → ZMod 4 := fun z ↦ if z = 0 then 1 else 0
  let cfg₁ : GaugeConfig D L := ⟨0, 0⟩
  let cfg₂ : GaugeConfig D L := siteGaugeTransform ξ cfg₁
  have hff₁ : IsFakeFlat cfg₁ := by
    intro p x
    simp [cfg₁]
  have hff₂ : IsFakeFlat cfg₂ := isFakeFlat_siteGaugeTransform ξ hff₁
  refine ⟨cfg₁, cfg₂, hff₁, hff₂, ?_, ⟨ξ, rfl⟩, ?_⟩
  · simp only [cfg₂, siteGaugeTransform_m, sectorOfLink_siteGaugeLink]
  · rintro ⟨ψ, χ, hmv⟩
    have hpar_eq : linkParity (faceMove χ (linkMove ψ cfg₁)).m = linkParity cfg₂.m :=
      congrArg (fun c : GaugeConfig D L ↦ linkParity c.m) hmv
    rw [linkParity_faceMove, linkParity_linkMove] at hpar_eq
    have heven : ∀ (ν : Fin D) (z : TorusSite D L), 2 * (ξ (z + unitVec L ν) - ξ z) = 0 := by
      intro ν z
      have hp := congrFun (congrFun hpar_eq ν) z
      have hsub := (two_mul_sub_eq_zero_iff_linkParity_eq (cfg₂.m ν z) (cfg₁.m ν z)).mpr hp.symm
      simpa [cfg₁, cfg₂, siteGaugeTransform_m, siteGaugeLink_def] using hsub
    have hconst : ∀ z : TorusSite D L, ξ z = ξ 0 := by
      refine fun z ↦ torusSite_eq_of_unitVec_invariant ξ (fun ν y ↦ ?_) z 0
      have h01 : ξ (y + unitVec L ν) = 0 ∨ ξ (y + unitVec L ν) = 1 := by
        simp only [ξ]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      have h02 : ξ y = 0 ∨ ξ y = 1 := by
        simp only [ξ]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      have hev := heven ν y
      rcases h01 with ha | ha
      · rcases h02 with hb | hb
        · rw [ha, hb]
        · rw [ha, hb] at hev
          exact absurd hev (by decide)
      · rcases h02 with hb | hb
        · rw [ha, hb] at hev
          exact absurd hev (by decide)
        · rw [ha, hb]
    have hx_val := hconst x₀
    simp only [ξ, hx₀, ite_false, ite_true] at hx_val
    exact absurd hx_val (by decide)

end Papers.arxiv_2105_05671
