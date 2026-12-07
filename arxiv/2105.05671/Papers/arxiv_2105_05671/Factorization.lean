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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2105_05671.LocalMoves

/-!
# Factorization Theorem, Wegner Reduction, and Sector Free Energy

This module formalizes the second half of Section 2.3 (`\label{reduction}`, `main.tex:251-315`)
together with the symmetry-induced expectation vanishing statements from Section 2.2
(`main.tex:166`, `217`) of `arXiv:2105.05671v2`:
weighted state sums $Z_O(J_1, J_2)$ and vanishing of $\langle p_\mu(x) \rangle$ and
$\langle p_{\mu\nu}(x) \rangle$, topological-sector invariance of
$W_{O_2}(J_2; m) = W_{O_2, Q}(J_2)$, exact site-gauge orbit cardinalities
($4^{N_0 - 1}$ total representatives and $2^{N_0 - 1}$ even-link representatives, where
$N_0 = \prod_\mu L_\mu$ is the number of lattice sites), the sharp repaired partition-function
factorization with prefactor $2^{N_0 - 1}$, the normalized expectation
Factorization Theorem and its three corollaries, and the
topological-sector free-energy bounds (`main.tex:296-315`).

## Main declarations

- `stateSum`, `partitionFn`, `expectation`, `expectation_polyakovLoop_eq_zero`,
  `expectation_polyakovPlane_eq_zero`: weighted state sums and higher-symmetry selection rules.
- `faceSectorWeight`, `sectorWeight`, `wegnerStateSum`, `wegnerPartitionFn`, `wegnerExpectation`:
  partial face state sums $W_{O_2, Q}(J_2)$ and Wegner $\mathbb{Z}_2$ gauge model quantities.
- `card_siteGaugeOrbit`, `card_even_in_siteGaugeOrbit`, `stateSum_factorization`,
  `expectation_factorization`: exact orbit cardinalities, repaired partition-function
  factorization, and normalized expectation factorization.
- `abs_cubeAction_canonicalSector_sub_zero_le`, `sectorWeight_one_ratio_bounds`,
  `abs_log_sectorWeight_one_diff_le`, `sectorWeight_eq_trivial_of_cube_dep`: sector free-energy
  estimates and exact sector equality for cube-only observables in the $\mathbb{Z}_4$ model.

## Source correspondence

- `main.tex:166`, `217`: `expectation_polyakovLoop_eq_zero`, `expectation_polyakovPlane_eq_zero`.
- `main.tex:251-295`, `\label{eq:factorization2}`:
  `stateSum`, `faceSectorWeight`, `faceSectorWeight_eq_sectorWeight`, `card_siteGaugeOrbit`,
  `card_even_in_siteGaugeOrbit`, `stateSum_factorization`, `expectation_factorization`,
  `expectation_mul_eq_mul`, `expectation_plaquette_eq_wegnerExpectation`,
  `expectation_cube_indep_J1`.
- `main.tex:296-315`: `abs_cubeAction_canonicalSector_sub_zero_le`,
  `sectorWeight_one_ratio_bounds`, `abs_log_sectorWeight_one_diff_le`,
  `tendsto_freeEnergy_bound_div_vol_zero`, `sectorWeight_eq_trivial_of_cube_dep`.

## Formalization Notes

- In `main.tex:278-281` (Eq. (2.23)), site-gauge orbits are stated to
  have $4^{N_1 - 1}$ representatives ($2^{N_1 - 1}$ even), where $N_1$ is the number of links,
  giving prefactor $2^{N_1 - 1}$. Because site gauge transformations $\xi(x) \in \mathbb{Z}_4$ live
  on lattice sites ($N_0 = \prod_\mu L_\mu$), the exact counts are $4^{N_0 - 1}$ and $2^{N_0 - 1}$
  (`card_siteGaugeOrbit`, `card_even_in_siteGaugeOrbit`), giving prefactor $2^{N_0 - 1}$ in
  `stateSum_factorization` (disproved for $N_1$ in `Counterexamples.lean`). The prefactor cancels
  in `expectation_factorization` (Eq. (2.24)), which holds verbatim.
-/

@[expose] public section

namespace Papers.arxiv_2105_05671

/-! ### 1. State Sums, Symmetry Vanishing, and Partial Face Weights -/

/-- Finset of all fake-flat configurations on `TorusSite D L`. -/
def fakeFlatFinset (D : ℕ) (L : Fin D → ℕ) [∀ ν, NeZero (L ν)] : Finset (GaugeConfig D L) :=
  Finset.univ.filter IsFakeFlat

/-- Finset of all link configurations with even plaquettes (`IsFakeFlatLink`). -/
def fakeFlatLinkFinset (D : ℕ) (L : Fin D → ℕ) [∀ ν, NeZero (L ν)] : Finset (LinkField D L) :=
  Finset.univ.filter IsFakeFlatLink

/-- Finset of fake-flat link configurations in a fixed topological sector $s$. -/
def sectorLinkFinset (D : ℕ) (L : Fin D → ℕ) [∀ ν, NeZero (L ν)] (s : TopologicalSector D) :
    Finset (LinkField D L) :=
  (fakeFlatLinkFinset D L).filter (fun m ↦ sectorOfLink m = s)

/-- Finset of face fields $n$ compatible with a given link field $m$ under fake flatness. -/
def compatibleFaceFinset {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)] (m : LinkField D L) :
    Finset (FaceField D L) :=
  Finset.univ.filter (fun n ↦ IsFakeFlat ⟨m, n⟩)

@[simp]
theorem mem_fakeFlatFinset {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)] (cfg : GaugeConfig D L) :
    cfg ∈ fakeFlatFinset D L ↔ IsFakeFlat cfg := by
  simp [fakeFlatFinset]

@[simp]
theorem mem_compatibleFaceFinset {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (m : LinkField D L) (n : FaceField D L) :
    n ∈ compatibleFaceFinset m ↔ IsFakeFlat ⟨m, n⟩ := by
  simp [compatibleFaceFinset]

/-- Unnormalized state sum $Z_O(J_1, J_2) = \sum_{m, n} f(Q) e^{-J_1 S_1(m) - J_2 S_2(m, n)}
O(m, n)$ restricted to fake-flat configurations (`main.tex:253`). -/
noncomputable def stateSum {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (f : TopologicalSector D → ℂ) (J₁ J₂ : ℝ) (O : GaugeConfig D L → ℂ) : ℂ :=
  ∑ cfg ∈ fakeFlatFinset D L,
    f (sectorOfLink cfg.m) *
      ((Real.exp (-totalAction J₁ J₂ cfg) : ℝ) : ℂ) * O cfg

/-- Partition function $Z(J_1, J_2) = Z_{\mathbf{1}}(J_1, J_2)$ (`main.tex:251`). -/
noncomputable def partitionFn {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (f : TopologicalSector D → ℂ) (J₁ J₂ : ℝ) : ℂ :=
  stateSum (L := L) f J₁ J₂ (fun _ ↦ 1)

/-- Normalized observable expectation $\langle O \rangle = Z_O(J_1, J_2) / Z(J_1, J_2)$
(`main.tex:251`). -/
noncomputable def expectation {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (f : TopologicalSector D → ℂ) (J₁ J₂ : ℝ) (O : GaugeConfig D L → ℂ) : ℂ :=
  stateSum f J₁ J₂ O / partitionFn (L := L) f J₁ J₂

theorem stateSum_def {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (f : TopologicalSector D → ℂ) (J₁ J₂ : ℝ) (O : GaugeConfig D L → ℂ) :
    stateSum f J₁ J₂ O =
      ∑ cfg ∈ fakeFlatFinset D L,
        f (sectorOfLink cfg.m) * ((Real.exp (-totalAction J₁ J₂ cfg) : ℝ) : ℂ) * O cfg := rfl

theorem partitionFn_def {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (f : TopologicalSector D → ℂ) (J₁ J₂ : ℝ) :
    partitionFn (L := L) f J₁ J₂ = stateSum (L := L) f J₁ J₂ (fun _ ↦ 1) := rfl

theorem expectation_def {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (f : TopologicalSector D → ℂ) (J₁ J₂ : ℝ) (O : GaugeConfig D L → ℂ) :
    expectation f J₁ J₂ O = stateSum f J₁ J₂ O / partitionFn (L := L) f J₁ J₂ := rfl

/-- By electric $1$-form symmetry, the expectation value of $p_\mu(x)$ vanishes identically
(`main.tex:166`). -/
theorem expectation_polyakovLoop_eq_zero {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (f : TopologicalSector D → ℂ) (J₁ J₂ : ℝ) (μ : Fin D) (x : TorusSite D L) :
    expectation f J₁ J₂ (fun cfg ↦ polyakovLoop cfg.m μ x) = 0 := by
  suffices hsum : stateSum f J₁ J₂ (fun cfg ↦ polyakovLoop cfg.m μ x) = 0 by
    unfold expectation
    rw [hsum, zero_div]
  let S := fakeFlatFinset D L
  let g : GaugeConfig D L → ℂ := fun cfg ↦
    f (sectorOfLink cfg.m) * ((Real.exp (-totalAction J₁ J₂ cfg) : ℝ) : ℂ) *
      polyakovLoop cfg.m μ x
  change ∑ cfg ∈ S, g cfg = 0
  have hbij : ∑ cfg ∈ S, g cfg = ∑ cfg ∈ S, g (electricOneFormSym μ cfg) := by
    symm
    refine Finset.sum_bij (fun cfg _ ↦ electricOneFormSym μ cfg) ?_ ?_ ?_ ?_
    · intro cfg hcfg
      simp only [S, mem_fakeFlatFinset] at hcfg ⊢
      exact isFakeFlat_electricOneFormSym μ hcfg
    · intro c₁ _ c₂ _ heq
      have h1 := congrArg (electricOneFormSym μ) heq
      simpa using h1
    · intro cfg hcfg
      refine ⟨electricOneFormSym μ cfg, ?_, electricOneFormSym_involutive μ cfg⟩
      simp only [S, mem_fakeFlatFinset] at hcfg ⊢
      exact isFakeFlat_electricOneFormSym μ hcfg
    · intro cfg _
      rfl
  have hneg : ∀ cfg ∈ S, g (electricOneFormSym μ cfg) = -g cfg := by
    intro cfg _
    simp only [g, sectorOfLink_electricOneFormSym, totalAction_electricOneFormSym,
      polyakovLoop_electricOneFormSym_self]
    ring
  have h2 : ∑ cfg ∈ S, g cfg = -∑ cfg ∈ S, g cfg :=
    calc
      ∑ cfg ∈ S, g cfg = ∑ cfg ∈ S, g (electricOneFormSym μ cfg) := hbij
      _ = ∑ cfg ∈ S, -g cfg := Finset.sum_congr rfl hneg
      _ = -∑ cfg ∈ S, g cfg := Finset.sum_neg_distrib g
  linear_combination h2 / 2

/-- By electric $2$-form symmetry, the expectation value of $p_{\mu\nu}(x)$ vanishes identically
(`main.tex:217`). -/
theorem expectation_polyakovPlane_eq_zero {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (f : TopologicalSector D → ℂ) (J₁ J₂ : ℝ) (p : OrientedPair D) (x : TorusSite D L) :
    expectation f J₁ J₂ (fun cfg ↦ polyakovPlane cfg p x) = 0 := by
  suffices hsum : stateSum f J₁ J₂ (fun cfg ↦ polyakovPlane cfg p x) = 0 by
    unfold expectation
    rw [hsum, zero_div]
  let S := fakeFlatFinset D L
  let g : GaugeConfig D L → ℂ := fun cfg ↦
    f (sectorOfLink cfg.m) * ((Real.exp (-totalAction J₁ J₂ cfg) : ℝ) : ℂ) *
      polyakovPlane cfg p x
  change ∑ cfg ∈ S, g cfg = 0
  have hbij : ∑ cfg ∈ S, g cfg = ∑ cfg ∈ S, g (electricTwoFormSym p cfg) := by
    symm
    refine Finset.sum_bij (fun cfg _ ↦ electricTwoFormSym p cfg) ?_ ?_ ?_ ?_
    · intro cfg hcfg
      simp only [S, mem_fakeFlatFinset] at hcfg ⊢
      exact isFakeFlat_electricTwoFormSym p hcfg
    · intro c₁ _ c₂ _ heq
      have h1 := congrArg (electricTwoFormSym p) heq
      simpa using h1
    · intro cfg hcfg
      refine ⟨electricTwoFormSym p cfg, ?_, electricTwoFormSym_involutive p cfg⟩
      simp only [S, mem_fakeFlatFinset] at hcfg ⊢
      exact isFakeFlat_electricTwoFormSym p hcfg
    · intro cfg _
      rfl
  have hneg : ∀ cfg ∈ S, g (electricTwoFormSym p cfg) = -g cfg := by
    intro cfg _
    simp only [g, electricTwoFormSym_m, totalAction_electricTwoFormSym,
      polyakovPlane_electricTwoFormSym_self]
    ring
  have h2 : ∑ cfg ∈ S, g cfg = -∑ cfg ∈ S, g cfg :=
    calc
      ∑ cfg ∈ S, g cfg = ∑ cfg ∈ S, g (electricTwoFormSym p cfg) := hbij
      _ = ∑ cfg ∈ S, -g cfg := Finset.sum_congr rfl hneg
      _ = -∑ cfg ∈ S, g cfg := Finset.sum_neg_distrib g
  linear_combination h2 / 2

/-- Partial face state sum $W_{O_2}(J_2; m) = \sum_n e^{-J_2 S_2(m, n)} O_2(m, n)$ over all
compatible fake-flat face fields (`main.tex:263`). -/
noncomputable def faceSectorWeight {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (O₂ : GaugeConfig D L → ℂ) (J₂ : ℝ) (m : LinkField D L) : ℂ :=
  ∑ n ∈ compatibleFaceFinset m,
    ((Real.exp (-J₂ * cubeAction ⟨m, n⟩) : ℝ) : ℂ) * O₂ ⟨m, n⟩

/-- Canonical topological-sector face weight $W_{O_2, Q}(J_2)$ evaluated at
`canonicalSectorLink s` (`main.tex:266`). -/
noncomputable def sectorWeight {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (O₂ : GaugeConfig D L → ℂ) (J₂ : ℝ) (s : TopologicalSector D) : ℂ :=
  faceSectorWeight O₂ J₂ (canonicalSectorLink s)

theorem faceSectorWeight_def {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (O₂ : GaugeConfig D L → ℂ) (J₂ : ℝ) (m : LinkField D L) :
    faceSectorWeight O₂ J₂ m =
      ∑ n ∈ compatibleFaceFinset m,
        ((Real.exp (-J₂ * cubeAction ⟨m, n⟩) : ℝ) : ℂ) * O₂ ⟨m, n⟩ := rfl

theorem sectorWeight_def {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (O₂ : GaugeConfig D L → ℂ) (J₂ : ℝ) (s : TopologicalSector D) :
    sectorWeight (L := L) O₂ J₂ s = faceSectorWeight O₂ J₂ (canonicalSectorLink s) := rfl

/-- Predicate stating that $O_1(m)$ depends solely on plaquette observables $f_{\mu\nu}(x)$
(`main.tex:257`). -/
def IsPlaquetteObservable {D : ℕ} {L : Fin D → ℕ} (O₁ : LinkField D L → ℂ) : Prop :=
  ∀ m₁ m₂ : LinkField D L,
    (∀ (p : OrientedPair D) (x : TorusSite D L), plaquette m₁ p x = plaquette m₂ p x) →
    O₁ m₁ = O₁ m₂

/-- Predicate stating that $O_2(m, n)$ is invariant under site gauge transformations and link moves
on fake-flat configurations (`main.tex:258`). -/
def IsLinkMoveGaugeInvariant {D : ℕ} {L : Fin D → ℕ} (O₂ : GaugeConfig D L → ℂ) : Prop :=
  (∀ (ξ : TorusSite D L → ZMod 4) (cfg : GaugeConfig D L),
      IsFakeFlat cfg → O₂ (siteGaugeTransform ξ cfg) = O₂ cfg) ∧
    (∀ (ψ : LinkField D L) (cfg : GaugeConfig D L),
      IsFakeFlat cfg → O₂ (linkMove ψ cfg) = O₂ cfg)

/-- Any function of cube observables $g_{\mu\nu\rho}(x)$ satisfies `IsLinkMoveGaugeInvariant`
(`main.tex:258`). -/
theorem isLinkMoveGaugeInvariant_of_cube_dep {D : ℕ} {L : Fin D → ℕ}
    {O₂ : GaugeConfig D L → ℂ}
    (hcube : ∀ c₁ c₂ : GaugeConfig D L,
      (∀ t x, cubeObservable c₁ t x = cubeObservable c₂ t x) → O₂ c₁ = O₂ c₂) :
    IsLinkMoveGaugeInvariant O₂ := by
  refine ⟨fun ξ cfg h ↦ hcube _ _ fun t x ↦ cubeObservable_siteGaugeTransform ξ h t x,
    fun ψ cfg h ↦ hcube _ _ fun t x ↦ cubeObservable_linkMove ψ h t x⟩

/-- Site-gauge invariance of `faceSectorWeight` (`main.tex:266`). -/
theorem faceSectorWeight_siteGaugeLink {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {O₂ : GaugeConfig D L → ℂ} (hO₂ : IsLinkMoveGaugeInvariant O₂) (J₂ : ℝ)
    (ξ : TorusSite D L → ZMod 4) (m : LinkField D L) :
    faceSectorWeight O₂ J₂ (siteGaugeLink ξ m) = faceSectorWeight O₂ J₂ m := by
  unfold faceSectorWeight
  symm
  refine Finset.sum_bij (fun n _ ↦ (siteGaugeTransform ξ ⟨m, n⟩).n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_compatibleFaceFinset] at hn ⊢
    exact isFakeFlat_siteGaugeTransform ξ hn
  · intro n₁ _ n₂ _ heq
    funext p x
    have h1 := congrFun (congrFun heq p) x
    simp only [siteGaugeTransform_def] at h1
    calc
      n₁ p x = (zmod4Sign (ξ x) * zmod4Sign (ξ x)) * n₁ p x := by
        rw [zmod4Sign_mul_self, one_mul]
      _ = zmod4Sign (ξ x) * (zmod4Sign (ξ x) * n₁ p x) := by ring
      _ = zmod4Sign (ξ x) * (zmod4Sign (ξ x) * n₂ p x) := by rw [h1]
      _ = (zmod4Sign (ξ x) * zmod4Sign (ξ x)) * n₂ p x := by ring
      _ = n₂ p x := by rw [zmod4Sign_mul_self, one_mul]
  · intro n' hn'
    simp only [mem_compatibleFaceFinset] at hn'
    let n₀ := (siteGaugeTransform (-ξ) ⟨siteGaugeLink ξ m, n'⟩).n
    refine ⟨n₀, ?_, ?_⟩
    · simp only [mem_compatibleFaceFinset]
      have hm_inv : siteGaugeLink (-ξ) (siteGaugeLink ξ m) = m := by
        rw [← siteGaugeLink_add, add_neg_cancel, siteGaugeLink_zero]
      have hff0 := isFakeFlat_siteGaugeTransform (-ξ) hn'
      simpa [siteGaugeTransform_def, hm_inv, n₀] using hff0
    · funext p x
      simp only [n₀, siteGaugeTransform_def, Pi.neg_apply, zmod4Sign_neg]
      calc
        zmod4Sign (ξ x) * (zmod4Sign (ξ x) * n' p x) =
          (zmod4Sign (ξ x) * zmod4Sign (ξ x)) * n' p x := by ring
        _ = n' p x := by rw [zmod4Sign_mul_self, one_mul]
  · intro n hn
    simp only [mem_compatibleFaceFinset] at hn
    have hcfg : (⟨siteGaugeLink ξ m, (siteGaugeTransform ξ ⟨m, n⟩).n⟩ : GaugeConfig D L) =
        siteGaugeTransform ξ ⟨m, n⟩ := rfl
    rw [hcfg, cubeAction_siteGaugeTransform ξ hn, hO₂.1 ξ ⟨m, n⟩ hn]

/-- Link-move invariance of `faceSectorWeight` (`main.tex:266`). -/
theorem faceSectorWeight_linkMove {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {O₂ : GaugeConfig D L → ℂ} (hO₂ : IsLinkMoveGaugeInvariant O₂) (J₂ : ℝ)
    (ψ : LinkField D L) (m : LinkField D L) :
    faceSectorWeight O₂ J₂ (fun μ x ↦ m μ x + 2 * ψ μ x) = faceSectorWeight O₂ J₂ m := by
  unfold faceSectorWeight
  symm
  refine Finset.sum_bij (fun n _ ↦ (linkMove ψ ⟨m, n⟩).n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_compatibleFaceFinset] at hn ⊢
    exact isFakeFlat_linkMove ψ hn
  · intro n₁ _ n₂ _ heq
    funext p x
    have h1 := congrFun (congrFun heq p) x
    simp only [linkMove_def] at h1
    exact add_right_cancel h1
  · intro n' hn'
    simp only [mem_compatibleFaceFinset] at hn'
    let m' : LinkField D L := fun μ x ↦ m μ x + 2 * ψ μ x
    let n₀ := (linkMove (-ψ) ⟨m', n'⟩).n
    refine ⟨n₀, ?_, ?_⟩
    · simp only [mem_compatibleFaceFinset]
      have hff0 := isFakeFlat_linkMove (-ψ) hn'
      have hm_inv : (linkMove (-ψ) ⟨m', n'⟩).m = m := by
        funext μ x
        simp only [linkMove_m, m', Pi.neg_apply]
        ring
      exact hm_inv ▸ hff0
    · have hcancel : linkMove ψ (linkMove (-ψ) ⟨m', n'⟩) = ⟨m', n'⟩ := by
        rw [← linkMove_add, neg_add_cancel, linkMove_zero]
      have hm_inv : (linkMove (-ψ) ⟨m', n'⟩).m = m := by
        funext μ x
        simp only [linkMove_m, m', Pi.neg_apply]
        ring
      have hpair : (⟨m, n₀⟩ : GaugeConfig D L) = linkMove (-ψ) ⟨m', n'⟩ := by
        apply GaugeConfig.ext
        · exact hm_inv.symm
        · rfl
      rw [hpair, hcancel]
  · intro n hn
    simp only [mem_compatibleFaceFinset] at hn
    have hcfg : (⟨fun μ x ↦ m μ x + 2 * ψ μ x, (linkMove ψ ⟨m, n⟩).n⟩ : GaugeConfig D L) =
        linkMove ψ ⟨m, n⟩ := rfl
    rw [hcfg, cubeAction_linkMove ψ hn, hO₂.2 ψ ⟨m, n⟩ hn]

/-- For every fake-flat link field $m$, $W_{O_2}(J_2; m)$ depends on $m$ solely through its
topological charge sector $Q$ (`main.tex:266`). -/
theorem faceSectorWeight_eq_sectorWeight {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {O₂ : GaugeConfig D L → ℂ} (hO₂ : IsLinkMoveGaugeInvariant O₂) (J₂ : ℝ)
    {m : LinkField D L} (hm : IsFakeFlatLink m) :
    faceSectorWeight O₂ J₂ m = sectorWeight O₂ J₂ (sectorOfLink m) := by
  rcases (exists_isFakeFlat_iff_isFakeFlatLink m).mpr hm with ⟨n, hn⟩
  have hcan := isFakeFlat_canonicalSectorLink (L := L) (sectorOfLink m)
  have hsec : sectorOfLink (canonicalSectorLink (L := L) (sectorOfLink m)) = sectorOfLink m :=
    sectorOfLink_canonicalSectorLink (sectorOfLink m)
  rcases exists_gauge_and_moves_of_eq_sector hcan hn hsec with ⟨ξ, ψ, χ, _, heq⟩
  have hm_eq : m =
      (linkMove ψ (siteGaugeTransform ξ ⟨canonicalSectorLink (sectorOfLink m), 0⟩)).m :=
    (congrArg GaugeConfig.m heq).symm
  have hm_fun : (linkMove ψ (siteGaugeTransform ξ ⟨canonicalSectorLink (sectorOfLink m), 0⟩)).m =
      fun μ x ↦ (siteGaugeLink ξ (canonicalSectorLink (sectorOfLink m))) μ x + 2 * ψ μ x := rfl
  conv_lhs =>
    rw [hm_eq, hm_fun, faceSectorWeight_linkMove hO₂, faceSectorWeight_siteGaugeLink hO₂]
  rfl

/-! ### 2. Exact Site-Gauge Orbit Cardinalities and Wegner Model Reduction -/

/-- A site gauge transformation fixes a link field $m$ iff $\xi$ is spatially constant. -/
theorem siteGaugeLink_eq_self_iff_const {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (ξ : TorusSite D L → ZMod 4) (m : LinkField D L) :
    siteGaugeLink ξ m = m ↔ ∀ x : TorusSite D L, ξ x = ξ 0 := by
  constructor
  · intro h
    refine fun x ↦ torusSite_eq_of_unitVec_invariant ξ (fun ν z ↦ ?_) x 0
    have hz := congrFun (congrFun h ν) z
    simp only [siteGaugeLink_def] at hz
    linear_combination hz
  · intro hconst
    funext μ x
    simp only [siteGaugeLink_def, hconst (x + unitVec L μ), hconst x]
    ring

/-- Site-gauge orbit of a link configuration $m$. -/
def siteGaugeOrbit {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)] (m : LinkField D L) :
    Finset (LinkField D L) :=
  Finset.univ.image (fun ξ : TorusSite D L → ZMod 4 ↦ siteGaugeLink ξ m)

/-- Exact site-gauge orbit cardinality: every link gauge orbit has $4^{N_0 - 1}$ representatives,
where $N_0 = \prod_\mu L_\mu$ is the number of lattice sites (`main.tex:278`, repaired from $N_1$
links to $N_0$ sites). -/
theorem card_siteGaugeOrbit {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)] (m : LinkField D L) :
    (siteGaugeOrbit m).card = 4 ^ (Fintype.card (TorusSite D L) - 1) := by
  let N₀ := Fintype.card (TorusSite D L)
  have hN₀ : 1 ≤ N₀ := Fintype.card_pos
  have hfib : ∀ m' ∈ siteGaugeOrbit m,
      (Finset.univ.filter (fun ξ : TorusSite D L → ZMod 4 ↦ siteGaugeLink ξ m = m')).card = 4 := by
    intro m' hm'
    rcases Finset.mem_image.mp hm' with ⟨ξ₀, _, rfl⟩
    have heq_set : Finset.univ.filter
        (fun ξ : TorusSite D L → ZMod 4 ↦ siteGaugeLink ξ m = siteGaugeLink ξ₀ m) =
        Finset.univ.image (fun c : ZMod 4 ↦ fun x : TorusSite D L ↦ ξ₀ x + c) := by
      ext ξ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        refine ⟨ξ 0 - ξ₀ 0, ?_⟩
        funext x
        have hdiff : siteGaugeLink (ξ - ξ₀) m = m := by
          have h1 : siteGaugeLink (-ξ₀) (siteGaugeLink ξ m) =
              siteGaugeLink (-ξ₀) (siteGaugeLink ξ₀ m) := congrArg (siteGaugeLink (-ξ₀)) h
          rw [← siteGaugeLink_add, ← siteGaugeLink_add, add_neg_cancel, siteGaugeLink_zero] at h1
          simpa [sub_eq_add_neg] using h1
        have hc := (siteGaugeLink_eq_self_iff_const (ξ - ξ₀) m).mp hdiff x
        simp only [Pi.sub_apply] at hc
        linear_combination -hc
      · rintro ⟨c, rfl⟩
        funext μ x
        simp only [siteGaugeLink_def]
        ring
    rw [heq_set, Finset.card_image_of_injective]
    · simp
    · intro c₁ c₂ hc
      exact add_left_cancel (congrFun hc 0)
  have htot := Finset.card_eq_sum_card_fiberwise
    (f := fun ξ : TorusSite D L → ZMod 4 ↦ siteGaugeLink ξ m)
    (s := Finset.univ) (t := siteGaugeOrbit m)
    (fun ξ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ ξ))
  have hcard_univ : (Finset.univ : Finset (TorusSite D L → ZMod 4)).card = 4 ^ N₀ := by
    simp [N₀]
  rw [hcard_univ, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at htot
  have hpow : 4 ^ N₀ = 4 ^ (N₀ - 1) * 4 := by
    conv_lhs => rw [← Nat.sub_add_cancel hN₀, pow_succ]
  exact Nat.mul_right_cancel (by decide : 0 < 4) (htot.symm.trans hpow)

private lemma even_diff_bool (b0 fx f0 : Bool) :
    2 * (((if b0 then (1 : ZMod 4) else 0) + if fx then 2 else 0) -
      ((if b0 then 1 else 0) + if f0 then 2 else 0)) = 0 := by
  revert b0 fx f0
  decide

private lemma bool_parity_reconstruct (b0 f0 : Bool) :
    decide ((((if b0 then (1 : ZMod 4) else 0) + if f0 then 2 else 0)).val % 2 = 1) = b0 := by
  revert b0 f0
  decide

private lemma bool_highbit_reconstruct (b0 fx : Bool) :
    decide ((((if b0 then (1 : ZMod 4) else 0) + if fx then 2 else 0)).val ≥ 2) = fx := by
  revert b0 fx
  decide

/-- Exact count of even-link representatives in a trivial-sector site-gauge orbit: $2^{N_0 - 1}$
representatives have all $m_\mu(x)$ even (`main.tex:278`, repaired from $N_1$ to $N_0$). -/
theorem card_even_in_siteGaugeOrbit {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {m₀ : LinkField D L} (hm₀ : IsEvenLinkField m₀) :
    ((siteGaugeOrbit m₀).filter IsEvenLinkField).card =
      2 ^ (Fintype.card (TorusSite D L) - 1) := by
  let N₀ := Fintype.card (TorusSite D L)
  have hN₀ : 1 ≤ N₀ := Fintype.card_pos
  let E := Finset.univ.filter
    (fun ξ : TorusSite D L → ZMod 4 ↦ IsEvenLinkField (siteGaugeLink ξ m₀))
  have himg : (siteGaugeOrbit m₀).filter IsEvenLinkField =
      E.image (fun ξ ↦ siteGaugeLink ξ m₀) := by
    ext m'
    simp only [Finset.mem_filter, siteGaugeOrbit, Finset.mem_image, Finset.mem_univ, true_and, E]
    constructor
    · rintro ⟨⟨ξ, rfl⟩, hev⟩
      exact ⟨ξ, hev, rfl⟩
    · rintro ⟨ξ, hev, rfl⟩
      exact ⟨⟨ξ, rfl⟩, hev⟩
  have hE_iff : ∀ ξ : TorusSite D L → ZMod 4,
      ξ ∈ E ↔ ∀ x : TorusSite D L, 2 * (ξ x - ξ 0) = 0 := by
    intro ξ
    have hmem : ξ ∈ E ↔ IsEvenLinkField (siteGaugeLink ξ m₀) :=
      ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, h⟩⟩
    rw [hmem]
    simp only [isEvenLinkField_iff, siteGaugeLink_def]
    constructor
    · intro h x
      have hconst := torusSite_eq_of_unitVec_invariant
        (fun z ↦ 2 * (ξ z - ξ 0)) (fun ν z ↦ ?_) x 0
      · simpa using hconst
      · have hz := h ν z
        have hdist : 2 * (m₀ ν z + ξ (z + unitVec L ν) - ξ z) =
            2 * m₀ ν z + (2 * (ξ (z + unitVec L ν) - ξ 0) - 2 * (ξ z - ξ 0)) := by ring
        rw [hdist, hm₀ ν z, zero_add] at hz
        exact sub_eq_zero.mp hz
    · intro h μ x
      have hdist : 2 * (m₀ μ x + ξ (x + unitVec L μ) - ξ x) =
          2 * m₀ μ x + 2 * (ξ (x + unitVec L μ) - ξ 0) - 2 * (ξ x - ξ 0) := by ring
      rw [hdist, hm₀ μ x, h (x + unitVec L μ), h x]
      simp
  have hE_card : E.card = 2 * 2 ^ N₀ := by
    let equivE : { ξ : TorusSite D L → ZMod 4 // ξ ∈ E } ≃
        Bool × (TorusSite D L → Bool) :=
      { toFun := fun ⟨ξ, _⟩ ↦
          (decide ((ξ 0).val % 2 = 1), fun x ↦ decide ((ξ x).val ≥ 2))
        invFun := fun ⟨b0, f⟩ ↦
          ⟨fun x ↦ (if b0 then 1 else 0) + (if f x then 2 else 0),
            (hE_iff _).mpr fun x ↦ even_diff_bool b0 (f x) (f 0)⟩
        left_inv := fun ⟨ξ, hξ⟩ ↦ by
          apply Subtype.ext
          funext x
          have hx := (hE_iff ξ).mp hξ x
          have hgen : ∀ a b : ZMod 4, 2 * (a - b) = 0 →
              (if decide (b.val % 2 = 1) then (1 : ZMod 4) else 0) +
                (if decide (a.val ≥ 2) then 2 else 0) = a := by decide
          exact hgen (ξ x) (ξ 0) hx
        right_inv := fun ⟨b0, f⟩ ↦
          Prod.ext (bool_parity_reconstruct b0 (f 0))
            (funext fun x ↦ bool_highbit_reconstruct b0 (f x)) }
    have hc := Fintype.card_congr equivE
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun] at hc
    exact hc
  have hfib : ∀ m' ∈ (siteGaugeOrbit m₀).filter IsEvenLinkField,
      (E.filter (fun ξ ↦ siteGaugeLink ξ m₀ = m')).card = 4 := by
    intro m' hm'
    rw [himg] at hm'
    rcases Finset.mem_image.mp hm' with ⟨ξ₀, hξ₀, rfl⟩
    have heq_set : E.filter (fun ξ ↦ siteGaugeLink ξ m₀ = siteGaugeLink ξ₀ m₀) =
        Finset.univ.image (fun c : ZMod 4 ↦ fun x : TorusSite D L ↦ ξ₀ x + c) := by
      ext ξ
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩
        refine ⟨ξ 0 - ξ₀ 0, ?_⟩
        funext x
        have hdiff : siteGaugeLink (ξ - ξ₀) m₀ = m₀ := by
          have h1 : siteGaugeLink (-ξ₀) (siteGaugeLink ξ m₀) =
              siteGaugeLink (-ξ₀) (siteGaugeLink ξ₀ m₀) := congrArg (siteGaugeLink (-ξ₀)) h
          rw [← siteGaugeLink_add, ← siteGaugeLink_add, add_neg_cancel, siteGaugeLink_zero] at h1
          simpa [sub_eq_add_neg] using h1
        have hc := (siteGaugeLink_eq_self_iff_const (ξ - ξ₀) m₀).mp hdiff x
        simp only [Pi.sub_apply] at hc
        linear_combination -hc
      · rintro ⟨c, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [hE_iff]
          intro x
          have hx0 := (hE_iff ξ₀).mp hξ₀ x
          have hsub : (ξ₀ x + c) - (ξ₀ 0 + c) = ξ₀ x - ξ₀ 0 := by ring
          rw [hsub]
          exact hx0
        · funext μ x
          simp only [siteGaugeLink_def]
          ring
    rw [heq_set, Finset.card_image_of_injective]
    · simp
    · intro c₁ c₂ hc
      exact add_left_cancel (congrFun hc 0)
  have htot := Finset.card_eq_sum_card_fiberwise
    (f := fun ξ : TorusSite D L → ZMod 4 ↦ siteGaugeLink ξ m₀)
    (s := E) (t := (siteGaugeOrbit m₀).filter IsEvenLinkField)
    (fun ξ hξ ↦ by
      rw [himg]
      exact Finset.mem_image_of_mem _ hξ)
  rw [hE_card, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at htot
  have hpow : 2 * 2 ^ N₀ = 2 ^ (N₀ - 1) * 4 := by
    conv_lhs => rw [← Nat.sub_add_cancel hN₀, pow_succ]
    ring
  exact Nat.mul_right_cancel (by decide : 0 < 4) (htot.symm.trans hpow)

/-- Wegner $\mathbb{Z}_2$ lattice gauge configuration $b_\mu(x) \in \mathrm{Bool}$, embedded into
even $\mathbb{Z}_4$ links via `false ↦ 0`, `true ↦ 2` (`main.tex:278-281`). -/
abbrev WegnerConfig (D : ℕ) (L : Fin D → ℕ) : Type :=
  Fin D → TorusSite D L → Bool

/-- Embedding of a Wegner $\mathbb{Z}_2$ configuration into `LinkField D L` with even values
$\{0, 2\}$. -/
def wegnerToLink {D : ℕ} {L : Fin D → ℕ} (b : WegnerConfig D L) : LinkField D L :=
  fun μ x ↦ if b μ x then 2 else 0

theorem wegnerToLink_def {D : ℕ} {L : Fin D → ℕ} (b : WegnerConfig D L) :
    wegnerToLink b = fun μ x ↦ if b μ x then 2 else 0 := rfl

private lemma two_mul_ite_two_zero (u : Bool) : 2 * (if u then (2 : ZMod 4) else 0) = 0 := by
  revert u
  decide

theorem isEvenLinkField_wegnerToLink {D : ℕ} {L : Fin D → ℕ} (b : WegnerConfig D L) :
    IsEvenLinkField (wegnerToLink b) :=
  fun μ x ↦ two_mul_ite_two_zero (b μ x)

theorem isFakeFlatLink_wegnerToLink {D : ℕ} {L : Fin D → ℕ} (b : WegnerConfig D L) :
    IsFakeFlatLink (wegnerToLink b) :=
  two_mul_plaquette_of_isEvenLinkField (isEvenLinkField_wegnerToLink b)

@[simp]
theorem sectorOfLink_wegnerToLink {D : ℕ} {L : Fin D → ℕ}
    (b : WegnerConfig D L) :
    sectorOfLink (wegnerToLink b) = fun _ ↦ false := by
  funext μ
  have heven : 2 * polyakovSum (wegnerToLink b) μ 0 = 0 := by
    simp_rw [polyakovSum_def]
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j _ ↦ isEvenLinkField_wegnerToLink b μ _
  simp only [sectorOfLink_def]
  rcases (two_mul_eq_zero_iff _).mp heven with h0 | h2
  · rw [h0]
    decide
  · rw [h2]
    decide

/-- Wegner model state sum $Z^{\mathrm{Wegner}}_{O_1}(J_1)$ (`main.tex:280`). -/
noncomputable def wegnerStateSum {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (O₁ : LinkField D L → ℂ) (J₁ : ℝ) : ℂ :=
  ∑ b : WegnerConfig D L,
    ((Real.exp (-J₁ * plaquetteAction (wegnerToLink b)) : ℝ) : ℂ) * O₁ (wegnerToLink b)

/-- Wegner model partition function $Z^{\mathrm{Wegner}}(J_1)$ (`main.tex:285`). -/
noncomputable def wegnerPartitionFn {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)] (J₁ : ℝ) : ℂ :=
  wegnerStateSum (D := D) (L := L) (fun _ ↦ 1) J₁

theorem wegnerStateSum_def {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (O₁ : LinkField D L → ℂ) (J₁ : ℝ) :
    wegnerStateSum O₁ J₁ =
      ∑ b : WegnerConfig D L,
        ((Real.exp (-J₁ * plaquetteAction (wegnerToLink b)) : ℝ) : ℂ) * O₁ (wegnerToLink b) := rfl

theorem wegnerPartitionFn_def {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)] (J₁ : ℝ) :
    wegnerPartitionFn (D := D) (L := L) J₁ = wegnerStateSum (D := D) (L := L) (fun _ ↦ 1) J₁ :=
  rfl

/-- Wegner model expectation $\langle O_1 \rangle_{\mathrm{Wegner}}$ (`main.tex:285`). -/
noncomputable def wegnerExpectation {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (O₁ : LinkField D L → ℂ) (J₁ : ℝ) : ℂ :=
  wegnerStateSum O₁ J₁ / wegnerPartitionFn (D := D) (L := L) J₁

theorem wegnerPartitionFn_pos {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)] (J₁ : ℝ) :
    0 < (wegnerPartitionFn (D := D) (L := L) J₁).re ∧
      wegnerPartitionFn (D := D) (L := L) J₁ ≠ 0 := by
  unfold wegnerPartitionFn wegnerStateSum
  have hsum :
      (∑ b : WegnerConfig D L,
        ((Real.exp (-J₁ * plaquetteAction (wegnerToLink b)) : ℝ) : ℂ) * 1) =
      ((∑ b : WegnerConfig D L, Real.exp (-J₁ * plaquetteAction (wegnerToLink b)) : ℝ) : ℂ) := by
    simp only [mul_one, ← Complex.ofReal_sum]
  rw [hsum]
  have hpos : 0 < ∑ b : WegnerConfig D L, Real.exp (-J₁ * plaquetteAction (wegnerToLink b)) :=
    Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty
  refine ⟨by rw [Complex.ofReal_re]; exact hpos, ?_⟩
  exact_mod_cast ne_of_gt hpos

/-- Sector sum invariance: for any plaquette-only observable $O_1$, $\sum_{m \mid Q}
e^{-J_1 S_1(m)} O_1(m)$ is independent of the sector $Q$ (`main.tex:274`). -/
theorem sum_sectorLinkFinset_eq_trivial {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {O₁ : LinkField D L → ℂ} (hO₁ : IsPlaquetteObservable O₁) (J₁ : ℝ)
    (s : TopologicalSector D) :
    (∑ m ∈ sectorLinkFinset D L s,
        ((Real.exp (-J₁ * plaquetteAction m) : ℝ) : ℂ) * O₁ m) =
      ∑ m ∈ sectorLinkFinset D L (fun _ ↦ false),
        ((Real.exp (-J₁ * plaquetteAction m) : ℝ) : ℂ) * O₁ m := by
  let shift : LinkField D L → LinkField D L := fun m ↦ m + canonicalSectorLink s
  let unshift : LinkField D L → LinkField D L := fun m ↦ m - canonicalSectorLink s
  symm
  refine Finset.sum_bij (fun m _ ↦ shift m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [sectorLinkFinset, fakeFlatLinkFinset, Finset.mem_filter, Finset.mem_univ,
      true_and] at hm ⊢
    refine ⟨fun p x ↦ ?_, ?_⟩
    · rw [plaquette_add, plaquette_canonicalSectorLink, add_zero]
      exact hm.1 p x
    · funext μ
      have hps1 : polyakovSum (shift m) μ 0 =
          polyakovSum m μ 0 + polyakovSum (canonicalSectorLink (L := L) s) μ 0 := by
        unfold shift
        simp_rw [polyakovSum_def]
        simp only [Pi.add_apply, Finset.sum_add_distrib]
      have hps : polyakovSum (shift m) μ 0 = polyakovSum m μ 0 + if s μ then 1 else 0 := by
        rw [hps1, polyakovSum_canonicalSectorLink]
      have hm0 : decide ((polyakovSum m μ 0).val % 2 = 1) = false := congrFun hm.2 μ
      simp only [sectorOfLink_def, hps]
      have hgen : ∀ (a : ZMod 4) (b : Bool),
          decide (a.val % 2 = 1) = false →
          decide ((a + if b then 1 else 0).val % 2 = 1) = b := by decide
      exact hgen (polyakovSum m μ 0) (s μ) hm0
  · intro m₁ _ m₂ _ heq
    have h1 : unshift (shift m₁) = unshift (shift m₂) := congrArg unshift heq
    simpa [shift, unshift] using h1
  · intro m' hm'
    simp only [sectorLinkFinset, fakeFlatLinkFinset, Finset.mem_filter, Finset.mem_univ,
      true_and] at hm'
    refine ⟨unshift m', ?_, by simp [shift, unshift]⟩
    simp only [sectorLinkFinset, fakeFlatLinkFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun p x ↦ ?_, ?_⟩
    · rw [plaquette_sub, plaquette_canonicalSectorLink, sub_zero]
      exact hm'.1 p x
    · funext μ
      have hps1 : polyakovSum (unshift m') μ 0 =
          polyakovSum m' μ 0 - polyakovSum (canonicalSectorLink (L := L) s) μ 0 := by
        unfold unshift
        simp_rw [polyakovSum_def]
        simp only [Pi.sub_apply, Finset.sum_sub_distrib]
      have hps : polyakovSum (unshift m') μ 0 = polyakovSum m' μ 0 - if s μ then 1 else 0 := by
        rw [hps1, polyakovSum_canonicalSectorLink]
      have hm0 : decide ((polyakovSum m' μ 0).val % 2 = 1) = s μ := congrFun hm'.2 μ
      simp only [sectorOfLink_def, hps, ← hm0]
      have hgen : ∀ a : ZMod 4,
          decide ((a - if decide (a.val % 2 = 1) then 1 else 0).val % 2 = 1) = false := by decide
      exact hgen (polyakovSum m' μ 0)
  · intro m _
    have hplaq : ∀ p x, plaquette m p x = plaquette (shift m) p x := by
      intro p x
      simp [shift, plaquette_add, plaquette_canonicalSectorLink]
    have hact : plaquetteAction m = plaquetteAction (shift m) := by
      simp_rw [plaquetteAction_def]
      apply congrArg Neg.neg
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hplaq p x]
    rw [hact, hO₁ m (shift m) hplaq]

private lemma liftBool_not_sub (a b : Bool) :
    (if !a then (1 : ZMod 4) else 0) - (if !b then 1 else 0) =
      -((if a then 1 else 0) - (if b then 1 else 0)) := by
  revert a b
  decide

private lemma xor_invariant_of_link_eq (bv b0v ξ1 ξ0 ξ01 ξ00 : Bool)
    (h : (if bv then (2 : ZMod 4) else 0) + (if ξ1 then 1 else 0) - (if ξ0 then 1 else 0) =
      (if b0v then 2 else 0) + (if ξ01 then 1 else 0) - (if ξ00 then 1 else 0)) :
    Bool.xor ξ1 ξ01 = Bool.xor ξ0 ξ00 := by
  revert bv b0v ξ1 ξ0 ξ01 ξ00 h
  decide

private lemma bool_eq_of_xor_false (a b : Bool) (h : Bool.xor a b = false) : a = b := by
  revert a b h
  decide

private lemma bool_eq_not_of_xor_ne_false (a b a0 b0 : Bool)
    (hx : Bool.xor a b = Bool.xor a0 b0) (h0 : ¬(Bool.xor a0 b0 = false)) : a = !b := by
  revert a b a0 b0 hx h0
  decide

private lemma bool_eq_of_two_ite_eq (a b : Bool)
    (h : (if a then (2 : ZMod 4) else 0) = if b then 2 else 0) : a = b := by
  revert a b h
  decide

private lemma bool_ne_not_self (a : Bool) : a ≠ !a := by
  revert a
  decide

/-- Reduction of the trivial-sector link sum to the Wegner $\mathbb{Z}_2$ gauge model with exact
prefactor $2^{N_0 - 1}$ (`main.tex:278-281`). -/
theorem sum_trivialSector_eq_wegnerStateSum {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {O₁ : LinkField D L → ℂ} (hO₁ : IsPlaquetteObservable O₁) (J₁ : ℝ) :
    (∑ m ∈ sectorLinkFinset D L (fun _ ↦ false),
        ((Real.exp (-J₁ * plaquetteAction m) : ℝ) : ℂ) * O₁ m) =
      (2 ^ (Fintype.card (TorusSite D L) - 1) : ℂ) * wegnerStateSum O₁ J₁ := by
  let N₀ := Fintype.card (TorusSite D L)
  have hN₀ : 1 ≤ N₀ := Fintype.card_pos
  let liftBool : (TorusSite D L → Bool) → (TorusSite D L → ZMod 4) :=
    fun ξb x ↦ if ξb x then 1 else 0
  let Φ : (TorusSite D L → Bool) × WegnerConfig D L → LinkField D L :=
    fun p ↦ siteGaugeLink (liftBool p.1) (wegnerToLink p.2)
  let g : LinkField D L → ℂ := fun m ↦
    ((Real.exp (-J₁ * plaquetteAction m) : ℝ) : ℂ) * O₁ m
  have hΦ_mem : ∀ p : (TorusSite D L → Bool) × WegnerConfig D L,
      Φ p ∈ sectorLinkFinset D L (fun _ ↦ false) := by
    intro ⟨ξb, b⟩
    simp only [sectorLinkFinset, fakeFlatLinkFinset, Finset.mem_filter, Finset.mem_univ,
      true_and, Φ]
    refine ⟨fun q x ↦ ?_, ?_⟩
    · rw [plaquette_siteGaugeLink]
      exact isFakeFlatLink_wegnerToLink b q x
    · rw [sectorOfLink_siteGaugeLink, sectorOfLink_wegnerToLink]
  have hgen_even : ∀ z d : ZMod 4, 2 * (z - d) = 0 →
      (if decide (z - d = 2) then (2 : ZMod 4) else 0) + d = z := by
    decide
  have hfib_card : ∀ m ∈ sectorLinkFinset D L (fun _ ↦ false),
      (Finset.univ.filter (fun p : (TorusSite D L → Bool) × WegnerConfig D L ↦ Φ p = m)).card =
        2 := by
    intro m hm
    simp only [sectorLinkFinset, fakeFlatLinkFinset, Finset.mem_filter, Finset.mem_univ,
      true_and] at hm
    let ξ₀ := torusPotential m
    let ξb₀ : TorusSite D L → Bool := fun x ↦ decide ((ξ₀ x).val % 2 = 1)
    have hdiff_even : ∀ μ x,
        2 * (m μ x - (liftBool ξb₀ (x + unitVec L μ) - liftBool ξb₀ x)) = 0 := by
      intro μ x
      have hpot := two_mul_sub_torusPotential_coboundary hm.1 hm.2 μ x
      have hmod : ∀ a b : ZMod 4,
          2 * ((if decide (a.val % 2 = 1) then (1 : ZMod 4) else 0) - a) = 0 ∧
          2 * ((if decide (b.val % 2 = 1) then (1 : ZMod 4) else 0) - b) = 0 := by decide
      rcases hmod (ξ₀ (x + unitVec L μ)) (ξ₀ x) with ⟨ha, hb⟩
      have hlin : 2 * (m μ x - (liftBool ξb₀ (x + unitVec L μ) - liftBool ξb₀ x)) =
          2 * (m μ x - (ξ₀ (x + unitVec L μ) - ξ₀ x)) -
            2 * ((if decide ((ξ₀ (x + unitVec L μ)).val % 2 = 1) then (1 : ZMod 4) else 0) -
              ξ₀ (x + unitVec L μ)) +
            2 * ((if decide ((ξ₀ x).val % 2 = 1) then (1 : ZMod 4) else 0) - ξ₀ x) := by
        simp only [liftBool, ξb₀]
        ring
      rw [hlin, hpot, ha, hb]
      simp
    let b₀ : WegnerConfig D L := fun μ x ↦
      decide (m μ x - (liftBool ξb₀ (x + unitVec L μ) - liftBool ξb₀ x) = 2)
    have hp₀ : Φ (ξb₀, b₀) = m := by
      funext μ x
      simp only [Φ, siteGaugeLink_def, wegnerToLink, b₀]
      simpa [add_sub_assoc] using
        hgen_even (m μ x) (liftBool ξb₀ (x + unitVec L μ) - liftBool ξb₀ x) (hdiff_even μ x)
    let ξb₁ : TorusSite D L → Bool := fun x ↦ !(ξb₀ x)
    let b₁ : WegnerConfig D L := fun μ x ↦
      decide (m μ x - (liftBool ξb₁ (x + unitVec L μ) - liftBool ξb₁ x) = 2)
    have hp₁ : Φ (ξb₁, b₁) = m := by
      funext μ x
      simp only [Φ, siteGaugeLink_def, wegnerToLink, b₁]
      have hrel : liftBool ξb₁ (x + unitVec L μ) - liftBool ξb₁ x =
          -(liftBool ξb₀ (x + unitVec L μ) - liftBool ξb₀ x) :=
        liftBool_not_sub (ξb₀ (x + unitVec L μ)) (ξb₀ x)
      have hev1 : 2 * (m μ x - (liftBool ξb₁ (x + unitVec L μ) - liftBool ξb₁ x)) = 0 := by
        have hlin : 2 * (m μ x - (liftBool ξb₁ (x + unitVec L μ) - liftBool ξb₁ x)) =
            2 * (m μ x - (liftBool ξb₀ (x + unitVec L μ) - liftBool ξb₀ x)) +
              (4 : ZMod 4) * (liftBool ξb₀ (x + unitVec L μ) - liftBool ξb₀ x) := by
          rw [hrel]
          ring
        have h4 : (4 : ZMod 4) = 0 := by decide
        rw [hlin, hdiff_even μ x, h4, zero_mul, add_zero]
      simpa [add_sub_assoc] using
        hgen_even (m μ x) (liftBool ξb₁ (x + unitVec L μ) - liftBool ξb₁ x) hev1
    have hfilter_eq :
        Finset.univ.filter (fun p : (TorusSite D L → Bool) × WegnerConfig D L ↦ Φ p = m) =
          {(ξb₀, b₀), (ξb₁, b₁)} := by
      ext ⟨ξb, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro hp
        have hconst : ∀ x : TorusSite D L, Bool.xor (ξb x) (ξb₀ x) = Bool.xor (ξb 0) (ξb₀ 0) := by
          refine fun x ↦ torusSite_eq_of_unitVec_invariant
            (fun z ↦ Bool.xor (ξb z) (ξb₀ z)) (fun ν z ↦ ?_) x 0
          have hz1 := congrFun (congrFun hp ν) z
          have hz0 := congrFun (congrFun hp₀ ν) z
          have hzeq : Φ (ξb, b) ν z = Φ (ξb₀, b₀) ν z := hz1.trans hz0.symm
          simp only [Φ, siteGaugeLink_def, wegnerToLink, liftBool] at hzeq
          exact xor_invariant_of_link_eq (b ν z) (b₀ ν z)
            (ξb (z + unitVec L ν)) (ξb z) (ξb₀ (z + unitVec L ν)) (ξb₀ z) hzeq
        by_cases hx0 : Bool.xor (ξb 0) (ξb₀ 0) = false
        · left
          have hξ_eq : ξb = ξb₀ :=
            funext fun x ↦ bool_eq_of_xor_false (ξb x) (ξb₀ x) ((hconst x).trans hx0)
          subst hξ_eq
          refine ⟨rfl, ?_⟩
          funext μ x
          have hzeq : Φ (ξb₀, b) μ x = Φ (ξb₀, b₀) μ x :=
            (congrFun (congrFun hp μ) x).trans (congrFun (congrFun hp₀ μ) x).symm
          simp only [Φ, siteGaugeLink_def, wegnerToLink] at hzeq
          exact bool_eq_of_two_ite_eq (b μ x) (b₀ μ x) (by linear_combination hzeq)
        · right
          have hξ_eq : ξb = ξb₁ :=
            funext fun x ↦ bool_eq_not_of_xor_ne_false (ξb x) (ξb₀ x) (ξb 0) (ξb₀ 0)
              (hconst x) hx0
          subst hξ_eq
          refine ⟨rfl, ?_⟩
          funext μ x
          have hzeq : Φ (ξb₁, b) μ x = Φ (ξb₁, b₁) μ x :=
            (congrFun (congrFun hp μ) x).trans (congrFun (congrFun hp₁ μ) x).symm
          simp only [Φ, siteGaugeLink_def, wegnerToLink] at hzeq
          exact bool_eq_of_two_ite_eq (b μ x) (b₁ μ x) (by linear_combination hzeq)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hp₀
        · exact hp₁
    have hne : (ξb₀, b₀) ≠ (ξb₁, b₁) := by
      intro heq
      exact bool_ne_not_self (ξb₀ 0) (congrFun (congrArg Prod.fst heq) 0)
    rw [hfilter_eq]
    simp [hne]
  have hg_Φ : ∀ p : (TorusSite D L → Bool) × WegnerConfig D L,
      g (Φ p) = g (wegnerToLink p.2) := by
    intro ⟨ξb, b⟩
    simp only [g, Φ, plaquetteAction_siteGaugeLink]
    rw [hO₁ _ _ (fun q x ↦ plaquette_siteGaugeLink (liftBool ξb) (wegnerToLink b) q x)]
  have hsum_dom :
      (∑ p : (TorusSite D L → Bool) × WegnerConfig D L, g (Φ p)) =
        (2 ^ N₀ : ℂ) * wegnerStateSum O₁ J₁ := by
    simp only [hg_Φ]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, N₀,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rfl
  have hsum_fib :
      (∑ p : (TorusSite D L → Bool) × WegnerConfig D L, g (Φ p)) =
        2 * ∑ m ∈ sectorLinkFinset D L (fun _ ↦ false), g m := by
    have hf := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ) (t := sectorLinkFinset D L (fun _ ↦ false))
      (g := Φ) (f := fun p ↦ g (Φ p)) (fun p _ ↦ hΦ_mem p)
    rw [← hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hconst : ∀ p ∈ Finset.univ.filter (fun p ↦ Φ p = m), g (Φ p) = g m := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib_card m hm, nsmul_eq_mul]
    norm_num
  have hpow : (2 ^ N₀ : ℂ) = 2 * (2 ^ (N₀ - 1) : ℂ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN₀, pow_succ]
    ring
  rw [hsum_fib, hpow, mul_assoc] at hsum_dom
  dsimp only [N₀] at hsum_dom
  change ∑ m ∈ sectorLinkFinset D L (fun _ ↦ false), g m = _
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hsum_dom

/-! ### 3. The Factorization Theorem and Its Corollaries -/

/-- Sharp repaired partition-function factorization (`main.tex:280`),
with the exact site-count prefactor $2^{N_0 - 1}$ ($N_0 = \prod_\mu L_\mu$). -/
theorem stateSum_factorization {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (f : TopologicalSector D → ℂ) (J₁ J₂ : ℝ)
    {O₁ : LinkField D L → ℂ} {O₂ : GaugeConfig D L → ℂ}
    (hO₁ : IsPlaquetteObservable O₁) (hO₂ : IsLinkMoveGaugeInvariant O₂) :
    stateSum f J₁ J₂ (fun cfg ↦ O₁ cfg.m * O₂ cfg) =
      (2 ^ (Fintype.card (TorusSite D L) - 1) : ℂ) * wegnerStateSum O₁ J₁ *
        ∑ s : TopologicalSector D, f s * sectorWeight O₂ J₂ s := by
  have hsplit_mn :
      stateSum f J₁ J₂ (fun cfg ↦ O₁ cfg.m * O₂ cfg) =
        ∑ m ∈ fakeFlatLinkFinset D L,
          f (sectorOfLink m) * ((Real.exp (-J₁ * plaquetteAction m) : ℝ) : ℂ) * O₁ m *
            faceSectorWeight O₂ J₂ m := by
    unfold stateSum faceSectorWeight
    have hprod_eq :
        fakeFlatFinset D L =
          (fakeFlatLinkFinset D L).biUnion (fun m ↦
            (compatibleFaceFinset m).image
              (fun n : FaceField D L ↦ (⟨m, n⟩ : GaugeConfig D L))) := by
      ext ⟨m, n⟩
      simp only [fakeFlatFinset, fakeFlatLinkFinset, compatibleFaceFinset, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · intro h
        exact ⟨m, h.isFakeFlatLink, n, h, rfl⟩
      · rintro ⟨m', _, n', hff, hmk⟩
        cases hmk
        exact hff
    rw [hprod_eq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_image (fun n₁ _ n₂ _ h ↦ congrArg GaugeConfig.n h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [totalAction_def]
      have hexp : Real.exp (-(J₁ * plaquetteAction m + J₂ * cubeAction ⟨m, n⟩)) =
          Real.exp (-J₁ * plaquetteAction m) * Real.exp (-J₂ * cubeAction ⟨m, n⟩) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      push_cast
      ring
    · intro m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ ?_
      simp only [Finset.mem_image] at hc₁ hc₂
      rcases hc₁ with ⟨_, _, rfl⟩
      rcases hc₂ with ⟨_, _, heq⟩
      exact hne (congrArg GaugeConfig.m heq).symm
  rw [hsplit_mn]
  have hsec_part :
      (∑ m ∈ fakeFlatLinkFinset D L,
        f (sectorOfLink m) * ((Real.exp (-J₁ * plaquetteAction m) : ℝ) : ℂ) * O₁ m *
          faceSectorWeight O₂ J₂ m) =
      ∑ s : TopologicalSector D,
        f s * sectorWeight O₂ J₂ s *
          ∑ m ∈ sectorLinkFinset D L s,
            ((Real.exp (-J₁ * plaquetteAction m) : ℝ) : ℂ) * O₁ m := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := fakeFlatLinkFinset D L) (t := Finset.univ)
      (g := sectorOfLink)
      (f := fun m ↦ f (sectorOfLink m) * ((Real.exp (-J₁ * plaquetteAction m) : ℝ) : ℂ) *
        O₁ m * faceSectorWeight O₂ J₂ m)
      (fun _ _ ↦ Finset.mem_univ _)
    rw [← hfib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    have hfilt : (fakeFlatLinkFinset D L).filter (fun m ↦ sectorOfLink m = s) =
        sectorLinkFinset D L s := rfl
    rw [hfilt]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [sectorLinkFinset, fakeFlatLinkFinset, Finset.mem_filter, Finset.mem_univ,
      true_and] at hm
    rw [faceSectorWeight_eq_sectorWeight hO₂ J₂ hm.1, hm.2]
    ring
  rw [hsec_part]
  have hconst : ∀ s : TopologicalSector D,
      f s * sectorWeight O₂ J₂ s *
        (∑ m ∈ sectorLinkFinset D L s,
          ((Real.exp (-J₁ * plaquetteAction m) : ℝ) : ℂ) * O₁ m) =
      ((2 ^ (Fintype.card (TorusSite D L) - 1) : ℂ) * wegnerStateSum O₁ J₁) *
        (f s * sectorWeight O₂ J₂ s) := by
    intro s
    rw [sum_sectorLinkFinset_eq_trivial hO₁ J₁ s, sum_trivialSector_eq_wegnerStateSum hO₁ J₁]
    ring
  simp only [hconst, ← Finset.mul_sum, mul_assoc]

/-- Normalized Factorization Theorem (`main.tex:285`):
$\langle O_1 O_2 \rangle = \langle O_1 \rangle_{\mathrm{Wegner}} \cdot
\frac{\sum_Q f(Q) W_{O_2, Q}(J_2)}{\sum_Q f(Q) W_{\mathbf{1}, Q}(J_2)}$. -/
theorem expectation_factorization {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (f : TopologicalSector D → ℂ) (J₁ J₂ : ℝ)
    {O₁ : LinkField D L → ℂ} {O₂ : GaugeConfig D L → ℂ}
    (hO₁ : IsPlaquetteObservable O₁) (hO₂ : IsLinkMoveGaugeInvariant O₂) :
    expectation f J₁ J₂ (fun cfg ↦ O₁ cfg.m * O₂ cfg) =
      wegnerExpectation O₁ J₁ *
        ((∑ s : TopologicalSector D, f s * sectorWeight O₂ J₂ s) /
          ∑ s : TopologicalSector D, f s * sectorWeight (L := L) (fun _ ↦ 1) J₂ s) := by
  unfold expectation partitionFn wegnerExpectation
  have h1 : IsPlaquetteObservable (fun _ : LinkField D L ↦ (1 : ℂ)) := fun _ _ _ ↦ rfl
  have h2 : IsLinkMoveGaugeInvariant (fun _ : GaugeConfig D L ↦ (1 : ℂ)) :=
    ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hnum := stateSum_factorization f J₁ J₂ hO₁ hO₂
  have hden := stateSum_factorization f J₁ J₂ h1 h2
  simp only [one_mul] at hden
  rw [hnum, hden]
  set c : ℂ := (2 ^ (Fintype.card (TorusSite D L) - 1) : ℂ)
  have hc : c ≠ 0 := by
    simp only [c]
    exact pow_ne_zero _ (by norm_num)
  rw [show wegnerPartitionFn (D := D) (L := L) J₁ = wegnerStateSum (L := L) (fun _ ↦ 1) J₁ from rfl]
  calc
    (c * wegnerStateSum O₁ J₁ * ∑ s, f s * sectorWeight O₂ J₂ s) /
        (c * wegnerStateSum (L := L) (fun _ ↦ 1) J₁ *
          ∑ s, f s * sectorWeight (L := L) (fun _ ↦ 1) J₂ s) =
      (c * (wegnerStateSum O₁ J₁ * ∑ s, f s * sectorWeight O₂ J₂ s)) /
        (c * (wegnerStateSum (L := L) (fun _ ↦ 1) J₁ *
          ∑ s, f s * sectorWeight (L := L) (fun _ ↦ 1) J₂ s)) := by
      ring_nf
    _ = (wegnerStateSum O₁ J₁ * ∑ s, f s * sectorWeight O₂ J₂ s) /
        (wegnerStateSum (L := L) (fun _ ↦ 1) J₁ *
          ∑ s, f s * sectorWeight (L := L) (fun _ ↦ 1) J₂ s) :=
      mul_div_mul_left _ _ hc
    _ = (wegnerStateSum O₁ J₁ / wegnerStateSum (L := L) (fun _ ↦ 1) J₁) *
        ((∑ s, f s * sectorWeight O₂ J₂ s) /
          ∑ s, f s * sectorWeight (L := L) (fun _ ↦ 1) J₂ s) :=
      mul_div_mul_comm _ _ _ _

/-- Corollary 2 (`main.tex:291`): $\langle O_1 \rangle$ does not depend on $J_2$ or sector weights
$f$, and equals the expectation in Wegner's $\mathbb{Z}_2$ gauge model. -/
theorem expectation_plaquette_eq_wegnerExpectation {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (f : TopologicalSector D → ℂ) (J₁ J₂ : ℝ) {O₁ : LinkField D L → ℂ}
    (hO₁ : IsPlaquetteObservable O₁)
    (hf : (∑ s : TopologicalSector D, f s * sectorWeight (L := L) (fun _ ↦ 1) J₂ s) ≠ 0) :
    expectation f J₁ J₂ (fun cfg ↦ O₁ cfg.m) = wegnerExpectation O₁ J₁ := by
  have h2 : IsLinkMoveGaugeInvariant (fun _ : GaugeConfig D L ↦ (1 : ℂ)) :=
    ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hfac := expectation_factorization f J₁ J₂ hO₁ h2
  simp only [mul_one] at hfac
  rw [hfac, div_self hf, mul_one]

/-- Corollary 3 (`main.tex:292`): $\langle O_2 \rangle$ does not depend on $J_1$. -/
theorem expectation_cube_indep_J1 {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (f : TopologicalSector D → ℂ) (J₁ J₁' J₂ : ℝ) {O₂ : GaugeConfig D L → ℂ}
    (hO₂ : IsLinkMoveGaugeInvariant O₂) :
    expectation f J₁ J₂ O₂ = expectation f J₁' J₂ O₂ := by
  have h1 : IsPlaquetteObservable (fun _ : LinkField D L ↦ (1 : ℂ)) := fun _ _ _ ↦ rfl
  have hf1 := expectation_factorization f J₁ J₂ h1 hO₂
  have hf2 := expectation_factorization f J₁' J₂ h1 hO₂
  simp only [one_mul] at hf1 hf2
  have hw1 : wegnerExpectation (D := D) (L := L) (fun _ ↦ 1) J₁ = 1 :=
    div_self (wegnerPartitionFn_pos J₁).2
  have hw2 : wegnerExpectation (D := D) (L := L) (fun _ ↦ 1) J₁' = 1 :=
    div_self (wegnerPartitionFn_pos J₁').2
  rw [hf1, hf2, hw1, hw2]

/-- Corollary 1 (`main.tex:290`):
$\langle O_1 O_2 \rangle = \langle O_1 \rangle \langle O_2 \rangle$. -/
theorem expectation_mul_eq_mul {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (f : TopologicalSector D → ℂ) (J₁ J₂ : ℝ)
    {O₁ : LinkField D L → ℂ} {O₂ : GaugeConfig D L → ℂ}
    (hO₁ : IsPlaquetteObservable O₁) (hO₂ : IsLinkMoveGaugeInvariant O₂)
    (hf : (∑ s : TopologicalSector D, f s * sectorWeight (L := L) (fun _ ↦ 1) J₂ s) ≠ 0) :
    expectation f J₁ J₂ (fun cfg ↦ O₁ cfg.m * O₂ cfg) =
      expectation f J₁ J₂ (fun cfg ↦ O₁ cfg.m) * expectation f J₁ J₂ O₂ := by
  have h1 : IsPlaquetteObservable (fun _ : LinkField D L ↦ (1 : ℂ)) := fun _ _ _ ↦ rfl
  have hf2 := expectation_factorization f J₁ J₂ h1 hO₂
  simp only [one_mul] at hf2
  have hw1 : wegnerExpectation (D := D) (L := L) (fun _ ↦ 1) J₁ = 1 :=
    div_self (wegnerPartitionFn_pos J₁).2
  rw [hw1, one_mul] at hf2
  rw [expectation_factorization f J₁ J₂ hO₁ hO₂,
    expectation_plaquette_eq_wegnerExpectation f J₁ J₂ hO₁ hf, hf2]

/-! ### 4. Topological Sector Free-Energy Estimates (`main.tex:296-315`) -/

private lemma card_triples_containing_le {D : ℕ} (μ₀ : Fin D) :
    (Finset.univ.filter (fun t : OrientedTriple D ↦
      t.1.1 = μ₀ ∨ t.1.2.1 = μ₀ ∨ t.1.2.2 = μ₀)).card ≤ Nat.choose (D - 1) 2 := by
  let S := Finset.univ.filter (fun t : OrientedTriple D ↦
    t.1.1 = μ₀ ∨ t.1.2.1 = μ₀ ∨ t.1.2.2 = μ₀)
  let U := (Finset.univ : Finset (Fin D)).erase μ₀
  let φ : OrientedTriple D → Finset (Fin D) := fun t ↦
    if t.1.1 = μ₀ then {t.1.2.1, t.1.2.2}
    else if t.1.2.1 = μ₀ then {t.1.1, t.1.2.2}
    else {t.1.1, t.1.2.1}
  have hφ_prop : ∀ t ∈ S, φ t ∈ Finset.powersetCard 2 U ∧
      insert μ₀ (φ t) = {t.1.1, t.1.2.1, t.1.2.2} := by
    intro t ht
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    have h12 : t.1.1 ≠ t.1.2.1 := ne_of_lt t.2.1
    have h23 : t.1.2.1 ≠ t.1.2.2 := ne_of_lt t.2.2
    have h13 : t.1.1 ≠ t.1.2.2 := ne_of_lt (lt_trans t.2.1 t.2.2)
    by_cases he1 : t.1.1 = μ₀
    · simp only [φ, he1, ite_true, Finset.mem_powersetCard]
      refine ⟨⟨?_, by simp [h23]⟩, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_erase.mpr ⟨he1 ▸ h12.symm, Finset.mem_univ _⟩
        · exact Finset.mem_erase.mpr ⟨he1 ▸ h13.symm, Finset.mem_univ _⟩
      · trivial
    · by_cases he2 : t.1.2.1 = μ₀
      · simp only [φ, he1, he2, ite_false, ite_true, Finset.mem_powersetCard]
        refine ⟨⟨?_, by simp [h13]⟩, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_erase.mpr ⟨he1, Finset.mem_univ _⟩
          · exact Finset.mem_erase.mpr ⟨he2 ▸ h23.symm, Finset.mem_univ _⟩
        · ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
      · have he3 : t.1.2.2 = μ₀ := by tauto
        simp only [φ, he1, he2, ite_false, Finset.mem_powersetCard]
        refine ⟨⟨?_, by simp [h12]⟩, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_erase.mpr ⟨he1, Finset.mem_univ _⟩
          · exact Finset.mem_erase.mpr ⟨he2, Finset.mem_univ _⟩
        · ext x
          simp only [Finset.mem_insert, Finset.mem_singleton, he3]
          tauto
  have hmaps : ∀ t ∈ S, φ t ∈ Finset.powersetCard 2 U := fun t ht ↦ (hφ_prop t ht).1
  have hinj : Set.InjOn φ S := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hset : ({t₁.1.1, t₁.1.2.1, t₁.1.2.2} : Finset (Fin D)) =
        {t₂.1.1, t₂.1.2.1, t₂.1.2.2} := by
      rw [← (hφ_prop t₁ ht₁).2, ← (hφ_prop t₂ ht₂).2, heq]
    have hmem1 : ∀ x : Fin D,
        (x = t₁.1.1 ∨ x = t₁.1.2.1 ∨ x = t₁.1.2.2) ↔
        (x = t₂.1.1 ∨ x = t₂.1.2.1 ∨ x = t₂.1.2.2) := by
      intro x
      simpa using Finset.ext_iff.mp hset x
    rcases t₁ with ⟨⟨a₁, b₁, c₁⟩, ha₁, hb₁⟩
    rcases t₂ with ⟨⟨a₂, b₂, c₂⟩, ha₂, hb₂⟩
    dsimp only at hmem1
    have ha_le1 : a₁ ≤ a₂ := by
      rcases (hmem1 a₂).mpr (Or.inl rfl) with rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt ha₁
      · exact le_of_lt (lt_trans ha₁ hb₁)
    have ha_le2 : a₂ ≤ a₁ := by
      rcases (hmem1 a₁).mp (Or.inl rfl) with rfl | rfl | rfl
      · exact le_rfl
      · exact le_of_lt ha₂
      · exact le_of_lt (lt_trans ha₂ hb₂)
    have ha_eq : a₁ = a₂ := le_antisymm ha_le1 ha_le2
    have hc_le1 : c₂ ≤ c₁ := by
      rcases (hmem1 c₂).mpr (Or.inr (Or.inr rfl)) with rfl | rfl | rfl
      · exact le_of_lt (lt_trans ha₁ hb₁)
      · exact le_of_lt hb₁
      · exact le_rfl
    have hc_le2 : c₁ ≤ c₂ := by
      rcases (hmem1 c₁).mp (Or.inr (Or.inr rfl)) with rfl | rfl | rfl
      · exact le_of_lt (lt_trans ha₂ hb₂)
      · exact le_of_lt hb₂
      · exact le_rfl
    have hc_eq : c₁ = c₂ := le_antisymm hc_le2 hc_le1
    subst ha_eq hc_eq
    have hb_eq : b₁ = b₂ := by
      rcases (hmem1 b₁).mp (Or.inr (Or.inl rfl)) with h | h | h
      · exact absurd h.symm (ne_of_lt ha₁)
      · exact h
      · exact absurd h (ne_of_lt hb₁)
    subst hb_eq
    rfl
  have hle := Finset.card_le_card_of_injOn φ hmaps hinj
  have hU_card : U.card = D - 1 := by
    simp [U, Finset.card_erase_of_mem]
  rw [Finset.card_powersetCard, hU_card] at hle
  exact hle

/-- Cube-action perturbation bound $|S_2(m, n) - S_2(0, n)| \le 2 \binom{D-1}{2}
\prod_{\mu \neq \mu_0} L_\mu$ for the single-hyperplane gauge field
$m_\mu(x) = \delta_{\mu, \mu_0}\delta_{x_\mu, 0}$ and any face field $n$ (`main.tex:300-305`,
Eqs. (2.25)–(2.26)). -/
theorem abs_cubeAction_canonicalSector_sub_zero_le {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (μ₀ : Fin D) (n : FaceField D L) :
    let m := canonicalSectorLink (L := L) (Function.update (fun _ ↦ false) μ₀ true)
    |cubeAction ⟨m, n⟩ - cubeAction ⟨0, n⟩| ≤
      2 * (Nat.choose (D - 1) 2 : ℝ) *
        ∏ μ ∈ Finset.univ.erase μ₀, (L μ : ℝ) := by
  intro m
  simp_rw [cubeAction_def]
  rw [neg_sub_neg]
  simp only [← Finset.sum_sub_distrib]
  let Hx := Finset.univ.filter (fun x : TorusSite D L ↦ x μ₀ = 0)
  let Ht := Finset.univ.filter (fun t : OrientedTriple D ↦
    t.1.1 = μ₀ ∨ t.1.2.1 = μ₀ ∨ t.1.2.2 = μ₀)
  have hzero_x : ∀ x : TorusSite D L, x ∉ Hx →
      (∑ t : OrientedTriple D,
        (evenSign (cubeObservable ⟨0, n⟩ t x) - evenSign (cubeObservable ⟨m, n⟩ t x))) = 0 := by
    intro x hx
    simp only [Hx, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hm_zero : ∀ ν : Fin D, m ν x = 0 := by
      intro ν
      simp only [m, canonicalSectorLink_def]
      by_cases hν : ν = μ₀
      · subst hν
        simp [hx]
      · simp [hν]
    have hc_eq : cubeObservable ⟨0, n⟩ t x = cubeObservable ⟨m, n⟩ t x := by
      simp [cubeObservable_def, hm_zero]
    rw [hc_eq, sub_self]
  have hzero_t : ∀ x ∈ Hx, ∀ t : OrientedTriple D, t ∉ Ht →
      evenSign (cubeObservable ⟨0, n⟩ t x) - evenSign (cubeObservable ⟨m, n⟩ t x) = 0 := by
    intro x _ t ht
    simp only [Ht, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at ht
    rcases ht with ⟨ht1, ht2, ht3⟩
    have hm1 : m t.1.1 x = 0 := by simp [m, canonicalSectorLink_def, ht1]
    have hm2 : m t.1.2.1 x = 0 := by simp [m, canonicalSectorLink_def, ht2]
    have hm3 : m t.1.2.2 x = 0 := by simp [m, canonicalSectorLink_def, ht3]
    have hc_eq : cubeObservable ⟨0, n⟩ t x = cubeObservable ⟨m, n⟩ t x := by
      simp [cubeObservable_def, hm1, hm2, hm3]
    rw [hc_eq, sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ Hx) (fun x _ hx ↦ hzero_x x hx)]
  calc
    |∑ x ∈ Hx, ∑ t : OrientedTriple D,
        (evenSign (cubeObservable ⟨0, n⟩ t x) - evenSign (cubeObservable ⟨m, n⟩ t x))|
      ≤ ∑ x ∈ Hx, |∑ t : OrientedTriple D,
          (evenSign (cubeObservable ⟨0, n⟩ t x) - evenSign (cubeObservable ⟨m, n⟩ t x))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ Hx, |∑ t ∈ Ht,
          (evenSign (cubeObservable ⟨0, n⟩ t x) - evenSign (cubeObservable ⟨m, n⟩ t x))| := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [← Finset.sum_subset (Finset.subset_univ Ht) (fun t _ ht ↦ hzero_t x hx t ht)]
    _ ≤ ∑ x ∈ Hx, ∑ t ∈ Ht,
          |evenSign (cubeObservable ⟨0, n⟩ t x) - evenSign (cubeObservable ⟨m, n⟩ t x)| :=
      Finset.sum_le_sum fun x _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ Hx, ∑ _t ∈ Ht, (2 : ℝ) :=
      Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun t _ ↦ abs_evenSign_sub_le_two _ _
    _ = 2 * (Ht.card : ℝ) * (Hx.card : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ 2 * (Nat.choose (D - 1) 2 : ℝ) * ∏ μ ∈ Finset.univ.erase μ₀, (L μ : ℝ) := by
      have hHt : (Ht.card : ℝ) ≤ (Nat.choose (D - 1) 2 : ℝ) := by
        exact_mod_cast card_triples_containing_le μ₀
      have hHx : Hx.card = Fintype.card (TransverseHyperplane D L μ₀) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun x hx ↦ (⟨x, (Finset.mem_filter.mp hx).2⟩ : TransverseHyperplane D L μ₀))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          fun y _ ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, Subtype.ext rfl⟩
      rw [hHx, card_transverseHyperplane, Nat.cast_prod]
      have hprod_nonneg : 0 ≤ ∏ μ ∈ Finset.univ.erase μ₀, (L μ : ℝ) :=
        Finset.prod_nonneg fun μ _ ↦ Nat.cast_nonneg _
      nlinarith

/-- In the $\mathbb{Z}_4 \xrightarrow{\cdot 2} \mathbb{Z}_4$ model, for any observable $O_2$
depending solely on cube observables $g_{\mu\nu\rho}$, $W_{O_2, Q}(J_2)$ is strictly equal
to $W_{O_2, \mathrm{trivial}}(J_2)$ across all topological sectors $Q$. -/
theorem sectorWeight_eq_trivial_of_cube_dep {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {O₂ : GaugeConfig D L → ℂ}
    (hcube : ∀ c₁ c₂ : GaugeConfig D L,
      (∀ t x, cubeObservable c₁ t x = cubeObservable c₂ t x) → O₂ c₁ = O₂ c₂)
    (J₂ : ℝ) (s : TopologicalSector D) :
    sectorWeight O₂ J₂ s = sectorWeight O₂ J₂ (fun _ ↦ false) := by
  unfold sectorWeight faceSectorWeight
  have hcan0 : canonicalSectorLink (L := L) (fun _ ↦ false) = 0 := by
    funext μ x
    simp [canonicalSectorLink_def]
  rw [hcan0]
  have hcomp : compatibleFaceFinset (canonicalSectorLink (L := L) s) =
      compatibleFaceFinset (0 : LinkField D L) := by
    ext n
    simp [compatibleFaceFinset, isFakeFlat_iff, plaquette_canonicalSectorLink]
  rw [hcomp]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  simp only [mem_compatibleFaceFinset, isFakeFlat_iff, plaquette_zero] at hn
  have hcube_eq : ∀ t x,
      cubeObservable ⟨canonicalSectorLink s, n⟩ t x = cubeObservable ⟨0, n⟩ t x := by
    intro t x
    simp_rw [cubeObservable_def]
    simp only [Pi.zero_apply, zmod4Sign_zero, one_mul]
    rw [zmod4Sign_mul_of_two_mul_eq_zero _ _ (hn t.face12 _),
      zmod4Sign_mul_of_two_mul_eq_zero _ _ (hn t.face13 _),
      zmod4Sign_mul_of_two_mul_eq_zero _ _ (hn t.face23 _)]
  have hact_eq : cubeAction ⟨canonicalSectorLink s, n⟩ = cubeAction ⟨0, n⟩ := by
    simp_rw [cubeAction_def]
    apply congrArg Neg.neg
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun t _ ↦ by rw [hcube_eq t x]
  rw [hact_eq, hcube _ _ hcube_eq]

/-- Real-valued sector partition weight $W^{\mathbb{R}}_{\mathbf{1}, Q}(J_2) > 0$. -/
noncomputable def realSectorPartitionWeight {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (J₂ : ℝ) (s : TopologicalSector D) : ℝ :=
  ∑ n ∈ compatibleFaceFinset (canonicalSectorLink (L := L) s),
    Real.exp (-J₂ * cubeAction ⟨canonicalSectorLink s, n⟩)

theorem realSectorPartitionWeight_def {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (J₂ : ℝ) (s : TopologicalSector D) :
    realSectorPartitionWeight (L := L) J₂ s =
      ∑ n ∈ compatibleFaceFinset (canonicalSectorLink (L := L) s),
        Real.exp (-J₂ * cubeAction ⟨canonicalSectorLink s, n⟩) := rfl

theorem realSectorPartitionWeight_pos {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (J₂ : ℝ) (s : TopologicalSector D) :
    0 < realSectorPartitionWeight (L := L) J₂ s := by
  unfold realSectorPartitionWeight
  refine Finset.sum_pos (fun n _ ↦ Real.exp_pos _) ⟨0, ?_⟩
  simp only [mem_compatibleFaceFinset]
  exact isFakeFlat_canonicalSectorLink s

theorem realSectorPartitionWeight_eq_trivial {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (J₂ : ℝ) (s : TopologicalSector D) :
    realSectorPartitionWeight (L := L) J₂ s =
      realSectorPartitionWeight (L := L) J₂ (fun _ ↦ false) := by
  have hc := sectorWeight_eq_trivial_of_cube_dep (L := L)
    (O₂ := fun _ ↦ (1 : ℂ)) (fun _ _ _ ↦ rfl) J₂ s
  have hcast : ∀ s' : TopologicalSector D,
      sectorWeight (L := L) (fun _ ↦ 1) J₂ s' =
        ((realSectorPartitionWeight (L := L) J₂ s' : ℝ) : ℂ) := by
    intro s'
    simp only [sectorWeight, faceSectorWeight, realSectorPartitionWeight, mul_one,
      ← Complex.ofReal_sum]
  rw [hcast, hcast] at hc
  exact_mod_cast hc

/-- Sector partition-weight ratio estimate (`main.tex:308`, Eq. (2.27)). -/
theorem sectorWeight_one_ratio_bounds {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {J₂ : ℝ} (hJ₂ : 0 ≤ J₂) (μ₀ : Fin D) :
    let s := Function.update (fun _ : Fin D ↦ false) μ₀ true
    let B : ℝ := (Nat.choose (D - 1) 2 : ℝ) * ∏ μ ∈ Finset.univ.erase μ₀, (L μ : ℝ)
    Real.exp (-4 * J₂ * B) ≤
      realSectorPartitionWeight (L := L) J₂ s /
        realSectorPartitionWeight (L := L) J₂ (fun _ ↦ false) ∧
    realSectorPartitionWeight (L := L) J₂ s /
        realSectorPartitionWeight (L := L) J₂ (fun _ ↦ false) ≤
      Real.exp (4 * J₂ * B) := by
  intro s B
  rw [realSectorPartitionWeight_eq_trivial J₂ s,
    div_self (ne_of_gt (realSectorPartitionWeight_pos J₂ (fun _ ↦ false)))]
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg fun μ _ ↦ Nat.cast_nonneg _)
  have hprod : 0 ≤ 4 * J₂ * B := by positivity
  constructor
  · calc
      Real.exp (-4 * J₂ * B) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  · calc
      (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (4 * J₂ * B) := Real.exp_le_exp.mpr hprod

/-- Sector free-energy difference bound (`main.tex:312`, Eq. (2.28)). -/
theorem abs_log_sectorWeight_one_diff_le {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (J₂ : ℝ) (μ₀ : Fin D) :
    let s := Function.update (fun _ : Fin D ↦ false) μ₀ true
    |(1 / J₂) * Real.log (realSectorPartitionWeight (L := L) J₂ s) -
      (1 / J₂) * Real.log (realSectorPartitionWeight (L := L) J₂ (fun _ ↦ false))| ≤
      4 * (Nat.choose (D - 1) 2 : ℝ) * ∏ μ ∈ Finset.univ.erase μ₀, (L μ : ℝ) := by
  intro s
  rw [realSectorPartitionWeight_eq_trivial J₂ s, sub_self, abs_zero]
  have hprod : 0 ≤ ∏ μ ∈ Finset.univ.erase μ₀, (L μ : ℝ) :=
    Finset.prod_nonneg fun μ _ ↦ Nat.cast_nonneg _
  positivity

/-- The upper bound $4 \binom{D-1}{2} \prod_{\mu \neq \mu_0} L_\mu$ divided by the total volume
$V = \prod_\mu L_\mu$ equals $4 \binom{D-1}{2} L_{\mu_0}^{-1}$ and decays to $0$ as
$L_{\mu_0} \to \infty$ (`main.tex:314`). -/
theorem tendsto_freeEnergy_bound_div_vol_zero {D : ℕ} (L_perp : Fin D → ℕ)
    [∀ ν, NeZero (L_perp ν)] (μ₀ : Fin D) :
    Filter.Tendsto
      (fun L₁ : ℕ ↦
        (4 * (Nat.choose (D - 1) 2 : ℝ) * ∏ μ ∈ Finset.univ.erase μ₀, (L_perp μ : ℝ)) /
          ((L₁ : ℝ) * ∏ μ ∈ Finset.univ.erase μ₀, (L_perp μ : ℝ)))
      Filter.atTop (nhds 0) := by
  have hperp_ne : (∏ μ ∈ Finset.univ.erase μ₀, (L_perp μ : ℝ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun μ _ ↦ ?_
    exact Nat.cast_ne_zero.mpr (NeZero.ne (L_perp μ))
  have heq :
      (fun L₁ : ℕ ↦
        (4 * (Nat.choose (D - 1) 2 : ℝ) * ∏ μ ∈ Finset.univ.erase μ₀, (L_perp μ : ℝ)) /
          ((L₁ : ℝ) * ∏ μ ∈ Finset.univ.erase μ₀, (L_perp μ : ℝ))) =
      fun L₁ : ℕ ↦ (4 * (Nat.choose (D - 1) 2 : ℝ)) / (L₁ : ℝ) := by
    funext L₁
    exact mul_div_mul_right _ _ hperp_ne
  rw [heq]
  simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

end Papers.arxiv_2105_05671
