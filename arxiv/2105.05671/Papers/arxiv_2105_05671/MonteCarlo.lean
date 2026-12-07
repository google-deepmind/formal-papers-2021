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

public import Papers.arxiv_2105_05671.PhaseDiagram

/-!
# Monte Carlo Simulation Method, Slice Ergodicity, and Local Observables

This module formalizes the mathematical content of Sections 3.1 (`\label{sec:MC1}`,
`main.tex:368-401`) and 3.2 (`\label{sec:MC2}`, `main.tex:402-464`) of `arXiv:2105.05671v2`:
- Four-dimensional anisotropic torus geometry $(L, L, L, L_3)$ with volume $V = L^3 L_3$
  (`mcTorusLengths`, `card_mcTorusSite`, `main.tex:373-376`).
- Metropolis accept/reject probability $p_A(\mu \to \nu) = \min\{1, e^{S(\mu) - S(\nu)}\}$
  (`\label{eq:accept/reject step}`, Eq. (3.2)), exact Boltzmann detailed balance
  (`metropolis_detailed_balance`, `main.tex:396`), and unit acceptance $p_A = 1$ of non-local
  over-relaxation moves (`metropolisAccept_electricOneFormSym`,
  `metropolisAccept_electricTwoFormSym`, `main.tex:390`).
- Cold topologically charged ($Q_0 = -1$, $P_0 = \mathrm{i}$, `coldChargedConfig`) and hot
  fake-flat (`hotInitialConfig`, $n = \frac{1}{2} f + q$) initial configurations
  (`main.tex:394-398`).
- Exact link-parity conservation under `linkMove` and `faceMove`, single-cell local-move
  ergodicity on each canonical fixed-link-parity slice (`exists_singleMoves_on_fixedParitySlice`),
  and exact equality between fixed-link-parity slice Boltzmann expectations and full topological
  sector Boltzmann expectations for all site-gauge-invariant observables
  (`sliceExpectation_eq_sectorExpectation`).
- Local plaquette and cube observables $F$ (`\label{eq:average plaquette}`, Eq. (3.3)) and $G$
  (`\label{eq:average cubes}`, Eq. (3.4)), exact 4D affine action identities
  $S_1 = 6 V (F - 1)$ and $S_2 = 4 V (G - 1)$ (`main.tex:434`), $J_2$- and sector-independence of
  $\langle F \rangle$, $J_1$- and sector-independence of $\langle G \rangle$ and its normalized
  fluctuation $\sqrt{\langle (G - \langle G \rangle)^2 \rangle V^{-1}}$, and joint continuity of
  finite-volume expectations in $(J_1, J_2)$ (`main.tex:415-435`).

## Main declarations

- `mcTorusLengths`, `card_mcTorusSite`: 4D simulation torus $(L, L, L, L_3)$ of volume $L^3 L_3$.
- `metropolisAccept`, `metropolis_detailed_balance`, `metropolisAccept_electricOneFormSym`,
  `metropolisAccept_electricTwoFormSym`: Metropolis acceptance, detailed balance, and
  over-relaxation unit acceptance.
- `coldChargedConfig`, `hotInitialConfig`: cold ($Q_0 = -1$) and hot fake-flat initial states.
- `fixedParitySliceFinset`, `exists_singleMoves_on_fixedParitySlice`,
  `sliceExpectation_eq_sectorExpectation`: slice ergodicity and exact Boltzmann equivalence.
- `avgPlaquetteObs`, `avgCubeObs`, `plaquetteAction_eq_six_vol_mul_avgPlaquetteObs_sub_one`,
  `cubeAction_eq_four_vol_mul_avgCubeObs_sub_one`, `sectorExpectation_avgPlaquetteObs_eq_wegner`,
  `sectorExpectation_avgCubeObs_indep_J1_and_sector`, `cubeFluctuation_indep_J1_and_sector`,
  `continuous_sectorExpectation`: local observables, action relations, decoupling, and continuity.

## Source correspondence

- `main.tex:373-398`, `\label{eq:accept/reject step}`: `mcTorusLengths`, `card_mcTorusSite`,
  `metropolisAccept`, `metropolis_detailed_balance`, `coldChargedConfig`, `hotInitialConfig`,
  `exists_singleMoves_on_fixedParitySlice`, `sliceExpectation_eq_sectorExpectation`.
- `main.tex:410-435`, `\label{eq:average cubes}`:
  `avgPlaquetteObs`, `avgCubeObs`, `plaquetteAction_eq_six_vol_mul_avgPlaquetteObs_sub_one`,
  `cubeAction_eq_four_vol_mul_avgCubeObs_sub_one`, `sectorExpectation_avgPlaquetteObs_eq_wegner`,
  `sectorExpectation_avgCubeObs_indep_J1_and_sector`, `cubeFluctuation_indep_J1_and_sector`.

## Formalization Notes

- In `main.tex:382`, it is stated without qualification that any two configurations (in a given
  topological sector, `main.tex:394`) can be linked by a finite chain of local moves Eqs. (2.15)
  and (2.16). Because both moves change $m_\mu(x)$ by even elements $2 \psi_\mu(x) \in \{0, 2\}$,
  `linkParity cfg.m` is strictly conserved (disproved for arbitrary raw configurations in a sector
  in `Counterexamples.lean`). However, `exists_singleMoves_on_fixedParitySlice` and
  `sliceExpectation_eq_sectorExpectation` prove that the local moves are transitive on each
  fixed-link-parity slice and reproduce the exact full-sector Boltzmann expectation of every
  site-gauge-invariant observable.
-/

@[expose] public section

namespace Papers.arxiv_2105_05671

/-! ### 1. Anisotropic 4D Simulation Torus Geometry -/

/-- Side-length profile $(L, L, L, L_3)$ of the 4D simulation torus (`main.tex:373-376`). -/
def mcTorusLengths (L L₃ : ℕ) : Fin 4 → ℕ :=
  fun μ ↦ if μ = 3 then L₃ else L

instance instNeZeroMcTorusLengths {L L₃ : ℕ} [NeZero L] [NeZero L₃] (ν : Fin 4) :
    NeZero (mcTorusLengths L L₃ ν) := by
  unfold mcTorusLengths
  split_ifs
  · infer_instance
  · infer_instance

/-- The total site count of `TorusSite 4 (mcTorusLengths L L₃)` is $V = L^3 L_3$
(`main.tex:373`). -/
theorem card_mcTorusSite (L L₃ : ℕ) [NeZero L] [NeZero L₃] :
    Fintype.card (TorusSite 4 (mcTorusLengths L L₃)) = L ^ 3 * L₃ := by
  rw [Fintype.card_pi, Fin.prod_univ_four]
  simp only [ZMod.card]
  have h0 : mcTorusLengths L L₃ 0 = L := rfl
  have h1 : mcTorusLengths L L₃ 1 = L := rfl
  have h2 : mcTorusLengths L L₃ 2 = L := rfl
  have h3 : mcTorusLengths L L₃ 3 = L₃ := rfl
  rw [h0, h1, h2, h3]
  ring

/-! ### 2. Metropolis Acceptance, Detailed Balance, and Over-Relaxation -/

/-- Metropolis accept/reject probability $p_A(\mu \to \nu) = \min\{1, e^{S(\mu) - S(\nu)}\}$
(`main.tex:385`, Eq. (3.2)). -/
noncomputable def metropolisAccept {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (J₁ J₂ : ℝ) (μ_cfg ν_cfg : GaugeConfig D L) : ℝ :=
  min 1 (Real.exp (totalAction J₁ J₂ μ_cfg - totalAction J₁ J₂ ν_cfg))

theorem metropolisAccept_bounds {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (J₁ J₂ : ℝ) (μ_cfg ν_cfg : GaugeConfig D L) :
    0 < metropolisAccept J₁ J₂ μ_cfg ν_cfg ∧ metropolisAccept J₁ J₂ μ_cfg ν_cfg ≤ 1 := by
  unfold metropolisAccept
  exact ⟨lt_min one_pos (Real.exp_pos _), min_le_left _ _⟩

/-- Exact Boltzmann detailed-balance identity for the Metropolis accept/reject step
(`main.tex:396`): $e^{-S(\mu)} p_A(\mu \to \nu) = e^{-S(\nu)} p_A(\nu \to \mu)$. -/
theorem metropolis_detailed_balance {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (J₁ J₂ : ℝ) (μ_cfg ν_cfg : GaugeConfig D L) :
    Real.exp (-totalAction J₁ J₂ μ_cfg) * metropolisAccept J₁ J₂ μ_cfg ν_cfg =
      Real.exp (-totalAction J₁ J₂ ν_cfg) * metropolisAccept J₁ J₂ ν_cfg μ_cfg := by
  unfold metropolisAccept
  set sμ := totalAction J₁ J₂ μ_cfg
  set sν := totalAction J₁ J₂ ν_cfg
  by_cases hle : sμ ≤ sν
  · have h1 : Real.exp (sμ - sν) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 1 ≤ Real.exp (sν - sμ) := Real.one_le_exp (by linarith)
    rw [min_eq_right h1, min_eq_left h2, mul_one, ← Real.exp_add]
    congr 1
    ring
  · have h1 : 1 ≤ Real.exp (sμ - sν) := Real.one_le_exp (by linarith)
    have h2 : Real.exp (sν - sμ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [min_eq_left h1, min_eq_right h2, mul_one, ← Real.exp_add]
    congr 1
    ring

/-- Over-relaxation moves Eq. (2.11) leave the action unchanged and therefore have acceptance
probability identically equal to $1$ (`main.tex:390`). -/
@[simp]
theorem metropolisAccept_electricOneFormSym {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (J₁ J₂ : ℝ) (μ : Fin D) (cfg : GaugeConfig D L) :
    metropolisAccept J₁ J₂ cfg (electricOneFormSym μ cfg) = 1 := by
  simp [metropolisAccept, totalAction_electricOneFormSym]

/-- Over-relaxation moves Eq. (2.14) leave the action unchanged and therefore have acceptance
probability identically equal to $1$ (`main.tex:390`). -/
@[simp]
theorem metropolisAccept_electricTwoFormSym {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (J₁ J₂ : ℝ) (p : OrientedPair D) (cfg : GaugeConfig D L) :
    metropolisAccept J₁ J₂ cfg (electricTwoFormSym p cfg) = 1 := by
  simp [metropolisAccept, totalAction_electricTwoFormSym]

/-! ### 3. Cold Charged and Hot Initial Configurations -/

/-- Topological sector with $Q_0 = -1$ and $Q_\mu = 1$ for all $\mu \neq 0$ (`main.tex:394`). -/
def coldChargedSector (D : ℕ) [NeZero D] : TopologicalSector D :=
  Function.update (fun _ ↦ false) ⟨0, NeZero.pos D⟩ true

/-- Cold initial configuration in the $Q_0 = -1$ sector: $n = 0$ and $m_\mu(x) =
\delta_{\mu, 0} \delta_{x_0, 0}$ (`main.tex:394`). -/
def coldChargedConfig (D : ℕ) [NeZero D] (L : Fin D → ℕ) :
    GaugeConfig D L :=
  ⟨canonicalSectorLink (coldChargedSector D), 0⟩

theorem isFakeFlat_coldChargedConfig (D : ℕ) [NeZero D] (L : Fin D → ℕ) :
    IsFakeFlat (coldChargedConfig D L) :=
  isFakeFlat_canonicalSectorLink (coldChargedSector D)

/-- Every Polyakov loop along direction $0$ in `coldChargedConfig` equals $\mathrm{i}$, enforcing
$Q_0 = -1$ (`main.tex:394`). -/
theorem polyakovLoop_coldChargedConfig_zero (D : ℕ) [NeZero D] (L : Fin D → ℕ)
    [∀ ν, NeZero (L ν)] (x : TorusSite D L) :
    polyakovLoop (coldChargedConfig D L).m ⟨0, NeZero.pos D⟩ x = Complex.I := by
  have hflat : ∀ p z, plaquette (coldChargedConfig D L).m p z = 0 :=
    fun p z ↦ plaquette_canonicalSectorLink (coldChargedSector D) p z
  rw [polyakovLoop_eq_of_plaquette_eq_zero hflat ⟨0, NeZero.pos D⟩ x 0, polyakovLoop_eq_I_pow]
  have hps : polyakovSum (coldChargedConfig D L).m ⟨0, NeZero.pos D⟩ 0 = 1 := by
    simp [coldChargedConfig, polyakovSum_canonicalSectorLink, coldChargedSector]
  rw [hps]
  have hv1 : (1 : ZMod 4).val = 1 := rfl
  rw [hv1, pow_one]

@[simp]
theorem topologicalCharge_coldChargedConfig_zero (D : ℕ) [NeZero D] (L : Fin D → ℕ)
    [∀ ν, NeZero (L ν)] :
    topologicalCharge (coldChargedConfig D L).m 0 = -1 := by
  simp [coldChargedConfig, topologicalCharge_eq_sector_sign, sectorOfLink_canonicalSectorLink,
    coldChargedSector]

theorem topologicalCharge_coldChargedConfig_ne (D : ℕ) [NeZero D] (L : Fin D → ℕ)
    [∀ ν, NeZero (L ν)] {μ : Fin D} (hμ : μ ≠ ⟨0, NeZero.pos D⟩) :
    topologicalCharge (coldChargedConfig D L).m μ = 1 := by
  have hμ0 : μ ≠ 0 := hμ
  simp [coldChargedConfig, topologicalCharge_eq_sector_sign, sectorOfLink_canonicalSectorLink,
    coldChargedSector, hμ0]

/-- Half-division map $z \mapsto \lfloor z.\mathrm{val} / 2 \rfloor \in \{0, 1\} \subset
\mathbb{Z}_4$ sending even $z \in \{0, 2\}$ to $\frac{1}{2} z$ (`main.tex:398`). -/
def halfEvenZMod4 (z : ZMod 4) : ZMod 4 :=
  ((z.val / 2 : ℕ) : ZMod 4)

private lemma two_mul_halfEvenZMod4 {z : ZMod 4} (hz : 2 * z = 0) :
    2 * halfEvenZMod4 z = z := by
  revert z hz
  decide

/-- Hot initial configuration parameterized by $b_\mu(x) \in \mathrm{Bool}$ ($m_\mu \in \{0, 2\}$)
and $q_{\mu\nu}(x) \in \mathrm{Bool}$ ($n_{\mu\nu} = \frac{1}{2} f_{\mu\nu} + 2 q_{\mu\nu}$,
`main.tex:398`). -/
def hotInitialConfig {D : ℕ} {L : Fin D → ℕ} (b : WegnerConfig D L)
    (q : OrientedPair D → TorusSite D L → Bool) : GaugeConfig D L where
  m := wegnerToLink b
  n := fun p x ↦ halfEvenZMod4 (plaquette (wegnerToLink b) p x) + if q p x then 2 else 0

/-- Every `hotInitialConfig` satisfies the fake-flatness constraint (`main.tex:398`). -/
theorem isFakeFlat_hotInitialConfig {D : ℕ} {L : Fin D → ℕ} (b : WegnerConfig D L)
    (q : OrientedPair D → TorusSite D L → Bool) :
    IsFakeFlat (hotInitialConfig b q) := by
  intro p x
  simp only [hotInitialConfig, mul_add]
  have hev : 2 * (if q p x then (2 : ZMod 4) else 0) = 0 := by
    cases q p x
    · rfl
    · decide
  rw [two_mul_halfEvenZMod4 (isFakeFlatLink_wegnerToLink b p x), hev, add_zero]

@[simp]
theorem sectorOfLink_hotInitialConfig {D : ℕ} {L : Fin D → ℕ}
    (b : WegnerConfig D L) (q : OrientedPair D → TorusSite D L → Bool) :
    sectorOfLink (hotInitialConfig b q).m = fun _ ↦ false :=
  sectorOfLink_wegnerToLink b

/-! ### 4. Link-Parity Conservation, Slice Ergodicity, and Exact Boltzmann Equivalence -/

/-- Link-variable parity profile $(\mu, x) \mapsto m_\mu(x) \bmod 2$. -/
def linkParity {D : ℕ} {L : Fin D → ℕ} (m : LinkField D L) :
    Fin D → TorusSite D L → Bool :=
  fun μ x ↦ decide ((m μ x).val % 2 = 1)

private lemma linkParity_add_two_mul (a b : ZMod 4) :
    decide (((a + 2 * b).val) % 2 = 1) = decide (a.val % 2 = 1) := by
  revert a b
  decide

theorem two_mul_sub_eq_zero_iff_linkParity_eq (a b : ZMod 4) :
    2 * (a - b) = 0 ↔ decide (a.val % 2 = 1) = decide (b.val % 2 = 1) := by
  revert a b
  decide

theorem linkParity_eq_iff_two_mul_sub_eq_zero {D : ℕ} {L : Fin D → ℕ}
    (m₁ m₂ : LinkField D L) (μ : Fin D) (x : TorusSite D L) :
    linkParity m₁ μ x = linkParity m₂ μ x ↔ 2 * (m₁ μ x - m₂ μ x) = 0 :=
  (two_mul_sub_eq_zero_iff_linkParity_eq (m₁ μ x) (m₂ μ x)).symm

/-- Link moves preserve `linkParity` identically. -/
theorem linkParity_linkMove {D : ℕ} {L : Fin D → ℕ} (ψ : LinkField D L) (cfg : GaugeConfig D L) :
    linkParity (linkMove ψ cfg).m = linkParity cfg.m := by
  funext μ x
  exact linkParity_add_two_mul (cfg.m μ x) (ψ μ x)

/-- Face moves preserve `linkParity` identically. -/
@[simp]
theorem linkParity_faceMove {D : ℕ} {L : Fin D → ℕ} (χ : FaceField D L) (cfg : GaugeConfig D L) :
    linkParity (faceMove χ cfg).m = linkParity cfg.m := rfl

/-- Canonical fixed-link-parity slice of fake-flat configurations in topological sector $s$: all
fake-flat configurations sharing the link parity of `canonicalSectorLink s` (which includes both
`⟨canonicalSectorLink s, 0⟩` and, for $s = \mathrm{false}$, every `hotInitialConfig b q`). -/
def fixedParitySliceFinset (D : ℕ) (L : Fin D → ℕ) [∀ ν, NeZero (L ν)]
    (s : TopologicalSector D) : Finset (GaugeConfig D L) :=
  (fakeFlatFinset D L).filter (fun cfg ↦ linkParity cfg.m = linkParity (canonicalSectorLink s))

theorem canonical_mem_fixedParitySliceFinset {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (s : TopologicalSector D) :
    (⟨canonicalSectorLink s, 0⟩ : GaugeConfig D L) ∈ fixedParitySliceFinset D L s :=
  Finset.mem_filter.mpr ⟨(mem_fakeFlatFinset _).mpr (isFakeFlat_canonicalSectorLink s), rfl⟩

theorem hotInitialConfig_mem_fixedParitySliceFinset {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (b : WegnerConfig D L) (q : OrientedPair D → TorusSite D L → Bool) :
    hotInitialConfig b q ∈ fixedParitySliceFinset D L (fun _ ↦ false) := by
  simp only [fixedParitySliceFinset, Finset.mem_filter, mem_fakeFlatFinset]
  refine ⟨isFakeFlat_hotInitialConfig b q, ?_⟩
  funext μ x
  rw [linkParity_eq_iff_two_mul_sub_eq_zero]
  have hcan : canonicalSectorLink (L := L) (fun _ ↦ false) μ x = 0 := by
    simp [canonicalSectorLink_def]
  rw [hcan, sub_zero]
  exact isEvenLinkField_wegnerToLink b μ x

theorem sectorOfLink_of_mem_fixedParitySliceFinset {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {s : TopologicalSector D} {cfg : GaugeConfig D L}
    (hcfg : cfg ∈ fixedParitySliceFinset D L s) :
    sectorOfLink cfg.m = s := by
  simp only [fixedParitySliceFinset, Finset.mem_filter, mem_fakeFlatFinset] at hcfg
  funext μ
  have hev :
      2 * (polyakovSum cfg.m μ 0 - polyakovSum (canonicalSectorLink (L := L) s) μ 0) = 0 := by
    simp_rw [polyakovSum_def]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [two_mul_sub_eq_zero_iff_linkParity_eq]
    exact congrFun (congrFun hcfg.2 μ) (0 + (j : ℕ) • unitVec L μ)
  rw [← sectorOfLink_canonicalSectorLink (L := L) s]
  simp only [sectorOfLink_def]
  exact (two_mul_sub_eq_zero_iff_linkParity_eq _ _).mp hev

/-- Repaired single-cell local-move ergodicity (`main.tex:382`): any two fake-flat configurations
in `fixedParitySliceFinset D L s` are connected by a finite sequence of elementary `singleLinkMove`s
followed by a finite sequence of even elementary `singleFaceMove`s. -/
theorem exists_singleMoves_on_fixedParitySlice {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {s : TopologicalSector D} {cfg₁ cfg₂ : GaugeConfig D L}
    (h₁ : cfg₁ ∈ fixedParitySliceFinset D L s) (h₂ : cfg₂ ∈ fixedParitySliceFinset D L s) :
    ∃ (lm : List (Fin D × TorusSite D L × ZMod 4))
      (ln : List (OrientedPair D × TorusSite D L × ZMod 4)),
      (∀ item ∈ ln, 2 * item.2.2 = 0) ∧
        ln.foldl (fun c item ↦ singleFaceMove item.1 item.2.1 item.2.2 c)
          (lm.foldl (fun c item ↦ singleLinkMove item.1 item.2.1 item.2.2 c) cfg₁) = cfg₂ := by
  simp only [fixedParitySliceFinset, Finset.mem_filter, mem_fakeFlatFinset] at h₁ h₂
  have hpar : ∀ (μ : Fin D) (x : TorusSite D L), 2 * (cfg₂.m μ x - cfg₁.m μ x) = 0 := by
    intro μ x
    rw [two_mul_sub_eq_zero_iff_linkParity_eq]
    exact (congrFun (congrFun h₂.2 μ) x).trans (congrFun (congrFun h₁.2 μ) x).symm
  rcases exists_moves_of_eq_link_mod_two h₁.1 h₂.1 hpar with ⟨ψ, χ, hχ, hmv⟩
  rcases linkMove_eq_foldl_singleLinkMove ψ cfg₁ with ⟨lm, hlm⟩
  rcases faceMove_eq_foldl_singleFaceMove hχ (linkMove ψ cfg₁) with ⟨ln, hev, hln⟩
  exact ⟨lm, ln, hev, by rw [hlm, hln, hmv]⟩

/-- Unnormalized Boltzmann state sum over `fixedParitySliceFinset D L s`. -/
noncomputable def sliceStateSum {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (s : TopologicalSector D) (J₁ J₂ : ℝ) (O : GaugeConfig D L → ℂ) : ℂ :=
  ∑ cfg ∈ fixedParitySliceFinset D L s,
    ((Real.exp (-totalAction J₁ J₂ cfg) : ℝ) : ℂ) * O cfg

/-- Partition function over `fixedParitySliceFinset D L s`. -/
noncomputable def slicePartitionFn {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (s : TopologicalSector D) (J₁ J₂ : ℝ) : ℂ :=
  sliceStateSum (L := L) s J₁ J₂ (fun _ ↦ 1)

/-- Normalized Boltzmann expectation over `fixedParitySliceFinset D L s`. -/
noncomputable def sliceExpectation {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (s : TopologicalSector D) (J₁ J₂ : ℝ) (O : GaugeConfig D L → ℂ) : ℂ :=
  sliceStateSum s J₁ J₂ O / slicePartitionFn (L := L) s J₁ J₂

@[simp]
theorem siteGaugeTransform_m {D : ℕ} {L : Fin D → ℕ}
    (ξ : TorusSite D L → ZMod 4) (cfg : GaugeConfig D L) :
    (siteGaugeTransform ξ cfg).m = siteGaugeLink ξ cfg.m := rfl

private lemma siteGaugeTransform_zero_cfg {D : ℕ} {L : Fin D → ℕ} (cfg : GaugeConfig D L) :
    siteGaugeTransform 0 cfg = cfg := by
  apply GaugeConfig.ext
  · exact siteGaugeLink_zero cfg.m
  · funext p x
    simp [siteGaugeTransform_def]

private lemma siteGaugeTransform_add_cfg {D : ℕ} {L : Fin D → ℕ}
    (ξ₁ ξ₂ : TorusSite D L → ZMod 4) (cfg : GaugeConfig D L) :
    siteGaugeTransform (ξ₁ + ξ₂) cfg = siteGaugeTransform ξ₂ (siteGaugeTransform ξ₁ cfg) := by
  apply GaugeConfig.ext
  · exact siteGaugeLink_add ξ₁ ξ₂ cfg.m
  · funext p x
    simp only [siteGaugeTransform_def, Pi.add_apply, zmod4Sign_add]
    ring

private lemma xor_const_of_two_mul_lift_diff (a1 a0 b1 b0 : Bool)
    (h : 2 * (((if a1 then (1 : ZMod 4) else 0) - if a0 then 1 else 0) -
      ((if b1 then 1 else 0) - if b0 then 1 else 0)) = 0) :
    Bool.xor a1 b1 = Bool.xor a0 b0 := by
  revert a1 a0 b1 b0 h
  decide

private lemma bool_eq_of_xor_eq_false (a b : Bool) (h : Bool.xor a b = false) : a = b := by
  revert a b h
  decide

private lemma bool_eq_not_of_xor_eq_ne_false (a b a0 b0 : Bool)
    (hx : Bool.xor a b = Bool.xor a0 b0) (h0 : ¬(Bool.xor a0 b0 = false)) : a = !b := by
  revert a b a0 b0 hx h0
  decide

private lemma bool_self_ne_not (a : Bool) : a ≠ !a := by
  revert a
  decide

/-- Exact relation between full-sector state sums and fixed-link-parity slice state sums: for any
site-gauge-invariant observable $O$, `sectorStateSum s J₁ J₂ O` equals $2^{N_0 - 1}$ times
`sliceStateSum s J₁ J₂ O`. -/
theorem sectorStateSum_eq_pow_mul_sliceStateSum {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (s : TopologicalSector D) (J₁ J₂ : ℝ) {O : GaugeConfig D L → ℂ}
    (hO : ∀ (ξ : TorusSite D L → ZMod 4) (cfg : GaugeConfig D L),
      IsFakeFlat cfg → O (siteGaugeTransform ξ cfg) = O cfg) :
    sectorStateSum s J₁ J₂ O =
      (2 ^ (Fintype.card (TorusSite D L) - 1) : ℂ) * sliceStateSum s J₁ J₂ O := by
  let N₀ := Fintype.card (TorusSite D L)
  have hN₀ : 1 ≤ N₀ := Fintype.card_pos
  let liftBool : (TorusSite D L → Bool) → (TorusSite D L → ZMod 4) :=
    fun ξb x ↦ if ξb x then 1 else 0
  let Sec := (fakeFlatFinset D L).filter (fun cfg ↦ sectorOfLink cfg.m = s)
  let Dom := (Finset.univ : Finset (TorusSite D L → Bool)) ×ˢ fixedParitySliceFinset D L s
  let Ψ : (TorusSite D L → Bool) × GaugeConfig D L → GaugeConfig D L :=
    fun p ↦ siteGaugeTransform (liftBool p.1) p.2
  let w : GaugeConfig D L → ℂ := fun cfg ↦
    ((Real.exp (-totalAction J₁ J₂ cfg) : ℝ) : ℂ) * O cfg
  have hsec_sum : sectorStateSum s J₁ J₂ O = ∑ cfg ∈ Sec, w cfg := by
    simp_rw [sectorStateSum_def, stateSum_def]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun cfg _ ↦ ?_
    by_cases hs : sectorOfLink cfg.m = s
    · simp [hs, w]
    · simp [sectorIndicator_def, hs]
  have hmaps : ∀ p ∈ Dom, Ψ p ∈ Sec := by
    rintro ⟨ξb, cfg⟩ hp
    rw [Finset.mem_product] at hp
    have hsec_cfg := sectorOfLink_of_mem_fixedParitySliceFinset hp.2
    simp only [fixedParitySliceFinset, Finset.mem_filter, mem_fakeFlatFinset] at hp
    simp only [Sec, Finset.mem_filter, mem_fakeFlatFinset, Ψ]
    refine ⟨isFakeFlat_siteGaugeTransform _ hp.2.1, ?_⟩
    rw [siteGaugeTransform_m, sectorOfLink_siteGaugeLink, hsec_cfg]
  have hfib_card : ∀ cfg' ∈ Sec, (Dom.filter (fun p ↦ Ψ p = cfg')).card = 2 := by
    intro cfg' hcfg'
    simp only [Sec, Finset.mem_filter, mem_fakeFlatFinset] at hcfg'
    let δ : LinkField D L := cfg'.m - canonicalSectorLink s
    have hδ_ff : IsFakeFlatLink δ := by
      intro q x
      rw [plaquette_sub, plaquette_canonicalSectorLink, sub_zero]
      exact hcfg'.1.isFakeFlatLink q x
    have hδ_sec : sectorOfLink δ = fun _ ↦ false := by
      funext μ
      have hps1 : polyakovSum δ μ 0 =
          polyakovSum cfg'.m μ 0 - polyakovSum (canonicalSectorLink (L := L) s) μ 0 := by
        simp_rw [polyakovSum_def]
        simp only [δ, Pi.sub_apply, Finset.sum_sub_distrib]
      have hps : polyakovSum δ μ 0 = polyakovSum cfg'.m μ 0 - if s μ then 1 else 0 := by
        rw [hps1, polyakovSum_canonicalSectorLink]
      have hm0 : decide ((polyakovSum cfg'.m μ 0).val % 2 = 1) = s μ := congrFun hcfg'.2 μ
      simp only [sectorOfLink_def, hps, ← hm0]
      have hgen : ∀ a : ZMod 4,
          decide ((a - if decide (a.val % 2 = 1) then 1 else 0).val % 2 = 1) = false := by decide
      exact hgen (polyakovSum cfg'.m μ 0)
    let ξ₀ := torusPotential δ
    let ξb₀ : TorusSite D L → Bool := fun x ↦ decide ((ξ₀ x).val % 2 = 1)
    have hpar₀ : ∀ μ x,
        2 * (δ μ x - (liftBool ξb₀ (x + unitVec L μ) - liftBool ξb₀ x)) = 0 := by
      intro μ x
      have hpot := two_mul_sub_torusPotential_coboundary hδ_ff hδ_sec μ x
      have hmod : ∀ a b : ZMod 4,
          2 * ((if decide (a.val % 2 = 1) then (1 : ZMod 4) else 0) - a) = 0 ∧
          2 * ((if decide (b.val % 2 = 1) then (1 : ZMod 4) else 0) - b) = 0 := by decide
      rcases hmod (ξ₀ (x + unitVec L μ)) (ξ₀ x) with ⟨ha, hb⟩
      have hlin : 2 * (δ μ x - (liftBool ξb₀ (x + unitVec L μ) - liftBool ξb₀ x)) =
          2 * (δ μ x - (ξ₀ (x + unitVec L μ) - ξ₀ x)) -
            2 * ((if decide ((ξ₀ (x + unitVec L μ)).val % 2 = 1) then (1 : ZMod 4) else 0) -
              ξ₀ (x + unitVec L μ)) +
            2 * ((if decide ((ξ₀ x).val % 2 = 1) then (1 : ZMod 4) else 0) - ξ₀ x) := by
        simp only [liftBool, ξb₀]
        ring
      rw [hlin, hpot, ha, hb]
      simp
    let ξb₁ : TorusSite D L → Bool := fun x ↦ !(ξb₀ x)
    have hpar₁ : ∀ μ x,
        2 * (δ μ x - (liftBool ξb₁ (x + unitVec L μ) - liftBool ξb₁ x)) = 0 := by
      intro μ x
      have hnot : ∀ a b : Bool,
          (if !a then (1 : ZMod 4) else 0) - (if !b then 1 else 0) =
            -((if a then 1 else 0) - (if b then 1 else 0)) := by decide
      have hrel := hnot (ξb₀ (x + unitVec L μ)) (ξb₀ x)
      have hlin : 2 * (δ μ x - (liftBool ξb₁ (x + unitVec L μ) - liftBool ξb₁ x)) =
          2 * (δ μ x - (liftBool ξb₀ (x + unitVec L μ) - liftBool ξb₀ x)) +
            (4 : ZMod 4) * (liftBool ξb₀ (x + unitVec L μ) - liftBool ξb₀ x) := by
        dsimp only [liftBool, ξb₁]
        rw [hrel]
        ring
      have h4 : (4 : ZMod 4) = 0 := by decide
      rw [hlin, hpar₀ μ x, h4, zero_mul, add_zero]
    let c₀ := siteGaugeTransform (-liftBool ξb₀) cfg'
    let c₁ := siteGaugeTransform (-liftBool ξb₁) cfg'
    have hmem_of_par : ∀ ξb : TorusSite D L → Bool,
        (∀ μ x, 2 * (δ μ x - (liftBool ξb (x + unitVec L μ) - liftBool ξb x)) = 0) →
        (ξb, siteGaugeTransform (-liftBool ξb) cfg') ∈ Dom ∧
          Ψ (ξb, siteGaugeTransform (-liftBool ξb) cfg') = cfg' := by
      intro ξb hp
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp only [fixedParitySliceFinset, Finset.mem_filter, mem_fakeFlatFinset]
        refine ⟨isFakeFlat_siteGaugeTransform _ hcfg'.1, ?_⟩
        funext μ x
        rw [linkParity_eq_iff_two_mul_sub_eq_zero]
        have hsub : (siteGaugeTransform (-liftBool ξb) cfg').m μ x - canonicalSectorLink s μ x =
            δ μ x - (liftBool ξb (x + unitVec L μ) - liftBool ξb x) := by
          simp only [siteGaugeTransform_m, siteGaugeLink_def, δ, Pi.sub_apply, Pi.neg_apply]
          ring
        rw [hsub]
        exact hp μ x
      · dsimp only [Ψ]
        rw [← siteGaugeTransform_add_cfg, neg_add_cancel, siteGaugeTransform_zero_cfg]
    have hfilter_eq : Dom.filter (fun p ↦ Ψ p = cfg') = {(ξb₀, c₀), (ξb₁, c₁)} := by
      ext ⟨ξb, cfg⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hdom, hΨ⟩
        rw [Finset.mem_product] at hdom
        have hcfg_eq : cfg = siteGaugeTransform (-liftBool ξb) cfg' := by
          have h1 := congrArg (siteGaugeTransform (-liftBool ξb)) hΨ
          dsimp only [Ψ] at h1
          rw [← siteGaugeTransform_add_cfg, add_neg_cancel, siteGaugeTransform_zero_cfg] at h1
          exact h1
        have hpar_ξb : ∀ μ x,
            2 * (δ μ x - (liftBool ξb (x + unitVec L μ) - liftBool ξb x)) = 0 := by
          intro μ x
          have hslice := hdom.2
          simp only [fixedParitySliceFinset, Finset.mem_filter] at hslice
          have heq_p := congrFun (congrFun hslice.2 μ) x
          rw [linkParity_eq_iff_two_mul_sub_eq_zero, hcfg_eq] at heq_p
          have hsub : (siteGaugeTransform (-liftBool ξb) cfg').m μ x - canonicalSectorLink s μ x =
              δ μ x - (liftBool ξb (x + unitVec L μ) - liftBool ξb x) := by
            simp only [siteGaugeTransform_m, siteGaugeLink_def, δ, Pi.sub_apply, Pi.neg_apply]
            ring
          rwa [hsub] at heq_p
        have hconst : ∀ x : TorusSite D L, Bool.xor (ξb x) (ξb₀ x) = Bool.xor (ξb 0) (ξb₀ 0) := by
          refine fun x ↦ torusSite_eq_of_unitVec_invariant
            (fun z ↦ Bool.xor (ξb z) (ξb₀ z)) (fun ν z ↦ ?_) x 0
          have hd : 2 * (((liftBool ξb (z + unitVec L ν) - liftBool ξb z) -
              (liftBool ξb₀ (z + unitVec L ν) - liftBool ξb₀ z))) = 0 := by
            have hlin : 2 * (((liftBool ξb (z + unitVec L ν) - liftBool ξb z) -
                (liftBool ξb₀ (z + unitVec L ν) - liftBool ξb₀ z))) =
                2 * (δ ν z - (liftBool ξb₀ (z + unitVec L ν) - liftBool ξb₀ z)) -
                  2 * (δ ν z - (liftBool ξb (z + unitVec L ν) - liftBool ξb z)) := by ring
            rw [hlin, hpar₀ ν z, hpar_ξb ν z, sub_self]
          exact xor_const_of_two_mul_lift_diff (ξb (z + unitVec L ν)) (ξb z)
            (ξb₀ (z + unitVec L ν)) (ξb₀ z) hd
        by_cases hx0 : Bool.xor (ξb 0) (ξb₀ 0) = false
        · left
          have hξ_eq : ξb = ξb₀ :=
            funext fun x ↦ bool_eq_of_xor_eq_false (ξb x) (ξb₀ x) ((hconst x).trans hx0)
          subst hξ_eq
          exact ⟨rfl, hcfg_eq⟩
        · right
          have hξ_eq : ξb = ξb₁ :=
            funext fun x ↦ bool_eq_not_of_xor_eq_ne_false (ξb x) (ξb₀ x) (ξb 0) (ξb₀ 0)
              (hconst x) hx0
          subst hξ_eq
          exact ⟨rfl, hcfg_eq⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hmem_of_par ξb₀ hpar₀
        · exact hmem_of_par ξb₁ hpar₁
    have hne : (ξb₀, c₀) ≠ (ξb₁, c₁) := by
      intro heq
      exact bool_self_ne_not (ξb₀ 0) (congrFun (congrArg Prod.fst heq) 0)
    rw [hfilter_eq]
    simp [hne]
  have hw_Ψ : ∀ p ∈ Dom, w (Ψ p) = w p.2 := by
    rintro ⟨ξb, cfg⟩ hp
    rw [Finset.mem_product] at hp
    simp only [fixedParitySliceFinset, Finset.mem_filter, mem_fakeFlatFinset] at hp
    simp only [w, Ψ, totalAction_siteGaugeTransform J₁ J₂ _ hp.2.1, hO _ _ hp.2.1]
  have hdom_sum : (∑ p ∈ Dom, w (Ψ p)) = (2 ^ N₀ : ℂ) * sliceStateSum s J₁ J₂ O := by
    rw [Finset.sum_congr rfl hw_Ψ, Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rfl
  have hfib_sum : (∑ p ∈ Dom, w (Ψ p)) = 2 * ∑ cfg' ∈ Sec, w cfg' := by
    have hf := Finset.sum_fiberwise_of_maps_to (s := Dom) (t := Sec) (g := Ψ)
      (f := fun p ↦ w (Ψ p)) hmaps
    rw [← hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun cfg' hcfg' ↦ ?_
    have hconst : ∀ p ∈ Dom.filter (fun p ↦ Ψ p = cfg'), w (Ψ p) = w cfg' := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      rw [hp.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib_card cfg' hcfg', nsmul_eq_mul]
    norm_num
  have hpow : (2 ^ N₀ : ℂ) = 2 * (2 ^ (N₀ - 1) : ℂ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN₀, pow_succ]
    ring
  rw [hsec_sum]
  rw [hfib_sum, hpow, mul_assoc] at hdom_sum
  dsimp only [N₀] at hdom_sum
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hdom_sum

/-- Exact Boltzmann equivalence (`main.tex:396`): for every site-gauge-invariant observable $O$,
the normalized Boltzmann expectation over the ergodic fixed-link-parity slice
`fixedParitySliceFinset D L s` equals the full topological-sector expectation
`sectorExpectation s J₁ J₂ O`. -/
theorem sliceExpectation_eq_sectorExpectation {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (s : TopologicalSector D) (J₁ J₂ : ℝ) {O : GaugeConfig D L → ℂ}
    (hO : ∀ (ξ : TorusSite D L → ZMod 4) (cfg : GaugeConfig D L),
      IsFakeFlat cfg → O (siteGaugeTransform ξ cfg) = O cfg) :
    sliceExpectation s J₁ J₂ O = sectorExpectation s J₁ J₂ O := by
  unfold sliceExpectation slicePartitionFn
  simp_rw [sectorExpectation_def, expectation_def, partitionFn_def, ← sectorStateSum_def]
  have hnum := sectorStateSum_eq_pow_mul_sliceStateSum s J₁ J₂ hO
  have hden := sectorStateSum_eq_pow_mul_sliceStateSum (L := L) s J₁ J₂
    (O := fun _ ↦ 1) (fun _ _ _ ↦ rfl)
  rw [hnum, hden]
  have hc : (2 ^ (Fintype.card (TorusSite D L) - 1) : ℂ) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  exact (mul_div_mul_left _ _ hc).symm

/-! ### 5. Local Plaquette and Cube Observables ($F$ and $G$), Action Laws, and Continuity -/

/-- Local 4D plaquette observable $F = \left|\frac{1}{6 V} \sum_x \sum_{\mu < \nu}
f_{\mu\nu}(x)\right|$ (`main.tex:412`, Eq. (3.3)). -/
noncomputable def avgPlaquetteObs {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] (m : LinkField 4 L) : ℝ :=
  |(1 / (6 * (Fintype.card (TorusSite 4 L) : ℝ))) *
    ∑ x : TorusSite 4 L, ∑ p : OrientedPair 4, ((plaquette m p x).val : ℝ)|

/-- Local 4D cube observable $G = \left|\frac{1}{4 V} \sum_x \sum_{\mu < \nu < \rho}
g_{\mu\nu\rho}(x)\right|$ (`main.tex:413`, Eq. (3.4)). -/
noncomputable def avgCubeObs {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)] (cfg : GaugeConfig 4 L) : ℝ :=
  |(1 / (4 * (Fintype.card (TorusSite 4 L) : ℝ))) *
    ∑ x : TorusSite 4 L, ∑ t : OrientedTriple 4, ((cubeObservable cfg t x).val : ℝ)|

private lemma card_orientedPair_four : Fintype.card (OrientedPair 4) = 6 := by
  decide

private lemma card_orientedTriple_four : Fintype.card (OrientedTriple 4) = 4 := by
  decide

private lemma evenSign_eq_one_sub_val {z : ZMod 4} (hz : 2 * z = 0) :
    evenSign z = 1 - (z.val : ℝ) := by
  rcases (two_mul_eq_zero_iff z).mp hz with h0 | h2
  · rw [h0, evenSign_zero]
    norm_num
  · rw [h2, evenSign_two]
    have hv : (2 : ZMod 4).val = 2 := rfl
    rw [hv]
    norm_num

/-- Exact 4D affine relation $S_1(m) = 6 V (F(m) - 1)$ on fake-flat link configurations
(`main.tex:431-434`). -/
theorem plaquetteAction_eq_six_vol_mul_avgPlaquetteObs_sub_one {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    {m : LinkField 4 L} (hm : IsFakeFlatLink m) :
    plaquetteAction m =
      6 * (Fintype.card (TorusSite 4 L) : ℝ) * (avgPlaquetteObs m - 1) := by
  set V : ℝ := (Fintype.card (TorusSite 4 L) : ℝ)
  have hV_pos : 0 < V := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_nonneg : 0 ≤ (1 / (6 * V)) *
      ∑ x : TorusSite 4 L, ∑ p : OrientedPair 4, ((plaquette m p x).val : ℝ) :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hF : avgPlaquetteObs m = (1 / (6 * V)) *
      ∑ x : TorusSite 4 L, ∑ p : OrientedPair 4, ((plaquette m p x).val : ℝ) := by
    unfold avgPlaquetteObs
    exact abs_of_nonneg hsum_nonneg
  rw [hF, plaquetteAction_def]
  have hcongr : ∀ x : TorusSite 4 L,
      (∑ p : OrientedPair 4, evenSign (plaquette m p x)) =
        6 - ∑ p : OrientedPair 4, ((plaquette m p x).val : ℝ) := by
    intro x
    have h1 : ∀ p ∈ (Finset.univ : Finset (OrientedPair 4)),
        evenSign (plaquette m p x) = 1 - ((plaquette m p x).val : ℝ) :=
      fun p _ ↦ evenSign_eq_one_sub_val (hm p x)
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      card_orientedPair_four]
    norm_num
  simp only [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
  have h6V_ne : 6 * V ≠ 0 := ne_of_gt (by positivity)
  field_simp [h6V_ne]
  simp only [nsmul_eq_mul, V]
  ring

/-- Exact 4D affine relation $S_2(m, n) = 4 V (G(m, n) - 1)$ on fake-flat configurations
(`main.tex:434`). -/
theorem cubeAction_eq_four_vol_mul_avgCubeObs_sub_one {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    {cfg : GaugeConfig 4 L} (hff : IsFakeFlat cfg) :
    cubeAction cfg =
      4 * (Fintype.card (TorusSite 4 L) : ℝ) * (avgCubeObs cfg - 1) := by
  set V : ℝ := (Fintype.card (TorusSite 4 L) : ℝ)
  have hV_pos : 0 < V := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_nonneg : 0 ≤ (1 / (4 * V)) *
      ∑ x : TorusSite 4 L, ∑ t : OrientedTriple 4, ((cubeObservable cfg t x).val : ℝ) :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hG : avgCubeObs cfg = (1 / (4 * V)) *
      ∑ x : TorusSite 4 L, ∑ t : OrientedTriple 4, ((cubeObservable cfg t x).val : ℝ) := by
    unfold avgCubeObs
    exact abs_of_nonneg hsum_nonneg
  rw [hG, cubeAction_def]
  have hcongr : ∀ x : TorusSite 4 L,
      (∑ t : OrientedTriple 4, evenSign (cubeObservable cfg t x)) =
        4 - ∑ t : OrientedTriple 4, ((cubeObservable cfg t x).val : ℝ) := by
    intro x
    have h1 : ∀ t ∈ (Finset.univ : Finset (OrientedTriple 4)),
        evenSign (cubeObservable cfg t x) = 1 - ((cubeObservable cfg t x).val : ℝ) :=
      fun t _ ↦ evenSign_eq_one_sub_val (two_mul_cubeObservable_of_isFakeFlat hff t x)
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      card_orientedTriple_four]
    norm_num
  simp only [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
  have h4V_ne : 4 * V ≠ 0 := ne_of_gt (by positivity)
  field_simp [h4V_ne]
  simp only [nsmul_eq_mul, V]
  ring

/-- $\langle F \rangle$ is independent of both $J_2$ and the topological sector $s$, and equals
its Wegner $\mathbb{Z}_2$ gauge model expectation (`main.tex:415`). -/
theorem sectorExpectation_avgPlaquetteObs_eq_wegner {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    (s : TopologicalSector 4) (J₁ J₂ : ℝ) :
    sectorExpectation (L := L) s J₁ J₂ (fun cfg ↦ ((avgPlaquetteObs cfg.m : ℝ) : ℂ)) =
      wegnerExpectation (L := L) (fun m ↦ ((avgPlaquetteObs m : ℝ) : ℂ)) J₁ := by
  rw [sectorExpectation_def]
  refine expectation_plaquette_eq_wegnerExpectation (L := L) (sectorIndicator s) J₁ J₂
    (O₁ := fun m ↦ ((avgPlaquetteObs m : ℝ) : ℂ)) ?_ ?_
  · intro m₁ m₂ hplaq
    unfold avgPlaquetteObs
    simp only [hplaq]
  · simp only [sectorIndicator_def, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    have hcast : sectorWeight (L := L) (fun _ ↦ 1) J₂ s =
        ((realSectorPartitionWeight (L := L) J₂ s : ℝ) : ℂ) := by
      simp only [sectorWeight_def, faceSectorWeight_def, realSectorPartitionWeight_def, mul_one,
        ← Complex.ofReal_sum]
    rw [hcast]
    exact_mod_cast ne_of_gt (realSectorPartitionWeight_pos J₂ s)

/-- Any observable depending solely on cube observables $g_{\mu\nu\rho}(x)$ has identical
expectation across all couplings $J_1$ and all topological sectors $s$ (`main.tex:415`). -/
theorem sectorExpectation_cube_indep_J1_and_sector {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    {O₂ : GaugeConfig D L → ℂ}
    (hcube : ∀ c₁ c₂ : GaugeConfig D L,
      (∀ t x, cubeObservable c₁ t x = cubeObservable c₂ t x) → O₂ c₁ = O₂ c₂)
    (s s' : TopologicalSector D) (J₁ J₁' J₂ : ℝ) :
    sectorExpectation s J₁ J₂ O₂ = sectorExpectation s' J₁' J₂ O₂ := by
  have h1 : IsPlaquetteObservable (fun _ : LinkField D L ↦ (1 : ℂ)) := fun _ _ _ ↦ rfl
  have hO₂ : IsLinkMoveGaugeInvariant O₂ := isLinkMoveGaugeInvariant_of_cube_dep hcube
  have hf1 := expectation_factorization (sectorIndicator s) J₁ J₂ h1 hO₂
  have hf2 := expectation_factorization (sectorIndicator s') J₁' J₂ h1 hO₂
  simp only [one_mul] at hf1 hf2
  have hw1 : wegnerExpectation (D := D) (L := L) (fun _ ↦ 1) J₁ = 1 :=
    div_self (wegnerPartitionFn_pos J₁).2
  have hw2 : wegnerExpectation (D := D) (L := L) (fun _ ↦ 1) J₁' = 1 :=
    div_self (wegnerPartitionFn_pos J₁').2
  simp_rw [sectorExpectation_def]
  rw [hf1, hf2, hw1, hw2, one_mul, one_mul]
  simp only [sectorIndicator_def, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [sectorWeight_eq_trivial_of_cube_dep hcube J₂ s,
    sectorWeight_eq_trivial_of_cube_dep hcube J₂ s',
    sectorWeight_eq_trivial_of_cube_dep (fun _ _ _ ↦ rfl) J₂ s,
    sectorWeight_eq_trivial_of_cube_dep (fun _ _ _ ↦ rfl) J₂ s']

/-- $\langle G \rangle$ is strictly independent of both $J_1$ and the topological sector $s$
(`main.tex:415`). -/
theorem sectorExpectation_avgCubeObs_indep_J1_and_sector {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    (s s' : TopologicalSector 4) (J₁ J₁' J₂ : ℝ) :
    sectorExpectation (L := L) s J₁ J₂ (fun cfg ↦ ((avgCubeObs cfg : ℝ) : ℂ)) =
      sectorExpectation (L := L) s' J₁' J₂ (fun cfg ↦ ((avgCubeObs cfg : ℝ) : ℂ)) := by
  apply sectorExpectation_cube_indep_J1_and_sector
  intro c₁ c₂ hc
  unfold avgCubeObs
  simp only [hc]

/-- Normalized cube fluctuation $\sqrt{\langle (G - \langle G \rangle)^2 \rangle V^{-1}}$
(`main.tex:434`). -/
noncomputable def cubeFluctuation {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    (s : TopologicalSector 4) (J₁ J₂ : ℝ) : ℝ :=
  let meanG : ℝ := (sectorExpectation (L := L) s J₁ J₂
    (fun cfg ↦ ((avgCubeObs cfg : ℝ) : ℂ))).re
  let varG : ℝ := (sectorExpectation (L := L) s J₁ J₂
    (fun cfg ↦ (((avgCubeObs cfg - meanG) ^ 2 : ℝ) : ℂ))).re
  Real.sqrt (varG * (Fintype.card (TorusSite 4 L) : ℝ)⁻¹)

/-- The cube fluctuation $\sqrt{\langle (G - \langle G \rangle)^2 \rangle V^{-1}}$ is strictly
independent of both $J_1$ and the topological sector $s$ (`main.tex:434`, `461`). -/
theorem cubeFluctuation_indep_J1_and_sector {L : Fin 4 → ℕ} [∀ ν, NeZero (L ν)]
    (s s' : TopologicalSector 4) (J₁ J₁' J₂ : ℝ) :
    cubeFluctuation (L := L) s J₁ J₂ = cubeFluctuation (L := L) s' J₁' J₂ := by
  unfold cubeFluctuation
  have hm : (sectorExpectation (L := L) s J₁ J₂ (fun cfg ↦ ((avgCubeObs cfg : ℝ) : ℂ))).re =
      (sectorExpectation (L := L) s' J₁' J₂ (fun cfg ↦ ((avgCubeObs cfg : ℝ) : ℂ))).re :=
    congrArg Complex.re (sectorExpectation_avgCubeObs_indep_J1_and_sector s s' J₁ J₁' J₂)
  dsimp only
  rw [hm]
  set μG := (sectorExpectation (L := L) s' J₁' J₂ (fun cfg ↦ ((avgCubeObs cfg : ℝ) : ℂ))).re
  have hvar :
      sectorExpectation (L := L) s J₁ J₂ (fun cfg ↦ (((avgCubeObs cfg - μG) ^ 2 : ℝ) : ℂ)) =
        sectorExpectation (L := L) s' J₁' J₂
          (fun cfg ↦ (((avgCubeObs cfg - μG) ^ 2 : ℝ) : ℂ)) := by
    apply sectorExpectation_cube_indep_J1_and_sector
    intro c₁ c₂ hc
    have hG : avgCubeObs c₁ = avgCubeObs c₂ := by
      unfold avgCubeObs
      simp only [hc]
    rw [hG]
  rw [hvar]

private lemma continuous_finset_sum_aux {α X : Type*} [TopologicalSpace X]
    (t : Finset α) (f : α → X → ℂ) (hf : ∀ a ∈ t, Continuous (f a)) :
    Continuous (fun p : X ↦ ∑ a ∈ t, f a p) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a u hau ih =>
    have ha : Continuous (f a) := hf a (Finset.mem_insert_self a u)
    have hu : Continuous (fun p : X ↦ ∑ b ∈ u, f b p) :=
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hadd : (fun p : X ↦ ∑ b ∈ insert a u, f b p) =
        fun p : X ↦ f a p + ∑ b ∈ u, f b p :=
      funext fun p ↦ Finset.sum_insert hau
    rw [hadd]
    exact ha.add hu

/-- Joint continuity of `sectorExpectation s J₁ J₂ O` in $(J_1, J_2) \in \mathbb{R}^2$ on every
finite torus (`main.tex:434`). -/
theorem continuous_sectorExpectation {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (s : TopologicalSector D) (O : GaugeConfig D L → ℂ) :
    Continuous (fun p : ℝ × ℝ ↦ sectorExpectation s p.1 p.2 O) := by
  have hcont_sum : ∀ Q : GaugeConfig D L → ℂ,
      Continuous (fun p : ℝ × ℝ ↦ stateSum (sectorIndicator s) p.1 p.2 Q) := by
    intro Q
    simp_rw [stateSum_def]
    refine continuous_finset_sum_aux (fakeFlatFinset D L) _ fun cfg _ ↦ ?_
    have hact : Continuous (fun p : ℝ × ℝ ↦ -totalAction p.1 p.2 cfg) := by
      simp_rw [totalAction_def]
      exact Continuous.neg
        ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const))
    have hexp_c := Complex.continuous_ofReal.comp (Real.continuous_exp.comp hact)
    exact (continuous_const.mul hexp_c).mul continuous_const
  have hdiv : Continuous (fun p : ℝ × ℝ ↦
      stateSum (sectorIndicator s) p.1 p.2 O /
        stateSum (sectorIndicator s) p.1 p.2 (fun _ ↦ 1)) :=
    Continuous.div (hcont_sum O) (hcont_sum (fun _ ↦ 1))
      fun p ↦ (sectorPartitionFn_pos (L := L) s p.1 p.2).2
  exact hdiv

theorem continuous_sectorExpectation_snd {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (s : TopologicalSector D) (J₁ : ℝ) (O : GaugeConfig D L → ℂ) :
    Continuous (fun J₂ : ℝ ↦ sectorExpectation s J₁ J₂ O) := by
  have hcont_sum : ∀ Q : GaugeConfig D L → ℂ,
      Continuous (fun J₂ : ℝ ↦ stateSum (sectorIndicator s) J₁ J₂ Q) := by
    intro Q
    simp_rw [stateSum_def]
    refine continuous_finset_sum_aux (fakeFlatFinset D L) _ fun cfg _ ↦ ?_
    have hact : Continuous (fun J₂ : ℝ ↦ -totalAction J₁ J₂ cfg) := by
      simp_rw [totalAction_def]
      exact Continuous.neg (continuous_const.add (continuous_id.mul continuous_const))
    have hexp_c := Complex.continuous_ofReal.comp (Real.continuous_exp.comp hact)
    exact (continuous_const.mul hexp_c).mul continuous_const
  have hdiv : Continuous (fun J₂ : ℝ ↦
      stateSum (sectorIndicator s) J₁ J₂ O /
        stateSum (sectorIndicator s) J₁ J₂ (fun _ ↦ 1)) :=
    Continuous.div (hcont_sum O) (hcont_sum (fun _ ↦ 1))
      fun J₂ ↦ (sectorPartitionFn_pos (L := L) s J₁ J₂).2
  exact hdiv

/-- Continuity of the cube-action part $\langle S_2 \rangle_{s, J_1, J_2}$ as a function of $J_2$
(`main.tex:434`). -/
theorem continuous_sectorExpectation_cubeAction {D : ℕ} {L : Fin D → ℕ} [∀ ν, NeZero (L ν)]
    (s : TopologicalSector D) (J₁ : ℝ) :
    Continuous (fun J₂ : ℝ ↦
      sectorExpectation (L := L) s J₁ J₂
        (fun cfg : GaugeConfig D L ↦ ((cubeAction cfg : ℝ) : ℂ))) :=
  continuous_sectorExpectation_snd s J₁
    (fun cfg : GaugeConfig D L ↦ ((cubeAction cfg : ℝ) : ℂ))

end Papers.arxiv_2105_05671
