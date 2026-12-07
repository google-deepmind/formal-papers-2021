module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Hennings, Milena Petkovic, Tom
   Streubel, "On the Numerical Treatment of Interlaced Target Values -- Modeling, Optimization
   and Simulation of Regulating Valves in Gas Networks", arXiv:2112.09622,
   https://arxiv.org/abs/2112.09622. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2112_09622.PipePDE

/-!
# Directed Graph Gas Networks, Kirchhoff Laws, and Regulator Sub-Networks

Formalizes macroscopic gas networks on finite directed graphs (`Digraph`), Kirchhoff nodal mass
balance and pressure continuity, global network mass conservation, coupled gas-network PDE
solutions, the three-element regulator sub-network (`\mathcal{P}_\ell, \mathcal{RG},
\mathcal{P}_r`) and its inlet/outlet pressure-flow sensitivity tendencies, and benchmark path
network witnesses.

## Main declarations

- **Kirchhoff laws & global conservation**: `IsKirchhoffFlowBalanced`,
  `isKirchhoffFlowBalanced_iff_filter`, `IsKirchhoffPressureContinuous`, `IsGasNetworkSolutionOn`,
  `sum_nodalFlow_add_arcDiff_eq_zero`, `sum_nodalFlow_eq_zero_of_eq`,
  `sum_nodalFlow_add_arcDiff_eq_zero_of_isGasNetworkSolutionOn`.
- **Regulator sub-network & sensitivities**: `IsRegulatorSubnetworkSolOn`,
  `regulatorSubnetwork_flux_conservation`, `regulatorSubnetwork_entry_deriv_neg`,
  `regulatorSubnetwork_entry_deriv_pos`, `regulatorSubnetwork_exit_deriv_pos`,
  `regulatorSubnetwork_exit_deriv_neg`.
- **Non-vacuity & benchmark witnesses**: `exists_kirchhoff_digraph`,
  `exists_isGasNetworkSolutionOn`, `exists_benchmark_pipe_physical`.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2112.09622v1`, 2021-12-17):
- Section 2.2 (lines 213--243): directed graph gas network model and Kirchhoff nodal laws.
- Section 3.1 (Figure 1, lines 307--363): 3-element regulator sub-network and local pressure-flow
  tendencies.
- Section 6 (Figure 3, lines 731--759): 4-node pipe-regulator-pipe path benchmark parameters
  (`L = 10 km`, `D = 0.9 m`, `r = 0.012 mm`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_09622

open PaperLib

/-! ### 6. Directed Graph Gas Networks and Kirchhoff Laws -/

section Network

/-- First Kirchhoff law (nodal mass-flow balance) on a finite directed graph `G` at time `t`,
expressed over the incoming and outgoing neighbor sets `G.inNeighborSet n` and
`G.outNeighborSet n`. -/
def IsKirchhoffFlowBalanced {N : Type*} [Fintype N] (G : Digraph N)
    (qNode : N → ℝ → ℝ) (qL qR : N → N → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ n : N, qNode n t + ∑ m ∈ (G.inNeighborSet n).toFinite.toFinset, qR m n t =
    ∑ m ∈ (G.outNeighborSet n).toFinite.toFinset, qL n m t

/-- Definitional expansion of `IsKirchhoffFlowBalanced`. -/
lemma isKirchhoffFlowBalanced_def {N : Type*} [Fintype N] (G : Digraph N)
    (qNode : N → ℝ → ℝ) (qL qR : N → N → ℝ → ℝ) (t : ℝ) :
    IsKirchhoffFlowBalanced G qNode qL qR t =
      (∀ n : N, qNode n t + ∑ m ∈ (G.inNeighborSet n).toFinite.toFinset, qR m n t =
        ∑ m ∈ (G.outNeighborSet n).toFinite.toFinset, qL n m t) := by rfl

/-- Equivalence characterization of `IsKirchhoffFlowBalanced`. -/
@[simp, grind =]
theorem isKirchhoffFlowBalanced_iff {N : Type*} [Fintype N] (G : Digraph N)
    (qNode : N → ℝ → ℝ) (qL qR : N → N → ℝ → ℝ) (t : ℝ) :
    IsKirchhoffFlowBalanced G qNode qL qR t ↔
      ∀ n : N, qNode n t + ∑ m ∈ (G.inNeighborSet n).toFinite.toFinset, qR m n t =
        ∑ m ∈ (G.outNeighborSet n).toFinite.toFinset, qL n m t := Iff.rfl

/-- Characterization of `IsKirchhoffFlowBalanced` via `Finset.univ.filter` when `G.Adj` is
decidable. -/
theorem isKirchhoffFlowBalanced_iff_filter {N : Type*} [Fintype N] (G : Digraph N)
    [DecidableRel G.Adj] (qNode : N → ℝ → ℝ) (qL qR : N → N → ℝ → ℝ) (t : ℝ) :
    IsKirchhoffFlowBalanced G qNode qL qR t ↔
      ∀ n : N, qNode n t + ∑ m ∈ Finset.univ.filter (fun m ↦ G.Adj m n), qR m n t =
        ∑ m ∈ Finset.univ.filter (fun m ↦ G.Adj n m), qL n m t := by
  refine forall_congr' fun n ↦ ?_
  have hin : (G.inNeighborSet n).toFinite.toFinset = Finset.univ.filter (fun m ↦ G.Adj m n) := by
    ext m; simp
  have hout : (G.outNeighborSet n).toFinite.toFinset = Finset.univ.filter (fun m ↦ G.Adj n m) := by
    ext m; simp
  rw [hin, hout]

/-- Second Kirchhoff law (nodal pressure continuity) on a directed graph `G` at time `t`. -/
def IsKirchhoffPressureContinuous {N : Type*} (G : Digraph N)
    (pNode : N → ℝ → ℝ) (pL pR : N → N → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ n m : N, G.Adj n m → pL n m t = pNode n t ∧ pR n m t = pNode m t

/-- Definitional expansion of `IsKirchhoffPressureContinuous`. -/
lemma isKirchhoffPressureContinuous_def {N : Type*} (G : Digraph N)
    (pNode : N → ℝ → ℝ) (pL pR : N → N → ℝ → ℝ) (t : ℝ) :
    IsKirchhoffPressureContinuous G pNode pL pR t =
      (∀ n m : N, G.Adj n m → pL n m t = pNode n t ∧ pR n m t = pNode m t) := by rfl

/-- Equivalence characterization of `IsKirchhoffPressureContinuous`. -/
@[simp, grind =]
theorem isKirchhoffPressureContinuous_iff {N : Type*} (G : Digraph N)
    (pNode : N → ℝ → ℝ) (pL pR : N → N → ℝ → ℝ) (t : ℝ) :
    IsKirchhoffPressureContinuous G pNode pL pR t ↔
      ∀ n m : N, G.Adj n m → pL n m t = pNode n t ∧ pR n m t = pNode m t := Iff.rfl

/-- Coupled gas-network solution predicate on a finite directed graph `G` over time horizon `I`:
both Kirchhoff laws hold at every `t ∈ I`, and every pipe arc `pipes u v = some P` solves
`P.IsIsothermalEulerSolOn χ I (pArc u v) (qArc u v)` with matching endpoint traces. -/
def IsGasNetworkSolutionOn {N : Type*} [Fintype N] (G : Digraph N)
    (pipes : N → N → Option GasPipe) (χ : ℝ) (I : Set ℝ) (qNode pNode : N → ℝ → ℝ)
    (pL pR qL qR : N → N → ℝ → ℝ) (pArc qArc : N → N → ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ I, IsKirchhoffFlowBalanced G qNode qL qR t ∧
    IsKirchhoffPressureContinuous G pNode pL pR t) ∧
  (∀ u v : N, ∀ P : GasPipe, G.Adj u v → pipes u v = some P →
    P.IsIsothermalEulerSolOn χ I (pArc u v) (qArc u v) ∧
    ∀ t ∈ I, pL u v t = pArc u v 0 t ∧ pR u v t = pArc u v P.length t ∧
      qL u v t = qArc u v 0 t ∧ qR u v t = qArc u v P.length t)

/-- Definitional expansion of `IsGasNetworkSolutionOn`. -/
lemma isGasNetworkSolutionOn_def {N : Type*} [Fintype N] (G : Digraph N)
    (pipes : N → N → Option GasPipe) (χ : ℝ) (I : Set ℝ) (qNode pNode : N → ℝ → ℝ)
    (pL pR qL qR : N → N → ℝ → ℝ) (pArc qArc : N → N → ℝ → ℝ → ℝ) :
    IsGasNetworkSolutionOn G pipes χ I qNode pNode pL pR qL qR pArc qArc =
      ((∀ t ∈ I, IsKirchhoffFlowBalanced G qNode qL qR t ∧
        IsKirchhoffPressureContinuous G pNode pL pR t) ∧
      (∀ u v : N, ∀ P : GasPipe, G.Adj u v → pipes u v = some P →
        P.IsIsothermalEulerSolOn χ I (pArc u v) (qArc u v) ∧
        ∀ t ∈ I, pL u v t = pArc u v 0 t ∧ pR u v t = pArc u v P.length t ∧
          qL u v t = qArc u v 0 t ∧ qR u v t = qArc u v P.length t)) := by rfl

/-- Equivalence characterization of `IsGasNetworkSolutionOn`. -/
@[simp, grind =]
theorem isGasNetworkSolutionOn_iff {N : Type*} [Fintype N] (G : Digraph N)
    (pipes : N → N → Option GasPipe) (χ : ℝ) (I : Set ℝ) (qNode pNode : N → ℝ → ℝ)
    (pL pR qL qR : N → N → ℝ → ℝ) (pArc qArc : N → N → ℝ → ℝ → ℝ) :
    IsGasNetworkSolutionOn G pipes χ I qNode pNode pL pR qL qR pArc qArc ↔
      (∀ t ∈ I, IsKirchhoffFlowBalanced G qNode qL qR t ∧
        IsKirchhoffPressureContinuous G pNode pL pR t) ∧
      (∀ u v : N, ∀ P : GasPipe, G.Adj u v → pipes u v = some P →
        P.IsIsothermalEulerSolOn χ I (pArc u v) (qArc u v) ∧
        ∀ t ∈ I, pL u v t = pArc u v 0 t ∧ pR u v t = pArc u v P.length t ∧
          qL u v t = qArc u v 0 t ∧ qR u v t = qArc u v P.length t) := Iff.rfl

/-- Global network mass conservation at time `t`: under `IsKirchhoffFlowBalanced`, the sum of
all nodal external inflows plus all arc flux differences `qR a.1 a.2 t - qL a.1 a.2 t` vanishes. -/
theorem sum_nodalFlow_add_arcDiff_eq_zero {N : Type*} [Fintype N] {G : Digraph N}
    {qNode : N → ℝ → ℝ} {qL qR : N → N → ℝ → ℝ} {t : ℝ}
    (hbal : IsKirchhoffFlowBalanced G qNode qL qR t) :
    ∑ n : N, qNode n t +
      ∑ a ∈ G.arcSet.toFinite.toFinset, (qR a.1 a.2 t - qL a.1 a.2 t) = 0 := by
  classical
  rw [isKirchhoffFlowBalanced_iff_filter] at hbal
  have harc : G.arcSet.toFinite.toFinset = Finset.univ.filter (fun a : N × N ↦ G.Adj a.1 a.2) := by
    ext a; simp
  rw [harc]
  have hsum_nodes :
      ∑ n : N, (qNode n t + ∑ m ∈ Finset.univ.filter (fun m ↦ G.Adj m n), qR m n t) =
        ∑ n : N, ∑ m ∈ Finset.univ.filter (fun m ↦ G.Adj n m), qL n m t :=
    Finset.sum_congr rfl fun n _ ↦ hbal n
  rw [Finset.sum_add_distrib] at hsum_nodes
  have hin :
      ∑ n : N, ∑ m ∈ Finset.univ.filter (fun m ↦ G.Adj m n), qR m n t =
        ∑ a ∈ Finset.univ.filter (fun a : N × N ↦ G.Adj a.1 a.2), qR a.1 a.2 t := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  have hout :
      ∑ n : N, ∑ m ∈ Finset.univ.filter (fun m ↦ G.Adj n m), qL n m t =
        ∑ a ∈ Finset.univ.filter (fun a : N × N ↦ G.Adj a.1 a.2), qL a.1 a.2 t := by
    simp only [Finset.sum_filter, ← Fintype.sum_prod_type']
  rw [hin, hout] at hsum_nodes
  rw [Finset.sum_sub_distrib]
  linarith

/-- Equal-flux steady-arc specialization: if `IsKirchhoffFlowBalanced` holds and
`qR u v t = qL u v t` on every arc `(u, v)` of `G`, then total external nodal flow sums to `0`. -/
theorem sum_nodalFlow_eq_zero_of_eq {N : Type*} [Fintype N] {G : Digraph N}
    {qNode : N → ℝ → ℝ} {qL qR : N → N → ℝ → ℝ} {t : ℝ}
    (hbal : IsKirchhoffFlowBalanced G qNode qL qR t)
    (heq : ∀ u v : N, G.Adj u v → qR u v t = qL u v t) :
    ∑ n : N, qNode n t = 0 := by
  have hcons := sum_nodalFlow_add_arcDiff_eq_zero hbal
  have hzero :
      ∑ a ∈ G.arcSet.toFinite.toFinset, (qR a.1 a.2 t - qL a.1 a.2 t) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [Set.Finite.mem_toFinset, Digraph.mem_arcSet_iff] at ha
    rw [heq a.1 a.2 ha, sub_self]
  linarith

/-- Global network mass conservation at any time `t ∈ I` for a coupled gas-network solution. -/
theorem sum_nodalFlow_add_arcDiff_eq_zero_of_isGasNetworkSolutionOn
    {N : Type*} [Fintype N] {G : Digraph N}
    {pipes : N → N → Option GasPipe} {χ : ℝ} {I : Set ℝ}
    {qNode pNode : N → ℝ → ℝ} {pL pR qL qR : N → N → ℝ → ℝ}
    {pArc qArc : N → N → ℝ → ℝ → ℝ}
    (hsol : IsGasNetworkSolutionOn G pipes χ I qNode pNode pL pR qL qR pArc qArc)
    {t : ℝ} (ht : t ∈ I) :
    ∑ n : N, qNode n t +
      ∑ a ∈ G.arcSet.toFinite.toFinset, (qR a.1 a.2 t - qL a.1 a.2 t) = 0 :=
  sum_nodalFlow_add_arcDiff_eq_zero (hsol.1 t ht).1

/-- Coupled 3-element regulator sub-network solution on time set `I`, consisting of an entry pipe
`PL` (`\mathcal{P}_\ell^{\mathcal{RG}}`), an atomic regulator with mass flow `qReg`, and an exit
pipe `PR` (`\mathcal{P}_r^{\mathcal{RG}}`) coupled by internal Kirchhoff flow continuity. -/
def IsRegulatorSubnetworkSolOn (PL PR : GasPipe) (I : Set ℝ)
    (pEntry qEntry pExit qExit : ℝ → ℝ → ℝ) (qReg : ℝ → ℝ) : Prop :=
  PL.IsSpaceContinuousODESolOn I pEntry qEntry ∧
    PR.IsSpaceContinuousODESolOn I pExit qExit ∧
    ∀ t ∈ I, qEntry PL.length t = qReg t ∧ qExit 0 t = qReg t

/-- Definitional expansion of `IsRegulatorSubnetworkSolOn`. -/
lemma isRegulatorSubnetworkSolOn_def (PL PR : GasPipe) (I : Set ℝ)
    (pEntry qEntry pExit qExit : ℝ → ℝ → ℝ) (qReg : ℝ → ℝ) :
    IsRegulatorSubnetworkSolOn PL PR I pEntry qEntry pExit qExit qReg =
      (PL.IsSpaceContinuousODESolOn I pEntry qEntry ∧
        PR.IsSpaceContinuousODESolOn I pExit qExit ∧
        ∀ t ∈ I, qEntry PL.length t = qReg t ∧ qExit 0 t = qReg t) := by rfl

/-- Equivalence characterization of `IsRegulatorSubnetworkSolOn`. -/
@[simp, grind =]
theorem isRegulatorSubnetworkSolOn_iff (PL PR : GasPipe) (I : Set ℝ)
    (pEntry qEntry pExit qExit : ℝ → ℝ → ℝ) (qReg : ℝ → ℝ) :
    IsRegulatorSubnetworkSolOn PL PR I pEntry qEntry pExit qExit qReg ↔
      PL.IsSpaceContinuousODESolOn I pEntry qEntry ∧
        PR.IsSpaceContinuousODESolOn I pExit qExit ∧
        ∀ t ∈ I, qEntry PL.length t = qReg t ∧ qExit 0 t = qReg t := Iff.rfl

/-- Internal flux telescoping across the regulator sub-network: the sum of the entry-pipe and
exit-pipe net outflows equals `qExit PR.length t - qEntry 0 t`, independent of `qReg t`. -/
theorem regulatorSubnetwork_flux_conservation {PL PR : GasPipe} {I : Set ℝ}
    {pEntry qEntry pExit qExit : ℝ → ℝ → ℝ} {qReg : ℝ → ℝ}
    (hsub : IsRegulatorSubnetworkSolOn PL PR I pEntry qEntry pExit qExit qReg)
    {t : ℝ} (ht : t ∈ I) :
    (qEntry PL.length t - qEntry 0 t) + (qExit PR.length t - qExit 0 t) =
      qExit PR.length t - qEntry 0 t := by
  obtain ⟨hL, hR⟩ := hsub.2.2 t ht
  rw [hL, hR]
  ring

/-- When atomic regulator throughput exceeds entry-pipe inflow (`qEntry 0 t < qReg t`), pressure
in the entry pipe strictly decreases in time (`dpEntry < 0`). -/
theorem regulatorSubnetwork_entry_deriv_neg {PL PR : GasPipe} {I : Set ℝ}
    {pEntry qEntry pExit qExit : ℝ → ℝ → ℝ} {qReg : ℝ → ℝ} {x t dpEntry : ℝ}
    (hsub : IsRegulatorSubnetworkSolOn PL PR I pEntry qEntry pExit qExit qReg)
    (hx : x ∈ Set.Icc 0 PL.length) (ht : t ∈ I) (hI : UniqueDiffWithinAt ℝ I t)
    (hderiv : HasDerivWithinAt (fun τ ↦ pEntry x τ) dpEntry I t)
    (hB : 0 < bracketTerm PL.zPoly (pEntry x t)) (hκ : 0 < PL.kappa) (hL : 0 < PL.length)
    (hq : qEntry 0 t < qReg t) : dpEntry < 0 := by
  refine PL.deriv_neg_of_isSpaceContinuousODESolOn hsub.1 hx ht hI hderiv hB hκ hL ?_
  rwa [(hsub.2.2 t ht).1]

/-- When atomic regulator throughput falls below entry-pipe inflow (`qReg t < qEntry 0 t`),
pressure in the entry pipe strictly increases in time (`0 < dpEntry`). -/
theorem regulatorSubnetwork_entry_deriv_pos {PL PR : GasPipe} {I : Set ℝ}
    {pEntry qEntry pExit qExit : ℝ → ℝ → ℝ} {qReg : ℝ → ℝ} {x t dpEntry : ℝ}
    (hsub : IsRegulatorSubnetworkSolOn PL PR I pEntry qEntry pExit qExit qReg)
    (hx : x ∈ Set.Icc 0 PL.length) (ht : t ∈ I) (hI : UniqueDiffWithinAt ℝ I t)
    (hderiv : HasDerivWithinAt (fun τ ↦ pEntry x τ) dpEntry I t)
    (hB : 0 < bracketTerm PL.zPoly (pEntry x t)) (hκ : 0 < PL.kappa) (hL : 0 < PL.length)
    (hq : qReg t < qEntry 0 t) : 0 < dpEntry := by
  refine PL.deriv_pos_of_isSpaceContinuousODESolOn hsub.1 hx ht hI hderiv hB hκ hL ?_
  rwa [(hsub.2.2 t ht).1]

/-- When atomic regulator throughput exceeds exit-pipe outflow (`qExit PR.length t < qReg t`),
pressure in the exit pipe strictly increases in time (`0 < dpExit`). -/
theorem regulatorSubnetwork_exit_deriv_pos {PL PR : GasPipe} {I : Set ℝ}
    {pEntry qEntry pExit qExit : ℝ → ℝ → ℝ} {qReg : ℝ → ℝ} {x t dpExit : ℝ}
    (hsub : IsRegulatorSubnetworkSolOn PL PR I pEntry qEntry pExit qExit qReg)
    (hx : x ∈ Set.Icc 0 PR.length) (ht : t ∈ I) (hI : UniqueDiffWithinAt ℝ I t)
    (hderiv : HasDerivWithinAt (fun τ ↦ pExit x τ) dpExit I t)
    (hB : 0 < bracketTerm PR.zPoly (pExit x t)) (hκ : 0 < PR.kappa) (hL : 0 < PR.length)
    (hq : qExit PR.length t < qReg t) : 0 < dpExit := by
  refine PR.deriv_pos_of_isSpaceContinuousODESolOn hsub.2.1 hx ht hI hderiv hB hκ hL ?_
  rwa [(hsub.2.2 t ht).2]

/-- When atomic regulator throughput falls below exit-pipe outflow (`qReg t < qExit PR.length t`),
pressure in the exit pipe strictly decreases in time (`dpExit < 0`). -/
theorem regulatorSubnetwork_exit_deriv_neg {PL PR : GasPipe} {I : Set ℝ}
    {pEntry qEntry pExit qExit : ℝ → ℝ → ℝ} {qReg : ℝ → ℝ} {x t dpExit : ℝ}
    (hsub : IsRegulatorSubnetworkSolOn PL PR I pEntry qEntry pExit qExit qReg)
    (hx : x ∈ Set.Icc 0 PR.length) (ht : t ∈ I) (hI : UniqueDiffWithinAt ℝ I t)
    (hderiv : HasDerivWithinAt (fun τ ↦ pExit x τ) dpExit I t)
    (hB : 0 < bracketTerm PR.zPoly (pExit x t)) (hκ : 0 < PR.kappa) (hL : 0 < PR.length)
    (hq : qReg t < qExit PR.length t) : dpExit < 0 := by
  refine PR.deriv_neg_of_isSpaceContinuousODESolOn hsub.2.1 hx ht hI hderiv hB hκ hL ?_
  rwa [(hsub.2.2 t ht).2]

end Network

/-! ### 7. Non-Vacuity Witnesses -/

section Witnesses

private noncomputable def downhillPipe (p₀ : ℝ) : GasPipe where
  length := 1; diameter := 1; roughness := 1; gasConst := 1; temperature := 1; gravity := 1
  heightLeft := PipeFlow.nikuradseFriction 1 / 2 * (1 / PipeFlow.crossSectionArea 1) ^ 2 / p₀ ^ 2
  heightRight := 0; zPoly := constGasFactor 1

private lemma downhillPipe_isPhysical (p₀ : ℝ) : (downhillPipe p₀).IsPhysical := by
  rw [GasPipe.isPhysical_iff]; dsimp [downhillPipe]; norm_num

private lemma downhillPipe_momentumRHS_zero {p₀ : ℝ} (hp₀ : p₀ ≠ 0) :
    (downhillPipe p₀).momentumRHS p₀ 1 0 = 0 := by
  rw [GasPipe.momentumRHS_def, GasPipe.kappa_def, GasPipe.area_def, GasPipe.friction_def,
    GasPipe.secantSlope_def, GasPipe.zEval_def]
  dsimp [downhillPipe]
  have hA : PipeFlow.crossSectionArea 1 ≠ 0 := (PipeFlow.crossSectionArea_pos (by norm_num)).ne'
  simp only [constGasFactor_eval, IsothermalFlow.signedSq_def]
  norm_num; field_simp [hA, hp₀]; ring

private lemma downhillPipe_isIsothermalEulerSolOn_const (χ : ℝ) {p₀ : ℝ} (hp₀ : p₀ ≠ 0) :
    (downhillPipe p₀).IsIsothermalEulerSolOn χ (Set.Icc 0 1) (fun _ _ ↦ p₀) (fun _ _ ↦ 1) := by
  rw [GasPipe.isIsothermalEulerSolOn_iff]
  intro x _ t _
  refine ⟨0, 0, 0, 0, hasDerivWithinAt_const t (Set.Icc 0 1) p₀,
    fun _ ↦ hasDerivWithinAt_const t (Set.Icc 0 1) 1,
    hasDerivWithinAt_const x (Set.Icc 0 (downhillPipe p₀).length) p₀,
    hasDerivWithinAt_const x (Set.Icc 0 (downhillPipe p₀).length) 1,
    by simp [GasPipe.continuityRHS_def], ?_⟩
  rw [mul_zero]
  exact (downhillPipe_momentumRHS_zero hp₀).symm

private lemma fin4_path_kirchhoff_balanced (t : ℝ) :
    IsKirchhoffFlowBalanced (Digraph.mk fun u v : Fin 4 ↦ u.val + 1 = v.val)
      (fun n _ ↦ if n = 0 then 1 else if n = 3 then -1 else 0)
      (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1) t := by
  rw [isKirchhoffFlowBalanced_iff_filter]
  intro n
  simp only [Finset.sum_filter, Fin.sum_univ_four]
  fin_cases n <;> simp

/-- Non-vacuity witness for both Kirchhoff laws on a 4-node directed path network
`0 → 1 → 2 → 3` with nonzero boundary inflow/outflow and distinct nodal pressures. -/
theorem exists_kirchhoff_digraph :
    ∃ (G : Digraph (Fin 4))
      (qNode pNode : Fin 4 → ℝ → ℝ) (pL pR qL qR : Fin 4 → Fin 4 → ℝ → ℝ),
      IsKirchhoffFlowBalanced G qNode qL qR 0 ∧
      IsKirchhoffPressureContinuous G pNode pL pR 0 ∧
      qNode 0 0 ≠ 0 ∧ pNode 2 0 < pNode 1 0 := by
  let G : Digraph (Fin 4) := ⟨fun u v ↦ u.val + 1 = v.val⟩
  let qNode : Fin 4 → ℝ → ℝ := fun n _ ↦ if n = 0 then 1 else if n = 3 then -1 else 0
  let pNode : Fin 4 → ℝ → ℝ := fun n _ ↦ if n.val ≤ 1 then 1 else (1 / 2 : ℝ)
  refine ⟨G, qNode, pNode,
    fun u _ _ ↦ pNode u 0, fun _ v _ ↦ pNode v 0, fun _ _ _ ↦ 1, fun _ _ _ ↦ 1,
    fin4_path_kirchhoff_balanced 0, fun _ _ _ ↦ ⟨rfl, rfl⟩,
    by simp [qNode], by simp [pNode]; norm_num⟩

/-- Non-vacuity witness for `IsGasNetworkSolutionOn` on a 4-node directed path `0 → 1 → 2 → 3`
comprising two physical pipes `(0, 1)` and `(2, 3)` surrounding a regulator arc `(1, 2)`. -/
theorem exists_isGasNetworkSolutionOn :
    ∃ (G : Digraph (Fin 4)) (pipes : Fin 4 → Fin 4 → Option GasPipe)
      (qNode pNode : Fin 4 → ℝ → ℝ) (pL pR qL qR : Fin 4 → Fin 4 → ℝ → ℝ)
      (pArc qArc : Fin 4 → Fin 4 → ℝ → ℝ → ℝ),
      (∀ u v P, pipes u v = some P → P.IsPhysical) ∧
      IsGasNetworkSolutionOn G pipes 0 (Set.Icc 0 1) qNode pNode pL pR qL qR pArc qArc ∧
      qNode 0 0 ≠ 0 ∧ pNode 2 0 < pNode 1 0 := by
  let G : Digraph (Fin 4) := ⟨fun u v ↦ u.val + 1 = v.val⟩
  let pipes : Fin 4 → Fin 4 → Option GasPipe := fun u v ↦
    if u = 0 ∧ v = 1 then some (downhillPipe 1)
    else if u = 2 ∧ v = 3 then some (downhillPipe (1 / 2)) else none
  let qNode : Fin 4 → ℝ → ℝ := fun n _ ↦ if n = 0 then 1 else if n = 3 then -1 else 0
  let pNode : Fin 4 → ℝ → ℝ := fun n _ ↦ if n.val ≤ 1 then 1 else (1 / 2 : ℝ)
  let pArc : Fin 4 → Fin 4 → ℝ → ℝ → ℝ := fun u _ _ _ ↦ pNode u 0
  refine ⟨G, pipes, qNode, pNode,
    fun u _ _ ↦ pNode u 0, fun _ v _ ↦ pNode v 0, fun _ _ _ ↦ 1, fun _ _ _ ↦ 1,
    pArc, fun _ _ _ _ ↦ 1, ?_, ?_, by simp [qNode], by simp [pNode]; norm_num⟩
  · intro u v P hP
    dsimp only [pipes] at hP
    split_ifs at hP
    · cases hP; exact downhillPipe_isPhysical 1
    · cases hP; exact downhillPipe_isPhysical (1 / 2)
  · constructor
    · intro t _
      exact ⟨fin4_path_kirchhoff_balanced t, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩
    · intro u v P _ hP
      dsimp only [pipes] at hP
      split_ifs at hP with h01 h23
      · cases hP
        refine ⟨?_, fun t _ ↦ ⟨rfl, by simp [pArc, pNode, h01.1, h01.2], rfl, rfl⟩⟩
        simpa [pArc, pNode, h01.1] using downhillPipe_isIsothermalEulerSolOn_const 0 one_ne_zero
      · cases hP
        refine ⟨?_, fun t _ ↦ ⟨rfl, by simp [pArc, pNode, h23.1, h23.2], rfl, rfl⟩⟩
        simpa [pArc, pNode, h23.1] using
          downhillPipe_isIsothermalEulerSolOn_const 0 (by norm_num : (1 / 2 : ℝ) ≠ 0)

/-- Concrete physical pipe matching the benchmark geometry (`L = 10000`, `D = 0.9`,
`r = 0.000012`) with positive cross-section area and Nikuradse friction factor. -/
theorem exists_benchmark_pipe_physical :
    ∃ P : GasPipe, P.length = 10000 ∧ P.diameter = 9 / 10 ∧ P.roughness = 12 / 1000000 ∧
      P.IsPhysical ∧ 0 < P.area ∧ 0 < P.friction := by
  let P : GasPipe :=
    { length := 10000, diameter := 9 / 10, roughness := 12 / 1000000, gasConst := 518,
      temperature := 28315 / 100, gravity := 981 / 100, heightLeft := 0, heightRight := 0,
      zPoly := constGasFactor 1 }
  have hP : P.IsPhysical := by rw [GasPipe.isPhysical_iff]; dsimp [P]; norm_num
  exact ⟨P, rfl, rfl, rfl, hP, P.area_pos hP, P.friction_pos hP⟩

end Witnesses

end Papers.arxiv_2112_09622

end
