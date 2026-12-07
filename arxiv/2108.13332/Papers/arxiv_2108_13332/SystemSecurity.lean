module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarnab Mitra, Lev Tauz, Lara Dolecek,
   "Overcoming Data Availability Attacks in Blockchain Systems: Short Code-Length LDPC Code
   Design for Coded Merkle Tree", arXiv:2108.13332 (v3), https://arxiv.org/abs/2108.13332, DOI:
   https://doi.org/10.1109/TCOMM.2022.3194138. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Coding.TannerGraph
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2108_13332.CMT
public import Papers.arxiv_2108_13332.LPSampling
public import Papers.arxiv_2108_13332.SecurityBounds
public import Papers.arxiv_2108_13332.WeakAdversary

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Soundness and Agreement Security Bounds for Coded Merkle Trees

This module formalizes the blockchain system, network, and threat models of Section II-C
and Section II-D, together with the per-client soundness and agreement security bounds of
Section V (Lemma 4 and Lemma 5 and their Appendix proofs) of Mitra–Tauz–Dolecek
(`arXiv:2108.13332v3`) under standard Lean axioms:

1. **System model, soundness, and agreement**: models synchronous connected honest full-node
   gossip (`CMTNetwork`, `gossipClosure_contains_all`, `light_broadcast_reaches_all_honest`),
   full-node peeling decoding (`HonestFullNodeDecodesAll`), soundness (`SoundnessHolds`), and
   agreement (`AgreementHolds`).
2. **Weak-adversary soundness and agreement (Lemma 4)**: proves
   `lemma4_soundness_agreement_weak` and `lemma4_soundness_agreement_weak_real_fraction` for
   the overall greedy strategy against weak data-availability and no-attack strategies.
3. **Medium- and strong-adversary soundness and agreement (Lemma 5)**: proves
   `lemma5_soundness_agreement_med`, `lemma5_soundness_agreement_str`, and the analytical bound
   `lemma5_soundness_agreement_str_bound` for LP base-layer sampling across `M` light nodes.
4. **Concrete witness on `cmtFig2`**: constructs systematic full-rank `ZMod 2` LDPC matrices
   `cmtFig2SysMatrix` and connected network `cmtFig2Network`, proving
   `exists_cmtFig2_security_witness`.

## Main declarations

- `Papers.arxiv_2108_13332.CMTNetwork`, `Papers.arxiv_2108_13332.gossipClosure_contains_all`,
  `Papers.arxiv_2108_13332.SoundnessHolds`, `Papers.arxiv_2108_13332.AgreementHolds`,
  `Papers.arxiv_2108_13332.SoundnessOrAgreementFails`.
- `Papers.arxiv_2108_13332.lemma4_soundness_agreement_weak`,
  `Papers.arxiv_2108_13332.lemma4_soundness_agreement_weak_real_fraction`.
- `Papers.arxiv_2108_13332.lemma5_soundness_agreement_med`,
  `Papers.arxiv_2108_13332.lemma5_soundness_agreement_str`,
  `Papers.arxiv_2108_13332.lemma5_soundness_agreement_str_bound`.
- `Papers.arxiv_2108_13332.exists_cmtFig2_security_witness`.

## Source correspondence

- `ms.tex`:
  - Section II-C and Section II-D:
    `CMTNetwork`, `gossipClosure_contains_all`, `SoundnessHolds`, `AgreementHolds`,
    `SoundnessOrAgreementFails`.
  - Section V, Lemma 4 and Appendix proof:
    `weakAttackPairs`, `weakMaxLayerFailureBound`, `weakSoundnessAgreementFailureProb`,
    `lemma4_soundness_agreement_weak`, `lemma4_soundness_agreement_weak_real_fraction`.
  - Section V, Lemma 5 and Appendix proof:
    `MedAdvStrategy`, `StrAdvStrategy`, `medSoundnessAgreementFailureProb`,
    `strSoundnessAgreementFailureProb`, `lemma5_soundness_agreement_med`,
    `lemma5_soundness_agreement_str`, `lemma5_soundness_agreement_str_bound`.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2108_13332

open InformationTheory

/-! ### 1. Blockchain Network Model, Gossip, Soundness, and Agreement -/

section NetworkAndGossip

/-- Synchronous blockchain network with `M` light nodes, a nonempty set of honest full nodes
forming a connected communication subgraph, and each light node connected to at least one honest
full node (preventing eclipse attacks). -/
structure CMTNetwork (P : CMTLayout) (M : ℕ) where
  /-- Type of full nodes in the blockchain network. -/
  FullNode : Type*
  /-- Finiteness of full nodes. -/
  [fintypeFullNode : Fintype FullNode]
  /-- Decidable equality on full nodes. -/
  [decidableEqFullNode : DecidableEq FullNode]
  /-- Subset of honest full nodes. -/
  honest : Finset FullNode
  /-- At least one honest full node is present in the network. -/
  honest_nonempty : honest.Nonempty
  /-- Communication graph among honest full nodes. -/
  graph : SimpleGraph ↥honest
  /-- Decidable adjacency on the honest full-node graph. -/
  [decidableAdj : DecidableRel graph.Adj]
  /-- Connectivity of the honest full-node subgraph. -/
  graph_connected : graph.Connected
  /-- Honest full-node neighbor assigned to each light node (preventing eclipse attacks). -/
  lightNeighbor : Fin M → ↥honest

attribute [local instance] CMTNetwork.fintypeFullNode CMTNetwork.decidableEqFullNode
  CMTNetwork.decidableAdj

/-- One synchronous gossip/forwarding round across `G`: each node merges its verified symbols
with those of its neighbors. -/
def gossipRound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : Type*} [DecidableEq α]
    (state : V → Finset α) (u : V) : Finset α :=
  state u ∪ Finset.univ.biUnion fun v ↦ if G.Adj u v then state v else ∅

/-- `|V|`-round synchronous gossip closure on `G`. -/
def gossipClosure {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : Type*} [DecidableEq α]
    (init : V → Finset α) (u : V) : Finset α :=
  (gossipRound G)^[Fintype.card V] init u

private lemma subset_gossipRound_iterate {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} [DecidableEq α]
    (init : V → Finset α) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (u : V) :
    (gossipRound G)^[k₁] init u ⊆ (gossipRound G)^[k₂] init u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact (ih (Nat.le_add_right k₁ d)).trans Finset.subset_union_left

private lemma walk_gossipRound_subset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} [DecidableEq α]
    (init : V → Finset α) {u v : V} (p : G.Walk u v) :
    init v ⊆ (gossipRound G)^[p.length] init u := by
  induction p with
  | nil => simp
  | @cons u w v hadj q ih =>
    rw [SimpleGraph.Walk.length_cons, Function.iterate_succ_apply']
    intro x hx
    apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, ?_⟩
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hadj)]
    exact ih hx

/-- On a connected graph `G`, `gossipClosure G init` delivers every node's initial verified
symbols to every node `u`. -/
theorem gossipClosure_contains_all {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    {α : Type*} [DecidableEq α] (init : V → Finset α) (u : V) :
    Finset.univ.biUnion init ⊆ gossipClosure G init u := by
  classical
  intro x hx
  obtain ⟨v, -, hxv⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨p, hp⟩ := hconn.exists_isPath u v
  have hlen : p.length ≤ Fintype.card V := by
    have h1 := p.length_support
    have h2 : p.support.length ≤ Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hp.support_nodup]; exact Finset.card_le_univ _
    omega
  exact subset_gossipRound_iterate G init hlen u (walk_gossipRound_subset G init p hxv)

/-- Light-node broadcast reachability: if each light node `m` sends `lightSym m` to its connected
honest full node `net.lightNeighbor m`, then `gossipClosure` delivers `⋃ m, lightSym m` to every
honest full node `u`. -/
theorem light_broadcast_reaches_all_honest {P : CMTLayout} {M : ℕ} (net : CMTNetwork P M)
    (j : Fin P.layers) (lightSym : Fin M → Finset (Fin (P.layerLen j))) (u : ↥net.honest) :
    Finset.univ.biUnion lightSym ⊆
      gossipClosure net.graph
        (fun v : ↥net.honest ↦ Finset.univ.biUnion fun m : Fin M ↦
          if net.lightNeighbor m = v then lightSym m else ∅) u := by
  intro x hx
  obtain ⟨m, -, hxm⟩ := Finset.mem_biUnion.mp hx
  exact gossipClosure_contains_all net.graph net.graph_connected _ u
    (Finset.mem_biUnion.mpr ⟨net.lightNeighbor m, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, by simp [hxm]⟩⟩)

/-- An honest full node decodes all layers of the CMT when `peelFix` leaves zero
unrecovered symbols at every layer `j`. -/
def HonestFullNodeDecodesAll (P : CMTLayout) {ρ : Fin P.layers → Type*} {F : Type*}
    [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (avail : ∀ j : Fin P.layers, Finset (Fin (P.layerLen j))) : Prop :=
  ∀ j : Fin P.layers, peelFix (H j) (Finset.univ \ avail j) = ∅

/-- Definitional expansion of `HonestFullNodeDecodesAll`. -/
theorem honestFullNodeDecodesAll_def (P : CMTLayout) {ρ : Fin P.layers → Type*} {F : Type*}
    [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (avail : ∀ j : Fin P.layers, Finset (Fin (P.layerLen j))) :
    HonestFullNodeDecodesAll P H avail =
      ∀ j : Fin P.layers, peelFix (H j) (Finset.univ \ avail j) = ∅ := rfl

/-- Soundness for light node `m`: if light node `m` accepts the block as available, then at least
one honest full node in the network can decode all layers of the CMT. -/
def SoundnessHolds (P : CMTLayout) {M : ℕ} (net : CMTNetwork P M)
    {ρ : Fin P.layers → Type*} {F : Type*} [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (lightAccepts : Fin M → Prop)
    (honestAvail : ↥net.honest → ∀ j : Fin P.layers, Finset (Fin (P.layerLen j)))
    (m : Fin M) : Prop :=
  lightAccepts m → ∃ u : ↥net.honest, HonestFullNodeDecodesAll P H (honestAvail u)

/-- Agreement for light node `m`: if light node `m` determines that the block is available, then
every light node `m'` in the network determines that the block is available. -/
def AgreementHolds {M : ℕ} (lightAccepts : Fin M → Prop) (m : Fin M) : Prop :=
  lightAccepts m → ∀ m' : Fin M, lightAccepts m'

/-- Soundness or agreement failure for light client `m`. -/
def SoundnessOrAgreementFails (P : CMTLayout) {M : ℕ} (net : CMTNetwork P M)
    {ρ : Fin P.layers → Type*} {F : Type*} [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (lightAccepts : Fin M → Prop)
    (honestAvail : ↥net.honest → ∀ j : Fin P.layers, Finset (Fin (P.layerLen j)))
    (m : Fin M) : Prop :=
  ¬ SoundnessHolds P net H lightAccepts honestAvail m ∨
    ¬ AgreementHolds lightAccepts m

/-- Layer-`j` symbols available at honest full node `u` after light nodes broadcast their
collected symbols across `net.graph`. -/
def gossipAvail (P : CMTLayout) {M : ℕ} (net : CMTNetwork P M)
    (reqBase : Fin M → Finset (Fin P.nBase)) (u : ↥net.honest) (j : Fin P.layers) :
    Finset (Fin (P.layerLen j)) :=
  gossipClosure net.graph
    (fun v : ↥net.honest ↦ Finset.univ.biUnion fun m : Fin M ↦
      if net.lightNeighbor m = v then layerCollected P j (reqBase m) else ∅) u

/-- Layer-`j'` symbols available at honest full node `u` when the adversary withholds `ψ` at
layer `j`. -/
def daHonestAvail (P : CMTLayout) {M : ℕ} (net : CMTNetwork P M)
    (reqBase : Fin M → Finset (Fin P.nBase)) (j : Fin P.layers)
    (ψ : Finset (Fin (P.layerLen j))) (u : ↥net.honest) (j' : Fin P.layers) :
    Finset (Fin (P.layerLen j')) :=
  gossipAvail P net reqBase u j' \ (if h : j' = j then h ▸ ψ else ∅)

end NetworkAndGossip

/-! ### 2. Multi-Client Sample Aggregation and Flattening Helpers -/

section SampleAggregation

private lemma noAttack_card_rand_le_of_fails (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (hex : ∀ j : Fin P.layers, ∃ S : Finset (Fin (P.layerLen j)), IsStoppingSet (H j) S)
    {M : ℕ} (net : CMTNetwork P M) (B_det : Finset (Fin P.nBase))
    {sRand : ℕ} (w : Fin M → Fin sRand → Fin P.nBase) (m₀ : Fin M)
    (hw : SoundnessOrAgreementFails P net H (fun _ ↦ True)
      (gossipAvail P net (fun m ↦ B_det ∪ Finset.univ.image (w m))) m₀) :
    (Finset.univ.biUnion fun m : Fin M ↦ Finset.univ.image (w m)).card ≤ recBaseCount P H := by
  rcases hw with hnot_sound | hnot_agree
  · by_contra! hgt; apply hnot_sound; intro _
    obtain ⟨u₀, hu₀⟩ := net.honest_nonempty
    refine ⟨⟨u₀, hu₀⟩, fun j ↦ ?_⟩
    let B_tot := Finset.univ.biUnion (fun m : Fin M ↦ B_det ∪ Finset.univ.image (w m))
    have hB_ge : recBaseCount P H ≤ B_tot.card := (Nat.le_of_lt hgt).trans
      (Finset.card_le_card (Finset.biUnion_mono fun _ _ ↦ Finset.subset_union_right))
    have hpeel := peelFix_eq_empty_of_recBaseCount_le_layerCollected P H hex B_tot hB_ge j
    have hreach := light_broadcast_reaches_all_honest net j
      (fun m ↦ layerCollected P j (B_det ∪ Finset.univ.image (w m))) ⟨u₀, hu₀⟩
    rw [← layerCollected_biUnion] at hreach
    exact Finset.subset_empty.mp ((peelFix_mono (H j)
      (Finset.sdiff_subset_sdiff le_rfl hreach)).trans_eq hpeel)
  · exact False.elim (hnot_agree fun _ _ ↦ trivial)

private lemma daAttack_disjoint_of_fails (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    {M : ℕ} (net : CMTNetwork P M) (B_det : Finset (Fin P.nBase))
    (j : Fin P.layers) (ψ : Finset (Fin (P.layerLen j))) {sRand : ℕ}
    (w : Fin M → Fin sRand → Fin P.nBase) (m₀ : Fin M)
    (hw : let reqBase := fun m ↦ B_det ∪ Finset.univ.image (w m)
      SoundnessOrAgreementFails P net H
        (fun m ↦ Disjoint (layerCollected P j (reqBase m)) ψ)
        (daHonestAvail P net reqBase j ψ) m₀) :
    Disjoint (layerCollected P j B_det) ψ ∧
      ∀ t : Fin sRand, Disjoint (layerCheckedAt P j (w m₀ t)) ψ := by
  have hacc : Disjoint (layerCollected P j (B_det ∪ Finset.univ.image (w m₀))) ψ := by
    rcases hw with hnot_sound | hnot_agree
    · by_contra h; exact hnot_sound fun ha ↦ False.elim (h ha)
    · by_contra h; exact hnot_agree fun ha ↦ False.elim (h ha)
  have heq : layerCollected P j (B_det ∪ Finset.univ.image (w m₀)) =
      layerCollected P j B_det ∪
        Finset.univ.biUnion fun t : Fin sRand ↦ layerCheckedAt P j (w m₀ t) := by
    ext v; simp only [layerCollected_def, Finset.mem_biUnion, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, hv⟩ ↦ hi.elim (fun h ↦ Or.inl ⟨i, h, hv⟩)
        (fun ⟨t, ht⟩ ↦ Or.inr ⟨t, ht ▸ hv⟩),
      fun h ↦ h.elim (fun ⟨i, hi, hv⟩ ↦ ⟨i, Or.inl hi, hv⟩)
        (fun ⟨t, hv⟩ ↦ ⟨w m₀ t, Or.inr ⟨t, rfl⟩, hv⟩)⟩
  rw [heq, Finset.disjoint_union_left] at hacc
  exact ⟨hacc.1, fun t ↦ Finset.disjoint_left.mpr fun v hv hψv ↦
    Finset.disjoint_left.mp hacc.2 (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hv⟩) hψv⟩

private def flattenSamples {α : Type*} {M s : ℕ} (w : Fin M → Fin s → α) :
    Fin (M * s) → α :=
  fun idx ↦ w (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

private def flattenEquiv (α : Type*) (M s : ℕ) :
    (Fin M → Fin s → α) ≃ (Fin (M * s) → α) where
  toFun := flattenSamples
  invFun u m t := u (finProdFinEquiv (m, t))
  left_inv w := by ext m t; simp [flattenSamples]
  right_inv u := by ext idx; exact congrArg u (finProdFinEquiv.apply_symm_apply idx)

private lemma biUnion_image_eq_image_flatten {α : Type*} [DecidableEq α] {M s : ℕ}
    (w : Fin M → Fin s → α) :
    (Finset.univ.biUnion fun m : Fin M ↦ Finset.univ.image (w m)) =
      Finset.univ.image (flattenSamples w) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, flattenSamples]
  exact ⟨fun ⟨m, t, h⟩ ↦ ⟨finProdFinEquiv (m, t), by simpa using h⟩,
    fun ⟨idx, h⟩ ↦ ⟨_, _, h⟩⟩

private lemma map_pi_coord {α : Type*} [Finite α] {M : ℕ} (q : PMF α) (m₀ : Fin M) :
    (PMF.pi (fun _ : Fin M ↦ q)).map (fun w ↦ w m₀) = q := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  ext y; rw [PMF.map_apply, tsum_fintype]
  let S : Finset (Fin M) := Finset.univ.erase m₀
  let splitEquiv : α × (S → α) ≃ (Fin M → α) :=
    { toFun := fun p m ↦ if h : m = m₀ then p.1
        else p.2 ⟨m, Finset.mem_erase.mpr ⟨h, Finset.mem_univ m⟩⟩
      invFun := fun w ↦ (w m₀, fun s ↦ w s.1)
      left_inv := fun ⟨z, g⟩ ↦ by
        ext
        · simp
        · rename_i s; have hs : s.1 ≠ m₀ := (Finset.mem_erase.mp s.2).1; simp [hs]
      right_inv := fun w ↦ by ext m; by_cases hm : m = m₀ <;> simp [hm] }
  rw [← splitEquiv.sum_comp, Fintype.sum_prod_type]
  have houter : ∀ z : α,
      (∑ g : S → α, if y = (splitEquiv (z, g)) m₀ then
        PMF.pi (fun _ : Fin M ↦ q) (splitEquiv (z, g)) else 0) =
      if y = z then ∑ g : S → α, PMF.pi (fun _ : Fin M ↦ q) (splitEquiv (z, g)) else 0 := fun z ↦ by
    by_cases hyz : y = z <;> simp [hyz, splitEquiv]
  simp_rw [houter]
  rw [Finset.sum_ite_eq Finset.univ y (fun z ↦ ∑ g : S → α,
    PMF.pi (fun _ : Fin M ↦ q) (splitEquiv (z, g)))]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hprod : ∀ g : S → α,
      PMF.pi (fun _ : Fin M ↦ q) (splitEquiv (y, g)) = q y * PMF.pi (fun _ : S ↦ q) g := fun g ↦ by
    rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀)]
    have hm₀ : splitEquiv (y, g) m₀ = y := by simp [splitEquiv]
    rw [hm₀]; congr 1; rw [← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hs : s.1 ≠ m₀ := (Finset.mem_erase.mp s.2).1
    simp [splitEquiv, hs]
  simp_rw [hprod, ← Finset.mul_sum]
  rw [(tsum_fintype _).symm.trans (PMF.pi (fun _ : S ↦ q)).tsum_coe, mul_one]

private lemma toOuterMeasure_pi_coord_preimage {α : Type*} [Finite α] {M : ℕ}
    (q : PMF α) (m₀ : Fin M) (E : Set α) :
    (PMF.pi (fun _ : Fin M ↦ q)).toOuterMeasure {w : Fin M → α | w m₀ ∈ E} =
      q.toOuterMeasure E := by
  have heq : {w : Fin M → α | w m₀ ∈ E} = (fun w : Fin M → α ↦ w m₀) ⁻¹' E := rfl
  rw [heq, ← PMF.toOuterMeasure_map_apply, map_pi_coord q m₀]

private lemma map_pi_iidPMF_flatten {α : Type*} [Finite α] (q : PMF α) (M s : ℕ) :
    (PMF.pi (fun _ : Fin M ↦ iidPMF q s)).map (flattenSamples (α := α) (M := M) (s := s)) =
      iidPMF q (M * s) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  ext u
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single ((flattenEquiv α M s).symm u)]
  · have heq : flattenSamples ((flattenEquiv α M s).symm u) = u :=
      (flattenEquiv α M s).apply_symm_apply u
    simp only [heq, ↓reduceIte, PMF.pi_apply, iidPMF_apply]
    exact (Fintype.prod_prod_type _).symm.trans (finProdFinEquiv.prod_comp (fun idx ↦ q (u idx)))
  · intro b _ hb
    have hne : u ≠ flattenSamples b :=
      fun h ↦ hb (by subst h; exact ((flattenEquiv α M s).left_inv b).symm)
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma prob_pi_biUnion_image_eq {n M s k : ℕ} (q : PMF (Fin n)) :
    ((PMF.pi fun _ : Fin M ↦ iidPMF q s).toOuterMeasure
      {w : Fin M → Fin s → Fin n |
        (Finset.univ.biUnion fun m : Fin M ↦ Finset.univ.image (w m)).card ≤ k}).toReal =
      ((iidPMF q (M * s)).toOuterMeasure
        {u : Fin (M * s) → Fin n | (Finset.univ.image u).card ≤ k}).toReal := by
  have hflat : {w : Fin M → Fin s → Fin n |
      (Finset.univ.biUnion fun m : Fin M ↦ Finset.univ.image (w m)).card ≤ k} =
      (flattenSamples (α := Fin n) (M := M) (s := s)) ⁻¹'
        {u : Fin (M * s) → Fin n | (Finset.univ.image u).card ≤ k} := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_preimage, biUnion_image_eq_image_flatten]
  rw [hflat, ← PMF.toOuterMeasure_map_apply, map_pi_iidPMF_flatten]

end SampleAggregation

/-! ### 3. Weak, Medium, and Strong Adversary Security Bounds (Lemmas 4 & 5) -/

section WeakMediumStrongSecurity

/-- Weak-adversary strategy on a CMT: either no DA attack is mounted, or a DA attack is mounted
at some layer `j` by hiding a uniformly chosen weight-`ω` stopping set (`ω < μ j`). -/
inductive WeakAdvStrategy (P : CMTLayout) {ρ : Fin P.layers → Type*} {F : Type*}
    [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (μ : Fin P.layers → ℕ) where
  | noAttack : WeakAdvStrategy P H μ
  | daAttack (j : Fin P.layers) (ω : ℕ) (hω : ω < μ j)
      (hSS : (stoppingSetsOfWeight (H j) ω).Nonempty) : WeakAdvStrategy P H μ

/-- Finite set of active `(j, ω)` attack pairs with `ω < μ j` and nonempty weight-`ω` stopping
sets at layer `j`. -/
noncomputable def weakAttackPairs (P : CMTLayout) {ρ : Fin P.layers → Type*} {F : Type*}
    [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (μ : Fin P.layers → ℕ) : Finset (Fin P.layers × ℕ) := by
  classical
  exact ((Finset.univ : Finset (Fin P.layers)) ×ˢ Finset.range (P.nBase + 1)).filter
    fun p ↦ p.2 < μ p.1 ∧ (stoppingSetsOfWeight (H p.1) p.2).Nonempty

/-- Membership characterization for `weakAttackPairs`. -/
@[simp, grind =] theorem mem_weakAttackPairs_iff (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (μ : Fin P.layers → ℕ) (p : Fin P.layers × ℕ) :
    p ∈ weakAttackPairs P H μ ↔ p.2 < μ p.1 ∧ (stoppingSetsOfWeight (H p.1) p.2).Nonempty := by
  classical
  rw [weakAttackPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨Finset.mem_univ p.1, ?_⟩, h⟩⟩
  have hω_le : p.2 ≤ P.layerLen p.1 := by
    simpa using (nonempty_props_of_stoppingSetsOfWeight h.2).2.1
  have hlen_le : P.layerLen p.1 ≤ P.nBase := by
    rw [P.nBase_eq_baseFactor_mul_layerLen p.1]
    exact Nat.le_mul_of_pos_left _ (P.baseFactor_pos p.1)
  omega

/-- Maximum weak-adversary single-light-node failure bound across all layers `j` and stopping-set
weights `ω < μ j` (`0` when no such stopping sets exist). -/
noncomputable def weakMaxLayerFailureBound (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (μ : Fin P.layers → ℕ) (S_g : ∀ j : Fin P.layers, Finset (Fin (P.layerLen j)))
    (sRand : ℕ) : ℝ :=
  if h : (weakAttackPairs P H μ).Nonempty then
    (weakAttackPairs P H μ).sup' h fun p ↦
      (1 - touchedFraction (H p.1) p.2 (S_g p.1)) *
        (1 - (p.2 : ℝ) / (P.layerLen p.1 : ℝ)) ^ sRand
  else 0

/-- Definitional expansion of `weakMaxLayerFailureBound`. -/
theorem weakMaxLayerFailureBound_def (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (μ : Fin P.layers → ℕ) (S_g : ∀ j : Fin P.layers, Finset (Fin (P.layerLen j)))
    (sRand : ℕ) :
    weakMaxLayerFailureBound P H μ S_g sRand =
      if h : (weakAttackPairs P H μ).Nonempty then
        (weakAttackPairs P H μ).sup' h fun p ↦
          (1 - touchedFraction (H p.1) p.2 (S_g p.1)) *
            (1 - (p.2 : ℝ) / (P.layerLen p.1 : ℝ)) ^ sRand
      else 0 := rfl

/-- Nonnegativity of `weakMaxLayerFailureBound`. -/
theorem weakMaxLayerFailureBound_nonneg (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (μ : Fin P.layers → ℕ) (S_g : ∀ j : Fin P.layers, Finset (Fin (P.layerLen j)))
    (sRand : ℕ) : 0 ≤ weakMaxLayerFailureBound P H μ S_g sRand := by
  rw [weakMaxLayerFailureBound_def]
  split_ifs with hne
  · obtain ⟨p, hp⟩ := hne
    have hω_le : p.2 ≤ P.layerLen p.1 := by
      simpa using (nonempty_props_of_stoppingSetsOfWeight
        ((mem_weakAttackPairs_iff P H μ p).mp hp).2).2.1
    have hn_pos : (0 : ℝ) < (P.layerLen p.1 : ℝ) := by exact_mod_cast P.layerLen_pos p.1
    have hbase : 0 ≤ 1 - (p.2 : ℝ) / (P.layerLen p.1 : ℝ) := by
      rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast hω_le
    exact (mul_nonneg (sub_nonneg.mpr (touchedFraction_le_one _ _ _))
      (pow_nonneg hbase sRand)).trans (Finset.le_sup' (fun p' ↦
        (1 - touchedFraction (H p'.1) p'.2 (S_g p'.1)) *
          (1 - (p'.2 : ℝ) / (P.layerLen p'.1 : ℝ)) ^ sRand) hp)
  · exact le_rfl

/-- Per-client soundness-or-agreement failure probability under `WeakAdvStrategy` when `M` light
nodes execute the overall greedy strategy (`sDet` deterministic prefix symbols and `s - sDet` i.i.d.
uniform base-layer samples) on `net : CMTNetwork P M`. -/
noncomputable def weakSoundnessAgreementFailureProb (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (μ : Fin P.layers → ℕ) {M : ℕ} (net : CMTNetwork P M)
    (sDet s : ℕ) (m₀ : Fin M) : WeakAdvStrategy P H μ → ℝ
  | .noAttack =>
    let q := uniformFinsetPMF (Finset.univ : Finset (Fin P.nBase))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.nBase_pos⟩⟩)
    let B_det : Finset (Fin P.nBase) := Finset.univ.filter (fun i : Fin P.nBase ↦ i.1 < sDet)
    ((PMF.pi fun _ : Fin M ↦ iidPMF q (s - sDet)).toOuterMeasure
      {w | SoundnessOrAgreementFails P net H (fun _ ↦ True)
        (gossipAvail P net (fun m ↦ B_det ∪ Finset.univ.image (w m))) m₀}).toReal
  | .daAttack j ω _ hSS =>
    let q := uniformFinsetPMF (Finset.univ : Finset (Fin P.nBase))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.nBase_pos⟩⟩)
    let B_det : Finset (Fin P.nBase) := Finset.univ.filter (fun i : Fin P.nBase ↦ i.1 < sDet)
    ((prodPMF (uniformFinsetPMF (stoppingSetsOfWeight (H j) ω) hSS)
        (PMF.pi fun _ : Fin M ↦ iidPMF q (s - sDet))).toOuterMeasure
      {p | let reqBase := fun m ↦ B_det ∪ Finset.univ.image (p.2 m)
        SoundnessOrAgreementFails P net H
          (fun m ↦ Disjoint (layerCollected P j (reqBase m)) p.1)
          (daHonestAvail P net reqBase j p.1) m₀}).toReal

/-- Soundness and agreement security bound against a weak adversary (overall greedy sampling
strategy with `sDet` deterministic prefix symbols and `s - sDet` random base-layer symbols across
`M` light nodes). -/
theorem lemma4_soundness_agreement_weak (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Field F] [DecidableEq F] [∀ j, Fintype (ρ j)]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (hρ : ∀ j : Fin P.layers, Fintype.card (ρ j) < P.layerLen j)
    (μ : Fin P.layers → ℕ) {M : ℕ} (net : CMTNetwork P M)
    (sDet s : ℕ) (m₀ : Fin M) (adv : WeakAdvStrategy P H μ) :
    weakSoundnessAgreementFailureProb P H μ net sDet s m₀ adv ≤
      max (weakMaxLayerFailureBound P H μ (greedyLayerSamples P sDet) (s - sDet))
        ((2 : ℝ) ^ ((P.nBase : ℝ) * Real.qaryEntropyBase 2 (etaRec P H) -
          ((M * (s - sDet) : ℕ) : ℝ) * Real.logb 2 (1 / etaRec P H))) := by
  have hex : ∀ j : Fin P.layers, ∃ S : Finset (Fin (P.layerLen j)), IsStoppingSet (H j) S :=
    fun j ↦ exists_isStoppingSet_of_card_lt (H j) (by simpa [Fintype.card_fin] using hρ j)
  let q := uniformFinsetPMF (Finset.univ : Finset (Fin P.nBase))
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, P.nBase_pos⟩⟩)
  let B_det : Finset (Fin P.nBase) := Finset.univ.filter (fun i : Fin P.nBase ↦ i.1 < sDet)
  cases adv with
  | noAttack =>
    refine le_trans ?_ (le_max_right _ _)
    have hrec_bounds := one_le_recBaseCount_and_le_nBase P H hρ
    have hη_bounds := etaRec_pos_and_le_one P H hρ
    calc
      weakSoundnessAgreementFailureProb P H μ net sDet s m₀ .noAttack
          ≤ ((PMF.pi fun _ : Fin M ↦ iidPMF q (s - sDet)).toOuterMeasure
              {w | (Finset.univ.biUnion fun m : Fin M ↦ Finset.univ.image (w m)).card ≤
                recBaseCount P H}).toReal :=
            toReal_toOuterMeasure_mono _ fun w hw ↦
              noAttack_card_rand_le_of_fails P H hex net B_det w m₀ hw
      _ = ((PMF.pi fun _ : Fin (M * (s - sDet)) ↦ q).toOuterMeasure
            {u : Fin (M * (s - sDet)) → Fin P.nBase |
              (Finset.univ.image u).card ≤ recBaseCount P H}).toReal := by
            rw [prob_pi_biUnion_image_eq, iidPMF_eq_pi]
      _ ≤ (P.nBase.choose (recBaseCount P H) : ℝ) *
            ((recBaseCount P H : ℝ) / (P.nBase : ℝ)) ^ (M * (s - sDet)) :=
            prob_card_image_le_uniform P.nBase_pos hrec_bounds.2
      _ ≤ (2 : ℝ) ^ ((P.nBase : ℝ) * Real.qaryEntropyBase 2 (etaRec P H) -
            ((M * (s - sDet) : ℕ) : ℝ) * Real.logb 2 (1 / etaRec P H)) := by
            rw [← etaRec_def]
            exact choose_mul_rpow_le_two_rpow P.nBase_pos hrec_bounds.2
              hη_bounds.1.le (fun h0 ↦ False.elim (hη_bounds.1.ne' h0))
  | daAttack j ω hω hSS =>
    refine le_trans ?_ (le_max_left _ _)
    let E_fail : Set (Finset (Fin (P.layerLen j)) × (Fin M → Fin (s - sDet) → Fin P.nBase)) :=
      {p | let reqBase := fun m ↦ B_det ∪ Finset.univ.image (p.2 m)
           SoundnessOrAgreementFails P net H
             (fun m ↦ Disjoint (layerCollected P j (reqBase m)) p.1)
             (daHonestAvail P net reqBase j p.1) m₀}
    let E_single : Set (Finset (Fin (P.layerLen j)) × (Fin M → Fin (s - sDet) → Fin P.nBase)) :=
      {p | Disjoint (greedyLayerSamples P sDet j) p.1 ∧
        ∀ t : Fin (s - sDet), Disjoint (layerCheckedAt P j (p.2 m₀ t)) p.1}
    have hsub : E_fail ⊆ E_single := fun ⟨ψ, w⟩ hw ↦
      daAttack_disjoint_of_fails P H net B_det j ψ w m₀ hw
    have hmarg : (prodPMF (uniformFinsetPMF (stoppingSetsOfWeight (H j) ω) hSS)
        (PMF.pi fun _ : Fin M ↦ iidPMF q (s - sDet))).toOuterMeasure E_single =
        (weakLayerJointPMF P j (H j) (s - sDet) ω hSS).toOuterMeasure
          {q' | Disjoint (greedyLayerSamples P sDet j) q'.1 ∧
            ∀ t : Fin (s - sDet), Disjoint (layerCheckedAt P j (q'.2 t)) q'.1} := by
      rw [weakLayerJointPMF_def, toOuterMeasure_prodPMF_apply, toOuterMeasure_prodPMF_apply]
      refine tsum_congr fun ψ ↦ congrArg _ ?_
      by_cases hdisj : Disjoint (greedyLayerSamples P sDet j) ψ
      · have hset1 : {w : Fin M → Fin (s - sDet) → Fin P.nBase | (ψ, w) ∈ E_single} =
            {w : Fin M → Fin (s - sDet) → Fin P.nBase |
              w m₀ ∈ {u : Fin (s - sDet) → Fin P.nBase |
                ∀ t : Fin (s - sDet), Disjoint (layerCheckedAt P j (u t)) ψ}} := by
          ext w; simp [E_single, hdisj]
        have hset2 : {u : Fin (s - sDet) → Fin P.nBase |
            (ψ, u) ∈ {q' | Disjoint (greedyLayerSamples P sDet j) q'.1 ∧
              ∀ t : Fin (s - sDet), Disjoint (layerCheckedAt P j (q'.2 t)) q'.1}} =
            {u : Fin (s - sDet) → Fin P.nBase |
              ∀ t : Fin (s - sDet), Disjoint (layerCheckedAt P j (u t)) ψ} := by
          ext u; simp [hdisj]
        rw [hset1, hset2, toOuterMeasure_pi_coord_preimage]
      · have hset1 : {w : Fin M → Fin (s - sDet) → Fin P.nBase | (ψ, w) ∈ E_single} = ∅ := by
          ext w; simp [E_single, hdisj]
        have hset2 : {u : Fin (s - sDet) → Fin P.nBase |
            (ψ, u) ∈ {q' | Disjoint (greedyLayerSamples P sDet j) q'.1 ∧
              ∀ t : Fin (s - sDet), Disjoint (layerCheckedAt P j (q'.2 t)) q'.1}} = ∅ := by
          ext u; simp [hdisj]
        rw [hset1, hset2]; simp
    have hpair_mem : (j, ω) ∈ weakAttackPairs P H μ :=
      (mem_weakAttackPairs_iff P H μ (j, ω)).mpr ⟨hω, hSS⟩
    have hne_pairs : (weakAttackPairs P H μ).Nonempty := ⟨(j, ω), hpair_mem⟩
    calc
      weakSoundnessAgreementFailureProb P H μ net sDet s m₀ (.daAttack j ω hω hSS)
          ≤ ((prodPMF (uniformFinsetPMF (stoppingSetsOfWeight (H j) ω) hSS)
              (PMF.pi fun _ : Fin M ↦ iidPMF q (s - sDet))).toOuterMeasure E_single).toReal :=
            toReal_toOuterMeasure_mono _ hsub
      _ = weakLayerFailureProb P j (H j) (greedyLayerSamples P sDet j) (s - sDet) ω hSS := by
            rw [hmarg, weakLayerFailureProb_def]
      _ ≤ (1 - touchedFraction (H j) ω (greedyLayerSamples P sDet j)) *
            (1 - (ω : ℝ) / (P.layerLen j : ℝ)) ^ (s - sDet) :=
            weakLayerFailureProb_le P j (H j) (greedyLayerSamples P sDet j) (s - sDet) ω hSS
      _ ≤ weakMaxLayerFailureBound P H μ (greedyLayerSamples P sDet) (s - sDet) := by
            rw [weakMaxLayerFailureBound_def]; split_ifs
            exact Finset.le_sup' (fun p ↦
              (1 - touchedFraction (H p.1) p.2 (greedyLayerSamples P sDet p.1)) *
                (1 - (p.2 : ℝ) / (P.layerLen p.1 : ℝ)) ^ (s - sDet)) hpair_mem

/-- Real-fraction parameterization of `lemma4_soundness_agreement_weak` when `(sDet : ℝ) = lam * s`
for `lam ≤ 1`. -/
theorem lemma4_soundness_agreement_weak_real_fraction (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Field F] [DecidableEq F] [∀ j, Fintype (ρ j)]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (hρ : ∀ j : Fin P.layers, Fintype.card (ρ j) < P.layerLen j)
    (μ : Fin P.layers → ℕ) {M : ℕ} (net : CMTNetwork P M)
    (sDet s : ℕ) (lam : ℝ) (hlam1 : lam ≤ 1)
    (hsDet : (sDet : ℝ) = lam * (s : ℝ)) (m₀ : Fin M) (adv : WeakAdvStrategy P H μ) :
    weakSoundnessAgreementFailureProb P H μ net sDet s m₀ adv ≤
      max (weakMaxLayerFailureBound P H μ (greedyLayerSamples P sDet) (s - sDet))
        ((2 : ℝ) ^ ((P.nBase : ℝ) * Real.qaryEntropyBase 2 (etaRec P H) -
          (M : ℝ) * (s : ℝ) * (1 - lam) * Real.logb 2 (1 / etaRec P H))) := by
  have hsDet_le : sDet ≤ s :=
    Nat.cast_le.mp (hsDet.trans_le (mul_le_of_le_one_left (Nat.cast_nonneg s) hlam1))
  have hexp : ((M * (s - sDet) : ℕ) : ℝ) = (M : ℝ) * (s : ℝ) * (1 - lam) := by
    rw [Nat.cast_mul, Nat.cast_sub hsDet_le, hsDet]; ring
  simpa [hexp] using lemma4_soundness_agreement_weak P H hρ μ net sDet s m₀ adv

/-- Medium-adversary strategy on a CMT: either no DA attack is mounted, or a DA attack is mounted
at some layer `j` by hiding a chosen stopping set `ψ ∈ smallStoppingSets (H j) (μ j)`. -/
inductive MedAdvStrategy (P : CMTLayout) {ρ : Fin P.layers → Type*} {F : Type*}
    [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (μ : Fin P.layers → ℕ) where
  | noAttack : MedAdvStrategy P H μ
  | daAttack (j : Fin P.layers) (ψ : Finset (Fin (P.layerLen j)))
      (hψ : ψ ∈ smallStoppingSets (H j) (μ j)) : MedAdvStrategy P H μ

/-- Strong-adversary strategy on a CMT: either no DA attack is mounted, or a DA attack is mounted
at some layer `j` by hiding any stopping set `ψ ∈ allStoppingSets (H j)`. -/
inductive StrAdvStrategy (P : CMTLayout) {ρ : Fin P.layers → Type*} {F : Type*}
    [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F) where
  | noAttack : StrAdvStrategy P H
  | daAttack (j : Fin P.layers) (ψ : Finset (Fin (P.layerLen j)))
      (hψ : ψ ∈ allStoppingSets (H j)) : StrAdvStrategy P H

/-- No-attack soundness-or-agreement failure probability under LP base-layer sampling `x`. -/
noncomputable def lpNoAttackFailProb (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    {M : ℕ} (net : CMTNetwork P M) (x : Fin P.nBase → ℝ) (hx : IsBaseSamplingDist x)
    (s : ℕ) (m₀ : Fin M) : ℝ :=
  ((PMF.pi fun _ : Fin M ↦ iidSamplePMF x hx s).toOuterMeasure
    {w | SoundnessOrAgreementFails P net H (fun _ ↦ True)
      (gossipAvail P net (fun m ↦ Finset.univ.image (w m))) m₀}).toReal

/-- Layer-`j` stopping-set `ψ` failure probability under LP base-layer sampling `x`. -/
noncomputable def lpDaAttackFailProb (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    {M : ℕ} (net : CMTNetwork P M) (x : Fin P.nBase → ℝ) (hx : IsBaseSamplingDist x)
    (s : ℕ) (m₀ : Fin M) (j : Fin P.layers) (ψ : Finset (Fin (P.layerLen j))) : ℝ :=
  ((PMF.pi fun _ : Fin M ↦ iidSamplePMF x hx s).toOuterMeasure
    {w | let reqBase := fun m ↦ Finset.univ.image (w m)
      SoundnessOrAgreementFails P net H
        (fun m ↦ Disjoint (layerCollected P j (reqBase m)) ψ)
        (daHonestAvail P net reqBase j ψ) m₀}).toReal

/-- Per-client soundness-or-agreement failure probability under `MedAdvStrategy` when `M` light
nodes draw `s` i.i.d. base-layer samples from `baseSamplePMF x hx` on `net : CMTNetwork P M`. -/
noncomputable def medSoundnessAgreementFailureProb (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (μ : Fin P.layers → ℕ) {M : ℕ} (net : CMTNetwork P M)
    (x : Fin P.nBase → ℝ) (hx : IsBaseSamplingDist x)
    (s : ℕ) (m₀ : Fin M) : MedAdvStrategy P H μ → ℝ
  | .noAttack => lpNoAttackFailProb P H net x hx s m₀
  | .daAttack j ψ _ => lpDaAttackFailProb P H net x hx s m₀ j ψ

/-- Per-client soundness-or-agreement failure probability under `StrAdvStrategy` when `M` light
nodes draw `s` i.i.d. base-layer samples from `baseSamplePMF x hx` on `net : CMTNetwork P M`. -/
noncomputable def strSoundnessAgreementFailureProb (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    {M : ℕ} (net : CMTNetwork P M)
    (x : Fin P.nBase → ℝ) (hx : IsBaseSamplingDist x)
    (s : ℕ) (m₀ : Fin M) : StrAdvStrategy P H → ℝ
  | .noAttack => lpNoAttackFailProb P H net x hx s m₀
  | .daAttack j ψ _ => lpDaAttackFailProb P H net x hx s m₀ j ψ

private lemma lp_noAttack_failure_le (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Field F] [DecidableEq F] [∀ j, Fintype (ρ j)]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (hρ : ∀ j : Fin P.layers, Fintype.card (ρ j) < P.layerLen j)
    {M : ℕ} (net : CMTNetwork P M) (x : Fin P.nBase → ℝ) (hx : IsBaseSamplingDist x)
    (s : ℕ) (m₀ : Fin M) :
    lpNoAttackFailProb P H net x hx s m₀ ≤
      (2 : ℝ) ^ ((P.nBase : ℝ) * Real.qaryEntropyBase 2 (etaRec P H) -
        ((M * s : ℕ) : ℝ) * Real.logb 2
          (1 / ∑ r : Fin P.nBase with r.1 < recBaseCount P H, ithLargest x r)) := by
  have hex : ∀ j : Fin P.layers, ∃ S : Finset (Fin (P.layerLen j)), IsStoppingSet (H j) S :=
    fun j ↦ exists_isStoppingSet_of_card_lt (H j) (by simpa [Fintype.card_fin] using hρ j)
  have hrec_bounds := one_le_recBaseCount_and_le_nBase P H hρ
  have hsum_bounds := sum_ithLargest_pos_and_le_one hrec_bounds.1 hrec_bounds.2 hx
  have hiid_eq : ∀ N : ℕ, iidSamplePMF x hx N = iidPMF (baseSamplePMF x hx) N :=
    fun N ↦ (iidPMF_eq_pi (baseSamplePMF x hx) N).symm
  calc
    lpNoAttackFailProb P H net x hx s m₀
        ≤ ((PMF.pi fun _ : Fin M ↦ iidSamplePMF x hx s).toOuterMeasure
            {w | (Finset.univ.biUnion fun m : Fin M ↦ Finset.univ.image (w m)).card ≤
              recBaseCount P H}).toReal :=
          toReal_toOuterMeasure_mono _ fun w hw ↦ by
            change SoundnessOrAgreementFails P net H (fun _ ↦ True)
              (gossipAvail P net (fun m ↦ Finset.univ.image (w m))) m₀ at hw
            exact noAttack_card_rand_le_of_fails P H hex net ∅ w m₀ (by simpa using hw)
    _ = ((iidSamplePMF x hx (M * s)).toOuterMeasure
          {u : Fin (M * s) → Fin P.nBase |
            (Finset.univ.image u).card ≤ recBaseCount P H}).toReal := by
          rw [hiid_eq s, prob_pi_biUnion_image_eq, hiid_eq (M * s)]
    _ ≤ (P.nBase.choose (recBaseCount P H) : ℝ) *
          (∑ r : Fin P.nBase with r.1 < recBaseCount P H, ithLargest x r) ^ (M * s) :=
          prob_card_image_le_iidSamplePMF hrec_bounds.2 x hx
    _ ≤ (2 : ℝ) ^ ((P.nBase : ℝ) * Real.qaryEntropyBase 2 (etaRec P H) -
          ((M * s : ℕ) : ℝ) * Real.logb 2
            (1 / ∑ r : Fin P.nBase with r.1 < recBaseCount P H, ithLargest x r)) := by
          rw [etaRec_def]
          exact choose_mul_rpow_le_two_rpow P.nBase_pos hrec_bounds.2
            hsum_bounds.1.le (fun h0 ↦ False.elim (hsum_bounds.1.ne' h0))

private lemma lp_daAttack_failure_le_single (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Zero F] [DecidableEq F]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    {M : ℕ} (net : CMTNetwork P M) (x : Fin P.nBase → ℝ) (hx : IsBaseSamplingDist x)
    (s : ℕ) (m₀ : Fin M) (j : Fin P.layers) (ψ : Finset (Fin (P.layerLen j))) :
    lpDaAttackFailProb P H net x hx s m₀ j ψ ≤ singleStoppingFailureProb P j x hx s ψ := by
  have hsub : {w : Fin M → Fin s → Fin P.nBase |
      let reqBase := fun m ↦ Finset.univ.image (w m)
      SoundnessOrAgreementFails P net H
        (fun m ↦ Disjoint (layerCollected P j (reqBase m)) ψ)
        (daHonestAvail P net reqBase j ψ) m₀} ⊆
      {w | w m₀ ∈ {u : Fin s → Fin P.nBase | ∀ t : Fin s, ¬ layerHitByBase P j ψ (u t)}} := by
    intro w hw t
    have hdisj := (daAttack_disjoint_of_fails P H net ∅ j ψ w m₀
      (by simpa using hw)).2 t
    rwa [← disjoint_layerCheckedAt_iff_not_layerHitByBase P j ψ (w m₀ t)]
  exact (toReal_toOuterMeasure_mono _ hsub).trans_eq (by
    rw [toOuterMeasure_pi_coord_preimage (iidSamplePMF x hx s) m₀, singleStoppingFailureProb_def])

/-- Soundness and agreement security bound against a medium adversary under LP-sampling `x`
across `M` light nodes. -/
theorem lemma5_soundness_agreement_med (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Field F] [DecidableEq F] [∀ j, Fintype (ρ j)]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (hρ : ∀ j : Fin P.layers, Fintype.card (ρ j) < P.layerLen j)
    (μ : Fin P.layers → ℕ) {M : ℕ} (net : CMTNetwork P M)
    (x : Fin P.nBase → ℝ) (hx : IsBaseSamplingDist x)
    (s : ℕ) (m₀ : Fin M) (adv : MedAdvStrategy P H μ) :
    medSoundnessAgreementFailureProb P H μ net x hx s m₀ adv ≤
      max ((Finset.univ : Finset (Fin P.layers)).sup' ⟨P.topLayer, Finset.mem_univ _⟩
            fun j ↦ medAdversaryFailureProb P j (H j) (μ j) x hx s)
        ((2 : ℝ) ^ ((P.nBase : ℝ) * Real.qaryEntropyBase 2 (etaRec P H) -
          ((M * s : ℕ) : ℝ) * Real.logb 2
            (1 / ∑ r : Fin P.nBase with r.1 < recBaseCount P H, ithLargest x r))) := by
  classical
  cases adv with
  | noAttack => exact (lp_noAttack_failure_le P H hρ net x hx s m₀).trans (le_max_right _ _)
  | daAttack j ψ hψ =>
    refine le_trans ?_ (le_max_left _ _)
    have hne : (smallStoppingSets (H j) (μ j)).Nonempty := ⟨ψ, hψ⟩
    have hmed_j : singleStoppingFailureProb P j x hx s ψ ≤
        medAdversaryFailureProb P j (H j) (μ j) x hx s := by
      rw [medAdversaryFailureProb_def]; split_ifs
      exact Finset.le_sup' (fun ψ' ↦ singleStoppingFailureProb P j x hx s ψ') hψ
    exact (lp_daAttack_failure_le_single P H net x hx s m₀ j ψ).trans
      (hmed_j.trans (Finset.le_sup'
        (fun j' ↦ medAdversaryFailureProb P j' (H j') (μ j') x hx s) (Finset.mem_univ j)))

/-- Soundness and agreement security bound against a strong adversary under LP-sampling `x`
across `M` light nodes. -/
theorem lemma5_soundness_agreement_str (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Field F] [DecidableEq F] [∀ j, Fintype (ρ j)]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (hρ : ∀ j : Fin P.layers, Fintype.card (ρ j) < P.layerLen j)
    {M : ℕ} (net : CMTNetwork P M)
    (x : Fin P.nBase → ℝ) (hx : IsBaseSamplingDist x)
    (s : ℕ) (m₀ : Fin M) (adv : StrAdvStrategy P H) :
    strSoundnessAgreementFailureProb P H net x hx s m₀ adv ≤
      max ((Finset.univ : Finset (Fin P.layers)).sup' ⟨P.topLayer, Finset.mem_univ _⟩
            fun j ↦ strAdversaryFailureProb P j (H j) x hx s)
        ((2 : ℝ) ^ ((P.nBase : ℝ) * Real.qaryEntropyBase 2 (etaRec P H) -
          ((M * s : ℕ) : ℝ) * Real.logb 2
            (1 / ∑ r : Fin P.nBase with r.1 < recBaseCount P H, ithLargest x r))) := by
  classical
  cases adv with
  | noAttack => exact (lp_noAttack_failure_le P H hρ net x hx s m₀).trans (le_max_right _ _)
  | daAttack j ψ hψ =>
    refine le_trans ?_ (le_max_left _ _)
    have hne : (allStoppingSets (H j)).Nonempty := ⟨ψ, hψ⟩
    have hstr_j : singleStoppingFailureProb P j x hx s ψ ≤
        strAdversaryFailureProb P j (H j) x hx s := by
      rw [strAdversaryFailureProb_def]; split_ifs
      exact Finset.le_sup' (fun ψ' ↦ singleStoppingFailureProb P j x hx s ψ') hψ
    exact (lp_daAttack_failure_le_single P H net x hx s m₀ j ψ).trans
      (hstr_j.trans (Finset.le_sup'
        (fun j' ↦ strAdversaryFailureProb P j' (H j') x hx s) (Finset.mem_univ j)))

/-- Analytical LP-strategy strong-adversary corollary combining `lemma5_soundness_agreement_str`
with `layer_strFailureProb_le` and `base_strFailureProb_le`. -/
theorem lemma5_soundness_agreement_str_bound (P : CMTLayout) {ρ : Fin P.layers → Type*}
    {F : Type*} [Field F] [DecidableEq F] [∀ j, Fintype (ρ j)]
    (H : ∀ j : Fin P.layers, Matrix (ρ j) (Fin (P.layerLen j)) F)
    (hρ : ∀ j : Fin P.layers, Fintype.card (ρ j) < P.layerLen j)
    (μ : Fin P.layers → ℕ) {M : ℕ} (net : CMTNetwork P M)
    {x : Fin P.nBase → ℝ} {β : Fin P.layers → ℝ} (hxβ : IsLayerSamplingStrategy P x β)
    (s : ℕ) (m₀ : Fin M) (adv : StrAdvStrategy P H) :
    strSoundnessAgreementFailureProb P H net x hxβ.to_isBaseSamplingDist s m₀ adv ≤
      max ((Finset.univ : Finset (Fin P.layers)).sup' ⟨P.topLayer, Finset.mem_univ _⟩
            fun j ↦ max (medAdversaryFailureProb P j (H j) (μ j) x hxβ.to_isBaseSamplingDist s)
              (strFailureBound P j (β j) (μ j) s))
        ((2 : ℝ) ^ ((P.nBase : ℝ) * Real.qaryEntropyBase 2 (etaRec P H) -
          ((M * s : ℕ) : ℝ) * Real.logb 2
            (1 / ∑ r : Fin P.nBase with r.1 < recBaseCount P H, ithLargest x r))) := by
  refine (lemma5_soundness_agreement_str P H hρ net x hxβ.to_isBaseSamplingDist s m₀ adv).trans ?_
  refine max_le_max_right _ (Finset.sup'_le _ _ fun j _ ↦ ?_)
  have hj_le : strAdversaryFailureProb P j (H j) x hxβ.to_isBaseSamplingDist s ≤
      max (medAdversaryFailureProb P j (H j) (μ j) x hxβ.to_isBaseSamplingDist s)
        (strFailureBound P j (β j) (μ j) s) := by
    by_cases hj : j.1 + 1 < P.layers
    · exact layer_strFailureProb_le P hj (H j) (μ j) hxβ s
    · have hj_last : j = P.lastLayer := Fin.ext (by simp only [CMTLayout.coe_lastLayer]; omega)
      subst hj_last
      exact base_strFailureProb_le P (H P.lastLayer) (μ P.lastLayer) hxβ.to_isBaseSamplingStrategy s
  exact hj_le.trans (Finset.le_sup' (fun j' ↦
    max (medAdversaryFailureProb P j' (H j') (μ j') x hxβ.to_isBaseSamplingDist s)
      (strFailureBound P j' (β j') (μ j') s)) (Finset.mem_univ j))

end WeakMediumStrongSecurity

/-! ### 4. Concrete Witness on `cmtFig2` -/

section Witness

/-- Systematic `p × n` binary parity-check matrix `[A | I_p]` whose first two columns share support
on rows `{0, 1}`, yielding minimum stopping-set weight `2` and full row rank `p`. -/
def sysWitnessMatrix (s p n : ℕ) : Matrix (Fin p) (Fin n) (ZMod 2) :=
  Matrix.of fun r v ↦
    if (v.1 < 2 ∧ r.1 < 2) ∨ (2 ≤ v.1 ∧ v.1 < s ∧ r.1 = v.1 % p) ∨
        (s ≤ v.1 ∧ r.1 = v.1 - s) then 1 else 0

/-- Definitional expansion of `sysWitnessMatrix`. -/
theorem sysWitnessMatrix_def (s p n : ℕ) :
    sysWitnessMatrix s p n =
      Matrix.of fun r v ↦
        if (v.1 < 2 ∧ r.1 < 2) ∨ (2 ≤ v.1 ∧ v.1 < s ∧ r.1 = v.1 % p) ∨
            (s ≤ v.1 ∧ r.1 = v.1 - s) then 1 else 0 := rfl

private lemma sysWitnessMatrix_pair_isStoppingSet {s p n : ℕ} (hn2 : 2 ≤ n) :
    IsStoppingSet (sysWitnessMatrix s p n)
      {⟨0, lt_of_lt_of_le (by omega) hn2⟩, ⟨1, lt_of_lt_of_le (by omega) hn2⟩} := by
  let S : Finset (Fin n) := {⟨0, lt_of_lt_of_le (by omega) hn2⟩,
    ⟨1, lt_of_lt_of_le (by omega) hn2⟩}
  refine ⟨⟨⟨0, lt_of_lt_of_le (by omega) hn2⟩, Finset.mem_insert_self _ _⟩, fun r hex ↦ ?_⟩
  rcases hex with ⟨v, hv, hne⟩
  have hr2 : r.1 < 2 := by
    dsimp [sysWitnessMatrix] at hne
    rcases Finset.mem_insert.mp hv with rfl | hv1
    · split_ifs at hne with h
      · dsimp at h; omega
      · exact False.elim (hne rfl)
    · have hv1' := Finset.mem_singleton.mp hv1; subst hv1'
      split_ifs at hne with h
      · dsimp at h; omega
      · exact False.elim (hne rfl)
  have hsub : S ⊆ S.filter (fun u ↦ sysWitnessMatrix s p n r u ≠ 0) := by
    intro u hu; rw [Finset.mem_filter]; refine ⟨hu, ?_⟩; dsimp [sysWitnessMatrix]
    rcases Finset.mem_insert.mp hu with rfl | hu1
    · split_ifs with h
      · exact one_ne_zero
      · exfalso; exact h (Or.inl ⟨by dsimp; omega, hr2⟩)
    · have hu1' := Finset.mem_singleton.mp hu1; subst hu1'
      split_ifs with h
      · exact one_ne_zero
      · exfalso; exact h (Or.inl ⟨by dsimp; omega, hr2⟩)
  rw [vnDegreeIn_def]
  exact ((Finset.card_pair (by simp [Fin.ext_iff])).symm).trans_le (Finset.card_le_card hsub)

private lemma sysWitnessMatrix_minStoppingSetWeight {s p n : ℕ}
    (hs2 : 2 ≤ s) (hp2 : 2 ≤ p) (hsp : s + p = n) :
    minStoppingSetWeight (sysWitnessMatrix s p n) = 2 := by
  have hn2 : 2 ≤ n := by omega
  have hp_pos : 0 < p := by omega
  have hpair := sysWitnessMatrix_pair_isStoppingSet (s := s) (p := p) hn2
  refine le_antisymm ((minStoppingSetWeight_le_card hpair).trans_eq
    (Finset.card_pair (by simp [Fin.ext_iff]))) ?_
  obtain ⟨S, hS, hcard⟩ := exists_isStoppingSet_card_eq_minStoppingSetWeight
    (sysWitnessMatrix s p n) ⟨_, hpair⟩
  rw [← hcard]; by_contra! hlt
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr hS.nonempty
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
  apply not_isStoppingSet_singleton_of_ne_zero (sysWitnessMatrix s p n) v _ hS
  by_cases hv2 : v.1 < 2
  · refine ⟨⟨0, hp_pos⟩, ?_⟩
    dsimp [sysWitnessMatrix]; split_ifs with h
    · exact one_ne_zero
    · exfalso; exact h (Or.inl ⟨hv2, by omega⟩)
  · by_cases hvs : v.1 < s
    · refine ⟨⟨v.1 % p, Nat.mod_lt _ hp_pos⟩, ?_⟩
      dsimp [sysWitnessMatrix]; split_ifs with h
      · exact one_ne_zero
      · exfalso; exact h (Or.inr (Or.inl ⟨by omega, hvs, rfl⟩))
    · refine ⟨⟨v.1 - s, by omega⟩, ?_⟩
      dsimp [sysWitnessMatrix]; split_ifs with h
      · exact one_ne_zero
      · exfalso; exact h (Or.inr (Or.inr ⟨by omega, rfl⟩))

private lemma sysWitnessMatrix_linearIndependent_row {s p n : ℕ} (hs2 : 2 ≤ s) (hsp : s + p = n) :
    LinearIndependent (ZMod 2) (sysWitnessMatrix s p n).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum r₀
  have hcol := congrFun hsum ⟨s + r₀.1, by omega⟩
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul, Pi.zero_apply] at hcol
  have hsingle : ∑ r : Fin p, g r * sysWitnessMatrix s p n r ⟨s + r₀.1, by omega⟩ = g r₀ := by
    rw [Finset.sum_eq_single r₀]
    · dsimp [sysWitnessMatrix]; split_ifs with h
      · exact mul_one _
      · exfalso; exact h (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · intro r _ hr
      dsimp [sysWitnessMatrix]; split_ifs with h
      · exfalso; exact hr (Fin.ext (by omega))
      · exact mul_zero _
    · intro h; exact False.elim (h (Finset.mem_univ r₀))
  rwa [hsingle] at hcol

/-- Systematic full-rank binary parity-check matrices on the `(16, 1/2, 4, 3)` CMT `cmtFig2`. -/
def cmtFig2SysMatrix (j : Fin cmtFig2.layers) :
    Matrix (Fin (cmtFig2.parityLen j)) (Fin (cmtFig2.layerLen j)) (ZMod 2) :=
  sysWitnessMatrix (cmtFig2.dataLen j) (cmtFig2.parityLen j) (cmtFig2.layerLen j)

/-- Connected 3-vertex path graph `0 — 1 — 2` modeling honest full-node communication. -/
def pathGraph3 : SimpleGraph (Fin 3) where
  Adj u v := (u.1 + 1 = v.1) ∨ (v.1 + 1 = u.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Connectivity of the 3-vertex path graph `pathGraph3`. -/
theorem pathGraph3_connected : pathGraph3.Connected where
  preconnected u v := by
    have h01 : pathGraph3.Adj 0 1 := Or.inl rfl
    have h12 : pathGraph3.Adj 1 2 := Or.inl rfl
    have hto0 : ∀ x : Fin 3, pathGraph3.Reachable x 0 := fun x ↦ by
      fin_cases x
      · exact SimpleGraph.Reachable.refl 0
      · exact h01.symm.reachable
      · exact h12.symm.reachable.trans h01.symm.reachable
    exact (hto0 u).trans (hto0 v).symm
  nonempty := ⟨0⟩

/-- Concrete connected 3-full-node, 2-light-node network on `cmtFig2` where light nodes `0` and `1`
attach to opposite endpoints of a path `0 — 1 — 2` of honest full nodes. -/
def cmtFig2Network : CMTNetwork cmtFig2 2 where
  FullNode := Fin 3
  fintypeFullNode := inferInstance
  decidableEqFullNode := inferInstance
  honest := Finset.univ
  honest_nonempty := Finset.univ_nonempty
  graph := pathGraph3.comap Subtype.val
  decidableAdj u v := inferInstanceAs (Decidable ((u.1.1 + 1 = v.1.1) ∨ (v.1.1 + 1 = u.1.1)))
  graph_connected :=
    SimpleGraph.Connected.map ⟨fun x ↦ ⟨x, Finset.mem_univ x⟩, id⟩
      (fun ⟨x, _⟩ ↦ ⟨x, rfl⟩) pathGraph3_connected
  lightNeighbor m := if m.1 = 0 then ⟨0, Finset.mem_univ 0⟩ else ⟨2, Finset.mem_univ 2⟩

/-- Joint concrete witness on `cmtFig2`: systematic full-rank `ZMod 2` LDPC
parity-check matrices `cmtFig2SysMatrix`, connected 3-full-node network `cmtFig2Network`,
`recBaseCount = 15`, `etaRec = 15 / 16`, nonempty `weakAttackPairs` and `smallStoppingSets`, and
simultaneous satisfaction of the weak-, medium-, and strong-adversary security bounds. -/
theorem exists_cmtFig2_security_witness :
    let H := cmtFig2SysMatrix
    let μ : Fin cmtFig2.layers → ℕ := fun _ ↦ 3
    let x : Fin cmtFig2.nBase → ℝ := fun _ ↦ (1 : ℝ) / 16
    ∃ (hx : IsBaseSamplingDist x),
      (∀ j : Fin cmtFig2.layers, LinearIndependent (ZMod 2) (H j).row) ∧
      (∀ j : Fin cmtFig2.layers, Fintype.card (Fin (cmtFig2.parityLen j)) < cmtFig2.layerLen j) ∧
      recBaseCount cmtFig2 H = 15 ∧
      etaRec cmtFig2 H = 15 / 16 ∧
      (weakAttackPairs cmtFig2 H μ).Nonempty ∧
      (∀ j : Fin cmtFig2.layers, (smallStoppingSets (H j) (μ j)).Nonempty) ∧
      (∀ adv : WeakAdvStrategy cmtFig2 H μ,
        weakSoundnessAgreementFailureProb cmtFig2 H μ cmtFig2Network 2 4 ⟨0, by decide⟩ adv ≤
          max (weakMaxLayerFailureBound cmtFig2 H μ (greedyLayerSamples cmtFig2 2) (4 - 2))
            ((2 : ℝ) ^ ((cmtFig2.nBase : ℝ) * Real.qaryEntropyBase 2 (etaRec cmtFig2 H) -
              ((2 * (4 - 2) : ℕ) : ℝ) * Real.logb 2 (1 / etaRec cmtFig2 H)))) ∧
      (∀ adv : MedAdvStrategy cmtFig2 H μ,
        medSoundnessAgreementFailureProb cmtFig2 H μ cmtFig2Network x hx 4 ⟨0, by decide⟩ adv ≤
          max ((Finset.univ : Finset (Fin cmtFig2.layers)).sup'
                ⟨cmtFig2.topLayer, Finset.mem_univ _⟩
                fun j ↦ medAdversaryFailureProb cmtFig2 j (H j) (μ j) x hx 4)
            ((2 : ℝ) ^ ((cmtFig2.nBase : ℝ) * Real.qaryEntropyBase 2 (etaRec cmtFig2 H) -
              ((2 * 4 : ℕ) : ℝ) * Real.logb 2
                (1 / ∑ r : Fin cmtFig2.nBase with r.1 < recBaseCount cmtFig2 H,
                  ithLargest x r)))) ∧
      (∀ adv : StrAdvStrategy cmtFig2 H,
        strSoundnessAgreementFailureProb cmtFig2 H cmtFig2Network x hx 4 ⟨0, by decide⟩ adv ≤
          max ((Finset.univ : Finset (Fin cmtFig2.layers)).sup'
                ⟨cmtFig2.topLayer, Finset.mem_univ _⟩
                fun j ↦ strAdversaryFailureProb cmtFig2 j (H j) x hx 4)
            ((2 : ℝ) ^ ((cmtFig2.nBase : ℝ) * Real.qaryEntropyBase 2 (etaRec cmtFig2 H) -
              ((2 * 4 : ℕ) : ℝ) * Real.logb 2
                (1 / ∑ r : Fin cmtFig2.nBase with r.1 < recBaseCount cmtFig2 H,
                  ithLargest x r)))) := by
  intro H μ x
  have hnBase : cmtFig2.nBase = 16 := by decide
  have hx : IsBaseSamplingDist x := ⟨fun _ ↦ by norm_num, by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hnBase]; norm_num⟩
  have hdims : ∀ j : Fin cmtFig2.layers,
      2 ≤ cmtFig2.dataLen j ∧ 2 ≤ cmtFig2.parityLen j ∧
        cmtFig2.dataLen j + cmtFig2.parityLen j = cmtFig2.layerLen j := fun j ↦ by
    fin_cases j <;> decide
  have hli : ∀ j : Fin cmtFig2.layers, LinearIndependent (ZMod 2) (H j).row := fun j ↦
    sysWitnessMatrix_linearIndependent_row (hdims j).1 (hdims j).2.2
  have hρ : ∀ j : Fin cmtFig2.layers,
      Fintype.card (Fin (cmtFig2.parityLen j)) < cmtFig2.layerLen j := fun j ↦ by
    simpa [Fintype.card_fin] using cmtFig2.parityLen_lt_layerLen j
  have hω : ∀ j : Fin cmtFig2.layers, minStoppingSetWeight (H j) = 2 := fun j ↦
    sysWitnessMatrix_minStoppingSetWeight (hdims j).1 (hdims j).2.1 (hdims j).2.2
  have hrec : recBaseCount cmtFig2 H = 15 := by
    rw [recBaseCount_def]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by rw [hω j]; fin_cases j <;> decide) ?_
    have h2 : (cmtFig2.layerLen ⟨2, by decide⟩ -
        minStoppingSetWeight (H ⟨2, by decide⟩) + 1) *
        cmtFig2.baseFactor ⟨2, by decide⟩ = 15 := by rw [hω ⟨2, by decide⟩]; decide
    exact h2 ▸ Finset.le_sup'
      (fun j ↦ (cmtFig2.layerLen j - minStoppingSetWeight (H j) + 1) *
        cmtFig2.baseFactor j) (Finset.mem_univ ⟨2, by decide⟩)
  have hη : etaRec cmtFig2 H = 15 / 16 := by rw [etaRec_def, hrec, hnBase]; norm_num
  have hsmall : ∀ j : Fin cmtFig2.layers, (smallStoppingSets (H j) (μ j)).Nonempty := fun j ↦ by
    have hn2 : 2 ≤ cmtFig2.layerLen j := cmtFig2.two_le_layerLen j
    refine ⟨{⟨0, lt_of_lt_of_le (by omega) hn2⟩, ⟨1, lt_of_lt_of_le (by omega) hn2⟩}, ?_⟩
    rw [mem_smallStoppingSets_iff]
    exact ⟨sysWitnessMatrix_pair_isStoppingSet hn2,
      by rw [Finset.card_pair (by simp [Fin.ext_iff])]; decide⟩
  have hweak_ne : (weakAttackPairs cmtFig2 H μ).Nonempty := by
    refine ⟨(cmtFig2.topLayer, 2), (mem_weakAttackPairs_iff cmtFig2 H μ _).mpr ⟨by decide, ?_⟩⟩
    have hn2 : 2 ≤ cmtFig2.layerLen cmtFig2.topLayer := cmtFig2.two_le_layerLen cmtFig2.topLayer
    refine ⟨{⟨0, lt_of_lt_of_le (by omega) hn2⟩, ⟨1, lt_of_lt_of_le (by omega) hn2⟩}, ?_⟩
    rw [mem_stoppingSetsOfWeight_iff]
    exact ⟨sysWitnessMatrix_pair_isStoppingSet hn2, Finset.card_pair (by simp [Fin.ext_iff])⟩
  exact ⟨hx, hli, hρ, hrec, hη, hweak_ne, hsmall,
    fun adv ↦ lemma4_soundness_agreement_weak cmtFig2 H hρ μ cmtFig2Network 2 4 ⟨0, by decide⟩ adv,
    fun adv ↦
      lemma5_soundness_agreement_med cmtFig2 H hρ μ cmtFig2Network x hx 4 ⟨0, by decide⟩ adv,
    fun adv ↦ lemma5_soundness_agreement_str cmtFig2 H hρ cmtFig2Network x hx 4 ⟨0, by decide⟩ adv⟩

end Witness

end Papers.arxiv_2108_13332
