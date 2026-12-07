module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Chelpanov, "Alternative proof of
   upper bound of spanning trees in a graph", arXiv:2103.00310 (v3),
   https://arxiv.org/abs/2103.00310. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.MultigraphEquitable
public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import PaperLib.Combinatorics.Graph.Degree

import PaperLib.Analysis.Convex.Karamata
import PaperLib.Analysis.Matrix.SchurMajorization
import Papers.arxiv_2103_00310.MultigraphBound
import Papers.arxiv_2103_00310.MultigraphLaplacian
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Equality Characterization for the Multigraph Spanning-Tree Bound (`Statement 1`)

This module formalizes the equality characterization (`Statement 1`) and concrete `Fin 3` witnesses
for Section 4.1 ("Generalization for multigraphs") of K. V. Chelpanov, *Alternative proof of upper
bound for spanning trees in a graph* (`arXiv:2103.00310v3`), on the canonical multigraph carrier
`Graph α β` under standard Lean axioms.

Given a finite loopless multigraph `G : Graph α β` with positive maximum edge multiplicity `0 < Δ`,
`multigraph_spanningTreeCount_eq_iff_uniform_complete` proves that
`τ(G) = (∏_{v ∈ V(G)} (Δ + d_v)) / (Δ * |V(G)|^2)` if and only if every pair of distinct
vertices in `V(G)` has edge multiplicity `Δ`, following Chelpanov's iterative kernel-rank argument
on the multigraph complement `multigraphCompl G`. We also verify non-vacuity and sharpness on
`Graph.fatTriangle` (`12 = 6³ / (2 * 3²)`) and on a nonuniform 4-edge multigraph on `Fin 3`
(`5 < 50 / 9`).

## Main declarations

- `Papers.«arxiv-2103.00310».multigraph_spanningTreeCount_eq_iff_uniform_complete`: equality
  characterization for complete uniform-multiplicity multigraphs.
- `Papers.«arxiv-2103.00310».uniform_complete_multigraph_fin3_equality_witness`,
  `Papers.«arxiv-2103.00310».nonuniform_multigraph_fin3_strict_witness`: concrete `Fin 3`
  equality and strict-inequality witnesses.

## Source correspondence

`main.tex`, Section 4.1 (`\subsection{Generalization for
multigraphs}`, lines 215–224):
- Statement 1 and proof (lines 217–224):
  `multigraph_spanningTreeCount_eq_iff_uniform_complete`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_00310

open Finset Matrix Set
open scoped BigOperators Graph

/-! ### 1. Equality Characterization (`Statement 1`, `main.tex` L217–224) -/

/-- Equality holds in the multigraph spanning-tree upper bound (for `0 < G.maxMultiplicity`) if
and only if `G` is a complete multigraph in which every pair of distinct vertices in `V(G)` has
edge multiplicity equal to `G.maxMultiplicity`. -/
theorem multigraph_spanningTreeCount_eq_iff_uniform_complete {α β : Type*} (G : Graph α β)
    [G.Loopless] [Fintype V(G)] [Finite E(G)] (hΔ : 0 < G.maxMultiplicity) :
    (G.spanningTreeCount : ℝ) =
        (∏ v : V(G), ((G.maxMultiplicity : ℝ) + (G.degree v.1 : ℝ))) /
          ((G.maxMultiplicity : ℝ) * (Fintype.card V(G) : ℝ) ^ 2) ↔
      ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → G.edgeMultiplicity u v = G.maxMultiplicity := by
  let _ := Classical.decEq V(G)
  have hn2 : 2 ≤ Fintype.card V(G) := two_le_card_of_maxMultiplicity_pos G hΔ
  have hne : Nonempty V(G) := Fintype.card_pos_iff.mp (by omega)
  have hΔ_pos : (0 : ℝ) < G.maxMultiplicity := Nat.cast_pos.mpr hΔ
  have hn_pos : (0 : ℝ) < Fintype.card V(G) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < (G.maxMultiplicity : ℝ) * (Fintype.card V(G) : ℝ) ^ 2 := by positivity
  constructor
  · intro heq
    have hmul_eq :
        (G.maxMultiplicity : ℝ) * (Fintype.card V(G) : ℝ) ^ 2 * (G.spanningTreeCount : ℝ) =
          ∏ v : V(G), ((G.maxMultiplicity : ℝ) + (G.degree v.1 : ℝ)) := by
      have h := (eq_div_iff hden_pos.ne').mp heq; linarith
    have hprod_eq : ∏ i, multigraphAugSpectrum G i = ∏ i, multigraphAugDegree G i := by
      rw [prod_multigraphAugSpectrum G, prod_multigraphAugDegree G, hmul_eq]
    have hdeg_pos : 0 < ∏ i, multigraphAugDegree G i := Finset.prod_pos fun i _ ↦ by
      rw [multigraphAugDegree_def]; positivity
    have hspec_pos : ∀ i, 0 < multigraphAugSpectrum G i := fun i ↦ by
      by_contra hle; push Not at hle
      have hp0 := Finset.prod_eq_zero (Finset.mem_univ i)
        (le_antisymm hle (multigraphAugSpectrum_nonneg G i))
      linarith
    have hseq : multigraphAugDegree G = multigraphAugSpectrum G :=
      (Convex.prod_eq_prod_iff_eq_of_antitone_of_majorizedBy
        (multigraphAugDegree_majorizedBy_multigraphAugSpectrum G)
        (antitone_multigraphAugDegree G) (antitone_multigraphAugSpectrum G) hspec_pos).mp hprod_eq
    obtain ⟨e, he⟩ := exists_equiv_multigraphSortedDegree G
    have hsorted_top : ∀ r : ℕ, r < Fintype.card V(G) →
        multigraphSortedDegree G ⟨Fintype.card V(G) - 1 - r, by omega⟩ =
          (Fintype.card V(G) - 1) * G.maxMultiplicity := by
      intro r
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        intro hr
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · have h0 := congr_fun hseq ⟨0, hr⟩
          rw [multigraphAugDegree_def, multigraphAugSpectrum_def] at h0
          dsimp only at h0
          have hrev : (⟨0, hr⟩ : Fin (Fintype.card V(G))).rev =
              ⟨Fintype.card V(G) - 1 - 0, by omega⟩ := by ext; simp [Fin.val_rev]
          rw [hrev] at h0; simp only [↓reduceDIte] at h0
          have h1 : 1 ≤ Fintype.card V(G) := by omega
          exact Nat.cast_injective (R := ℝ) (by
            rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]; linarith)
        · let n := Fintype.card V(G)
          let S : Finset V(G) := Finset.univ.image fun s : Fin r ↦ e ⟨n - 1 - s.1, by omega⟩
          have hS_inj : Function.Injective (fun s : Fin r ↦ e ⟨n - 1 - s.1, by omega⟩) :=
            fun s₁ s₂ hs ↦ Fin.ext (by have h1 := Fin.mk.inj (e.injective hs); omega)
          have hScard : S.card = r := by
            rw [Finset.card_image_of_injective Finset.univ hS_inj, Finset.card_univ,
              Fintype.card_fin]
          obtain ⟨v₀, hv₀_mem⟩ := Finset.card_pos.mp (by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hScard]
            omega)
          let T : Finset V(G) := (Finset.univ \ S).erase v₀
          have hTcard : T.card = n - 1 - r := by
            rw [Finset.card_erase_of_mem hv₀_mem,
              Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hScard]
            omega
          let Lc := multigraphLapMatrix (multigraphCompl G)
          have hLc_row_zero : ∀ u ∈ S, ∀ v : V(G), Lc u v = 0 := by
            intro u hu v
            obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu
            have hdeg_c : (multigraphCompl G).degree (e ⟨n - 1 - s.1, by omega⟩).1 = 0 := by
              rw [degree_multigraphCompl G, he, ih s.1 s.2 (by omega), Nat.sub_self]
            by_cases huv : v = e ⟨n - 1 - s.1, by omega⟩
            · subst huv; dsimp [Lc]; rw [multigraphLapMatrix_apply_self, hdeg_c]; simp
            · have hsum_c : ∑ w ∈ Finset.univ.erase (e ⟨n - 1 - s.1, by omega⟩),
                  (multigraphCompl G).edgeMultiplicity (e ⟨n - 1 - s.1, by omega⟩).1 w.1 = 0 := by
                rw [← degree_eq_sum_erase_edgeMultiplicity (multigraphCompl G), hdeg_c]
              have hmult_c := (Finset.sum_eq_zero_iff.mp hsum_c) v
                (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ v⟩)
              dsimp [Lc]
              rw [multigraphLapMatrix_apply_of_ne (multigraphCompl G) (Ne.symm huv), hmult_c]
              simp
          let π : LinearMap.range Lc.mulVecLin →ₗ[ℝ] (T → ℝ) :=
            { toFun := fun y t ↦ y.1 t.1
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          have hpi_inj : Function.Injective π := by
            rw [injective_iff_map_eq_zero]
            rintro ⟨y, hy⟩ hpi
            rw [Submodule.mk_eq_zero]
            obtain ⟨x, rfl⟩ := hy
            rw [Matrix.mulVecLin_apply]
            have hyS : ∀ u ∈ S, (Lc *ᵥ x) u = 0 := fun u hu ↦ by
              simp [Matrix.mulVec, dotProduct, hLc_row_zero u hu]
            have hyT : ∀ t ∈ T, (Lc *ᵥ x) t = 0 := fun t ht ↦ congr_fun hpi ⟨t, ht⟩
            have hsum_y : ∑ i : V(G), (Lc *ᵥ x) i = 0 := by
              simp only [Matrix.mulVec, dotProduct]
              rw [Finset.sum_comm]
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              have hsym : ∀ i : V(G), Lc i j = Lc j i := fun i ↦ by
                simpa using congrFun
                  (congrFun (isHermitian_multigraphLapMatrix (multigraphCompl G)).eq j) i
              have hones : ∑ i : V(G), Lc j i = 0 := by
                simpa [Matrix.mulVec, dotProduct, Lc] using
                  congrFun (multigraphLapMatrix_mulVec_one (multigraphCompl G)) j
              calc
                ∑ i : V(G), Lc i j * x j = (∑ i : V(G), Lc j i) * x j := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hsym i]
                _ = 0 := by rw [hones, zero_mul]
            have hyv0 : (Lc *ᵥ x) v₀ = 0 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)] at hsum_y
              have hrest : ∑ i ∈ Finset.univ.erase v₀, (Lc *ᵥ x) i = 0 :=
                Finset.sum_eq_zero fun i hi ↦ if hiS : i ∈ S then hyS i hiS else
                  hyT i (Finset.mem_erase.mpr
                    ⟨(Finset.mem_erase.mp hi).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩⟩)
              linarith
            ext i
            by_cases hiS : i ∈ S
            · exact hyS i hiS
            · by_cases hiv0 : i = v₀
              · exact hiv0 ▸ hyv0
              · exact hyT i
                  (Finset.mem_erase.mpr ⟨hiv0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩⟩)
          have hrank_le : Lc.rank ≤ n - 1 - r := by
            calc
              Lc.rank = Module.finrank ℝ (LinearMap.range Lc.mulVecLin) := by
                simp only [Matrix.rank]
              _ ≤ Module.finrank ℝ (T → ℝ) := LinearMap.finrank_le_finrank_of_injective hpi_inj
              _ = n - 1 - r := by
                rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hTcard]
          have hcard_c : Fintype.card V(multigraphCompl G) = n := rfl
          have heig0 : (isHermitian_multigraphLapMatrix (multigraphCompl G)).eigenvalues₀
              ⟨n - 1 - r, by rw [hcard_c]; omega⟩ = 0 :=
            ((posSemidef_multigraphLapMatrix (multigraphCompl G)).rank_le_iff_eigenvalues₀_eq_zero
              (n - 1 - r)).mp hrank_le ⟨n - 1 - r, by rw [hcard_c]; omega⟩ le_rfl
          have heigc_r : multigraphAscEigenvalue (multigraphCompl G) ⟨r, hr⟩ = 0 := by
            rw [multigraphAscEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def]
            have hr_c : r < Fintype.card V(multigraphCompl G) := hr
            have hrev_r : (⟨r, hr_c⟩ : Fin (Fintype.card V(multigraphCompl G))).rev =
                ⟨n - 1 - r, by rw [hcard_c]; omega⟩ := by
              ext; simp [Fin.val_rev, hcard_c]; omega
            rw [hrev_r]; exact heig0
          let r1 : Fin (n - 1) := ⟨r - 1, by omega⟩
          have hcompl := multigraphAscEigenvalue_compl G r1
          have hr_eq : (⟨r1.1 + 1, Nat.add_lt_of_lt_sub r1.2⟩ : Fin n) = ⟨r, hr⟩ := by
            ext; simp [r1]; omega
          have hnr_eq : (⟨n - 1 - r1.1, by omega⟩ : Fin n) = ⟨n - r, by omega⟩ := by
            ext; simp [r1]; omega
          rw [hr_eq, hnr_eq, heigc_r] at hcompl
          have heig_G : multigraphAscEigenvalue G ⟨n - r, by omega⟩ =
              (n : ℝ) * (G.maxMultiplicity : ℝ) := by linarith
          have hseq_r := congr_fun hseq ⟨r, hr⟩
          rw [multigraphAugDegree_def, multigraphAugSpectrum_def] at hseq_r
          dsimp only at hseq_r
          have hrev_r : (⟨r, hr⟩ : Fin n).rev = ⟨n - 1 - r, by omega⟩ := by
            ext; simp [Fin.val_rev]; omega
          rw [hrev_r] at hseq_r
          simp only [hr_pos.ne', ↓reduceDIte] at hseq_r
          rw [show (⟨n - r, by omega⟩ : Fin n) = ⟨Fintype.card V(G) - r, by omega⟩ from rfl,
            heig_G] at hseq_r
          have h1 : 1 ≤ n := by omega
          exact Nat.cast_injective (R := ℝ) (by
            rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]; linarith)
    have hdeg_all : ∀ u : V(G), G.degree u.1 = (Fintype.card V(G) - 1) * G.maxMultiplicity :=
      fun u ↦ by
        let i := e.symm u
        rw [show G.degree u.1 = multigraphSortedDegree G i by simpa [i] using he i]
        let r := Fintype.card V(G) - 1 - i.1
        have hidx : (⟨Fintype.card V(G) - 1 - r, by omega⟩ : Fin (Fintype.card V(G))) = i := by
          ext; dsimp [r]; omega
        have htmp := hsorted_top r (by omega)
        rwa [hidx] at htmp
    intro u hu v hv huv
    let uV : V(G) := ⟨u, hu⟩; let vV : V(G) := ⟨v, hv⟩
    have hsum_eq : ∑ w ∈ Finset.univ.erase uV, G.edgeMultiplicity uV.1 w.1 =
        ∑ _w ∈ Finset.univ.erase uV, G.maxMultiplicity := by
      rw [← degree_eq_sum_erase_edgeMultiplicity G uV, hdeg_all uV, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ uV), smul_eq_mul, Finset.card_univ]
    exact (Finset.sum_eq_sum_iff_of_le fun w _ ↦
      G.edgeMultiplicity_le_maxMultiplicity uV.1 w.1).mp hsum_eq vV
      (Finset.mem_erase.mpr ⟨fun h ↦ huv (congrArg Subtype.val h).symm, Finset.mem_univ vV⟩)
  · intro hunif
    have hdeg : ∀ v : V(G), G.degree v.1 = (Fintype.card V(G) - 1) * G.maxMultiplicity := fun v ↦ by
      rw [degree_eq_sum_erase_edgeMultiplicity G v]
      calc
        ∑ w ∈ Finset.univ.erase v, G.edgeMultiplicity v.1 w.1 =
            ∑ _w ∈ Finset.univ.erase v, G.maxMultiplicity :=
          Finset.sum_congr rfl fun w hw ↦
            hunif v.1 v.2 w.1 w.2 fun h ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h.symm)
        _ = (Fintype.card V(G) - 1) * G.maxMultiplicity := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ v)]
    have hdeg_compl : ∀ v : V(G), (multigraphCompl G).degree v.1 = 0 := fun v ↦ by
      rw [degree_multigraphCompl G v, hdeg v, Nat.sub_self]
    have hsum_eig_compl :
        ∑ k : Fin (Fintype.card V(G)), multigraphAscEigenvalue (multigraphCompl G) k = 0 := by
      rw [sum_multigraphAscEigenvalue_eq_sum_degree (multigraphCompl G)]
      simp only [hdeg_compl, Nat.cast_zero, Finset.sum_const_zero]
    have heig_compl_zero : ∀ k, multigraphAscEigenvalue (multigraphCompl G) k = 0 := fun k ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        multigraphAscEigenvalue_nonneg (multigraphCompl G) j).mp
        hsum_eig_compl k (Finset.mem_univ k)
    have heig_G : ∀ k : Fin (Fintype.card V(G) - 1),
        multigraphAscEigenvalue G ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ =
          (Fintype.card V(G) : ℝ) * (G.maxMultiplicity : ℝ) := fun k ↦ by
      let j : Fin (Fintype.card V(G) - 1) := ⟨Fintype.card V(G) - 2 - k.1, by omega⟩
      have hcompl := multigraphAscEigenvalue_compl G j
      have hj0 := heig_compl_zero ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩
      have hidx : (⟨Fintype.card V(G) - 1 - j.1, by omega⟩ : Fin (Fintype.card V(G))) =
          ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ := by ext; dsimp [j]; omega
      rw [hj0, hidx] at hcompl; linarith
    rw [multigraph_spanningTreeCount_eq_prod_div G]
    have hprod_G :
        (∏ k : Fin (Fintype.card V(G) - 1),
            multigraphAscEigenvalue G ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩) =
          ((Fintype.card V(G) : ℝ) * (G.maxMultiplicity : ℝ)) ^ (Fintype.card V(G) - 1) := by
      simp_rw [heig_G, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : 1 ≤ Fintype.card V(G) := by omega
    have hprod_deg :
        ∏ v : V(G), ((G.maxMultiplicity : ℝ) + (G.degree v.1 : ℝ)) =
          ((Fintype.card V(G) : ℝ) * (G.maxMultiplicity : ℝ)) ^ Fintype.card V(G) := by
      have hterm : ∀ v : V(G),
          (G.maxMultiplicity : ℝ) + (G.degree v.1 : ℝ) =
            (Fintype.card V(G) : ℝ) * (G.maxMultiplicity : ℝ) := fun v ↦ by
        rw [hdeg v, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]; ring
      simp_rw [hterm, Finset.prod_const, Finset.card_univ]
    have hn_sub : Fintype.card V(G) - 1 + 1 = Fintype.card V(G) := by omega
    have hpow : ((Fintype.card V(G) : ℝ) * (G.maxMultiplicity : ℝ)) ^ Fintype.card V(G) =
        ((Fintype.card V(G) : ℝ) * (G.maxMultiplicity : ℝ)) ^ (Fintype.card V(G) - 1) *
          ((Fintype.card V(G) : ℝ) * (G.maxMultiplicity : ℝ)) := by
      conv_lhs => rhs; rw [← hn_sub]
      exact pow_succ _ _
    rw [hprod_G, hprod_deg, hpow]; field_simp

/-! ### 2. Concrete `Fin 3` Non-Vacuity and Sharpness Witnesses -/

private lemma reducedLaplacian_det_fin3 {β : Type*} (G : Graph (Fin 3) β) [G.Loopless]
    [Fintype V(G)] [Finite E(G)] (hmem : ∀ x : Fin 3, x ∈ V(G)) :
    (G.reducedLaplacian (fun _ ↦ (1 : ℝ)) ⟨0, hmem 0⟩).det =
      (G.degree 1 : ℝ) * (G.degree 2 : ℝ) - (G.edgeMultiplicity 1 2 : ℝ) ^ 2 := by
  let v₀ : V(G) := ⟨0, hmem 0⟩; let v₁ : V(G) := ⟨1, hmem 1⟩; let v₂ : V(G) := ⟨2, hmem 2⟩
  let e : Fin 2 ≃ {x : V(G) // x ≠ v₀} :=
    { toFun := fun i ↦ if i = 0 then ⟨v₁, by simp [v₀, v₁]⟩ else ⟨v₂, by simp [v₀, v₂]⟩
      invFun := fun x ↦ if x.1.1 = 1 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by
        rcases x with ⟨⟨a, _⟩, hne⟩; fin_cases a <;> first | exact (hne rfl).elim | rfl }
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    (G.reducedLaplacian (fun _ ↦ (1 : ℝ)) v₀).reindex e.symm e.symm
  rw [← Matrix.det_reindex_self e.symm]
  change M.det = _
  rw [Matrix.det_fin_two]
  have hM : ∀ i j : Fin 2, M i j = multigraphLapMatrix G (e i).1 (e j).1 := fun i j ↦ by
    simp only [M, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Graph.reducedLaplacian_apply, multigraphLapMatrix_def]
  have hv12 : v₁ ≠ v₂ := by simp [v₁, v₂]
  have hv21 : v₂ ≠ v₁ := by simp [v₁, v₂]
  have h00 : M 0 0 = (G.degree 1 : ℝ) := by
    rw [hM 0 0]; simp [e, v₁, multigraphLapMatrix_apply_self]
  have h11 : M 1 1 = (G.degree 2 : ℝ) := by
    rw [hM 1 1]; simp [e, v₂, multigraphLapMatrix_apply_self]
  have h01 : M 0 1 = -(G.edgeMultiplicity 1 2 : ℝ) := by
    rw [hM 0 1]
    change multigraphLapMatrix G v₁ v₂ = -(G.edgeMultiplicity 1 2 : ℝ)
    rw [multigraphLapMatrix_apply_of_ne G hv12]
  have h10 : M 1 0 = -(G.edgeMultiplicity 1 2 : ℝ) := by
    rw [hM 1 0]
    change multigraphLapMatrix G v₂ v₁ = -(G.edgeMultiplicity 1 2 : ℝ)
    rw [multigraphLapMatrix_apply_of_ne G hv21, G.edgeMultiplicity_symm 1 2]
  rw [h00, h11, h01, h10]; ring

/-- Concrete equality witness on `Fin 3`: `Graph.fatTriangle` has maximum edge multiplicity
`Δ = 2`, uniform pairwise multiplicity `2`, vertex degrees `4`, `12` spanning trees, and attains
equality `12 = 6³ / (2 * 3²) = 12` in the multigraph spanning-tree bound. -/
theorem uniform_complete_multigraph_fin3_equality_witness :
    let G : Graph (Fin 3) (Fin 3 × Fin 2) := Graph.fatTriangle
    let _ : Fintype V(G) := Fintype.ofFinite V(G)
    G.maxMultiplicity = 2 ∧
      (∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → G.edgeMultiplicity u v = 2) ∧
      (∀ v ∈ V(G), G.degree v = 4) ∧
      G.spanningTreeCount = 12 ∧
      (∏ v : V(G), ((G.maxMultiplicity : ℝ) + (G.degree v.1 : ℝ))) /
        ((G.maxMultiplicity : ℝ) * (Fintype.card V(G) : ℝ) ^ 2) = 12 ∧
      (G.spanningTreeCount : ℝ) =
        (∏ v : V(G), ((G.maxMultiplicity : ℝ) + (G.degree v.1 : ℝ))) /
          ((G.maxMultiplicity : ℝ) * (Fintype.card V(G) : ℝ) ^ 2) := by
  intro G
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  have hmem : ∀ x : Fin 3, x ∈ V(G) := fun x ↦ by simp [G]
  have hcard : Fintype.card V(G) = 3 := by
    calc
      Fintype.card V(G) = Fintype.card (Fin 3) := Fintype.card_congr
        { toFun := fun v ↦ v.1, invFun := fun i ↦ ⟨i, hmem i⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      _ = 3 := Fintype.card_fin 3
  have hΔ : G.maxMultiplicity = 2 := Graph.fatTriangle_shannon_sharp.2.1
  have hmult : ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → G.edgeMultiplicity u v = 2 := fun u _ v _ huv ↦ by
    rw [Graph.edgeMultiplicity_def, Graph.linkEdgeSet_def,
      show {e : Fin 3 × Fin 2 | G.IsLink e u v} =
        (↑(Finset.univ.filter fun e : Fin 3 × Fin 2 ↦ u ≠ v ∧ u ≠ e.1 ∧ v ≠ e.1) :
          Set (Fin 3 × Fin 2)) by ext e; simp [G], Set.ncard_coe_finset]
    fin_cases u <;> fin_cases v <;> first | exact (huv rfl).elim | decide
  have hdeg : ∀ v ∈ V(G), G.degree v = 4 := fun v _ ↦ by
    rw [Graph.degree_eq_incidenceCount]; exact Graph.fatTriangle_incidenceCount v
  have htree_real : (G.spanningTreeCount : ℝ) = 12 := by
    rw [← Graph.det_reducedLaplacian_one G ⟨0, hmem 0⟩, reducedLaplacian_det_fin3 G hmem,
      hdeg 1 (hmem 1), hdeg 2 (hmem 2), hmult 1 (hmem 1) 2 (hmem 2) (by decide)]
    norm_num
  have htree : G.spanningTreeCount = 12 := by exact_mod_cast htree_real
  have hprod : (∏ v : V(G), ((G.maxMultiplicity : ℝ) + (G.degree v.1 : ℝ))) = 216 := by
    have hterm : ∀ v : V(G), (G.maxMultiplicity : ℝ) + (G.degree v.1 : ℝ) = 6 := fun v ↦ by
      rw [hΔ, hdeg v.1 v.2]; norm_num
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, hcard]; norm_num
  have hbound :
      (∏ v : V(G), ((G.maxMultiplicity : ℝ) + (G.degree v.1 : ℝ))) /
        ((G.maxMultiplicity : ℝ) * (Fintype.card V(G) : ℝ) ^ 2) = 12 := by
    rw [hprod, hΔ, hcard]; norm_num
  exact ⟨hΔ, hmult, hdeg, htree, hbound, by rw [htree_real, hbound]⟩

/-- Concrete strict-inequality witness on `Fin 3`: the loopless multigraph on `Fin 3` with edge
multiplicities `(0, 1) ↦ 2`, `(0, 2) ↦ 1`, `(1, 2) ↦ 1` has `Δ = 2`, degrees `3, 3, 2`, `5`
spanning trees, degree upper bound `50 / 9 = 100 / 18`, and satisfies `5 < 50 / 9`. -/
theorem nonuniform_multigraph_fin3_strict_witness :
    let G : Graph (Fin 3) (Fin 4) :=
      { vertexSet := Set.univ
        edgeSet := Set.univ
        IsLink e x y :=
          (e.1 < 2 ∧ s(x, y) = s(0, 1)) ∨ (e.1 = 2 ∧ s(x, y) = s(0, 2)) ∨
            (e.1 = 3 ∧ s(x, y) = s(1, 2))
        isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ by simpa [Sym2.eq_swap] using h⟩
        eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦ by
          rcases h₁ with ⟨_, h₁⟩ | ⟨_, h₁⟩ | ⟨_, h₁⟩ <;>
            rcases h₂ with ⟨_, h₂⟩ | ⟨_, h₂⟩ | ⟨_, h₂⟩ <;> try omega
          all_goals rcases Sym2.eq_iff.mp (h₁.trans h₂.symm) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
        edge_mem_iff_exists_isLink := fun e ↦ ⟨fun _ ↦ by
          by_cases h0 : e.1 < 2
          · exact ⟨0, 1, Or.inl ⟨h0, rfl⟩⟩
          · by_cases h2 : e.1 = 2
            · exact ⟨0, 2, Or.inr (Or.inl ⟨h2, rfl⟩)⟩
            · exact ⟨1, 2, Or.inr (Or.inr ⟨by omega, rfl⟩)⟩, fun _ ↦ Set.mem_univ _⟩
        left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
    let _ : G.Loopless := ⟨fun _ x h ↦ by
      rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩
    G.maxMultiplicity = 2 ∧ G.edgeMultiplicity 0 1 = 2 ∧ G.edgeMultiplicity 0 2 = 1 ∧
      G.edgeMultiplicity 1 2 = 1 ∧ G.degree 0 = 3 ∧ G.degree 1 = 3 ∧ G.degree 2 = 2 ∧
      G.spanningTreeCount = 5 ∧
      (∏ v : V(G), ((G.maxMultiplicity : ℝ) + (G.degree v.1 : ℝ))) /
        ((G.maxMultiplicity : ℝ) * (Fintype.card V(G) : ℝ) ^ 2) = 50 / 9 ∧
      (G.spanningTreeCount : ℝ) <
        (∏ v : V(G), ((G.maxMultiplicity : ℝ) + (G.degree v.1 : ℝ))) /
          ((G.maxMultiplicity : ℝ) * (Fintype.card V(G) : ℝ) ^ 2) := by
  intro G _
  have hlink : ∀ e : Fin 4, ∀ u v : Fin 3, G.IsLink e u v ↔
      ((e.1 < 2 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
       (e.1 = 2 ∧ ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0))) ∨
       (e.1 = 3 ∧ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))) := fun e u v ↦ by
    change (_ ∨ _ ∨ _) ↔ _; simp only [Sym2.eq_iff]
  have hmult : ∀ u v : Fin 3, G.edgeMultiplicity u v = (Finset.univ.filter fun e : Fin 4 ↦
      (e.1 < 2 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
      (e.1 = 2 ∧ ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0))) ∨
      (e.1 = 3 ∧ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))).card := fun u v ↦ by
    rw [Graph.edgeMultiplicity_def, Graph.linkEdgeSet_def,
      show {e : Fin 4 | G.IsLink e u v} = (↑(Finset.univ.filter fun e : Fin 4 ↦
        (e.1 < 2 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
        (e.1 = 2 ∧ ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0))) ∨
        (e.1 = 3 ∧ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))) : Set (Fin 4)) by ext e; simp [hlink],
      Set.ncard_coe_finset]
  have hm01 : G.edgeMultiplicity 0 1 = 2 := by rw [hmult]; decide
  have hm02 : G.edgeMultiplicity 0 2 = 1 := by rw [hmult]; decide
  have hm12 : G.edgeMultiplicity 1 2 = 1 := by rw [hmult]; decide
  have hΔ : G.maxMultiplicity = 2 :=
    le_antisymm (G.maxMultiplicity_le_iff.mpr fun u _ v _ ↦ by
      rw [hmult]; fin_cases u <;> fin_cases v <;> decide)
      (hm01.symm.le.trans (G.edgeMultiplicity_le_maxMultiplicity 0 1))
  have hdeg_calc : ∀ u : Fin 3, G.degree u = (Finset.univ.filter fun e : Fin 4 ↦
      (e.1 < 2 ∧ (u = 0 ∨ u = 1)) ∨ (e.1 = 2 ∧ (u = 0 ∨ u = 2)) ∨
      (e.1 = 3 ∧ (u = 1 ∨ u = 2))).card := fun u ↦ by
    rw [Graph.degree_eq_incidenceCount, Graph.incidenceCount_def, Graph.incidenceSet,
      show {e : Fin 4 | G.Inc e u} = (↑(Finset.univ.filter fun e : Fin 4 ↦
        (e.1 < 2 ∧ (u = 0 ∨ u = 1)) ∨ (e.1 = 2 ∧ (u = 0 ∨ u = 2)) ∨
        (e.1 = 3 ∧ (u = 1 ∨ u = 2))) : Set (Fin 4)) by
          ext e; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and, Graph.Inc, hlink]
          constructor
          · rintro ⟨v, ⟨h, hu⟩ | ⟨h, hu⟩ | ⟨h, hu⟩⟩
            · exact Or.inl ⟨h, by rcases hu with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp⟩
            · exact Or.inr (Or.inl ⟨h, by rcases hu with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp⟩)
            · exact Or.inr (Or.inr ⟨h, by rcases hu with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp⟩)
          · rintro (⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩ | ⟨h, rfl | rfl⟩)
            · exact ⟨1, Or.inl ⟨h, Or.inl ⟨rfl, rfl⟩⟩⟩
            · exact ⟨0, Or.inl ⟨h, Or.inr ⟨rfl, rfl⟩⟩⟩
            · exact ⟨2, Or.inr (Or.inl ⟨h, Or.inl ⟨rfl, rfl⟩⟩)⟩
            · exact ⟨0, Or.inr (Or.inl ⟨h, Or.inr ⟨rfl, rfl⟩⟩)⟩
            · exact ⟨2, Or.inr (Or.inr ⟨h, Or.inl ⟨rfl, rfl⟩⟩)⟩
            · exact ⟨1, Or.inr (Or.inr ⟨h, Or.inr ⟨rfl, rfl⟩⟩)⟩, Set.ncard_coe_finset]
  have hd0 : G.degree 0 = 3 := by rw [hdeg_calc]; decide
  have hd1 : G.degree 1 = 3 := by rw [hdeg_calc]; decide
  have hd2 : G.degree 2 = 2 := by rw [hdeg_calc]; decide
  have hcard : Fintype.card V(G) = 3 := by
    calc Fintype.card V(G) = Fintype.card (Fin 3) := Fintype.card_congr (Equiv.Set.univ (Fin 3))
      _ = 3 := Fintype.card_fin 3
  have htree_real : (G.spanningTreeCount : ℝ) = 5 := by
    rw [← Graph.det_reducedLaplacian_one G ⟨0, Set.mem_univ _⟩,
      reducedLaplacian_det_fin3 G (fun _ ↦ Set.mem_univ _), hd1, hd2, hm12]; norm_num
  have htree : G.spanningTreeCount = 5 := by exact_mod_cast htree_real
  have hprod : (∏ v : V(G), ((G.maxMultiplicity : ℝ) + (G.degree v.1 : ℝ))) = 100 := by
    rw [← Equiv.prod_comp (Equiv.Set.univ (Fin 3)).symm
      (fun v : V(G) ↦ (G.maxMultiplicity : ℝ) + (G.degree v.1 : ℝ))]
    change (∏ i : Fin 3, ((G.maxMultiplicity : ℝ) + (G.degree i : ℝ))) = 100
    rw [Fin.prod_univ_three, hΔ, hd0, hd1, hd2]; norm_num
  have hbound :
      (∏ v : V(G), ((G.maxMultiplicity : ℝ) + (G.degree v.1 : ℝ))) /
        ((G.maxMultiplicity : ℝ) * (Fintype.card V(G) : ℝ) ^ 2) = 50 / 9 := by
    rw [hprod, hΔ, hcard]; norm_num
  exact ⟨hΔ, hm01, hm02, hm12, hd0, hd1, hd2, htree, hbound, by rw [htree_real, hbound]; norm_num⟩

end Papers.arxiv_2103_00310
