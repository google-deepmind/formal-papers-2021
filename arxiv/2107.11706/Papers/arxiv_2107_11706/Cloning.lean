module
/- Source paper attribution (adapted work):
   Adapted from Noam Benson-Tilsen, Samuel Brock, Brandon Faunce, Monish Kumar, Noah Dokko Stein,
   and Joshua Zelinsky, "Total Difference Chromatic Numbers of Regular Infinite Graphs" ("Total
   Difference Labeling of Regular Infinite Graphs"), arXiv:2107.11706v3 (arXiv:2107.11706),
   https://arxiv.org/abs/2107.11706 (DOI: 10.2140/involve.2023.16.765).
   Copyright © 2021 the authors. Licensed under Creative Commons Attribution 4.0 International
   (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties; see
   Section 5 Disclaimer of Warranties). This Lean 4 file is an AI-generated formalization adapted
   from the source paper with modifications; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2107_11706.BoundedDegreeInfinite
public import Papers.arxiv_2107_11706.ElementaryFamilies
public import Papers.arxiv_2107_11706.PlanarLattices

import Mathlib.Tactic.FinCases

/-!
# Graph Cloning, Hypercube Upper Bounds, and Lattice, Path, and Star Clones

This module develops graph cloning $\mathrm{cl}(G) := G \mathbin{\square} K_2$ and its total
difference chromatic number bounds from Section 4 ("Cloning and hypercubes") of
`arXiv:2107.11706v3` under standard Lean axioms (exact small hypercubes $Q_0, \dots, Q_5$ live in
`Papers.arxiv_2107_11706.SmallHypercubes` and `HypercubeFive`, complete/Petersen/random-graph
clones live in `CloneFamilies`, and general Cartesian products live in `CartesianProducts` and
`ProductQuestions`):

1. **Graph cloning and hypercubes**: `cloneGraph`, `embedLeftCloneGraph`,
   `totalDiffChromaticNumber_le_cloneGraph`, `hypercubeGraphSuccIsoClone`, `cloneLabeling`,
   `totalDiffChromaticNumber_cloneGraph_le` (Lemma 14), `totalDiffChromaticNumber_cloneGraph_bot` /
   `_bot_unit`, and `totalDiffChromaticNumber_hypercubeGraph_le` (Lemma 15).
2. **Slackness remarks on $\Omega_S$, paths $P_n$, and stars $K_{1, m}$**:
   `embedCloneGridGraphZ2ToIntLatticeThree`, `totalDiffChromaticNumber_cloneGraph_gridGraphZ2_le`
   ($\chi_{td}(\mathrm{cl}(\Omega_S)) \le 13 < 17$), path-clone embedding
   `embedClonePathGraphToGridGraphZ2`, `cloneGraph_pathGraph_two_iso_cycleGraph_four`,
   `not_iso_cycleGraph_cloneGraph_pathGraph` (refuting $\mathrm{cl}(P_n) \simeq C_{2n}$ for
   $n \ge 3$), `totalDiffChromaticNumber_cloneGraph_pathGraph_lt` ($n \ge 2$), and
   `starCloneLabeling` / `totalDiffChromaticNumber_cloneGraph_optionStarGraph_lt` ($m \ge 1$).

## Source correspondence

Corresponds to Section 4 ("Cloning and hypercubes", lines 1138–1177) of `arXiv:2107.11706v3`
(`main.tex`):
- Lines 1139–1149: `cloneGraph`, `embedLeftCloneGraph`, `hypercubeGraphSuccIsoClone`.
- Lemma 14 (`\label{cloning lemma}`, lines 1154–1165): `cloneLabeling`,
  `IsTotalDiffVertexLabeling.cloneLabeling`, `totalDiffChromaticNumber_cloneGraph_le`.
- Lemma 15 (`\label{Hypercube bound}`, line 1170): `totalDiffChromaticNumber_hypercubeGraph_le`.
- Line 1174: `embedCloneGridGraphZ2ToIntLatticeThree`,
  `totalDiffChromaticNumber_cloneGraph_gridGraphZ2_le`,
  `totalDiffChromaticNumber_cloneGraph_gridGraphZ2_lt`.
- Line 1176–1177: `totalDiffChromaticNumber_cloneGraph_bot`,
  `totalDiffChromaticNumber_cloneGraph_bot_unit`, `embedClonePathGraphToGridGraphZ2`,
  `cloneGraph_pathGraph_two_iso_cycleGraph_four`, `not_iso_cycleGraph_cloneGraph_pathGraph`,
  `totalDiffChromaticNumber_cloneGraph_pathGraph_lt`, `starCloneLabeling`,
  `totalDiffChromaticNumber_cloneGraph_optionStarGraph_le`,
  `totalDiffChromaticNumber_cloneGraph_optionStarGraph_lt`,
  `totalDiffChromaticNumber_cloneGraph_completeBipartiteGraph_unit_fin_lt`.

## Formalization Notes

- **Spoke-double and cross-layer staircase bounds in Lemma 14 (lines 1160 & 1164)**: On line
  1160, $f(g_i) + \chi_{td}(G) + 1 < 2 \chi_{td}(G)$ can occur for $\chi_{td}(G) \ge 3$, though
  spoke doubles remain impossible since $f(g_i) + k + 1 = 2 f(g_i)$ forces $f(g_i) = k + 1 > k$.
  On line 1164, cross-layer staircases fail because the cross-layer jump exceeds $k - 1$.
- **Clone of a path graph (line 1176)**: Line 1176 states that the clone of a path graph is a
  cycle graph. This holds for $P_2$ (`cloneGraph_pathGraph_two_iso_cycleGraph_four`), whereas for
  every $n \ge 3$ the ladder graph $\mathrm{cl}(P_n)$ has an internal vertex of degree $3$ and is
  never isomorphic to any cycle graph `cycleGraph m` (`not_iso_cycleGraph_cloneGraph_pathGraph`).
  Nevertheless, $\chi_{td}(\mathrm{cl}(P_n)) < 2 \chi_{td}(P_n) + 1$ holds for all $n \ge 2$
  (`totalDiffChromaticNumber_cloneGraph_pathGraph_lt`, with $\chi_{td}(\mathrm{cl}(P_3)) \le 5$).
- **Star-clone result omission (line 1177)**: Line 1177 announces "The next two results show that
  this bound is not best possible for complete graphs and star graphs", followed formally only by
  Proposition 16 for $K_n$ (`CloneFamilies`);
  `totalDiffChromaticNumber_cloneGraph_optionStarGraph_lt` formalizes the announced strict
  inequality for all stars $K_{1, m}$ ($m \ge 1$).
-/

public section

namespace Papers.arxiv_2107_11706

open SimpleGraph

/-! ### 1. Graph Cloning and Hypercube Product Structure -/

section CloneDef
variable {V : Type*}

/-- The *clone* $\mathrm{cl}(G) := G \mathbin{\square} K_2$ of `G` on `V × Bool`. -/
def cloneGraph (G : SimpleGraph V) : SimpleGraph (V × Bool) := G □ (⊤ : SimpleGraph Bool)

/-- Definitional expansion of `cloneGraph`. -/
lemma cloneGraph_def (G : SimpleGraph V) : cloneGraph G = G □ (⊤ : SimpleGraph Bool) := by
  rw [cloneGraph]

/-- Adjacency characterization of `cloneGraph G`. -/
@[simp, grind =]
theorem cloneGraph_adj (G : SimpleGraph V) (p q : V × Bool) :
    (cloneGraph G).Adj p q ↔ (p.2 = q.2 ∧ G.Adj p.1 q.1) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2) := by
  rw [cloneGraph_def]; simp only [boxProd_adj, top_adj]; tauto

/-- Decidable adjacency instance for `cloneGraph G`. -/
instance instDecidableRelCloneGraphAdj (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] :
    DecidableRel (cloneGraph G).Adj :=
  fun p q ↦ decidable_of_iff ((p.2 = q.2 ∧ G.Adj p.1 q.1) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2))
    (cloneGraph_adj G p q).symm

/-- Canonical induced graph embedding `v ↦ (v, false)` of `G` into `cloneGraph G`. -/
def embedLeftCloneGraph (G : SimpleGraph V) : G ↪g cloneGraph G where
  toFun v := (v, false)
  inj' _ _ h := (Prod.ext_iff.mp h).1
  map_rel_iff' := by
    intro a b; change (cloneGraph G).Adj (a, false) (b, false) ↔ _; simp

@[simp, grind =]
theorem embedLeftCloneGraph_apply (G : SimpleGraph V) (v : V) :
    embedLeftCloneGraph G v = (v, false) := by
  rw [embedLeftCloneGraph]; rfl

/-- Every simple graph satisfies
`totalDiffChromaticNumber G ≤ totalDiffChromaticNumber (cloneGraph G)`. -/
theorem totalDiffChromaticNumber_le_cloneGraph (G : SimpleGraph V) :
    totalDiffChromaticNumber G ≤ totalDiffChromaticNumber (cloneGraph G) :=
  totalDiffChromaticNumber_le_of_embedding (embedLeftCloneGraph G)

/-- Hypercube successor decomposition `hypercubeGraph (d + 1) ≃g cloneGraph (hypercubeGraph d)`.
-/
def hypercubeGraphSuccIsoClone (d : ℕ) :
    hypercubeGraph (d + 1) ≃g cloneGraph (hypercubeGraph d) where
  toFun x :=
    ((hypercubeGraphAddIsoBoxProd d 1 x).1,
      hammingGraphUniqueIsoTop (Fin 1) Bool (hypercubeGraphAddIsoBoxProd d 1 x).2)
  invFun p :=
    (hypercubeGraphAddIsoBoxProd d 1).symm
      (p.1, (hammingGraphUniqueIsoTop (Fin 1) Bool).symm p.2)
  left_inv x := by
    dsimp only; rw [RelIso.symm_apply_apply, Prod.mk.eta, RelIso.symm_apply_apply]
  right_inv p := by
    dsimp only; rw [RelIso.apply_symm_apply, RelIso.apply_symm_apply]
  map_rel_iff' {x y} := by
    have he₁ := (hypercubeGraphAddIsoBoxProd d 1).map_rel_iff (a := x) (b := y)
    have he₂ := (hammingGraphUniqueIsoTop (Fin 1) Bool).map_rel_iff
      (a := (hypercubeGraphAddIsoBoxProd d 1 x).2)
      (b := (hypercubeGraphAddIsoBoxProd d 1 y).2)
    change (cloneGraph (hypercubeGraph d)).Adj
        ((hypercubeGraphAddIsoBoxProd d 1 x).1,
          hammingGraphUniqueIsoTop (Fin 1) Bool (hypercubeGraphAddIsoBoxProd d 1 x).2)
        ((hypercubeGraphAddIsoBoxProd d 1 y).1,
          hammingGraphUniqueIsoTop (Fin 1) Bool (hypercubeGraphAddIsoBoxProd d 1 y).2) ↔
      (hypercubeGraph (d + 1)).Adj x y
    rw [cloneGraph_adj, ← he₁, boxProd_adj,
      (hammingGraphUniqueIsoTop (Fin 1) Bool).injective.eq_iff]
    rw [top_adj] at he₂
    rw [he₂]
    tauto

@[simp, grind =]
theorem hypercubeGraphSuccIsoClone_apply (d : ℕ) (x : Fin (d + 1) → Bool) :
    hypercubeGraphSuccIsoClone d x =
      (fun i : Fin d ↦ x (Fin.castAdd 1 i), x ⟨d, Nat.lt_succ_self d⟩) := by
  change ((hypercubeGraphAddIsoBoxProd d 1 x).1,
    hammingGraphUniqueIsoTop (Fin 1) Bool (hypercubeGraphAddIsoBoxProd d 1 x).2) = _
  simp [hypercubeGraphAddIsoBoxProd_apply, hammingGraphUniqueIsoTop_apply]; rfl

@[simp, grind =]
theorem hypercubeGraphSuccIsoClone_symm_apply (d : ℕ) (p : (Fin d → Bool) × Bool) :
    (hypercubeGraphSuccIsoClone d).symm p =
      (hypercubeGraphAddIsoBoxProd d 1).symm (p.1, Function.const (Fin 1) p.2) := by
  rw [hypercubeGraphSuccIsoClone]; rfl
end CloneDef

/-! ### 2. Lemma 14 (Cloning Bound), Lone-Vertex Sharpness, and Lemma 15 (Hypercube Bound) -/

section CloningBound
variable {V : Type*}

/-- Vertex labeling of `cloneGraph G` keeping `f` on `false` and shifting by `k + 1` on `true`.
-/
def cloneLabeling (k : ℕ) (f : V → ℕ) (p : V × Bool) : ℕ :=
  if p.2 then f p.1 + k + 1 else f p.1

/-- Definitional expansion of `cloneLabeling`. -/
lemma cloneLabeling_def (k : ℕ) (f : V → ℕ) (p : V × Bool) :
    cloneLabeling k f p = if p.2 then f p.1 + k + 1 else f p.1 := by rw [cloneLabeling]

@[simp, grind =]
theorem cloneLabeling_false (k : ℕ) (f : V → ℕ) (v : V) :
    cloneLabeling k f (v, false) = f v := by rw [cloneLabeling_def]; rfl

@[simp, grind =]
theorem cloneLabeling_true (k : ℕ) (f : V → ℕ) (v : V) :
    cloneLabeling k f (v, true) = f v + k + 1 := by rw [cloneLabeling_def]; rfl

/-- If `f` is a proper `k`-total difference vertex labeling of `G`, then `cloneLabeling k f` is a
proper `(2 * k + 1)`-total difference vertex labeling of `cloneGraph G`. -/
theorem IsTotalDiffVertexLabeling.cloneLabeling {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : IsTotalDiffVertexLabeling G k f) :
    IsTotalDiffVertexLabeling (cloneGraph G) (2 * k + 1) (cloneLabeling k f) := by
  obtain ⟨hIcc, hne, hnd, hns, hnst⟩ := isTotalDiffVertexLabeling_iff.mp hf
  have hB : ∀ v, 1 ≤ f v ∧ f v ≤ k := fun v ↦ Set.mem_Icc.mp (hIcc v)
  rw [isTotalDiffVertexLabeling_iff, hasLabelDouble_iff, hasLabelSandwich_iff,
    hasLabelStaircase_iff]
  refine ⟨fun ⟨v, b⟩ ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hv := hB v
    cases b <;> simp only [cloneLabeling_false, cloneLabeling_true, Set.mem_Icc] <;> omega
  · rintro ⟨u, bu⟩ ⟨v, bv⟩ hadj hEq
    have hu := hB u; have hv := hB v; rw [cloneGraph_adj] at hadj
    rcases hadj with ⟨hbeq, hadjG⟩ | ⟨rfl, hbne⟩
    · dsimp at hbeq hadjG; subst hbeq
      cases bu <;> simp only [cloneLabeling_false, cloneLabeling_true] at hEq
      · exact hne hadjG hEq
      · exact hne hadjG (by omega)
    · dsimp at hbne
      cases bu <;> cases bv <;> simp only [cloneLabeling_false, cloneLabeling_true] at hEq <;>
        first | exact hbne rfl | omega
  · rintro ⟨⟨u, bu⟩, ⟨v, bv⟩, hadj, hEq⟩
    have hu := hB u; have hv := hB v; rw [cloneGraph_adj] at hadj
    rcases hadj with ⟨hbeq, hadjG⟩ | ⟨rfl, hbne⟩
    · dsimp at hbeq hadjG; subst hbeq
      cases bu <;> simp only [cloneLabeling_false, cloneLabeling_true] at hEq
      · exact hnd (hasLabelDouble_iff.mpr ⟨u, v, hadjG, hEq⟩)
      · omega
    · dsimp at hbne
      cases bu <;> cases bv <;> simp only [cloneLabeling_false, cloneLabeling_true] at hEq <;>
        omega
  · rintro ⟨⟨u, bu⟩, ⟨v, bv⟩, ⟨w, bw⟩, h1, h2, hne_uw, hEq⟩
    have hu := hB u; have hw := hB w; rw [cloneGraph_adj] at h1 h2
    rcases h1 with ⟨hb1, hg1⟩ | ⟨huv, hb1⟩ <;> rcases h2 with ⟨hb2, hg2⟩ | ⟨hvw, hb2⟩
    · dsimp at hb1 hb2 hg1 hg2; subst hb1; subst hb2
      have hne' : u ≠ w := fun h ↦ hne_uw (by subst h; rfl)
      cases bu <;> simp only [cloneLabeling_false, cloneLabeling_true] at hEq
      · exact hns (hasLabelSandwich_iff.mpr ⟨u, v, w, hg1, hg2, hne', hEq⟩)
      · exact hns (hasLabelSandwich_iff.mpr ⟨u, v, w, hg1, hg2, hne', by omega⟩)
    · dsimp at hb1 hvw hb2; subst hb1; subst hvw
      cases bu <;> cases bw <;> simp only [cloneLabeling_false, cloneLabeling_true] at hEq <;>
        first | exact hb2 rfl | omega
    · dsimp at huv hb1 hb2; subst huv; subst hb2
      cases bu <;> cases bv <;> simp only [cloneLabeling_false, cloneLabeling_true] at hEq <;>
        first | exact hb1 rfl | omega
    · dsimp at huv hvw hb1 hb2; subst huv; subst hvw
      exact hne_uw (Prod.ext rfl (by cases bu <;> cases bv <;> cases bw <;> simp_all))
  · rintro ⟨⟨u, bu⟩, ⟨v, bv⟩, ⟨w, bw⟩, h1, h2, hne_uw, hEq⟩
    have hu := hB u; have hv := hB v; have hw := hB w; rw [cloneGraph_adj] at h1 h2
    rcases h1 with ⟨hb1, hg1⟩ | ⟨huv, hb1⟩ <;> rcases h2 with ⟨hb2, hg2⟩ | ⟨hvw, hb2⟩
    · dsimp at hb1 hb2 hg1 hg2; subst hb1; subst hb2
      have hne' : u ≠ w := fun h ↦ hne_uw (by subst h; rfl)
      cases bu <;> simp only [cloneLabeling_false, cloneLabeling_true] at hEq
      · exact hnst (hasLabelStaircase_iff.mpr ⟨u, v, w, hg1, hg2, hne', hEq⟩)
      · exact hnst (hasLabelStaircase_iff.mpr ⟨u, v, w, hg1, hg2, hne', by omega⟩)
    · dsimp at hb1 hvw hb2; subst hb1; subst hvw
      cases bu <;> cases bw <;> simp only [cloneLabeling_false, cloneLabeling_true] at hEq <;>
        first | exact hb2 rfl | omega
    · dsimp at huv hb1 hb2; subst huv; subst hb2
      cases bu <;> cases bv <;> simp only [cloneLabeling_false, cloneLabeling_true] at hEq <;>
        first | exact hb1 rfl | omega
    · dsimp at huv hvw hb1 hb2; subst huv; subst hvw
      exact hne_uw (Prod.ext rfl (by cases bu <;> cases bv <;> cases bw <;> simp_all))

/-- **Lemma 14**: Cloning at most doubles the total difference chromatic number plus `1`. -/
theorem totalDiffChromaticNumber_cloneGraph_le (G : SimpleGraph V) :
    totalDiffChromaticNumber (cloneGraph G) ≤ 2 * totalDiffChromaticNumber G + 1 := by
  rcases eq_or_ne (totalDiffChromaticNumber G) ⊤ with htop | hne
  · simp [htop]
  · lift totalDiffChromaticNumber G to ℕ using hne with k hk
    obtain ⟨f, hf⟩ :=
      hasTotalDiffLabeling_iff_vertex.mp (totalDiffChromaticNumber_le_coe_iff.mp hk.ge)
    have hle : totalDiffChromaticNumber (cloneGraph G) ≤ ((2 * k + 1 : ℕ) : ℕ∞) :=
      totalDiffChromaticNumber_le_coe_iff.mpr
        (hasTotalDiffLabeling_iff_vertex.mpr ⟨_, hf.cloneLabeling⟩)
    simpa [Nat.cast_add, Nat.cast_mul] using hle

/-- The cloning bound is sharp on a lone vertex: both sides equal `3`. -/
theorem totalDiffChromaticNumber_cloneGraph_bot_unit :
    totalDiffChromaticNumber (cloneGraph (⊥ : SimpleGraph Unit)) =
      2 * totalDiffChromaticNumber (⊥ : SimpleGraph Unit) + 1 := by
  let e : completeGraph (Fin 2) ≃g cloneGraph (⊥ : SimpleGraph Unit) :=
    { toFun := fun i ↦ ((), i == 1)
      invFun := fun p ↦ if p.2 then 1 else 0
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨⟨⟩, b⟩ ↦ by cases b <;> rfl
      map_rel_iff' := fun {i j} ↦ by
        rw [cloneGraph_adj]; fin_cases i <;> fin_cases j <;> decide }
  rw [← totalDiffChromaticNumber_eq_of_iso e, totalDiffChromaticNumber_completeGraph_fin_two,
    totalDiffChromaticNumber_bot]
  norm_num

/-- Sharpness for any nonempty edgeless graph: `χ_td(cl(⊥)) = 3 = 2 * χ_td(⊥) + 1`. -/
theorem totalDiffChromaticNumber_cloneGraph_bot [Nonempty V] :
    totalDiffChromaticNumber (cloneGraph (⊥ : SimpleGraph V)) =
      2 * totalDiffChromaticNumber (⊥ : SimpleGraph V) + 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let emb : cloneGraph (⊥ : SimpleGraph Unit) ↪g cloneGraph (⊥ : SimpleGraph V) :=
    { toFun := fun p ↦ (v₀, p.2)
      inj' := fun ⟨⟨⟩, b₁⟩ ⟨⟨⟩, b₂⟩ h ↦ by simp_all
      map_rel_iff' := fun {p q} ↦ by
        change (cloneGraph (⊥ : SimpleGraph V)).Adj (v₀, p.2) (v₀, q.2) ↔
          (cloneGraph (⊥ : SimpleGraph Unit)).Adj p q
        simp [cloneGraph_adj] }
  have hge : (3 : ℕ∞) ≤ totalDiffChromaticNumber (cloneGraph (⊥ : SimpleGraph V)) := by
    have hunit := totalDiffChromaticNumber_cloneGraph_bot_unit
    rw [totalDiffChromaticNumber_bot] at hunit
    norm_num at hunit
    exact hunit ▸ totalDiffChromaticNumber_le_of_embedding emb
  have hle : totalDiffChromaticNumber (cloneGraph (⊥ : SimpleGraph V)) ≤ 3 :=
    (totalDiffChromaticNumber_cloneGraph_le _).trans_eq
      (by rw [totalDiffChromaticNumber_bot]; norm_num)
  rw [le_antisymm hle hge, totalDiffChromaticNumber_bot]
  norm_num

/-- **Lemma 15**: Every `d`-dimensional hypercube satisfies
`totalDiffChromaticNumber (hypercubeGraph d) ≤ 2 ^ (d + 1) - 1`. -/
theorem totalDiffChromaticNumber_hypercubeGraph_le (d : ℕ) :
    totalDiffChromaticNumber (hypercubeGraph d) ≤ ((2 ^ (d + 1) - 1 : ℕ) : ℕ∞) := by
  induction d with
  | zero => rw [hypercubeGraph_eq_bot_iff.mpr rfl, totalDiffChromaticNumber_bot]; norm_num
  | succ d ih =>
    have hpow : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow (d + 1) 2 (by decide)
    have hpow2 : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by ring
    have hcalc : ((2 * (2 ^ (d + 1) - 1) + 1 : ℕ) : ℕ∞) = ((2 ^ (d + 2) - 1 : ℕ) : ℕ∞) := by
      congr 1; omega
    calc totalDiffChromaticNumber (hypercubeGraph (d + 1))
        = totalDiffChromaticNumber (cloneGraph (hypercubeGraph d)) :=
          totalDiffChromaticNumber_eq_of_iso (hypercubeGraphSuccIsoClone d)
      _ ≤ 2 * totalDiffChromaticNumber (hypercubeGraph d) + 1 :=
          totalDiffChromaticNumber_cloneGraph_le _
      _ ≤ 2 * ((2 ^ (d + 1) - 1 : ℕ) : ℕ∞) + 1 := by gcongr
      _ = ((2 * (2 ^ (d + 1) - 1) + 1 : ℕ) : ℕ∞) := by push_cast; rfl
      _ = ((2 ^ (d + 2) - 1 : ℕ) : ℕ∞) := hcalc
end CloningBound

/-! ### 3. Lattice, Path, and Star Slackness Remarks (Lines 1174 & 1176) -/

section CloneSlackness

/-- Graph embedding of `cloneGraph gridGraphZ2` ($\mathrm{cl}(\Omega_S)$) into the
`3`-dimensional cubic lattice `intLatticeGraph 3` via `((x, y), b) ↦ ![x, y, if b then 1 else 0]`.
-/
def embedCloneGridGraphZ2ToIntLatticeThree :
    cloneGraph Combinatorics.Grid.gridGraphZ2 ↪g intLatticeGraph 3 where
  toFun p := ![p.1.1, p.1.2, if p.2 then 1 else 0]
  inj' := by
    rintro ⟨⟨x₁, y₁⟩, b₁⟩ ⟨⟨x₂, y₂⟩, b₂⟩ hEq
    change ![x₁, y₁, if b₁ then (1 : ℤ) else 0] = ![x₂, y₂, if b₂ then 1 else 0] at hEq
    have h0 : x₁ = x₂ := congrFun hEq 0
    have h1 : y₁ = y₂ := congrFun hEq 1
    have h2 : (if b₁ then (1 : ℤ) else 0) = if b₂ then 1 else 0 := congrFun hEq 2
    cases b₁ <;> cases b₂ <;> simp_all
  map_rel_iff' := by
    rintro ⟨⟨x₁, y₁⟩, b₁⟩ ⟨⟨x₂, y₂⟩, b₂⟩
    change (intLatticeGraph 3).Adj ![x₁, y₁, if b₁ then 1 else 0]
        ![x₂, y₂, if b₂ then 1 else 0] ↔
      (cloneGraph Combinatorics.Grid.gridGraphZ2).Adj ((x₁, y₁), b₁) ((x₂, y₂), b₂)
    simp only [intLatticeGraph_adj, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, cloneGraph_adj,
      Combinatorics.Grid.gridGraphZ2_adj, ← Int.natCast_natAbs]
    cases b₁ <;> cases b₂
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_self, Int.natAbs_zero, Nat.cast_zero,
        add_zero, true_and, ne_eq, not_true_eq_false, and_false, or_false]
      omega
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, Int.reduceNeg, IsUnit.neg_iff,
        isUnit_one, Int.natAbs_of_isUnit, Nat.cast_one, false_and, ne_eq, not_false_eq_true,
        and_true, false_or, Prod.mk.injEq]
      omega
    · simp only [↓reduceIte, Bool.false_eq_true, sub_zero, isUnit_one, Int.natAbs_of_isUnit,
        Nat.cast_one, Bool.true_eq_false, false_and, ne_eq, not_false_eq_true, and_true, false_or,
        Prod.mk.injEq]
      omega
    · simp only [↓reduceIte, sub_self, Int.natAbs_zero, Nat.cast_zero, add_zero, true_and, ne_eq,
        not_true_eq_false, and_false, or_false]
      omega

/-- The clone of the square lattice satisfies `totalDiffChromaticNumber (cloneGraph gridGraphZ2)
≤ 13` via embedding into the cubic lattice `intLatticeGraph 3`. -/
theorem totalDiffChromaticNumber_cloneGraph_gridGraphZ2_le :
    totalDiffChromaticNumber (cloneGraph Combinatorics.Grid.gridGraphZ2) ≤ 13 :=
  (totalDiffChromaticNumber_le_of_embedding embedCloneGridGraphZ2ToIntLatticeThree).trans
    totalDiffChromaticNumber_intLatticeGraph_three_bounds.2

/-- For the square lattice $\Omega_S$, Lemma 14 yields `17`, whereas
`totalDiffChromaticNumber (cloneGraph gridGraphZ2) ≤ 13 < 17 = 2 * χ_td(Ω_S) + 1`. -/
theorem totalDiffChromaticNumber_cloneGraph_gridGraphZ2_lt :
    totalDiffChromaticNumber (cloneGraph Combinatorics.Grid.gridGraphZ2) <
      2 * totalDiffChromaticNumber Combinatorics.Grid.gridGraphZ2 + 1 := by
  rw [totalDiffChromaticNumber_gridGraphZ2]
  exact lt_of_le_of_lt totalDiffChromaticNumber_cloneGraph_gridGraphZ2_le (by decide)

/-- Graph embedding of `cloneGraph (pathGraph n)` into `gridGraphZ2` via
`(i, b) ↦ ((i.1 : ℤ), if b then 1 else 0)`. -/
def embedClonePathGraphToGridGraphZ2 (n : ℕ) :
    cloneGraph (pathGraph n) ↪g Combinatorics.Grid.gridGraphZ2 where
  toFun p := ((p.1.1 : ℤ), if p.2 then 1 else 0)
  inj' := by
    rintro ⟨i, b₁⟩ ⟨j, b₂⟩ hEq
    change ((i.1 : ℤ), if b₁ then (1 : ℤ) else 0) = ((j.1 : ℤ), if b₂ then 1 else 0) at hEq
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨h1, h2⟩ := hEq
    have hi : i = j := Fin.ext (by exact_mod_cast h1)
    cases b₁ <;> cases b₂ <;> simp_all
  map_rel_iff' := by
    rintro ⟨i, b₁⟩ ⟨j, b₂⟩
    change Combinatorics.Grid.gridGraphZ2.Adj ((i.1 : ℤ), if b₁ then 1 else 0)
        ((j.1 : ℤ), if b₂ then 1 else 0) ↔
      (cloneGraph (pathGraph n)).Adj (i, b₁) (j, b₂)
    cases b₁ <;> cases b₂
    · simp only [Bool.false_eq_true, ↓reduceIte, Combinatorics.Grid.gridGraphZ2_adj, sub_self,
        Int.natAbs_zero, add_zero, cloneGraph_adj, true_and, ne_eq, not_true_eq_false, and_false,
        or_false, pathGraph_adj]
      constructor
      · intro h; rcases (show (i.1 : ℤ) - j.1 = 1 ∨ (j.1 : ℤ) - i.1 = 1 by omega) with h' | h' <;>
          [right; left] <;> omega
      · rintro (h | h) <;> omega
    · simp only [Bool.false_eq_true, ↓reduceIte, Combinatorics.Grid.gridGraphZ2_adj, zero_sub,
        Int.reduceNeg, IsUnit.neg_iff, isUnit_one, Int.natAbs_of_isUnit, Nat.add_eq_right,
        Int.natAbs_eq_zero, cloneGraph_adj, false_and, ne_eq, not_false_eq_true, and_true,
        false_or]
      constructor
      · intro h; apply Fin.ext; omega
      · rintro rfl; simp
    · simp only [↓reduceIte, Bool.false_eq_true, Combinatorics.Grid.gridGraphZ2_adj, sub_zero,
        isUnit_one, Int.natAbs_of_isUnit, Nat.add_eq_right, Int.natAbs_eq_zero, cloneGraph_adj,
        Bool.true_eq_false, false_and, ne_eq, not_false_eq_true, and_true, false_or]
      constructor
      · intro h; apply Fin.ext; omega
      · rintro rfl; simp
    · simp only [↓reduceIte, Combinatorics.Grid.gridGraphZ2_adj, sub_self, Int.natAbs_zero,
        add_zero, cloneGraph_adj, true_and, ne_eq, not_true_eq_false, and_false, or_false,
        pathGraph_adj]
      constructor
      · intro h; rcases (show (i.1 : ℤ) - j.1 = 1 ∨ (j.1 : ℤ) - i.1 = 1 by omega) with h' | h' <;>
          [right; left] <;> omega
      · rintro (h | h) <;> omega

/-- Every path-graph clone satisfies `totalDiffChromaticNumber (cloneGraph (pathGraph n)) ≤ 8`. -/
theorem totalDiffChromaticNumber_cloneGraph_pathGraph_le (n : ℕ) :
    totalDiffChromaticNumber (cloneGraph (pathGraph n)) ≤ 8 :=
  (totalDiffChromaticNumber_le_of_embedding (embedClonePathGraphToGridGraphZ2 n)).trans_eq
    totalDiffChromaticNumber_gridGraphZ2

/-- For $n = 2$, $\mathrm{cl}(P_2)$ is isomorphic to the `4`-cycle `cycleGraph 4`. -/
def cloneGraph_pathGraph_two_iso_cycleGraph_four :
    cloneGraph (pathGraph 2) ≃g cycleGraph 4 where
  toFun p := if p.2 then (if p.1 = 0 then 3 else 2) else (if p.1 = 0 then 0 else 1)
  invFun i :=
    if i = 0 then (0, false) else if i = 1 then (1, false) else
      if i = 2 then (1, true) else (0, true)
  left_inv p := by rcases p with ⟨i, b⟩; fin_cases i <;> cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {p q} := by
    rcases p with ⟨i, bi⟩; rcases q with ⟨j, bj⟩
    fin_cases i <;> fin_cases j <;> cases bi <;> cases bj <;> decide

/-- **Erratum check for line 1176**: for every `n ≥ 3` and every `m : ℕ`, `cloneGraph (pathGraph n)`
is not isomorphic to `cycleGraph m` (for `m = 2 * n`, the internal vertex `(⟨1, _⟩, false)` has
degree `3`, whereas every vertex of `cycleGraph m` has degree `2`). -/
theorem not_iso_cycleGraph_cloneGraph_pathGraph {n m : ℕ} (hn : 3 ≤ n) :
    IsEmpty (cloneGraph (pathGraph n) ≃g cycleGraph m) := by
  refine ⟨fun e ↦ ?_⟩
  have hcard : 2 * n = m := by
    have h := Fintype.card_congr e.toEquiv
    simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h
    omega
  have hm3 : 2 < m := by omega
  have : NeZero m := ⟨by omega⟩
  let v₀ : Fin n × Bool := (⟨1, by omega⟩, false)
  let N₀ : Finset (Fin n × Bool) :=
    {(⟨0, by omega⟩, false), (⟨2, by omega⟩, false), (⟨1, by omega⟩, true)}
  have hN₀_card : N₀.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [Fin.ext_iff]
  have hN₀_sub : N₀ ⊆ (cloneGraph (pathGraph n)).neighborFinset v₀ := by
    intro q hq
    rw [mem_neighborFinset, cloneGraph_adj]
    simp only [N₀, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, pathGraph_adj.mpr (Or.inr rfl)⟩
    · exact Or.inl ⟨rfl, pathGraph_adj.mpr (Or.inl rfl)⟩
    · exact Or.inr ⟨rfl, Bool.false_ne_true⟩
  have hdeg3 : 3 ≤ (cloneGraph (pathGraph n)).degree v₀ := by
    rw [← card_neighborFinset_eq_degree, ← hN₀_card]
    exact Finset.card_le_card hN₀_sub
  have hdeg_e : (cycleGraph m).degree (e v₀) = (cloneGraph (pathGraph n)).degree v₀ :=
    e.degree_eq v₀
  have hdeg2 : (cycleGraph m).degree (e v₀) ≤ 2 := by
    rw [← card_neighborFinset_eq_degree]
    have hsub : (cycleGraph m).neighborFinset (e v₀) ⊆ {e v₀ + 1, e v₀ - 1} := by
      intro w hw
      rw [mem_neighborFinset] at hw
      obtain ⟨r, hr⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
      subst hr
      rw [cycleGraph_adj] at hw
      rcases hw with h | h
      · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_)
        calc w = e v₀ - (e v₀ - w) := (sub_sub_cancel _ _).symm
          _ = e v₀ - 1 := by rw [h]
      · refine Finset.mem_insert.mpr (Or.inl ?_)
        calc w = (w - e v₀) + e v₀ := (sub_add_cancel _ _).symm
          _ = 1 + e v₀ := by rw [h]
          _ = e v₀ + 1 := add_comm _ _
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

private def p3CloneWitness (p : Fin 3 × Bool) : ℕ :=
  if p.2 then ![2, 5, 3] p.1 else ![3, 1, 4] p.1

private lemma hasTotalDiffLabeling_clone_p3 :
    HasTotalDiffLabeling (cloneGraph (pathGraph 3)) 5 := by
  rw [hasTotalDiffLabeling_iff_vertex]
  have hIcc : ∀ p : Fin 3 × Bool, 1 ≤ p3CloneWitness p ∧ p3CloneWitness p ≤ 5 := by decide
  have hAdj : ∀ p q : Fin 3 × Bool, (cloneGraph (pathGraph 3)).Adj p q →
      p3CloneWitness p ≠ p3CloneWitness q ∧
        p3CloneWitness p ≠ 2 * p3CloneWitness q ∧
        p3CloneWitness q ≠ 2 * p3CloneWitness p := by decide
  have hTri : ∀ p q r : Fin 3 × Bool, (cloneGraph (pathGraph 3)).Adj p q →
      (cloneGraph (pathGraph 3)).Adj q r → p ≠ r →
      Nat.dist (p3CloneWitness p) (p3CloneWitness q) ≠
        Nat.dist (p3CloneWitness q) (p3CloneWitness r) := by decide
  exact ⟨p3CloneWitness, isTotalDiffVertexLabeling_iff_dist_ne.mpr
    ⟨fun p ↦ Set.mem_Icc.mpr (hIcc p), hAdj, hTri⟩⟩

/-- For every `n ≥ 2`, cloning `pathGraph n` yields strictly less than `2 * χ_td(P_n) + 1`. -/
theorem totalDiffChromaticNumber_cloneGraph_pathGraph_lt {n : ℕ} (hn : 2 ≤ n) :
    totalDiffChromaticNumber (cloneGraph (pathGraph n)) <
      2 * totalDiffChromaticNumber (pathGraph n) + 1 := by
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | hn4
  · rw [totalDiffChromaticNumber_eq_of_iso cloneGraph_pathGraph_two_iso_cycleGraph_four,
      totalDiffChromaticNumber_cycleGraph (by decide), totalDiffChromaticNumber_pathGraph_two]
    decide
  · rw [totalDiffChromaticNumber_pathGraph_three]
    have hle5 : totalDiffChromaticNumber (cloneGraph (pathGraph 3)) ≤ 5 :=
      totalDiffChromaticNumber_le_coe_iff.mpr hasTotalDiffLabeling_clone_p3
    exact lt_of_le_of_lt hle5 (by decide)
  · rw [totalDiffChromaticNumber_pathGraph hn4]
    exact lt_of_le_of_lt (totalDiffChromaticNumber_cloneGraph_pathGraph_le n) (by decide)

end CloneSlackness

/-! ### 4. Star-Graph Clones (`K_{1, m}`) -/

section StarClone

/-- Proper vertex labeling of `cloneGraph (optionStarGraph m)` ($\mathrm{cl}(K_{1, m})$) using
at most `m + 3` labels when `m` is even and `m + 4` labels when `m` is odd. -/
def starCloneLabeling (m : ℕ) (p : Option (Fin m) × Bool) : ℕ :=
  match p with
  | (none, false) => if Even m then m + 3 else m + 4
  | (none, true) => 1
  | (some i, false) => i.1 + 2
  | (some i, true) => i.1 + 3

/-- Definitional expansion of `starCloneLabeling`. -/
lemma starCloneLabeling_def (m : ℕ) (p : Option (Fin m) × Bool) :
    starCloneLabeling m p =
      match p with
      | (none, false) => if Even m then m + 3 else m + 4
      | (none, true) => 1
      | (some i, false) => i.1 + 2
      | (some i, true) => i.1 + 3 := by
  rw [starCloneLabeling.eq_def]; rfl

@[simp, grind =]
theorem starCloneLabeling_false_none (m : ℕ) :
    starCloneLabeling m (none, false) = if Even m then m + 3 else m + 4 := by
  rw [starCloneLabeling_def]

@[simp, grind =]
theorem starCloneLabeling_true_none (m : ℕ) :
    starCloneLabeling m (none, true) = 1 := by
  rw [starCloneLabeling_def]

@[simp, grind =]
theorem starCloneLabeling_false_some (m : ℕ) (i : Fin m) :
    starCloneLabeling m (some i, false) = i.1 + 2 := by
  rw [starCloneLabeling_def]

@[simp, grind =]
theorem starCloneLabeling_true_some (m : ℕ) (i : Fin m) :
    starCloneLabeling m (some i, true) = i.1 + 3 := by
  rw [starCloneLabeling_def]

/-- `starCloneLabeling m` is a proper `(if Even m then m + 3 else m + 4)`-total difference vertex
labeling of `cloneGraph (optionStarGraph m)` for every `m : ℕ`. -/
theorem isTotalDiffVertexLabeling_starCloneLabeling (m : ℕ) :
    IsTotalDiffVertexLabeling (cloneGraph (optionStarGraph m))
      (if Even m then m + 3 else m + 4) (starCloneLabeling m) := by
  set c₀ := if Even m then m + 3 else m + 4
  have hc_pos : m + 3 ≤ c₀ := by dsimp [c₀]; split_ifs <;> omega
  have hc_odd : c₀ % 2 = 1 := by
    dsimp [c₀]; by_cases hm : Even m <;> simp only [hm, ↓reduceIte]
    · obtain ⟨r, rfl⟩ := hm; omega
    · obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp hm; omega
  rw [isTotalDiffVertexLabeling_iff, hasLabelDouble_iff, hasLabelSandwich_iff,
    hasLabelStaircase_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_ | i, _ | _⟩ <;> simp only [Set.mem_Icc, starCloneLabeling_false_none,
      starCloneLabeling_true_none, starCloneLabeling_false_some, starCloneLabeling_true_some]
    · exact ⟨by omega, le_rfl⟩
    · exact ⟨le_rfl, by omega⟩
    · have := i.isLt; omega
    · have := i.isLt; omega
  · rintro ⟨u, bu⟩ ⟨v, bv⟩ hadj hEq
    rw [cloneGraph_adj] at hadj
    rcases hadj with ⟨hb, hG⟩ | ⟨rfl, hne_b⟩
    · dsimp at hb hG; subst hb
      rcases (optionStarGraph_adj m u v).mp hG with ⟨rfl, hv⟩ | ⟨hu, rfl⟩
      · obtain ⟨j, rfl⟩ := Option.isSome_iff_exists.mp hv
        have := j.isLt
        cases bu <;> simp only [starCloneLabeling_false_none, starCloneLabeling_false_some,
          starCloneLabeling_true_none, starCloneLabeling_true_some] at hEq <;> omega
      · obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.mp hu
        have := i.isLt
        cases bu <;> simp only [starCloneLabeling_false_none, starCloneLabeling_false_some,
          starCloneLabeling_true_none, starCloneLabeling_true_some] at hEq <;> omega
    · dsimp at hne_b
      rcases u with _ | i <;> cases bu <;> cases bv <;>
        simp only [starCloneLabeling_false_none, starCloneLabeling_false_some,
          starCloneLabeling_true_none, starCloneLabeling_true_some] at hEq <;>
        first | exact hne_b rfl | omega
  · rintro ⟨⟨u, bu⟩, ⟨v, bv⟩, hadj, hEq⟩
    rw [cloneGraph_adj] at hadj
    rcases hadj with ⟨hb, hG⟩ | ⟨rfl, hne_b⟩
    · dsimp at hb hG; subst hb
      rcases (optionStarGraph_adj m u v).mp hG with ⟨rfl, hv⟩ | ⟨hu, rfl⟩
      · obtain ⟨j, rfl⟩ := Option.isSome_iff_exists.mp hv
        have := j.isLt
        cases bu <;> simp only [starCloneLabeling_false_none, starCloneLabeling_false_some,
          starCloneLabeling_true_none, starCloneLabeling_true_some] at hEq <;> omega
      · obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.mp hu
        have := i.isLt
        cases bu <;> simp only [starCloneLabeling_false_none, starCloneLabeling_false_some,
          starCloneLabeling_true_none, starCloneLabeling_true_some] at hEq <;> omega
    · dsimp at hne_b
      rcases u with _ | i <;> cases bu <;> cases bv <;>
        simp only [starCloneLabeling_false_none, starCloneLabeling_false_some,
          starCloneLabeling_true_none, starCloneLabeling_true_some] at hEq <;>
        first | exact hne_b rfl | omega
  · rintro ⟨⟨u, bu⟩, ⟨v, bv⟩, ⟨w, bw⟩, h1, h2, hne_uw, hEq⟩
    rw [cloneGraph_adj] at h1 h2
    rcases h1 with ⟨hb1, hg1⟩ | ⟨hu1, hb1⟩ <;> rcases h2 with ⟨hb2, hg2⟩ | ⟨hv2, hb2⟩
    · dsimp at hb1 hg1 hb2 hg2; subst hb1; subst hb2
      rcases (optionStarGraph_adj m u v).mp hg1 with ⟨rfl, hv⟩ | ⟨hu, rfl⟩ <;>
        rcases (optionStarGraph_adj m _ w).mp hg2 with ⟨hvw, hw⟩ | ⟨hv', rfl⟩
      · simp [hvw] at hv
      · exact hne_uw rfl
      · obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.mp hu
        obtain ⟨j, rfl⟩ := Option.isSome_iff_exists.mp hw
        have hij : i.1 ≠ j.1 := fun h ↦ hne_uw (congrArg (·, bu) (congrArg some (Fin.ext h)))
        cases bu <;> simp only [starCloneLabeling_false_some,
          starCloneLabeling_true_some] at hEq <;> omega
      · simp at hv'
    · dsimp at hb1 hg1 hv2 hb2; subst hb1; subst hv2
      rcases (optionStarGraph_adj m u v).mp hg1 with ⟨rfl, hv⟩ | ⟨hu, rfl⟩
      · obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.mp hv
        have := i.isLt
        cases bu <;> cases bw <;>
          simp only [starCloneLabeling_false_none, starCloneLabeling_false_some,
            starCloneLabeling_true_none, starCloneLabeling_true_some] at hEq <;>
          first | exact hb2 rfl | omega
      · obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.mp hu
        have := i.isLt
        cases bu <;> cases bw <;>
          simp only [starCloneLabeling_false_none, starCloneLabeling_false_some,
            starCloneLabeling_true_none, starCloneLabeling_true_some] at hEq <;>
          first | exact hb2 rfl | omega
    · dsimp at hu1 hb1 hb2 hg2; subst hu1; subst hb2
      rcases (optionStarGraph_adj m _ w).mp hg2 with ⟨rfl, hw⟩ | ⟨hv, rfl⟩
      · obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.mp hw
        have := i.isLt
        cases bu <;> cases bv <;>
          simp only [starCloneLabeling_false_none, starCloneLabeling_false_some,
            starCloneLabeling_true_none, starCloneLabeling_true_some] at hEq <;>
          first | exact hb1 rfl | omega
      · obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.mp hv
        have := i.isLt
        cases bu <;> cases bv <;>
          simp only [starCloneLabeling_false_none, starCloneLabeling_false_some,
            starCloneLabeling_true_none, starCloneLabeling_true_some] at hEq <;>
          first | exact hb1 rfl | omega
    · dsimp at hu1 hb1 hv2 hb2; subst hu1; subst hv2
      exact hne_uw (Prod.ext rfl (by cases bu <;> cases bv <;> cases bw <;> simp_all))
  · rintro ⟨⟨u, bu⟩, ⟨v, bv⟩, ⟨w, bw⟩, h1, h2, hne_uw, hEq⟩
    rw [cloneGraph_adj] at h1 h2
    rcases h1 with ⟨hb1, hg1⟩ | ⟨hu1, hb1⟩ <;> rcases h2 with ⟨hb2, hg2⟩ | ⟨hv2, hb2⟩
    · dsimp at hb1 hg1 hb2 hg2; subst hb1; subst hb2
      rcases (optionStarGraph_adj m u v).mp hg1 with ⟨rfl, hv⟩ | ⟨hu, rfl⟩ <;>
        rcases (optionStarGraph_adj m _ w).mp hg2 with ⟨hvw, hw⟩ | ⟨hv', rfl⟩
      · simp [hvw] at hv
      · exact hne_uw rfl
      · obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.mp hu
        obtain ⟨j, rfl⟩ := Option.isSome_iff_exists.mp hw
        have hij : i.1 ≠ j.1 := fun h ↦ hne_uw (congrArg (·, bu) (congrArg some (Fin.ext h)))
        have hi := i.isLt; have hj := j.isLt
        cases bu <;> simp only [starCloneLabeling_false_none, starCloneLabeling_false_some,
          starCloneLabeling_true_none, starCloneLabeling_true_some] at hEq <;> omega
      · simp at hv'
    · dsimp at hb1 hg1 hv2 hb2; subst hb1; subst hv2
      rcases (optionStarGraph_adj m u v).mp hg1 with ⟨rfl, hv⟩ | ⟨hu, rfl⟩
      · obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.mp hv
        have := i.isLt
        cases bu <;> cases bw <;>
          simp only [starCloneLabeling_false_none, starCloneLabeling_false_some,
            starCloneLabeling_true_none, starCloneLabeling_true_some] at hEq <;>
          first | exact hb2 rfl | omega
      · obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.mp hu
        have := i.isLt
        cases bu <;> cases bw <;>
          simp only [starCloneLabeling_false_none, starCloneLabeling_false_some,
            starCloneLabeling_true_none, starCloneLabeling_true_some] at hEq <;>
          first | exact hb2 rfl | omega
    · dsimp at hu1 hb1 hb2 hg2; subst hu1; subst hb2
      rcases (optionStarGraph_adj m _ w).mp hg2 with ⟨rfl, hw⟩ | ⟨hv, rfl⟩
      · obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.mp hw
        have := i.isLt
        cases bu <;> cases bv <;>
          simp only [starCloneLabeling_false_none, starCloneLabeling_false_some,
            starCloneLabeling_true_none, starCloneLabeling_true_some] at hEq <;>
          first | exact hb1 rfl | omega
      · obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.mp hv
        have := i.isLt
        cases bu <;> cases bv <;>
          simp only [starCloneLabeling_false_none, starCloneLabeling_false_some,
            starCloneLabeling_true_none, starCloneLabeling_true_some] at hEq <;>
          first | exact hb1 rfl | omega
    · dsimp at hu1 hb1 hv2 hb2; subst hu1; subst hv2
      exact hne_uw (Prod.ext rfl (by cases bu <;> cases bv <;> cases bw <;> simp_all))

/-- Upper bound `totalDiffChromaticNumber (cloneGraph (optionStarGraph m)) ≤ m + 3` for even `m`
and `≤ m + 4` for odd `m`. -/
theorem totalDiffChromaticNumber_cloneGraph_optionStarGraph_le (m : ℕ) :
    totalDiffChromaticNumber (cloneGraph (optionStarGraph m)) ≤
      ((if Even m then m + 3 else m + 4 : ℕ) : ℕ∞) :=
  totalDiffChromaticNumber_le_coe_iff.mpr
    (hasTotalDiffLabeling_iff_vertex.mpr ⟨_, isTotalDiffVertexLabeling_starCloneLabeling m⟩)

/-- For every `m ≥ 1`, cloning the star graph `optionStarGraph m` (`K_{1, m}`) gives strictly
less than `2 * χ_td(K_{1, m}) + 1`. -/
theorem totalDiffChromaticNumber_cloneGraph_optionStarGraph_lt {m : ℕ} (hm : 1 ≤ m) :
    totalDiffChromaticNumber (cloneGraph (optionStarGraph m)) <
      2 * totalDiffChromaticNumber (optionStarGraph m) + 1 := by
  have hle := totalDiffChromaticNumber_cloneGraph_optionStarGraph_le m
  rw [totalDiffChromaticNumber_optionStarGraph m]
  refine lt_of_le_of_lt hle ?_
  by_cases hev : Even m <;> simp only [hev, ↓reduceIte]
  · exact_mod_cast (by omega : m + 3 < 2 * (m + 1) + 1)
  · exact_mod_cast (by omega : m + 4 < 2 * (m + 2) + 1)

/-- For every `m ≥ 1`, cloning `completeBipartiteGraph Unit (Fin m)` (`K_{1, m}`) gives
strictly less than `2 * χ_td(K_{1, m}) + 1`. -/
theorem totalDiffChromaticNumber_cloneGraph_completeBipartiteGraph_unit_fin_lt {m : ℕ}
    (hm : 1 ≤ m) :
    totalDiffChromaticNumber (cloneGraph (completeBipartiteGraph Unit (Fin m))) <
      2 * totalDiffChromaticNumber (completeBipartiteGraph Unit (Fin m)) + 1 := by
  let eStar := optionStarGraphIsoCompleteBipartite m
  let iso : cloneGraph (optionStarGraph m) ≃g
      cloneGraph (completeBipartiteGraph Unit (Fin m)) :=
    { toEquiv := eStar.toEquiv.prodCongr (Equiv.refl Bool)
      map_rel_iff' := fun {p q} ↦ by
        simp only [cloneGraph_adj, RelIso.coe_fn_toEquiv, Equiv.prodCongr_apply,
          Prod.map_fst, Prod.map_snd, Equiv.coe_refl, id_eq, RelIso.map_rel_iff,
          eStar.injective.eq_iff] }
  rw [← totalDiffChromaticNumber_eq_of_iso iso,
    ← totalDiffChromaticNumber_eq_of_iso eStar]
  exact totalDiffChromaticNumber_cloneGraph_optionStarGraph_lt hm

end StarClone

end Papers.arxiv_2107_11706

end
