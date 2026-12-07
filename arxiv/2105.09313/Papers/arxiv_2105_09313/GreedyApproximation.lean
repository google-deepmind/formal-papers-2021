module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan K. Mishra, Gautam K. Das,
   "Approximation Algorithms For The Dispersion Problems in a Metric Space", arXiv:2105.09313v2,
   https://arxiv.org/abs/2105.09313v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09313.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# $2c$-Factor Greedy Approximation Algorithm for the $c$-Dispersion Problem

This module formalizes Algorithm 1 (`GreedyDispersionAlgorithm`), Lemmas 3.1–3.3 (`lemma01`,
`lemma02`, `lemma03`), and the $2c$-factor approximation guarantee of Theorem 3.5 from Section 3 of
*Approximation Algorithms For The Dispersion Problems in a Metric Space* (`arXiv:2105.09313`,
`main.tex`:L110–L185), together with the $c = 1$ corollary noted in
Section 5 (`main.tex`:L235).

## Main definitions

- `Papers.arxiv_2105_09313.properlyContainedIn`: points of a finite set `S` properly contained
  in the dispersion ball $B(p)$ of radius `r`, i.e., lying in `Metric.ball p r`.
- `Papers.arxiv_2105_09313.ballsProperlyContaining`: centers `p* ∈ Sstar` whose open dispersion
  ball `Metric.ball p* r` contains `s`.
- `Papers.arxiv_2105_09313.IsGreedyDispersionSeq`: specification of any execution
  $S_{c+1}, \ldots, S_k$ of Algorithm 1 (`GreedyDispersionAlgorithm`, `main.tex`:L113–L127).
- `Papers.arxiv_2105_09313.greedyDispersionSeq` and
  `Papers.arxiv_2105_09313.greedyDispersion`: concrete realization of Algorithm 1 on an arbitrary
  metric space.

## Main results

- `Papers.arxiv_2105_09313.card_properlyContainedIn_le` (Lemma 3.1, `\label{lemma01}`,
  `main.tex`:L133–L139): for any `p`, the ball $B(p)$ properly contains at most `c` points of `S*`.
- `Papers.arxiv_2105_09313.card_ballsProperlyContaining_le` and
  `Papers.arxiv_2105_09313.card_image_ballsProperlyContaining_le` (Lemma 3.2, `\label{lemma02}`,
  `main.tex`:L141–L147): at most `c` balls in $B^*$ properly contain `s`.
- `Papers.arxiv_2105_09313.exists_ball_card_properlyContainedIn_lt` (Lemma 3.3,
  `\label{lemma03}`, `main.tex`:L149–L157): bipartite double-counting existence of `p* ∈ S*` whose
  ball properly contains fewer than `c` points of `M` (generalized by dropping the unused lower
  bound on `cost_c(M)`).
- `Papers.arxiv_2105_09313.exists_ball_sdiff_card_properlyContainedIn_lt`: strengthened form
  guaranteeing `p* ∈ S* \ M`, closing the unstated disjointness requirement in the inductive step
  of Theorem 3.5 (`main.tex`:L177).
- `Papers.arxiv_2105_09313.IsGreedyDispersionSeq.approx_mul`,
  `Papers.arxiv_2105_09313.IsGreedyDispersionSeq.approx_ratio`, and
  `Papers.arxiv_2105_09313.greedyDispersion_approx_ratio` (Theorem 3.5 approximation guarantee,
  `main.tex`:L168–L185): Algorithm 1 outputs a $k$-subset $S_k \subseteq P$ satisfying
  $\mathrm{cost}_c(S^*) / \mathrm{cost}_c(S_k) \le 2c$.
- `Papers.arxiv_2105_09313.greedyDispersion_one_approx_ratio` (Section 5, `main.tex`:L235):
  for $c = 1$, Algorithm 1 achieves a $2$-factor approximation.
-/

public section

namespace Papers.arxiv_2105_09313

section Balls

variable {X : Type*} [PseudoMetricSpace X]

/-- The subset of points of `S` properly contained in the dispersion ball centered at `p` of
radius `r`, i.e., `{q ∈ S | q ∈ Metric.ball p r}` (`main.tex`:L130). -/
noncomputable def properlyContainedIn (S : Finset X) (p : X) (r : ℝ) : Finset X := by
  classical
  exact S.filter (fun q ↦ q ∈ Metric.ball p r)

/-- Membership characterization for `properlyContainedIn`. -/
theorem mem_properlyContainedIn {S : Finset X} {p q : X} {r : ℝ} :
    q ∈ properlyContainedIn S p r ↔ q ∈ S ∧ dist q p < r := by
  classical
  simp only [properlyContainedIn, Finset.mem_filter, Metric.mem_ball]

/-- The centers `p* ∈ Sstar` whose open dispersion ball of radius `r` contains `s`
(`main.tex`:L142). -/
noncomputable def ballsProperlyContaining (Sstar : Finset X) (s : X) (r : ℝ) : Finset X := by
  classical
  exact Sstar.filter (fun p ↦ s ∈ Metric.ball p r)

/-- Membership characterization for `ballsProperlyContaining`. -/
theorem mem_ballsProperlyContaining {Sstar : Finset X} {s p : X} {r : ℝ} :
    p ∈ ballsProperlyContaining Sstar s r ↔ p ∈ Sstar ∧ dist s p < r := by
  classical
  simp only [ballsProperlyContaining, Finset.mem_filter, Metric.mem_ball]

/-- Symmetry between `ballsProperlyContaining` and `properlyContainedIn`: `s ∈ ball p r` iff
`p ∈ ball s r`. -/
theorem ballsProperlyContaining_eq_properlyContainedIn (Sstar : Finset X) (s : X) (r : ℝ) :
    ballsProperlyContaining Sstar s r = properlyContainedIn Sstar s r := by
  ext p
  rw [mem_ballsProperlyContaining, mem_properlyContainedIn, dist_comm]

/-- **Lemma 3.1 (`\label{lemma01}`, `main.tex`:L133–L139)**: for any point `p` and any finite set
`Sstar` (in particular an optimal solution of size `k ≥ c + 1`), the ball `B(p)` of radius
`cost_c(S*) / (2c)` properly contains at most `c` points of `Sstar`. -/
theorem card_properlyContainedIn_le {c : ℕ} (hc : 1 ≤ c) (Sstar : Finset X) (p : X) :
    (properlyContainedIn Sstar p (dispersionBallRadius c Sstar)).card ≤ c := by
  classical
  set r := dispersionBallRadius c Sstar
  by_contra hgt
  push Not at hgt
  have hsub_ge : c + 1 ≤ (properlyContainedIn Sstar p r).card := hgt
  have hne : (properlyContainedIn Sstar p r).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₁, hp₁⟩ := hne
  have hp₁S : p₁ ∈ Sstar := (mem_properlyContainedIn.mp hp₁).1
  have hp₁d : dist p₁ p < r := (mem_properlyContainedIn.mp hp₁).2
  have herase_card : c ≤ ((properlyContainedIn Sstar p r).erase p₁).card := by
    rw [Finset.card_erase_of_mem hp₁]
    omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq herase_card
  have hUS : U ⊆ Sstar := fun q hq ↦
    (mem_properlyContainedIn.mp (Finset.mem_of_mem_erase (hUsub hq))).1
  have hp₁U : p₁ ∉ U := fun h ↦ (Finset.mem_erase.mp (hUsub h)).1 rfl
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hsum_lt : ∑ q ∈ U, dist p₁ q < ∑ _q ∈ U, (2 * r) := by
    refine Finset.sum_lt_sum_of_nonempty hUne fun q hq ↦ ?_
    have hqd : dist q p < r := (mem_properlyContainedIn.mp (Finset.mem_of_mem_erase (hUsub hq))).2
    calc dist p₁ q ≤ dist p₁ p + dist p q := dist_triangle p₁ p q
      _ = dist p₁ p + dist q p := by rw [dist_comm p q]
      _ < r + r := add_lt_add hp₁d hqd
      _ = 2 * r := by ring
  have hsum_const : ∑ _q ∈ U, (2 * r) = dispersionCost c Sstar := by
    rw [Finset.sum_const, hUcard, nsmul_eq_mul]
    exact cast_mul_two_mul_dispersionBallRadius hc Sstar
  have hcost_le : dispersionCost c Sstar ≤ ∑ q ∈ U, dist p₁ q :=
    (dispersionCost_le_pointDispersionCost hp₁S).trans
      (pointDispersionCost_le_sum hUS hp₁U hUcard)
  linarith

/-- **Lemma 3.2 (`\label{lemma02}`, `main.tex`:L141–L147)**: for any point `s`, the number of
centers `p* ∈ Sstar` whose open ball `B(p*)` properly contains `s` is at most `c`. -/
theorem card_ballsProperlyContaining_le {c : ℕ} (hc : 1 ≤ c) (Sstar : Finset X) (s : X) :
    (ballsProperlyContaining Sstar s (dispersionBallRadius c Sstar)).card ≤ c := by
  rw [ballsProperlyContaining_eq_properlyContainedIn]
  exact card_properlyContainedIn_le hc Sstar s

/-- **Lemma 3.2 (set-of-balls form, `\label{lemma02}`, `main.tex`:L141–L147)**: the set `B'` of
distinct open balls `{Metric.ball p* r | p* ∈ S*, s ∈ Metric.ball p* r}` properly containing `s`
has cardinality at most `c`. -/
theorem card_image_ballsProperlyContaining_le {c : ℕ} (hc : 1 ≤ c) (Sstar : Finset X) (s : X)
    [DecidableEq (Set X)] :
    ((ballsProperlyContaining Sstar s (dispersionBallRadius c Sstar)).image
      (fun p ↦ Metric.ball p (dispersionBallRadius c Sstar))).card ≤ c := by
  classical
  exact Finset.card_image_le.trans (card_ballsProperlyContaining_le hc Sstar s)

/-- **Lemma 3.3 (`\label{lemma03}`, `main.tex`:L149–L157)**: for any finite set `M` with
`M.card < Sstar.card`, there exists `p* ∈ Sstar` whose ball `B(p*)` properly contains strictly
fewer than `c` points of `M`. Proved by bipartite double counting as in `main.tex`:L154–L156;
generalizes the paper statement by omitting the unused hypothesis `cost_c(M) ≥ cost_c(S*) / (2c)`.
-/
theorem exists_ball_card_properlyContainedIn_lt {c : ℕ} (hc : 1 ≤ c) {Sstar M : Finset X}
    (hMlt : M.card < Sstar.card) :
    ∃ p ∈ Sstar, (properlyContainedIn M p (dispersionBallRadius c Sstar)).card < c := by
  classical
  set r := dispersionBallRadius c Sstar
  by_contra hall
  push Not at hall
  -- Count the edges of the bipartite graph between `M` and `Sstar` with edge `(u, p)` iff
  -- `dist u p < r` in two ways.
  have hdouble :
      ∑ p ∈ Sstar, (properlyContainedIn M p r).card =
        ∑ u ∈ M, (ballsProperlyContaining Sstar u r).card := by
    have hL :
        ∑ p ∈ Sstar, (properlyContainedIn M p r).card =
          ∑ p ∈ Sstar, ∑ u ∈ M, if dist u p < r then 1 else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
      congr 1
    have hR :
        ∑ u ∈ M, (ballsProperlyContaining Sstar u r).card =
          ∑ u ∈ M, ∑ p ∈ Sstar, if dist u p < r then 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
      congr 1
    rw [hL, hR, Finset.sum_comm]
  have hlow : Sstar.card * c ≤ ∑ p ∈ Sstar, (properlyContainedIn M p r).card := by
    calc Sstar.card * c = ∑ _p ∈ Sstar, c := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ Sstar, (properlyContainedIn M p r).card := Finset.sum_le_sum hall
  have hhigh : ∑ u ∈ M, (ballsProperlyContaining Sstar u r).card ≤ M.card * c := by
    calc ∑ u ∈ M, (ballsProperlyContaining Sstar u r).card
        ≤ ∑ _u ∈ M, c :=
          Finset.sum_le_sum fun u _ ↦ card_ballsProperlyContaining_le hc Sstar u
      _ = M.card * c := by rw [Finset.sum_const, smul_eq_mul]
  have hlt : M.card * c < Sstar.card * c := Nat.mul_lt_mul_of_pos_right hMlt (by omega)
  omega

/-- **Strengthened Lemma 3.3 (disjointness refinement for Theorem 3.5, `main.tex`:L177)**: under
the same hypotheses (`M.card < Sstar.card`, `1 ≤ c`), there exists a point `p* ∈ Sstar`
**outside `M`** (`p* ∉ M`) whose ball `B(p*)` properly contains fewer than `c` points of `M`. This
guarantees that `p*` is a valid new candidate in `P \ S_i` in Algorithm 1. -/
theorem exists_ball_sdiff_card_properlyContainedIn_lt {c : ℕ} (hc : 1 ≤ c) {Sstar M : Finset X}
    (hMlt : M.card < Sstar.card) :
    ∃ p ∈ Sstar, p ∉ M ∧ (properlyContainedIn M p (dispersionBallRadius c Sstar)).card < c := by
  classical
  set r := dispersionBallRadius c Sstar
  set A := Sstar ∩ M
  set B := Sstar \ M
  set C := M \ Sstar
  have hAB : Disjoint A B :=
    Finset.disjoint_left.mpr fun u huA huB ↦ (Finset.mem_sdiff.mp huB).2 (Finset.mem_inter.mp huA).2
  have hAC : Disjoint A C :=
    Finset.disjoint_left.mpr fun u huA huC ↦ (Finset.mem_sdiff.mp huC).2 (Finset.mem_inter.mp huA).1
  have hSstar_eq : A ∪ B = Sstar := by
    rw [Finset.union_comm]; exact Finset.sdiff_union_inter Sstar M
  have hM_eq : A ∪ C = M := by
    rw [Finset.union_comm, show A = M ∩ Sstar from Finset.inter_comm Sstar M]
    exact Finset.sdiff_union_inter M Sstar
  have hCltB : C.card < B.card := by
    have h1 : A.card + B.card = Sstar.card := by
      rw [← Finset.card_union_of_disjoint hAB, hSstar_eq]
    have h2 : A.card + C.card = M.card := by
      rw [← Finset.card_union_of_disjoint hAC, hM_eq]
    omega
  by_contra hall
  push Not at hall
  -- For each `b ∈ B`, partition its open-ball neighbors in `M` into `N_A(b) ⊆ A` and `N_C(b) ⊆ C`,
  -- and let `K(b)` be `{b}` together with all `b' ∈ B` sharing a common neighbor in `C` with `b`.
  let N_A : X → Finset X := fun b ↦ properlyContainedIn A b r
  let N_C : X → Finset X := fun b ↦ properlyContainedIn C b r
  let K : X → Finset X := fun b ↦
    insert b (B.filter fun b' ↦ (N_C b ∩ N_C b').Nonempty)
  -- Step 1: For every `b ∈ B`, `|K(b)| ≤ |N_C(b)|`.
  have hK_le : ∀ b ∈ B, (K b).card ≤ (N_C b).card := by
    intro b hb
    have hbS : b ∈ Sstar := (Finset.mem_sdiff.mp hb).1
    have hbM : b ∉ M := (Finset.mem_sdiff.mp hb).2
    have hdeg_ge : c ≤ (properlyContainedIn M b r).card := hall b hbS hbM
    have hNA_NC : (N_A b).card + (N_C b).card = (properlyContainedIn M b r).card := by
      have hdisj : Disjoint (N_A b) (N_C b) := by
        refine Finset.disjoint_left.mpr fun u huA huC ↦
          Finset.disjoint_left.mp hAC (mem_properlyContainedIn.mp huA).1
            (mem_properlyContainedIn.mp huC).1
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext u
      simp only [Finset.mem_union, mem_properlyContainedIn, ← hM_eq, N_A, N_C]
      tauto
    by_contra hgt
    push Not at hgt
    set T_B := (K b).erase b
    have hTB_card : (N_C b).card ≤ T_B.card := by
      have hbK : b ∈ K b := Finset.mem_insert_self b _
      rw [Finset.card_erase_of_mem hbK]
      omega
    have hdisj_T : Disjoint (N_A b) T_B := by
      refine Finset.disjoint_left.mpr fun u huA huB ↦ ?_
      have huA' : u ∈ A := (mem_properlyContainedIn.mp huA).1
      have huB' : u ∈ B := by
        have h1 := Finset.mem_of_mem_erase huB
        have hne := (Finset.mem_erase.mp huB).1
        exact (Finset.mem_filter.mp ((Finset.mem_insert.mp h1).resolve_left hne)).1
      exact Finset.disjoint_left.mp hAB huA' huB'
    set T := N_A b ∪ T_B
    have hT_card : c ≤ T.card := by
      rw [Finset.card_union_of_disjoint hdisj_T]
      omega
    obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq hT_card
    have hUS : U ⊆ Sstar := by
      intro q hq
      rcases Finset.mem_union.mp (hUT hq) with hqA | hqB
      · exact (Finset.mem_inter.mp (mem_properlyContainedIn.mp hqA).1).1
      · have hne := (Finset.mem_erase.mp hqB).1
        have hqK := Finset.mem_of_mem_erase hqB
        have hqB' := (Finset.mem_filter.mp ((Finset.mem_insert.mp hqK).resolve_left hne)).1
        exact (Finset.mem_sdiff.mp hqB').1
    have hbU : b ∉ U := by
      intro hbU
      rcases Finset.mem_union.mp (hUT hbU) with hbA | hbB
      · exact hbM (Finset.mem_inter.mp (mem_properlyContainedIn.mp hbA).1).2
      · exact (Finset.mem_erase.mp hbB).1 rfl
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hsum_lt : ∑ q ∈ U, dist b q < ∑ _q ∈ U, (2 * r) := by
      refine Finset.sum_lt_sum_of_nonempty hUne fun q hq ↦ ?_
      rcases Finset.mem_union.mp (hUT hq) with hqA | hqB
      · have hqd : dist q b < r := (mem_properlyContainedIn.mp hqA).2
        have hrpos : 0 < r := lt_of_le_of_lt dist_nonneg hqd
        rw [dist_comm]
        linarith
      · have hne := (Finset.mem_erase.mp hqB).1
        have hqK := Finset.mem_of_mem_erase hqB
        have hcommon := (Finset.mem_filter.mp ((Finset.mem_insert.mp hqK).resolve_left hne)).2
        obtain ⟨x, hx⟩ := hcommon
        have hxb : dist x b < r := (mem_properlyContainedIn.mp (Finset.mem_inter.mp hx).1).2
        have hxq : dist x q < r := (mem_properlyContainedIn.mp (Finset.mem_inter.mp hx).2).2
        calc dist b q ≤ dist b x + dist x q := dist_triangle b x q
          _ = dist x b + dist x q := by rw [dist_comm b x]
          _ < r + r := add_lt_add hxb hxq
          _ = 2 * r := by ring
    have hsum_const : ∑ _q ∈ U, (2 * r) = dispersionCost c Sstar := by
      rw [Finset.sum_const, hUcard, nsmul_eq_mul]
      exact cast_mul_two_mul_dispersionBallRadius hc Sstar
    have hcost_le : dispersionCost c Sstar ≤ ∑ q ∈ U, dist b q :=
      (dispersionCost_le_pointDispersionCost hbS).trans
        (pointDispersionCost_le_sum hUS hbU hUcard)
    linarith
  -- Step 2: Pick a maximum-cardinality subset `I ⊆ B` whose `N_C` sets are pairwise disjoint.
  let valid : Finset (Finset X) :=
    B.powerset.filter fun I ↦ (I : Set X).PairwiseDisjoint N_C
  have hempty : ∅ ∈ valid := by
    simp [valid]
  obtain ⟨I, hImem, hImax⟩ := Finset.exists_max_image valid Finset.card ⟨∅, hempty⟩
  have hIB : I ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hImem).1
  have hIdisj : (I : Set X).PairwiseDisjoint N_C := (Finset.mem_filter.mp hImem).2
  -- Step 3: Maximality of `I` implies `B ⊆ ⋃_{b ∈ I} K(b)`.
  have hcover : B ⊆ I.biUnion K := by
    intro b' hb'
    by_cases hb'I : b' ∈ I
    · exact Finset.mem_biUnion.mpr ⟨b', hb'I, Finset.mem_insert_self b' _⟩
    · have hnot_valid : insert b' I ∉ valid := by
        intro hv
        have hle := hImax (insert b' I) hv
        rw [Finset.card_insert_of_notMem hb'I] at hle
        omega
      have hnot_disj : ¬((insert b' I : Finset X) : Set X).PairwiseDisjoint N_C := by
        intro hpd
        apply hnot_valid
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset hb' hIB), hpd⟩
      have hex : ∃ b ∈ I, (N_C b ∩ N_C b').Nonempty := by
        by_contra hno
        push Not at hno
        apply hnot_disj
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
        · exact (hxy rfl).elim
        · exact Finset.disjoint_iff_inter_eq_empty.mpr
            (by rw [Finset.inter_comm]; exact hno y hyI)
        · exact Finset.disjoint_iff_inter_eq_empty.mpr (hno x hxI)
        · exact hIdisj hxI hyI hxy
      obtain ⟨b, hbI, hnonempty⟩ := hex
      exact Finset.mem_biUnion.mpr
        ⟨b, hbI, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hb', hnonempty⟩)⟩
  -- Step 4: Count `|B| ≤ ∑_{b ∈ I} |K(b)| ≤ ∑_{b ∈ I} |N_C(b)| = |⋃_{b ∈ I} N_C(b)| ≤ |C|`.
  have hNC_sub : I.biUnion N_C ⊆ C := by
    intro x hx
    obtain ⟨b, _, hxb⟩ := Finset.mem_biUnion.mp hx
    exact (mem_properlyContainedIn.mp hxb).1
  have hBleC : B.card ≤ C.card := by
    calc B.card ≤ (I.biUnion K).card := Finset.card_le_card hcover
      _ ≤ ∑ b ∈ I, (K b).card := Finset.card_biUnion_le
      _ ≤ ∑ b ∈ I, (N_C b).card := Finset.sum_le_sum fun b hb ↦ hK_le b (hIB hb)
      _ = (I.biUnion N_C).card := (Finset.card_biUnion hIdisj).symm
      _ ≤ C.card := Finset.card_le_card hNC_sub
  omega

/-- **Inductive-step preservation lemma (`main.tex`:L177–L178)**: if `cost_c(M) ≥ r`, `p* ∉ M`,
and `B(p*)` properly contains fewer than `c` points of `M`, then
`cost_c(insert p* M) ≥ r`. -/
theorem dispersionCost_insert_ge_radius {c : ℕ} (hc : 1 ≤ c) {M : Finset X}
    [DecidableEq X] {pstar : X} {r : ℝ} (hcard : c + 1 ≤ M.card)
    (hM : r ≤ dispersionCost c M) (hpstar : pstar ∉ M)
    (hball : (properlyContainedIn M pstar r).card < c) :
    r ≤ dispersionCost c (insert pstar M) := by
  have hneIns : (insert pstar M).Nonempty := Finset.insert_nonempty pstar M
  have hcardIns : c + 1 ≤ (insert pstar M).card := by
    rw [Finset.card_insert_of_notMem hpstar]
    omega
  refine le_dispersionCost hneIns fun p hp ↦ ?_
  refine le_pointDispersionCost hcardIns fun T hTsub hpT hTcard ↦ ?_
  rcases Finset.mem_insert.mp hp with hp_eq | hpM
  · -- Case A: `p = pstar`. Since `|T| = c > |properlyContainedIn M pstar r|`, some `q ∈ T`
    -- lies outside the open ball `Metric.ball pstar r`, giving `dist pstar q ≥ r`.
    rw [hp_eq] at hpT ⊢
    have hTM : T ⊆ M := fun q hq ↦
      (Finset.mem_insert.mp (hTsub hq)).resolve_left (fun h ↦ hpT (h ▸ hq))
    have hex : ∃ q ∈ T, q ∉ properlyContainedIn M pstar r := by
      by_contra hno
      push Not at hno
      have hle : T.card ≤ (properlyContainedIn M pstar r).card := Finset.card_le_card hno
      omega
    obtain ⟨q, hqT, hqnot⟩ := hex
    have hqr : r ≤ dist pstar q := by
      rw [mem_properlyContainedIn] at hqnot
      push Not at hqnot
      rw [dist_comm]
      exact hqnot (hTM hqT)
    exact hqr.trans (Finset.single_le_sum (f := fun u ↦ dist pstar u) (fun _ _ ↦ dist_nonneg) hqT)
  · -- Case B: `p ∈ M`. Split on whether `pstar ∈ T` (Cases (1) and (2) of `main.tex`:L178).
    by_cases hpstarT : pstar ∈ T
    · -- Case (2): `pstar ∈ T`.
      by_cases hp_in : p ∈ properlyContainedIn M pstar r
      · -- Subcase 2a: `p ∈ B°(pstar)`. Then `(properlyContainedIn M pstar r).erase p` has size
        -- at most `c - 2`, while `T.erase pstar` has size `c - 1`, so some `q ∈ T.erase pstar`
        -- satisfies `dist q pstar ≥ r`, and `dist p pstar + dist p q ≥ dist pstar q ≥ r`.
        have hT'card : (T.erase pstar).card = c - 1 := by
          rw [Finset.card_erase_of_mem hpstarT, hTcard]
        have hB'card : ((properlyContainedIn M pstar r).erase p).card < c - 1 := by
          rw [Finset.card_erase_of_mem hp_in]
          have hpos : 1 ≤ (properlyContainedIn M pstar r).card :=
            Finset.card_pos.mpr ⟨p, hp_in⟩
          omega
        have hex : ∃ q ∈ T.erase pstar, q ∉ (properlyContainedIn M pstar r).erase p := by
          by_contra hno
          push Not at hno
          have hle := Finset.card_le_card hno
          omega
        obtain ⟨q, hqT', hqnot⟩ := hex
        have hqne_pstar : q ≠ pstar := (Finset.mem_erase.mp hqT').1
        have hqT : q ∈ T := Finset.mem_of_mem_erase hqT'
        have hqne_p : q ≠ p := fun h ↦ hpT (h ▸ hqT)
        have hqM : q ∈ M := (Finset.mem_insert.mp (hTsub hqT)).resolve_left hqne_pstar
        have hq_not_ball : q ∉ properlyContainedIn M pstar r := fun h ↦
          hqnot (Finset.mem_erase.mpr ⟨hqne_p, h⟩)
        have hqr : r ≤ dist pstar q := by
          rw [mem_properlyContainedIn] at hq_not_ball
          push Not at hq_not_ball
          rw [dist_comm]
          exact hq_not_ball hqM
        have hpair_sub : ({pstar, q} : Finset X) ⊆ T := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hpstarT
          · rw [Finset.mem_singleton.mp hu']; exact hqT
        have hpair_sum :
            dist p pstar + dist p q ≤ ∑ u ∈ T, dist p u := by
          calc dist p pstar + dist p q
              = ∑ u ∈ ({pstar, q} : Finset X), dist p u := by
                rw [Finset.sum_pair hqne_pstar.symm]
            _ ≤ ∑ u ∈ T, dist p u :=
                Finset.sum_le_sum_of_subset_of_nonneg hpair_sub fun _ _ _ ↦ dist_nonneg
        calc r ≤ dist pstar q := hqr
          _ ≤ dist pstar p + dist p q := dist_triangle pstar p q
          _ = dist p pstar + dist p q := by rw [dist_comm pstar p]
          _ ≤ ∑ u ∈ T, dist p u := hpair_sum
      · -- Subcase 2b: `p ∉ B°(pstar)`, so `dist p pstar ≥ r` directly.
        have hpr : r ≤ dist p pstar := by
          rw [mem_properlyContainedIn] at hp_in
          push Not at hp_in
          exact hp_in hpM
        exact hpr.trans
          (Finset.single_le_sum (f := fun u ↦ dist p u) (fun _ _ ↦ dist_nonneg) hpstarT)
    · -- Case (1): `pstar ∉ T`, so `T ⊆ M \ {p}` and `∑_{q ∈ T} dist p q ≥ cost_c(M) ≥ r`.
      have hTM : T ⊆ M := fun q hq ↦
        (Finset.mem_insert.mp (hTsub hq)).resolve_left (fun h ↦ hpstarT (h ▸ hq))
      calc r ≤ dispersionCost c M := hM
        _ ≤ pointDispersionCost c p M := dispersionCost_le_pointDispersionCost hpM
        _ ≤ ∑ q ∈ T, dist p q := pointDispersionCost_le_sum hTM hpT hTcard

end Balls

section GreedyAlgorithm

variable {X : Type*} [PseudoMetricSpace X]

/-- Specification of an execution `S : ℕ → Finset X` of Algorithm 1
(`GreedyDispersionAlgorithm`, `main.tex`:L113–L127) on `(P, k)`:
- Line 1: `S (c + 1)` is a `(c + 1)`-element subset of `P` maximizing `dispersionCost c`;
- Lines 2–4: for each `c + 1 ≤ j < k`, `S (j + 1) = insert p (S j)` for a point `p ∈ P \ S j`
  maximizing `dispersionCost c (insert p (S j))`. -/
def IsGreedyDispersionSeq (c k : ℕ) (P : Finset X) (S : ℕ → Finset X) : Prop := by
  classical
  exact IsOptimalDispersion c (c + 1) P (S (c + 1)) ∧
    ∀ j, c + 1 ≤ j → j < k →
      ∃ p ∈ P \ S j, S (j + 1) = insert p (S j) ∧
        ∀ q ∈ P \ S j, dispersionCost c (insert q (S j)) ≤ dispersionCost c (S (j + 1))

/-- Characterization of `IsGreedyDispersionSeq` for external consumers. -/
theorem isGreedyDispersionSeq_iff {c k : ℕ} {P : Finset X} {S : ℕ → Finset X}
    [hdec : DecidableEq X] :
    IsGreedyDispersionSeq c k P S ↔
      IsOptimalDispersion c (c + 1) P (S (c + 1)) ∧
        ∀ j, c + 1 ≤ j → j < k →
          ∃ p ∈ P \ S j, S (j + 1) = insert p (S j) ∧
            ∀ q ∈ P \ S j, dispersionCost c (insert q (S j)) ≤ dispersionCost c (S (j + 1)) := by
  have h : hdec = Classical.typeDecidableEq X := Subsingleton.elim _ _
  subst h
  rfl

/-- Line 1 of Algorithm 1 (`main.tex`:L120): pick a `(c + 1)`-element subset of `P` maximizing
`dispersionCost c`. -/
noncomputable def greedyInit (c : ℕ) (P : Finset X) : Finset X :=
  if h : c + 1 ≤ P.card then
    (exists_isOptimalDispersion (c := c) (k := c + 1) h).choose
  else ∅

/-- Lines 3–4 of Algorithm 1 (`main.tex`:L122–L123): given current subset `S`, pick
`p ∈ P \ S` maximizing `dispersionCost c (insert p S)` and return `insert p S`. -/
noncomputable def greedyStep (c : ℕ) (P S : Finset X) : Finset X := by
  classical
  exact if h : (P \ S).Nonempty then
    insert ((Finset.exists_max_image (P \ S)
      (fun p ↦ dispersionCost c (insert p S)) h).choose) S
  else S

/-- The sequence $S_j$ produced by Algorithm 1 (`main.tex`:L113–L127): `S_j = greedyInit c P` for
`j ≤ c + 1`, and `S_{j+1} = greedyStep c P (S_j)` for `j ≥ c + 1`. -/
noncomputable def greedyDispersionSeq (c : ℕ) (P : Finset X) : ℕ → Finset X
  | j =>
    if j ≤ c + 1 then greedyInit c P
    else greedyStep c P (greedyDispersionSeq c P (j - 1))

/-- **Algorithm 1 (`GreedyDispersionAlgorithm`, `main.tex`:L113–L127)**: returns the `k`-element
subset $S_k \subseteq P$ constructed by starting at an optimal `(c + 1)`-subset and greedily
adding `k - (c + 1)` points maximizing `dispersionCost c`. -/
noncomputable def greedyDispersion (c k : ℕ) (P : Finset X) : Finset X :=
  greedyDispersionSeq c P k

/-- Any greedy execution sequence stays inside `P` and has cardinality `j` at step `j` for all
`c + 1 ≤ j ≤ k`. -/
theorem IsGreedyDispersionSeq.subset_and_card {c k : ℕ} {P : Finset X} {S : ℕ → Finset X}
    (hseq : IsGreedyDispersionSeq c k P S) :
    ∀ j, c + 1 ≤ j → j ≤ k → S j ⊆ P ∧ (S j).card = j := by
  classical
  intro j hlo hhi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hlo
  induction m with
  | zero =>
    simpa only [Nat.add_zero] using ⟨hseq.1.subset, hseq.1.card_eq⟩
  | succ m ih =>
    have hlt : c + 1 + m < k := by omega
    have ⟨hsub, hcard⟩ := ih (by omega) (by omega)
    obtain ⟨p, hp, hstep, _⟩ := hseq.2 (c + 1 + m) (by omega) hlt
    have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
    have hpS : p ∉ S (c + 1 + m) := (Finset.mem_sdiff.mp hp).2
    rw [show c + 1 + (m + 1) = c + 1 + m + 1 by omega, hstep]
    exact ⟨Finset.insert_subset hpP hsub, by rw [Finset.card_insert_of_notMem hpS, hcard]⟩

/-- `greedyDispersionSeq c P` satisfies the Algorithm 1 specification `IsGreedyDispersionSeq`
whenever `c + 1 ≤ k ≤ P.card`. -/
theorem isGreedyDispersionSeq_greedyDispersionSeq {c k : ℕ} {P : Finset X}
    (hck : c + 1 ≤ k) (hkP : k ≤ P.card) :
    IsGreedyDispersionSeq c k P (greedyDispersionSeq c P) := by
  classical
  have hcP : c + 1 ≤ P.card := hck.trans hkP
  have hinit : IsOptimalDispersion c (c + 1) P (greedyDispersionSeq c P (c + 1)) := by
    have heq : greedyDispersionSeq c P (c + 1) = greedyInit c P := by
      rw [greedyDispersionSeq]; simp
    rw [heq, greedyInit, dite_eq_left hcP]
    exact (exists_isOptimalDispersion (c := c) (k := c + 1) hcP).choose_spec
  -- Prove simultaneously by induction that for `c + 1 ≤ j ≤ k`, `S j ⊆ P`, `|S j| = j`,
  -- and the greedy step property holds for all `i < j`.
  suffices h : ∀ j, c + 1 ≤ j → j ≤ k →
      greedyDispersionSeq c P j ⊆ P ∧ (greedyDispersionSeq c P j).card = j ∧
      ∀ i, c + 1 ≤ i → i < j →
        ∃ p ∈ P \ greedyDispersionSeq c P i,
          greedyDispersionSeq c P (i + 1) = insert p (greedyDispersionSeq c P i) ∧
          ∀ q ∈ P \ greedyDispersionSeq c P i,
            dispersionCost c (insert q (greedyDispersionSeq c P i)) ≤
              dispersionCost c (greedyDispersionSeq c P (i + 1)) by
    exact ⟨hinit, (h k hck le_rfl).2.2⟩
  intro j hlo hhi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hlo
  induction m with
  | zero =>
    refine ⟨hinit.subset, hinit.card_eq, fun i hi1 hi2 ↦ by omega⟩
  | succ m ih =>
    have hlt : c + 1 + m < k := by omega
    obtain ⟨hsub, hcard, hsteps⟩ := ih (by omega) (by omega)
    have hsdiff_ne : (P \ greedyDispersionSeq c P (c + 1 + m)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub, hcard]
      omega
    have hnext_eq :
        greedyDispersionSeq c P (c + 1 + (m + 1)) =
          greedyStep c P (greedyDispersionSeq c P (c + 1 + m)) := by
      rw [greedyDispersionSeq]
      have hnotle : ¬(c + 1 + (m + 1) ≤ c + 1) := by omega
      rw [ite_eq_right hnotle]
      congr 1
    set S_m := greedyDispersionSeq c P (c + 1 + m)
    let p_m := (Finset.exists_max_image (P \ S_m)
      (fun p ↦ dispersionCost c (insert p S_m)) hsdiff_ne).choose
    have hp_spec := (Finset.exists_max_image (P \ S_m)
      (fun p ↦ dispersionCost c (insert p S_m)) hsdiff_ne).choose_spec
    have hstep_eq : greedyDispersionSeq c P (c + 1 + m + 1) = insert p_m S_m := by
      rw [show c + 1 + m + 1 = c + 1 + (m + 1) by omega, hnext_eq, greedyStep,
        dite_eq_left hsdiff_ne]
    have hpP : p_m ∈ P := (Finset.mem_sdiff.mp hp_spec.1).1
    have hpS : p_m ∉ S_m := (Finset.mem_sdiff.mp hp_spec.1).2
    refine ⟨?_, ?_, ?_⟩
    · rw [show c + 1 + (m + 1) = c + 1 + m + 1 by omega, hstep_eq]
      exact Finset.insert_subset hpP hsub
    · rw [show c + 1 + (m + 1) = c + 1 + m + 1 by omega, hstep_eq,
        Finset.card_insert_of_notMem hpS, hcard]
    · intro i hi1 hi2
      by_cases hlt' : i < c + 1 + m
      · exact hsteps i hi1 hlt'
      · have hi_eq : i = c + 1 + m := by omega
        subst hi_eq
        exact ⟨p_m, hp_spec.1, hstep_eq, fun q hq ↦ by rw [hstep_eq]; exact hp_spec.2 q hq⟩

/-- Feasibility of Algorithm 1: `greedyDispersion c k P ⊆ P`. -/
theorem greedyDispersion_subset {c k : ℕ} {P : Finset X} (hck : c + 1 ≤ k) (hkP : k ≤ P.card) :
    greedyDispersion c k P ⊆ P :=
  ((isGreedyDispersionSeq_greedyDispersionSeq hck hkP).subset_and_card k hck le_rfl).1

/-- Cardinality of Algorithm 1's output: `(greedyDispersion c k P).card = k`. -/
theorem greedyDispersion_card {c k : ℕ} {P : Finset X} (hck : c + 1 ≤ k) (hkP : k ≤ P.card) :
    (greedyDispersion c k P).card = k :=
  ((isGreedyDispersionSeq_greedyDispersionSeq hck hkP).subset_and_card k hck le_rfl).2

/-- **Inductive invariant of Theorem 3.5 (`main.tex`:L173–L183)**: for any execution `S` of
Algorithm 1 and any `k`-element subset `Sstar ⊆ P` (in particular an optimal solution), every
intermediate iterate `S j` (`c + 1 ≤ j ≤ k`) satisfies
`cost_c(S*) / (2c) ≤ cost_c(S j)`. -/
theorem IsGreedyDispersionSeq.dispersionCost_ge_radius {c k : ℕ} (hc : 1 ≤ c)
    {P Sstar : Finset X} {S : ℕ → Finset X} (hck : c + 1 ≤ k)
    (hseq : IsGreedyDispersionSeq c k P S) (hSstarP : Sstar ⊆ P) (hSstarCard : Sstar.card = k) :
    ∀ j, c + 1 ≤ j → j ≤ k → dispersionBallRadius c Sstar ≤ dispersionCost c (S j) := by
  classical
  have hSstar_ge : c + 1 ≤ Sstar.card := by omega
  intro j hlo hhi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hlo
  induction m with
  | zero =>
    -- Base case (`main.tex`:L175): pick any `(c + 1)`-subset `T ⊆ Sstar`.
    -- Then `cost_c(S*) ≤ cost_c(T) ≤ cost_c(S_{c+1})`.
    simp only [Nat.add_zero]
    obtain ⟨T, hTSstar, hTcard⟩ := Finset.exists_subset_card_eq hSstar_ge
    have hcost_le : dispersionCost c Sstar ≤ dispersionCost c (S (c + 1)) :=
      (dispersionCost_le_of_subset hTSstar (by omega)).trans
        (hseq.1.le_cost T (hTSstar.trans hSstarP) hTcard)
    exact (dispersionBallRadius_le_dispersionCost hc Sstar).trans hcost_le
  | succ m ih =>
    -- Inductive step (`main.tex`:L177–L180): by strengthened Lemma 3.3, there exists
    -- `p* ∈ Sstar \ S_i` whose open ball contains `< c` points of `S_i`.
    have hlt : c + 1 + m < k := by omega
    have hih : dispersionBallRadius c Sstar ≤ dispersionCost c (S (c + 1 + m)) :=
      ih (by omega) (by omega)
    have ⟨_, hcard_i⟩ := hseq.subset_and_card (c + 1 + m) (by omega) (by omega)
    have hMlt : (S (c + 1 + m)).card < Sstar.card := by omega
    obtain ⟨pstar, hpstarS, hpstarNot, hball⟩ :=
      exists_ball_sdiff_card_properlyContainedIn_lt hc hMlt
    have hcand :
        dispersionBallRadius c Sstar ≤ dispersionCost c (insert pstar (S (c + 1 + m))) :=
      dispersionCost_insert_ge_radius hc (by omega) hih hpstarNot hball
    obtain ⟨p, _, _, hmax⟩ := hseq.2 (c + 1 + m) (by omega) hlt
    have hpstar_mem : pstar ∈ P \ S (c + 1 + m) :=
      Finset.mem_sdiff.mpr ⟨hSstarP hpstarS, hpstarNot⟩
    rw [show c + 1 + (m + 1) = c + 1 + m + 1 by omega]
    exact hcand.trans (hmax pstar hpstar_mem)

/-- **Theorem 3.5 (multiplicative $2c$-approximation guarantee, `main.tex`:L168–L185)**: for any
execution `S` of Algorithm 1 on `(P, k)` in a pseudometric space and any `k`-element subset
`Sstar ⊆ P` (in particular an optimal solution), `cost_c(S*) ≤ 2c * cost_c(S k)`. -/
theorem IsGreedyDispersionSeq.approx_mul {c k : ℕ} (hc : 1 ≤ c)
    {P Sstar : Finset X} {S : ℕ → Finset X} (hck : c + 1 ≤ k)
    (hseq : IsGreedyDispersionSeq c k P S) (hSstarP : Sstar ⊆ P) (hSstarCard : Sstar.card = k) :
    dispersionCost c Sstar ≤ 2 * (c : ℝ) * dispersionCost c (S k) :=
  dispersionCost_le_two_mul_of_dispersionBallRadius_le hc
    (hseq.dispersionCost_ge_radius hc hck hSstarP hSstarCard k hck le_rfl)

/-- **Theorem 3.5 (multiplicative form for `greedyDispersion`, `main.tex`:L168–L185)**: for any
`k`-element subset `Sstar ⊆ P`,
`cost_c(S*) ≤ 2c * cost_c(greedyDispersion c k P)`. -/
theorem greedyDispersion_approx_mul {c k : ℕ} (hc : 1 ≤ c) {P Sstar : Finset X}
    (hck : c + 1 ≤ k) (hSstarP : Sstar ⊆ P) (hSstarCard : Sstar.card = k) :
    dispersionCost c Sstar ≤ 2 * (c : ℝ) * dispersionCost c (greedyDispersion c k P) := by
  have hkP : k ≤ P.card := hSstarCard ▸ Finset.card_le_card hSstarP
  exact (isGreedyDispersionSeq_greedyDispersionSeq hck hkP).approx_mul hc hck hSstarP hSstarCard

/-- Optimal-value form of Theorem 3.5: `optDispersionCost c k P ≤ 2c * cost_c(S_k)`. -/
theorem greedyDispersion_approx_opt_mul {c k : ℕ} (hc : 1 ≤ c) {P : Finset X}
    (hck : c + 1 ≤ k) (hkP : k ≤ P.card) :
    optDispersionCost c k P ≤ 2 * (c : ℝ) * dispersionCost c (greedyDispersion c k P) := by
  obtain ⟨Sstar, hopt⟩ := exists_isOptimalDispersion (c := c) hkP
  rw [← hopt.dispersionCost_eq]
  exact greedyDispersion_approx_mul hc hck hopt.subset hopt.card_eq

end GreedyAlgorithm

section MetricRatio

variable {X : Type*} [MetricSpace X]

/-- **Theorem 3.5 (ratio form on a metric space, `main.tex`:L168–L185)**: in a metric space
`(X, d)`, every execution `S` of Algorithm 1 produces a `k`-subset `S k ⊆ P` with strictly positive
dispersion cost satisfying `cost_c(S*) / cost_c(S k) ≤ 2c`. -/
theorem IsGreedyDispersionSeq.approx_ratio {c k : ℕ} (hc : 1 ≤ c)
    {P Sstar : Finset X} {S : ℕ → Finset X} (hck : c + 1 ≤ k)
    (hseq : IsGreedyDispersionSeq c k P S) (hSstarP : Sstar ⊆ P) (hSstarCard : Sstar.card = k) :
    0 < dispersionCost c (S k) ∧
      dispersionCost c Sstar / dispersionCost c (S k) ≤ 2 * (c : ℝ) := by
  have hSk_card : (S k).card = k := (hseq.subset_and_card k hck le_rfl).2
  have hpos : 0 < dispersionCost c (S k) := dispersionCost_pos hc (by omega)
  refine ⟨hpos, (div_le_iff₀ hpos).mpr ?_⟩
  exact hseq.approx_mul hc hck hSstarP hSstarCard

/-- **Theorem 3.5 (ratio form for `greedyDispersion`, `main.tex`:L168–L185)**: for any optimal
solution `Sstar` of `(P, k)` in a metric space,
`cost_c(S*) / cost_c(greedyDispersion c k P) ≤ 2c`. -/
theorem greedyDispersion_approx_ratio {c k : ℕ} (hc : 1 ≤ c) {P Sstar : Finset X}
    (hck : c + 1 ≤ k) (hopt : IsOptimalDispersion c k P Sstar) :
    0 < dispersionCost c (greedyDispersion c k P) ∧
      dispersionCost c Sstar / dispersionCost c (greedyDispersion c k P) ≤ 2 * (c : ℝ) := by
  have hkP : k ≤ P.card := hopt.card_eq ▸ Finset.card_le_card hopt.subset
  exact (isGreedyDispersionSeq_greedyDispersionSeq hck hkP).approx_ratio hc hck hopt.subset
    hopt.card_eq

/-- **Section 5 corollary (`main.tex`:L235)**: for `c = 1` (the max-min dispersion problem),
Algorithm 1 produces a $2$-factor approximation. -/
theorem greedyDispersion_one_approx_ratio {k : ℕ} {P Sstar : Finset X}
    (hck : 2 ≤ k) (hopt : IsOptimalDispersion 1 k P Sstar) :
    0 < dispersionCost 1 (greedyDispersion 1 k P) ∧
      dispersionCost 1 Sstar / dispersionCost 1 (greedyDispersion 1 k P) ≤ 2 := by
  simpa only [Nat.cast_one, mul_one] using greedyDispersion_approx_ratio (c := 1) le_rfl hck hopt

end MetricRatio

section NonVacuityWitness

/-- Unconditional non-degenerate intended-domain witness for Section 3: on the 5-point set
`P = {0, 1, 3, 6, 10} ⊆ ℝ` with `c = 2` and `k = 4`, an optimal 4-subset `S*` exists, Algorithm 1
returns a 4-subset `S_4 ⊆ P` with strictly positive `2`-dispersion cost, and
`cost_2(S*) / cost_2(S_4) ≤ 4`. -/
theorem section3_nonvacuity_witness :
    let P : Finset ℝ := {0, 1, 3, 6, 10}
    ∃ Sstar : Finset ℝ,
      IsOptimalDispersion 2 4 P Sstar ∧
      greedyDispersion 2 4 P ⊆ P ∧
      (greedyDispersion 2 4 P).card = 4 ∧
      0 < dispersionCost 2 (greedyDispersion 2 4 P) ∧
      dispersionCost 2 Sstar / dispersionCost 2 (greedyDispersion 2 4 P) ≤ 4 := by
  intro P
  have hPcard : P.card = 5 := by
    simp only [P]
    norm_num
  obtain ⟨Sstar, hopt⟩ := exists_isOptimalDispersion (c := 2) (k := 4) (P := P) (by omega)
  have happrox := greedyDispersion_approx_ratio (X := ℝ) (c := 2) (k := 4)
    (by omega) (by omega) hopt
  refine ⟨Sstar, hopt, greedyDispersion_subset (by omega) (by omega),
    greedyDispersion_card (by omega) (by omega), happrox.1, ?_⟩
  have h4 := happrox.2
  norm_num at h4 ⊢
  exact h4

end NonVacuityWitness

end Papers.arxiv_2105_09313
