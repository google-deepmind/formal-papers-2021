module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Leuchtner, Carlos M. Nicolas, Andrew
   Suk, "A note on visible islands", arXiv:2109.00022 (v3), https://arxiv.org/abs/2109.00022.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.HortonSet.EmptyHeptagon
public import Papers.arxiv_2109_00022.TripletBlowup

import Mathlib.Analysis.Convex.Between
import Mathlib.Tactic.Linarith

/-!
# Blown-Up Horton Sets, Absence of 13-Point Visible Islands, and Concluding Conjecture

This module completes the formalization of Theorem 2 (``), the negative solution to
Problem 1 (``) for $k \ge 13$ and $\ell \ge 4$, and the Section 3 neighborhood-island
conjecture reduction from Sophie Leuchtner, Carlos M. Nicolás, and Andrew Suk, *A note on visible
islands* (`arXiv:2109.00022v3`), proved under standard Lean axioms.

Applying `tripletBlowup` (`Papers.arxiv_2109_00022.TripletBlowup`) to any Horton set $H_n$ yields
a planar point set $\hat{H}_n$ of size $3 \cdot 2^n$ with no $4$ collinear points. By the pigeonhole
principle, any visible island $\hat{S} \subseteq \hat{H}_n$ of size $13$ meets at least $7$ parent
triplets; Horton's empty-heptagon lemma (``,
`EuclideanGeometry.IsHortonSet.exists_mem_interior_convexHull_of_card_eq_seven`) produces a point
$p_j \in H_n$ in the interior of the convex hull of $7$ such parents, forcing the entire collinear
triplet of $p_j$ into $\mathrm{conv}(\hat{S})$, contradicting pairwise visibility. Finally, for
Section 3, we prove that the open-neighborhood and closed-neighborhood formulations of
`EuclideanGeometry.NeighborhoodIslandConjecture` are equivalent and that
`NeighborhoodIslandConjecture` implies `EuclideanGeometry.BigLineBigCliqueConjectureAt k 4` for
every $k \in \mathbb{N}$ by induction on $k$.

## Main declarations

* `Papers.arxiv_2109_00022.tripletBlowup_not_hasCollinearSubset_four_of_isHortonSet`,
  `Papers.arxiv_2109_00022.tripletBlowup_not_exists_visibleIsland_thirteen_of_isHortonSet`,
  `Papers.arxiv_2109_00022.hortonTripletSet`,
  `Papers.arxiv_2109_00022.hortonTripletSet_card`,
  `Papers.arxiv_2109_00022.hortonTripletSet_not_hasCollinearSubset_four`,
  `Papers.arxiv_2109_00022.hortonTripletSet_not_exists_visibleIsland_thirteen`: the blown-up
  Horton set $\hat{H}_n$ of cardinality $3 \cdot 2^n$ containing neither $4$ collinear points nor a
  visible island of size $13$.
* `Papers.arxiv_2109_00022.exists_arbitrarily_large_no_four_collinear_no_visible_island_thirteen`,
  `Papers.arxiv_2109_00022.exists_card_eq_no_four_collinear_no_visible_island_thirteen`:
  Theorem 2 (``) in both lower-bound (`N ≤ P.card`) and exact-cardinality (`P.card = n`)
  forms.
* `Papers.arxiv_2109_00022.not_hasVisibleIslandRamseyBound_of_thirteen_le`,
  `Papers.arxiv_2109_00022.not_hasVisibleIslandRamseyBound_thirteen_four`,
  `Papers.arxiv_2109_00022.not_hasVisibleIslandRamseyBound_of_thirteen_le_of_four_le`:
  non-existence of the visible-island Ramsey threshold $n(k, \ell)$ for $k \ge 13$ and $\ell \ge 4$.
* `Papers.arxiv_2109_00022.neighborhoodIslandConjecture_iff_closed`,
  `neighborhoodIslandConjecture_implies_bigLineBigCliqueConjectureAt_four`,
  `neighborhoodIslandConjecture_implies_bigLineBigCliqueConjectureAt_of_le_four`:
  equivalence of open- and closed-neighborhood formulations of Conjecture 4 and inductive proof
  that Conjecture 4 implies the $\ell = 4$ Big-line Big-clique Conjecture for all $k$.

## Source correspondence

* Section 1 (`main.tex`, lines 101–108, ``,
  ``): `exists_arbitrarily_large_no_four_collinear_no_visible_island_thirteen`,
  `exists_card_eq_no_four_collinear_no_visible_island_thirteen`,
  `not_hasVisibleIslandRamseyBound_of_thirteen_le`,
  `not_hasVisibleIslandRamseyBound_thirteen_four`,
  `not_hasVisibleIslandRamseyBound_of_thirteen_le_of_four_le`.
* Section 2 (`main.tex`, lines 138–142):
  `tripletBlowup_not_hasCollinearSubset_four_of_isHortonSet`,
  `tripletBlowup_not_exists_visibleIsland_thirteen_of_isHortonSet`, `hortonTripletSet`,
  `hortonTripletSet_card`, `hortonTripletSet_not_hasCollinearSubset_four`,
  `hortonTripletSet_not_exists_visibleIsland_thirteen`.
* Section 3 (`main.tex`, lines 149–156):
  `neighborhoodIslandConjecture_iff_closed`,
  `neighborhoodIslandConjecture_implies_bigLineBigCliqueConjectureAt_four`,
  `neighborhoodIslandConjecture_implies_bigLineBigCliqueConjectureAt_of_le_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_00022

open EuclideanGeometry

/-! ### Blown-up Horton sets $\hat{H}_n$ and absence of 13-point visible islands -/

/-- For every Horton set `H`, its collinear-triplet blow-up `tripletBlowup H` contains no `4`
collinear points. -/
theorem tripletBlowup_not_hasCollinearSubset_four_of_isHortonSet {n : ℕ}
    {H : Finset (EuclideanSpace ℝ (Fin 2))} (hH : IsHortonSet n H) :
    ¬ HasCollinearSubset 4 (tripletBlowup H) :=
  tripletBlowup_not_hasCollinearSubset_four hH.not_hasCollinearSubset_three

/-- For every Horton set `H`, its collinear-triplet blow-up `tripletBlowup H` contains no visible
island of cardinality `13`. -/
theorem tripletBlowup_not_exists_visibleIsland_thirteen_of_isHortonSet {n : ℕ}
    {H : Finset (EuclideanSpace ℝ (Fin 2))} (hH : IsHortonSet n H) :
    ¬ ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
        S.card = 13 ∧ IsVisibleIslandIn (tripletBlowup H) S := by
  rintro ⟨Ŝ, hŜ_card, hvis⟩
  let P_S := @Finset.filter _ (fun p ↦ (Ŝ ∩ tripletOf H p).Nonempty) (Classical.decPred _) H
  have hP_sub : P_S ⊆ H := fun p hp ↦
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp).1
  have hP_nonempty : ∀ p ∈ P_S, (Ŝ ∩ tripletOf H p).Nonempty := fun p hp ↦
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp).2
  have hsum : Ŝ.card = ∑ p ∈ P_S, (Ŝ ∩ tripletOf H p).card :=
    card_eq_sum_active_parents hvis.subset_ambient
  have hfiber_le : ∀ p ∈ P_S, (Ŝ ∩ tripletOf H p).card ≤ 2 := fun p hp ↦ by
    have hpH : p ∈ H := hP_sub hp
    have hsubT : tripletOf H p ⊆ tripletBlowup H := subset_tripletBlowup_of_mem hpH
    have hqP : tripletLeft H p ∈ tripletBlowup H := hsubT (by simp [tripletOf_def])
    have huP : p ∈ tripletBlowup H := hsubT (by simp [tripletOf_def])
    have hvP : tripletRight H p ∈ tripletBlowup H := hsubT (by simp [tripletOf_def])
    have hcolT : Collinear ℝ
        ({tripletLeft H p, p, tripletRight H p} : Set (EuclideanSpace ℝ (Fin 2))) := by
      simpa [tripletOf_def] using collinear_tripletOf H p
    rw [tripletOf_def]
    exact hvis.isPairwiseVisibleIn.card_inter_triple_le_two hqP huP hvP
      (tripletLeft_ne_self H p) (tripletLeft_ne_tripletRight H p) (self_ne_tripletRight H p)
      hcolT
  have hsum_le : ∑ p ∈ P_S, (Ŝ ∩ tripletOf H p).card ≤ 2 * P_S.card := by
    calc
      ∑ p ∈ P_S, (Ŝ ∩ tripletOf H p).card ≤ ∑ _p ∈ P_S, 2 := Finset.sum_le_sum hfiber_le
      _ = 2 * P_S.card := by simp [mul_comm]
  have h7_le : 7 ≤ P_S.card := by omega
  obtain ⟨S, hSP, hS_card⟩ := Finset.exists_subset_card_eq h7_le
  have hSH : S ⊆ H := hSP.trans hP_sub
  obtain ⟨pj, hpjH, hpj_int⟩ :=
    hH.exists_mem_interior_convexHull_of_card_eq_seven hSH hS_card
  have htrip_conv :
      (tripletOf H pj : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        convexHull ℝ (Ŝ : Set (EuclideanSpace ℝ (Fin 2))) :=
    tripletBlowup_subset_convexHull_of_mem_interior hSH hpjH hpj_int
      (fun s hs ↦ hP_nonempty s (hSP hs))
  have hsub_pj : tripletOf H pj ⊆ tripletBlowup H := subset_tripletBlowup_of_mem hpjH
  refine hvis.not_triple_subset_convexHull_of_mem_openSegment
    (hsub_pj (by simp [tripletOf_def]))
    (hsub_pj (by simp [tripletOf_def]))
    (hsub_pj (by simp [tripletOf_def]))
    (tripletLeft_ne_tripletRight H pj)
    (mem_openSegment_tripletLeft_tripletRight H pj) ?_
  simpa [tripletOf_def] using htrip_conv

/-- For every Horton set `H` and every `k ≥ 13`, `tripletBlowup H` contains no visible island of
cardinality `k`. -/
theorem tripletBlowup_not_exists_visibleIsland_of_thirteen_le_of_isHortonSet {n k : ℕ}
    {H : Finset (EuclideanSpace ℝ (Fin 2))} (hH : IsHortonSet n H) (hk : 13 ≤ k) :
    ¬ ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
        S.card = k ∧ IsVisibleIslandIn (tripletBlowup H) S := by
  rintro ⟨S, hScard, hvis⟩
  obtain ⟨S', _, hS'card, hS'vis⟩ := hvis.exists_subset_card_eq (hScard ▸ hk)
  exact tripletBlowup_not_exists_visibleIsland_thirteen_of_isHortonSet hH ⟨S', hS'card, hS'vis⟩

/-- Canonical blown-up Horton set $\hat{H}_n = \mathrm{tripletBlowup}(\mathrm{hortonSet}(n))$ of
order `n`, consisting of $3 \cdot 2^n$ planar points. -/
noncomputable def hortonTripletSet (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  tripletBlowup (hortonSet n)

theorem hortonTripletSet_def (n : ℕ) :
    hortonTripletSet n = tripletBlowup (hortonSet n) := by
  rfl

/-- The blown-up Horton set `hortonTripletSet n` has cardinality `3 * 2 ^ n`. -/
@[simp]
theorem hortonTripletSet_card (n : ℕ) :
    (hortonTripletSet n).card = 3 * 2 ^ n := by
  rw [hortonTripletSet_def, tripletBlowup_card, hortonSet_card]

/-- The blown-up Horton set `hortonTripletSet n` contains no `4` collinear points. -/
theorem hortonTripletSet_not_hasCollinearSubset_four (n : ℕ) :
    ¬ HasCollinearSubset 4 (hortonTripletSet n) :=
  tripletBlowup_not_hasCollinearSubset_four_of_isHortonSet (isHortonSet_hortonSet n)

/-- The blown-up Horton set `hortonTripletSet n` contains no visible island of size `13`. -/
theorem hortonTripletSet_not_exists_visibleIsland_thirteen (n : ℕ) :
    ¬ ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
        S.card = 13 ∧ IsVisibleIslandIn (hortonTripletSet n) S :=
  tripletBlowup_not_exists_visibleIsland_thirteen_of_isHortonSet (isHortonSet_hortonSet n)

/-- For every `k ≥ 13`, the blown-up Horton set `hortonTripletSet n` contains no visible island of
size `k`. -/
theorem hortonTripletSet_not_exists_visibleIsland_of_thirteen_le {n k : ℕ} (hk : 13 ≤ k) :
    ¬ ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
        S.card = k ∧ IsVisibleIslandIn (hortonTripletSet n) S :=
  tripletBlowup_not_exists_visibleIsland_of_thirteen_le_of_isHortonSet (isHortonSet_hortonSet n) hk

/-! ### Theorem 2 (``) and non-existence of $n(k, \ell)$ for $k \ge 13$, $\ell \ge 4$ -/

/-- **Theorem 2** (``): for every `N : ℕ`, there exists a finite planar point set `P`
of cardinality at least `N` containing neither `4` collinear points nor a visible island of size
`13`. -/
theorem exists_arbitrarily_large_no_four_collinear_no_visible_island_thirteen (N : ℕ) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      N ≤ P.card ∧ ¬ HasCollinearSubset 4 P ∧
        ¬ ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = 13 ∧ IsVisibleIslandIn P S := by
  refine ⟨hortonTripletSet N, ?_, hortonTripletSet_not_hasCollinearSubset_four N,
    hortonTripletSet_not_exists_visibleIsland_thirteen N⟩
  rw [hortonTripletSet_card]
  have hpow : N < 2 ^ N := Nat.lt_two_pow_self
  omega

/-- For every `k ≥ 13` and `N : ℕ`, there exists a finite planar point set `P` of cardinality at
least `N` containing neither `4` collinear points nor a visible island of size `k`. -/
theorem exists_arbitrarily_large_no_four_collinear_no_visible_island_of_thirteen_le
    {k : ℕ} (hk : 13 ≤ k) (N : ℕ) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      N ≤ P.card ∧ ¬ HasCollinearSubset 4 P ∧
        ¬ ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = k ∧ IsVisibleIslandIn P S := by
  refine ⟨hortonTripletSet N, ?_, hortonTripletSet_not_hasCollinearSubset_four N,
    hortonTripletSet_not_exists_visibleIsland_of_thirteen_le hk⟩
  rw [hortonTripletSet_card]
  have hpow : N < 2 ^ N := Nat.lt_two_pow_self
  omega

/-- Exact-cardinality form of Theorem 2: for every `n : ℕ`, there exists an `n`-element planar
point set `P` containing neither `4` collinear points nor a visible island of size `13`. -/
theorem exists_card_eq_no_four_collinear_no_visible_island_thirteen (n : ℕ) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n ∧ ¬ HasCollinearSubset 4 P ∧
        ¬ ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = 13 ∧ IsVisibleIslandIn P S := by
  have hle : n ≤ (hortonTripletSet n).card := by
    rw [hortonTripletSet_card]
    have hpow : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  obtain ⟨P, hPcard, hPisl⟩ := exists_isIslandIn_card_eq hle
  refine ⟨P, hPcard, ?_, ?_⟩
  · exact fun hcol ↦ hortonTripletSet_not_hasCollinearSubset_four n
      (hcol.mono hPisl.subset_ambient)
  · rintro ⟨S, hScard, hvis⟩
    exact hortonTripletSet_not_exists_visibleIsland_thirteen n ⟨S, hScard, hvis.of_isIslandIn hPisl⟩

/-- For every `k ≥ 13` and `n : ℕ`, there exists an `n`-element planar point set `P` containing
neither `4` collinear points nor a visible island of size `k`. -/
theorem exists_card_eq_no_four_collinear_no_visible_island_of_thirteen_le
    {k : ℕ} (hk : 13 ≤ k) (n : ℕ) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n ∧ ¬ HasCollinearSubset 4 P ∧
        ¬ ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = k ∧ IsVisibleIslandIn P S := by
  obtain ⟨P, hPcard, hcol, hno13⟩ :=
    exists_card_eq_no_four_collinear_no_visible_island_thirteen n
  refine ⟨P, hPcard, hcol, ?_⟩
  rintro ⟨S, hScard, hvis⟩
  obtain ⟨S', _, hS'card, hS'vis⟩ := hvis.exists_subset_card_eq (hScard ▸ hk)
  exact hno13 ⟨S', hS'card, hS'vis⟩

/-- The visible-island Ramsey threshold $n(k, 4)$ does not exist for any `k ≥ 13`. -/
theorem not_hasVisibleIslandRamseyBound_of_thirteen_le {k : ℕ} (hk : 13 ≤ k) :
    ¬ HasVisibleIslandRamseyBound k 4 := by
  intro h
  obtain ⟨n, hn⟩ := hasVisibleIslandRamseyBound_iff.mp h
  obtain ⟨P, hPcard, hno4, hnok⟩ :=
    exists_card_eq_no_four_collinear_no_visible_island_of_thirteen_le hk n
  rcases hn P hPcard with hcol | hvis
  · exact hno4 hcol
  · exact hnok hvis

/-- In particular, the visible-island Ramsey threshold $n(13, 4)$ does not exist. -/
theorem not_hasVisibleIslandRamseyBound_thirteen_four :
    ¬ HasVisibleIslandRamseyBound 13 4 :=
  not_hasVisibleIslandRamseyBound_of_thirteen_le (le_refl 13)

/-- The visible-island Ramsey threshold $n(k, \ell)$ does not exist whenever `13 ≤ k` and
`4 ≤ ℓ`. -/
theorem not_hasVisibleIslandRamseyBound_of_thirteen_le_of_four_le {k ℓ : ℕ}
    (hk : 13 ≤ k) (hℓ : 4 ≤ ℓ) :
    ¬ HasVisibleIslandRamseyBound k ℓ :=
  fun h ↦ not_hasVisibleIslandRamseyBound_of_thirteen_le hk (h.anti_right hℓ)

/-! ### Section 3: Neighborhood-Island Conjecture and $\ell = 4$ Big-Line Big-Clique reduction -/

private lemma isIslandIn_filter_linear_lt (Q : Finset (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hφ : ∀ a b : ℝ, ∀ u v : EuclideanSpace ℝ (Fin 2), φ (a • u + b • v) = a * φ u + b * φ v)
    (c : ℝ) [DecidablePred (fun q ↦ φ q < c)] :
    IsIslandIn Q (Q.filter (fun q ↦ φ q < c)) := by
  have hconv : Convex ℝ {w : EuclideanSpace ℝ (Fin 2) | φ w < c} := by
    intro u hu v hv a b ha hb hab
    change φ u < c at hu; change φ v < c at hv; change φ (a • u + b • v) < c
    rw [hφ]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢
      subst hab
      simpa using hv
    · have h1 : a * φ u < a * c := mul_lt_mul_of_pos_left hu ha_pos
      have h2 : b * φ v ≤ b * c := mul_le_mul_of_nonneg_left hv.le hb
      have hsum : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith
  rw [isIslandIn_iff]
  refine ⟨Finset.filter_subset _ Q, Set.Subset.antisymm (fun z hz ↦ ?_)
    (Set.subset_inter (subset_convexHull ℝ _) (Finset.coe_subset.mpr (Finset.filter_subset _ Q)))⟩
  have hz_lt : φ z < c :=
    convexHull_min (fun w hw ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2) hconv hz.1
  exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hz.2, hz_lt⟩)

/-- Equivalence between the open-neighborhood (`visibleNeighborhood`) and closed-neighborhood
(`closedVisibleNeighborhood`) formulations of Conjecture 4 (`NeighborhoodIslandConjecture`):
under `¬ HasCollinearSubset 4 P`, any vertical line $x = x(p)$ meets $P$ in at most $3$ points and
splits any island $Q \subseteq \mathrm{closedVisibleNeighborhood}(P, p)$ into open half-plane
sub-islands in $\mathrm{visibleNeighborhood}(P, p)$, one of which has size at least
$(|Q| - 3) / 2$. -/
theorem neighborhoodIslandConjecture_iff_closed :
    NeighborhoodIslandConjecture ↔
      ∃ f : ℕ → ℕ, Filter.Tendsto f Filter.atTop Filter.atTop ∧
        ∀ n : ℕ, 1 ≤ n → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
          P.card = n → ¬ HasCollinearSubset 4 P →
            ∃ p ∈ P, ∃ Q ⊆ closedVisibleNeighborhood P p,
              Q.card = f n ∧ IsIslandIn P Q := by
  classical
  constructor
  · intro hconj
    obtain ⟨f, hf, hprop⟩ := neighborhoodIslandConjecture_def.mp hconj
    refine ⟨f, hf, fun n hn P hP hno4 ↦ ?_⟩
    obtain ⟨p, hp, Q, hQsub, hQcard, hQisl⟩ := hprop n hn P hP hno4
    exact ⟨p, hp, Q, hQsub.trans (visibleNeighborhood_subset_closedVisibleNeighborhood P p),
      hQcard, hQisl⟩
  · rintro ⟨f, hf, hprop⟩
    let g : ℕ → ℕ := fun n ↦ (f n - 3) / 2
    have hg : Filter.Tendsto g Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop] at hf ⊢
      intro M
      filter_upwards [hf (2 * M + 3)] with n hn
      dsimp only [g]
      omega
    refine neighborhoodIslandConjecture_iff_le_card.mpr ⟨g, hg, fun n hn P hP hno4 ↦ ?_⟩
    obtain ⟨p, hpP, Q, hQclosed, hQcard, hQisl⟩ := hprop n hn P hP hno4
    let Q_lt := Q.filter (fun q ↦ xCoord q < xCoord p)
    let Q_eq := Q.filter (fun q ↦ xCoord q = xCoord p)
    let Q_gt := Q.filter (fun q ↦ xCoord p < xCoord q)
    have hQ_eq_le : Q_eq.card ≤ 3 := by
      by_contra hge4
      have h4 : 4 ≤ Q_eq.card := by omega
      obtain ⟨L, hLQ, hLcard⟩ := Finset.exists_subset_card_eq h4
      obtain ⟨q₀, hq₀L⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
      have hq₀x : xCoord q₀ = xCoord p := (Finset.mem_filter.mp (hLQ hq₀L)).2
      have hcolL : Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [collinear_iff_of_mem (Finset.mem_coe.mpr hq₀L)]
        refine ⟨mkPoint2 0 1, fun q hq ↦ ⟨yCoord q - yCoord q₀, ?_⟩⟩
        have hqx : xCoord q = xCoord p := (Finset.mem_filter.mp (hLQ (Finset.mem_coe.mp hq))).2
        rw [vadd_eq_add]
        apply ext_xCoord_yCoord
        · simp [hqx, hq₀x]
        · simp
      exact hno4 (hasCollinearSubset_iff.mpr ⟨L,
        hLQ.trans ((Finset.filter_subset _ Q).trans hQisl.subset_ambient), hLcard, hcolL⟩)
    have hdisj1 : Disjoint Q_lt (Q_eq ∪ Q_gt) := by
      rw [Finset.disjoint_left]
      intro q hlt hmem
      have hqx := (Finset.mem_filter.mp hlt).2
      rcases Finset.mem_union.mp hmem with heq | hgt
      · exact hqx.ne (Finset.mem_filter.mp heq).2
      · exact not_lt_of_gt (Finset.mem_filter.mp hgt).2 hqx
    have hdisj2 : Disjoint Q_eq Q_gt := by
      rw [Finset.disjoint_left]
      intro q heq hgt
      exact (Finset.mem_filter.mp hgt).2.ne' (Finset.mem_filter.mp heq).2
    have hunion : Q_lt ∪ (Q_eq ∪ Q_gt) = Q := by
      ext q
      simp only [Q_lt, Q_eq, Q_gt, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ by rcases h with ⟨hq, _⟩ | (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq,
        fun hq ↦ by
          rcases lt_trichotomy (xCoord q) (xCoord p) with h | h | h
          · exact Or.inl ⟨hq, h⟩
          · exact Or.inr (Or.inl ⟨hq, h⟩)
          · exact Or.inr (Or.inr ⟨hq, h⟩)⟩
    have hcards : Q_lt.card + (Q_eq.card + Q_gt.card) = Q.card := by
      rw [← Finset.card_union_of_disjoint hdisj2, ← Finset.card_union_of_disjoint hdisj1, hunion]
    have hlt_or_gt : g n ≤ Q_lt.card ∨ g n ≤ Q_gt.card := by
      dsimp only [g]; omega
    rcases hlt_or_gt with hlt | hgt
    · have hisl_lt : IsIslandIn Q Q_lt :=
        isIslandIn_filter_linear_lt Q xCoord
          (fun a b u v ↦ by simp [xCoord_add, xCoord_smul]) (xCoord p)
      refine ⟨p, hpP, Q_lt, fun q hq ↦ ?_, hlt, hQisl.trans hisl_lt⟩
      rcases Finset.mem_filter.mp hq with ⟨hqQ, hqx⟩
      exact mem_visibleNeighborhood_iff.mpr ⟨hQisl.subset_ambient hqQ,
        fun heq ↦ hqx.ne (congrArg xCoord heq),
        mem_closedVisibleNeighborhood_iff.mp (hQclosed hqQ)⟩
    · have hisl_gt : IsIslandIn Q Q_gt := by
        have h := isIslandIn_filter_linear_lt Q (fun w ↦ -xCoord w)
          (fun a b u v ↦ by simp [xCoord_add, xCoord_smul]; ring) (-xCoord p)
        have heq_set : Q.filter (fun q ↦ -xCoord q < -xCoord p) = Q_gt := by
          ext q; simp [Q_gt, neg_lt_neg_iff]
        rwa [heq_set] at h
      refine ⟨p, hpP, Q_gt, fun q hq ↦ ?_, hgt, hQisl.trans hisl_gt⟩
      rcases Finset.mem_filter.mp hq with ⟨hqQ, hqx⟩
      exact mem_visibleNeighborhood_iff.mpr ⟨hQisl.subset_ambient hqQ,
        fun heq ↦ hqx.ne' (congrArg xCoord heq),
        mem_closedVisibleNeighborhood_iff.mp (hQclosed hqQ)⟩

/-- Inductive reduction of the $\ell = 4$ Big-line Big-clique Conjecture to
`NeighborhoodIslandConjecture` (Section 3): assuming `NeighborhoodIslandConjecture`,
`BigLineBigCliqueConjectureAt k 4` holds for every `k : ℕ`. -/
theorem neighborhoodIslandConjecture_implies_bigLineBigCliqueConjectureAt_four
    (hconj : NeighborhoodIslandConjecture) (k : ℕ) :
    BigLineBigCliqueConjectureAt k 4 := by
  classical
  obtain ⟨f, hf_tendsto, hf_prop⟩ := neighborhoodIslandConjecture_def.mp hconj
  induction k with
  | zero =>
    exact bigLineBigCliqueConjectureAt_of_k_le_three (Nat.zero_le 3)
  | succ k ih =>
    obtain ⟨N, hN⟩ := bigLineBigCliqueConjectureAt_iff.mp ih
    have h_ev : ∀ᶠ n in Filter.atTop, N ≤ f n ∧ 1 ≤ n :=
      (Filter.tendsto_atTop.mp hf_tendsto N).and (Filter.eventually_ge_atTop 1)
    obtain ⟨n₀, hN_le_fn, hn₀_pos⟩ := h_ev.exists
    refine bigLineBigCliqueConjectureAt_iff.mpr ⟨n₀, fun P hPcard ↦ ?_⟩
    by_cases hcolP : HasCollinearSubset 4 P
    · exact Or.inl hcolP
    · obtain ⟨P₀, hP₀card, hP₀_isl⟩ := exists_isIslandIn_card_eq hPcard
      have hcolP₀ : ¬ HasCollinearSubset 4 P₀ := fun hc ↦ hcolP (hc.mono hP₀_isl.subset_ambient)
      obtain ⟨p, hpP₀, Q, hQ_nbhd, hQcard, hQ_isl⟩ := hf_prop n₀ hn₀_pos P₀ hP₀card hcolP₀
      have hNQ : N ≤ Q.card := hQcard ▸ hN_le_fn
      rcases hN Q hNQ with hcolQ | ⟨S', hS'Q, hS'card, hS'visQ⟩
      · exact False.elim (hcolP₀ (hcolQ.mono hQ_isl.subset_ambient))
      · have hp_not_S' : p ∉ S' := fun hpS' ↦
          notMem_visibleNeighborhood_self P₀ p (hQ_nbhd (hS'Q hpS'))
        have hS'_visP₀ : IsPairwiseVisibleIn P₀ S' :=
          hQ_isl.isPairwiseVisibleIn_of_isPairwiseVisibleIn hS'visQ
        have hins_visP₀ : IsPairwiseVisibleIn P₀ (insert p S') := by
          rw [isPairwiseVisibleIn_insert_iff]
          refine ⟨hpP₀, hS'_visP₀, fun q hqS' ↦ ?_⟩
          exact (mem_visibleNeighborhood_iff.mp (hQ_nbhd (hS'Q hqS'))).2.2
        have hins_visP : IsPairwiseVisibleIn P (insert p S') :=
          hP₀_isl.isPairwiseVisibleIn_of_isPairwiseVisibleIn hins_visP₀
        refine Or.inr ⟨insert p S', hins_visP.subset_ambient, ?_, hins_visP⟩
        rw [Finset.card_insert_of_notMem hp_not_S', hS'card]

/-- Assuming `NeighborhoodIslandConjecture`, `BigLineBigCliqueConjectureAt k ℓ` holds for all
`k : ℕ` and all `ℓ ≤ 4`. -/
theorem neighborhoodIslandConjecture_implies_bigLineBigCliqueConjectureAt_of_le_four
    (hconj : NeighborhoodIslandConjecture) {k ℓ : ℕ} (hℓ : ℓ ≤ 4) :
    BigLineBigCliqueConjectureAt k ℓ := by
  by_cases hℓ3 : ℓ ≤ 3
  · exact bigLineBigCliqueConjectureAt_of_ell_le_three hℓ3
  · have hℓ4 : ℓ = 4 := by omega
    subst hℓ4
    exact neighborhoodIslandConjecture_implies_bigLineBigCliqueConjectureAt_four hconj k

end Papers.arxiv_2109_00022
