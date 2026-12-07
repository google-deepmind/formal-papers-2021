module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Jing Yang, "Subresultant of
   several univariate polynomials", arXiv:2112.15370 (v4), https://arxiv.org/abs/2112.15370.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15370.CoherentDeformation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring

/-!
# Nonvanishing and Proportionality of the Subresultant at `icdeg F`

This module formalizes the Vandermonde block decomposition and the nonvanishing and
proportionality criteria for the subresultant at $\theta = \mathrm{icdeg}(F)$ from Hoon Hong and
Jing Yang, *Subresultant of several univariate polynomials* (`arXiv:2112.15370v4`), under
standard Lean axioms:

- **Vandermonde determinant identities**: `det_vandermonde_snoc` and
  `det_vandermonde_block_decomp`, decomposing the generic Vandermonde determinant along the
  coherent root blocks.
- **Nonvanishing and GCD proportionality**: `lem_part_a` and `subresultantPoly_icdeg_eq`, showing
  that $s_\theta(F) \ne 0$ and $S_\theta(F) = s_\theta(F) \gcd(F)$ for $\theta = \mathrm{icdeg}(F)$
  whenever $F_0 \ne 0$ over an algebraically closed field $K$.

## Main declarations

- `Papers.arxiv_2112_15370.det_vandermonde_snoc`: Vandermonde determinant of `Fin.snoc v x`.
- `Papers.arxiv_2112_15370.det_vandermonde_block_decomp`: block decomposition of the generic
  Vandermonde determinant along `blockEquiv F hF₀`.
- `Papers.arxiv_2112_15370.lem_part_a`,
  `Papers.arxiv_2112_15370.subresultantPoly_icdeg_eq`: nonvanishing of $s_\theta(F)$ and
  proportionality $S_\theta(F) = s_\theta(F) \gcd(F)$ at $\theta = \mathrm{icdeg}(F)$.

## Source correspondence

- Specification file: `paper.tex` (`arXiv:2112.15370v4`)
- , : `lem_part_a`,
  `subresultantPoly_icdeg_eq`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2112_15370

/-! ### Vandermonde determinant identities -/

/-- Determinant identity `(Matrix.vandermonde (Fin.snoc v x)).det = (∏ c, (x - v c)) * det V`. -/
theorem det_vandermonde_snoc {A : Type*} [CommRing A] {n : ℕ}
    (v : Fin n → A) (x : A) :
    (Matrix.vandermonde (Fin.snoc v x)).det =
      (∏ c : Fin n, (x - v c)) * (Matrix.vandermonde v).det := by
  rw [Matrix.det_vandermonde, Fin.prod_univ_castSucc]
  have hIoi_last : Finset.Ioi (Fin.last n) = ∅ := by ext j; simp [Fin.le_last]
  rw [hIoi_last, Finset.prod_empty, mul_one]
  have hsplit : ∀ c : Fin n,
      ∏ j ∈ Finset.Ioi c.castSucc,
          (Fin.snoc (α := fun _ ↦ A) v x j - Fin.snoc (α := fun _ ↦ A) v x c.castSucc) =
        (x - v c) * ∏ c' ∈ Finset.Ioi c, (v c' - v c) := by
    intro c
    have hset : Finset.Ioi c.castSucc =
        insert (Fin.last n) ((Finset.Ioi c).map (Fin.castSuccEmb (n := n))) := by
      ext j
      refine Fin.lastCases ?_ (fun c' ↦ ?_) j
      · simp [Fin.castSucc_lt_last]
      · rw [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map]
        refine ⟨fun h ↦
            Or.inr ⟨c', Finset.mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mp h), rfl⟩,
          fun h ↦ ?_⟩
        rcases h with heq | ⟨a, ha, hcast⟩
        · exact absurd heq (Fin.castSucc_lt_last c').ne
        · exact Fin.castSucc_lt_castSucc_iff.mpr
            ((Fin.castSucc_inj.mp hcast) ▸ Finset.mem_Ioi.mp ha)
    have hnotmem : Fin.last n ∉ (Finset.Ioi c).map (Fin.castSuccEmb (n := n)) := by
      rw [Finset.mem_map]
      rintro ⟨c', _, heq⟩
      exact (Fin.castSucc_lt_last c').ne heq
    rw [hset, Finset.prod_insert hnotmem, Finset.prod_map]
    simp [Fin.snoc_last, Fin.snoc_castSucc]
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib, ← Matrix.det_vandermonde]

/-- Block decomposition of the generic Vandermonde determinant along `blockEquiv F hF₀`. -/
theorem det_vandermonde_block_decomp {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    let B := MvPolynomial (Fin (F 0).natDegree) K
    let v : Fin (F 0).natDegree → B := MvPolynomial.X
    let E := blockEquiv F hF₀
    (Matrix.vandermonde v).det =
      (∏ k : Fin (t + 1),
          (Matrix.vandermonde (fun r : Fin (blockSizes F k) ↦ v (E ⟨k, r⟩))).det) *
        ∏ i : Fin t, ∏ r : Fin (icdeg F i),
          ((-1 : B) ^ (incrementalGcd F i.succ).natDegree *
            (deformedGcd F i.succ).eval
              (v (E ⟨i.castSucc, Fin.cast (blockSizes_castSucc F i).symm r⟩))) := by
  intro B v E
  rw [Matrix.det_vandermonde]
  have houter :
      ∏ a : Fin (F 0).natDegree, ∏ b ∈ Finset.Ioi a, (v b - v a) =
        ∏ p : (Σ k : Fin (t + 1), Fin (blockSizes F k)),
          ∏ q ∈ Finset.univ.filter (fun q ↦ E p < E q), (v (E q) - v (E p)) := by
    symm
    refine Finset.prod_bij (fun p _ ↦ E p) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ E.injective h)
      (fun a _ ↦ ⟨E.symm a, Finset.mem_univ _, by simp⟩)
      fun p _ ↦ ?_
    refine Finset.prod_bij (fun q _ ↦ E q)
      (fun q hq ↦ Finset.mem_Ioi.mpr (Finset.mem_filter.mp hq).2)
      (fun _ _ _ _ h ↦ E.injective h)
      (fun b hb ↦ ⟨E.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb⟩,
        by simp⟩)
      fun _ _ ↦ rfl
  rw [houter]
  have hsplit_inner :
      ∀ p : Σ k : Fin (t + 1), Fin (blockSizes F k),
        ∏ q ∈ Finset.univ.filter (fun q ↦ E p < E q), (v (E q) - v (E p)) =
          (∏ r₂ ∈ Finset.Ioi p.2, (v (E ⟨p.1, r₂⟩) - v (E p))) *
            ∏ q ∈ Finset.univ.filter (fun q : Σ k : Fin (t + 1), Fin (blockSizes F k) ↦
                p.1 < q.1),
              (v (E q) - v (E p)) := by
    intro p
    have hlt_iff : ∀ q : Σ k : Fin (t + 1), Fin (blockSizes F k),
        E p < E q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2.1 < q.2.1) :=
      fun q ↦ blockEquiv_lt_iff F hF₀ p q
    let emb : Fin (blockSizes F p.1) ↪ Σ k : Fin (t + 1), Fin (blockSizes F k) :=
      ⟨fun r₂ ↦ ⟨p.1, r₂⟩, fun _ _ h ↦ by cases h; rfl⟩
    have hset :
        Finset.univ.filter (fun q : Σ k : Fin (t + 1), Fin (blockSizes F k) ↦ E p < E q) =
          ((Finset.Ioi p.2).map emb) ∪ Finset.univ.filter (fun q ↦ p.1 < q.1) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
        Finset.mem_Ioi, hlt_iff, Fin.lt_def, emb]
      rcases q with ⟨k₂, r₂⟩
      constructor
      · rintro (h1 | ⟨rfl, h2⟩)
        · exact Or.inr h1
        · exact Or.inl ⟨r₂, h2, rfl⟩
      · rintro (⟨r₂', hr₂', heq⟩ | h1)
        · cases heq; exact Or.inr ⟨rfl, hr₂'⟩
        · exact Or.inl h1
    have hdisj : Disjoint ((Finset.Ioi p.2).map emb) (Finset.univ.filter (fun q ↦ p.1 < q.1)) := by
      rw [Finset.disjoint_left]
      rintro q hq1 hq2
      simp only [Finset.mem_map, emb] at hq1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq2
      rcases hq1 with ⟨_, _, rfl⟩
      exact lt_irrefl _ hq2
    rw [hset, Finset.prod_union hdisj, Finset.prod_map]; rfl
  have hsplit_all :
      (∏ p : Σ k : Fin (t + 1), Fin (blockSizes F k),
        ∏ q ∈ Finset.univ.filter (fun q ↦ E p < E q), (v (E q) - v (E p))) =
      (∏ p : Σ k : Fin (t + 1), Fin (blockSizes F k),
          ∏ r₂ ∈ Finset.Ioi p.2, (v (E ⟨p.1, r₂⟩) - v (E p))) *
        ∏ p : Σ k : Fin (t + 1), Fin (blockSizes F k),
          ∏ q ∈ Finset.univ.filter (fun q : Σ k : Fin (t + 1), Fin (blockSizes F k) ↦
              p.1 < q.1),
            (v (E q) - v (E p)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ hsplit_inner p
  rw [hsplit_all]
  congr 1
  · rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Matrix.det_vandermonde]
  · rw [Fintype.prod_sigma, Fin.prod_univ_castSucc]
    have hlast :
        ∏ r : Fin (blockSizes F (Fin.last t)),
          ∏ q ∈ Finset.univ.filter (fun q : Σ k : Fin (t + 1), Fin (blockSizes F k) ↦
              Fin.last t < q.1),
            (v (E q) - v (E ⟨Fin.last t, r⟩)) = 1 := by
      refine Finset.prod_eq_one fun r _ ↦ ?_
      have hfilt : Finset.univ.filter (fun q : Σ k : Fin (t + 1), Fin (blockSizes F k) ↦
          Fin.last t < q.1) = ∅ := by
        ext q; simp [not_lt_of_ge (Fin.le_last q.1)]
      rw [hfilt, Finset.prod_empty]
    rw [hlast, mul_one]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hcast : blockSizes F i.castSucc = icdeg F i := blockSizes_castSucc F i
    refine Finset.prod_bij (fun r _ ↦ Fin.cast hcast r) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.cast_injective _ h)
      (fun r _ ↦ ⟨Fin.cast hcast.symm r, Finset.mem_univ _, by simp⟩) fun r _ ↦ ?_
    have hr_cast : Fin.cast hcast.symm (Fin.cast hcast r) = r := by simp
    rw [hr_cast]
    have hG :
        (deformedGcd F i.succ).eval (v (E ⟨i.castSucc, r⟩)) =
          ∏ q ∈ Finset.univ.filter (fun q : Σ k : Fin (t + 1), Fin (blockSizes F k) ↦
              i.castSucc < q.1),
            (v (E ⟨i.castSucc, r⟩) - v (E q)) := by
      rw [deformedGcd_def, Polynomial.eval_prod]
      refine (Finset.prod_bij (fun q _ ↦ E q) (fun q hq ↦ ?_)
        (fun _ _ _ _ h ↦ E.injective h) (fun c hc ↦ ?_) (fun q _ ↦ by simp [v])).symm
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact (blockEquiv_le_iff F hF₀ i.succ q).mpr (Fin.castSucc_lt_iff_succ_le.mp hq)
      · refine ⟨E.symm c, ?_, E.apply_symm_apply c⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact Fin.castSucc_lt_iff_succ_le.mpr
          ((blockEquiv_le_iff F hF₀ i.succ (E.symm c)).mp (by simpa [E] using hc))
    have hcard :
        (Finset.univ.filter (fun q : Σ k : Fin (t + 1), Fin (blockSizes F k) ↦
            i.castSucc < q.1)).card =
          (incrementalGcd F i.succ).natDegree := by
      have hcard_c :
          (Finset.univ.filter (fun c : Fin (F 0).natDegree ↦
              (F 0).natDegree - (incrementalGcd F i.succ).natDegree ≤ c.1)).card =
            (incrementalGcd F i.succ).natDegree := by
        have hdeg_le : (incrementalGcd F i.succ).natDegree ≤ (F 0).natDegree := by
          have h := natDegree_incrementalGcd_antitone F hF₀ (Fin.zero_le i.succ)
          dsimp only at h; rwa [natDegree_incrementalGcd_zero] at h
        refine Eq.trans ?_ (Finset.card_range (incrementalGcd F i.succ).natDegree)
        refine Finset.card_bij
          (fun c _ ↦ c.1 - ((F 0).natDegree - (incrementalGcd F i.succ).natDegree))
          (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ h ↦ ?_) (fun m hm ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          rw [Finset.mem_range]; omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
          ext; omega
        · rw [Finset.mem_range] at hm
          refine ⟨⟨(F 0).natDegree - (incrementalGcd F i.succ).natDegree + m, by omega⟩,
            ?_, by dsimp only; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [← hcard_c]
      refine Finset.card_bij (fun q _ ↦ E q) (fun q hq ↦ ?_)
        (fun _ _ _ _ h ↦ E.injective h) (fun c hc ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact (blockEquiv_le_iff F hF₀ i.succ q).mpr (Fin.castSucc_lt_iff_succ_le.mp hq)
      · refine ⟨E.symm c, ?_, E.apply_symm_apply c⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact Fin.castSucc_lt_iff_succ_le.mpr
          ((blockEquiv_le_iff F hF₀ i.succ (E.symm c)).mp (by simpa [E] using hc))
    rw [hG, ← hcard, ← Finset.prod_const (-1 : B), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    ring

/-! ### Nonvanishing and GCD identity at `icdeg F` -/

/-- The incremental cofactor degree tuple $\theta = \mathrm{icdeg}(F)$ satisfies $s_\theta(F) \ne 0$
and $\gcd(F) = S_\theta(F) / s_\theta(F)$ whenever $F_0 \ne 0$. -/
theorem lem_part_a {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    subresultant F (icdeg F) ≠ 0 ∧
      polyTupleGcd F = subresultantPoly F (icdeg F) / Polynomial.C (subresultant F (icdeg F)) := by
  let θ := icdeg F
  let d₀ := (F 0).natDegree
  let e_t := (polyTupleGcd F).natDegree
  let B := MvPolynomial (Fin d₀) K
  let α := coherentRoots F hF₀
  have hθ_sum : ∑ i : Fin t, θ i = d₀ - e_t := sum_icdeg_eq F hF₀
  have he_t_le : e_t ≤ d₀ := by
    have h := natDegree_incrementalGcd_antitone F hF₀ (Fin.zero_le (Fin.last t))
    dsimp only at h; rwa [natDegree_incrementalGcd_zero, ← polyTupleGcd_def] at h
  have hθ_le : ∑ i : Fin t, θ i ≤ d₀ := sum_icdeg_le F hF₀
  let γ' : Fin (t + 1) → ℕ := Fin.snoc θ (e_t + 1)
  have hsum' : ∑ k : Fin (t + 1), γ' k = d₀ + 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [γ', Fin.snoc_castSucc, Fin.snoc_last]; omega
  let equivBlock : (Σ k : Fin (t + 1), Fin (γ' k)) ≃ Fin (d₀ + 1) :=
    (finSigmaEquiv γ').trans (finCongr hsum')
  have hblock_val :
      ∀ (k : Fin (t + 1)) (r : Fin (γ' k)),
        (equivBlock ⟨k, r⟩).1 = (d₀ - (incrementalGcd F k).natDegree) + r.1 := by
    intro k r
    change (finSigmaEquiv γ' ⟨k, r⟩).1 = _
    rw [finSigmaEquiv_val]
    have hsum_eq : ∑ j ∈ Finset.univ.filter (· < k), γ' j =
        ∑ j ∈ Finset.univ.filter (· < k), blockSizes F j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ne : j ≠ Fin.last t := by
        intro heq; have hlt := (Finset.mem_filter.mp hj).2
        rw [heq] at hlt; exact (not_lt_of_ge (Fin.le_last k)) hlt
      obtain ⟨j', hj'⟩ := Fin.exists_castSucc_eq.mpr hj_ne
      subst hj'; simp [γ', blockSizes_castSucc, θ]
    rw [hsum_eq, sum_filter_lt_blockSizes F hF₀ k]
  let M : Matrix (Fin (d₀ + 1)) (Fin (d₀ + 1)) B[X] := deformedNumMatrix F hF₀ θ hθ_le
  let M' : Matrix (Σ k : Fin (t + 1), Fin (γ' k)) (Σ k : Fin (t + 1), Fin (γ' k)) B[X] :=
    M.submatrix equivBlock equivBlock
  have hM'_det : M'.det = M.det := Matrix.det_submatrix_equiv_self equivBlock M
  have hrow_inl :
      ∀ (i : Fin t) (r : Fin (γ' i.castSucc)),
        (subresNumRowEquiv θ hθ_le).symm (equivBlock ⟨i.castSucc, r⟩) =
          Sum.inl ⟨i, Fin.cast (by simp [γ', θ]) r⟩ := by
    intro i r
    rw [Equiv.symm_apply_eq]; ext
    rw [subresNumRowEquiv_inl_val, hblock_val, finSigmaEquiv_val]
    simp only [Fin.val_cast]
    have h1 :
        ∑ j ∈ Finset.univ.filter (· < i), θ j =
          ∑ j ∈ Finset.univ.filter (· < i.castSucc), blockSizes F j := by
      refine Finset.sum_bij (fun j _ ↦ j.castSucc)
        (fun j hj ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
        (fun k hk ↦ by
          have hk' : k < i.castSucc := (Finset.mem_filter.mp hk).2
          have hne : k ≠ Fin.last t := (lt_of_lt_of_le hk' (Fin.le_last _)).ne
          obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Fin.castSucc_lt_castSucc_iff.mp hk'⟩, rfl⟩)
        (fun j _ ↦ by simp [blockSizes_castSucc, θ])
    rw [h1, sum_filter_lt_blockSizes F hF₀ i.castSucc]
  have heps_eq : e_t + 1 = 1 + d₀ - ∑ i : Fin t, θ i := by omega
  have hrow_inr :
      ∀ (r : Fin (γ' (Fin.last t))),
        (subresNumRowEquiv θ hθ_le).symm (equivBlock ⟨Fin.last t, r⟩) =
          Sum.inr (Fin.cast (by simp only [γ', Fin.snoc_last]; exact heps_eq) r) := by
    intro r
    rw [Equiv.symm_apply_eq]; ext
    rw [subresNumRowEquiv_inr_val, hblock_val, ← polyTupleGcd_def]
    simp only [Fin.val_cast]; omega
  have hcol_lt :
      ∀ (k : Fin (t + 1)) (r : Fin (γ' k)) (hle : (equivBlock ⟨k, r⟩).1 < d₀),
        equivBlock ⟨k, r⟩ = Fin.castSucc ⟨(equivBlock ⟨k, r⟩).1, hle⟩ := by
    intro _ _ _; ext; rfl
  have hcol_last :
      ∀ (r : Fin (γ' (Fin.last t))), r.1 = e_t →
        equivBlock ⟨Fin.last t, r⟩ = Fin.last d₀ := by
    intro r hr; ext
    rw [hblock_val, ← polyTupleGcd_def, hr]
    change d₀ - e_t + e_t = d₀; omega
  have hBT : M'.BlockTriangular (OrderDual.toDual ∘ Sigma.fst) := by
    rintro ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ hlt
    have hk_lt : k₁ < k₂ := OrderDual.ofDual_lt_ofDual.mpr hlt
    have hk₁_ne : k₁ ≠ Fin.last t := (lt_of_lt_of_le hk_lt (Fin.le_last k₂)).ne
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hk₁_ne
    have hrow := hrow_inl i r₁
    by_cases hlt_d0 : (equivBlock ⟨k₂, r₂⟩).1 < d₀
    · dsimp only [M', M]
      rw [Matrix.submatrix_apply, hcol_lt k₂ r₂ hlt_d0,
        deformedNumMatrix_apply_of_inl_castSucc F hF₀ θ hθ_le hrow]
      have hge : d₀ - (incrementalGcd F i.succ).natDegree ≤ (equivBlock ⟨k₂, r₂⟩).1 := by
        rw [hblock_val]
        have hdeg_le : (incrementalGcd F k₂).natDegree ≤ (incrementalGcd F i.succ).natDegree := by
          have h := natDegree_incrementalGcd_antitone F hF₀ (Fin.castSucc_lt_iff_succ_le.mp hk_lt)
          dsimp only at h; exact h
        have hdeg_le0 : (incrementalGcd F i.succ).natDegree ≤ d₀ := by
          have h := natDegree_incrementalGcd_antitone F hF₀ (Fin.zero_le i.succ)
          dsimp only at h; rwa [natDegree_incrementalGcd_zero] at h
        omega
      rw [deformedTuple_succ_eval_X_eq_zero F i hge, mul_zero, Polynomial.C_0]
    · have hk₂_last : k₂ = Fin.last t := by
        by_contra hne
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
        have hr₂ : r₂.1 < θ j := by simpa [γ'] using r₂.2
        have hsum_le : d₀ - (incrementalGcd F j.castSucc).natDegree + θ j ≤ d₀ := by
          have hle_deg := natDegree_incrementalGcd_antitone F hF₀ (Fin.castSucc_le_succ j)
          dsimp only at hle_deg
          have h3 : (incrementalGcd F j.castSucc).natDegree ≤ d₀ := by
            have h' := natDegree_incrementalGcd_antitone F hF₀ (Fin.zero_le j.castSucc)
            dsimp only at h'; rwa [natDegree_incrementalGcd_zero] at h'
          have hic := icdeg_eq_sub F hF₀ j
          dsimp only [θ, d₀] at *
          omega
        rw [hblock_val] at hlt_d0; omega
      subst hk₂_last
      have hr₂_last : r₂.1 = e_t := by
        have h1 := hblock_val (Fin.last t) r₂
        rw [← polyTupleGcd_def] at h1
        have hr₂_lt : r₂.1 < e_t + 1 := by simpa [γ'] using r₂.2
        dsimp only [d₀, e_t] at *; omega
      dsimp only [M', M]
      rw [Matrix.submatrix_apply, hcol_last r₂ hr₂_last,
        deformedNumMatrix_apply_of_inl_last F hF₀ θ hθ_le hrow]
  have hdet_prod :
      M.det = ∏ k : Fin (t + 1), (M'.toSquareBlock (OrderDual.toDual ∘ Sigma.fst)
          (OrderDual.toDual k)).det := by
    rw [← hM'_det, hBT.det_fintype]
    exact Fintype.prod_equiv OrderDual.ofDual _ _ fun _ ↦ rfl
  let E := blockEquiv F hF₀
  let v : Fin d₀ → B := MvPolynomial.X
  have hblock_castSucc :
      ∀ i : Fin t,
        (M'.toSquareBlock (OrderDual.toDual ∘ Sigma.fst)
            (OrderDual.toDual i.castSucc)).det =
          Polynomial.C
            ((Matrix.vandermonde (fun r : Fin (blockSizes F i.castSucc) ↦
                v (E ⟨i.castSucc, r⟩))).det *
              ∏ r : Fin (θ i), (deformedTuple F i.succ).eval
                (v (E ⟨i.castSucc, Fin.cast (blockSizes_castSucc F i).symm r⟩))) := by
    intro i
    have hγi : γ' i.castSucc = θ i := by simp [γ', θ]
    have hbi : blockSizes F i.castSucc = θ i := blockSizes_castSucc F i
    let eSub : Fin (θ i) ≃ { a : Σ k, Fin (γ' k) // (OrderDual.toDual ∘ Sigma.fst) a =
        OrderDual.toDual i.castSucc } :=
      { toFun := fun r ↦ ⟨⟨i.castSucc, Fin.cast hγi.symm r⟩, rfl⟩
        invFun := fun s ↦ Fin.cast (by rw [OrderDual.toDual_inj.mp s.2, hγi]) s.1.2
        left_inv := fun r ↦ by ext; rfl
        right_inv := fun ⟨⟨k, r⟩, hk⟩ ↦ by
          have hk' : k = i.castSucc := OrderDual.toDual_inj.mp hk
          subst hk'; apply Subtype.ext; congr 1 }
    rw [← Matrix.det_reindex_self eSub.symm]
    let A : Matrix (Fin (θ i)) (Fin (θ i)) B[X] :=
      Matrix.of fun r s ↦ Polynomial.C (v (E ⟨i.castSucc, Fin.cast hbi.symm s⟩) ^ r.1)
    let w : Fin (θ i) → B[X] :=
      fun s ↦ Polynomial.C
        ((deformedTuple F i.succ).eval (v (E ⟨i.castSucc, Fin.cast hbi.symm s⟩)))
    have hmat :
        Matrix.reindex eSub.symm eSub.symm
            (M'.toSquareBlock (OrderDual.toDual ∘ Sigma.fst) (OrderDual.toDual i.castSucc)) =
          Matrix.of fun r s ↦ w s * A r s := by
      refine Matrix.ext fun r s ↦ ?_
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.toSquareBlock_def, Matrix.of_apply, eSub, M', M, Equiv.coe_fn_mk]
      have hlt_d0 : (equivBlock ⟨i.castSucc, Fin.cast hγi.symm s⟩).1 < d₀ := by
        rw [hblock_val, Fin.val_cast]
        have hs : s.1 < θ i := s.2
        have hle_deg := natDegree_incrementalGcd_antitone F hF₀ (Fin.castSucc_le_succ i)
        dsimp only at hle_deg
        have h3 : (incrementalGcd F i.castSucc).natDegree ≤ d₀ := by
          have h' := natDegree_incrementalGcd_antitone F hF₀ (Fin.zero_le i.castSucc)
          dsimp only at h'; rwa [natDegree_incrementalGcd_zero] at h'
        have hic := icdeg_eq_sub F hF₀ i
        dsimp only [θ, d₀] at *
        omega
      have hEeq : (⟨(equivBlock ⟨i.castSucc, Fin.cast hγi.symm s⟩).1, hlt_d0⟩ : Fin d₀) =
          E ⟨i.castSucc, Fin.cast hbi.symm s⟩ := by
        ext; rw [hblock_val, blockEquiv_val]; rfl
      rw [hcol_lt i.castSucc _ hlt_d0,
        deformedNumMatrix_apply_of_inl_castSucc F hF₀ θ hθ_le (hrow_inl i _), hEeq]
      dsimp only [A, w, Matrix.of_apply]
      rw [← Polynomial.C_mul]
      congr 1
      rw [Fin.val_cast, Fin.val_cast, mul_comm]
    rw [hmat, Matrix.det_mul_row]
    have hA_eq : A = (Matrix.vandermonde (fun s ↦
        Polynomial.C (v (E ⟨i.castSucc, Fin.cast hbi.symm s⟩)))).transpose := by
      ext r s; simp [A, Matrix.vandermonde_apply, Polynomial.C_pow]
    rw [hA_eq, Matrix.det_transpose]
    have hvand :
        (Matrix.vandermonde (fun s ↦
            Polynomial.C (v (E ⟨i.castSucc, Fin.cast hbi.symm s⟩)))).det =
          Polynomial.C ((Matrix.vandermonde (fun r : Fin (blockSizes F i.castSucc) ↦
            v (E ⟨i.castSucc, r⟩))).det) := by
      conv_lhs => rw [← Matrix.det_submatrix_equiv_self (finCongr hbi.symm).symm]
      have hmap : (Matrix.vandermonde fun s : Fin (θ i) ↦
            Polynomial.C (v (E ⟨i.castSucc, Fin.cast hbi.symm s⟩))).submatrix
          (finCongr hbi.symm).symm (finCongr hbi.symm).symm =
          (Polynomial.C : B →+* B[X]).mapMatrix
            (Matrix.vandermonde fun r : Fin (blockSizes F i.castSucc) ↦
              v (E ⟨i.castSucc, r⟩)) := by
        ext r s
        simp only [Matrix.submatrix_apply, Matrix.vandermonde_apply, RingHom.mapMatrix_apply,
          Matrix.map_apply, map_pow]
        congr 2
      rw [hmap, ← RingHom.map_det]
    have hprod_w :
        ∏ s : Fin (θ i), w s =
          Polynomial.C (∏ r : Fin (θ i),
            (deformedTuple F i.succ).eval
              (v (E ⟨i.castSucc, Fin.cast (blockSizes_castSucc F i).symm r⟩))) := by
      rw [map_prod]
    rw [hvand, hprod_w, ← Polynomial.C_mul, mul_comm]
  have hblock_last :
      (M'.toSquareBlock (OrderDual.toDual ∘ Sigma.fst)
          (OrderDual.toDual (Fin.last t))).det =
        Polynomial.C ((Matrix.vandermonde (fun r : Fin (blockSizes F (Fin.last t)) ↦
            v (E ⟨Fin.last t, r⟩))).det) *
          deformedGcd F (Fin.last t) := by
    have hγt : γ' (Fin.last t) = e_t + 1 := by simp [γ']
    have hbt : blockSizes F (Fin.last t) = e_t := blockSizes_last F
    let eSub : Fin (e_t + 1) ≃ { a : Σ k, Fin (γ' k) // (OrderDual.toDual ∘ Sigma.fst) a =
        OrderDual.toDual (Fin.last t) } :=
      { toFun := fun r ↦ ⟨⟨Fin.last t, Fin.cast hγt.symm r⟩, rfl⟩
        invFun := fun s ↦ Fin.cast (by rw [OrderDual.toDual_inj.mp s.2, hγt]) s.1.2
        left_inv := fun r ↦ by ext; rfl
        right_inv := fun ⟨⟨k, r⟩, hk⟩ ↦ by
          have hk' : k = Fin.last t := OrderDual.toDual_inj.mp hk
          subst hk'; apply Subtype.ext; congr 1 }
    rw [← Matrix.det_reindex_self eSub.symm]
    let u₀ : Fin e_t → B[X] :=
      fun c' ↦ Polynomial.C (v (E ⟨Fin.last t, Fin.cast hbt.symm c'⟩))
    have hmat :
        Matrix.reindex eSub.symm eSub.symm
            (M'.toSquareBlock (OrderDual.toDual ∘ Sigma.fst) (OrderDual.toDual (Fin.last t))) =
          (Matrix.vandermonde (Fin.snoc u₀ Polynomial.X)).transpose := by
      refine Matrix.ext fun r s ↦ ?_
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.toSquareBlock_def, Matrix.of_apply, eSub, M', M, Equiv.coe_fn_mk,
        Matrix.transpose_apply, Matrix.vandermonde_apply]
      refine Fin.lastCases ?_ (fun c' ↦ ?_) s
      · have hr_last' : equivBlock ⟨Fin.last t, Fin.cast hγt.symm (Fin.last e_t)⟩ =
            Fin.last d₀ := by
          ext; rw [hblock_val, ← polyTupleGcd_def]
          change d₀ - e_t + e_t = d₀; omega
        rw [hr_last', deformedNumMatrix_apply_of_inr_last F hF₀ θ hθ_le (hrow_inr _),
          Fin.snoc_last]; rfl
      · have hlt_d0 : (equivBlock ⟨Fin.last t, Fin.cast hγt.symm c'.castSucc⟩).1 < d₀ := by
          rw [hblock_val, ← polyTupleGcd_def]
          change d₀ - e_t + c'.1 < d₀; have hc' : c'.1 < e_t := c'.2; omega
        have hEeq :
            (⟨(equivBlock ⟨Fin.last t, Fin.cast hγt.symm c'.castSucc⟩).1, hlt_d0⟩ : Fin d₀) =
              E ⟨Fin.last t, Fin.cast hbt.symm c'⟩ := by
          ext; rw [hblock_val, blockEquiv_val, ← polyTupleGcd_def]; rfl
        rw [hcol_lt (Fin.last t) _ hlt_d0,
          deformedNumMatrix_apply_of_inr_castSucc F hF₀ θ hθ_le (hrow_inr _), hEeq,
          Fin.snoc_castSucc]
        simp [u₀, v, Polynomial.C_pow]
    rw [hmat, Matrix.det_transpose, det_vandermonde_snoc]
    have hvand :
        (Matrix.vandermonde u₀).det =
          Polynomial.C ((Matrix.vandermonde (fun r : Fin (blockSizes F (Fin.last t)) ↦
            v (E ⟨Fin.last t, r⟩))).det) := by
      conv_lhs => rw [← Matrix.det_submatrix_equiv_self (finCongr hbt.symm).symm]
      have hmap : (Matrix.vandermonde u₀).submatrix (finCongr hbt.symm).symm
            (finCongr hbt.symm).symm =
          (Polynomial.C : B →+* B[X]).mapMatrix
            (Matrix.vandermonde fun r : Fin (blockSizes F (Fin.last t)) ↦
              v (E ⟨Fin.last t, r⟩)) := by
        ext r s
        simp only [Matrix.submatrix_apply, Matrix.vandermonde_apply, RingHom.mapMatrix_apply,
          Matrix.map_apply, map_pow, u₀]
        congr 2
      rw [hmap, ← RingHom.map_det]
    have hgcd_prod : ∏ c' : Fin e_t, (Polynomial.X - u₀ c') = deformedGcd F (Fin.last t) := by
      rw [deformedGcd_def]
      refine Finset.prod_bij (fun c' _ ↦ E ⟨Fin.last t, Fin.cast hbt.symm c'⟩)
        (fun c' _ ↦ ?_) (fun c₁ _ c₂ _ h ↦ ?_) (fun c hc ↦ ?_) (fun c' _ ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (blockEquiv_le_iff F hF₀ (Fin.last t) _).mpr le_rfl
      · exact Fin.ext (congrArg (fun p : Σ k, Fin (blockSizes F k) ↦ p.2.1) (E.injective h))
      · obtain ⟨⟨k, r⟩, hkr⟩ := E.surjective c
        have hk : Fin.last t ≤ k :=
          (blockEquiv_le_iff F hF₀ (Fin.last t) ⟨k, r⟩).mp (by
            simpa [← hkr] using (Finset.mem_filter.mp hc).2)
        have hkeq : k = Fin.last t := le_antisymm (Fin.le_last k) hk
        subst hkeq
        exact ⟨Fin.cast hbt r, Finset.mem_univ _, by simpa using hkr⟩
      · simp [u₀, v]
    rw [hvand, hgcd_prod, mul_comm]
  rw [Fin.prod_univ_castSucc] at hdet_prod
  simp_rw [hblock_castSucc, hblock_last] at hdet_prod
  let H : Fin t → K[X] := fun i ↦ F i.succ / incrementalGcd F i.succ
  have hF_eval :
      ∀ (i : Fin t) (r : Fin (θ i)),
        (deformedTuple F i.succ).eval
            (v (E ⟨i.castSucc, Fin.cast (blockSizes_castSucc F i).symm r⟩)) =
          (deformedGcd F i.succ).eval
              (v (E ⟨i.castSucc, Fin.cast (blockSizes_castSucc F i).symm r⟩)) *
            ((H i).map MvPolynomial.C).eval
              (v (E ⟨i.castSucc, Fin.cast (blockSizes_castSucc F i).symm r⟩)) := by
    intro i r
    rw [deformedTuple_succ, Polynomial.eval_mul]
  let u : B := ∏ i : Fin t, ∏ _ : Fin (θ i), (-1 : B) ^ (incrementalGcd F i.succ).natDegree
  have hu_sq : u * u = 1 := by
    dsimp [u]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  let P_H : B := ∏ i : Fin t, ∏ r : Fin (θ i),
    ((H i).map MvPolynomial.C).eval
      (v (E ⟨i.castSucc, Fin.cast (blockSizes_castSucc F i).symm r⟩))
  have hM_eq :
      M.det = Polynomial.C ((Matrix.vandermonde v).det * u * P_H) * deformedGcd F (Fin.last t) := by
    rw [hdet_prod]
    have hV_split := det_vandermonde_block_decomp F hF₀
    dsimp only at hV_split
    rw [Fin.prod_univ_castSucc] at hV_split
    have hprod_C :
        (∏ i : Fin t, Polynomial.C
            ((Matrix.vandermonde (fun r : Fin (blockSizes F i.castSucc) ↦
                v (E ⟨i.castSucc, r⟩))).det *
              ∏ r : Fin (θ i), (deformedTuple F i.succ).eval
                (v (E ⟨i.castSucc, Fin.cast (blockSizes_castSucc F i).symm r⟩)))) *
          (Polynomial.C ((Matrix.vandermonde (fun r : Fin (blockSizes F (Fin.last t)) ↦
              v (E ⟨Fin.last t, r⟩))).det) * deformedGcd F (Fin.last t)) =
          Polynomial.C
            (((∏ i : Fin t, (Matrix.vandermonde (fun r : Fin (blockSizes F i.castSucc) ↦
                v (E ⟨i.castSucc, r⟩))).det) *
              (Matrix.vandermonde (fun r : Fin (blockSizes F (Fin.last t)) ↦
                v (E ⟨Fin.last t, r⟩))).det) *
              ∏ i : Fin t, ∏ r : Fin (θ i),
                (deformedTuple F i.succ).eval
                  (v (E ⟨i.castSucc, Fin.cast (blockSizes_castSucc F i).symm r⟩))) *
            deformedGcd F (Fin.last t) := by
      rw [← map_prod Polynomial.C, ← mul_assoc, ← Polynomial.C_mul, Finset.prod_mul_distrib]
      congr 2; ring
    rw [hprod_C]
    congr 2
    have h_eval_prod :
        ∏ i : Fin t, ∏ r : Fin (θ i),
            (deformedTuple F i.succ).eval
              (v (E ⟨i.castSucc, Fin.cast (blockSizes_castSucc F i).symm r⟩)) =
          (∏ i : Fin t, ∏ r : Fin (θ i),
              (deformedGcd F i.succ).eval
                (v (E ⟨i.castSucc, Fin.cast (blockSizes_castSucc F i).symm r⟩))) * P_H := by
      dsimp only [P_H]
      simp_rw [hF_eval, Finset.prod_mul_distrib]
    rw [h_eval_prod]
    have hV_eq :
        (Matrix.vandermonde v).det * u =
          ((∏ i : Fin t, (Matrix.vandermonde (fun r : Fin (blockSizes F i.castSucc) ↦
              v (E ⟨i.castSucc, r⟩))).det) *
            (Matrix.vandermonde (fun r : Fin (blockSizes F (Fin.last t)) ↦
              v (E ⟨Fin.last t, r⟩))).det) *
            ∏ i : Fin t, ∏ r : Fin (θ i),
              (deformedGcd F i.succ).eval
                (v (E ⟨i.castSucc, Fin.cast (blockSizes_castSucc F i).symm r⟩)) := by
      rw [hV_split]
      have hG_sign :
          (∏ i : Fin t, ∏ r : Fin (θ i),
              ((-1 : B) ^ (incrementalGcd F i.succ).natDegree *
                (deformedGcd F i.succ).eval
                  (v (E ⟨i.castSucc, Fin.cast (blockSizes_castSucc F i).symm r⟩)))) =
            u * ∏ i : Fin t, ∏ r : Fin (θ i),
              (deformedGcd F i.succ).eval
                (v (E ⟨i.castSucc, Fin.cast (blockSizes_castSucc F i).symm r⟩)) := by
        dsimp only [u]
        simp_rw [Finset.prod_mul_distrib]
      rw [hG_sign]
      calc
        ((∏ i : Fin t, (Matrix.vandermonde (fun r : Fin (blockSizes F i.castSucc) ↦
              v (E ⟨i.castSucc, r⟩))).det) *
            (Matrix.vandermonde (fun r : Fin (blockSizes F (Fin.last t)) ↦
              v (E ⟨Fin.last t, r⟩))).det) *
            (u * ∏ i : Fin t, ∏ r : Fin (θ i),
              (deformedGcd F i.succ).eval
                (v (E ⟨i.castSucc, Fin.cast (blockSizes_castSucc F i).symm r⟩))) * u =
          ((∏ i : Fin t, (Matrix.vandermonde (fun r : Fin (blockSizes F i.castSucc) ↦
              v (E ⟨i.castSucc, r⟩))).det) *
            (Matrix.vandermonde (fun r : Fin (blockSizes F (Fin.last t)) ↦
              v (E ⟨Fin.last t, r⟩))).det) *
            (u * u) * ∏ i : Fin t, ∏ r : Fin (θ i),
              (deformedGcd F i.succ).eval
                (v (E ⟨i.castSucc, Fin.cast (blockSizes_castSucc F i).symm r⟩)) := by ring
        _ = _ := by rw [hu_sq, mul_one]
    rw [← mul_assoc, ← hV_eq]
  have hquot_B :
      evalToDeformedRing F hF₀
          (subresVandermondeQuot (deformedTuple F) θ
            ((deformedTuple_zero_natDegree F hF₀).symm ▸ hθ_le)) =
        Polynomial.C (u * P_H) * deformedGcd F (Fin.last t) := by
    have hmul := det_deformedNumMatrix_eq F hF₀ θ hθ_le
    change M.det = _ at hmul
    rw [hM_eq] at hmul
    have hvand_ne : Polynomial.C (Matrix.vandermonde v).det ≠ (0 : B[X]) := by
      rw [Ne, Polynomial.C_eq_zero]
      exact Matrix.det_vandermonde_ne_zero_iff.mpr (fun m n h ↦ (MvPolynomial.X_inj m n).mp h)
    refine mul_right_cancel₀ hvand_ne ?_
    rw [← hmul, Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_mul]; ring
  have hquot_K :
      MvPolynomial.eval (fun c ↦ Polynomial.C (α c)) (subresVandermondeQuot F θ hθ_le) =
        Polynomial.C (MvPolynomial.eval α (u * P_H)) * polyTupleGcd F := by
    rw [← evalToDeformedRing_subresVandermondeQuot_map F hF₀ θ hθ_le, hquot_B,
      Polynomial.map_mul, Polynomial.map_C]
    congr 1
    rw [deformedGcd_def, Polynomial.map_prod, polyTupleGcd_def]
    conv_rhs => rw [incrementalGcd_eq_prod_coherentRoots F hF₀ (Fin.last t)]
    exact Finset.prod_congr rfl fun c _ ↦ by simp
  have hdelta_nonneg : 0 ≤ deltaZero F θ := deltaZero_icdeg_nonneg F hF₀
  let c_lead : K := (F 0).leadingCoeff ^ (deltaZero F θ).toNat * MvPolynomial.eval α (u * P_H)
  have hS_eq : subresultantPoly F θ = Polynomial.C c_lead * polyTupleGcd F := by
    rw [subresultantPoly_eq_subresultantPolyOfRoots F θ α hF₀
        (poly_zero_eq_prod_coherentRoots F hF₀),
      subresultantPolyOfRoots_def, dite_eq_left hθ_le, ite_eq_left hdelta_nonneg, hquot_K]
    simp only [c_lead, Polynomial.C_mul, mul_assoc]
  have hc_lead_ne : c_lead ≠ 0 := by
    have hlc_ne : (F 0).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF₀
    have hu_ne : MvPolynomial.eval α u ≠ 0 := by
      intro h0
      have h1 := congrArg (MvPolynomial.eval α) hu_sq
      rw [map_mul, h0, zero_mul, map_one] at h1
      exact zero_ne_one h1
    have hPH_ne : MvPolynomial.eval α P_H ≠ 0 := by
      dsimp [P_H]
      rw [map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      rw [map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_
      have heval_eq :
          MvPolynomial.eval α (((H i).map MvPolynomial.C).eval
              (v (E ⟨i.castSucc, Fin.cast (blockSizes_castSucc F i).symm r⟩))) =
            (H i).eval (α (E ⟨i.castSucc, Fin.cast (blockSizes_castSucc F i).symm r⟩)) := by
        rw [Polynomial.eval_map, Polynomial.hom_eval₂]
        have hid : (MvPolynomial.eval α).comp MvPolynomial.C = RingHom.id K := by ext x; simp
        simp [v, hid]
      rw [heval_eq]
      intro hH0
      obtain ⟨a, b, hab⟩ := isCoprime_incrementalCofactor_div F hF₀ i
      have hC0 :
          (incrementalCofactor F i).eval
            (α (E ⟨i.castSucc, Fin.cast (blockSizes_castSucc F i).symm r⟩)) = 0 :=
        factor_eval_coherentRoot F hF₀ i r
      have h1 := congrArg
        (Polynomial.eval (α (E ⟨i.castSucc, Fin.cast (blockSizes_castSucc F i).symm r⟩))) hab
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at h1
      change _ * (incrementalCofactor F i).eval _ + _ * (H i).eval _ = 1 at h1
      rw [hC0, hH0, mul_zero, mul_zero, add_zero] at h1
      exact zero_ne_one h1
    dsimp [c_lead]; rw [map_mul]
    exact mul_ne_zero (pow_ne_zero _ hlc_ne) (mul_ne_zero hu_ne hPH_ne)
  have hs_eq : subresultant F θ = c_lead := by
    rw [subresultant_def, subresultantOfRoots_def, ← subresultantPoly_def, hS_eq,
      Polynomial.coeff_C_mul]
    have hdeg_eq : d₀ - ∑ i : Fin t, θ i = (polyTupleGcd F).natDegree := by rw [hθ_sum]; omega
    rw [show (F 0).natDegree - ∑ i : Fin t, θ i = (polyTupleGcd F).natDegree from hdeg_eq,
      Polynomial.coeff_natDegree, (polyTupleGcd_monic F hF₀).leadingCoeff, mul_one]
  refine ⟨hs_eq.symm ▸ hc_lead_ne, ?_⟩
  rw [hS_eq, ← hs_eq, Polynomial.div_C, mul_comm (Polynomial.C (subresultant F θ)), mul_assoc,
    ← Polynomial.C_mul, mul_inv_cancel₀ (hs_eq.symm ▸ hc_lead_ne), Polynomial.C_1, mul_one]

/-- Proportionality identity $S_\theta(F) = s_\theta(F) \gcd(F)$ at $\theta = \mathrm{icdeg}(F)$
whenever $F_0 \ne 0$. -/
theorem subresultantPoly_icdeg_eq {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    subresultantPoly F (icdeg F) =
      Polynomial.C (subresultant F (icdeg F)) * polyTupleGcd F := by
  have h := lem_part_a F hF₀
  calc
    subresultantPoly F (icdeg F) =
        Polynomial.C (subresultant F (icdeg F)) *
          (subresultantPoly F (icdeg F) / Polynomial.C (subresultant F (icdeg F))) := by
      rw [Polynomial.div_C, mul_left_comm, ← Polynomial.C_mul, mul_inv_cancel₀ h.1,
        Polynomial.C_1, mul_one]
    _ = Polynomial.C (subresultant F (icdeg F)) * polyTupleGcd F := by rw [← h.2]

end Papers.arxiv_2112_15370

end
