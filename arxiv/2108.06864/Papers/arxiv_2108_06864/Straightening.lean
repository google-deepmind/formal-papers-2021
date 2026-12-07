module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew R. Linshaw, Bailin Song, "Standard
   monomials and invariant theory for arc spaces I: general linear group", arXiv:2108.06864,
   https://arxiv.org/abs/2108.06864, DOI: https://doi.org/10.1142/s021919972350013x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.Properties
public import Papers.arxiv_2108_06864.ArcSpacePresentation
public import Papers.arxiv_2108_06864.DoubleTableaux
public import Papers.arxiv_2108_06864.StraighteningStep

/-!
# Straightening Algorithm, Standard Monomial Bases, and Integrality of $J_\infty(D_h(K))$

Completion of the straightening algorithm (Lemmas 2.12–2.13), standard monomial bases of
$\mathfrak{R}_h$ and $K[J_\infty(D_h(K))]$ (Theorem 1.6 and Corollary 1.7), injectivity of
$Q_h$ and $Q_h^K$ with standard basis of $\mathfrak{C}$ (Theorem 3.4), and domain / scheme
integrality of $\mathfrak{R}_h$ and $J_\infty(D_h(K))$ (Corollary 3.5 and Theorem 4.4) under
standard Lean axioms:

1. **Straightening of arbitrary non-standard monomial words**:
   `not_isStandardMinorWord_mem_bihomogPrecedingSpan` and
   `not_isStandardMinorWord_mem_precedingMinorWordSpan` (Lemma 2.12 / `lem:base0`), and spanning
   of $\mathfrak{R}^R$ and $\mathfrak{R}^R_h$ by standard monomials (Lemma 2.13 / `lem:base1`).
2. **Standard monomial bases and injectivity of $Q_h^R$**:
   `standardMonomialIntBasis` (Theorem 1.6 / `thm:standard`), general `standardMonomialBasis`,
   `determinantalArcAlgebraBasis` and `determinantalArcGlobalSectionsBasis`
   (Corollary 1.7 / `cor:standarddeterm`), `injective_intQHom` and `intCSubalgebraBasis`
   (Theorem 3.4 / `thm:standmonomial1`), and `injective_qHom`.
3. **Domain and scheme integrality**:
   `IsDomain (IntArcDetQuotient p q h)` (Corollary 3.5), `IsDomain (ArcDetQuotient K p q h)`, and
   `AlgebraicGeometry.IsIntegral ((determinantalVariety K p q (h + 1)).arcScheme K)` plus the
   $1 \le h$ form (Theorem 4.4 / `thm:injectiveGL`, `thm:determintegral`).

## Main declarations

- `Papers.«arxiv-2108.06864».not_isStandardMinorWord_mem_bihomogPrecedingSpan`,
  `Papers.«arxiv-2108.06864».not_isStandardMinorWord_mem_precedingMinorWordSpan`
- `Papers.«arxiv-2108.06864».mem_span_standardMonomials_arcMatRing`,
  `Papers.«arxiv-2108.06864».span_standardMonomials_arcDetQuotient_eq_top`
- `Papers.«arxiv-2108.06864».standardMonomialBasis`,
  `Papers.«arxiv-2108.06864».standardMonomialIntBasis`,
  `Papers.«arxiv-2108.06864».determinantalArcAlgebraBasis`,
  `Papers.«arxiv-2108.06864».determinantalArcGlobalSectionsBasis`
- `Papers.«arxiv-2108.06864».injective_qHom`,
  `Papers.«arxiv-2108.06864».injective_intQHom`,
  `Papers.«arxiv-2108.06864».arcCSubalgebraBasis`,
  `Papers.«arxiv-2108.06864».intCSubalgebraBasis`
- `Papers.«arxiv-2108.06864».instIsDomainArcDetQuotient`,
  `Papers.«arxiv-2108.06864».instIsDomainIntArcDetQuotient`,
  `Papers.«arxiv-2108.06864».isIntegral_determinantalArcScheme_succ`,
  `Papers.«arxiv-2108.06864».isIntegral_determinantalArcScheme`

## Source correspondence

- Andrew R. Linshaw and Bailin Song, *Standard monomials and invariant theory for arc spaces I:
  general linear group*, `arXiv:2108.06864v4` (`main.tex`):
  - Section 2 (`sect:standardmonomial`, `lem:base0`, `lem:base1`) & Section 7 (`section:proof2.5`):
    `not_isStandardMinorWord_mem_bihomogPrecedingSpan`,
    `not_isStandardMinorWord_mem_precedingMinorWordSpan`,
    `mem_span_standardMonomials_arcMatRing`, `span_standardMonomials_arcDetQuotient_eq_top`.
  - Section 1 (`thm:standard`, `cor:standarddeterm`): `standardMonomialIntBasis`,
    `standardMonomialBasis`, `determinantalArcAlgebraBasis`,
    `determinantalArcGlobalSectionsBasis`.
  - Section 3 (`thm:standmonomial1`, Corollary 3.5): `injective_intQHom`,
    `intCSubalgebraBasis`, `instIsDomainIntArcDetQuotient`.
  - Section 4 (`thm:injectiveGL`, `thm:determintegral`): `injective_qHom`,
    `instIsDomainArcDetQuotient`, `isIntegral_determinantalArcScheme_succ`,
    `isIntegral_determinantalArcScheme`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_06864

open AlgebraicGeometry
open scoped AlgebraicGeometry.Scheme.JetScheme

universe u

/-! ### 1. Straightening of non-standard monomial words (Lemmas 2.12–2.13) -/

section StraighteningAlgorithm

private lemma isStandardMinorWord_nil {p q : ℕ} :
    IsStandardMinorWord ([] : List (ArcMinorSeq p q)) :=
  ⟨[], isStandardElemWord_nil, rfl⟩

private lemma isStandardMinorWord_singleton {p q : ℕ} (J : ArcMinorSeq p q) :
    IsStandardMinorWord [J] := by
  refine ⟨[maxElemOfMinor J], ⟨fun _ h ↦ absurd h (by simp), fun _ ↦ by simp,
    fun _ h ↦ absurd h (by simp)⟩, by simp⟩

private lemma isStandardElemWord_take {p q : ℕ} {es : List (ArcElemSeq p q)}
    (hes : IsStandardElemWord es) (n : ℕ) : IsStandardElemWord (es.take n) := by
  refine ⟨fun a ha ↦ ?_, fun h0 ↦ ?_, fun a ha E' hnorm hdom ↦ ?_⟩
  · have ha_len : a + 1 < es.length := lt_of_lt_of_le ha (List.length_take_le' n es)
    have ha' : a < n := by
      have := lt_of_lt_of_le ha (List.length_take_le n es); omega
    have ha1' : a + 1 < n := lt_of_lt_of_le ha (List.length_take_le n es)
    simpa [List.getElem_take, ha', ha1'] using hes.1 a ha_len
  · have h0_len : 0 < es.length := lt_of_lt_of_le h0 (List.length_take_le' n es)
    have h0' : 0 < n := lt_of_lt_of_le h0 (List.length_take_le n es)
    simpa [List.getElem_take, h0'] using hes.2.1 h0_len
  · have ha_len : a + 1 < es.length := lt_of_lt_of_le ha (List.length_take_le' n es)
    have ha' : a < n := by
      have := lt_of_lt_of_le ha (List.length_take_le n es); omega
    have ha1' : a + 1 < n := lt_of_lt_of_le ha (List.length_take_le n es)
    simp only [List.getElem_take] at hnorm hdom ⊢
    exact hes.2.2 a ha_len E' hnorm hdom

private lemma isStandardMinorWord_concat_of_isGreaterThan {p q : ℕ}
    {es : List (ArcElemSeq p q)} (hes : IsStandardElemWord es) (hne : es ≠ [])
    {J_b : ArcMinorSeq p q}
    (hgt : IsGreaterThan (es[es.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
      Nat.one_pos)) J_b) :
    IsStandardMinorWord (es.map ArcElemSeq.norm ++ [J_b]) := by
  classical
  have pos_last : 0 < es.length := List.length_pos_of_ne_nil hne
  let E_a := es[es.length - 1]'(Nat.sub_lt pos_last Nat.one_pos)
  let S := (elemFiberFinset J_b).filter (E_a.DomLE ·)
  have hSne : S.Nonempty := by
    rcases hgt with ⟨E', hnorm, hdom⟩
    exact ⟨E', Finset.mem_filter.mpr ⟨mem_elemFiberFinset.mpr hnorm, hdom⟩⟩
  let E_b := S.max' hSne
  have hEb_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
  have hEb_norm : E_b.norm = J_b := mem_elemFiberFinset.mp hEb_mem.1
  have hEb_dom : E_a.DomLE E_b := hEb_mem.2
  have hEb_max : ∀ E'', E''.norm = J_b → E_a.DomLE E'' → E'' ≤ E_b := fun E'' hn hd ↦
    Finset.le_max' S E'' (Finset.mem_filter.mpr ⟨mem_elemFiberFinset.mpr hn, hd⟩)
  refine ⟨es ++ [E_b], ⟨fun a ha ↦ ?_, fun h0 ↦ ?_, fun a ha E'' hnorm hdom ↦ ?_⟩, ?_⟩
  · rw [List.length_append, List.length_singleton] at ha
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ha) with ha_lt | ha_eq
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt ha_lt), List.getElem_append_left ha_lt]
      exact hes.1 a ha_lt
    · have ha1 : a = es.length - 1 := by omega
      subst ha1
      rw [List.getElem_append_left (Nat.sub_lt pos_last Nat.one_pos),
        List.getElem_append_right (by omega)]
      simpa [Nat.sub_add_cancel pos_last] using hEb_dom
  · rw [List.getElem_append_left pos_last]
    exact hes.2.1 pos_last
  · rw [List.length_append, List.length_singleton] at ha
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ha) with ha_lt | ha_eq
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt ha_lt)] at hdom
      rw [List.getElem_append_left ha_lt] at hnorm ⊢
      exact hes.2.2 a ha_lt E'' hnorm hdom
    · have ha1 : a = es.length - 1 := by omega
      subst ha1
      rw [List.getElem_append_left (Nat.sub_lt pos_last Nat.one_pos)] at hdom
      rw [List.getElem_append_right (by omega)] at hnorm ⊢
      simp only [Nat.sub_add_cancel pos_last, Nat.sub_self, List.getElem_singleton] at hnorm ⊢
      exact hEb_max E'' (hnorm.trans hEb_norm) hdom
  · rw [List.map_append, List.map_singleton, hEb_norm]

private lemma evalMinorWord_eq_of_perm (R : Type*) [CommRing R] {p q : ℕ}
    {w₁ w₂ : List (ArcMinorSeq p q)} (hp : w₁.Perm w₂) :
    evalMinorWord R w₁ = evalMinorWord R w₂ := by
  rw [evalMinorWord_def, evalMinorWord_def]
  exact (hp.map (ArcMinorSeq.eval R)).prod_eq

private lemma evalMinorWord_append_singleton (R : Type*) [CommRing R] {p q : ℕ}
    (w : List (ArcMinorSeq p q)) (J : ArcMinorSeq p q) :
    evalMinorWord R (w ++ [J]) = evalMinorWord R w * J.eval R := by
  rw [evalMinorWord_append, evalMinorWord_cons, evalMinorWord_nil, mul_one]

private lemma append_lex_lt_of_sum_sz_ge {p q : ℕ} {K L : List (ArcMinorSeq p q)}
    (hKL : K < L) (hsz : (L.map ArcMinorSeq.sz).sum ≤ (K.map ArcMinorSeq.sz).sum)
    (R₁ R₂ : List (ArcMinorSeq p q)) : K ++ R₁ < L ++ R₂ := by
  induction hKL with
  | nil =>
    exfalso; simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons] at hsz
    rename_i y ys; have := y.sz_pos; omega
  | rel hxy => exact List.Lex.rel hxy
  | cons _ ih =>
    simp only [List.map_cons, List.sum_cons] at hsz
    exact List.Lex.cons (ih (by omega))

private lemma not_isStandardMinorWord_mem_bihomog_of_mergeSort {p q : ℕ}
    {js : List (ArcMinorSeq p q)} (hnot : ¬ js.Pairwise (· ≤ ·)) :
    evalMinorWord ℤ js ∈ bihomogPrecedingSpan ℤ
      (js.map ArcMinorSeq.sz).sum (js.map ArcMinorSeq.wt).sum (js.take (js.length - 1)) := by
  let s := js.mergeSort (· ≤ ·)
  have hperm : s.Perm js := List.mergeSort_perm js (· ≤ ·)
  have hlt : s < js.take (js.length - 1) := mergeSort_lt_take_pred hnot
  have hD : (s.map ArcMinorSeq.sz).sum = (js.map ArcMinorSeq.sz).sum :=
    (hperm.map ArcMinorSeq.sz).sum_eq
  have hW : (s.map ArcMinorSeq.wt).sum = (js.map ArcMinorSeq.wt).sum :=
    (hperm.map ArcMinorSeq.wt).sum_eq
  rw [evalMinorWord_eq_of_perm ℤ hperm.symm, bihomogPrecedingSpan_def]
  exact Submodule.subset_span ⟨s, ⟨hlt, hD, hW⟩, rfl⟩

private lemma not_isStandardMinorWord_sorted_aux (b : ℕ) {p q : ℕ}
    (js : List (ArcMinorSeq p q)) (hlen : js.length = b) (hpw : js.Pairwise (· ≤ ·))
    (hnot : ¬ IsStandardMinorWord js) :
    evalMinorWord ℤ js ∈ bihomogPrecedingSpan ℤ
      (js.map ArcMinorSeq.sz).sum (js.map ArcMinorSeq.wt).sum (js.take (js.length - 1)) :=
  match b with
  | 0 => by
    cases js with
    | nil => exact absurd isStandardMinorWord_nil hnot
    | cons _ _ => simp at hlen
  | 1 => by
    rcases js with _ | ⟨J, _ | ⟨_, _⟩⟩
    · simp at hlen
    · exact absurd (isStandardMinorWord_singleton J) hnot
    · simp at hlen
  | 2 => by
    rcases js with _ | ⟨J₁, _ | ⟨J₂, _ | ⟨_, _⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simpa using not_isStandardMinorWord_pair_mem_bihomogPrecedingSpan hnot
    · simp at hlen
  | n + 3 => by
    let D := (js.map ArcMinorSeq.sz).sum
    let W := (js.map ArcMinorSeq.wt).sum
    have hlt_len : n + 2 < js.length := by omega
    have hlt_len1 : n + 1 < js.length := by omega
    let pref := js.take (n + 2)
    let pref₂ := js.take (n + 1)
    let J_a := js[n + 1]'hlt_len1
    let J_b := js[n + 2]'hlt_len
    have htake_eq : js.take (js.length - 1) = pref := by simp [pref, hlen]
    have hpref_len : pref.length = n + 2 := by simp [pref, hlen]
    have hpref_take : pref.take (pref.length - 1) = pref₂ := by
      simp [pref, pref₂, hpref_len, List.take_take]
    have hpref_eq : pref = pref₂ ++ [J_a] := by
      have h : pref.take (n + 1) ++ [pref[n + 1]'(by omega)] = pref.take (n + 1 + 1) :=
        List.take_append_getElem (by omega)
      rw [show pref.take (n + 1 + 1) = pref by simp [hpref_len]] at h
      have h1 : pref.take (n + 1) = pref₂ := by
        dsimp only [pref, pref₂]; rw [List.take_take]; congr 1; omega
      have h2 : pref[n + 1]'(by omega) = J_a := by simp [pref, J_a]
      rw [h1, h2] at h; exact h.symm
    have hjs_eq : js = pref ++ [J_b] := by
      have h : js.take (n + 2) ++ [js[n + 2]'hlt_len] = js.take (n + 2 + 1) :=
        List.take_append_getElem hlt_len
      rw [show js.take (n + 2 + 1) = js by simp [hlen]] at h
      simpa [pref, J_b] using h.symm
    rw [htake_eq]
    by_cases hstd_pref : IsStandardMinorWord pref
    · rcases hstd_pref with ⟨es_p, hes_p, hmap_p⟩
      have hesp_len : es_p.length = n + 2 := by
        have h := congr_arg List.length hmap_p; simp only [List.length_map] at h; omega
      let E_prev := es_p[n]'(by omega)
      let E_a := es_p[n + 1]'(by omega)
      have hEa_norm : E_a.norm = J_a := by
        have h := congr_arg (fun l : List (ArcMinorSeq p q) ↦ l[n + 1]?) hmap_p
        simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : n + 1 < es_p.length),
          List.getElem?_eq_getElem (by omega : n + 1 < pref.length), Option.map_some,
          Option.some.injEq] at h
        simpa [E_a, J_a, pref] using h
      have hdom : E_prev.DomLE E_a := hes_p.1 n (by omega)
      have hmax : ∀ E'' : ArcElemSeq p q, E''.norm = J_a → E_prev.DomLE E'' → E'' ≤ E_a :=
        fun E'' hn hd ↦ hes_p.2.2 n (by omega) E'' (hn.trans hEa_norm.symm) hd
      have hnot_gt : ¬ IsGreaterThan E_a J_b := fun hgt ↦ hnot <| by
        have hgt' : IsGreaterThan (es_p[es_p.length - 1]'(Nat.sub_lt (by omega) Nat.one_pos))
            J_b := by
          simpa [E_a, hesp_len] using hgt
        have hstd_con := isStandardMinorWord_concat_of_isGreaterThan hes_p
          (List.ne_nil_of_length_pos (by omega)) hgt'
        rwa [hmap_p, ← hjs_eq] at hstd_con
      have hle_ab : J_a ≤ J_b :=
        List.pairwise_iff_getElem.mp hpw (n + 1) (n + 2) hlt_len1 hlt_len (Nat.lt_succ_self _)
      have hlt_ab : J_a < J_b := lt_of_le_of_ne hle_ab fun heq ↦
        hnot_gt ⟨E_a, hEa_norm.trans heq, ArcElemSeq.domLE_refl _⟩
      have hstep := straightening_step_bihomog hlt_ab hEa_norm hdom hmax hnot_gt
      have hpref2_len : pref₂.length = n + 1 := by simp [pref₂, hlen]
      have hsz_pref2 : (pref₂.map ArcMinorSeq.sz).sum + J_a.sz + J_b.sz = D := by
        have h := congr_arg (fun l : List (ArcMinorSeq p q) ↦ (l.map ArcMinorSeq.sz).sum) hjs_eq
        rw [hpref_eq] at h; simpa [D, Nat.add_assoc] using h.symm
      have hwt_pref2 : (pref₂.map ArcMinorSeq.wt).sum + J_a.wt + J_b.wt = W := by
        have h := congr_arg (fun l : List (ArcMinorSeq p q) ↦ (l.map ArcMinorSeq.wt).sum) hjs_eq
        rw [hpref_eq] at h; simpa [W, Nat.add_assoc] using h.symm
      have hmul : ∀ {f : ArcMatRing p q}, f ∈ straightSpan E_prev J_a J_b →
          evalMinorWord ℤ pref₂ * f ∈ bihomogPrecedingSpan ℤ D W pref := fun {f} hf ↦ by
        change f ∈ bihomogPrecedingSpan ℤ (J_a.sz + J_b.sz) (J_a.wt + J_b.wt) [J_a] ⊔ _ at hf
        rw [Submodule.mem_sup] at hf
        rcases hf with ⟨f₁, hf₁, f₂, hf₂, rfl⟩
        rw [mul_add]
        refine Submodule.add_mem _ ?_ ?_
        · obtain ⟨s₁, c₁, hs₁, rfl⟩ := exists_sum_of_mem_bihomogPrecedingSpan ℤ hf₁
          rw [Finset.mul_sum]; refine Submodule.sum_mem _ fun β hβ ↦ ?_
          rw [mul_smul_comm]; refine Submodule.smul_mem _ (c₁ β) ?_
          rw [← evalMinorWord_append, bihomogPrecedingSpan_def]
          have hβ_sz : (β.map ArcMinorSeq.sz).sum = J_a.sz + J_b.sz := (hs₁ β hβ).2.1
          have hβ_wt : (β.map ArcMinorSeq.wt).sum = J_a.wt + J_b.wt := (hs₁ β hβ).2.2
          have hβ_lt : β < [J_a] := (hs₁ β hβ).1
          have hβ_app_lt : pref₂ ++ β < pref := by
            rw [hpref_eq]
            refine List.Lex.append_left _ ?_ pref₂
            simpa using append_lex_lt_of_sum_sz_ge hβ_lt (by simp [hβ_sz]) [] []
          exact Submodule.subset_span ⟨pref₂ ++ β, ⟨hβ_app_lt,
            by simp [hβ_sz, ← hsz_pref2, Nat.add_assoc],
            by simp [hβ_wt, ← hwt_pref2, Nat.add_assoc]⟩, rfl⟩
        · rw [Submodule.mem_span_set'] at hf₂; rcases hf₂ with ⟨m₂, c₂, g₂, rfl⟩
          rw [Finset.mul_sum]; refine Submodule.sum_mem _ fun i _ ↦ ?_
          rw [mul_smul_comm]; refine Submodule.smul_mem _ (c₂ i) ?_
          rcases (g₂ i).2 with ⟨K, w, hnotK, hKsz, hKwt, heq⟩
          rw [heq, ← mul_assoc, ← evalMinorWord_append_singleton]
          have hnot_pK : ¬ IsStandardMinorWord (pref₂ ++ [K]) := fun hstdK ↦ hnotK <| by
            rcases hstdK with ⟨es_K, hes_K, hmap_K⟩
            have hesK_len : es_K.length = n + 2 := by
              have h := congr_arg List.length hmap_K
              simp only [List.length_map, List.length_append, List.length_singleton,
                hpref2_len] at h
              exact h
            have hmap_sub1 : (es_K.take (n + 1)).map ArcElemSeq.norm = pref₂ := by
              rw [List.map_take, hmap_K, List.take_append_of_le_length hpref2_len.symm.le,
                List.take_of_length_le hpref2_len.le]
            have hmap_sub2 : (es_p.take (n + 1)).map ArcElemSeq.norm = pref₂ := by
              rw [List.map_take, hmap_p, hpref_eq,
                List.take_append_of_le_length hpref2_len.symm.le,
                List.take_of_length_le hpref2_len.le]
            have heq_take := (isStandardElemWord_take hes_K (n + 1)).eq_of_map_norm_eq
              (isStandardElemWord_take hes_p (n + 1)) (hmap_sub1.trans hmap_sub2.symm)
            have hEn : es_K[n]'(by omega) = E_prev := by
              have h := congr_arg (fun l : List (ArcElemSeq p q) ↦ l[n]?) heq_take
              simp only [List.getElem?_take, Nat.lt_succ_self, ↓reduceIte,
                List.getElem?_eq_getElem (by omega : n < es_K.length),
                List.getElem?_eq_getElem (by omega : n < es_p.length), Option.some.injEq] at h
              exact h
            have hKn : (es_K[n + 1]'(by omega)).norm = K := by
              have h := congr_arg (fun l : List (ArcMinorSeq p q) ↦ l[n + 1]?) hmap_K
              simp only [List.getElem?_map,
                List.getElem?_eq_getElem (by omega : n + 1 < es_K.length),
                List.getElem?_append_right hpref2_len.le, hpref2_len, Nat.sub_self,
                List.getElem?_singleton, ↓reduceIte,
                Option.map_some, Option.some.injEq] at h
              exact h
            exact ⟨es_K[n + 1]'(by omega), hKn, hEn ▸ hes_K.1 n (by omega)⟩
          have hpK_mem : evalMinorWord ℤ (pref₂ ++ [K]) ∈ bihomogPrecedingSpan ℤ
              ((pref₂.map ArcMinorSeq.sz).sum + K.sz)
              ((pref₂.map ArcMinorSeq.wt).sum + K.wt) pref₂ := by
            have hlen_pK : (pref₂ ++ [K]).length = n + 2 := by simp [hpref2_len]
            have htake_pK : (pref₂ ++ [K]).take ((pref₂ ++ [K]).length - 1) = pref₂ := by
              simp [hlen_pK, hpref2_len]
            by_cases hpw_pK : (pref₂ ++ [K]).Pairwise (· ≤ ·)
            · have hrec := not_isStandardMinorWord_sorted_aux (n + 2) (pref₂ ++ [K])
                hlen_pK hpw_pK hnot_pK
              simpa [htake_pK] using hrec
            · have hrec := not_isStandardMinorWord_mem_bihomog_of_mergeSort hpw_pK
              simpa [htake_pK] using hrec
          obtain ⟨s₂, c₃, hs₂, hpK_eq⟩ := exists_sum_of_mem_bihomogPrecedingSpan ℤ hpK_mem
          rw [hpK_eq, Finset.sum_mul]
          refine Submodule.sum_mem _ fun γ hγ ↦ ?_
          rw [smul_mul_assoc]; refine Submodule.smul_mem _ (c₃ γ) ?_
          rw [← evalMinorWord_append, bihomogPrecedingSpan_def]
          have hγ_sz : (γ.map ArcMinorSeq.sz).sum = (pref₂.map ArcMinorSeq.sz).sum + K.sz :=
            (hs₂ γ hγ).2.1
          have hγ_wt : (γ.map ArcMinorSeq.wt).sum = (pref₂.map ArcMinorSeq.wt).sum + K.wt :=
            (hs₂ γ hγ).2.2
          have hγ_lt : (γ ++ w) < pref := by
            rw [hpref_eq]
            exact append_lex_lt_of_sum_sz_ge (hs₂ γ hγ).1 (by simp [hγ_sz]) w [J_a]
          exact Submodule.subset_span ⟨γ ++ w, ⟨hγ_lt,
            by rw [List.map_append, List.sum_append, hγ_sz, Nat.add_assoc, hKsz,
              ← Nat.add_assoc, hsz_pref2],
            by rw [List.map_append, List.sum_append, hγ_wt, Nat.add_assoc, hKwt,
              ← Nat.add_assoc, hwt_pref2]⟩, rfl⟩
      have hjs_prod : evalMinorWord ℤ js = evalMinorWord ℤ pref₂ * evalMinorWord ℤ [J_a, J_b] := by
        rw [hjs_eq, hpref_eq, evalMinorWord_append, evalMinorWord_append, mul_assoc,
          ← evalMinorWord_append, List.singleton_append]
      rw [hjs_prod]
      exact hmul hstep
    · have hpw_pref : pref.Pairwise (· ≤ ·) := hpw.take
      have hih := not_isStandardMinorWord_sorted_aux (n + 2) pref hpref_len hpw_pref hstd_pref
      rw [hpref_take] at hih
      obtain ⟨s, c, hs, hpref_sum⟩ := exists_sum_of_mem_bihomogPrecedingSpan ℤ hih
      have hjs_prod : evalMinorWord ℤ js = evalMinorWord ℤ pref * J_b.eval ℤ := by
        rw [hjs_eq, evalMinorWord_append, evalMinorWord_cons, evalMinorWord_nil, mul_one]
      have hsz_pref : (pref.map ArcMinorSeq.sz).sum = (pref₂.map ArcMinorSeq.sz).sum + J_a.sz := by
        rw [hpref_eq]; simp
      have hwt_pref : (pref.map ArcMinorSeq.wt).sum = (pref₂.map ArcMinorSeq.wt).sum + J_a.wt := by
        rw [hpref_eq]; simp
      rw [hjs_prod, hpref_sum, Finset.sum_mul]
      refine Submodule.sum_mem _ fun β hβ ↦ ?_
      rw [smul_mul_assoc]; refine Submodule.smul_mem _ (c β) ?_
      rw [← evalMinorWord_append_singleton, bihomogPrecedingSpan_def]
      have hβ_sz : (β.map ArcMinorSeq.sz).sum = (pref.map ArcMinorSeq.sz).sum := (hs β hβ).2.1
      have hβ_wt : (β.map ArcMinorSeq.wt).sum = (pref.map ArcMinorSeq.wt).sum := (hs β hβ).2.2
      have hβ_lt : β ++ [J_b] < pref := by
        rw [hpref_eq]
        exact append_lex_lt_of_sum_sz_ge (hs β hβ).1 (by rw [hβ_sz, hsz_pref]; omega) [J_b] [J_a]
      exact Submodule.subset_span ⟨β ++ [J_b], ⟨hβ_lt,
        by rw [hjs_eq]; simp [hβ_sz],
        by rw [hjs_eq]; simp [hβ_wt]⟩, rfl⟩
termination_by b

/-- Bihomogeneous straightening (Lemma 2.12 / `lem:base0`): any non-standard minor word
$J_1 \cdots J_b \in \mathcal{M}(\mathcal{J})$ evaluates in
`bihomogPrecedingSpan ℤ (∑ sz) (∑ wt) (J₁ :: ... :: J_{b-1})`. -/
theorem not_isStandardMinorWord_mem_bihomogPrecedingSpan {p q : ℕ}
    {js : List (ArcMinorSeq p q)} (hnot : ¬ IsStandardMinorWord js) :
    evalMinorWord ℤ js ∈ bihomogPrecedingSpan ℤ
      (js.map ArcMinorSeq.sz).sum (js.map ArcMinorSeq.wt).sum (js.take (js.length - 1)) := by
  by_cases hpw : js.Pairwise (· ≤ ·)
  · exact not_isStandardMinorWord_sorted_aux js.length js rfl hpw hnot
  · exact not_isStandardMinorWord_mem_bihomog_of_mergeSort hpw

/-- Lemma 2.12 (`lem:base0`): over any commutative ring $R$, if $J_1 \cdots J_b \in
\mathcal{M}(\mathcal{J})$ is not standard, then its evaluation belongs to
`precedingMinorWordSpan R (js.take (js.length - 1))`. -/
theorem not_isStandardMinorWord_mem_precedingMinorWordSpan (R : Type*) [CommRing R] {p q : ℕ}
    {js : List (ArcMinorSeq p q)} (hnot : ¬ IsStandardMinorWord js) :
    evalMinorWord R js ∈ precedingMinorWordSpan R (js.take (js.length - 1)) := by
  have hint := bihomogPrecedingSpan_le_precedingMinorWordSpan ℤ
    (js.map ArcMinorSeq.sz).sum (js.map ArcMinorSeq.wt).sum (js.take (js.length - 1))
    (not_isStandardMinorWord_mem_bihomogPrecedingSpan hnot)
  have hmap := map_mem_precedingMinorWordSpan (Int.castRingHom R) hint
  rwa [map_evalMinorWord] at hmap

private lemma list_take_le_self {α : Type*} [LinearOrder α] :
    ∀ (l : List α) (n : ℕ), l.take n ≤ l
  | [], _ => by simp
  | _ :: _, 0 => le_of_lt List.Lex.nil
  | x :: xs, n + 1 => by
    rw [List.take_succ_cons]
    rcases eq_or_lt_of_le (list_take_le_self xs n) with heq | hlt
    · rw [heq]
    · exact le_of_lt (List.Lex.cons hlt)

/-- Every minor word $w \in \mathcal{M}(\mathcal{J})$ evaluates in the $\mathbb{Z}$-span of
standard monomials $\mathcal{SM}(\mathcal{J})$. -/
theorem evalMinorWord_mem_span_standardMonomials {p q : ℕ} (w : List (ArcMinorSeq p q)) :
    evalMinorWord ℤ w ∈ Submodule.span ℤ (evalMinorWord ℤ ''
      {js : List (ArcMinorSeq p q) | IsStandardMinorWord js}) := by
  classical
  let D := (w.map ArcMinorSeq.sz).sum
  let W := (w.map ArcMinorSeq.wt).sum
  let stdSpan := Submodule.span ℤ (evalMinorWord ℤ ''
    {js : List (ArcMinorSeq p q) | IsStandardMinorWord js})
  let bad := (monWordFinset p q D W).filter fun u ↦ evalMinorWord ℤ u ∉ stdSpan
  by_contra hnot
  have hne : bad.Nonempty :=
    ⟨w, Finset.mem_filter.mpr ⟨mem_monWordFinset.mpr ⟨rfl, rfl⟩, hnot⟩⟩
  let u₀ := bad.min' hne
  have hu₀_mem := Finset.mem_filter.mp (Finset.min'_mem bad hne)
  have hu₀_not : ¬ IsStandardMinorWord u₀ := fun hstd ↦
    hu₀_mem.2 (Submodule.subset_span ⟨u₀, hstd, rfl⟩)
  have hstraight := not_isStandardMinorWord_mem_bihomogPrecedingSpan hu₀_not
  have hdw := mem_monWordFinset.mp hu₀_mem.1
  rw [hdw.1, hdw.2] at hstraight
  have hu₀_in : evalMinorWord ℤ u₀ ∈ stdSpan := by
    refine Submodule.span_le.mpr ?_ hstraight
    rintro _ ⟨β, ⟨hβ_lt, hβ_D, hβ_W⟩, rfl⟩
    have hβ_lt_u : β < u₀ := lt_of_lt_of_le hβ_lt (list_take_le_self u₀ _)
    by_contra hβ_not
    have hβ_bad : β ∈ bad := Finset.mem_filter.mpr ⟨mem_monWordFinset.mpr ⟨hβ_D, hβ_W⟩, hβ_not⟩
    exact not_le_of_gt hβ_lt_u (Finset.min'_le bad β hβ_bad)
  exact hu₀_mem.2 hu₀_in

/-- Every element of $\mathfrak{R} = \mathbb{Z}[x^{(k)}_{ij}]$ is an integer linear combination of
standard monomials of $\mathcal{J}$. -/
theorem mem_span_standardMonomials_arcMatRing {p q : ℕ} (f : ArcMatRing p q) :
    f ∈ Submodule.span ℤ (evalMinorWord ℤ ''
      {js : List (ArcMinorSeq p q) | IsStandardMinorWord js}) := by
  let stdSpan := Submodule.span ℤ (evalMinorWord ℤ ''
    {js : List (ArcMinorSeq p q) | IsStandardMinorWord js})
  change f ∈ stdSpan
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem stdSpan c
      (Submodule.subset_span ⟨[], isStandardMinorWord_nil, by simp⟩)
  | add g₁ g₂ ih₁ ih₂ => exact Submodule.add_mem stdSpan ih₁ ih₂
  | mul_X g v ih =>
    rcases v with ⟨i, j, k⟩
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun x y _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
      (fun c x _ h₁ ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h₁) ih
    rcases hy with ⟨js, hstd, rfl⟩
    rw [← arcX_def, ← eval_singleMinorSeq ℤ i j k, ← evalMinorWord_append_singleton]
    exact evalMinorWord_mem_span_standardMonomials (js ++ [singleMinorSeq i j k])

/-- Lemma 2.13 (`lem:base1`) over any commutative ring $R$: standard monomials of $\mathcal{J}_h$
span $\mathfrak{R}^R_h = R[x^{(k)}_{ij}] / \mathfrak{R}[h + 1]$ as an $R$-module. -/
theorem span_standardMonomials_arcDetQuotient_eq_top (R : Type*) [CommRing R] (p q h : ℕ) :
    Submodule.span R (Set.range fun x : StdMinorWord p q h ↦
      quotEvalMinorWord R p q h x.1) = ⊤ := by
  rw [Submodule.eq_top_iff']; intro y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hc : Ideal.Quotient.mk (arcMinorIdeal R p q (h + 1)) (MvPolynomial.C c) =
        c • quotEvalMinorWord R p q h [] := by
      rw [quotEvalMinorWord_nil, Algebra.smul_def, mul_one]
      change Ideal.Quotient.mk (arcMinorIdeal R p q (h + 1)) (MvPolynomial.C c) =
        Ideal.Quotient.mkₐ R (arcMinorIdeal R p q (h + 1)) (algebraMap R (ArcMatPoly R p q) c)
      rw [Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.algebraMap_eq]
    rw [hc]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨[], isStandardMinorWord_nil,
      fun _ hm ↦ absurd hm List.not_mem_nil⟩, rfl⟩)
  | add g₁ g₂ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | mul_X g v ih =>
    rcases v with ⟨i, j, k⟩
    let stdQ := Submodule.span R (Set.range fun x : StdMinorWord p q h ↦
      quotEvalMinorWord R p q h x.1)
    have hmul_x : ∀ z ∈ stdQ,
        z * Ideal.Quotient.mk _ (MvPolynomial.X (R := R) (i, j, k)) ∈ stdQ := by
      intro z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [add_mul]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hz
      rintro _ ⟨x, rfl⟩
      have hprod : evalMinorWord ℤ (x.1 ++ [singleMinorSeq i j k]) ∈
          Submodule.span ℤ (evalMinorWord ℤ ''
            {js : List (ArcMinorSeq p q) | IsStandardMinorWord js}) :=
        mem_span_standardMonomials_arcMatRing _
      have hprod_R : evalMinorWord R (x.1 ++ [singleMinorSeq i j k]) ∈
          Submodule.span R (evalMinorWord R ''
            {js : List (ArcMinorSeq p q) | IsStandardMinorWord js}) := by
        rw [← map_evalMinorWord (Int.castRingHom R)]
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
          (fun c a _ ha ↦ by
            rw [map_zsmul, ← Int.cast_smul_eq_zsmul R]; exact Submodule.smul_mem _ _ ha) hprod
        rintro _ ⟨js, hstd, rfl⟩
        rw [map_evalMinorWord]
        exact Submodule.subset_span ⟨js, hstd, rfl⟩
      have hmk : quotEvalMinorWord R p q h x.1 *
          Ideal.Quotient.mk (arcMinorIdeal R p q (h + 1)) (MvPolynomial.X (R := R) (i, j, k)) =
          Ideal.Quotient.mk (arcMinorIdeal R p q (h + 1))
            (evalMinorWord R (x.1 ++ [singleMinorSeq i j k])) := by
        rw [quotEvalMinorWord_def, ← map_mul, evalMinorWord_append_singleton,
          eval_singleMinorSeq, arcX_def]
      rw [hmk]
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha ↦ by
          change Ideal.Quotient.mkₐ R (arcMinorIdeal R p q (h + 1)) (c • a) ∈ stdQ
          rw [map_smul]; exact Submodule.smul_mem _ c ha) hprod_R
      rintro _ ⟨js, hstd, rfl⟩
      by_cases hsz : ∀ J ∈ js, J.sz ≤ h
      · exact Submodule.subset_span ⟨⟨js, hstd, hsz⟩, rfl⟩
      · push Not at hsz
        rcases hsz with ⟨J, hJ_mem, hJ_gt⟩
        have hmem_ideal : evalMinorWord R js ∈ arcMinorIdeal R p q (h + 1) := by
          obtain ⟨w₁, w₂, hjs_eq⟩ := List.append_of_mem hJ_mem
          rw [hjs_eq, evalMinorWord_append, evalMinorWord_cons, mul_left_comm]
          exact Ideal.mul_mem_right _ _ <|
            arcMinorIdeal_antitone R p q hJ_gt (J.eval_mem_arcMinorIdeal R)
        change Ideal.Quotient.mk (arcMinorIdeal R p q (h + 1)) (evalMinorWord R js) ∈ stdQ
        rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hmem_ideal]
        exact Submodule.zero_mem _
    rw [map_mul]
    exact hmul_x _ ih

end StraighteningAlgorithm

/-! ### 2. Standard monomial bases, injectivity of $Q_h^R$, and integrality -/

section BasesAndIntegrality

/-- Theorem 1.6 (`thm:standard`) generalized to any commutative ring $R$: standard monomials of
$\mathcal{J}_h$ form an $R$-basis of $\mathfrak{R}^R_h$. -/
noncomputable def standardMonomialBasis (R : Type*) [CommRing R] (p q h : ℕ) :
    Module.Basis (StdMinorWord p q h) R (ArcDetQuotient R p q h) :=
  Module.Basis.mk (linearIndependent_quotEvalMinorWord_standardMonomials R p q h)
    (span_standardMonomials_arcDetQuotient_eq_top R p q h).ge

@[simp]
theorem standardMonomialBasis_apply (R : Type*) [CommRing R] (p q h : ℕ) (x : StdMinorWord p q h) :
    standardMonomialBasis R p q h x = quotEvalMinorWord R p q h x.1 :=
  Module.Basis.mk_apply _ _ x

/-- Theorem 1.6 (`thm:standard`): $\mathfrak{R}_h$ has a $\mathbb{Z}$-basis given by the standard
monomials of $\mathcal{J}_h$. -/
noncomputable def standardMonomialIntBasis (p q h : ℕ) :
    Module.Basis (StdMinorWord p q h) ℤ (IntArcDetQuotient p q h) :=
  standardMonomialBasis ℤ p q h

@[simp]
theorem standardMonomialIntBasis_apply (p q h : ℕ) (x : StdMinorWord p q h) :
    standardMonomialIntBasis p q h x = quotEvalMinorWord ℤ p q h x.1 :=
  standardMonomialBasis_apply ℤ p q h x

/-- Corollary 1.7 (`cor:standarddeterm`) for the arc coordinate ring:
$K[J_\infty(D_h(K))] \cong \mathfrak{R}^K_{h-1}$ has a $K$-basis indexed by standard monomials
of $\mathcal{J}_{h-1}$ whenever $1 \le h$. -/
noncomputable def determinantalArcAlgebraBasis (K : Type*) [CommRing K] (p q : ℕ) {h : ℕ}
    (hh : 1 ≤ h) :
    Module.Basis (StdMinorWord p q (h - 1)) K
      (Algebra.ArcAlgebra K (determinantalCoordRing K p q h)) :=
  (standardMonomialBasis K p q (h - 1)).map
    (arcAlgebraDeterminantalPosEquiv K p q hh).symm.toLinearEquiv

/-- Corollary 1.7 (`cor:standarddeterm`): the affine coordinate ring
$\Gamma(J_\infty(D_h(K)), \top)$ of $J_\infty(D_h(K))$ has a $K$-basis given by standard
monomials of $\mathcal{J}_{h-1}$ whenever $1 \le h$. -/
noncomputable def determinantalArcGlobalSectionsBasis (K : Type u) [CommRing K] (p q : ℕ)
    {h : ℕ} (hh : 1 ≤ h) :
    Module.Basis (StdMinorWord p q (h - 1)) K Γ((determinantalVariety K p q h).arcScheme K, ⊤) :=
  let e : Γ((determinantalVariety K p q h).arcScheme K, ⊤) ≃ₐ[K] ArcDetQuotient K p q (h - 1) :=
    (gammaArcSchemeDeterminantalEquiv K p q h).trans
      (Ideal.quotientEquivAlgOfEq K (congrArg (arcMinorIdeal K p q) (Nat.sub_add_cancel hh).symm))
  (standardMonomialBasis K p q (h - 1)).map e.symm.toLinearEquiv

/-- Variant of Corollary 1.7 for $D_{h+1}(K)$, indexing the $K$-basis of
$\Gamma(J_\infty(D_{h+1}(K)), \top)$ directly by $\mathcal{SM}(\mathcal{J}_h)$ for all
$h \ge 0$. -/
noncomputable def determinantalSuccArcGlobalSectionsBasis (K : Type u) [CommRing K]
    (p q h : ℕ) :
    Module.Basis (StdMinorWord p q h) K Γ((determinantalVariety K p q (h + 1)).arcScheme K, ⊤) :=
  (standardMonomialBasis K p q h).map
    (gammaArcSchemeDeterminantalSuccEquiv K p q h).symm.toLinearEquiv

/-- Theorem 4.4 (`thm:injectiveGL`) / Theorem 3.4 over any commutative ring $R$:
$Q_h^R \colon \mathfrak{R}^R_h \to \mathfrak{B}^R$ is injective. -/
theorem injective_qHom (R : Type*) [CommRing R] (p q h : ℕ) :
    Function.Injective (qHom R p q h) := by
  change Function.Injective (qHom R p q h).toLinearMap
  rw [← LinearMap.ker_eq_bot]
  let b := standardMonomialBasis R p q h
  have hli : LinearIndependent R (fun x : StdMinorWord p q h ↦
      (qHom R p q h).toLinearMap (b x)) := by
    simpa [b] using linearIndependent_qHom_standardMonomials R p q h
  rw [eq_bot_iff]; intro y hy
  rw [LinearMap.mem_ker] at hy
  have h0 : Finsupp.linearCombination R (fun x ↦ (qHom R p q h).toLinearMap (b x)) (b.repr y) =
      0 := by
    have h1 : (qHom R p q h).toLinearMap y = 0 := hy
    rw [← b.repr.symm_apply_apply y, Module.Basis.repr_symm_apply,
      Finsupp.linearCombination_apply, map_finsuppSum] at h1
    simpa [Finsupp.linearCombination_apply] using h1
  have hrep0 : b.repr y = 0 := (linearIndependent_iff.mp hli) (b.repr y) h0
  rw [← b.repr.symm_apply_apply y, hrep0, map_zero]
  exact Submodule.zero_mem _

/-- First statement of Theorem 3.4 (`thm:standmonomial1`): $Q_h \colon \mathfrak{R}_h \to
\mathfrak{B}$ is injective. -/
theorem injective_intQHom (p q h : ℕ) : Function.Injective (intQHom p q h) :=
  injective_qHom ℤ p q h

/-- Second statement of Theorem 3.4 (`thm:standmonomial1`) over any commutative ring $R$:
$Q_h^R(\mathcal{SM}(\mathcal{J}_h))$ is an $R$-basis of $\mathfrak{C}^R =
Q_h^R(\mathfrak{R}^R_h)$. -/
noncomputable def arcCSubalgebraBasis (R : Type*) [CommRing R] (p q h : ℕ) :
    Module.Basis (StdMinorWord p q h) R (arcCSubalgebra R p q h) :=
  let e : ArcDetQuotient R p q h ≃ₐ[R] arcCSubalgebra R p q h :=
    AlgEquiv.ofBijective ((qHom R p q h).rangeRestrict)
      ⟨fun _ _ hab ↦ injective_qHom R p q h (congr_arg Subtype.val hab),
       (qHom R p q h).rangeRestrict_surjective⟩
  (standardMonomialBasis R p q h).map e.toLinearEquiv

@[simp]
theorem arcCSubalgebraBasis_apply_val (R : Type*) [CommRing R] (p q h : ℕ)
    (x : StdMinorWord p q h) :
    ((arcCSubalgebraBasis R p q h x : arcCSubalgebra R p q h) : ArcBPoly R p q h) =
      qHom R p q h (quotEvalMinorWord R p q h x.1) := by
  simp [arcCSubalgebraBasis]; rfl

/-- Second statement of Theorem 3.4 (`thm:standmonomial1`): $Q_h(\mathcal{SM}(\mathcal{J}_h))$ is
a $\mathbb{Z}$-basis of $\mathfrak{C} = Q_h(\mathfrak{R}_h)$. -/
noncomputable def intCSubalgebraBasis (p q h : ℕ) :
    Module.Basis (StdMinorWord p q h) ℤ (arcCSubalgebra ℤ p q h) :=
  arcCSubalgebraBasis ℤ p q h

/-- Corollary 3.5 & Theorem 4.4 (`thm:determintegral`): over any commutative integral domain $R$,
$\mathfrak{R}^R_h$ is an integral domain. -/
instance instIsDomainArcDetQuotient (R : Type*) [CommRing R] [IsDomain R] (p q h : ℕ) :
    IsDomain (ArcDetQuotient R p q h) :=
  (injective_qHom R p q h).isDomain (qHom R p q h).toRingHom

/-- Corollary 3.5: $\mathfrak{R}_h$ is an integral domain. -/
instance instIsDomainIntArcDetQuotient (p q h : ℕ) : IsDomain (IntArcDetQuotient p q h) :=
  instIsDomainArcDetQuotient ℤ p q h

/-- Theorem 4.4 (`thm:determintegral`): for any field $K$ and $p, q, h \ge 0$, the arc scheme
$J_\infty(D_{h+1}(K)) \cong \mathrm{Spec}(\mathfrak{R}^K_h)$ is an integral scheme. -/
theorem isIntegral_determinantalArcScheme_succ (K : Type u) [Field K] (p q h : ℕ) :
    IsIntegral ((determinantalVariety K p q (h + 1)).arcScheme K) := by
  have : IsIntegral (Spec (.of (ArcDetQuotient K p q h))) := inferInstance
  exact IsIntegral.of_isIso (arcSchemeDeterminantalSuccIso K p q h).inv

/-- Theorem 4.4 (`thm:determintegral`) indexed by $1 \le h$: for any field $K$ and $p, q \ge 0$,
$J_\infty(D_h(K))$ is an integral scheme. -/
theorem isIntegral_determinantalArcScheme (K : Type u) [Field K] (p q : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    IsIntegral ((determinantalVariety K p q h).arcScheme K) := by
  obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hh)
  exact isIntegral_determinantalArcScheme_succ K p q h'

end BasesAndIntegrality

end Papers.arxiv_2108_06864
