module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Farkas, Béla Nagy, Szilárd Gy.
   Révész, "On the weighted Bojanov-Chebyshev Problem and the sum of translates method of
   Fenton", arXiv:2112.10169, https://arxiv.org/abs/2112.10169, DOI:
   https://doi.org/10.4213/sm9714e. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10169.SumOfTranslates

/-!
# General Maximum Perturbation Lemma

Pointwise and interval-maximum perturbation theory for pure and weighted sum-of-translates
functions associated with arbitrary non-trivial index partitions
$\mathcal{I} \cup \mathcal{J} = \{0, 1, \dots, n\}$ on the open ordered simplex $S_n$.

## Main declarations

- `Papers.arxiv_2112_10169.exists_pureSumOfTranslates_perturbation`: inductive
  perturbation engine for
  `pureSumOfTranslates` under a monotone kernel, constructing $\mathbf{w}' \in S_n
  \setminus
  \{\mathbf{w}\}$ arbitrarily close to $\mathbf{w}$ that shrinks $I_i$ and decreases $f$ on
  $I_i(\mathbf{w}')$ for $i \in \mathcal{I}$, expands $I_j$ and increases $f$ on $I_j(\mathbf{w})$
  for $j \in \mathcal{J}$, and achieves strict pointwise inequalities wherever
  $f(\mathbf{w}, t) \ne -\infty$ when $K$ is strictly concave.
- `Papers.arxiv_2112_10169.gen_max_perturbation_weak`: weak pointwise and interval-maximum
  inequalities for
  `sumOfTranslates` and `intervalMax` under a monotone kernel and arbitrary $n$-field function $J$.
- `Papers.arxiv_2112_10169.gen_max_perturbation_strict`: full strict perturbation theorem under a
  monotone,
  strictly concave kernel and an upper semicontinuous $n$-field function $J$, establishing both
  repaired pointwise strictness where $F(\mathbf{w}, t) \ne -\infty$ (and at all $t$ with
  $J(t) \ne -\infty$ when $K(0) \ne -\infty$) and strict interval-maximum inequalities for all
  non-singular intervals $I_k(\mathbf{w})$.
- `Papers.arxiv_2112_10169.gen_max_perturbation_regularitySet`: specialization to regular node
  systems
  $\mathbf{w} \in Y$, yielding strict interval-maximum inequalities for every index and preserving
  membership in $Y$ when $K$ is singular.
- `Papers.arxiv_2112_10169.gen_max_perturbation_stationary_node_counterexample`: concrete
  counterexample
  with $n = 2$, $K = \log |\cdot|$, $J \equiv 0$, $r = (1, 1)$, $\mathbf{w} = (1/3, 2/3) \in Y$,
  $\mathcal{I} = \{0, 1\}$, and $\mathcal{J} = \{2\}$ demonstrating that stationary nodes force
  $F(\mathbf{w}', 1/3) = -\infty = F(\mathbf{w}, 1/3)$ despite $J(1/3) = 0 \ne -\infty$.

## Source correspondence

Corresponds to `vegtelen-revision-arxiv.tex` (`arXiv:2112.10169v3`),
Section 4 (`\label{sec:inter}`,
`\eqref{eq:genpertlemma-function-I}`, `\eqref{eq:genpertlemma-function-J}`,
`\eqref{eq:genpertlemma-max}`, `\eqref{eq:genpertlemma-fI}`, `\eqref{eq:genpertlemma-fJ}`,
`\eqref{eq:wprimeoddeven}`, `\eqref{eq:genpert1}`, lines 800–922).

## Formalization Notes

- In `arXiv:2112.10169v3`, Section 4, Lemma 4.1 (`\label{lem:gen-max-perturbation}`, line 820), the
  statement asserts that when $K$ is strictly concave, the pointwise inequalities in `(4.1)` and
  `(4.2)` are strict at all points $t$ in the respective intervals where $J(t) \ne -\infty$. When
  $K$ is singular ($K(0) = -\infty$) and $n \ge 2$, Case 1 of the inductive proof (lines 847–875)
  keeps an interior node $w_k' = w_k$ fixed whenever two adjacent intervals $I_k, I_{k+1}$ lie in
  the same partition set and absorbs $r_k K(\cdot - w_k)$ into an auxiliary field $\widetilde{J}$.
  At the stationary node $t = w_k \in I_k(\mathbf{w}') \cap I_{k+1}(\mathbf{w}')$, one can have
  $J(w_k) \ne -\infty$ while $\widetilde{J}(w_k) = -\infty$, yielding
  $F(\mathbf{w}', w_k) = -\infty = F(\mathbf{w}, w_k)$. Indeed, for $n = 2$, $K = \log |\cdot|$,
  $J \equiv 0$, $r = (1, 1)$, $\mathbf{w} = (1/3, 2/3) \in Y$, and $\mathcal{I} = \{0, 1\}$,
  $\mathcal{J} = \{2\}$, the inclusions $I_0(\mathbf{w}') \subseteq I_0(\mathbf{w})$ and
  $I_1(\mathbf{w}') \subseteq I_1(\mathbf{w})$ force $w_1' = 1/3$ for *every* $\mathbf{w}' \in S_2$
  (`Papers.arxiv_2112_10169.gen_max_perturbation_stationary_node_counterexample`). Pointwise
  strictness
  holds wherever $F(\mathbf{w}, t) \ne -\infty$, and holds at all points with $J(t) \ne -\infty$
  whenever $K(0) \ne -\infty$; furthermore, the strict interval-maximum inequalities in `(4.3)`
  (line 822) remain valid without change for all non-singular intervals
  (`Papers.arxiv_2112_10169.gen_max_perturbation_strict`).
-/

public section

open Set

namespace Papers.arxiv_2112_10169

attribute [local instance 10] Classical.propDecidable

/-! ### 1. Extended-Real Summation and Range-Pairing Helpers -/

private lemma add_lt_add_withBot {x₁ x₂ y₁ y₂ : WithBot ℝ}
    (hx : x₁ < x₂) (hy : y₁ < y₂) : x₁ + y₁ < x₂ + y₂ := by
  cases x₂ with
  | bot => exact absurd hx not_lt_bot
  | coe r₂ =>
    cases y₂ with
    | bot => exact absurd hy not_lt_bot
    | coe s₂ =>
      cases x₁ with
      | bot => rw [WithBot.bot_add, ← WithBot.coe_add]; exact WithBot.bot_lt_coe _
      | coe r₁ =>
        cases y₁ with
        | bot => rw [WithBot.add_bot, ← WithBot.coe_add]; exact WithBot.bot_lt_coe _
        | coe s₁ =>
          rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_lt_coe]
          exact add_lt_add (WithBot.coe_lt_coe.mp hx) (WithBot.coe_lt_coe.mp hy)

private lemma coe_add_lt_coe_add_withBot (c : ℝ) {x y : WithBot ℝ} (h : x < y) :
    (c : WithBot ℝ) + x < (c : WithBot ℝ) + y := by
  cases y with
  | bot => exact absurd h not_lt_bot
  | coe b =>
    cases x with
    | bot => rw [WithBot.add_bot, ← WithBot.coe_add]; exact WithBot.bot_lt_coe _
    | coe a =>
      rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_lt_coe]
      linarith [WithBot.coe_lt_coe.mp h]

private lemma add_left_lt_of_ne_bot {c x y : WithBot ℝ} (hc : c ≠ ⊥) (h : x < y) :
    c + x < c + y := by
  rw [← coe_realVal_of_ne_bot hc]; exact coe_add_lt_coe_add_withBot _ h

private lemma finset_sum_lt_sum_withBot {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → WithBot ℝ} (hfg : ∀ i ∈ s, f i < g i) : ∑ i ∈ s, f i < ∑ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => exact absurd rfl hs.ne_empty
  | cons a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hfg a (Finset.mem_cons_self a ∅)
    · rw [Finset.sum_cons, Finset.sum_cons]
      exact add_lt_add_withBot (hfg a (Finset.mem_cons_self a t))
        (ih ht fun i hi ↦ hfg i (Finset.mem_cons_of_mem hi))

private lemma sum_range_pair (m : ℕ) (F : ℕ → WithBot ℝ) :
    ∑ l ∈ Finset.range (2 * m), F l = ∑ q ∈ Finset.range m, (F (2 * q) + F (2 * q + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

private lemma sum_range_le_and_lt_of_pairs (d : ℕ) (hd : 0 < d) (F G : ℕ → WithBot ℝ)
    (hpair_le : ∀ q, 2 * q + 1 < d → F (2 * q) + F (2 * q + 1) ≤ G (2 * q) + G (2 * q + 1))
    (hrem_le : d % 2 = 1 → F (d - 1) ≤ G (d - 1)) :
    (∑ l ∈ Finset.range d, F l ≤ ∑ l ∈ Finset.range d, G l) ∧
      ((∀ q, 2 * q + 1 < d → F (2 * q) + F (2 * q + 1) < G (2 * q) + G (2 * q + 1)) →
        (d % 2 = 1 → F (d - 1) < G (d - 1)) →
        ∑ l ∈ Finset.range d, F l < ∑ l ∈ Finset.range d, G l) := by
  refine ⟨?_, fun hpair_lt hrem_lt ↦ ?_⟩ <;> (have hmod : d % 2 = 0 ∨ d % 2 = 1 := by omega)
  · rcases hmod with heven | hodd
    · rw [show d = 2 * (d / 2) by omega, sum_range_pair, sum_range_pair]
      exact Finset.sum_le_sum fun q hq ↦ hpair_le q (by have := Finset.mem_range.mp hq; omega)
    · rw [show d = 2 * (d / 2) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        sum_range_pair, sum_range_pair, show 2 * (d / 2) = d - 1 by omega]
      exact add_le_add (Finset.sum_le_sum fun q hq ↦
        hpair_le q (by have := Finset.mem_range.mp hq; omega)) (hrem_le hodd)
  · rcases hmod with heven | hodd
    · have hdiv_pos : 0 < d / 2 := by omega
      rw [show d = 2 * (d / 2) by omega, sum_range_pair, sum_range_pair]
      exact finset_sum_lt_sum_withBot (Finset.nonempty_range_iff.mpr hdiv_pos.ne') fun q hq ↦
        hpair_lt q (by have := Finset.mem_range.mp hq; omega)
    · have hrem' := hrem_lt hodd
      rw [show d = 2 * (d / 2) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        sum_range_pair, sum_range_pair, show 2 * (d / 2) = d - 1 by omega]
      rcases Nat.eq_zero_or_pos (d / 2) with h0 | hpos
      · simpa [h0] using hrem'
      · exact add_lt_add_withBot (finset_sum_lt_sum_withBot
          (Finset.nonempty_range_iff.mpr hpos.ne') fun q hq ↦
            hpair_lt q (by have := Finset.mem_range.mp hq; omega)) hrem'

private def termAt {n : ℕ} (K : ℝ → WithBot ℝ) (r y : Fin n → ℝ) (t : ℝ) (l : ℕ) : WithBot ℝ :=
  if hl : l < n then posMulWithBot (r ⟨l, hl⟩) (K (t - y ⟨l, hl⟩)) else 0

private lemma termAt_of_lt {n : ℕ} (K : ℝ → WithBot ℝ) (r y : Fin n → ℝ) (t : ℝ)
    {l : ℕ} (hl : l < n) :
    termAt K r y t l = posMulWithBot (r ⟨l, hl⟩) (K (t - y ⟨l, hl⟩)) := by
  simp [termAt, hl]

private lemma pureSumOfTranslates_eq_sum_range {n : ℕ} (K : ℝ → WithBot ℝ)
    (r y : Fin n → ℝ) (t : ℝ) :
    pureSumOfTranslates K r y t = ∑ l ∈ Finset.range n, termAt K r y t l := by
  rw [pureSumOfTranslates_def, ← Fin.sum_univ_eq_sum_range (termAt K r y t)]
  exact Finset.sum_congr rfl fun i _ ↦ (termAt_of_lt K r y t i.2).symm

/-! ### 2. Alternating Node Perturbation (Case 2 of Pure-Sum Engine) -/

private noncomputable def altStep {n : ℕ} (r u : Fin n → ℝ) (h : ℝ) (l : Fin n) : ℝ :=
  u l + if l.1 % 2 = 0 then h / r l else -(h / r l)

private lemma extNode_altStep_le_of_even {n : ℕ} {r u : Fin n → ℝ} {h : ℝ}
    (hr : ∀ l, 0 < r l) (hh : 0 < h) {m : Fin (n + 2)} (hm : m.1 % 2 = 0) :
    extNode (altStep r u h) m ≤ extNode u m := by
  rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨q, rfl⟩
  · simp
  · rcases Fin.eq_castSucc_or_eq_last q with ⟨l, rfl⟩ | rfl
    · rw [extNode_castSucc_succ, extNode_castSucc_succ]
      have hl_odd : l.1 % 2 ≠ 0 := by change (l.1 + 1) % 2 = 0 at hm; omega
      have hpos : 0 < h / r l := div_pos hh (hr l)
      simp only [altStep, hl_odd, ↓reduceIte]
      linarith
    · rw [Fin.succ_last, extNode_last, extNode_last]

private lemma extNode_le_altStep_of_odd {n : ℕ} {r u : Fin n → ℝ} {h : ℝ}
    (hr : ∀ l, 0 < r l) (hh : 0 < h) {m : Fin (n + 2)} (hm : m.1 % 2 = 1) :
    extNode u m ≤ extNode (altStep r u h) m := by
  rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨q, rfl⟩
  · exfalso; change 0 % 2 = 1 at hm; omega
  · rcases Fin.eq_castSucc_or_eq_last q with ⟨l, rfl⟩ | rfl
    · rw [extNode_castSucc_succ, extNode_castSucc_succ]
      have hl_even : l.1 % 2 = 0 := by change (l.1 + 1) % 2 = 1 at hm; omega
      have hpos : 0 < h / r l := div_pos hh (hr l)
      simp only [altStep, hl_even, ↓reduceIte]
      linarith
    · rw [Fin.succ_last, extNode_last, extNode_last]

private lemma nodeInterval_subset_altStep_of_even {n : ℕ} {r u : Fin n → ℝ} {h : ℝ}
    (hr : ∀ l, 0 < r l) (hh : 0 < h) {k : Fin (n + 1)} (hk : k.1 % 2 = 0) :
    nodeInterval u k ⊆ nodeInterval (altStep r u h) k := by
  rw [nodeInterval_def, nodeInterval_def]
  exact Set.Icc_subset_Icc
    (extNode_altStep_le_of_even hr hh (show k.castSucc.1 % 2 = 0 from hk))
    (extNode_le_altStep_of_odd hr hh (show k.succ.1 % 2 = 1 by change (k.1 + 1) % 2 = 1; omega))

private lemma nodeInterval_altStep_subset_of_odd {n : ℕ} {r u : Fin n → ℝ} {h : ℝ}
    (hr : ∀ l, 0 < r l) (hh : 0 < h) {k : Fin (n + 1)} (hk : k.1 % 2 = 1) :
    nodeInterval (altStep r u h) k ⊆ nodeInterval u k := by
  rw [nodeInterval_def, nodeInterval_def]
  exact Set.Icc_subset_Icc
    (extNode_le_altStep_of_odd hr hh (show k.castSucc.1 % 2 = 1 from hk))
    (extNode_altStep_le_of_even hr hh (show k.succ.1 % 2 = 0 by change (k.1 + 1) % 2 = 0; omega))

private lemma node_le_of_mem_nodeInterval_of_lt {n : ℕ} {y : Fin n → ℝ}
    (hy : y ∈ closedSimplex n) {k : Fin (n + 1)} {t : ℝ} (ht : t ∈ nodeInterval y k)
    {l : Fin n} (hlk : l.1 < k.1) : y l ≤ t := by
  have hmono := mem_closedSimplex_iff_extNode_mono.mp hy
  have hle : l.castSucc.succ ≤ k.castSucc := by change l.1 + 1 ≤ k.1; omega
  exact (extNode_castSucc_succ y l ▸ hmono hle).trans (mem_nodeInterval_iff.mp ht).1

private lemma le_node_of_mem_nodeInterval_of_le {n : ℕ} {y : Fin n → ℝ}
    (hy : y ∈ closedSimplex n) {k : Fin (n + 1)} {t : ℝ} (ht : t ∈ nodeInterval y k)
    {l : Fin n} (hkl : k.1 ≤ l.1) : t ≤ y l := by
  have hmono := mem_closedSimplex_iff_extNode_mono.mp hy
  have hle : k.succ ≤ l.castSucc.succ := by change k.1 + 1 ≤ l.1 + 1; omega
  exact (mem_nodeInterval_iff.mp ht).2.trans (extNode_castSucc_succ y l ▸ hmono hle)

private lemma even_pair_le_and_lt {n : ℕ} {K : ℝ → WithBot ℝ} (hK : IsKernelFunction K)
    {r u : Fin n → ℝ} {h : ℝ} (hr : ∀ l, 0 < r l) (hh : 0 < h)
    (hu : u ∈ openSimplex n) (hv : altStep r u h ∈ openSimplex n)
    {k : Fin (n + 1)} (hk : k.1 % 2 = 0) {t : ℝ} (ht : t ∈ nodeInterval u k)
    {q : ℕ} (hq : 2 * q + 1 < n) :
    let v := altStep r u h
    (termAt K r u t (2 * q) + termAt K r u t (2 * q + 1) ≤
      termAt K r v t (2 * q) + termAt K r v t (2 * q + 1)) ∧
    (IsStrictlyConcaveKernel K →
      termAt K r u t (2 * q) + termAt K r u t (2 * q + 1) <
        termAt K r v t (2 * q) + termAt K r v t (2 * q + 1)) := by
  intro v
  have hq0 : 2 * q < n := by omega
  let i₀ : Fin n := ⟨2 * q, hq0⟩
  let i₁ : Fin n := ⟨2 * q + 1, hq⟩
  rw [termAt_of_lt K r u t hq0, termAt_of_lt K r u t hq,
    termAt_of_lt K r v t hq0, termAt_of_lt K r v t hq]
  have hu_cl := openSimplex_subset_closedSimplex n hu
  have htIcc := nodeInterval_subset_Icc hu_cl k ht
  have hv₀ : v i₀ = u i₀ + h / r i₀ := by
    have hev : i₀.1 % 2 = 0 := by change (2 * q) % 2 = 0; omega
    simp only [v, altStep, hev, ↓reduceIte]
  have hv₁ : v i₁ = u i₁ - h / r i₁ := by
    have hod : i₁.1 % 2 ≠ 0 := by change (2 * q + 1) % 2 ≠ 0; omega
    simp only [v, altStep, hod, ↓reduceIte]; ring
  have hα : 0 < u i₀ := ((mem_openSimplex_iff.mp hu).1 i₀).1
  have hαa : u i₀ < v i₀ := by rw [hv₀]; linarith [div_pos hh (hr i₀)]
  have hab : v i₀ < v i₁ :=
    (mem_openSimplex_iff.mp hv).2 (show i₀ < i₁ by change 2 * q < 2 * q + 1; omega)
  have hbβ : v i₁ < u i₁ := by rw [hv₁]; linarith [div_pos hh (hr i₁)]
  have hβ1 : u i₁ < 1 := ((mem_openSimplex_iff.mp hu).1 i₁).2
  have hμ : wideningRatio (r i₀) (r i₁) (u i₀) (v i₀) (v i₁) (u i₁) = 1 := by
    rw [wideningRatio_def, hv₀, hv₁, add_sub_cancel_left, sub_sub_cancel,
      mul_div_cancel₀ _ (hr i₀).ne', mul_div_cancel₀ _ (hr i₁).ne', div_self hh.ne']
  have ht_ext : t ∈ Set.Icc 0 (u i₀) ∪ Set.Icc (u i₁) 1 := by
    have hsplit : k.1 ≤ 2 * q ∨ 2 * q + 1 < k.1 := by omega
    rcases hsplit with hle | hgt
    · exact Or.inl ⟨htIcc.1, le_node_of_mem_nodeInterval_of_le hu_cl ht hle⟩
    · exact Or.inr ⟨node_le_of_mem_nodeInterval_of_lt hu_cl ht hgt, htIcc.2⟩
  exact ⟨widening_eq_one_le hK hα hαa hab hbβ hβ1 (hr i₁) hμ ht_ext,
    fun hSC ↦ widening_eq_one_lt hSC hα hαa hab hbβ hβ1 (hr i₁) hμ ht_ext⟩

private lemma odd_pair_le_and_lt {n : ℕ} {K : ℝ → WithBot ℝ} (hK : IsKernelFunction K)
    {r u : Fin n → ℝ} {h : ℝ} (hr : ∀ l, 0 < r l) (hh : 0 < h)
    (hu : u ∈ openSimplex n) (hv : altStep r u h ∈ openSimplex n)
    {k : Fin (n + 1)} (hk : k.1 % 2 = 1) {t : ℝ} (ht : t ∈ nodeInterval (altStep r u h) k)
    {q : ℕ} (hq : 2 * q + 2 < n) :
    let v := altStep r u h
    (termAt K r v t (2 * q + 1) + termAt K r v t (2 * q + 2) ≤
      termAt K r u t (2 * q + 1) + termAt K r u t (2 * q + 2)) ∧
    (IsStrictlyConcaveKernel K →
      termAt K r v t (2 * q + 1) + termAt K r v t (2 * q + 2) <
        termAt K r u t (2 * q + 1) + termAt K r u t (2 * q + 2)) := by
  intro v
  have hq1 : 2 * q + 1 < n := by omega
  let j₀ : Fin n := ⟨2 * q + 1, hq1⟩
  let j₁ : Fin n := ⟨2 * q + 2, hq⟩
  rw [termAt_of_lt K r v t hq1, termAt_of_lt K r v t hq,
    termAt_of_lt K r u t hq1, termAt_of_lt K r u t hq]
  have hv_cl := openSimplex_subset_closedSimplex n hv
  have htIcc := nodeInterval_subset_Icc hv_cl k ht
  have hv₀ : v j₀ = u j₀ - h / r j₀ := by
    have hod : j₀.1 % 2 ≠ 0 := by change (2 * q + 1) % 2 ≠ 0; omega
    simp only [v, altStep, hod, ↓reduceIte]; ring
  have hv₁ : v j₁ = u j₁ + h / r j₁ := by
    have hev : j₁.1 % 2 = 0 := by change (2 * q + 2) % 2 = 0; omega
    simp only [v, altStep, hev, ↓reduceIte]
  have hα : 0 < v j₀ := ((mem_openSimplex_iff.mp hv).1 j₀).1
  have hαa : v j₀ < u j₀ := by rw [hv₀]; linarith [div_pos hh (hr j₀)]
  have hab : u j₀ < u j₁ :=
    (mem_openSimplex_iff.mp hu).2 (show j₀ < j₁ by change 2 * q + 1 < 2 * q + 2; omega)
  have hbβ : u j₁ < v j₁ := by rw [hv₁]; linarith [div_pos hh (hr j₁)]
  have hβ1 : v j₁ < 1 := ((mem_openSimplex_iff.mp hv).1 j₁).2
  have hμ : wideningRatio (r j₀) (r j₁) (v j₀) (u j₀) (u j₁) (v j₁) = 1 := by
    have hd₀ : u j₀ - v j₀ = h / r j₀ := by linarith [hv₀]
    have hd₁ : v j₁ - u j₁ = h / r j₁ := by linarith [hv₁]
    rw [wideningRatio_def, hd₀, hd₁, mul_div_cancel₀ _ (hr j₀).ne',
      mul_div_cancel₀ _ (hr j₁).ne', div_self hh.ne']
  have ht_ext : t ∈ Set.Icc 0 (v j₀) ∪ Set.Icc (v j₁) 1 := by
    have hsplit : k.1 ≤ 2 * q + 1 ∨ 2 * q + 2 < k.1 := by omega
    rcases hsplit with hle | hgt
    · exact Or.inl ⟨htIcc.1, le_node_of_mem_nodeInterval_of_le hv_cl ht hle⟩
    · exact Or.inr ⟨node_le_of_mem_nodeInterval_of_lt hv_cl ht hgt, htIcc.2⟩
  exact ⟨widening_eq_one_le hK hα hαa hab hbβ hβ1 (hr j₁) hμ ht_ext,
    fun hSC ↦ widening_eq_one_lt hSC hα hαa hab hbβ hβ1 (hr j₁) hμ ht_ext⟩

private lemma even_interval_pureSum_le_and_lt {n : ℕ} (hn : 0 < n) {K : ℝ → WithBot ℝ}
    (hM : IsMonotoneKernel K) {r u : Fin n → ℝ} {h : ℝ} (hr : ∀ l, 0 < r l) (hh : 0 < h)
    (hu : u ∈ openSimplex n) (hv : altStep r u h ∈ openSimplex n)
    {k : Fin (n + 1)} (hk : k.1 % 2 = 0) {t : ℝ} (ht : t ∈ nodeInterval u k) :
    let v := altStep r u h
    pureSumOfTranslates K r u t ≤ pureSumOfTranslates K r v t ∧
      (IsStrictlyConcaveKernel K →
        pureSumOfTranslates K r u t < pureSumOfTranslates K r v t) := by
  intro v
  rw [pureSumOfTranslates_eq_sum_range, pureSumOfTranslates_eq_sum_range]
  have hu_cl := openSimplex_subset_closedSimplex n hu
  have htIcc := nodeInterval_subset_Icc hu_cl k ht
  have hrem : n % 2 = 1 →
      termAt K r u t (n - 1) ≤ termAt K r v t (n - 1) ∧
        (IsStrictlyConcaveKernel K → termAt K r u t (n - 1) < termAt K r v t (n - 1)) := by
    intro hn_odd
    have hlast_lt : n - 1 < n := by omega
    let ilast : Fin n := ⟨n - 1, hlast_lt⟩
    rw [termAt_of_lt K r u t hlast_lt, termAt_of_lt K r v t hlast_lt]
    have hkl : k.1 ≤ ilast.1 := by have := k.2; change k.1 ≤ n - 1; omega
    have htu : t ≤ u ilast := le_node_of_mem_nodeInterval_of_le hu_cl ht hkl
    have hvilast : v ilast = u ilast + h / r ilast := by
      have hev : ilast.1 % 2 = 0 := by change (n - 1) % 2 = 0; omega
      simp only [v, altStep, hev, ↓reduceIte]
    have huv : u ilast < v ilast := by rw [hvilast]; linarith [div_pos hh (hr ilast)]
    have hv1 : v ilast < 1 := ((mem_openSimplex_iff.mp hv).1 ilast).2
    have hmem_v : t - v ilast ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [htIcc.1], by linarith⟩
    have hmem_u : t - u ilast ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [htIcc.1], by linarith⟩
    exact ⟨posMulWithBot_mono (hr ilast).le
        (hM.antitoneOn_Icc_neg hmem_v hmem_u (by linarith)),
      fun hSC ↦ posMulWithBot_strictMono (hr ilast)
        ((hSC.isStrictlyMonotoneKernel hM).strictAntiOn_Icc_neg hmem_v hmem_u (by linarith))⟩
  have hcomb := sum_range_le_and_lt_of_pairs n hn (termAt K r u t) (termAt K r v t)
    (fun q hq ↦ (even_pair_le_and_lt hM.toIsKernelFunction hr hh hu hv hk ht hq).1)
    (fun hodd ↦ (hrem hodd).1)
  exact ⟨hcomb.1, fun hSC ↦ hcomb.2
    (fun q hq ↦ (even_pair_le_and_lt hM.toIsKernelFunction hr hh hu hv hk ht hq).2 hSC)
    (fun hodd ↦ (hrem hodd).2 hSC)⟩

private lemma odd_interval_pureSum_le_and_lt {n : ℕ} (hn : 0 < n) {K : ℝ → WithBot ℝ}
    (hM : IsMonotoneKernel K) {r u : Fin n → ℝ} {h : ℝ} (hr : ∀ l, 0 < r l) (hh : 0 < h)
    (hu : u ∈ openSimplex n) (hv : altStep r u h ∈ openSimplex n)
    {k : Fin (n + 1)} (hk : k.1 % 2 = 1) {t : ℝ} (ht : t ∈ nodeInterval (altStep r u h) k) :
    let v := altStep r u h
    pureSumOfTranslates K r v t ≤ pureSumOfTranslates K r u t ∧
      (IsStrictlyConcaveKernel K →
        pureSumOfTranslates K r v t < pureSumOfTranslates K r u t) := by
  intro v
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pureSumOfTranslates_eq_sum_range, pureSumOfTranslates_eq_sum_range,
    Finset.sum_range_succ', Finset.sum_range_succ']
  have hv_cl := openSimplex_subset_closedSimplex (d + 1) hv
  have htIcc := nodeInterval_subset_Icc hv_cl k ht
  let i₀ : Fin (d + 1) := ⟨0, Nat.succ_pos d⟩
  have h0_le_lt : termAt K r v t 0 ≤ termAt K r u t 0 ∧
      (IsStrictlyConcaveKernel K → termAt K r v t 0 < termAt K r u t 0) := by
    rw [termAt_of_lt K r v t (Nat.succ_pos d), termAt_of_lt K r u t (Nat.succ_pos d)]
    have hk_pos : i₀.1 < k.1 := by change 0 < k.1; omega
    have hvt : v i₀ ≤ t := node_le_of_mem_nodeInterval_of_lt hv_cl ht hk_pos
    have hv₀ : v i₀ = u i₀ + h / r i₀ := by dsimp only [v, altStep, i₀]; simp
    have huv : u i₀ < v i₀ := by rw [hv₀]; linarith [div_pos hh (hr i₀)]
    have hu0 : 0 < u i₀ := ((mem_openSimplex_iff.mp hu).1 i₀).1
    have hmem_v : t - v i₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [htIcc.2]⟩
    have hmem_u : t - u i₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [htIcc.2]⟩
    exact ⟨posMulWithBot_mono (hr i₀).le
        (hM.monotoneOn_Icc_pos hmem_v hmem_u (by linarith)),
      fun hSC ↦ posMulWithBot_strictMono (hr i₀)
        ((hSC.isStrictlyMonotoneKernel hM).strictMonoOn_Icc_pos hmem_v hmem_u (by linarith))⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simpa using h0_le_lt
  · let Fv : ℕ → WithBot ℝ := fun l ↦ termAt K r v t (l + 1)
    let Fu : ℕ → WithBot ℝ := fun l ↦ termAt K r u t (l + 1)
    have hrem : d % 2 = 1 →
        Fv (d - 1) ≤ Fu (d - 1) ∧ (IsStrictlyConcaveKernel K → Fv (d - 1) < Fu (d - 1)) := by
      intro hd_odd
      have hidx : d - 1 + 1 = d := by omega
      have hd_lt : d < d + 1 := Nat.lt_succ_self d
      let ilast : Fin (d + 1) := ⟨d, hd_lt⟩
      dsimp only [Fv, Fu]
      rw [hidx, termAt_of_lt K r v t hd_lt, termAt_of_lt K r u t hd_lt]
      have hkl : k.1 ≤ ilast.1 := by have := k.2; change k.1 ≤ d; omega
      have htv : t ≤ v ilast := le_node_of_mem_nodeInterval_of_le hv_cl ht hkl
      have hvilast : v ilast = u ilast - h / r ilast := by
        have hod : ilast.1 % 2 ≠ 0 := by change d % 2 ≠ 0; omega
        simp only [v, altStep, hod, ↓reduceIte]; ring
      have hvu : v ilast < u ilast := by rw [hvilast]; linarith [div_pos hh (hr ilast)]
      have hu1 : u ilast < 1 := ((mem_openSimplex_iff.mp hu).1 ilast).2
      have hmem_u : t - u ilast ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [htIcc.1], by linarith⟩
      have hmem_v : t - v ilast ∈ Set.Icc (-1 : ℝ) 0 := ⟨by linarith [htIcc.1], by linarith⟩
      exact ⟨posMulWithBot_mono (hr ilast).le
          (hM.antitoneOn_Icc_neg hmem_u hmem_v (by linarith)),
        fun hSC ↦ posMulWithBot_strictMono (hr ilast)
          ((hSC.isStrictlyMonotoneKernel hM).strictAntiOn_Icc_neg hmem_u hmem_v (by linarith))⟩
    have hcomb := sum_range_le_and_lt_of_pairs d hd_pos Fv Fu
      (fun q hq ↦ (odd_pair_le_and_lt hM.toIsKernelFunction hr hh hu hv hk ht
        (by omega : 2 * q + 2 < d + 1)).1)
      (fun hodd ↦ (hrem hodd).1)
    exact ⟨add_le_add (hcomb.1) h0_le_lt.1, fun hSC ↦ add_lt_add_withBot
      (hcomb.2 (fun q hq ↦ (odd_pair_le_and_lt hM.toIsKernelFunction hr hh hu hv hk ht
        (by omega : 2 * q + 2 < d + 1)).2 hSC) (fun hodd ↦ (hrem hodd).2 hSC))
      (h0_le_lt.2 hSC)⟩

private lemma alternating_partition_parity {m : ℕ} {A B : Set (Fin (m + 2))}
    (hdisj : Disjoint A B) (hcov : A ∪ B = Set.univ) (h0 : (0 : Fin (m + 2)) ∈ A)
    (halt : ∀ k : Fin (m + 1), ¬ (k.castSucc ∈ A ∧ k.succ ∈ A) ∧ ¬ (k.castSucc ∈ B ∧ k.succ ∈ B))
    (p : Fin (m + 2)) :
    (p ∈ A ↔ p.1 % 2 = 0) ∧ (p ∈ B ↔ p.1 % 2 = 1) := by
  have hmem_or : ∀ q : Fin (m + 2), q ∈ A ∨ q ∈ B := fun q ↦ by
    have hq : q ∈ A ∪ B := hcov ▸ Set.mem_univ q
    exact hq
  have hnot_both : ∀ q : Fin (m + 2), ¬ (q ∈ A ∧ q ∈ B) :=
    fun q ⟨ha, hb⟩ ↦ Set.disjoint_left.mp hdisj ha hb
  suffices ∀ q : Fin (m + 2), (q.1 % 2 = 0 → q ∈ A) ∧ (q.1 % 2 = 1 → q ∈ B) by
    obtain ⟨ha, hb⟩ := this p
    refine ⟨⟨fun hpA ↦ ?_, ha⟩, ⟨fun hpB ↦ ?_, hb⟩⟩
    · by_contra hne
      have hodd : p.1 % 2 = 1 := by omega
      exact hnot_both p ⟨hpA, hb hodd⟩
    · by_contra hne
      have heven : p.1 % 2 = 0 := by omega
      exact hnot_both p ⟨ha heven, hpB⟩
  refine Fin.induction ⟨fun _ ↦ h0, fun h ↦ by exfalso; change 0 % 2 = 1 at h; omega⟩ ?_
  intro k ih
  refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
  · have hk_odd : k.castSucc.1 % 2 = 1 := by
      change (k.1 + 1) % 2 = 0 at heven; change k.1 % 2 = 1; omega
    have hkB : k.castSucc ∈ B := ih.2 hk_odd
    exact (hmem_or k.succ).resolve_right fun hsB ↦ (halt k).2 ⟨hkB, hsB⟩
  · have hk_even : k.castSucc.1 % 2 = 0 := by
      change (k.1 + 1) % 2 = 1 at hodd; change k.1 % 2 = 0; omega
    have hkA : k.castSucc ∈ A := ih.1 hk_even
    exact (hmem_or k.succ).resolve_left fun hsA ↦ (halt k).1 ⟨hkA, hsA⟩

private lemma exists_pureSumOfTranslates_perturbation_alternating {m : ℕ}
    {K : ℝ → WithBot ℝ} (hM : IsMonotoneKernel K) {r w : Fin (m + 1) → ℝ}
    (hr : ∀ i, 0 < r i) (hw : w ∈ openSimplex (m + 1))
    {I_set J_set : Set (Fin (m + 2))} (hdisj : Disjoint I_set J_set)
    (hcov : I_set ∪ J_set = Set.univ)
    (halt : ∀ k : Fin (m + 1),
      ¬ (k.castSucc ∈ I_set ∧ k.succ ∈ I_set) ∧ ¬ (k.castSucc ∈ J_set ∧ k.succ ∈ J_set))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w' ∈ openSimplex (m + 1), w' ≠ w ∧ ‖w' - w‖ < ε ∧
      (∀ i ∈ I_set, nodeInterval w' i ⊆ nodeInterval w i ∧
        ∀ t ∈ nodeInterval w' i,
          pureSumOfTranslates K r w' t ≤ pureSumOfTranslates K r w t) ∧
      (∀ j ∈ J_set, nodeInterval w j ⊆ nodeInterval w' j ∧
        ∀ t ∈ nodeInterval w j,
          pureSumOfTranslates K r w t ≤ pureSumOfTranslates K r w' t) ∧
      (IsStrictlyConcaveKernel K →
        (∀ i ∈ I_set, ∀ t ∈ nodeInterval w' i,
          pureSumOfTranslates K r w t ≠ ⊥ →
            pureSumOfTranslates K r w' t < pureSumOfTranslates K r w t) ∧
        (∀ j ∈ J_set, ∀ t ∈ nodeInterval w j,
          pureSumOfTranslates K r w t ≠ ⊥ →
            pureSumOfTranslates K r w t < pureSumOfTranslates K r w' t)) := by
  have hn : 0 < m + 1 := Nat.succ_pos m
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp (isOpen_openSimplex (m + 1)) w hw
  let δ := min δ₁ ε
  have hδ : 0 < δ := lt_min hδ₁ hε
  let rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun l _ ↦ hr l
  let h := δ * rmin / 2
  have hh : 0 < h := by dsimp [h]; positivity
  have hstep_lt : ∀ l : Fin (m + 1), h / r l < δ := fun l ↦ by
    have hle : rmin ≤ r l := Finset.inf'_le r (Finset.mem_univ l)
    have hdiv_le : h / r l ≤ h / rmin :=
      div_le_div_of_nonneg_left hh.le hrmin hle
    have heq : h / rmin = δ / 2 := by dsimp [h]; field_simp [hrmin.ne']
    linarith
  have h0_mem : (0 : Fin (m + 2)) ∈ I_set ∪ J_set := hcov ▸ Set.mem_univ 0
  rcases h0_mem with h0I | h0J
  · let w' : Fin (m + 1) → ℝ :=
      fun l ↦ w l - if l.1 % 2 = 0 then h / r l else -(h / r l)
    have hw_eq : altStep r w' h = w := by
      ext l; dsimp only [altStep, w']; ring
    have hnorm : ‖w' - w‖ < δ := (pi_norm_lt_iff hδ).mpr fun l ↦ by
      dsimp only [Pi.sub_apply, w']
      rw [Real.norm_eq_abs]
      split_ifs
      · rw [show w l - (h / r l) - w l = -(h / r l) by ring, abs_neg,
          abs_of_pos (div_pos hh (hr l))]
        exact hstep_lt l
      · rw [show w l - -(h / r l) - w l = h / r l by ring, abs_of_pos (div_pos hh (hr l))]
        exact hstep_lt l
    have hw'_mem : w' ∈ openSimplex (m + 1) :=
      hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hnorm.trans_le (min_le_left _ _))
    have hw_alt : altStep r w' h ∈ openSimplex (m + 1) := hw_eq ▸ hw
    have hw'_ne : w' ≠ w := fun heq ↦ by
      have h0 := congr_fun heq 0
      dsimp only [w'] at h0; simp only [Fin.val_zero, Nat.zero_mod, ↓reduceIte] at h0
      linarith [div_pos hh (hr 0)]
    have hpar := alternating_partition_parity hdisj hcov h0I halt
    refine ⟨w', hw'_mem, hw'_ne, hnorm.trans_le (min_le_right _ _),
      fun i hi ↦ ?_, fun j hj ↦ ?_, fun hSC ↦ ⟨fun i hi t ht _ ↦ ?_, fun j hj t ht _ ↦ ?_⟩⟩
    · have hie : i.1 % 2 = 0 := (hpar i).1.mp hi
      exact ⟨hw_eq ▸ nodeInterval_subset_altStep_of_even hr hh hie, fun t ht ↦
        hw_eq ▸ (even_interval_pureSum_le_and_lt hn hM hr hh hw'_mem hw_alt hie ht).1⟩
    · have hjo : j.1 % 2 = 1 := (hpar j).2.mp hj
      exact ⟨hw_eq ▸ nodeInterval_altStep_subset_of_odd hr hh hjo, fun t ht ↦ by
        simpa only [hw_eq] using
          (odd_interval_pureSum_le_and_lt hn hM hr hh hw'_mem hw_alt hjo (hw_eq.symm ▸ ht)).1⟩
    · have hie : i.1 % 2 = 0 := (hpar i).1.mp hi
      exact hw_eq ▸ (even_interval_pureSum_le_and_lt hn hM hr hh hw'_mem hw_alt hie ht).2 hSC
    · have hjo : j.1 % 2 = 1 := (hpar j).2.mp hj
      simpa only [hw_eq] using
        (odd_interval_pureSum_le_and_lt hn hM hr hh hw'_mem hw_alt hjo (hw_eq.symm ▸ ht)).2 hSC
  · let w' : Fin (m + 1) → ℝ := altStep r w h
    have hnorm : ‖w' - w‖ < δ := (pi_norm_lt_iff hδ).mpr fun l ↦ by
      dsimp only [Pi.sub_apply, w', altStep]
      rw [Real.norm_eq_abs, add_sub_cancel_left]
      split_ifs
      · rw [abs_of_pos (div_pos hh (hr l))]; exact hstep_lt l
      · rw [abs_neg, abs_of_pos (div_pos hh (hr l))]; exact hstep_lt l
    have hw'_mem : w' ∈ openSimplex (m + 1) :=
      hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hnorm.trans_le (min_le_left _ _))
    have hw'_ne : w' ≠ w := fun heq ↦ by
      have h0 := congr_fun heq 0
      dsimp only [w', altStep] at h0; simp only [Fin.val_zero, Nat.zero_mod, ↓reduceIte] at h0
      linarith [div_pos hh (hr 0)]
    have hpar := alternating_partition_parity hdisj.symm
      (Set.union_comm I_set J_set ▸ hcov) h0J (fun k ↦ ⟨(halt k).2, (halt k).1⟩)
    refine ⟨w', hw'_mem, hw'_ne, hnorm.trans_le (min_le_right _ _),
      fun i hi ↦ ?_, fun j hj ↦ ?_, fun hSC ↦ ⟨fun i hi t ht _ ↦ ?_, fun j hj t ht _ ↦ ?_⟩⟩
    · have hio : i.1 % 2 = 1 := (hpar i).2.mp hi
      exact ⟨nodeInterval_altStep_subset_of_odd hr hh hio, fun t ht ↦
        (odd_interval_pureSum_le_and_lt hn hM hr hh hw hw'_mem hio ht).1⟩
    · have hje : j.1 % 2 = 0 := (hpar j).1.mp hj
      exact ⟨nodeInterval_subset_altStep_of_even hr hh hje, fun t ht ↦
        (even_interval_pureSum_le_and_lt hn hM hr hh hw hw'_mem hje ht).1⟩
    · have hio : i.1 % 2 = 1 := (hpar i).2.mp hi
      exact (odd_interval_pureSum_le_and_lt hn hM hr hh hw hw'_mem hio ht).2 hSC
    · have hje : j.1 % 2 = 0 := (hpar j).1.mp hj
      exact (even_interval_pureSum_le_and_lt hn hM hr hh hw hw'_mem hje ht).2 hSC

/-! ### 3. Stationary-Node Reduction (Case 1) and Pure-Sum Perturbation Engine -/

private lemma removeNth_mem_openSimplex {m : ℕ} (k : Fin (m + 1)) {y : Fin (m + 1) → ℝ}
    (hy : y ∈ openSimplex (m + 1)) : k.removeNth y ∈ openSimplex m := by
  rw [mem_openSimplex_iff] at hy ⊢
  exact ⟨fun i ↦ hy.1 (k.succAbove i),
    fun i j hij ↦ hy.2 (Fin.succAbove_lt_succAbove_iff.mpr hij)⟩

private lemma extNode_removeNth {m : ℕ} (k : Fin (m + 1)) (y : Fin (m + 1) → ℝ)
    (p : Fin (m + 2)) :
    extNode (k.removeNth y) p = extNode y (k.castSucc.succ.succAbove p) := by
  rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨q, rfl⟩
  · have hidx : k.castSucc.succ.succAbove 0 = 0 :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos _)
    rw [extNode_zero, hidx, extNode_zero]
  · rcases Fin.eq_castSucc_or_eq_last q with ⟨a, rfl⟩ | rfl
    · have hidx : k.castSucc.succ.succAbove a.castSucc.succ = (k.succAbove a).castSucc.succ := by
        ext
        by_cases hlt : a.castSucc < k
        · have hlt' : a.castSucc.succ.castSucc < k.castSucc.succ := by
            change a.1 + 1 < k.1 + 1; exact Nat.succ_lt_succ hlt
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt', Fin.succAbove_of_castSucc_lt _ _ hlt]
          rfl
        · have hle : k ≤ a.castSucc := le_of_not_gt hlt
          have hle' : k.castSucc.succ ≤ a.castSucc.succ.castSucc := by
            change k.1 + 1 ≤ a.1 + 1; exact Nat.succ_le_succ hle
          rw [Fin.succAbove_of_le_castSucc _ _ hle', Fin.succAbove_of_le_castSucc _ _ hle]
          rfl
      rw [extNode_castSucc_succ, hidx, extNode_castSucc_succ]
      rfl
    · have hle : k.castSucc.succ ≤ (Fin.last m).succ.castSucc := by
        change k.1 + 1 ≤ m + 1; exact Nat.succ_le_of_lt k.2
      have hidx : k.castSucc.succ.succAbove (Fin.last m).succ = Fin.last (m + 2) := by
        rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succ_last, Fin.succ_last]
      rw [Fin.succ_last, extNode_last, ← Fin.succ_last, hidx, extNode_last]

private lemma nodeInterval_removeNth_of_lt {m : ℕ} (k : Fin (m + 1)) (y : Fin (m + 1) → ℝ)
    {l : Fin (m + 1)} (hl : l < k) :
    nodeInterval (k.removeNth y) l = nodeInterval y l.castSucc := by
  rw [nodeInterval_def, nodeInterval_def, extNode_removeNth, extNode_removeNth]
  have h1 : k.castSucc.succ.succAbove l.castSucc = l.castSucc.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (show l.1 < k.1 + 1 by omega)
  have h2 : k.castSucc.succ.succAbove l.succ = l.castSucc.succ :=
    Fin.succAbove_of_castSucc_lt _ _ (show l.1 + 1 < k.1 + 1 by exact Nat.succ_lt_succ hl)
  rw [h1, h2]

private lemma nodeInterval_removeNth_of_gt {m : ℕ} (k : Fin (m + 1)) (y : Fin (m + 1) → ℝ)
    {l : Fin (m + 1)} (hl : k < l) :
    nodeInterval (k.removeNth y) l = nodeInterval y l.succ := by
  rw [nodeInterval_def, nodeInterval_def, extNode_removeNth, extNode_removeNth]
  have h1 : k.castSucc.succ.succAbove l.castSucc = l.succ.castSucc := by
    rw [Fin.succAbove_of_le_castSucc _ _ (show k.1 + 1 ≤ l.1 by exact hl)]
    ext; rfl
  have h2 : k.castSucc.succ.succAbove l.succ = l.succ.succ :=
    Fin.succAbove_of_le_castSucc _ _ (show k.1 + 1 ≤ l.1 + 1 by omega)
  rw [h1, h2]

private lemma nodeInterval_removeNth_self {m : ℕ} (k : Fin (m + 1)) (y : Fin (m + 1) → ℝ) :
    nodeInterval (k.removeNth y) k =
      Set.Icc (extNode y k.castSucc.castSucc) (extNode y k.succ.succ) := by
  rw [nodeInterval_def, extNode_removeNth, extNode_removeNth]
  have h1 : k.castSucc.succ.succAbove k.castSucc = k.castSucc.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (show k.1 < k.1 + 1 by omega)
  have h2 : k.castSucc.succ.succAbove k.succ = k.succ.succ :=
    Fin.succAbove_of_le_castSucc _ _ (show k.1 + 1 ≤ k.1 + 1 from le_rfl)
  rw [h1, h2]

private lemma nodeInterval_castSucc_and_succ_subset_of_removeNth {m : ℕ} (k : Fin (m + 1))
    {y₁ y₂ : Fin (m + 1) → ℝ} (hy₁ : y₁ ∈ closedSimplex (m + 1)) (hyk : y₁ k = y₂ k)
    (hsub : nodeInterval (k.removeNth y₁) k ⊆ nodeInterval (k.removeNth y₂) k) :
    (nodeInterval y₁ k.castSucc ⊆ nodeInterval y₂ k.castSucc ∧
      nodeInterval y₁ k.succ ⊆ nodeInterval y₂ k.succ) ∧
    (nodeInterval y₁ k.castSucc ⊆ nodeInterval (k.removeNth y₁) k ∧
      nodeInterval y₁ k.succ ⊆ nodeInterval (k.removeNth y₁) k) := by
  have hmono₁ := mem_closedSimplex_iff_extNode_mono.mp hy₁
  have hL_le : extNode y₁ k.castSucc.castSucc ≤ y₁ k := by
    rw [← extNode_castSucc_succ y₁ k]
    exact hmono₁ (Fin.castSucc_le_succ k.castSucc)
  have hR_ge : y₁ k ≤ extNode y₁ k.succ.succ := by
    rw [← extNode_succ_castSucc y₁ k]
    exact hmono₁ (Fin.castSucc_le_succ k.succ)
  rw [nodeInterval_removeNth_self, nodeInterval_removeNth_self] at hsub
  obtain ⟨hL, hR⟩ := (Set.Icc_subset_Icc_iff (hL_le.trans hR_ge)).mp hsub
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [nodeInterval_def, nodeInterval_def, extNode_castSucc_succ, extNode_castSucc_succ, hyk]
    exact Set.Icc_subset_Icc_left hL
  · rw [nodeInterval_def, nodeInterval_def, extNode_succ_castSucc, extNode_succ_castSucc, hyk]
    exact Set.Icc_subset_Icc_right hR
  · rw [nodeInterval_def, extNode_castSucc_succ, nodeInterval_removeNth_self]
    exact Set.Icc_subset_Icc_right hR_ge
  · rw [nodeInterval_def, extNode_succ_castSucc, nodeInterval_removeNth_self]
    exact Set.Icc_subset_Icc_left hL_le

private lemma preimage_succAbove_nonempty {m : ℕ} (k : Fin (m + 1)) {A B : Set (Fin (m + 2))}
    (hA : A.Nonempty) (hdisj : Disjoint A B)
    (hadj : (k.castSucc ∈ A ∧ k.succ ∈ A) ∨ (k.castSucc ∈ B ∧ k.succ ∈ B)) :
    (k.succ.succAbove ⁻¹' A).Nonempty := by
  obtain ⟨p, hp⟩ := hA
  rcases Fin.eq_self_or_eq_succAbove k.succ p with rfl | ⟨l, rfl⟩
  · rcases hadj with ⟨hcA, _⟩ | ⟨_, hsB⟩
    · refine ⟨k, ?_⟩
      change k.succ.succAbove k ∈ A
      rwa [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ)]
    · exact absurd hsB (Set.disjoint_left.mp hdisj hp)
  · exact ⟨l, hp⟩

private lemma transfer_interval_from_removeNth {m : ℕ} (k : Fin (m + 1))
    {y₁ y₂ : Fin (m + 1) → ℝ} (hy₁ : y₁ ∈ closedSimplex (m + 1)) (hyk : y₁ k = y₂ k)
    {S : Set (Fin (m + 2))} {Q : ℝ → Prop}
    (hadj : k.succ ∈ S → k.castSucc ∈ S)
    (hred : ∀ l ∈ k.succ.succAbove ⁻¹' S,
      nodeInterval (k.removeNth y₁) l ⊆ nodeInterval (k.removeNth y₂) l ∧
        ∀ t ∈ nodeInterval (k.removeNth y₁) l, Q t) :
    ∀ p ∈ S, nodeInterval y₁ p ⊆ nodeInterval y₂ p ∧ ∀ t ∈ nodeInterval y₁ p, Q t := by
  intro p hp
  by_cases hlt : p.1 < k.1
  · let l : Fin (m + 1) := ⟨p.1, by omega⟩
    have hl_lt : l < k := hlt
    have hp_eq : p = l.castSucc := Fin.ext rfl
    have hsucc : k.succ.succAbove l = p := by
      rw [hp_eq]
      exact Fin.succAbove_of_castSucc_lt _ _ (show l.1 < k.1 + 1 by omega)
    have hl_mem : l ∈ k.succ.succAbove ⁻¹' S := by change k.succ.succAbove l ∈ S; rwa [hsucc]
    obtain ⟨hsub, hQ⟩ := hred l hl_mem
    rw [nodeInterval_removeNth_of_lt k y₁ hl_lt, nodeInterval_removeNth_of_lt k y₂ hl_lt,
      ← hp_eq] at hsub
    rw [nodeInterval_removeNth_of_lt k y₁ hl_lt, ← hp_eq] at hQ
    exact ⟨hsub, hQ⟩
  · by_cases heq1 : p.1 = k.1
    · have hp_eq : p = k.castSucc := Fin.ext heq1
      subst hp_eq
      have hk_mem : k ∈ k.succ.succAbove ⁻¹' S := by
        change k.succ.succAbove k ∈ S
        rwa [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
      obtain ⟨hsub, hQ⟩ := hred k hk_mem
      have hpair := nodeInterval_castSucc_and_succ_subset_of_removeNth k hy₁ hyk hsub
      exact ⟨hpair.1.1, fun t ht ↦ hQ t (hpair.2.1 ht)⟩
    · by_cases heq2 : p.1 = k.1 + 1
      · have hp_eq : p = k.succ := Fin.ext heq2
        subst hp_eq
        have hk_mem : k ∈ k.succ.succAbove ⁻¹' S := by
          change k.succ.succAbove k ∈ S
          rw [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
          exact hadj hp
        obtain ⟨hsub, hQ⟩ := hred k hk_mem
        have hpair := nodeInterval_castSucc_and_succ_subset_of_removeNth k hy₁ hyk hsub
        exact ⟨hpair.1.2, fun t ht ↦ hQ t (hpair.2.2 ht)⟩
      · have hgt : k.1 + 1 < p.1 := by omega
        let l : Fin (m + 1) := ⟨p.1 - 1, by omega⟩
        have hl_gt : k < l := by change k.1 < p.1 - 1; omega
        have hp_eq : p = l.succ := by ext; change p.1 = p.1 - 1 + 1; omega
        have hsucc : k.succ.succAbove l = p := by
          rw [hp_eq]
          exact Fin.succAbove_of_le_castSucc _ _
            (show k.1 + 1 ≤ l.1 by change k.1 + 1 ≤ p.1 - 1; omega)
        have hl_mem : l ∈ k.succ.succAbove ⁻¹' S := by change k.succ.succAbove l ∈ S; rwa [hsucc]
        obtain ⟨hsub, hQ⟩ := hred l hl_mem
        rw [nodeInterval_removeNth_of_gt k y₁ hl_gt, nodeInterval_removeNth_of_gt k y₂ hl_gt,
          ← hp_eq] at hsub
        rw [nodeInterval_removeNth_of_gt k y₁ hl_gt, ← hp_eq] at hQ
        exact ⟨hsub, hQ⟩

/-- **Pure-Sum General Perturbation Engine**: for any monotone kernel $K$, positive weights
$r_i > 0$, non-degenerate node system $\mathbf{w} \in S_n$, non-trivial partition
$\mathcal{I} \cup \mathcal{J} = \mathrm{Fin}(n + 1)$, and $\varepsilon > 0$, there exists
$\mathbf{w}' \in S_n \setminus \{\mathbf{w}\}$ with $\|\mathbf{w}' - \mathbf{w}\| < \varepsilon$
such that $I_i(\mathbf{w}') \subseteq I_i(\mathbf{w})$ and $f(\mathbf{w}', t) \le f(\mathbf{w}, t)$
on $I_i(\mathbf{w}')$ for $i \in \mathcal{I}$, $I_j(\mathbf{w}) \subseteq I_j(\mathbf{w}')$ and
$f(\mathbf{w}, t) \le f(\mathbf{w}', t)$ on $I_j(\mathbf{w})$ for $j \in \mathcal{J}$, and both
pointwise inequalities are strict wherever $f(\mathbf{w}, t) \ne -\infty$ whenever $K$ is strictly
concave. -/
theorem exists_pureSumOfTranslates_perturbation {n : ℕ} {K : ℝ → WithBot ℝ}
    (hM : IsMonotoneKernel K) {r w : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hw : w ∈ openSimplex n) {I_set J_set : Set (Fin (n + 1))}
    (hI_ne : I_set.Nonempty) (hJ_ne : J_set.Nonempty)
    (hdisj : Disjoint I_set J_set) (hcov : I_set ∪ J_set = Set.univ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w' ∈ openSimplex n, w' ≠ w ∧ ‖w' - w‖ < ε ∧
      (∀ i ∈ I_set, nodeInterval w' i ⊆ nodeInterval w i ∧
        ∀ t ∈ nodeInterval w' i,
          pureSumOfTranslates K r w' t ≤ pureSumOfTranslates K r w t) ∧
      (∀ j ∈ J_set, nodeInterval w j ⊆ nodeInterval w' j ∧
        ∀ t ∈ nodeInterval w j,
          pureSumOfTranslates K r w t ≤ pureSumOfTranslates K r w' t) ∧
      (IsStrictlyConcaveKernel K →
        (∀ i ∈ I_set, ∀ t ∈ nodeInterval w' i,
          pureSumOfTranslates K r w t ≠ ⊥ →
            pureSumOfTranslates K r w' t < pureSumOfTranslates K r w t) ∧
        (∀ j ∈ J_set, ∀ t ∈ nodeInterval w j,
          pureSumOfTranslates K r w t ≠ ⊥ →
            pureSumOfTranslates K r w t < pureSumOfTranslates K r w' t)) := by
  induction n generalizing ε with
  | zero =>
    obtain ⟨i, hi⟩ := hI_ne
    obtain ⟨j, hj⟩ := hJ_ne
    have hij : j = i := Fin.ext (by omega)
    exact absurd (hij ▸ hj) (Set.disjoint_left.mp hdisj hi)
  | succ m ih =>
    by_cases hadj_ex : ∃ k : Fin (m + 1),
        (k.castSucc ∈ I_set ∧ k.succ ∈ I_set) ∨ (k.castSucc ∈ J_set ∧ k.succ ∈ J_set)
    · obtain ⟨k, hadj⟩ := hadj_ex
      obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp (isOpen_openSimplex (m + 1)) w hw
      let ε' := min δ₁ ε
      have hε' : 0 < ε' := lt_min hδ₁ hε
      let r' := k.removeNth r
      let u := k.removeNth w
      let I'_set : Set (Fin (m + 1)) := k.succ.succAbove ⁻¹' I_set
      let J'_set : Set (Fin (m + 1)) := k.succ.succAbove ⁻¹' J_set
      have hI'_ne : I'_set.Nonempty := preimage_succAbove_nonempty k hI_ne hdisj hadj
      have hJ'_ne : J'_set.Nonempty := preimage_succAbove_nonempty k hJ_ne hdisj.symm hadj.symm
      have hdisj' : Disjoint I'_set J'_set := hdisj.preimage _
      have hcov' : I'_set ∪ J'_set = Set.univ := by
        rw [← Set.preimage_union, hcov, Set.preimage_univ]
      obtain ⟨u', hu'_mem, hu'_ne, hu'_norm, hI_ih, hJ_ih, hSC_ih⟩ :=
        ih (fun a ↦ hr (k.succAbove a)) (removeNth_mem_openSimplex k hw)
          hI'_ne hJ'_ne hdisj' hcov' hε'
      let w' : Fin (m + 1) → ℝ := k.insertNth (w k) u'
      have hw'k : w' k = w k := by simp [w']
      have hrem_w' : k.removeNth w' = u' := by ext a; simp [w']
      have hnorm : ‖w' - w‖ < ε' := (pi_norm_lt_iff hε').mpr fun p ↦ by
        rcases Fin.eq_self_or_eq_succAbove k p with rfl | ⟨a, rfl⟩
        · simp [hw'k, hε']
        · have ha : ‖(u' - u) a‖ < ε' := (pi_norm_lt_iff hε').mp hu'_norm a
          have hw'a : w' (k.succAbove a) = u' a := by simp [w']
          rw [Pi.sub_apply, hw'a]; exact ha
      have hw'_mem : w' ∈ openSimplex (m + 1) :=
        hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hnorm.trans_le (min_le_left _ _))
      have hw'_ne : w' ≠ w := fun heq ↦ hu'_ne (by rw [← hrem_w', heq])
      have hw_cl := openSimplex_subset_closedSimplex (m + 1) hw
      have hw'_cl := openSimplex_subset_closedSimplex (m + 1) hw'_mem
      have hadj_I : k.succ ∈ I_set → k.castSucc ∈ I_set := fun hsI ↦
        hadj.elim And.left fun ⟨_, hsJ⟩ ↦ absurd hsJ (Set.disjoint_left.mp hdisj hsI)
      have hadj_J : k.succ ∈ J_set → k.castSucc ∈ J_set := fun hsJ ↦
        hadj.elim (fun ⟨_, hsI⟩ ↦ absurd hsJ (Set.disjoint_left.mp hdisj hsI)) And.left
      have hsplit_w' : ∀ t, pureSumOfTranslates K r w' t =
          posMulWithBot (r k) (K (t - w k)) + pureSumOfTranslates K r' u' t := fun t ↦ by
        rw [pureSumOfTranslates_eq_add_removeNth K r w' k t, hw'k, hrem_w']
      have hsplit_w : ∀ t, pureSumOfTranslates K r w t =
          posMulWithBot (r k) (K (t - w k)) + pureSumOfTranslates K r' u t :=
        pureSumOfTranslates_eq_add_removeNth K r w k
      have hI_transfer := transfer_interval_from_removeNth k hw'_cl hw'k hadj_I
        (Q := fun t ↦ pureSumOfTranslates K r w' t ≤ pureSumOfTranslates K r w t
        ∧
          (IsStrictlyConcaveKernel K → pureSumOfTranslates K r w t ≠ ⊥ →
            pureSumOfTranslates K r w' t < pureSumOfTranslates K r w t))
        fun l hl ↦ by
          rw [hrem_w']; obtain ⟨hsub, hle⟩ := hI_ih l hl
          refine ⟨hsub, fun t ht ↦ ⟨?_, fun hSC hne ↦ ?_⟩⟩
          · rw [hsplit_w' t, hsplit_w t]; exact add_le_add le_rfl (hle t ht)
          · rw [hsplit_w t] at hne; rw [hsplit_w' t, hsplit_w t]
            exact add_left_lt_of_ne_bot (fun hb ↦ hne (WithBot.add_eq_bot.mpr (Or.inl hb)))
              ((hSC_ih hSC).1 l hl t ht fun hb ↦ hne (WithBot.add_eq_bot.mpr (Or.inr hb)))
      have hJ_transfer := transfer_interval_from_removeNth k hw_cl hw'k.symm hadj_J
        (Q := fun t ↦ pureSumOfTranslates K r w t ≤ pureSumOfTranslates K r w' t
        ∧
          (IsStrictlyConcaveKernel K → pureSumOfTranslates K r w t ≠ ⊥ →
            pureSumOfTranslates K r w t < pureSumOfTranslates K r w' t))
        fun l hl ↦ by
          rw [hrem_w']; obtain ⟨hsub, hle⟩ := hJ_ih l hl
          refine ⟨hsub, fun t ht ↦ ⟨?_, fun hSC hne ↦ ?_⟩⟩
          · rw [hsplit_w' t, hsplit_w t]; exact add_le_add le_rfl (hle t ht)
          · rw [hsplit_w t] at hne; rw [hsplit_w' t, hsplit_w t]
            exact add_left_lt_of_ne_bot (fun hb ↦ hne (WithBot.add_eq_bot.mpr (Or.inl hb)))
              ((hSC_ih hSC).2 l hl t ht fun hb ↦ hne (WithBot.add_eq_bot.mpr (Or.inr hb)))
      exact ⟨w', hw'_mem, hw'_ne, hnorm.trans_le (min_le_right _ _),
        fun i hi ↦ ⟨(hI_transfer i hi).1, fun t ht ↦ ((hI_transfer i hi).2 t ht).1⟩,
        fun j hj ↦ ⟨(hJ_transfer j hj).1, fun t ht ↦ ((hJ_transfer j hj).2 t ht).1⟩,
        fun hSC ↦ ⟨fun i hi t ht hne ↦ ((hI_transfer i hi).2 t ht).2 hSC hne,
          fun j hj t ht hne ↦ ((hJ_transfer j hj).2 t ht).2 hSC hne⟩⟩
    · exact exists_pureSumOfTranslates_perturbation_alternating hM hr hw hdisj hcov
        (fun k ↦ ⟨fun h ↦ hadj_ex ⟨k, Or.inl h⟩, fun h ↦ hadj_ex ⟨k, Or.inr h⟩⟩) hε

/-! ### 4. Weighted General Maximum Perturbation Lemma -/

private lemma sumOfTranslates_ne_bot_of_kernel_zero_ne_bot {n : ℕ} {K J : ℝ → WithBot ℝ}
    (hK : IsKernelFunction K) (hK0 : K 0 ≠ ⊥) {r y : Fin n → ℝ}
    (hy : y ∈ openSimplex n) {t : ℝ} (htIcc : t ∈ Set.Icc (0 : ℝ) 1) (hJt : J t ≠ ⊥) :
    sumOfTranslates K J r y t ≠ ⊥ := by
  intro hbot
  rcases sumOfTranslates_eq_bot_iff.mp hbot with hJbot | ⟨l, hlbot⟩
  · exact hJt hJbot
  · have hyl := (mem_openSimplex_iff.mp hy).1 l
    rcases lt_trichotomy (t - y l) 0 with hneg | hzero | hpos
    · exact hK.ne_bot_on_neg (t - y l) ⟨by linarith [htIcc.1, hyl.2], hneg⟩ hlbot
    · exact hK0 (hzero ▸ hlbot)
    · exact hK.ne_bot_on_pos (t - y l) ⟨hpos, by linarith [htIcc.2, hyl.1]⟩ hlbot

/-- **General Maximum Perturbation Lemma (Weak Form)**: for any monotone kernel $K$, $n$-field
function $J$, positive weights $r_i > 0$, non-degenerate node system $\mathbf{w} \in S_n$,
non-trivial partition $\mathcal{I} \cup \mathcal{J} = \mathrm{Fin}(n + 1)$, and $\varepsilon > 0$,
there exists $\mathbf{w}' \in S_n \setminus \{\mathbf{w}\}$ with
$\|\mathbf{w}' - \mathbf{w}\| < \varepsilon$ satisfying the interval inclusions, pointwise
inequalities for `sumOfTranslates`, and weak interval-maximum inequalities
$m_i(\mathbf{w}') \le m_i(\mathbf{w})$ ($i \in \mathcal{I}$) and
$m_j(\mathbf{w}) \le m_j(\mathbf{w}')$ ($j \in \mathcal{J}$). -/
theorem gen_max_perturbation_weak {n : ℕ} {K J : ℝ → WithBot ℝ}
    (hM : IsMonotoneKernel K) (hJ : IsFieldFunction n J)
    {r w : Fin n → ℝ} (hr : ∀ i, 0 < r i) (hw : w ∈ openSimplex n)
    {I_set J_set : Set (Fin (n + 1))}
    (hI_ne : I_set.Nonempty) (hJ_ne : J_set.Nonempty)
    (hdisj : Disjoint I_set J_set) (hcov : I_set ∪ J_set = Set.univ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w' ∈ openSimplex n, w' ≠ w ∧ ‖w' - w‖ < ε ∧
      (∀ i ∈ I_set, nodeInterval w' i ⊆ nodeInterval w i ∧
        ∀ t ∈ nodeInterval w' i,
          sumOfTranslates K J r w' t ≤ sumOfTranslates K J r w t) ∧
      (∀ j ∈ J_set, nodeInterval w j ⊆ nodeInterval w' j ∧
        ∀ t ∈ nodeInterval w j,
          sumOfTranslates K J r w t ≤ sumOfTranslates K J r w' t) ∧
      (∀ i ∈ I_set, intervalMax K J r w' i ≤ intervalMax K J r w i) ∧
      (∀ j ∈ J_set, intervalMax K J r w j ≤ intervalMax K J r w' j) := by
  obtain ⟨w', hw', hw'_ne, hnorm, hI, hJ_pure, _⟩ :=
    exists_pureSumOfTranslates_perturbation hM hr hw hI_ne hJ_ne hdisj hcov hε
  have hw_cl := openSimplex_subset_closedSimplex n hw
  have hw'_cl := openSimplex_subset_closedSimplex n hw'
  have hr0 : ∀ i, 0 ≤ r i := fun i ↦ (hr i).le
  have hF_I : ∀ i ∈ I_set, nodeInterval w' i ⊆ nodeInterval w i ∧
      ∀ t ∈ nodeInterval w' i, sumOfTranslates K J r w' t ≤ sumOfTranslates K J r w t :=
    fun i hi ↦ ⟨(hI i hi).1, fun t ht ↦ by
      rw [sumOfTranslates_def, sumOfTranslates_def]
      exact add_le_add le_rfl ((hI i hi).2 t ht)⟩
  have hF_J : ∀ j ∈ J_set, nodeInterval w j ⊆ nodeInterval w' j ∧
      ∀ t ∈ nodeInterval w j, sumOfTranslates K J r w t ≤ sumOfTranslates K J r w' t :=
    fun j hj ↦ ⟨(hJ_pure j hj).1, fun t ht ↦ by
      rw [sumOfTranslates_def, sumOfTranslates_def]
      exact add_le_add le_rfl ((hJ_pure j hj).2 t ht)⟩
  refine ⟨w', hw', hw'_ne, hnorm, hF_I, hF_J, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · exact intervalMax_le fun t ht ↦ ((hF_I i hi).2 t ht).trans
      (le_intervalMax hM.toIsKernelFunction hJ hr0 hw_cl ((hF_I i hi).1 ht))
  · exact intervalMax_le fun t ht ↦ ((hF_J j hj).2 t ht).trans
      (le_intervalMax hM.toIsKernelFunction hJ hr0 hw'_cl ((hF_J j hj).1 ht))

/-- **General Maximum Perturbation Lemma (Strict Form)**: for a monotone, strictly concave kernel
$K$, upper semicontinuous $n$-field function $J$, positive weights $r_i > 0$, non-degenerate node
system $\mathbf{w} \in S_n$, non-trivial partition $\mathcal{I} \cup \mathcal{J} =
\mathrm{Fin}(n + 1)$, and $\varepsilon > 0$, there exists
$\mathbf{w}' \in S_n \setminus \{\mathbf{w}\}$ with $\|\mathbf{w}' - \mathbf{w}\| < \varepsilon$
satisfying:
1. Weak pointwise and interval-maximum inequalities on $\mathcal{I}$ and $\mathcal{J}$;
2. Strict pointwise inequalities wherever $F(\mathbf{w}, t) \ne -\infty$, and at all $t$ in the
   respective intervals with $J(t) \ne -\infty$ whenever $K(0) \ne -\infty$;
3. Strict interval-maximum inequalities $m_i(\mathbf{w}') < m_i(\mathbf{w})$ ($i \in \mathcal{I}$)
   and $m_j(\mathbf{w}) < m_j(\mathbf{w}')$ ($j \in \mathcal{J}$) for every index whose original
   interval maximum is non-singular ($\ne -\infty$). -/
theorem gen_max_perturbation_strict {n : ℕ} {K J : ℝ → WithBot ℝ}
    (hM : IsMonotoneKernel K) (hSC : IsStrictlyConcaveKernel K)
    (hJ : IsFieldFunction n J) (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1))
    {r w : Fin n → ℝ} (hr : ∀ i, 0 < r i) (hw : w ∈ openSimplex n)
    {I_set J_set : Set (Fin (n + 1))}
    (hI_ne : I_set.Nonempty) (hJ_ne : J_set.Nonempty)
    (hdisj : Disjoint I_set J_set) (hcov : I_set ∪ J_set = Set.univ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w' ∈ openSimplex n, w' ≠ w ∧ ‖w' - w‖ < ε ∧
      (∀ i ∈ I_set, nodeInterval w' i ⊆ nodeInterval w i ∧
        ∀ t ∈ nodeInterval w' i,
          sumOfTranslates K J r w' t ≤ sumOfTranslates K J r w t) ∧
      (∀ j ∈ J_set, nodeInterval w j ⊆ nodeInterval w' j ∧
        ∀ t ∈ nodeInterval w j,
          sumOfTranslates K J r w t ≤ sumOfTranslates K J r w' t) ∧
      (∀ i ∈ I_set, intervalMax K J r w' i ≤ intervalMax K J r w i) ∧
      (∀ j ∈ J_set, intervalMax K J r w j ≤ intervalMax K J r w' j) ∧
      (∀ i ∈ I_set, ∀ t ∈ nodeInterval w' i,
        sumOfTranslates K J r w t ≠ ⊥ →
          sumOfTranslates K J r w' t < sumOfTranslates K J r w t) ∧
      (∀ j ∈ J_set, ∀ t ∈ nodeInterval w j,
        sumOfTranslates K J r w t ≠ ⊥ →
          sumOfTranslates K J r w t < sumOfTranslates K J r w' t) ∧
      (K 0 ≠ ⊥ →
        (∀ i ∈ I_set, ∀ t ∈ nodeInterval w' i,
          J t ≠ ⊥ → sumOfTranslates K J r w' t < sumOfTranslates K J r w t) ∧
        (∀ j ∈ J_set, ∀ t ∈ nodeInterval w j,
          J t ≠ ⊥ → sumOfTranslates K J r w t < sumOfTranslates K J r w' t)) ∧
      (∀ i ∈ I_set, intervalMax K J r w i ≠ ⊥ →
        intervalMax K J r w' i < intervalMax K J r w i) ∧
      (∀ j ∈ J_set, intervalMax K J r w j ≠ ⊥ →
        intervalMax K J r w j < intervalMax K J r w' j) := by
  obtain ⟨w', hw', hw'_ne, hnorm, hI, hJ_pure, hSC_pure⟩ :=
    exists_pureSumOfTranslates_perturbation hM hr hw hI_ne hJ_ne hdisj hcov hε
  obtain ⟨hI_lt_pure, hJ_lt_pure⟩ := hSC_pure hSC
  have hw_cl := openSimplex_subset_closedSimplex n hw
  have hw'_cl := openSimplex_subset_closedSimplex n hw'
  have hr0 : ∀ i, 0 ≤ r i := fun i ↦ (hr i).le
  have hF_I : ∀ i ∈ I_set, nodeInterval w' i ⊆ nodeInterval w i ∧
      ∀ t ∈ nodeInterval w' i, sumOfTranslates K J r w' t ≤ sumOfTranslates K J r w t :=
    fun i hi ↦ ⟨(hI i hi).1, fun t ht ↦ by
      rw [sumOfTranslates_def, sumOfTranslates_def]
      exact add_le_add le_rfl ((hI i hi).2 t ht)⟩
  have hF_J : ∀ j ∈ J_set, nodeInterval w j ⊆ nodeInterval w' j ∧
      ∀ t ∈ nodeInterval w j, sumOfTranslates K J r w t ≤ sumOfTranslates K J r w' t :=
    fun j hj ↦ ⟨(hJ_pure j hj).1, fun t ht ↦ by
      rw [sumOfTranslates_def, sumOfTranslates_def]
      exact add_le_add le_rfl ((hJ_pure j hj).2 t ht)⟩
  have hF_I_lt : ∀ i ∈ I_set, ∀ t ∈ nodeInterval w' i,
      sumOfTranslates K J r w t ≠ ⊥ →
        sumOfTranslates K J r w' t < sumOfTranslates K J r w t := fun i hi t ht hne ↦ by
    rw [sumOfTranslates_def, sumOfTranslates_def]
    exact add_left_lt_of_ne_bot (fun hb ↦ hne (sumOfTranslates_eq_bot_iff.mpr (Or.inl hb)))
      (hI_lt_pure i hi t ht fun hb ↦ hne (by rw [sumOfTranslates_def, hb, WithBot.add_bot]))
  have hF_J_lt : ∀ j ∈ J_set, ∀ t ∈ nodeInterval w j,
      sumOfTranslates K J r w t ≠ ⊥ →
        sumOfTranslates K J r w t < sumOfTranslates K J r w' t := fun j hj t ht hne ↦ by
    rw [sumOfTranslates_def, sumOfTranslates_def]
    exact add_left_lt_of_ne_bot (fun hb ↦ hne (sumOfTranslates_eq_bot_iff.mpr (Or.inl hb)))
      (hJ_lt_pure j hj t ht fun hb ↦ hne (by rw [sumOfTranslates_def, hb, WithBot.add_bot]))
  refine ⟨w', hw', hw'_ne, hnorm, hF_I, hF_J,
    fun i hi ↦ intervalMax_le fun t ht ↦ ((hF_I i hi).2 t ht).trans
      (le_intervalMax hM.toIsKernelFunction hJ hr0 hw_cl ((hF_I i hi).1 ht)),
    fun j hj ↦ intervalMax_le fun t ht ↦ ((hF_J j hj).2 t ht).trans
      (le_intervalMax hM.toIsKernelFunction hJ hr0 hw'_cl ((hF_J j hj).1 ht)),
    hF_I_lt, hF_J_lt,
    fun hK0 ↦ ⟨fun i hi t ht hJt ↦ hF_I_lt i hi t ht
      (sumOfTranslates_ne_bot_of_kernel_zero_ne_bot hM.toIsKernelFunction hK0 hw
        (nodeInterval_subset_Icc hw'_cl i ht) hJt),
      fun j hj t ht hJt ↦ hF_J_lt j hj t ht
        (sumOfTranslates_ne_bot_of_kernel_zero_ne_bot hM.toIsKernelFunction hK0 hw
          (nodeInterval_subset_Icc hw_cl j ht) hJt)⟩,
    fun i hi hmi ↦ ?_, fun j hj hmj ↦ ?_⟩
  · obtain ⟨t₀, ht₀, _, hmax_eq⟩ :=
      exists_isMaxOn_nodeInterval hM.toIsKernelFunction hr hJ_usc hw'_cl i
    by_cases hbot : sumOfTranslates K J r w' t₀ = ⊥
    · rw [← hmax_eq, hbot]
      exact bot_lt_iff_ne_bot.mpr hmi
    · have hw_t₀_ne : sumOfTranslates K J r w t₀ ≠ ⊥ :=
        ne_bot_of_le_ne_bot hbot ((hF_I i hi).2 t₀ ht₀)
      calc
        intervalMax K J r w' i = sumOfTranslates K J r w' t₀ := hmax_eq.symm
        _ < sumOfTranslates K J r w t₀ := hF_I_lt i hi t₀ ht₀ hw_t₀_ne
        _ ≤ intervalMax K J r w i :=
          le_intervalMax hM.toIsKernelFunction hJ hr0 hw_cl ((hF_I i hi).1 ht₀)
  · obtain ⟨t₀, ht₀, _, hmax_eq⟩ :=
      exists_isMaxOn_nodeInterval hM.toIsKernelFunction hr hJ_usc hw_cl j
    have hw_t₀_ne : sumOfTranslates K J r w t₀ ≠ ⊥ := hmax_eq.symm ▸ hmj
    calc
      intervalMax K J r w j = sumOfTranslates K J r w t₀ := hmax_eq.symm
      _ < sumOfTranslates K J r w' t₀ := hF_J_lt j hj t₀ ht₀ hw_t₀_ne
      _ ≤ intervalMax K J r w' j :=
        le_intervalMax hM.toIsKernelFunction hJ hr0 hw'_cl ((hF_J j hj).1 ht₀)

/-- **Regularity-Set Specialization of the General Maximum Perturbation Lemma**: for a regular node
system $\mathbf{w} \in Y$, a monotone strictly concave kernel $K$, an upper semicontinuous $n$-field
function $J$, positive weights $r_i > 0$, a non-trivial partition
$\mathcal{I} \cup \mathcal{J} = \mathrm{Fin}(n + 1)$, and $\varepsilon > 0$, there exists
$\mathbf{w}' \in S_n \setminus \{\mathbf{w}\}$ with $\|\mathbf{w}' - \mathbf{w}\| < \varepsilon$
(and $\mathbf{w}' \in Y$ whenever $K$ is singular) such that $m_i(\mathbf{w}') < m_i(\mathbf{w})$
for all $i \in \mathcal{I}$ and $m_j(\mathbf{w}) < m_j(\mathbf{w}')$ for all $j \in \mathcal{J}$. -/
theorem gen_max_perturbation_regularitySet {n : ℕ} {K J : ℝ → WithBot ℝ}
    (hM : IsMonotoneKernel K) (hSC : IsStrictlyConcaveKernel K)
    (hJ : IsFieldFunction n J) (hJ_usc : UpperSemicontinuousOn J (Set.Icc (0 : ℝ) 1))
    {r w : Fin n → ℝ} (hr : ∀ i, 0 < r i) (hwY : w ∈ regularitySet K J r)
    {I_set J_set : Set (Fin (n + 1))}
    (hI_ne : I_set.Nonempty) (hJ_ne : J_set.Nonempty)
    (hdisj : Disjoint I_set J_set) (hcov : I_set ∪ J_set = Set.univ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w' ∈ openSimplex n, w' ≠ w ∧ ‖w' - w‖ < ε ∧
      (IsSingularKernel K → w' ∈ regularitySet K J r) ∧
      (∀ i ∈ I_set, nodeInterval w' i ⊆ nodeInterval w i ∧
        ∀ t ∈ nodeInterval w' i,
          sumOfTranslates K J r w' t ≤ sumOfTranslates K J r w t) ∧
      (∀ j ∈ J_set, nodeInterval w j ⊆ nodeInterval w' j ∧
        ∀ t ∈ nodeInterval w j,
          sumOfTranslates K J r w t ≤ sumOfTranslates K J r w' t) ∧
      (∀ i ∈ I_set, intervalMax K J r w' i < intervalMax K J r w i) ∧
      (∀ j ∈ J_set, intervalMax K J r w j < intervalMax K J r w' j) := by
  obtain ⟨hw, hreg⟩ := mem_regularitySet_iff.mp hwY
  by_cases hSing : IsSingularKernel K
  · obtain ⟨δ, hδ, hball⟩ :=
      Metric.isOpen_iff.mp (isOpen_regularitySet hSing hJ (fun i ↦ (hr i).le)) w hwY
    obtain ⟨w', hw', hw'_ne, hnorm, hF_I, hF_J, _, _, _, _, _, hmI, hmJ⟩ :=
      gen_max_perturbation_strict hM hSC hJ hJ_usc hr hw hI_ne hJ_ne hdisj hcov (lt_min hε hδ)
    refine ⟨w', hw', hw'_ne, hnorm.trans_le (min_le_left _ _), fun _ ↦ hball
      (by rw [Metric.mem_ball, dist_eq_norm]; exact hnorm.trans_le (min_le_right _ _)),
      hF_I, hF_J, fun i hi ↦ hmI i hi (hreg i), fun j hj ↦ hmJ j hj (hreg j)⟩
  · obtain ⟨w', hw', hw'_ne, hnorm, hF_I, hF_J, _, _, _, _, _, hmI, hmJ⟩ :=
      gen_max_perturbation_strict hM hSC hJ hJ_usc hr hw hI_ne hJ_ne hdisj hcov hε
    exact ⟨w', hw', hw'_ne, hnorm, fun hs ↦ absurd hs hSing, hF_I, hF_J,
      fun i hi ↦ hmI i hi (hreg i), fun j hj ↦ hmJ j hj (hreg j)⟩

/-! ### 5. Stationary-Node Counterexample to Unrepaired Pointwise Strictness -/

/-- Concrete counterexample showing that for $n = 2$, $r = (1, 1)$, $K = \log |\cdot|$,
$J \equiv 0$, $\mathbf{w} = (1/3, 2/3) \in Y$, $\mathcal{I} = \{0, 1\}$, and $\mathcal{J} = \{2\}$,
every kernel, field, regularity, and partition assumption holds, yet *every* $\mathbf{w}' \in S_2$
satisfying $I_0(\mathbf{w}') \subseteq I_0(\mathbf{w})$ and
$I_1(\mathbf{w}') \subseteq I_1(\mathbf{w})$ must fix $w_0' = 1/3$, so at
$t = 1/3 \in I_0(\mathbf{w}') \cap I_1(\mathbf{w}')$ one has $J(1/3) = 0 \ne -\infty$ and
$F(\mathbf{w}', 1/3) = -\infty = F(\mathbf{w}, 1/3)$. -/
theorem gen_max_perturbation_stationary_node_counterexample :
    let r : Fin 2 → ℝ := fun _ ↦ 1
    let w : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let I_set : Set (Fin 3) := {0, 1}
    let J_set : Set (Fin 3) := {2}
    IsSingularKernel logKernel ∧
      IsStrictlyConcaveKernel logKernel ∧
      IsMonotoneKernel logKernel ∧
      IsStrictlyMonotoneKernel logKernel ∧
      IsFieldFunction 2 zeroField ∧
      UpperSemicontinuousOn zeroField (Set.Icc (0 : ℝ) 1) ∧
      (∀ i : Fin 2, 0 < r i) ∧
      w ∈ regularitySet logKernel zeroField r ∧
      I_set.Nonempty ∧
      J_set.Nonempty ∧
      Disjoint I_set J_set ∧
      I_set ∪ J_set = Set.univ ∧
      ∀ w' ∈ openSimplex 2,
        nodeInterval w' 0 ⊆ nodeInterval w 0 →
        nodeInterval w' 1 ⊆ nodeInterval w 1 →
        w' 0 = 1 / 3 ∧
          (1 / 3 : ℝ) ∈ nodeInterval w' 0 ∩ nodeInterval w' 1 ∧
          zeroField (1 / 3) ≠ ⊥ ∧
          sumOfTranslates logKernel zeroField r w' (1 / 3) = ⊥ ∧
          sumOfTranslates logKernel zeroField r w (1 / 3) = ⊥ ∧
          ¬ sumOfTranslates logKernel zeroField r w' (1 / 3) <
            sumOfTranslates logKernel zeroField r w (1 / 3) := by
  intro r w I_set J_set
  have hw_open : w ∈ openSimplex 2 := by
    rw [mem_openSimplex_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> norm_num [w]
    · fin_cases i <;> fin_cases j <;> simp_all [w]; norm_num
  have hsing_empty : interior (singularitySet zeroField) = ∅ := by
    have heq : singularitySet zeroField = ∅ := by
      ext t
      rw [mem_singularitySet_iff, zeroField_apply]
      exact ⟨fun ⟨_, hb⟩ ↦ absurd hb WithBot.zero_ne_bot, False.elim⟩
    rw [heq, interior_empty]
  have hw_reg : w ∈ regularitySet logKernel zeroField r := by
    have hreg_eq := (regularitySet_eq_openSimplex_iff (by norm_num : 2 ≤ 2)
      isSingularKernel_logKernel (isFieldFunction_zeroField 2) (fun _ ↦ zero_le_one)).mpr
      hsing_empty
    exact hreg_eq.symm ▸ hw_open
  refine ⟨isSingularKernel_logKernel, isStrictlyConcaveKernel_logKernel,
    isMonotoneKernel_logKernel, isStrictlyMonotoneKernel_logKernel,
    isFieldFunction_zeroField 2, upperSemicontinuous_zeroField.upperSemicontinuousOn _,
    fun _ ↦ zero_lt_one, hw_reg, ⟨0, by simp [I_set]⟩, ⟨2, by simp [J_set]⟩,
    Set.disjoint_left.mpr (by intro x hx1 hx2; fin_cases x <;> simp_all [I_set, J_set]),
    by ext x; fin_cases x <;> simp [I_set, J_set], ?_⟩
  intro w' hw' hsub0 hsub1
  obtain ⟨hw'_bnd, hw'_mono⟩ := mem_openSimplex_iff.mp hw'
  have hI0_w' : nodeInterval w' 0 = Set.Icc 0 (w' 0) :=
    nodeInterval_zero_of_pos (by norm_num : 0 < 2) w'
  have hI0_w : nodeInterval w 0 = Set.Icc 0 (1 / 3) := by
    simpa [w] using nodeInterval_zero_of_pos (by norm_num : 0 < 2) w
  have hI1_w' : nodeInterval w' 1 = Set.Icc (w' 0) (w' 1) :=
    nodeInterval_succ_of_lt w' (i := 0) (by norm_num)
  have hI1_w : nodeInterval w 1 = Set.Icc (1 / 3) (2 / 3) := by
    simpa [w] using nodeInterval_succ_of_lt w (i := 0) (by norm_num)
  have hw'0_le : w' 0 ≤ 1 / 3 := by
    have hmem : w' 0 ∈ nodeInterval w 0 :=
      hsub0 (hI0_w'.symm ▸ ⟨(hw'_bnd 0).1.le, le_rfl⟩)
    exact (hI0_w ▸ hmem).2
  have hw'0_ge : 1 / 3 ≤ w' 0 := by
    have hmem : w' 0 ∈ nodeInterval w 1 :=
      hsub1 (hI1_w'.symm ▸ ⟨le_rfl, (hw'_mono (by norm_num : (0 : Fin 2) < 1)).le⟩)
    exact (hI1_w ▸ hmem).1
  have hw'0_eq : w' 0 = 1 / 3 := le_antisymm hw'0_le hw'0_ge
  have hmem_inter : (1 / 3 : ℝ) ∈ nodeInterval w' 0 ∩ nodeInterval w' 1 :=
    ⟨hI0_w'.symm ▸ ⟨by norm_num, hw'0_eq.symm.le⟩,
      hI1_w'.symm ▸ ⟨hw'0_eq.le, hw'0_eq ▸ (hw'_mono (by norm_num : (0 : Fin 2) < 1)).le⟩⟩
  have hbot_w' : sumOfTranslates logKernel zeroField r w' (1 / 3) = ⊥ :=
    sumOfTranslates_eq_bot_iff.mpr (Or.inr ⟨0, by rw [hw'0_eq, sub_self, logKernel_zero]⟩)
  have hbot_w : sumOfTranslates logKernel zeroField r w (1 / 3) = ⊥ :=
    sumOfTranslates_eq_bot_iff.mpr (Or.inr ⟨0, by
      have hw0 : w 0 = 1 / 3 := rfl
      rw [hw0, sub_self, logKernel_zero]⟩)
  exact ⟨hw'0_eq, hmem_inter, by rw [zeroField_apply]; exact WithBot.zero_ne_bot,
    hbot_w', hbot_w, by rw [hbot_w', hbot_w]; exact lt_irrefl ⊥⟩

end Papers.arxiv_2112_10169

end

