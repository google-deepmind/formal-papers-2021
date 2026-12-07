module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stewart N. Ethier, "Bertrand's analysis of
   baccarat", arXiv:2107.00198 (v6), https://arxiv.org/abs/2107.00198. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00198.BorelPuntoBanco
public import Papers.arxiv_2107_00198.FullGamePayoffs
public import PaperLib.Optimization.GameTheory.NashEquilibrium

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Game-Theoretic Solutions of Both $2 \times 2$ Zero-Sum Baccarat Games

This module formalizes the Section 4 (``) game-theoretic solutions of both
$2 \times 2$ zero-sum matrix games $E$ (`condFiveMatrix`) and $\overline{E}$ (`fullCoupMatrix`)
from Stewart N. Ethier, *Bertrand's analysis of baccarat* (`arXiv:2107.00198v6`), building on
`Papers.arxiv_2107_00198.BorelPuntoBanco`, `Papers.arxiv_2107_00198.FullGamePayoffs`, and
`PaperLib.Optimization.GameTheory.NashEquilibrium`, using only standard Lean axioms:

- **General $2 \times 2$ zero-sum package**: equivalence between mixed-strategy Nash equilibria of
  `GameTheory.zeroSumPayoff K` and saddle points of `GameTheory.matrixBilinearPayoff K` on
  `Convexity.StdSimplex ℝ (Fin 2)`, together with pure-strategy duality gaps, absence of pure
  equilibria, unique mixed saddle points and Nash equilibria, and minimax values.
- **Conditional-on-5 game $E$ (`condFiveMatrix`, `\eqref{2x2,E}`)**: pure duality gap
  `175/23153 < 479/23153`, unique mixed strategies `condFiveBankerOpt` `(1541/2592, 1051/2592)`
  and `condFivePlayerOpt` `(19/162, 143/162)`, and minimax value `341/22194 > 0`.
- **Full-coup game $\overline{E}$ (`fullCoupMatrix`)**: pure duality gap
  `-66016/4826809 < -57360/4826809`, unique mixed strategies
  `fullCoupBankerOpt = condFiveBankerOpt` `(1541/2592, 1051/2592)` and `fullCoupPlayerOpt`
  `(541/2592, 2051/2592)`, and minimax value `-9860911/781943058 < 0`.

## Main declarations

- `Papers.arxiv_2107_00198.condFiveMatrix`, `Papers.arxiv_2107_00198.condFiveKernel`,
  `Papers.arxiv_2107_00198.condFiveMatrix_eq`, `Papers.arxiv_2107_00198.condFivePlayerOpt`,
  `Papers.arxiv_2107_00198.condFiveBankerOpt`: conditional-on-5 game matrix and equilibrium
  strategies.
- `Papers.arxiv_2107_00198.pure_duality_gap_condFiveKernel`,
  `Papers.arxiv_2107_00198.not_exists_pure_saddle_condFiveKernel`,
  `Papers.arxiv_2107_00198.not_exists_pure_nash_condFiveKernel`,
  `Papers.arxiv_2107_00198.isSaddlePointOn_condFiveKernel_iff`,
  `Papers.arxiv_2107_00198.existsUnique_isSaddlePointOn_condFiveKernel`,
  `Papers.arxiv_2107_00198.isMixedNashEquilibrium_condFiveKernel_iff`,
  `Papers.arxiv_2107_00198.existsUnique_isMixedNashEquilibrium_condFiveKernel`,
  `Papers.arxiv_2107_00198.value_condFiveKernel`: complete solution of $E$.
- `Papers.arxiv_2107_00198.fullCoupMatrix`, `Papers.arxiv_2107_00198.fullCoupKernel`,
  `Papers.arxiv_2107_00198.fullCoupMatrix_eq`, `Papers.arxiv_2107_00198.fullCoupPlayerOpt`,
  `Papers.arxiv_2107_00198.fullCoupBankerOpt`,
  `Papers.arxiv_2107_00198.fullCoupBankerOpt_eq_condFiveBankerOpt`: full-coup game matrix and
  equilibrium strategies.
- `Papers.arxiv_2107_00198.pure_duality_gap_fullCoupKernel`,
  `Papers.arxiv_2107_00198.not_exists_pure_saddle_fullCoupKernel`,
  `Papers.arxiv_2107_00198.not_exists_pure_nash_fullCoupKernel`,
  `Papers.arxiv_2107_00198.isSaddlePointOn_fullCoupKernel_iff`,
  `Papers.arxiv_2107_00198.existsUnique_isSaddlePointOn_fullCoupKernel`,
  `Papers.arxiv_2107_00198.isMixedNashEquilibrium_fullCoupKernel_iff`,
  `Papers.arxiv_2107_00198.existsUnique_isMixedNashEquilibrium_fullCoupKernel`,
  `Papers.arxiv_2107_00198.value_fullCoupKernel`: complete solution of $\overline{E}$.

## Source correspondence

- Section 4 (`main.tex:279-293`): `\eqref{2x2,E}`, absence of pure equilibria, and unique mixed
  saddle points, Nash equilibria, and minimax values for $E$ and $\overline{E}$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_00198

/-! ### Game-theoretic solutions of both $2 \times 2$ zero-sum games (`main.tex:279-293`) -/

/-- Local `Fintype` instance for `GameTheory.twoPlayerSpace (Fin 2) (Fin 2) j`. -/
local instance instFintypeTwoPlayerSpace (j : Fin 2) :
    Fintype (GameTheory.twoPlayerSpace (Fin 2) (Fin 2) j) :=
  Fin.cases (inferInstance : Fintype (Fin 2)) (fun _ ↦ (inferInstance : Fintype (Fin 2))) j

private lemma mixedPayoff_zeroSum_eval (K : Fin 2 → Fin 2 → ℝ)
    (σ : ∀ j, Convexity.StdSimplex ℝ (GameTheory.twoPlayerSpace (Fin 2) (Fin 2) j))
    (i : Fin 2) :
    GameTheory.mixedPayoff (GameTheory.zeroSumPayoff K) i σ =
      (if i = 0 then -1 else 1) * GameTheory.matrixBilinearPayoff K (σ 0) (σ 1) := by
  let s0 : Convexity.StdSimplex ℝ (Fin 2) := σ 0
  let s1 : Convexity.StdSimplex ℝ (Fin 2) := σ 1
  let e : (∀ j, GameTheory.twoPlayerSpace (Fin 2) (Fin 2) j) ≃ Fin 2 × Fin 2 :=
    ⟨fun x ↦ (x 0, x 1), fun p ↦ GameTheory.twoPlayerProfile p.1 p.2,
      fun x ↦ by ext j; fin_cases j <;> rfl, fun p ↦ by ext <;> rfl⟩
  change _ = (if i = 0 then -1 else 1) * GameTheory.matrixBilinearPayoff K s0 s1
  rw [GameTheory.mixedPayoff_apply, GameTheory.matrixBilinearPayoff_apply, Fintype.sum_equiv e _
    (fun p : Fin 2 × Fin 2 ↦ s0.weights p.1 * s1.weights p.2 *
      GameTheory.zeroSumPayoff K i (GameTheory.twoPlayerProfile p.1 p.2))
    (fun x ↦ by
      have hx : GameTheory.twoPlayerProfile (e x).1 (e x).2 = x := by
        ext k; fin_cases k <;> rfl
      rw [Fin.prod_univ_two, hx]; rfl), Fintype.sum_prod_type]
  fin_cases i <;> simp only [Fin.sum_univ_two] <;> norm_num <;> ring

private lemma isMixedNashEquilibrium_zeroSumPayoff_iff_isSaddlePointOn (K : Fin 2 → Fin 2 → ℝ)
    (σ : ∀ j, Convexity.StdSimplex ℝ (GameTheory.twoPlayerSpace (Fin 2) (Fin 2) j)) :
    GameTheory.IsMixedNashEquilibrium (GameTheory.zeroSumPayoff K) σ ↔
      IsSaddlePointOn Set.univ Set.univ (GameTheory.matrixBilinearPayoff K) (σ 0) (σ 1) := by
  let s0 : Convexity.StdSimplex ℝ (Fin 2) := σ 0
  let s1 : Convexity.StdSimplex ℝ (Fin 2) := σ 1
  change _ ↔ IsSaddlePointOn Set.univ Set.univ (GameTheory.matrixBilinearPayoff K) s0 s1
  rw [GameTheory.isMixedNashEquilibrium_iff, Fin.forall_fin_two]
  simp_rw [mixedPayoff_zeroSum_eval]
  simp only [↓reduceIte, one_ne_zero, neg_one_mul, one_mul,
    Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), neg_le_neg_iff]
  exact ⟨fun ⟨h0, h1⟩ q' _ p' _ ↦ (h1 p').trans (h0 q'),
    fun hs ↦ ⟨fun q' ↦ hs q' (Set.mem_univ _) s1 (Set.mem_univ _),
      fun p' ↦ hs s0 (Set.mem_univ _) p' (Set.mem_univ _)⟩⟩

private lemma sInf_fin2 {f : Fin 2 → ℝ} (k : Fin 2) {m : ℝ} (hk : f k = m)
    (hm : m ≤ f 0 ∧ m ≤ f 1) : sInf (f '' Set.univ) = m :=
  le_antisymm (csInf_le (Set.toFinite _).bddBelow ⟨k, Set.mem_univ _, hk⟩)
    (le_csInf (Set.Nonempty.image _ Set.univ_nonempty)
      (by rintro _ ⟨i, -, rfl⟩; fin_cases i <;> [exact hm.1; exact hm.2]))

private lemma sSup_fin2 {f : Fin 2 → ℝ} (k : Fin 2) {m : ℝ} (hk : f k = m)
    (hm : f 0 ≤ m ∧ f 1 ≤ m) : sSup (f '' Set.univ) = m :=
  le_antisymm (csSup_le (Set.Nonempty.image _ Set.univ_nonempty)
      (by rintro _ ⟨i, -, rfl⟩; fin_cases i <;> [exact hm.1; exact hm.2]))
    (le_csSup (Set.toFinite _).bddAbove ⟨k, Set.mem_univ _, hk⟩)

private abbrev TwoByTwoProps (K : Fin 2 → Fin 2 → ℝ)
    (qStar pStar : Convexity.StdSimplex ℝ (Fin 2)) (vMin vMax vMix : ℝ) : Prop :=
  (GameTheory.maximinValue Set.univ Set.univ K = vMin ∧
    GameTheory.minimaxValue Set.univ Set.univ K = vMax ∧
    GameTheory.maximinValue Set.univ Set.univ K < GameTheory.minimaxValue Set.univ Set.univ K) ∧
  (¬ ∃ v u : Fin 2, IsSaddlePointOn Set.univ Set.univ K v u) ∧
  (¬ ∃ x : ∀ j, GameTheory.twoPlayerSpace (Fin 2) (Fin 2) j,
    GameTheory.IsNashEquilibrium (GameTheory.zeroSumPayoff K) x) ∧
  (∀ q p : Convexity.StdSimplex ℝ (Fin 2),
    IsSaddlePointOn Set.univ Set.univ (GameTheory.matrixBilinearPayoff K) q p ↔
      q = qStar ∧ p = pStar) ∧
  (∃! qp : Convexity.StdSimplex ℝ (Fin 2) × Convexity.StdSimplex ℝ (Fin 2),
    IsSaddlePointOn Set.univ Set.univ (GameTheory.matrixBilinearPayoff K) qp.1 qp.2) ∧
  (∀ σ : ∀ j, Convexity.StdSimplex ℝ (GameTheory.twoPlayerSpace (Fin 2) (Fin 2) j),
    GameTheory.IsMixedNashEquilibrium (GameTheory.zeroSumPayoff K) σ ↔
      σ = Fin.cases qStar (fun _ ↦ pStar)) ∧
  (∃! σ : ∀ j, Convexity.StdSimplex ℝ (GameTheory.twoPlayerSpace (Fin 2) (Fin 2) j),
    GameTheory.IsMixedNashEquilibrium (GameTheory.zeroSumPayoff K) σ) ∧
  (GameTheory.maximinValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff K) = vMix ∧
    GameTheory.matrixBilinearPayoff K qStar pStar = vMix ∧
    GameTheory.minimaxValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff K) = vMix)

private lemma saddle_coord_eq {D a b : ℝ} (hD : 0 < D) (hb0 : 0 < b) (hb1 : 0 < 1 - b)
    (h1 : 0 ≤ D * a * (1 - b)) (h0 : 0 ≤ D * a * (0 - b)) : a = 0 := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · linarith [mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hD ha) hb1]
  · rfl
  · linarith [mul_neg_of_pos_of_neg (mul_pos hD ha) (by linarith : 0 - b < 0)]

private lemma twoByTwo_game_package (M K : Fin 2 → Fin 2 → ℝ) (hK : K = fun v u ↦ M u v)
    (qStar pStar : Convexity.StdSimplex ℝ (Fin 2)) (vMix : ℝ)
    (h00_11 : M 0 0 < M 1 1) (h11_10 : M 1 1 < M 1 0) (h10_01 : M 1 0 < M 0 1)
    (hq : qStar.weights 0 = (M 0 1 - M 1 1) / (M 0 1 - M 0 0 + M 1 0 - M 1 1))
    (hp : pStar.weights 0 = (M 1 0 - M 1 1) / (M 0 1 - M 0 0 + M 1 0 - M 1 1))
    (hv : vMix = (M 0 1 * M 1 0 - M 0 0 * M 1 1) / (M 0 1 - M 0 0 + M 1 0 - M 1 1)) :
    TwoByTwoProps K qStar pStar (M 1 1) (M 1 0) vMix := by
  have hKu (v u : Fin 2) : K v u = M u v := congrFun (congrFun hK v) u
  have hcol0 : sInf ((fun v : Fin 2 ↦ K v 0) '' Set.univ) = M 0 0 := sInf_fin2 0 (hKu 0 0)
    ⟨(hKu 0 0).ge, (h00_11.trans (h11_10.trans h10_01)).le.trans_eq (hKu 1 0).symm⟩
  have hcol1 : sInf ((fun v : Fin 2 ↦ K v 1) '' Set.univ) = M 1 1 :=
    sInf_fin2 1 (hKu 1 1) ⟨h11_10.le.trans_eq (hKu 0 1).symm, (hKu 1 1).ge⟩
  have hrow0 : sSup ((fun u : Fin 2 ↦ K 0 u) '' Set.univ) = M 1 0 :=
    sSup_fin2 1 (hKu 0 1) ⟨(hKu 0 0).le.trans (h00_11.trans h11_10).le, (hKu 0 1).le⟩
  have hrow1 : sSup ((fun u : Fin 2 ↦ K 1 u) '' Set.univ) = M 0 1 :=
    sSup_fin2 0 (hKu 1 0) ⟨(hKu 1 0).le, (hKu 1 1).le.trans (h11_10.trans h10_01).le⟩
  have hmax : GameTheory.maximinValue Set.univ Set.univ K = M 1 1 := by
    rw [GameTheory.maximinValue_def]; exact sSup_fin2 1 hcol1 ⟨hcol0.le.trans h00_11.le, hcol1.le⟩
  have hmin : GameTheory.minimaxValue Set.univ Set.univ K = M 1 0 := by
    rw [GameTheory.minimaxValue_def]
    exact sInf_fin2 0 hrow0 ⟨hrow0.ge, h10_01.le.trans_eq hrow1.symm⟩
  have hnoPure : ¬ ∃ v u : Fin 2, IsSaddlePointOn Set.univ Set.univ K v u := by
    rintro ⟨v, u, hs⟩
    have heq := GameTheory.maximinValue_eq_minimaxValue_of_isSaddlePointOn (Set.mem_univ v)
      (Set.mem_univ u) hs (fun _ _ ↦ (Set.toFinite _).bddBelow)
      (fun _ _ ↦ (Set.toFinite _).bddAbove)
    rw [hmax, hmin] at heq; exact h11_10.ne heq
  have hnash : ¬ ∃ x : ∀ j, GameTheory.twoPlayerSpace (Fin 2) (Fin 2) j,
      GameTheory.IsNashEquilibrium (GameTheory.zeroSumPayoff K) x := by
    rintro ⟨x, hx⟩
    let x0 : Fin 2 := x 0
    let x1 : Fin 2 := x 1
    have hprof : x = GameTheory.twoPlayerProfile x0 x1 := by ext j; fin_cases j <;> rfl
    rw [hprof, GameTheory.isNashEquilibrium_zeroSumPayoff_iff] at hx
    exact hnoPure ⟨x0, x1, hx⟩
  set D : ℝ := M 0 1 - M 0 0 + M 1 0 - M 1 1
  have hD : 0 < D := by dsimp [D]; linarith
  have hbil (q p : Convexity.StdSimplex ℝ (Fin 2)) :
      GameTheory.matrixBilinearPayoff K q p =
        vMix - D * (q.weights 0 - qStar.weights 0) * (p.weights 0 - pStar.weights 0) := by
    rw [GameTheory.matrixBilinearPayoff_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have hq1 : q.weights 1 = 1 - q.weights 0 := by linarith [q.total_fin_two]
    have hp1 : p.weights 1 = 1 - p.weights 0 := by linarith [p.total_fin_two]
    simp only [hKu, hq1, hp1, hq, hp, hv]; field_simp; dsimp only [D]; ring
  have hqL (p) : GameTheory.matrixBilinearPayoff K qStar p = vMix := by
    rw [hbil, sub_self, mul_zero, zero_mul, sub_zero]
  have hpR (q) : GameTheory.matrixBilinearPayoff K q pStar = vMix := by
    rw [hbil, sub_self, mul_zero, sub_zero]
  have hsStar : IsSaddlePointOn Set.univ Set.univ (GameTheory.matrixBilinearPayoff K) qStar
      pStar := fun q _ p _ ↦ by rw [hqL p, hpR q]
  have hsaddle : ∀ q p : Convexity.StdSimplex ℝ (Fin 2),
      IsSaddlePointOn Set.univ Set.univ (GameTheory.matrixBilinearPayoff K) q p ↔
        q = qStar ∧ p = pStar := by
    intro q p; refine ⟨fun hs ↦ ?_, by rintro ⟨rfl, rfl⟩; exact hsStar⟩
    have hval := (GameTheory.isSaddlePointOn_value_eq (Set.mem_univ q) (Set.mem_univ p)
      (Set.mem_univ qStar) (Set.mem_univ pStar) hs hsStar).trans (hqL pStar)
    have hq0 : 0 < qStar.weights 0 := by rw [hq]; exact div_pos (by linarith) hD
    have hq1 : 0 < 1 - qStar.weights 0 := by
      rw [hq, one_sub_div hD.ne']; exact div_pos (by dsimp [D]; linarith) hD
    have hp0 : 0 < pStar.weights 0 := by rw [hp]; exact div_pos (by linarith) hD
    have hp1 : 0 < 1 - pStar.weights 0 := by
      rw [hp, one_sub_div hD.ne']; exact div_pos (by dsimp [D]; linarith) hD
    let v0 : Convexity.StdSimplex ℝ (Fin 2) := Convexity.StdSimplex.single 0
    let v1 : Convexity.StdSimplex ℝ (Fin 2) := Convexity.StdSimplex.single 1
    have hle0 := hval ▸ hs q (Set.mem_univ _) v0 (Set.mem_univ _)
    have hle1 := hval ▸ hs q (Set.mem_univ _) v1 (Set.mem_univ _)
    have hge0 := hval ▸ hs v0 (Set.mem_univ _) p (Set.mem_univ _)
    have hge1 := hval ▸ hs v1 (Set.mem_univ _) p (Set.mem_univ _)
    rw [hbil] at hle0 hle1 hge0 hge1
    simp only [v0, v1, Convexity.StdSimplex.weights_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at hle0 hle1 hge0 hge1
    have hq_eq : q.weights 0 - qStar.weights 0 = 0 :=
      saddle_coord_eq hD hp0 hp1 (by linarith) (by linarith)
    rw [mul_right_comm D, ← neg_sub (pStar.weights 0) (p.weights 0), mul_neg, neg_mul,
      sub_neg_eq_add] at hge0 hge1
    have hp_eq : pStar.weights 0 - p.weights 0 = 0 :=
      saddle_coord_eq hD hq0 hq1 (by linarith) (by linarith)
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      first | exact sub_eq_zero.mp hq_eq | exact (sub_eq_zero.mp hp_eq).symm |
        (change q.weights 1 = qStar.weights 1; linarith [q.total_fin_two, qStar.total_fin_two]) |
        (change p.weights 1 = pStar.weights 1; linarith [p.total_fin_two, pStar.total_fin_two])
  have hvals := GameTheory.maximinValue_eq_matrixBilinearPayoff_of_isSaddlePointOn hsStar
  rw [hqL pStar] at hvals
  have hmixedIff (σ : ∀ j, Convexity.StdSimplex ℝ (GameTheory.twoPlayerSpace (Fin 2) (Fin 2) j)) :
      GameTheory.IsMixedNashEquilibrium (GameTheory.zeroSumPayoff K) σ ↔
        σ = Fin.cases qStar (fun _ ↦ pStar) := by
    let s0 : Convexity.StdSimplex ℝ (Fin 2) := σ 0
    let s1 : Convexity.StdSimplex ℝ (Fin 2) := σ 1
    change GameTheory.IsMixedNashEquilibrium (GameTheory.zeroSumPayoff K) σ ↔ _
    rw [isMixedNashEquilibrium_zeroSumPayoff_iff_isSaddlePointOn, hsaddle s0 s1]
    exact ⟨fun ⟨h0, h1⟩ ↦ funext fun j ↦ by fin_cases j <;> first | exact h0 | exact h1,
      fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩
  exact ⟨⟨hmax, hmin, by rw [hmax, hmin]; exact h11_10⟩, hnoPure, hnash, hsaddle,
    ⟨(qStar, pStar), (hsaddle qStar pStar).mpr ⟨rfl, rfl⟩,
      fun qp hqp ↦ Prod.ext ((hsaddle qp.1 qp.2).mp hqp).1 ((hsaddle qp.1 qp.2).mp hqp).2⟩,
    hmixedIff, ⟨Fin.cases qStar (fun _ ↦ pStar), (hmixedIff _).mpr rfl,
      fun σ hσ ↦ (hmixedIff σ).mp hσ⟩,
    ⟨hvals.1, hqL pStar, hvals.2.symm⟩⟩

/-- Payoff matrix $E$ (`\eqref{2x2,E}`, `main.tex:280-284`): Player chooses row `u : Fin 2`
(stand/draw at `5`), Banker chooses column `v : Fin 2` (assumes `non-tireur` / `tireur`). -/
def condFiveMatrix (u v : Fin 2) : ℝ := (condExp u (bestResponseMatrix v) : ℝ)

/-- Definitional equality for `condFiveMatrix`. -/
theorem condFiveMatrix_def (u v : Fin 2) :
    condFiveMatrix u v = (condExp u (bestResponseMatrix v) : ℝ) := by rfl

/-- Evaluation formula for `condFiveMatrix`. -/
@[simp, grind =]
theorem condFiveMatrix_apply (u v : Fin 2) :
    condFiveMatrix u v = (condExp u (bestResponseMatrix v) : ℝ) := by rfl

/-- Transposed zero-sum kernel `condFiveKernel v u := condFiveMatrix u v` with Banker (`v`) as
minimizing player `0` and Player (`u`) as maximizing player `1`. -/
def condFiveKernel (v u : Fin 2) : ℝ := condFiveMatrix u v

/-- Definitional equality for `condFiveKernel`. -/
theorem condFiveKernel_def (v u : Fin 2) : condFiveKernel v u = condFiveMatrix u v := by rfl

/-- Evaluation formula for `condFiveKernel`. -/
@[simp, grind =]
theorem condFiveKernel_apply (v u : Fin 2) : condFiveKernel v u = condFiveMatrix u v := by rfl

/-- Exact rational entries of `condFiveMatrix` (`E` from `\eqref{2x2,E}`). -/
theorem condFiveMatrix_eq :
    condFiveMatrix 0 0 = -44 / 1781 ∧ condFiveMatrix 0 1 = 132 / 1781 ∧
      condFiveMatrix 1 0 = 479 / 23153 ∧ condFiveMatrix 1 1 = 175 / 23153 := by
  simp only [condFiveMatrix_apply, condExp_zero_dZero, condExp_zero_dOne, condExp_one_dZero,
    condExp_one_dOne]; norm_num

/-- Full-coup payoff matrix $\overline{E}$ (`main.tex:288-292`): Player chooses row `u : Fin 2`,
Banker chooses column `v : Fin 2`. -/
def fullCoupMatrix (u v : Fin 2) : ℝ := (fullGameExp u (bestResponseMatrix v) : ℝ)

/-- Definitional equality for `fullCoupMatrix`. -/
theorem fullCoupMatrix_def (u v : Fin 2) :
    fullCoupMatrix u v = (fullGameExp u (bestResponseMatrix v) : ℝ) := by rfl

/-- Evaluation formula for `fullCoupMatrix`. -/
@[simp, grind =]
theorem fullCoupMatrix_apply (u v : Fin 2) :
    fullCoupMatrix u v = (fullGameExp u (bestResponseMatrix v) : ℝ) := by rfl

/-- Transposed zero-sum kernel `fullCoupKernel v u := fullCoupMatrix u v` with Banker (`v`) as
minimizing player `0` and Player (`u`) as maximizing player `1`. -/
def fullCoupKernel (v u : Fin 2) : ℝ := fullCoupMatrix u v

/-- Definitional equality for `fullCoupKernel`. -/
theorem fullCoupKernel_def (v u : Fin 2) : fullCoupKernel v u = fullCoupMatrix u v := by rfl

/-- Evaluation formula for `fullCoupKernel`. -/
@[simp, grind =]
theorem fullCoupKernel_apply (v u : Fin 2) : fullCoupKernel v u = fullCoupMatrix u v := by rfl

/-- Exact rational entries of `fullCoupMatrix` ($\overline{E}$, `main.tex:288-292`). -/
theorem fullCoupMatrix_eq :
    fullCoupMatrix 0 0 = -74176 / 4826809 ∧ fullCoupMatrix 0 1 = -41360 / 4826809 ∧
      fullCoupMatrix 1 0 = -57360 / 4826809 ∧ fullCoupMatrix 1 1 = -66016 / 4826809 := by
  simp only [fullCoupMatrix_apply, fullGameExp_zero_dZero, fullGameExp_zero_dOne,
    fullGameExp_one_dZero, fullGameExp_one_dOne]; norm_num

/-- Player's unique mixed equilibrium strategy `(19/162, 143/162)` in `condFiveMatrix`. -/
noncomputable def condFivePlayerOpt : Convexity.StdSimplex ℝ (Fin 2) :=
  Convexity.StdSimplex.duple (0 : Fin 2) 1 (s := 19 / 162) (t := 143 / 162)
    (by norm_num) (by norm_num) (by norm_num)

/-- Definitional equality for `condFivePlayerOpt`. -/
theorem condFivePlayerOpt_def :
    condFivePlayerOpt = Convexity.StdSimplex.duple (0 : Fin 2) 1 (s := 19 / 162) (t := 143 / 162)
      (by norm_num) (by norm_num) (by norm_num) := by rfl

/-- Banker's unique mixed equilibrium strategy `(1541/2592, 1051/2592)` in `condFiveMatrix`. -/
noncomputable def condFiveBankerOpt : Convexity.StdSimplex ℝ (Fin 2) :=
  Convexity.StdSimplex.duple (0 : Fin 2) 1 (s := 1541 / 2592) (t := 1051 / 2592)
    (by norm_num) (by norm_num) (by norm_num)

/-- Definitional equality for `condFiveBankerOpt`. -/
theorem condFiveBankerOpt_def :
    condFiveBankerOpt = Convexity.StdSimplex.duple (0 : Fin 2) 1 (s := 1541 / 2592)
      (t := 1051 / 2592) (by norm_num) (by norm_num) (by norm_num) := by rfl

/-- Player's unique mixed equilibrium strategy `(541/2592, 2051/2592)` in `fullCoupMatrix`. -/
noncomputable def fullCoupPlayerOpt : Convexity.StdSimplex ℝ (Fin 2) :=
  Convexity.StdSimplex.duple (0 : Fin 2) 1 (s := 541 / 2592) (t := 2051 / 2592)
    (by norm_num) (by norm_num) (by norm_num)

/-- Definitional equality for `fullCoupPlayerOpt`. -/
theorem fullCoupPlayerOpt_def :
    fullCoupPlayerOpt = Convexity.StdSimplex.duple (0 : Fin 2) 1 (s := 541 / 2592)
      (t := 2051 / 2592) (by norm_num) (by norm_num) (by norm_num) := by rfl

/-- Banker's unique mixed equilibrium strategy `(1541/2592, 1051/2592)` in `fullCoupMatrix`. -/
noncomputable def fullCoupBankerOpt : Convexity.StdSimplex ℝ (Fin 2) :=
  Convexity.StdSimplex.duple (0 : Fin 2) 1 (s := 1541 / 2592) (t := 1051 / 2592)
    (by norm_num) (by norm_num) (by norm_num)

/-- Definitional equality for `fullCoupBankerOpt`. -/
theorem fullCoupBankerOpt_def :
    fullCoupBankerOpt = Convexity.StdSimplex.duple (0 : Fin 2) 1 (s := 1541 / 2592)
      (t := 1051 / 2592) (by norm_num) (by norm_num) (by norm_num) := by rfl

/-- Banker's unique mixed equilibrium strategy is identical in `condFiveMatrix` and
`fullCoupMatrix`. -/
theorem fullCoupBankerOpt_eq_condFiveBankerOpt : fullCoupBankerOpt = condFiveBankerOpt := by rfl

private lemma weights_duple_zero {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s + t = 1) :
    (Convexity.StdSimplex.duple (0 : Fin 2) 1 hs ht h).weights 0 = s := by
  simp [Convexity.StdSimplex.weights_duple]

private lemma condFive_bundle :
    TwoByTwoProps condFiveKernel condFiveBankerOpt condFivePlayerOpt
      (175 / 23153) (479 / 23153) (341 / 22194) := by
  obtain ⟨h00, h01, h10, h11⟩ := condFiveMatrix_eq
  simpa only [h11, h10] using twoByTwo_game_package condFiveMatrix condFiveKernel
    (funext₂ condFiveKernel_apply) condFiveBankerOpt condFivePlayerOpt (341 / 22194)
    (by rw [h00, h11]; norm_num) (by rw [h11, h10]; norm_num) (by rw [h10, h01]; norm_num)
    (by rw [condFiveBankerOpt_def, weights_duple_zero, h00, h01, h10, h11]; norm_num)
    (by rw [condFivePlayerOpt_def, weights_duple_zero, h00, h01, h10, h11]; norm_num)
    (by rw [h00, h01, h10, h11]; norm_num)

private lemma fullCoup_bundle :
    TwoByTwoProps fullCoupKernel fullCoupBankerOpt fullCoupPlayerOpt
      (-66016 / 4826809) (-57360 / 4826809) (-9860911 / 781943058) := by
  obtain ⟨h00, h01, h10, h11⟩ := fullCoupMatrix_eq
  simpa only [h11, h10] using twoByTwo_game_package fullCoupMatrix fullCoupKernel
    (funext₂ fullCoupKernel_apply) fullCoupBankerOpt fullCoupPlayerOpt (-9860911 / 781943058)
    (by rw [h00, h11]; norm_num) (by rw [h11, h10]; norm_num) (by rw [h10, h01]; norm_num)
    (by rw [fullCoupBankerOpt_def, weights_duple_zero, h00, h01, h10, h11]; norm_num)
    (by rw [fullCoupPlayerOpt_def, weights_duple_zero, h00, h01, h10, h11]; norm_num)
    (by rw [h00, h01, h10, h11]; norm_num)

/-- Strict pure-strategy duality gap `175/23153 < 479/23153` in the conditional-on-5 game `E`
(`\eqref{2x2,E}`). -/
theorem pure_duality_gap_condFiveKernel :
    GameTheory.maximinValue Set.univ Set.univ condFiveKernel = (175 / 23153 : ℝ) ∧
      GameTheory.minimaxValue Set.univ Set.univ condFiveKernel = (479 / 23153 : ℝ) ∧
      GameTheory.maximinValue Set.univ Set.univ condFiveKernel <
        GameTheory.minimaxValue Set.univ Set.univ condFiveKernel := condFive_bundle.1

/-- The conditional-on-5 game `condFiveKernel` admits no pure-strategy saddle point. -/
theorem not_exists_pure_saddle_condFiveKernel :
    ¬ ∃ v u : Fin 2, IsSaddlePointOn Set.univ Set.univ condFiveKernel v u := condFive_bundle.2.1

/-- The conditional-on-5 game `condFiveKernel` admits no pure-strategy Nash equilibrium. -/
theorem not_exists_pure_nash_condFiveKernel :
    ¬ ∃ x : ∀ j, GameTheory.twoPlayerSpace (Fin 2) (Fin 2) j,
      GameTheory.IsNashEquilibrium (GameTheory.zeroSumPayoff condFiveKernel) x :=
  condFive_bundle.2.2.1

/-- Exact characterization of all mixed-strategy saddle points of `condFiveKernel`. -/
theorem isSaddlePointOn_condFiveKernel_iff (q p : Convexity.StdSimplex ℝ (Fin 2)) :
    IsSaddlePointOn Set.univ Set.univ (GameTheory.matrixBilinearPayoff condFiveKernel) q p ↔
      q = condFiveBankerOpt ∧ p = condFivePlayerOpt := condFive_bundle.2.2.2.1 q p

/-- Existence and uniqueness of the mixed saddle point for `condFiveKernel`. -/
theorem existsUnique_isSaddlePointOn_condFiveKernel :
    ∃! qp : Convexity.StdSimplex ℝ (Fin 2) × Convexity.StdSimplex ℝ (Fin 2),
      IsSaddlePointOn Set.univ Set.univ (GameTheory.matrixBilinearPayoff condFiveKernel)
        qp.1 qp.2 := condFive_bundle.2.2.2.2.1

/-- Exact characterization of all mixed-strategy Nash equilibria of `condFiveKernel`. -/
theorem isMixedNashEquilibrium_condFiveKernel_iff
    (σ : ∀ j, Convexity.StdSimplex ℝ (GameTheory.twoPlayerSpace (Fin 2) (Fin 2) j)) :
    GameTheory.IsMixedNashEquilibrium (GameTheory.zeroSumPayoff condFiveKernel) σ ↔
      σ = Fin.cases condFiveBankerOpt (fun _ ↦ condFivePlayerOpt) :=
  condFive_bundle.2.2.2.2.2.1 σ

/-- Existence and uniqueness of the mixed-strategy Nash equilibrium for `condFiveKernel`. -/
theorem existsUnique_isMixedNashEquilibrium_condFiveKernel :
    ∃! σ : ∀ j, Convexity.StdSimplex ℝ (GameTheory.twoPlayerSpace (Fin 2) (Fin 2) j),
      GameTheory.IsMixedNashEquilibrium (GameTheory.zeroSumPayoff condFiveKernel) σ :=
  condFive_bundle.2.2.2.2.2.2.1

/-- Exact mixed minimax value `341 / 22194 > 0` of the conditional-on-5 game `E`
(`\eqref{2x2,E}`). -/
theorem value_condFiveKernel :
    GameTheory.maximinValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff condFiveKernel) =
        (341 / 22194 : ℝ) ∧
      GameTheory.matrixBilinearPayoff condFiveKernel condFiveBankerOpt condFivePlayerOpt =
        (341 / 22194 : ℝ) ∧
      GameTheory.minimaxValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff condFiveKernel) =
        (341 / 22194 : ℝ) ∧ (0 : ℝ) < 341 / 22194 :=
  ⟨condFive_bundle.2.2.2.2.2.2.2.1, condFive_bundle.2.2.2.2.2.2.2.2.1,
    condFive_bundle.2.2.2.2.2.2.2.2.2, by norm_num⟩

/-- Strict pure-strategy duality gap `-66016/4826809 < -57360/4826809` in the full-coup game
$\overline{E}$ (`main.tex:288-293`). -/
theorem pure_duality_gap_fullCoupKernel :
    GameTheory.maximinValue Set.univ Set.univ fullCoupKernel = (-66016 / 4826809 : ℝ) ∧
      GameTheory.minimaxValue Set.univ Set.univ fullCoupKernel = (-57360 / 4826809 : ℝ) ∧
      GameTheory.maximinValue Set.univ Set.univ fullCoupKernel <
        GameTheory.minimaxValue Set.univ Set.univ fullCoupKernel := fullCoup_bundle.1

/-- The full-coup game `fullCoupKernel` admits no pure-strategy saddle point. -/
theorem not_exists_pure_saddle_fullCoupKernel :
    ¬ ∃ v u : Fin 2, IsSaddlePointOn Set.univ Set.univ fullCoupKernel v u := fullCoup_bundle.2.1

/-- The full-coup game `fullCoupKernel` admits no pure-strategy Nash equilibrium. -/
theorem not_exists_pure_nash_fullCoupKernel :
    ¬ ∃ x : ∀ j, GameTheory.twoPlayerSpace (Fin 2) (Fin 2) j,
      GameTheory.IsNashEquilibrium (GameTheory.zeroSumPayoff fullCoupKernel) x :=
  fullCoup_bundle.2.2.1

/-- Exact characterization of all mixed-strategy saddle points of `fullCoupKernel`
($\overline{E}$). -/
theorem isSaddlePointOn_fullCoupKernel_iff (q p : Convexity.StdSimplex ℝ (Fin 2)) :
    IsSaddlePointOn Set.univ Set.univ (GameTheory.matrixBilinearPayoff fullCoupKernel) q p ↔
      q = fullCoupBankerOpt ∧ p = fullCoupPlayerOpt := fullCoup_bundle.2.2.2.1 q p

/-- Existence and uniqueness of the mixed saddle point for `fullCoupKernel`. -/
theorem existsUnique_isSaddlePointOn_fullCoupKernel :
    ∃! qp : Convexity.StdSimplex ℝ (Fin 2) × Convexity.StdSimplex ℝ (Fin 2),
      IsSaddlePointOn Set.univ Set.univ (GameTheory.matrixBilinearPayoff fullCoupKernel)
        qp.1 qp.2 := fullCoup_bundle.2.2.2.2.1

/-- Exact characterization of all mixed-strategy Nash equilibria of `fullCoupKernel`. -/
theorem isMixedNashEquilibrium_fullCoupKernel_iff
    (σ : ∀ j, Convexity.StdSimplex ℝ (GameTheory.twoPlayerSpace (Fin 2) (Fin 2) j)) :
    GameTheory.IsMixedNashEquilibrium (GameTheory.zeroSumPayoff fullCoupKernel) σ ↔
      σ = Fin.cases fullCoupBankerOpt (fun _ ↦ fullCoupPlayerOpt) :=
  fullCoup_bundle.2.2.2.2.2.1 σ

/-- Existence and uniqueness of the mixed-strategy Nash equilibrium for `fullCoupKernel`. -/
theorem existsUnique_isMixedNashEquilibrium_fullCoupKernel :
    ∃! σ : ∀ j, Convexity.StdSimplex ℝ (GameTheory.twoPlayerSpace (Fin 2) (Fin 2) j),
      GameTheory.IsMixedNashEquilibrium (GameTheory.zeroSumPayoff fullCoupKernel) σ :=
  fullCoup_bundle.2.2.2.2.2.2.1

/-- Exact mixed minimax value `-9860911 / 781943058 < 0` of the full-coup game $\overline{E}$
(`main.tex:288-293`), contrasting with the positive conditional-on-5 game value. -/
theorem value_fullCoupKernel :
    GameTheory.maximinValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff fullCoupKernel) =
        (-9860911 / 781943058 : ℝ) ∧
      GameTheory.matrixBilinearPayoff fullCoupKernel fullCoupBankerOpt fullCoupPlayerOpt =
        (-9860911 / 781943058 : ℝ) ∧
      GameTheory.minimaxValue Set.univ Set.univ (GameTheory.matrixBilinearPayoff fullCoupKernel) =
        (-9860911 / 781943058 : ℝ) ∧ (-9860911 / 781943058 : ℝ) < 0 :=
  ⟨fullCoup_bundle.2.2.2.2.2.2.2.1, fullCoup_bundle.2.2.2.2.2.2.2.2.1,
    fullCoup_bundle.2.2.2.2.2.2.2.2.2, by norm_num⟩

end Papers.arxiv_2107_00198
