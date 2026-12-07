module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Sarajlija, "Algebraic properties of
   the group inverse", arXiv:2108.12312, https://arxiv.org/abs/2108.12312. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12312.GroupInvertibility
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Group-Inverse Idempotent Formulas and Sum–Difference Identities

This module formalizes Section 4 of Nikola Sarajlija, *Algebraic properties of the group inverse*
(`arXiv:2108.12312v2`, Definition 3.1 through Theorem 3.4) in arbitrary unital rings $\mathcal{R}$,
under standard Lean axioms. Given idempotents $p, q \in \mathcal{R}$ with $p - q$ group
invertible, we introduce the auxiliary elements $f = p (p - q)^\#$, $g = (p - q)^\# p$, and
$h = (p - q)^\# (p - q)$, establish their Peirce-block decompositions, idempotency, principal
right-ideal and right-annihilator relations, complement-projector characterizations in the
invertible case, absorption identities, explicit formulas for $(p - q)^\#$, $(p + q)^\#$,
$(p - p q p)^\#$, $(p - p q)^\#$, and $(p - q p)^\#$, the $\{2, 5\}$-inverse remark and
$\mathbb{R}^4$ separating example, and a $\mathbb{Z}/2\mathbb{Z}$ counterexample and torsion-free
repair for the characteristic-$2$ gap.

## Main declarations

* `Papers.arxiv_2108_12312.projF`, `Papers.arxiv_2108_12312.projF_def`,
  `Papers.arxiv_2108_12312.projG`, `Papers.arxiv_2108_12312.projG_def`,
  `Papers.arxiv_2108_12312.projH`, `Papers.arxiv_2108_12312.projH_def`,
  `Papers.arxiv_2108_12312.projH_eq_mul_drazinInverse`,
  `Papers.arxiv_2108_12312.drazinSpectralIdempotent_sub_eq_one_sub_projH`,
  `Papers.arxiv_2108_12312.projF_peirce_eq`,
  `Papers.arxiv_2108_12312.projG_peirce_eq`,
  `Papers.arxiv_2108_12312.projH_peirce_eq`,
  `Papers.arxiv_2108_12312.peirceBlock21_mul_eq_self_collapse`: auxiliary elements $f, g, h$,
  Peirce decompositions, and collapse of the $q_3 p = p$ misprint.
* `Papers.arxiv_2108_12312.theorem3_1_idempotent`,
  `Papers.arxiv_2108_12312.theorem3_1_i`,
  `Papers.arxiv_2108_12312.theorem3_1_ii`,
  `Papers.arxiv_2108_12312.theorem3_1_ii_literal_not_disjoint`: idempotency, principal right
  ideals, repaired right-annihilator direct-sum decomposition, and refutation of the uncornered
  sum.
* `Papers.arxiv_2108_12312.IsComplementProjector`,
  `Papers.arxiv_2108_12312.isComplementProjector_iff`,
  `Papers.arxiv_2108_12312.IsComplementProjector.unique`,
  `Papers.arxiv_2108_12312.IsComplementProjector.isCompl`,
  `Papers.arxiv_2108_12312.corollary3_1_i`, `Papers.arxiv_2108_12312.corollary3_1_ii`,
  `Papers.arxiv_2108_12312.corollary3_1_iii`, `Papers.arxiv_2108_12312.corollary3_1_iv`,
  `Papers.arxiv_2108_12312.corollary3_1`: complement projectors $p_{\mathcal{S}, \mathcal{T}}$
  and invertible $p - q$ specializations.
* `Papers.arxiv_2108_12312.corollary3_2`,
  `Papers.arxiv_2108_12312.theoremL557_i`,
  `Papers.arxiv_2108_12312.theoremL557_ii`: representation $f g = (p - q_1)^\#$ and
  $f, g, h, p, q$ absorption identities.
* `Papers.arxiv_2108_12312.theorem3_3_i`, `Papers.arxiv_2108_12312.theorem3_3_ii_x_eq`,
  `Papers.arxiv_2108_12312.theorem3_3_ii_repaired`,
  `Papers.arxiv_2108_12312.counterexample_theorem3_3_ii`,
  `Papers.arxiv_2108_12312.remark_L718_i`,
  `Papers.arxiv_2108_12312.exampleL724P`, `Papers.arxiv_2108_12312.exampleL724P_def`,
  `Papers.arxiv_2108_12312.exampleL724Q`, `Papers.arxiv_2108_12312.exampleL724Q_def`,
  `Papers.arxiv_2108_12312.example_L724`: group-inverse formulas for $p - q$ and $p + q$,
  characteristic-$2$ counterexample and repair, $\{2, 5\}$-inverse remark, and $\mathbb{R}^4$
  example.
* `Papers.arxiv_2108_12312.corollary3_4_aux_unit`,
  `Papers.arxiv_2108_12312.corollary3_4`: invertible Koliha–Rakočević–Straškraba identities for
  $(p + q)^{-1}$ and $(p - q)^{-1}$.
* `Papers.arxiv_2108_12312.theorem3_4_i`, `Papers.arxiv_2108_12312.theorem3_4_ii`,
  `Papers.arxiv_2108_12312.theorem3_4_iii`, `Papers.arxiv_2108_12312.theorem3_4`:
  group-inverse formulas for $p - p q p$, $p - p q$, and $p - q p$.

## Source correspondence

* Section 4, Definition 3.1: `projF`, `projG`,
  `projH`, `projH_eq_mul_drazinInverse`, `drazinSpectralIdempotent_sub_eq_one_sub_projH`,
  `projF_peirce_eq`, `projG_peirce_eq`, `projH_peirce_eq`, `peirceBlock21_mul_eq_self_collapse`.
* Section 4, Theorem 3.1 (`\label{teorema3.1}`, `\label{fifteen}`–`\label{sixteen}`):
  `theorem3_1_idempotent`, `theorem3_1_i`, `theorem3_1_ii`,
  `theorem3_1_ii_literal_not_disjoint`.
* Section 4, Corollary 3.1: `IsComplementProjector`, `corollary3_1_i`,
  `corollary3_1_ii`, `corollary3_1_iii`, `corollary3_1_iv`, `corollary3_1`.
* Section 4, Corollary 3.2: `corollary3_2`.
* Section 4, unnumbered theorem after Corollary 3.2: `theoremL557_i`, `theoremL557_ii`.
* Section 4, Theorem 3.3: `theorem3_3_i`, `theorem3_3_ii_x_eq`,
  `theorem3_3_ii_repaired`, `counterexample_theorem3_3_ii`.
* Section 4, Remark and Example: `remark_L718_i`, `exampleL724P`,
  `exampleL724Q`, `example_L724`.
* Section 4, Corollary 3.4: `corollary3_4_aux_unit`, `corollary3_4`.
* Section 4, Theorem 3.4: `theorem3_4_i`, `theorem3_4_ii`,
  `theorem3_4_iii`, `theorem3_4`.

## Formalization Notes

* In `arXiv:2108.12312v2` Section 4 (statements of Theorem 3.1, Corollary 3.1, Corollary 3.2, the
  unnumbered theorem after Corollary 3.2, Theorem 3.3, and Theorem 3.4), the hypothesis $q_3 p = p$
  is a typographical misprint for $q_3 p = q_3$ (used in Section 3, the proof of Theorem 3.3, and
  Corollary 3.4). For actual Peirce blocks $q_3 = (1 - p) q p$, $q_3 p = p$ forces $p = 0$
  (`peirceBlock21_mul_eq_self_collapse`), whereas $q_3 p = q_3$ holds unconditionally
  (`peirceBlock21_mul`).
* In `arXiv:2108.12312v2` Section 4, Theorem 3.1(ii) states
  $g^\circ = (p h)^\circ = p^\circ \oplus (p - q_1)^\circ$ in $\mathcal{R}$. Because $p - q_1 \in
  p \mathcal{R} p$, every $x \in p^\circ = (1 - p) \mathcal{R}$ satisfies $(p - q_1) x = 0$, so
  $p^\circ \le (p - q_1)^\circ$ and $p^\circ \sqcap (p - q_1)^\circ = p^\circ \neq \bot$ whenever
  $p \neq 1$ (`theorem3_1_ii_literal_not_disjoint`). The repaired direct-sum decomposition replaces
  $(p - q_1)^\circ$ on the right by the corner annihilator $p \mathcal{R} \sqcap (p - q_1)^\circ$
  (`theorem3_1_ii`).
* In `arXiv:2108.12312v2` Section 4, Theorem 3.3(ii) asserts the equivalence
  $(p + q)^\# = (p - q)^\# (p + q) (p - q)^\# = (2 g - h)(f + g - h) \iff p h = p$, using
  $2 x = 0 \implies x = 0$ in the forward direction. This equivalence fails in characteristic $2$,
  as shown by `counterexample_theorem3_3_ii` on $\mathbb{Z}/2\mathbb{Z}$ with $p = q = 1$;
  `theorem3_3_ii_repaired` restores the equivalence under `∀ y : R, 2 * y = 0 → y = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2108_12312

section Helpers

variable {R : Type*} [Ring R]

private lemma mul_peirceBlock11_sub_self_mul {p : R} (hp : IsIdempotentElem p) (q : R) :
    p * (p - peirceBlock11 p q) * p = p - peirceBlock11 p q := by
  rw [mul_sub, sub_mul, mul_assoc p p p, hp.eq, hp.eq, mul_peirceBlock11_mul hp]

private lemma peirce_mul_right_eq {p : R} (hp : IsIdempotentElem p) (q : R) :
    q * p = peirceBlock11 p q + peirceBlock21 p q := by
  conv_lhs => rw [← peirceBlock_sum p q]
  rw [add_mul, add_mul, add_mul, peirceBlock11_mul hp, peirceBlock12_mul hp,
    peirceBlock21_mul hp, peirceBlock22_mul hp, add_zero, add_zero]

private lemma sub_peirceBlock11_mul_eq {p : R} (hp : IsIdempotentElem p) (q : R) :
    (p - peirceBlock11 p q) * p = p - peirceBlock11 p q := by
  rw [sub_mul, hp.eq, peirceBlock11_mul hp]

private lemma peirce_mul_drazinInverse_sub11 {p : R} (hp : IsIdempotentElem p) (q : R) :
    p * drazinInverse (p - peirceBlock11 p q) = drazinInverse (p - peirceBlock11 p q) :=
  peirce_mul_drazinInverse hp (mul_peirceBlock11_sub_self_mul hp q)

private lemma one_sub_mul_drazinInverse_peirce22 {p : R} (hp : IsIdempotentElem p) (q : R) :
    (1 - p) * drazinInverse (peirceBlock22 p q) = drazinInverse (peirceBlock22 p q) :=
  peirce_mul_drazinInverse hp.one_sub (one_sub_mul_peirceBlock22_mul_one_sub hp q)

private lemma drazinInverse_peirce22_mul_one_sub {p : R} (hp : IsIdempotentElem p) (q : R) :
    drazinInverse (peirceBlock22 p q) * (1 - p) = drazinInverse (peirceBlock22 p q) :=
  drazinInverse_mul_peirce hp.one_sub (one_sub_mul_peirceBlock22_mul_one_sub hp q)

private lemma mul_eq_zero_of_mul_peirce_compl {p x y : R} (hp : IsIdempotentElem p)
    (hx : x * p = x) (hy : (1 - p) * y = y) : x * y = 0 := by
  calc x * y = (x * p) * ((1 - p) * y) := by rw [hx, hy]
    _ = x * (p * (1 - p)) * y := by simp only [mul_assoc]
    _ = 0 := by rw [hp.mul_one_sub_self, mul_zero, zero_mul]

private lemma mul_eq_zero_of_mul_compl_peirce {p x y : R} (hp : IsIdempotentElem p)
    (hx : x * (1 - p) = x) (hy : p * y = y) : x * y = 0 :=
  mul_eq_zero_of_mul_peirce_compl hp.one_sub hx (by simpa only [sub_sub_cancel] using hy)

private lemma add_mul_sub_eq_sub_mul_compl_add {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) : (p + q) * (p - q) = (p - q) * ((1 - p) + (1 - q)) := by
  calc (p + q) * (p - q)
      = p * p - p * q + q * p - q * q := by rw [add_mul, mul_sub, mul_sub]; abel
    _ = p - p * q + q * p - q := by rw [hp.eq, hq.eq]
    _ = p * (1 - p) + p * (1 - q) - q * (1 - p) - q * (1 - q) := by
          rw [hp.mul_one_sub_self, hq.mul_one_sub_self, mul_sub p 1 q, mul_sub q 1 p,
            mul_one, mul_one]
          abel
    _ = (p - q) * ((1 - p) + (1 - q)) := by rw [sub_mul, mul_add, mul_add]; abel

private lemma sub_mul_add_eq_compl_add_mul_sub {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) : (p - q) * (p + q) = ((1 - p) + (1 - q)) * (p - q) := by
  calc (p - q) * (p + q)
      = p * p + p * q - q * p - q * q := by rw [sub_mul, mul_add, mul_add]; abel
    _ = p + p * q - q * p - q := by rw [hp.eq, hq.eq]
    _ = (1 - p) * p - (1 - p) * q + (1 - q) * p - (1 - q) * q := by
          rw [hp.one_sub_mul_self, hq.one_sub_mul_self, sub_mul 1 p q, sub_mul 1 q p,
            one_mul, one_mul]
          abel
    _ = ((1 - p) + (1 - q)) * (p - q) := by rw [add_mul, mul_sub, mul_sub]; abel

private lemma compl_add_mul_add_eq_sub_sq {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) : ((1 - p) + (1 - q)) * (p + q) = (p - q) ^ 2 := by
  rw [add_mul, mul_add, mul_add, hp.one_sub_mul_self, hq.one_sub_mul_self, sub_mul 1 p q,
    sub_mul 1 q p, one_mul, one_mul, sq, sub_mul, mul_sub, mul_sub, hp.eq, hq.eq]
  abel

private lemma add_mul_compl_add_eq_sub_sq {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) : (p + q) * ((1 - p) + (1 - q)) = (p - q) ^ 2 := by
  rw [add_mul, mul_add, mul_add, hp.mul_one_sub_self, hq.mul_one_sub_self, mul_sub p 1 q,
    mul_sub q 1 p, mul_one, mul_one, sq, sub_mul, mul_sub, mul_sub, hp.eq, hq.eq]
  abel

private lemma commute_sub_sq_left {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) : Commute p ((p - q) ^ 2) := by
  have hsq : (p - q) ^ 2 = p + q - p * q - q * p := by
    rw [sq, sub_mul, mul_sub, mul_sub, hp.eq, hq.eq]; abel
  rw [Commute, SemiconjBy, hsq, mul_sub, mul_sub, mul_add, sub_mul, sub_mul, add_mul,
    ← mul_assoc p p q, hp.eq, mul_assoc p q p, mul_assoc q p p, hp.eq]
  abel

private lemma commute_sub_sq_right {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) : Commute q ((p - q) ^ 2) := by
  have hsq : (p - q) ^ 2 = (q - p) ^ 2 := by
    rw [sq, sq, sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub]; abel
  rw [hsq]
  exact commute_sub_sq_left hq hp

end Helpers

section Definition3_1

variable {R : Type*} [Ring R]

/-- The auxiliary element $f = p (p - q)^\#$ associated with idempotents $p, q \in R$. -/
noncomputable def projF (p q : R) : R := p * drazinInverse (p - q)

/-- Definitional unfolding of `projF`. -/
theorem projF_def (p q : R) : projF p q = p * drazinInverse (p - q) := rfl

/-- The auxiliary element $g = (p - q)^\# p$ associated with idempotents $p, q \in R$. -/
noncomputable def projG (p q : R) : R := drazinInverse (p - q) * p

/-- Definitional unfolding of `projG`. -/
theorem projG_def (p q : R) : projG p q = drazinInverse (p - q) * p := rfl

/-- The auxiliary element $h = (p - q)^\# (p - q)$ associated with idempotents $p, q \in R$. -/
noncomputable def projH (p q : R) : R := drazinInverse (p - q) * (p - q)

/-- Definitional unfolding of `projH`. -/
theorem projH_def (p q : R) : projH p q = drazinInverse (p - q) * (p - q) := rfl

/-- When $p - q$ is group invertible, $h = (p - q)(p - q)^\#$. -/
theorem projH_eq_mul_drazinInverse {p q : R} (hpq : IsGroupInvertible (p - q)) :
    projH p q = (p - q) * drazinInverse (p - q) := by
  rw [projH_def, (IsGroupInvertible.isDrazinInverseOf_one hpq).commute.symm.eq]

/-- Relation $(p - q)^\pi = 1 - h$ between the Drazin spectral idempotent and `projH`. -/
theorem drazinSpectralIdempotent_sub_eq_one_sub_projH (p q : R) :
    drazinSpectralIdempotent (p - q) = 1 - projH p q := by
  rw [drazinSpectralIdempotent_def, projH_def, (commute_drazinInverse (p - q)).eq]

/-- Peirce block representation
$f = (p - q_1)^\# (p - q_1) - (p - q_1)^\# q_2$ when $p - q$ is group invertible. -/
theorem projF_peirce_eq {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) :
    projF p q =
      drazinInverse (p - peirceBlock11 p q) * (p - peirceBlock11 p q) -
        drazinInverse (p - peirceBlock11 p q) * peirceBlock12 p q := by
  have hpu : p * drazinInverse (p - peirceBlock11 p q) =
      drazinInverse (p - peirceBlock11 p q) := peirce_mul_drazinInverse_sub11 hp q
  have hpv : p * drazinInverse (peirceBlock22 p q) = 0 := by
    rw [← one_sub_mul_drazinInverse_peirce22 hp q, ← mul_assoc, hp.mul_one_sub_self, zero_mul]
  rw [projF_def, theorem2_1_i_drazinInverse hp hq hpq,
    mul_sub p _ (drazinInverse (peirceBlock22 p q) * peirceBlock22 p q),
    mul_sub p _ (drazinInverse (peirceBlock22 p q) * peirceBlock21 p q),
    mul_sub p (drazinInverse (p - peirceBlock11 p q) * (p - peirceBlock11 p q))
      (drazinInverse (p - peirceBlock11 p q) * peirceBlock12 p q),
    ← mul_assoc p (drazinInverse (p - peirceBlock11 p q)) (p - peirceBlock11 p q), hpu,
    ← mul_assoc p (drazinInverse (p - peirceBlock11 p q)) (peirceBlock12 p q), hpu,
    ← mul_assoc p (drazinInverse (peirceBlock22 p q)) (peirceBlock21 p q), hpv, zero_mul, sub_zero,
    ← mul_assoc p (drazinInverse (peirceBlock22 p q)) (peirceBlock22 p q), hpv, zero_mul, sub_zero]

/-- Peirce block representation
$g = (p - q_1)^\# (p - q_1) - q_3 (p - q_1)^\#$ when $p - q$ is group invertible. -/
theorem projG_peirce_eq {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) :
    projG p q =
      drazinInverse (p - peirceBlock11 p q) * (p - peirceBlock11 p q) -
        peirceBlock21 p q * drazinInverse (p - peirceBlock11 p q) := by
  rcases (theorem2_1_i hp hq).mp hpq with ⟨_, _, _, _, _, h3_comm, _, _⟩
  rw [projG_def, theorem2_1_i_drazinInverse hp hq hpq,
    sub_mul _ (drazinInverse (peirceBlock22 p q) * peirceBlock22 p q) p,
    sub_mul _ (drazinInverse (peirceBlock22 p q) * peirceBlock21 p q) p,
    sub_mul (drazinInverse (p - peirceBlock11 p q) * (p - peirceBlock11 p q))
      (drazinInverse (p - peirceBlock11 p q) * peirceBlock12 p q) p,
    mul_assoc (drazinInverse (p - peirceBlock11 p q)) (p - peirceBlock11 p q) p,
    sub_peirceBlock11_mul_eq hp q,
    mul_assoc (drazinInverse (p - peirceBlock11 p q)) (peirceBlock12 p q) p,
    peirceBlock12_mul hp q, mul_zero, sub_zero,
    mul_assoc (drazinInverse (peirceBlock22 p q)) (peirceBlock21 p q) p,
    peirceBlock21_mul hp q, ← h3_comm,
    mul_assoc (drazinInverse (peirceBlock22 p q)) (peirceBlock22 p q) p,
    peirceBlock22_mul hp q, mul_zero, sub_zero]

/-- Peirce block representation $h = (p - q_1)^\# (p - q_1) + q_4^\# q_4$ when $p - q$ is group
invertible. -/
theorem projH_peirce_eq {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) :
    projH p q =
      drazinInverse (p - peirceBlock11 p q) * (p - peirceBlock11 p q) +
        drazinInverse (peirceBlock22 p q) * peirceBlock22 p q := by
  have hspec : 1 - projH p q =
      drazinSpectralIdempotent (p - peirceBlock11 p q) +
        drazinSpectralIdempotent (peirceBlock22 p q) - 1 := by
    rw [← drazinSpectralIdempotent_sub_eq_one_sub_projH p q]
    exact corollary2_1_i_eq_sub_one hp hq hpq
  rw [drazinSpectralIdempotent_def, drazinSpectralIdempotent_def,
    (commute_drazinInverse (p - peirceBlock11 p q)).eq,
    (commute_drazinInverse (peirceBlock22 p q)).eq] at hspec
  calc projH p q = 1 - (1 - projH p q) := by abel
    _ = 1 - ((1 - drazinInverse (p - peirceBlock11 p q) * (p - peirceBlock11 p q)) +
          (1 - drazinInverse (peirceBlock22 p q) * peirceBlock22 p q) - 1) := by rw [hspec]
    _ = drazinInverse (p - peirceBlock11 p q) * (p - peirceBlock11 p q) +
          drazinInverse (peirceBlock22 p q) * peirceBlock22 p q := by abel

/-- For the $(2, 1)$ Peirce block $q_3 = (1 - p) q p$ of $q$ with respect to an idempotent $p$,
requiring $q_3 p = p$ collapses $p = 0$ (in contrast to $q_3 p = q_3$, which holds identically).
-/
theorem peirceBlock21_mul_eq_self_collapse {p : R} (hp : IsIdempotentElem p) (q : R)
    (h : peirceBlock21 p q * p = p) : p = 0 := by
  have hq3 : peirceBlock21 p q = p := (peirceBlock21_mul hp q).symm.trans h
  calc p = p * p := hp.eq.symm
    _ = p * peirceBlock21 p q := by rw [hq3]
    _ = 0 := mul_peirceBlock21 hp q

end Definition3_1

section Theorem3_1

variable {R : Type*} [Ring R]

private lemma projF_mul_peirce {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) :
    projF p q * p = drazinInverse (p - peirceBlock11 p q) * (p - peirceBlock11 p q) := by
  rw [projF_peirce_eq hp hq hpq, sub_mul, mul_assoc, sub_peirceBlock11_mul_eq hp q,
    mul_assoc, peirceBlock12_mul hp q, mul_zero, sub_zero]

private lemma peirce_mul_projG {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) :
    p * projG p q = drazinInverse (p - peirceBlock11 p q) * (p - peirceBlock11 p q) := by
  rw [projG_peirce_eq hp hq hpq, mul_sub, ← mul_assoc, peirce_mul_drazinInverse_sub11 hp q,
    ← mul_assoc, mul_peirceBlock21 hp q, zero_mul, sub_zero]

private lemma peirce_mul_projH {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) :
    p * projH p q = drazinInverse (p - peirceBlock11 p q) * (p - peirceBlock11 p q) := by
  have hpv : p * drazinInverse (peirceBlock22 p q) = 0 := by
    rw [← one_sub_mul_drazinInverse_peirce22 hp q, ← mul_assoc, hp.mul_one_sub_self, zero_mul]
  rw [projH_peirce_eq hp hq hpq, mul_add, ← mul_assoc, peirce_mul_drazinInverse_sub11 hp q,
    ← mul_assoc, hpv, zero_mul, add_zero]

private lemma projH_mul_peirce {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) :
    projH p q * p = drazinInverse (p - peirceBlock11 p q) * (p - peirceBlock11 p q) := by
  have hvp : drazinInverse (peirceBlock22 p q) * p = 0 := by
    rw [← drazinInverse_peirce22_mul_one_sub hp q, mul_assoc, hp.one_sub_mul_self, mul_zero]
  rw [projH_peirce_eq hp hq hpq, add_mul, mul_assoc, sub_peirceBlock11_mul_eq hp q,
    mul_assoc, peirceBlock22_mul hp q, mul_zero, add_zero]

/-- If $p, q \in R$ are idempotents and $p - q$ is group invertible, then $f$, $g$, and $h$ are
idempotents. -/
theorem theorem3_1_idempotent {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) :
    IsIdempotentElem (projF p q) ∧ IsIdempotentElem (projG p q) ∧
      IsIdempotentElem (projH p q) := by
  set q₁ := peirceBlock11 p q
  set q₂ := peirceBlock12 p q
  set q₃ := peirceBlock21 p q
  set a := p - q₁
  set u := drazinInverse a
  have hpa : p * a * p = a := mul_peirceBlock11_sub_self_mul hp q
  have hpu : p * u = u := peirce_mul_drazinInverse hp hpa
  have hup : u * p = u := drazinInverse_mul_peirce hp hpa
  have hap : a * p = a := sub_peirceBlock11_mul_eq hp q
  have hq2u : q₂ * u = 0 := mul_eq_zero_of_mul_compl_peirce hp (peirceBlock12_mul_one_sub hp q) hpu
  have huq3 : u * q₃ = 0 := mul_eq_zero_of_mul_peirce_compl hp hup (one_sub_mul_peirceBlock21 hp q)
  have haq3 : a * q₃ = 0 := mul_eq_zero_of_mul_peirce_compl hp hap (one_sub_mul_peirceBlock21 hp q)
  have hau : a * u = u * a := (commute_drazinInverse a).eq
  have huau : u * a * u = u := drazinInverse_mul_self a
  have hua_idem : (u * a) * (u * a) = u * a := by
    rw [← mul_assoc (u * a) u a, huau]
  have hf : IsIdempotentElem (projF p q) := by
    have h12 : (u * a) * (u * q₂) = u * q₂ := by
      rw [← mul_assoc (u * a) u q₂, huau]
    have h21 : (u * q₂) * (u * a) = 0 := by
      rw [mul_assoc u q₂ (u * a), ← mul_assoc q₂ u a, hq2u, zero_mul, mul_zero]
    have h22 : (u * q₂) * (u * q₂) = 0 := by
      rw [mul_assoc u q₂ (u * q₂), ← mul_assoc q₂ u q₂, hq2u, zero_mul, mul_zero]
    rw [IsIdempotentElem, projF_peirce_eq hp hq hpq, sub_mul, mul_sub (u * a), mul_sub (u * q₂),
      hua_idem, h12, h21, h22, sub_zero, sub_zero]
  have hg : IsIdempotentElem (projG p q) := by
    have h12 : (u * a) * (q₃ * u) = 0 := by
      rw [mul_assoc u a (q₃ * u), ← mul_assoc a q₃ u, haq3, zero_mul, mul_zero]
    have h21 : (q₃ * u) * (u * a) = q₃ * u := by
      calc (q₃ * u) * (u * a) = q₃ * (u * (u * a)) := by simp only [mul_assoc]
        _ = q₃ * (u * (a * u)) := by rw [hau]
        _ = q₃ * (u * a * u) := by simp only [mul_assoc]
        _ = q₃ * u := by rw [huau]
    have h22 : (q₃ * u) * (q₃ * u) = 0 := by
      rw [mul_assoc q₃ u (q₃ * u), ← mul_assoc u q₃ u, huq3, zero_mul, mul_zero]
    rw [IsIdempotentElem, projG_peirce_eq hp hq hpq, sub_mul, mul_sub (u * a), mul_sub (q₃ * u),
      hua_idem, h12, h21, h22, sub_zero]
    abel
  have hh : IsIdempotentElem (projH p q) := by
    rw [projH_eq_mul_drazinInverse hpq]
    exact isIdempotentElem_mul_of_mul_self (drazinInverse_mul_self (p - q))
  exact ⟨hf, hg, hh⟩

/-- Principal right-ideal equalities $f R = p h R = (p - q_1) R$ when $p - q$ is group
invertible. -/
theorem theorem3_1_i {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) :
    Submodule.span Rᵐᵒᵖ ({projF p q} : Set R) =
        Submodule.span Rᵐᵒᵖ ({p * projH p q} : Set R) ∧
      Submodule.span Rᵐᵒᵖ ({p * projH p q} : Set R) =
        Submodule.span Rᵐᵒᵖ ({p - peirceBlock11 p q} : Set R) := by
  set q₁ := peirceBlock11 p q
  set q₂ := peirceBlock12 p q
  set a := p - q₁
  set u := drazinInverse a
  rcases (theorem2_1_i hp hq).mp hpq with ⟨ha_grp, _⟩
  have hph : p * projH p q = u * a := peirce_mul_projH hp hq hpq
  have hau : a * u = u * a := (commute_drazinInverse a).eq
  have h1 : Submodule.span Rᵐᵒᵖ ({projF p q} : Set R) =
      Submodule.span Rᵐᵒᵖ ({u * a} : Set R) := by
    refine le_antisymm (span_singleton_right_le_iff.mpr ⟨p - u * q₂, ?_⟩)
      (span_singleton_right_le_iff.mpr ⟨p, (projF_mul_peirce hp hq hpq).symm⟩)
    have hua_p : (u * a) * p = u * a := by rw [mul_assoc, sub_peirceBlock11_mul_eq hp q]
    have hua_uq2 : (u * a) * (u * q₂) = u * q₂ := by
      rw [← mul_assoc (u * a) u q₂, drazinInverse_mul_self]
    have h_eq : (u * a) * (p - u * q₂) = u * a - u * q₂ := by
      rw [mul_sub, hua_p, hua_uq2]
    exact (projF_peirce_eq hp hq hpq).trans h_eq.symm
  have h2 : Submodule.span Rᵐᵒᵖ ({u * a} : Set R) = Submodule.span Rᵐᵒᵖ ({a} : Set R) := by
    rw [← hau]
    exact (ha_grp.isInnerInverse_drazinInverse.span_right_eq_span_mul_right).symm
  rw [hph]
  exact ⟨h1, h2⟩

/-- Repaired right-annihilator decomposition:
$g^\circ = (p h)^\circ = (p - q_1)^\circ = p^\circ \oplus (p R \sqcap (p - q_1)^\circ)$. -/
theorem theorem3_1_ii {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) :
    Ring.elemRightAnnihilator (projG p q) = Ring.elemRightAnnihilator (p * projH p q) ∧
      Ring.elemRightAnnihilator (p * projH p q) =
        Ring.elemRightAnnihilator (p - peirceBlock11 p q) ∧
      Disjoint (Ring.elemRightAnnihilator p)
        (Submodule.span Rᵐᵒᵖ ({p} : Set R) ⊓ Ring.elemRightAnnihilator (p - peirceBlock11 p q)) ∧
      Ring.elemRightAnnihilator p ⊔
          (Submodule.span Rᵐᵒᵖ ({p} : Set R) ⊓
            Ring.elemRightAnnihilator (p - peirceBlock11 p q)) =
        Ring.elemRightAnnihilator (p - peirceBlock11 p q) := by
  set q₁ := peirceBlock11 p q
  set q₃ := peirceBlock21 p q
  set a := p - q₁
  set u := drazinInverse a
  rcases (theorem2_1_i hp hq).mp hpq with ⟨ha_grp, _⟩
  have hph : p * projH p q = u * a := peirce_mul_projH hp hq hpq
  have hau : a * u = u * a := (commute_drazinInverse a).eq
  have hg_fact : projG p q = (p - q₃ * u) * (u * a) := by
    have hpua : p * (u * a) = u * a := by
      rw [← mul_assoc, peirce_mul_drazinInverse hp (mul_peirceBlock11_sub_self_mul hp q)]
    have hq3u : (q₃ * u) * (u * a) = q₃ * u := by
      calc (q₃ * u) * (u * a) = q₃ * (u * (u * a)) := by simp only [mul_assoc]
        _ = q₃ * (u * (a * u)) := by rw [hau]
        _ = q₃ * (u * a * u) := by simp only [mul_assoc]
        _ = q₃ * u := by rw [drazinInverse_mul_self]
    rw [projG_peirce_eq hp hq hpq, sub_mul, hpua, hq3u]
  have h1 : Ring.elemRightAnnihilator (projG p q) = Ring.elemRightAnnihilator (u * a) := by
    refine le_antisymm ?_ (hg_fact ▸ Ring.rightAnnihilator_le_mul_left (p - q₃ * u) (u * a))
    intro x hx
    rw [Ring.mem_rightAnnihilator_iff] at hx ⊢
    calc (u * a) * x = (p * projG p q) * x := by rw [peirce_mul_projG hp hq hpq]
      _ = p * (projG p q * x) := mul_assoc p (projG p q) x
      _ = 0 := by rw [hx, mul_zero]
  have h2 : Ring.elemRightAnnihilator (u * a) = Ring.elemRightAnnihilator a :=
    Ring.rightAnnihilator_mul_of_isInnerInverse ha_grp.isInnerInverse_drazinInverse
  have hdisj : Disjoint (Ring.elemRightAnnihilator p)
      (Submodule.span Rᵐᵒᵖ ({p} : Set R) ⊓ Ring.elemRightAnnihilator a) :=
    (hp.isCompl_span_right_rightAnnihilator.disjoint.symm).mono_right inf_le_left
  have hsup : Ring.elemRightAnnihilator p ⊔
      (Submodule.span Rᵐᵒᵖ ({p} : Set R) ⊓ Ring.elemRightAnnihilator a) =
      Ring.elemRightAnnihilator a := by
    refine le_antisymm (sup_le ?_ inf_le_right) fun x hx ↦ ?_
    · have hap : a * p = a := sub_peirceBlock11_mul_eq hp q
      exact hap ▸ Ring.rightAnnihilator_le_mul_left a p
    · have hx1p : (1 - p) * x ∈ Ring.elemRightAnnihilator p := by
        rw [Ring.mem_rightAnnihilator_iff, ← mul_assoc, hp.mul_one_sub_self, zero_mul]
      have hx_span : p * x ∈ Submodule.span Rᵐᵒᵖ ({p} : Set R) :=
        mul_right_mem_span_singleton_right p x
      have hx_ann : p * x ∈ Ring.elemRightAnnihilator a := by
        rw [Ring.mem_rightAnnihilator_iff] at hx ⊢
        rw [← mul_assoc a p x, sub_peirceBlock11_mul_eq hp q, hx]
      have hdecomp : (1 - p) * x + p * x = x := by rw [sub_mul, one_mul, sub_add_cancel]
      exact hdecomp ▸ Submodule.add_mem_sup hx1p ⟨hx_span, hx_ann⟩
  rw [hph]
  exact ⟨h1, h2, hdisj, hsup⟩

/-- Counterexample showing why the literal direct sum $p^\circ \oplus (p - q_1)^\circ$ in the
source cannot be disjoint unless $p = 1$: $1 - p$ is a nonzero element of
$p^\circ \sqcap (p - q_1)^\circ$. -/
theorem theorem3_1_ii_literal_not_disjoint {p : R} (hp : IsIdempotentElem p) (q : R)
    (hp1 : p ≠ 1) :
    Ring.elemRightAnnihilator p ⊓ Ring.elemRightAnnihilator (p - peirceBlock11 p q) ≠ ⊥ := by
  intro hbot
  have hmem : 1 - p ∈
      Ring.elemRightAnnihilator p ⊓ Ring.elemRightAnnihilator (p - peirceBlock11 p q) :=
    Submodule.mem_inf.mpr
      ⟨Ring.mem_rightAnnihilator_iff.mpr hp.mul_one_sub_self,
        Ring.mem_rightAnnihilator_iff.mpr
          (by rw [sub_mul, hp.mul_one_sub_self, peirceBlock11_mul_one_sub hp q, sub_zero])⟩
  rw [hbot, Submodule.mem_bot, sub_eq_zero] at hmem
  exact hp1 hmem.symm

end Theorem3_1

section Corollary3_1

variable {R : Type*} [Ring R]

/-- The unique idempotent $e \in R$ with principal right ideal $e R = \mathcal{S}$ and right
annihilator $e^\circ = \mathcal{T}$ (written $p_{\mathcal{S}, \mathcal{T}}$ in the source). -/
def IsComplementProjector (e : R) (S T : Submodule Rᵐᵒᵖ R) : Prop :=
  IsIdempotentElem e ∧ Submodule.span Rᵐᵒᵖ ({e} : Set R) = S ∧ Ring.elemRightAnnihilator e = T

/-- Definitional unfolding of `IsComplementProjector`. -/
@[grind =] theorem isComplementProjector_iff (e : R) (S T : Submodule Rᵐᵒᵖ R) :
    IsComplementProjector e S T ↔
      IsIdempotentElem e ∧ Submodule.span Rᵐᵒᵖ ({e} : Set R) = S ∧
        Ring.elemRightAnnihilator e = T :=
  Iff.rfl

/-- Uniqueness of the complement projector $p_{\mathcal{S}, \mathcal{T}}$. -/
theorem IsComplementProjector.unique {e₁ e₂ : R} {S T : Submodule Rᵐᵒᵖ R}
    (h₁ : IsComplementProjector e₁ S T) (h₂ : IsComplementProjector e₂ S T) : e₁ = e₂ := by
  have he1 : e₁ ∈ Submodule.span Rᵐᵒᵖ ({e₂} : Set R) := by
    rw [h₂.2.1, ← h₁.2.1]
    exact Submodule.subset_span (Set.mem_singleton e₁)
  obtain ⟨r, hr⟩ := mem_span_singleton_right_iff.mp he1
  have he21 : e₂ * e₁ = e₁ := by
    calc e₂ * e₁ = e₂ * (e₂ * r) := by rw [hr]
      _ = (e₂ * e₂) * r := (mul_assoc e₂ e₂ r).symm
      _ = e₁ := by rw [h₂.1.eq, hr]
  have h1e1 : 1 - e₁ ∈ Ring.elemRightAnnihilator e₂ := by
    rw [h₂.2.2, ← h₁.2.2, Ring.mem_rightAnnihilator_iff, h₁.1.mul_one_sub_self]
  rw [Ring.mem_rightAnnihilator_iff, mul_sub, mul_one, sub_eq_zero] at h1e1
  exact he21.symm.trans h1e1.symm

/-- Any `IsComplementProjector` yields a complementary splitting $R = \mathcal{S} \oplus
\mathcal{T}$. -/
theorem IsComplementProjector.isCompl {e : R} {S T : Submodule Rᵐᵒᵖ R}
    (h : IsComplementProjector e S T) : IsCompl S T := by
  rw [← h.2.1, ← h.2.2]
  exact h.1.isCompl_span_right_rightAnnihilator

private lemma mul_sub_eq_sub_mul_one_sub {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) : p * (p - q) = (p - q) * (1 - q) := by
  rw [mul_sub, hp.eq, sub_mul, mul_sub, mul_sub, mul_one, mul_one, hq.eq]; abel

private lemma one_sub_mul_sub_eq_sub_mul {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) : (1 - q) * (p - q) = (p - q) * p := by
  rw [sub_mul, one_mul, mul_sub, hq.eq, sub_mul, hp.eq]; abel

/-- When $p - q$ is invertible, $f = p (p - q)^{-1} = p_{p R, q R}$. -/
theorem corollary3_1_i {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hinv : IsUnit (p - q)) :
    projF p q = p * (↑hinv.unit⁻¹ : R) ∧
      IsComplementProjector (projF p q)
        (Submodule.span Rᵐᵒᵖ ({p} : Set R)) (Submodule.span Rᵐᵒᵖ ({q} : Set R)) := by
  set w : R := (↑hinv.unit⁻¹ : R)
  have hspec : (p - q) * w = 1 := by rw [← hinv.unit_spec]; exact Units.mul_inv hinv.unit
  have hspec' : w * (p - q) = 1 := by rw [← hinv.unit_spec]; exact Units.inv_mul hinv.unit
  have hf_def : projF p q = p * w := by rw [projF_def, drazinInverse_of_isUnit hinv]
  have hw_comm : p * w = w * (1 - q) := by
    calc p * w = (w * (p - q)) * (p * w) := by rw [hspec', one_mul]
      _ = w * ((p - q) * p) * w := by simp only [mul_assoc]
      _ = w * ((1 - q) * (p - q)) * w := by rw [one_sub_mul_sub_eq_sub_mul hp hq]
      _ = w * (1 - q) * ((p - q) * w) := by simp only [mul_assoc]
      _ = w * (1 - q) := by rw [hspec, mul_one]
  have hfq : projF p q * q = 0 := by
    rw [hf_def, hw_comm, mul_assoc, hq.one_sub_mul_self, mul_zero]
  have hfp : projF p q * p = p := by
    calc projF p q * p = projF p q * ((p - q) + q) := by rw [sub_add_cancel]
      _ = projF p q * (p - q) + projF p q * q := mul_add _ _ _
      _ = p * (w * (p - q)) + 0 := by rw [hf_def, mul_assoc, ← hf_def, hfq]
      _ = p := by rw [hspec', mul_one, add_zero]
  have hfid : IsIdempotentElem (projF p q) := by
    rw [IsIdempotentElem]
    calc projF p q * projF p q = projF p q * (p * w) := by rw [hf_def]
      _ = (projF p q * p) * w := (mul_assoc _ _ _).symm
      _ = p * w := by rw [hfp]
      _ = projF p q := hf_def.symm
  have hspan : Submodule.span Rᵐᵒᵖ ({projF p q} : Set R) =
      Submodule.span Rᵐᵒᵖ ({p} : Set R) :=
    le_antisymm (span_singleton_right_le_iff.mpr ⟨w, hf_def⟩)
      (span_singleton_right_le_iff.mpr ⟨p, hfp.symm⟩)
  have h1f : 1 - projF p q = q * (-w) := by
    calc 1 - projF p q = (p - q) * w - p * w := by rw [hspec, hf_def]
      _ = q * (-w) := by rw [sub_mul, mul_neg]; abel
  have hq_1f : q = (1 - projF p q) * (-(p - q)) := by
    rw [h1f, mul_neg, mul_neg, neg_mul, neg_neg, mul_assoc, hspec', mul_one]
  have hann : Ring.elemRightAnnihilator (projF p q) = Submodule.span Rᵐᵒᵖ ({q} : Set R) := by
    rw [hfid.rightAnnihilator_eq_span_one_sub]
    exact le_antisymm (span_singleton_right_le_iff.mpr ⟨-w, h1f⟩)
      (span_singleton_right_le_iff.mpr ⟨-(p - q), hq_1f⟩)
  exact ⟨hf_def, hfid, hspan, hann⟩

/-- When $p - q$ is invertible, $g = (p - q)^{-1} p = p_{q^\circ, p^\circ}$. -/
theorem corollary3_1_ii {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hinv : IsUnit (p - q)) :
    projG p q = (↑hinv.unit⁻¹ : R) * p ∧
      IsComplementProjector (projG p q)
        (Ring.elemRightAnnihilator q) (Ring.elemRightAnnihilator p) := by
  set w : R := (↑hinv.unit⁻¹ : R)
  have hspec : (p - q) * w = 1 := by rw [← hinv.unit_spec]; exact Units.mul_inv hinv.unit
  have hspec' : w * (p - q) = 1 := by rw [← hinv.unit_spec]; exact Units.inv_mul hinv.unit
  have hg_def : projG p q = w * p := by rw [projG_def, drazinInverse_of_isUnit hinv]
  have hw_comm : w * p = (1 - q) * w := by
    calc w * p = w * (p * 1) := by rw [mul_one]
      _ = w * (p * ((p - q) * w)) := by rw [hspec]
      _ = w * (p * (p - q)) * w := by simp only [mul_assoc]
      _ = w * ((p - q) * (1 - q)) * w := by rw [mul_sub_eq_sub_mul_one_sub hp hq]
      _ = (w * (p - q)) * (1 - q) * w := by simp only [mul_assoc]
      _ = (1 - q) * w := by rw [hspec', one_mul]
  have hqg : q * projG p q = 0 := by
    rw [hg_def, hw_comm, ← mul_assoc, hq.mul_one_sub_self, zero_mul]
  have hpg : p * projG p q = p := by
    calc p * projG p q = ((p - q) + q) * projG p q := by rw [sub_add_cancel]
      _ = (p - q) * projG p q + q * projG p q := add_mul _ _ _
      _ = ((p - q) * w) * p + 0 := by rw [hg_def, ← mul_assoc, ← hg_def, hqg]
      _ = p := by rw [hspec, one_mul, add_zero]
  have hgid : IsIdempotentElem (projG p q) := by
    rw [IsIdempotentElem]
    calc projG p q * projG p q = (w * p) * projG p q := by rw [hg_def]
      _ = w * (p * projG p q) := mul_assoc _ _ _
      _ = w * p := by rw [hpg]
      _ = projG p q := hg_def.symm
  have hspan : Submodule.span Rᵐᵒᵖ ({projG p q} : Set R) = Ring.elemRightAnnihilator q := by
    rw [hq.rightAnnihilator_eq_span_one_sub]
    refine le_antisymm (span_singleton_right_le_iff.mpr ⟨w, hg_def.trans hw_comm⟩)
      (span_singleton_right_le_iff.mpr ⟨p - q, ?_⟩)
    rw [hg_def, hw_comm, mul_assoc, hspec', mul_one]
  have hann : Ring.elemRightAnnihilator (projG p q) = Ring.elemRightAnnihilator p := by
    refine le_antisymm ?_ (hg_def ▸ Ring.rightAnnihilator_le_mul_left w p)
    intro x hx
    rw [Ring.mem_rightAnnihilator_iff] at hx ⊢
    rw [← hpg, mul_assoc, hx, mul_zero]
  exact ⟨hg_def, hgid, hspan, hann⟩

/-- Left annihilation $(1 - p) f = 0$ for an idempotent $p \in R$. -/
theorem corollary3_1_iii {p : R} (hp : IsIdempotentElem p) (q : R) :
    (1 - p) * projF p q = 0 := by
  rw [projF_def, ← mul_assoc, hp.one_sub_mul_self, zero_mul]

/-- Right annihilation $g (1 - p) = 0$ for an idempotent $p \in R$. -/
theorem corollary3_1_iv {p : R} (hp : IsIdempotentElem p) (q : R) :
    projG p q * (1 - p) = 0 := by
  rw [projG_def, mul_assoc, hp.mul_one_sub_self, mul_zero]

/-- Combined specialization when $p - q$ is invertible. -/
theorem corollary3_1 {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hinv : IsUnit (p - q)) :
    (projF p q = p * (↑hinv.unit⁻¹ : R) ∧
        IsComplementProjector (projF p q)
          (Submodule.span Rᵐᵒᵖ ({p} : Set R)) (Submodule.span Rᵐᵒᵖ ({q} : Set R))) ∧
      (projG p q = (↑hinv.unit⁻¹ : R) * p ∧
        IsComplementProjector (projG p q)
          (Ring.elemRightAnnihilator q) (Ring.elemRightAnnihilator p)) ∧
      (1 - p) * projF p q = 0 ∧
      projG p q * (1 - p) = 0 :=
  ⟨corollary3_1_i hp hq hinv, corollary3_1_ii hp hq hinv,
    corollary3_1_iii hp q, corollary3_1_iv hp q⟩

end Corollary3_1

section Corollary3_2AndTheoremL557

variable {R : Type*} [Ring R]

/-- Product identity $f g = (p - q_1)^\#$ when $p - q$ is group invertible. -/
theorem corollary3_2 {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) :
    projF p q * projG p q = drazinInverse (p - peirceBlock11 p q) := by
  set q₁ := peirceBlock11 p q
  set q₂ := peirceBlock12 p q
  set q₃ := peirceBlock21 p q
  set a := p - q₁
  set u := drazinInverse a
  rcases (theorem2_1_i hp hq).mp hpq with ⟨ha_grp, _⟩
  have hpa : p * a * p = a := mul_peirceBlock11_sub_self_mul hp q
  have hpu : p * u = u := peirce_mul_drazinInverse hp hpa
  have hup : u * p = u := drazinInverse_mul_peirce hp hpa
  have hap : a * p = a := sub_peirceBlock11_mul_eq hp q
  have hq2u : q₂ * u = 0 := mul_eq_zero_of_mul_compl_peirce hp (peirceBlock12_mul_one_sub hp q) hpu
  have haq3 : a * q₃ = 0 := mul_eq_zero_of_mul_peirce_compl hp hap (one_sub_mul_peirceBlock21 hp q)
  have hu_q1 : Commute u q₁ :=
    ha_grp.isDrazinInvertible.commute_drazinInverse_of_commute (commute_peirceBlock11_sub hp q).symm
  have huau : u * a * u = u := drazinInverse_mul_self a
  have h11 : (u * a) * (u * a) = u * a := by rw [← mul_assoc (u * a) u a, huau]
  have h12 : (u * a) * (q₃ * u) = 0 := by
    rw [mul_assoc u a (q₃ * u), ← mul_assoc a q₃ u, haq3, zero_mul, mul_zero]
  have h21 : (u * q₂) * (u * a) = 0 := by
    rw [mul_assoc u q₂ (u * a), ← mul_assoc q₂ u a, hq2u, zero_mul, mul_zero]
  have h22 : (u * q₂) * (q₃ * u) = u * q₁ := by
    calc (u * q₂) * (q₃ * u) = u * (q₂ * q₃) * u := by simp only [mul_assoc]
      _ = u * (a * q₁) * u := by rw [peirceBlock12_mul_peirceBlock21_eq_sub_mul hp hq]
      _ = (u * a) * (q₁ * u) := by simp only [mul_assoc]
      _ = (u * a) * (u * q₁) := by rw [hu_q1.eq]
      _ = (u * a * u) * q₁ := by simp only [mul_assoc]
      _ = u * q₁ := by rw [huau]
  rw [projF_peirce_eq hp hq hpq, projG_peirce_eq hp hq hpq, sub_mul, mul_sub (u * a),
    mul_sub (u * q₂), h11, h12, h21, h22, sub_zero, zero_sub, sub_neg_eq_add, ← mul_add,
    show a + q₁ = p from sub_add_cancel p q₁, hup]

/-- Corner absorption identities $f p = p g = p h = h p = (p - q_1) (p - q_1)^\#$ when $p - q$ is
group invertible. -/
theorem theoremL557_i {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) :
    projF p q * p = p * projG p q ∧
      p * projG p q = p * projH p q ∧
      p * projH p q = projH p q * p ∧
      projH p q * p = (p - peirceBlock11 p q) * drazinInverse (p - peirceBlock11 p q) := by
  have hfp : projF p q * p = drazinInverse (p - peirceBlock11 p q) * (p - peirceBlock11 p q) :=
    projF_mul_peirce hp hq hpq
  have hpg : p * projG p q = drazinInverse (p - peirceBlock11 p q) * (p - peirceBlock11 p q) :=
    peirce_mul_projG hp hq hpq
  have hph : p * projH p q = drazinInverse (p - peirceBlock11 p q) * (p - peirceBlock11 p q) :=
    peirce_mul_projH hp hq hpq
  have hhp : projH p q * p = drazinInverse (p - peirceBlock11 p q) * (p - peirceBlock11 p q) :=
    projH_mul_peirce hp hq hpq
  exact ⟨hfp.trans hpg.symm, hpg.trans hph.symm, hph.trans hhp.symm,
    hhp.trans (commute_drazinInverse (p - peirceBlock11 p q)).symm.eq⟩

/-- Absorption and commutation identities $q h q = q h = h q = h q h$ when $p - q$ is group
invertible. -/
theorem theoremL557_ii {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) :
    q * projH p q * q = q * projH p q ∧
      q * projH p q = projH p q * q ∧
      projH p q * q = projH p q * q * projH p q := by
  set q₁ := peirceBlock11 p q
  set q₂ := peirceBlock12 p q
  set q₃ := peirceBlock21 p q
  set q₄ := peirceBlock22 p q
  set a := p - q₁
  set u := drazinInverse a
  set v := drazinInverse q₄
  rcases (theorem2_1_i hp hq).mp hpq with ⟨ha_grp, h4_grp, _, h2_r, h2_l, _, h3_l, h3_r⟩
  have hpu : p * u = u := peirce_mul_drazinInverse_sub11 hp q
  have h1pv : (1 - p) * v = v := one_sub_mul_drazinInverse_peirce22 hp q
  have hau : a * u = u * a := (commute_drazinInverse a).eq
  have hqv : q₄ * v = v * q₄ := (commute_drazinInverse q₄).eq
  have hauq2 : a * u * q₂ = q₂ := by
    rw [drazinSpectralIdempotent_def, sub_mul, one_mul, sub_eq_zero] at h2_l
    exact h2_l.symm
  have hq2qv : q₂ * (q₄ * v) = q₂ := by
    rw [drazinSpectralIdempotent_def, mul_sub, mul_one, sub_eq_zero] at h2_r
    exact h2_r.symm
  have hqvq3 : q₄ * v * q₃ = q₃ := by
    rw [drazinSpectralIdempotent_def, sub_mul, one_mul, sub_eq_zero] at h3_l
    exact h3_l.symm
  have hq3au : q₃ * (a * u) = q₃ := by
    rw [drazinSpectralIdempotent_def, mul_sub, mul_one, sub_eq_zero] at h3_r
    exact h3_r.symm
  have hq1_q4v : q₁ * (v * q₄) = 0 :=
    mul_eq_zero_of_mul_peirce_compl hp (peirceBlock11_mul hp q) (by rw [← mul_assoc, h1pv])
  have hq4v_q1 : (v * q₄) * q₁ = 0 :=
    mul_eq_zero_of_mul_compl_peirce hp (by rw [mul_assoc, peirceBlock22_mul_one_sub hp q])
      (mul_peirceBlock11 hp q)
  have hq2_ua : q₂ * (u * a) = 0 :=
    mul_eq_zero_of_mul_compl_peirce hp (peirceBlock12_mul_one_sub hp q) (by rw [← mul_assoc, hpu])
  have hua_q3 : (u * a) * q₃ = 0 :=
    mul_eq_zero_of_mul_peirce_compl hp (by rw [mul_assoc, sub_peirceBlock11_mul_eq hp q])
      (one_sub_mul_peirceBlock21 hp q)
  have hq3_vq4 : q₃ * (v * q₄) = 0 :=
    mul_eq_zero_of_mul_peirce_compl hp (peirceBlock21_mul hp q) (by rw [← mul_assoc, h1pv])
  have hvq4_q2 : (v * q₄) * q₂ = 0 :=
    mul_eq_zero_of_mul_compl_peirce hp (by rw [mul_assoc, peirceBlock22_mul_one_sub hp q])
      (mul_peirceBlock12 hp q)
  have hu_q1 : Commute u q₁ :=
    ha_grp.isDrazinInvertible.commute_drazinInverse_of_commute (commute_peirceBlock11_sub hp q).symm
  have hua_q1 : Commute (u * a) q₁ := hu_q1.mul_left (commute_peirceBlock11_sub hp q).symm
  have hq_sum : q = q₁ + q₂ + q₃ + q₄ := (peirceBlock_sum p q).symm
  have hprojH : projH p q = u * a + v * q₄ := projH_peirce_eq hp hq hpq
  have hqh : q * projH p q = q₁ * (u * a) + q₂ + q₃ + q₄ := by
    have hq4_ua : q₄ * (u * a) = 0 :=
      mul_eq_zero_of_mul_compl_peirce hp (peirceBlock22_mul_one_sub hp q) (by rw [← mul_assoc, hpu])
    calc q * projH p q
        = (q₁ + q₂ + q₃ + q₄) * (u * a + v * q₄) := by rw [hprojH]; conv_lhs => rw [hq_sum]
      _ = (q₁ * (u * a) + q₁ * (v * q₄)) + (q₂ * (u * a) + q₂ * (v * q₄)) +
            (q₃ * (u * a) + q₃ * (v * q₄)) + (q₄ * (u * a) + q₄ * (v * q₄)) := by
            rw [add_mul, add_mul, add_mul, mul_add q₁, mul_add q₂, mul_add q₃, mul_add q₄]
      _ = q₁ * (u * a) + q₂ + q₃ + q₄ := by
            rw [hq1_q4v, add_zero, hq2_ua, zero_add, hq3_vq4, add_zero, hq4_ua, zero_add,
              ← hqv, hq2qv, ← hau, hq3au, hqv, ← mul_assoc q₄ v q₄,
              IsGroupInvertible.mul_drazinInverse_mul h4_grp]
  have hhq : projH p q * q = q₁ * (u * a) + q₂ + q₃ + q₄ := by
    have hua_q4 : (u * a) * q₄ = 0 :=
      mul_eq_zero_of_mul_peirce_compl hp (by rw [mul_assoc, sub_peirceBlock11_mul_eq hp q])
        (one_sub_mul_peirceBlock22 hp q)
    calc projH p q * q
        = (u * a + v * q₄) * (q₁ + q₂ + q₃ + q₄) := by rw [hprojH]; conv_lhs => rw [hq_sum]
      _ = (u * a * q₁ + v * q₄ * q₁) + (u * a * q₂ + v * q₄ * q₂) +
            (u * a * q₃ + v * q₄ * q₃) + (u * a * q₄ + v * q₄ * q₄) := by
            rw [mul_add _ (q₁ + q₂ + q₃) q₄, mul_add _ (q₁ + q₂) q₃, mul_add _ q₁ q₂,
              add_mul (u * a) (v * q₄) q₁, add_mul (u * a) (v * q₄) q₂,
              add_mul (u * a) (v * q₄) q₃, add_mul (u * a) (v * q₄) q₄]
      _ = q₁ * (u * a) + q₂ + q₃ + q₄ := by
            rw [hua_q1.eq, hq4v_q1, add_zero, hvq4_q2, add_zero, hua_q3, zero_add, hua_q4,
              zero_add, ← hau, hauq2, ← hqv, hqvq3,
              IsGroupInvertible.mul_drazinInverse_mul h4_grp]
  have hcomm : q * projH p q = projH p q * q := hqh.trans hhq.symm
  have hh_idem : projH p q * projH p q = projH p q := (theorem3_1_idempotent hp hq hpq).2.2.eq
  refine ⟨?_, hcomm, ?_⟩
  · calc q * projH p q * q = q * (projH p q * q) := mul_assoc q (projH p q) q
      _ = (q * q) * projH p q := by rw [← hcomm, mul_assoc]
      _ = q * projH p q := by rw [hq.eq]
  · calc projH p q * q = (projH p q * projH p q) * q := by rw [hh_idem]
      _ = projH p q * (q * projH p q) := by rw [mul_assoc, hcomm]
      _ = projH p q * q * projH p q := (mul_assoc (projH p q) q (projH p q)).symm

end Corollary3_2AndTheoremL557

section Theorem3_3AndExamples

variable {R : Type*} [Ring R]

private lemma projH_eq_drazinInverse_sq_mul {p q : R} (hpq : IsGroupInvertible (p - q)) :
    projH p q = drazinInverse ((p - q) ^ 2) * (p - q) ^ 2 := by
  have hc := (commute_drazinInverse (p - q)).eq
  calc projH p q
      = drazinInverse (p - q) * ((p - q) * drazinInverse (p - q) * (p - q)) := by
          rw [projH_def, IsGroupInvertible.mul_drazinInverse_mul hpq]
    _ = drazinInverse (p - q) * ((drazinInverse (p - q) * (p - q)) * (p - q)) := by rw [hc]
    _ = (drazinInverse (p - q) * drazinInverse (p - q)) * ((p - q) * (p - q)) := by
          simp only [mul_assoc]
    _ = drazinInverse ((p - q) ^ 2) * (p - q) ^ 2 := by
          rw [drazinInverse_pow (p - q) 2, sq, sq]

private lemma commute_projH_left {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (hpq : IsGroupInvertible (p - q)) : Commute p (projH p q) := by
  have hpq2 : IsGroupInvertible ((p - q) ^ 2) := hpq.pow 2
  have hc : Commute (drazinInverse ((p - q) ^ 2)) p :=
    (hpq2.isDrazinInvertible.commute_drazinInverse_of_commute (commute_sub_sq_left hp hq).symm)
  rw [projH_eq_drazinInverse_sq_mul hpq]
  exact (hc.symm.mul_right (commute_sub_sq_left hp hq))

private lemma commute_projH_right {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (hpq : IsGroupInvertible (p - q)) : Commute q (projH p q) := by
  have hpq2 : IsGroupInvertible ((p - q) ^ 2) := hpq.pow 2
  have hc : Commute (drazinInverse ((p - q) ^ 2)) q :=
    (hpq2.isDrazinInvertible.commute_drazinInverse_of_commute (commute_sub_sq_right hp hq).symm)
  rw [projH_eq_drazinInverse_sq_mul hpq]
  exact (hc.symm.mul_right (commute_sub_sq_right hp hq))

private lemma projH_mul_drazinInverse_sub {p q : R} (hpq : IsGroupInvertible (p - q)) :
    projH p q * drazinInverse (p - q) = drazinInverse (p - q) := by
  calc projH p q * drazinInverse (p - q)
      = ((p - q) * drazinInverse (p - q)) * drazinInverse (p - q) := by
          rw [projH_eq_mul_drazinInverse hpq]
    _ = drazinInverse (p - q) * (p - q) * drazinInverse (p - q) := by
          rw [(commute_drazinInverse (p - q)).eq]
    _ = drazinInverse (p - q) := drazinInverse_mul_self (p - q)

private lemma drazinInverse_sub_mul_projH (p q : R) :
    drazinInverse (p - q) * projH p q = drazinInverse (p - q) := by
  calc drazinInverse (p - q) * projH p q
      = drazinInverse (p - q) * ((p - q) * drazinInverse (p - q)) := by
          rw [projH_def, (commute_drazinInverse (p - q)).eq]
    _ = drazinInverse (p - q) * (p - q) * drazinInverse (p - q) := (mul_assoc _ _ _).symm
    _ = drazinInverse (p - q) := drazinInverse_mul_self (p - q)

private lemma add_mul_drazinInverse_sub_eq {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (hpq : IsGroupInvertible (p - q)) :
    (p + q) * drazinInverse (p - q) = drazinInverse (p - q) * ((1 - p) + (1 - q)) := by
  have hch : Commute (p + q) (projH p q) :=
    (commute_projH_left hp hq hpq).add_left (commute_projH_right hp hq hpq)
  have hch_compl : Commute ((1 - p) + (1 - q)) (projH p q) :=
    ((Commute.one_left _).sub_left (commute_projH_left hp hq hpq)).add_left
      ((Commute.one_left _).sub_left (commute_projH_right hp hq hpq))
  calc (p + q) * drazinInverse (p - q)
      = (p + q) * (projH p q * drazinInverse (p - q)) := by rw [projH_mul_drazinInverse_sub hpq]
    _ = projH p q * (p + q) * drazinInverse (p - q) := by rw [← mul_assoc, hch.eq]
    _ = drazinInverse (p - q) * ((p - q) * (p + q)) * drazinInverse (p - q) := by
          rw [projH_def]; simp only [mul_assoc]
    _ = drazinInverse (p - q) * (((1 - p) + (1 - q)) * (p - q)) * drazinInverse (p - q) := by
          rw [sub_mul_add_eq_compl_add_mul_sub hp hq]
    _ = drazinInverse (p - q) * ((1 - p) + (1 - q)) * projH p q := by
          simp only [mul_assoc]; rw [← projH_eq_mul_drazinInverse hpq]
    _ = drazinInverse (p - q) * ((1 - p) + (1 - q)) := by
          rw [mul_assoc, hch_compl.eq, ← mul_assoc, drazinInverse_sub_mul_projH]

private lemma drazinInverse_sub_mul_add_eq {p q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (hpq : IsGroupInvertible (p - q)) :
    drazinInverse (p - q) * (p + q) = ((1 - p) + (1 - q)) * drazinInverse (p - q) := by
  have hch : Commute (p + q) (projH p q) :=
    (commute_projH_left hp hq hpq).add_left (commute_projH_right hp hq hpq)
  have hch_compl : Commute ((1 - p) + (1 - q)) (projH p q) :=
    ((Commute.one_left _).sub_left (commute_projH_left hp hq hpq)).add_left
      ((Commute.one_left _).sub_left (commute_projH_right hp hq hpq))
  calc drazinInverse (p - q) * (p + q)
      = drazinInverse (p - q) * (p + q) * projH p q := by
          rw [mul_assoc, hch.eq, ← mul_assoc, drazinInverse_sub_mul_projH]
    _ = drazinInverse (p - q) * ((p + q) * (p - q)) * drazinInverse (p - q) := by
          rw [projH_eq_mul_drazinInverse hpq]; simp only [mul_assoc]
    _ = drazinInverse (p - q) * ((p - q) * ((1 - p) + (1 - q))) * drazinInverse (p - q) := by
          rw [add_mul_sub_eq_sub_mul_compl_add hp hq]
    _ = projH p q * (((1 - p) + (1 - q)) * drazinInverse (p - q)) := by
          rw [projH_def]; simp only [mul_assoc]
    _ = ((1 - p) + (1 - q)) * drazinInverse (p - q) := by
          rw [← mul_assoc, ← hch_compl.eq, mul_assoc, projH_mul_drazinInverse_sub hpq]

/-- Additive decomposition $(p - q)^\# = f + g - h$ when $p - q$ is group invertible. -/
theorem theorem3_3_i {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) :
    drazinInverse (p - q) = projF p q + projG p q - projH p q := by
  rcases (theorem2_1_i hp hq).mp hpq with ⟨_, _, _, _, _, h3_comm, _, _⟩
  rw [projF_peirce_eq hp hq hpq, projG_peirce_eq hp hq hpq, projH_peirce_eq hp hq hpq,
    theorem2_1_i_drazinInverse hp hq hpq, h3_comm]
  abel

/-- Algebraic rewrite $(p - q)^\# (p + q) (p - q)^\# = (2 g - h)(f + g - h)$ when $p - q$ is
group invertible. -/
theorem theorem3_3_ii_x_eq {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) :
    drazinInverse (p - q) * (p + q) * drazinInverse (p - q) =
      (2 * projG p q - projH p q) * (projF p q + projG p q - projH p q) := by
  have h2gh : 2 * projG p q - projH p q = drazinInverse (p - q) * (p + q) := by
    rw [two_mul, projG_def, projH_def, mul_sub, mul_add]
    abel
  rw [h2gh, ← theorem3_3_i hp hq hpq]

/-- Remark: for $x = (p - q)^\# (p + q) (p - q)^\#$, we unconditionally have
$(p + q) x = x (p + q) = h$ and $x (p + q) x = x$ whenever $p - q$ is group invertible. -/
theorem remark_L718_i {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) :
    let x := drazinInverse (p - q) * (p + q) * drazinInverse (p - q)
    (p + q) * x = projH p q ∧ x * (p + q) = projH p q ∧
      Commute (p + q) x ∧ x * (p + q) * x = x := by
  intro x
  have hpx : (p + q) * x = projH p q := by
    calc (p + q) * x
        = ((p + q) * drazinInverse (p - q)) * (p + q) * drazinInverse (p - q) := by
            simp only [x, mul_assoc]
      _ = drazinInverse (p - q) * (((1 - p) + (1 - q)) * (p + q)) * drazinInverse (p - q) := by
            rw [add_mul_drazinInverse_sub_eq hp hq hpq]; simp only [mul_assoc]
      _ = drazinInverse (p - q) * ((p - q) ^ 2 * drazinInverse (p - q)) := by
            rw [compl_add_mul_add_eq_sub_sq hp hq, mul_assoc]
      _ = projH p q := by
            rw [IsGroupInvertible.sq_mul_drazinInverse hpq, ← projH_def]
  have hxp : x * (p + q) = projH p q := by
    calc x * (p + q)
        = drazinInverse (p - q) * ((p + q) * (drazinInverse (p - q) * (p + q))) := by
            simp only [x, mul_assoc]
      _ = drazinInverse (p - q) * ((p + q) * ((1 - p) + (1 - q))) * drazinInverse (p - q) := by
            rw [drazinInverse_sub_mul_add_eq hp hq hpq]; simp only [mul_assoc]
      _ = drazinInverse (p - q) * ((p - q) ^ 2 * drazinInverse (p - q)) := by
            rw [add_mul_compl_add_eq_sub_sq hp hq, mul_assoc]
      _ = projH p q := by
            rw [IsGroupInvertible.sq_mul_drazinInverse hpq, ← projH_def]
  have hxpx : x * (p + q) * x = x := by
    calc x * (p + q) * x = projH p q * x := by rw [hxp]
      _ = (projH p q * drazinInverse (p - q)) * ((p + q) * drazinInverse (p - q)) := by
            simp only [x, mul_assoc]
      _ = x := by rw [projH_mul_drazinInverse_sub hpq]; simp only [x, mul_assoc]
  exact ⟨hpx, hxp, hpx.trans hxp.symm, hxpx⟩

/-- Repaired characterization of $(p + q)^\#$: when $2$ is left-cancellable on $R$
($\forall y \in R,\, 2 y = 0 \implies y = 0$), $(p + q)^\# = (p - q)^\#(p + q)(p - q)^\# =
(2 g - h)(f + g - h)$ holds if and only if $p h = p$. -/
theorem theorem3_3_ii_repaired {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) (h2 : ∀ y : R, (2 : R) * y = 0 → y = 0) :
    (IsGroupInvertible (p + q) ∧
        drazinInverse (p + q) = drazinInverse (p - q) * (p + q) * drazinInverse (p - q) ∧
        drazinInverse (p - q) * (p + q) * drazinInverse (p - q) =
          (2 * projG p q - projH p q) * (projF p q + projG p q - projH p q)) ↔
      p * projH p q = p := by
  set x := drazinInverse (p - q) * (p + q) * drazinInverse (p - q)
  rcases remark_L718_i hp hq hpq with ⟨hpx, hxp, hcomm, hxpx⟩
  have hx_eq := theorem3_3_ii_x_eq hp hq hpq
  have h_sub_zero : (p - q) * (1 - projH p q) = 0 := by
    rw [← drazinSpectralIdempotent_sub_eq_one_sub_projH p q, drazinSpectralIdempotent_def,
      mul_sub, mul_one, ← mul_assoc, ← sq, IsGroupInvertible.sq_mul_drazinInverse hpq, sub_self]
  refine ⟨fun ⟨hgrp, hinv, _⟩ ↦ ?_, fun hph ↦ ?_⟩
  · have h_abs : (p + q) * projH p q = p + q := by
      calc (p + q) * projH p q = (p + q) * (x * (p + q)) := by rw [hxp]
        _ = (p + q) * drazinInverse (p + q) * (p + q) := by rw [← mul_assoc, hinv]
        _ = p + q := IsGroupInvertible.mul_drazinInverse_mul hgrp
    have h_add_zero : (p + q) * (1 - projH p q) = 0 := by
      rw [mul_sub, mul_one, h_abs, sub_self]
    have h2p_eq : (2 : R) * p = (p + q) + (p - q) := by rw [two_mul]; abel
    have h2p : (2 : R) * (p * (1 - projH p q)) = 0 := by
      calc (2 : R) * (p * (1 - projH p q))
          = ((2 : R) * p) * (1 - projH p q) := (mul_assoc _ _ _).symm
        _ = ((p + q) + (p - q)) * (1 - projH p q) := by rw [h2p_eq]
        _ = (p + q) * (1 - projH p q) + (p - q) * (1 - projH p q) := add_mul _ _ _
        _ = 0 := by rw [h_add_zero, h_sub_zero, add_zero]
    have hp_one_sub : p * (1 - projH p q) = 0 := h2 _ h2p
    rw [mul_sub, mul_one, sub_eq_zero] at hp_one_sub
    exact hp_one_sub.symm
  · have hqh : q * projH p q = q := by
      have hp_q : p * (1 - projH p q) - q * (1 - projH p q) = 0 := by
        rwa [← sub_mul]
      have hp0 : p * (1 - projH p q) = 0 := by rw [mul_sub, mul_one, hph, sub_self]
      rw [hp0, zero_sub, neg_eq_zero, mul_sub, mul_one, sub_eq_zero] at hp_q
      exact hp_q.symm
    have h_abs : (p + q) * x * (p + q) = p + q := by
      rw [mul_assoc (p + q) x (p + q), hxp, add_mul, hph, hqh]
    have hdx : IsDrazinInverseOf (p + q) x 1 :=
      isDrazinInverseOf_iff.mpr ⟨hcomm, hxpx, by simpa only [pow_one] using h_abs⟩
    exact ⟨isGroupInvertible_iff.mpr ⟨x, hdx⟩, hdx.eq_drazinInverse.symm, hx_eq⟩

/-- Counterexample in $\mathbb{Z}/2\mathbb{Z}$ with $p = q = 1$: all standing assumptions and
the formula $(p + q)^\# = (p - q)^\#(p + q)(p - q)^\# = (2 g - h)(f + g - h)$ hold, yet
$p h = 0 \neq 1 = p$. -/
theorem counterexample_theorem3_3_ii :
    let p : ZMod 2 := 1
    let q : ZMod 2 := 1
    IsIdempotentElem p ∧ IsIdempotentElem q ∧ IsGroupInvertible (p - q) ∧
      peirceBlock12 p q * p = 0 ∧ peirceBlock22 p q * p = 0 ∧
      IsGroupInvertible (p + q) ∧
      drazinInverse (p + q) = drazinInverse (p - q) * (p + q) * drazinInverse (p - q) ∧
      drazinInverse (p - q) * (p + q) * drazinInverse (p - q) =
        (2 * projG p q - projH p q) * (projF p q + projG p q - projH p q) ∧
      p * projH p q ≠ p := by
  intro p q
  have hp : IsIdempotentElem p := IsIdempotentElem.one
  have hq : IsIdempotentElem q := IsIdempotentElem.one
  have hsub : p - q = 0 := sub_self (1 : ZMod 2)
  have hadd : p + q = 0 := by decide
  have hpq : IsGroupInvertible (p - q) := hsub ▸ isGroupInvertible_zero
  have hadd_grp : IsGroupInvertible (p + q) := hadd ▸ isGroupInvertible_zero
  have hd_sub : drazinInverse (p - q) = 0 := by rw [hsub, drazinInverse_zero]
  have hd_add : drazinInverse (p + q) = 0 := by rw [hadd, drazinInverse_zero]
  have hh : projH p q = 0 := by rw [projH_def, hsub, mul_zero]
  refine ⟨hp, hq, hpq, peirceBlock12_mul hp q, peirceBlock22_mul hp q, hadd_grp, ?_, ?_, ?_⟩
  · rw [hd_add, hd_sub, zero_mul, zero_mul]
  · exact theorem3_3_ii_x_eq hp hq hpq
  · rw [hh, mul_zero]
    exact zero_ne_one

/-- First separating idempotent $p = 1 \oplus 1 \oplus 0 \oplus 0$ on $\mathbb{R}^4$. -/
def exampleL724P : Fin 4 → ℝ := ![1, 1, 0, 0]

/-- Definitional unfolding of `exampleL724P`. -/
theorem exampleL724P_def : exampleL724P = ![1, 1, 0, 0] := rfl

/-- Second separating idempotent $q = 1 \oplus 0 \oplus 1 \oplus 0$ on $\mathbb{R}^4$. -/
def exampleL724Q : Fin 4 → ℝ := ![1, 0, 1, 0]

/-- Definitional unfolding of `exampleL724Q`. -/
theorem exampleL724Q_def : exampleL724Q = ![1, 0, 1, 0] := rfl

/-- Explicit separating example on $\mathbb{R}^4$ verifying that $p h \neq p$ breaks
$(p + q)^\# = x$. -/
theorem example_L724 :
    let p := exampleL724P
    let q := exampleL724Q
    let x := drazinInverse (p - q) * (p + q) * drazinInverse (p - q)
    IsIdempotentElem p ∧ IsIdempotentElem q ∧
      IsGroupInvertible (p - q) ∧
      drazinInverse (p - q) = ![0, 1, -1, 0] ∧
      IsGroupInvertible (p + q) ∧
      drazinInverse (p + q) = ![1 / 2, 1, 1, 0] ∧
      projH p q = ![0, 1, 1, 0] ∧
      x = ![0, 1, 1, 0] ∧
      p * projH p q ≠ p ∧
      (p + q) * x * (p + q) ≠ p + q ∧
      drazinInverse (p + q) ≠ x := by
  intro p q x
  have hp : IsIdempotentElem p := by
    rw [IsIdempotentElem]
    ext i; fin_cases i <;> simp [p, exampleL724P_def]
  have hq : IsIdempotentElem q := by
    rw [IsIdempotentElem]
    ext i; fin_cases i <;> simp [q, exampleL724Q_def]
  have hdx_sub : IsDrazinInverseOf (p - q) (![0, 1, -1, 0] : Fin 4 → ℝ) 1 := by
    refine isDrazinInverseOf_iff.mpr ⟨Commute.all _ _, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [p, q, exampleL724P_def, exampleL724Q_def]
    · ext i; fin_cases i <;> simp [p, q, exampleL724P_def, exampleL724Q_def]
  have hpq : IsGroupInvertible (p - q) := isGroupInvertible_iff.mpr ⟨_, hdx_sub⟩
  have hd_sub : drazinInverse (p - q) = ![0, 1, -1, 0] := hdx_sub.eq_drazinInverse.symm
  have hdx_add : IsDrazinInverseOf (p + q) (![1 / 2, 1, 1, 0] : Fin 4 → ℝ) 1 := by
    refine isDrazinInverseOf_iff.mpr ⟨Commute.all _ _, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [p, q, exampleL724P_def, exampleL724Q_def]; norm_num
    · ext i; fin_cases i <;> simp [p, q, exampleL724P_def, exampleL724Q_def]; norm_num
  have hadd_grp : IsGroupInvertible (p + q) := isGroupInvertible_iff.mpr ⟨_, hdx_add⟩
  have hd_add : drazinInverse (p + q) = ![1 / 2, 1, 1, 0] := hdx_add.eq_drazinInverse.symm
  have hh : projH p q = ![0, 1, 1, 0] := by
    rw [projH_def, hd_sub]
    ext i; fin_cases i <;> simp [p, q, exampleL724P_def, exampleL724Q_def]
  have hx : x = ![0, 1, 1, 0] := by
    dsimp only [x]
    rw [hd_sub]
    ext i; fin_cases i <;> simp [p, q, exampleL724P_def, exampleL724Q_def]
  have hph_ne : p * projH p q ≠ p := by
    intro heq
    rw [hh] at heq
    have h0 := congrFun heq 0
    simp [p, exampleL724P_def] at h0
  have h_abs_ne : (p + q) * x * (p + q) ≠ p + q := by
    intro heq
    rw [hx] at heq
    have h0 := congrFun heq 0
    simp [p, q, exampleL724P_def, exampleL724Q_def] at h0
    norm_num at h0
  have h_inv_ne : drazinInverse (p + q) ≠ x := by
    intro heq
    rw [hd_add, hx] at heq
    have h0 := congrFun heq 0
    simp at h0
  exact ⟨hp, hq, hpq, hd_sub, hadd_grp, hd_add, hh, hx, hph_ne, h_abs_ne, h_inv_ne⟩

end Theorem3_3AndExamples

section Corollary3_4AndTheorem3_4

variable {R : Type*} [Ring R]

/-- If $p, q \in R$ are idempotents and $p - q$ is a unit, then $p + q$ is also a unit (in
arbitrary characteristic). -/
theorem corollary3_4_aux_unit {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hinv : IsUnit (p - q)) : IsUnit (p + q) := by
  set w : R := (↑hinv.unit⁻¹ : R)
  have hd : drazinInverse (p - q) = w := drazinInverse_of_isUnit hinv
  have hprojH : projH p q = 1 := by
    rw [projH_def, hd, ← hinv.unit_spec, Units.inv_mul]
  rcases remark_L718_i hp hq hinv.isGroupInvertible with ⟨hpx, hxp, _, _⟩
  rw [hd, hprojH] at hpx hxp
  exact ⟨⟨p + q, w * (p + q) * w, hpx, hxp⟩, rfl⟩

/-- Koliha–Rakočević–Straškraba invertible formulas for $(p + q)^{-1}$ and $(p - q)^{-1}$
when $p - q$ is a unit. -/
theorem corollary3_4 {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hinv : IsUnit (p - q)) :
    ∃ hu_sum : IsUnit (p + q),
      (↑hu_sum.unit⁻¹ : R) = (↑hinv.unit⁻¹ : R) * (p + q) * (↑hinv.unit⁻¹ : R) ∧
      (↑hinv.unit⁻¹ : R) = (↑hu_sum.unit⁻¹ : R) * (p - q) * (↑hu_sum.unit⁻¹ : R) ∧
      (↑hinv.unit⁻¹ : R) = projF p q + projG p q - 1 ∧
      (↑hu_sum.unit⁻¹ : R) = (2 * projG p q - 1) * (projF p q + projG p q - 1) := by
  have hu_sum : IsUnit (p + q) := corollary3_4_aux_unit hp hq hinv
  set w : R := (↑hinv.unit⁻¹ : R)
  set v : R := (↑hu_sum.unit⁻¹ : R)
  have hw_r : (p - q) * w = 1 := by rw [← hinv.unit_spec]; exact Units.mul_inv hinv.unit
  have hw_l : w * (p - q) = 1 := by rw [← hinv.unit_spec]; exact Units.inv_mul hinv.unit
  have hv_r : (p + q) * v = 1 := by rw [← hu_sum.unit_spec]; exact Units.mul_inv hu_sum.unit
  have hd : drazinInverse (p - q) = w := drazinInverse_of_isUnit hinv
  have hprojH : projH p q = 1 := by rw [projH_def, hd, hw_l]
  rcases remark_L718_i hp hq hinv.isGroupInvertible with ⟨hpx, _, _, _⟩
  rw [hd, hprojH] at hpx
  have hi : v = w * (p + q) * w := by
    calc v = v * 1 := (mul_one v).symm
      _ = v * ((p + q) * (w * (p + q) * w)) := by rw [hpx]
      _ = (v * (p + q)) * (w * (p + q) * w) := by simp only [mul_assoc]
      _ = w * (p + q) * w := by rw [← hu_sum.unit_spec, Units.inv_mul, one_mul]
  have hii : w = v * (p - q) * v := by
    calc w = w * ((p + q) * v) := by rw [hv_r, mul_one]
      _ = w * (p + q) * (w * (p - q)) * v := by rw [hw_l, mul_one, mul_assoc]
      _ = (w * (p + q) * w) * (p - q) * v := by simp only [mul_assoc]
      _ = v * (p - q) * v := by rw [hi]
  have hiii : w = projF p q + projG p q - 1 := by
    rw [← hd, theorem3_3_i hp hq hinv.isGroupInvertible, hprojH]
  have hiv : v = (2 * projG p q - 1) * (projF p q + projG p q - 1) := by
    rw [hi, ← hd, theorem3_3_ii_x_eq hp hq hinv.isGroupInvertible, hprojH]
  exact ⟨hu_sum, hi, hii, hiii, hiv⟩

/-- Group-inverse formula $(p - p q p)^\# = f g$ when $p - q$ is group invertible. -/
theorem theorem3_4_i {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) :
    IsGroupInvertible (p - p * q * p) ∧
      drazinInverse (p - p * q * p) = projF p q * projG p q := by
  rw [← peirceBlock11_def p q]
  exact ⟨(theorem2_1_i hp hq).mp hpq |>.1, (corollary3_2 hp hq hpq).symm⟩

/-- Group-inverse formula $(p - p q)^\# = (f g)^2 (1 - q)$ when $p - q$ is group invertible. -/
theorem theorem3_4_ii {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) :
    IsGroupInvertible (p - p * q) ∧
      drazinInverse (p - p * q) = (projF p q * projG p q) ^ 2 * (1 - q) := by
  set q₁ := peirceBlock11 p q
  set q₂ := peirceBlock12 p q
  set a := p - q₁
  set u := drazinInverse a
  rcases (theorem2_1_i hp hq).mp hpq with ⟨ha_grp, _, _, _, h2_l, _⟩
  have hpa : p * a * p = a := mul_peirceBlock11_sub_self_mul hp q
  have hb : p * (-q₂) * (1 - p) = -q₂ := by
    rw [mul_neg, neg_mul, mul_peirceBlock12_mul_one_sub hp q]
  have hdecomp : p - p * q = a + (-q₂) := by
    rw [mul_peirce_eq p q]; change p - (q₁ + q₂) = (p - q₁) + (-q₂); abel
  have hspec : drazinSpectralIdempotent a * (-q₂) = 0 := by rw [mul_neg, h2_l, neg_zero]
  have hgrp : IsGroupInvertible (p - p * q) :=
    hdecomp ▸ (peirce_diag_isGroupInvertible_of_upper hp hpa hb).mpr ⟨ha_grp, hspec⟩
  have hd : drazinInverse (p - p * q) = u + u ^ 2 * (-q₂) := by
    rw [hdecomp]
    exact drazinInverse_peirce_upper hp hpa hb ha_grp
  have hup : u * p = u := drazinInverse_mul_peirce hp hpa
  have hu2_p : u ^ 2 * p = u ^ 2 := by rw [sq, mul_assoc, hup]
  have hu2_a : u ^ 2 * a = u := by
    rw [sq, mul_assoc, ← (commute_drazinInverse a).eq, ← mul_assoc, drazinInverse_mul_self]
  have hfg : projF p q * projG p q = u := corollary3_2 hp hq hpq
  refine ⟨hgrp, ?_⟩
  calc drazinInverse (p - p * q)
      = u + u ^ 2 * (-q₂) := hd
    _ = u ^ 2 * a - u ^ 2 * q₂ := by rw [hu2_a, mul_neg, sub_eq_add_neg]
    _ = u ^ 2 * (a - q₂) := (mul_sub (u ^ 2) a q₂).symm
    _ = (u ^ 2 * p) * (1 - q) := by rw [← mul_one_sub_peirce_eq hp q, mul_assoc]
    _ = (projF p q * projG p q) ^ 2 * (1 - q) := by rw [hu2_p, hfg]

/-- Group-inverse formula $(p - q p)^\# = (1 - q) (f g)^2$ when $p - q$ is group invertible. -/
theorem theorem3_4_iii {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) :
    IsGroupInvertible (p - q * p) ∧
      drazinInverse (p - q * p) = (1 - q) * (projF p q * projG p q) ^ 2 := by
  set q₁ := peirceBlock11 p q
  set q₃ := peirceBlock21 p q
  set a := p - q₁
  set u := drazinInverse a
  rcases (theorem2_1_i hp hq).mp hpq with ⟨ha_grp, _, _, _, _, _, _, h3_r⟩
  have hpa : p * a * p = a := mul_peirceBlock11_sub_self_mul hp q
  have hc : (1 - p) * (-q₃) * p = -q₃ := by
    rw [mul_neg, neg_mul, one_sub_mul_peirceBlock21_mul hp q]
  have hdecomp : p - q * p = a + (-q₃) := by
    rw [peirce_mul_right_eq hp q]; change p - (q₁ + q₃) = (p - q₁) + (-q₃); abel
  have hspec : (-q₃) * drazinSpectralIdempotent a = 0 := by rw [neg_mul, h3_r, neg_zero]
  have hgrp : IsGroupInvertible (p - q * p) :=
    hdecomp ▸ (peirce_diag_isGroupInvertible_of_lower hp hpa hc).mpr ⟨ha_grp, hspec⟩
  have hd : drazinInverse (p - q * p) = u + (-q₃) * u ^ 2 := by
    rw [hdecomp]
    exact drazinInverse_peirce_lower hp hpa hc ha_grp
  have hpu : p * u = u := peirce_mul_drazinInverse hp hpa
  have hp_u2 : p * u ^ 2 = u ^ 2 := by rw [sq, ← mul_assoc, hpu]
  have h1q_p : (1 - q) * p = a - q₃ := by
    rw [sub_mul, one_mul, peirce_mul_right_eq hp q]; change p - (q₁ + q₃) = (p - q₁) - q₃; abel
  have ha_u2 : a * u ^ 2 = u := by
    calc a * u ^ 2 = (a * u) * u := by rw [sq, ← mul_assoc]
      _ = u * a * u := by rw [(commute_drazinInverse a).eq]
      _ = u := drazinInverse_mul_self a
  have hfg : projF p q * projG p q = u := corollary3_2 hp hq hpq
  refine ⟨hgrp, ?_⟩
  calc drazinInverse (p - q * p)
      = u + (-q₃) * u ^ 2 := hd
    _ = a * u ^ 2 - q₃ * u ^ 2 := by rw [ha_u2, neg_mul, sub_eq_add_neg]
    _ = (a - q₃) * u ^ 2 := (sub_mul a q₃ (u ^ 2)).symm
    _ = (1 - q) * (p * u ^ 2) := by rw [← h1q_p, mul_assoc]
    _ = (1 - q) * (projF p q * projG p q) ^ 2 := by rw [hp_u2, hfg]

/-- Combined statement of group invertibility and explicit formulas for $p - p q p$, $p - p q$,
and $p - q p$ when $p - q$ is group invertible. -/
theorem theorem3_4 {p q : R} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsGroupInvertible (p - q)) :
    (IsGroupInvertible (p - p * q * p) ∧
        drazinInverse (p - p * q * p) = projF p q * projG p q) ∧
      (IsGroupInvertible (p - p * q) ∧
        drazinInverse (p - p * q) = (projF p q * projG p q) ^ 2 * (1 - q)) ∧
      (IsGroupInvertible (p - q * p) ∧
        drazinInverse (p - q * p) = (1 - q) * (projF p q * projG p q) ^ 2) :=
  ⟨theorem3_4_i hp hq hpq, theorem3_4_ii hp hq hpq, theorem3_4_iii hp hq hpq⟩

end Corollary3_4AndTheorem3_4

end Papers.arxiv_2108_12312
