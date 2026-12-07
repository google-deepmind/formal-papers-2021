module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Switzer, Andreas Stathopoulos, Eloy
   Romero, Jesse Laeuchli, Kostas Orginos, "Probing for the Trace Estimation of a Permuted
   Matrix Inverse Corresponding to a Lattice Displacement", arXiv:2106.01275 (v2),
   https://arxiv.org/abs/2106.01275. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01275.DisplacementGraph

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Even- and Odd-Parity Displaced Cliques in the Overlapping Regime ($p < k$)

This module formalizes the displaced clique constructions in the overlapping regime $p < k$
(`` and ``) of Section 3.2 (``) and
Appendix A of `arXiv:2106.01275v2`:

- **Tail $\ell_1$ geometry**: `tailL1Norm` $\sum_{i=1}^{d-1} |x_i|$ and decomposition
  `intL1Norm_eq_natAbs_add_tailL1Norm`.
- **Even $k + p$ clique (``, ``)**: `evenClique`
  $C(d, \alpha, \beta) = \{x \in \mathbb{Z}^d : \|x\|_1 \le \alpha \land
  \sum_{i=1}^{d-1} |x_i| \le \beta\}$ and `evenClique_isClique`.
- **Odd $k + p$ clique (``, ``–``)**:
  repaired hyper-surface `oddCliqueT` ($1 \le x_2 \le \beta + 1$, matching Figure 5c and the
  cardinality identity $|C'| = |C(d, \alpha, \beta)| + |C(d - 1, \alpha, \beta)|$), hyper-surface
  `oddCliqueS`, clique union `oddClique` ($C' = C(d, \alpha, \beta) \cup T \cup S$), and
  `oddClique_isClique`, alongside the printed strict-inequality subset `oddCliqueTPrinted` /
  `oddCliquePrinted` (`oddCliquePrinted_isClique`).

## Main declarations

- `Papers.arxiv_2106_01275.tailL1Norm`, `Papers.arxiv_2106_01275.evenClique`,
  `Papers.arxiv_2106_01275.evenClique_isClique`
- `Papers.arxiv_2106_01275.secondCoord`, `Papers.arxiv_2106_01275.oddCliqueT`,
  `Papers.arxiv_2106_01275.oddCliqueS`, `Papers.arxiv_2106_01275.oddClique`,
  `Papers.arxiv_2106_01275.oddClique_isClique`
- `Papers.arxiv_2106_01275.oddCliqueTPrinted`, `Papers.arxiv_2106_01275.oddCliquePrinted`,
  `Papers.arxiv_2106_01275.oddCliquePrinted_isClique`

## Source correspondence

- `Sections/Probing_w_Displacements.tex` (`arXiv:2106.01275v2`):
  `` (lines 174–183), `` (lines 235–249), Figure 5c
  (``, ``, `Graphics/Cliquek7p4.pdf`, lines 211–233).
- `Sections/Appendix.tex`: proofs of `\cref{thm:evenC}`
  (lines 30–57) and `\cref{thm:oddC}` (lines 60–153).

## Formalization Notes

- In `Sections/Probing_w_Displacements.tex`, Theorem
  ``, `` (line 240), $T$ is printed with the strict upper bound
  $1 \le x_2 < \beta + 1$; at $\beta = 0$ (e.g. $d = 2, p = 1, k = 2$) this makes
  $T_{\mathrm{printed}} = \emptyset$ and contradicts both Figure 5c (``,
  `Graphics/Cliquek7p4.pdf`, $x_2 = \beta + 1 = 2$ at $d = 3, p = 4, k = 7$) and the cardinality
  identity $|C'| = |C(d, \alpha, \beta)| + |C(d - 1, \alpha, \beta)|$ on line 248. `oddCliqueT`
  uses the sharp repaired bound $1 \le x_2 \le \beta + 1$; see `README.md#formalization-notes`
  and `erratum_oddC_printed_strict_ineq`.
-/

public section

open Combinatorics.Grid

namespace Papers.arxiv_2106_01275

section EvenAndOddCliques

/-- Tail $\ell_1$ norm $\sum_{i=1}^{d-1} |x_i|$ excluding coordinate `0`. -/
def tailL1Norm {d : ℕ} (x : Fin d → ℤ) : ℕ :=
  ∑ i : Fin d, if i.1 = 0 then 0 else (x i).natAbs

/-- Definitional unfolding of `tailL1Norm`. -/
lemma tailL1Norm_def {d : ℕ} (x : Fin d → ℤ) :
    tailL1Norm x = ∑ i : Fin d, if i.1 = 0 then 0 else (x i).natAbs := by rfl

/-- On `Fin 0`, `tailL1Norm` is `0`. -/
@[simp, grind =]
lemma tailL1Norm_zero_dim (x : Fin 0 → ℤ) : tailL1Norm x = 0 := by
  simp [tailL1Norm_def]

/-- Decomposition $\|x\|_1 = |x_0| + \sum_{i=1}^{d-1} |x_i|$ for `0 < d`. -/
lemma intL1Norm_eq_natAbs_add_tailL1Norm {d : ℕ} (hd : 0 < d) (x : Fin d → ℤ) :
    intL1Norm x = (x ⟨0, hd⟩).natAbs + tailL1Norm x := by
  rw [intL1Norm_def, tailL1Norm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hd⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hd⟩)]
  simp only [↓reduceIte, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi0 : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.1 hi).1 (Fin.ext h)
  simp [hi0]

/-- Tail $\ell_1$ norm of `Fin.cons x₀ v` equals `intL1Norm v`. -/
@[simp, grind =]
lemma tailL1Norm_cons {m : ℕ} (x₀ : ℤ) (v : Fin m → ℤ) :
    tailL1Norm (Fin.cons x₀ v) = intL1Norm v := by
  rw [tailL1Norm_def, Fin.sum_univ_succ, intL1Norm_def]
  simp

/-- Tail $\ell_1$ norm of `x : Fin (m + 1) → ℤ` equals `intL1Norm (Fin.tail x)`. -/
lemma tailL1Norm_eq_intL1Norm_tail {m : ℕ} (x : Fin (m + 1) → ℤ) :
    tailL1Norm x = intL1Norm (Fin.tail x) :=
  (congrArg tailL1Norm (Fin.cons_self_tail x)).symm.trans (tailL1Norm_cons (x 0) (Fin.tail x))

/-- Updating coordinate `0` preserves `tailL1Norm`. -/
@[simp, grind =]
lemma tailL1Norm_update_zero {d : ℕ} (hd : 0 < d) (v : Fin d → ℤ) (w : ℤ) :
    tailL1Norm (Function.update v ⟨0, hd⟩ w) = tailL1Norm v := by
  rw [tailL1Norm_def, tailL1Norm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.1 = 0
  · simp [hi]
  · have hne : i ≠ ⟨0, hd⟩ := fun h ↦ hi (congrArg Fin.val h)
    simp only [hi, ↓reduceIte, Function.update_of_ne hne]

private lemma tailL1Norm_update_of_ne {d : ℕ} (y : Fin d → ℤ) {i : Fin d} (hi : i.1 ≠ 0)
    (w : ℤ) :
    tailL1Norm (Function.update y i w) + (y i).natAbs = tailL1Norm y + w.natAbs := by
  rw [tailL1Norm_def, tailL1Norm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hother : ∑ j ∈ Finset.univ.erase i,
      (if j.1 = 0 then 0 else (Function.update y i w j).natAbs) =
      ∑ j ∈ Finset.univ.erase i, (if j.1 = 0 then 0 else (y j).natAbs) :=
    Finset.sum_congr rfl fun j hj ↦ by
      by_cases hj0 : j.1 = 0
      · simp [hj0]
      · simp [hj0, Function.update_of_ne (Finset.mem_erase.1 hj).1]
  simp only [hi, ↓reduceIte, Function.update_self, hother]
  omega

/-- Triangle inequality for `tailL1Norm`: $\mathrm{tail}(y - x) \le \mathrm{tail}(y) +
\mathrm{tail}(x)$. -/
lemma tailL1Norm_sub_le {d : ℕ} (x y : Fin d → ℤ) :
    tailL1Norm (y - x) ≤ tailL1Norm y + tailL1Norm x := by
  rw [tailL1Norm_def, tailL1Norm_def, tailL1Norm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : i.1 = 0 <;> simp only [hi, ↓reduceIte, add_zero, Pi.sub_apply] <;> omega

private lemma intL1Dist_sub_dispAxisVec_eq {d : ℕ} (hd : 0 < d) (x y : Fin d → ℤ) (p : ℕ) :
    intL1Dist (y - dispAxisVec d hd p) x =
      ((y ⟨0, hd⟩ - p) - x ⟨0, hd⟩).natAbs + tailL1Norm (y - x) := by
  rw [intL1Dist_def, intL1Norm_eq_natAbs_add_tailL1Norm hd]
  have htail : tailL1Norm ((y - dispAxisVec d hd p) - x) = tailL1Norm (y - x) := by
    rw [tailL1Norm_def, tailL1Norm_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.1 = 0
    · simp [hi]
    · have hne : i ≠ ⟨0, hd⟩ := fun h ↦ hi (congrArg Fin.val h)
      simp [hi, hne]
  rw [htail]
  simp

/-- Clique set $C(d, \alpha, \beta) = \{x \in \mathbb{Z}^d : \|x\|_1 \le \alpha \text{ and }
\sum_{i=1}^{d-1} |x_i| \le \beta\}$. -/
def evenClique (d α β : ℕ) : Finset (Fin d → ℤ) :=
  (intL1Ball 0 α).filter fun x ↦ tailL1Norm x ≤ β

/-- Definitional unfolding of `evenClique`. -/
lemma evenClique_def (d α β : ℕ) :
    evenClique d α β = (intL1Ball 0 α).filter fun x ↦ tailL1Norm x ≤ β := by rfl

/-- Membership characterization for `evenClique`. -/
@[simp, grind =]
lemma mem_evenClique {d α β : ℕ} {x : Fin d → ℤ} :
    x ∈ evenClique d α β ↔ intL1Norm x ≤ α ∧ tailL1Norm x ≤ β := by
  simp [evenClique_def]

/-- In dimension `0`, `evenClique 0 α β` has cardinality `1`. -/
@[simp]
lemma card_evenClique_zero_dim (α β : ℕ) : (evenClique 0 α β).card = 1 := by
  have heq : evenClique 0 α β = {0} := by
    ext x
    rw [mem_evenClique, Finset.mem_singleton]
    have hx0 : x = 0 := funext fun i ↦ Fin.elim0 i
    subst hx0
    simp [intL1Norm_def]
  rw [heq, Finset.card_singleton]

/-- Core distance bound for `evenClique`: whenever $\alpha + \beta \le k$ and $p + \beta = \alpha$,
any two points $x, y \in C(d, \alpha, \beta)$ satisfy $x \in N^d(y, p e_0, k)$. -/
lemma mem_dispNeighborhood_of_mem_evenClique_aux {d : ℕ} (hd : 0 < d) {α β p k : ℕ}
    (hab : α + β ≤ k) (hpba : p + β = α) {x y : Fin d → ℤ}
    (hx : x ∈ evenClique d α β) (hy : y ∈ evenClique d α β) :
    x ∈ dispNeighborhood y (dispAxisVec d hd p) k := by
  wlog hxy : x ⟨0, hd⟩ ≤ y ⟨0, hd⟩
  · rw [mem_dispNeighborhood_comm]
    exact this hd hab hpba hy hx (le_of_not_ge hxy)
  rw [mem_evenClique, intL1Norm_eq_natAbs_add_tailL1Norm hd] at hx hy
  rw [mem_dispNeighborhood]
  right
  have hdist := intL1Dist_sub_dispAxisVec_eq hd x y p
  have htail := tailL1Norm_sub_le x y
  omega

/-- Even-parity displaced clique property: when $k + p$ is even and $p < k$, with
$\alpha = \lfloor \frac{k+p}{2} \rfloor$ and $\beta = \lfloor \frac{k-p}{2} \rfloor$,
$C(d, \alpha, \beta)$ is a distance-$k$ clique for displacement $p$. -/
theorem evenClique_isClique {d : ℕ} (hd : 0 < d) {p k : ℕ} (hpk : p < k) (heven : Even (k + p)) :
    ∀ x ∈ evenClique d ((k + p) / 2) ((k - p) / 2),
      ∀ y ∈ evenClique d ((k + p) / 2) ((k - p) / 2),
        x ∈ dispNeighborhood y (dispAxisVec d hd p) k := by
  obtain ⟨r, hr⟩ := heven
  exact fun x hx y hy ↦ mem_dispNeighborhood_of_mem_evenClique_aux hd (by omega) (by omega) hx hy

/-- Second lattice coordinate $x_2$ (`x ⟨1, _⟩` when $1 < d$, and $0$ when $d \le 1$). -/
def secondCoord (d : ℕ) (x : Fin d → ℤ) : ℤ :=
  if h2 : 1 < d then x ⟨1, h2⟩ else 0

/-- Definitional unfolding of `secondCoord`. -/
lemma secondCoord_def (d : ℕ) (x : Fin d → ℤ) :
    secondCoord d x = if h2 : 1 < d then x ⟨1, h2⟩ else 0 := by rfl

/-- Evaluation of `secondCoord` when `1 < d`. -/
@[simp, grind =]
lemma secondCoord_of_one_lt {d : ℕ} (h2 : 1 < d) (x : Fin d → ℤ) :
    secondCoord d x = x ⟨1, h2⟩ := by
  rw [secondCoord_def]
  split_ifs
  rfl

/-- Evaluation of `secondCoord` when `d ≤ 1`. -/
@[simp, grind =]
lemma secondCoord_of_le_one {d : ℕ} (hd1 : d ≤ 1) (x : Fin d → ℤ) :
    secondCoord d x = 0 := by
  rw [secondCoord_def]
  split_ifs
  · omega
  · rfl

/-- Second-coordinate magnitude is bounded above by `tailL1Norm`. -/
lemma natAbs_secondCoord_le_tailL1Norm {d : ℕ} (x : Fin d → ℤ) :
    (secondCoord d x).natAbs ≤ tailL1Norm x := by
  by_cases h2 : 1 < d
  · rw [secondCoord_of_one_lt h2, tailL1Norm_def]
    simpa using Finset.single_le_sum (f := fun i : Fin d ↦ if i.1 = 0 then 0 else (x i).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨1, h2⟩)
  · rw [secondCoord_of_le_one (le_of_not_gt h2)]; simp

/-- Upper hyper-surface $T$ with the non-strict bound $1 \le x_2 \le \beta + 1$ and
$\sum_{i=1}^{d-1} |x_i| = \beta + 1$. -/
def oddCliqueT (d : ℕ) (hd : 0 < d) (p α β : ℕ) : Finset (Fin d → ℤ) :=
  (intL1Ball 0 (α + 1)).filter fun x ↦
    -(p : ℤ) + 1 ≤ x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ ≤ (p : ℤ) ∧
      1 ≤ secondCoord d x ∧ secondCoord d x ≤ (β : ℤ) + 1 ∧ tailL1Norm x = β + 1

/-- Definitional unfolding of `oddCliqueT`. -/
lemma oddCliqueT_def (d : ℕ) (hd : 0 < d) (p α β : ℕ) :
    oddCliqueT d hd p α β = (intL1Ball 0 (α + 1)).filter fun x ↦
      -(p : ℤ) + 1 ≤ x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ ≤ (p : ℤ) ∧
        1 ≤ secondCoord d x ∧ secondCoord d x ≤ (β : ℤ) + 1 ∧ tailL1Norm x = β + 1 := by rfl

/-- Membership characterization for `oddCliqueT` whenever $p + \beta = \alpha$. -/
lemma mem_oddCliqueT {d : ℕ} (hd : 0 < d) {p α β : ℕ} (hpba : p + β = α) {x : Fin d → ℤ} :
    x ∈ oddCliqueT d hd p α β ↔
      -(p : ℤ) + 1 ≤ x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ ≤ (p : ℤ) ∧
        1 ≤ secondCoord d x ∧ secondCoord d x ≤ (β : ℤ) + 1 ∧ tailL1Norm x = β + 1 := by
  rw [oddCliqueT_def, Finset.mem_filter, mem_intL1Ball, intL1Dist_zero_left,
    intL1Norm_eq_natAbs_add_tailL1Norm hd]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩

/-- Verbatim printed upper hyper-surface $T_{\mathrm{printed}}$ using the strict inequality
$1 \le x_2 < \beta + 1$. -/
def oddCliqueTPrinted (d : ℕ) (hd : 0 < d) (p α β : ℕ) : Finset (Fin d → ℤ) :=
  (intL1Ball 0 (α + 1)).filter fun x ↦
    -(p : ℤ) + 1 ≤ x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ ≤ (p : ℤ) ∧
      1 ≤ secondCoord d x ∧ secondCoord d x < (β : ℤ) + 1 ∧ tailL1Norm x = β + 1

/-- Definitional unfolding of `oddCliqueTPrinted`. -/
lemma oddCliqueTPrinted_def (d : ℕ) (hd : 0 < d) (p α β : ℕ) :
    oddCliqueTPrinted d hd p α β = (intL1Ball 0 (α + 1)).filter fun x ↦
      -(p : ℤ) + 1 ≤ x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ ≤ (p : ℤ) ∧
        1 ≤ secondCoord d x ∧ secondCoord d x < (β : ℤ) + 1 ∧ tailL1Norm x = β + 1 := by rfl

/-- `oddCliqueTPrinted` is contained in the repaired hyper-surface `oddCliqueT`. -/
lemma oddCliqueTPrinted_subset_oddCliqueT (d : ℕ) (hd : 0 < d) (p α β : ℕ) :
    oddCliqueTPrinted d hd p α β ⊆ oddCliqueT d hd p α β := by
  intro x hx
  rw [oddCliqueTPrinted_def, Finset.mem_filter] at hx
  rw [oddCliqueT_def, Finset.mem_filter]
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1.le, hx.2.2.2.2.2⟩

/-- Right hyper-surface $S = \{x \in \mathbb{Z}^d : p + 1 \le x_1 \le \alpha + 1,\ |x_2| \le \beta,\
\|x\|_1 = \alpha + 1\}$. -/
def oddCliqueS (d : ℕ) (hd : 0 < d) (p α β : ℕ) : Finset (Fin d → ℤ) :=
  (intL1Ball 0 (α + 1)).filter fun x ↦
    (p : ℤ) + 1 ≤ x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ ≤ (α : ℤ) + 1 ∧
      (secondCoord d x).natAbs ≤ β ∧ intL1Norm x = α + 1

/-- Definitional unfolding of `oddCliqueS`. -/
lemma oddCliqueS_def (d : ℕ) (hd : 0 < d) (p α β : ℕ) :
    oddCliqueS d hd p α β = (intL1Ball 0 (α + 1)).filter fun x ↦
      (p : ℤ) + 1 ≤ x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ ≤ (α : ℤ) + 1 ∧
        (secondCoord d x).natAbs ≤ β ∧ intL1Norm x = α + 1 := by rfl

/-- Membership characterization for `oddCliqueS`. -/
@[simp, grind =]
lemma mem_oddCliqueS {d : ℕ} (hd : 0 < d) {p α β : ℕ} {x : Fin d → ℤ} :
    x ∈ oddCliqueS d hd p α β ↔
      (p : ℤ) + 1 ≤ x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ ≤ (α : ℤ) + 1 ∧
        (secondCoord d x).natAbs ≤ β ∧ intL1Norm x = α + 1 := by
  rw [oddCliqueS_def, Finset.mem_filter, mem_intL1Ball, intL1Dist_zero_left]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩

/-- Odd-parity displaced clique $C' = C(d, \alpha, \beta) \cup T \cup S$. -/
def oddClique (d : ℕ) (hd : 0 < d) (p k : ℕ) : Finset (Fin d → ℤ) :=
  evenClique d ((k + p) / 2) ((k - p) / 2) ∪
    oddCliqueT d hd p ((k + p) / 2) ((k - p) / 2) ∪
    oddCliqueS d hd p ((k + p) / 2) ((k - p) / 2)

/-- Definitional unfolding of `oddClique`. -/
lemma oddClique_def (d : ℕ) (hd : 0 < d) (p k : ℕ) :
    oddClique d hd p k =
      evenClique d ((k + p) / 2) ((k - p) / 2) ∪
        oddCliqueT d hd p ((k + p) / 2) ((k - p) / 2) ∪
        oddCliqueS d hd p ((k + p) / 2) ((k - p) / 2) := by rfl

/-- Verbatim printed odd-parity clique subset $C(d, \alpha, \beta) \cup T_{\mathrm{printed}} \cup S$
using `oddCliqueTPrinted`. -/
def oddCliquePrinted (d : ℕ) (hd : 0 < d) (p k : ℕ) : Finset (Fin d → ℤ) :=
  evenClique d ((k + p) / 2) ((k - p) / 2) ∪
    oddCliqueTPrinted d hd p ((k + p) / 2) ((k - p) / 2) ∪
    oddCliqueS d hd p ((k + p) / 2) ((k - p) / 2)

/-- Definitional unfolding of `oddCliquePrinted`. -/
lemma oddCliquePrinted_def (d : ℕ) (hd : 0 < d) (p k : ℕ) :
    oddCliquePrinted d hd p k =
      evenClique d ((k + p) / 2) ((k - p) / 2) ∪
        oddCliqueTPrinted d hd p ((k + p) / 2) ((k - p) / 2) ∪
        oddCliqueS d hd p ((k + p) / 2) ((k - p) / 2) := by rfl

private lemma intL1Dist_update_sub_one {d : ℕ} (y : Fin d → ℤ) (i : Fin d) :
    intL1Dist y (Function.update y i (y i - 1)) = 1 := by
  rw [intL1Dist_def, intL1Norm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hzero : ∑ j ∈ Finset.univ.erase i, ((y - Function.update y i (y i - 1)) j).natAbs = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [Function.update_of_ne (Finset.mem_erase.1 hj).1]
  rw [hzero, add_zero, Pi.sub_apply, Function.update_self]
  omega

private lemma step_mem_evenClique_of_mem_oddCliqueT {d : ℕ} (hd : 0 < d) {p α β : ℕ}
    (hpba : p + β = α) {y : Fin d → ℤ} (hy : y ∈ oddCliqueT d hd p α β) :
    ∃ y' ∈ evenClique d α β, intL1Dist y y' = 1 := by
  rw [mem_oddCliqueT hd hpba] at hy
  by_cases h2 : 1 < d
  · have hi₁0 : (⟨1, h2⟩ : Fin d).1 ≠ 0 := by simp
    have hne : (⟨1, h2⟩ : Fin d) ≠ ⟨0, hd⟩ := fun h ↦ hi₁0 (congrArg Fin.val h)
    let y' : Fin d → ℤ := Function.update y ⟨1, h2⟩ (y ⟨1, h2⟩ - 1)
    rw [secondCoord_of_one_lt h2] at hy
    have hupd := tailL1Norm_update_of_ne y hi₁0 (y ⟨1, h2⟩ - 1)
    have htail : tailL1Norm y' = β := by change tailL1Norm (Function.update y ⟨1, h2⟩ _) = β; omega
    refine ⟨y', mem_evenClique.2 ⟨?_, htail.le⟩, intL1Dist_update_sub_one y ⟨1, h2⟩⟩
    rw [intL1Norm_eq_natAbs_add_tailL1Norm hd, htail]
    have hy0 : y' ⟨0, hd⟩ = y ⟨0, hd⟩ := Function.update_of_ne hne.symm _ _
    rw [hy0]
    omega
  · rw [secondCoord_of_le_one (le_of_not_gt h2)] at hy
    omega

private lemma step_mem_evenClique_of_mem_oddCliqueS {d : ℕ} (hd : 0 < d) {p α β : ℕ}
    (hpba : p + β = α) {y : Fin d → ℤ} (hy : y ∈ oddCliqueS d hd p α β) :
    ∃ y' ∈ evenClique d α β, intL1Dist y y' = 1 := by
  rw [mem_oddCliqueS hd] at hy
  let y' : Fin d → ℤ := Function.update y ⟨0, hd⟩ (y ⟨0, hd⟩ - 1)
  have htail : tailL1Norm y' = tailL1Norm y := tailL1Norm_update_zero hd y (y ⟨0, hd⟩ - 1)
  have hy_norm := hy.2.2.2
  rw [intL1Norm_eq_natAbs_add_tailL1Norm hd] at hy_norm
  refine ⟨y', mem_evenClique.2 ⟨?_, ?_⟩, intL1Dist_update_sub_one y ⟨0, hd⟩⟩
  · rw [intL1Norm_eq_natAbs_add_tailL1Norm hd, htail]
    have hy0 : y' ⟨0, hd⟩ = y ⟨0, hd⟩ - 1 := Function.update_self ⟨0, hd⟩ (y ⟨0, hd⟩ - 1) y
    rw [hy0]
    omega
  · rw [htail]; omega

private lemma mem_dispNeighborhood_of_oddCliqueT_oddCliqueT {d : ℕ} (hd : 0 < d) {p k α β : ℕ}
    (hpba : p + β = α) (hab : α + β = k - 1) {x y : Fin d → ℤ}
    (hx : x ∈ oddCliqueT d hd p α β) (hy : y ∈ oddCliqueT d hd p α β) :
    x ∈ dispNeighborhood y (dispAxisVec d hd p) k := by
  wlog hxy : x ⟨0, hd⟩ ≤ y ⟨0, hd⟩
  · rw [mem_dispNeighborhood_comm]
    exact this hd hpba hab hy hx (le_of_not_ge hxy)
  rw [mem_oddCliqueT hd hpba] at hx hy
  by_cases h2 : 1 < d
  · have hi₁0 : (⟨1, h2⟩ : Fin d).1 ≠ 0 := by simp
    rw [secondCoord_of_one_lt h2] at hx hy
    have htail_split : ∀ z : Fin d → ℤ,
        tailL1Norm z = (z ⟨1, h2⟩).natAbs +
          ∑ j ∈ Finset.univ.erase ⟨1, h2⟩, (if j.1 = 0 then 0 else (z j).natAbs) :=
      fun z ↦ by
        rw [tailL1Norm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨1, h2⟩ : Fin d))]
        simp [hi₁0]
    have htailx := htail_split x
    have htaily := htail_split y
    have hrest :
        (∑ j ∈ Finset.univ.erase ⟨1, h2⟩, (if j.1 = 0 then 0 else ((y - x) j).natAbs)) ≤
        (∑ j ∈ Finset.univ.erase ⟨1, h2⟩, (if j.1 = 0 then 0 else (y j).natAbs)) +
        (∑ j ∈ Finset.univ.erase ⟨1, h2⟩, (if j.1 = 0 then 0 else (x j).natAbs)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : j.1 = 0 <;> simp only [hj, ↓reduceIte, add_zero, Pi.sub_apply] <;> omega
    have hdist : intL1Dist (y - dispAxisVec d hd p) x =
        ((y ⟨0, hd⟩ - p) - x ⟨0, hd⟩).natAbs + (y ⟨1, h2⟩ - x ⟨1, h2⟩).natAbs +
        ∑ j ∈ Finset.univ.erase ⟨1, h2⟩, (if j.1 = 0 then 0 else ((y - x) j).natAbs) := by
      rw [intL1Dist_sub_dispAxisVec_eq, htail_split (y - x)]
      simp only [Pi.sub_apply]
      ring
    rw [mem_dispNeighborhood]
    right
    omega
  · rw [secondCoord_of_le_one (le_of_not_gt h2)] at hx
    omega

private lemma mem_dispNeighborhood_of_oddCliqueS_oddCliqueS {d : ℕ} (hd : 0 < d) {p k α β : ℕ}
    (hpba : p + β = α) (hab : α + β = k - 1) {x y : Fin d → ℤ}
    (hx : x ∈ oddCliqueS d hd p α β) (hy : y ∈ oddCliqueS d hd p α β) :
    x ∈ dispNeighborhood y (dispAxisVec d hd p) k := by
  wlog hxy : x ⟨0, hd⟩ ≤ y ⟨0, hd⟩
  · rw [mem_dispNeighborhood_comm]
    exact this hd hpba hab hy hx (le_of_not_ge hxy)
  rw [mem_oddCliqueS hd] at hx hy
  have hnx := hx.2.2.2
  have hny := hy.2.2.2
  rw [intL1Norm_eq_natAbs_add_tailL1Norm hd] at hnx hny
  have htail := tailL1Norm_sub_le x y
  have hdist := intL1Dist_sub_dispAxisVec_eq hd x y p
  rw [mem_dispNeighborhood]
  right
  omega

private lemma mem_dispNeighborhood_of_oddCliqueT_oddCliqueS {d : ℕ} (hd : 0 < d) {p k α β : ℕ}
    (hpba : p + β = α) (hab : α + β = k - 1) {x y : Fin d → ℤ}
    (hx : x ∈ oddCliqueT d hd p α β) (hy : y ∈ oddCliqueS d hd p α β) :
    x ∈ dispNeighborhood y (dispAxisVec d hd p) k := by
  rw [mem_oddCliqueT hd hpba] at hx
  rw [mem_oddCliqueS hd] at hy
  have hny := hy.2.2.2
  rw [intL1Norm_eq_natAbs_add_tailL1Norm hd] at hny
  have htail := tailL1Norm_sub_le x y
  have hdist := intL1Dist_sub_dispAxisVec_eq hd x y p
  rw [mem_dispNeighborhood]
  right
  omega

/-- Odd-parity displaced clique property (with $1 \le x_2 \le \beta + 1$): when $k + p$ is odd and
$p < k$, the set $C' = C(d, \alpha, \beta) \cup T \cup S$ is a distance-$k$ clique for
displacement $p$. -/
theorem oddClique_isClique {d : ℕ} (hd : 0 < d) {p k : ℕ} (hpk : p < k) (hodd : Odd (k + p)) :
    ∀ x ∈ oddClique d hd p k, ∀ y ∈ oddClique d hd p k,
      x ∈ dispNeighborhood y (dispAxisVec d hd p) k := by
  obtain ⟨r, hr⟩ := hodd
  let α : ℕ := (k + p) / 2
  let β : ℕ := (k - p) / 2
  have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le p) hpk
  have hpba : p + β = α := by omega
  have hab : α + β = k - 1 := by omega
  have hCC : ∀ u ∈ evenClique d α β, ∀ v ∈ evenClique d α β,
      u ∈ dispNeighborhood v (dispAxisVec d hd p) (k - 1) :=
    fun u hu v hv ↦ mem_dispNeighborhood_of_mem_evenClique_aux hd hab.le hpba hu hv
  have hlift : ∀ u v y' : Fin d → ℤ,
      u ∈ dispNeighborhood y' (dispAxisVec d hd p) (k - 1) →
      intL1Dist v y' = 1 → u ∈ dispNeighborhood v (dispAxisVec d hd p) k := by
    intro u v y' huy' hvy'
    rw [mem_dispNeighborhood] at huy' ⊢
    rcases huy' with h | h
    · left
      calc
        intL1Dist (v + dispAxisVec d hd p) u
          ≤ intL1Dist (v + dispAxisVec d hd p) (y' + dispAxisVec d hd p) +
              intL1Dist (y' + dispAxisVec d hd p) u := intL1Dist_triangle _ _ _
        _ = intL1Dist v y' + intL1Dist (y' + dispAxisVec d hd p) u := by rw [intL1Dist_add_right]
        _ ≤ 1 + (k - 1) := Nat.add_le_add hvy'.le h
        _ = k := Nat.add_sub_of_le hkpos
    · right
      calc
        intL1Dist (v - dispAxisVec d hd p) u
          ≤ intL1Dist (v - dispAxisVec d hd p) (y' - dispAxisVec d hd p) +
              intL1Dist (y' - dispAxisVec d hd p) u := intL1Dist_triangle _ _ _
        _ = intL1Dist v y' + intL1Dist (y' - dispAxisVec d hd p) u := by
          simp only [intL1Dist_def, sub_sub_sub_cancel_right]
        _ ≤ 1 + (k - 1) := Nat.add_le_add hvy'.le h
        _ = k := Nat.add_sub_of_le hkpos
  intro x hx y hy
  rw [oddClique_def, Finset.mem_union, Finset.mem_union] at hx hy
  rcases hx with (hxC | hxT) | hxS <;> rcases hy with (hyC | hyT) | hyS
  · exact dispNeighborhood_mono y (dispAxisVec d hd p) (Nat.sub_le k 1) (hCC x hxC y hyC)
  · obtain ⟨y', hy'C, hy'd⟩ := step_mem_evenClique_of_mem_oddCliqueT hd hpba hyT
    exact hlift x y y' (hCC x hxC y' hy'C) hy'd
  · obtain ⟨y', hy'C, hy'd⟩ := step_mem_evenClique_of_mem_oddCliqueS hd hpba hyS
    exact hlift x y y' (hCC x hxC y' hy'C) hy'd
  · rw [mem_dispNeighborhood_comm]
    obtain ⟨x', hx'C, hx'd⟩ := step_mem_evenClique_of_mem_oddCliqueT hd hpba hxT
    exact hlift y x x' (hCC y hyC x' hx'C) hx'd
  · exact mem_dispNeighborhood_of_oddCliqueT_oddCliqueT hd hpba hab hxT hyT
  · exact mem_dispNeighborhood_of_oddCliqueT_oddCliqueS hd hpba hab hxT hyS
  · rw [mem_dispNeighborhood_comm]
    obtain ⟨x', hx'C, hx'd⟩ := step_mem_evenClique_of_mem_oddCliqueS hd hpba hxS
    exact hlift y x x' (hCC y hyC x' hx'C) hx'd
  · rw [mem_dispNeighborhood_comm]
    exact mem_dispNeighborhood_of_oddCliqueT_oddCliqueS hd hpba hab hyT hxS
  · exact mem_dispNeighborhood_of_oddCliqueS_oddCliqueS hd hpba hab hxS hyS

/-- The verbatim printed subset `oddCliquePrinted` ($x_2 < \beta + 1$) is also a valid distance-$k$
clique when $p < k$ and $k + p$ is odd (though strictly smaller than `oddClique`). -/
theorem oddCliquePrinted_isClique {d : ℕ} (hd : 0 < d) {p k : ℕ} (hpk : p < k)
    (hodd : Odd (k + p)) :
    ∀ x ∈ oddCliquePrinted d hd p k, ∀ y ∈ oddCliquePrinted d hd p k,
      x ∈ dispNeighborhood y (dispAxisVec d hd p) k := by
  have hsub : oddCliquePrinted d hd p k ⊆ oddClique d hd p k := by
    intro u hu
    rw [oddCliquePrinted_def, Finset.mem_union, Finset.mem_union] at hu
    rw [oddClique_def, Finset.mem_union, Finset.mem_union]
    rcases hu with (huC | huT) | huS
    · exact Or.inl (Or.inl huC)
    · exact Or.inl (Or.inr (oddCliqueTPrinted_subset_oddCliqueT d hd p _ _ huT))
    · exact Or.inr huS
  exact fun x hx y hy ↦ oddClique_isClique hd hpk hodd x (hsub hx) y (hsub hy)

end EvenAndOddCliques

end Papers.arxiv_2106_01275
