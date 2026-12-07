module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Saksida, "Nonlinear Fourier transform
   and probability distributions", arXiv:2108.10158 (v1), https://arxiv.org/abs/2108.10158.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10158.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

/-!
# Discrete Nonlinear Fourier Transforms $\mathcal{F}_N$ and $\mathcal{G}_N$

This module formalizes the two discrete nonlinear Fourier transforms $\mathcal{F}_N$ and
$\mathcal{G}_N$ introduced in Section 2 of Pavle Saksida's *Nonlinear Fourier transform and
probability distributions* (`arXiv:2108.10158`).

## Main declarations

* `Papers.arxiv_2108_10158.discreteL`: discrete AKNS–ZS coefficient matrix
  $L_N(k, n) = u_k E_\delta(-2k, n) J$.
* `Papers.arxiv_2108_10158.discreteFRec`, `discreteF`: discrete nonlinear Fourier transform
  $\mathcal{F}_N[\vec{u}](n)$ defined via the difference initial value problem
  $N(\Phi_N(k + 1, n) - \Phi_N(k, n)) = L_N(k, n) \Phi_N(k, n)$, $\Phi_N(0, n) = I$, together with
  its ordered product formula `discreteF_eq_prod` and discrete Dyson expansion
  `discreteF_eq_one_add_sum_powerset`.
* `Papers.arxiv_2108_10158.altSum`, `discreteDHat`, `discreteF_const`: discrete polytope subsets
  $\widehat{D}_d^{\mathrm{disc}}(l)$ of descending tuples with alternating sum $l$, and the
  constant-vector expansion of $\mathcal{F}_N[\vec{u}_c](n)$.
* `Papers.arxiv_2108_10158.discreteG`: discrete nonlinear transform $\mathcal{G}_N[\vec{u}](n)$
  defined by the descending product of $E_\delta(1, n) R(u_l / N)$, its conjugated and
  trigonometric product expansions `discreteG_eq_prod_conj` and `discreteG_eq_prod_cos_sin`, its
  relation `discreteG_eq_cos_mul_discreteF_tan` to $\mathcal{F}_N$, and its membership
  `discreteG_mem_specialUnitaryGroup` in `Matrix.specialUnitaryGroup (Fin 2) ℂ`.

## Source correspondence

* Section 2 (`\paragraph{Discretization \mathcal{F}_N}`): Definition 1, `Eq. (11)`,
  `Eq. (12)`, and `Eq. (13)`.
* Section 2 (`\paragraph{Discretization \mathcal{G}_N}`): Definition 2, trigonometric product
  formula (`main.tex:597–600`), the tangent-scaled comparison between $\mathcal{G}_N$ and
  $\mathcal{F}_N$, and $SU(2)$ membership.
-/

public section

namespace Papers.arxiv_2108_10158

open Complex Matrix

/-! ### Discrete Coefficient Matrix $L_N(k, n)$ -/

/-- Discrete AKNS–ZS coefficient matrix `L_N(k, n) = u_k • (E_δ(-2k, n) * J)`. -/
@[expose] noncomputable def discreteL (N : ℕ) (u : Fin N → ℝ) (k n : Fin N) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (u k : ℂ) • (E_delta N (-2 * (k : ℝ)) (n : ℝ) * J)

/-- Factorized form `L_N(k, n) = u_k • (E_δ(-2k, n) * J)`. -/
theorem discreteL_eq (N : ℕ) (u : Fin N → ℝ) (k n : Fin N) :
    discreteL N u k n = (u k : ℂ) • (E_delta N (-2 * (k : ℝ)) (n : ℝ) * J) := rfl

/-! ### Discretization $\mathcal{F}_N$ -/

/-- Step-by-step solution `Φ_N(k, n)` of the discrete AKNS–ZS difference initial value problem. -/
@[expose] noncomputable def discreteFRec (N : ℕ) (u : Fin N → ℝ) (n : Fin N) :
    ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | k + 1 =>
    if hk : k < N then
      (1 + ((1 : ℂ) / (N : ℂ)) • discreteL N u ⟨k, hk⟩ n) * discreteFRec N u n k
    else
      discreteFRec N u n k

@[simp]
theorem discreteFRec_zero (N : ℕ) (u : Fin N → ℝ) (n : Fin N) :
    discreteFRec N u n 0 = 1 := rfl

theorem discreteFRec_succ_of_lt {N : ℕ} (u : Fin N → ℝ) (n : Fin N) {k : ℕ} (hk : k < N) :
    discreteFRec N u n (k + 1) =
      (1 + ((1 : ℂ) / (N : ℂ)) • discreteL N u ⟨k, hk⟩ n) * discreteFRec N u n k := by
  simp [discreteFRec, hk]

/-- Discrete nonlinear Fourier transform `\mathcal{F}_N[\vec{u}](n) = Φ_N(N, n)`. -/
@[expose] noncomputable def discreteF (N : ℕ) (u : Fin N → ℝ) (n : Fin N) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  discreteFRec N u n N

/-- Difference equation `N • (Φ_N(k + 1, n) - Φ_N(k, n)) = L_N(k, n) * Φ_N(k, n)` for `k < N`. -/
theorem discreteFRec_diff {N : ℕ} (u : Fin N → ℝ) (n : Fin N) {k : ℕ} (hk : k < N) :
    N • (discreteFRec N u n (k + 1) - discreteFRec N u n k) =
      discreteL N u ⟨k, hk⟩ n * discreteFRec N u n k := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [discreteFRec_succ_of_lt u n hk, add_mul, one_mul, add_sub_cancel_left,
    ← Nat.cast_smul_eq_nsmul ℂ N, smul_mul_assoc, smul_smul, mul_one_div_cancel hN0, one_smul]

/-! ### Descending Prefix Orderings on `Fin N` -/

private lemma E_delta_zero_left (N : ℕ) (n : ℝ) : E_delta N 0 n = 1 := by
  have hadd : E_delta N 0 n = E_delta N 0 n * E_delta N 0 n := by
    simpa using E_delta_add_left N 0 0 n
  have hu : star (E_delta N 0 n) * E_delta N 0 n = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp
      (Matrix.mem_specialUnitaryGroup_iff.mp
        (E_delta_mem_specialUnitaryGroup N 0 n)).1
  calc E_delta N 0 n
      = 1 * E_delta N 0 n := (one_mul _).symm
    _ = (star (E_delta N 0 n) * E_delta N 0 n) * E_delta N 0 n := by rw [hu]
    _ = star (E_delta N 0 n) * (E_delta N 0 n * E_delta N 0 n) := by rw [mul_assoc]
    _ = star (E_delta N 0 n) * E_delta N 0 n := by rw [← hadd]
    _ = 1 := hu

private def prefixFinset (N m : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun k : Fin N ↦ k.1 < m

private lemma prefixFinset_zero (N : ℕ) : prefixFinset N 0 = ∅ := by
  ext k
  simp [prefixFinset]

private lemma prefixFinset_succ {N m : ℕ} (hm : m < N) :
    prefixFinset N (m + 1) = insert ⟨m, hm⟩ (prefixFinset N m) := by
  ext k
  simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]
  omega

private lemma prefixFinset_eq_univ (N : ℕ) : prefixFinset N N = Finset.univ := by
  ext k
  simp [prefixFinset]

private lemma sort_insert_of_gt {α : Type*} [LinearOrder α] (S : Finset α) (a : α)
    (ha : ∀ x ∈ S, x < a) :
    (insert a S).sort (· ≥ ·) = a :: S.sort (· ≥ ·) := by
  have ha_not_mem : a ∉ S := fun h ↦ lt_irrefl a (ha a h)
  have hnodup₁ : ((insert a S).sort (· ≥ ·)).Nodup := Finset.sort_nodup (insert a S) (· ≥ ·)
  have hnodup₂ : (a :: S.sort (· ≥ ·)).Nodup :=
    List.nodup_cons.mpr ⟨by simpa [Finset.mem_sort] using ha_not_mem, Finset.sort_nodup S (· ≥ ·)⟩
  have hperm : List.Perm ((insert a S).sort (· ≥ ·)) (a :: S.sort (· ≥ ·)) := by
    rw [List.perm_ext_iff_of_nodup hnodup₁ hnodup₂]
    intro x
    simp [Finset.mem_sort]
  have hpair₁ : ((insert a S).sort (· ≥ ·)).Pairwise (· ≥ ·) := Finset.pairwise_sort (insert a S) _
  have hpair₂ : (a :: S.sort (· ≥ ·)).Pairwise (· ≥ ·) := by
    refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, Finset.pairwise_sort S _⟩
    exact le_of_lt (ha x ((Finset.mem_sort _).mp hx))
  exact hperm.eq_of_pairwise (fun x y _ _ hxy hyx ↦ le_antisymm hyx hxy) hpair₁ hpair₂

private lemma prefixFinset_sort_succ {N m : ℕ} (hm : m < N) :
    (prefixFinset N (m + 1)).sort (· ≥ ·) = ⟨m, hm⟩ :: (prefixFinset N m).sort (· ≥ ·) := by
  rw [prefixFinset_succ hm]
  apply sort_insert_of_gt
  intro x hx
  simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact Fin.mk_lt_mk.mpr hx

private lemma list_prod_smul {α R M : Type*} [CommRing R] [Ring M] [Algebra R M]
    (xs : List α) (c : α → R) (A : α → M) :
    (xs.map fun x ↦ c x • A x).prod = (xs.map c).prod • (xs.map A).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]

private lemma discreteFRec_eq_prefix_prod {N : ℕ} (u : Fin N → ℝ) (n : Fin N) :
    ∀ {m : ℕ}, m ≤ N →
      discreteFRec N u n m =
        (((prefixFinset N m).sort (· ≥ ·)).map fun k ↦
          1 + ((1 : ℂ) / (N : ℂ)) • discreteL N u k n).prod
  | 0, _ => by simp [prefixFinset_zero]
  | m + 1, hm => by
    have hm' : m < N := Nat.lt_of_succ_le hm
    rw [discreteFRec_succ_of_lt u n hm', prefixFinset_sort_succ hm',
      discreteFRec_eq_prefix_prod u n (Nat.le_of_succ_le hm)]
    simp

/-- Ordered product formula
`\mathcal{F}_N[\vec{u}](n) = \prod_{k = N - 1}^0 (I + (1 / N) L_N(k, n))`. -/
theorem discreteF_eq_prod (N : ℕ) (u : Fin N → ℝ) (n : Fin N) :
    discreteF N u n =
      (((Finset.univ : Finset (Fin N)).sort (· ≥ ·)).map fun k ↦
        1 + ((1 : ℂ) / (N : ℂ)) • discreteL N u k n).prod := by
  simpa [discreteF, prefixFinset_eq_univ] using discreteFRec_eq_prefix_prod u n le_rfl

/-! ### Discrete Dyson Expansion -/

private lemma discreteFRec_eq_sum_powerset {N : ℕ} (u : Fin N → ℝ) (n : Fin N) :
    ∀ {m : ℕ}, m ≤ N →
      discreteFRec N u n m =
        ∑ S ∈ (prefixFinset N m).powerset,
          (((1 : ℂ) / (N : ℂ)) ^ S.card) •
            ((S.sort (· ≥ ·)).map fun k ↦ discreteL N u k n).prod
  | 0, _ => by simp [prefixFinset_zero]
  | m + 1, hm => by
    have hm' : m < N := Nat.lt_of_succ_le hm
    let k₀ : Fin N := ⟨m, hm'⟩
    have hk₀_not_mem : k₀ ∉ prefixFinset N m := by
      simp [prefixFinset, k₀]
    rw [discreteFRec_succ_of_lt u n hm',
      discreteFRec_eq_sum_powerset u n (Nat.le_of_succ_le hm),
      prefixFinset_succ hm', Finset.powerset_insert]
    have hdisj : Disjoint (prefixFinset N m).powerset
        ((prefixFinset N m).powerset.image (insert k₀)) := by
      rw [Finset.disjoint_left]
      intro S hS₁ hS₂
      rcases Finset.mem_image.mp hS₂ with ⟨T, _, rfl⟩
      exact hk₀_not_mem (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self k₀ T))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · have hterm : ∀ S ∈ (prefixFinset N m).powerset,
          (((1 : ℂ) / (N : ℂ)) ^ (insert k₀ S).card) •
              (((insert k₀ S).sort (· ≥ ·)).map fun k ↦ discreteL N u k n).prod =
            (((1 : ℂ) / (N : ℂ)) • discreteL N u k₀ n) *
              ((((1 : ℂ) / (N : ℂ)) ^ S.card) •
                ((S.sort (· ≥ ·)).map fun k ↦ discreteL N u k n).prod) := by
        intro S hS
        have hSsub := Finset.mem_powerset.mp hS
        have hk₀_gt : ∀ x ∈ S, x < k₀ := by
          intro x hx
          have hxm := hSsub hx
          simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hxm
          exact Fin.mk_lt_mk.mpr hxm
        have hk₀S : k₀ ∉ S := fun h ↦ lt_irrefl k₀ (hk₀_gt k₀ h)
        rw [Finset.card_insert_of_notMem hk₀S, sort_insert_of_gt S k₀ hk₀_gt,
          List.map_cons, List.prod_cons, pow_succ', smul_mul_smul_comm]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, add_mul, one_mul, add_comm]
    · intro S₁ hS₁ S₂ hS₂ h_eq
      have h₁ : k₀ ∉ S₁ := fun h ↦ hk₀_not_mem (Finset.mem_powerset.mp hS₁ h)
      have h₂ : k₀ ∉ S₂ := fun h ↦ hk₀_not_mem (Finset.mem_powerset.mp hS₂ h)
      have herase := congrArg (fun T ↦ T.erase k₀) h_eq
      simpa [Finset.erase_insert h₁, Finset.erase_insert h₂] using herase

/-- Discrete Dyson expansion (`Eq. (11)`):
`\mathcal{F}_N[\vec{u}](n) = I + \sum_{d = 1}^N N^{-d} \sum_{|S| = d} \prod_{k \in S} L_N(k, n)`. -/
theorem discreteF_eq_one_add_sum_powerset (N : ℕ) (u : Fin N → ℝ) (n : Fin N) :
    discreteF N u n =
      1 + ∑ d ∈ Finset.Icc 1 N, ((1 : ℂ) / (N : ℂ)) ^ d •
        ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
          ((S.sort (· ≥ ·)).map fun k ↦ discreteL N u k n).prod := by
  have hsum := discreteFRec_eq_sum_powerset u n le_rfl
  rw [prefixFinset_eq_univ] at hsum
  change discreteF N u n = _ at hsum
  rw [hsum]
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Fin N)).powerset, S.card ∈ Finset.Icc 0 N := by
    intro S _
    rw [Finset.mem_Icc]
    exact ⟨Nat.zero_le _, by simpa using S.card_le_univ⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have h0_mem : (0 : ℕ) ∈ Finset.Icc 0 N := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le N⟩
  rw [← Finset.add_sum_erase _ _ h0_mem]
  have hfiber0 :
      ((Finset.univ : Finset (Fin N)).powerset.filter fun S ↦ S.card = 0) = {∅} := by
    ext S
    simp
  have hfirst :
      ∑ S ∈ ((Finset.univ : Finset (Fin N)).powerset.filter fun S ↦ S.card = 0),
        (((1 : ℂ) / (N : ℂ)) ^ S.card) •
          ((S.sort (· ≥ ·)).map fun k ↦ discreteL N u k n).prod = 1 := by
    rw [hfiber0]
    simp
  have herase : (Finset.Icc 0 N).erase 0 = Finset.Icc 1 N := by
    ext d
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  rw [hfirst, herase]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hfilter :
      ((Finset.univ : Finset (Fin N)).powerset.filter fun S ↦ S.card = d) =
        (Finset.univ : Finset (Fin N)).powersetCard d := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [hfilter, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [(Finset.mem_powersetCard.mp hS).2]

/-! ### Constant-Potential Expansion and Discrete Polytopes $\widehat{D}_d^{\mathrm{disc}}(l)$ -/

/-- Alternating sum `x_1 - x_2 + x_3 - ...` of a list of natural numbers. -/
@[expose] def altSum : List ℕ → ℤ
  | [] => 0
  | x :: xs => (x : ℤ) - altSum xs

@[simp]
theorem altSum_nil : altSum [] = 0 := rfl

@[simp]
theorem altSum_cons (x : ℕ) (xs : List ℕ) : altSum (x :: xs) = (x : ℤ) - altSum xs := rfl

private lemma altSum_bounds_of_pairwise_gt :
    ∀ {xs : List ℕ}, xs.Pairwise (· > ·) →
      0 ≤ altSum xs ∧ ∀ a rest, xs = a :: rest → altSum xs ≤ (a : ℤ)
  | [], _ => ⟨le_rfl, by simp⟩
  | [a], _ => ⟨Int.natCast_nonneg a, by intro b rest h; cases h; simp⟩
  | a :: b :: rest, hp => by
    rw [List.pairwise_cons] at hp
    have hab : b < a := hp.1 b (List.mem_cons_self ..)
    obtain ⟨hnonneg, hle⟩ := altSum_bounds_of_pairwise_gt hp.2
    have hle_b : altSum (b :: rest) ≤ (b : ℤ) := hle b rest rfl
    refine ⟨?_, ?_⟩
    · simp only [altSum_cons] at hnonneg hle_b ⊢
      omega
    · intro x tl hx
      cases hx
      simp only [altSum_cons] at hnonneg hle_b ⊢
      omega

private lemma prod_E_delta_mul_J (N : ℕ) (n : Fin N) (xs : List (Fin N)) :
    (xs.map fun k : Fin N ↦ E_delta N (-2 * (k : ℝ)) (n : ℝ) * J).prod =
      E_delta N (-2 * (altSum (xs.map Fin.val) : ℝ)) (n : ℝ) * J ^ xs.length := by
  induction xs with
  | nil => simp [E_delta_zero_left]
  | cons k xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih]
    calc (E_delta N (-2 * (k : ℝ)) (n : ℝ) * J) *
          (E_delta N (-2 * (altSum (xs.map Fin.val) : ℝ)) (n : ℝ) * J ^ xs.length)
        = E_delta N (-2 * (k : ℝ)) (n : ℝ) *
            (J * E_delta N (-2 * (altSum (xs.map Fin.val) : ℝ)) (n : ℝ)) *
            J ^ xs.length := by simp only [mul_assoc]
      _ = E_delta N (-2 * (k : ℝ)) (n : ℝ) *
            E_delta N (-(-2 * (altSum (xs.map Fin.val) : ℝ))) (n : ℝ) *
            (J * J ^ xs.length) := by
          rw [J_mul_E_delta]
          simp only [mul_assoc]
      _ = E_delta N (-2 * (((k : ℕ) : ℤ) - altSum (xs.map Fin.val) : ℝ)) (n : ℝ) *
            J ^ (xs.length + 1) := by
          rw [← E_delta_add_left, ← pow_succ']
          congr 2
          push_cast
          ring
      _ = E_delta N (-2 * (altSum ((k :: xs).map Fin.val) : ℝ)) (n : ℝ) *
            J ^ (xs.length + 1) := by
          simp

/-- Discrete polytope subset `\widehat{D}_d^{\mathrm{disc}}(l)` (`Eq. (13)`): subsets
`S ⊆ Fin N` of cardinality `d` whose descending elements have alternating sum equal to `l`. -/
@[expose] def discreteDHat (N l d : ℕ) : Finset (Finset (Fin N)) :=
  ((Finset.univ : Finset (Fin N)).powersetCard d).filter fun S ↦
    altSum ((S.sort (· ≥ ·)).map Fin.val) = (l : ℤ)

/-- Constant-potential expansion (`Eq. (12)`):
`\mathcal{F}_N[\vec{u}_c](n) = I + \sum_{d = 1}^N (u / N)^d \sum_{l = 0}^{N - 1}
  |\widehat{D}_d^{\mathrm{disc}}(l)| E_\delta(-2l, n) J^d`. -/
theorem discreteF_const (N : ℕ) (u : ℝ) (n : Fin N) :
    discreteF N (fun _ ↦ u) n =
      1 + ∑ d ∈ Finset.Icc 1 N, ((u : ℂ) / (N : ℂ)) ^ d •
        ∑ l : Fin N, ((discreteDHat N l d).card : ℂ) •
          (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J ^ d) := by
  rw [discreteF_eq_one_add_sum_powerset]
  congr 1
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hinner : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      ((S.sort (· ≥ ·)).map fun k ↦ discreteL N (fun _ ↦ u) k n).prod =
        ((u : ℂ) ^ d) •
          (E_delta N (-2 * (altSum ((S.sort (· ≥ ·)).map Fin.val) : ℝ)) (n : ℝ) * J ^ d) := by
    intro S hS
    have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
    have hlen : (S.sort (· ≥ ·)).length = d := by rw [Finset.length_sort, hcard]
    simp only [discreteL]
    rw [list_prod_smul (S.sort (· ≥ ·)) (fun _ ↦ (u : ℂ))
      (fun k : Fin N ↦ E_delta N (-2 * (k : ℝ)) (n : ℝ) * J), prod_E_delta_mul_J, hlen]
    simp [hlen]
  rw [Finset.sum_congr rfl hinner, ← Finset.smul_sum, smul_smul, ← mul_pow,
    one_div_mul_eq_div]
  congr 1
  have halt_lt : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard d,
      0 ≤ altSum ((S.sort (· ≥ ·)).map Fin.val) ∧
        altSum ((S.sort (· ≥ ·)).map Fin.val) < (N : ℤ) := by
    intro S hS
    have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
    have hsorted : (S.sort (· ≥ ·)).Pairwise (· > ·) := by
      have h1 : (S.sort (· ≥ ·)).Pairwise (· ≥ ·) := Finset.pairwise_sort S (· ≥ ·)
      have h2 : (S.sort (· ≥ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≥ ·)
      exact (h1.and h2).imp fun ⟨hge, hne⟩ ↦ lt_of_le_of_ne hge (Ne.symm hne)
    have hmapped_sorted : ((S.sort (· ≥ ·)).map Fin.val).Pairwise (· > ·) :=
      hsorted.map _ fun _ _ hab ↦ hab
    obtain ⟨hnonneg, hhead⟩ := altSum_bounds_of_pairwise_gt hmapped_sorted
    refine ⟨hnonneg, ?_⟩
    cases hxs : S.sort (· ≥ ·) with
    | nil =>
      have hlen := congrArg List.length hxs
      rw [Finset.length_sort, hcard] at hlen
      simp at hlen
      omega
    | cons k₀ rest =>
      rw [hxs] at hhead
      have hk₀_lt : (k₀ : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr k₀.isLt
      have hle_k₀ : altSum (((k₀ :: rest).map Fin.val)) ≤ (k₀ : ℤ) :=
        hhead (k₀ : ℕ) (rest.map Fin.val) rfl
      omega
  let f : Finset (Fin N) → Fin N := fun S ↦
    ⟨if hS : S ∈ (Finset.univ : Finset (Fin N)).powersetCard d then
        (altSum ((S.sort (· ≥ ·)).map Fin.val)).toNat
      else
        (n : ℕ), by
      split_ifs with hS
      · obtain ⟨h0, hN⟩ := halt_lt S hS
        omega
      · exact n.isLt⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hfiber :
      (((Finset.univ : Finset (Fin N)).powersetCard d).filter fun S ↦ f S = l) =
        discreteDHat N (l : ℕ) d := by
    ext S
    simp only [Finset.mem_filter, discreteDHat, and_congr_right_iff, Fin.ext_iff, f]
    intro hS
    split_ifs
    obtain ⟨h0, _⟩ := halt_lt S hS
    constructor
    · intro h
      have h' : ((altSum ((S.sort (· ≥ ·)).map Fin.val)).toNat : ℤ) = (l : ℤ) :=
        congrArg Nat.cast h
      rwa [Int.toNat_of_nonneg h0] at h'
    · intro h
      rw [h, Int.toNat_natCast]
  rw [hfiber]
  have hconst_term : ∀ S ∈ discreteDHat N (l : ℕ) d,
      E_delta N (-2 * (altSum ((S.sort (· ≥ ·)).map Fin.val) : ℝ)) (n : ℝ) * J ^ d =
        E_delta N (-2 * (l : ℝ)) (n : ℝ) * J ^ d := by
    intro S hS
    have hval : altSum ((S.sort (· ≥ ·)).map Fin.val) = ((l : ℕ) : ℤ) :=
      (Finset.mem_filter.mp hS).2
    rw [hval]
    simp
  rw [Finset.sum_congr rfl hconst_term, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]

/-! ### Discretization $\mathcal{G}_N$ and Relation to $\mathcal{F}_N$ -/

/-- Discrete nonlinear transform `\mathcal{G}_N[\vec{u}](n)` (Definition 2), given by the
descending product `\prod_{l = N - 1}^0 (E_\delta(1, n) R(u_l / N))`. -/
@[expose] noncomputable def discreteG (N : ℕ) (u : Fin N → ℝ) (n : Fin N) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (((Finset.univ : Finset (Fin N)).sort (· ≥ ·)).map fun l ↦
    E_delta N 1 (n : ℝ) * R (u l / (N : ℝ))).prod

private lemma discreteG_prefix_eq_E_delta_mul_conj (N : ℕ) (u : Fin N → ℝ) (n : Fin N) :
    ∀ {m : ℕ}, m ≤ N →
      (((prefixFinset N m).sort (· ≥ ·)).map fun l : Fin N ↦
          E_delta N 1 (n : ℝ) * R (u l / (N : ℝ))).prod =
        E_delta N (m : ℝ) (n : ℝ) *
          (((prefixFinset N m).sort (· ≥ ·)).map fun l : Fin N ↦
            E_delta N (-(l : ℝ)) (n : ℝ) * R (u l / (N : ℝ)) * E_delta N (l : ℝ) (n : ℝ)).prod
  | 0, _ => by simp [prefixFinset_zero, E_delta_zero_left]
  | m + 1, hm => by
    have hm' : m < N := Nat.lt_of_succ_le hm
    let l₀ : Fin N := ⟨m, hm'⟩
    rw [prefixFinset_sort_succ hm', List.map_cons, List.prod_cons,
      discreteG_prefix_eq_E_delta_mul_conj N u n (Nat.le_of_succ_le hm),
      List.map_cons, List.prod_cons]
    have hsplit : E_delta N 1 (n : ℝ) =
        E_delta N ((m + 1 : ℕ) : ℝ) (n : ℝ) * E_delta N (-(m : ℝ)) (n : ℝ) := by
      rw [← E_delta_add_left]
      congr 1
      push_cast
      ring
    calc (E_delta N 1 (n : ℝ) * R (u l₀ / (N : ℝ))) *
          (E_delta N (m : ℝ) (n : ℝ) *
            (((prefixFinset N m).sort (· ≥ ·)).map fun l : Fin N ↦
              E_delta N (-(l : ℝ)) (n : ℝ) * R (u l / (N : ℝ)) *
                E_delta N (l : ℝ) (n : ℝ)).prod)
        = (E_delta N ((m + 1 : ℕ) : ℝ) (n : ℝ) * E_delta N (-(m : ℝ)) (n : ℝ) *
            R (u l₀ / (N : ℝ))) *
          (E_delta N (m : ℝ) (n : ℝ) *
            (((prefixFinset N m).sort (· ≥ ·)).map fun l : Fin N ↦
              E_delta N (-(l : ℝ)) (n : ℝ) * R (u l / (N : ℝ)) *
                E_delta N (l : ℝ) (n : ℝ)).prod) := by rw [hsplit]
      _ = E_delta N ((m + 1 : ℕ) : ℝ) (n : ℝ) *
            ((E_delta N (-(l₀ : ℝ)) (n : ℝ) * R (u l₀ / (N : ℝ)) * E_delta N (l₀ : ℝ) (n : ℝ)) *
              (((prefixFinset N m).sort (· ≥ ·)).map fun l : Fin N ↦
                E_delta N (-(l : ℝ)) (n : ℝ) * R (u l / (N : ℝ)) *
                  E_delta N (l : ℝ) (n : ℝ)).prod) := by
          simp only [l₀, mul_assoc]

/-- Conjugated product representation (`main.tex:597–600`):
`\mathcal{G}_N[\vec{u}](n) = E_\delta(N, n) \prod_{l = N - 1}^0 E_\delta(-l, n) R(u_l / N)
  E_\delta(l, n)`. -/
theorem discreteG_eq_prod_conj (N : ℕ) (u : Fin N → ℝ) (n : Fin N) :
    discreteG N u n =
      E_delta N (N : ℝ) (n : ℝ) *
        (((Finset.univ : Finset (Fin N)).sort (· ≥ ·)).map fun l : Fin N ↦
          E_delta N (-(l : ℝ)) (n : ℝ) * R (u l / (N : ℝ)) * E_delta N (l : ℝ) (n : ℝ)).prod := by
  have h := discreteG_prefix_eq_E_delta_mul_conj N u n le_rfl
  rw [prefixFinset_eq_univ] at h
  exact h

private lemma E_delta_neg_mul_R_mul_E_delta (N : ℕ) (θ l n : ℝ) :
    E_delta N (-l) n * R θ * E_delta N l n =
      (Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Real.sin θ : ℂ) • (E_delta N (-2 * l) n * J) := by
  rw [R_eq_cos_add_sin_mul_J, mul_add, add_mul]
  congr 1
  · rw [mul_smul_comm, smul_mul_assoc, mul_one, ← E_delta_add_left, neg_add_cancel,
      E_delta_zero_left]
  · rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    calc E_delta N (-l) n * J * E_delta N l n
        = E_delta N (-l) n * (J * E_delta N l n) := by rw [mul_assoc]
      _ = E_delta N (-l) n * (E_delta N (-l) n * J) := by rw [J_mul_E_delta]
      _ = (E_delta N (-l) n * E_delta N (-l) n) * J := by rw [← mul_assoc]
      _ = E_delta N (-2 * l) n * J := by
          rw [← E_delta_add_left]
          congr 2
          ring

/-- Trigonometric product representation (`main.tex:597–600`):
`\mathcal{G}_N[\vec{u}](n) = E_\delta(N, n) \prod_{l = N - 1}^0 (\cos(u_l / N) I +
  \sin(u_l / N) E_\delta(-2l, n) J)`. -/
theorem discreteG_eq_prod_cos_sin (N : ℕ) (u : Fin N → ℝ) (n : Fin N) :
    discreteG N u n =
      E_delta N (N : ℝ) (n : ℝ) *
        (((Finset.univ : Finset (Fin N)).sort (· ≥ ·)).map fun l : Fin N ↦
          (Real.cos (u l / (N : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            (Real.sin (u l / (N : ℝ)) : ℂ) •
              (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J)).prod := by
  rw [discreteG_eq_prod_conj]
  congr 3
  funext l
  exact E_delta_neg_mul_R_mul_E_delta N (u l / (N : ℝ)) (l : ℝ) (n : ℝ)

/-- Exact relation between `\mathcal{G}_N` and `\mathcal{F}_N` when `\cos(u_l / N) \ne 0`:
`\mathcal{G}_N[\vec{u}](n) = (\prod_{l = 0}^{N - 1} \cos(u_l / N)) E_\delta(N, n)
  \mathcal{F}_N[N \tan(\vec{u} / N)](n)`. -/
theorem discreteG_eq_cos_mul_discreteF_tan (N : ℕ) (u : Fin N → ℝ) (n : Fin N)
    (hcos : ∀ l : Fin N, Real.cos (u l / (N : ℝ)) ≠ 0) :
    discreteG N u n =
      (∏ l : Fin N, (Real.cos (u l / (N : ℝ)) : ℂ)) •
        (E_delta N (N : ℝ) (n : ℝ) *
          discreteF N (fun l ↦ (N : ℝ) * Real.tan (u l / (N : ℝ))) n) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.pos.ne'
  rw [discreteG_eq_prod_cos_sin, discreteF_eq_prod]
  have hfactor :
      (((Finset.univ : Finset (Fin N)).sort (· ≥ ·)).map fun l : Fin N ↦
          (Real.cos (u l / (N : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            (Real.sin (u l / (N : ℝ)) : ℂ) •
              (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J)) =
        (((Finset.univ : Finset (Fin N)).sort (· ≥ ·)).map fun l : Fin N ↦
          (Real.cos (u l / (N : ℝ)) : ℂ) •
            (1 + ((1 : ℂ) / (N : ℂ)) •
              discreteL N (fun j ↦ (N : ℝ) * Real.tan (u j / (N : ℝ))) l n)) := by
    congr 1
    funext l
    rw [discreteL_eq]
    have htan : (Real.cos (u l / (N : ℝ)) : ℂ) * (Real.tan (u l / (N : ℝ)) : ℂ) =
        (Real.sin (u l / (N : ℝ)) : ℂ) := by
      have hr : Real.cos (u l / (N : ℝ)) * Real.tan (u l / (N : ℝ)) = Real.sin (u l / (N : ℝ)) := by
        rw [Real.tan_eq_sin_div_cos, mul_div_cancel₀ _ (hcos l)]
      exact_mod_cast hr
    have hcoeff :
        (Real.cos (u l / (N : ℝ)) : ℂ) •
          (((1 : ℂ) / (N : ℂ)) •
            (((N : ℝ) * Real.tan (u l / (N : ℝ)) : ℝ) : ℂ) •
              (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J)) =
          (Real.sin (u l / (N : ℝ)) : ℂ) • (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J) := by
      rw [smul_smul, smul_smul, mul_assoc]
      congr 1
      rw [Complex.ofReal_mul, Complex.ofReal_natCast]
      calc (Real.cos (u l / (N : ℝ)) : ℂ) *
            ((1 / (N : ℂ)) * ((N : ℂ) * (Real.tan (u l / (N : ℝ)) : ℂ)))
          = ((Real.cos (u l / (N : ℝ)) : ℂ) * (Real.tan (u l / (N : ℝ)) : ℂ)) *
              ((1 / (N : ℂ)) * (N : ℂ)) := by ring
        _ = (Real.sin (u l / (N : ℝ)) : ℂ) * 1 := by
            rw [htan, one_div_mul_cancel hN0]
        _ = (Real.sin (u l / (N : ℝ)) : ℂ) := mul_one _
    calc (Real.cos (u l / (N : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (Real.sin (u l / (N : ℝ)) : ℂ) • (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J)
        = (Real.cos (u l / (N : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            (Real.cos (u l / (N : ℝ)) : ℂ) •
              (((1 : ℂ) / (N : ℂ)) •
                (((N : ℝ) * Real.tan (u l / (N : ℝ)) : ℝ) : ℂ) •
                  (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J)) := by
          rw [hcoeff]
      _ = (Real.cos (u l / (N : ℝ)) : ℂ) •
            (1 + ((1 : ℂ) / (N : ℂ)) •
              (((N : ℝ) * Real.tan (u l / (N : ℝ)) : ℝ) : ℂ) •
                (E_delta N (-2 * (l : ℝ)) (n : ℝ) * J)) := by
          rw [← smul_add]
  rw [hfactor, list_prod_smul]
  have hprod_cos :
      (((Finset.univ : Finset (Fin N)).sort (· ≥ ·)).map fun l ↦
        (Real.cos (u l / (N : ℝ)) : ℂ)).prod =
        ∏ l : Fin N, (Real.cos (u l / (N : ℝ)) : ℂ) := by
    have h := List.prod_toFinset
      (fun l : Fin N ↦ (Real.cos (u l / (N : ℝ)) : ℂ))
      (Finset.sort_nodup (Finset.univ : Finset (Fin N)) (· ≥ ·))
    simpa [Finset.sort_toFinset] using h.symm
  rw [hprod_cos, mul_smul_comm]

/-- Every discrete transform `\mathcal{G}_N[\vec{u}](n)` lies in `SU(2)`. -/
theorem discreteG_mem_specialUnitaryGroup (N : ℕ) (u : Fin N → ℝ) (n : Fin N) :
    discreteG N u n ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  unfold discreteG
  suffices h : ∀ xs : List (Fin N),
      (xs.map fun l ↦ E_delta N 1 (n : ℝ) * R (u l / (N : ℝ))).prod ∈
        Matrix.specialUnitaryGroup (Fin 2) ℂ from h _
  intro xs
  induction xs with
  | nil =>
    simp
  | cons l xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (Matrix.specialUnitaryGroup (Fin 2) ℂ).mul_mem
      ((Matrix.specialUnitaryGroup (Fin 2) ℂ).mul_mem
        (E_delta_mem_specialUnitaryGroup N 1 (n : ℝ))
        (R_mem_specialUnitaryGroup (u l / (N : ℝ))))
      ih

end Papers.arxiv_2108_10158
