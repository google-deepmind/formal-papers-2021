module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changgui Zhang, "On the positive powers of
   $q$-analogs of Euler series", arXiv:2107.03536 (v1), https://arxiv.org/abs/2107.03536.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QDifference.Operator
public import Papers.arxiv_2107_03536.LagrangeIdentity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Linear $q$-Difference Operators for Powers of First-Order Solutions

Formalization of Section 2 and Section 3 of Changgui
Zhang, *On the positive powers of $q$-analogs of Euler series* (`arXiv:2107.03536v1`):

1. **Auxiliary series sequence (`PSeq`) and distinctness (`PSeq_injective`)**: the sequence
   $P_0 = 0$, $P_n = \sum_{k=0}^{n-1} (-x \sigma_q)^k P$, its leading-order congruence
   $P_{n+\ell} - P_n \equiv (-1)^n c q^{n\nu + n(n-1)/2} x^{\nu+n} \pmod{x^{\nu+n+1}}$, and
   pairwise distinctness $P_m \ne P_n$ for $m \ne n$ (Eq. (2.2)).
2. **Iterated $n$-th order $q$-difference operators (`iteratedQDiffOp`)**: the recursive family
   $L_{n,k}^P$ (Eq. (2.3)–(2.5)).
3. **Partial-fraction expansion (`iteratedQDiffOp_apply_pow`)**: Lemma 2.1 (Eq. (2.8)–(2.9))
   expressing $L_{n,k}^P(f^n)$ in terms of $A_{k;j} = \prod_{\ell \ne j}(P_j - P_\ell)$.
4. **Main theorem (`iteratedQDiffOp_apply_pow_top`)**: Theorem 2.1 (Eq. (2.6)–(2.7)) showing
   $L_{n,n}^P(f^n) = (-1)^{n(n-1)/2}$ whenever $(x \sigma_q + 1) f = P$ ($P \ne 0$, $n \ge 1$).

## Main declarations

* `Papers.arxiv_2107_03536.negXRescale`, `Papers.arxiv_2107_03536.PSeq`,
  `Papers.arxiv_2107_03536.PSeq_injective`, `Papers.arxiv_2107_03536.PSeq_ne_zero`:
  auxiliary series sequence, distinctness, and nonvanishing.
* `Papers.arxiv_2107_03536.iteratedQDiffOp`: the $q$-difference operator family $L_{n,k}^P$.
* `Papers.arxiv_2107_03536.denomProd`: denominator products $A_{k;j}$.
* `Papers.arxiv_2107_03536.iteratedQDiffOp_apply_pow`: Lemma 2.1 (Eq. (2.9)).
* `Papers.arxiv_2107_03536.iteratedQDiffOp_apply_pow_top`: Theorem 2.1 (Eq. (2.7)).

## Source correspondence

* `main.tex` (`arXiv:2107.03536v1`):
  - Eq. (2.1), Eq. (2.2): `PSeq`, `PSeq_injective`.
  - Eq. (2.3)–(2.5): `iteratedQDiffOp`.
  - Lemma 2.1, Eq. (2.8), Eq. (2.9): `denomProd`,
    `iteratedQDiffOp_apply_pow`.
  - Theorem 2.1, Eq. (2.6), Eq. (2.7):
    `iteratedQDiffOp_apply_pow_top`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_03536

open Finset HahnSeries LaurentSeries QDifference TauCeti

section AuxiliarySequence

variable {R : Type*} [CommRing R]

/-- The skew-rescaling operator $(-x \sigma_q)(f) = -x \, f(q x)$ on formal Laurent series
$R\llparenthesis X\rrparenthesis$. -/
noncomputable def negXRescale (q : Rˣ) (f : R⸨X⸩) : R⸨X⸩ :=
  single (1 : ℤ) (-1 : R) * TauCeti.LaurentSeries.rescale q f

theorem negXRescale_def (q : Rˣ) (f : R⸨X⸩) :
    negXRescale q f = single (1 : ℤ) (-1 : R) * TauCeti.LaurentSeries.rescale q f := by
  rfl

private lemma tri_nat_add (k : ℕ) : k + k * (k - 1) / 2 = (k + 1) * k / 2 := by
  have h : (k + 1) * k = 2 * k + k * (k - 1) := by
    cases k with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring
  omega

/-- Closed-form iteration $(-x \sigma_q)^k P = (-1)^k q^{k(k-1)/2} x^k \sigma_q^k(P)$. -/
theorem negXRescale_iterate (q : Rˣ) (k : ℕ) (P : R⸨X⸩) :
    ((negXRescale q)^[k]) P =
      single (k : ℤ) ((-1 : R) ^ k * ((q ^ (k * (k - 1) / 2) : Rˣ) : R)) *
        TauCeti.LaurentSeries.rescale (q ^ k) P := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hiter :
        TauCeti.LaurentSeries.rescale q (TauCeti.LaurentSeries.rescale (q ^ k) P) =
          TauCeti.LaurentSeries.rescale (q ^ (k + 1)) P := by
      rw [← TauCeti.LaurentSeries.rescale_iterate q (k + 1) P,
        Function.iterate_succ_apply', TauCeti.LaurentSeries.rescale_iterate]
    rw [Function.iterate_succ_apply', ih, negXRescale_def, map_mul,
      TauCeti.LaurentSeries.rescale_single, hiter, ← mul_assoc, HahnSeries.single_mul_single]
    congr 1
    rw [Nat.cast_succ, add_comm (1 : ℤ)]
    congr 1
    rw [Nat.add_sub_cancel, ← tri_nat_add k, zpow_natCast, pow_add q k, Units.val_mul, pow_succ]
    ring

/-- Auxiliary sequence $P_0 = 0$, $P_n = \sum_{k=0}^{n-1} (-x \sigma_q)^k P$. -/
noncomputable def PSeq (q : Rˣ) (P : R⸨X⸩) (n : ℕ) : R⸨X⸩ :=
  ∑ k ∈ range n, ((negXRescale q)^[k]) P

theorem PSeq_def (q : Rˣ) (P : R⸨X⸩) (n : ℕ) :
    PSeq q P n = ∑ k ∈ range n, ((negXRescale q)^[k]) P := by
  rfl

@[simp]
theorem PSeq_zero (q : Rˣ) (P : R⸨X⸩) : PSeq q P 0 = 0 := by
  simp [PSeq_def]

@[simp]
theorem PSeq_one (q : Rˣ) (P : R⸨X⸩) : PSeq q P 1 = P := by
  simp [PSeq_def]

theorem PSeq_succ (q : Rˣ) (P : R⸨X⸩) (n : ℕ) :
    PSeq q P (n + 1) = PSeq q P n + ((negXRescale q)^[n]) P := by
  rw [PSeq_def, PSeq_def, sum_range_succ]

/-- One-step recurrence $x \sigma_q(P_j) = P - P_{j+1}$ for the auxiliary sequence $P_j$. -/
theorem single_one_mul_rescale_PSeq (q : Rˣ) (P : R⸨X⸩) (j : ℕ) :
    single (1 : ℤ) (1 : R) * TauCeti.LaurentSeries.rescale q (PSeq q P j) =
      P - PSeq q P (j + 1) := by
  have hstep : PSeq q P (j + 1) =
      P - single (1 : ℤ) (1 : R) * TauCeti.LaurentSeries.rescale q (PSeq q P j) := by
    simp only [PSeq_def, sum_range_succ', Function.iterate_zero_apply, negXRescale_def,
      Finset.mul_sum, map_sum, Function.iterate_succ_apply']
    rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← neg_mul, single_neg]
  rw [hstep, sub_sub_cancel]

/-- Leading-term coefficient of $P_{n+\ell} - P_n$ at exponent $\nu_0(P) + n$ for $\ell \ge 1$. -/
theorem coeff_PSeq_add_sub_PSeq [IsDomain R] (q : Rˣ) (P : R⸨X⸩) (n : ℕ)
    {l : ℕ} (hl : 0 < l) :
    (PSeq q P (n + l) - PSeq q P n).coeff (P.order + (n : ℤ)) =
      (-1 : R) ^ n * ((q ^ (n * (n - 1) / 2) : Rˣ) : R) *
        (((q ^ n : Rˣ) ^ P.order : Rˣ) : R) * P.coeff P.order := by
  have hdiff : PSeq q P (n + l) - PSeq q P n =
      ∑ k ∈ Ico n (n + l), ((negXRescale q)^[k]) P := by
    rw [PSeq_def, PSeq_def, ← sum_Ico_eq_sub _ (Nat.le_add_right n l)]
  rw [hdiff, HahnSeries.coeff_sum, ← Finset.add_sum_erase _ _ (left_mem_Ico.mpr (by omega))]
  have hother :
      ∑ k ∈ (Ico n (n + l)).erase n, (((negXRescale q)^[k]) P).coeff (P.order + n) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    obtain ⟨hkne, hkmem⟩ := mem_erase.mp hk
    have hgt : n < k := Nat.lt_of_le_of_ne (mem_Ico.mp hkmem).1 hkne.symm
    rw [negXRescale_iterate, HahnSeries.coeff_single_mul, mul_eq_zero]
    right
    refine HahnSeries.coeff_eq_zero_of_lt_order ?_
    rw [TauCeti.LaurentSeries.order_rescale (R := R)]
    omega
  rw [hother, add_zero, negXRescale_iterate, HahnSeries.coeff_single_mul,
    add_sub_cancel_right, TauCeti.LaurentSeries.coeff_rescale]
  ring

/-- Pairwise distinctness of $P_n$: over an integral domain, for $P \ne 0$, the map
$n \mapsto P_n$ is injective. -/
theorem PSeq_injective [IsDomain R] (q : Rˣ) {P : R⸨X⸩} (hP : P ≠ 0) :
    Function.Injective (PSeq q P) := by
  intro m n hmn
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exfalso
    have hl : 0 < n - m := Nat.sub_pos_of_lt hlt
    have hsub : PSeq q P (m + (n - m)) - PSeq q P m = 0 := by
      rw [Nat.add_sub_cancel' hlt.le, hmn, sub_self]
    have hc := coeff_PSeq_add_sub_PSeq q P m hl
    rw [hsub, HahnSeries.coeff_zero] at hc
    have hnz : (-1 : R) ^ m * ((q ^ (m * (m - 1) / 2) : Rˣ) : R) *
        (((q ^ m : Rˣ) ^ P.order : Rˣ) : R) * P.coeff P.order ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
      · exact pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)
      · exact Units.ne_zero _
      · exact Units.ne_zero _
      · exact HahnSeries.coeff_order_eq_zero.not.mpr hP
    exact hnz hc.symm
  · rfl
  · exfalso
    have hl : 0 < m - n := Nat.sub_pos_of_lt hgt
    have hsub : PSeq q P (n + (m - n)) - PSeq q P n = 0 := by
      rw [Nat.add_sub_cancel' hgt.le, hmn, sub_self]
    have hc := coeff_PSeq_add_sub_PSeq q P n hl
    rw [hsub, HahnSeries.coeff_zero] at hc
    have hnz : (-1 : R) ^ n * ((q ^ (n * (n - 1) / 2) : Rˣ) : R) *
        (((q ^ n : Rˣ) ^ P.order : Rˣ) : R) * P.coeff P.order ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
      · exact pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)
      · exact Units.ne_zero _
      · exact Units.ne_zero _
      · exact HahnSeries.coeff_order_eq_zero.not.mpr hP
    exact hnz hc.symm

/-- For $P \ne 0$ and $n \ge 1$, the auxiliary series $P_n$ is nonzero. -/
theorem PSeq_ne_zero [IsDomain R] (q : Rˣ) {P : R⸨X⸩} (hP : P ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    PSeq q P n ≠ 0 := by
  intro hz
  have hinj := PSeq_injective q hP (hz.trans (PSeq_zero q P).symm)
  omega

end AuxiliarySequence

section IteratedOperators

variable {K : Type*} [Field K]

/-- Iterated $q$-difference operator family $L_{n,k}^P$: $L_{n,0}^P = 1$ and
$$L_{n,k+1}^P = \frac{1}{P_{k+1}}\left(x^{n-k}\sigma_q - (-1)^{n-k}\right) L_{n,k}^P.$$ -/
noncomputable def iteratedQDiffOp (q : Kˣ) (P : K⸨X⸩) (n : ℕ) : ℕ → LaurentOp K q
  | 0 => 1
  | k + 1 =>
    (OreExtension.C (PSeq q P (k + 1))⁻¹ : LaurentOp K q) *
      ((OreExtension.C (single ((n : ℤ) - (k : ℤ)) (1 : K)) : LaurentOp K q) * OreExtension.X -
        (OreExtension.C (algebraMap K K⸨X⸩ ((-1 : K) ^ (n - k))) : LaurentOp K q)) *
      iteratedQDiffOp q P n k

@[simp]
theorem iteratedQDiffOp_zero (q : Kˣ) (P : K⸨X⸩) (n : ℕ) :
    iteratedQDiffOp q P n 0 = 1 := by
  rfl

theorem iteratedQDiffOp_succ (q : Kˣ) (P : K⸨X⸩) (n k : ℕ) :
    iteratedQDiffOp q P n (k + 1) =
      (OreExtension.C (PSeq q P (k + 1))⁻¹ : LaurentOp K q) *
        ((OreExtension.C (single ((n : ℤ) - (k : ℤ)) (1 : K)) : LaurentOp K q) * OreExtension.X -
          (OreExtension.C (algebraMap K K⸨X⸩ ((-1 : K) ^ (n - k))) : LaurentOp K q)) *
        iteratedQDiffOp q P n k := by
  rfl

theorem iteratedQDiffOp_one (q : Kˣ) (P : K⸨X⸩) (n : ℕ) :
    iteratedQDiffOp q P n 1 =
      (OreExtension.C P⁻¹ : LaurentOp K q) *
        ((OreExtension.C (single (n : ℤ) (1 : K)) : LaurentOp K q) * OreExtension.X -
          (OreExtension.C (algebraMap K K⸨X⸩ ((-1 : K) ^ n)) : LaurentOp K q)) := by
  simp [iteratedQDiffOp_succ]

/-- Denominator products $A_{k;j} = \prod_{\ell \ne j,\, 0 \le \ell \le k}(P_j - P_\ell)$. -/
noncomputable def denomProd (q : Kˣ) (P : K⸨X⸩) (k : ℕ) (j : Fin (k + 1)) : K⸨X⸩ :=
  nodeProd (fun i : Fin (k + 1) ↦ PSeq q P (i : ℕ)) j

theorem denomProd_def (q : Kˣ) (P : K⸨X⸩) (k : ℕ) (j : Fin (k + 1)) :
    denomProd q P k j = nodeProd (fun i : Fin (k + 1) ↦ PSeq q P (i : ℕ)) j := by
  rfl

theorem denomProd_ne_zero (q : Kˣ) {P : K⸨X⸩} (hP : P ≠ 0) (k : ℕ) (j : Fin (k + 1)) :
    denomProd q P k j ≠ 0 :=
  nodeProd_ne_zero ((PSeq_injective q hP).comp Fin.val_injective) j

@[simp]
theorem denomProd_zero (q : Kˣ) (P : K⸨X⸩) (j : Fin 1) : denomProd q P 0 j = 1 :=
  nodeProd_zero _ j

theorem denomProd_one_zero (q : Kˣ) (P : K⸨X⸩) : denomProd q P 1 0 = -P := by
  have herase : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [denomProd_def, nodeProd_def, herase, prod_singleton]
  simp

theorem denomProd_one_one (q : Kˣ) (P : K⸨X⸩) : denomProd q P 1 1 = P := by
  have herase : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [denomProd_def, nodeProd_def, herase, prod_singleton]
  simp

private lemma map_succEmb_univ (k : ℕ) :
    (univ : Finset (Fin (k + 1))).map (Fin.succAboveEmb (0 : Fin (k + 2))) =
      (univ : Finset (Fin (k + 2))).erase 0 := by
  ext x
  simp only [mem_map, mem_univ, Fin.succAboveEmb_apply, true_and, mem_erase, and_true]
  exact Fin.exists_succAbove_eq_iff

private lemma single_pow_mul_rescale_denomProd (q : Kˣ) {P : K⸨X⸩} (hP : P ≠ 0) (k : ℕ)
    (j : Fin (k + 1)) :
    single (k : ℤ) (1 : K) * TauCeti.LaurentSeries.rescale q (denomProd q P k j) =
      ((-1 : K) ^ k • (PSeq q P ((j : ℕ) + 1))⁻¹) * denomProd q P (k + 1) j.succ := by
  have hprod_lhs :
      single (k : ℤ) (1 : K) * TauCeti.LaurentSeries.rescale q (denomProd q P k j) =
        ∏ l ∈ (univ : Finset (Fin (k + 1))).erase j,
          (single (1 : ℤ) (1 : K) *
            TauCeti.LaurentSeries.rescale q (PSeq q P (j : ℕ) - PSeq q P (l : ℕ))) := by
    rw [denomProd_def, nodeProd_def, map_prod]
    have hcard : ((univ : Finset (Fin (k + 1))).erase j).card = k := by
      simp [card_erase_of_mem (mem_univ j)]
    have hsingle_pow : single (k : ℤ) (1 : K) =
        ∏ _ ∈ (univ : Finset (Fin (k + 1))).erase j, single (1 : ℤ) (1 : K) := by
      rw [prod_const, hcard, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]
    rw [hsingle_pow, ← prod_mul_distrib]
  have hfactor (l : Fin (k + 1)) :
      single (1 : ℤ) (1 : K) *
        TauCeti.LaurentSeries.rescale q (PSeq q P (j : ℕ) - PSeq q P (l : ℕ)) =
      -(PSeq q P ((j : ℕ) + 1) - PSeq q P ((l : ℕ) + 1)) := by
    rw [map_sub, mul_sub, single_one_mul_rescale_PSeq, single_one_mul_rescale_PSeq]
    ring
  rw [hprod_lhs]
  simp_rw [hfactor, prod_neg]
  have hcard : ((univ : Finset (Fin (k + 1))).erase j).card = k := by
    simp [card_erase_of_mem (mem_univ j)]
  rw [hcard]
  have h0_mem : (0 : Fin (k + 2)) ∈ (univ : Finset (Fin (k + 2))).erase j.succ :=
    mem_erase.mpr ⟨(Fin.succ_ne_zero j).symm, mem_univ 0⟩
  have hrhs_split :
      denomProd q P (k + 1) j.succ =
        PSeq q P ((j : ℕ) + 1) *
          ∏ l ∈ (univ : Finset (Fin (k + 1))).erase j,
            (PSeq q P ((j : ℕ) + 1) - PSeq q P ((l : ℕ) + 1)) := by
    rw [denomProd_def, nodeProd_def, ← mul_prod_erase _ _ h0_mem]
    simp only [Fin.val_succ, Fin.val_zero, PSeq_zero, sub_zero]
    congr 1
    have herase :
        ((univ : Finset (Fin (k + 2))).erase j.succ).erase 0 =
          ((univ : Finset (Fin (k + 1))).erase j).map (Fin.succAboveEmb (0 : Fin (k + 2))) := by
      rw [Finset.erase_right_comm, ← map_succEmb_univ k]
      ext x
      simp only [mem_erase, mem_map, mem_univ, Fin.succAboveEmb_apply, true_and]
      constructor
      · rintro ⟨hxne, m, rfl⟩
        exact ⟨m, ⟨fun hmj ↦ hxne (congrArg _ hmj), trivial⟩, rfl⟩
      · rintro ⟨m, ⟨hmj, _⟩, rfl⟩
        exact ⟨fun h ↦ hmj (Fin.succAbove_right_injective h), m, rfl⟩
    rw [herase, Finset.prod_map]
    rfl
  have hP_j1 : PSeq q P ((j : ℕ) + 1) ≠ 0 := PSeq_ne_zero q hP (Nat.succ_pos _)
  rw [hrhs_split, smul_mul_assoc, ← mul_assoc, mul_comm _ (PSeq q P _), mul_assoc,
    ← mul_assoc (PSeq q P _), mul_inv_cancel₀ hP_j1, one_mul,
    ← (algebraMap K K⸨X⸩).map_one, ← (algebraMap K K⸨X⸩).map_neg,
    ← (algebraMap K K⸨X⸩).map_pow, TauCeti.laurentSeries_algebraMap_mul_eq_smul]

private lemma denomProd_succ_succ (q : Kˣ) (P : K⸨X⸩) (k : ℕ) (j : Fin k) :
    denomProd q P (k + 1) j.castSucc.succ =
      (PSeq q P ((j : ℕ) + 1) - PSeq q P (k + 1)) * denomProd q P k j.succ := by
  rw [denomProd_def, nodeProd_def, denomProd_def, nodeProd_def]
  have hlast_mem : Fin.last (k + 1) ∈ (univ : Finset (Fin (k + 2))).erase j.castSucc.succ := by
    refine mem_erase.mpr ⟨fun h ↦ ?_, mem_univ _⟩
    have hval := congrArg Fin.val h
    simp only [Fin.val_last, Fin.val_succ, Fin.val_castSucc] at hval
    omega
  rw [← mul_prod_erase _ _ hlast_mem]
  simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  congr 1
  have herase :
      ((univ : Finset (Fin (k + 2))).erase j.castSucc.succ).erase (Fin.last (k + 1)) =
        ((univ : Finset (Fin (k + 1))).erase j.succ).map (Fin.castSuccEmb (n := k + 1)) := by
    rw [Finset.erase_right_comm]
    ext x
    simp only [mem_erase, mem_map, mem_univ, Fin.castSuccEmb_apply]
    constructor
    · rintro ⟨hx_j, hx_last, _⟩
      refine ⟨x.castPred hx_last, ⟨fun h ↦ hx_j ?_, trivial⟩, Fin.castSucc_castPred x hx_last⟩
      have h1 := congrArg Fin.castSucc h
      rwa [Fin.castSucc_castPred x hx_last] at h1
    · rintro ⟨m, ⟨hm_j, _⟩, rfl⟩
      exact ⟨fun h ↦ hm_j (Fin.castSucc_injective _ h), Fin.castSucc_ne_last m, trivial⟩
  rw [herase, Finset.prod_map]
  rfl

private lemma denomProd_succ_zero (q : Kˣ) (P : K⸨X⸩) (k : ℕ) :
    denomProd q P (k + 1) 0 = -PSeq q P (k + 1) * denomProd q P k 0 := by
  rw [denomProd_def, nodeProd_def, denomProd_def, nodeProd_def]
  have hlast_mem : Fin.last (k + 1) ∈ (univ : Finset (Fin (k + 2))).erase 0 := by
    refine mem_erase.mpr ⟨fun h ↦ ?_, mem_univ _⟩
    have hval := congrArg Fin.val h
    simp at hval
  rw [← mul_prod_erase _ _ hlast_mem]
  simp only [Fin.val_zero, PSeq_zero, Fin.val_last, zero_sub]
  congr 1
  have herase :
      ((univ : Finset (Fin (k + 2))).erase 0).erase (Fin.last (k + 1)) =
        ((univ : Finset (Fin (k + 1))).erase 0).map (Fin.castSuccEmb (n := k + 1)) := by
    rw [Finset.erase_right_comm]
    ext x
    simp only [mem_erase, mem_map, mem_univ, Fin.castSuccEmb_apply]
    constructor
    · rintro ⟨hx0, hx_last, _⟩
      refine ⟨x.castPred hx_last, ⟨fun h ↦ hx0 ?_, trivial⟩, Fin.castSucc_castPred x hx_last⟩
      have h1 := congrArg Fin.castSucc h
      rwa [Fin.castSucc_castPred x hx_last, Fin.castSucc_zero] at h1
    · rintro ⟨m, ⟨hm0, _⟩, rfl⟩
      refine ⟨fun h ↦ hm0 ?_, Fin.castSucc_ne_last m, trivial⟩
      apply Fin.castSucc_injective (k + 1)
      simpa using h
  rw [herase, Finset.prod_map]
  rfl

private lemma sign_exp_succ (n k : ℕ) (hk : k + 1 ≤ n) :
    (-1 : K) ^ ((k + 1) * (2 * n - (k + 1) + 1) / 2) =
      (-1 : K) ^ (n - k) * (-1 : K) ^ (k * (2 * n - k + 1) / 2) := by
  have hquad : (k + 1) * (2 * n - (k + 1) + 1) = 2 * (n - k) + k * (2 * n - k + 1) := by
    zify [show k ≤ n by omega, show k + 1 ≤ n by omega, show k + 1 ≤ 2 * n by omega,
      show k ≤ 2 * n by omega]
    ring
  have hid : (k + 1) * (2 * n - (k + 1) + 1) / 2 = (n - k) + k * (2 * n - k + 1) / 2 := by
    omega
  rw [hid, pow_add]

/-- Partial-fraction expansion of $L_{n,k}^P(f^n)$: for $1 \le k \le n$, $P \ne 0$, and
$(x \sigma_q + 1) f = P$,
$$L_{n,k}^P(f^n) = (-1)^{k(2n-k+1)/2} \sum_{j=0}^k \frac{1}{A_{k;j}}(f - P_j)^n.$$ -/
theorem iteratedQDiffOp_apply_pow (q : Kˣ) {P f : K⸨X⸩} (hP : P ≠ 0)
    (hf : single (1 : ℤ) (1 : K) * TauCeti.LaurentSeries.rescale q f + f = P)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    apply q (iteratedQDiffOp q P n k) (f ^ n) =
      ((-1 : K) ^ (k * (2 * n - k + 1) / 2)) •
        ∑ j : Fin (k + 1), (denomProd q P k j)⁻¹ * (f - PSeq q P (j : ℕ)) ^ n := by
  have hsingle_pow (m : ℕ) (g : K⸨X⸩) :
      single (m : ℤ) (1 : K) * TauCeti.LaurentSeries.rescale q (g ^ n) =
        (single (1 : ℤ) (1 : K) * TauCeti.LaurentSeries.rescale q g) ^ n *
          single ((m : ℤ) - (n : ℤ)) (1 : K) := by
    rw [map_pow, mul_pow, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow,
      mul_right_comm, HahnSeries.single_mul_single, one_mul]
    congr 1
    refine congrArg (fun e : ℤ ↦ single e (1 : K)) ?_
    ring
  have hstep_f (j : ℕ) :
      single (1 : ℤ) (1 : K) * TauCeti.LaurentSeries.rescale q (f - PSeq q P j) =
        -(f - PSeq q P (j + 1)) := by
    rw [map_sub, mul_sub, single_one_mul_rescale_PSeq]
    have hxf : single (1 : ℤ) (1 : K) * TauCeti.LaurentSeries.rescale q f = P - f :=
      eq_sub_of_add_eq hf
    rw [hxf]
    ring
  have hres_smul (a : K) (x : K⸨X⸩) :
      TauCeti.LaurentSeries.rescale q (a • x) = a • TauCeti.LaurentSeries.rescale q x := by
    rw [← TauCeti.laurentSeries_algebraMap_mul_eq_smul, map_mul, AlgEquiv.commutes,
      TauCeti.laurentSeries_algebraMap_mul_eq_smul]
  induction k, hk1 using Nat.le_induction with
  | base =>
    rw [iteratedQDiffOp_one, apply_mul, apply_C, apply_C_mul_X_sub]
    have hs1 : single (1 : ℤ) (1 : K) * TauCeti.LaurentSeries.rescale q f = P - f :=
      eq_sub_of_add_eq hf
    have hpow_n : single (n : ℤ) (1 : K) * TauCeti.LaurentSeries.rescale q (f ^ n) =
        (P - f) ^ n := by
      have h1 := hsingle_pow n f
      rw [hs1, sub_self, HahnSeries.single_zero_one, mul_one] at h1
      exact h1
    have hPf : (P - f) ^ n = (-1 : K) ^ n • (f - P) ^ n := by
      have hsub : P - f = algebraMap K K⸨X⸩ (-1 : K) * (f - P) := by
        rw [(algebraMap K K⸨X⸩).map_neg, (algebraMap K K⸨X⸩).map_one]
        ring
      rw [hsub, mul_pow, ← (algebraMap K K⸨X⸩).map_pow,
        TauCeti.laurentSeries_algebraMap_mul_eq_smul]
    rw [hpow_n, hPf, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, PSeq_zero, PSeq_one,
      denomProd_one_zero, denomProd_one_one, sub_zero,
      TauCeti.laurentSeries_algebraMap_mul_eq_smul]
    have hsign1 : 1 * (2 * n - 1 + 1) / 2 = n := by omega
    rw [hsign1, inv_neg, neg_mul, ← smul_sub, mul_smul_comm]
    congr 1
    ring
  | succ k hk1 ih =>
    have hkn' : k ≤ n := Nat.le_of_succ_le hkn
    have hP_k1 : PSeq q P (k + 1) ≠ 0 := PSeq_ne_zero q hP (Nat.succ_pos k)
    rw [iteratedQDiffOp_succ, apply_mul, apply_mul, apply_C, apply_C_mul_X_sub, ih hkn',
      hres_smul, mul_smul_comm, mul_smul_comm, ← smul_sub, mul_smul_comm,
      sign_exp_succ n k hkn, mul_comm ((-1 : K) ^ (n - k)), mul_smul]
    congr 1
    have hinner :
        single ((n : ℤ) - (k : ℤ)) (1 : K) *
            TauCeti.LaurentSeries.rescale q
              (∑ j : Fin (k + 1), (denomProd q P k j)⁻¹ * (f - PSeq q P (j : ℕ)) ^ n) -
          algebraMap K K⸨X⸩ ((-1 : K) ^ (n - k)) *
            ∑ j : Fin (k + 1), (denomProd q P k j)⁻¹ * (f - PSeq q P (j : ℕ)) ^ n =
        PSeq q P (k + 1) *
          (((-1 : K) ^ (n - k)) •
            ∑ j : Fin (k + 2), (denomProd q P (k + 1) j)⁻¹ * (f - PSeq q P (j : ℕ)) ^ n) := by
      rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      let B : Fin (k + 1) → K⸨X⸩ := fun j ↦
        ((-1 : K) ^ (n - k)) •
          (PSeq q P ((j : ℕ) + 1) * (denomProd q P (k + 1) j.succ)⁻¹ *
            (f - PSeq q P ((j : ℕ) + 1)) ^ n)
      let Cterm : Fin (k + 1) → K⸨X⸩ := fun j ↦
        ((-1 : K) ^ (n - k)) • ((denomProd q P k j)⁻¹ * (f - PSeq q P (j : ℕ)) ^ n)
      have hterm_eq :
          ∑ j : Fin (k + 1),
            (single ((n : ℤ) - (k : ℤ)) (1 : K) *
              TauCeti.LaurentSeries.rescale q
                ((denomProd q P k j)⁻¹ * (f - PSeq q P (j : ℕ)) ^ n) -
              algebraMap K K⸨X⸩ ((-1 : K) ^ (n - k)) *
                ((denomProd q P k j)⁻¹ * (f - PSeq q P (j : ℕ)) ^ n)) =
          ∑ j : Fin (k + 1), (B j - Cterm j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        · have hA_ne : denomProd q P k j ≠ 0 := denomProd_ne_zero q hP k j
          have hresA_ne : TauCeti.LaurentSeries.rescale q (denomProd q P k j) ≠ 0 :=
            fun h ↦ hA_ne ((TauCeti.LaurentSeries.rescale q).injective (by simpa using h))
          have hsingle_split :
              single ((n : ℤ) - (k : ℤ)) (1 : K) =
                single (-(k : ℤ)) (1 : K) * single (n : ℤ) (1 : K) := by
            rw [HahnSeries.single_mul_single, one_mul]
            exact congrArg (fun e : ℤ ↦ single e (1 : K)) (by ring)
          have hreassoc :
              single ((n : ℤ) - (k : ℤ)) (1 : K) *
                ((TauCeti.LaurentSeries.rescale q (denomProd q P k j))⁻¹ *
                  TauCeti.LaurentSeries.rescale q ((f - PSeq q P (j : ℕ)) ^ n)) =
              (single (-(k : ℤ)) (1 : K) *
                (TauCeti.LaurentSeries.rescale q (denomProd q P k j))⁻¹) *
              (single (n : ℤ) (1 : K) *
                TauCeti.LaurentSeries.rescale q ((f - PSeq q P (j : ℕ)) ^ n)) := by
            rw [hsingle_split]
            ring
          rw [map_mul, map_inv₀, hreassoc, hsingle_pow n (f - PSeq q P (j : ℕ)), sub_self,
            HahnSeries.single_zero_one, mul_one, hstep_f (j : ℕ)]
          have hneg_pow : (-(f - PSeq q P ((j : ℕ) + 1))) ^ n =
              (-1 : K) ^ n • (f - PSeq q P ((j : ℕ) + 1)) ^ n := by
            have hsub : -(f - PSeq q P ((j : ℕ) + 1)) =
                algebraMap K K⸨X⸩ (-1 : K) * (f - PSeq q P ((j : ℕ) + 1)) := by
              rw [(algebraMap K K⸨X⸩).map_neg, (algebraMap K K⸨X⸩).map_one]
              ring
            rw [hsub, mul_pow, ← (algebraMap K K⸨X⸩).map_pow,
              TauCeti.laurentSeries_algebraMap_mul_eq_smul]
          have hdenom_rel := single_pow_mul_rescale_denomProd q hP k j
          have hsign_k : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by
            rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul k)]
          have hdenom_inv :
              single (-(k : ℤ)) (1 : K) *
                (TauCeti.LaurentSeries.rescale q (denomProd q P k j))⁻¹ =
              ((-1 : K) ^ k) •
                (PSeq q P ((j : ℕ) + 1) * (denomProd q P (k + 1) j.succ)⁻¹) := by
            have hA1_ne : denomProd q P (k + 1) j.succ ≠ 0 :=
              denomProd_ne_zero q hP (k + 1) j.succ
            have hP_j1 : PSeq q P ((j : ℕ) + 1) ≠ 0 := PSeq_ne_zero q hP (Nat.succ_pos _)
            have hmul1 :
                (single (k : ℤ) (1 : K) * TauCeti.LaurentSeries.rescale q (denomProd q P k j)) *
                  (single (-(k : ℤ)) (1 : K) *
                    (TauCeti.LaurentSeries.rescale q (denomProd q P k j))⁻¹) = 1 := by
              calc (single (k : ℤ) (1 : K) *
                      TauCeti.LaurentSeries.rescale q (denomProd q P k j)) *
                    (single (-(k : ℤ)) (1 : K) *
                      (TauCeti.LaurentSeries.rescale q (denomProd q P k j))⁻¹)
                  = (single (k : ℤ) (1 : K) * single (-(k : ℤ)) (1 : K)) *
                      (TauCeti.LaurentSeries.rescale q (denomProd q P k j) *
                        (TauCeti.LaurentSeries.rescale q (denomProd q P k j))⁻¹) := by ring
                _ = 1 := by
                    rw [HahnSeries.single_mul_single, add_neg_cancel, one_mul,
                      HahnSeries.single_zero_one, mul_inv_cancel₀ hresA_ne, mul_one]
            have hmul2 :
                (single (k : ℤ) (1 : K) * TauCeti.LaurentSeries.rescale q (denomProd q P k j)) *
                  (((-1 : K) ^ k) •
                    (PSeq q P ((j : ℕ) + 1) * (denomProd q P (k + 1) j.succ)⁻¹)) = 1 := by
              rw [hdenom_rel, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, hsign_k,
                one_smul]
              calc ((PSeq q P ((j : ℕ) + 1))⁻¹ * denomProd q P (k + 1) j.succ) *
                    (PSeq q P ((j : ℕ) + 1) * (denomProd q P (k + 1) j.succ)⁻¹)
                  = ((PSeq q P ((j : ℕ) + 1))⁻¹ * PSeq q P ((j : ℕ) + 1)) *
                      (denomProd q P (k + 1) j.succ * (denomProd q P (k + 1) j.succ)⁻¹) := by
                    ring
                _ = 1 := by rw [inv_mul_cancel₀ hP_j1, mul_inv_cancel₀ hA1_ne, mul_one]
            exact mul_left_cancel₀ (mul_ne_zero (by simp) hresA_ne) (hmul1.trans hmul2.symm)
          rw [hdenom_inv, hneg_pow, smul_mul_smul_comm]
          dsimp only [B]
          congr 1
          have hpow_split : (-1 : K) ^ n = (-1 : K) ^ k * (-1 : K) ^ (n - k) := by
            rw [← pow_add, Nat.add_sub_of_le hkn']
          rw [hpow_split, ← mul_assoc, hsign_k, one_mul]
        · dsimp only [Cterm]
          rw [TauCeti.laurentSeries_algebraMap_mul_eq_smul]
      rw [hterm_eq, Finset.sum_sub_distrib, Fin.sum_univ_castSucc (n := k) B,
        Fin.sum_univ_succ (n := k) Cterm, add_comm (Cterm 0), add_sub_add_comm,
        ← Finset.sum_sub_distrib]
      have hpair (j : Fin k) :
          B j.castSucc - Cterm j.succ =
            ((-1 : K) ^ (n - k)) •
              (PSeq q P (k + 1) *
                ((denomProd q P (k + 1) j.castSucc.succ)⁻¹ *
                  (f - PSeq q P ((j : ℕ) + 1)) ^ n)) := by
        dsimp only [B, Cterm]
        simp only [Fin.val_castSucc, Fin.val_succ]
        rw [← smul_sub]
        congr 1
        have hsub_ne : PSeq q P ((j : ℕ) + 1) - PSeq q P (k + 1) ≠ 0 := by
          intro hz
          have hinj := PSeq_injective q hP (sub_eq_zero.mp hz)
          omega
        have hA_ne : denomProd q P k j.succ ≠ 0 := denomProd_ne_zero q hP k j.succ
        rw [denomProd_succ_succ q P k j]
        field_simp [hsub_ne, hA_ne]
        ring
      have hBlast :
          B (Fin.last k) =
            ((-1 : K) ^ (n - k)) •
              (PSeq q P (k + 1) *
                ((denomProd q P (k + 1) (Fin.last k).succ)⁻¹ *
                  (f - PSeq q P (k + 1)) ^ n)) := by
        dsimp only [B]
        simp only [Fin.val_last, mul_assoc]
      have hC0 :
          -Cterm 0 =
            ((-1 : K) ^ (n - k)) •
              (PSeq q P (k + 1) *
                ((denomProd q P (k + 1) 0)⁻¹ * (f - PSeq q P 0) ^ n)) := by
        dsimp only [Cterm]
        rw [← smul_neg]
        congr 1
        have hA0_ne : denomProd q P k 0 ≠ 0 := denomProd_ne_zero q hP k 0
        rw [Fin.val_zero, denomProd_succ_zero q P k]
        field_simp [hP_k1, hA0_ne]
      have hrhs_split :
          ∑ j : Fin (k + 2), (denomProd q P (k + 1) j)⁻¹ * (f - PSeq q P (j : ℕ)) ^ n =
            (∑ j : Fin k, (denomProd q P (k + 1) j.castSucc.succ)⁻¹ *
                (f - PSeq q P ((j : ℕ) + 1)) ^ n) +
              ((denomProd q P (k + 1) (Fin.last k).succ)⁻¹ * (f - PSeq q P (k + 1)) ^ n +
                (denomProd q P (k + 1) 0)⁻¹ * (f - PSeq q P 0) ^ n) := by
        rw [Fin.sum_univ_succ, add_comm ((denomProd q P (k + 1) 0)⁻¹ * _),
          Fin.sum_univ_castSucc (n := k), add_assoc]
        rfl
      rw [sub_eq_add_neg, hBlast, hC0]
      simp_rw [hpair]
      rw [hrhs_split, mul_smul_comm, mul_add, mul_add, Finset.mul_sum, smul_add, smul_add,
        Finset.smul_sum]
    rw [hinner, ← mul_assoc, inv_mul_cancel₀ hP_k1, one_mul]

/-- Order-$n$ operator identity for $f^n$: for $n \ge 1$, $P, f \in K\llparenthesis X\rrparenthesis$
with $P \ne 0$, and $(x \sigma_q + 1) f = P$,
$$L_{n,n}^P(f^n) = (-1)^{n(n-1)/2}.$$ -/
theorem iteratedQDiffOp_apply_pow_top (q : Kˣ) {P f : K⸨X⸩} (hP : P ≠ 0)
    (hf : single (1 : ℤ) (1 : K) * TauCeti.LaurentSeries.rescale q f + f = P)
    {n : ℕ} (hn : 1 ≤ n) :
    apply q (iteratedQDiffOp q P n n) (f ^ n) =
      algebraMap K K⸨X⸩ ((-1 : K) ^ (n * (n - 1) / 2)) := by
  rw [iteratedQDiffOp_apply_pow q hP hf hn le_rfl]
  let α : Fin (n + 1) → K⸨X⸩ := fun j ↦ PSeq q P (j : ℕ)
  have hα : Function.Injective α := (PSeq_injective q hP).comp Fin.val_injective
  have hsym := sym_partial_fraction_eval (K := K⸨X⸩) (A := K⸨X⸩) hα f
  simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] at hsym
  change ((-1 : K) ^ (n * (2 * n - n + 1) / 2)) •
    ∑ j : Fin (n + 1), (nodeProd α j)⁻¹ * (f - α j) ^ n = _
  rw [hsym, ← (algebraMap K K⸨X⸩).map_one, ← (algebraMap K K⸨X⸩).map_neg,
    ← (algebraMap K K⸨X⸩).map_pow, ← TauCeti.laurentSeries_algebraMap_mul_eq_smul,
    ← (algebraMap K K⸨X⸩).map_mul, ← pow_add]
  congr 1
  have hexp : n * (2 * n - n + 1) / 2 + n = n * (n - 1) / 2 + 2 * n := by
    rw [show 2 * n - n + 1 = n + 1 by omega, mul_comm n (n + 1), ← tri_nat_add n]
    ring
  rw [hexp, pow_add, Even.neg_one_pow (even_two_mul n), mul_one]

end IteratedOperators

end Papers.arxiv_2107_03536
