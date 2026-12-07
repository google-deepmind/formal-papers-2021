module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pitambar Khanra, Subrata Ghosh, Karin
   Alfaro-Bittner, Prosenjit Kundu, Stefano Boccaletti, Chittaranjan Hens, Pinaki Pal,
   "Identifying symmetries and predicting cluster synchronization in complex networks",
   arXiv:2102.06957 (v2), https://arxiv.org/abs/2102.06957, DOI:
   https://doi.org/10.1016/j.chaos.2021.111703. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.FinCases

/-!
# Zachary Karate Club Adjacency Data and Perron Spectral Certificate

Exact 34-vertex, 78-edge Zachary karate club adjacency table together with the integer
quantized Perron vector and lower-triangular Cholesky matrix used to certify exact orbit
separation of eigenvector centrality.

## Main declarations

* `karate34Adj`, `karate34`, `karate34_adj_iff`: 34-node graph adjacency.
* `karate34W`, `karate34Chol`, `karate34Rem`: quantized eigenvector and residual matrix.
* `karate34_diagDom_row`, `karate34_res2_lt`, `karate34_min_gap`: integer spectral checks.

## Source correspondence

* `Supplementary.tex`, Sec. I (`Karate_Club`, `multi_Fig1`): 34-node adjacency matrix.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06957

/-- Row bitmasks of the 34-node Zachary karate club adjacency matrix. -/
def karate34Mask (i : Fin 34) : Nat :=
  match i.val with
  | 0 => 2150252030
  | 1 => 1076502669
  | 2 => 4697629579
  | 3 => 12423
  | 4 => 1089
  | 5 => 66625
  | 6 => 65585
  | 7 => 15
  | 8 => 13958643717
  | 9 => 8589934596
  | 10 => 49
  | 11 => 1
  | 12 => 9
  | 13 => 8589934607
  | 14 => 12884901888
  | 15 => 12884901888
  | 16 => 96
  | 17 => 3
  | 18 => 12884901888
  | 19 => 8589934595
  | 20 => 12884901888
  | 21 => 3
  | 22 => 12884901888
  | 23 => 13589544960
  | 24 => 2315255808
  | 25 => 2172649472
  | 26 => 9126805504
  | 27 => 8615100420
  | 28 => 10737418244
  | 29 => 12960399360
  | 30 => 12884902146
  | 31 => 13203668993
  | 32 => 12361974020
  | _ => 8537301760

/-- Decidable adjacency lookup for the 34-node Zachary karate club graph. -/
def karate34Adj (i j : Fin 34) : Bool :=
  (((karate34Mask i) >>> j.val) &&& 1) == 1

/-- Definitional unfolding of `karate34Adj`. -/
theorem karate34Adj_def (i j : Fin 34) :
    karate34Adj i j = ((((karate34Mask i) >>> j.val) &&& 1) == 1) := rfl

private lemma karate34Adj_symm : ∀ i j : Fin 34, karate34Adj i j = karate34Adj j i := by
  decide

private lemma karate34Adj_irrefl : ∀ i : Fin 34, karate34Adj i i = false := by
  decide

/-- The 34-node Zachary karate club graph. -/
def karate34 : SimpleGraph (Fin 34) where
  Adj i j := karate34Adj i j = true
  symm := ⟨fun i j hij ↦ by rw [← karate34Adj_symm i j]; exact hij⟩
  loopless := ⟨fun i hii ↦ by rw [karate34Adj_irrefl i] at hii; exact Bool.false_ne_true hii⟩

/-- Definitional characterization of adjacency in `karate34`. -/
theorem karate34_adj_iff (i j : Fin 34) : karate34.Adj i j ↔ karate34Adj i j = true := Iff.rfl

/-- Decidable adjacency instance for `karate34`. -/
scoped instance instDecidableRelKarate34Adj : DecidableRel karate34.Adj := fun i j ↦
  decidable_of_iff (karate34Adj i j = true) (karate34_adj_iff i j).symm

/-- Quantized Perron eigenvector entry at vertex `i : Fin 34` (scale `2 ^ 20`). -/
def karate34W (i : Fin 34) : Int :=
  match i.val with
  | 0 => 372760
  | 1 => 278879
  | 2 => 332600
  | 3 => 221438
  | 4 => 79659
  | 5 => 83344
  | 6 => 83344
  | 7 => 179264
  | 8 => 238450
  | 9 => 107662
  | 10 => 79659
  | 11 => 55423
  | 12 => 88347
  | 13 => 237474
  | 14 => 106329
  | 15 => 106329
  | 16 => 24784
  | 17 => 96888
  | 18 => 106329
  | 19 => 155098
  | 20 => 106329
  | 21 => 96888
  | 22 => 106329
  | 23 => 157411
  | 24 => 59824
  | 25 => 62082
  | 26 => 79251
  | 27 => 139961
  | 28 => 137445
  | 29 => 141517
  | 30 => 183247
  | 31 => 200314
  | 32 => 323637
  | _ => 391500

/-- Row `i` of the quantized lower-triangular Cholesky matrix (scale `64`). -/
def karate34CholRows : Vector (Vector Int 34) 34 :=
  #v[
    #v[159, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0],
    #v[-18, 156, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0],
    #v[-17, -22, 156, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0, 0],
    #v[-20, -24, -27, 150, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0, 0, 0],
    #v[-24, -1, -1, -2, 153, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0, 0],
    #v[-24, -1, -1, -2, -3, 153, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0, 0, 0],
    #v[-24, -1, -1, -2, -30, -31, 146, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[-21, -25, -28, -36, -3, -3, -4, 145, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[-20, 2, -22, -2, -2, -2, -2, -4, 153, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[3, 2, -23, -2, 1, 1, 1, -2, -1, 153, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0, 0],
    #v[-24, -1, -1, -2, -30, -31, -16, -5, -3, 1, 145, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[-24, -2, -2, -3, -4, -4, -5, -4, -3, 1, -6, 152, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[-23, -1, -1, -29, -4, -4, -5, -10, -2, 1, -6, -5, 149, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[-20, -24, -26, -34, -2, -2, -3, -18, -3, -2, -5, -4, -10, 145, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[3, 2, 3, 3, 1, 1, 2, 4, 3, 1, 2, 1, 2, 5, 154, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0],
    #v[3, 2, 3, 3, 1, 1, 2, 4, 3, 1, 2, 1, 2, 5, 0, 154, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0],
    #v[1, 1, 1, 1, 0, -27, -33, -1, 0, 1, -9, -2, -2, -1, 1, 1, 148, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[-23, -27, -4, -7, -3, -3, -5, -9, -2, 1, -6, -5, -6, -10, 3, 3, -2, 149, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[3, 2, 3, 3, 1, 1, 2, 4, 3, 1, 2, 1, 2, 5, 0, 0, 1, 3, 154, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0],
    #v[-22, -26, -2, -5, -3, -3, -4, -7, 0, 2, -5, -4, -5, -8, 3, 3, -1, -9, 3, 150, 0, 0, 0,
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[3, 2, 3, 3, 1, 1, 2, 4, 3, 1, 2, 1, 2, 5, 0, 0, 1, 3, 0, 3, 154, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0],
    #v[-23, -27, -4, -7, -3, -3, -5, -9, -2, 1, -6, -5, -6, -10, 3, 3, -2, -11, 3, -10, 3,
       148, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #v[3, 2, 3, 3, 1, 1, 2, 4, 3, 1, 2, 1, 2, 5, 0, 0, 1, 3, 0, 3, 0, 3, 154, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0],
    #v[4, 4, 5, 5, 2, 2, 2, 6, 4, 2, 3, 2, 3, 7, 0, 0, 1, 4, 0, 5, 0, 5, 0, 154, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0],
    #v[2, 1, 2, 2, 1, 1, 1, 2, 2, 1, 1, 1, 1, 3, 0, 0, 1, 2, 0, 2, 0, 2, 0, 0, 154, 0, 0, 0,
       0, 0, 0, 0, 0, 0],
    #v[2, 1, 2, 2, 1, 1, 1, 2, 2, 1, 1, 1, 1, 3, 0, 0, 1, 2, 0, 2, 0, 2, 0, -27, -27, 149, 0,
       0, 0, 0, 0, 0, 0, 0],
    #v[2, 2, 2, 2, 1, 1, 1, 3, 2, 1, 2, 1, 2, 4, 0, 0, 1, 2, 0, 2, 0, 2, 0, 0, 0, 0, 154, 0,
       0, 0, 0, 0, 0, 0],
    #v[4, 3, -22, -1, 1, 1, 2, -1, 0, -2, 2, 1, 1, 0, 1, 1, 1, 2, 1, 3, 1, 2, 1, -25, -26, -8,
       1, 149, 0, 0, 0, 0, 0, 0],
    #v[4, 3, -22, -1, 1, 1, 2, -1, 0, -2, 2, 1, 1, -1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1,
       -2, 153, 0, 0, 0, 0, 0],
    #v[4, 3, 4, 4, 2, 2, 2, 5, 4, 2, 3, 2, 3, 7, 0, 0, 1, 4, 0, 4, 0, 4, 0, -27, 0, -5, -27,
       -3, 2, 149, 0, 0, 0, 0],
    #v[5, -22, 2, 0, 2, 2, 2, 0, -22, 2, 2, 1, 2, 1, 2, 2, 1, -2, 2, -1, 2, -2, 2, 3, 1, 2, 1,
       3, 2, 4, 152, 0, 0, 0],
    #v[-21, 2, 3, 1, -2, -2, -3, 1, 1, 2, -3, -3, -2, 2, 2, 2, -1, -2, 2, -1, 2, -2, 2, 3,
       -25, -30, 1, -2, -23, 3, 5, 147, 0, 0],
    #v[8, 7, -17, 5, 3, 3, 5, 5, -22, 0, 5, 3, 5, 7, -24, -24, 3, 7, -24, 9, -25, 9, -25, -24,
       1, -3, 1, -3, 1, -29, -22, -18, 135, 0],
    #v[10, 9, 12, 11, 4, 4, 6, 14, -16, -22, 7, 5, 8, -11, -24, -24, 4, 9, -24, -16, -24, 10,
       -24, -23, 1, -2, -25, -25, -21, -33, -19, -20, -63, 111]
  ]

/-- Entry `(i, j)` of the quantized lower-triangular Cholesky matrix for `karate34`. -/
def karate34Chol (i j : Fin 34) : Int := karate34CholRows[i][j]

/-- Definitional unfolding of `karate34Chol`. -/
theorem karate34Chol_def (i j : Fin 34) :
    karate34Chol i j = karate34CholRows[i][j] := rfl

/-- Integer residual entry `2 ^ 40 * ((25/4) δ_{ij} - A_{ij}) + 3 w_i w_j - 2 ^ 28 (Lq Lqᵀ)_{ij}`.
-/
def karate34Rem (i j : Fin 34) : Int :=
  let d : Int := 1099511627776
  let diagVal : Int := if i = j then 25 * (d / 4) else 0
  let adjVal : Int := if karate34Adj i j then d else 0
  let cholDot : Int := Fin.foldl 34 (fun acc k ↦ acc + karate34Chol i k * karate34Chol j k) 0
  diagVal - adjVal + 3 * karate34W i * karate34W j - 268435456 * cholDot

/-- Definitional unfolding of `karate34Rem`. -/
theorem karate34Rem_def (i j : Fin 34) : karate34Rem i j =
    (if i = j then 25 * ((1099511627776 : Int) / 4) else 0) -
      (if karate34Adj i j then 1099511627776 else 0) +
      3 * karate34W i * karate34W j -
      268435456 * Fin.foldl 34 (fun acc k ↦ acc + karate34Chol i k * karate34Chol j k) 0 := rfl

private lemma foldl_congr_add {n : Nat} (f g : Fin n → Int) (h : ∀ k, f k = g k) :
    Fin.foldl n (fun acc k ↦ acc + f k) 0 = Fin.foldl n (fun acc k ↦ acc + g k) 0 := by
  have hgen : ∀ (m : Nat) (hm : m ≤ n) (init : Int),
      Fin.foldl m (fun acc k ↦ acc + f ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩) init =
        Fin.foldl m (fun acc k ↦ acc + g ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩) init := by
    intro m hm init
    induction m generalizing init with
    | zero => simp [Fin.foldl]
    | succ m ih =>
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
      have hk := h ⟨m, hm⟩
      simp only [Fin.val_castSucc, Fin.val_last] at *
      rw [← ih (Nat.le_of_lt hm), hk]
  simpa using hgen n le_rfl 0

/-- Symmetry of the integer residual matrix `karate34Rem`. -/
theorem karate34Rem_symm (i j : Fin 34) : karate34Rem i j = karate34Rem j i := by
  simp only [karate34Rem_def]
  have h1 : (if i = j then 25 * ((1099511627776 : Int) / 4) else 0) =
      (if j = i then 25 * ((1099511627776 : Int) / 4) else 0) := by
    simp only [eq_comm]
  have h2 : karate34Adj i j = karate34Adj j i := karate34Adj_symm i j
  have h3 : 3 * karate34W i * karate34W j = 3 * karate34W j * karate34W i := by
    rw [Int.mul_assoc, Int.mul_comm (karate34W i), ← Int.mul_assoc]
  have h4 : Fin.foldl 34 (fun acc k ↦ acc + karate34Chol i k * karate34Chol j k) 0 =
      Fin.foldl 34 (fun acc k ↦ acc + karate34Chol j k * karate34Chol i k) 0 :=
    foldl_congr_add (fun k ↦ karate34Chol i k * karate34Chol j k)
      (fun k ↦ karate34Chol j k * karate34Chol i k) (fun k ↦ Int.mul_comm _ _)
  rw [h1, h2, h3, h4]

/-- Exact kernel check that row `i` of `karate34Rem` is diagonally dominant. -/
theorem karate34_diagDom_row (i : Fin 34) :
    Fin.foldl 34 (fun s j ↦ if j = i then s else s + Int.natAbs (karate34Rem i j)) 0 ≤
      karate34Rem i i := by
  fin_cases i <;> decide

/-- Integer squared residual norm `∑ i, (16384 * (A *ᵥ w)_i - 110194 * w_i)^2`. -/
def karate34Res2 : Int :=
  Fin.foldl 34 (fun s i ↦
    let awi := Fin.foldl 34 (fun a j ↦ if karate34Adj i j then a + karate34W j else a) 0
    let d := 16384 * awi - 110194 * karate34W i
    s + d * d) 0

/-- Exact kernel check of the eigenvalue-gap bound on `karate34Res2`. -/
theorem karate34_res2_lt : 2 * karate34Res2 < 60746436 * 408 * 408 := by decide

/-- Exact kernel check that distinct entries of `karate34W` are separated by at least `408`. -/
private lemma karate34_min_gap_aux :
    ∀ i j : Fin 34, karate34W i = karate34W j ∨
      408 ≤ Int.natAbs (karate34W i - karate34W j) := by
  decide

/-- Exact kernel check that distinct entries of `karate34W` are separated by at least `408`. -/
theorem karate34_min_gap (i j : Fin 34) (hne : karate34W i ≠ karate34W j) :
    408 ≤ Int.natAbs (karate34W i - karate34W j) :=
  (karate34_min_gap_aux i j).resolve_left hne

/-- Every quantized eigenvector coordinate `karate34W i` is strictly positive. -/
theorem karate34W_pos (i : Fin 34) : 0 < karate34W i := by
  fin_cases i <;> decide

end Papers.arxiv_2102_06957
