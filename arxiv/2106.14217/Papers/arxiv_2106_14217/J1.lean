module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, Pallabi Manna, Ranjit
   Mehatari, "On finite groups whose power graph is a cograph", arXiv:2106.14217 (v3),
   https://arxiv.org/abs/2106.14217, DOI: https://doi.org/10.1016/j.jalgebra.2021.09.034.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14217.Basic
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Janko.One.PermutationModel

import Papers.arxiv_2106_14217.Minimal

/-!
# First Janko Group (`arXiv:2106.14217` §5.4, Theorem 5.9)

Concrete non-cograph proof for `J₁` (`TauCeti.Sporadic.J1`) via a `6`-`10` witness sharing an
involution (`not_isPCG_of_six_ten_eq`).
-/

public section

namespace Papers.arxiv_2106_14217

private lemma ord_eq_six_j1 {G : Type*} [Group G] {x : G}
    (hx6 : x ^ 6 = 1) (hx2 : x ^ 2 ≠ 1) (hx3 : x ^ 3 ≠ 1) : orderOf x = 6 := by
  have hdvd : orderOf x ∣ 6 := orderOf_dvd_of_pow_eq_one hx6
  have hne1 : orderOf x ≠ 1 := fun h1 ↦ hx2 (by rw [orderOf_eq_one_iff.mp h1, one_pow])
  have hne2 : orderOf x ≠ 2 := fun h2 ↦ hx2 (by rw [← h2, pow_orderOf_eq_one])
  have hne3 : orderOf x ≠ 3 := fun h3 ↦ hx3 (by rw [← h3, pow_orderOf_eq_one])
  have hle : orderOf x ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : orderOf x
  · exact absurd hdvd (by decide)
  · exact absurd rfl hne1
  · exact absurd rfl hne2
  · exact absurd rfl hne3
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · rfl

private lemma ord_eq_ten_j1 {G : Type*} [Group G] {x : G}
    (hx10 : x ^ 10 = 1) (hx2 : x ^ 2 ≠ 1) (hx5 : x ^ 5 ≠ 1) : orderOf x = 10 := by
  have hdvd : orderOf x ∣ 2 * 5 := orderOf_dvd_of_pow_eq_one hx10
  obtain ⟨d₁, d₂, hd₁, hd₂, hd_eq⟩ := Nat.dvd_mul.mp hdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hd₁ with rfl | rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd₂ with rfl | rfl
  · simp only [mul_one] at hd_eq
    exact absurd (by rw [orderOf_eq_one_iff.mp hd_eq.symm, one_pow]) hx2
  · simp only [one_mul] at hd_eq
    exact absurd (by rw [hd_eq, pow_orderOf_eq_one]) hx5
  · simp only [mul_one] at hd_eq
    exact absurd (by rw [hd_eq, pow_orderOf_eq_one]) hx2
  · exact hd_eq.symm

private def j1gPerm : Equiv.Perm (Fin 266) :=
  let a := TauCeti.Sporadic.J1.a
  let b := TauCeti.Sporadic.J1.b
  a * b * a * b⁻¹ * a * b⁻¹ * a * b * a * b * a * b * a * b⁻¹ * a * b⁻¹ *
    a * b * a * b * a * b⁻¹ * a * b * a * b⁻¹ * a * b⁻¹ * a

private def j1hPerm : Equiv.Perm (Fin 266) :=
  let a := TauCeti.Sporadic.J1.a
  let b := TauCeti.Sporadic.J1.b
  a * b⁻¹ * a * b⁻¹ * a * b⁻¹ * a * b * a * b⁻¹ * a * b⁻¹ * a * b * a * b⁻¹ *
    a * b * a * b * a * b⁻¹ * a * b⁻¹ * a * b * a * b⁻¹ * a

private def j1gImages : Fin 266 → Fin 266 := fun i =>
  (![![172, 18, 19, 62, 146, 165, 71, 247, 254, 217, 81, 13, 195, 131],
     ![212, 211, 138, 190, 238, 207, 214, 156, 45, 119, 160, 173, 90, 236],
     ![101, 194, 163, 135, 0, 46, 79, 130, 231, 228, 133, 37, 78, 256],
     ![205, 239, 31, 176, 166, 111, 104, 189, 117, 184, 107, 157, 252, 209],
     ![44, 5, 68, 240, 14, 76, 3, 4, 26, 151, 169, 174, 99, 121],
     ![51, 109, 208, 248, 25, 210, 177, 47, 77, 89, 201, 223, 57, 191],
     ![134, 58, 181, 168, 182, 148, 74, 91, 116, 105, 183, 139, 114, 232],
     ![264, 55, 115, 167, 56, 48, 128, 216, 40, 69, 199, 152, 27, 106],
     ![180, 86, 33, 34, 36, 124, 193, 137, 255, 178, 29, 67, 32, 249],
     ![87, 237, 187, 122, 30, 28, 83, 259, 243, 261, 251, 43, 153, 7],
     ![202, 94, 2, 219, 108, 123, 63, 82, 100, 120, 96, 245, 9, 16],
     ![20, 241, 21, 80, 250, 224, 112, 8, 84, 98, 258, 186, 150, 11],
     ![198, 162, 225, 218, 50, 64, 244, 125, 22, 97, 222, 230, 59, 265],
     ![179, 221, 213, 39, 147, 215, 197, 141, 95, 65, 12, 88, 42, 93],
     ![158, 161, 164, 204, 188, 203, 185, 262, 171, 129, 38, 127, 246, 85],
     ![227, 206, 154, 159, 60, 103, 192, 6, 144, 220, 260, 49, 52, 149],
     ![70, 92, 234, 1, 140, 54, 118, 170, 235, 73, 143, 61, 175, 142],
     ![75, 242, 24, 233, 23, 66, 253, 132, 196, 17, 263, 110, 72, 113],
     ![257, 145, 200, 10, 229, 41, 126, 15, 226, 102, 53, 155, 35, 136]] :
    Fin 19 → Fin 14 → Fin 266) ⟨i.val / 14, by omega⟩ ⟨i.val % 14, by omega⟩

private def j1hImages : Fin 266 → Fin 266 := fun i =>
  (![![261, 84, 142, 74, 176, 223, 171, 51, 93, 195, 181, 98, 132, 140],
     ![28, 25, 22, 141, 116, 38, 11, 156, 138, 162, 236, 133, 211, 5],
     ![130, 209, 14, 97, 187, 262, 128, 168, 33, 60, 26, 126, 47, 23],
     ![239, 243, 229, 91, 1, 40, 58, 157, 48, 46, 226, 73, 43, 88],
     ![201, 188, 230, 245, 13, 205, 64, 146, 127, 10, 7, 111, 89, 174],
     ![172, 216, 148, 42, 2, 66, 32, 67, 220, 92, 95, 24, 254, 200],
     ![190, 263, 217, 35, 232, 31, 19, 153, 129, 218, 203, 242, 75, 29],
     ![228, 233, 231, 39, 61, 183, 224, 65, 253, 178, 165, 83, 136, 234],
     ![105, 57, 41, 102, 246, 44, 252, 135, 180, 219, 119, 52, 134, 147],
     ![37, 207, 189, 94, 185, 164, 149, 90, 118, 53, 109, 225, 4, 221],
     ![198, 18, 259, 106, 152, 123, 45, 255, 103, 251, 80, 161, 108, 63],
     ![101, 122, 21, 79, 193, 96, 191, 110, 241, 258, 163, 197, 54, 87],
     ![212, 182, 250, 82, 169, 237, 244, 86, 16, 72, 107, 238, 249, 240],
     ![256, 235, 208, 264, 8, 55, 192, 177, 159, 120, 199, 227, 49, 125],
     ![34, 204, 202, 265, 175, 155, 154, 100, 6, 68, 3, 206, 179, 115],
     ![170, 173, 131, 124, 167, 184, 27, 151, 113, 222, 260, 210, 145, 9],
     ![158, 150, 69, 215, 30, 99, 76, 194, 50, 0, 143, 196, 160, 15],
     ![104, 56, 12, 166, 36, 248, 121, 81, 139, 137, 114, 59, 17, 112],
     ![70, 78, 144, 71, 213, 85, 214, 62, 77, 257, 247, 117, 20, 186]] :
    Fin 19 → Fin 14 → Fin 266) ⟨i.val / 14, by omega⟩ ⟨i.val % 14, by omega⟩

private lemma j1g_apply : ∀ i : Fin 266, j1gPerm i = j1gImages i := by decide +kernel
private lemma j1h_apply : ∀ i : Fin 266, j1hPerm i = j1hImages i := by decide +kernel

private lemma perm_pow_apply {α : Type*} (p : Equiv.Perm α) (f : α → α)
    (hf : ∀ x, p x = f x) (n : ℕ) (x : α) : (p ^ n) x = f^[n] x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hf, Function.iterate_succ_apply']

private lemma j1g_pow6 : j1gPerm ^ 6 = 1 :=
  Equiv.ext fun i ↦ by
    rw [perm_pow_apply j1gPerm j1gImages j1g_apply]
    exact (by decide +kernel : ∀ i : Fin 266, j1gImages^[6] i = i) i

private lemma j1g_pow2_ne : (j1gPerm ^ 2) 0 ≠ 0 := by
  rw [perm_pow_apply j1gPerm j1gImages j1g_apply]; decide +kernel

private lemma j1g_pow3_ne : (j1gPerm ^ 3) 0 ≠ 0 := by
  rw [perm_pow_apply j1gPerm j1gImages j1g_apply]; decide +kernel

private lemma j1h_pow10 : j1hPerm ^ 10 = 1 :=
  Equiv.ext fun i ↦ by
    rw [perm_pow_apply j1hPerm j1hImages j1h_apply]
    exact (by decide +kernel : ∀ i : Fin 266, j1hImages^[10] i = i) i

private lemma j1h_pow2_ne : (j1hPerm ^ 2) 0 ≠ 0 := by
  rw [perm_pow_apply j1hPerm j1hImages j1h_apply]; decide +kernel

private lemma j1h_pow5_ne : (j1hPerm ^ 5) 0 ≠ 0 := by
  rw [perm_pow_apply j1hPerm j1hImages j1h_apply]; decide +kernel

private lemma j1_g3_eq_h5 : j1gPerm ^ 3 = j1hPerm ^ 5 :=
  Equiv.ext fun i ↦ by
    rw [perm_pow_apply j1gPerm j1gImages j1g_apply,
        perm_pow_apply j1hPerm j1hImages j1h_apply]
    exact (by decide +kernel : ∀ i : Fin 266, j1gImages^[3] i = j1hImages^[5] i) i

/-- **Section 5.4 (`J₁`, part of Theorem 5.9)**: `J₁` is not a power-cograph group. -/
theorem not_isPCG_J1 : ¬ IsPCG TauCeti.Sporadic.J1 := by
  let a : TauCeti.Sporadic.J1 := ⟨TauCeti.Sporadic.J1.a, TauCeti.Sporadic.J1.a_mem⟩
  let b : TauCeti.Sporadic.J1 := ⟨TauCeti.Sporadic.J1.b, TauCeti.Sporadic.J1.b_mem⟩
  let g : TauCeti.Sporadic.J1 :=
    a * b * a * b⁻¹ * a * b⁻¹ * a * b * a * b * a * b * a * b⁻¹ * a * b⁻¹ *
      a * b * a * b * a * b⁻¹ * a * b * a * b⁻¹ * a * b⁻¹ * a
  let h : TauCeti.Sporadic.J1 :=
    a * b⁻¹ * a * b⁻¹ * a * b⁻¹ * a * b * a * b⁻¹ * a * b⁻¹ * a * b * a * b⁻¹ *
      a * b * a * b * a * b⁻¹ * a * b⁻¹ * a * b * a * b⁻¹ * a
  have hg6 : g ^ 6 = 1 := Subtype.ext j1g_pow6
  have hg2 : g ^ 2 ≠ 1 := fun h1 ↦ j1g_pow2_ne (DFunLike.congr_fun (congrArg Subtype.val h1) 0)
  have hg3 : g ^ 3 ≠ 1 := fun h1 ↦ j1g_pow3_ne (DFunLike.congr_fun (congrArg Subtype.val h1) 0)
  have hh10 : h ^ 10 = 1 := Subtype.ext j1h_pow10
  have hh2 : h ^ 2 ≠ 1 := fun h1 ↦ j1h_pow2_ne (DFunLike.congr_fun (congrArg Subtype.val h1) 0)
  have hh5 : h ^ 5 ≠ 1 := fun h1 ↦ j1h_pow5_ne (DFunLike.congr_fun (congrArg Subtype.val h1) 0)
  have heq : g ^ 3 = h ^ 5 := Subtype.ext j1_g3_eq_h5
  exact not_isPCG_of_six_ten_eq (ord_eq_six_j1 hg6 hg2 hg3)
    (ord_eq_ten_j1 hh10 hh2 hh5) heq

end Papers.arxiv_2106_14217
