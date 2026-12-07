module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2105_14537.Coronas

import Mathlib.Tactic

/-!
# Height, Corona DNA, and Binary-Weighted Degree Expansion

Formalization of Section 7.2 ("The d.n.a. of a corona", (7.9)--(7.13))
and Remark 10.13 (`zeroDNACorona`) of Shai Haran, *Meditations on the Farey Fractal*
(`arXiv:2105.14537v2`), proved under standard Lean axioms.

## Main declarations

- Equation (7.9): `IdealSet.Corona.iterPhi`, `IdealSet.Corona.height`,
  `IdealSet.Corona.iterPhi_height_eq_empty`, `IdealSet.Corona.height_le_iff`,
  `IdealSet.Corona.height_phiCorona`, `IdealSet.Corona.height_compVecCorona`.
- Equations (7.10)--(7.12): `IdealSet.Corona.layerDeg`, `IdealSet.Corona.dnaLayer`,
  `IdealSet.Corona.dnaVec`, `IdealSet.Corona.iterPhi_eq_compVecCorona_dnaLayer`,
  `IdealSet.Corona.IsValidDNA`, `IdealSet.Corona.evalDNA`, `IdealSet.Corona.dnaList`,
  `IdealSet.Corona.evalDNA_dnaList`, `IdealSet.Corona.dnaList_evalDNA`,
  `IdealSet.Corona.coronaEquivDNA`.
- Equations (7.12)--(7.13): `IdealSet.Corona.layerDeg_eq_empty_at_height`,
  `IdealSet.Corona.layerDeg_rec`, `IdealSet.Corona.m_eq_two_pow_height_add_sum`,
  `IdealSet.Corona.card_eq_two_pow_height_sub_one_add_sum`,
  `IdealSet.Corona.m_eq_two_pow_of_dna_zero`,
  `IdealSet.Corona.card_eq_two_pow_sub_one_of_dna_zero`,
  `IdealSet.Corona.zeroDNACorona`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_14537

namespace IdealSet

namespace Corona

/-! ### Part 1: Iterated $\Phi$ on Coronas and Height -/

private lemma m_phiCorona_eq (c : Corona) :
    (phiCorona c).1.m = (phiIdeal (isCorona_isStarSet c.2)).m := rfl

private lemma compVecCorona_nonempty (c : Corona) (ν : Fin c.1.m → ℤ) :
    (compVecCorona c ν).1.carrier.Nonempty := compVec_nonempty c.1 ν

private lemma m_compVecCorona (c : Corona) (ν : Fin c.1.m → ℤ) :
    (compVecCorona c ν).1.m = 2 * c.1.m + vecL1Norm ν := m_compVec c.1 ν

private lemma vecL1Norm_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (ν : Fin m₂ → ℤ) :
    vecL1Norm (ν ∘ Fin.cast h) = vecL1Norm ν := by
  rw [vecL1Norm_def, vecL1Norm_def]
  exact Equiv.sum_comp (finCongr h) fun i : Fin m₂ ↦ (ν i).natAbs

private lemma sigma_vec_ext {d₁ d₂ : ℕ} {ν₁ : Fin d₁ → ℤ} {ν₂ : Fin d₂ → ℤ}
    (hd : d₁ = d₂) (hν : ∀ i : Fin d₁, ν₁ i = ν₂ (i.cast hd)) :
    (⟨d₁, ν₁⟩ : Σ d : ℕ, Fin d → ℤ) = ⟨d₂, ν₂⟩ := by
  subst hd; congr 1; funext i; exact hν i

private lemma compVecCorona_congr {b₁ b₂ : Corona} (hb : b₁ = b₂)
    {ν₁ : Fin b₁.1.m → ℤ} {ν₂ : Fin b₂.1.m → ℤ}
    (hν : ∀ i : Fin b₂.1.m, ν₁ (i.cast (congrArg (fun x : Corona ↦ x.1.m) hb.symm)) = ν₂ i) :
    compVecCorona b₁ ν₁ = compVecCorona b₂ ν₂ := by
  subst hb; congr 1; funext i; exact hν i

/-- $n$-fold iteration $\Phi^n c$ of $\Phi : \mathcal{K} \to \mathcal{K}$ on a corona
((7.9)). -/
@[expose] noncomputable def iterPhi (n : ℕ) (c : Corona) : Corona := phiCorona^[n] c

lemma iterPhi_def (n : ℕ) (c : Corona) : c.iterPhi n = phiCorona^[n] c := rfl

@[simp] theorem iterPhi_zero (c : Corona) : c.iterPhi 0 = c := rfl

@[simp] theorem iterPhi_one (c : Corona) : c.iterPhi 1 = phiCorona c :=
  congrFun (Function.iterate_one phiCorona) c

theorem iterPhi_succ (n : ℕ) (c : Corona) : c.iterPhi (n + 1) = phiCorona (c.iterPhi n) :=
  Function.iterate_succ_apply' phiCorona n c

theorem iterPhi_succ' (n : ℕ) (c : Corona) : c.iterPhi (n + 1) = (phiCorona c).iterPhi n :=
  Function.iterate_succ_apply phiCorona n c

theorem iterPhi_add (m n : ℕ) (c : Corona) : c.iterPhi (m + n) = (c.iterPhi n).iterPhi m :=
  Function.iterate_add_apply phiCorona m n c

@[simp] theorem iterPhi_empty (n : ℕ) :
    iterPhi n ⟨empty, isCorona_empty⟩ = ⟨empty, isCorona_empty⟩ := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [iterPhi_succ, ih, phiCorona_empty]

@[simp] theorem iterPhi_compVecCorona_succ (n : ℕ) (c : Corona) (ν : Fin c.1.m → ℤ) :
    (compVecCorona c ν).iterPhi (n + 1) = c.iterPhi n := by
  rw [iterPhi_succ', phiCorona_compVec]

theorem eq_empty_iff (c : Corona) : c = ⟨empty, isCorona_empty⟩ ↔ c.1 = empty :=
  ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

theorem eq_empty_iff_m_eq_one (c : Corona) : c = ⟨empty, isCorona_empty⟩ ↔ c.1.m = 1 :=
  (eq_empty_iff c).trans IdealSet.eq_empty_iff_m_eq_one

theorem nonempty_iff_ne_empty (c : Corona) :
    c.1.carrier.Nonempty ↔ c ≠ ⟨empty, isCorona_empty⟩ := by
  rw [nonempty_iff_two_le_m, ne_eq, eq_empty_iff_m_eq_one]
  have := c.1.one_le_m; omega

theorem compVecCorona_ne_empty (c : Corona) (ν : Fin c.1.m → ℤ) :
    compVecCorona c ν ≠ ⟨empty, isCorona_empty⟩ :=
  (nonempty_iff_ne_empty _).mp (compVecCorona_nonempty c ν)

theorem two_mul_m_phiCorona_le {c : Corona} (hc : c ≠ ⟨empty, isCorona_empty⟩) :
    2 * (phiCorona c).1.m ≤ c.1.m := by
  have h := two_mul_m_phiCorona_add_vecL1Norm ((nonempty_iff_ne_empty c).mpr hc); omega

theorem m_phiCorona_lt {c : Corona} (hc : c ≠ ⟨empty, isCorona_empty⟩) :
    (phiCorona c).1.m < c.1.m := by
  have h2 := two_mul_m_phiCorona_le hc; have h1 := (phiCorona c).1.one_le_m; omega

theorem m_phiCorona_le (c : Corona) : (phiCorona c).1.m ≤ c.1.m := by
  by_cases hc : c = ⟨empty, isCorona_empty⟩
  · subst hc; rw [phiCorona_empty]
  · exact (m_phiCorona_lt hc).le

theorem iterPhi_eq_empty_of_le {c : Corona} {m n : ℕ}
    (hm : c.iterPhi m = ⟨empty, isCorona_empty⟩) (hmn : m ≤ n) :
    c.iterPhi n = ⟨empty, isCorona_empty⟩ := by
  rw [show n = (n - m) + m by omega, iterPhi_add, hm, iterPhi_empty]

private lemma iterPhi_eq_empty_of_m_le :
    ∀ (k : ℕ) (c : Corona), c.1.m ≤ k + 1 → c.iterPhi k = ⟨empty, isCorona_empty⟩
  | 0, c, hk => by
    have := c.1.one_le_m; exact (eq_empty_iff_m_eq_one c).mpr (by omega)
  | k + 1, c, hk => by
    rw [iterPhi_succ']
    by_cases hc : c = ⟨empty, isCorona_empty⟩
    · rw [hc, phiCorona_empty, iterPhi_empty]
    · have hlt := m_phiCorona_lt hc; exact iterPhi_eq_empty_of_m_le k (phiCorona c) (by omega)

/-- Every corona is annihilated by some finite iterate of $\Phi$. -/
theorem iterPhi_card_eq_empty (c : Corona) : c.iterPhi c.1.card = ⟨empty, isCorona_empty⟩ :=
  iterPhi_eq_empty_of_m_le c.1.card c (by rw [m_def, card_def])

theorem exists_iterPhi_eq_empty (c : Corona) : ∃ n : ℕ, c.iterPhi n = ⟨empty, isCorona_empty⟩ :=
  ⟨c.1.card, iterPhi_card_eq_empty c⟩

/-- Height $\mathrm{ht}(c) = \min \{n \mid \Phi^n c = \emptyset\}$ of a corona ((7.9)).
-/
@[expose] noncomputable def height (c : Corona) : ℕ :=
  Nat.find (exists_iterPhi_eq_empty c)

theorem height_def (c : Corona) : c.height = Nat.find (exists_iterPhi_eq_empty c) := rfl

/-- $\Phi^{\mathrm{ht}(c)} c = \emptyset$ ((7.9)). -/
theorem iterPhi_height_eq_empty (c : Corona) : c.iterPhi c.height = ⟨empty, isCorona_empty⟩ :=
  Nat.find_spec (exists_iterPhi_eq_empty c)

/-- Minimal-time characterization of corona height ((7.9)). -/
theorem height_le_iff (c : Corona) (n : ℕ) :
    c.height ≤ n ↔ c.iterPhi n = ⟨empty, isCorona_empty⟩ :=
  ⟨fun h ↦ iterPhi_eq_empty_of_le (iterPhi_height_eq_empty c) h, fun h ↦ Nat.find_le h⟩

theorem iterPhi_ne_empty_of_lt_height {c : Corona} {n : ℕ} (hn : n < c.height) :
    c.iterPhi n ≠ ⟨empty, isCorona_empty⟩ :=
  Nat.find_min (exists_iterPhi_eq_empty c) hn

theorem nonempty_iterPhi_of_lt_height {c : Corona} {n : ℕ} (hn : n < c.height) :
    (c.iterPhi n).1.carrier.Nonempty :=
  (nonempty_iff_ne_empty _).mpr (iterPhi_ne_empty_of_lt_height hn)

theorem height_eq_iff (c : Corona) (n : ℕ) :
    c.height = n ↔
      c.iterPhi n = ⟨empty, isCorona_empty⟩ ∧ ∀ k < n, c.iterPhi k ≠ ⟨empty, isCorona_empty⟩ :=
  Nat.find_eq_iff (exists_iterPhi_eq_empty c)

@[simp] theorem height_empty : height ⟨empty, isCorona_empty⟩ = 0 :=
  (Nat.find_eq_zero (exists_iterPhi_eq_empty ⟨empty, isCorona_empty⟩)).mpr rfl

theorem height_eq_zero_iff (c : Corona) : c.height = 0 ↔ c = ⟨empty, isCorona_empty⟩ :=
  (Nat.find_eq_zero (exists_iterPhi_eq_empty c)).trans (by simp)

theorem height_pos_iff (c : Corona) : 0 < c.height ↔ c ≠ ⟨empty, isCorona_empty⟩ := by
  rw [Nat.pos_iff_ne_zero, ne_eq, height_eq_zero_iff]

theorem height_phiCorona {c : Corona} (hc : c ≠ ⟨empty, isCorona_empty⟩) :
    (phiCorona c).height = c.height - 1 := by
  have hpos := (height_pos_iff c).mpr hc
  have h1 : (phiCorona c).height ≤ c.height - 1 := by
    rw [height_le_iff, ← iterPhi_succ', show c.height - 1 + 1 = c.height by omega]
    exact iterPhi_height_eq_empty c
  have h2 : c.height ≤ (phiCorona c).height + 1 := by
    rw [height_le_iff, iterPhi_succ']; exact iterPhi_height_eq_empty (phiCorona c)
  omega

theorem height_eq_height_phiCorona_add_one {c : Corona} (hc : c ≠ ⟨empty, isCorona_empty⟩) :
    c.height = (phiCorona c).height + 1 := by
  have hpos := (height_pos_iff c).mpr hc; have h := height_phiCorona hc; omega

@[simp] theorem height_compVecCorona (c : Corona) (ν : Fin c.1.m → ℤ) :
    (compVecCorona c ν).height = c.height + 1 := by
  rw [height_eq_height_phiCorona_add_one (compVecCorona_ne_empty c ν), phiCorona_compVec]

theorem height_iterPhi (c : Corona) (n : ℕ) : (c.iterPhi n).height = c.height - n := by
  by_cases hn : c.height ≤ n
  · rw [iterPhi_eq_empty_of_le (iterPhi_height_eq_empty c) hn, height_empty]; omega
  · rw [height_eq_iff]; refine ⟨?_, fun k hk heq ↦ ?_⟩
    · rw [← iterPhi_add, show c.height - n + n = c.height by omega]
      exact iterPhi_height_eq_empty c
    · rw [← iterPhi_add] at heq; exact iterPhi_ne_empty_of_lt_height (by omega) heq

theorem height_le_card (c : Corona) : c.height ≤ c.1.card :=
  (height_le_iff c c.1.card).mpr (iterPhi_card_eq_empty c)

@[simp] theorem height_intIdeal (m : ℤ) : height ⟨intIdeal m, isCorona_intIdeal m⟩ = 1 := by
  have hne : (⟨intIdeal m, isCorona_intIdeal m⟩ : Corona) ≠ ⟨empty, isCorona_empty⟩ := by
    rw [← nonempty_iff_ne_empty]; exact ⟨PosRatPair.one, one_mem_intIdeal m⟩
  have hphi : phiCorona ⟨intIdeal m, isCorona_intIdeal m⟩ = ⟨empty, isCorona_empty⟩ := by
    rw [eq_empty_iff, show (phiCorona ⟨intIdeal m, isCorona_intIdeal m⟩).1 =
      phiIdeal (isStarSet_intIdeal m) from rfl]; ext v; simp
  rw [height_eq_height_phiCorona_add_one hne, hphi, height_empty]

@[simp] theorem height_root : height ⟨root, isCorona_root⟩ = 1 := by
  have h := height_intIdeal 0
  rwa [show (⟨intIdeal 0, isCorona_intIdeal 0⟩ : Corona) = ⟨root, isCorona_root⟩ from
    Subtype.ext intIdeal_zero] at h

/-! ### Part 2: Layer Degrees, DNA Vectors, and `evalDNA` Reconstruction -/

/-- Layer degree $\ell_n = (\Phi^n c).m = \#(\Phi^n c) + 1$
((7.10), (7.12)). -/
@[expose] noncomputable def layerDeg (c : Corona) (n : ℕ) : ℕ := (c.iterPhi n).1.m

lemma layerDeg_def (c : Corona) (n : ℕ) : c.layerDeg n = (c.iterPhi n).1.m := rfl

@[simp] theorem layerDeg_zero (c : Corona) : c.layerDeg 0 = c.1.m := rfl

theorem one_le_layerDeg (c : Corona) (n : ℕ) : 1 ≤ c.layerDeg n := (c.iterPhi n).1.one_le_m

/-- Boundary length at height: $\ell_{\mathrm{ht}(c)} = 1$ ((7.12)). -/
@[simp] theorem layerDeg_eq_empty_at_height (c : Corona) : c.layerDeg c.height = 1 := by
  rw [layerDeg_def, iterPhi_height_eq_empty, m_empty]

theorem layerDeg_of_height_le {c : Corona} {n : ℕ} (hn : c.height ≤ n) : c.layerDeg n = 1 := by
  rw [layerDeg_def, iterPhi_eq_empty_of_le (iterPhi_height_eq_empty c) hn, m_empty]

theorem layerDeg_eq_one_iff (c : Corona) (n : ℕ) : c.layerDeg n = 1 ↔ c.height ≤ n := by
  rw [layerDeg_def, ← eq_empty_iff_m_eq_one, height_le_iff]

theorem layerDeg_phiCorona (c : Corona) (n : ℕ) :
    (phiCorona c).layerDeg n = c.layerDeg (n + 1) := by
  rw [layerDeg_def, layerDeg_def, iterPhi_succ']

@[simp] theorem layerDeg_compVecCorona_succ (c : Corona) (ν : Fin c.1.m → ℤ) (n : ℕ) :
    (compVecCorona c ν).layerDeg (n + 1) = c.layerDeg n := by
  rw [layerDeg_def, layerDeg_def, iterPhi_compVecCorona_succ]

lemma layerDeg_succ_eq (c : Corona) (n : ℕ) :
    c.layerDeg (n + 1) = (phiIdeal (isCorona_isStarSet (c.iterPhi n).2)).m := by
  rw [layerDeg_def, iterPhi_succ, m_phiCorona_eq]

/-- The $(n+1)$-th DNA vector $\lambda_c^{n+1} \in \mathbb{Z}\partial(\Phi^{n+1} c) \cong
\mathbb{Z}^{\ell_{n+1}}$ ((7.10), (7.12)). -/
@[expose] noncomputable def dnaLayer (c : Corona) (n : ℕ) : Fin (c.layerDeg (n + 1)) → ℤ :=
  fun i ↦ lambda (isCorona_isStarSet (c.iterPhi n).2) (i.cast (layerDeg_succ_eq c n))

theorem dnaLayer_apply (c : Corona) (n : ℕ) (i : Fin (c.layerDeg (n + 1))) :
    c.dnaLayer n i =
      lambda (isCorona_isStarSet (c.iterPhi n).2) (i.cast (layerDeg_succ_eq c n)) := rfl

/-- Canonical dependent DNA vector $\lambda_c^{k+1} \in \mathbb{Z}^{\ell_{k+1}}$ for
$k \in \mathrm{Fin}(\mathrm{ht}(c))$ ((7.10)). -/
@[expose] noncomputable def dnaVec (c : Corona) (k : Fin c.height) :
    Fin (c.layerDeg (k.1 + 1)) → ℤ := c.dnaLayer k.1

theorem dnaVec_apply (c : Corona) (k : Fin c.height) (i : Fin (c.layerDeg (k.1 + 1))) :
    c.dnaVec k i = c.dnaLayer k.1 i := rfl

private lemma lambda_iterPhi_congr {x y : Corona} (hxy : x = y)
    {j : Fin (phiIdeal (isCorona_isStarSet x.2)).m}
    {k : Fin (phiIdeal (isCorona_isStarSet y.2)).m} (hjk : j.1 = k.1) :
    lambda (isCorona_isStarSet x.2) j = lambda (isCorona_isStarSet y.2) k := by
  subst hxy; exact congrArg (lambda (isCorona_isStarSet x.2)) (Fin.ext hjk)

theorem dnaLayer_phiCorona (c : Corona) (n : ℕ) (i : Fin ((phiCorona c).layerDeg (n + 1))) :
    (phiCorona c).dnaLayer n i = c.dnaLayer (n + 1) (i.cast (layerDeg_phiCorona c (n + 1))) := by
  rw [dnaLayer_apply, dnaLayer_apply]; exact lambda_iterPhi_congr (iterPhi_succ' n c).symm rfl

theorem dnaLayer_compVecCorona_zero (c : Corona) (ν : Fin c.1.m → ℤ)
    (i : Fin ((compVecCorona c ν).layerDeg 1)) :
    (compVecCorona c ν).dnaLayer 0 i =
      ν (i.cast (by rw [layerDeg_def, iterPhi_one, phiCorona_compVec])) := by
  rw [dnaLayer_apply]
  let i' : Fin c.1.m := i.cast (by rw [layerDeg_def, iterPhi_one, phiCorona_compVec])
  have h := lambda_compVec c.1 ν i'
  change lambda (isStarSet_compVec c.1 ν)
    (i'.cast (congrArg IdealSet.m (phiIdeal_compVec c.1 ν).symm)) = ν i' at h
  rw [← h]; exact congrArg (lambda (isStarSet_compVec c.1 ν)) (Fin.ext rfl)

theorem dnaLayer_compVecCorona_succ (c : Corona) (ν : Fin c.1.m → ℤ) (n : ℕ)
    (i : Fin ((compVecCorona c ν).layerDeg (n + 2))) :
    (compVecCorona c ν).dnaLayer (n + 1) i =
      c.dnaLayer n (i.cast (layerDeg_compVecCorona_succ c ν (n + 1))) := by
  rw [dnaLayer_apply, dnaLayer_apply]
  exact lambda_iterPhi_congr (iterPhi_compVecCorona_succ n c ν) rfl

private lemma vecL1Norm_dnaLayer_phiCorona (c : Corona) (n : ℕ) :
    vecL1Norm ((phiCorona c).dnaLayer n) = vecL1Norm (c.dnaLayer (n + 1)) := by
  have hfun : (phiCorona c).dnaLayer n =
      c.dnaLayer (n + 1) ∘ Fin.cast (layerDeg_phiCorona c (n + 1)) := by
    funext i; exact dnaLayer_phiCorona c n i
  rw [hfun, vecL1Norm_cast]

/-- Layerwise factorization $\Phi^n c = \Phi^{n+1} c \circ \lambda_c^{n+1}$
for $n < \mathrm{ht}(c)$ ((7.10)). -/
theorem iterPhi_eq_compVecCorona_dnaLayer (c : Corona) {n : ℕ} (hn : n < c.height) :
    c.iterPhi n = compVecCorona (c.iterPhi (n + 1)) (c.dnaLayer n) := by
  refine (eq_compVecCorona_lambda (nonempty_iterPhi_of_lt_height hn)).trans ?_
  refine compVecCorona_congr (iterPhi_succ n c).symm fun i ↦ ?_
  exact congrArg (lambda (isCorona_isStarSet (c.iterPhi n).2)) (Fin.ext rfl)

theorem eq_compVecCorona_phiCorona_dnaLayer {c : Corona} (hc : c ≠ ⟨empty, isCorona_empty⟩) :
    c = compVecCorona (phiCorona c) (c.dnaLayer 0) := by
  have h := iterPhi_eq_compVecCorona_dnaLayer c ((height_pos_iff c).mpr hc)
  rw [iterPhi_zero] at h
  exact h.trans (compVecCorona_congr (iterPhi_one c) fun _ ↦
    congrArg (c.dnaLayer 0) (Fin.ext rfl))

/-- Target boundary degree after feeding a DNA list starting from degree `d`. -/
@[expose] def dnaTargetDeg : ℕ → List (Σ d : ℕ, Fin d → ℤ) → ℕ
  | d, [] => d
  | _, ⟨k, ν⟩ :: L => dnaTargetDeg (2 * k + vecL1Norm ν) L

@[simp] theorem dnaTargetDeg_nil (d : ℕ) : dnaTargetDeg d [] = d := rfl

@[simp] theorem dnaTargetDeg_cons (d k : ℕ) (ν : Fin k → ℤ) (L : List (Σ d : ℕ, Fin d → ℤ)) :
    dnaTargetDeg d (⟨k, ν⟩ :: L) = dnaTargetDeg (2 * k + vecL1Norm ν) L := rfl

/-- Compatibility predicate for a DNA list starting from degree `d`:
each vector `⟨k, ν⟩` has length `k = d` and updates the degree to `2 * k + |ν|`. -/
@[expose] def IsValidDNAFrom : ℕ → List (Σ d : ℕ, Fin d → ℤ) → Prop
  | _, [] => True
  | d, ⟨k, ν⟩ :: L => k = d ∧ IsValidDNAFrom (2 * k + vecL1Norm ν) L

@[simp] theorem isValidDNAFrom_nil (d : ℕ) : IsValidDNAFrom d [] ↔ True := Iff.rfl

@[simp] theorem isValidDNAFrom_cons (d k : ℕ) (ν : Fin k → ℤ) (L : List (Σ d : ℕ, Fin d → ℤ)) :
    IsValidDNAFrom d (⟨k, ν⟩ :: L) ↔ k = d ∧ IsValidDNAFrom (2 * k + vecL1Norm ν) L := Iff.rfl

/-- Compatibility predicate for a full corona DNA list starting from $m(\emptyset) = 1$
((7.10)--(7.12)). -/
@[expose] def IsValidDNA (L : List (Σ d : ℕ, Fin d → ℤ)) : Prop := IsValidDNAFrom 1 L

lemma isValidDNA_def (L : List (Σ d : ℕ, Fin d → ℤ)) : IsValidDNA L ↔ IsValidDNAFrom 1 L :=
  Iff.rfl

theorem isValidDNAFrom_append (d : ℕ) (L₁ L₂ : List (Σ d : ℕ, Fin d → ℤ)) :
    IsValidDNAFrom d (L₁ ++ L₂) ↔
      IsValidDNAFrom d L₁ ∧ IsValidDNAFrom (dnaTargetDeg d L₁) L₂ := by
  induction L₁ generalizing d with
  | nil => simp
  | cons a L₁ ih =>
    rcases a with ⟨k, ν⟩
    simp only [List.cons_append, isValidDNAFrom_cons, dnaTargetDeg_cons, ih, and_assoc]

theorem isValidDNAFrom_snoc (d : ℕ) (L : List (Σ d : ℕ, Fin d → ℤ)) (k : ℕ) (ν : Fin k → ℤ) :
    IsValidDNAFrom d (L ++ [⟨k, ν⟩]) ↔ IsValidDNAFrom d L ∧ k = dnaTargetDeg d L := by
  rw [isValidDNAFrom_append]; simp

/-- Folded composition `acc ∘ ν₁ ∘ ... ∘ νᵣ` along a DNA list, falling back to `acc`
when an entry length does not match the current corona degree ((7.11)). -/
@[expose] noncomputable def evalDNAFrom (acc : Corona) : List (Σ d : ℕ, Fin d → ℤ) → Corona
  | [] => acc
  | ⟨k, ν⟩ :: L =>
    if hk : k = acc.1.m then evalDNAFrom (compVecCorona acc (ν ∘ Fin.cast hk.symm)) L else acc

@[simp] theorem evalDNAFrom_nil (acc : Corona) : evalDNAFrom acc [] = acc := rfl

theorem evalDNAFrom_cons_eq {acc : Corona} {k : ℕ} (hk : k = acc.1.m) (ν : Fin k → ℤ)
    (L : List (Σ d : ℕ, Fin d → ℤ)) :
    evalDNAFrom acc (⟨k, ν⟩ :: L) =
      evalDNAFrom (compVecCorona acc (ν ∘ Fin.cast hk.symm)) L := by
  rw [evalDNAFrom]; split_ifs; rfl

/-- Corona reconstruction $\emptyset \circ \lambda_c^{\mathrm{ht}(c)} \circ \cdots \circ
\lambda_c^1$ from a DNA list ((7.11)). -/
@[expose] noncomputable def evalDNA (L : List (Σ d : ℕ, Fin d → ℤ)) : Corona :=
  evalDNAFrom ⟨empty, isCorona_empty⟩ L

lemma evalDNA_def (L : List (Σ d : ℕ, Fin d → ℤ)) :
    evalDNA L = evalDNAFrom ⟨empty, isCorona_empty⟩ L := rfl

@[simp] theorem evalDNA_nil : evalDNA [] = ⟨empty, isCorona_empty⟩ := rfl

theorem m_evalDNAFrom (acc : Corona) (L : List (Σ d : ℕ, Fin d → ℤ))
    (h : IsValidDNAFrom acc.1.m L) :
    (evalDNAFrom acc L).1.m = dnaTargetDeg acc.1.m L := by
  induction L generalizing acc with
  | nil => rfl
  | cons a L ih =>
    rcases a with ⟨k, ν⟩; rcases (isValidDNAFrom_cons _ _ _ _).mp h with ⟨hk, hL⟩
    rw [evalDNAFrom_cons_eq hk, dnaTargetDeg_cons]
    have hm : (compVecCorona acc (ν ∘ Fin.cast hk.symm)).1.m = 2 * k + vecL1Norm ν := by
      rw [m_compVecCorona, vecL1Norm_cast, ← hk]
    exact (ih _ (hm ▸ hL)).trans (by rw [hm])

theorem evalDNAFrom_append (acc : Corona) (L₁ L₂ : List (Σ d : ℕ, Fin d → ℤ))
    (h : IsValidDNAFrom acc.1.m L₁) :
    evalDNAFrom acc (L₁ ++ L₂) = evalDNAFrom (evalDNAFrom acc L₁) L₂ := by
  induction L₁ generalizing acc with
  | nil => rfl
  | cons a L₁ ih =>
    rcases a with ⟨k, ν⟩; rcases (isValidDNAFrom_cons _ _ _ _).mp h with ⟨hk, hL⟩
    rw [List.cons_append, evalDNAFrom_cons_eq hk, evalDNAFrom_cons_eq hk]
    have hm : (compVecCorona acc (ν ∘ Fin.cast hk.symm)).1.m = 2 * k + vecL1Norm ν := by
      rw [m_compVecCorona, vecL1Norm_cast, ← hk]
    exact ih _ (hm ▸ hL)

private lemma m_evalDNA_eq {L : List (Σ d : ℕ, Fin d → ℤ)} (h : IsValidDNAFrom 1 L) :
    (evalDNA L).1.m = dnaTargetDeg 1 L := by
  have h1 : IsValidDNAFrom (⟨empty, isCorona_empty⟩ : Corona).1.m L := by rwa [m_empty]
  simpa [evalDNA_def, m_empty] using m_evalDNAFrom ⟨empty, isCorona_empty⟩ L h1

theorem evalDNA_snoc {L : List (Σ d : ℕ, Fin d → ℤ)} {k : ℕ} {ν : Fin k → ℤ}
    (h : IsValidDNA (L ++ [⟨k, ν⟩])) :
    evalDNA (L ++ [⟨k, ν⟩]) =
      compVecCorona (evalDNA L) (ν ∘ Fin.cast (by
        have hs := (isValidDNAFrom_snoc 1 L k ν).mp h
        exact (hs.2.trans (m_evalDNA_eq hs.1).symm).symm)) := by
  have hs := (isValidDNAFrom_snoc 1 L k ν).mp h
  have h1 : IsValidDNAFrom (⟨empty, isCorona_empty⟩ : Corona).1.m L := by
    rw [m_empty]; exact hs.1
  have hk : k = (evalDNA L).1.m := hs.2.trans (m_evalDNA_eq hs.1).symm
  rw [evalDNA_def, evalDNAFrom_append _ L [⟨k, ν⟩] h1]
  exact evalDNAFrom_cons_eq hk ν []

/-- The d.n.a. list $(\lambda_c^{\mathrm{ht}(c)}, \dots, \lambda_c^1)$ of a corona $c$
((7.10)--(7.12)). -/
@[expose] noncomputable def dnaList (c : Corona) : List (Σ d : ℕ, Fin d → ℤ) :=
  (List.ofFn fun k : Fin c.height ↦ ⟨c.layerDeg (k.1 + 1), c.dnaVec k⟩).reverse

lemma dnaList_def (c : Corona) :
    c.dnaList = (List.ofFn fun k : Fin c.height ↦ ⟨c.layerDeg (k.1 + 1), c.dnaVec k⟩).reverse :=
  rfl

@[simp] theorem length_dnaList (c : Corona) : c.dnaList.length = c.height := by simp [dnaList_def]

@[simp] theorem dnaList_empty : dnaList ⟨empty, isCorona_empty⟩ = [] := by simp [dnaList_def]

private lemma list_ofFn_cast_succ {α : Type*} {m n : ℕ} (h : m = n + 1) (f : Fin m → α) :
    List.ofFn f =
      f (Fin.cast h.symm 0) :: List.ofFn (fun i : Fin n ↦ f (i.succ.cast h.symm)) := by
  have h1 : List.ofFn f = List.ofFn (fun i : Fin (n + 1) ↦ f (i.cast h.symm)) := by
    refine List.ext_getElem (by simp [h]) fun i hi1 hi2 ↦ ?_
    rw [List.getElem_ofFn, List.getElem_ofFn]; exact congrArg f (Fin.ext rfl)
  rw [h1, List.ofFn_succ]

theorem dnaList_eq_snoc_phiCorona {c : Corona} (hc : c ≠ ⟨empty, isCorona_empty⟩) :
    c.dnaList = (phiCorona c).dnaList ++ [⟨c.layerDeg 1, c.dnaLayer 0⟩] := by
  rw [dnaList_def, dnaList_def, list_ofFn_cast_succ (height_eq_height_phiCorona_add_one hc),
    List.reverse_cons]
  congr 2

@[simp] theorem dnaList_compVecCorona (c : Corona) (ν : Fin c.1.m → ℤ) :
    (compVecCorona c ν).dnaList = c.dnaList ++ [⟨c.1.m, ν⟩] := by
  rw [dnaList_eq_snoc_phiCorona (compVecCorona_ne_empty c ν), phiCorona_compVec]; congr 1
  simp only [List.cons.injEq, and_true]
  exact sigma_vec_ext (by rw [layerDeg_def, iterPhi_one, phiCorona_compVec])
    (dnaLayer_compVecCorona_zero c ν)

private theorem isValidDNA_and_evalDNA_aux :
    ∀ (h : ℕ) (c : Corona), c.height = h → IsValidDNA c.dnaList ∧ evalDNA c.dnaList = c
  | 0, c, hc => by
    have hce := (height_eq_zero_iff c).mp hc; subst hce; simp [isValidDNA_def]
  | h + 1, c, hc => by
    have hne : c ≠ ⟨empty, isCorona_empty⟩ := (height_pos_iff c).mp (by omega)
    have hphi_ht : (phiCorona c).height = h := by rw [height_phiCorona hne, hc]; simp
    obtain ⟨hvalid, heval⟩ := isValidDNA_and_evalDNA_aux h (phiCorona c) hphi_ht
    have hsnoc := dnaList_eq_snoc_phiCorona hne
    have hm_phi : (phiCorona c).1.m = dnaTargetDeg 1 (phiCorona c).dnaList := by
      have hm := m_evalDNA_eq hvalid; rwa [heval] at hm
    have hvalid_c : IsValidDNA c.dnaList := by
      rw [hsnoc, isValidDNA_def, isValidDNAFrom_snoc]
      exact ⟨hvalid, by rw [← hm_phi, layerDeg_def, iterPhi_one]⟩
    refine ⟨hvalid_c, ?_⟩
    rw [hsnoc] at hvalid_c ⊢; rw [evalDNA_snoc hvalid_c]
    exact (compVecCorona_congr heval fun _ ↦ congrArg (c.dnaLayer 0) (Fin.ext rfl)).trans
      (eq_compVecCorona_phiCorona_dnaLayer hne).symm

theorem isValidDNA_dnaList (c : Corona) : IsValidDNA c.dnaList :=
  (isValidDNA_and_evalDNA_aux c.height c rfl).1

/-- DNA reconstruction theorem ((7.11)): evaluating the d.n.a. of $c$ recovers $c$. -/
@[simp] theorem evalDNA_dnaList (c : Corona) : evalDNA c.dnaList = c :=
  (isValidDNA_and_evalDNA_aux c.height c rfl).2

/-- Injectivity / uniqueness of DNA representation ((7.11)):
the d.n.a. of `evalDNA L` is `L` for every valid DNA list `L`. -/
theorem dnaList_evalDNA {L : List (Σ d : ℕ, Fin d → ℤ)} (hL : IsValidDNA L) :
    (evalDNA L).dnaList = L := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L a ih =>
    rcases a with ⟨k, ν⟩
    have hs := (isValidDNAFrom_snoc 1 L k ν).mp hL
    have hk : k = (evalDNA L).1.m := hs.2.trans (m_evalDNA_eq hs.1).symm
    rw [evalDNA_snoc hL, dnaList_compVecCorona, ih hs.1]; congr 1
    simp only [List.cons.injEq, and_true]
    exact sigma_vec_ext hk.symm fun _ ↦ by simp [Fin.cast]

theorem height_evalDNA {L : List (Σ d : ℕ, Fin d → ℤ)} (hL : IsValidDNA L) :
    (evalDNA L).height = L.length := by
  rw [← length_dnaList (evalDNA L), dnaList_evalDNA hL]

/-- Canonical bijection between coronas $\mathcal{K}$ and valid DNA lists ((7.11)):
$c \leftrightarrow (\lambda_c^{\mathrm{ht}(c)}, \dots, \lambda_c^1)$. -/
@[expose] noncomputable def coronaEquivDNA :
    Corona ≃ {L : List (Σ d : ℕ, Fin d → ℤ) // IsValidDNA L} where
  toFun c := ⟨c.dnaList, isValidDNA_dnaList c⟩
  invFun L := evalDNA L.1
  left_inv c := evalDNA_dnaList c
  right_inv L := Subtype.ext (dnaList_evalDNA L.2)

/-! ### Part 3: Layer Degree Recursion and Binary-Weighted Expansion -/

/-- Layer degree recursion $\ell_n = 2 \ell_{n+1} + |\lambda_c^{n+1}|$ for $n < \mathrm{ht}(c)$
((7.13)). -/
theorem layerDeg_rec (c : Corona) {n : ℕ} (hn : n < c.height) :
    c.layerDeg n = 2 * c.layerDeg (n + 1) + vecL1Norm (c.dnaLayer n) :=
  (congrArg (fun x : Corona ↦ x.1.m) (iterPhi_eq_compVecCorona_dnaLayer c hn)).trans
    (m_compVecCorona (c.iterPhi (n + 1)) (c.dnaLayer n))

theorem m_eq_two_mul_layerDeg_one_add_norm {c : Corona} (hc : c ≠ ⟨empty, isCorona_empty⟩) :
    c.1.m = 2 * c.layerDeg 1 + vecL1Norm (c.dnaLayer 0) :=
  layerDeg_rec c ((height_pos_iff c).mpr hc)

private theorem m_eq_two_pow_height_add_sum_aux :
    ∀ (h : ℕ) (c : Corona), c.height = h →
      c.1.m = 2 ^ c.height + ∑ n : Fin c.height, 2 ^ n.1 * vecL1Norm (c.dnaLayer n.1)
  | 0, c, hc => by have hce := (height_eq_zero_iff c).mp hc; subst hce; simp
  | h + 1, c, hc => by
    have hne : c ≠ ⟨empty, isCorona_empty⟩ := (height_pos_iff c).mp (by omega)
    have hphi_ht : (phiCorona c).height = h := by rw [height_phiCorona hne, hc]; simp
    have ih := m_eq_two_pow_height_add_sum_aux h (phiCorona c) hphi_ht; rw [hphi_ht] at ih
    have hrec := m_eq_two_mul_layerDeg_one_add_norm hne
    have hdeg1 : c.layerDeg 1 = (phiCorona c).1.m := by rw [layerDeg_def, iterPhi_one]
    have hsum :
        (∑ n : Fin c.height, 2 ^ n.1 * vecL1Norm (c.dnaLayer n.1)) =
          vecL1Norm (c.dnaLayer 0) +
            ∑ n : Fin h, 2 ^ (n.1 + 1) * vecL1Norm ((phiCorona c).dnaLayer n.1) := by
      have hcast :
          (∑ n : Fin c.height, 2 ^ n.1 * vecL1Norm (c.dnaLayer n.1)) =
            ∑ n : Fin (h + 1), 2 ^ n.1 * vecL1Norm (c.dnaLayer n.1) :=
        Equiv.sum_comp (finCongr hc) (fun n : Fin (h + 1) ↦ 2 ^ n.1 * vecL1Norm (c.dnaLayer n.1))
      rw [hcast, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]; congr 1
    rw [hsum, hc]
    have hmul :
        2 * (phiCorona c).1.m =
          2 ^ (h + 1) + ∑ n : Fin h, 2 ^ (n.1 + 1) * vecL1Norm ((phiCorona c).dnaLayer n.1) := by
      rw [ih, mul_add, Finset.mul_sum]; simp_rw [← mul_assoc, ← pow_succ']
    omega

/-- Binary-weighted degree expansion ((7.13)):
$m = \#c + 1 = 2^{\mathrm{ht}(c)} + \sum_{n=0}^{\mathrm{ht}(c)-1} 2^n |\lambda_c^{n+1}|$. -/
theorem m_eq_two_pow_height_add_sum (c : Corona) :
    c.1.m = 2 ^ c.height + ∑ n : Fin c.height, 2 ^ n.1 * vecL1Norm (c.dnaLayer n.1) :=
  m_eq_two_pow_height_add_sum_aux c.height c rfl

private lemma vecL1Norm_dnaLayer_congr {c : Corona} {m n : ℕ} (h : m = n) :
    vecL1Norm (c.dnaLayer m) = vecL1Norm (c.dnaLayer n) := by subst h; rfl

private lemma vecL1Norm_dnaLayer_iterPhi (c : Corona) (k n : ℕ) :
    vecL1Norm ((c.iterPhi k).dnaLayer n) = vecL1Norm (c.dnaLayer (k + n)) := by
  induction k generalizing n with
  | zero => rw [iterPhi_zero]; exact vecL1Norm_dnaLayer_congr (Nat.zero_add n).symm
  | succ k ih =>
    rw [iterPhi_succ, vecL1Norm_dnaLayer_phiCorona, ih (n + 1)]
    exact vecL1Norm_dnaLayer_congr (by omega)

theorem layerDeg_eq_two_pow_sub_add_sum (c : Corona) (k : ℕ) :
    c.layerDeg k =
      2 ^ (c.height - k) +
        ∑ n : Fin (c.height - k), 2 ^ n.1 * vecL1Norm (c.dnaLayer (k + n.1)) := by
  have hm := m_eq_two_pow_height_add_sum (c.iterPhi k)
  rw [height_iterPhi] at hm; rw [layerDeg_def, hm]; congr 1
  exact Finset.sum_congr rfl fun n _ ↦ by rw [vecL1Norm_dnaLayer_iterPhi]

theorem card_eq_m_sub_one (c : Corona) : c.1.card = c.1.m - 1 := by
  rw [m_def, card_def]; omega

/-- Binary-weighted cardinality expansion ((7.13)):
$\#c = 2^{\mathrm{ht}(c)} - 1 + \sum_{n=0}^{\mathrm{ht}(c)-1} 2^n |\lambda_c^{n+1}|$. -/
theorem card_eq_two_pow_height_sub_one_add_sum (c : Corona) :
    c.1.card =
      2 ^ c.height - 1 + ∑ n : Fin c.height, 2 ^ n.1 * vecL1Norm (c.dnaLayer n.1) := by
  rw [card_eq_m_sub_one, m_eq_two_pow_height_add_sum]
  have h1 : 1 ≤ 2 ^ c.height := Nat.one_le_two_pow; omega

private lemma vecL1Norm_zero {m : ℕ} : vecL1Norm (0 : Fin m → ℤ) = 0 := by
  rw [vecL1Norm_def]; simp

/-- Zero-DNA degree corollary ((7.13), Remark 10.13):
if every DNA layer vanishes, then $m = 2^{\mathrm{ht}(c)}$. -/
theorem m_eq_two_pow_of_dna_zero (c : Corona) (h0 : ∀ n : Fin c.height, c.dnaVec n = 0) :
    c.1.m = 2 ^ c.height := by
  rw [m_eq_two_pow_height_add_sum]
  have hsum : (∑ n : Fin c.height, 2 ^ n.1 * vecL1Norm (c.dnaLayer n.1)) = 0 :=
    Finset.sum_eq_zero fun n _ ↦ by
      have hn : c.dnaLayer n.1 = 0 := h0 n; rw [hn, vecL1Norm_zero, mul_zero]
  omega

/-- Zero-DNA cardinality corollary (Remark 10.13):
if every DNA layer vanishes, then $\#c = 2^{\mathrm{ht}(c)} - 1$. -/
theorem card_eq_two_pow_sub_one_of_dna_zero (c : Corona)
    (h0 : ∀ n : Fin c.height, c.dnaVec n = 0) :
    c.1.card = 2 ^ c.height - 1 := by
  rw [card_eq_m_sub_one, m_eq_two_pow_of_dna_zero c h0]

/-- Canonical zero-DNA corona $c(n)$ of height $n$ obtained by repeatedly inserting all mediants
starting from $\emptyset$ (Remark 10.13). -/
@[expose] noncomputable def zeroDNACorona : ℕ → Corona
  | 0 => ⟨empty, isCorona_empty⟩
  | n + 1 => compVecCorona (zeroDNACorona n) 0

@[simp] theorem zeroDNACorona_zero : zeroDNACorona 0 = ⟨empty, isCorona_empty⟩ := rfl

@[simp] theorem zeroDNACorona_succ (n : ℕ) :
    zeroDNACorona (n + 1) = compVecCorona (zeroDNACorona n) 0 := rfl

@[simp] theorem height_zeroDNACorona (n : ℕ) : (zeroDNACorona n).height = n := by
  induction n with
  | zero => exact height_empty
  | succ n ih => rw [zeroDNACorona_succ, height_compVecCorona, ih]

theorem dnaLayer_zeroDNACorona (n k : ℕ) (hk : k < n) :
    (zeroDNACorona n).dnaLayer k = 0 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      change (compVecCorona (zeroDNACorona n) 0).dnaLayer 0 = 0
      funext i; rw [dnaLayer_compVecCorona_zero]; rfl
    | succ k' =>
      change (compVecCorona (zeroDNACorona n) 0).dnaLayer (k' + 1) = 0
      funext i; rw [dnaLayer_compVecCorona_succ]; exact congrFun (ih k' (by omega)) _

theorem dnaVec_zeroDNACorona (n : ℕ) (k : Fin (zeroDNACorona n).height) :
    (zeroDNACorona n).dnaVec k = 0 :=
  dnaLayer_zeroDNACorona n k.1 (Nat.lt_of_lt_of_eq k.2 (height_zeroDNACorona n))

@[simp] theorem m_zeroDNACorona (n : ℕ) : (zeroDNACorona n).1.m = 2 ^ n := by
  rw [m_eq_two_pow_of_dna_zero _ (dnaVec_zeroDNACorona n), height_zeroDNACorona]

@[simp] theorem card_zeroDNACorona (n : ℕ) : (zeroDNACorona n).1.card = 2 ^ n - 1 := by
  rw [card_eq_two_pow_sub_one_of_dna_zero _ (dnaVec_zeroDNACorona n), height_zeroDNACorona]

theorem eq_zeroDNACorona_of_dna_zero (c : Corona) (h0 : ∀ n : Fin c.height, c.dnaVec n = 0) :
    c = zeroDNACorona c.height := by
  suffices h : ∀ (m : ℕ) (x : Corona), x.height = m →
      (∀ n : Fin x.height, x.dnaVec n = 0) → x = zeroDNACorona m from h c.height c rfl h0
  intro m; induction m with
  | zero => intro x hx _; exact (height_eq_zero_iff x).mp hx
  | succ m ih =>
    intro x hx hx0
    have hne : x ≠ ⟨empty, isCorona_empty⟩ := (height_pos_iff x).mp (by omega)
    have hphi_ht : (phiCorona x).height = m := by rw [height_phiCorona hne, hx]; simp
    have hphi_0 : ∀ n : Fin (phiCorona x).height, (phiCorona x).dnaVec n = 0 := fun n ↦ by
      funext i; rw [dnaVec_apply, dnaLayer_phiCorona]
      exact congrFun (hx0 ⟨n.1 + 1, by omega⟩) _
    have hdna0 : x.dnaLayer 0 = 0 := hx0 ⟨0, by omega⟩
    rw [eq_compVecCorona_phiCorona_dnaLayer hne, hdna0, zeroDNACorona_succ]
    exact compVecCorona_congr (ih (phiCorona x) hphi_ht hphi_0) fun _ ↦ rfl

theorem intIdeal_eq_compVecCorona (m : ℤ) :
    (⟨intIdeal m, isCorona_intIdeal m⟩ : Corona) =
      compVecCorona ⟨empty, isCorona_empty⟩ (fun _ ↦ m) := by
  apply Subtype.ext; change intIdeal m = empty.compVec (fun _ ↦ m); rw [compVec_def, empty_comp]

@[simp] theorem dnaList_intIdeal (m : ℤ) :
    dnaList ⟨intIdeal m, isCorona_intIdeal m⟩ = [⟨1, fun _ ↦ m⟩] := by
  rw [intIdeal_eq_compVecCorona m, dnaList_compVecCorona, dnaList_empty, List.nil_append]; rfl

end Corona

end IdealSet

end Papers.arxiv_2105_14537

end
