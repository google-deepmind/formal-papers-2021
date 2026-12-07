module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John T. Griesmer, "Separating topological recurrence from measurable recurrence: exposition and
extension of Kriz's example", arXiv:2108.01642 (v4), https://arxiv.org/abs/2108.01642.
Original paper copyright (c) 2021 John T. Griesmer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2108_01642.BohrHamming
public import Papers.arxiv_2108_01642.PieceAssembly

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Separating Chromatic and Bohr Recurrence from Density Recurrence

Assembly of finite chromatically recurrent $\delta$-nonrecurrent integer pieces, the inductive
multi-scale block tower in difference sets $E - E$, Kriz's separation of chromatic recurrence from
density recurrence on $\mathbb{Z}$ and inside $E - E$, and the Bohr-recurrence consequences, all
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_01642.intUpperDensity_nonpos`:
  vanishing upper asymptotic density $\overline{d}(\{n \in \mathbb{Z} : n \le 0\}) = 0$.
- `Papers.arxiv_2108_01642.exists_finite_pos_isChromaticRecurrentK_and_isIntNonrecurrent`,
  `Papers.arxiv_2108_01642.exists_finite_isChromaticRecurrentK_and_isIntNonrecurrent`:
  existence of finite $k$-chromatically recurrent $\delta$-nonrecurrent subsets of $\mathbb{Z}$.
- `exists_finite_pos_isIntNonrecurrent_intDilate_subset_sub_isChromaticRecurrentK`:
  existence of finite positive $\delta$-nonrecurrent sets $S$ whose dilate $mS \subseteq E - E$ is
  $k$-chromatically recurrent.
- `Papers.arxiv_2108_01642.exists_isFinBlockNonrecurrent_singleton`,
  `Papers.arxiv_2108_01642.exists_subset_sub_isChromaticRecurrent_and_disjoint_sub_of_pos`:
  repaired singleton base block and inductive union construction producing $S \subseteq E - E$ and
  $C \subseteq \mathbb{Z}$ with $\overline{d}(C) \ge \delta$ and $(C - C) \cap S = \varnothing$.
- `Papers.arxiv_2108_01642.exists_subset_sub_isChromaticRecurrent_and_isIntNonrecurrent`,
  `Papers.arxiv_2108_01642.exists_subset_sub_isChromaticRecurrent_and_not_isDensityRecurrent`,
  `Papers.arxiv_2108_01642.exists_isChromaticRecurrent_and_isIntNonrecurrent`,
  `Papers.arxiv_2108_01642.exists_isChromaticRecurrent_and_not_isDensityRecurrent`:
  Kriz's separation of chromatic recurrence from density recurrence inside $E - E$ and in
  $\mathbb{Z}$.
- `Papers.arxiv_2108_01642.IsChromaticRecurrent.isBohrRecurrent`,
  `Papers.arxiv_2108_01642.exists_subset_sub_isBohrRecurrent_and_not_isDensityRecurrent`,
  `Papers.arxiv_2108_01642.exists_ssubset_sub_isBohrRecurrent_and_not_isDensityRecurrent`,
  `Papers.arxiv_2108_01642.exists_isBohrRecurrent_and_not_isDensityRecurrent`,
  `Papers.arxiv_2108_01642.isDensityRecurrent_sub_self`,
  `Papers.arxiv_2108_01642.isDensityRecurrent_sub_self_diff_zero`:
  Bohr recurrence of chromatically recurrent sets, Bohr-recurrent non-density-recurrent subsets of
  $E - E$, and density recurrence of $E - E$ and $(E - E) \setminus \{0\}$.
- `Papers.arxiv_2108_01642.HereditaryChromaticRecurrenceConjecture`,
  `Papers.arxiv_2108_01642.ChromaticTildeHRecurrenceConjecture`:
  open conjectures from Section 8.

## Source correspondence

Corresponds to John T. Griesmer, *Separating topological recurrence from measurable recurrence:
exposition and extension of Kriz's example*, `arXiv:2108.01642v4`:

- Section 1 (`KrizInDiff_revised_denseness.tex`, L72--74, L98--100, L120--122):
  `\label{thm:Kriz}`, and the remark $\overline{d}(-\mathbb{N}) = 0$.
- Sections 3.2--3.3 (L444--491): `\label{lem:FinitePiecesExist}`,
  and the inductive assembly proofs of `\label{thm:Kriz}` and `\label{thm:KrizInSminusS}`.
- Section 6 (`\label{sec:PiecesProofs}`, L791, L808--815): proofs of
  `\label{lem:FinitePiecesExist}` and `\label{lem:PiecesInSminusS}`.
- Section 8 (`\label{sec:Questions}`, L1001--1031): `\label{conj:Hereditary}`, the
  $C\sqrt{d}$ intersection conjecture, Bohr recurrence, and
  `\label{cor:Bohr}`.

## Formalization Notes

In `arXiv:2108.01642v4`, Section 3.2 (line 458) chooses base-step parameters $S_1 = \{1\}$,
$m_1 = 2$, $C_1 = \{0\}$, for which $C_1 + S_1 + S_1 = \{2\} \not\subseteq \{0, 1\}$, and
Section 3.3 (line 488) chooses $S_1 = \{t\}$ ($t > (1/2 - \delta)^{-1} > 2$),
$C_1 = \{0, \dots, t - 2\}$, $m_1 = 2t$, for which $C_1 + S_1 + S_1$ contains $2t \notin
\{0, \dots, 2t - 1\}$. Both base steps are repaired uniformly by
`exists_isFinBlockNonrecurrent_singleton`, taking $m_1 = (2N + 1)t$ and
$C_1 = \bigcup_{q=0}^{N-1} (2qt + \{0, \dots, t - 1\})$ for $N \ge 1$ with $\delta(2N + 1) < N$.
-/

public section

namespace Papers.arxiv_2108_01642

open Filter Finset Function
open scoped Pointwise Topology

/-! ### 1. Upper Density of Nonpositive Integers -/

section NonposDensity

/-- The set of nonpositive integers has upper asymptotic density $0$. -/
theorem intUpperDensity_nonpos : intUpperDensity {n : ℤ | n ≤ 0} = 0 := by
  rw [intUpperDensity_def]
  refine Dynamics.upperNaturalDensity_eq_zero_of_finite ((Set.finite_singleton 0).subset ?_)
  intro m hm
  change (m : ℤ) ≤ 0 at hm
  rw [Set.mem_singleton_iff]
  omega

/-- The image $-\mathbb{N} = \{-n : n \in \mathbb{N}\}$ has upper asymptotic density $0$. -/
theorem intUpperDensity_neg_nat :
    intUpperDensity ((fun n : ℕ ↦ -(n : ℤ)) '' Set.univ) = 0 := by
  refine le_antisymm ((intUpperDensity_mono ?_).trans_eq intUpperDensity_nonpos)
    (intUpperDensity_nonneg _)
  rintro _ ⟨n, -, rfl⟩
  change -(n : ℤ) ≤ 0
  omega

end NonposDensity

/-! ### 2. Finite Chromatically Recurrent Nonrecurrent Pieces -/

section FinitePieces

private lemma zero_notMem_of_isIntNonrecurrent {δ : ℝ} (hδ : 0 ≤ δ) {S : Set ℤ}
    (hS : IsIntNonrecurrent δ S) : (0 : ℤ) ∉ S := by
  rw [isIntNonrecurrent_def] at hS
  obtain ⟨A, hA_dens, hA_disj⟩ := hS
  obtain ⟨a, ha⟩ := (infinite_of_intUpperDensity_pos (lt_of_le_of_lt hδ hA_dens)).nonempty
  exact fun h0 ↦ Set.disjoint_left.mp hA_disj (by simpa using Set.sub_mem_sub ha ha) h0

private lemma ncard_Ico_int (a b : ℤ) : (Set.Ico a b).ncard = (b - a).toNat := by
  have heq : Set.Ico a b = ((Finset.Ico a b : Finset ℤ) : Set ℤ) := by ext x; simp
  rw [heq, Set.ncard_coe_finset, Int.card_Ico]

private lemma add_mul_inj_of_mem_Ico {M : ℤ} {r₁ r₂ q₁ q₂ : ℤ}
    (hr₁ : r₁ ∈ Set.Ico 0 M) (hr₂ : r₂ ∈ Set.Ico 0 M)
    (heq : r₁ + q₁ * M = r₂ + q₂ * M) : r₁ = r₂ ∧ q₁ = q₂ := by
  simp only [Set.mem_Ico] at hr₁ hr₂
  have hq : q₁ = q₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : q₁ + 1 ≤ q₂ := hlt; nlinarith
    · have : q₂ + 1 ≤ q₁ := hgt; nlinarith
  exact ⟨by subst hq; linarith, hq⟩

/-- For every $k \in \mathbb{N}$ and $\delta < 1/2$, there exists a finite set of strictly positive
integers $S \subseteq \mathbb{Z}$ that is $k$-chromatically recurrent and $\delta$-nonrecurrent. -/
theorem exists_finite_pos_isChromaticRecurrentK_and_isIntNonrecurrent (k : ℕ) {δ : ℝ}
    (hδ : δ < 1 / 2) :
    ∃ S : Set ℤ, S.Finite ∧ (∀ s ∈ S, 0 < s) ∧ IsChromaticRecurrentK k S ∧
      IsIntNonrecurrent δ S := by
  let δ' : ℝ := max δ (1 / 4)
  have hδ'_pos : 0 < δ' := lt_max_of_lt_right (by norm_num)
  have hδ'_lt : δ' < 1 / 2 := max_lt hδ (by norm_num)
  obtain ⟨d, ε, hε, hnonrec⟩ :=
    (tildeH_eventually_exists_isIntNonrecurrent hδ'_lt (2 * k + 1)).exists
  obtain ⟨α, hα_img⟩ := exists_dense_zsmul_image (Set.infinite_univ : (Set.univ : Set ℤ).Infinite) d
  have hα : Dense (Set.range fun n : ℤ ↦ n • α) := by simpa using hα_img
  obtain ⟨S₀, hS₀_sub, hS₀_chrom⟩ :=
    exists_finset_subset_tildeH_isChromaticRecurrentK (k := k) hα hε
  let S : Set ℤ := natAbsImage (S₀ : Set ℤ)
  have hS_nonrec' : IsIntNonrecurrent δ' S :=
    ((hnonrec α).anti_set hS₀_sub).natAbsImage
  have h0_not : (0 : ℤ) ∉ S := zero_notMem_of_isIntNonrecurrent hδ'_pos.le hS_nonrec'
  refine ⟨S, natAbsImage_finite S₀.finite_toSet, ?_,
    hS₀_chrom.natAbsImage.anti_k (by omega), hS_nonrec'.mono_delta (le_max_left _ _)⟩
  intro s hs
  exact lt_of_le_of_ne (natAbsImage_subset_nonneg _ hs) (fun h0 ↦ h0_not (h0 ▸ hs))

/-- For every $k \in \mathbb{N}$ and $\delta < 1/2$, there exists a finite subset
$S \subseteq \mathbb{Z}$ that is $k$-chromatically recurrent and $\delta$-nonrecurrent. -/
theorem exists_finite_isChromaticRecurrentK_and_isIntNonrecurrent (k : ℕ) {δ : ℝ}
    (hδ : δ < 1 / 2) :
    ∃ S : Set ℤ, S.Finite ∧ IsChromaticRecurrentK k S ∧ IsIntNonrecurrent δ S := by
  obtain ⟨S, hfin, -, hchrom, hnonrec⟩ :=
    exists_finite_pos_isChromaticRecurrentK_and_isIntNonrecurrent k hδ
  exact ⟨S, hfin, hchrom, hnonrec⟩

/-- For all $k, m \in \mathbb{N}$, $\delta < 1/2$, and infinite $E \subseteq \mathbb{Z}$, there
exists a finite set $S$ of strictly positive integers that is $\delta$-nonrecurrent and satisfies
$mS \subseteq E - E$ with $mS$ being $k$-chromatically recurrent. -/
theorem exists_finite_pos_isIntNonrecurrent_intDilate_subset_sub_isChromaticRecurrentK
    (k m : ℕ) {δ : ℝ} (hδ : δ < 1 / 2) {E : Set ℤ} (hE : E.Infinite) :
    ∃ S : Set ℤ, S.Finite ∧ (∀ s ∈ S, 0 < s) ∧ IsIntNonrecurrent δ S ∧
      intDilate m S ⊆ E - E ∧ IsChromaticRecurrentK k (intDilate m S) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨S, hS_fin, hS_pos, hS_chrom1, hS_nonrec⟩ :=
      exists_finite_pos_isChromaticRecurrentK_and_isIntNonrecurrent 1 hδ
    obtain ⟨a, b, -, hba⟩ := (isChromaticRecurrentK_def 1 S).mp hS_chrom1 (fun _ ↦ 0)
    have h0_mem : (0 : ℤ) ∈ intDilate 0 S := mem_intDilate.mpr ⟨b - a, hba, by simp⟩
    have hsub : intDilate 0 S ⊆ E - E := by
      intro x hx
      obtain ⟨n, -, hn⟩ := mem_intDilate.mp hx
      simp only [Nat.cast_zero, zero_mul] at hn
      exact hn ▸ Set.Nonempty.zero_mem_sub hE.nonempty
    exact ⟨S, hS_fin, hS_pos, hS_nonrec, hsub, isChromaticRecurrentK_of_zero_mem k h0_mem⟩
  · let Er : ℕ → Set ℤ := fun r ↦ {x ∈ E | x % (m : ℤ) = (r : ℤ)}
    have hE_eq : E = ⋃ r ∈ Finset.range m, Er r := by
      ext x
      simp only [Er, Set.mem_iUnion, Finset.mem_range, Set.mem_sep_iff]
      refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx, _⟩ ↦ hx⟩
      have hmod_nn : 0 ≤ x % (m : ℤ) := Int.emod_nonneg x (by positivity)
      have hmod_lt : x % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos x (by positivity)
      exact ⟨(x % (m : ℤ)).toNat, by omega, hx, (Int.toNat_of_nonneg hmod_nn).symm⟩
    have hex_inf : ∃ r ∈ Finset.range m, (Er r).Infinite := by
      by_contra! hfin
      exact hE (hE_eq ▸ (Finset.range m).finite_toSet.biUnion hfin)
    obtain ⟨r, -, hE'⟩ := hex_inf
    let E' : Set ℤ := Er r
    have hE'_sub : E' ⊆ E := Set.sep_subset _ _
    have hE'_dvd : ∀ s ∈ E' - E', (m : ℤ) ∣ s := by
      intro s hs
      obtain ⟨a, ⟨-, ha⟩, b, ⟨-, hb⟩, rfl⟩ := Set.mem_sub.mp hs
      refine ⟨a / (m : ℤ) - b / (m : ℤ), ?_⟩
      have h1 := Int.emod_add_mul_ediv a (m : ℤ)
      have h2 := Int.emod_add_mul_ediv b (m : ℤ)
      linarith
    let δ' : ℝ := max δ (1 / 4)
    have hδ'_pos : 0 < δ' := lt_max_of_lt_right (by norm_num)
    have hδ'_lt : δ' < 1 / 2 := max_lt hδ (by norm_num)
    obtain ⟨d, ε, hε, hnonrec⟩ :=
      (tildeH_eventually_exists_isIntNonrecurrent hδ'_lt (2 * k + 1)).exists
    obtain ⟨α, hE'α⟩ := exists_dense_zsmul_image hE' d
    obtain ⟨S₀, hS₀_sub, hS₀_chrom⟩ :=
      exists_finset_subset_tildeH_inter_sub_isChromaticRecurrentK (k := k) hE'α hε
    let S₁ : Set ℤ := natAbsImage (S₀ : Set ℤ)
    have hS₁_fin : S₁.Finite := natAbsImage_finite S₀.finite_toSet
    have hS₁_sub_E' : S₁ ⊆ E' - E' :=
      natAbsImage_subset_sub (hS₀_sub.trans Set.inter_subset_right)
    have hS₁_sub_E : S₁ ⊆ E - E :=
      hS₁_sub_E'.trans (Set.sub_subset_sub hE'_sub hE'_sub)
    have hS₁_dvd : ∀ s ∈ S₁, (m : ℤ) ∣ s := fun s hs ↦ hE'_dvd s (hS₁_sub_E' hs)
    have hS₁_nonrec' : IsIntNonrecurrent δ' S₁ :=
      ((hnonrec α).anti_set (hS₀_sub.trans Set.inter_subset_left)).natAbsImage
    have h0_not_S₁ : (0 : ℤ) ∉ S₁ := zero_notMem_of_isIntNonrecurrent hδ'_pos.le hS₁_nonrec'
    have hS₁_pos : ∀ s ∈ S₁, 0 < s := fun s hs ↦
      lt_of_le_of_ne (natAbsImage_subset_nonneg _ hs) (fun h0 ↦ h0_not_S₁ (h0 ▸ hs))
    have hS₁_chrom : IsChromaticRecurrentK k S₁ := hS₀_chrom.natAbsImage.anti_k (by omega)
    let S : Set ℤ := intQuotientSet S₁ m
    have hdil : intDilate m S = S₁ := intDilate_intQuotientSet_eq hm hS₁_dvd
    refine ⟨S, intQuotientSet_finite hm hS₁_fin, ?_,
      (hS₁_nonrec'.intQuotientSet m).mono_delta (le_max_left _ _),
      hdil ▸ hS₁_sub_E, hdil ▸ hS₁_chrom⟩
    intro s hs
    exact pos_of_mul_pos_right (hS₁_pos ((m : ℤ) * s) (mem_intQuotientSet.mp hs))
      (Nat.cast_nonneg m)

end FinitePieces

/-! ### 3. Repaired Base Block and Inductive Multi-Scale Piece Tower -/

section InductiveTower

/-- For every $\delta < 1/2$ and integer $t \ge 1$, the singleton $\{t\}$ is $1$-chromatically
recurrent and admits a finite-block $\delta$-nonrecurrence configuration $(C, m)$. -/
theorem exists_isFinBlockNonrecurrent_singleton {δ : ℝ} (hδ : δ < 1 / 2) {t : ℤ} (ht : 1 ≤ t) :
    ∃ C : Set ℤ, ∃ m : ℕ, IsChromaticRecurrentK 1 ({t} : Set ℤ) ∧
      IsFinBlockNonrecurrent δ ({t} : Set ℤ) C m := by
  have hchrom : IsChromaticRecurrentK 1 ({t} : Set ℤ) :=
    (isChromaticRecurrentK_def 1 _).mpr fun f ↦ ⟨0, t, Subsingleton.elim (f 0) (f t), by simp⟩
  have h12 : 0 < 1 - 2 * δ := by linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 0 (δ / (1 - 2 * δ)))
  let N : ℕ := N₀ + 1
  have hN_gt : δ / (1 - 2 * δ) < (N : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_trans hN₀ (by exact_mod_cast Nat.lt_succ_self N₀))
  have hδN : δ * (2 * (N : ℝ) + 1) < (N : ℝ) := by
    have hlt := (div_lt_iff₀ h12).mp hN_gt; nlinarith
  let m : ℕ := (2 * N + 1) * t.toNat
  have ht_nat : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg (by omega)
  have hm_int : (m : ℤ) = (2 * (N : ℤ) + 1) * t := by dsimp only [m]; push_cast; rw [ht_nat]
  let ψ : ℤ × ℤ → ℤ := fun p ↦ p.2 + p.1 * (2 * t)
  let P : Set (ℤ × ℤ) := Set.Ico 0 (N : ℤ) ×ˢ Set.Ico 0 t
  let C : Set ℤ := ψ '' P
  have hψ_inj : Set.InjOn ψ P := by
    rintro ⟨q₁, r₁⟩ ⟨_, hr₁⟩ ⟨q₂, r₂⟩ ⟨_, hr₂⟩ heq
    obtain ⟨hr_eq, hq_eq⟩ := add_mul_inj_of_mem_Ico (M := 2 * t)
      ⟨hr₁.1, by linarith [hr₁.2]⟩ ⟨hr₂.1, by linarith [hr₂.2]⟩ heq
    exact Prod.ext hq_eq hr_eq
  refine ⟨C, m, hchrom, isFinBlockNonrecurrent_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro _ ⟨⟨q, r⟩, ⟨⟨hq0, hqN⟩, ⟨hr0, hrt⟩⟩, rfl⟩
    have hq_le : q ≤ (N : ℤ) - 1 := by omega
    exact ⟨by dsimp only [ψ]; nlinarith, by rw [hm_int]; dsimp only [ψ]; nlinarith⟩
  · rw [hψ_inj.ncard_image, Set.ncard_prod, ncard_Ico_int, ncard_Ico_int]
    simp only [sub_zero, Int.toNat_natCast]
    have ht_real : ((t.toNat : ℕ) : ℝ) = (t : ℝ) := by exact_mod_cast ht_nat
    have hm_real : (m : ℝ) = (2 * (N : ℝ) + 1) * (t : ℝ) := by exact_mod_cast hm_int
    push_cast; rw [ht_real, hm_real]
    nlinarith [mul_lt_mul_of_pos_right hδN (by positivity : (0 : ℝ) < (t : ℝ))]
  · rw [Set.disjoint_left]
    rintro _ ⟨⟨q₁, r₁⟩, ⟨_, hr₁⟩, heq₁⟩ hxCt
    obtain ⟨_, ⟨⟨q₂, r₂⟩, ⟨_, hr₂⟩, rfl⟩, s, hs, rfl⟩ := Set.mem_add.mp hxCt
    rw [Set.mem_Ico] at hr₁ hr₂
    rw [Set.mem_singleton_iff] at hs; rw [hs] at heq₁
    have heq : r₁ + q₁ * (2 * t) = (r₂ + t) + q₂ * (2 * t) := by
      dsimp only [ψ] at heq₁; linarith
    obtain ⟨hr_eq, -⟩ := add_mul_inj_of_mem_Ico (M := 2 * t)
      ⟨hr₁.1, by linarith⟩ ⟨by linarith, by linarith⟩ heq
    linarith
  · intro x hx
    obtain ⟨_, ⟨⟨q, r⟩, ⟨⟨hq0, hqN⟩, ⟨hr0, hrt⟩⟩, rfl⟩, s, hs, rfl⟩ := Set.mem_add.mp hx
    rw [Set.mem_singleton_iff] at hs; rw [hs]
    have hq_le : q ≤ (N : ℤ) - 1 := by omega
    exact ⟨by dsimp only [ψ]; nlinarith, by rw [hm_int]; dsimp only [ψ]; nlinarith⟩
  · intro x hx
    obtain ⟨y, hy, s₂, hs₂, rfl⟩ := Set.mem_add.mp hx
    obtain ⟨_, ⟨⟨q, r⟩, ⟨⟨hq0, hqN⟩, ⟨hr0, hrt⟩⟩, rfl⟩, s₁, hs₁, rfl⟩ := Set.mem_add.mp hy
    rw [Set.mem_singleton_iff] at hs₁ hs₂; rw [hs₁, hs₂]
    have hq_le : q ≤ (N : ℤ) - 1 := by omega
    exact ⟨by dsimp only [ψ]; nlinarith, by rw [hm_int]; dsimp only [ψ]; nlinarith⟩

private def IsTowerStage (E : Set ℤ) (δ : ℝ) (k : ℕ) (S C : Set ℤ) (m : ℕ) : Prop :=
  S.Finite ∧ (∀ s ∈ S, 0 < s) ∧ S ⊆ E - E ∧ IsChromaticRecurrentK (k + 1) S ∧
    IsFinBlockNonrecurrent δ S C m

private lemma exists_next_towerStage {E : Set ℤ} (hE : E.Infinite) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {k : ℕ} {S C : Set ℤ} {m : ℕ}
    (hstage : IsTowerStage E δ k S C m) :
    ∃ S' C' : Set ℤ, ∃ m' : ℕ, S ⊆ S' ∧ C ⊆ C' ∧ m < m' ∧
      IsTowerStage E δ (k + 1) S' C' m' := by
  obtain ⟨hS_fin, hS_pos, hS_sub, -, hC_block⟩ := hstage
  have hm_pos : 0 < m := hC_block.pos_m
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  obtain ⟨hC_Ico, hC_card, hC_disj, hCS_Ico, hCSS_Ico⟩ := isFinBlockNonrecurrent_iff.mp hC_block
  have hδ_lt_div : δ < (C.ncard : ℝ) / (m : ℝ) := (lt_div_iff₀ hm_real).mpr hC_card
  let δk : ℝ := min (((C.ncard : ℝ) / (m : ℝ) + δ) / 2) ((1 / 2 + δ) / 2)
  have hδ_lt_δk : δ < δk := lt_min (by linarith) (by linarith)
  have hδk0 : 0 < δk := hδ0.trans hδ_lt_δk
  have hδk1 : δk < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hδk_lt_div : δk < (C.ncard : ℝ) / (m : ℝ) :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hC_block_δk : IsFinBlockNonrecurrent δk S C m :=
    isFinBlockNonrecurrent_iff.mpr
      ⟨hC_Ico, (lt_div_iff₀ hm_real).mp hδk_lt_div, hC_disj, hCS_Ico, hCSS_Ico⟩
  let η : ℝ := (δ / (2 * δk) + 1 / 2) / 2
  have hdiv_lt : δ / (2 * δk) < 1 / 2 :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δk)).mpr (by linarith)
  have hη0 : 0 < η := by
    have : 0 < δ / (2 * δk) := by positivity
    dsimp only [η]; linarith
  have hη1 : η < 1 / 2 := by dsimp only [η]; linarith
  have hδ_le_prod : δ ≤ 2 * δk * η := by
    have h2δk : (2 * δk : ℝ) ≠ 0 := by positivity
    have heq : 2 * δk * η = (δ + δk) / 2 := by dsimp only [η]; field_simp
    linarith
  obtain ⟨F, hF_fin, hF_pos, hF_nonrec, hF_sub, hF_chrom⟩ :=
    exists_finite_pos_isIntNonrecurrent_intDilate_subset_sub_isChromaticRecurrentK
      (k + 2) m hη1 hE
  obtain ⟨l, hl2, C', hCC', hC'_block⟩ :=
    ((eventually_ge_atTop 2).and
      (eventually_exists_isFinBlockNonrecurrent_union_intDilate hδk0 hδk1 hη0 hη1
        hS_fin hF_fin (fun s hs ↦ (hS_pos s hs).le) (fun f hf ↦ (hF_pos f hf).le)
        hC_block_δk.isIntNonrecurrent hF_nonrec hC_block_δk)).exists
  refine ⟨S ∪ intDilate m F, C', l * m, Set.subset_union_left, hCC', by nlinarith,
    hS_fin.union (intDilate_finite hF_fin), ?_, Set.union_subset hS_sub hF_sub,
    hF_chrom.mono Set.subset_union_right, hC'_block.mono_delta hδ_le_prod⟩
  rintro s (hs | hs)
  · exact hS_pos s hs
  · obtain ⟨f, hf, rfl⟩ := mem_intDilate.mp hs
    exact mul_pos (Nat.cast_pos.mpr hm_pos) (hF_pos f hf)

/-- For every infinite subset $E \subseteq \mathbb{Z}$ and $\delta \in (0, 1/2)$, there exist a
chromatically recurrent subset $S \subseteq E - E$ of strictly positive integers and a subset
$C \subseteq \mathbb{Z}$ with $\overline{d}(C) \ge \delta$ and $(C - C) \cap S = \varnothing$. -/
theorem exists_subset_sub_isChromaticRecurrent_and_disjoint_sub_of_pos {E : Set ℤ}
    (hE : E.Infinite) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ S C : Set ℤ, (∀ s ∈ S, 0 < s) ∧ S ⊆ E - E ∧ IsChromaticRecurrent S ∧
      δ ≤ intUpperDensity C ∧ Disjoint (C - C) S := by
  classical
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := hE.nontrivial
  let t : ℤ := ((e₁ - e₂).natAbs : ℤ)
  have ht1 : 1 ≤ t := by
    have hne0 : (e₁ - e₂).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)
    dsimp only [t]; omega
  have ht_sub : ({t} : Set ℤ) ⊆ E - E := by
    have hnat : natAbsImage ({e₁ - e₂} : Set ℤ) ⊆ E - E :=
      natAbsImage_subset_sub (Set.singleton_subset_iff.mpr (Set.sub_mem_sub he₁ he₂))
    intro x hx
    exact hnat (Set.mem_singleton_iff.mp hx ▸ mem_natAbsImage.mpr
      ⟨e₁ - e₂, Set.mem_singleton _, rfl⟩)
  obtain ⟨C₀, m₀, hchrom₀, hblock₀⟩ := exists_isFinBlockNonrecurrent_singleton hδ1 ht1
  have hstage₀ : IsTowerStage E δ 0 ({t} : Set ℤ) C₀ m₀ :=
    ⟨Set.finite_singleton t, fun s hs ↦ by rw [Set.mem_singleton_iff.mp hs]; omega,
      ht_sub, hchrom₀, hblock₀⟩
  let StepType (k : ℕ) := { x : Set ℤ × Set ℤ × ℕ // IsTowerStage E δ k x.1 x.2.1 x.2.2 }
  let stepFn : ∀ k : ℕ, (x : StepType k) →
      { y : StepType (k + 1) // x.1.1 ⊆ y.1.1 ∧ x.1.2.1 ⊆ y.1.2.1 ∧ x.1.2.2 < y.1.2.2 } :=
    fun k x ↦
      let h := exists_next_towerStage hE hδ0 hδ1 x.2
      ⟨⟨(h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose),
        h.choose_spec.choose_spec.choose_spec.2.2.2⟩,
        h.choose_spec.choose_spec.choose_spec.1,
        h.choose_spec.choose_spec.choose_spec.2.1,
        h.choose_spec.choose_spec.choose_spec.2.2.1⟩
  let seq : ∀ k : ℕ, StepType k := fun k ↦
    Nat.rec ⟨({t}, C₀, m₀), hstage₀⟩ (fun j prev ↦ (stepFn j prev).1) k
  let Sseq : ℕ → Set ℤ := fun k ↦ (seq k).1.1
  let Cseq : ℕ → Set ℤ := fun k ↦ (seq k).1.2.1
  let mseq : ℕ → ℕ := fun k ↦ (seq k).1.2.2
  have hS_mono : Monotone Sseq :=
    monotone_nat_of_le_succ fun k ↦ (stepFn k (seq k)).2.1
  have hC_mono : Monotone Cseq :=
    monotone_nat_of_le_succ fun k ↦ (stepFn k (seq k)).2.2.1
  have hm_strict : StrictMono mseq :=
    strictMono_nat_of_lt_succ fun k ↦ (stepFn k (seq k)).2.2.2
  let S : Set ℤ := ⋃ k : ℕ, Sseq k
  let C : Set ℤ := ⋃ k : ℕ, Cseq k
  refine ⟨S, C, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hs
    exact (seq k).2.2.1 s hk
  · exact Set.iUnion_subset fun k ↦ (seq k).2.2.2.1
  · rw [isChromaticRecurrent_def]
    intro k
    exact ((seq k).2.2.2.2.1.anti_k (Nat.le_succ k)).mono (Set.subset_iUnion Sseq k)
  · rw [intUpperDensity_def]
    let SC : Set ℕ := {n : ℕ | (n : ℤ) ∈ C}
    have hm_tend : Tendsto mseq atTop atTop := hm_strict.tendsto_atTop
    have hcard_le : ∀ k : ℕ, (Cseq k).ncard ≤ Dynamics.prefixCardIcc SC (mseq k) + 1 := fun k ↦ by
      rw [Dynamics.prefixCardIcc_def]
      have hCk_Ico : Cseq k ⊆ Set.Ico 0 (mseq k : ℤ) :=
        (isFinBlockNonrecurrent_iff.mp (seq k).2.2.2.2.2).1
      have hsub_union : Cseq k ⊆ (Cseq k \ {0}) ∪ {0} := fun x hx ↦
        if hx0 : x = 0 then Or.inr (Set.mem_singleton_iff.mpr hx0)
        else Or.inl ⟨hx, hx0⟩
      have hdiff_sub : Cseq k \ {0} ⊆ (Nat.cast : ℕ → ℤ) '' (SC ∩ Set.Icc 1 (mseq k)) := by
        intro c ⟨hc, hc0⟩
        have hcI := Set.mem_Ico.mp (hCk_Ico hc)
        have hc_pos : 1 ≤ c := by
          rw [Set.mem_singleton_iff] at hc0
          omega
        have hc_nat : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg (by omega)
        refine ⟨c.toNat, ⟨?_, by omega, by omega⟩, hc_nat⟩
        change ((c.toNat : ℕ) : ℤ) ∈ C
        rw [hc_nat]
        exact Set.mem_iUnion.mpr ⟨k, hc⟩
      have hCk_fin : (Cseq k).Finite := (seq k).2.2.2.2.2.finite
      calc (Cseq k).ncard
          ≤ (Cseq k \ {0}).ncard + ({0} : Set ℤ).ncard :=
            (Set.ncard_le_ncard hsub_union
              ((hCk_fin.sdiff).union (Set.finite_singleton 0))).trans (Set.ncard_union_le _ _)
        _ = (Cseq k \ {0}).ncard + 1 := by rw [Set.ncard_singleton]
        _ ≤ (SC ∩ Set.Icc 1 (mseq k)).ncard + 1 := by
            refine Nat.add_le_add_right ?_ 1
            exact (Set.ncard_le_ncard hdiff_sub
              (((Set.finite_Icc 1 (mseq k)).subset Set.inter_subset_right).image _)).trans_eq
              (Set.ncard_image_of_injective _ Nat.cast_injective)
    let u : ℕ → ℝ := fun k ↦ δ - (mseq k : ℝ)⁻¹
    have hu_tend : Tendsto u atTop (nhds δ) := by
      simpa [u] using (tendsto_const_nhds (x := δ)).sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm_tend))
    refine Dynamics.le_upperNaturalDensity_of_le_liminf_subseq_Icc hm_tend ?_
    rw [← hu_tend.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
      hu_tend.isBoundedUnder_ge (Dynamics.isCoboundedUnder_ge_prefixCardIcc_div_comp SC mseq)
    have hmk_pos : (0 : ℝ) < (mseq k : ℝ) := Nat.cast_pos.mpr (seq k).2.2.2.2.2.pos_m
    have hmk_ne : (mseq k : ℝ) ≠ 0 := hmk_pos.ne'
    have hCk_gt : δ * (mseq k : ℝ) < ((Cseq k).ncard : ℝ) :=
      (isFinBlockNonrecurrent_iff.mp (seq k).2.2.2.2.2).2.1
    have h1 : δ * (mseq k : ℝ) - 1 ≤ (Dynamics.prefixCardIcc SC (mseq k) : ℝ) := by
      have hcast : ((Cseq k).ncard : ℝ) ≤ (Dynamics.prefixCardIcc SC (mseq k) : ℝ) + 1 := by
        exact_mod_cast hcard_le k
      linarith
    have hdiv := div_le_div_of_nonneg_right h1 hmk_pos.le
    have hlhs : (δ * (mseq k : ℝ) - 1) / (mseq k : ℝ) = u k := by
      dsimp only [u]; field_simp
    linarith
  · rw [Set.disjoint_left]
    intro z hzCC hzS
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Set.mem_sub.mp hzCC
    obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp hc₁
    obtain ⟨k₂, hk₂⟩ := Set.mem_iUnion.mp hc₂
    obtain ⟨k₃, hk₃⟩ := Set.mem_iUnion.mp hzS
    let K : ℕ := max (max k₁ k₂) k₃
    have hc₁K : c₁ ∈ Cseq K := hC_mono ((le_max_left k₁ k₂).trans (le_max_left _ _)) hk₁
    have hc₂K : c₂ ∈ Cseq K := hC_mono ((le_max_right k₁ k₂).trans (le_max_left _ _)) hk₂
    have hzK : c₁ - c₂ ∈ Sseq K := hS_mono (le_max_right _ _) hk₃
    have hdisjK : Disjoint (Cseq K - Cseq K) (Sseq K) :=
      (disjoint_sub_self_iff_disjoint_add _ _).mpr
        (isFinBlockNonrecurrent_iff.mp (seq K).2.2.2.2.2).2.2.1
    exact Set.disjoint_left.mp hdisjK (Set.sub_mem_sub hc₁K hc₂K) hzK

end InductiveTower

/-! ### 4. Separating Chromatic Recurrence from Density Recurrence -/

section MainKrizTheorems

/-- For every infinite subset $E \subseteq \mathbb{Z}$ and $\delta < 1/2$, there exists a subset
$S \subseteq E - E$ that is chromatically recurrent and $\delta$-nonrecurrent. -/
theorem exists_subset_sub_isChromaticRecurrent_and_isIntNonrecurrent {E : Set ℤ}
    (hE : E.Infinite) {δ : ℝ} (hδ : δ < 1 / 2) :
    ∃ S ⊆ E - E, IsChromaticRecurrent S ∧ IsIntNonrecurrent δ S := by
  let δ' : ℝ := (max δ 0 + 1 / 2) / 2
  have hδ'0 : 0 < δ' := by
    have : 0 ≤ max δ 0 := le_max_right _ _
    dsimp only [δ']; linarith
  have hδ'1 : δ' < 1 / 2 := by
    have : max δ 0 < 1 / 2 := max_lt hδ (by norm_num)
    dsimp only [δ']; linarith
  have hδ_lt : δ < δ' := by
    have hle : δ ≤ max δ 0 := le_max_left _ _
    have hlt : max δ 0 < 1 / 2 := max_lt hδ (by norm_num)
    dsimp only [δ']; linarith
  obtain ⟨S, C, -, hS_sub, hS_chrom, hC_dens, hdisj⟩ :=
    exists_subset_sub_isChromaticRecurrent_and_disjoint_sub_of_pos hE hδ'0 hδ'1
  exact ⟨S, hS_sub, hS_chrom, isIntNonrecurrent_def δ S |>.mpr ⟨C, lt_of_lt_of_le hδ_lt hC_dens,
    hdisj⟩⟩

/-- For every infinite subset $E \subseteq \mathbb{Z}$, there exists a subset $S \subseteq E - E$
that is chromatically recurrent and not density recurrent. -/
theorem exists_subset_sub_isChromaticRecurrent_and_not_isDensityRecurrent {E : Set ℤ}
    (hE : E.Infinite) :
    ∃ S ⊆ E - E, IsChromaticRecurrent S ∧ ¬ IsDensityRecurrent S := by
  obtain ⟨S, hS_sub, hS_chrom, hS_nonrec⟩ :=
    exists_subset_sub_isChromaticRecurrent_and_isIntNonrecurrent hE (δ := 1 / 4) (by norm_num)
  exact ⟨S, hS_sub, hS_chrom, hS_nonrec.not_isDensityRecurrent (by norm_num)⟩

/-- For every $\delta < 1/2$, there exists a subset $S \subseteq \mathbb{Z}$ that is chromatically
recurrent and $\delta$-nonrecurrent. -/
theorem exists_isChromaticRecurrent_and_isIntNonrecurrent {δ : ℝ} (hδ : δ < 1 / 2) :
    ∃ S : Set ℤ, IsChromaticRecurrent S ∧ IsIntNonrecurrent δ S := by
  obtain ⟨S, -, hS_chrom, hS_nonrec⟩ :=
    exists_subset_sub_isChromaticRecurrent_and_isIntNonrecurrent Set.infinite_univ hδ
  exact ⟨S, hS_chrom, hS_nonrec⟩

/-- Kriz's separation theorem: there exists a subset $S \subseteq \mathbb{Z}$ that is chromatically
recurrent and not density recurrent. -/
theorem exists_isChromaticRecurrent_and_not_isDensityRecurrent :
    ∃ S : Set ℤ, IsChromaticRecurrent S ∧ ¬ IsDensityRecurrent S := by
  obtain ⟨S, -, hS_chrom, hS_not_dens⟩ :=
    exists_subset_sub_isChromaticRecurrent_and_not_isDensityRecurrent Set.infinite_univ
  exact ⟨S, hS_chrom, hS_not_dens⟩

end MainKrizTheorems

/-! ### 5. Bohr Recurrence and Difference-Set Density Recurrence -/

section BohrAndDifferenceSets

/-- Every chromatically recurrent subset of $\mathbb{Z}$ is a set of Bohr recurrence. -/
theorem IsChromaticRecurrent.isBohrRecurrent {S : Set ℤ} (hS : IsChromaticRecurrent S) :
    IsBohrRecurrent S := by
  classical
  rw [isBohrRecurrent_iff_mem_ball]
  intro d α ε hε
  have hcover : (Set.univ : Set (UnitAddTorus (Fin d))) ⊆
      ⋃ x : UnitAddTorus (Fin d), Metric.ball x (ε / 2) := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hε)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : UnitAddTorus (Fin d) ↦ Metric.ball x (ε / 2)) (fun _ ↦ Metric.isOpen_ball) hcover
  let kc : ℕ := Fintype.card {x // x ∈ t}
  let e : Fin kc ≃ {x // x ∈ t} := (Fintype.equivFin {x // x ∈ t}).symm
  have hex : ∀ n : ℤ, ∃ i : Fin kc, n • α ∈ Metric.ball (e i).1 (ε / 2) := fun n ↦ by
    obtain ⟨x, hx, hball⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (n • α)))
    exact ⟨e.symm ⟨x, hx⟩, by simpa using hball⟩
  choose f hf using hex
  obtain ⟨a, b, hab, hba⟩ :=
    (isChromaticRecurrentK_def kc S).mp ((isChromaticRecurrent_def S).mp hS kc) f
  have hb_ball : b • α ∈ Metric.ball (e (f b)).1 (ε / 2) := hf b
  have ha_ball : a • α ∈ Metric.ball (e (f b)).1 (ε / 2) := hab ▸ hf a
  refine ⟨b - a, hba, ?_⟩
  rw [Metric.mem_ball, sub_zsmul, ← sub_eq_add_neg, dist_zero_right, ← dist_eq_norm]
  calc dist (b • α) (a • α)
      ≤ dist (b • α) (e (f b)).1 + dist (a • α) (e (f b)).1 := dist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (Metric.mem_ball.mp hb_ball) (Metric.mem_ball.mp ha_ball)
    _ = ε := add_halves ε

/-- For every infinite subset $E \subseteq \mathbb{Z}$, there exists a subset $S \subseteq E - E$
that is a set of Bohr recurrence and not a set of density recurrence. -/
theorem exists_subset_sub_isBohrRecurrent_and_not_isDensityRecurrent {E : Set ℤ}
    (hE : E.Infinite) :
    ∃ S ⊆ E - E, IsBohrRecurrent S ∧ ¬ IsDensityRecurrent S := by
  obtain ⟨S, hS_sub, hS_chrom, hS_not_dens⟩ :=
    exists_subset_sub_isChromaticRecurrent_and_not_isDensityRecurrent hE
  exact ⟨S, hS_sub, hS_chrom.isBohrRecurrent, hS_not_dens⟩

/-- For every infinite subset $E \subseteq \mathbb{Z}$, there exists a strict subset
$S \subset E - E$ that is a set of Bohr recurrence and not a set of density recurrence. -/
theorem exists_ssubset_sub_isBohrRecurrent_and_not_isDensityRecurrent {E : Set ℤ}
    (hE : E.Infinite) :
    ∃ S, S ⊂ E - E ∧ IsBohrRecurrent S ∧ ¬ IsDensityRecurrent S := by
  obtain ⟨S, hS_sub, hS_bohr, hS_not_dens⟩ :=
    exists_subset_sub_isBohrRecurrent_and_not_isDensityRecurrent hE
  have h0_not : (0 : ℤ) ∉ S := fun h0 ↦ hS_not_dens <|
    (isDensityRecurrent_def S).mpr fun A hA ↦
      ⟨0, Set.Nonempty.zero_mem_sub (infinite_of_intUpperDensity_pos hA).nonempty, h0⟩
  exact ⟨S, Set.ssubset_iff_of_subset hS_sub |>.mpr
    ⟨0, Set.Nonempty.zero_mem_sub hE.nonempty, h0_not⟩, hS_bohr, hS_not_dens⟩

/-- There exists a subset $S \subseteq \mathbb{Z}$ that is a set of Bohr recurrence and not a set
of density recurrence. -/
theorem exists_isBohrRecurrent_and_not_isDensityRecurrent :
    ∃ S : Set ℤ, IsBohrRecurrent S ∧ ¬ IsDensityRecurrent S := by
  obtain ⟨S, -, hS_bohr, hS_not_dens⟩ :=
    exists_subset_sub_isBohrRecurrent_and_not_isDensityRecurrent Set.infinite_univ
  exact ⟨S, hS_bohr, hS_not_dens⟩

/-- For every infinite subset $E \subseteq \mathbb{Z}$, the difference set $E - E$ is density
recurrent. -/
theorem isDensityRecurrent_sub_self {E : Set ℤ} (hE : E.Infinite) :
    IsDensityRecurrent (E - E) := by
  rw [isDensityRecurrent_def]
  intro A hA
  exact ⟨0, Set.Nonempty.zero_mem_sub (infinite_of_intUpperDensity_pos hA).nonempty,
    Set.Nonempty.zero_mem_sub hE.nonempty⟩

/-- For every infinite subset $E \subseteq \mathbb{Z}$, the punctured difference set
$(E - E) \setminus \{0\}$ is density recurrent. -/
theorem isDensityRecurrent_sub_self_diff_zero {E : Set ℤ} (hE : E.Infinite) :
    IsDensityRecurrent ((E - E) \ {0}) := by
  classical
  rw [isDensityRecurrent_def]
  intro A hA
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / intUpperDensity A)
  have hk_pos : 0 < k := by
    have hpos : (0 : ℝ) < (k : ℝ) := lt_trans (div_pos zero_lt_one hA) hk
    exact Nat.cast_pos.mp hpos
  have hk_gt_one : 1 < (k : ℝ) * intUpperDensity A := by
    have hlt := (div_lt_iff₀ hA).mp hk
    linarith
  obtain ⟨F, hFE, hFcard⟩ := hE.exists_subset_card_eq k
  let M : ℕ := F.sup Int.natAbs
  have hF_bound : ∀ e ∈ F, -(M : ℤ) ≤ e ∧ e ≤ (M : ℤ) := fun e he ↦ by
    have hcast : (e.natAbs : ℤ) ≤ (M : ℤ) :=
      Nat.cast_le.mpr (Finset.le_sup (f := Int.natAbs) he)
    rcases Int.natAbs_eq e with h1 | h2 <;> omega
  let SA : Set ℕ := {n : ℕ | (n : ℤ) ∈ A}
  let AN : ℕ → Set ℤ := fun N ↦ (Nat.cast : ℕ → ℤ) '' (SA ∩ Set.Icc 1 N)
  let φ : ℤ × ℤ → ℤ := fun p ↦ p.1 - p.2
  have hcard_bound : ∀ N : ℕ, Dynamics.prefixCardIcc SA N * k ≤ N + 2 * M := fun N ↦ by
    have hφ_inj : Set.InjOn φ (AN N ×ˢ (F : Set ℤ)) := by
      rintro ⟨a₁, e₁⟩ ⟨⟨n₁, ⟨hn₁A, _⟩, rfl⟩, he₁F⟩ ⟨a₂, e₂⟩ ⟨⟨n₂, ⟨hn₂A, _⟩, rfl⟩, he₂F⟩ heq
      dsimp only [φ] at heq
      by_cases he_eq : e₁ = e₂
      · subst he_eq; exact Prod.ext (by linarith) rfl
      · exfalso
        have hdiff_mem : e₁ - e₂ ∈ (A - A) ∩ ((E - E) \ {0}) :=
          ⟨(by linarith : (n₁ : ℤ) - (n₂ : ℤ) = e₁ - e₂) ▸ Set.sub_mem_sub hn₁A hn₂A,
            Set.sub_mem_sub (hFE he₁F) (hFE he₂F),
            Set.mem_singleton_iff.not.mpr (sub_ne_zero.mpr he_eq)⟩
        rw [h_empty] at hdiff_mem
        exact hdiff_mem
    have himg_sub : φ '' (AN N ×ˢ (F : Set ℤ)) ⊆
        Set.Ico (1 - (M : ℤ)) ((N : ℤ) + (M : ℤ) + 1) := by
      rintro _ ⟨⟨_, e⟩, ⟨⟨n, ⟨_, hn1, hnN⟩, rfl⟩, heF⟩, rfl⟩
      have heB := hF_bound e heF
      simp only [φ, Set.mem_Ico]
      exact ⟨by omega, by omega⟩
    calc Dynamics.prefixCardIcc SA N * k
        = (AN N).ncard * (F : Set ℤ).ncard := by
          rw [Dynamics.prefixCardIcc_def, Set.ncard_image_of_injective _ Nat.cast_injective,
            Set.ncard_coe_finset, hFcard]
      _ = (φ '' (AN N ×ˢ (F : Set ℤ))).ncard := by
          rw [← Set.ncard_prod, hφ_inj.ncard_image]
      _ ≤ (Set.Ico (1 - (M : ℤ)) ((N : ℤ) + (M : ℤ) + 1)).ncard :=
          Set.ncard_le_ncard himg_sub (Set.finite_Ico _ _)
      _ = N + 2 * M := by rw [ncard_Ico_int]; omega
  let u : ℕ → ℝ := fun N ↦ 1 / (k : ℝ) + (2 * (M : ℝ) / (k : ℝ)) * (N : ℝ)⁻¹
  have hu_tend : Tendsto u atTop (nhds (1 / (k : ℝ))) := by
    simpa [u] using tendsto_const_nhds.add
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (2 * (M : ℝ) / (k : ℝ)))
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hle_u : ∀ᶠ N : ℕ in atTop, (Dynamics.prefixCardIcc SA N : ℝ) / (N : ℝ) ≤ u N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hNk_pos : (0 : ℝ) < (N : ℝ) * (k : ℝ) := mul_pos hN_real hk_real
    have hcast : (Dynamics.prefixCardIcc SA N : ℝ) * (k : ℝ) ≤ (N : ℝ) + 2 * (M : ℝ) := by
      exact_mod_cast hcard_bound N
    have hdiv := div_le_div_of_nonneg_right hcast hNk_pos.le
    have hlhs : (Dynamics.prefixCardIcc SA N : ℝ) * (k : ℝ) / ((N : ℝ) * (k : ℝ)) =
        (Dynamics.prefixCardIcc SA N : ℝ) / (N : ℝ) := by
      have hk0 : (k : ℝ) ≠ 0 := hk_real.ne'
      field_simp
    have hrhs : ((N : ℝ) + 2 * (M : ℝ)) / ((N : ℝ) * (k : ℝ)) = u N := by
      have hN0 : (N : ℝ) ≠ 0 := hN_real.ne'
      have hk0 : (k : ℝ) ≠ 0 := hk_real.ne'
      dsimp only [u]; field_simp
    linarith
  have hdens_le : intUpperDensity A ≤ 1 / (k : ℝ) := by
    rw [intUpperDensity_def]
    exact Dynamics.upperNaturalDensity_le_of_eventually_le_limsup
      hu_tend.isBoundedUnder_le hu_tend.limsup_eq.le hle_u
  have hmul_le : (k : ℝ) * intUpperDensity A ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hdens_le hk_real.le
    have hk0 : (k : ℝ) ≠ 0 := hk_real.ne'
    have heq : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
    linarith
  linarith

end BohrAndDifferenceSets

/-! ### 6. Open Conjectures from Section 8 -/

section OpenConjectures

/-- **Open conjecture** (`\label{conj:Hereditary}`, Section 8 of `arXiv:2108.01642v4`): every
density recurrent subset $S \subseteq \mathbb{Z}$ contains a subset $S' \subseteq S$ that is
chromatically recurrent and not density recurrent. -/
def HereditaryChromaticRecurrenceConjecture : Prop :=
  ∀ S : Set ℤ, IsDensityRecurrent S →
    ∃ S' ⊆ S, IsChromaticRecurrent S' ∧ ¬ IsDensityRecurrent S'

/-- Unfolding lemma for `HereditaryChromaticRecurrenceConjecture`. -/
lemma hereditaryChromaticRecurrenceConjecture_def :
    HereditaryChromaticRecurrenceConjecture ↔
      ∀ S : Set ℤ, IsDensityRecurrent S →
        ∃ S' ⊆ S, IsChromaticRecurrent S' ∧ ¬ IsDensityRecurrent S' := by
  exact Iff.rfl

/-- **Open conjecture** (Section 8 of `arXiv:2108.01642v4`): if $S \subseteq \mathbb{Z}$ is
chromatically recurrent, $k \in \mathbb{N}$, and $C > 0$, then for infinitely many
$d \in \mathbb{N}$ there exists $\alpha \in \mathbb{T}^d$ such that for all $\varepsilon > 0$,
$S \cap \tilde{H}(\alpha; \lfloor C \sqrt{d} \rfloor, \varepsilon)$ is $k$-chromatically
recurrent. -/
def ChromaticTildeHRecurrenceConjecture : Prop :=
  ∀ (S : Set ℤ), IsChromaticRecurrent S → ∀ (k : ℕ) (C : ℝ), 0 < C →
    {d : ℕ | ∃ α : UnitAddTorus (Fin d), ∀ ε : ℝ, 0 < ε →
      IsChromaticRecurrentK k (S ∩ tildeH α (Nat.floor (C * Real.sqrt d)) ε)}.Infinite

/-- Unfolding lemma for `ChromaticTildeHRecurrenceConjecture`. -/
lemma chromaticTildeHRecurrenceConjecture_def :
    ChromaticTildeHRecurrenceConjecture ↔
      ∀ (S : Set ℤ), IsChromaticRecurrent S → ∀ (k : ℕ) (C : ℝ), 0 < C →
        {d : ℕ | ∃ α : UnitAddTorus (Fin d), ∀ ε : ℝ, 0 < ε →
          IsChromaticRecurrentK k (S ∩ tildeH α (Nat.floor (C * Real.sqrt d)) ε)}.Infinite := by
  exact Iff.rfl

end OpenConjectures

end Papers.arxiv_2108_01642
