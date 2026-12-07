module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoël Perreau, "On the embeddability of
   countably branching bundle graphs into dual spaces", arXiv:2104.10494,
   https://arxiv.org/abs/2104.10494. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.BundleGraphEmbedding
public import Papers.arxiv_2104_10494.Defs

import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2104_10494.AsymptoticTrees

/-!
# Good $\ell_p$-Trees and Bundle-Graph Counterexample (`arXiv:2104.10494v1`)

Formalizes Section 4.1 (Lemmas 4.1–4.2) and the parallel-edge counterexample to the paper's naive
notion of non-trivial bundle graph (Section 4.2) from Yoël Perreau, *On the embeddability
of countably branching bundle graphs into dual spaces* (`arXiv:2104.10494v1`):

1. **Tree Mazur basic sequence extraction** (Section 4.1, Lemma 4.1):
   `exists_fullSubtreeEmb_basic_weakStar` and `exists_fullSubtreeEmb_basic_weak`.
2. **Good $\ell_p$-trees from asymptotic structure** (Section 4.1, Lemma 4.2):
   `goodLpTree_of_unrooted_weak`, `hasAlmostIsometricGoodLpTrees_strongDual_of_asymptotic`, and
   `hasAlmostIsometricGoodLpTrees_of_weakAsymptotic`.
3. **Parallel-edge counterexample** (Section 4.2):
   `parallel_edge_counterexample_to_naive_nontrivial` (proved strictly under standard Lean axioms).

## Source correspondence

* `cbbg_in_dual_spaces.tex`:
  - Section 4.1 (`L723–725`): Lemma 4.1 (`exists_fullSubtreeEmb_basic_weakStar`,
    `exists_fullSubtreeEmb_basic_weak`).
  - Section 4.1 (`L747–752`): Lemma 4.2 (`goodLpTree_of_unrooted_weak`,
    `hasAlmostIsometricGoodLpTrees_strongDual_of_asymptotic`,
    `hasAlmostIsometricGoodLpTrees_of_weakAsymptotic`).
  - Section 4.2 (`L787`): parallel-edge counterexample to naive non-triviality
    (`parallel_edge_counterexample_to_naive_nontrivial`).

## Formalization notes

* Section 4.2 (`L787`): a bundle graph formed with parallel composition of a single edge is finite
  and its iterates equi-bi-Lipschitz embed into $\ell_2$ (which is `AUC^*`), witnessed by
  `parallel_edge_counterexample_to_naive_nontrivial`.
-/

public section

noncomputable section

open Filter Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2104_10494

open NormedSpace

/-! ### 1. Section 4.1, Lemma 4.1: Tree Mazur Basic Sequence Extraction -/

section TreeMazur

private theorem sum_half_pow_succ_eq (k : ℕ) :
    ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private theorem getLastD_append_singleton (l : List ℕ) (m d : ℕ) :
    (l ++ [m]).getLastD d = m := by
  induction l generalizing d with
  | nil => rfl
  | cons a r ih =>
    cases r with
    | nil => rfl
    | cons b r' => exact ih m

private theorem isFullSubtree_range_of_emb_data {N : ℕ}
    (toFun : CountableTreeSeq N → CountableTreeSeq N)
    (length_eq : ∀ s, (toFun s).1.length = s.1.length)
    (map_root : toFun (rootTreeSeq N) = rootTreeSeq N)
    (childIdx : ∀ (s : CountableTreeSeq N), s.1.length < N → ℕ → ℕ)
    (strictMono_childIdx : ∀ (s : CountableTreeSeq N) (hs : s.1.length < N),
      StrictMono (childIdx s hs))
    (map_child : ∀ (s : CountableTreeSeq N) (hs : s.1.length < N) (k : ℕ),
      toFun (childTreeSeq s k hs) =
        childTreeSeq (toFun s) (childIdx s hs k) (by rw [length_eq]; exact hs)) :
    IsFullSubtree (Set.range toFun) := by
  let φ : FullSubtreeEmb N (Set.range toFun) :=
    { toFun := toFun
      mem_range' := fun s ↦ ⟨s, rfl⟩
      length_eq := length_eq
      map_root := map_root
      childIdx := childIdx
      strictMono_childIdx := strictMono_childIdx
      map_child := map_child }
  rw [isFullSubtree_iff, isSubtree_iff]
  refine ⟨⟨⟨toFun (rootTreeSeq N), rootTreeSeq N, rfl⟩, ?_⟩, ?_⟩
  · intro s t ht hpref
    rcases ht with ⟨u, rfl⟩
    have hs_eq : s = truncTreeSeq (φ.toFun u) s.1.length := by
      apply Subtype.ext
      rw [val_truncTreeSeq]
      rcases hpref with ⟨w, hw⟩
      rw [← hw, List.take_left]
    rw [hs_eq, ← φ.map_trunc u s.1.length]
    exact ⟨truncTreeSeq u s.1.length, rfl⟩
  · intro t ht hlt
    rcases ht with ⟨u, rfl⟩
    have hu_lt : u.1.length < N := by rw [← length_eq u]; exact hlt
    have hsub : Set.range (childIdx u hu_lt) ⊆
        {n : ℕ | childTreeSeq (toFun u) n hlt ∈ Set.range toFun} := by
      rintro n ⟨k, rfl⟩
      refine ⟨childTreeSeq u k hu_lt, ?_⟩
      simpa using map_child u hu_lt k
    exact (Set.infinite_range_of_injective (strictMono_childIdx u hu_lt).injective).mono hsub

private def baseEnc (M : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: r => (a + 1) + (M + 2) * baseEnc M r

private theorem baseEnc_lt (M : ℕ) :
    ∀ l : List ℕ, (∀ a ∈ l, a ≤ M) → baseEnc M l < (M + 2) ^ l.length
  | [], _ => by simp [baseEnc]
  | a :: r, h => by
    have ha : a ≤ M := h a (List.mem_cons_self ..)
    have hr : baseEnc M r < (M + 2) ^ r.length :=
      baseEnc_lt M r (fun b hb ↦ h b (List.mem_cons_of_mem a hb))
    have hpow : (M + 2) ^ (r.length + 1) = (M + 2) * (M + 2) ^ r.length := by
      rw [pow_succ, mul_comm]
    simp only [baseEnc, List.length_cons, hpow]
    have hle : baseEnc M r + 1 ≤ (M + 2) ^ r.length := hr
    nlinarith

private theorem baseEnc_inj (M : ℕ) :
    ∀ {l₁ l₂ : List ℕ}, (∀ a ∈ l₁, a ≤ M) → (∀ a ∈ l₂, a ≤ M) →
      baseEnc M l₁ = baseEnc M l₂ → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], a :: r, _, _, h => by simp only [baseEnc] at h; omega
  | a :: r, [], _, _, h => by simp only [baseEnc] at h; omega
  | a₁ :: r₁, a₂ :: r₂, h₁, h₂, h => by
    have ha₁ : a₁ + 1 < M + 2 := by
      have := h₁ a₁ (List.mem_cons_self ..); omega
    have ha₂ : a₂ + 1 < M + 2 := by
      have := h₂ a₂ (List.mem_cons_self ..); omega
    simp only [baseEnc] at h
    have hmod : ((a₁ + 1) + (M + 2) * baseEnc M r₁) % (M + 2) =
        ((a₂ + 1) + (M + 2) * baseEnc M r₂) % (M + 2) := congrArg (· % (M + 2)) h
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at hmod
    have ha_eq : a₁ = a₂ := by omega
    subst ha_eq
    have hmul : (M + 2) * baseEnc M r₁ = (M + 2) * baseEnc M r₂ := by omega
    have hrec : baseEnc M r₁ = baseEnc M r₂ := Nat.eq_of_mul_eq_mul_left (by omega) hmul
    have hr_eq : r₁ = r₂ := baseEnc_inj M
      (fun b hb ↦ h₁ b (List.mem_cons_of_mem _ hb))
      (fun b hb ↦ h₂ b (List.mem_cons_of_mem _ hb)) hrec
    rw [hr_eq]

private theorem exists_weight_compatible_order {n : ℕ} (hn : 1 ≤ n) :
    ∃ σ : ℕ ≃ CountableTreeSeq n,
      IsCompatibleTreeOrder σ ∧
      (∀ ⦃s t : CountableTreeSeq n⦄,
        s.1.length + s.1.sum < t.1.length + t.1.sum → σ.symm s < σ.symm t) := by
  let w : CountableTreeSeq n → ℕ := fun s ↦ s.1.length + s.1.sum
  let code : CountableTreeSeq n → ℕ := fun s ↦
    (∑ m ∈ Finset.range (w s), (m + 2) ^ n) + baseEnc (w s) s.1
  have hmem_le_w : ∀ (s : CountableTreeSeq n) (a : ℕ), a ∈ s.1 → a ≤ w s := fun s a ha ↦ by
    have hle : a ≤ s.1.sum := List.le_sum_of_mem ha
    dsimp only [w]
    omega
  have hbase_lt : ∀ s : CountableTreeSeq n, baseEnc (w s) s.1 < (w s + 2) ^ n := fun s ↦ by
    calc baseEnc (w s) s.1 < (w s + 2) ^ s.1.length := baseEnc_lt (w s) s.1 (hmem_le_w s)
      _ ≤ (w s + 2) ^ n := Nat.pow_le_pow_right (by omega) s.2
  have hcode_lt : ∀ {s t : CountableTreeSeq n}, w s < w t → code s < code t := fun {s t} hst ↦ by
    have hsub : Finset.range (w s + 1) ⊆ Finset.range (w t) := Finset.range_mono hst
    have hsum_le : ∑ m ∈ Finset.range (w s + 1), (m + 2) ^ n ≤
        ∑ m ∈ Finset.range (w t), (m + 2) ^ n :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_range_succ] at hsum_le
    have hlt := hbase_lt s
    dsimp only [code]
    omega
  have hcode_inj : Function.Injective code := fun s t hst ↦ by
    rcases lt_trichotomy (w s) (w t) with hlt | heq | hgt
    · exact absurd hst (ne_of_lt (hcode_lt hlt))
    · dsimp only [code] at hst
      rw [heq] at hst
      have hb : baseEnc (w t) s.1 = baseEnc (w t) t.1 := Nat.add_left_cancel hst
      exact Subtype.ext (baseEnc_inj (w t)
        (fun a ha ↦ heq ▸ hmem_le_w s a ha) (hmem_le_w t) hb)
    · exact absurd hst (ne_of_gt (hcode_lt hgt))
  have hinf_tree : Infinite (CountableTreeSeq n) :=
    Infinite.of_injective (fun k : ℕ ↦ (⟨[k], by simpa using hn⟩ : CountableTreeSeq n))
      fun a b h ↦ by simpa using congrArg Subtype.val h
  have : Infinite (Set.range code) := (Set.infinite_range_of_injective hcode_inj).to_subtype
  let isoNat : ℕ ≃o Set.range code := Nat.Subtype.orderIsoOfNat (Set.range code)
  let eqvRange : CountableTreeSeq n ≃ Set.range code := Equiv.ofInjective code hcode_inj
  let σ : ℕ ≃ CountableTreeSeq n := isoNat.toEquiv.trans eqvRange.symm
  have hmono : ∀ ⦃s t : CountableTreeSeq n⦄, w s < w t → σ.symm s < σ.symm t := fun s t hst ↦
    isoNat.symm.strictMono (show (eqvRange s : ℕ) < (eqvRange t : ℕ) from hcode_lt hst)
  refine ⟨σ, isCompatibleTreeOrder_iff_symm_lt.mpr fun s t hst ↦
    hmono (strictAncestor_length_add_sum hst), hmono⟩

private theorem mazur_one_step_of_norming {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → E) (hu_norm : ∀ m, ‖u m‖ = 1)
    (hnorming : ∀ (w : E), ‖w‖ = 1 → ∀ θ : ℝ, 0 < θ → θ < 1 →
      ∃ φ : StrongDual ℝ E, ‖φ‖ ≤ 1 ∧ 1 - θ ≤ |φ w| ∧
        Tendsto (fun m : ℕ ↦ φ (u m)) atTop (𝓝 0))
    (F : Submodule ℝ E) [FiniteDimensional ℝ F] {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ v ∈ F, ∀ a : ℝ,
      ‖v‖ ≤ (1 + η) * ‖v + a • u m‖ := by
  classical
  let θ : ℝ := η / (4 * (1 + η))
  have hθ_pos : 0 < θ := div_pos hη (by linarith)
  have hθ_lt : θ < 1 := by
    dsimp only [θ]
    rw [div_lt_one (by linarith)]
    linarith
  have hcomp : IsCompact (Metric.sphere (0 : F) 1) := isCompact_sphere 0 1
  obtain ⟨A, hA_sub, hA_fin, hA_cov⟩ :=
    Metric.finite_approx_of_totallyBounded hcomp.totallyBounded θ hθ_pos
  have hφ_ex : ∀ w : A, ∃ φ : StrongDual ℝ E, ‖φ‖ ≤ 1 ∧ 1 - θ ≤ |φ (w.1 : E)| ∧
      Tendsto (fun m : ℕ ↦ φ (u m)) atTop (𝓝 0) := fun w ↦ by
    have hw_norm : ‖(w.1 : E)‖ = 1 := by
      simpa [Submodule.norm_coe] using mem_sphere_zero_iff_norm.mp (hA_sub w.2)
    exact hnorming (w.1 : E) hw_norm θ hθ_pos hθ_lt
  choose φ hφ_norm hφ_val hφ_lim using hφ_ex
  have hN_ex : ∀ w : A, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → |φ w (u m)| < θ / 2 := fun w ↦ by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hφ_lim w)) (θ / 2) (half_pos hθ_pos)
    exact ⟨N, fun m hm ↦ by simpa [Real.dist_eq] using hN m hm⟩
  choose N_w hN_w using hN_ex
  let Afin : Finset F := hA_fin.toFinset
  let N : ℕ := Afin.sup fun w ↦ if hw : w ∈ A then N_w ⟨w, hw⟩ else 0
  refine ⟨N, fun m hm v hv a ↦ ?_⟩
  by_cases hv0 : v = 0
  · subst hv0
    simp only [norm_zero]
    exact mul_nonneg (by linarith) (norm_nonneg _)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let v₁ : F := ⟨‖v‖⁻¹ • v, F.smul_mem _ hv⟩
  have hv₁_norm : ‖v₁‖ = 1 := by
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
  let b : ℝ := ‖v‖⁻¹ * a
  have hunit : (1 + η)⁻¹ ≤ ‖(v₁ : E) + b • u m‖ := by
    by_cases hb : 2 ≤ |b|
    · have htri := norm_sub_norm_le (b • u m) (-(v₁ : E))
      rw [sub_neg_eq_add, add_comm, norm_neg, norm_smul, Real.norm_eq_abs, hu_norm m, mul_one]
        at htri
      have hv1E : ‖(v₁ : E)‖ = 1 := hv₁_norm
      have hinv_le : (1 + η)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    · push Not at hb
      have hv₁_mem : v₁ ∈ Metric.sphere (0 : F) 1 := mem_sphere_zero_iff_norm.mpr hv₁_norm
      obtain ⟨w, hwA, hw_ball⟩ := Set.mem_iUnion₂.mp (hA_cov hv₁_mem)
      have hvw : ‖(w : E) - (v₁ : E)‖ < θ := by
        have hdist : dist v₁ w < θ := Metric.mem_ball.mp hw_ball
        rw [dist_comm, dist_eq_norm] at hdist
        exact hdist
      have hm_w : N_w ⟨w, hwA⟩ ≤ m := by
        have hw_fin : w ∈ Afin := hA_fin.mem_toFinset.mpr hwA
        have hsup := Finset.le_sup (f := fun z ↦ if hz : z ∈ A then N_w ⟨z, hz⟩ else 0) hw_fin
        simp only [hwA, ↓reduceDIte] at hsup
        exact le_trans hsup hm
      have hu_small : |φ ⟨w, hwA⟩ (u m)| < θ / 2 := hN_w ⟨w, hwA⟩ m hm_w
      have hdecomp : φ ⟨w, hwA⟩ (w : E) =
          φ ⟨w, hwA⟩ ((v₁ : E) + b • u m) +
            φ ⟨w, hwA⟩ ((w : E) - (v₁ : E)) - b * φ ⟨w, hwA⟩ (u m) := by
        simp only [map_add, map_sub, map_smul, smul_eq_mul]
        ring
      have htri1 : |φ ⟨w, hwA⟩ (w : E)| ≤
          |φ ⟨w, hwA⟩ ((v₁ : E) + b • u m)| + |φ ⟨w, hwA⟩ ((w : E) - (v₁ : E))| +
            |b * φ ⟨w, hwA⟩ (u m)| := by
        rw [hdecomp]
        calc |φ ⟨w, hwA⟩ ((v₁ : E) + b • u m) + φ ⟨w, hwA⟩ ((w : E) - (v₁ : E)) -
                b * φ ⟨w, hwA⟩ (u m)|
            ≤ |φ ⟨w, hwA⟩ ((v₁ : E) + b • u m) + φ ⟨w, hwA⟩ ((w : E) - (v₁ : E))| +
                |b * φ ⟨w, hwA⟩ (u m)| := abs_sub _ _
          _ ≤ |φ ⟨w, hwA⟩ ((v₁ : E) + b • u m)| + |φ ⟨w, hwA⟩ ((w : E) - (v₁ : E))| +
                |b * φ ⟨w, hwA⟩ (u m)| := by gcongr; exact abs_add_le _ _
      have hterm1 : |φ ⟨w, hwA⟩ ((v₁ : E) + b • u m)| ≤ ‖(v₁ : E) + b • u m‖ := by
        calc |φ ⟨w, hwA⟩ ((v₁ : E) + b • u m)|
            = ‖φ ⟨w, hwA⟩ ((v₁ : E) + b • u m)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖φ ⟨w, hwA⟩‖ * ‖(v₁ : E) + b • u m‖ := (φ ⟨w, hwA⟩).le_opNorm _
          _ ≤ 1 * ‖(v₁ : E) + b • u m‖ :=
              mul_le_mul_of_nonneg_right (hφ_norm ⟨w, hwA⟩) (norm_nonneg _)
          _ = ‖(v₁ : E) + b • u m‖ := one_mul _
      have hterm2 : |φ ⟨w, hwA⟩ ((w : E) - (v₁ : E))| ≤ θ := by
        calc |φ ⟨w, hwA⟩ ((w : E) - (v₁ : E))|
            = ‖φ ⟨w, hwA⟩ ((w : E) - (v₁ : E))‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖φ ⟨w, hwA⟩‖ * ‖(w : E) - (v₁ : E)‖ := (φ ⟨w, hwA⟩).le_opNorm _
          _ ≤ 1 * θ := mul_le_mul (hφ_norm ⟨w, hwA⟩) hvw.le (norm_nonneg _) zero_le_one
          _ = θ := one_mul _
      have hterm3 : |b * φ ⟨w, hwA⟩ (u m)| ≤ θ := by
        rw [abs_mul]
        calc |b| * |φ ⟨w, hwA⟩ (u m)| ≤ 2 * (θ / 2) :=
              mul_le_mul hb.le hu_small.le (abs_nonneg _) (by norm_num)
          _ = θ := by ring
      have hval := hφ_val ⟨w, hwA⟩
      have hinv_eq : (1 + η)⁻¹ = 1 - η / (1 + η) := by
        have hpos : (1 + η) ≠ 0 := by linarith
        field_simp [hpos]
        ring
      have h13 : 1 - 3 * θ ≥ (1 + η)⁻¹ := by
        rw [hinv_eq]
        dsimp only [θ]
        have hpos : 0 < 1 + η := by linarith
        have hle : 3 * (η / (4 * (1 + η))) ≤ η / (1 + η) := by
          rw [show 3 * (η / (4 * (1 + η))) = (3 / 4) * (η / (1 + η)) by field_simp]
          have hq : 0 ≤ η / (1 + η) := div_nonneg hη.le hpos.le
          linarith
        linarith
      linarith
  have hscale : ‖v + a • u m‖ = ‖v‖ * ‖(v₁ : E) + b • u m‖ := by
    have hrew : v + a • u m = ‖v‖ • ((v₁ : E) + b • u m) := by
      change v + a • u m = ‖v‖ • (‖v‖⁻¹ • v + (‖v‖⁻¹ * a) • u m)
      rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul,
        ← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul]
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos hv_pos]
  rw [hscale]
  have h1 : 1 ≤ (1 + η) * ‖(v₁ : E) + b • u m‖ := by
    calc (1 : ℝ) = (1 + η) * (1 + η)⁻¹ := (mul_inv_cancel₀ (by linarith)).symm
      _ ≤ (1 + η) * ‖(v₁ : E) + b • u m‖ := mul_le_mul_of_nonneg_left hunit (by linarith)
  calc ‖v‖ = ‖v‖ * 1 := (mul_one _).symm
    _ ≤ ‖v‖ * ((1 + η) * ‖(v₁ : E) + b • u m‖) := mul_le_mul_of_nonneg_left h1 hv_pos.le
    _ = (1 + η) * (‖v‖ * ‖(v₁ : E) + b • u m‖) := by ring

private theorem exists_fullSubtreeEmb_basic_of_mazur {n : ℕ} (hn : 1 ≤ n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : CountableTreeSeq n → E)
    (hMazur : ∀ (F : Submodule ℝ E) [FiniteDimensional ℝ F]
      (t : CountableTreeSeq n) (ht : t.1.length < n) {η : ℝ}, 0 < η →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ v ∈ F, ∀ a : ℝ,
        ‖v‖ ≤ (1 + η) * ‖v + a • x (childTreeSeq t m ht)‖)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (T : Set (CountableTreeSeq n)) (_hT : IsFullSubtree T) (φ : FullSubtreeEmb n T)
      (σ : ℕ ≃ CountableTreeSeq n),
      IsCompatibleTreeOrder σ ∧ IsBasicSequenceWith (1 + δ) (fun i ↦ x (φ.toFun (σ i))) := by
  obtain ⟨σ, hσ_compat, hσ_mono⟩ := exists_weight_compatible_order hn
  let c : ℝ := Real.log (1 + δ)
  have hc_pos : 0 < c := Real.log_pos (by linarith)
  let η : ℕ → ℝ := fun i ↦ c * (1 / 2 : ℝ) ^ (i + 1)
  have hη_pos : ∀ i, 0 < η i := fun i ↦ by positivity
  let nextNode : (i : ℕ) →
      (∀ j < i, {u : CountableTreeSeq n // u.1.length = (σ j).1.length}) →
      {u : CountableTreeSeq n // u.1.length = (σ i).1.length} := fun i prev ↦
    if hroot : σ i = rootTreeSeq n then
      ⟨rootTreeSeq n, by rw [hroot]⟩
    else
      let p : CountableTreeSeq n := truncTreeSeq (σ i) ((σ i).1.length - 1)
      have hpos : 0 < (σ i).1.length := by
        cases h : (σ i).1 with
        | nil => exact absurd (Subtype.ext (by simpa using h)) hroot
        | cons _ _ => simp
      have hp_len : p.1.length = (σ i).1.length - 1 := by
        dsimp only [p]
        rw [val_truncTreeSeq, List.length_take_of_le (by omega)]
      have hp_anc : IsTreeStrictAncestor p (σ i) := by
        rw [isTreeStrictAncestor_iff_prefix_and_length_lt]
        refine ⟨?_, by omega⟩
        dsimp only [p]
        rw [val_truncTreeSeq]
        exact List.take_prefix _ _
      have hj_lt : σ.symm p < i := by
        have hlt := isCompatibleTreeOrder_iff_symm_lt.mp hσ_compat hp_anc
        simpa only [Equiv.symm_apply_apply] using hlt
      let φp : CountableTreeSeq n := (prev (σ.symm p) hj_lt).1
      have hφp_len : φp.1.length = p.1.length := by
        have h := (prev (σ.symm p) hj_lt).2
        simpa only [Equiv.apply_symm_apply] using h
      have hφp_lt : φp.1.length < n := by
        have := (σ i).2
        omega
      let F : Submodule ℝ E :=
        Submodule.span ℝ (Set.range (fun r : Fin i ↦ x (prev r.1 r.2).1))
      have hF_fd : FiniteDimensional ℝ F :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
      let hM := hMazur F φp hφp_lt (hη_pos i)
      let N : ℕ := hM.choose
      let B : ℕ := ∑ r : Fin i, ((prev r.1 r.2).1.1.getLastD 0 + 1)
      let m : ℕ := max N B
      ⟨childTreeSeq φp m hφp_lt, by
        rw [val_childTreeSeq, List.length_append, List.length_singleton, hφp_len, hp_len]
        omega⟩
  let φrec : (i : ℕ) → {u : CountableTreeSeq n // u.1.length = (σ i).1.length} :=
    WellFounded.fix Nat.lt_wfRel.wf nextNode
  have hφrec_eq : ∀ i, φrec i = nextNode i (fun j _ ↦ φrec j) := fun i ↦
    WellFounded.fix_eq Nat.lt_wfRel.wf nextNode i
  let toFun : CountableTreeSeq n → CountableTreeSeq n := fun s ↦ (φrec (σ.symm s)).1
  have hlen : ∀ s, (toFun s).1.length = s.1.length := fun s ↦ by
    dsimp only [toFun]
    simpa only [Equiv.apply_symm_apply] using (φrec (σ.symm s)).2
  have hroot_map : toFun (rootTreeSeq n) = rootTreeSeq n := by
    dsimp only [toFun]
    rw [hφrec_eq]
    dsimp only [nextNode]
    simp only [Equiv.apply_symm_apply, ↓reduceDIte]
  let childIdx : ∀ (s : CountableTreeSeq n), s.1.length < n → ℕ → ℕ :=
    fun s hs k ↦ (toFun (childTreeSeq s k hs)).1.getLastD 0
  have hchild_map : ∀ (s : CountableTreeSeq n) (hs : s.1.length < n) (k : ℕ),
      toFun (childTreeSeq s k hs) =
        childTreeSeq (toFun s) (childIdx s hs k) (by rw [hlen]; exact hs) := by
    intro s hs k
    let i : ℕ := σ.symm (childTreeSeq s k hs)
    have hσi : σ i = childTreeSeq s k hs := σ.apply_symm_apply _
    have hne : σ i ≠ rootTreeSeq n := hσi ▸ childTreeSeq_ne_root s k hs
    have htr : truncTreeSeq (σ i) ((σ i).1.length - 1) = s := by
      apply Subtype.ext
      rw [hσi, val_truncTreeSeq, val_childTreeSeq, List.length_append, List.length_singleton]
      simp
    have heq := congrArg Subtype.val (hφrec_eq i)
    dsimp only [nextNode] at heq
    simp only [hne, ↓reduceDIte] at heq
    change (φrec i).1 = _ at heq
    have hsub : (φrec (σ.symm (truncTreeSeq (σ i) ((σ i).1.length - 1)))).1 = toFun s := by
      rw [htr]
    apply Subtype.ext
    rw [val_childTreeSeq]
    dsimp only [toFun, childIdx]
    rw [heq]
    simp only [val_childTreeSeq, hsub, getLastD_append_singleton]
    rfl
  have hstrict : ∀ (s : CountableTreeSeq n) (hs : s.1.length < n),
      StrictMono (childIdx s hs) := by
    intro s hs k₁ k₂ hk
    let i₁ : ℕ := σ.symm (childTreeSeq s k₁ hs)
    let i₂ : ℕ := σ.symm (childTreeSeq s k₂ hs)
    have hi_lt : i₁ < i₂ := by
      apply hσ_mono
      simp only [val_childTreeSeq, List.length_append, List.length_singleton,
        List.sum_append, List.sum_singleton]
      omega
    have hσi₂ : σ i₂ = childTreeSeq s k₂ hs := σ.apply_symm_apply _
    have hne₂ : σ i₂ ≠ rootTreeSeq n := hσi₂ ▸ childTreeSeq_ne_root s k₂ hs
    have heq₂ := congrArg Subtype.val (hφrec_eq i₂)
    dsimp only [nextNode] at heq₂
    simp only [hne₂, ↓reduceDIte] at heq₂
    have hval₂ : childIdx s hs k₂ = ((φrec i₂).1).1.getLastD 0 := rfl
    rw [hval₂, heq₂, val_childTreeSeq, getLastD_append_singleton]
    have hB_le : (φrec i₁).1.1.getLastD 0 + 1 ≤
        ∑ r : Fin i₂, ((φrec r.1).1.1.getLastD 0 + 1) :=
      Finset.single_le_sum (f := fun r : Fin i₂ ↦ (φrec r.1).1.1.getLastD 0 + 1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨i₁, hi_lt⟩)
    change (φrec i₁).1.1.getLastD 0 < _
    exact lt_of_lt_of_le (Nat.lt_of_succ_le hB_le) (le_max_right _ _)
  have hstep_basic : ∀ (i : ℕ) (a : ℕ → ℝ),
      ‖∑ r ∈ Finset.range i, a r • x (φrec r).1‖ ≤
        (1 + η i) * ‖∑ r ∈ Finset.range (i + 1), a r • x (φrec r).1‖ := by
    intro i a
    by_cases hroot : σ i = rootTreeSeq n
    · have hi0 : i = 0 := by
        by_contra hne0
        have hpos : 0 < i := Nat.pos_of_ne_zero hne0
        have hσ0_ne : σ 0 ≠ rootTreeSeq n := fun h0 ↦
          hne0 (σ.injective (hroot.trans h0.symm))
        have hanc : IsTreeStrictAncestor (rootTreeSeq n) (σ 0) :=
          isTreeStrictAncestor_iff.mpr ⟨by simp [List.nil_prefix], hσ0_ne.symm⟩
        have hlt := isCompatibleTreeOrder_iff_symm_lt.mp hσ_compat hanc
        simp only [Equiv.symm_apply_apply] at hlt
        omega
      subst hi0
      simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
      exact mul_nonneg (by linarith [hη_pos 0]) (norm_nonneg _)
    · rw [Finset.sum_range_succ]
      have heq := congrArg Subtype.val (hφrec_eq i)
      dsimp only [nextNode] at heq
      simp only [hroot, ↓reduceDIte] at heq
      have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (fun r : Fin i ↦ x (φrec r.1).1))) :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
      have hsum_mem : (∑ r ∈ Finset.range i, a r • x (φrec r).1) ∈
          Submodule.span ℝ (Set.range (fun r : Fin i ↦ x (φrec r.1).1)) := by
        refine Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨⟨r, Finset.mem_range.mp hr⟩, rfl⟩
      have hpos : 0 < (σ i).1.length := by
        by_contra h0
        have hlen0 : (σ i).1.length = 0 := by omega
        exact hroot (Subtype.ext (by
          rw [val_rootTreeSeq]; exact List.eq_nil_of_length_eq_zero hlen0))
      have hφp_lt :
          (φrec (σ.symm (truncTreeSeq (σ i) ((σ i).1.length - 1)))).1.1.length < n := by
        rw [(φrec _).2, σ.apply_symm_apply, val_truncTreeSeq, List.length_take]
        have := (σ i).2
        omega
      have hm_ge := le_max_left
        (hMazur (Submodule.span ℝ (Set.range (fun r : Fin i ↦ x (φrec r.1).1)))
          (φrec (σ.symm (truncTreeSeq (σ i) ((σ i).1.length - 1)))).1 hφp_lt (hη_pos i)).choose
        (∑ r : Fin i, ((φrec r.1).1.1.getLastD 0 + 1))
      have hspec := (hMazur (Submodule.span ℝ (Set.range (fun r : Fin i ↦ x (φrec r.1).1)))
          (φrec (σ.symm (truncTreeSeq (σ i) ((σ i).1.length - 1)))).1 hφp_lt
            (hη_pos i)).choose_spec
      rw [heq]
      exact hspec _ hm_ge _ hsum_mem (a i)
  have hT := isFullSubtree_range_of_emb_data toFun hlen hroot_map childIdx hstrict hchild_map
  let φ : FullSubtreeEmb n (Set.range toFun) :=
    { toFun := toFun
      mem_range' := fun s ↦ ⟨s, rfl⟩
      length_eq := hlen
      map_root := hroot_map
      childIdx := childIdx
      strictMono_childIdx := hstrict
      map_child := hchild_map }
  refine ⟨Set.range toFun, hT, φ, σ, hσ_compat, ?_⟩
  rw [isBasicSequenceWith_iff]
  intro m k hmk a
  have hcomp_eq : ∀ i, φ.toFun (σ i) = (φrec i).1 := fun i ↦ by
    change (φrec (σ.symm (σ i))).1 = (φrec i).1
    rw [σ.symm_apply_apply]
  have hind : ∀ d : ℕ,
      ‖∑ i ∈ Finset.range m, a i • x (φrec i).1‖ ≤
        (∏ j ∈ Finset.range d, (1 + η (m + j))) *
          ‖∑ i ∈ Finset.range (m + d), a i • x (φrec i).1‖ := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.prod_range_succ, ← add_assoc]
      have hst := hstep_basic (m + d) a
      have hprod_nn : 0 ≤ ∏ j ∈ Finset.range d, (1 + η (m + j)) :=
        Finset.prod_nonneg fun j _ ↦ by linarith [hη_pos (m + j)]
      calc ‖∑ i ∈ Finset.range m, a i • x (φrec i).1‖
          ≤ (∏ j ∈ Finset.range d, (1 + η (m + j))) *
              ‖∑ i ∈ Finset.range (m + d), a i • x (φrec i).1‖ := ih
        _ ≤ (∏ j ∈ Finset.range d, (1 + η (m + j))) *
              ((1 + η (m + d)) * ‖∑ i ∈ Finset.range (m + d + 1), a i • x (φrec i).1‖) :=
            mul_le_mul_of_nonneg_left hst hprod_nn
        _ = ((∏ j ∈ Finset.range d, (1 + η (m + j))) * (1 + η (m + d))) *
              ‖∑ i ∈ Finset.range (m + d + 1), a i • x (φrec i).1‖ := by ring
  have hprod_le : ∀ r : ℕ, ∏ j ∈ Finset.range r, (1 + η j) ≤ 1 + δ := fun r ↦ by
    have hexp_le : ∏ j ∈ Finset.range r, (1 + η j) ≤ ∏ j ∈ Finset.range r, Real.exp (η j) := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        refine mul_le_mul ih ?_ (by linarith [hη_pos r])
          (Finset.prod_nonneg fun j _ ↦ (Real.exp_pos _).le)
        simpa [add_comm] using Real.add_one_le_exp (η r)
    calc ∏ j ∈ Finset.range r, (1 + η j)
        ≤ ∏ j ∈ Finset.range r, Real.exp (η j) := hexp_le
      _ = Real.exp (∑ j ∈ Finset.range r, η j) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp c := by
          apply Real.exp_le_exp.mpr
          have hsum : ∑ j ∈ Finset.range r, η j =
              c * ∑ j ∈ Finset.range r, (1 / 2 : ℝ) ^ (j + 1) := by
            dsimp only [η]
            rw [← Finset.mul_sum]
          rw [hsum, sum_half_pow_succ_eq]
          have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := by positivity
          nlinarith
      _ = 1 + δ := Real.exp_log (by linarith)
  have hsub_prod : ∏ j ∈ Finset.range (k - m), (1 + η (m + j)) ≤ 1 + δ := by
    have hsplit : ∏ j ∈ Finset.range k, (1 + η j) =
        (∏ j ∈ Finset.range m, (1 + η j)) * ∏ j ∈ Finset.range (k - m), (1 + η (m + j)) := by
      have hk : k = m + (k - m) := (Nat.add_sub_of_le hmk).symm
      conv_lhs => rw [hk]
      rw [Finset.prod_range_add]
    have h1 : 1 ≤ ∏ j ∈ Finset.range m, (1 + η j) := by
      clear hmk hind hsplit
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ]
        have hstep : 1 ≤ 1 + η m := by linarith [hη_pos m]
        nlinarith
    have h2 : 0 ≤ ∏ j ∈ Finset.range (k - m), (1 + η (m + j)) :=
      Finset.prod_nonneg fun j _ ↦ by linarith [hη_pos (m + j)]
    have h3 := hprod_le k
    nlinarith
  have hfinal := hind (k - m)
  rw [Nat.add_sub_of_le hmk] at hfinal
  have hcongr : ∀ r, (∑ i ∈ Finset.range r, a i • x (φ.toFun (σ i))) =
      ∑ i ∈ Finset.range r, a i • x (φrec i).1 := fun r ↦
    Finset.sum_congr rfl fun i _ ↦ by rw [hcomp_eq i]
  rw [hcongr m, hcongr k]
  calc ‖∑ i ∈ Finset.range m, a i • x (φrec i).1‖
      ≤ (∏ j ∈ Finset.range (k - m), (1 + η (m + j))) *
          ‖∑ i ∈ Finset.range k, a i • x (φrec i).1‖ := hfinal
    _ ≤ (1 + δ) * ‖∑ i ∈ Finset.range k, a i • x (φrec i).1‖ :=
        mul_le_mul_of_nonneg_right hsub_prod (norm_nonneg _)

/-- **Tree Mazur basic sequence extraction (weak$^*$ case)**: from any weak$^*$-null normalized
rooted tree in `StrongDual ℝ X` of height `n ≥ 1` and any `δ ∈ (0, 1)`, one can extract a full
subtree embedding `φ : FullSubtreeEmb n T` and a compatible tree ordering
`σ : ℕ ≃ CountableTreeSeq n` such that `(xStar (φ.toFun (σ i)))` is `(1 + δ)`-basic. -/
theorem exists_fullSubtreeEmb_basic_weakStar {n : ℕ} (hn : 1 ≤ n)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (xStar : CountableTreeSeq n → StrongDual ℝ X)
    (hx_null : IsWeakStarNullTree xStar) (hx_norm : ∀ s, ‖xStar s‖ = 1)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (T : Set (CountableTreeSeq n)) (_hT : IsFullSubtree T) (φ : FullSubtreeEmb n T)
      (σ : ℕ ≃ CountableTreeSeq n),
      IsCompatibleTreeOrder σ ∧ IsBasicSequenceWith (1 + δ) (fun i ↦ xStar (φ.toFun (σ i))) := by
  refine exists_fullSubtreeEmb_basic_of_mazur hn xStar ?_ hδ.1
  intro F _ t ht η hη
  refine mazur_one_step_of_norming (fun m ↦ xStar (childTreeSeq t m ht))
    (fun m ↦ hx_norm _) ?_ F hη
  intro w hw θ hθ_pos hθ_lt
  have hnot : ¬ ∀ y : X, ‖w y‖ ≤ (1 - θ) * ‖y‖ := by
    intro hall
    have hle : ‖w‖ ≤ 1 - θ := ContinuousLinearMap.opNorm_le_bound w (by linarith) hall
    linarith
  push Not at hnot
  obtain ⟨y, hy⟩ := hnot
  have hy_pos : 0 < ‖y‖ := by
    by_contra hle
    have hy0 : y = 0 := norm_le_zero_iff.mp (not_lt.mp hle)
    subst hy0
    simp at hy
  let y₁ : X := ‖y‖⁻¹ • y
  have hy₁_norm : ‖y₁‖ = 1 := by
    dsimp only [y₁]
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
  let φ : StrongDual ℝ (StrongDual ℝ X) := NormedSpace.inclusionInDoubleDual ℝ X y₁
  refine ⟨φ, ?_, ?_, ?_⟩
  · calc ‖φ‖ ≤ ‖NormedSpace.inclusionInDoubleDual ℝ X‖ * ‖y₁‖ :=
          (NormedSpace.inclusionInDoubleDual ℝ X).le_opNorm y₁
      _ ≤ 1 * 1 :=
          mul_le_mul (NormedSpace.inclusionInDoubleDual_norm_le ℝ X) hy₁_norm.le
            (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · have heval : φ w = w y₁ := rfl
    rw [heval, show w y₁ = ‖y‖⁻¹ * w y by simp [y₁, map_smul, smul_eq_mul], abs_mul,
      abs_of_pos (inv_pos.mpr hy_pos)]
    have hy' : (1 - θ) * ‖y‖ < |w y| := by simpa [Real.norm_eq_abs] using hy
    have hmul : 1 - θ < ‖y‖⁻¹ * |w y| := by
      calc 1 - θ = ‖y‖⁻¹ * ((1 - θ) * ‖y‖) := by field_simp [hy_pos.ne']
        _ < ‖y‖⁻¹ * |w y| := mul_lt_mul_of_pos_left hy' (inv_pos.mpr hy_pos)
    exact hmul.le
  · exact isWeakStarNullTree_iff.mp hx_null t ht y₁

/-- **Tree Mazur basic sequence extraction (weak case)**: from any weakly null normalized rooted
tree in `X` of height `n ≥ 1` and any `δ ∈ (0, 1)`, one can extract a full subtree embedding
`φ : FullSubtreeEmb n T` and a compatible tree ordering `σ : ℕ ≃ CountableTreeSeq n` such that
`(x (φ.toFun (σ i)))` is `(1 + δ)`-basic. -/
theorem exists_fullSubtreeEmb_basic_weak {n : ℕ} (hn : 1 ≤ n)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : CountableTreeSeq n → X)
    (hx_null : IsWeakNullTree x) (hx_norm : ∀ s, ‖x s‖ = 1)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (T : Set (CountableTreeSeq n)) (_hT : IsFullSubtree T) (φ : FullSubtreeEmb n T)
      (σ : ℕ ≃ CountableTreeSeq n),
      IsCompatibleTreeOrder σ ∧ IsBasicSequenceWith (1 + δ) (fun i ↦ x (φ.toFun (σ i))) := by
  refine exists_fullSubtreeEmb_basic_of_mazur hn x ?_ hδ.1
  intro F _ t ht η hη
  refine mazur_one_step_of_norming (fun m ↦ x (childTreeSeq t m ht))
    (fun m ↦ hx_norm _) ?_ F hη
  intro w hw θ hθ_pos _
  obtain ⟨φ, hφ_norm, hφ_w⟩ := exists_dual_vector ℝ w (by rw [hw]; exact one_ne_zero)
  refine ⟨φ, hφ_norm.le, ?_, isWeakNullTree_iff.mp hx_null t ht φ⟩
  rw [hφ_w, hw]
  norm_num
  linarith

end TreeMazur

/-! ### 2. Section 4.1, Lemma 4.2: Good $\ell_p$-Trees from Asymptotic Structure -/

section GoodLpTreesFromAsymptotic

private def shiftTreeNode {n : ℕ} (s : CountableTreeSeq n) : NonRootTreeSeq (n + 1) :=
  ⟨⟨0 :: s.1, by rw [List.length_cons]; exact Nat.add_le_add_right s.2 1⟩, fun h ↦ by
    have := congrArg (fun u : CountableTreeSeq (n + 1) ↦ u.1) h
    simp at this⟩

private theorem shiftTreeNode_child {n : ℕ} (t : CountableTreeSeq n) (k : ℕ) (ht : t.1.length < n) :
    shiftTreeNode (childTreeSeq t k ht) =
      ⟨childTreeSeq (shiftTreeNode t).1 k (by simp [shiftTreeNode]; omega),
        childTreeSeq_ne_root _ _ _⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  simp [shiftTreeNode, List.cons_append]

private theorem shiftTreeNode_trunc {n : ℕ} (s : CountableTreeSeq n) (hs : s.1.length = n)
    (i : Fin (n + 1)) :
    shiftTreeNode (truncTreeSeq s i.1) =
      ⟨truncTreeSeq (shiftTreeNode s).1 (i.1 + 1),
        truncTreeSeq_succ_ne_root (by simp [shiftTreeNode, hs]; omega)⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  simp [shiftTreeNode, List.take_succ_cons]

private theorem areEquivTuples_mono_const {m : ℕ} {E F : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E] [SeminormedAddCommGroup F] [Module ℝ F]
    {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) {x : Fin m → E} {e : Fin m → F}
    (h : AreEquivTuples C₁ x e) : AreEquivTuples C₂ x e := by
  obtain ⟨A, B, hA, hB, hAB, hbd⟩ := areEquivTuples_iff.mp h
  exact areEquivTuples_iff.mpr ⟨A, B, hA, hB, le_trans hAB hC, hbd⟩

private theorem isBasicSequence_mono_const {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) {x : ℕ → E} (h : IsBasicSequenceWith D₁ x) :
    IsBasicSequenceWith D₂ x := by
  rw [isBasicSequenceWith_iff] at h ⊢
  intro m k hmk a
  exact le_trans (h hmk a) (mul_le_mul_of_nonneg_right hD (norm_nonneg _))

private theorem goodLpTree_of_unrooted_weakStar {n : ℕ} (hn : 1 ≤ n)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ε : ℝ} (hε : 0 < ε)
    (x : NonRootTreeSeq (n + 1) → StrongDual ℝ X)
    (hx_null : IsWeakStarNullUnrootedTree x) (hx_norm : ∀ s, ‖x s‖ = 1)
    (hx_branch : ∀ (s : CountableTreeSeq (n + 1)) (hs : s.1.length = n + 1),
      AreEquivTuples ((1 + ε) ^ 2)
        (fun i : Fin (n + 1) ↦ x ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩)
        (lpBasis p (n + 1))) :
    ∃ (σ : ℕ ≃ CountableTreeSeq n) (y : CountableTreeSeq n → StrongDual ℝ X),
      IsGoodLpTree p (1 + ε) (1 + ε) σ y := by
  let x₀ : CountableTreeSeq n → StrongDual ℝ X := fun s ↦ x (shiftTreeNode s)
  have hx₀_null : IsWeakStarNullTree x₀ := by
    rw [isWeakStarNullTree_iff]
    intro t ht z
    have h1 := isWeakStarNullUnrootedTree_iff.mp hx_null (shiftTreeNode t).1
      (by simp [shiftTreeNode]; omega) z
    refine h1.congr fun k ↦ ?_
    dsimp only [x₀]
    rw [shiftTreeNode_child t k ht]
  let δ : ℝ := min ε (1 / 2)
  have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_min hε (by norm_num), lt_of_le_of_lt (min_le_right _ _)
    (by norm_num)⟩
  obtain ⟨T, _hT, φ, σ, hσ, hbasic⟩ :=
    exists_fullSubtreeEmb_basic_weakStar hn x₀ hx₀_null (fun s ↦ hx_norm _) hδ
  refine ⟨σ, fun s ↦ x₀ (φ.toFun s), ?_⟩
  rw [isGoodLpTree_iff]
  refine ⟨by linarith, by linarith, hσ, fun s ↦ hx_norm _,
    isBasicSequence_mono_const (by linarith [min_le_left ε (1 / 2)]) hbasic, fun s hs ↦ ?_⟩
  have hlen' : (shiftTreeNode (φ.toFun s)).1.1.length = n + 1 := by
    simp [shiftTreeNode, φ.length_eq, hs]
  have hbr := hx_branch (shiftTreeNode (φ.toFun s)).1 hlen'
  have hfun_eq : (fun i : Fin (n + 1) ↦ x₀ (φ.toFun (truncTreeSeq s i.1))) =
      fun i : Fin (n + 1) ↦ x ⟨truncTreeSeq (shiftTreeNode (φ.toFun s)).1 (i.1 + 1),
        truncTreeSeq_succ_ne_root (by omega)⟩ := by
    ext i : 1
    dsimp only [x₀]
    rw [φ.map_trunc s i.1, shiftTreeNode_trunc (φ.toFun s) (by rw [φ.length_eq]; exact hs) i]
  have hbasis_eq : (fun i : Fin (n + 1) ↦ WithLp.toLp p (Pi.single i (1 : ℝ))) =
      lpBasis p (n + 1) := funext fun i ↦ (lpBasis_apply p (n + 1) i).symm
  rw [hfun_eq, hbasis_eq]
  exact hbr

/-- **Good $\ell_p$-tree from a weakly null unrooted tree**: given a normalized weakly null
unrooted tree of height `n + 1` (`n ≥ 1`) whose maximal branches are `(1 + ε)²`-equivalent to the
canonical basis of $\ell_p^{n+1}$, shifting by one root coordinate and applying tree Mazur
extraction yields a good $\ell_p$-tree of height `n` with constants `1 + ε` and `1 + ε`. -/
theorem goodLpTree_of_unrooted_weak {n : ℕ} (hn : 1 ≤ n)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ε : ℝ} (hε : 0 < ε)
    (x : NonRootTreeSeq (n + 1) → X)
    (hx_null : IsWeakNullUnrootedTree x) (hx_norm : ∀ s, ‖x s‖ = 1)
    (hx_branch : ∀ (s : CountableTreeSeq (n + 1)) (hs : s.1.length = n + 1),
      AreEquivTuples ((1 + ε) ^ 2)
        (fun i : Fin (n + 1) ↦ x ⟨truncTreeSeq s (i.1 + 1), truncTreeSeq_succ_ne_root (by omega)⟩)
        (lpBasis p (n + 1))) :
    ∃ (σ : ℕ ≃ CountableTreeSeq n) (y : CountableTreeSeq n → X),
      IsGoodLpTree p (1 + ε) (1 + ε) σ y := by
  let x₀ : CountableTreeSeq n → X := fun s ↦ x (shiftTreeNode s)
  have hx₀_null : IsWeakNullTree x₀ := by
    rw [isWeakNullTree_iff]
    intro t ht f
    have h1 := isWeakNullUnrootedTree_iff.mp hx_null (shiftTreeNode t).1
      (by simp [shiftTreeNode]; omega) f
    refine h1.congr fun k ↦ ?_
    dsimp only [x₀]
    rw [shiftTreeNode_child t k ht]
  let δ : ℝ := min ε (1 / 2)
  have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_min hε (by norm_num), lt_of_le_of_lt (min_le_right _ _)
    (by norm_num)⟩
  obtain ⟨T, _hT, φ, σ, hσ, hbasic⟩ :=
    exists_fullSubtreeEmb_basic_weak hn x₀ hx₀_null (fun s ↦ hx_norm _) hδ
  refine ⟨σ, fun s ↦ x₀ (φ.toFun s), ?_⟩
  rw [isGoodLpTree_iff]
  refine ⟨by linarith, by linarith, hσ, fun s ↦ hx_norm _,
    isBasicSequence_mono_const (by linarith [min_le_left ε (1 / 2)]) hbasic, fun s hs ↦ ?_⟩
  have hlen' : (shiftTreeNode (φ.toFun s)).1.1.length = n + 1 := by
    simp [shiftTreeNode, φ.length_eq, hs]
  have hbr := hx_branch (shiftTreeNode (φ.toFun s)).1 hlen'
  have hfun_eq : (fun i : Fin (n + 1) ↦ x₀ (φ.toFun (truncTreeSeq s i.1))) =
      fun i : Fin (n + 1) ↦ x ⟨truncTreeSeq (shiftTreeNode (φ.toFun s)).1 (i.1 + 1),
        truncTreeSeq_succ_ne_root (by omega)⟩ := by
    ext i : 1
    dsimp only [x₀]
    rw [φ.map_trunc s i.1, shiftTreeNode_trunc (φ.toFun s) (by rw [φ.length_eq]; exact hs) i]
  have hbasis_eq : (fun i : Fin (n + 1) ↦ WithLp.toLp p (Pi.single i (1 : ℝ))) =
      lpBasis p (n + 1) := funext fun i ↦ (lpBasis_apply p (n + 1) i).symm
  rw [hfun_eq, hbasis_eq]
  exact hbr

/-- **Good $\ell_p$-trees in dual spaces from weak$^*$ asymptotic structure**: if `X` is separable
and $\ell_p^n \in \{X^*\}_n^{w^*}$ for every `n ≥ 1`, then `StrongDual ℝ X` contains good
$\ell_p$-trees of arbitrary height almost isometrically. -/
theorem hasAlmostIsometricGoodLpTrees_strongDual_of_asymptotic
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace X]
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hIn : ∀ n : ℕ, 1 ≤ n → InWeakStarAsymptoticStructureExact (X := X) (lpBasis p n)) :
    NormedSpace.HasAlmostIsometricGoodLpTrees p (StrongDual ℝ X) := by
  rw [hasAlmostIsometricGoodLpTrees_iff]
  intro n hn ε hε
  obtain ⟨xStar, hx_null, hx_norm, hx_branch⟩ :=
    exists_tree_of_inWeakStarAsymptoticStructure
      (inWeakStarAsymptoticStructureExact_iff.mp (hIn (n + 1) (by omega))) ε hε
  refine goodLpTree_of_unrooted_weakStar hn p hε xStar hx_null hx_norm fun s hs ↦ ?_
  have hle : (1 : ℝ) * (1 + ε) ≤ (1 + ε) ^ 2 := by nlinarith
  exact areEquivTuples_mono_const hle (hx_branch s hs)

/-- **Good $\ell_p$-trees from weak asymptotic structure**: if `StrongDual ℝ X` is separable and
$\ell_p^n \in \{X\}_n$ for every `n ≥ 1`, then `X` contains good $\ell_p$-trees of arbitrary height
almost isometrically. -/
theorem hasAlmostIsometricGoodLpTrees_of_weakAsymptotic
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [SeparableSpace (StrongDual ℝ X)]
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hIn : ∀ n : ℕ, 1 ≤ n → InWeakAsymptoticStructureExact (X := X) (lpBasis p n)) :
    NormedSpace.HasAlmostIsometricGoodLpTrees p X := by
  rw [hasAlmostIsometricGoodLpTrees_iff]
  intro n hn ε hε
  obtain ⟨x, hx_null, hx_norm, hx_branch⟩ :=
    exists_tree_of_inWeakAsymptoticStructure
      (inWeakAsymptoticStructureExact_iff.mp (hIn (n + 1) (by omega))) ε hε
  refine goodLpTree_of_unrooted_weak hn p hε x hx_null hx_norm fun s hs ↦ ?_
  have hle : (1 : ℝ) * (1 + ε) ≤ (1 + ε) ^ 2 := by nlinarith
  exact areEquivTuples_mono_const hle (hx_branch s hs)

end GoodLpTreesFromAsymptotic

/-! ### 3. Section 4.2: Parallel-Edge Counterexample to Naive Non-Triviality -/

section ParallelEdgeCounterexample

/-- **Counterexample to naive non-triviality of bundle graphs**: the bundle graph
`SimpleGraph.BundleGraph.parallel .edge` is formed using a parallel (infinite-branching) operation,
yet has finite vertex set and its iterated family equi-bi-Lipschitz embeds into the Hilbert space
$\ell_2(\mathbb{N}, \mathbb{R})$, which is weak$^*$ asymptotically uniformly convex. -/
theorem parallel_edge_counterexample_to_naive_nontrivial :
    Finite (SimpleGraph.BundleGraph.parallel .edge).Vert ∧
      NormedSpace.EquiBiLipschitzEmbeds
        (fun n : ℕ ↦ ((SimpleGraph.BundleGraph.parallel .edge).iterated n).Vert)
        (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      AsymptoticConvexity.IsWeakStarAUC ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  ⟨SimpleGraph.BundleGraph.fintype_vert_parallel_edge,
    SimpleGraph.BundleGraph.equiBiLipschitz_parallel_edge_lp_two,
    AsymptoticConvexity.isWeakStarAUC_lp_two⟩

end ParallelEdgeCounterexample

end Papers.arxiv_2104_10494

end
