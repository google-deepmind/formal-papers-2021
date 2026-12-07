module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinpeng Li, Gaofeng Zong, "On the necessary
   and sufficient conditions for Peng's law of large numbers under sublinear expectations",
   arXiv:2106.00902, https://arxiv.org/abs/2106.00902. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00902.CanonicalSpace

/-!
# Sublinear Ottaviani Maximal Inequality (`Proposition 2.3`)

This module formalizes Proposition 2.3 of Li and Zong (`arXiv:2106.00902`),
establishing Ottaviani's maximal inequality for partial sums on the canonical kernel-generated
credal space, in existential, `Finset.sup'`, `iSup`, and tail-shifted block forms.

## Main declarations

* `Papers.arxiv_2106_00902.ottaviani_inequality`: existential maximum form of Ottaviani's
  inequality (`Proposition 2.3`).
* `Papers.arxiv_2106_00902.ottaviani_inequality_sup'`: `Finset.sup'` maximum form.
* `Papers.arxiv_2106_00902.ottaviani_inequality_iSup`: `iSup` maximum form.
* `Papers.arxiv_2106_00902.shiftTail`, `Papers.arxiv_2106_00902.measurable_shiftTail`:
  tail-shift operator on `CanonicalSpace` and its measurability.
* `Papers.arxiv_2106_00902.ottaviani_inequality_shift`: shifted-block Ottaviani inequality for
  `S_{N + j} - S_N` (`1 ≤ j ≤ m`) on `canonicalIIDLawSet 𝓟₀`.

## Source correspondence

* Section 2, `Proposition 2.3` (`main.tex` lines 217–222) and Section 5
  (`main.tex` lines 420–442): `ottaviani_inequality`, `ottaviani_inequality_sup'`,
  `ottaviani_inequality_iSup`, `ottaviani_inequality_shift`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
  Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2106_00902

/-! ### 4. Sublinear Ottaviani Inequality (Proposition 2.3) -/

section OttavianiInequality

/-- Prepending a fixed finite prefix `x : Π _ : Finset.Iic m, ℝ` ahead of `ω : CanonicalSpace`. -/
private def prependPrefix (m : ℕ) (x : Π _ : Finset.Iic m, ℝ)
    (ω : CanonicalSpace) : CanonicalSpace :=
  fun j ↦ if h : j ≤ m then x ⟨j, Finset.mem_Iic.mpr h⟩ else ω (j - (m + 1))

private lemma measurable_prependPrefix (m : ℕ) (x : Π _ : Finset.Iic m, ℝ) :
    Measurable (prependPrefix m x) := by
  refine Measurable.of_eval fun j ↦ ?_
  dsimp only [prependPrefix]
  split_ifs with h
  · exact measurable_const
  · exact measurable_pi_apply (j - (m + 1))

private lemma frestrictLe_prependPrefix_of_le {m b : ℕ} (hbm : b ≤ m)
    (x : Π _ : Finset.Iic m, ℝ) (ω : CanonicalSpace) :
    Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) b (prependPrefix m x ω) =
      Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ ℝ) hbm x := by
  ext ⟨i, hi⟩
  simp [prependPrefix, Preorder.frestrictLe₂, le_trans (Finset.mem_Iic.mp hi) hbm]

private lemma canonicalPartialSum_sub_prependPrefix (m n : ℕ) (hmn : m + 1 ≤ n)
    (x : Π _ : Finset.Iic m, ℝ) (ω : CanonicalSpace) :
    canonicalPartialSum n (prependPrefix m x ω) -
      canonicalPartialSum (m + 1) (prependPrefix m x ω) =
      canonicalPartialSum (n - (m + 1)) ω := by
  rw [canonicalPartialSum_sub_eq_sum_range_add hmn, canonicalPartialSum_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hnot : ¬ (m + 1 + r ≤ m) := by lia
  simp only [prependPrefix, dite_eq_right hnot, Nat.add_sub_cancel_left]

/-- Gluing a fixed prefix `x` up to time `m` with a trajectory `u` up to relative time `r`. -/
private def gluePrefix (m : ℕ) (x : Π _ : Finset.Iic m, ℝ) (r : ℕ)
    (u : Π _ : Finset.Iic r, ℝ) : Π _ : Finset.Iic (m + 1 + r), ℝ :=
  fun j ↦ if h : j.1 ≤ m then x ⟨j.1, Finset.mem_Iic.mpr h⟩
    else u ⟨j.1 - (m + 1), Finset.mem_Iic.mpr (by have := Finset.mem_Iic.mp j.2; lia)⟩

private lemma measurable_gluePrefix (m : ℕ) (x : Π _ : Finset.Iic m, ℝ) (r : ℕ) :
    Measurable (gluePrefix m x r) := by
  refine Measurable.of_eval fun j ↦ ?_
  dsimp only [gluePrefix]
  split_ifs with h
  · exact measurable_const
  · exact measurable_pi_apply _

private lemma frestrictLe_prependPrefix_add_eq_gluePrefix (m r : ℕ)
    (x : Π _ : Finset.Iic m, ℝ) (ω : CanonicalSpace) :
    Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) (m + 1 + r) (prependPrefix m x ω) =
      gluePrefix m x r (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) r ω) := by
  ext ⟨j, hj⟩
  simp [prependPrefix, gluePrefix]

private lemma gluePrefix_zero_eq_IicProdIoc (m : ℕ) (x : Π _ : Finset.Iic m, ℝ) (z : ℝ) :
    gluePrefix m x 0 (fun _ : Finset.Iic 0 ↦ z) =
      IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1)
        (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) m z) := by
  ext ⟨j, hj⟩
  rw [Finset.mem_Iic] at hj
  simp only [gluePrefix, IicProdIoc_def, MeasurableEquiv.piSingleton,
    MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  split_ifs with h
  · rfl
  · obtain rfl : j = m + 1 := by lia
    rfl

private lemma gluePrefix_succ_eq_IicProdIoc (m r : ℕ) (x : Π _ : Finset.Iic m, ℝ)
    (u : Π _ : Finset.Iic r, ℝ) (z : ℝ) :
    gluePrefix m x (r + 1)
      (IicProdIoc (X := fun _ : ℕ ↦ ℝ) r (r + 1)
        (u, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) r z)) =
      IicProdIoc (X := fun _ : ℕ ↦ ℝ) (m + 1 + r) ((m + 1 + r) + 1)
        (gluePrefix m x r u,
          MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) (m + 1 + r) z) := by
  ext ⟨j, hj⟩
  rw [Finset.mem_Iic] at hj
  simp only [gluePrefix, IicProdIoc_def, MeasurableEquiv.piSingleton,
    MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  by_cases hjm : j ≤ m
  · rw [dite_eq_left hjm, dite_eq_left (by lia)]
    simp [hjm]
  · by_cases hjmr : j ≤ m + 1 + r
    · rw [dite_eq_right hjm, dite_eq_left (by lia), dite_eq_left hjmr, dite_eq_right hjm]
    · have hj_eq : j = (m + 1 + r) + 1 := by lia
      subst hj_eq
      rw [dite_eq_right (by lia), dite_eq_right (by lia), dite_eq_right (by lia)]
      simp only [eqRec_eq_cast, cast_eq]

/-- Naturality of one-step `partialTraj` pushforward under a measurable map `g : Iic a → Iic b`
intertwining the kernel step. -/
private lemma partialTraj_succ_map_comp_eq
    {a b : ℕ}
    (κ₁ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
    (κ₂ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ₁ n)]
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ₂ n)]
    (g_a : (Π _ : Finset.Iic a, ℝ) → Π _ : Finset.Iic b, ℝ)
    (g_succ : (Π _ : Finset.Iic (a + 1), ℝ) → Π _ : Finset.Iic (b + 1), ℝ)
    (hg_succ : Measurable g_succ)
    (hκ_eq : ∀ u, κ₁ a u = κ₂ b (g_a u))
    (hintertwine : ∀ u z,
      g_succ (IicProdIoc (X := fun _ : ℕ ↦ ℝ) a (a + 1)
        (u, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) a z)) =
      IicProdIoc (X := fun _ : ℕ ↦ ℝ) b (b + 1)
        (g_a u, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) b z))
    (u : Π _ : Finset.Iic a, ℝ) :
    (ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ₁ a (a + 1) u).map g_succ =
      ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ₂ b (b + 1) (g_a u) := by
  have hm₁ : Measurable (fun z : ℝ ↦ IicProdIoc (X := fun _ : ℕ ↦ ℝ) a (a + 1)
      (u, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) a z)) :=
    measurable_IicProdIoc.comp (measurable_prodMk_left.comp (MeasurableEquiv.measurable _))
  have hm₂ : Measurable (fun z : ℝ ↦ IicProdIoc (X := fun _ : ℕ ↦ ℝ) b (b + 1)
      (g_a u, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) b z)) :=
    measurable_IicProdIoc.comp (measurable_prodMk_left.comp (MeasurableEquiv.measurable _))
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply hg_succ hS,
    partialTraj_succ_apply_eq κ₁ a u (g_succ ⁻¹' S) (hS.preimage hg_succ),
    partialTraj_succ_apply_eq κ₂ b (g_a u) S hS,
    Measure.map_apply hm₁ (hS.preimage hg_succ), Measure.map_apply hm₂ hS, hκ_eq u]
  congr 1; ext z
  simp only [Set.mem_preimage, hintertwine u z]

/-- Shifted transition kernels starting from frozen prefix `x : Π _ : Finset.Iic m, ℝ`. -/
private noncomputable def shiftedKernels (m : ℕ) (x : Π _ : Finset.Iic m, ℝ)
    (κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
    (r : ℕ) : ProbabilityTheory.Kernel (Π _ : Finset.Iic r, ℝ) ℝ :=
  (κ (m + 1 + r)).comap (gluePrefix m x r) (measurable_gluePrefix m x r)

private instance instIsMarkovShiftedKernels (m : ℕ) (x : Π _ : Finset.Iic m, ℝ)
    (κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ n)] (r : ℕ) :
    ProbabilityTheory.IsMarkovKernel (shiftedKernels m x κ r) := by
  unfold shiftedKernels; infer_instance

private lemma map_prependPrefix_trajMeasure_shiftedKernels
    (m : ℕ) (x : Π _ : Finset.Iic m, ℝ)
    (κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ n)] :
    (ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) (κ m x)
      (shiftedKernels m x κ)).map (prependPrefix m x) =
      ProbabilityTheory.Kernel.traj (X := fun _ : ℕ ↦ ℝ) κ m x := by
  let Q_shift := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) (κ m x)
    (shiftedKernels m x κ)
  have hfam := ProbabilityTheory.Kernel.isProjectiveMeasureFamily_partialTraj
    (X := fun _ : ℕ ↦ ℝ) κ x
  have hfin : ∀ i : Finset ℕ, IsFiniteMeasure (MeasureTheory.inducedFamily (X := fun _ : ℕ ↦ ℝ)
      (fun n ↦ ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ m n x) i) := by
    intro i
    dsimp only [MeasureTheory.inducedFamily]
    infer_instance
  have hlim : MeasureTheory.IsProjectiveLimit (α := fun _ : ℕ ↦ ℝ)
      (Q_shift.map (prependPrefix m x))
      (MeasureTheory.inducedFamily (X := fun _ : ℕ ↦ ℝ)
        (fun n ↦ ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ m n x)) := by
    rw [MeasureTheory.isProjectiveLimit_nat_iff (X := fun _ : ℕ ↦ ℝ) hfam]
    intro b
    rw [MeasureTheory.inducedFamily_Iic,
      Measure.map_map (Preorder.measurable_frestrictLe b) (measurable_prependPrefix m x)]
    obtain hbm | hmb := le_or_gt b m
    · have hconst : Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) b ∘ prependPrefix m x =
          fun _ : CanonicalSpace ↦ Preorder.frestrictLe₂ (π := fun _ : ℕ ↦ ℝ) hbm x :=
        funext (frestrictLe_prependPrefix_of_le hbm x)
      rw [hconst, Measure.map_const, measure_univ, one_smul,
        ProbabilityTheory.Kernel.partialTraj_le hbm, ProbabilityTheory.Kernel.deterministic_apply]
    · obtain ⟨r, rfl⟩ : ∃ r, b = m + 1 + r := ⟨b - (m + 1), by lia⟩
      have hcomp_glue : Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) (m + 1 + r) ∘ prependPrefix m x =
          gluePrefix m x r ∘ Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) r :=
        funext (frestrictLe_prependPrefix_add_eq_gluePrefix m r x)
      rw [hcomp_glue, ← Measure.map_map (measurable_gluePrefix m x r)
        (Preorder.measurable_frestrictLe r)]
      induction r with
      | zero =>
        rw [map_frestrictLe_trajMeasure_eq (κ m x) (shiftedKernels m x κ) 0,
          ProbabilityTheory.Kernel.partialTraj_self, Measure.id_comp,
          Measure.map_map (measurable_gluePrefix m x 0) (MeasurableEquiv.measurable _)]
        have hcomp0 : gluePrefix m x 0 ∘
            (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℝ)).symm =
            (fun z : Π _ : Finset.Ioc m (m + 1), ℝ ↦
              IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1) (x, z)) ∘
              MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) m := by
          ext z j; exact congr_fun (gluePrefix_zero_eq_IicProdIoc m x z) j
        have hmap_xz : Measurable (fun z : Π _ : Finset.Ioc m (m + 1), ℝ ↦
            IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1) (x, z)) :=
          measurable_IicProdIoc.comp measurable_prodMk_left
        rw [hcomp0, ← Measure.map_map hmap_xz (MeasurableEquiv.measurable _),
          ProbabilityTheory.Kernel.partialTraj_succ_self,
          ProbabilityTheory.Kernel.map_apply _
            (f := IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1)) measurable_IicProdIoc x,
          ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.id_apply,
          Measure.dirac_prod,
          Measure.map_map (g := IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1))
            (f := Prod.mk x) measurable_IicProdIoc measurable_prodMk_left,
          ProbabilityTheory.Kernel.map_apply _ (MeasurableEquiv.measurable _)]
        rfl
      | succ r ih =>
        have heq_idx : m + 1 + (r + 1) = (m + 1 + r) + 1 := by lia
        have hcomp_pt : ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ m
            (m + 1 + (r + 1)) x =
            (ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ
              (m + 1 + r) (m + 1 + (r + 1))) ∘ₘ
              (ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ m (m + 1 + r) x) := by
          rw [heq_idx, ProbabilityTheory.Kernel.partialTraj_succ_eq_comp (by lia),
            ProbabilityTheory.Kernel.comp_apply]
        have hpt_step : ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ
            (m + 1 + r) (m + 1 + (r + 1)) =
            ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ
              (m + 1 + r) ((m + 1 + r) + 1) := by
          cases heq_idx; rfl
        specialize ih (by lia) (funext (frestrictLe_prependPrefix_add_eq_gluePrefix m r x))
        rw [hcomp_pt, hpt_step, ← ih,
          map_frestrictLe_trajMeasure_eq (κ m x) (shiftedKernels m x κ) (r + 1),
          ProbabilityTheory.Kernel.partialTraj_succ_eq_comp (Nat.zero_le r),
          ← Measure.comp_assoc,
          ← map_frestrictLe_trajMeasure_eq (κ m x) (shiftedKernels m x κ) r]
        refine Measure.ext fun S hS ↦ ?_
        rw [Measure.map_apply (measurable_gluePrefix m x (r + 1)) hS,
          Measure.bind_apply (hS.preimage (measurable_gluePrefix m x (r + 1)))
            (Kernel.aemeasurable _),
          Measure.bind_apply hS (Kernel.aemeasurable _),
          lintegral_map (Kernel.measurable_coe _ hS) (measurable_gluePrefix m x r)]
        congr 1 with u
        have hstep := partialTraj_succ_map_comp_eq (shiftedKernels m x κ) κ
          (gluePrefix m x r) (gluePrefix m x (r + 1)) (measurable_gluePrefix m x (r + 1))
          (fun u' ↦ by simp [shiftedKernels, ProbabilityTheory.Kernel.comap_apply])
          (gluePrefix_succ_eq_IicProdIoc m r x) u
        rw [← hstep, Measure.map_apply (measurable_gluePrefix m x (r + 1)) hS]
  exact ((ProbabilityTheory.Kernel.isProjectiveLimit_trajFun (X := fun _ : ℕ ↦ ℝ) κ m x).unique
    hlim).symm

/-- Tail-shift map `ω ↦ (r ↦ ω (k + r))` on `CanonicalSpace`. -/
def shiftTail (k : ℕ) (ω : CanonicalSpace) : CanonicalSpace := fun r ↦ ω (k + r)

/-- Measurability of the tail-shift map `shiftTail k`. -/
theorem measurable_shiftTail (k : ℕ) : Measurable (shiftTail k) :=
  Measurable.of_eval fun r ↦ measurable_pi_apply (k + r)

/-- Restriction of a path of length `m + 1 + r` to its trailing `r + 1` coordinates. -/
private def restrictTailAdd (m r : ℕ) (y : Π _ : Finset.Iic (m + 1 + r), ℝ) :
    Π _ : Finset.Iic r, ℝ :=
  fun i ↦ y ⟨m + 1 + i.1, Finset.mem_Iic.mpr (by have := Finset.mem_Iic.mp i.2; lia)⟩

private lemma measurable_restrictTailAdd (m r : ℕ) : Measurable (restrictTailAdd m r) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

private lemma frestrictLe_shiftTail_eq_restrictTailAdd (m r : ℕ) (ω : CanonicalSpace) :
    Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) r (shiftTail (m + 1) ω) =
      restrictTailAdd m r (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) (m + 1 + r) ω) := by
  ext ⟨i, hi⟩
  simp [shiftTail, restrictTailAdd]

private lemma restrictTailAdd_IicProdIoc (m r : ℕ)
    (y : Π _ : Finset.Iic (m + 1 + r), ℝ) (z : ℝ) :
    restrictTailAdd m (r + 1)
      (IicProdIoc (X := fun _ : ℕ ↦ ℝ) (m + 1 + r) ((m + 1 + r) + 1)
        (y, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) (m + 1 + r) z)) =
      IicProdIoc (X := fun _ : ℕ ↦ ℝ) r (r + 1)
        (restrictTailAdd m r y,
          MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) r z) := by
  ext ⟨i, hi⟩
  rw [Finset.mem_Iic] at hi
  simp only [restrictTailAdd, IicProdIoc_def, MeasurableEquiv.piSingleton,
    MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  by_cases hir : i ≤ r
  · rw [dite_eq_left (by lia), dite_eq_left hir]
  · obtain rfl : i = r + 1 := by lia
    rw [dite_eq_right (by lia), dite_eq_right hir]

/-- Prepending `κ 0, …, κ (m - 1)` and `Kernel.const _ (κ m x)` before shifted kernels `κ'`. -/
private noncomputable def prependedKernels (m : ℕ) (x : Π _ : Finset.Iic m, ℝ)
    (κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
    (κ' : (r : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic r, ℝ) ℝ)
    (j : ℕ) : ProbabilityTheory.Kernel (Π _ : Finset.Iic j, ℝ) ℝ :=
  if h1 : j < m then κ j
  else if h2 : j = m then ProbabilityTheory.Kernel.const (Π _ : Finset.Iic j, ℝ) (κ m x)
  else (κ' (j - (m + 1))).comap
    (fun y : Π _ : Finset.Iic j, ℝ ↦ (fun i : Finset.Iic (j - (m + 1)) ↦
      y ⟨m + 1 + i.1, Finset.mem_Iic.mpr (by have := Finset.mem_Iic.mp i.2; lia)⟩))
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _)

private instance instIsMarkovPrependedKernels (m : ℕ) (x : Π _ : Finset.Iic m, ℝ)
    (κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
    (κ' : (r : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic r, ℝ) ℝ)
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ n)]
    [∀ r, ProbabilityTheory.IsMarkovKernel (κ' r)] (j : ℕ) :
    ProbabilityTheory.IsMarkovKernel (prependedKernels m x κ κ' j) := by
  unfold prependedKernels
  split_ifs with h1 h2 <;> infer_instance

private lemma prependedKernels_mem
    {𝓟_seq : ℕ → Set (Measure ℝ)} (m : ℕ) (x : Π _ : Finset.Iic m, ℝ)
    {κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ}
    (hκ_mem : ∀ (n : ℕ) (y : Π _ : Finset.Iic n, ℝ), κ n y ∈ 𝓟_seq (n + 1))
    {κ' : (r : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic r, ℝ) ℝ}
    (hκ'_mem : ∀ (r : ℕ) (u : Π _ : Finset.Iic r, ℝ), κ' r u ∈ 𝓟_seq (m + 1 + r + 1))
    (j : ℕ) (y : Π _ : Finset.Iic j, ℝ) :
    prependedKernels m x κ κ' j y ∈ 𝓟_seq (j + 1) := by
  unfold prependedKernels
  split_ifs with h1 h2
  · exact hκ_mem j y
  · subst h2
    rw [ProbabilityTheory.Kernel.const_apply]
    exact hκ_mem j x
  · rw [ProbabilityTheory.Kernel.comap_apply]
    have hidx : m + 1 + (j - (m + 1)) + 1 = j + 1 := by lia
    rw [← hidx]
    exact hκ'_mem (j - (m + 1)) _

private lemma map_shiftTail_trajMeasure_prependedKernels
    (m : ℕ) (x : Π _ : Finset.Iic m, ℝ)
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ)
    (κ' : (r : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic r, ℝ) ℝ)
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ n)]
    [∀ r, ProbabilityTheory.IsMarkovKernel (κ' r)] :
    (ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀
      (prependedKernels m x κ κ')).map (shiftTail (m + 1)) =
      ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) (κ m x) κ' := by
  let Q_full := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀
    (prependedKernels m x κ κ')
  let Q_shift := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) (κ m x) κ'
  have hfam_shift : MeasureTheory.IsProjectiveMeasureFamily (α := fun _ : ℕ ↦ ℝ)
      (MeasureTheory.inducedFamily (X := fun _ : ℕ ↦ ℝ) (fun r ↦
        ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ' 0 r ∘ₘ
          ((κ m x).map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℝ)).symm))) := by
    refine MeasureTheory.isProjectiveMeasureFamily_inducedFamily
      (X := fun _ : ℕ ↦ ℝ) _ fun a b hab ↦ ?_
    rw [MeasureTheory.Measure.map_comp
        (μ := (κ m x).map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℝ)).symm)
        (κ := ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ' 0 b)
        (Preorder.measurable_frestrictLe₂ hab),
      ProbabilityTheory.Kernel.partialTraj_map_frestrictLe₂]
  have hfin_shift : ∀ i : Finset ℕ, IsFiniteMeasure (MeasureTheory.inducedFamily
      (X := fun _ : ℕ ↦ ℝ) (fun r ↦
        ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ' 0 r ∘ₘ
          ((κ m x).map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℝ)).symm)) i) := by
    intro i; dsimp only [MeasureTheory.inducedFamily]; infer_instance
  have hproj_shift : IsProjectiveLimit (α := fun _ : ℕ ↦ ℝ) Q_shift
      (MeasureTheory.inducedFamily (X := fun _ : ℕ ↦ ℝ) (fun r ↦
        ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ' 0 r ∘ₘ
          ((κ m x).map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℝ)).symm))) := by
    rw [MeasureTheory.isProjectiveLimit_nat_iff (X := fun _ : ℕ ↦ ℝ) hfam_shift]
    intro r
    rw [MeasureTheory.inducedFamily_Iic, map_frestrictLe_trajMeasure_eq (κ m x) κ' r]
  have hproj_map : IsProjectiveLimit (α := fun _ : ℕ ↦ ℝ)
      (Q_full.map (shiftTail (m + 1)))
      (MeasureTheory.inducedFamily (X := fun _ : ℕ ↦ ℝ) (fun r ↦
        ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ' 0 r ∘ₘ
          ((κ m x).map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℝ)).symm))) := by
    rw [MeasureTheory.isProjectiveLimit_nat_iff (X := fun _ : ℕ ↦ ℝ) hfam_shift]
    intro r
    rw [MeasureTheory.inducedFamily_Iic, ← map_frestrictLe_trajMeasure_eq (κ m x) κ' r,
      Measure.map_map (Preorder.measurable_frestrictLe r) (measurable_shiftTail (m + 1))]
    have hcomp_rt : Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) r ∘ shiftTail (m + 1) =
        restrictTailAdd m r ∘ Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) (m + 1 + r) :=
      funext (frestrictLe_shiftTail_eq_restrictTailAdd m r)
    rw [hcomp_rt, ← Measure.map_map (measurable_restrictTailAdd m r)
      (Preorder.measurable_frestrictLe (m + 1 + r))]
    induction r with
    | zero =>
      rw [map_frestrictLe_trajMeasure_eq μ₀ (prependedKernels m x κ κ') (m + 1 + 0),
        ProbabilityTheory.Kernel.partialTraj_succ_eq_comp (Nat.zero_le m),
        ← Measure.comp_assoc, ← map_frestrictLe_trajMeasure_eq μ₀ (prependedKernels m x κ κ') m,
        map_frestrictLe_trajMeasure_eq (κ m x) κ' 0,
        ProbabilityTheory.Kernel.partialTraj_self, Measure.id_comp]
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.map_apply (measurable_restrictTailAdd m 0) hs,
        Measure.bind_apply (hs.preimage (measurable_restrictTailAdd m 0)) (Kernel.aemeasurable _),
        Measure.map_apply (MeasurableEquiv.measurable _) hs]
      have hinner0 : ∀ y : Π _ : Finset.Iic m, ℝ,
          ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ)
            (prependedKernels m x κ κ') m (m + 1) y
            (restrictTailAdd m 0 ⁻¹' s) =
          κ m x ((MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℝ)).symm ⁻¹' s) := by
        intro y
        have hmap_y : Measurable (fun z : ℝ ↦ IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1)
            (y, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) m z)) :=
          measurable_IicProdIoc.comp (measurable_prodMk_left.comp (MeasurableEquiv.measurable _))
        rw [partialTraj_succ_apply_eq (prependedKernels m x κ κ') m y
            (restrictTailAdd m 0 ⁻¹' s) (hs.preimage (measurable_restrictTailAdd m 0)),
          Measure.map_apply hmap_y (hs.preimage (measurable_restrictTailAdd m 0))]
        have hκ_m : prependedKernels m x κ κ' m y = κ m x := by simp [prependedKernels]
        rw [hκ_m]
        congr 1; ext z
        simp only [Set.mem_preimage]
        have hfn : restrictTailAdd m 0
            (IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1)
              (y, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) m z)) =
            (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℝ)).symm z := by
          ext ⟨i, hi⟩
          rw [Finset.mem_Iic, Nat.le_zero] at hi; subst hi
          simp only [restrictTailAdd, IicProdIoc_def, MeasurableEquiv.piSingleton,
            MeasurableEquiv.piUnique, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
          rw [dite_eq_right (by lia)]
          simp
        rw [hfn]
      simp_rw [hinner0]
      rw [lintegral_const, measure_univ, mul_one]
    | succ r ih =>
      have heq_idx : m + 1 + (r + 1) = (m + 1 + r) + 1 := by lia
      have hpt_comp : ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ)
          (prependedKernels m x κ κ') 0 (m + 1 + (r + 1)) =
          (ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ)
            (prependedKernels m x κ κ') (m + 1 + r) (m + 1 + (r + 1))) ∘ₖ
            (ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ)
              (prependedKernels m x κ κ') 0 (m + 1 + r)) := by
        rw [heq_idx, ProbabilityTheory.Kernel.partialTraj_succ_eq_comp (by lia)]
      specialize ih (funext (frestrictLe_shiftTail_eq_restrictTailAdd m r))
      rw [map_frestrictLe_trajMeasure_eq (κ m x) κ' (r + 1),
        ProbabilityTheory.Kernel.partialTraj_succ_eq_comp (Nat.zero_le r),
        ← Measure.comp_assoc, ← map_frestrictLe_trajMeasure_eq (κ m x) κ' r, ← ih,
        map_frestrictLe_trajMeasure_eq μ₀ (prependedKernels m x κ κ') (m + 1 + (r + 1)),
        hpt_comp, ← Measure.comp_assoc,
        ← map_frestrictLe_trajMeasure_eq μ₀ (prependedKernels m x κ κ') (m + 1 + r)]
      refine Measure.ext fun S hS ↦ ?_
      rw [Measure.map_apply (measurable_restrictTailAdd m (r + 1)) hS,
        Measure.bind_apply (hS.preimage (measurable_restrictTailAdd m (r + 1)))
          (Kernel.aemeasurable _),
        Measure.bind_apply hS (Kernel.aemeasurable _),
        lintegral_map (Kernel.measurable_coe _ hS) (measurable_restrictTailAdd m r)]
      congr 1 with y
      have hpt_step : ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ)
          (prependedKernels m x κ κ') (m + 1 + r) (m + 1 + (r + 1)) y
          (restrictTailAdd m (r + 1) ⁻¹' S) =
          ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ)
            (prependedKernels m x κ κ') (m + 1 + r) ((m + 1 + r) + 1) y
            (restrictTailAdd m (r + 1) ⁻¹' S) := by
        cases heq_idx; rfl
      rw [hpt_step]
      have hκ_eval : ∀ y', prependedKernels m x κ κ' (m + 1 + r) y' =
          κ' r (restrictTailAdd m r y') := by
        intro y'
        have hnot1 : ¬ (m + 1 + r < m) := by lia
        have hnot2 : ¬ (m + 1 + r = m) := by lia
        have hsub : m + 1 + r - (m + 1) = r := by lia
        simp only [prependedKernels, hnot1, hnot2, ↓reduceDIte,
          ProbabilityTheory.Kernel.comap_apply]
        have hsigma : ∀ {a b : ℕ} (hab : a = b)
            (f : Π _ : Finset.Iic a, ℝ) (g : Π _ : Finset.Iic b, ℝ),
            (∀ (i : ℕ) (hia : i ≤ a) (hib : i ≤ b),
              f ⟨i, Finset.mem_Iic.mpr hia⟩ = g ⟨i, Finset.mem_Iic.mpr hib⟩) →
            (⟨a, f⟩ : Σ k, Π _ : Finset.Iic k, ℝ) = ⟨b, g⟩ := by
          intro a b hab f g h
          subst hab
          congr 1
          ext ⟨i, hi⟩
          exact h i (Finset.mem_Iic.mp hi) (Finset.mem_Iic.mp hi)
        exact congrArg (fun p : Σ d, Π _ : Finset.Iic d, ℝ ↦ κ' p.1 p.2)
          (hsigma hsub _ _ fun _ _ _ ↦ rfl)
      have hstep := partialTraj_succ_map_comp_eq (prependedKernels m x κ κ') κ'
        (restrictTailAdd m r) (restrictTailAdd m (r + 1)) (measurable_restrictTailAdd m (r + 1))
        hκ_eval (restrictTailAdd_IicProdIoc m r) y
      rw [← hstep, Measure.map_apply (measurable_restrictTailAdd m (r + 1)) hS]
  exact (hproj_shift.unique hproj_map).symm

/-- Conditional tail bound: for `m + 1 ≤ n`, frozen prefix `x : Π _ : Finset.Iic m, ℝ`, and
`P = Kernel.trajMeasure μ₀ κ ∈ canonicalLawSet 𝓟_seq`, the conditional trajectory probability
`(Kernel.traj κ m x).real {ω | α ≤ |S_n ω - S_{m+1} ω|}` is bounded above by
`upperProb (canonicalLawSet 𝓟_seq) {ω | α ≤ |S_n ω - S_{m+1} ω|}`. -/
private lemma traj_real_tail_le_upperProb
    {𝓟_seq : ℕ → Set (Measure ℝ)}
    {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (hμ₀_mem : μ₀ ∈ 𝓟_seq 0)
    {κ : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ}
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ n)]
    (hκ_mem : ∀ (n : ℕ) (y : Π _ : Finset.Iic n, ℝ), κ n y ∈ 𝓟_seq (n + 1))
    {m n : ℕ} (hmn : m + 1 ≤ n) (α : ℝ) (x : Π _ : Finset.Iic m, ℝ) :
    (ProbabilityTheory.Kernel.traj (X := fun _ : ℕ ↦ ℝ) κ m x).real
      {ω : CanonicalSpace | α ≤ |canonicalPartialSum n ω - canonicalPartialSum (m + 1) ω|} ≤
      ProbabilityTheory.upperProb (canonicalLawSet 𝓟_seq)
        {ω : CanonicalSpace | α ≤ |canonicalPartialSum n ω - canonicalPartialSum (m + 1) ω|} := by
  let B : Set CanonicalSpace :=
    {ω | α ≤ |canonicalPartialSum n ω - canonicalPartialSum (m + 1) ω|}
  let B_shift : Set CanonicalSpace :=
    {ω | α ≤ |canonicalPartialSum (n - (m + 1)) ω|}
  have hB_meas : MeasurableSet B :=
    measurableSet_le measurable_const
      ((measurable_canonicalPartialSum n).sub (measurable_canonicalPartialSum (m + 1))).norm
  have hB_shift_meas : MeasurableSet B_shift :=
    measurableSet_le measurable_const (measurable_canonicalPartialSum (n - (m + 1))).norm
  let κ' := shiftedKernels m x κ
  have hκ'_mem : ∀ (r : ℕ) (u : Π _ : Finset.Iic r, ℝ), κ' r u ∈ 𝓟_seq (m + 1 + r + 1) :=
    fun r u ↦ hκ_mem (m + 1 + r) (gluePrefix m x r u)
  let Q_shift := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) (κ m x) κ'
  let Q_full := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀
    (prependedKernels m x κ κ')
  have hQ_full_mem : Q_full ∈ canonicalLawSet 𝓟_seq :=
    trajMeasure_mem_canonicalLawSet hμ₀_mem (prependedKernels_mem m x hκ_mem hκ'_mem)
  have hpre_prepend : prependPrefix m x ⁻¹' B = B_shift := by
    ext ω
    change α ≤ |canonicalPartialSum n (prependPrefix m x ω) -
      canonicalPartialSum (m + 1) (prependPrefix m x ω)| ↔
      α ≤ |canonicalPartialSum (n - (m + 1)) ω|
    rw [canonicalPartialSum_sub_prependPrefix m n hmn x ω]
  have hpre_shift : shiftTail (m + 1) ⁻¹' B_shift = B := by
    ext ω
    change α ≤ |canonicalPartialSum (n - (m + 1)) (shiftTail (m + 1) ω)| ↔
      α ≤ |canonicalPartialSum n ω - canonicalPartialSum (m + 1) ω|
    rw [canonicalPartialSum_sub_eq_sum_range_add hmn ω, canonicalPartialSum_def]
    rfl
  have htraj_eq : (ProbabilityTheory.Kernel.traj (X := fun _ : ℕ ↦ ℝ) κ m x).real B =
      Q_full.real B := by
    calc (ProbabilityTheory.Kernel.traj (X := fun _ : ℕ ↦ ℝ) κ m x).real B
        = (Q_shift.map (prependPrefix m x)).real B := by
          rw [map_prependPrefix_trajMeasure_shiftedKernels]
      _ = Q_shift.real B_shift := by
          rw [Measure.real_def, Measure.map_apply (measurable_prependPrefix m x) hB_meas,
            hpre_prepend, Measure.real_def]
      _ = (Q_full.map (shiftTail (m + 1))).real B_shift := by
          rw [map_shiftTail_trajMeasure_prependedKernels]
      _ = Q_full.real B := by
          rw [Measure.real_def, Measure.map_apply (measurable_shiftTail (m + 1)) hB_shift_meas,
            hpre_shift, Measure.real_def]
  rw [htraj_eq]
  exact le_upperProb_of_mem (fun _ hQ ↦ isProbabilityMeasure_of_mem_canonicalLawSet hQ)
    hQ_full_mem B

/-- **Proposition 2.3 (Ottaviani's Inequality, existential maximum form)**:
If `0 < c < 1` and `sup_{1 ≤ k ≤ n} V(|S_n - S_k| ≥ α) ≤ c`, then
`V(∃ 1 ≤ k ≤ n, |S_k| ≥ 2α) ≤ (1 - c)⁻¹ * V(|S_n| ≥ α)`. -/
theorem ottaviani_inequality
    {𝓟_seq : ℕ → Set (Measure ℝ)}
    (hne : ∀ j, (𝓟_seq j).Nonempty)
    (hprob : ∀ j, ∀ μ ∈ 𝓟_seq j, IsProbabilityMeasure μ)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n : ℕ) (α : ℝ)
    (htail : ∀ k ∈ Finset.Icc 1 n,
      ProbabilityTheory.upperProb (canonicalLawSet 𝓟_seq)
        {ω | α ≤ |canonicalPartialSum n ω - canonicalPartialSum k ω|} ≤ c) :
    ProbabilityTheory.upperProb (canonicalLawSet 𝓟_seq)
      {ω | ∃ k ∈ Finset.Icc 1 n, 2 * α ≤ |canonicalPartialSum k ω|} ≤
      (1 - c)⁻¹ * ProbabilityTheory.upperProb (canonicalLawSet 𝓟_seq)
        {ω | α ≤ |canonicalPartialSum n ω|} := by
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  have h𝓟_ne : (canonicalLawSet 𝓟_seq).Nonempty := nonempty_canonicalLawSet hne hprob
  have h𝓟_prob : ∀ P ∈ canonicalLawSet 𝓟_seq, IsProbabilityMeasure P :=
    fun _ hP ↦ isProbabilityMeasure_of_mem_canonicalLawSet hP
  let E_max : Set CanonicalSpace :=
    {ω | ∃ k ∈ Finset.Icc 1 n, 2 * α ≤ |canonicalPartialSum k ω|}
  let E_end : Set CanonicalSpace := {ω | α ≤ |canonicalPartialSum n ω|}
  have h_each_P : ∀ P ∈ canonicalLawSet 𝓟_seq,
      (1 - c) * P.real E_max ≤ P.real E_end := by
    intro P hP
    have := h𝓟_prob P hP
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hE0 : E_max = ∅ := by ext ω; simp [E_max]
      rw [hE0, measureReal_empty, mul_zero]
      exact measureReal_nonneg
    · rw [mem_canonicalLawSet_iff] at hP
      obtain ⟨μ₀, hμ₀_prob, κ, hκ_markov, hμ₀_mem, hκ_mem, rfl⟩ := hP
      let P₀ := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ
      have : IsProbabilityMeasure P₀ := inferInstance
      let A : ℕ → Set CanonicalSpace := fun k ↦
        {ω | (∀ l ∈ Finset.Ico 1 k, |canonicalPartialSum l ω| < 2 * α) ∧
          2 * α ≤ |canonicalPartialSum k ω|}
      have hA_filt : ∀ k, MeasurableSet[canonicalFiltration k] (A k) := by
        intro k
        have h1 : MeasurableSet[canonicalFiltration k]
            (⋂ l ∈ Finset.Ico 1 k, {ω : CanonicalSpace | |canonicalPartialSum l ω| < 2 * α}) := by
          refine MeasurableSet.biInter (Finset.Ico 1 k).countable_toSet fun l hl ↦ ?_
          rw [Finset.mem_Ico] at hl
          have h1l : Measurable[canonicalFiltration k] (fun ω ↦ |canonicalPartialSum l ω|) :=
            (continuous_abs.measurable.comp
              (measurable_canonicalPartialSum_canonicalFiltration l)).mono
              (canonicalFiltration_mono (by lia)) le_rfl
          exact measurableSet_Iio.preimage h1l
        have h2 : MeasurableSet[canonicalFiltration k]
            {ω : CanonicalSpace | 2 * α ≤ |canonicalPartialSum k ω|} :=
          measurableSet_Ici.preimage
            (continuous_abs.measurable.comp
              (measurable_canonicalPartialSum_canonicalFiltration k))
        convert h1.inter h2 using 1
        ext ω; simp [A]
      have hA_meas : ∀ k, MeasurableSet (A k) :=
        fun k ↦ canonicalFiltration_le k _ (hA_filt k)
      have hA_disj : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ) A := by
        intro k₁ hk₁ k₂ hk₂ hne_k
        rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
        change Disjoint (A k₁) (A k₂)
        rw [Set.disjoint_left]
        intro ω hω₁ hω₂
        rcases lt_or_gt_of_ne hne_k with hlt | hgt
        · have := hω₂.1 k₁ (Finset.mem_Ico.mpr ⟨hk₁.1, hlt⟩)
          linarith [hω₁.2]
        · have := hω₁.1 k₂ (Finset.mem_Ico.mpr ⟨hk₂.1, hgt⟩)
          linarith [hω₂.2]
      have hE_union : E_max = ⋃ k ∈ Finset.Icc 1 n, A k := by
        ext ω
        simp only [E_max, A, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨k, hk, hge⟩
          let S := (Finset.Icc 1 n).filter (fun j ↦ 2 * α ≤ |canonicalPartialSum j ω|)
          have hS_ne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, hge⟩⟩
          let k₀ := S.min' hS_ne
          have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hS_ne
          rw [Finset.mem_filter] at hk₀_mem
          refine ⟨k₀, hk₀_mem.1, fun l hl ↦ ?_, hk₀_mem.2⟩
          rw [Finset.mem_Ico] at hl; rw [Finset.mem_Icc] at hk₀_mem
          by_contra hnot; push Not at hnot
          have hlS : l ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hl.1, le_trans (le_of_lt hl.2) hk₀_mem.1.2⟩, hnot⟩
          exact not_lt_of_ge (Finset.min'_le S l hlS) hl.2
        · rintro ⟨k, hk, _, hge⟩; exact ⟨k, hk, hge⟩
      have hP_E_max : P₀.real E_max = ∑ k ∈ Finset.Icc 1 n, P₀.real (A k) := by
        rw [hE_union]
        exact measureReal_biUnion_finset hA_disj (fun k _ ↦ hA_meas k)
      let B : ℕ → Set CanonicalSpace := fun k ↦
        {ω | α ≤ |canonicalPartialSum n ω - canonicalPartialSum k ω|}
      have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦
        measurableSet_le measurable_const
          ((measurable_canonicalPartialSum n).sub (measurable_canonicalPartialSum k)).norm
      have h_sub_end : (⋃ k ∈ Finset.Icc 1 n, A k ∩ (B k)ᶜ) ⊆ E_end := by
        rintro ω
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff, B, A, E_end,
          Set.mem_ofPred_eq, not_le, exists_prop]
        rintro ⟨k, _, ⟨_, hk_ge⟩, hk_lt⟩
        have htri : |canonicalPartialSum k ω| ≤
            |canonicalPartialSum n ω - canonicalPartialSum k ω| + |canonicalPartialSum n ω| := by
          calc |canonicalPartialSum k ω|
              = |-(canonicalPartialSum n ω - canonicalPartialSum k ω) +
                  canonicalPartialSum n ω| := by
                congr 1; ring
            _ ≤ |-(canonicalPartialSum n ω - canonicalPartialSum k ω)| +
                  |canonicalPartialSum n ω| := abs_add_le _ _
            _ = |canonicalPartialSum n ω - canonicalPartialSum k ω| +
                  |canonicalPartialSum n ω| := by rw [abs_neg]
        linarith
      have h_disj_compl : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ)
          (fun k ↦ A k ∩ (B k)ᶜ) :=
        hA_disj.mono fun _ ↦ Set.inter_subset_left
      have hsum_compl_le : ∑ k ∈ Finset.Icc 1 n, P₀.real (A k ∩ (B k)ᶜ) ≤ P₀.real E_end := by
        rw [← measureReal_biUnion_finset h_disj_compl
          (fun k _ ↦ (hA_meas k).inter (hB_meas k).compl)]
        exact measureReal_mono h_sub_end
      have h_split_Ak : ∀ k, P₀.real (A k) =
          P₀.real (A k ∩ (B k)ᶜ) + P₀.real (A k ∩ B k) := by
        intro k
        rw [add_comm, ← Set.sdiff_eq]
        exact (measureReal_inter_add_sdiff (s := A k) (hB_meas k)).symm
      have h_cond_bound : ∀ k ∈ Finset.Icc 1 n, P₀.real (A k ∩ B k) ≤ c * P₀.real (A k) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        rcases eq_or_lt_of_le hk.2 with rfl | hkn
        · have hBn_empty : B k = ∅ := by
            have hBn_le : ProbabilityTheory.upperProb (canonicalLawSet 𝓟_seq) (B k) ≤ c :=
              htail k (Finset.mem_Icc.mpr ⟨hk.1, le_rfl⟩)
            by_cases hα : α ≤ 0
            · have hBn_univ : B k = Set.univ := by ext ω; simp [B, hα]
              rw [hBn_univ, upperProb_univ h𝓟_ne h𝓟_prob] at hBn_le
              linarith
            · push Not at hα
              ext ω; simp [B, not_le.mpr hα]
          rw [hBn_empty, Set.inter_empty, measureReal_empty]
          exact mul_nonneg hc0.le measureReal_nonneg
        · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by lia⟩
          obtain ⟨E, hE_meas, hA_eq⟩ :=
            (measurableSet_canonicalFiltration_succ_iff m (A (m + 1))).mp (hA_filt (m + 1))
          have hAB_int : P₀.real (A (m + 1) ∩ B (m + 1)) =
              ∫ x in E, (ProbabilityTheory.Kernel.traj (X := fun _ : ℕ ↦ ℝ) κ m x).real
                (B (m + 1)) ∂(P₀.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m)) := by
            have h1 : P₀.real (A (m + 1) ∩ B (m + 1)) =
                ∫ ω in Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m ⁻¹' E,
                  (B (m + 1)).indicator (1 : CanonicalSpace → ℝ) ω ∂P₀ := by
              rw [← integral_indicator_one ((hA_meas (m + 1)).inter (hB_meas (m + 1))),
                ← hA_eq,
                ← MeasureTheory.integral_indicator
                  (hE_meas.preimage (Preorder.measurable_frestrictLe m))]
              refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
              by_cases hω : ω ∈ Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m ⁻¹' E <;>
                simp [Set.indicator, hω]
            rw [h1]
            let ν₀ := μ₀.map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℝ)).symm
            have hP₀_def : P₀ = (ProbabilityTheory.Kernel.traj (X := fun _ : ℕ ↦ ℝ) κ 0) ∘ₘ ν₀ :=
              rfl
            have hmap_def : P₀.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m) =
                (ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ 0 m) ∘ₘ ν₀ :=
              map_frestrictLe_trajMeasure_eq μ₀ κ m
            have houter_meas : StronglyMeasurable (fun x : Π _ : Finset.Iic m, ℝ ↦
                (ProbabilityTheory.Kernel.traj (X := fun _ : ℕ ↦ ℝ) κ m x).real (B (m + 1))) :=
              (ENNReal.measurable_toReal.comp
                (Kernel.measurable_coe _ (hB_meas (m + 1)))).stronglyMeasurable
            have houter_int : Integrable (fun x : Π _ : Finset.Iic m, ℝ ↦
                (ProbabilityTheory.Kernel.traj (X := fun _ : ℕ ↦ ℝ) κ m x).real (B (m + 1)))
                ((ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ 0 m) ∘ₘ ν₀) :=
              Integrable.of_bound houter_meas.aestronglyMeasurable 1
                (Filter.Eventually.of_forall fun _ ↦ by
                  rw [Measure.real_def, Real.norm_of_nonneg ENNReal.toReal_nonneg]
                  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [prob_le_one]))
            have hind_int : Integrable ((B (m + 1)).indicator (1 : CanonicalSpace → ℝ))
                ((ProbabilityTheory.Kernel.traj (X := fun _ : ℕ ↦ ℝ) κ 0) ∘ₘ ν₀) :=
              (integrable_const (1 : ℝ)).indicator (hB_meas (m + 1))
            rw [hmap_def, ← MeasureTheory.integral_indicator hE_meas,
              integral_comp_eq ν₀ _ (houter_int.indicator hE_meas),
              hP₀_def, ← MeasureTheory.integral_indicator
                (hE_meas.preimage (Preorder.measurable_frestrictLe m)),
              integral_comp_eq ν₀ _ (hind_int.indicator
                (hE_meas.preimage (Preorder.measurable_frestrictLe m)))]
            congr 1 with x₀
            have hset := ProbabilityTheory.Kernel.setIntegral_traj_partialTraj (κ := κ) (x₀ := x₀)
              (Nat.zero_le m) ((integrable_const (1 : ℝ)).indicator (hB_meas (m + 1))) hE_meas
            simp only [Pi.one_def] at hset ⊢
            rw [MeasureTheory.integral_indicator hE_meas,
              MeasureTheory.integral_indicator
                (hE_meas.preimage (Preorder.measurable_frestrictLe m)),
              ← hset]
            congr 1 with x
            rw [integral_indicator_const (1 : ℝ) (hB_meas (m + 1)), smul_eq_mul, mul_one]
          have hA_int : P₀.real (A (m + 1)) =
              ∫ _ in E, (1 : ℝ) ∂(P₀.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m)) := by
            rw [← hA_eq, Measure.real_def,
              ← Measure.map_apply (Preorder.measurable_frestrictLe m) hE_meas,
              MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
            rfl
          rw [hAB_int, hA_int, ← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_mono_on
            (Integrable.of_bound
              ((ENNReal.measurable_toReal.comp
                (Kernel.measurable_coe _
                  (hB_meas (m + 1)))).stronglyMeasurable.aestronglyMeasurable)
              1 (Filter.Eventually.of_forall fun _ ↦ by
                dsimp only [Function.comp_apply]
                rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
                exact ENNReal.toReal_le_of_le_ofReal zero_le_one
                  (by simp [prob_le_one]))).integrableOn
            ((integrable_const (1 : ℝ)).const_mul c).integrableOn hE_meas fun x _ ↦ ?_
          rw [mul_one]
          exact (traj_real_tail_le_upperProb hμ₀_mem hκ_mem hk.2 α x).trans
            (htail (m + 1) (Finset.mem_Icc.mpr hk))
      calc (1 - c) * P₀.real E_max
          = ∑ k ∈ Finset.Icc 1 n, (1 - c) * P₀.real (A k) := by
            rw [hP_E_max, Finset.mul_sum]
        _ = ∑ k ∈ Finset.Icc 1 n,
              (P₀.real (A k ∩ (B k)ᶜ) + (P₀.real (A k ∩ B k) - c * P₀.real (A k))) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have := h_split_Ak k
            linarith
        _ ≤ ∑ k ∈ Finset.Icc 1 n, P₀.real (A k ∩ (B k)ᶜ) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            linarith [h_cond_bound k hk]
        _ ≤ P₀.real E_end := hsum_compl_le
  rw [upperProb_apply]
  refine csSup_le (h𝓟_ne.image _) ?_
  rintro _ ⟨P, hP, rfl⟩
  dsimp only
  have := h𝓟_prob P hP
  have h1 := h_each_P P hP
  have h2 : P.real E_end ≤ ProbabilityTheory.upperProb (canonicalLawSet 𝓟_seq) E_end :=
    le_upperProb_of_mem h𝓟_prob hP E_end
  exact (le_inv_mul_iff₀ h1c_pos).mpr (h1.trans h2)

/-- **Proposition 2.3 (`Finset.sup'` maximum form)**: For `1 ≤ n`, `0 < c < 1`, and
`sup_{1 ≤ k ≤ n} V(|S_n - S_k| ≥ α) ≤ c`,
`V(sup'_{1 ≤ k ≤ n} |S_k| ≥ 2α) ≤ (1 - c)⁻¹ * V(|S_n| ≥ α)`. -/
theorem ottaviani_inequality_sup'
    {𝓟_seq : ℕ → Set (Measure ℝ)}
    (hne : ∀ j, (𝓟_seq j).Nonempty)
    (hprob : ∀ j, ∀ μ ∈ 𝓟_seq j, IsProbabilityMeasure μ)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {n : ℕ} (hn : 1 ≤ n) (α : ℝ)
    (htail : ∀ k ∈ Finset.Icc 1 n,
      ProbabilityTheory.upperProb (canonicalLawSet 𝓟_seq)
        {ω | α ≤ |canonicalPartialSum n ω - canonicalPartialSum k ω|} ≤ c) :
    ProbabilityTheory.upperProb (canonicalLawSet 𝓟_seq)
      {ω | 2 * α ≤ (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        (fun k ↦ |canonicalPartialSum k ω|)} ≤
      (1 - c)⁻¹ * ProbabilityTheory.upperProb (canonicalLawSet 𝓟_seq)
        {ω | α ≤ |canonicalPartialSum n ω|} := by
  have heq : {ω : CanonicalSpace | 2 * α ≤
      (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        (fun k ↦ |canonicalPartialSum k ω|)} =
      {ω | ∃ k ∈ Finset.Icc 1 n, 2 * α ≤ |canonicalPartialSum k ω|} := by
    ext ω
    refine ⟨fun h ↦ ?_, fun ⟨k, hk, h⟩ ↦
      le_trans h (Finset.le_sup' (fun k ↦ |canonicalPartialSum k ω|) hk)⟩
    change 2 * α ≤ (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
      (fun k ↦ |canonicalPartialSum k ω|) at h
    obtain ⟨k, hk, h⟩ :=
      (Finset.le_sup'_iff (H := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩)).mp h
    exact ⟨k, hk, h⟩
  rw [heq]
  exact ottaviani_inequality hne hprob hc0 hc1 n α htail

/-- **Proposition 2.3 (`iSup` maximum form)**: For `1 ≤ n`, `0 < c < 1`, and
`sup_{1 ≤ k ≤ n} V(|S_n - S_k| ≥ α) ≤ c`,
`V(⨆ k : Finset.Icc 1 n, |S_k| ≥ 2α) ≤ (1 - c)⁻¹ * V(|S_n| ≥ α)`. -/
theorem ottaviani_inequality_iSup
    {𝓟_seq : ℕ → Set (Measure ℝ)}
    (hne : ∀ j, (𝓟_seq j).Nonempty)
    (hprob : ∀ j, ∀ μ ∈ 𝓟_seq j, IsProbabilityMeasure μ)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {n : ℕ} (hn : 1 ≤ n) (α : ℝ)
    (htail : ∀ k ∈ Finset.Icc 1 n,
      ProbabilityTheory.upperProb (canonicalLawSet 𝓟_seq)
        {ω | α ≤ |canonicalPartialSum n ω - canonicalPartialSum k ω|} ≤ c) :
    ProbabilityTheory.upperProb (canonicalLawSet 𝓟_seq)
      {ω | 2 * α ≤ ⨆ k : Finset.Icc 1 n, |canonicalPartialSum k.1 ω|} ≤
      (1 - c)⁻¹ * ProbabilityTheory.upperProb (canonicalLawSet 𝓟_seq)
        {ω | α ≤ |canonicalPartialSum n ω|} := by
  have : Nonempty (Finset.Icc 1 n) := ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩⟩
  have heq : {ω : CanonicalSpace | 2 * α ≤ ⨆ k : Finset.Icc 1 n, |canonicalPartialSum k.1 ω|} =
      {ω | ∃ k ∈ Finset.Icc 1 n, 2 * α ≤ |canonicalPartialSum k ω|} := by
    ext ω
    change 2 * α ≤ ⨆ k : Finset.Icc 1 n, |canonicalPartialSum k.1 ω| ↔
      ∃ k ∈ Finset.Icc 1 n, 2 * α ≤ |canonicalPartialSum k ω|
    rw [Finite.le_ciSup_iff]
    exact ⟨fun ⟨⟨k, hk⟩, h⟩ ↦ ⟨k, hk, h⟩, fun ⟨k, hk, h⟩ ↦ ⟨⟨k, hk⟩, h⟩⟩
  rw [heq]
  exact ottaviani_inequality hne hprob hc0 hc1 n α htail

private lemma shiftTail_prependPrefix (m : ℕ) (x : Π _ : Finset.Iic m, ℝ) (ω : CanonicalSpace) :
    shiftTail (m + 1) (prependPrefix m x ω) = ω := by
  ext r
  have hnot : ¬ (m + 1 + r ≤ m) := by lia
  simp only [shiftTail, prependPrefix, dite_eq_right hnot, Nat.add_sub_cancel_left]

/-- Shift invariance of `upperProb (canonicalIIDLawSet 𝓟₀)` under `shiftTail N`. -/
theorem upperProb_canonicalIIDLawSet_shiftTail_preimage
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ μ ∈ 𝓟₀, IsProbabilityMeasure μ)
    (N : ℕ) {B₀ : Set CanonicalSpace} (hB₀ : MeasurableSet B₀) :
    ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀) (shiftTail N ⁻¹' B₀) =
      ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀) B₀ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hid : shiftTail 0 = id := by ext ω r; simp [shiftTail]
    rw [hid, Set.preimage_id]
  · obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by lia⟩
    have h𝓟_ne : (canonicalIIDLawSet 𝓟₀).Nonempty := by
      rw [canonicalIIDLawSet_def]
      exact nonempty_canonicalLawSet (fun _ ↦ hne) (fun _ ↦ hprob)
    have h𝓟_prob : ∀ P ∈ canonicalIIDLawSet 𝓟₀, IsProbabilityMeasure P := by
      intro P hP
      rw [canonicalIIDLawSet_def] at hP
      exact isProbabilityMeasure_of_mem_canonicalLawSet hP
    let B_sh : Set CanonicalSpace := shiftTail (k + 1) ⁻¹' B₀
    have hB_sh : MeasurableSet B_sh := hB₀.preimage (measurable_shiftTail (k + 1))
    apply le_antisymm
    · rw [upperProb_apply]
      refine csSup_le (h𝓟_ne.image _) ?_
      rintro _ ⟨P, hP, rfl⟩
      rw [mem_canonicalIIDLawSet_iff, mem_canonicalLawSet_iff] at hP
      obtain ⟨μ₀, hμ₀_prob, κ, hκ_markov, hμ₀_mem, hκ_mem, rfl⟩ := hP
      let P₀ := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ
      have := h𝓟_prob P₀ (by
        rw [canonicalIIDLawSet_def]
        exact trajMeasure_mem_canonicalLawSet hμ₀_mem hκ_mem)
      let ν₀ := μ₀.map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℝ)).symm
      have h0 : P₀ = (ProbabilityTheory.Kernel.traj (X := fun _ : ℕ ↦ ℝ) κ 0) ∘ₘ ν₀ := rfl
      have houter_meas : StronglyMeasurable (fun x : Π _ : Finset.Iic k, ℝ ↦
          (ProbabilityTheory.Kernel.traj (X := fun _ : ℕ ↦ ℝ) κ k x).real B_sh) :=
        (ENNReal.measurable_toReal.comp (Kernel.measurable_coe _ hB_sh)).stronglyMeasurable
      have houter_int : Integrable (fun x : Π _ : Finset.Iic k, ℝ ↦
          (ProbabilityTheory.Kernel.traj (X := fun _ : ℕ ↦ ℝ) κ k x).real B_sh)
          ((ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ ℝ) κ 0 k) ∘ₘ ν₀) :=
        Integrable.of_bound houter_meas.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun _ ↦ by
            rw [Measure.real_def, Real.norm_of_nonneg ENNReal.toReal_nonneg]
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [prob_le_one]))
      have hind_int : Integrable (B_sh.indicator (1 : CanonicalSpace → ℝ))
          ((ProbabilityTheory.Kernel.traj (X := fun _ : ℕ ↦ ℝ) κ 0) ∘ₘ ν₀) :=
        (integrable_const (1 : ℝ)).indicator hB_sh
      have hdisint : P₀.real B_sh =
          ∫ x, (ProbabilityTheory.Kernel.traj (X := fun _ : ℕ ↦ ℝ) κ k x).real B_sh
            ∂(P₀.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) k)) := by
        rw [← integral_indicator_one hB_sh, map_frestrictLe_trajMeasure_eq μ₀ κ k,
          integral_comp_eq ν₀ _ houter_int, h0, integral_comp_eq ν₀ _ hind_int]
        congr 1 with x₀
        have hset := ProbabilityTheory.Kernel.setIntegral_traj_partialTraj (κ := κ) (x₀ := x₀)
          (Nat.zero_le k) ((integrable_const (1 : ℝ)).indicator hB_sh) MeasurableSet.univ
        simp only [Pi.one_def] at hset ⊢
        rw [← MeasureTheory.setIntegral_univ (f := B_sh.indicator (fun _ ↦ (1 : ℝ))),
          ← Set.preimage_univ (f := Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) k), ← hset,
          MeasureTheory.setIntegral_univ]
        congr 1 with x
        rw [integral_indicator_const (1 : ℝ) hB_sh, smul_eq_mul, mul_one]
      have hfiber : ∀ x : Π _ : Finset.Iic k, ℝ,
          (ProbabilityTheory.Kernel.traj (X := fun _ : ℕ ↦ ℝ) κ k x).real B_sh ≤
            ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀) B₀ := by
        intro x
        have hx_prob : IsProbabilityMeasure (κ k x) := hprob (κ k x) (hκ_mem k x)
        let Q_sh := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) (κ k x)
          (shiftedKernels k x κ)
        have hQ_mem : Q_sh ∈ canonicalIIDLawSet 𝓟₀ := by
          rw [canonicalIIDLawSet_def]
          exact trajMeasure_mem_canonicalLawSet (hκ_mem k x)
            (fun r u ↦ hκ_mem (k + 1 + r) (gluePrefix k x r u))
        have hpre_pre : prependPrefix k x ⁻¹' B_sh = B₀ := by
          ext ω
          simp only [B_sh, Set.mem_preimage, shiftTail_prependPrefix]
        rw [← map_prependPrefix_trajMeasure_shiftedKernels k x κ, Measure.real_def,
          Measure.map_apply (measurable_prependPrefix k x) hB_sh, hpre_pre, ← Measure.real_def]
        exact le_upperProb_of_mem h𝓟_prob hQ_mem B₀
      dsimp only
      change P₀.real B_sh ≤ ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀) B₀
      rw [hdisint]
      have hmap_prob : IsProbabilityMeasure
          (P₀.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) k)) :=
        ⟨by
          rw [Measure.map_apply (Preorder.measurable_frestrictLe k) MeasurableSet.univ,
            Set.preimage_univ]
          exact measure_univ⟩
      calc ∫ x, (ProbabilityTheory.Kernel.traj (X := fun _ : ℕ ↦ ℝ) κ k x).real B_sh
              ∂(P₀.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) k))
          ≤ ∫ _ : Π _ : Finset.Iic k, ℝ,
              ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀) B₀
              ∂(P₀.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) k)) :=
            integral_mono (by
              rw [← map_frestrictLe_trajMeasure_eq μ₀ κ k] at houter_int
              exact houter_int) (integrable_const _) hfiber
        _ = ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀) B₀ := by simp [probReal_univ]
    · rw [upperProb_apply]
      refine csSup_le (h𝓟_ne.image _) ?_
      rintro _ ⟨Q, hQ, rfl⟩
      rw [mem_canonicalIIDLawSet_iff, mem_canonicalLawSet_iff] at hQ
      obtain ⟨ν₀, hν₀_prob, κ', hκ'_markov, hν₀_mem, hκ'_mem, rfl⟩ := hQ
      let Q₀ := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) ν₀ κ'
      have := h𝓟_prob Q₀ (by
        rw [canonicalIIDLawSet_def]
        exact trajMeasure_mem_canonicalLawSet hν₀_mem hκ'_mem)
      let x₀ : Π _ : Finset.Iic k, ℝ := fun _ ↦ 0
      let κ_base : (n : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ :=
        fun n ↦ ProbabilityTheory.Kernel.const (Π _ : Finset.Iic n, ℝ) ν₀
      have hκ_base_markov : ∀ n, ProbabilityTheory.IsMarkovKernel (κ_base n) := fun _ ↦ by
        dsimp only [κ_base]; infer_instance
      have hκ_base_mem : ∀ (n : ℕ) (y : Π _ : Finset.Iic n, ℝ), κ_base n y ∈ 𝓟₀ :=
        fun _ _ ↦ hν₀_mem
      have hκ_m_eq : κ_base k x₀ = ν₀ := rfl
      let Q_full := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) ν₀
        (prependedKernels k x₀ κ_base κ')
      have hQ_full_mem : Q_full ∈ canonicalIIDLawSet 𝓟₀ := by
        rw [canonicalIIDLawSet_def]
        exact trajMeasure_mem_canonicalLawSet hν₀_mem
          (prependedKernels_mem (𝓟_seq := fun _ ↦ 𝓟₀) k x₀ hκ_base_mem hκ'_mem)
      have hmap_eq : Q_full.map (shiftTail (k + 1)) = Q₀ := by
        have h := map_shiftTail_trajMeasure_prependedKernels k x₀ ν₀ κ_base κ'
        rw [hκ_m_eq] at h
        exact h
      have hreal_eq : Q₀.real B₀ = Q_full.real B_sh := by
        rw [← hmap_eq, Measure.real_def, Measure.map_apply (measurable_shiftTail (k + 1)) hB₀,
          ← Measure.real_def]
      dsimp only
      change Q₀.real B₀ ≤ ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀) B_sh
      rw [hreal_eq]
      exact le_upperProb_of_mem h𝓟_prob hQ_full_mem B_sh

/-- **Shifted-block Ottaviani inequality**: on `canonicalIIDLawSet 𝓟₀`, for any offset `N : ℕ`,
length `m : ℕ`, `0 < c < 1`, and `α : ℝ` satisfying
`∀ j ∈ Finset.Icc 1 m, upperProb (canonicalIIDLawSet 𝓟₀) {ω | α ≤ |S_{N+m} ω - S_{N+j} ω|} ≤ c`,
we have
`upperProb (canonicalIIDLawSet 𝓟₀) {ω | ∃ j ∈ Finset.Icc 1 m, 2 * α ≤ |S_{N+j} ω - S_N ω|} ≤
  (1 - c)⁻¹ * upperProb (canonicalIIDLawSet 𝓟₀) {ω | α ≤ |S_{N+m} ω - S_N ω|}`. -/
theorem ottaviani_inequality_shift
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ μ ∈ 𝓟₀, IsProbabilityMeasure μ)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (N m : ℕ) (α : ℝ)
    (htail : ∀ j ∈ Finset.Icc 1 m,
      ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀)
        {ω | α ≤ |canonicalPartialSum (N + m) ω - canonicalPartialSum (N + j) ω|} ≤ c) :
    ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀)
      {ω | ∃ j ∈ Finset.Icc 1 m,
        2 * α ≤ |canonicalPartialSum (N + j) ω - canonicalPartialSum N ω|} ≤
      (1 - c)⁻¹ * ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀)
        {ω | α ≤ |canonicalPartialSum (N + m) ω - canonicalPartialSum N ω|} := by
  have hshift_sub : ∀ (r : ℕ) (ω : CanonicalSpace),
      canonicalPartialSum (N + r) ω - canonicalPartialSum N ω =
        canonicalPartialSum r (shiftTail N ω) := fun r ω ↦ by
    rw [canonicalPartialSum_sub_eq_sum_range_add (Nat.le_add_right N r) ω,
      Nat.add_sub_cancel_left, canonicalPartialSum_def]
    rfl
  have htail₀ : ∀ j ∈ Finset.Icc 1 m,
      ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀)
        {ω | α ≤ |canonicalPartialSum m ω - canonicalPartialSum j ω|} ≤ c := by
    intro j hj
    let B₀ : Set CanonicalSpace := {ω | α ≤ |canonicalPartialSum m ω - canonicalPartialSum j ω|}
    have hB₀ : MeasurableSet B₀ :=
      measurableSet_le measurable_const
        ((measurable_canonicalPartialSum m).sub (measurable_canonicalPartialSum j)).norm
    have hpre : shiftTail N ⁻¹' B₀ =
        {ω | α ≤ |canonicalPartialSum (N + m) ω - canonicalPartialSum (N + j) ω|} := by
      ext ω
      simp only [B₀, Set.mem_preimage, Set.mem_ofPred_eq, ← hshift_sub m ω, ← hshift_sub j ω]
      have hdiff : canonicalPartialSum (N + m) ω - canonicalPartialSum (N + j) ω =
          (canonicalPartialSum (N + m) ω - canonicalPartialSum N ω) -
            (canonicalPartialSum (N + j) ω - canonicalPartialSum N ω) := by ring
      rw [hdiff]
    rw [← upperProb_canonicalIIDLawSet_shiftTail_preimage hne hprob N hB₀, hpre]
    exact htail j hj
  let E_max₀ : Set CanonicalSpace :=
    {ω | ∃ j ∈ Finset.Icc 1 m, 2 * α ≤ |canonicalPartialSum j ω|}
  have hE_max₀ : MeasurableSet E_max₀ := by
    convert Finset.measurableSet_biUnion (Finset.Icc 1 m) fun j _ ↦
      measurableSet_le (measurable_const : Measurable (fun _ : CanonicalSpace ↦ 2 * α))
        (measurable_canonicalPartialSum j).norm using 1
    ext ω; simp [E_max₀]
  have hpre_max : shiftTail N ⁻¹' E_max₀ =
      {ω | ∃ j ∈ Finset.Icc 1 m,
        2 * α ≤ |canonicalPartialSum (N + j) ω - canonicalPartialSum N ω|} := by
    ext ω
    simp only [E_max₀, Set.mem_preimage, Set.mem_ofPred_eq, ← hshift_sub _ ω]
  let E_end₀ : Set CanonicalSpace := {ω | α ≤ |canonicalPartialSum m ω|}
  have hE_end₀ : MeasurableSet E_end₀ :=
    measurableSet_le measurable_const (measurable_canonicalPartialSum m).norm
  have hpre_end : shiftTail N ⁻¹' E_end₀ =
      {ω | α ≤ |canonicalPartialSum (N + m) ω - canonicalPartialSum N ω|} := by
    ext ω
    simp only [E_end₀, Set.mem_preimage, Set.mem_ofPred_eq, ← hshift_sub m ω]
  rw [← hpre_max, ← hpre_end,
    upperProb_canonicalIIDLawSet_shiftTail_preimage hne hprob N hE_max₀,
    upperProb_canonicalIIDLawSet_shiftTail_preimage hne hprob N hE_end₀,
    canonicalIIDLawSet_def] at *
  exact ottaviani_inequality (fun _ ↦ hne) (fun _ ↦ hprob) hc0 hc1 m α htail₀

end OttavianiInequality

end Papers.arxiv_2106_00902

end
