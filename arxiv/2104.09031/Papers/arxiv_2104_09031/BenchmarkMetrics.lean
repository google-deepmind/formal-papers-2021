module

/- Source paper attribution (adapted work):
   Adapted from: Meysam Mahjoob, Seyed Sajjad Fazeli, Soodabeh Milanlouei, and Leyla Sadat
   Tavassoli, "A Modified Adaptive Genetic Algorithm for Multi-product Multi-period Inventory
   Routing Problem", arXiv:2104.09031 (v2), https://arxiv.org/abs/2104.09031.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2104_09031.Defs

/-!
# Benchmark Grid, Parameter Suite, and Performance Metrics (`arXiv:2104.09031v2`)

Geometry of the $[0, 20]^2$ benchmark distribution grid, minimax optimality of the central supplier
location $(10, 10)$, the 32-configuration Table 1 benchmark suite (yielding 96 generated instances
with 3 replications per cell) and well-posed `MMIRPInstance` builders, together with algebraic,
dominance, and MILP/LP suboptimality-gap theorems for the `Difficulty`, `Closeness`, and `Saving`
metrics of Mahjoob, Fazeli, Milanlouei, and Tavassoli (`arXiv:2104.09031v2`).

## Main declarations (`namespace Papers.arxiv_2104_09031`)

- **Benchmark square grid and unique minimax center**:
  `benchmarkGrid`, `benchmarkGrid_def`, `mem_benchmarkGrid_iff`, `benchmarkSupplierPoint`,
  `benchmarkSupplierPoint_def`, `benchmarkSupplierPoint_apply`,
  `benchmarkSupplierPoint_mem_benchmarkGrid`, `origin_mem_benchmarkGrid`,
  `topRight_mem_benchmarkGrid`, `explanatoryExampleCoords_mem_benchmarkGrid`,
  `explanatoryExampleCoords_none_eq_benchmarkSupplierPoint`,
  `dist_le_ten_mul_sqrt_two_of_mem_benchmarkGrid`, `dist_origin_benchmarkSupplierPoint`,
  `benchmarkGrid_diameter_le`, `dist_origin_topRight_benchmarkGrid`,
  `exists_mem_benchmarkGrid_ten_mul_sqrt_two_lt_dist_of_ne`, `minimax_center_benchmarkGrid_iff`.
- **Table 1 benchmark suite and MMIRP instance builders**:
  `twoProductWeights`, `fiveProductWeights`, `twoProductWeights_pos`, `twoProductWeights_sum`,
  `fiveProductWeights_pos`, `fiveProductWeights_sum`, `table1CustomerCounts`,
  `table1PeriodCounts`, `table1VehicleCounts`, `table1Configs`, `table1Configs_length`,
  `twoProductMinBenchmarkConfig_mem_table1Configs`, `mem_table1Configs_iff`,
  `table1Config_pos_params`, `table1_replication_count`, `table1SampleCoords`,
  `table1SampleCoords_mem_benchmarkGrid`, `injective_table1SampleCoords`, `table1Instance`,
  `isWellPosed_table1Instance`, `table1TwoProductInstance`,
  `isWellPosed_table1TwoProductInstance`, `table1FiveProductInstance`,
  `isWellPosed_table1FiveProductInstance`, `table1TwoProductSample_wellPosed`,
  `table1FiveProductSample_wellPosed`, `table1Configs_exists_wellPosed_sample`.
- **Performance metrics and MILP/LP gap bridge**:
  `difficultyMetric`, `closenessMetric`, `savingMetric`, `one_sub_difficultyMetric`,
  `one_sub_closenessMetric`, `one_sub_savingMetric`, `one_sub_closeness_mul_one_sub_saving`,
  `difficultyMetric_eq_closeness_add_saving_sub_mul`,
  `savingMetric_eq_of_difficulty_closeness`, `difficultyMetric_nonneg`,
  `difficultyMetric_lt_one`, `closenessMetric_nonneg`, `closenessMetric_le_difficultyMetric`,
  `savingMetric_nonneg`, `savingMetric_le_difficultyMetric`, `metrics_bounds_of_le`,
  `savingMetric_pos_iff`, `closenessMetric_lt_difficultyMetric_iff`,
  `strict_improvement_metrics_of_lt`, `closenessMetric_lt_closenessMetric_iff`,
  `savingMetric_lt_savingMetric_iff`, `heuristic_dominance_iff`,
  `closenessMetric_nonneg_of_isFeasibleMILP`, `trueRelativeGap_le_closenessMetric`,
  `trueRelativeGap_mem_Icc_of_optimal`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2104.09031v2`):

- Section 4 (``): `difficultyMetric`, `closenessMetric`, `savingMetric`, their
  algebraic coupling identities, sign and range bounds, heuristic dominance equivalences, MILP/LP
  relative gap bridge, `benchmarkGrid`, `benchmarkSupplierPoint`, and `table1_replication_count`.
- Section 4, Table 1 (``): `twoProductWeights`, `fiveProductWeights`,
  `table1CustomerCounts`, `table1PeriodCounts`, `table1VehicleCounts`, `table1Configs`,
  `table1Instance`, `table1TwoProductInstance`, and `table1FiveProductInstance`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_09031

/-! ### Benchmark `[0, 20]^2` grid and minimax optimality of supplier `(10, 10)` -/

section BenchmarkGrid

/-- The planar $[0, 20] \times [0, 20]$ square benchmark region in $\mathbb{R}^2$. -/
def benchmarkGrid : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 20 ∧ x 1 ∈ Set.Icc 0 20}

lemma benchmarkGrid_def :
    benchmarkGrid =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 20 ∧ x 1 ∈ Set.Icc 0 20} := rfl

@[simp, grind =]
lemma mem_benchmarkGrid_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ benchmarkGrid ↔ x 0 ∈ Set.Icc 0 20 ∧ x 1 ∈ Set.Icc 0 20 := Iff.rfl

/-- The central supplier coordinate $(10, 10)$ in the $[0, 20]^2$ benchmark grid. -/
noncomputable def benchmarkSupplierPoint : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![10, 10]

lemma benchmarkSupplierPoint_def :
    benchmarkSupplierPoint = WithLp.toLp 2 ![10, 10] := rfl

@[simp, grind =]
lemma benchmarkSupplierPoint_apply (k : Fin 2) : benchmarkSupplierPoint k = 10 := by
  fin_cases k <;> rfl

/-- The supplier point `(10, 10)` belongs to `benchmarkGrid`. -/
theorem benchmarkSupplierPoint_mem_benchmarkGrid : benchmarkSupplierPoint ∈ benchmarkGrid := by
  rw [mem_benchmarkGrid_iff]
  constructor <;> simp <;> norm_num

/-- The lower-left corner `(0, 0)` belongs to `benchmarkGrid`. -/
theorem origin_mem_benchmarkGrid :
    (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) ∈ benchmarkGrid := by
  rw [mem_benchmarkGrid_iff]
  constructor <;> norm_num

/-- The upper-right corner `(20, 20)` belongs to `benchmarkGrid`. -/
theorem topRight_mem_benchmarkGrid :
    (WithLp.toLp 2 ![20, 20] : EuclideanSpace ℝ (Fin 2)) ∈ benchmarkGrid := by
  rw [mem_benchmarkGrid_iff]
  constructor <;> norm_num

/-- Every node of the four-customer explanatory example network lies in `benchmarkGrid`. -/
theorem explanatoryExampleCoords_mem_benchmarkGrid (u : Option (Fin 4)) :
    explanatoryExampleCoords u ∈ benchmarkGrid := by
  rw [mem_benchmarkGrid_iff]
  exact ⟨⟨(explanatoryExampleCoords_mem_grid u 0).1, (explanatoryExampleCoords_mem_grid u 0).2⟩,
    ⟨(explanatoryExampleCoords_mem_grid u 1).1, (explanatoryExampleCoords_mem_grid u 1).2⟩⟩

/-- The explanatory example places its supplier `none` at `benchmarkSupplierPoint`. -/
theorem explanatoryExampleCoords_none_eq_benchmarkSupplierPoint :
    explanatoryExampleCoords none = benchmarkSupplierPoint := by
  rw [explanatoryExampleCoords_none, benchmarkSupplierPoint_def]

private lemma dist_fin2_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y = Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma ten_mul_sqrt_two_eq_sqrt_two_hundred :
    10 * Real.sqrt 2 = Real.sqrt 200 := by
  have h10 : (0 : ℝ) ≤ 10 := by norm_num
  rw [← Real.sqrt_sq h10, ← Real.sqrt_mul (sq_nonneg 10)]
  norm_num

/-- Every point of `benchmarkGrid` lies within Euclidean distance `10 * Real.sqrt 2` of the
central supplier point `(10, 10)`. -/
theorem dist_le_ten_mul_sqrt_two_of_mem_benchmarkGrid {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ benchmarkGrid) :
    dist x benchmarkSupplierPoint ≤ 10 * Real.sqrt 2 := by
  rw [mem_benchmarkGrid_iff] at hx
  rcases hx with ⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩
  rw [dist_fin2_eq, benchmarkSupplierPoint_apply, benchmarkSupplierPoint_apply,
    ten_mul_sqrt_two_eq_sqrt_two_hundred]
  apply Real.sqrt_le_sqrt
  have h0 : (x 0 - 10) ^ 2 ≤ 100 := by nlinarith
  have h1 : (x 1 - 10) ^ 2 ≤ 100 := by nlinarith
  linarith

/-- The distance from the corner `(0, 0)` to `benchmarkSupplierPoint` attains `10 * Real.sqrt 2`. -/
theorem dist_origin_benchmarkSupplierPoint :
    dist (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2)) benchmarkSupplierPoint =
      10 * Real.sqrt 2 := by
  rw [dist_fin2_eq, benchmarkSupplierPoint_apply, benchmarkSupplierPoint_apply,
    ten_mul_sqrt_two_eq_sqrt_two_hundred]
  norm_num

/-- Any two points in `benchmarkGrid` are at Euclidean distance at most `20 * Real.sqrt 2`. -/
theorem benchmarkGrid_diameter_le :
    ∀ x ∈ benchmarkGrid, ∀ y ∈ benchmarkGrid, dist x y ≤ 20 * Real.sqrt 2 := by
  intro x hx y hy
  rw [mem_benchmarkGrid_iff] at hx hy
  rcases hx with ⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩
  rcases hy with ⟨⟨hy0_lo, hy0_hi⟩, ⟨hy1_lo, hy1_hi⟩⟩
  have h20 : (0 : ℝ) ≤ 20 := by norm_num
  have h800 : 20 * Real.sqrt 2 = Real.sqrt 800 := by
    rw [← Real.sqrt_sq h20, ← Real.sqrt_mul (sq_nonneg 20)]
    norm_num
  rw [dist_fin2_eq, h800]
  apply Real.sqrt_le_sqrt
  have h0 : (x 0 - y 0) ^ 2 ≤ 400 := by nlinarith
  have h1 : (x 1 - y 1) ^ 2 ≤ 400 := by nlinarith
  linarith

/-- The opposite corners `(0, 0)` and `(20, 20)` attain the diameter `20 * Real.sqrt 2` of
`benchmarkGrid`. -/
theorem dist_origin_topRight_benchmarkGrid :
    dist (WithLp.toLp 2 ![0, 0] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![20, 20] : EuclideanSpace ℝ (Fin 2)) = 20 * Real.sqrt 2 := by
  have h20 : (0 : ℝ) ≤ 20 := by norm_num
  have h800 : 20 * Real.sqrt 2 = Real.sqrt 800 := by
    rw [← Real.sqrt_sq h20, ← Real.sqrt_mul (sq_nonneg 20)]
    norm_num
  rw [dist_fin2_eq, h800]
  norm_num

/-- For every center `c` distinct from `benchmarkSupplierPoint`, there exists a corner of
`benchmarkGrid` at Euclidean distance strictly greater than `10 * Real.sqrt 2` from `c`. -/
theorem exists_mem_benchmarkGrid_ten_mul_sqrt_two_lt_dist_of_ne
    {c : EuclideanSpace ℝ (Fin 2)} (hc : c ≠ benchmarkSupplierPoint) :
    ∃ x ∈ benchmarkGrid, 10 * Real.sqrt 2 < dist x c := by
  let x : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![if c 0 ≤ 10 then 20 else 0, if c 1 ≤ 10 then 20 else 0]
  have hx_mem : x ∈ benchmarkGrid := by
    rw [mem_benchmarkGrid_iff]
    constructor
    · change (if c 0 ≤ 10 then (20 : ℝ) else 0) ∈ Set.Icc 0 20
      split_ifs <;> norm_num
    · change (if c 1 ≤ 10 then (20 : ℝ) else 0) ∈ Set.Icc 0 20
      split_ifs <;> norm_num
  refine ⟨x, hx_mem, ?_⟩
  have hne_coord : c 0 ≠ 10 ∨ c 1 ≠ 10 := by
    by_contra h
    push Not at h
    apply hc
    ext k
    fin_cases k
    · simpa [benchmarkSupplierPoint_apply] using h.1
    · simpa [benchmarkSupplierPoint_apply] using h.2
  have h0_ge : 100 ≤ (x 0 - c 0) ^ 2 := by
    change 100 ≤ ((if c 0 ≤ 10 then (20 : ℝ) else 0) - c 0) ^ 2
    split_ifs with h <;> nlinarith
  have h1_ge : 100 ≤ (x 1 - c 1) ^ 2 := by
    change 100 ≤ ((if c 1 ≤ 10 then (20 : ℝ) else 0) - c 1) ^ 2
    split_ifs with h <;> nlinarith
  have hsum_gt : 200 < (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 := by
    rcases hne_coord with h0 | h1
    · have h0_gt : 100 < (x 0 - c 0) ^ 2 := by
        change 100 < ((if c 0 ≤ 10 then (20 : ℝ) else 0) - c 0) ^ 2
        split_ifs with h
        · have hlt : c 0 < 10 := lt_of_le_of_ne h h0
          nlinarith
        · nlinarith
      linarith
    · have h1_gt : 100 < (x 1 - c 1) ^ 2 := by
        change 100 < ((if c 1 ≤ 10 then (20 : ℝ) else 0) - c 1) ^ 2
        split_ifs with h
        · have hlt : c 1 < 10 := lt_of_le_of_ne h h1
          nlinarith
        · nlinarith
      linarith
  rw [dist_fin2_eq, ten_mul_sqrt_two_eq_sqrt_two_hundred]
  exact Real.sqrt_lt_sqrt (by norm_num) hsum_gt

/-- `benchmarkSupplierPoint` is the unique minimax center of `benchmarkGrid` achieving worst-case
Euclidean radius `10 * Real.sqrt 2`. -/
theorem minimax_center_benchmarkGrid_iff (c : EuclideanSpace ℝ (Fin 2)) :
    (∀ x ∈ benchmarkGrid, dist x c ≤ 10 * Real.sqrt 2) ↔ c = benchmarkSupplierPoint := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨x, hx, hlt⟩ := exists_mem_benchmarkGrid_ten_mul_sqrt_two_lt_dist_of_ne hne
    exact absurd (h x hx) (not_le_of_gt hlt)
  · rintro rfl x hx
    exact dist_le_ten_mul_sqrt_two_of_mem_benchmarkGrid hx

end BenchmarkGrid

/-! ### Table 1 benchmark parameter suite and MMIRP instance builders -/

section Table1BenchmarkSuite

/-- Product unit weights $\alpha^p = (1, 2)$ for two-product benchmark instances. -/
noncomputable def twoProductWeights : Fin 2 → ℝ := ![1, 2]

lemma twoProductWeights_def : twoProductWeights = ![1, 2] := rfl

@[simp, grind =] lemma twoProductWeights_zero : twoProductWeights 0 = 1 := rfl
@[simp, grind =] lemma twoProductWeights_one : twoProductWeights 1 = 2 := rfl

/-- Every weight in `twoProductWeights` is strictly positive. -/
theorem twoProductWeights_pos (p : Fin 2) : 0 < twoProductWeights p := by
  fin_cases p <;> norm_num

/-- The weights in `twoProductWeights` sum to `3`. -/
theorem twoProductWeights_sum : ∑ p : Fin 2, twoProductWeights p = 3 := by
  rw [Fin.sum_univ_two]
  norm_num

/-- Product unit weights $\alpha^p = (0.25, 0.75, 1, 1.5, 2.5)$ for five-product benchmark
instances. -/
noncomputable def fiveProductWeights : Fin 5 → ℝ := ![0.25, 0.75, 1, 1.5, 2.5]

lemma fiveProductWeights_def : fiveProductWeights = ![0.25, 0.75, 1, 1.5, 2.5] := rfl

@[simp, grind =] lemma fiveProductWeights_zero : fiveProductWeights 0 = 0.25 := rfl
@[simp, grind =] lemma fiveProductWeights_one : fiveProductWeights 1 = 0.75 := rfl
@[simp, grind =] lemma fiveProductWeights_two : fiveProductWeights 2 = 1 := rfl
@[simp, grind =] lemma fiveProductWeights_three : fiveProductWeights 3 = 1.5 := rfl
@[simp, grind =] lemma fiveProductWeights_four : fiveProductWeights 4 = 2.5 := rfl

/-- Every weight in `fiveProductWeights` is strictly positive. -/
theorem fiveProductWeights_pos (p : Fin 5) : 0 < fiveProductWeights p := by
  fin_cases p <;> norm_num

/-- The weights in `fiveProductWeights` sum to `6`. -/
theorem fiveProductWeights_sum : ∑ p : Fin 5, fiveProductWeights p = 6 := by
  rw [Fin.sum_univ_five]
  norm_num

/-- Benchmark customer counts $|I| \in \{5, 10, 20, 30\}$. -/
def table1CustomerCounts : List ℕ := [5, 10, 20, 30]

lemma table1CustomerCounts_def : table1CustomerCounts = [5, 10, 20, 30] := rfl

/-- Benchmark period horizon lengths $|T| \in \{5, 7\}$. -/
def table1PeriodCounts : List ℕ := [5, 7]

lemma table1PeriodCounts_def : table1PeriodCounts = [5, 7] := rfl

/-- Benchmark vehicle fleet sizes $|V| \in \{3, 5\}$. -/
def table1VehicleCounts : List ℕ := [3, 5]

lemma table1VehicleCounts_def : table1VehicleCounts = [3, 5] := rfl

/-- Enumeration of all 32 benchmark parameter configurations across
$|P| \in \{2, 5\}$, $|I| \in \{5, 10, 20, 30\}$, $|T| \in \{5, 7\}$, and $|V| \in \{3, 5\}$. -/
noncomputable def table1Configs : List BenchmarkConfig :=
  ([(2, (50 : ℝ), (300 : ℝ)), (5, (100 : ℝ), (500 : ℝ))]).flatMap fun p ↦
    table1CustomerCounts.flatMap fun nCust ↦
      table1PeriodCounts.flatMap fun nPer ↦
        table1VehicleCounts.map fun nVeh ↦
          ⟨p.1, nCust, nPer, nVeh, p.2.1, p.2.2⟩

lemma table1Configs_def :
    table1Configs =
      ([(2, (50 : ℝ), (300 : ℝ)), (5, (100 : ℝ), (500 : ℝ))]).flatMap fun p ↦
        table1CustomerCounts.flatMap fun nCust ↦
          table1PeriodCounts.flatMap fun nPer ↦
            table1VehicleCounts.map fun nVeh ↦
              ⟨p.1, nCust, nPer, nVeh, p.2.1, p.2.2⟩ := rfl

/-- `table1Configs` contains exactly 32 `(numProducts, numCustomers, numPeriods, numVehicles)`
parameter configurations. -/
theorem table1Configs_length : table1Configs.length = 32 := by
  rw [table1Configs_def, table1CustomerCounts_def, table1PeriodCounts_def,
    table1VehicleCounts_def]
  simp

/-- The minimum-scale two-product configuration `twoProductMinBenchmarkConfig` is an element of
`table1Configs`. -/
theorem twoProductMinBenchmarkConfig_mem_table1Configs :
    twoProductMinBenchmarkConfig ∈ table1Configs := by
  rw [twoProductMinBenchmarkConfig_def, table1Configs_def, table1CustomerCounts_def,
    table1PeriodCounts_def, table1VehicleCounts_def]
  simp

/-- Membership characterization for `table1Configs`. -/
theorem mem_table1Configs_iff (cfg : BenchmarkConfig) :
    cfg ∈ table1Configs ↔
      ((cfg.numProducts = 2 ∧ cfg.vehicleCapPerNode = 50 ∧ cfg.storageCap = 300) ∨
        (cfg.numProducts = 5 ∧ cfg.vehicleCapPerNode = 100 ∧ cfg.storageCap = 500)) ∧
      cfg.numCustomers ∈ table1CustomerCounts ∧
      cfg.numPeriods ∈ table1PeriodCounts ∧
      cfg.numVehicles ∈ table1VehicleCounts := by
  rw [table1Configs_def]
  simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨p, hp, nCust, hnCust, nPer, hnPer, nVeh, hnVeh, hcfg⟩
    subst hcfg
    refine ⟨?_, hnCust, hnPer, hnVeh⟩
    rcases hp with rfl | rfl
    · left; exact ⟨rfl, rfl, rfl⟩
    · right; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨hp, hnCust, hnVeh_per⟩
    rcases hp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine ⟨(2, 50, 300), Or.inl rfl, cfg.numCustomers, hnCust, cfg.numPeriods, hnVeh_per.1,
        cfg.numVehicles, hnVeh_per.2, ?_⟩
      ext <;> simp [h1, h2, h3]
    · refine ⟨(5, 100, 500), Or.inr rfl, cfg.numCustomers, hnCust, cfg.numPeriods, hnVeh_per.1,
        cfg.numVehicles, hnVeh_per.2, ?_⟩
      ext <;> simp [h1, h2, h3]

/-- Every configuration in `table1Configs` has strictly positive product, customer, period, and
vehicle counts as well as strictly positive capacity parameters. -/
theorem table1Config_pos_params {cfg : BenchmarkConfig} (h : cfg ∈ table1Configs) :
    0 < cfg.numProducts ∧ 0 < cfg.numCustomers ∧ 0 < cfg.numPeriods ∧
      0 < cfg.numVehicles ∧ 0 < cfg.vehicleCapPerNode ∧ 0 < cfg.storageCap := by
  rw [mem_table1Configs_iff] at h
  rcases h with ⟨hp, hc, ht, hv⟩
  rw [table1CustomerCounts_def] at hc
  rw [table1PeriodCounts_def] at ht
  rw [table1VehicleCounts_def] at hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hp with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with h | h <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | h <;> omega
  · rcases hp with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> norm_num [h2]
  · rcases hp with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> norm_num [h3]

/-- Three random replications per configuration cell yield `96` benchmark instances in total. -/
theorem table1_replication_count : 3 * table1Configs.length = 96 := by
  rw [table1Configs_length]

/-- Canonical injective node placement inside `benchmarkGrid` for `nCust` customers and supplier
`none` at `benchmarkSupplierPoint`. -/
noncomputable def table1SampleCoords (nCust : ℕ) :
    Option (Fin nCust) → EuclideanSpace ℝ (Fin 2)
  | none => benchmarkSupplierPoint
  | some i => WithLp.toLp 2 ![20 * ((i : ℝ) + 1) / (nCust + 1), 5]

lemma table1SampleCoords_def (nCust : ℕ) :
    table1SampleCoords nCust = fun u ↦ match u with
      | none => benchmarkSupplierPoint
      | some i => WithLp.toLp 2 ![20 * ((i : ℝ) + 1) / (nCust + 1), 5] := rfl

@[simp, grind =]
lemma table1SampleCoords_none (nCust : ℕ) :
    table1SampleCoords nCust none = benchmarkSupplierPoint := rfl

@[simp, grind =]
lemma table1SampleCoords_some (nCust : ℕ) (i : Fin nCust) :
    table1SampleCoords nCust (some i) =
      WithLp.toLp 2 ![20 * ((i : ℝ) + 1) / (nCust + 1), 5] := rfl

/-- Every node of `table1SampleCoords nCust` lies inside `benchmarkGrid`. -/
theorem table1SampleCoords_mem_benchmarkGrid (nCust : ℕ) (u : Option (Fin nCust)) :
    table1SampleCoords nCust u ∈ benchmarkGrid := by
  rcases u with _ | i
  · rw [table1SampleCoords_none]
    exact benchmarkSupplierPoint_mem_benchmarkGrid
  · rw [table1SampleCoords_some, mem_benchmarkGrid_iff]
    have hden : (0 : ℝ) < nCust + 1 := by positivity
    have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
    have hi_le : (i : ℝ) + 1 ≤ nCust := by
      have : (i : ℕ) + 1 ≤ nCust := i.isLt
      exact_mod_cast this
    have hnum_le : 20 * ((i : ℝ) + 1) ≤ 20 * (nCust + 1) := by linarith
    constructor
    · change 20 * ((i : ℝ) + 1) / (nCust + 1) ∈ Set.Icc 0 20
      refine ⟨div_nonneg (by positivity) hden.le, (div_le_iff₀ hden).mpr ?_⟩
      linarith
    · change (5 : ℝ) ∈ Set.Icc 0 20
      norm_num

/-- `table1SampleCoords nCust` is injective on the extended node set `Option (Fin nCust)`. -/
theorem injective_table1SampleCoords (nCust : ℕ) :
    Function.Injective (table1SampleCoords nCust) := by
  intro u w h
  rcases u with _ | i <;> rcases w with _ | j
  · rfl
  · exfalso
    have hy := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
    rw [table1SampleCoords_none, table1SampleCoords_some, benchmarkSupplierPoint_apply] at hy
    change (10 : ℝ) = 5 at hy
    norm_num at hy
  · exfalso
    have hy := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
    rw [table1SampleCoords_some, table1SampleCoords_none, benchmarkSupplierPoint_apply] at hy
    change (5 : ℝ) = 10 at hy
    norm_num at hy
  · have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    rw [table1SampleCoords_some, table1SampleCoords_some] at hx
    change 20 * ((i : ℝ) + 1) / (nCust + 1) = 20 * ((j : ℝ) + 1) / (nCust + 1) at hx
    have hden : ((nCust : ℝ) + 1) ≠ 0 := by positivity
    have hij_real : (i : ℝ) = (j : ℝ) := by
      have hmul := congrArg (fun t : ℝ ↦ t * (nCust + 1)) hx
      field_simp at hmul
      linarith
    have hij_nat : (i : ℕ) = (j : ℕ) := by exact_mod_cast hij_real
    exact congrArg some (Fin.ext hij_nat)

/-- Parametric benchmark `MMIRPInstance` builder with `nCust` customers, `nPer` periods, `nVeh`
vehicles, `nProd` products, Euclidean distances induced by `coord`, homogeneous vehicle capacity
`(nCust + 1) * capPerNode`, uniform customer storage capacity `storCap`, and product weights
`weights`. -/
noncomputable def table1Instance {nProd : ℕ} (nCust nPer nVeh : ℕ)
    (coord : Option (Fin nCust) → EuclideanSpace ℝ (Fin 2))
    (capPerNode storCap : ℝ) (weights : Fin nProd → ℝ)
    (fixedCost : Fin nPer → Fin nVeh → ℝ)
    (demand : Fin nCust → Fin nPer → Fin nProd → ℝ)
    (holdingCost initInventory : Fin nCust → Fin nProd → ℝ) :
    MMIRPInstance (Fin nCust) (Fin nProd) (Fin nVeh) nPer where
  travelCost := euclideanTravelCost coord
  vehicleCap := fun _ ↦ (nCust + 1 : ℝ) * capPerNode
  fixedCost := fixedCost
  storageCap := fun _ ↦ storCap
  prodWeight := weights
  demand := demand
  holdingCost := holdingCost
  initInventory := initInventory

@[simp, grind =] lemma table1Instance_travelCost {nProd : ℕ} (nCust nPer nVeh : ℕ)
    (coord : Option (Fin nCust) → EuclideanSpace ℝ (Fin 2))
    (capPerNode storCap : ℝ) (weights : Fin nProd → ℝ)
    (fixedCost : Fin nPer → Fin nVeh → ℝ)
    (demand : Fin nCust → Fin nPer → Fin nProd → ℝ)
    (holdingCost initInventory : Fin nCust → Fin nProd → ℝ) :
    (table1Instance nCust nPer nVeh coord capPerNode storCap weights fixedCost demand holdingCost
      initInventory).travelCost = euclideanTravelCost coord := rfl

@[simp, grind =] lemma table1Instance_vehicleCap {nProd : ℕ} (nCust nPer nVeh : ℕ)
    (coord : Option (Fin nCust) → EuclideanSpace ℝ (Fin 2))
    (capPerNode storCap : ℝ) (weights : Fin nProd → ℝ)
    (fixedCost : Fin nPer → Fin nVeh → ℝ)
    (demand : Fin nCust → Fin nPer → Fin nProd → ℝ)
    (holdingCost initInventory : Fin nCust → Fin nProd → ℝ) (v : Fin nVeh) :
    (table1Instance nCust nPer nVeh coord capPerNode storCap weights fixedCost demand holdingCost
      initInventory).vehicleCap v = (nCust + 1 : ℝ) * capPerNode := rfl

@[simp, grind =] lemma table1Instance_fixedCost {nProd : ℕ} (nCust nPer nVeh : ℕ)
    (coord : Option (Fin nCust) → EuclideanSpace ℝ (Fin 2))
    (capPerNode storCap : ℝ) (weights : Fin nProd → ℝ)
    (fixedCost : Fin nPer → Fin nVeh → ℝ)
    (demand : Fin nCust → Fin nPer → Fin nProd → ℝ)
    (holdingCost initInventory : Fin nCust → Fin nProd → ℝ) :
    (table1Instance nCust nPer nVeh coord capPerNode storCap weights fixedCost demand holdingCost
      initInventory).fixedCost = fixedCost := rfl

@[simp, grind =] lemma table1Instance_storageCap {nProd : ℕ} (nCust nPer nVeh : ℕ)
    (coord : Option (Fin nCust) → EuclideanSpace ℝ (Fin 2))
    (capPerNode storCap : ℝ) (weights : Fin nProd → ℝ)
    (fixedCost : Fin nPer → Fin nVeh → ℝ)
    (demand : Fin nCust → Fin nPer → Fin nProd → ℝ)
    (holdingCost initInventory : Fin nCust → Fin nProd → ℝ) (i : Fin nCust) :
    (table1Instance nCust nPer nVeh coord capPerNode storCap weights fixedCost demand holdingCost
      initInventory).storageCap i = storCap := rfl

@[simp, grind =] lemma table1Instance_prodWeight {nProd : ℕ} (nCust nPer nVeh : ℕ)
    (coord : Option (Fin nCust) → EuclideanSpace ℝ (Fin 2))
    (capPerNode storCap : ℝ) (weights : Fin nProd → ℝ)
    (fixedCost : Fin nPer → Fin nVeh → ℝ)
    (demand : Fin nCust → Fin nPer → Fin nProd → ℝ)
    (holdingCost initInventory : Fin nCust → Fin nProd → ℝ) :
    (table1Instance nCust nPer nVeh coord capPerNode storCap weights fixedCost demand holdingCost
      initInventory).prodWeight = weights := rfl

@[simp, grind =] lemma table1Instance_demand {nProd : ℕ} (nCust nPer nVeh : ℕ)
    (coord : Option (Fin nCust) → EuclideanSpace ℝ (Fin 2))
    (capPerNode storCap : ℝ) (weights : Fin nProd → ℝ)
    (fixedCost : Fin nPer → Fin nVeh → ℝ)
    (demand : Fin nCust → Fin nPer → Fin nProd → ℝ)
    (holdingCost initInventory : Fin nCust → Fin nProd → ℝ) :
    (table1Instance nCust nPer nVeh coord capPerNode storCap weights fixedCost demand holdingCost
      initInventory).demand = demand := rfl

@[simp, grind =] lemma table1Instance_holdingCost {nProd : ℕ} (nCust nPer nVeh : ℕ)
    (coord : Option (Fin nCust) → EuclideanSpace ℝ (Fin 2))
    (capPerNode storCap : ℝ) (weights : Fin nProd → ℝ)
    (fixedCost : Fin nPer → Fin nVeh → ℝ)
    (demand : Fin nCust → Fin nPer → Fin nProd → ℝ)
    (holdingCost initInventory : Fin nCust → Fin nProd → ℝ) :
    (table1Instance nCust nPer nVeh coord capPerNode storCap weights fixedCost demand holdingCost
      initInventory).holdingCost = holdingCost := rfl

@[simp, grind =] lemma table1Instance_initInventory {nProd : ℕ} (nCust nPer nVeh : ℕ)
    (coord : Option (Fin nCust) → EuclideanSpace ℝ (Fin 2))
    (capPerNode storCap : ℝ) (weights : Fin nProd → ℝ)
    (fixedCost : Fin nPer → Fin nVeh → ℝ)
    (demand : Fin nCust → Fin nPer → Fin nProd → ℝ)
    (holdingCost initInventory : Fin nCust → Fin nProd → ℝ) :
    (table1Instance nCust nPer nVeh coord capPerNode storCap weights fixedCost demand holdingCost
      initInventory).initInventory = initInventory := rfl

/-- Any `table1Instance` with strictly positive product weights and nonnegative capacities,
demands, and cost parameters is well-posed (`IsWellPosed`). -/
theorem isWellPosed_table1Instance {nProd : ℕ} (nCust nPer nVeh : ℕ)
    (coord : Option (Fin nCust) → EuclideanSpace ℝ (Fin 2))
    (capPerNode storCap : ℝ) (weights : Fin nProd → ℝ)
    (fixedCost : Fin nPer → Fin nVeh → ℝ)
    (demand : Fin nCust → Fin nPer → Fin nProd → ℝ)
    (holdingCost initInventory : Fin nCust → Fin nProd → ℝ)
    (hweights : ∀ p, 0 < weights p) (hcap : 0 ≤ capPerNode) (hstor : 0 ≤ storCap)
    (hfixed : ∀ t v, 0 ≤ fixedCost t v) (hdem : ∀ i t p, 0 ≤ demand i t p)
    (hhold : ∀ i p, 0 ≤ holdingCost i p) (hinit : ∀ i p, 0 ≤ initInventory i p) :
    (table1Instance nCust nPer nVeh coord capPerNode storCap weights fixedCost demand
      holdingCost initInventory).IsWellPosed := by
  rw [MMIRPInstance.isWellPosed_iff]
  refine ⟨hweights, ?_, hfixed, ?_, ?_, hdem, hhold, hinit⟩
  · intro v
    rw [table1Instance_vehicleCap]
    positivity
  · intro u w
    rw [table1Instance_travelCost]
    exact euclideanTravelCost_nonneg coord u w
  · intro i
    rw [table1Instance_storageCap]
    exact hstor

/-- Specialization of `table1Instance` to the two-product benchmark parameters (`|P| = 2`,
`vehicleCapPerNode = 50`, `storageCap = 300`, `twoProductWeights`). -/
noncomputable def table1TwoProductInstance (nCust nPer nVeh : ℕ)
    (coord : Option (Fin nCust) → EuclideanSpace ℝ (Fin 2))
    (fixedCost : Fin nPer → Fin nVeh → ℝ)
    (demand : Fin nCust → Fin nPer → Fin 2 → ℝ)
    (holdingCost initInventory : Fin nCust → Fin 2 → ℝ) :
    MMIRPInstance (Fin nCust) (Fin 2) (Fin nVeh) nPer :=
  table1Instance nCust nPer nVeh coord 50 300 twoProductWeights fixedCost demand holdingCost
    initInventory

lemma table1TwoProductInstance_def (nCust nPer nVeh : ℕ)
    (coord : Option (Fin nCust) → EuclideanSpace ℝ (Fin 2))
    (fixedCost : Fin nPer → Fin nVeh → ℝ)
    (demand : Fin nCust → Fin nPer → Fin 2 → ℝ)
    (holdingCost initInventory : Fin nCust → Fin 2 → ℝ) :
    table1TwoProductInstance nCust nPer nVeh coord fixedCost demand holdingCost initInventory =
      table1Instance nCust nPer nVeh coord 50 300 twoProductWeights fixedCost demand holdingCost
        initInventory := rfl

/-- Any `table1TwoProductInstance` with nonnegative fixed costs, demands, holding costs, and
initial inventories is well-posed. -/
theorem isWellPosed_table1TwoProductInstance (nCust nPer nVeh : ℕ)
    (coord : Option (Fin nCust) → EuclideanSpace ℝ (Fin 2))
    (fixedCost : Fin nPer → Fin nVeh → ℝ)
    (demand : Fin nCust → Fin nPer → Fin 2 → ℝ)
    (holdingCost initInventory : Fin nCust → Fin 2 → ℝ)
    (hfixed : ∀ t v, 0 ≤ fixedCost t v) (hdem : ∀ i t p, 0 ≤ demand i t p)
    (hhold : ∀ i p, 0 ≤ holdingCost i p) (hinit : ∀ i p, 0 ≤ initInventory i p) :
    (table1TwoProductInstance nCust nPer nVeh coord fixedCost demand holdingCost
      initInventory).IsWellPosed := by
  rw [table1TwoProductInstance_def]
  exact isWellPosed_table1Instance nCust nPer nVeh coord 50 300 twoProductWeights fixedCost
    demand holdingCost initInventory twoProductWeights_pos (by norm_num) (by norm_num)
    hfixed hdem hhold hinit

/-- Specialization of `table1Instance` to the five-product benchmark parameters (`|P| = 5`,
`vehicleCapPerNode = 100`, `storageCap = 500`, `fiveProductWeights`). -/
noncomputable def table1FiveProductInstance (nCust nPer nVeh : ℕ)
    (coord : Option (Fin nCust) → EuclideanSpace ℝ (Fin 2))
    (fixedCost : Fin nPer → Fin nVeh → ℝ)
    (demand : Fin nCust → Fin nPer → Fin 5 → ℝ)
    (holdingCost initInventory : Fin nCust → Fin 5 → ℝ) :
    MMIRPInstance (Fin nCust) (Fin 5) (Fin nVeh) nPer :=
  table1Instance nCust nPer nVeh coord 100 500 fiveProductWeights fixedCost demand holdingCost
    initInventory

lemma table1FiveProductInstance_def (nCust nPer nVeh : ℕ)
    (coord : Option (Fin nCust) → EuclideanSpace ℝ (Fin 2))
    (fixedCost : Fin nPer → Fin nVeh → ℝ)
    (demand : Fin nCust → Fin nPer → Fin 5 → ℝ)
    (holdingCost initInventory : Fin nCust → Fin 5 → ℝ) :
    table1FiveProductInstance nCust nPer nVeh coord fixedCost demand holdingCost initInventory =
      table1Instance nCust nPer nVeh coord 100 500 fiveProductWeights fixedCost demand holdingCost
        initInventory := rfl

/-- Any `table1FiveProductInstance` with nonnegative fixed costs, demands, holding costs, and
initial inventories is well-posed. -/
theorem isWellPosed_table1FiveProductInstance (nCust nPer nVeh : ℕ)
    (coord : Option (Fin nCust) → EuclideanSpace ℝ (Fin 2))
    (fixedCost : Fin nPer → Fin nVeh → ℝ)
    (demand : Fin nCust → Fin nPer → Fin 5 → ℝ)
    (holdingCost initInventory : Fin nCust → Fin 5 → ℝ)
    (hfixed : ∀ t v, 0 ≤ fixedCost t v) (hdem : ∀ i t p, 0 ≤ demand i t p)
    (hhold : ∀ i p, 0 ≤ holdingCost i p) (hinit : ∀ i p, 0 ≤ initInventory i p) :
    (table1FiveProductInstance nCust nPer nVeh coord fixedCost demand holdingCost
      initInventory).IsWellPosed := by
  rw [table1FiveProductInstance_def]
  exact isWellPosed_table1Instance nCust nPer nVeh coord 100 500 fiveProductWeights fixedCost
    demand holdingCost initInventory fiveProductWeights_pos (by norm_num) (by norm_num)
    hfixed hdem hhold hinit

/-- Concrete well-posedness, coordinate grid containment, positive distinct-node travel costs, and
nonempty index carrier witness for two-product benchmark instances at any positive `(nCust, nPer,
nVeh)`. -/
theorem table1TwoProductSample_wellPosed {nCust nPer nVeh : ℕ}
    (hnCust : 0 < nCust) (hnPer : 0 < nPer) (hnVeh : 0 < nVeh) :
    let inst := table1TwoProductInstance nCust nPer nVeh (table1SampleCoords nCust)
      (fun _ _ ↦ 10) (fun _ _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0)
    inst.IsWellPosed ∧ Nonempty (Fin nCust) ∧ Nonempty (Fin nPer) ∧ Nonempty (Fin nVeh) ∧
      (∀ u, table1SampleCoords nCust u ∈ benchmarkGrid) ∧
      (∀ u w, u ≠ w → 0 < inst.travelCost u w) := by
  refine ⟨isWellPosed_table1TwoProductInstance nCust nPer nVeh (table1SampleCoords nCust)
      (fun _ _ ↦ 10) (fun _ _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0)
      (fun _ _ ↦ by norm_num) (fun _ _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num),
    ⟨⟨0, hnCust⟩⟩, ⟨⟨0, hnPer⟩⟩, ⟨⟨0, hnVeh⟩⟩, table1SampleCoords_mem_benchmarkGrid nCust, ?_⟩
  intro u w huw
  rw [table1TwoProductInstance_def, table1Instance_travelCost]
  exact euclideanTravelCost_pos_of_injective (injective_table1SampleCoords nCust) huw

/-- Concrete well-posedness, coordinate grid containment, positive distinct-node travel costs, and
nonempty index carrier witness for five-product benchmark instances at any positive `(nCust, nPer,
nVeh)`. -/
theorem table1FiveProductSample_wellPosed {nCust nPer nVeh : ℕ}
    (hnCust : 0 < nCust) (hnPer : 0 < nPer) (hnVeh : 0 < nVeh) :
    let inst := table1FiveProductInstance nCust nPer nVeh (table1SampleCoords nCust)
      (fun _ _ ↦ 10) (fun _ _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0)
    inst.IsWellPosed ∧ Nonempty (Fin nCust) ∧ Nonempty (Fin nPer) ∧ Nonempty (Fin nVeh) ∧
      (∀ u, table1SampleCoords nCust u ∈ benchmarkGrid) ∧
      (∀ u w, u ≠ w → 0 < inst.travelCost u w) := by
  refine ⟨isWellPosed_table1FiveProductInstance nCust nPer nVeh (table1SampleCoords nCust)
      (fun _ _ ↦ 10) (fun _ _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ 0)
      (fun _ _ ↦ by norm_num) (fun _ _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num),
    ⟨⟨0, hnCust⟩⟩, ⟨⟨0, hnPer⟩⟩, ⟨⟨0, hnVeh⟩⟩, table1SampleCoords_mem_benchmarkGrid nCust, ?_⟩
  intro u w huw
  rw [table1FiveProductInstance_def, table1Instance_travelCost]
  exact euclideanTravelCost_pos_of_injective (injective_table1SampleCoords nCust) huw

/-- Every configuration in `table1Configs` admits a well-posed sample `MMIRPInstance` on
`benchmarkGrid` with strictly positive product, customer, period, and vehicle counts. -/
theorem table1Configs_exists_wellPosed_sample {cfg : BenchmarkConfig}
    (h : cfg ∈ table1Configs) :
    (cfg.numProducts = 2 ∧
      (table1TwoProductInstance cfg.numCustomers cfg.numPeriods cfg.numVehicles
        (table1SampleCoords cfg.numCustomers) (fun _ _ ↦ 10) (fun _ _ _ ↦ 1)
        (fun _ _ ↦ 1) (fun _ _ ↦ 0)).IsWellPosed) ∨
    (cfg.numProducts = 5 ∧
      (table1FiveProductInstance cfg.numCustomers cfg.numPeriods cfg.numVehicles
        (table1SampleCoords cfg.numCustomers) (fun _ _ ↦ 10) (fun _ _ _ ↦ 1)
        (fun _ _ ↦ 1) (fun _ _ ↦ 0)).IsWellPosed) := by
  have hmem := h
  rw [mem_table1Configs_iff] at h
  rcases table1Config_pos_params hmem with ⟨_, hnCust, hnPer, hnVeh, _, _⟩
  rcases h.1 with ⟨hprod, _, _⟩ | ⟨hprod, _, _⟩
  · left
    exact ⟨hprod, (table1TwoProductSample_wellPosed hnCust hnPer hnVeh).1⟩
  · right
    exact ⟨hprod, (table1FiveProductSample_wellPosed hnCust hnPer hnVeh).1⟩

end Table1BenchmarkSuite

/-! ### Benchmark performance metrics (`Difficulty`, `Closeness`, `Saving`) and gap bridge -/

section PerformanceMetrics

/-- Solver difficulty ratio $(\mathrm{UB} - \mathrm{LB}) / \mathrm{UB}$ measuring tightness of
the exact solver's bounds. -/
noncomputable def difficultyMetric (lb ub : ℝ) : ℝ := (ub - lb) / ub

lemma difficultyMetric_def (lb ub : ℝ) : difficultyMetric lb ub = (ub - lb) / ub := rfl

@[simp, grind =]
lemma difficultyMetric_apply (lb ub : ℝ) : difficultyMetric lb ub = (ub - lb) / ub := rfl

/-- Heuristic closeness ratio $(\mathrm{HBV} - \mathrm{LB}) / \mathrm{HBV}$ measuring relative
gap between heuristic objective `hbv` and solver lower bound `lb`. -/
noncomputable def closenessMetric (lb hbv : ℝ) : ℝ := (hbv - lb) / hbv

lemma closenessMetric_def (lb hbv : ℝ) : closenessMetric lb hbv = (hbv - lb) / hbv := rfl

@[simp, grind =]
lemma closenessMetric_apply (lb hbv : ℝ) : closenessMetric lb hbv = (hbv - lb) / hbv := rfl

/-- Heuristic saving ratio $(\mathrm{UB} - \mathrm{HBV}) / \mathrm{UB}$ measuring relative
improvement of heuristic objective `hbv` over solver upper bound `ub`. -/
noncomputable def savingMetric (ub hbv : ℝ) : ℝ := (ub - hbv) / ub

lemma savingMetric_def (ub hbv : ℝ) : savingMetric ub hbv = (ub - hbv) / ub := rfl

@[simp, grind =]
lemma savingMetric_apply (ub hbv : ℝ) : savingMetric ub hbv = (ub - hbv) / ub := rfl

/-- Complement ratio `1 - difficultyMetric lb ub = lb / ub` when `ub ≠ 0`. -/
lemma one_sub_difficultyMetric {lb ub : ℝ} (hub : ub ≠ 0) :
    1 - difficultyMetric lb ub = lb / ub := by
  rw [difficultyMetric_apply]
  field_simp
  ring

/-- Complement ratio `1 - closenessMetric lb hbv = lb / hbv` when `hbv ≠ 0`. -/
lemma one_sub_closenessMetric {lb hbv : ℝ} (hhbv : hbv ≠ 0) :
    1 - closenessMetric lb hbv = lb / hbv := by
  rw [closenessMetric_apply]
  field_simp
  ring

/-- Complement ratio `1 - savingMetric ub hbv = hbv / ub` when `ub ≠ 0`. -/
lemma one_sub_savingMetric {ub hbv : ℝ} (hub : ub ≠ 0) :
    1 - savingMetric ub hbv = hbv / ub := by
  rw [savingMetric_apply]
  field_simp
  ring

/-- Exact multiplicative coupling `(1 - Closeness) * (1 - Saving) = 1 - Difficulty` for nonzero
`ub` and `hbv`. -/
theorem one_sub_closeness_mul_one_sub_saving {lb ub hbv : ℝ} (hub : ub ≠ 0) (hhbv : hbv ≠ 0) :
    (1 - closenessMetric lb hbv) * (1 - savingMetric ub hbv) = 1 - difficultyMetric lb ub := by
  rw [one_sub_closenessMetric hhbv, one_sub_savingMetric hub, one_sub_difficultyMetric hub]
  field_simp

/-- Algebraic identity expressing `difficultyMetric` via `closenessMetric` and `savingMetric`:
`Difficulty = Closeness + Saving - Closeness * Saving` whenever `ub ≠ 0` and `hbv ≠ 0`. -/
theorem difficultyMetric_eq_closeness_add_saving_sub_mul {lb ub hbv : ℝ}
    (hub : ub ≠ 0) (hhbv : hbv ≠ 0) :
    difficultyMetric lb ub =
      closenessMetric lb hbv + savingMetric ub hbv -
        closenessMetric lb hbv * savingMetric ub hbv := by
  have h := one_sub_closeness_mul_one_sub_saving (lb := lb) hub hhbv
  linarith

/-- Expressing `savingMetric` from `difficultyMetric` and `closenessMetric` when `lb ≠ 0`,
`ub ≠ 0`, and `hbv ≠ 0`. -/
theorem savingMetric_eq_of_difficulty_closeness {lb ub hbv : ℝ}
    (hlb : lb ≠ 0) (hub : ub ≠ 0) (hhbv : hbv ≠ 0) :
    savingMetric ub hbv =
      (difficultyMetric lb ub - closenessMetric lb hbv) / (1 - closenessMetric lb hbv) := by
  have hne : 1 - closenessMetric lb hbv ≠ 0 := by
    rw [one_sub_closenessMetric hhbv]
    exact div_ne_zero hlb hhbv
  have h := one_sub_closeness_mul_one_sub_saving (lb := lb) hub hhbv
  field_simp
  linarith

/-- Nonnegativity of `difficultyMetric lb ub` when `0 ≤ lb ≤ ub`. -/
theorem difficultyMetric_nonneg {lb ub : ℝ} (hlb : 0 ≤ lb) (hle : lb ≤ ub) :
    0 ≤ difficultyMetric lb ub := by
  rw [difficultyMetric_apply]
  exact div_nonneg (sub_nonneg.mpr hle) (hlb.trans hle)

/-- Strict upper bound `difficultyMetric lb ub < 1` when `0 < lb ≤ ub`. -/
theorem difficultyMetric_lt_one {lb ub : ℝ} (hlb : 0 < lb) (hle : lb ≤ ub) :
    difficultyMetric lb ub < 1 := by
  have hub : 0 < ub := hlb.trans_le hle
  rw [difficultyMetric_apply, div_lt_one hub]
  linarith

/-- Nonnegativity of `closenessMetric lb hbv` when `lb ≤ hbv` and `0 ≤ hbv`. -/
theorem closenessMetric_nonneg {lb hbv : ℝ} (hle : lb ≤ hbv) (hhbv : 0 ≤ hbv) :
    0 ≤ closenessMetric lb hbv := by
  rw [closenessMetric_apply]
  exact div_nonneg (sub_nonneg.mpr hle) hhbv

/-- Upper bound `closenessMetric lb hbv ≤ difficultyMetric lb ub` when `0 ≤ lb`, `0 < hbv`,
and `hbv ≤ ub`. -/
theorem closenessMetric_le_difficultyMetric {lb hbv ub : ℝ}
    (hlb : 0 ≤ lb) (hhbv : 0 < hbv) (hle : hbv ≤ ub) :
    closenessMetric lb hbv ≤ difficultyMetric lb ub := by
  have hub : 0 < ub := hhbv.trans_le hle
  have hc : 1 - difficultyMetric lb ub ≤ 1 - closenessMetric lb hbv := by
    rw [one_sub_difficultyMetric hub.ne', one_sub_closenessMetric hhbv.ne']
    exact div_le_div_of_nonneg_left hlb hhbv hle
  linarith

/-- Nonnegativity of `savingMetric ub hbv` when `hbv ≤ ub` and `0 ≤ ub`. -/
theorem savingMetric_nonneg {ub hbv : ℝ} (hle : hbv ≤ ub) (hub : 0 ≤ ub) :
    0 ≤ savingMetric ub hbv := by
  rw [savingMetric_apply]
  exact div_nonneg (sub_nonneg.mpr hle) hub

/-- Upper bound `savingMetric ub hbv ≤ difficultyMetric lb ub` when `lb ≤ hbv` and `0 < ub`. -/
theorem savingMetric_le_difficultyMetric {lb hbv ub : ℝ}
    (hle : lb ≤ hbv) (hub : 0 < ub) :
    savingMetric ub hbv ≤ difficultyMetric lb ub := by
  rw [savingMetric_apply, difficultyMetric_apply]
  exact div_le_div_of_nonneg_right (by linarith) hub.le

/-- Combined range bounds for `difficultyMetric`, `closenessMetric`, and `savingMetric` when
`0 < lb ≤ hbv ≤ ub`. -/
theorem metrics_bounds_of_le {lb hbv ub : ℝ} (hlb : 0 < lb) (hlh : lb ≤ hbv) (hhu : hbv ≤ ub) :
    (0 ≤ difficultyMetric lb ub ∧ difficultyMetric lb ub < 1) ∧
      (0 ≤ closenessMetric lb hbv ∧ closenessMetric lb hbv ≤ difficultyMetric lb ub) ∧
      (0 ≤ savingMetric ub hbv ∧ savingMetric ub hbv ≤ difficultyMetric lb ub) := by
  have hhbv : 0 < hbv := hlb.trans_le hlh
  have hub : 0 < ub := hhbv.trans_le hhu
  exact ⟨⟨difficultyMetric_nonneg hlb.le (hlh.trans hhu),
      difficultyMetric_lt_one hlb (hlh.trans hhu)⟩,
    ⟨closenessMetric_nonneg hlh hhbv.le, closenessMetric_le_difficultyMetric hlb.le hhbv hhu⟩,
    ⟨savingMetric_nonneg hhu hub.le, savingMetric_le_difficultyMetric hlh hub⟩⟩

/-- For `0 < ub`, `savingMetric ub hbv > 0` holds if and only if `hbv < ub`. -/
theorem savingMetric_pos_iff {ub hbv : ℝ} (hub : 0 < ub) :
    0 < savingMetric ub hbv ↔ hbv < ub := by
  rw [savingMetric_apply, div_pos_iff_of_pos_right hub, sub_pos]

/-- For `0 < lb`, `0 < hbv`, and `0 < ub`, `closenessMetric lb hbv < difficultyMetric lb ub` holds
if and only if `hbv < ub`. -/
theorem closenessMetric_lt_difficultyMetric_iff {lb hbv ub : ℝ}
    (hlb : 0 < lb) (hhbv : 0 < hbv) (hub : 0 < ub) :
    closenessMetric lb hbv < difficultyMetric lb ub ↔ hbv < ub := by
  have h1 : closenessMetric lb hbv < difficultyMetric lb ub ↔
      1 - difficultyMetric lb ub < 1 - closenessMetric lb hbv := by
    constructor <;> intro h <;> linarith
  rw [h1, one_sub_difficultyMetric hub.ne', one_sub_closenessMetric hhbv.ne',
    div_lt_div_iff₀ hub hhbv, mul_lt_mul_iff_right₀ hlb]

/-- In the strict-improvement regime `0 < lb ≤ hbv < ub`, `savingMetric` is strictly positive and
`closenessMetric` is strictly smaller than `difficultyMetric`. -/
theorem strict_improvement_metrics_of_lt {lb hbv ub : ℝ}
    (hlb : 0 < lb) (hlh : lb ≤ hbv) (hhu : hbv < ub) :
    0 < savingMetric ub hbv ∧ closenessMetric lb hbv < difficultyMetric lb ub := by
  have hhbv : 0 < hbv := hlb.trans_le hlh
  have hub : 0 < ub := hhbv.trans hhu
  exact ⟨(savingMetric_pos_iff hub).mpr hhu,
    (closenessMetric_lt_difficultyMetric_iff hlb hhbv hub).mpr hhu⟩

/-- Lower objective `hbv₁ < hbv₂` is equivalent to smaller `closenessMetric` whenever
`0 < lb`, `0 < hbv₁`, and `0 < hbv₂`. -/
theorem closenessMetric_lt_closenessMetric_iff {lb hbv₁ hbv₂ : ℝ}
    (hlb : 0 < lb) (hhbv₁ : 0 < hbv₁) (hhbv₂ : 0 < hbv₂) :
    closenessMetric lb hbv₁ < closenessMetric lb hbv₂ ↔ hbv₁ < hbv₂ := by
  have h1 : closenessMetric lb hbv₁ < closenessMetric lb hbv₂ ↔
      1 - closenessMetric lb hbv₂ < 1 - closenessMetric lb hbv₁ := by
    constructor <;> intro h <;> linarith
  rw [h1, one_sub_closenessMetric hhbv₂.ne', one_sub_closenessMetric hhbv₁.ne',
    div_lt_div_iff₀ hhbv₂ hhbv₁, mul_lt_mul_iff_right₀ hlb]

/-- Lower objective `hbv₁ < hbv₂` is equivalent to larger `savingMetric` whenever `0 < ub`. -/
theorem savingMetric_lt_savingMetric_iff {ub hbv₁ hbv₂ : ℝ} (hub : 0 < ub) :
    savingMetric ub hbv₂ < savingMetric ub hbv₁ ↔ hbv₁ < hbv₂ := by
  rw [savingMetric_apply, savingMetric_apply, div_lt_div_iff_of_pos_right hub]
  constructor <;> intro h <;> linarith

/-- Three-way equivalence characterizing heuristic dominance `hbv₁ < hbv₂` simultaneously by
strictly smaller `closenessMetric` and strictly larger `savingMetric` when `0 < lb`, `0 < ub`,
`0 < hbv₁`, and `0 < hbv₂`. -/
theorem heuristic_dominance_iff {lb ub hbv₁ hbv₂ : ℝ}
    (hlb : 0 < lb) (hub : 0 < ub) (hhbv₁ : 0 < hbv₁) (hhbv₂ : 0 < hbv₂) :
    hbv₁ < hbv₂ ↔
      closenessMetric lb hbv₁ < closenessMetric lb hbv₂ ∧
        savingMetric ub hbv₂ < savingMetric ub hbv₁ := by
  rw [closenessMetric_lt_closenessMetric_iff hlb hhbv₁ hhbv₂,
    savingMetric_lt_savingMetric_iff hub]
  exact ⟨fun h ↦ ⟨h, h⟩, fun h ↦ h.1⟩

/-- For any MILP-feasible heuristic solution `solH` with positive objective and any valid
LP-relaxation lower bound `lb`, `closenessMetric lb (mmirpObjective inst solH)` is nonnegative. -/
theorem closenessMetric_nonneg_of_isFeasibleMILP {I P V : Type*} {H : ℕ}
    [Fintype I] [Fintype P] [Fintype V] (inst : MMIRPInstance I P V H) {lb : ℝ}
    (hlb : ∀ lpSol : MMIRPSolution I P V H,
      IsLPFeasible inst lpSol → lb ≤ mmirpObjective inst lpSol)
    {solH : MMIRPSolution I P V H} (hH : IsFeasibleMILP inst solH)
    (hhpos : 0 < mmirpObjective inst solH) :
    0 ≤ closenessMetric lb (mmirpObjective inst solH) :=
  closenessMetric_nonneg (hlb solH hH.isLPFeasible) hhpos.le

/-- Bridge from LP-relaxation lower bounds to true MILP suboptimality: for any valid LP lower
bound `lb`, any `solH` with `0 < mmirpObjective inst solH`, and any MILP-feasible `solOpt`, the
true relative gap `(mmirpObjective inst solH - mmirpObjective inst solOpt) / mmirpObjective inst
solH` is bounded above by `closenessMetric lb (mmirpObjective inst solH)`. -/
theorem trueRelativeGap_le_closenessMetric {I P V : Type*} {H : ℕ}
    [Fintype I] [Fintype P] [Fintype V] (inst : MMIRPInstance I P V H) {lb : ℝ}
    (hlb : ∀ lpSol : MMIRPSolution I P V H,
      IsLPFeasible inst lpSol → lb ≤ mmirpObjective inst lpSol)
    {solH solOpt : MMIRPSolution I P V H} (hOpt : IsFeasibleMILP inst solOpt)
    (hhpos : 0 < mmirpObjective inst solH) :
    (mmirpObjective inst solH - mmirpObjective inst solOpt) / mmirpObjective inst solH ≤
      closenessMetric lb (mmirpObjective inst solH) := by
  have hopt_lb : lb ≤ mmirpObjective inst solOpt := hlb solOpt hOpt.isLPFeasible
  rw [closenessMetric_apply]
  exact div_le_div_of_nonneg_right (by linarith) hhpos.le

/-- For an MILP-feasible heuristic `solH` with positive objective and an optimal MILP-feasible
`solOpt`, the true relative suboptimality lies in `[0, closenessMetric lb (mmirpObjective inst
solH)]`. -/
theorem trueRelativeGap_mem_Icc_of_optimal {I P V : Type*} {H : ℕ}
    [Fintype I] [Fintype P] [Fintype V] (inst : MMIRPInstance I P V H) {lb : ℝ}
    (hlb : ∀ lpSol : MMIRPSolution I P V H,
      IsLPFeasible inst lpSol → lb ≤ mmirpObjective inst lpSol)
    {solH solOpt : MMIRPSolution I P V H} (hH : IsFeasibleMILP inst solH)
    (hOpt : IsFeasibleMILP inst solOpt)
    (hmin : ∀ s : MMIRPSolution I P V H, IsFeasibleMILP inst s →
      mmirpObjective inst solOpt ≤ mmirpObjective inst s)
    (hhpos : 0 < mmirpObjective inst solH) :
    (mmirpObjective inst solH - mmirpObjective inst solOpt) / mmirpObjective inst solH ∈
      Set.Icc 0 (closenessMetric lb (mmirpObjective inst solH)) :=
  ⟨div_nonneg (sub_nonneg.mpr (hmin solH hH)) hhpos.le,
    trueRelativeGap_le_closenessMetric inst hlb hOpt hhpos⟩

end PerformanceMetrics

end Papers.arxiv_2104_09031
