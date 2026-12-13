import YangMillsUniqueness.Analysis.ConstructedGaugeChart
import YangMillsUniqueness.Analysis.WeakBundleTransition

/-!
# Actual weak overlap evolution between different nonlinear charts

Two chart windows are restricted to one common open patch. Each image
lies in its own source ball; the balls, charts and source data may differ.
The two solution indices share the initial gauge in each local chart.
Composition of the four actual constructed outputs supplies all raw
paths, weak velocities and generator equations on this patch.
-/

namespace YangMillsUniqueness.ConstructedChartOverlap
noncomputable section
open MeasureTheory Geometry Spatial Set Filter Metric
open WeakCoulombAlignment HilbertCurvature NonlinearChartMeasure
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

structure Region where
  windows : Fin 2 → Window
  U : Set Domain
  open_patch : IsOpen U
  patch_subset : ∀ i, U ⊆ (windows i).U

namespace Region
def localWindow (R : Region) (i : Fin 2) : Window :=
  { (R.windows i) with
    U := R.U
    open_patch := R.open_patch
    patch_compact := (R.patch_subset i).trans (R.windows i).patch_compact }

instance finite_measure (R : Region) : IsFiniteMeasure (domainMeasure R.U) :=
  (R.localWindow 0).source_finite
end Region

variable (R : Region) {rank : ℕ} {c : Fin 2 → Domain} {r : Fin 2 → ℝ}
  {T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0 < T}
  (hw : ∀ i, (R.localWindow i).image ⊆ ball (c i) (r i))
  {A : ∀ _ i : Fin 2, C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 (domainMeasure (ball (c i) (r i))))}
  {F : ∀ _ i : Fin 2, C(Icc (0 : ℝ) T, Lp (TensorFiber rank) 2 (domainMeasure (ball (c i) (r i))))}
  {S₀ : ∀ i : Fin 2, Lp (MatrixFiber rank) 2 (domainMeasure (ball (c i) (r i)))}
  {W : ∀ _ i : Fin 2, Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball (c i) (r i)))) 2 (volume : Measure ℝ)}
  (O : ∀ k i, ConstructedCoulombTemporal.Output G (c i) (r i) T ρ hT (A k i) (F k i) (S₀ i) (W k i))
  (K : Domain → MatrixFiber rank)

def gauge (k i : Fin 2) := ConstructedGaugeChart.gauge (R.localWindow i) (O k i)
def velocity (k i : Fin 2) := ConstructedGaugeChart.velocity (R.localWindow i) (O k i)
def generator (k i : Fin 2) := ConstructedGaugeChart.generator (R.localWindow i) (O k i)

def overlap (k : Fin 2) (t : ℝ) (x : Domain) : MatrixFiber rank :=
  WeakBundleTransition.path (K x) (fun u => gauge R O k 0 u x) (fun u => gauge R O k 1 u x) t

def overlapVelocity (k : Fin 2) (t : ℝ) (x : Domain) : MatrixFiber rank :=
  WeakBundleTransition.velocity (K x) (fun u => gauge R O k 0 u x) (fun u => gauge R O k 1 u x)
    (fun u => velocity R O k 0 u x) (fun u => velocity R O k 1 u x) t

def discrepancy (t : ℝ) (x : Domain) : MatrixFiber rank := overlap R O K 0 t x - overlap R O K 1 t x
def discrepancyVelocity (t : ℝ) (x : Domain) : MatrixFiber rank :=
  overlapVelocity R O K 0 t x - overlapVelocity R O K 1 t x
def generatorDifference (i : Fin 2) (t : ℝ) (x : Domain) : MatrixFiber rank :=
  generator R O 0 i t x - generator R O 1 i t x

theorem overlap_joint (hK : StronglyMeasurable K) (k : Fin 2) :
    StronglyMeasurable (Function.uncurry (overlap R O K k)) :=
  (((MatrixFiber.transposeL.continuous.comp_stronglyMeasurable
    (ConstructedGaugeChart.gauge_joint (R.localWindow 0) (O k 0))).mul
      (hK.comp_measurable measurable_snd)).mul
    (ConstructedGaugeChart.gauge_joint (R.localWindow 1) (O k 1)))

theorem discrepancy_joint (hK : StronglyMeasurable K) :
    StronglyMeasurable (Function.uncurry (discrepancy R O K)) :=
  (overlap_joint R O K hK 0).sub (overlap_joint R O K hK 1)

theorem generatorDifference_joint (i : Fin 2) :
    StronglyMeasurable (Function.uncurry (generatorDifference R O i)) :=
  (ConstructedGaugeChart.generator_joint (R.localWindow i) (O 0 i)).sub
    (ConstructedGaugeChart.generator_joint (R.localWindow i) (O 1 i))

theorem discrepancy_initial (x : Domain) : discrepancy R O K 0 x = 0 := by
  simp only [discrepancy, overlap, WeakBundleTransition.path, gauge,
    ConstructedGaugeChart.gauge_initial, sub_self]

include hw in
theorem ae_overlap_regular (k : Fin 2) : ∀ᵐ x ∂domainMeasure R.U,
    ContinuousOn (fun t => overlap R O K k t x) (Icc 0 T) ∧
    MemLp (fun t => overlapVelocity R O K k t x) 2 (volume.restrict (Icc 0 T)) ∧
    Model.HasWeakTimeDerivative (fun t => overlap R O K k t x)
      (fun t => overlapVelocity R O K k t x) T := by
  filter_upwards [ConstructedGaugeChart.ae_time_regular (R.localWindow 0) (hw 0) (O k 0),
    ConstructedGaugeChart.ae_time_regular (R.localWindow 1) (hw 1) (O k 1),
    ConstructedGaugeChart.ae_weak_time_derivative (R.localWindow 0) (hw 0) (O k 0),
    ConstructedGaugeChart.ae_weak_time_derivative (R.localWindow 1) (hw 1) (O k 1)] with x hi hj hwi hwj
  exact ⟨WeakBundleTransition.continuous (K x) hi.2.1 hj.2.1,
    WeakBundleTransition.memLp_velocity (K x) hi.2.1 hj.2.1 hi.1 hj.1,
    WeakBundleTransition.weak_derivative hT (K x) hi.2.1 hj.2.1 hi.1 hj.1 hwi hwj⟩

include hw in
theorem ae_discrepancy_regular : ∀ᵐ x ∂domainMeasure R.U,
    ContinuousOn (fun t => discrepancy R O K t x) (Icc 0 T) ∧
    MemLp (fun t => discrepancyVelocity R O K t x) 2 (volume.restrict (Icc 0 T)) ∧
    Model.HasWeakTimeDerivative (fun t => discrepancy R O K t x)
      (fun t => discrepancyVelocity R O K t x) T := by
  filter_upwards [ae_overlap_regular R hw O K 0, ae_overlap_regular R hw O K 1] with x h1 h2
  exact ⟨h1.1.sub h2.1, h1.2.1.sub h2.2.1,
    WeakTimeMatrixProducts.sub_weak_derivative hT h1.1 h2.1 h1.2.1 h2.2.1 h1.2.2 h2.2.2⟩

include hw in
theorem ae_overlap_orthogonal (hK : ∀ᵐ x ∂domainMeasure R.U, K x ∈ G.carrier) (k : Fin 2) :
    ∀ᵐ x ∂domainMeasure R.U, ∀ t : Icc (0 : ℝ) T,
      overlap R O K k t x * MatrixFiber.transpose (overlap R O K k t x) = 1 ∧
        MatrixFiber.transpose (overlap R O K k t x) * overlap R O K k t x = 1 := by
  filter_upwards [hK, ConstructedGaugeChart.ae_all_group_constraints (R.localWindow 0) (hw 0) (O k 0),
    ConstructedGaugeChart.ae_all_group_constraints (R.localWindow 1) (hw 1) (O k 1)] with x hk hi hj
  intro t
  exact WeakBundleTransition.orthogonal G hk (hi t).1 (hj t).1

include hw in
theorem ae_overlap_equation (k : Fin 2) : ∀ᵐ x ∂domainMeasure R.U,
    ∀ᵐ t ∂volume.restrict (Icc 0 T), overlapVelocity R O K k t x =
      overlap R O K k t x * generator R O k 1 t x - generator R O k 0 t x * overlap R O K k t x := by
  filter_upwards [ConstructedGaugeChart.ae_generator_equation (R.localWindow 0) (hw 0) (O k 0),
    ConstructedGaugeChart.ae_generator_equation (R.localWindow 1) (hw 1) (O k 1),
    ConstructedGaugeChart.ae_generator_skew (R.localWindow 0) (hw 0) (O k 0)] with x hi hj hsk
  filter_upwards [hi, hj, hsk] with t hit hjt hskt
  exact WeakBundleTransition.generator_equation _ _ _ _ _ _ _ hit hjt hskt

include hw in
theorem ae_discrepancy_equation : ∀ᵐ x ∂domainMeasure R.U,
    ∀ᵐ t ∂volume.restrict (Icc 0 T), discrepancyVelocity R O K t x =
      discrepancy R O K t x * generator R O 0 1 t x - generator R O 0 0 t x * discrepancy R O K t x +
        (overlap R O K 1 t x * generatorDifference R O 1 t x -
          generatorDifference R O 0 t x * overlap R O K 1 t x) := by
  filter_upwards [ae_overlap_equation R hw O K 0, ae_overlap_equation R hw O K 1] with x h1 h2
  filter_upwards [h1, h2] with t h1t h2t
  exact WeakBundleTransition.discrepancy_equation _ _ _ _ _ _ _ _ h1t h2t

end
end YangMillsUniqueness.ConstructedChartOverlap
