import YangMillsUniqueness.Geometry.ConstructedNormalizedCovariantFlux
import YangMillsUniqueness.Geometry.GeometricTemporalCurvatureContinuity

/-! The SAME normalized curvature values and metric flux values have
actual L2 time classes. They are obtained from the existing continuous
native curvature path and actual bounded linear chart maps. Auxiliary
positive-time spatial regularity fields give no H1 initial trace. -/

namespace YangMillsUniqueness.Geometry.GeometricNormalizedCurvatureTime
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
section Static
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {p q : M} {b : Domain} {r : ℝ} (d : NormalizedChartTransitionWindow.Data p q b r)
local notation "w" => NormalizedChartTransitionWindow.window d

def componentL (i k : Fin 4) : Lp (TensorFiber rank) 2 (domainMeasure (ball b r)) →L[ℝ]
    Lp (MatrixFiber rank) 2 (w).sourceMeasure :=
  (((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) k).comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i)).compLpL 2 (w).sourceMeasure).comp
      (C2ChartOneForm.principalPull w (NormalizedChartTransitionWindow.window_image d))

theorem componentL_ae (i k : Fin 4) (Q : Lp (TensorFiber rank) 2 (domainMeasure (ball b r))) :
    componentL d i k Q =ᵐ[(w).sourceMeasure] fun y =>
      C2ChartOneForm.principalPull w (NormalizedChartTransitionWindow.window_image d) Q y i k := by
  exact ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) k).comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i)).coeFn_compLpL _
end Static

section Flow
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (O : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
  {q : M} (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r)
local notation "w" => NormalizedChartTransitionWindow.window d
local notation "ν" => volume.restrict (Ioo (0 : ℝ) T)

theorem value_eq_at {t : ℝ} (ht : t∈Ioc 0 T) (a k : Fin 4) :
    ConstructedNormalizedCurvatureFlux.curvature O d t a k=
      componentL d a k (GeometricTemporalCurvatureContinuity.curvature G c i hBU u O t) := by
  apply Lp.ext
  filter_upwards [ConstructedNormalizedCovariantFlux.curvature_tensor_at O d ht,
    componentL_ae d a k (GeometricTemporalCurvatureContinuity.curvature G c i hBU u O t)] with y hF hc
  rw [hc]
  exact (hF a k).symm

theorem value_memLp (a k : Fin 4) : MemLp (fun t => ConstructedNormalizedCurvatureFlux.curvature O d t a k) 2 ν := by
  have hm := ((GeometricTemporalCurvatureContinuity.curvature_memLp G c i hBU u O).mono_measure
    (Measure.restrict_mono_set volume Ioo_subset_Icc_self)).continuousLinearMap_comp (componentL d a k)
  apply MemLp.ae_eq _ hm
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (value_eq_at G c i hBU u O d ⟨ht.1,ht.2.le⟩ a k).symm

def sourceClass : Lp (Lp (TensorFiber rank) 2 (domainMeasure (ball b r))) 2 ν :=
  ((GeometricTemporalCurvatureContinuity.curvature_memLp G c i hBU u O).mono_measure
    (Measure.restrict_mono_set volume Ioo_subset_Icc_self)).toLp (GeometricTemporalCurvatureContinuity.curvature G c i hBU u O)

theorem sourceClass_ae : sourceClass G c i hBU u O =ᵐ[ν] GeometricTemporalCurvatureContinuity.curvature G c i hBU u O :=
  MemLp.coeFn_toLp _

def valueClass (a k : Fin 4) : Lp (Lp (MatrixFiber rank) 2 (w).sourceMeasure) 2 ν :=
  (componentL d a k).compLpL 2 ν (sourceClass G c i hBU u O)

theorem valueClass_ae (a k : Fin 4) : valueClass G c i hBU u O d a k =ᵐ[ν]
    fun t => ConstructedNormalizedCurvatureFlux.curvature O d t a k := by
  filter_upwards [(componentL d a k).coeFn_compLpL (sourceClass G c i hBU u O),sourceClass_ae G c i hBU u O,
    ae_restrict_mem measurableSet_Ioo] with t he hs ht
  change valueClass G c i hBU u O d a k t=_ at he
  rw [he,hs]
  exact (value_eq_at G c i hBU u O d ⟨ht.1,ht.2.le⟩ a k).symm

theorem norm_valueClass_le (a k : Fin 4) : ‖valueClass G c i hBU u O d a k‖≤
    ‖componentL (rank := rank) d a k‖*‖sourceClass G c i hBU u O‖ :=
  (componentL d a k).norm_compLp_le _

def fluxClass (j l : Fin 4) : Lp (Lp (MatrixFiber rank) 2 (w).sourceMeasure) 2 ν :=
  ∑ z : SmoothChartTwoFormH1.Pair,(NormalizedWindowTwoFormFlux.multiply d z.1 z.2 j l).compLpL 2 ν
    (valueClass G c i hBU u O d z.1 z.2)

theorem fluxClass_ae (j l : Fin 4) : fluxClass G c i hBU u O d j l =ᵐ[ν]
    fun t => ConstructedNormalizedCurvatureFlux.flux O d t j l := by
  filter_upwards [HilbertArrayLp.lp_sum_ae ν 2 Finset.univ (fun z : SmoothChartTwoFormH1.Pair =>
      (NormalizedWindowTwoFormFlux.multiply d z.1 z.2 j l).compLpL 2 ν (valueClass G c i hBU u O d z.1 z.2)),
    ae_all_iff.mpr (fun z : SmoothChartTwoFormH1.Pair =>
      (NormalizedWindowTwoFormFlux.multiply d z.1 z.2 j l).coeFn_compLpL (valueClass G c i hBU u O d z.1 z.2)),
    ae_all_iff.mpr (fun a => ae_all_iff.mpr (fun k => valueClass_ae G c i hBU u O d a k))] with t hs hm hv
  change fluxClass G c i hBU u O d j l t=_ at hs
  rw [hs]
  change (∑ z : SmoothChartTwoFormH1.Pair,
      (NormalizedWindowTwoFormFlux.multiply d z.1 z.2 j l).compLpL 2 ν (valueClass G c i hBU u O d z.1 z.2) t)=
    ∑ z : SmoothChartTwoFormH1.Pair,NormalizedWindowTwoFormFlux.multiply d z.1 z.2 j l
      (ConstructedNormalizedCurvatureFlux.curvature O d t z.1 z.2)
  exact Finset.sum_congr rfl (fun z _ => by rw [hm z,hv z.1 z.2])

theorem flux_memLp (j l : Fin 4) : MemLp (fun t => ConstructedNormalizedCurvatureFlux.flux O d t j l) 2 ν :=
  MemLp.ae_eq (fluxClass_ae G c i hBU u O d j l) (Lp.memLp (fluxClass G c i hBU u O d j l))

theorem norm_fluxClass_le (j l : Fin 4) : ‖fluxClass G c i hBU u O d j l‖≤
    ∑ z : SmoothChartTwoFormH1.Pair,‖NormalizedWindowTwoFormFlux.multiply (rank := rank) d z.1 z.2 j l‖*
      ‖valueClass G c i hBU u O d z.1 z.2‖ :=
  (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum (fun z _ => (NormalizedWindowTwoFormFlux.multiply d z.1 z.2 j l).norm_compLp_le _))
end Flow
end
end YangMillsUniqueness.Geometry.GeometricNormalizedCurvatureTime
