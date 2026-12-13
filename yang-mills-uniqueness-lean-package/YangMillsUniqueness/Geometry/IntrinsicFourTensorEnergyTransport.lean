import YangMillsUniqueness.Geometry.IntrinsicFourTensorEnergy
import YangMillsUniqueness.Geometry.IntrinsicFourTensorChartTransport

/-! Actual chart transport of four-covector scalar energies, with the
same tangent point and all four inverse metrics retained. -/
namespace YangMillsUniqueness.Geometry.IntrinsicFourTensorEnergyTransport
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric ManifoldSobolevChart
open IntrinsicThreeTensorChartTransport IntrinsicFourTensorEnergy
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def chartPull (J : C2ChartCoefficients.Jacobian)
    (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) (n k i j : Fin 4) : V :=
  ∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,∑ d : Fin 4,
    (J n a*J k b*J i c*J j d) • C a b c d

theorem sum_reverse_four {W : Type*} [AddCommMonoid W]
    (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → W) :
    (∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,∑ d : Fin 4,f a b c d)=
      ∑ d : Fin 4,∑ c : Fin 4,∑ b : Fin 4,∑ a : Fin 4,f a b c d := by
  rw [sum_last_first_four]
  exact Finset.sum_congr rfl (fun d _ => sum_reverse (fun a b c => f a b c d))

section Frame
variable {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [TopologicalSpace (TotalSpace Domain E)] [∀ b,NormedAddCommGroup (E b)]
  [∀ b,InnerProductSpace ℝ (E b)] [∀ b,CompleteSpace (E b)] [FiberBundle Domain E]
  (e : Trivialization Domain (π Domain E)) [e.IsLinear ℝ]


omit [∀ b,CompleteSpace (E b)] in
theorem four_ext_frame {b : B} (hb : b∈e.baseSet)
    (P Q : E b →L[ℝ] E b →L[ℝ] E b →L[ℝ] E b →L[ℝ] V)
    (h : ∀ n k i j : Fin 4,P (BundleCoordinateGram.frame e b n) (BundleCoordinateGram.frame e b k)
      (BundleCoordinateGram.frame e b i) (BundleCoordinateGram.frame e b j)=
      Q (BundleCoordinateGram.frame e b n) (BundleCoordinateGram.frame e b k)
        (BundleCoordinateGram.frame e b i) (BundleCoordinateGram.frame e b j)) : P=Q := by
  letI : NormedAddCommGroup (E b →L[ℝ] V) := inferInstance
  letI : NormedSpace ℝ (E b →L[ℝ] V) := inferInstance
  letI : NormedAddCommGroup (E b →L[ℝ] E b →L[ℝ] V) := inferInstance
  letI : NormedSpace ℝ (E b →L[ℝ] E b →L[ℝ] V) := inferInstance
  letI : NormedAddCommGroup (E b →L[ℝ] E b →L[ℝ] E b →L[ℝ] V) := inferInstance
  letI : NormedSpace ℝ (E b →L[ℝ] E b →L[ℝ] E b →L[ℝ] V) := inferInstance
  apply ContinuousLinearMap.ext
  intro v₁
  apply ContinuousLinearMap.ext
  intro v₂
  apply ContinuousLinearMap.ext
  intro v₃
  apply ContinuousLinearMap.ext
  intro v₄
  rw [BundleCotangentMetric.frame_expand e hb v₁,BundleCotangentMetric.frame_expand e hb v₂,
    BundleCotangentMetric.frame_expand e hb v₃,BundleCotangentMetric.frame_expand e hb v₄]
  simp only [map_sum,map_smul,sum_apply,smul_apply]
  simp_rw [h]

variable (f : Trivialization Domain (π Domain E)) [f.IsLinear ℝ]

omit [∀ b,CompleteSpace (E b)] in
theorem fourTensor_change {b : B} (he : b∈e.baseSet) (hf : b∈f.baseSet)
    (J : C2ChartCoefficients.Jacobian)
    (hframe : ∀ n : Fin 4,BundleCoordinateGram.frame e b n=
      ∑ a : Fin 4,J n a • BundleCoordinateGram.frame f b a)
    (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) :
    fourTensor e b (chartPull J C)=fourTensor f b C := by
  letI : NormedAddCommGroup (E b →L[ℝ] V) := inferInstance
  letI : NormedSpace ℝ (E b →L[ℝ] V) := inferInstance
  letI : NormedAddCommGroup (E b →L[ℝ] E b →L[ℝ] V) := inferInstance
  letI : NormedSpace ℝ (E b →L[ℝ] E b →L[ℝ] V) := inferInstance
  letI : NormedAddCommGroup (E b →L[ℝ] E b →L[ℝ] E b →L[ℝ] V) := inferInstance
  letI : NormedSpace ℝ (E b →L[ℝ] E b →L[ℝ] E b →L[ℝ] V) := inferInstance
  apply four_ext_frame e he
  intro n k i j
  rw [fourTensor_on_frame e he,hframe n,hframe k,hframe i,hframe j]
  simp only [chartPull,map_sum,map_smul,sum_apply,smul_apply,
    Finset.smul_sum,smul_smul,fourTensor_on_frame f hf,mul_assoc]
  rw [sum_reverse_four]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  ring

theorem fourContraction_change {b : B} (he : b∈e.baseSet) (hf : b∈f.baseSet)
    (u : OrthonormalBasis (Fin 4) ℝ (E b)) (J : C2ChartCoefficients.Jacobian)
    (hframe : ∀ n : Fin 4,BundleCoordinateGram.frame e b n=
      ∑ a : Fin 4,J n a • BundleCoordinateGram.frame f b a)
    (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) :
    fourContraction ((BundleCoordinateGram.gram e b)⁻¹) (chartPull J C) (chartPull J C)=
      fourContraction ((BundleCoordinateGram.gram f b)⁻¹) C C := by
  letI : NormedAddCommGroup (E b →L[ℝ] V) := inferInstance
  letI : NormedSpace ℝ (E b →L[ℝ] V) := inferInstance
  letI : NormedAddCommGroup (E b →L[ℝ] E b →L[ℝ] V) := inferInstance
  letI : NormedSpace ℝ (E b →L[ℝ] E b →L[ℝ] V) := inferInstance
  letI : NormedAddCommGroup (E b →L[ℝ] E b →L[ℝ] E b →L[ℝ] V) := inferInstance
  letI : NormedSpace ℝ (E b →L[ℝ] E b →L[ℝ] E b →L[ℝ] V) := inferInstance
  rw [←fourTensor_pairing e he u,←fourTensor_pairing f hf u,fourTensor_change e f he hf J hframe C]
end Frame

section Chart
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  (p q : M)
local instance tangentComplete (x : M) : CompleteSpace (TangentSpace I x) := tangent_completeSpace x
local notation "ep" => trivializationAt Domain (TangentSpace I) p
local notation "eq" => trivializationAt Domain (TangentSpace I) q

theorem actual_fourTensor_chart {x : M} (hp : x∈(chartAt Domain p).source) (hq : x∈(chartAt Domain q).source)
    (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) :
    fourTensor ep x (chartPull (fun n a => (fderiv ℝ (transition p q) (chartAt Domain p x)
      (EuclideanSpace.single n 1)) a) C)=fourTensor eq x C := by
  exact fourTensor_change ep (trivializationAt Domain (TangentSpace I) q) hp hq _
    (fun n => BundleOneFormTransition.tangent_frame_expansion p q hp hq n) C

theorem actual_contraction_chart {x : M} (hp : x∈(chartAt Domain p).source) (hq : x∈(chartAt Domain q).source)
    (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) :
    fourContraction ((metric p (chartAt Domain p x))⁻¹)
      (chartPull (fun n a => (fderiv ℝ (transition p q) (chartAt Domain p x) (EuclideanSpace.single n 1)) a) C)
      (chartPull (fun n a => (fderiv ℝ (transition p q) (chartAt Domain p x) (EuclideanSpace.single n 1)) a) C)=
      fourContraction ((metric q (chartAt Domain q x))⁻¹) C C := by
  have hgp : metric p (chartAt Domain p x)=BundleCoordinateGram.gram ep x :=
    congrArg (gram p) ((chartAt Domain p).left_inv hp)
  have hgq : metric q (chartAt Domain q x)=BundleCoordinateGram.gram (trivializationAt Domain (TangentSpace I) q) x :=
    congrArg (gram q) ((chartAt Domain q).left_inv hq)
  rw [hgp,hgq]
  exact fourContraction_change ep (trivializationAt Domain (TangentSpace I) q) hp hq (orthonormalFrame x) _
    (fun n => BundleOneFormTransition.tangent_frame_expansion p q hp hq n) C

variable (w : C2ChartCoefficients.Window2)
  (hS : w.chart.source⊆(transition p q).source) (hA : EqOn w.chart (transition p q) w.chart.source)

include hS hA in
theorem actual_window_contraction {y : Domain} (hy : y∈w.chart.source)
    (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) :
    fourContraction ((metric p y)⁻¹) (chartPull (C2ChartCoefficients.jacobian w y) C)
      (chartPull (C2ChartCoefficients.jacobian w y) C)=
      fourContraction ((metric q (w.chart y))⁻¹) C C := by
  have he : (w.chart : Domain → Domain) =ᶠ[𝓝 y] (transition p q) :=
    Filter.Eventually.mono (w.chart.open_source.mem_nhds hy) (fun _ hz => hA hz)
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have hc := actual_contraction_chart p q ((chartAt Domain p).map_target (hS hy).1) (hS hy).2 C
  rw [(chartAt Domain p).right_inv (hS hy).1] at hc
  have hv : chartAt Domain q ((chartAt Domain p).symm y)=w.chart y := (hA hy).symm
  rw [hv,←hd] at hc
  exact hc
end Chart

section ActualNode
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p q : M) (w : C2ChartCoefficients.Window2)
  (hS : w.chart.source⊆(transition p q).source) (hA : EqOn w.chart (transition p q) w.chart.source)
  (s : IntrinsicMetricPatch.Patch q) {b : Domain} {r : ℝ} (hBU : ball b r⊆s.U)
  {G : ClosedMatrixGroup rank} (P : DiscreteRelativeGenerator.Node G b r)
  (R : SobolevGroupGauge.Data G b r) (B : MatrixConnection rank)
  (hB : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
  (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source) (hW : w.toWindow.image⊆ball b r)
local notation "N" => NodeIntrinsicCurvatureDerivative.secondMetric s hBU P R B hB
local notation "μ" => domainMeasure (ball b r)
local notation "C" => IntrinsicFourTensorChartTransport.chartSecond p w s hBU P R B hB hSmooth hW

def nativeEnergy (x : Domain) : ℝ := fourContraction ((metric q x)⁻¹)
  (fun n k i j => N i j k x n) (fun n k i j => N i j k x n)
def chartEnergy (y : Domain) : ℝ := fourContraction ((metric p y)⁻¹) (C y) (C y)

include hS hA in
theorem actual_chart_energy_ae : chartEnergy p q w s hBU P R B hB hSmooth hW =ᵐ[w.sourceMeasure]
    fun y => nativeEnergy q s hBU P R B hB (NonlinearChartMeasure.point w.chart y) := by
  filter_upwards [ae_all_iff.mpr (fun n : Fin 4 => ae_all_iff.mpr (fun k : Fin 4 =>
      ae_all_iff.mpr (fun i : Fin 4 => ae_all_iff.mpr (fun j : Fin 4 =>
        IntrinsicFourTensorChartTransport.chartSecond_transport_ae p w hS hA s hBU P R B hB hSmooth hW n k i j)))),
    ae_restrict_mem w.open_patch.measurableSet] with y hc hy
  have he : C y=chartPull (C2ChartCoefficients.jacobian w y)
      (fun n k i j => N i j k (NonlinearChartMeasure.point w.chart y) n) :=
    funext (fun n => funext (fun k => funext (fun i => funext (fun j => hc n k i j))))
  change fourContraction ((metric p y)⁻¹) (C y) (C y)=_
  rw [he,NonlinearChartMeasure.point_eq w.chart (w.patch_source hy)]
  exact actual_window_contraction p q w hS hA (w.patch_source hy) _

theorem nativeEnergy_array_ae : nativeEnergy q s hBU P R B hB =ᵐ[μ]
    fun x => fourContraction ((metric q x)⁻¹)
      (coefficients (nodeArray s hBU P R B hB x)) (coefficients (nodeArray s hBU P R B hB x)) := by
  filter_upwards [nodeArray_ae s hBU P R B hB] with x hx
  have he : coefficients (nodeArray s hBU P R B hB x)=(fun n k i j => N i j k x n) :=
    funext (fun n => funext (fun k => funext (fun i => funext (fun j => hx n k i j))))
  rw [he]
  rfl

theorem actual_native_energy_integrable : Integrable (nativeEnergy q s hBU P R B hB)
    (RiemannianChartVolume.coordinateMeasure q (ball b r)) :=
  (coordinate_integrable s measurableSet_ball (hBU.trans s.patch_compact) (nodeArray s hBU P R B hB)).congr
    ((withDensity_absolutelyContinuous _ _).ae_eq (nativeEnergy_array_ae q s hBU P R B hB)).symm

include hS hA in
theorem actual_chart_energy_integral :
    Integrable (chartEnergy p q w s hBU P R B hB hSmooth hW) (RiemannianChartVolume.coordinateMeasure p w.U) ∧
    (∫ y,chartEnergy p q w s hBU P R B hB hSmooth hW y ∂RiemannianChartVolume.coordinateMeasure p w.U)=
      ∫ x,nativeEnergy q s hBU P R B hB x ∂RiemannianChartVolume.coordinateMeasure q w.toWindow.image := by
  let f := nativeEnergy q s hBU P R B hB
  have hi : Integrable f (RiemannianChartVolume.coordinateMeasure q w.toWindow.image) :=
    (actual_native_energy_integrable q s hBU P R B hB).mono_measure
      (IntrinsicThreeTensorEnergyTransport.coordinateMeasure_mono q hW)
  have hmap := IntrinsicThreeTensorEnergyTransport.actual_coordinate_change p q w hS hA
  have hm : AEStronglyMeasurable f (Measure.map (NonlinearChartMeasure.point w.chart)
      (RiemannianChartVolume.coordinateMeasure p w.U)) := by
    rw [hmap]
    exact hi.aestronglyMeasurable
  have hiMap : Integrable f (Measure.map (NonlinearChartMeasure.point w.chart)
      (RiemannianChartVolume.coordinateMeasure p w.U)) := by
    rw [hmap]
    exact hi
  have hpull := (integrable_map_measure hm (NonlinearChartMeasure.point_measurable w.chart).aemeasurable).mp hiMap
  have he : chartEnergy p q w s hBU P R B hB hSmooth hW =ᵐ[RiemannianChartVolume.coordinateMeasure p w.U]
      fun y => f (NonlinearChartMeasure.point w.chart y) :=
    (withDensity_absolutelyContinuous _ _).ae_eq (actual_chart_energy_ae p q w hS hA s hBU P R B hB hSmooth hW)
  refine ⟨hpull.congr he.symm,?_⟩
  calc
    _ = ∫ y,f (NonlinearChartMeasure.point w.chart y) ∂RiemannianChartVolume.coordinateMeasure p w.U :=
      integral_congr_ae he
    _ = _ := by
      have h := integral_map (NonlinearChartMeasure.point_measurable w.chart).aemeasurable hm
      rw [hmap] at h
      exact h.symm

variable (hSource : R.gauged P.physical=SmoothConnectionGauge.valueLp b r B hB)
include hSource in
theorem nativeEnergy_source_ae (hr : 0<r) : nativeEnergy q s hBU P R B hB =ᵐ[μ]
    IntrinsicFourTensorEnergy.sourceDensity (p := q) B :=
  (nativeEnergy_array_ae q s hBU P R B hB).trans (node_source_density_ae s hBU P R B hB hSource hr)

include hW hSource in
theorem nativeEnergy_source_integral (hr : 0<r) :
    (∫ x,nativeEnergy q s hBU P R B hB x ∂RiemannianChartVolume.coordinateMeasure q w.toWindow.image)=
      ∫ x,IntrinsicFourTensorEnergy.sourceDensity (p := q) B x
        ∂RiemannianChartVolume.coordinateMeasure q w.toWindow.image := by
  apply integral_congr_ae
  exact ae_mono (IntrinsicThreeTensorEnergyTransport.coordinateMeasure_mono q hW)
    ((withDensity_absolutelyContinuous _ _).ae_eq (nativeEnergy_source_ae q s hBU P R B hB hSource hr))

include hS hA hSource in
theorem actual_chart_source_energy_integral (hr : 0<r) :
    Integrable (chartEnergy p q w s hBU P R B hB hSmooth hW) (RiemannianChartVolume.coordinateMeasure p w.U) ∧
    (∫ y,chartEnergy p q w s hBU P R B hB hSmooth hW y ∂RiemannianChartVolume.coordinateMeasure p w.U)=
      ∫ x,IntrinsicFourTensorEnergy.sourceDensity (p := q) B x
        ∂RiemannianChartVolume.coordinateMeasure q w.toWindow.image := by
  have h := actual_chart_energy_integral p q w hS hA s hBU P R B hB hSmooth hW
  exact ⟨h.1,h.2.trans (nativeEnergy_source_integral q w s hBU P R B hB hW hSource hr)⟩
end ActualNode

end
end YangMillsUniqueness.Geometry.IntrinsicFourTensorEnergyTransport
