import YangMillsUniqueness.Spatial.OpenC2ChartOneForm
import YangMillsUniqueness.Geometry.SmoothBundleFrame

/-!
# Genuine weak H1 bundle transport across spatial charts

First apply the actual C2 spatial one-form map, including its Hessian
term, then the genuine smooth bundle frame map. Its L2 value is exactly
the existing geometric comparison map and it reconstructs the same
bundle section almost everywhere on the new compact window.
-/

namespace YangMillsUniqueness.Geometry.BundleChartWeakH1
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric IntrinsicMetricPatch ManifoldSobolevChart
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance (v : C2ChartCoefficients.Window2) : IsFiniteMeasure (domainMeasure v.U) := v.toWindow.source_finite
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (e f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [MemTrivializationAtlas e] [MemTrivializationAtlas f] (p q : M) (s : Patch q)
  (w : C2ChartCoefficients.Window2) (hKT : w.K ⊆ (chartAt Domain p).target)
  (hK : MapsTo (chartAt Domain p).symm w.K (e.baseSet ∩ f.baseSet))
  (himage : w.toWindow.image ⊆ s.U)

def patch : Patch p := ⟨w.K, w.compact, w.nonempty, hKT, w.U, w.open_patch, w.patch_compact⟩
def map : OneFormH1Space.Space (rank := rank) s.U →L[ℝ] OneFormH1Space.Space (rank := rank) w.U :=
  (SmoothBundleFrame.equivalence e f p (patch p w hKT) hK).toContinuousLinearMap.comp
    (OpenC2ChartOneForm.map w himage s.open_patch)

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem value_ae (z : OneFormH1Space.Space (rank := rank) s.U) :
    ∀ᵐ y ∂domainMeasure w.U, ∀ i : Fin 4,
      OneFormH1Space.value w.U (map e f p q s w hKT hK himage z) y i =
        SmoothBundleFrame.field e f p y
          (NonlinearChartDifferential.action (fderiv ℝ w.chart y)
            (OneFormH1Space.value s.U z (NonlinearChartMeasure.point w.chart y)) i) := by
  have hF := SmoothBundleFrame.value_ae e f p (patch p w hKT) hK
    (OpenC2ChartOneForm.map w himage s.open_patch z)
  filter_upwards [hF, OpenC2ChartOneForm.valueL_ae w himage (OneFormH1Space.value s.U z)] with y hf hv
  intro i
  exact (hf i).trans (congrArg (fun A : CoefficientFiber rank => SmoothBundleFrame.field e f p y (A i)) hv)

variable (hS : w.chart.source ⊆ (transition p q).source)
  (hA : EqOn w.chart (transition p q) w.chart.source)
  (hb : ContinuousOn (chartAt Domain p).symm w.chart.source)
  (hB : MapsTo (chartAt Domain p).symm w.chart.source (e.baseSet ∩ f.baseSet))

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem value_eq_transport (z : OneFormH1Space.Space (rank := rank) s.U) :
    OneFormH1Space.value w.U (map e f p q s w hKT hK himage z) =
      BundleFrameLpTransport.transport e f w.toWindow (chartAt Domain p).symm hb hB
        (Measure.restrict_mono himage le_rfl) (OneFormH1Space.value s.U z) := by
  apply Lp.ext
  filter_upwards [value_ae e f p q s w hKT hK himage z,
    BundleFrameLpTransport.transport_ae e f w.toWindow (chartAt Domain p).symm hb hB
      (Measure.restrict_mono himage le_rfl) (OneFormH1Space.value s.U z)] with y hv ht
  apply PiLp.ext
  intro i
  rw [hv i, ht]
  rfl

include hS hA hb hB in
theorem coefficients_representative_ae (hE : MapsTo (chartAt Domain q).symm s.U e.baseSet)
    (z : OneFormH1Space.Space (rank := rank) s.U) :
    ∀ᵐ y ∂domainMeasure w.U, ∀ i : Fin 4,
      OneFormH1Space.value w.U (map e f p q s w hKT hK himage z) y i =
        BundleOneFormCoordinates.coefficients f p (LocalBundleH1Space.representative e s z) y i := by
  rw [value_eq_transport e f p q s w hKT hK himage hb hB]
  exact BundleOverlapCoefficients.transport_representative_ae e f p q s hE w.toWindow hS hA hb hB himage z

include hS hA himage in
omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem region_subset_source : (patch p w hKT).region ⊆ s.region := by
  intro x hx
  obtain ⟨hxS, hxU⟩ := (patch p w hKT).mem_region_iff.mp hx
  have ht := hS (w.patch_source hxU)
  have hxq : x ∈ (chartAt Domain q).source := by
    have h := ht.2
    change (chartAt Domain p).symm (chartAt Domain p x) ∈ (chartAt Domain q).source at h
    rwa [(chartAt Domain p).left_inv hxS] at h
  apply s.mem_region_iff.mpr
  refine ⟨hxq, ?_⟩
  have hi := himage (mem_image_of_mem w.chart hxU)
  rw [hA (w.patch_source hxU)] at hi
  change chartAt Domain q ((chartAt Domain p).symm (chartAt Domain p x)) ∈ s.U at hi
  rwa [(chartAt Domain p).left_inv hxS] at hi

variable [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]

include hS hA hb hB in
theorem representative_ae (hE : MapsTo (chartAt Domain q).symm s.U e.baseSet)
    (z : OneFormH1Space.Space (rank := rank) s.U) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (patch p w hKT).region,
      LocalBundleH1Space.representative f (patch p w hKT) (map e f p q s w hKT hK himage z) x =
        LocalBundleH1Space.representative e s z x := by
  apply (RiemannianPatchAE.ae_iff (patch p w hKT)).mpr
  filter_upwards [coefficients_representative_ae e f p q s w hKT hK himage hS hA hb hB hE z,
    ae_restrict_mem w.open_patch.measurableSet] with y he hy
  apply BundleOverlapCoefficients.coefficients_injective f p _ _
    (hKT (w.patch_compact hy)) (hK (w.patch_compact hy)).2
  intro i
  rw [LocalBundleH1Space.coefficients_representative f (patch p w hKT)
    (fun _ hz => (hK (w.patch_compact hz)).2) _ hy i]
  exact he i

end
end YangMillsUniqueness.Geometry.BundleChartWeakH1
