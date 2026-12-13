import YangMillsUniqueness.Spatial.C2ThreeTensorDerivativeTransport
import YangMillsUniqueness.Geometry.GeometricRelativeDerivativeNativeTransport
import YangMillsUniqueness.Analysis.ConstructedCurvatureSmoothChart

/-! Actual image inverse for the SAME already constructed relative
covariant curvature derivative. Both Hessian-curvature lower terms
remain in the exact native/common class identity. -/
namespace YangMillsUniqueness.ConstructedRelativeDerivativeImageInverse
noncomputable section
open MeasureTheory Geometry Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature C2ChartCoefficients
open scoped ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A B : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F H : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W Z : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (P : ConstructedCoulombTemporal.Output G b r T ρ hT B H S₀ Z)
  (hO : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t))
  (hP : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (B t))
  (hr : 0<r) (w : Window2) (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source)
  (hw : w.toWindow.image⊆ball b r)
local notation "hm" => NonlinearChartSobolev.image_measure_le w.toWindow hw
local notation "fv" => GeometricRelativeDerivativeNativeTransport.nativeValue O P
local notation "cv" => GeometricRelativeDerivativeNativeTransport.nativeRelative O P hO hP hr
local notation "tr" => GeometricRelativeDerivativeNativeTransport.transport O P hO hP hr w hSmooth hw

def nativeCurvature (t : ℝ) : Lp (TensorFiber rank) 2 (domainMeasure (ball b r)) :=
  SmoothChartTwoFormCompatibility.tensor (ball b r) 2 (fv t)

def nativeDerivative (t : ℝ) : Lp (C2ThreeTensorImageInverse.Fiber rank) 2 (domainMeasure (ball b r)) :=
  C2ThreeTensorDerivativeTransport.assemble (ball b r) (cv t)

def commonDerivative (t : ℝ) : Lp (C2ThreeTensorImageInverse.Fiber rank) 2 w.sourceMeasure :=
  C2ThreeTensorDerivativeTransport.assemble w.U (tr t)

def hessianCurvature (t : ℝ) : Lp (C2ThreeTensorImageInverse.Fiber rank) 2 w.sourceMeasure :=
  C2ThreeTensorDerivativeTransport.lowerPull w hm (nativeCurvature O P t)

/-- The genuine original native tensor is EXACTLY the retained nodal
curvature difference at positive time, with its original sign. -/
theorem nativeCurvature_at {t : ℝ} (ht : t∈Ioc 0 T) :
    nativeCurvature O P t=ConstructedGeneratorDifferenceFields.curvatureDifference O P t := by
  change HilbertArrayLp.assemble (domainMeasure (ball b r)) 2 (fun i : Fin 4=>
    HilbertArrayLp.assemble (domainMeasure (ball b r)) 2 (fun k : Fin 4=>
      ConstructedCurvatureGradientFields.value O i k t-ConstructedCurvatureGradientFields.value P i k t))=_
  simp_rw [HilbertArrayLp.assemble_sub]
  change SmoothChartTwoFormCompatibility.tensor (ball b r) 2 (ConstructedCompactCurvatureHodge.values O t)-
    SmoothChartTwoFormCompatibility.tensor (ball b r) 2 (ConstructedCompactCurvatureHodge.values P t)=_
  rw [ConstructedCurvatureSmoothChart.source_tensor_at O ht,ConstructedCurvatureSmoothChart.source_tensor_at P ht]
  rfl

/-- ALL ordered relative-derivative components belong to the SAME genuine
Euclidean L2 array. No symmetry factor or half normalization is inserted. -/
theorem norm_nativeDerivative_sq (t : ℝ) :
    ‖nativeDerivative O P hO hP hr t‖^2=∑ i : Fin 4,∑ k : Fin 4,
      ‖ConstructedCovariantCurvatureDifference.relative O P hO hP hr i k t‖^2 :=
  C2ThreeTensorDerivativeTransport.norm_assemble_sq (ball b r) (cv t)

theorem common_eq_principal_add_hessian (t : ℝ) :
    commonDerivative O P hO hP hr w hSmooth hw t=hessianCurvature O P w hw t+
      C2ThreeTensorImageInverse.principalPull w hm (nativeDerivative O P hO hP hr t) :=
  C2ThreeTensorDerivativeTransport.derivatives_eq w hSmooth hw (fv t) (cv t)

theorem image_recovery (t : ℝ) :
    C2ThreeTensorImageInverse.imagePush w
      (commonDerivative O P hO hP hr w hSmooth hw t-hessianCurvature O P w hw t)=
      NonlinearChartRestriction.restrictL hm 2 (nativeDerivative O P hO hP hr t) :=
  C2ThreeTensorDerivativeTransport.imagePush_derivatives_sub_lower w hSmooth hw (fv t) (cv t)

theorem norm_native_image_le (t : ℝ) :
    ‖NonlinearChartRestriction.restrictL hm 2 (nativeDerivative O P hO hP hr t)‖ ≤
      C2ThreeTensorImageInverse.imageBound (rank := rank) w*
        (‖commonDerivative O P hO hP hr w hSmooth hw t‖+
          C2ThreeTensorDerivativeTransport.lowerBound (rank := rank) w*‖nativeCurvature O P t‖) :=
  C2ThreeTensorDerivativeTransport.norm_image_derivative_le w hSmooth hw (fv t) (cv t)

theorem norm_native_image_le_nodeCurvature {t : ℝ} (ht : t∈Ioc 0 T) :
    ‖NonlinearChartRestriction.restrictL hm 2 (nativeDerivative O P hO hP hr t)‖ ≤
      C2ThreeTensorImageInverse.imageBound (rank := rank) w*
        (‖commonDerivative O P hO hP hr w hSmooth hw t‖+
          C2ThreeTensorDerivativeTransport.lowerBound (rank := rank) w*
            ‖ConstructedGeneratorDifferenceFields.curvatureDifference O P t‖) := by
  simpa only [nativeCurvature_at O P ht] using norm_native_image_le O P hO hP hr w hSmooth hw t

end
end YangMillsUniqueness.ConstructedRelativeDerivativeImageInverse
