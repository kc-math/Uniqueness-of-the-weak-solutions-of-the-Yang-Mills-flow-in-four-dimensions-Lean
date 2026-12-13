import YangMillsUniqueness.Geometry.RoughFrameGeometricRealization
import YangMillsUniqueness.Spatial.OpenBallRestriction

/-! The actual intrinsic bundle coefficient and curvature classes on
an interior coordinate ball. The total physical connection retains its
reference. Its proper-Lie and weak-curvature equations are derived from
the geometric data, without physical spatial H1 assumptions. -/

namespace YangMillsUniqueness.Geometry.GeometricPhysicalBallData
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial
open WeakCoulombAlignment WeakExterior ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r ⊆ (CompactBundleCover.patches i).U)

def coefficient : Coefficient G c →L[ℝ] Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)) :=
  (OpenBallRestriction.map hBU 2).comp (CocycleIntrinsicL2Space.localValue G c i)

def curvature : Curvature G c →L[ℝ] Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball b r)) :=
  (OpenBallRestriction.map hBU 2).comp (CocycleIntrinsicTwoFormL2Space.localValue G c i)

def reference : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)) :=
  OpenBallRestriction.map hBU 2 (BundleFiniteCurvatureConnection.referenceLp G (CocycleCanonicalFrames.frameData G c) i)

def connection (a : Coefficient G c) : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)) :=
  reference G c i hBU+coefficient G c i hBU a

theorem connection_eq_restrict (a : Coefficient G c) :
    connection G c i hBU a=OpenBallRestriction.map hBU 2 (GeometricLocalConnection.connection G c i a) :=
  ((OpenBallRestriction.map hBU 2).map_add _ _).symm

theorem connection_ae (a : Coefficient G c) :
    connection G c i hBU a =ᵐ[domainMeasure (ball b r)] GeometricLocalConnection.connection G c i a := by
  rw [connection_eq_restrict]
  exact OpenBallRestriction.map_ae hBU 2 _

omit [T2Space M] in
theorem curvature_ae (F : Curvature G c) :
    curvature G c i hBU F =ᵐ[domainMeasure (ball b r)] CocycleIntrinsicTwoFormL2Space.localValue G c i F :=
  OpenBallRestriction.map_ae hBU 2 _

theorem continuousOn_connection {a : ℝ → Coefficient G c} {T : ℝ} (ha : ContinuousOn a (Icc 0 T)) :
    ContinuousOn (fun t => connection G c i hBU (a t)) (Icc 0 T) :=
  (continuousOn_const (c := reference G c i hBU)).add ((coefficient G c i hBU).continuous.comp_continuousOn ha)

omit [T2Space M] in
theorem continuousOn_curvature {F : ℝ → Curvature G c} {T : ℝ} (hF : ContinuousOn F (Icc 0 T)) :
    ContinuousOn (fun t => curvature G c i hBU (F t)) (Icc 0 T) :=
  (curvature G c i hBU).continuous.comp_continuousOn hF

theorem connection_mem_lie (a : Coefficient G c) :
    ∀ᵐ x ∂domainMeasure (ball b r), ∀ j, connection G c i hBU a x j ∈ G.lie := by
  filter_upwards [connection_ae G c i hBU a,
    OpenBallRestriction.transfer_ae hBU (RoughFrameGeometricRealization.physical_connection_mem_lie G c i a)] with x he hl
  rwa [he]

omit [T2Space M] in
theorem curvature_mem_lie (F : Curvature G c) :
    ∀ᵐ x ∂domainMeasure (ball b r), ∀ j k, curvature G c i hBU F x j k ∈ G.lie := by
  filter_upwards [curvature_ae G c i hBU F,
    OpenBallRestriction.transfer_ae hBU (CocycleIntrinsicTwoFormL2Space.localValue_ae_lie G c F i)] with x he hl
  rwa [he]

theorem weak_curvature (A : Connection G c) :
    WeakCurvature (ball b r) (connection G c i hBU (CocycleFiniteCurvatureHilbert.coefficient G c A))
      (curvature G c i hBU (CocycleFiniteCurvatureHilbert.curvature G c A)) := by
  have he := GeometricLocalConnection.connection_ae G c i (CocycleFiniteCurvatureHilbert.coefficient G c A)
  simp only [CocycleFiniteCurvatureHilbert.coefficient] at he
  have hw := (CocycleFiniteCurvatureHilbert.weak_curvature G c A i).congr he.symm (EventuallyEq.rfl)
  rw [connection_eq_restrict]
  exact OpenBallRestriction.weakCurvature hBU _ _ hw

end
end YangMillsUniqueness.Geometry.GeometricPhysicalBallData
