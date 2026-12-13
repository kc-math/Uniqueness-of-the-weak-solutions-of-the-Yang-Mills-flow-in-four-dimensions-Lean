import YangMillsUniqueness.Geometry.GeometricPhysicalBallData
import YangMillsUniqueness.Spatial.OpenBallH1Source

/-! The actual H1 initial connection supplies the ball's concrete value
and weak gradient arrays. Their L2 value and curvature are identified
with the restrictions of the geometric initial embedding. No separately
specified ballwise initial Sobolev data are assumed. -/

namespace YangMillsUniqueness.Geometry.GeometricPhysicalBallInitial
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial
open WeakCoulombAlignment WeakNormalBallTrace WeakExterior ManifoldTangentMetric CocycleWeakFlowSetting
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

def graph (z : Initial G c) : OneFormH1Space.Space (rank := rank) (CompactBundleCover.patches i).U :=
  PrincipalH1LocalCurvature.localGraph G (CocycleCanonicalFrames.frameData G c) i z

def values (z : Initial G c) : Values (rank := rank) b r := OpenBallH1Source.values hBU (graph G c i z)
def gradients (z : Initial G c) : Gradients (rank := rank) b r := OpenBallH1Source.gradients hBU (graph G c i z)

omit [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem weak_gradients (z : Initial G c) (j : Fin 4) :
    WeakGradient (ball b r) (values G c i hBU z j) (gradients G c i hBU z j) :=
  OpenBallH1Source.weak_gradients hBU (graph G c i z) j

theorem value_initial (z : Initial G c) :
    WeakConnectionSobolev.valueTwo (values G c i hBU z)=
      GeometricPhysicalBallData.connection G c i hBU (CocycleIntrinsicL2Space.h1Coefficient G c z) := by
  rw [values,OpenBallH1Source.value_two,GeometricPhysicalBallData.connection_eq_restrict]
  apply congrArg (OpenBallRestriction.map hBU 2)
  apply Lp.ext
  have he := GeometricLocalConnection.connection_ae G c i
    (CocycleFiniteCurvatureHilbert.coefficient G c (CocycleH1InitialRealization.initialEmbedding G c z))
  simp only [CocycleFiniteCurvatureHilbert.coefficient] at he
  exact (PrincipalH1LocalCurvature.localGraph_value_ae G (CocycleCanonicalFrames.frameData G c) i z).trans he.symm

theorem curvature_initial (hr : 0 < r) (z : Initial G c) :
    WeakConnectionSobolev.curvature b hr (values G c i hBU z) (gradients G c i hBU z) (weak_gradients G c i hBU z)=
      GeometricPhysicalBallData.curvature G c i hBU
        (CocycleFiniteCurvatureHilbert.curvature G c (CocycleH1InitialRealization.initialEmbedding G c z)) := by
  apply weakCurvature_unique (GeometricPhysicalBallData.connection G c i hBU (CocycleIntrinsicL2Space.h1Coefficient G c z))
  · rw [← value_initial G c i hBU z]
    exact WeakConnectionSobolev.weakCurvature b hr _ _ _
  · exact GeometricPhysicalBallData.weak_curvature G c i hBU (CocycleH1InitialRealization.initialEmbedding G c z)

theorem initial_mem_lie (z : Initial G c) :
    ∀ᵐ x ∂domainMeasure (ball b r), ∀ j, values G c i hBU z j x ∈ G.lie := by
  have hl := GeometricPhysicalBallData.connection_mem_lie G c i hBU (CocycleIntrinsicL2Space.h1Coefficient G c z)
  rw [← value_initial G c i hBU z] at hl
  filter_upwards [hl,WeakConnectionSobolev.valueTwo_ae (values G c i hBU z)] with x hx he
  rw [he] at hx
  exact hx

end
end YangMillsUniqueness.Geometry.GeometricPhysicalBallInitial
