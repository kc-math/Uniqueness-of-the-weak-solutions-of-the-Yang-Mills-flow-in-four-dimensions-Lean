import YangMillsUniqueness.Geometry.GeometricBallTemporalCoulomb
import YangMillsUniqueness.Gauge.FixedConjugationLeftCancellation

/-! The physical data and adjoint velocity of the same constructed
temporal node agree with the actual geometric fields at interior times.
No replacement connection, curvature or gauge witness is selected. -/

namespace YangMillsUniqueness.Geometry.GeometricTemporalBallFields
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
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
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (O : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)

abbrev nodeAt (t : ℝ) := O.node (projIcc 0 T hT.le t)

def forcing (t : ℝ) : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)) :=
  FixedOrthogonalConjugation.coefficient (nodeAt G c i hBU u O t).gauge.val
    (nodeAt G c i hBU u O t).orthogonal.property (GeometricPhysicalBallPath.velocity G c i hBU u t)

theorem physical_at {t : ℝ} (ht : t∈Icc 0 T) :
    (nodeAt G c i hBU u O t).physical=
      GeometricPhysicalBallData.connection G c i hBU ((setting G c).coefficient (u.connection t)) := by
  have hp := O.physical (projIcc 0 T hT.le t)
  change (nodeAt G c i hBU u O t).physical=GeometricPhysicalBallData.connection G c i hBU
    ((setting G c).coefficient (u.connection ((projIcc 0 T hT.le t : Icc (0 : ℝ) T) : ℝ))) at hp
  have he : ((projIcc 0 T hT.le t : Icc (0 : ℝ) T) : ℝ)=t := by rw [projIcc_of_mem hT.le ht]
  rwa [he] at hp

theorem curvature_at {t : ℝ} (ht : t∈Icc 0 T) :
    (nodeAt G c i hBU u O t).connection.curvature=TensorCurvatureTransfer.conjugate
      (nodeAt G c i hBU u O t).gauge.val
      (GeometricPhysicalBallData.curvature G c i hBU ((setting G c).curvature (u.connection t)))
      (nodeAt G c i hBU u O t).orthogonal.property := by
  have hp := O.curvature (projIcc 0 T hT.le t)
  change (nodeAt G c i hBU u O t).connection.curvature=TensorCurvatureTransfer.conjugate
    (nodeAt G c i hBU u O t).gauge.val
    (GeometricPhysicalBallData.curvature G c i hBU
      ((setting G c).curvature (u.connection ((projIcc 0 T hT.le t : Icc (0 : ℝ) T) : ℝ))))
    (nodeAt G c i hBU u O t).orthogonal.property at hp
  have he : ((projIcc 0 T hT.le t : Icc (0 : ℝ) T) : ℝ)=t := by rw [projIcc_of_mem hT.le ht]
  rwa [he] at hp

theorem norm_forcing (t : ℝ) : ‖forcing G c i hBU u O t‖=‖GeometricPhysicalBallPath.velocity G c i hBU u t‖ :=
  FixedOrthogonalConjugation.norm_coefficient _ _ _

theorem inverse_forcing (t : ℝ) :
    FixedOrthogonalConjugationInverse.coefficient (nodeAt G c i hBU u O t).gauge.val
      (nodeAt G c i hBU u O t).orthogonal.property (forcing G c i hBU u O t)=
      GeometricPhysicalBallPath.velocity G c i hBU u t :=
  FixedConjugationLeftCancellation.coefficient_cancel _ _ _

theorem inverse_curvature {t : ℝ} (ht : t∈Icc 0 T) :
    FixedOrthogonalConjugationInverse.tensor (nodeAt G c i hBU u O t).gauge.val
      (nodeAt G c i hBU u O t).orthogonal.property (nodeAt G c i hBU u O t).connection.curvature=
      GeometricPhysicalBallData.curvature G c i hBU ((setting G c).curvature (u.connection t)) := by
  rw [curvature_at G c i hBU u O ht]
  exact FixedConjugationLeftCancellation.tensor_cancel _ _ _

end
end YangMillsUniqueness.Geometry.GeometricTemporalBallFields
