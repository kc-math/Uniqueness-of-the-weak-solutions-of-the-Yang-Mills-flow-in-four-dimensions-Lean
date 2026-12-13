import YangMillsUniqueness.Geometry.GeometricSelectedNativeCausalValue
import YangMillsUniqueness.Analysis.ConstructedGeneratorDifferenceEstimate

/-! Zero actual selected energy and generator-gradient history recover
the FULL native curvatures and SAME chosen small Coulomb connections.
No physical-gauge or original-flow equality is assumed or concluded. -/
namespace YangMillsUniqueness.Geometry.GeometricSelectedZeroRecovery
noncomputable section
open Bundle Manifold MeasureTheory Set Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

/-- Actual small normal-Coulomb curvature injectivity identifies the
entire representative, including every weak derivative and L4 class. -/
private theorem representative_eq_of_curvature_eq {rank : ℕ} {b : Domain} {r : ℝ}
    (hr : 0<r) (A B : SmallCoulombClosure.Representative (rank := rank) b r)
    (hs : 4*CoulombBallSobolev.criticalConstant*(‖A.four‖+‖B.four‖)≤1)
    (hF : A.curvature=B.curvature) : A=B := by
  obtain ⟨hf,hv,hg⟩ := SmallCoulombBall.eq_of_curvature_eq b hr A.values B.values
    A.gradient B.gradient A.weak_gradient B.weak_gradient A.coulomb B.coulomb
    A.four B.four A.four_ae B.four_ae hs hF
  have hvalues : A.values=B.values := funext hv
  have hgradient : A.gradient=B.gradient := funext hg
  cases A
  cases B
  cases hvalues
  cases hgradient
  cases hf
  rfl

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (cap : Index G c→ℝ) (hcap : ∀ i,0<cap i)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
local notation "selected" => GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV
local notation "E" => GeometricFiniteHodgeEnergy.selectedEnergy G c u v hT cap orbitU orbitV hcap
local notation "H" => GeometricSelectedDerivativeEndpointCausal.history G c u v hT cap hcap orbitU orbitV
variable (a : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)

/-- The actual finite native cover and causal bound control the FULL
original ball, so zero selected quantities force its native energy zero. -/
theorem nativeEnergy_eq_zero {t : ℝ} (ht : t∈Icc 0 T) (hE : E t=0) (hH : H t=0) :
    GeometricNativeCurvatureCoveredTime.nativeEnergy G c u v hT cap (selected a) t=0 := by
  have hb := GeometricSelectedNativeCausalValue.nativeEnergy_le_causal G c u v hT cap hcap orbitU orbitV a ht
  rw [hE,hH,mul_zero,mul_zero,zero_add] at hb
  exact le_antisymm hb (sq_nonneg _)

/-- Equality of the literal old native curvature classes, with no image
restriction or smaller-cutoff norm replacement. -/
theorem curvatureDifference_eq_zero {t : ℝ} (ht : t∈Icc 0 T) (hE : E t=0) (hH : H t=0) :
    ConstructedGeneratorDifferenceFields.curvatureDifference (selected a).pair.left (selected a).pair.right t=0 :=
  norm_eq_zero.mp (sq_eq_zero_iff.mp (nativeEnergy_eq_zero G c u v hT cap hcap orbitU orbitV a ht hE hH))

theorem node_curvature_eq {t : ℝ} (ht : t∈Icc 0 T) (hE : E t=0) (hH : H t=0) :
    ((selected a).pair.left.node (projIcc 0 T hT.le t)).connection.curvature=
      ((selected a).pair.right.node (projIcc 0 T hT.le t)).connection.curvature :=
  sub_eq_zero.mp (curvatureDifference_eq_zero G c u v hT cap hcap orbitU orbitV a ht hE hH)

/-- The SAME already chosen branches agree as complete H1/L4 normal
Coulomb representatives. Uniform branch smallness is derived, not added. -/
theorem node_connection_eq {t : ℝ} (ht : t∈Icc 0 T) (hE : E t=0) (hH : H t=0) :
    ((selected a).pair.left.node (projIcc 0 T hT.le t)).connection=
      ((selected a).pair.right.node (projIcc 0 T hT.le t)).connection :=
  representative_eq_of_curvature_eq (selected a).ball.positive _ _
    (ConstructedGeneratorDifferenceEstimate.branch_small (selected a).pair.left (selected a).pair.right
      (UniformSmoothCoulombBall.absorption rank) t)
    (node_curvature_eq G c u v hT cap hcap orbitU orbitV a ht hE hH)

end
end YangMillsUniqueness.Geometry.GeometricSelectedZeroRecovery
