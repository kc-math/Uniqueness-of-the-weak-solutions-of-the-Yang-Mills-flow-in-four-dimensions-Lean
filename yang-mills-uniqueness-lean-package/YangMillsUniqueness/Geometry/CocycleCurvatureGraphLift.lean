import YangMillsUniqueness.Geometry.CocycleWeakFlowSetting

/-! Lift intrinsic coefficient/curvature data satisfying the literal local
weak curvature equations into the actual finite-curvature graph. The
curvature component of the lift is the supplied field, proved canonical by
weak uniqueness; admission is not a separate source hypothesis. -/

namespace YangMillsUniqueness.Geometry.CocycleCurvatureGraphLift
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment WeakExterior ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

def HasWeakCurvature (a : Coefficient G c) (F : Curvature G c) : Prop :=
  ∀ i : Index G c, WeakCurvature (CompactBundleCover.patches i).U
    (BundleFiniteCurvatureConnection.localConnection G (CocycleCanonicalFrames.frameData G c) i
      ((CocycleIntrinsicL2Space.equivalence G c).symm a))
    (CocycleIntrinsicTwoFormL2Space.localValue G c i F)

def lift (a : Coefficient G c) (F : Curvature G c) (hF : HasWeakCurvature G c a F) : Connection G c :=
  ⟨⟨(CocycleIntrinsicL2Space.equivalence G c).symm a,
    ((CocycleIntrinsicTwoFormL2Space.equivalence G c).symm F).val⟩, hF⟩

theorem coefficient_lift (a : Coefficient G c) (F : Curvature G c) (hF : HasWeakCurvature G c a F) :
    (setting G c).coefficient (lift G c a F hF)=a :=
  (CocycleIntrinsicL2Space.equivalence G c).apply_symm_apply a

theorem curvature_lift (a : Coefficient G c) (F : Curvature G c) (hF : HasWeakCurvature G c a F) :
    (setting G c).curvature (lift G c a F hF)=F :=
  (CocycleIntrinsicTwoFormL2Space.equivalence G c).apply_symm_apply F

theorem hasWeakCurvature (A : Connection G c) :
    HasWeakCurvature G c ((setting G c).coefficient A) ((setting G c).curvature A) :=
  CocycleFiniteCurvatureHilbert.weak_curvature G c A

theorem lift_existing (A : Connection G c) :
    lift G c ((setting G c).coefficient A) ((setting G c).curvature A)
      (hasWeakCurvature G c A)=A := by
  apply (setting G c).coefficient_injective
  exact coefficient_lift G c _ _ _

theorem unique_curvature {a : Coefficient G c} {F H : Curvature G c}
    (hF : HasWeakCurvature G c a F) (hH : HasWeakCurvature G c a H) : F=H := by
  have h := CocycleFiniteCurvatureHilbert.curvature_ae_unique G c (lift G c a F hF) H hH
  exact (curvature_lift G c a F hF).symm.trans h

theorem lift_eq_initial (z : Initial G c) {a : Coefficient G c} {F : Curvature G c}
    (hF : HasWeakCurvature G c a F) (ha : a=CocycleIntrinsicL2Space.h1Coefficient G c z) :
    lift G c a F hF=(setting G c).initialEmbedding z := by
  apply (setting G c).coefficient_injective
  rw [coefficient_lift,initial_coefficient,ha]

theorem initial_curvature_forced (z : Initial G c) {a : Coefficient G c} {F : Curvature G c}
    (hF : HasWeakCurvature G c a F) (ha : a=CocycleIntrinsicL2Space.h1Coefficient G c z) :
    F=(setting G c).curvature ((setting G c).initialEmbedding z) := by
  rw [← curvature_lift G c a F hF,lift_eq_initial G c z hF ha]

end
end YangMillsUniqueness.Geometry.CocycleCurvatureGraphLift
