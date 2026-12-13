import YangMillsUniqueness.Geometry.CocycleWeakFlowSetting

/-! Continuity of the genuine covariant test derivative in the intrinsic
L2 coefficient and automatic variational integrability along continuous
coefficient/curvature curves. No H1 regularity of the rough curve and no
separate variational-integrability contract are needed for this result. -/

namespace YangMillsUniqueness.Geometry.CovariantTestContinuity
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

def fromCoefficient (a : Coefficient G c) (ψ : Test G c) : Curvature G c :=
  CocycleIntrinsicTwoFormL2Space.equivalence G c
    (PrincipalCovariantTest.lieTensor G (CocycleCanonicalFrames.frameData G c)
      ((CocycleIntrinsicL2Space.equivalence G c).symm a) ψ)

theorem continuous_fromCoefficient (ψ : Test G c) : Continuous (fun a => fromCoefficient G c a ψ) :=
  (CocycleIntrinsicTwoFormL2Space.equivalence G c).continuous.comp
    ((PrincipalCovariantTest.continuous_lieTensor G (CocycleCanonicalFrames.frameData G c) ψ).comp
      (CocycleIntrinsicL2Space.equivalence G c).symm.continuous)

theorem covariant_from_coefficient (A : Connection G c) (ψ : Test G c) :
    (setting G c).covariantTestDerivative A ψ=fromCoefficient G c ((setting G c).coefficient A) ψ := rfl

theorem continuousOn_along {X : Type*} [TopologicalSpace X] {A : X → Connection G c} {s : Set X}
    (hA : ContinuousOn (fun t => (setting G c).coefficient (A t)) s) (ψ : Test G c) :
    ContinuousOn (fun t => (setting G c).covariantTestDerivative (A t) ψ) s := by
  simp_rw [covariant_from_coefficient G c]
  exact (continuous_fromCoefficient G c ψ).comp_continuousOn hA

theorem variational_integrable {A : ℝ → Connection G c} {T : ℝ}
    (hA : ContinuousOn (fun t => (setting G c).coefficient (A t)) (Icc 0 T))
    (hF : ContinuousOn (fun t => (setting G c).curvature (A t)) (Icc 0 T)) (ψ : Test G c) :
    IntegrableOn (fun t => inner ℝ ((setting G c).curvature (A t))
      ((setting G c).covariantTestDerivative (A t) ψ)) (Icc 0 T) :=
  (hF.inner (continuousOn_along G c hA ψ)).integrableOn_compact isCompact_Icc

end
end YangMillsUniqueness.Geometry.CovariantTestContinuity
