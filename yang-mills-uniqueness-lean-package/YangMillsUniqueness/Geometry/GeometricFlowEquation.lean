import YangMillsUniqueness.Geometry.CovariantTestContinuity
import YangMillsUniqueness.Analysis.TemporalDistributionalEquation

/-! The physical metric-volume distributional equation, with genuine
smooth spatial tests, is equivalent to the velocity variational equation
when the coefficient has its actual weak time derivative. This proves a
change of formulation, not that an arbitrary curve solves either equation. -/

namespace YangMillsUniqueness.Geometry.GeometricFlowEquation
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

def coefficientPair (a b : Coefficient G c) : ℝ :=
  ∫ x, (∑ j : Fin 4, CompactReferenceMetric.form (rank := rank) x
    (CocycleAdjointBundles.embed G c x (CocycleIntrinsicL2Space.oneForm G c a x (orthonormalFrame x j)))
    (CocycleAdjointBundles.embed G c x (CocycleIntrinsicL2Space.oneForm G c b x (orthonormalFrame x j))))
    ∂RiemannianVolume.volume

def testPair (a : Coefficient G c) (ψ : Test G c) : ℝ :=
  ∫ x, (∑ j : Fin 4, CompactReferenceMetric.form (rank := rank) x
    (CocycleAdjointBundles.embed G c x (CocycleIntrinsicL2Space.oneForm G c a x (orthonormalFrame x j)))
    (ψ.oneForm x (orthonormalFrame x j))) ∂RiemannianVolume.volume

def curvaturePair (a : Coefficient G c) (F : Curvature G c) (ψ : Test G c) : ℝ :=
  ∫ x, (1/2 : ℝ)*(∑ j : Fin 4, ∑ k : Fin 4,
    CompactReferenceMetric.form (rank := rank) x
      (CocycleAdjointBundles.embed G c x
        (CocycleIntrinsicTwoFormL2Space.twoForm G c F x (orthonormalFrame x j) (orthonormalFrame x k)))
      (PrincipalCovariantTest.tensor G (CocycleCanonicalFrames.frameData G c)
        ((CocycleIntrinsicL2Space.equivalence G c).symm a) ψ x
        (orthonormalFrame x j) (orthonormalFrame x k))) ∂RiemannianVolume.volume

omit [T2Space M] in
theorem coefficientPair_eq_inner (a b : Coefficient G c) : coefficientPair G c a b=inner ℝ a b := by
  rw [CocycleIntrinsicL2Space.inner_eq_integral]
  simp only [coefficientPair,CocycleIntrinsicL2Space.density,CocycleIntrinsicLieEnergy.form_embed G c]

omit [T2Space M] in
theorem testPair_eq_inner (a : Coefficient G c) (ψ : Test G c) :
    testPair G c a ψ=inner ℝ a (testEmbedding G c ψ) :=
  (test_pairing_integral G c a ψ).symm

theorem fromCoefficient_tensor (a : Coefficient G c) (ψ : Test G c) :
    ∀ᵐ x ∂RiemannianVolume.volume, ∀ v w : TangentSpace I x,
      CocycleAdjointBundles.embed G c x
        (CocycleIntrinsicTwoFormL2Space.twoForm G c (CovariantTestContinuity.fromCoefficient G c a ψ) x v w)=
      PrincipalCovariantTest.tensor G (CocycleCanonicalFrames.frameData G c)
        ((CocycleIntrinsicL2Space.equivalence G c).symm a) ψ x v w := by
  filter_upwards [CocycleLieL2TwoFormRealization.twoForm_embedding G c
      (PrincipalCovariantTest.lieTensor G (CocycleCanonicalFrames.frameData G c)
        ((CocycleIntrinsicL2Space.equivalence G c).symm a) ψ),
    PrincipalCovariantTest.tensor_realization G (CocycleCanonicalFrames.frameData G c)
      ((CocycleIntrinsicL2Space.equivalence G c).symm a) ψ] with x hF ht
  intro v w
  exact (hF v w).trans (congrArg (fun L => L v w) ht).symm

theorem curvaturePair_eq_inner (a : Coefficient G c) (F : Curvature G c) (ψ : Test G c) :
    curvaturePair G c a F ψ=inner ℝ F (CovariantTestContinuity.fromCoefficient G c a ψ) := by
  rw [CocycleIntrinsicTwoFormL2Space.inner_eq_integral]
  apply integral_congr_ae
  filter_upwards [fromCoefficient_tensor G c a ψ] with x hψ
  simp only [CocycleIntrinsicTwoFormL2Space.density]
  simp_rw [← CocycleIntrinsicLieEnergy.form_embed G c,hψ]

def HasGeometricTimeDerivative (a v : ℝ → Coefficient G c) (T : ℝ) : Prop :=
  ∀ (w : Coefficient G c) (η : ℝ → ℝ), Model.IsTimeTest T η →
    (∫ t in Icc 0 T, coefficientPair G c (a t) w * deriv η t)=
      -(∫ t in Icc 0 T, coefficientPair G c (v t) w * η t)

omit [T2Space M] in
theorem geometric_time_derivative_iff (a v : ℝ → Coefficient G c) (T : ℝ) :
    HasGeometricTimeDerivative G c a v T ↔ Model.HasWeakTimeDerivative a v T := by
  simp only [HasGeometricTimeDerivative,Model.HasWeakTimeDerivative,coefficientPair_eq_inner]

def DistributionalFlow (a : ℝ → Coefficient G c) (F : ℝ → Curvature G c) (T : ℝ) : Prop :=
  ∀ (ψ : Test G c) (η : ℝ → ℝ), Model.IsTimeTest T η →
    (∫ t in Icc 0 T, testPair G c (a t) ψ * deriv η t-curvaturePair G c (a t) (F t) ψ * η t)=0

def VelocityFlow (v a : ℝ → Coefficient G c) (F : ℝ → Curvature G c) (T : ℝ) : Prop :=
  ∀ (ψ : Test G c) (η : ℝ → ℝ), Model.IsTimeTest T η →
    (∫ t in Icc 0 T, (testPair G c (v t) ψ+curvaturePair G c (a t) (F t) ψ)*η t)=0

theorem curvaturePair_continuousOn {a : ℝ → Coefficient G c} {F : ℝ → Curvature G c} {T : ℝ}
    (ha : ContinuousOn a (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T)) (ψ : Test G c) :
    ContinuousOn (fun t => curvaturePair G c (a t) (F t) ψ) (Icc 0 T) := by
  simp_rw [curvaturePair_eq_inner]
  exact hF.inner ((CovariantTestContinuity.continuous_fromCoefficient G c ψ).comp_continuousOn ha)

theorem curvaturePair_integrable {a : ℝ → Coefficient G c} {F : ℝ → Curvature G c} {T : ℝ}
    (ha : ContinuousOn a (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T)) (ψ : Test G c) :
    IntegrableOn (fun t => curvaturePair G c (a t) (F t) ψ) (Icc 0 T) :=
  (curvaturePair_continuousOn G c ha hF ψ).integrableOn_compact isCompact_Icc

theorem distributional_iff_velocity {a v : ℝ → Coefficient G c} {F : ℝ → Curvature G c} {T : ℝ}
    (ha : ContinuousOn a (Icc 0 T)) (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hw : HasGeometricTimeDerivative G c a v T) (hF : ContinuousOn F (Icc 0 T)) :
    DistributionalFlow G c a F T ↔ VelocityFlow G c v a F T := by
  have hweak := (geometric_time_derivative_iff G c a v T).mp hw
  have he (ψ : Test G c) (η : ℝ → ℝ) (hη : Model.IsTimeTest T η) :=
    TemporalDistributionalEquation.distributional_iff_variational ha hv hweak
      (curvaturePair_integrable G c ha hF ψ) (testEmbedding G c ψ) hη
  constructor
  · intro h ψ η hη
    have h' := (he ψ η hη).mp (by simpa only [testPair_eq_inner] using h ψ η hη)
    simpa only [testPair_eq_inner] using h'
  · intro h ψ η hη
    have h' := (he ψ η hη).mpr (by simpa only [testPair_eq_inner] using h ψ η hη)
    simpa only [testPair_eq_inner] using h'

end
end YangMillsUniqueness.Geometry.GeometricFlowEquation
