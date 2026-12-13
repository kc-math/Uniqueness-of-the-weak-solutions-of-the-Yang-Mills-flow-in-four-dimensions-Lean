import YangMillsUniqueness.Geometry.GeometricSpatialOverlapGauge

/-! Actual coordinate and principal-frame transport of a proper H1
gauge ZERO-FORM. No connection, flow, source, Coulomb condition or smooth
proper-gauge approximation is supplied. All three frame derivative terms
and the source chart Jacobian remain in the literal weak gradient. -/
namespace YangMillsUniqueness.Geometry.PrincipalSobolevGaugeChartTransport
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open NonlinearChartMeasure NonlinearChartDifferential
open scoped Bundle ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {i j : Index G c} (o : GeometricTemporalCurvatureOverlap.Overlap G c i j)
  (y : Domain) {bL bR : Domain} {rL rR : ℝ}
  (d : BundleOverlapBallRefinement.Data o y bL bR rL rR)
  (hBR : ball bR rR⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) j).U)
  (hrR : 0<rR)
  (Q : ChartSobolevGauge.OnDomain G
    (CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) j).U)
local notation "e" => BundleOverlapBallRefinement.window o y bL bR rL rR d
local notation "hR" => BundleOverlapBallRefinement.right_image o y bL bR rL rR d
local notation "μ" => domainMeasure (ball y d.radius)
local notation "Kdata" => GeometricSpatialOverlapGauge.principalGauge G c o y d
local notation "Kraw" => GeometricPhysicalConnectionOverlap.transition G c o

def restricted : SobolevGroupGauge.Data G bR rR :=
  OpenBallGroupGauge.data G hBR Q.value.val Q.derivative Q.weak_gradient Q.value.property

def pulled : SobolevGroupGauge.Data G y d.radius :=
  let R := ChartSobolevGauge.pull (e).rightWindow hR hrR (restricted G c hBR Q)
  ⟨R.value,R.derivative,R.weak_gradient⟩

omit [IsManifold I (⊤ : ℕ∞) M] in
theorem pulled_value_ae : (pulled G c o y d hBR hrR Q).value.val =ᵐ[μ]
    fun x => Q.value.val (o.rightChart x) := by
  filter_upwards [ChartSobolevGauge.pull_value_ae (e).rightWindow hR hrR (restricted G c hBR Q),
    (NonlinearChartRestriction.quasiFrom (e).rightWindow (NonlinearChartSobolev.image_measure_le (e).rightWindow hR)).ae
      (OpenBallGroupGauge.value_ae G hBR Q.value.val Q.derivative Q.weak_gradient Q.value.property),
    ae_restrict_mem isOpen_ball.measurableSet] with x hp hr hx
  change (pulled G c o y d hBR hrR Q).value.val x=_ at hp
  change (restricted G c hBR Q).value.val (point (e).rightWindow.chart x)=_ at hr
  rw [hp,hr,point_eq _ ((e).rightWindow.patch_source hx)]
  rfl

omit [IsManifold I (⊤ : ℕ∞) M] in
theorem pulled_derivative_ae : (pulled G c o y d hBR hrR Q).derivative =ᵐ[μ]
    fun x => action (fderiv ℝ o.rightChart x) (Q.derivative (o.rightChart x)) := by
  filter_upwards [ChartSobolevGauge.pull_derivative_ae (e).rightWindow hR hrR (restricted G c hBR Q),
    (NonlinearChartRestriction.quasiFrom (e).rightWindow (NonlinearChartSobolev.image_measure_le (e).rightWindow hR)).ae
      (OpenBallGroupGauge.derivative_ae G hBR Q.value.val Q.derivative Q.weak_gradient Q.value.property),
    ae_restrict_mem isOpen_ball.measurableSet] with x hp hr hx
  change (pulled G c o y d hBR hrR Q).derivative x=_ at hp
  change (restricted G c hBR Q).derivative (point (e).rightWindow.chart x)=_ at hr
  rw [hp,hr,point_eq _ ((e).rightWindow.patch_source hx)]
  rfl

def frameInverse : SobolevGroupGauge.Data G y d.radius where
  value := ⟨FixedOrthogonalConjugationInverse.inverseValue (Kdata).value.val,
    OpenInverseGauge.inverse_mem_group G (Kdata).value.val (Kdata).value.property⟩
  derivative := OpenInverseGauge.gradient (Kdata).derivative
  weak_gradient := OpenInverseGauge.weakGradient (Kdata).value.val (Kdata).derivative (Kdata).weak_gradient

theorem frameInverse_value_ae : (frameInverse G c o y d).value.val =ᵐ[μ]
    fun x => MatrixFiber.transpose (Kraw x) := by
  filter_upwards [FixedOrthogonalConjugationInverse.inverseValue_ae (Kdata).value.val,
    GeometricSpatialOverlapGauge.principal_value_ae G c o y d] with x hi hk
  exact hi.trans (congrArg MatrixFiber.transpose hk)

theorem frameInverse_derivative_ae : ∀ᵐ x ∂μ,∀ a : Fin 4,
    (frameInverse G c o y d).derivative x a=
      MatrixFiber.transpose (fderiv ℝ Kraw x (EuclideanSpace.single a 1)) := by
  filter_upwards [OpenInverseGauge.gradient_ae (Kdata).derivative,
    GeometricSpatialOverlapGauge.principal_derivative_ae G c o y d] with x hi hk
  intro a
  exact (hi a).trans (congrArg MatrixFiber.transpose (hk a))

/-- The actual principal transition is Kji: it sends right-frame
matrices to left-frame matrices by Q↦Kji Q Kji-transpose. -/
def conjugated : SobolevGroupGauge.Data G y d.radius :=
  SobolevGroupGauge.Data.compose d.positive
    (SobolevGroupGauge.Data.compose d.positive (Kdata) (pulled G c o y d hBR hrR Q))
    (frameInverse G c o y d)

theorem conjugated_value_ae : (conjugated G c o y d hBR hrR Q).value.val =ᵐ[μ]
    fun x => Kraw x*Q.value.val (o.rightChart x)*MatrixFiber.transpose (Kraw x) := by
  filter_upwards [SobolevGroupGauge.Data.compose_value_ae d.positive
      (SobolevGroupGauge.Data.compose d.positive (Kdata) (pulled G c o y d hBR hrR Q)) (frameInverse G c o y d),
    SobolevGroupGauge.Data.compose_value_ae d.positive (Kdata) (pulled G c o y d hBR hrR Q),
    GeometricSpatialOverlapGauge.principal_value_ae G c o y d,
    pulled_value_ae G c o y d hBR hrR Q,frameInverse_value_ae G c o y d] with x ho hi hk hq ht
  exact ho.trans (by rw [hi,hk,hq,ht])

theorem conjugated_derivative_ae : ∀ᵐ x ∂μ,∀ a : Fin 4,
    (conjugated G c o y d hBR hrR Q).derivative x a=
      fderiv ℝ Kraw x (EuclideanSpace.single a 1)*Q.value.val (o.rightChart x)*MatrixFiber.transpose (Kraw x)+
      Kraw x*action (fderiv ℝ o.rightChart x) (Q.derivative (o.rightChart x)) a*MatrixFiber.transpose (Kraw x)+
      Kraw x*Q.value.val (o.rightChart x)*MatrixFiber.transpose (fderiv ℝ Kraw x (EuclideanSpace.single a 1)) := by
  filter_upwards [SobolevGroupGauge.Data.compose_derivative_ae d.positive
      (SobolevGroupGauge.Data.compose d.positive (Kdata) (pulled G c o y d hBR hrR Q)) (frameInverse G c o y d),
    SobolevGroupGauge.Data.compose_derivative_ae d.positive (Kdata) (pulled G c o y d hBR hrR Q),
    SobolevGroupGauge.Data.compose_value_ae d.positive (Kdata) (pulled G c o y d hBR hrR Q),
    GeometricSpatialOverlapGauge.principal_value_ae G c o y d,
    GeometricSpatialOverlapGauge.principal_derivative_ae G c o y d,
    pulled_value_ae G c o y d hBR hrR Q,pulled_derivative_ae G c o y d hBR hrR Q,
    frameInverse_value_ae G c o y d,frameInverse_derivative_ae G c o y d] with x ho hi hv hk hdk hq hdq ht hdt
  intro a
  exact (ho a).trans (by rw [hi a,hv,hk,hdk a,hq,hdq,ht,hdt a];noncomm_ring)

theorem conjugated_group : ∀ᵐ x ∂μ,(conjugated G c o y d hBR hrR Q).value.val x∈G.carrier :=
  (conjugated G c o y d hBR hrR Q).value.property

theorem conjugated_weak_gradient : WeakGradient (ball y d.radius)
    (conjugated G c o y d hBR hrR Q).value.val (conjugated G c o y d hBR hrR Q).derivative :=
  (conjugated G c o y d hBR hrR Q).weak_gradient

/-- The literal principal/chart transport, not just its chosen L2
representative, has the constructed native L2 weak derivative. -/
theorem raw_weak_gradient : WeakGradient (ball y d.radius)
    (fun x => Kraw x*Q.value.val (o.rightChart x)*MatrixFiber.transpose (Kraw x))
    (conjugated G c o y d hBR hrR Q).derivative :=
  SmoothWeakGradient.weakGradient_congr (conjugated G c o y d hBR hrR Q).weak_gradient
    (conjugated_value_ae G c o y d hBR hrR Q) (EventuallyEq.refl _ _)

end
end YangMillsUniqueness.Geometry.PrincipalSobolevGaugeChartTransport
