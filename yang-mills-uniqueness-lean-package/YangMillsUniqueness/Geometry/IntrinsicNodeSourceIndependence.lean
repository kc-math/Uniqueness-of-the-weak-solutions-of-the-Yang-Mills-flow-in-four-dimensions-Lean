import YangMillsUniqueness.Geometry.IntrinsicFourTensorEnergyTransport

/-! The actual weak intrinsic derivatives of one node do not depend on
the retained smooth proper source witness. The proof uses uniqueness of
actual weak derivatives, rather than any source-compatibility premise. -/
namespace YangMillsUniqueness.Geometry.IntrinsicNodeSourceIndependence
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric
open NodeIntrinsicCurvatureDerivative
open scoped Bundle ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (x : Domain) (s : ℝ) : IsFiniteMeasure (domainMeasure (ball x s)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

section Witnesses
variable {rank : ℕ} {b : Domain} {r : ℝ} {G : ClosedMatrixGroup rank}
  (P : DiscreteRelativeGenerator.Node G b r)
  (R₁ R₂ : SobolevGroupGauge.Data G b r) (B₁ B₂ : MatrixConnection rank)
  (hB₁ : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => B₁ x i))
  (hB₂ : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => B₂ x i))
  (hSource₁ : R₁.gauged P.physical=SmoothConnectionGauge.valueLp b r B₁ hB₁)
  (hSource₂ : R₂.gauged P.physical=SmoothConnectionGauge.valueLp b r B₂ hB₂)
  (hr : 0<r)
local notation "μ" => domainMeasure (ball b r)
include hSource₁ hSource₂ hr

theorem covariant_eq (i j : Fin 4) :
    NodeSmoothOrbitCurvatureRegularity.covariant P R₁ B₁ hB₁ i j=
      NodeSmoothOrbitCurvatureRegularity.covariant P R₂ B₂ hB₂ i j :=
  GeometricRelativeDerivativeNativeTransport.covariant_unique isOpen_ball P.connection.two
    (fun x => P.connection.curvature x i j) _ _
    (NodeSmoothOrbitCurvatureRegularity.hasCovariantGradient P R₁ B₁ hB₁ hSource₁ hr i j)
    (NodeSmoothOrbitCurvatureRegularity.hasCovariantGradient P R₂ B₂ hB₂ hSource₂ hr i j)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p) (hBU : ball b r⊆s.U)

theorem firstMetric_eq (i j k : Fin 4) :
    firstMetric s hBU P R₁ B₁ hB₁ i j k=firstMetric s hBU P R₂ B₂ hB₂ i j k := by
  unfold firstMetric NodeHigherCovariantCurvatureRegularity.first
  rw [covariant_eq P R₁ R₂ B₁ B₂ hB₁ hB₂ hSource₁ hSource₂ hr i j]

theorem firstGaugeCovariant_eq (i j k : Fin 4) :
    firstGaugeCovariant s hBU P R₁ B₁ hB₁ i j k=
      firstGaugeCovariant s hBU P R₂ B₂ hB₂ i j k := by
  have hc := firstMetric_hasCovariantGradient s hBU P R₂ B₂ hB₂ hSource₂ hr i j k
  rw [←firstMetric_eq P R₁ R₂ B₁ B₂ hB₁ hB₂ hSource₁ hSource₂ hr s hBU i j k] at hc
  exact GeometricRelativeDerivativeNativeTransport.covariant_unique isOpen_ball P.connection.two _ _ _
    (firstMetric_hasCovariantGradient s hBU P R₁ B₁ hB₁ hSource₁ hr i j k) hc

theorem firstMetricFour_eq (i j k : Fin 4) :
    firstMetricFour s hBU P R₁ B₁ hB₁ hSource₁ hr i j k=
      firstMetricFour s hBU P R₂ B₂ hB₂ hSource₂ hr i j k := by
  apply Lp.ext
  filter_upwards [firstMetricFour_ae s hBU P R₁ B₁ hB₁ hSource₁ hr i j k,
    firstMetricFour_ae s hBU P R₂ B₂ hB₂ hSource₂ hr i j k] with x h₁ h₂
  exact h₁.trans ((congrArg (fun F : Lp (MatrixFiber rank) 2 μ => F x)
    (firstMetric_eq P R₁ R₂ B₁ B₂ hB₁ hB₂ hSource₁ hSource₂ hr s hBU i j k)).trans h₂.symm)

theorem firstGradient_eq (i j k : Fin 4) :
    firstGradient s hBU P R₁ B₁ hB₁ hSource₁ hr i j k=
      firstGradient s hBU P R₂ B₂ hB₂ hSource₂ hr i j k := by
  have hw := firstGradient_weak s hBU P R₂ B₂ hB₂ hSource₂ hr i j k
  rw [←firstMetric_eq P R₁ R₂ B₁ B₂ hB₁ hB₂ hSource₁ hSource₂ hr s hBU i j k] at hw
  exact LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball _ _ _
    (firstGradient_weak s hBU P R₁ B₁ hB₁ hSource₁ hr i j k) hw

theorem secondCorrection_eq (i j k : Fin 4) :
    secondCorrection s hBU P R₁ B₁ hB₁ i j k=secondCorrection s hBU P R₂ B₂ hB₂ i j k := by
  unfold secondCorrection
  simp_rw [firstMetric_eq P R₁ R₂ B₁ B₂ hB₁ hB₂ hSource₁ hSource₂ hr s hBU]

theorem secondMetric_eq (i j k : Fin 4) :
    secondMetric s hBU P R₁ B₁ hB₁ i j k=secondMetric s hBU P R₂ B₂ hB₂ i j k := by
  unfold secondMetric
  rw [firstGaugeCovariant_eq P R₁ R₂ B₁ B₂ hB₁ hB₂ hSource₁ hSource₂ hr s hBU,
    secondCorrection_eq P R₁ R₂ B₁ B₂ hB₁ hB₂ hSource₁ hSource₂ hr s hBU]
end Witnesses

section Scalar
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M}
open IntrinsicThreeTensorChartTransport MetricChristoffelCurvature

def firstSourceDensity (B : MatrixConnection rank) (x : Domain) : ℝ :=
  threeContraction ((metric p x)⁻¹) (derivativeCurvature (metric p) B x)
    (derivativeCurvature (metric p) B x)

variable {b : Domain} {r : ℝ} {G : ClosedMatrixGroup rank}
  (s : IntrinsicMetricPatch.Patch p) (hBU : ball b r⊆s.U)
  (P : DiscreteRelativeGenerator.Node G b r)
  (R₁ R₂ : SobolevGroupGauge.Data G b r) (B₁ B₂ : MatrixConnection rank)
  (hB₁ : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => B₁ x i))
  (hB₂ : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => B₂ x i))
  (hSource₁ : R₁.gauged P.physical=SmoothConnectionGauge.valueLp b r B₁ hB₁)
  (hSource₂ : R₂.gauged P.physical=SmoothConnectionGauge.valueLp b r B₂ hB₂)
  (hr : 0<r)
local notation "μ" => domainMeasure (ball b r)

def nodeFirstDensity (x : Domain) : ℝ := threeContraction ((metric p x)⁻¹)
  (fun k i j => firstMetric s hBU P R₁ B₁ hB₁ i j k x)
  (fun k i j => firstMetric s hBU P R₁ B₁ hB₁ i j k x)

include hSource₁ hr in
theorem nodeFirstDensity_source_ae : nodeFirstDensity s hBU P R₁ B₁ hB₁ =ᵐ[μ]
    firstSourceDensity (p := p) B₁ := by
  filter_upwards [ae_all_iff.mpr (fun k : Fin 4 => ae_all_iff.mpr (fun i : Fin 4 =>
    ae_all_iff.mpr (fun j : Fin 4 => firstMetric_source_ae s hBU P R₁ B₁ hB₁ hSource₁ hr i j k))),
    NodeHigherCovariantCurvatureRegularity.effective_orthogonal P R₁] with x hc hQ
  have he : (fun k i j => firstMetric s hBU P R₁ B₁ hB₁ i j k x)=fun k i j =>
      CoulombNodeRotation.conjugationL (NodeHigherCovariantCurvatureRegularity.effective P R₁ x)
        (derivativeCurvature (metric p) B₁ x k i j) :=
    funext (fun k => funext (fun i => funext (fun j => hc k i j)))
  change threeContraction ((metric p x)⁻¹) _ _=_
  rw [he,threeContraction_conjugate _ _ hQ]
  rfl

include hSource₁ hSource₂ hr in
theorem nodeFirstDensity_eq : nodeFirstDensity s hBU P R₁ B₁ hB₁=nodeFirstDensity s hBU P R₂ B₂ hB₂ := by
  unfold nodeFirstDensity
  simp_rw [firstMetric_eq P R₁ R₂ B₁ B₂ hB₁ hB₂ hSource₁ hSource₂ hr s hBU]

include hSource₁ hSource₂ hr in
theorem firstSourceDensity_ae (s : IntrinsicMetricPatch.Patch p) (hBU : ball b r⊆s.U) :
    firstSourceDensity (p := p) B₁ =ᵐ[μ] firstSourceDensity (p := p) B₂ := by
  have h₁ := nodeFirstDensity_source_ae s hBU P R₁ B₁ hB₁ hSource₁ hr
  have h₂ := nodeFirstDensity_source_ae s hBU P R₂ B₂ hB₂ hSource₂ hr
  rw [←nodeFirstDensity_eq s hBU P R₁ R₂ B₁ B₂ hB₁ hB₂ hSource₁ hSource₂ hr] at h₂
  exact h₁.symm.trans h₂

include hSource₁ hSource₂ hr in
theorem nativeSecondEnergy_eq :
    IntrinsicFourTensorEnergyTransport.nativeEnergy p s hBU P R₁ B₁ hB₁=
      IntrinsicFourTensorEnergyTransport.nativeEnergy p s hBU P R₂ B₂ hB₂ := by
  unfold IntrinsicFourTensorEnergyTransport.nativeEnergy
  simp_rw [secondMetric_eq P R₁ R₂ B₁ B₂ hB₁ hB₂ hSource₁ hSource₂ hr s hBU]

include hSource₁ hSource₂ hr in
theorem secondSourceDensity_ae (s : IntrinsicMetricPatch.Patch p) (hBU : ball b r⊆s.U) :
    IntrinsicFourTensorEnergy.sourceDensity (p := p) B₁ =ᵐ[μ]
    IntrinsicFourTensorEnergy.sourceDensity (p := p) B₂ := by
  have h₁ := IntrinsicFourTensorEnergyTransport.nativeEnergy_source_ae p s hBU P R₁ B₁ hB₁ hSource₁ hr
  have h₂ := IntrinsicFourTensorEnergyTransport.nativeEnergy_source_ae p s hBU P R₂ B₂ hB₂ hSource₂ hr
  rw [←nativeSecondEnergy_eq s hBU P R₁ R₂ B₁ B₂ hB₁ hB₂ hSource₁ hSource₂ hr] at h₂
  exact h₁.symm.trans h₂

theorem threeContraction_continuousOn {U : Set Domain}
    (g : Domain → Matrix (Fin 4) (Fin 4) ℝ)
    (C D : Domain → Fin 4 → Fin 4 → Fin 4 → MatrixFiber rank)
    (hg : ∀ i j,ContinuousOn (fun x => g x i j) U)
    (hC : ∀ k i j,ContinuousOn (fun x => C x k i j) U)
    (hD : ∀ k i j,ContinuousOn (fun x => D x k i j) U) :
    ContinuousOn (fun x => threeContraction (g x) (C x) (D x)) U := by
  unfold threeContraction
  apply continuousOn_finsetSum
  intro k _
  apply continuousOn_finsetSum
  intro l _
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro a _
  apply continuousOn_finsetSum
  intro j _
  apply continuousOn_finsetSum
  intro d _
  exact (((hg k l).mul (hg i a)).mul (hg j d)).mul ((hC k i j).inner (hD l a d))

theorem firstSourceDensity_continuousOn (B : MatrixConnection rank)
    (hB : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i)) :
    ContinuousOn (firstSourceDensity (p := p) B) (chartAt Domain p).target :=
  threeContraction_continuousOn _ _ _
    (fun i j => continuousOn_pi.mp (continuousOn_pi.mp
      (IntrinsicMetricPatch.Patch.inverse_continuousOn (p := p)) i) j)
    (fun k i j => (sourceFirst_smooth (p := p) B hB i j k).continuousOn)
    (fun k i j => (sourceFirst_smooth (p := p) B hB i j k).continuousOn)

theorem secondSourceDensity_continuousOn (B : MatrixConnection rank)
    (hB : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i)) :
    ContinuousOn (IntrinsicFourTensorEnergy.sourceDensity (p := p) B) (chartAt Domain p).target := by
  have hg (i j : Fin 4) : ContinuousOn (fun x => (metric p x)⁻¹ i j) (chartAt Domain p).target :=
    continuousOn_pi.mp (continuousOn_pi.mp (IntrinsicMetricPatch.Patch.inverse_continuousOn (p := p)) i) j
  unfold IntrinsicFourTensorEnergy.sourceDensity IntrinsicFourTensorEnergy.fourContraction
  apply continuousOn_finsetSum
  intro n _
  apply continuousOn_finsetSum
  intro m _
  exact (hg n m).mul (threeContraction_continuousOn _ _ _ hg
    (fun k i j => (sourceSecond_smooth (p := p) B hB i j k n).continuousOn)
    (fun k i j => (sourceSecond_smooth (p := p) B hB i j k m).continuousOn))

include hSource₁ hSource₂ hr in
theorem firstSourceDensity_eqOn (s : IntrinsicMetricPatch.Patch p) (hBU : ball b r⊆s.U) :
    EqOn (firstSourceDensity (p := p) B₁) (firstSourceDensity (p := p) B₂) (ball b r) :=
  Measure.eqOn_open_of_ae_eq
    (firstSourceDensity_ae P R₁ R₂ B₁ B₂ hB₁ hB₂ hSource₁ hSource₂ hr s hBU) isOpen_ball
    ((firstSourceDensity_continuousOn B₁ hB₁).mono (fun _ hx => s.patch_target (hBU hx)))
    ((firstSourceDensity_continuousOn B₂ hB₂).mono (fun _ hx => s.patch_target (hBU hx)))

include hSource₁ hSource₂ hr in
theorem secondSourceDensity_eqOn (s : IntrinsicMetricPatch.Patch p) (hBU : ball b r⊆s.U) :
    EqOn (IntrinsicFourTensorEnergy.sourceDensity (p := p) B₁)
      (IntrinsicFourTensorEnergy.sourceDensity (p := p) B₂) (ball b r) :=
  Measure.eqOn_open_of_ae_eq
    (secondSourceDensity_ae P R₁ R₂ B₁ B₂ hB₁ hB₂ hSource₁ hSource₂ hr s hBU) isOpen_ball
    ((secondSourceDensity_continuousOn B₁ hB₁).mono (fun _ hx => s.patch_target (hBU hx)))
    ((secondSourceDensity_continuousOn B₂ hB₂).mono (fun _ hx => s.patch_target (hBU hx)))
end Scalar

end
end YangMillsUniqueness.Geometry.IntrinsicNodeSourceIndependence
