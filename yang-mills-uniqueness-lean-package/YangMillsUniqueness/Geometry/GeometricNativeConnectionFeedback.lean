import YangMillsUniqueness.Geometry.GeometricNativeCurvatureCoveredTime
import YangMillsUniqueness.Geometry.GeometricCoupledValueErrorTime

/-! Actual external connection-coefficient feedback on the SAME full
native curvature cover. All inverse weights, true overlap sources and
weighted critical coefficient integrals are retained. -/
namespace YangMillsUniqueness.Geometry.GeometricNativeConnectionFeedback
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞)≤4) := ⟨by norm_num⟩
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
  {q : M} (D : GeometricFiniteTemporalCutoffCover.PointData G c u v hT cap q)
local notation "J" => GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV
local notation "selected" => GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV
local notation "flow" => GeometricSelectedCompactOverlap.flow G c u v
local notation "OF" => GeometricPointDataWeightedEnergy.orbits G c u v orbitU orbitV
local notation "C" => GeometricNativeCurvatureCoveredEnergy.constant G c u v hT cap hcap orbitU orbitV D
local notation "Esel" => GeometricFiniteHodgeEnergy.selectedEnergy G c u v hT cap orbitU orbitV hcap
local notation "err" => GeometricNativeCurvatureCoveredEnergy.error G c u v hT cap hcap orbitU orbitV D
local notation "nativeE" => GeometricNativeCurvatureCoveredTime.nativeEnergy G c u v hT cap D

variable (iX : Index G c) {bX : Domain} {rX : ℝ}
  (hBX : ball bX rX⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) iX).U)
  {PX : DiscreteRelativeGenerator.Node G bX rX}
  (OX : GeometricBallTemporalCoulomb.Output G c iX hBX v hT PX)
  (hrX : 0<rX) (wX : C2ChartCoefficients.Window2)
  (hSmoothX : ContDiffOn ℝ (⊤ : ℕ∞) wX.chart wX.chart.source) (hwX : wX.toWindow.image⊆ball bX rX)
local notation "hpX" => GeometricCoupledValueErrorTime.positiveD G c flow OF iX hBX

def coefficient (t : ℝ) : ℝ := GeometricChartConnectionCurvatureError.coefficient OX hpX hrX wX hSmoothX hwX t
local notation "cX" => coefficient G c u v hT orbitU orbitV iX hBX OX hrX wX hSmoothX hwX

theorem coefficient_nonneg (t : ℝ) : 0≤cX t :=
  GeometricChartConnectionCurvatureError.coefficient_nonneg OX hpX hrX wX hSmoothX hwX t

theorem coefficient_integrable : IntegrableOn cX (Icc 0 T) volume :=
  (GeometricCurvatureCriticalTime.energy_integrable G c u v hT orbitU orbitV true iX hBX
    OX hpX hrX wX hSmoothX hwX).const_mul _

variable (j : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)
local notation "intersection" => GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV D j
local notation "pieceErr" => GeometricNativeCurvatureCoveredEnergy.pieceError G c u v hT cap hcap orbitU orbitV D j

def weightedPieceError (t : ℝ) : ℝ := cX t*pieceErr t

def weightedError (t : ℝ) : ℝ := cX t*err t

theorem weightedError_eq_sum (t : ℝ) :
    weightedError G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX t=
      ∑ k : J,weightedPieceError G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX k t := by
  exact Finset.mul_sum _ _ _

theorem weightedError_nonneg (t : ℝ) :
    0≤weightedError G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX t :=
  mul_nonneg (coefficient_nonneg G c u v hT orbitU orbitV iX hBX OX hrX wX hSmoothX hwX t)
    (GeometricNativeCurvatureCoveredEnergy.error_nonneg G c u v hT cap hcap orbitU orbitV D t)

variable (hne : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV D j).Nonempty)
local notation "o" => GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV D j hne
local notation "hwL" => GeometricNativeOverlapWindow.left_image_subset G c u v hT cap hcap orbitU orbitV D j hne
local notation "hwR" => GeometricNativeOverlapWindow.right_image_subset G c u v hT cap hcap orbitU orbitV D j hne
local notation "UL" => GeometricPointDataWeightedEnergy.outputs G c u v hT cap (selected j)
local notation "UR" => GeometricPointDataWeightedEnergy.outputs G c u v hT cap D
local notation "iw" => GeometricNativeCurvatureCoveredEnergy.inverseWeight G c u v hT cap hcap orbitU orbitV D j hne
def overlapError (t : ℝ) : ℝ := GeometricCoupledValueErrorTime.coupledValueError G c o (selected j).ball.inside D.ball.inside
  hwL hwR flow UL UR OF (selected j).ball.positive iX hBX OX hrX wX hSmoothX hwX t
local notation "ce" => overlapError G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX j hne

def overlapCoefficient (t : ℝ) : ℝ := GeometricCoupledValueErrorTime.coupledCoefficient G c o (selected j).ball.inside hwL
  flow UL OF (selected j).ball.positive iX hBX OX hrX wX hSmoothX hwX t
local notation "cc" => overlapCoefficient G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX j hne

def nativeSource (t : ℝ) : ℝ := GeometricOpenOverlapTime.source G c o
  (selected j).ball.inside D.ball.inside flow UL UR t
local notation "P" => nativeSource G c u v hT cap hcap orbitU orbitV D j hne

theorem weightedPieceError_eq (t : ℝ) :
    weightedPieceError G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX j t=iw*ce t := by
  unfold weightedPieceError GeometricNativeCurvatureCoveredEnergy.pieceError
  rw [dite_eq_left hne]
  change cX t*(iw*GeometricNativeCurvatureCoveredEnergy.overlapError G c u v hT cap hcap orbitU orbitV D j hne t)=
    iw*(cX t*GeometricNativeCurvatureCoveredEnergy.overlapError G c u v hT cap hcap orbitU orbitV D j hne t)
  ring

def overlapBudget (t : ℝ) : ℝ := 64*iw*(∫ s in Icc 0 t,P s)*(∫ s in Icc 0 t,s*cc s)

def pieceBudget (t : ℝ) : ℝ := if h : (intersection).Nonempty then
  overlapBudget G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX j h t else 0

variable (hJoint : UniformParentJointSourceRealization.Joint G c u v orbitU orbitV)

include hJoint in
theorem weightedPieceError_integrable {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    IntegrableOn (weightedPieceError G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX j)
      (Icc 0 t) volume := by
  by_cases h : (intersection).Nonempty
  · have hi := GeometricCoupledValueErrorTime.coupledValueError_integrable G c
      (GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV D j h)
      (selected j).ball.inside D.ball.inside
      (GeometricNativeOverlapWindow.left_image_subset G c u v hT cap hcap orbitU orbitV D j h)
      (GeometricNativeOverlapWindow.right_image_subset G c u v hT cap hcap orbitU orbitV D j h)
      flow UL UR OF (selected j).ball.positive hJoint iX hBX OX hrX wX hSmoothX hwX hτ0 hτT ht
    apply (hi.const_mul (GeometricNativeCurvatureCoveredEnergy.inverseWeight G c u v hT cap hcap orbitU orbitV D j h)).congr
    exact Eventually.of_forall (fun s => (weightedPieceError_eq G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX j h s).symm)
  · have he : weightedPieceError G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX j=(fun _ : ℝ=>0) := by
      funext s
      simp only [weightedPieceError,GeometricNativeCurvatureCoveredEnergy.pieceError,dite_eq_right h,mul_zero]
    rw [he]
    exact integrable_zero _ _ _

include hJoint in
theorem weightedPieceError_integral_le {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    (∫ s in Icc 0 t,weightedPieceError G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX j s)≤
      pieceBudget G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX j t := by
  by_cases h : (intersection).Nonempty
  · have he := GeometricCoupledValueErrorTime.coupledValueError_integral_le G c
      (GeometricNativeOverlapWindow.overlap G c u v hT cap hcap orbitU orbitV D j h)
      (selected j).ball.inside D.ball.inside
      (GeometricNativeOverlapWindow.left_image_subset G c u v hT cap hcap orbitU orbitV D j h)
      (GeometricNativeOverlapWindow.right_image_subset G c u v hT cap hcap orbitU orbitV D j h)
      flow UL UR OF (selected j).ball.positive hJoint iX hBX OX hrX wX hSmoothX hwX hτ0 hτT ht
    simp only [pieceBudget,dite_eq_left h]
    simp_rw [weightedPieceError_eq G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX j h]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left he
      (GeometricNativeCurvatureCoveredEnergy.inverseWeight_nonneg G c u v hT cap hcap orbitU orbitV D j h)).trans_eq
        (by dsimp only [overlapBudget,nativeSource,overlapCoefficient];ring)
  · simp only [weightedPieceError,GeometricNativeCurvatureCoveredEnergy.pieceError,pieceBudget,dite_eq_right h,mul_zero,integral_zero,le_refl]

def budget (t : ℝ) : ℝ := ∑ k : J,pieceBudget G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX k t

include hJoint in
theorem weightedError_integrable {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    IntegrableOn (weightedError G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX)
      (Icc 0 t) volume := by
  have hi := integrable_finsetSum Finset.univ (fun k (_ : k∈Finset.univ) =>
    weightedPieceError_integrable G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX k hJoint hτ0 hτT ht)
  apply hi.congr
  exact Eventually.of_forall (fun s => (weightedError_eq_sum G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX s).symm)

include hJoint in
theorem weightedError_integral_le {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    (∫ s in Icc 0 t,weightedError G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX s)≤
      budget G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX t := by
  simp_rw [weightedError_eq_sum G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX]
  rw [integral_finsetSum Finset.univ (fun k _ =>
    weightedPieceError_integrable G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX k hJoint hτ0 hτT ht)]
  exact Finset.sum_le_sum (fun k (_ : k∈Finset.univ) =>
    weightedPieceError_integral_le G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX k hJoint hτ0 hτT ht)

include hJoint in
theorem budget_nonneg {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    0≤budget G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX t := by
  have hn : 0≤∫ s in Icc 0 t,weightedError G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX s :=
    integral_nonneg (fun s => weightedError_nonneg G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX s)
  exact hn.trans (weightedError_integral_le G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX hJoint hτ0 hτT ht)

theorem weighted_nativeEnergy_le {t : ℝ} (ht : t∈Icc 0 T) :
    cX t*nativeE t≤C*(cX t*Esel t)+
      weightedError G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX t := by
  have he := mul_le_mul_of_nonneg_left
    (GeometricNativeCurvatureCoveredTime.nativeEnergy_le G c u v hT cap hcap orbitU orbitV D ht)
    (coefficient_nonneg G c u v hT orbitU orbitV iX hBX OX hrX wX hSmoothX hwX t)
  exact he.trans_eq (by dsimp only [weightedError];ring)

theorem weighted_nativeEnergy_integrable : IntegrableOn (fun t=>cX t*nativeE t) (Icc 0 T) volume :=
  (coefficient_integrable G c u v hT orbitU orbitV iX hBX OX hrX wX hSmoothX hwX).mul_continuousOn
    (GeometricNativeCurvatureCoveredTime.nativeEnergy_continuous G c u v hT cap D).continuousOn isCompact_Icc

theorem weighted_selectedEnergy_integrable : IntegrableOn (fun t=>cX t*Esel t) (Icc 0 T) volume :=
  (coefficient_integrable G c u v hT orbitU orbitV iX hBX OX hrX wX hSmoothX hwX).mul_continuousOn
    (GeometricFiniteHodgeEnergy.energy_continuous G c u v hT cap (Subtype.val : J→M) selected).continuousOn isCompact_Icc

include hJoint in
theorem weighted_nativeEnergy_integral_le {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    (∫ s in Icc 0 t,cX s*nativeE s)≤C*(∫ s in Icc 0 t,cX s*Esel s)+
      budget G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX t := by
  have hsub : Icc (0 : ℝ) t⊆Icc 0 T := fun _ hs=>⟨hs.1,hs.2.trans (ht.2.trans hτT.le)⟩
  have hN := (weighted_nativeEnergy_integrable G c u v hT cap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX).mono_set hsub
  have hE := (weighted_selectedEnergy_integrable G c u v hT cap hcap orbitU orbitV iX hBX OX hrX wX hSmoothX hwX).mono_set hsub
  have hR := weightedError_integrable G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX hJoint hτ0 hτT ht
  have he := integral_mono_ae hN ((hE.const_mul C).add hR) (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact weighted_nativeEnergy_le G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX (hsub hs))
  change (∫ s in Icc 0 t,cX s*nativeE s)≤(∫ s in Icc 0 t,C*(cX s*Esel s)+
    weightedError G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX s) at he
  rw [integral_add (hE.const_mul C) hR,integral_const_mul] at he
  exact he.trans (add_le_add_right
    (weightedError_integral_le G c u v hT cap hcap orbitU orbitV D iX hBX OX hrX wX hSmoothX hwX hJoint hτ0 hτT ht) _)

end
end YangMillsUniqueness.Geometry.GeometricNativeConnectionFeedback
