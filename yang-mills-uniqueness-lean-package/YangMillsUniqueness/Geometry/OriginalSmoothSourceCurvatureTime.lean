import YangMillsUniqueness.Geometry.OriginalSmoothSourceConnection
import YangMillsUniqueness.Geometry.OriginalSmoothSourceVelocity
import YangMillsUniqueness.Geometry.CompactLocalCurvatureTime
import YangMillsUniqueness.Geometry.CocycleIntrinsicTwoFormTimeDerivative

/-! Strong intrinsic curvature-time differentiation for the SAME given
original smooth principal source and its derived actual velocity test.
No Model, source equation or curvature-derivative identity is an input. -/
namespace YangMillsUniqueness.Geometry.OriginalSmoothSourceCurvatureTime
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
variable {rank : ℕ} {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {J : Set ℝ} (s : OriginalPrincipalSmoothSourceDifference.Data G c J) (hJ : IsOpen J)
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "Index" => CocycleWeakFlowSetting.Index G c
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := AmbientFiber)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local notation "V" => GlobalSmoothSourceLocalization.domain G c
local notation "B" => OriginalSmoothSourceConnection.localPotential G c s
local notation "A" => OriginalSmoothSourceConnection.connection G c s hJ
local notation "P" => OriginalSmoothSourceVelocity.test G c s hJ

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
/-- The SAME genuine global velocity test has the literal full source
joint time derivative in the actual canonical principal/chart frame. -/
theorem velocity_coefficients (i : Index) {t : ℝ} (ht : t∈J) {y : Domain}
    (hy : y∈V i) (n : Fin 4) :
    BundleOneFormCoordinates.coefficients (frames i) (centers i) (P t).oneForm y n=
      JointSmoothCurvatureTimeVariation.velocity (B i) t y n := by
  exact OriginalSmoothSourceVelocity.test_coefficients_eq G c s hJ ht
    (CocycleCanonicalFrames.frameIndex G c i) (centers i) hy n

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
/-- Spatial derivatives agree by a genuine open-neighborhood equality,
so no desired covariant or curvature derivative equation is supplied. -/
theorem velocity_coefficients_fderiv (i : Index) {t : ℝ} (ht : t∈J) {y : Domain}
    (hy : y∈V i) (n : Fin 4) (w : Domain) :
    fderiv ℝ (fun z=>BundleOneFormCoordinates.coefficients (frames i) (centers i) (P t).oneForm z n) y w=
      fderiv ℝ (fun z=>JointSmoothCurvatureTimeVariation.velocity (B i) t z n) y w := by
  have he : (fun z=>BundleOneFormCoordinates.coefficients (frames i) (centers i) (P t).oneForm z n)=ᶠ[𝓝 y]
      fun z=>JointSmoothCurvatureTimeVariation.velocity (B i) t z n := by
    filter_upwards [(GlobalSmoothSourceLocalization.domain_open G c i).mem_nhds hy] with z hz
    exact velocity_coefficients G c s hJ i ht hz n
  exact congrArg (fun L : Domain→L[ℝ] MatrixFiber rank=>L w) (he.fderiv_eq (𝕜 := ℝ))

/-- The ACTUAL intrinsic covariant derivative of the derived velocity test
has the literal SAME source-curvature time-variation representative. -/
theorem native_derivative_ae (i : Index) {t : ℝ} (ht : t∈J) :
    CocycleIntrinsicTwoFormL2Space.localValue G c i
      ((setting G c).covariantTestDerivative (A t) (P t))=ᵐ[domainMeasure (patches i).U]
      CompactLocalCurvatureTime.velocityField (B i) t := by
  filter_upwards [CocycleWeakFlowSetting.covariantTestDerivative_formula G c (A t) (P t) i,
    OriginalSmoothSourceConnection.native_connection_ae G c s hJ i ht,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y hD hA hy
  have hyV := GlobalSmoothSourceLocalization.compact_within G c i ((patches i).patch_compact hy)
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro k
  change CocycleIntrinsicTwoFormL2Space.localValue G c i
    (CocycleWeakFlowSetting.covariantTestDerivative G c (A t) (P t)) y j k=_
  rw [hD j k,velocity_coefficients_fderiv G c s hJ i ht hyV,
    velocity_coefficients_fderiv G c s hJ i ht hyV,hA,
    velocity_coefficients G c s hJ i ht hyV,velocity_coefficients G c s hJ i ht hyV]
  simp only [CompactLocalCurvatureTime.velocityField,PiLp.toLp_apply,
    JointSmoothCurvatureTimeVariation.curvatureVelocity,CoordinateCovariant.derivative,
    SmoothConnectionGauge.valueField]
  abel

/-- The actual compact-patch native derivative class, constructed from
joint smoothness and compactness rather than a supplied L2 bound. -/
def nativeDerivative (i : Index) {t : ℝ} (ht : t∈J) :
    Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (patches i).U) :=
  CompactLocalCurvatureTime.derivativeClass hJ (GlobalSmoothSourceLocalization.domain_open G c i)
    (B i) (OriginalSmoothSourceConnection.localPotential_joint G c s i)
    (patches i).compact (patches i).patch_compact (GlobalSmoothSourceLocalization.compact_within G c i) ht

/-- Both already constructed genuine L2 classes coincide, with every
ordered component retained. -/
theorem native_derivative_eq (i : Index) {t : ℝ} (ht : t∈J) :
    CocycleIntrinsicTwoFormL2Space.localValue G c i
      ((setting G c).covariantTestDerivative (A t) (P t))=nativeDerivative G c s hJ i ht :=
  Lp.ext ((native_derivative_ae G c s hJ i ht).trans
    (CompactLocalCurvatureTime.derivativeClass_ae hJ (GlobalSmoothSourceLocalization.domain_open G c i)
      (B i) (OriginalSmoothSourceConnection.localPotential_joint G c s i)
      (patches i).compact (patches i).patch_compact (GlobalSmoothSourceLocalization.compact_within G c i) ht).symm)

/-- A zero extension is only a choice of the local path off J. -/
def nativePath (i : Index) : ℝ→Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (patches i).U) :=
  CompactLocalCurvatureTime.path (GlobalSmoothSourceLocalization.domain_open G c i)
    (B i) (OriginalSmoothSourceConnection.localPotential_joint G c s i)
    (patches i).open_patch (patches i).compact (patches i).patch_compact
    (GlobalSmoothSourceLocalization.compact_within G c i)

/-- Exact positive-time identification with the SAME global source curvature. -/
theorem native_path_eq (i : Index) {t : ℝ} (ht : t∈J) :
    CocycleIntrinsicTwoFormL2Space.localValue G c i ((setting G c).curvature (A t))=nativePath G c s i t :=
  Lp.ext ((OriginalSmoothSourceConnection.native_curvature_ae G c s hJ i ht).trans
    (CompactLocalCurvatureTime.path_ae (GlobalSmoothSourceLocalization.domain_open G c i)
      (B i) (OriginalSmoothSourceConnection.localPotential_joint G c s i)
      (patches i).open_patch (patches i).compact (patches i).patch_compact
      (GlobalSmoothSourceLocalization.compact_within G c i) ht).symm)

/-- Genuine native strong L2 time derivative, for the SAME original source
and SAME actual covariant test derivative. -/
theorem native_hasDerivAt (i : Index) {t : ℝ} (ht : t∈J) :
    HasDerivAt (fun τ=>CocycleIntrinsicTwoFormL2Space.localValue G c i ((setting G c).curvature (A τ)))
      (CocycleIntrinsicTwoFormL2Space.localValue G c i
        ((setting G c).covariantTestDerivative (A t) (P t))) t := by
  have h := CompactLocalCurvatureTime.hasDerivAt hJ (GlobalSmoothSourceLocalization.domain_open G c i)
    (B i) (OriginalSmoothSourceConnection.localPotential_joint G c s i)
    (patches i).open_patch (patches i).compact (patches i).patch_compact
    (GlobalSmoothSourceLocalization.compact_within G c i) ht
  change HasDerivAt (nativePath G c s i) (nativeDerivative G c s hJ i ht) t at h
  rw [← native_derivative_eq G c s hJ i ht] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hJ.mem_nhds ht] with τ hτ
  exact native_path_eq G c s hJ i hτ

/-- Strong time differentiation in the ACTUAL intrinsic metric-volume
curvature Hilbert space, including its one-half two-form convention.
No Model, source PDE, energy law or desired F'-identity is assumed. -/
theorem curvature_hasDerivAt {t : ℝ} (ht : t∈J) :
    HasDerivAt (fun τ=>(setting G c).curvature (A τ))
      ((setting G c).covariantTestDerivative (A t) (P t)) t :=
  CocycleIntrinsicTwoFormTimeDerivative.hasDerivAt_of_native G c
    (fun i=>native_hasDerivAt G c s hJ i ht)

end
end YangMillsUniqueness.Geometry.OriginalSmoothSourceCurvatureTime
