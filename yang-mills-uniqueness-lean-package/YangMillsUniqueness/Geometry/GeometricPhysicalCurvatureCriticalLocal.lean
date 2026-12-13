import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureH1Local
import YangMillsUniqueness.Spatial.NativeSobolevCritical
import YangMillsUniqueness.Spatial.CurvatureScalarTestForms

/-! The SAME actual local physical curvature has a genuine native
L2-time/L4-space class, obtained by a bounded map on the constructed H1
time class. Its L4 norm squared is genuinely integrable in time. -/
namespace YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureCriticalLocal
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
  {q : M} (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r)


variable {a : Domain} (φ : ContDiffBump a)
  (hφ : tsupport φ⊆(GeometricNormalizedNativeComponents.window G c i hBU u O d).toWindow.image)
variable (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
  StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (GeometricPhysicalBallPath.connectionPath G c i hBU u t))
  (hr : 0<r)


def path (j k : Fin 4) (t : ℝ) : Lp (MatrixFiber rank) 4 (domainMeasure (ball b r)) :=
  NativeSobolevCritical.four (rank := rank) b r
    (GeometricPhysicalCurvatureH1Local.path G c i hBU u O d φ hφ hpositive hr j k t)

def closedClass (j k : Fin 4) : Lp (Lp (MatrixFiber rank) 4 (domainMeasure (ball b r))) 2
    (volume.restrict (Icc (0 : ℝ) T)) :=
  (NativeSobolevCritical.four (rank := rank) b r).compLpL 2 (volume.restrict (Icc (0 : ℝ) T))
    (GeometricPhysicalCurvatureH1Local.closedClass G c i hBU u O d φ hφ hpositive hr j k)

theorem closedClass_ae (j k : Fin 4) : closedClass G c i hBU u O d φ hφ hpositive hr j k =ᵐ[
    volume.restrict (Icc (0 : ℝ) T)] path G c i hBU u O d φ hφ hpositive hr j k := by
  filter_upwards [(NativeSobolevCritical.four (rank := rank) b r).coeFn_compLpL
    (GeometricPhysicalCurvatureH1Local.closedClass G c i hBU u O d φ hφ hpositive hr j k),
    GeometricPhysicalCurvatureH1Local.closedClass_ae G c i hBU u O d φ hφ hpositive hr j k] with t hc ht
  exact hc.trans (congrArg (NativeSobolevCritical.four (rank := rank) b r) ht)

theorem path_memLp (j k : Fin 4) : MemLp (path G c i hBU u O d φ hφ hpositive hr j k) 2
    (volume.restrict (Icc (0 : ℝ) T)) :=
  (Lp.memLp (closedClass G c i hBU u O d φ hφ hpositive hr j k)).ae_eq
    (closedClass_ae G c i hBU u O d φ hφ hpositive hr j k)

theorem norm_squared_integrable (j k : Fin 4) :
    IntegrableOn (fun t => ‖path G c i hBU u O d φ hφ hpositive hr j k t‖^2) (Icc 0 T) :=
  (path_memLp G c i hBU u O d φ hφ hpositive hr j k).integrable_norm_pow (by decide : 2≠0)

theorem norm_closedClass_le (j k : Fin 4) : ‖closedClass G c i hBU u O d φ hφ hpositive hr j k‖≤
    (SmoothBallSobolev.smoothConstant : ℝ)*‖GeometricPhysicalCurvatureH1Local.closedClass G c i hBU u O d φ hφ hpositive hr j k‖ :=
  ((NativeSobolevCritical.four (rank := rank) b r).norm_compLp_le _).trans
    (mul_le_mul_of_nonneg_right (NativeSobolevCritical.norm_four_operator_le (rank := rank) b r) (norm_nonneg _))

theorem value_path_native {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    path G c i hBU u O d φ hφ hpositive hr j k t =ᵐ[domainMeasure (ball b r)] fun x => φ x •
      CurvatureScalarTestForms.tensorCoefficient b r j k (ConstructedCurvatureTestTimePrimitive.curvature O t) x := by
  have hv := GeometricPhysicalCurvatureH1Local.value_path G c i hBU u O d φ hφ hpositive hr ht j k
  filter_upwards [NativeSobolevCritical.four_ae b r
    (GeometricPhysicalCurvatureH1Local.path G c i hBU u O d φ hφ hpositive hr j k t),
    ae_restrict_of_ae (ConstructedLocalizedCurvatureDualPrimitive.curvature_ae O (BumpScalarProductData.data φ)
      (GeometricPhysicalCurvatureH1Local.cutoff_support_ball G c i hBU u O d φ hφ) j k t),
    CurvatureScalarTestForms.tensorCoefficient_ae b r j k (ConstructedCurvatureTestTimePrimitive.curvature O t)] with x h4 hc hF
  exact h4.trans ((congrArg (fun q : GlobalSobolevGraph.Value rank => q x) hv).trans
    (hc.trans (congrArg (fun p : MatrixFiber rank => φ x • p) hF.symm)))

end
end YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureCriticalLocal
