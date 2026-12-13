import YangMillsUniqueness.Geometry.GeometricPhysicalCurvatureH1Local
import YangMillsUniqueness.Geometry.IntrinsicCurvatureTimeFields
import YangMillsUniqueness.Geometry.GeometricTemporalCurvatureContinuity
import YangMillsUniqueness.Geometry.GeometricAuxiliaryIntrinsicScalarTime

/-! The SAME native physical cutoff supplies actual time-L2 intrinsic
first curvature fields. The cutoff derivative and both Gamma slots remain. -/
namespace YangMillsUniqueness.Geometry.GeometricPhysicalIntrinsicFirstTime
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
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
  {a : Domain} (φ : ContDiffBump a)
  (hφ : tsupport φ⊆(GeometricNormalizedNativeComponents.window G c i hBU u O d).toWindow.image)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU u t)) (hr : 0<r)
local notation "μ" => domainMeasure (ball b r)
local notation "ν" => volume.restrict (Icc (0 : ℝ) T)
local notation "s" => CompactBundleCover.patches i
local notation "F" => ConstructedCurvatureGradientFields.value O
local notation "D" => ConstructedCurvatureGradientFields.gradient O hpositive hr
local notation "P" => GeometricPhysicalCurvatureH1Local.path G c i hBU u O d φ hφ hpositive hr

/-- The genuine native H1 cutoff path, restricted back to its physical ball. -/
def value (j k : Fin 4) (t : ℝ) : Lp (MatrixFiber rank) 2 μ :=
  LpToLpRestrictCLM Domain (MatrixFiber rank) ℝ volume 2 (ball b r) (GlobalSobolevGraph.value (P j k t))
def gradient (j k : Fin 4) (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  LpToLpRestrictCLM Domain (CoefficientFiber rank) ℝ volume 2 (ball b r) (GlobalSobolevGraph.gradient (P j k t))
def critical (j k : Fin 4) (t : ℝ) : Lp (MatrixFiber rank) 4 μ :=
  LpToLpRestrictCLM Domain (MatrixFiber rank) ℝ volume 4 (ball b r) (GlobalSobolevCritical.valueFour (P j k t))

theorem value_memLp (j k : Fin 4) : MemLp (value G c i hBU u O d φ hφ hpositive hr j k) 2 ν :=
  (LpToLpRestrictCLM Domain (MatrixFiber rank) ℝ volume 2 (ball b r)).comp_memLp'
    ((GlobalSobolevGraph.value (rank := rank)).comp_memLp'
      (GeometricPhysicalCurvatureH1Local.path_memLp_closed G c i hBU u O d φ hφ hpositive hr j k))
theorem gradient_memLp (j k : Fin 4) : MemLp (gradient G c i hBU u O d φ hφ hpositive hr j k) 2 ν :=
  (LpToLpRestrictCLM Domain (CoefficientFiber rank) ℝ volume 2 (ball b r)).comp_memLp'
    ((GlobalSobolevGraph.gradient (rank := rank)).comp_memLp'
      (GeometricPhysicalCurvatureH1Local.path_memLp_closed G c i hBU u O d φ hφ hpositive hr j k))
theorem critical_memLp (j k : Fin 4) : MemLp (critical G c i hBU u O d φ hφ hpositive hr j k) 2 ν :=
  (LpToLpRestrictCLM Domain (MatrixFiber rank) ℝ volume 4 (ball b r)).comp_memLp'
    ((GlobalSobolevCritical.valueFour (rank := rank)).comp_memLp'
      (GeometricPhysicalCurvatureH1Local.path_memLp_closed G c i hBU u O d φ hφ hpositive hr j k))

theorem curvature_value_memLp (j k : Fin 4) : MemLp (F j k) 2 ν := by
  have hm := (CurvatureScalarTestForms.tensorCoefficient b r j k).comp_memLp'
    (GeometricTemporalCurvatureContinuity.curvature_memLp G c i hBU u O)
  exact hm.indicator measurableSet_Ioc.nullMeasurableSet

/-- Exact positive-time global representative used by weak product uniqueness. -/
theorem value_path_ae {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    GlobalSobolevGraph.value (P j k t) =ᵐ[volume] fun x => φ x • F j k t x := by
  rw [GeometricPhysicalCurvatureH1Local.value_path G c i hBU u O d φ hφ hpositive hr ht]
  have hs := GeometricPhysicalCurvatureH1Local.cutoff_support_ball G c i hBU u O d φ hφ
  have he : F j k t =ᵐ[μ] fun x => (O.node (projIcc 0 T hT.le t)).connection.curvature x j k := by
    rw [ConstructedCurvatureGradientFields.value_at O ht]
    exact ConstructedPositiveCurvatureRegularity.component_ae O j k t
  have hglobal := (ae_restrict_iff' measurableSet_ball).mp he
  filter_upwards [ConstructedLocalizedCurvatureDualPrimitive.curvature_ae O (BumpScalarProductData.data φ) hs j k t,
    hglobal] with x hp hx
  change GeometricPhysicalCurvatureH1Local.curvature G c i hBU u O φ j k t x=_ at hp
  rw [hp]
  by_cases hb : x∈ball b r
  · exact congrArg (fun v : MatrixFiber rank => φ x • v) (hx hb).symm
  · have hz : φ x=0 := image_eq_zero_of_notMem_tsupport (fun h => hb (hs h))
    simp only [BumpScalarProductData.data_value,hz,zero_smul]

theorem value_ae {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    value G c i hBU u O d φ hφ hpositive hr j k t =ᵐ[μ] fun x => φ x • F j k t x :=
  (LpToLpRestrictCLM_coeFn ℝ (ball b r) _).trans (ae_restrict_of_ae (value_path_ae G c i hBU u O d φ hφ hpositive hr ht j k))

theorem gradient_ae {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    gradient G c i hBU u O d φ hφ hpositive hr j k t =ᵐ[μ]
      WeakCutoff.cutoffGradient φ (F j k t) (D j k t) := by
  have h := CompactNativeSobolevGraph.gradient_of_value_ae φ
    (GeometricPhysicalCurvatureH1Local.cutoff_support_ball G c i hBU u O d φ hφ) measurableSet_ball
    (F j k t) (D j k t) (ConstructedCurvatureGradientFields.gradient_weak O hpositive hr j k t)
    (P j k t) (value_path_ae G c i hBU u O d φ hφ hpositive hr ht j k)
  exact (LpToLpRestrictCLM_coeFn ℝ (ball b r) _).trans (ae_restrict_of_ae h)

theorem critical_ae {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    critical G c i hBU u O d φ hφ hpositive hr j k t =ᵐ[μ] fun x => φ x • F j k t x :=
  (LpToLpRestrictCLM_coeFn ℝ (ball b r) _).trans
    (ae_restrict_of_ae ((GlobalSobolevCritical.valueFour_ae (P j k t)).trans
      (value_path_ae G c i hBU u O d φ hφ hpositive hr ht j k)))


def derivativeTerm (j k : Fin 4) (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  SmoothBallMultiplier.derivativeTerm b r φ (show ContDiff ℝ 1 φ from φ.contDiff) (F j k t)

def bracket (j k : Fin 4) (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  WeakNeumannSolver.bracketL μ (O.node (projIcc 0 T hT.le t)).connection.four
    (critical G c i hBU u O d φ hφ hpositive hr j k t)

def covariant (j k : Fin 4) (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  gradient G c i hBU u O d φ hφ hpositive hr j k t-derivativeTerm G c i hBU u O φ j k t+
    bracket G c i hBU u O d φ hφ hpositive hr j k t

theorem derivativeTerm_memLp (j k : Fin 4) : MemLp (derivativeTerm G c i hBU u O φ j k) 2 ν :=
  (SmoothBallMultiplier.derivativeTerm b r φ (show ContDiff ℝ 1 φ from φ.contDiff)).comp_memLp'
    (curvature_value_memLp G c i hBU u O j k)

theorem bracket_memLp (j k : Fin 4) : MemLp (bracket G c i hBU u O d φ hφ hpositive hr j k) 2 ν := by
  have ha := (O.four_continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := T) (h := hT.le))).stronglyMeasurable
  have hc := critical_memLp G c i hBU u O d φ hφ hpositive hr j k
  have hm := (WeakNeumannSolver.bracketL (rank := rank) μ).continuous₂.comp_aestronglyMeasurable
    (ha.aestronglyMeasurable.prodMk hc.aestronglyMeasurable)
  apply (hc.norm.const_mul (2*UniformSmoothCoulombBall.rho rank)).mono' hm
  exact Eventually.of_forall (fun t =>
    (WeakNeumannSolver.norm_bracketL_le μ _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (O.small _) (by norm_num)) (norm_nonneg _)))

theorem covariant_memLp (j k : Fin 4) : MemLp (covariant G c i hBU u O d φ hφ hpositive hr j k) 2 ν :=
  ((gradient_memLp G c i hBU u O d φ hφ hpositive hr j k).sub
    (derivativeTerm_memLp G c i hBU u O φ j k)).add
      (bracket_memLp G c i hBU u O d φ hφ hpositive hr j k)

def intrinsic (j k n : Fin 4) (t : ℝ) : Lp (MatrixFiber rank) 2 μ :=
  NodeHigherCovariantCurvatureRegularity.component n (covariant G c i hBU u O d φ hφ hpositive hr j k t)-
    (∑ l : Fin 4,NodeIntrinsicCurvatureDerivative.gammaMultiply s hBU 2 l n j
      (value G c i hBU u O d φ hφ hpositive hr l k t))-
    ∑ l : Fin 4,NodeIntrinsicCurvatureDerivative.gammaMultiply s hBU 2 l n k
      (value G c i hBU u O d φ hφ hpositive hr j l t)

theorem gamma_value_memLp (l n j a b : Fin 4) :
    MemLp (fun t => NodeIntrinsicCurvatureDerivative.gammaMultiply s hBU 2 l n j
      (value G c i hBU u O d φ hφ hpositive hr a b t)) 2 ν := by
  have hv := value_memLp G c i hBU u O d φ hφ hpositive hr a b
  let L : Lp (MatrixFiber rank) 2 μ →L[ℝ] Lp (MatrixFiber rank) 2 μ :=
    CompactScalarGradient.multiply (MetricPatchSubdomain.patch s isOpen_ball hBU).window
      (fun x => MetricChristoffelCurvature.christoffel (metric (CompactBundleCover.centers i)) x l n j)
        (NodeIntrinsicCurvatureDerivative.gamma_smooth (p := CompactBundleCover.centers i) l n j).continuousOn 2
  exact L.comp_memLp' hv

theorem intrinsic_memLp (j k n : Fin 4) : MemLp (intrinsic G c i hBU u O d φ hφ hpositive hr j k n) 2 ν := by
  have hp := ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) n).compLpL 2 μ).comp_memLp'
    (covariant_memLp G c i hBU u O d φ hφ hpositive hr j k)
  exact (hp.sub (memLp_finsetSum Finset.univ (fun l _ => gamma_value_memLp G c i hBU u O d φ hφ hpositive hr l n j l k))).sub
    (memLp_finsetSum Finset.univ (fun l _ => gamma_value_memLp G c i hBU u O d φ hφ hpositive hr l n k j l))


private theorem value_eq_cutoff {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    value G c i hBU u O d φ hφ hpositive hr j k t=SmoothBallMultiplier.multiply b r φ φ.continuous (F j k t) :=
  Lp.ext ((value_ae G c i hBU u O d φ hφ hpositive hr ht j k).trans
    (SmoothBallMultiplier.multiply_ae b r φ φ.continuous (F j k t)).symm)

private theorem gradient_eq_product {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    gradient G c i hBU u O d φ hφ hpositive hr j k t=
      SmoothBallMultiplier.productGradient b r φ (show ContDiff ℝ 1 φ from φ.contDiff) (F j k t) (D j k t) :=
  Lp.ext ((gradient_ae G c i hBU u O d φ hφ hpositive hr ht j k).trans
    (SmoothBallMultiplier.productGradient_ae b r φ (show ContDiff ℝ 1 φ from φ.contDiff) (F j k t) (D j k t)).symm)

private theorem bracket_eq_cutoff {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    bracket G c i hBU u O d φ hφ hpositive hr j k t=
      SmoothBallMultiplier.multiply b r φ φ.continuous (WeakNeumannSolver.bracketL μ
        (O.node (projIcc 0 T hT.le t)).connection.four (ConstructedCurvatureGradientFields.critical O hpositive hr j k t)) := by
  apply Lp.ext
  filter_upwards [WeakNeumannSolver.bracketL_ae μ _ (critical G c i hBU u O d φ hφ hpositive hr j k t),
    critical_ae G c i hBU u O d φ hφ hpositive hr ht j k,
    SmoothBallMultiplier.multiply_ae b r φ φ.continuous (WeakNeumannSolver.bracketL μ
      (O.node (projIcc 0 T hT.le t)).connection.four (ConstructedCurvatureGradientFields.critical O hpositive hr j k t)),
    WeakNeumannSolver.bracketL_ae μ (O.node (projIcc 0 T hT.le t)).connection.four
      (ConstructedCurvatureGradientFields.critical O hpositive hr j k t),
    ConstructedCurvatureGradientFields.critical_ae O hpositive hr j k t] with x hb hc hm hb' hf
  change bracket G c i hBU u O d φ hφ hpositive hr j k t x=_ at hb
  rw [hb,hc,hm,hb',hf]
  exact (WeakNeumannSolver.coefficientBracketBilin ((O.node (projIcc 0 T hT.le t)).connection.four x)).map_smul (φ x) (F j k t x)

private theorem covariant_eq_cutoff {t : ℝ} (ht : t∈Ioc 0 T) (j k : Fin 4) :
    covariant G c i hBU u O d φ hφ hpositive hr j k t=
      SmoothBallMultiplier.multiply b r φ φ.continuous (ConstructedCurvatureGradientFields.covariant O hpositive hr j k t) := by
  unfold covariant
  rw [gradient_eq_product G c i hBU u O d φ hφ hpositive hr ht j k,
    bracket_eq_cutoff G c i hBU u O d φ hφ hpositive hr ht j k]
  unfold SmoothBallMultiplier.productGradient derivativeTerm ConstructedCurvatureGradientFields.covariant
  rw [add_sub_cancel_left,map_add]


private theorem multiply_component (n : Fin 4) (Z : Lp (CoefficientFiber rank) 2 μ) :
    NodeHigherCovariantCurvatureRegularity.component n (SmoothBallMultiplier.multiply b r φ φ.continuous Z)=
      SmoothBallMultiplier.multiply b r φ φ.continuous (NodeHigherCovariantCurvatureRegularity.component n Z) := by
  apply Lp.ext
  filter_upwards [NodeHigherCovariantCurvatureRegularity.component_ae n (SmoothBallMultiplier.multiply b r φ φ.continuous Z),
    SmoothBallMultiplier.multiply_ae b r φ φ.continuous Z,
    SmoothBallMultiplier.multiply_ae b r φ φ.continuous (NodeHigherCovariantCurvatureRegularity.component n Z),
    NodeHigherCovariantCurvatureRegularity.component_ae n Z] with x hc hm hm' hc'
  rw [hc,hm,hm',hc']
  rfl

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
private theorem gamma_multiply_commute (l n j : Fin 4) (Z : Lp (MatrixFiber rank) 2 μ) :
    NodeIntrinsicCurvatureDerivative.gammaMultiply s hBU 2 l n j (SmoothBallMultiplier.multiply b r φ φ.continuous Z)=
      SmoothBallMultiplier.multiply b r φ φ.continuous (NodeIntrinsicCurvatureDerivative.gammaMultiply s hBU 2 l n j Z) := by
  apply Lp.ext
  filter_upwards [NodeIntrinsicCurvatureDerivative.gammaMultiply_ae s hBU 2 l n j (SmoothBallMultiplier.multiply b r φ φ.continuous Z),
    SmoothBallMultiplier.multiply_ae b r φ φ.continuous Z,
    SmoothBallMultiplier.multiply_ae b r φ φ.continuous (NodeIntrinsicCurvatureDerivative.gammaMultiply s hBU 2 l n j Z),
    NodeIntrinsicCurvatureDerivative.gammaMultiply_ae s hBU 2 l n j Z] with x hg hm hm' hg'
  rw [hg,hm,hm',hg',smul_smul,smul_smul,mul_comm]

/-- The differentiated-cutoff term is subtracted exactly; the two tensor
Christoffel corrections then give the SAME canonical intrinsic derivative. -/
theorem intrinsic_eq_cutoff {t : ℝ} (ht : t∈Ioc 0 T) (j k n : Fin 4) :
    intrinsic G c i hBU u O d φ hφ hpositive hr j k n t=
      SmoothBallMultiplier.multiply b r φ φ.continuous
        (IntrinsicCurvatureTimeFields.first s hBU O hpositive hr j k n t) := by
  unfold intrinsic IntrinsicCurvatureTimeFields.first
  rw [covariant_eq_cutoff G c i hBU u O d φ hφ hpositive hr ht j k,multiply_component φ]
  simp_rw [value_eq_cutoff G c i hBU u O d φ hφ hpositive hr ht,
    gamma_multiply_commute G c i hBU φ]
  simp only [map_sub,map_sum]

include hφ in
/-- Actual time-L2 of phi times the SAME canonical intrinsic first field. -/
theorem first_cutoff_memLp (j k n : Fin 4) :
    MemLp (fun t => SmoothBallMultiplier.multiply b r φ φ.continuous
      (IntrinsicCurvatureTimeFields.first s hBU O hpositive hr j k n t)) 2 ν := by
  have htime : ∀ᵐ t ∂ν,t∈Ioc (0 : ℝ) T := by
    rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  apply (intrinsic_memLp G c i hBU u O d φ hφ hpositive hr j k n).ae_eq
  filter_upwards [htime] with t ht
  exact intrinsic_eq_cutoff G c i hBU u O d φ hφ hpositive hr ht j k n

include hφ in
theorem first_cutoff_norm_sq_integrable (j k n : Fin 4) :
    IntegrableOn (fun t => ‖SmoothBallMultiplier.multiply b r φ φ.continuous
      (IntrinsicCurvatureTimeFields.first s hBU O hpositive hr j k n t)‖^2) (Icc 0 T) :=
  (first_cutoff_memLp G c i hBU u O d φ hφ hpositive hr j k n).integrable_norm_pow (by decide : 2≠0)


local notation "M₁" => IntrinsicCurvatureTimeFields.first s hBU O hpositive hr

def cutoffArray (t : ℝ) : Lp (IntrinsicThreeTensorEnergyTransport.ThreeFiber (MatrixFiber rank)) 2 μ :=
  HilbertArrayLp.assemble μ 2 (fun n : Fin 4 => HilbertArrayLp.assemble μ 2 (fun j : Fin 4 =>
    HilbertArrayLp.assemble μ 2 (fun k : Fin 4 => SmoothBallMultiplier.multiply b r φ φ.continuous (M₁ j k n t))))

theorem cutoffArray_ae (t : ℝ) : ∀ᵐ x ∂μ,∀ n j k : Fin 4,cutoffArray G c i hBU u O φ hpositive hr t x n j k=
    φ x • M₁ j k n t x := by
  filter_upwards [HilbertArrayLp.assemble_ae μ 2 (fun n : Fin 4 => HilbertArrayLp.assemble μ 2 (fun j : Fin 4 =>
      HilbertArrayLp.assemble μ 2 (fun k : Fin 4 => SmoothBallMultiplier.multiply b r φ φ.continuous (M₁ j k n t)))),
    ae_all_iff.mpr (fun n : Fin 4 => HilbertArrayLp.assemble_ae μ 2 (fun j : Fin 4 =>
      HilbertArrayLp.assemble μ 2 (fun k : Fin 4 => SmoothBallMultiplier.multiply b r φ φ.continuous (M₁ j k n t)))),
    ae_all_iff.mpr (fun n : Fin 4 => ae_all_iff.mpr (fun j : Fin 4 => HilbertArrayLp.assemble_ae μ 2
      (fun k : Fin 4 => SmoothBallMultiplier.multiply b r φ φ.continuous (M₁ j k n t)))),
    ae_all_iff.mpr (fun n : Fin 4 => ae_all_iff.mpr (fun j : Fin 4 => ae_all_iff.mpr (fun k : Fin 4 =>
      SmoothBallMultiplier.multiply_ae b r φ φ.continuous (M₁ j k n t))))] with x h1 h2 h3 h4
  intro n j k
  dsimp only [cutoffArray]
  rw [h1]
  simp only [PiLp.toLp_apply]
  rw [h2 n]
  simp only [PiLp.toLp_apply]
  rw [h3 n j]
  simp only [PiLp.toLp_apply]
  exact h4 n j k

theorem norm_cutoffArray_sq (t : ℝ) : ‖cutoffArray G c i hBU u O φ hpositive hr t‖^2=
    ∑ n : Fin 4,∑ j : Fin 4,∑ k : Fin 4,‖SmoothBallMultiplier.multiply b r φ φ.continuous (M₁ j k n t)‖^2 := by
  dsimp only [cutoffArray]
  simp_rw [HilbertArrayLp.norm_assemble_two_sq]

private theorem three_scalar (H : Matrix (Fin 4) (Fin 4) ℝ)
    (A : Fin 4 → Fin 4 → Fin 4 → MatrixFiber rank) (r : ℝ) :
    IntrinsicThreeTensorChartTransport.threeContraction H (fun n j k => r • A n j k) (fun n j k => r • A n j k)=
      r^2*IntrinsicThreeTensorChartTransport.threeContraction H A A := by
  simp only [IntrinsicThreeTensorChartTransport.threeContraction,real_inner_smul_left,real_inner_smul_right,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Literal metric energy with the square of the SAME physical cutoff. -/
def cutoffFirstEnergy (t : ℝ) : ℝ :=
  GeometricAuxiliaryIntrinsicScalarTime.nativeFirstEnergy s hBU O hpositive hr (fun x => φ x^2)
    (φ.continuous.pow 2).continuousOn t

theorem cutoffArray_energy_eq (t : ℝ) :
    IntrinsicThreeTensorEnergyTransport.energy (p := CompactBundleCover.centers i)
      (cutoffArray G c i hBU u O φ hpositive hr t)=cutoffFirstEnergy G c i hBU u O φ hpositive hr t := by
  unfold IntrinsicThreeTensorEnergyTransport.energy IntrinsicThreeTensorEnergyTransport.energyIntegrand cutoffFirstEnergy
  rw [GeometricAuxiliaryIntrinsicScalarTime.nativeFirstEnergy,IntrinsicWeightedScalarEnergy.threeEnergy_eq_integral]
  apply integral_congr_ae
  filter_upwards [cutoffArray_ae G c i hBU u O φ hpositive hr t] with x hx
  have he : (fun n j k => cutoffArray G c i hBU u O φ hpositive hr t x n j k)=
      fun n j k => φ x • M₁ j k n t x := funext (fun n => funext (fun j => funext (fun k => hx n j k)))
  change RiemannianChartVolume.density (CompactBundleCover.centers i) x*
    IntrinsicThreeTensorChartTransport.threeContraction _ (fun n j k => cutoffArray G c i hBU u O φ hpositive hr t x n j k)
      (fun n j k => cutoffArray G c i hBU u O φ hpositive hr t x n j k)=_
  rw [he,three_scalar]
  exact (mul_assoc _ _ _).symm

theorem cutoffFirstEnergy_bounds (t : ℝ) :
    0≤cutoffFirstEnergy G c i hBU u O φ hpositive hr t ∧
    cutoffFirstEnergy G c i hBU u O φ hpositive hr t≤((s).densityUpper*(s).inverseTraceBound^3)*
      (∑ n : Fin 4,∑ j : Fin 4,∑ k : Fin 4,‖SmoothBallMultiplier.multiply b r φ φ.continuous (M₁ j k n t)‖^2) := by
  have h := (IntrinsicThreeTensorEnergyTransport.energy_integrable_and_bounds s measurableSet_ball
    (hBU.trans (s).patch_compact) (cutoffArray G c i hBU u O φ hpositive hr t)).2
  rw [cutoffArray_energy_eq G c i hBU u O φ hpositive hr t] at h
  have hn : 0≤((s).densityLower/(s).traceBound^3)*‖cutoffArray G c i hBU u O φ hpositive hr t‖^2 :=
    mul_nonneg (div_nonneg (s).densityLower_pos.le (pow_pos (s).traceBound_pos 3).le) (sq_nonneg _)
  exact ⟨hn.trans h.1,(h.2.trans_eq (congrArg (fun X : ℝ => ((s).densityUpper*(s).inverseTraceBound^3)*X)
    (norm_cutoffArray_sq G c i hBU u O φ hpositive hr t)))⟩

include hφ in
/-- Actual L1 of the SAME localized intrinsic first metric energy, derived
from original velocity L2 through the already proved physical Hodge graph. -/
theorem cutoffFirstEnergy_integrable : IntegrableOn (cutoffFirstEnergy G c i hBU u O φ hpositive hr) (Icc 0 T) := by
  have hi := (integrable_finsetSum Finset.univ (fun n _ => integrable_finsetSum Finset.univ (fun j _ =>
    integrable_finsetSum Finset.univ (fun k _ =>
      first_cutoff_norm_sq_integrable G c i hBU u O d φ hφ hpositive hr j k n)))).const_mul
        ((s).densityUpper*(s).inverseTraceBound^3)
  apply hi.mono' (GeometricAuxiliaryIntrinsicScalarTime.nativeFirstEnergy_stronglyMeasurable s hBU O hpositive hr
    (fun x => φ x^2) (φ.continuous.pow 2).continuousOn).aestronglyMeasurable
  exact Eventually.of_forall (fun t => by
    change ‖cutoffFirstEnergy G c i hBU u O φ hpositive hr t‖≤_
    rw [Real.norm_of_nonneg (cutoffFirstEnergy_bounds G c i hBU u O φ hpositive hr t).1]
    exact (cutoffFirstEnergy_bounds G c i hBU u O φ hpositive hr t).2)

end
end YangMillsUniqueness.Geometry.GeometricPhysicalIntrinsicFirstTime
