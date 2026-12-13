import YangMillsUniqueness.Geometry.UniformParentCurvatureNet
import YangMillsUniqueness.Geometry.GeometricFiniteTemporalCutoffCover
import YangMillsUniqueness.Geometry.GeometricPhysicalBallFixedOrbit
import YangMillsUniqueness.Geometry.NodeIntrinsicCubicEnergy

/-! Actual temporal outputs and local cubic absorption on the auxiliary
uniform parent net. The auxiliary net is distinct from the comparison
energy-cutoff family. Norms use ordered Euclidean tensor coefficients and
coordinate volume; their curvature square is twice the two-form convention. -/
namespace YangMillsUniqueness.Geometry.UniformParentCubicRealization
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Fixed before choosing flows or any radius. -/
def epsilon (rank : ℕ) (δ : ℝ) : ℝ :=
  min (UniformSmoothCoulombBall.epsilon rank) (NodeIntrinsicCubicEnergy.curvatureThreshold δ)/2

theorem epsilon_pos (rank : ℕ) {δ : ℝ} (hδ : 0<δ) : 0<epsilon rank δ := by
  exact div_pos (lt_min (UniformSmoothCoulombBall.epsilon_pos rank)
    (NodeIntrinsicCubicEnergy.curvatureThreshold_pos hδ)) (by norm_num)

theorem epsilon_lt_static (rank : ℕ) {δ : ℝ} (hδ : 0<δ) :
    epsilon rank δ<UniformSmoothCoulombBall.epsilon rank := by
  have hm := lt_min (UniformSmoothCoulombBall.epsilon_pos rank)
    (NodeIntrinsicCubicEnergy.curvatureThreshold_pos hδ)
  exact (show min (UniformSmoothCoulombBall.epsilon rank) (NodeIntrinsicCubicEnergy.curvatureThreshold δ)/2<
    min (UniformSmoothCoulombBall.epsilon rank) (NodeIntrinsicCubicEnergy.curvatureThreshold δ) by linarith).trans_le
      (min_le_left _ _)

theorem epsilon_lt_cubic (rank : ℕ) {δ : ℝ} (hδ : 0<δ) :
    epsilon rank δ<NodeIntrinsicCubicEnergy.curvatureThreshold δ := by
  have hm := lt_min (UniformSmoothCoulombBall.epsilon_pos rank)
    (NodeIntrinsicCubicEnergy.curvatureThreshold_pos hδ)
  exact (show min (UniformSmoothCoulombBall.epsilon rank) (NodeIntrinsicCubicEnergy.curvatureThreshold δ)/2<
    min (UniformSmoothCoulombBall.epsilon rank) (NodeIntrinsicCubicEnergy.curvatureThreshold δ) by linarith).trans_le
      (min_le_right _ _)

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (δ : ℝ) (hδ : 0<δ) {T : ℝ} {z : Initial G c}
  (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)

abbrev Family := UniformParentCurvatureNet.Family G c u v (epsilon rank δ) (epsilon_pos rank hδ)

def center (a : Family G c δ hδ u v) : Domain :=
  UniformParentCurvatureNet.center G c u v (epsilon rank δ) (epsilon_pos rank hδ) a

def radius (a : Family G c δ hδ u v) : ℝ :=
  UniformParentCurvatureNet.radius G c u v (epsilon rank δ) (epsilon_pos rank hδ) a

theorem positive (a : Family G c δ hδ u v) : 0<radius G c δ hδ u v a :=
  UniformParentCurvatureNet.positive G c u v (epsilon rank δ) (epsilon_pos rank hδ) a

theorem inside (a : Family G c δ hδ u v) :
    ball (center G c δ hδ u v a) (radius G c δ hδ u v a)⊆(CompactBundleCover.patches a.1).U :=
  UniformParentCurvatureNet.inside G c u v (epsilon rank δ) (epsilon_pos rank hδ) a

def domain (a : Family G c δ hδ u v) : Set M :=
  UniformParentCurvatureNet.domain G c u v (epsilon rank δ) (epsilon_pos rank hδ) a

theorem covers (x : M) : ∃ a : Family G c δ hδ u v,x∈domain G c δ hδ u v a :=
  UniformParentCurvatureNet.covers G c u v (epsilon rank δ) (epsilon_pos rank hδ) x

theorem point_multiplicity (x : M) :
    Fintype.card {a : Family G c δ hδ u v // x∈domain G c δ hδ u v a}≤
      UniformParentCurvatureNet.multiplicityBound G c :=
  UniformParentCurvatureNet.point_multiplicity G c u v (epsilon rank δ) (epsilon_pos rank hδ) x

theorem exists_common_lower_radius : ∃ r₀ : ℝ,0<r₀ ∧
    ∀ a : Family G c δ hδ u v,r₀≤radius G c δ hδ u v a :=
  UniformParentCurvatureNet.exists_common_lower_radius G c u v (epsilon rank δ) (epsilon_pos rank hδ)

structure Pair (a : Family G c δ hδ u v) where
  initial : DiscreteRelativeGenerator.Node G (center G c δ hδ u v a) (radius G c δ hδ u v a)
  left : GeometricBallTemporalCoulomb.Output G c a.1 (inside G c δ hδ u v a) u hT initial
  right : GeometricBallTemporalCoulomb.Output G c a.1 (inside G c δ hδ u v a) v hT initial

variable (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)

include orbitU orbitV in
theorem nonempty_pair (a : Family G c δ hδ u v) : Nonempty (Pair G c δ hδ u v hT a) := by
  have hu : ∀ t : Icc (0 : ℝ) T,‖GeometricPhysicalBallPath.curvaturePath G c a.1
      (inside G c δ hδ u v a) u t‖<UniformSmoothCoulombBall.epsilon rank := fun t =>
    (UniformParentCurvatureNet.small_left G c u v (epsilon rank δ) (epsilon_pos rank hδ) a t).trans
      (epsilon_lt_static rank hδ)
  have hv : ∀ t : Icc (0 : ℝ) T,‖GeometricPhysicalBallPath.curvaturePath G c a.1
      (inside G c δ hδ u v a) v t‖<UniformSmoothCoulombBall.epsilon rank := fun t =>
    (UniformParentCurvatureNet.small_right G c u v (epsilon rank δ) (epsilon_pos rank hδ) a t).trans
      (epsilon_lt_static rank hδ)
  obtain ⟨P,hP,hF,hPs,⟨U⟩⟩ := GeometricBallTemporalCoulomb.exists_initial_output G c a.1
    (positive G c δ hδ u v a) (inside G c δ hδ u v a) u
    (orbitU a.1).gauge.value.val (orbitU a.1).gauge.derivative (orbitU a.1).gauge.weak_gradient
    (orbitU a.1).gauge.value.property (orbitU a.1).open_domain (orbitU a.1).compact_within
    (orbitU a.1).image (orbitU a.1).smooth (orbitU a.1).lie (orbitU a.1).equation hu hT
  have hA0 := GeometricPairedBallSmallness.initial_connection_eq G c a.1 u v hT.le (inside G c δ hδ u v a)
  have hF0 := GeometricPairedBallSmallness.initial_curvature_eq G c a.1 u v hT.le (inside G c δ hδ u v a)
  have hPv : P.physical=GeometricPhysicalBallPath.connectionPath G c a.1 (inside G c δ hδ u v a)
      v ⟨0,le_rfl,hT.le⟩ := hP.trans hA0
  have hFv : P.connection.curvature=TensorCurvatureTransfer.conjugate P.gauge.val
      (GeometricPhysicalBallPath.curvaturePath G c a.1 (inside G c δ hδ u v a) v ⟨0,le_rfl,hT.le⟩)
      P.orthogonal.property := by rw [←hF0];exact hF
  obtain ⟨V⟩ := GeometricBallTemporalCoulomb.nonempty_with_initial G c a.1
    (positive G c δ hδ u v a) (inside G c δ hδ u v a) v
    (orbitV a.1).gauge.value.val (orbitV a.1).gauge.derivative (orbitV a.1).gauge.weak_gradient
    (orbitV a.1).gauge.value.property (orbitV a.1).open_domain (orbitV a.1).compact_within
    (orbitV a.1).image (orbitV a.1).smooth (orbitV a.1).lie (orbitV a.1).equation hv hT P hPv hFv hPs
  exact ⟨⟨P,U,V⟩⟩

def outputs (a : Family G c δ hδ u v) : Pair G c δ hδ u v hT a :=
  Classical.choice (nonempty_pair G c δ hδ u v hT orbitU orbitV a)

theorem initial_gauge_eq (a : Family G c δ hδ u v) :
    ((outputs G c δ hδ u v hT orbitU orbitV a).left.node ⟨0,le_rfl,hT.le⟩).gauge.val=
      ((outputs G c δ hδ u v hT orbitU orbitV a).right.node ⟨0,le_rfl,hT.le⟩).gauge.val :=
  ConstructedTemporalInitialCompatibility.gauge_eq (outputs G c δ hδ u v hT orbitU orbitV a).left
    (outputs G c δ hδ u v hT orbitU orbitV a).right

theorem initial_target_eq (a : Family G c δ hδ u v) :
    ((outputs G c δ hδ u v hT orbitU orbitV a).left.node ⟨0,le_rfl,hT.le⟩).connection.two=
      ((outputs G c δ hδ u v hT orbitU orbitV a).right.node ⟨0,le_rfl,hT.le⟩).connection.two ∧
    ((outputs G c δ hδ u v hT orbitU orbitV a).left.node ⟨0,le_rfl,hT.le⟩).connection.four=
      ((outputs G c δ hδ u v hT orbitU orbitV a).right.node ⟨0,le_rfl,hT.le⟩).connection.four ∧
    ((outputs G c δ hδ u v hT orbitU orbitV a).left.node ⟨0,le_rfl,hT.le⟩).connection.tensor=
      ((outputs G c δ hδ u v hT orbitU orbitV a).right.node ⟨0,le_rfl,hT.le⟩).connection.tensor := by
  have hA0 := GeometricPairedBallSmallness.initial_connection_eq G c a.1 u v hT.le (inside G c δ hδ u v a)
  exact ⟨ConstructedTemporalInitialCompatibility.two_eq (outputs G c δ hδ u v hT orbitU orbitV a).left
      (outputs G c δ hδ u v hT orbitU orbitV a).right hA0,
    ConstructedTemporalInitialCompatibility.four_eq (outputs G c δ hδ u v hT orbitU orbitV a).left
      (outputs G c δ hδ u v hT orbitU orbitV a).right hA0,
    ConstructedTemporalInitialCompatibility.tensor_eq (outputs G c δ hδ u v hT orbitU orbitV a).left
      (outputs G c δ hδ u v hT orbitU orbitV a).right hA0⟩

theorem left_curvature_lt (a : Family G c δ hδ u v) (t : Icc (0 : ℝ) T) :
    ‖((outputs G c δ hδ u v hT orbitU orbitV a).left.node t).connection.curvature‖<epsilon rank δ := by
  rw [(outputs G c δ hδ u v hT orbitU orbitV a).left.curvature t,TensorCurvatureTransfer.norm_conjugate]
  exact UniformParentCurvatureNet.small_left G c u v (epsilon rank δ) (epsilon_pos rank hδ) a t

theorem right_curvature_lt (a : Family G c δ hδ u v) (t : Icc (0 : ℝ) T) :
    ‖((outputs G c δ hδ u v hT orbitU orbitV a).right.node t).connection.curvature‖<epsilon rank δ := by
  rw [(outputs G c δ hδ u v hT orbitU orbitV a).right.curvature t,TensorCurvatureTransfer.norm_conjugate]
  exact UniformParentCurvatureNet.small_right G c u v (epsilon rank δ) (epsilon_pos rank hδ) a t

section PositiveSource
variable (i : Index G c) {b₀ : Domain} {r₀ : ℝ}
  (hInside : ball b₀ r₀⊆(CompactBundleCover.patches i).U)
  (w : Model.StruweTemporalSolution (setting G c) z T)
  (orbit : GeometricFiniteTemporalCutoffCover.SmoothOrbit G c w i)
  {P₀ : DiscreteRelativeGenerator.Node G b₀ r₀}
  (O : GeometricBallTemporalCoulomb.Output G c i hInside w hT P₀)

def sourceGauge : SobolevGroupGauge.Data G b₀ r₀ :=
  OpenBallGroupGauge.inverse G hInside orbit.gauge.value.val orbit.gauge.derivative
    orbit.gauge.weak_gradient orbit.gauge.value.property

structure Source (t : Icc (0 : ℝ) T) where
  image : MatrixConnection rank
  smooth : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (fun x => image x j)
  lie : ∀ x j,image x j∈G.lie
  equation : (sourceGauge G c i hInside w orbit).gauged (O.node t).physical=
    SmoothConnectionGauge.valueLp b₀ r₀ image smooth

theorem nonempty_source (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    Nonempty (Source G c hT i hInside w orbit O t) := by
  obtain ⟨C,hC,hLie,hact⟩ := GeometricPhysicalBallFixedOrbit.positive_representative G c i hInside w
    orbit.gauge.value.val orbit.gauge.derivative orbit.gauge.weak_gradient orbit.gauge.value.property
    orbit.open_domain orbit.compact_within orbit.image orbit.smooth orbit.lie orbit.equation t ht
  refine ⟨⟨C,hC,hLie,?_⟩⟩
  rw [O.physical t]
  exact hact

def source (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) : Source G c hT i hInside w orbit O t :=
  Classical.choice (nonempty_source G c hT i hInside w orbit O t ht)

def quadratic (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) : ℝ :=
  let C := source G c hT i hInside w orbit O t ht
  NodeIntrinsicCriticalSobolev.secondEnergy (CompactBundleCover.patches i) hInside (O.node t)
    (sourceGauge G c i hInside w orbit) C.image C.smooth+
    ((NodeIntrinsicCriticalSobolev.gammaConstant (rank := rank) (CompactBundleCover.patches i))^2+4/r₀^2)*
    NodeIntrinsicCriticalSobolev.firstEnergy (CompactBundleCover.patches i) hInside (O.node t)
      (sourceGauge G c i hInside w orbit) C.image C.smooth

def sourceCubic (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) : ℝ :=
  NodeIntrinsicCubicEnergy.sourceEnergy (r := r₀) (b := b₀) (p := CompactBundleCover.centers i)
    (source G c hT i hInside w orbit O t ht).image

theorem sourceCubic_le (hr₀ : 0<r₀) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ))
    {η : ℝ} (hη : 0≤η) (hF : ‖(O.node t).connection.curvature‖≤NodeIntrinsicCubicEnergy.curvatureThreshold η) :
    sourceCubic G c hT i hInside w orbit O t ht≤η*quadratic G c hT i hInside w orbit O t ht := by
  let C := source G c hT i hInside w orbit O t ht
  have he := NodeIntrinsicCubicEnergy.energy_le_of_small (CompactBundleCover.patches i) hInside (O.node t)
    (sourceGauge G c i hInside w orbit) C.image C.smooth C.equation hr₀ (O.small t) hη hF
  rw [NodeIntrinsicCubicEnergy.energy_eq_source (CompactBundleCover.patches i) hInside (O.node t)
    (sourceGauge G c i hInside w orbit) C.image C.smooth C.equation hr₀] at he
  exact he

theorem source_component_integrable (hr₀ : 0<r₀) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ))
    (a : NodeIntrinsicCriticalSobolev.Triple) :
    Integrable (fun x => ‖SmoothConnectionGauge.curvatureField (source G c hT i hInside w orbit O t ht).image x‖*
      ‖MetricChristoffelCurvature.derivativeCurvature (metric (CompactBundleCover.centers i))
        (source G c hT i hInside w orbit O t ht).image x a.2.2 a.1 a.2.1‖^2)
      (domainMeasure (ball b₀ r₀)) := by
  let C := source G c hT i hInside w orbit O t ht
  exact NodeIntrinsicCubicEnergy.source_component_integrable (CompactBundleCover.patches i) hInside (O.node t)
    (sourceGauge G c i hInside w orbit) C.image C.smooth C.equation hr₀ a

end PositiveSource

theorem left_source_cubic_le (a : Family G c δ hδ u v) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    sourceCubic G c hT a.1 (inside G c δ hδ u v a) u (orbitU a.1)
      (outputs G c δ hδ u v hT orbitU orbitV a).left t ht≤
      δ*quadratic G c hT a.1 (inside G c δ hδ u v a) u (orbitU a.1)
        (outputs G c δ hδ u v hT orbitU orbitV a).left t ht :=
  sourceCubic_le G c hT a.1 (inside G c δ hδ u v a) u (orbitU a.1)
    (outputs G c δ hδ u v hT orbitU orbitV a).left (positive G c δ hδ u v a) t ht hδ.le
      ((left_curvature_lt G c δ hδ u v hT orbitU orbitV a t).trans (epsilon_lt_cubic rank hδ)).le

theorem right_source_cubic_le (a : Family G c δ hδ u v) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    sourceCubic G c hT a.1 (inside G c δ hδ u v a) v (orbitV a.1)
      (outputs G c δ hδ u v hT orbitU orbitV a).right t ht≤
      δ*quadratic G c hT a.1 (inside G c δ hδ u v a) v (orbitV a.1)
        (outputs G c δ hδ u v hT orbitU orbitV a).right t ht :=
  sourceCubic_le G c hT a.1 (inside G c δ hδ u v a) v (orbitV a.1)
    (outputs G c δ hδ u v hT orbitU orbitV a).right (positive G c δ hδ u v a) t ht hδ.le
      ((right_curvature_lt G c δ hδ u v hT orbitU orbitV a t).trans (epsilon_lt_cubic rank hδ)).le

end
end YangMillsUniqueness.Geometry.UniformParentCubicRealization
