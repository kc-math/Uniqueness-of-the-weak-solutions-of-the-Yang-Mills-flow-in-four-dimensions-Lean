import YangMillsUniqueness.Geometry.GeometricAuxiliaryIntrinsicScalarTime
import YangMillsUniqueness.Geometry.NodeIntrinsicCriticalSobolev

/-! A critical coefficient for the actual auxiliary uniform parent net.
It is not identified with the distinct adaptive comparison-cover coefficient. -/
namespace YangMillsUniqueness.Geometry.GeometricAuxiliaryCriticalCoefficient
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open IntrinsicFourTensorChartTransport IntrinsicNodeSourceIndependence
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Native
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)
  {rank : ℕ} {b : Domain} {r : ℝ} {G : ClosedMatrixGroup rank}
  (hBU : ball b r⊆s.U) (P : DiscreteRelativeGenerator.Node G b r) (Q : NodeSource P) (hr : 0<r)
local notation "μ" => domainMeasure (ball b r)

theorem firstEnergy_sum : NodeIntrinsicCriticalSobolev.firstEnergy s hBU P Q.gauge Q.image Q.smooth=
    ∑ k : Fin 4,∑ i : Fin 4,∑ j : Fin 4,
      ‖NodeIntrinsicCurvatureDerivative.firstMetric s hBU P Q.gauge Q.image Q.smooth i j k‖^2 := by
  unfold NodeIntrinsicCriticalSobolev.firstEnergy
  simp only [Fintype.sum_prod_type]
  exact IntrinsicThreeTensorEnergyTransport.sum_last_first _

theorem secondEnergy_sum : NodeIntrinsicCriticalSobolev.secondEnergy s hBU P Q.gauge Q.image Q.smooth=
    ∑ k : Fin 4,∑ i : Fin 4,∑ j : Fin 4,
      ‖NodeIntrinsicCurvatureDerivative.secondMetric s hBU P Q.gauge Q.image Q.smooth i j k‖^2 := by
  unfold NodeIntrinsicCriticalSobolev.secondEnergy
  simp only [Fintype.sum_prod_type]
  exact IntrinsicThreeTensorEnergyTransport.sum_last_first _

include hr in
theorem first_source_energy :
    IntrinsicThreeTensorEnergyTransport.energy (p := p)
      (IntrinsicThreeTensorEnergyTransport.nodeArray s hBU P Q.gauge Q.image Q.smooth)=
    ∫ x,firstSourceDensity (p := p) Q.image x ∂RiemannianChartVolume.coordinateMeasure p (ball b r) := by
  rw [IntrinsicThreeTensorEnergyTransport.node_energy_eq_actual_integral]
  apply integral_congr_ae
  exact (withDensity_absolutelyContinuous _ _).ae_eq
    (nodeFirstDensity_source_ae s hBU P Q.gauge Q.image Q.smooth Q.equation hr)

private theorem invert_lower {a b x y : ℝ} (ha : 0<a) (hb : 0<b) (h : (a/b)*x≤y) : x≤(b/a)*y := by
  have hi := mul_le_mul_of_nonneg_left h (div_nonneg hb.le ha.le)
  have he : (b/a)*(a/b)=1 := by field_simp
  rwa [←mul_assoc,he,one_mul] at hi

private theorem regroup_multiplicity (A C N L X Y : ℝ) :
    (A*C)*(N*X+L*(N*Y))=(A*C*N)*(X+L*Y) := by ring

private theorem finish_cover_bound {E A C N L X Y U V : ℝ}
    (hAC : 0≤A*C) (hL : 0≤L) (hE : E≤(A*C)*(V+L*U))
    (hU : U≤N*Y) (hV : V≤N*X) : E≤(A*C*N)*(X+L*Y) :=
  hE.trans ((mul_le_mul_of_nonneg_left (add_le_add hV (mul_le_mul_of_nonneg_left hU hL)) hAC).trans_eq
    (regroup_multiplicity A C N L X Y))

private theorem regroup_weight (t C L X Y : ℝ) :
    t*(C*(X+L*Y))=C*(t*X+L*(t*Y)) := by ring

include hr in
theorem firstEnergy_le_source : NodeIntrinsicCriticalSobolev.firstEnergy s hBU P Q.gauge Q.image Q.smooth≤
    (s.traceBound^3/s.densityLower)*
      ∫ x,firstSourceDensity (p := p) Q.image x ∂RiemannianChartVolume.coordinateMeasure p (ball b r) := by
  have h := (IntrinsicThreeTensorEnergyTransport.node_energy_bounds s hBU P Q.gauge Q.image Q.smooth).1
  rw [←firstEnergy_sum s hBU P Q,first_source_energy s hBU P Q hr] at h
  exact invert_lower s.densityLower_pos (pow_pos s.traceBound_pos 3) h

include hr in
theorem secondEnergy_le_source : NodeIntrinsicCriticalSobolev.secondEnergy s hBU P Q.gauge Q.image Q.smooth≤
    (s.traceBound^4/s.densityLower)*
      ∫ x,IntrinsicFourTensorEnergy.sourceDensity (p := p) Q.image x
        ∂RiemannianChartVolume.coordinateMeasure p (ball b r) := by
  have h := (IntrinsicFourTensorEnergy.source_energy_bounds s hBU P Q.gauge Q.image Q.smooth Q.equation hr).1
  rw [←secondEnergy_sum s hBU P Q] at h
  exact invert_lower s.densityLower_pos (pow_pos s.traceBound_pos 4) h
end Native

section Auxiliary
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
local notation "parent" => (CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c))

/-- Only fixed canonical-parent metric constants occur here. -/
def metricConstant : ℝ := 1+∑ i : Index G c,
  ((parent i).traceBound^3/(parent i).densityLower+(parent i).traceBound^4/(parent i).densityLower)
def gammaSquareConstant : ℝ := ∑ i : Index G c,(NodeIntrinsicCriticalSobolev.gammaConstant (rank := rank) (parent i))^2

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem metricConstant_pos : 0<metricConstant G c := by
  have h : 0≤∑ i : Index G c,
      ((parent i).traceBound^3/(parent i).densityLower+(parent i).traceBound^4/(parent i).densityLower) :=
    Finset.sum_nonneg (fun i _ => add_nonneg
      (div_nonneg (pow_nonneg (parent i).traceBound_pos.le 3) (parent i).densityLower_pos.le)
      (div_nonneg (pow_nonneg (parent i).traceBound_pos.le 4) (parent i).densityLower_pos.le))
  unfold metricConstant
  linarith

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem metric_ratio_le (i : Index G c) :
    (parent i).traceBound^3/(parent i).densityLower≤metricConstant G c ∧
    (parent i).traceBound^4/(parent i).densityLower≤metricConstant G c := by
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun j : Index G c => (parent j).traceBound^3/(parent j).densityLower+(parent j).traceBound^4/(parent j).densityLower)
    (fun j _ => add_nonneg
      (div_nonneg (pow_nonneg (parent j).traceBound_pos.le 3) (parent j).densityLower_pos.le)
      (div_nonneg (pow_nonneg (parent j).traceBound_pos.le 4) (parent j).densityLower_pos.le)) (Finset.mem_univ i)
  have h3 : 0≤(parent i).traceBound^3/(parent i).densityLower :=
    div_nonneg (pow_nonneg (parent i).traceBound_pos.le 3) (parent i).densityLower_pos.le
  have h4 : 0≤(parent i).traceBound^4/(parent i).densityLower :=
    div_nonneg (pow_nonneg (parent i).traceBound_pos.le 4) (parent i).densityLower_pos.le
  unfold metricConstant
  constructor <;> linarith

omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem gammaSquareConstant_nonneg : 0≤gammaSquareConstant G c := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem gamma_square_le (i : Index G c) :
    (NodeIntrinsicCriticalSobolev.gammaConstant (rank := rank) (parent i))^2≤gammaSquareConstant G c :=
  Finset.single_le_sum (s := Finset.univ)
    (f := fun j : Index G c => (NodeIntrinsicCriticalSobolev.gammaConstant (rank := rank) (parent j))^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- The parent count enters only through the proved geometric multiplicity. -/
def comparisonConstant : ℝ :=
  12*(SmoothBallSobolev.smoothConstant : ℝ)^2*metricConstant G c*
    (UniformParentCurvatureNet.multiplicityBound G c : ℝ)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem comparisonConstant_nonneg : 0≤comparisonConstant G c := by
  unfold comparisonConstant
  exact mul_nonneg (mul_nonneg (by positivity) (metricConstant_pos G c).le) (Nat.cast_nonneg _)

variable (δ : ℝ) (hδ : 0<δ) {T : ℝ} {z : Initial G c}
  (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
local notation "Family" => UniformParentCubicRealization.Family G c δ hδ u v
local notation "inside" => UniformParentCubicRealization.inside G c δ hδ u v
local notation "radius" => UniformParentCubicRealization.radius G c δ hδ u v
local notation "positive" => UniformParentCubicRealization.positive G c δ hδ u v
local notation "output" => GeometricAuxiliaryIntrinsicScalarEnergy.output G c δ hδ u v hT orbitU orbitV
local notation "hpositive" => GeometricAuxiliaryIntrinsicScalarEnergy.positive_orbit G c δ hδ u v orbitU orbitV
local notation "witness" => GeometricAuxiliaryIntrinsicScalarEnergy.witness G c δ hδ u v hT orbitU orbitV
local notation "localFirst" => GeometricAuxiliaryIntrinsicScalarEnergy.localFirstEnergy G c δ hδ u v hT orbitU orbitV
local notation "localSecond" => GeometricAuxiliaryIntrinsicScalarEnergy.localSecondEnergy G c δ hδ u v hT orbitU orbitV
local notation "Y" => GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy G c δ hδ u v hT orbitU orbitV
local notation "Z" => GeometricAuxiliaryIntrinsicScalarTime.globalSecondEnergy G c δ hδ u v hT orbitU orbitV

/-- This positive lower radius belongs to the actual auxiliary ball family. -/
def lowerRadius : ℝ := Classical.choose (UniformParentCubicRealization.exists_common_lower_radius G c δ hδ u v)
theorem lowerRadius_pos : 0<lowerRadius G c δ hδ u v :=
  (Classical.choose_spec (UniformParentCubicRealization.exists_common_lower_radius G c δ hδ u v)).1
theorem lowerRadius_le (a : Family) : lowerRadius G c δ hδ u v≤radius a :=
  (Classical.choose_spec (UniformParentCubicRealization.exists_common_lower_radius G c δ hδ u v)).2 a

def localCriticalCoefficient (k : Bool) (a : Family) (t : ℝ) : ℝ :=
  ∑ q : NodeIntrinsicCriticalSobolev.Triple,
    ‖IntrinsicCurvatureTimeFields.critical (parent a.1) (inside a) (output k a) (hpositive k a) (positive a)
      q.1 q.2.1 q.2.2 t‖^2

def auxiliaryCriticalCoefficient (k : Bool) (t : ℝ) : ℝ := ∑ a : Family,
  localCriticalCoefficient G c δ hδ u v hT orbitU orbitV k a t

theorem localCriticalCoefficient_nonneg (k : Bool) (a : Family) (t : ℝ) :
    0≤localCriticalCoefficient G c δ hδ u v hT orbitU orbitV k a t := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
theorem auxiliaryCriticalCoefficient_nonneg (k : Bool) (t : ℝ) :
    0≤auxiliaryCriticalCoefficient G c δ hδ u v hT orbitU orbitV k t :=
  Finset.sum_nonneg (fun a _ => localCriticalCoefficient_nonneg G c δ hδ u v hT orbitU orbitV k a t)

theorem localCriticalCoefficient_stronglyMeasurable (k : Bool) (a : Family) :
    StronglyMeasurable (localCriticalCoefficient G c δ hδ u v hT orbitU orbitV k a) :=
  Finset.stronglyMeasurable_fun_sum Finset.univ (fun q _ =>
    (IntrinsicCurvatureTimeFields.critical_stronglyMeasurable (parent a.1) (inside a) (output k a)
      (hpositive k a) (positive a) q.1 q.2.1 q.2.2).norm.pow 2)
theorem auxiliaryCriticalCoefficient_stronglyMeasurable (k : Bool) :
    StronglyMeasurable (auxiliaryCriticalCoefficient G c δ hδ u v hT orbitU orbitV k) :=
  Finset.stronglyMeasurable_fun_sum Finset.univ (fun a _ =>
    localCriticalCoefficient_stronglyMeasurable G c δ hδ u v hT orbitU orbitV k a)

theorem localCriticalCoefficient_zero (k : Bool) (a : Family) {t : ℝ} (ht : t∉Ioc 0 T) :
    localCriticalCoefficient G c δ hδ u v hT orbitU orbitV k a t=0 := by
  unfold localCriticalCoefficient
  simp only [IntrinsicCurvatureTimeFields.critical_zero _ _ _ _ _ ht,norm_zero,zero_pow (by decide : 2≠0),Finset.sum_const_zero]

theorem localCriticalCoefficient_at (k : Bool) (a : Family) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    localCriticalCoefficient G c δ hδ u v hT orbitU orbitV k a t=
      NodeIntrinsicCriticalSobolev.criticalEnergy (parent a.1) (inside a) ((output k a).node t)
        (witness k a t ht).gauge (witness k a t ht).image (witness k a t ht).smooth
        (witness k a t ht).equation (positive a) := by
  have he := IntrinsicCurvatureTimeFields.critical_at (parent a.1) (inside a)
    (output k a) (hpositive k a) (positive a) (show (t : ℝ)∈Ioc 0 T from ⟨ht,t.property.2⟩)
  rw [projIcc_of_mem hT.le t.property] at he
  unfold localCriticalCoefficient NodeIntrinsicCriticalSobolev.criticalEnergy
  exact Finset.sum_congr rfl (fun q _ => congrArg (fun C => ‖C‖^2) (he (witness k a t ht) q.1 q.2.1 q.2.2))

theorem local_source_energy_nonneg (k : Bool) (a : Family) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    0≤localFirst k a t ht ∧ 0≤localSecond k a t ht := by
  unfold GeometricAuxiliaryIntrinsicScalarEnergy.localFirstEnergy GeometricAuxiliaryIntrinsicScalarEnergy.localSecondEnergy
  rw [←(GeometricAuxiliaryIntrinsicScalarEnergy.first_patch_integral G c δ hδ u v hT orbitU orbitV k a t ht).2,
    ←(GeometricAuxiliaryIntrinsicScalarEnergy.second_patch_integral G c δ hδ u v hT orbitU orbitV k a t ht).2]
  exact ⟨integral_nonneg (fun x => (GeometricAuxiliaryIntrinsicScalarEnergy.density_nonneg G c δ hδ u v hT orbitU orbitV k t ht x).1),
    integral_nonneg (fun x => (GeometricAuxiliaryIntrinsicScalarEnergy.density_nonneg G c δ hδ u v hT orbitU orbitV k t ht x).2)⟩

theorem local_firstEnergy_le (k : Bool) (a : Family) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    NodeIntrinsicCriticalSobolev.firstEnergy (parent a.1) (inside a) ((output k a).node t)
      (witness k a t ht).gauge (witness k a t ht).image (witness k a t ht).smooth≤
        metricConstant G c*localFirst k a t ht :=
  (firstEnergy_le_source (parent a.1) (inside a) ((output k a).node t) (witness k a t ht) (positive a)).trans
    (mul_le_mul_of_nonneg_right (metric_ratio_le G c a.1).1
      (local_source_energy_nonneg G c δ hδ u v hT orbitU orbitV k a t ht).1)

theorem local_secondEnergy_le (k : Bool) (a : Family) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    NodeIntrinsicCriticalSobolev.secondEnergy (parent a.1) (inside a) ((output k a).node t)
      (witness k a t ht).gauge (witness k a t ht).image (witness k a t ht).smooth≤
        metricConstant G c*localSecond k a t ht :=
  (secondEnergy_le_source (parent a.1) (inside a) ((output k a).node t) (witness k a t ht) (positive a)).trans
    (mul_le_mul_of_nonneg_right (metric_ratio_le G c a.1).2
      (local_source_energy_nonneg G c δ hδ u v hT orbitU orbitV k a t ht).2)

def lowerOrderConstant : ℝ := gammaSquareConstant G c+4/(lowerRadius G c δ hδ u v)^2

theorem lowerOrderConstant_nonneg : 0≤lowerOrderConstant G c δ hδ u v :=
  add_nonneg (gammaSquareConstant_nonneg G c) (div_nonneg (by norm_num) (sq_nonneg _))

theorem local_lowerOrder_le (a : Family) :
    (NodeIntrinsicCriticalSobolev.gammaConstant (rank := rank) (parent a.1))^2+4/(radius a)^2≤
      lowerOrderConstant G c δ hδ u v := by
  have hsq := pow_le_pow_left₀ (lowerRadius_pos G c δ hδ u v).le (lowerRadius_le G c δ hδ u v a) 2
  exact add_le_add (gamma_square_le G c a.1)
    (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (lowerRadius_pos G c δ hδ u v)) hsq)

theorem localCriticalCoefficient_le (k : Bool) (a : Family) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    localCriticalCoefficient G c δ hδ u v hT orbitU orbitV k a t≤
      (12*(SmoothBallSobolev.smoothConstant : ℝ)^2*metricConstant G c)*
        (localSecond k a t ht+lowerOrderConstant G c δ hδ u v*localFirst k a t ht) := by
  rw [localCriticalCoefficient_at G c δ hδ u v hT orbitU orbitV k a t ht]
  have hc := NodeIntrinsicCriticalSobolev.criticalEnergy_le_uniform (parent a.1) (inside a)
    ((output k a).node t) (witness k a t ht).gauge (witness k a t ht).image (witness k a t ht).smooth
    (witness k a t ht).equation (positive a) ((output k a).small t)
  have hf := local_firstEnergy_le G c δ hδ u v hT orbitU orbitV k a t ht
  have hs := local_secondEnergy_le G c δ hδ u v hT orbitU orbitV k a t ht
  have hl := local_lowerOrder_le G c δ hδ u v a
  have hfirst := NodeIntrinsicCriticalSobolev.firstEnergy_nonneg (parent a.1) (inside a)
    ((output k a).node t) (witness k a t ht).gauge (witness k a t ht).image (witness k a t ht).smooth
  have hmul := (mul_le_mul_of_nonneg_right hl hfirst).trans
    (mul_le_mul_of_nonneg_left hf (lowerOrderConstant_nonneg G c δ hδ u v))
  exact hc.trans ((mul_le_mul_of_nonneg_left (add_le_add hs hmul) (by positivity)).trans_eq (by ring))


theorem auxiliaryCriticalCoefficient_zero (k : Bool) {t : ℝ} (ht : t∉Ioc 0 T) :
    auxiliaryCriticalCoefficient G c δ hδ u v hT orbitU orbitV k t=0 :=
  Finset.sum_eq_zero (fun a _ => localCriticalCoefficient_zero G c δ hδ u v hT orbitU orbitV k a ht)

theorem auxiliaryCriticalCoefficient_le_positive (k : Bool) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    auxiliaryCriticalCoefficient G c δ hδ u v hT orbitU orbitV k t≤comparisonConstant G c*
      (GeometricAuxiliaryIntrinsicScalarEnergy.secondEnergy G c δ hδ u v hT orbitU orbitV k t ht+
        lowerOrderConstant G c δ hδ u v*
          GeometricAuxiliaryIntrinsicScalarEnergy.firstEnergy G c δ hδ u v hT orbitU orbitV k t ht) := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun (a : Family) _ =>
    localCriticalCoefficient_le G c δ hδ u v hT orbitU orbitV k a t ht)
  have he : auxiliaryCriticalCoefficient G c δ hδ u v hT orbitU orbitV k t≤
      (12*(SmoothBallSobolev.smoothConstant : ℝ)^2*metricConstant G c)*
        ((∑ a : Family,localSecond k a t ht)+lowerOrderConstant G c δ hδ u v*(∑ a : Family,localFirst k a t ht)) := by
    simpa only [auxiliaryCriticalCoefficient,Finset.mul_sum,Finset.sum_add_distrib,mul_add,mul_assoc] using hs
  have hf := (GeometricAuxiliaryIntrinsicScalarEnergy.first_cover_bounds G c δ hδ u v hT orbitU orbitV k t ht).2
  have hz := (GeometricAuxiliaryIntrinsicScalarEnergy.second_cover_bounds G c δ hδ u v hT orbitU orbitV k t ht).2
  have hAC : 0≤12*(SmoothBallSobolev.smoothConstant : ℝ)^2*metricConstant G c :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (metricConstant_pos G c).le
  exact finish_cover_bound (A := 12*(SmoothBallSobolev.smoothConstant : ℝ)^2) (C := metricConstant G c)
    (N := (UniformParentCurvatureNet.multiplicityBound G c : ℝ)) (L := lowerOrderConstant G c δ hδ u v)
    hAC (lowerOrderConstant_nonneg G c δ hδ u v) he hf hz

/-- Actual uniform-N0 bound on the SAME canonical auxiliary fields at every time. -/
theorem auxiliaryCriticalCoefficient_le (k : Bool) (t : ℝ) :
    auxiliaryCriticalCoefficient G c δ hδ u v hT orbitU orbitV k t≤comparisonConstant G c*
      (Z k t+lowerOrderConstant G c δ hδ u v*Y k t) := by
  by_cases ht : t∈Ioc 0 T
  · simp only [GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy,
      GeometricAuxiliaryIntrinsicScalarTime.globalSecondEnergy,dite_eq_left ht]
    exact auxiliaryCriticalCoefficient_le_positive G c δ hδ u v hT orbitU orbitV k ⟨t,ht.1.le,ht.2⟩ ht.1
  · rw [auxiliaryCriticalCoefficient_zero G c δ hδ u v hT orbitU orbitV k ht]
    simp only [GeometricAuxiliaryIntrinsicScalarTime.globalFirstEnergy,
      GeometricAuxiliaryIntrinsicScalarTime.globalSecondEnergy,dite_eq_right ht,mul_zero,add_zero,le_refl]

/-- Weighted L1 is conditional on the actual weighted global energies. -/
theorem weighted_auxiliaryCriticalCoefficient_integrable (k : Bool)
    (hY : IntegrableOn (fun t => t*Y k t) (Icc 0 T))
    (hZ : IntegrableOn (fun t => t*Z k t) (Icc 0 T)) :
    IntegrableOn (fun t => t*auxiliaryCriticalCoefficient G c δ hδ u v hT orbitU orbitV k t) (Icc 0 T) := by
  have hmajor := (hZ.add (hY.const_mul (lowerOrderConstant G c δ hδ u v))).const_mul (comparisonConstant G c)
  apply hmajor.mono' (stronglyMeasurable_id.mul
    (auxiliaryCriticalCoefficient_stronglyMeasurable G c δ hδ u v hT orbitU orbitV k)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change ‖t*auxiliaryCriticalCoefficient G c δ hδ u v hT orbitU orbitV k t‖≤
    comparisonConstant G c*(t*Z k t+lowerOrderConstant G c δ hδ u v*(t*Y k t))
  rw [Real.norm_of_nonneg (mul_nonneg ht.1
    (auxiliaryCriticalCoefficient_nonneg G c δ hδ u v hT orbitU orbitV k t))]
  exact (mul_le_mul_of_nonneg_left
    (auxiliaryCriticalCoefficient_le G c δ hδ u v hT orbitU orbitV k t) ht.1).trans_eq
      (regroup_weight t (comparisonConstant G c) (lowerOrderConstant G c δ hδ u v) (Z k t) (Y k t))

end Auxiliary


end
end YangMillsUniqueness.Geometry.GeometricAuxiliaryCriticalCoefficient
