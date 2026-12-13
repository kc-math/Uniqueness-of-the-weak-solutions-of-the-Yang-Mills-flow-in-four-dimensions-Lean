import YangMillsUniqueness.Geometry.IntrinsicThreeTensorChartTransport
import YangMillsUniqueness.Geometry.IntrinsicPatchEnergy
import YangMillsUniqueness.Geometry.RiemannianPatchIntegral
import YangMillsUniqueness.Geometry.MetricPatchSubdomain

/-! Scalar energy of the SAME intrinsic curvature derivative: actual
chart covariance and parent-patch metric/volume comparisons. -/
namespace YangMillsUniqueness.Geometry.IntrinsicThreeTensorEnergyTransport
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric ManifoldSobolevChart
open IntrinsicThreeTensorChartTransport
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def rawNormSq (C : Fin 4 → Fin 4 → Fin 4 → V) : ℝ := ∑ k : Fin 4,∑ i : Fin 4,∑ j : Fin 4,‖C k i j‖^2

omit [InnerProductSpace ℝ V] in
theorem rawNormSq_nonneg (C : Fin 4 → Fin 4 → Fin 4 → V) : 0≤rawNormSq C :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

theorem sum_first_last {W : Type*} [AddCommMonoid W] (f : Fin 4 → Fin 4 → Fin 4 → W) :
    (∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,f a b c)=∑ b : Fin 4,∑ c : Fin 4,∑ a : Fin 4,f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b _ => Finset.sum_comm)

theorem sum_last_first {W : Type*} [AddCommMonoid W] (f : Fin 4 → Fin 4 → Fin 4 → W) :
    (∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,f a b c)=∑ c : Fin 4,∑ a : Fin 4,∑ b : Fin 4,f a b c := by
  calc
    _ = ∑ a : Fin 4,∑ c : Fin 4,∑ b : Fin 4,f a b c := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

section Frame
variable {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [TopologicalSpace (TotalSpace Domain E)] [∀ b,NormedAddCommGroup (E b)]
  [∀ b,InnerProductSpace ℝ (E b)] [∀ b,CompleteSpace (E b)] [FiberBundle Domain E]
  (e : Trivialization Domain (π Domain E)) [e.IsLinear ℝ]

omit [∀ b,CompleteSpace (E b)] in
theorem three_ext_frame {b : B} (hb : b∈e.baseSet)
    (P Q : E b →L[ℝ] E b →L[ℝ] E b →L[ℝ] V)
    (h : ∀ k i j : Fin 4,P (BundleCoordinateGram.frame e b k) (BundleCoordinateGram.frame e b i)
      (BundleCoordinateGram.frame e b j)=Q (BundleCoordinateGram.frame e b k)
        (BundleCoordinateGram.frame e b i) (BundleCoordinateGram.frame e b j)) : P=Q := by
  apply ContinuousLinearMap.ext
  intro v₁
  apply ContinuousLinearMap.ext
  intro v₂
  apply ContinuousLinearMap.ext
  intro v₃
  rw [BundleCotangentMetric.frame_expand e hb v₁,BundleCotangentMetric.frame_expand e hb v₂,
    BundleCotangentMetric.frame_expand e hb v₃]
  simp only [map_sum,map_smul,sum_apply,smul_apply]
  simp_rw [h]

theorem three_upper {b : B} (hb : b∈e.baseSet) (u : OrthonormalBasis (Fin 4) ℝ (E b))
    (C : Fin 4 → Fin 4 → Fin 4 → V) :
    (∑ a : Fin 4,∑ d : Fin 4,∑ f : Fin 4,‖threeTensor e b C (u a) (u d) (u f)‖^2)≤
      (FrameTraceComparison.inverseTrace e b)^3*rawNormSq C := by
  rw [sum_first_last]
  simp_rw [threeTensor_apply]
  calc
    _ ≤ ∑ d : Fin 4,∑ f : Fin 4,FrameTraceComparison.inverseTrace e b*
      (∑ k : Fin 4,‖BundleCotangentMetric.tensor e b (C k) (u d) (u f)‖^2) :=
      Finset.sum_le_sum (fun d _ => Finset.sum_le_sum (fun f _ => FrameTraceComparison.one_upper e hb u _))
    _ = FrameTraceComparison.inverseTrace e b*
      (∑ k : Fin 4,∑ d : Fin 4,∑ f : Fin 4,‖BundleCotangentMetric.tensor e b (C k) (u d) (u f)‖^2) := by
      simp_rw [←Finset.mul_sum]
      rw [sum_last_first]
    _ ≤ FrameTraceComparison.inverseTrace e b*
      (∑ k : Fin 4,(FrameTraceComparison.inverseTrace e b)^2*
        (∑ i : Fin 4,∑ j : Fin 4,‖C k i j‖^2)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => FrameTraceComparison.tensor_upper e hb u (C k)))
        (FrameTraceComparison.inverseTrace_nonneg e hb)
    _ = _ := by rw [←Finset.mul_sum]; simp only [rawNormSq]; ring

omit [∀ b,CompleteSpace (E b)] in
theorem three_lower {b : B} (hb : b∈e.baseSet) (u : OrthonormalBasis (Fin 4) ℝ (E b))
    (C : Fin 4 → Fin 4 → Fin 4 → V) : rawNormSq C≤
      (FrameTraceComparison.trace e b)^3*
        (∑ a : Fin 4,∑ d : Fin 4,∑ f : Fin 4,‖threeTensor e b C (u a) (u d) (u f)‖^2) := by
  calc
    _ ≤ ∑ k : Fin 4,(FrameTraceComparison.trace e b)^2*
      (∑ d : Fin 4,∑ f : Fin 4,‖BundleCotangentMetric.tensor e b (C k) (u d) (u f)‖^2) :=
      Finset.sum_le_sum (fun k _ => FrameTraceComparison.tensor_lower e hb u (C k))
    _ = (FrameTraceComparison.trace e b)^2*
      (∑ d : Fin 4,∑ f : Fin 4,∑ k : Fin 4,‖BundleCotangentMetric.tensor e b (C k) (u d) (u f)‖^2) := by
      rw [←Finset.mul_sum,sum_first_last]
    _ ≤ (FrameTraceComparison.trace e b)^2*
      (∑ d : Fin 4,∑ f : Fin 4,FrameTraceComparison.trace e b*
        (∑ a : Fin 4,‖threeTensor e b C (u a) (u d) (u f)‖^2)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro d _
      apply Finset.sum_le_sum
      intro f _
      simpa only [threeTensor_apply] using FrameTraceComparison.one_lower e hb u
        (fun k => BundleCotangentMetric.tensor e b (C k) (u d) (u f))
    _ = _ := by
      simp_rw [←Finset.mul_sum]
      rw [sum_last_first]
      ring
end Frame

def chartPull (J : C2ChartCoefficients.Jacobian) (C : Fin 4 → Fin 4 → Fin 4 → V) (k i j : Fin 4) : V :=
  ∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,(J k a*J i b*J j c) • C a b c

section Chart
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  (p q : M)
local instance tangentComplete (x : M) : CompleteSpace (TangentSpace I x) := tangent_completeSpace x

local notation "ep" => trivializationAt Domain (TangentSpace I) p
local notation "eq" => trivializationAt Domain (TangentSpace I) q

theorem actual_threeTensor_chart {x : M} (hp : x∈(chartAt Domain p).source) (hq : x∈(chartAt Domain q).source)
    (C : Fin 4 → Fin 4 → Fin 4 → V) :
    threeTensor ep x (chartPull (fun k a => (fderiv ℝ (transition p q) (chartAt Domain p x) (EuclideanSpace.single k 1)) a) C)=
      threeTensor eq x C := by
  apply three_ext_frame ep hp
  intro k i j
  rw [threeTensor_on_frame ep hp]
  change _ = threeTensor eq x C (frame p x k) (frame p x i) (frame p x j)
  rw [BundleOneFormTransition.tangent_frame_expansion p q hp hq k,
    BundleOneFormTransition.tangent_frame_expansion p q hp hq i,
    BundleOneFormTransition.tangent_frame_expansion p q hp hq j]
  simp only [chartPull,map_sum,map_smul,sum_apply,smul_apply,
    Finset.smul_sum,smul_smul,frame,threeTensor_on_frame eq hq,mul_assoc]
  rw [sum_reverse]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  ring

theorem actual_contraction_chart {x : M} (hp : x∈(chartAt Domain p).source) (hq : x∈(chartAt Domain q).source)
    (C : Fin 4 → Fin 4 → Fin 4 → V) :
    threeContraction ((metric p (chartAt Domain p x))⁻¹)
      (chartPull (fun k a => (fderiv ℝ (transition p q) (chartAt Domain p x) (EuclideanSpace.single k 1)) a) C)
      (chartPull (fun k a => (fderiv ℝ (transition p q) (chartAt Domain p x) (EuclideanSpace.single k 1)) a) C)=
      threeContraction ((metric q (chartAt Domain q x))⁻¹) C C := by
  have hgp : metric p (chartAt Domain p x)=BundleCoordinateGram.gram ep x :=
    congrArg (gram p) ((chartAt Domain p).left_inv hp)
  have hgq : metric q (chartAt Domain q x)=BundleCoordinateGram.gram eq x :=
    congrArg (gram q) ((chartAt Domain q).left_inv hq)
  rw [hgp,hgq,←threeTensor_pairing_eq_inverse ep hp (orthonormalFrame x),
    ←threeTensor_pairing_eq_inverse eq hq (orthonormalFrame x)]
  rw [actual_threeTensor_chart p q hp hq]
variable {rank : ℕ} (w : C2ChartCoefficients.Window2)
  (hS : w.chart.source⊆(transition p q).source) (hA : EqOn w.chart (transition p q) w.chart.source)

include hS hA in
theorem actual_window_contraction {y : Domain} (hy : y∈w.chart.source) (C : Fin 4 → Fin 4 → Fin 4 → V) :
    threeContraction ((metric p y)⁻¹) (chartPull (C2ChartCoefficients.jacobian w y) C)
      (chartPull (C2ChartCoefficients.jacobian w y) C)=
    threeContraction ((metric q (w.chart y))⁻¹) C C := by
  have he : (w.chart : Domain → Domain) =ᶠ[𝓝 y] (transition p q) :=
    Filter.Eventually.mono (w.chart.open_source.mem_nhds hy) (fun _ hz => hA hz)
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have hc := actual_contraction_chart p q ((chartAt Domain p).map_target (hS hy).1) (hS hy).2 C
  rw [(chartAt Domain p).right_inv (hS hy).1] at hc
  have hv : chartAt Domain q ((chartAt Domain p).symm y)=w.chart y := (hA hy).symm
  rw [hv,←hd] at hc
  exact hc

variable {r T ρ : ℝ} {b : Domain} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t)) (hr : 0<r)
  (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source) (hImage : w.toWindow.image⊆ball b r)

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
include hS hA in
theorem actual_corrected_energy_ae {t : ℝ} (ht : t∈Ioc 0 T) :
    (fun y => threeContraction ((metric p y)⁻¹) (chartCorrected p w O hpositive hr hSmooth hImage t y)
      (chartCorrected p w O hpositive hr hSmooth hImage t y)) =ᵐ[w.sourceMeasure]
    fun y => threeContraction ((metric q (NonlinearChartMeasure.point w.chart y))⁻¹)
      (nativeCorrected q O hpositive hr t (NonlinearChartMeasure.point w.chart y))
      (nativeCorrected q O hpositive hr t (NonlinearChartMeasure.point w.chart y)) := by
  filter_upwards [ae_all_iff.mpr (fun k : Fin 4 => ae_all_iff.mpr (fun i : Fin 4 => ae_all_iff.mpr
    (fun j : Fin 4 => chartCorrected_transport_ae p q w hS hA O hpositive hr hSmooth hImage ht k i j))),
    ae_restrict_mem w.open_patch.measurableSet] with y hc hy
  have hC : chartCorrected p w O hpositive hr hSmooth hImage t y=
      pullThree (C2ChartCoefficients.jacobian w y)
        (nativeCorrected q O hpositive hr t (NonlinearChartMeasure.point w.chart y)) :=
    funext (fun k => funext (fun i => funext (fun j => hc k i j)))
  rw [hC,NonlinearChartMeasure.point_eq w.chart (w.patch_source hy)]
  exact actual_window_contraction p q w hS hA (w.patch_source hy) _

include hS hA in
theorem actual_coordinate_change :
    Measure.map (NonlinearChartMeasure.point w.chart) (RiemannianChartVolume.coordinateMeasure p w.U)=
      RiemannianChartVolume.coordinateMeasure q w.toWindow.image := by
  have himage : w.toWindow.image=transition p q '' w.U := by
    exact Set.image_congr (fun y hy => hA (w.patch_source hy))
  calc
    _ = Measure.map (NonlinearChartMeasure.point (transition p q))
        (RiemannianChartVolume.coordinateMeasure p w.U) := by
      apply Measure.map_congr
      apply (withDensity_absolutelyContinuous _ _).ae_eq
      filter_upwards [ae_restrict_mem w.open_patch.measurableSet] with y hy
      rw [NonlinearChartMeasure.point_eq w.chart (w.patch_source hy),
        NonlinearChartMeasure.point_eq (transition p q) (hS (w.patch_source hy)),hA (w.patch_source hy)]
    _ = RiemannianChartVolume.coordinateMeasure q (transition p q '' w.U) :=
      RiemannianChartVolume.coordinate_change p q w.open_patch (fun _ hy => hS (w.patch_source hy))
    _ = _ := congrArg (RiemannianChartVolume.coordinateMeasure q) himage.symm

end Chart

section ParentPatch
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)
local instance tangentCompletePatch (x : M) : CompleteSpace (TangentSpace I x) := tangent_completeSpace x

theorem parent_lower_coefficient_pos : 0<s.densityLower/s.traceBound^3 :=
  div_pos s.densityLower_pos (pow_pos s.traceBound_pos 3)

theorem parent_three_lower {y : Domain} (hy : y∈s.K) (C : Fin 4 → Fin 4 → Fin 4 → V) :
    rawNormSq C≤s.traceBound^3*threeContraction ((metric p y)⁻¹) C C := by
  have h := three_lower (trivializationAt Domain (TangentSpace I) p)
    ((chartAt Domain p).map_target (s.compact_target hy)) (orthonormalFrame _) C
  rw [←three_intrinsic p (s.compact_target hy)] at h
  change rawNormSq C≤(s.trace y)^3*threeContraction ((metric p y)⁻¹) C C at h
  have htrace : 0≤s.trace y := FrameTraceComparison.trace_nonneg
    (trivializationAt Domain (TangentSpace I) p) ((chartAt Domain p).symm y)
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ htrace (s.trace_le_bound hy) 3) (three_nonneg p (s.compact_target hy) C))

theorem parent_three_upper {y : Domain} (hy : y∈s.K) (C : Fin 4 → Fin 4 → Fin 4 → V) :
    threeContraction ((metric p y)⁻¹) C C≤s.inverseTraceBound^3*rawNormSq C := by
  have h := three_upper (trivializationAt Domain (TangentSpace I) p)
    ((chartAt Domain p).map_target (s.compact_target hy)) (orthonormalFrame _) C
  rw [←three_intrinsic p (s.compact_target hy)] at h
  change threeContraction ((metric p y)⁻¹) C C≤(s.inverseTrace y)^3*rawNormSq C at h
  have htrace : 0≤s.inverseTrace y := FrameTraceComparison.inverseTrace_nonneg
    (trivializationAt Domain (TangentSpace I) p) ((chartAt Domain p).map_target (s.compact_target hy))
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ htrace (s.inverseTrace_le_bound hy) 3) (rawNormSq_nonneg C))

theorem parent_weighted_bounds {y : Domain} (hy : y∈s.K) (C : Fin 4 → Fin 4 → Fin 4 → V) :
    (s.densityLower/s.traceBound^3)*rawNormSq C≤
      RiemannianChartVolume.density p y*threeContraction ((metric p y)⁻¹) C C ∧
    RiemannianChartVolume.density p y*threeContraction ((metric p y)⁻¹) C C≤
      (s.densityUpper*s.inverseTraceBound^3)*rawNormSq C := by
  exact WeightedQuadraticEnergy.weighted_bounds (pow_pos s.traceBound_pos 3) s.densityLower_pos s.densityUpper_pos
    (three_nonneg p (s.compact_target hy) C) (s.densityLower_le hy) (s.density_le_upper hy)
    (parent_three_lower s hy C) (parent_three_upper s hy C)

variable {Ω : Set Domain} (hΩ : MeasurableSet Ω) (hΩK : Ω⊆s.K)

include s hΩ hΩK in
theorem contraction_aestronglyMeasurable (C : Domain → Fin 4 → Fin 4 → Fin 4 → V)
    (hC : ∀ k i j,AEStronglyMeasurable (fun y => C y k i j) (domainMeasure Ω)) :
    AEStronglyMeasurable (fun y => threeContraction ((metric p y)⁻¹) (C y) (C y)) (domainMeasure Ω) := by
  let g : Domain → Matrix (Fin 4) (Fin 4) ℝ := fun y i j => s.inverseCoefficient i j y
  have hm : AEStronglyMeasurable (fun y => threeContraction (g y) (C y) (C y)) (domainMeasure Ω) := by
    unfold threeContraction
    apply Finset.aestronglyMeasurable_fun_sum
    intro k _
    apply Finset.aestronglyMeasurable_fun_sum
    intro l _
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    apply Finset.aestronglyMeasurable_fun_sum
    intro a _
    apply Finset.aestronglyMeasurable_fun_sum
    intro j _
    apply Finset.aestronglyMeasurable_fun_sum
    intro b _
    exact (((s.inverseCoefficient_measurable k l).aestronglyMeasurable.mul
      (s.inverseCoefficient_measurable i a).aestronglyMeasurable).mul
      (s.inverseCoefficient_measurable j b).aestronglyMeasurable).mul ((hC k i j).inner (hC l a b))
  apply hm.congr
  filter_upwards [ae_restrict_mem hΩ] with y hy
  have hg : g y=(metric p y)⁻¹ := by
    funext i j
    dsimp only [g,IntrinsicMetricPatch.Patch.inverseCoefficient]
    rw [ite_eq_left (s.compact_target (hΩK hy))]
  rw [hg]

abbrev ThreeFiber (V : Type*) := PiLp 2 (fun _ : Fin 4 => PiLp 2 (fun _ : Fin 4 => PiLp 2 (fun _ : Fin 4 => V)))
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩

def energyIntegrand (C : Lp (ThreeFiber V) 2 (domainMeasure Ω)) (y : Domain) : ℝ :=
  RiemannianChartVolume.density p y*threeContraction ((metric p y)⁻¹) (fun k i j => C y k i j) (fun k i j => C y k i j)
def energy (C : Lp (ThreeFiber V) 2 (domainMeasure Ω)) : ℝ := ∫ y,energyIntegrand (p := p) C y ∂domainMeasure Ω

include hΩ hΩK in
theorem energy_integrable_and_bounds (C : Lp (ThreeFiber V) 2 (domainMeasure Ω)) :
    Integrable (energyIntegrand (p := p) C) (domainMeasure Ω) ∧
      (s.densityLower/s.traceBound^3)*‖C‖^2≤energy (p := p) C ∧
      energy (p := p) C≤(s.densityUpper*s.inverseTraceBound^3)*‖C‖^2 := by
  have hC (k i j : Fin 4) : AEStronglyMeasurable (fun y => C y k i j) (domainMeasure Ω) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => V) j).continuous.comp_aestronglyMeasurable
      ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => PiLp 2 (fun _ : Fin 4 => V)) i).continuous.comp_aestronglyMeasurable
        ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => PiLp 2 (fun _ : Fin 4 => PiLp 2 (fun _ : Fin 4 => V))) k).continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable C)))
  have hm := (RiemannianChartVolume.density_measurable p).aestronglyMeasurable.mul
    (contraction_aestronglyMeasurable s hΩ hΩK (fun y k i j => C y k i j) hC)
  apply WeightedQuadraticEnergy.integral_bounds (domainMeasure Ω) C (energyIntegrand (p := p) C) hm
    (div_nonneg s.densityLower_pos.le (pow_pos s.traceBound_pos 3).le)
  filter_upwards [ae_restrict_mem hΩ] with y hy
  simpa only [energyIntegrand,rawNormSq,PiLp.norm_sq_eq_of_L2] using parent_weighted_bounds s (hΩK hy) (fun k i j => C y k i j)

theorem energy_eq_coordinate_integral (C : Lp (ThreeFiber V) 2 (domainMeasure Ω)) :
    energy (p := p) C=∫ y,threeContraction ((metric p y)⁻¹) (fun k i j => C y k i j) (fun k i j => C y k i j) ∂RiemannianChartVolume.coordinateMeasure p Ω := by
  simpa only [energy,energyIntegrand,smul_eq_mul] using
    (RiemannianChartVolume.coordinate_integral p Ω (fun y => threeContraction ((metric p y)⁻¹) (fun k i j => C y k i j) (fun k i j => C y k i j))).symm

include hΩ hΩK in
theorem coordinate_integrable (C : Lp (ThreeFiber V) 2 (domainMeasure Ω)) :
    Integrable (fun y => threeContraction ((metric p y)⁻¹) (fun k i j => C y k i j) (fun k i j => C y k i j)) (RiemannianChartVolume.coordinateMeasure p Ω) := by
  apply (integrable_withDensity_iff_integrable_smul'
    (RiemannianChartVolume.density_measurable p).ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mpr
  apply (energy_integrable_and_bounds s hΩ hΩK C).1.congr
  exact Eventually.of_forall (fun y => by
    simp only [ENNReal.toReal_ofReal (RiemannianChartVolume.density_nonneg p y),smul_eq_mul,energyIntegrand])
end ParentPatch

section ActualNode
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p) {b : Domain} {r : ℝ}
  (hBU : ball b r⊆s.U) {G : ClosedMatrixGroup rank}
  (P : DiscreteRelativeGenerator.Node G b r) (R : SobolevGroupGauge.Data G b r)
  (B : MatrixConnection rank) (hB : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
local notation "μ" => domainMeasure (ball b r)
local notation "C" => NodeIntrinsicCurvatureDerivative.firstMetric s hBU P R B hB
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩

def nodeArray : Lp (ThreeFiber (MatrixFiber rank)) 2 μ :=
  HilbertArrayLp.assemble μ 2 (fun k : Fin 4 => HilbertArrayLp.assemble μ 2 (fun i : Fin 4 =>
    HilbertArrayLp.assemble μ 2 (fun j : Fin 4 => C i j k)))

theorem nodeArray_ae : ∀ᵐ y ∂μ,∀ k i j : Fin 4,nodeArray s hBU P R B hB y k i j=C i j k y := by
  filter_upwards [HilbertArrayLp.assemble_ae μ 2 (fun k : Fin 4 => HilbertArrayLp.assemble μ 2 (fun i : Fin 4 =>
      HilbertArrayLp.assemble μ 2 (fun j : Fin 4 => C i j k))),
    ae_all_iff.mpr (fun k : Fin 4 => HilbertArrayLp.assemble_ae μ 2 (fun i : Fin 4 =>
      HilbertArrayLp.assemble μ 2 (fun j : Fin 4 => C i j k))),
    ae_all_iff.mpr (fun k : Fin 4 => ae_all_iff.mpr (fun i : Fin 4 =>
      HilbertArrayLp.assemble_ae μ 2 (fun j : Fin 4 => C i j k)))] with y h1 h2 h3
  intro k i j
  dsimp only [nodeArray]
  rw [h1]
  simp only [PiLp.toLp_apply]
  rw [h2 k]
  simp only [PiLp.toLp_apply]
  rw [h3 k i]

theorem norm_nodeArray_sq : ‖nodeArray s hBU P R B hB‖^2=∑ k : Fin 4,∑ i : Fin 4,∑ j : Fin 4,‖C i j k‖^2 := by
  dsimp only [nodeArray]
  simp_rw [HilbertArrayLp.norm_assemble_two_sq]

theorem node_energy_bounds :
    (s.densityLower/s.traceBound^3)*(∑ k : Fin 4,∑ i : Fin 4,∑ j : Fin 4,‖C i j k‖^2)≤
      energy (p := p) (nodeArray s hBU P R B hB) ∧
    energy (p := p) (nodeArray s hBU P R B hB)≤
      (s.densityUpper*s.inverseTraceBound^3)*(∑ k : Fin 4,∑ i : Fin 4,∑ j : Fin 4,‖C i j k‖^2) := by
  have h := (energy_integrable_and_bounds s measurableSet_ball (hBU.trans s.patch_compact) (nodeArray s hBU P R B hB)).2
  rwa [norm_nodeArray_sq s hBU P R B hB] at h

theorem node_energy_eq_actual_integral :
    energy (p := p) (nodeArray s hBU P R B hB)=
      ∫ y,threeContraction ((metric p y)⁻¹) (fun k i j => C i j k y) (fun k i j => C i j k y)
        ∂RiemannianChartVolume.coordinateMeasure p (ball b r) := by
  rw [energy_eq_coordinate_integral]
  apply integral_congr_ae
  apply (withDensity_absolutelyContinuous _ _).ae_eq
  filter_upwards [nodeArray_ae s hBU P R B hB] with y hy
  have he : nodeArray s hBU P R B hB y=WithLp.toLp 2 (fun k : Fin 4 => WithLp.toLp 2 (fun i : Fin 4 =>
      WithLp.toLp 2 (fun j : Fin 4 => C i j k y))) := by
    apply PiLp.ext
    intro k
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    exact hy k i j
  rw [he]

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M]

def manifoldDensity (x : M) : ℝ := threeContraction ((metric p (chartAt Domain p x))⁻¹)
  (fun k i j => nodeArray s hBU P R B hB (chartAt Domain p x) k i j)
  (fun k i j => nodeArray s hBU P R B hB (chartAt Domain p x) k i j)

theorem node_manifold_integral :
    IntegrableOn (manifoldDensity s hBU P R B hB) (MetricPatchSubdomain.patch s isOpen_ball hBU).region
      (RiemannianVolume.volume (M := M)) ∧
    (∫ x in (MetricPatchSubdomain.patch s isOpen_ball hBU).region,manifoldDensity s hBU P R B hB x
      ∂RiemannianVolume.volume)=energy (p := p) (nodeArray s hBU P R B hB) := by
  have hi := coordinate_integrable s measurableSet_ball (hBU.trans s.patch_compact) (nodeArray s hBU P R B hB)
  have h := RiemannianPatchIntegral.realization (MetricPatchSubdomain.patch s isOpen_ball hBU)
    (manifoldDensity s hBU P R B hB)
    (fun y => threeContraction ((metric p y)⁻¹) (fun k i j => nodeArray s hBU P R B hB y k i j)
      (fun k i j => nodeArray s hBU P R B hB y k i j)) hi (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      dsimp only [manifoldDensity]
      rw [(chartAt Domain p).right_inv (s.patch_target (hBU hy))])
  exact ⟨h.1,h.2.trans (energy_eq_coordinate_integral (p := p) (nodeArray s hBU P R B hB)).symm⟩

theorem node_manifold_integral_bounds :
    (s.densityLower/s.traceBound^3)*(∑ k : Fin 4,∑ i : Fin 4,∑ j : Fin 4,‖C i j k‖^2)≤
      (∫ x in (MetricPatchSubdomain.patch s isOpen_ball hBU).region,manifoldDensity s hBU P R B hB x
        ∂RiemannianVolume.volume) ∧
    (∫ x in (MetricPatchSubdomain.patch s isOpen_ball hBU).region,manifoldDensity s hBU P R B hB x
      ∂RiemannianVolume.volume)≤
      (s.densityUpper*s.inverseTraceBound^3)*(∑ k : Fin 4,∑ i : Fin 4,∑ j : Fin 4,‖C i j k‖^2) := by
  rw [(node_manifold_integral s hBU P R B hB).2]
  exact node_energy_bounds s hBU P R B hB

end ActualNode

section CanonicalIntegral
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p q : M) (w : C2ChartCoefficients.Window2)
  (hS : w.chart.source⊆(transition p q).source) (hA : EqOn w.chart (transition p q) w.chart.source)
  {r T ρ : ℝ} {b : Domain} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t)) (hr : 0<r)
  (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source) (hImage : w.toWindow.image⊆ball b r)
  (s : IntrinsicMetricPatch.Patch q) (hBU : ball b r⊆s.U)
local notation "μ" => domainMeasure (ball b r)

def nativeEnergy (t : ℝ) (x : Domain) : ℝ := threeContraction ((metric q x)⁻¹)
  (nativeCorrected q O hpositive hr t x) (nativeCorrected q O hpositive hr t x)

include s hBU in
theorem actual_native_energy_integrable {t : ℝ} (ht : t∈Ioc 0 T) :
    Integrable (nativeEnergy q O hpositive hr t) (RiemannianChartVolume.coordinateMeasure q (ball b r)) := by
  obtain ⟨R,B,hB,_hLie,hSource⟩ := ConstructedPositiveCurvatureRegularity.node_has_representative O hpositive ht
  let P := O.node (projIcc 0 T hT.le t)
  let Q := nodeArray s hBU P R B hB
  have hQ : ∀ᵐ x ∂μ,∀ k i j : Fin 4,Q x k i j=nativeCorrected q O hpositive hr t x k i j := by
    filter_upwards [nodeArray_ae s hBU P R B hB,
      ae_all_iff.mpr (fun k : Fin 4 => ae_all_iff.mpr (fun i : Fin 4 => ae_all_iff.mpr (fun j : Fin 4 =>
        nativeCorrected_node_ae q O hpositive hr s hBU ht R B hB hSource k i j)))] with x h1 h2
    exact fun k i j => (h1 k i j).trans (h2 k i j)
  apply (coordinate_integrable s measurableSet_ball (hBU.trans s.patch_compact) Q).congr
  apply (withDensity_absolutelyContinuous _ _).ae_eq
  filter_upwards [hQ] with x hx
  have he : (fun k i j => Q x k i j)=nativeCorrected q O hpositive hr t x :=
    funext (fun k => funext (fun i => funext (fun j => hx k i j)))
  exact congrArg (fun C => threeContraction ((metric q x)⁻¹) C C) he

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem coordinateMeasure_mono {U₁ U₂ : Set Domain} (hU : U₁⊆U₂) :
    RiemannianChartVolume.coordinateMeasure q U₁≤RiemannianChartVolume.coordinateMeasure q U₂ := by
  apply Measure.le_iff.mpr
  intro E hE
  rw [RiemannianChartVolume.coordinateMeasure,withDensity_apply _ hE,
    RiemannianChartVolume.coordinateMeasure,withDensity_apply _ hE]
  exact lintegral_mono' (Measure.restrict_mono Subset.rfl (Measure.restrict_mono hU le_rfl)) le_rfl

include s hBU hS hA in
theorem actual_chart_energy_integral {t : ℝ} (ht : t∈Ioc 0 T) :
    Integrable (fun y => threeContraction ((metric p y)⁻¹) (chartCorrected p w O hpositive hr hSmooth hImage t y)
      (chartCorrected p w O hpositive hr hSmooth hImage t y)) (RiemannianChartVolume.coordinateMeasure p w.U) ∧
    (∫ y,threeContraction ((metric p y)⁻¹) (chartCorrected p w O hpositive hr hSmooth hImage t y)
      (chartCorrected p w O hpositive hr hSmooth hImage t y) ∂RiemannianChartVolume.coordinateMeasure p w.U)=
    ∫ x,nativeEnergy q O hpositive hr t x ∂RiemannianChartVolume.coordinateMeasure q w.toWindow.image := by
  let f := nativeEnergy q O hpositive hr t
  let e := fun y => threeContraction ((metric p y)⁻¹) (chartCorrected p w O hpositive hr hSmooth hImage t y)
    (chartCorrected p w O hpositive hr hSmooth hImage t y)
  have hi : Integrable f (RiemannianChartVolume.coordinateMeasure q w.toWindow.image) :=
    (actual_native_energy_integrable q O hpositive hr s hBU ht).mono_measure (coordinateMeasure_mono q hImage)
  have hmap := actual_coordinate_change p q w hS hA
  have hm : AEStronglyMeasurable f (Measure.map (NonlinearChartMeasure.point w.chart)
      (RiemannianChartVolume.coordinateMeasure p w.U)) := by
    rw [hmap]
    exact hi.aestronglyMeasurable
  have hiMap : Integrable f (Measure.map (NonlinearChartMeasure.point w.chart)
      (RiemannianChartVolume.coordinateMeasure p w.U)) := by
    rw [hmap]
    exact hi
  have hpull := (integrable_map_measure hm (NonlinearChartMeasure.point_measurable w.chart).aemeasurable).mp hiMap
  have he : e =ᵐ[RiemannianChartVolume.coordinateMeasure p w.U]
      fun y => f (NonlinearChartMeasure.point w.chart y) :=
    (withDensity_absolutelyContinuous _ _).ae_eq
      (actual_corrected_energy_ae p q w hS hA O hpositive hr hSmooth hImage ht)
  refine ⟨hpull.congr he.symm, ?_⟩
  calc
    _ = ∫ y,f (NonlinearChartMeasure.point w.chart y) ∂RiemannianChartVolume.coordinateMeasure p w.U := integral_congr_ae he
    _ = _ := by
      have h := integral_map (NonlinearChartMeasure.point_measurable w.chart).aemeasurable hm
      rw [hmap] at h
      exact h.symm
end CanonicalIntegral

end
end YangMillsUniqueness.Geometry.IntrinsicThreeTensorEnergyTransport
