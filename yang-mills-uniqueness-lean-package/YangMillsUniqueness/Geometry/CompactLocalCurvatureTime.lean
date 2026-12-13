import YangMillsUniqueness.Geometry.FixedRoughSmoothTimeVelocity
import YangMillsUniqueness.Gauge.CompactLocalSmoothConnection

/-! Actual strong L2 time differentiation of the literal curvature of a
connection jointly smooth near a compact patch. No curvature class,
curvature derivative, PDE or time integrability is an input. -/
namespace YangMillsUniqueness.Geometry.CompactLocalCurvatureTime
noncomputable section
open MeasureTheory Spatial Gauge Set Filter Metric
open WeakCoulombAlignment
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
variable {rank : ℕ} {J : Set ℝ} {V : Set Domain} (hJ : IsOpen J) (hV : IsOpen V)
  (B : ℝ→MatrixConnection rank)
  (hB : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain=>B z.1 z.2 i) (J×ˢV))

include hJ hV hB in
private theorem velocity_continuousAt {t : ℝ} (ht : t∈J) {x : Domain} (hx : x∈V) (i j : Fin 4) :
    ContinuousAt (fun z : ℝ×Domain=>JointSmoothCurvatureTimeVariation.curvatureVelocity B z.1 z.2 i j) (t,x) := by
  obtain ⟨C,hC,he⟩ := JointSmoothCurvatureTimeVariation.exists_smooth_germ B (hJ.prod hV) hB (show (t,x)∈J×ˢV from ⟨ht,hx⟩)
  have h1 := JointSmoothCurvatureTimeVariation.joint_covariant C hC
    (fun z=>JointSmoothCurvatureTimeVariation.velocity C z.1 z.2 j)
    (JointSmoothCurvatureTimeVariation.joint_velocity C hC j) i
  have h2 := JointSmoothCurvatureTimeVariation.joint_covariant C hC
    (fun z=>JointSmoothCurvatureTimeVariation.velocity C z.1 z.2 i)
    (JointSmoothCurvatureTimeVariation.joint_velocity C hC i) j
  exact (h1.sub h2).continuous.continuousAt.congr_of_eventuallyEq
    (JointSmoothCurvatureTimeVariation.curvatureVelocity_germ he i j).symm

def velocityField (t : ℝ) (x : Domain) : HilbertCurvature.TensorFiber rank :=
  WithLp.toLp 2 (fun i=>WithLp.toLp 2 (fun j=>JointSmoothCurvatureTimeVariation.curvatureVelocity B t x i j))

include hJ hV hB in
private theorem velocityField_continuousAt {t : ℝ} (ht : t∈J) {x : Domain} (hx : x∈V) :
    ContinuousAt (fun z : ℝ×Domain=>velocityField B z.1 z.2) (t,x) :=
  (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun i=>
    (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun j=>
      velocity_continuousAt hJ hV B hB ht hx i j))

include hJ hV hB in
private theorem curvatureField_hasDerivAt {t : ℝ} (ht : t∈J) {x : Domain} (hx : x∈V) :
    HasDerivAt (fun τ=>SmoothConnectionGauge.curvatureField (B τ) x) (velocityField B t x) t := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4=>CoefficientFiber rank)).symm.hasFDerivAt.comp_hasDerivAt t
  apply hasDerivAt_pi.mpr
  intro i
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4=>MatrixFiber rank)).symm.hasFDerivAt.comp_hasDerivAt t
  exact hasDerivAt_pi.mpr fun j=>
    JointSmoothCurvatureTimeVariation.curvature_hasDerivAt_on B (hJ.prod hV) hB ⟨ht,hx⟩ i j

variable {U K : Set Domain} (hU : IsOpen U) (hK : IsCompact K) (hUK : U⊆K) (hKV : K⊆V)
  [IsFiniteMeasure (domainMeasure U)]

include hB in
private theorem spatial_smooth {t : ℝ} (ht : t∈J) (i : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x=>B t x i) V :=
  (hB i).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx=>⟨ht,hx⟩)

/-- The actual L2 curvature polynomial on the working patch. -/
def curvatureClass {t : ℝ} (ht : t∈J) : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure U) :=
  CompactLocalSmoothConnection.curvature hU hK hUK hV hKV (B t) (spatial_smooth B hB ht)

theorem curvatureClass_ae {t : ℝ} (ht : t∈J) : curvatureClass hV B hB hU hK hUK hKV ht=ᵐ[
    domainMeasure U] SmoothConnectionGauge.curvatureField (B t) :=
  CompactLocalSmoothConnection.curvature_ae hU hK hUK hV hKV (B t) (spatial_smooth B hB ht)

include hJ hV hB hK hUK hKV in
omit [IsFiniteMeasure (domainMeasure U)] in
private theorem velocity_memLp {t : ℝ} (ht : t∈J) : MemLp (velocityField B t) 2 (domainMeasure U) := by
  have hc : ContinuousOn (velocityField B t) K := by
    intro x hx
    exact ((velocityField_continuousAt hJ hV B hB ht (hKV hx)).comp
      (f := fun y : Domain=>(t,y)) (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  exact CompactSmoothOneFormH1.memLp_of_continuous_compact hK hUK (velocityField B t) hc 2

/-- Its genuine L2 time derivative, constructed from actual smooth coefficient bounds. -/
def derivativeClass {t : ℝ} (ht : t∈J) : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure U) :=
  (velocity_memLp hJ hV B hB hK hUK hKV ht).toLp (velocityField B t)

omit [IsFiniteMeasure (domainMeasure U)] in
theorem derivativeClass_ae {t : ℝ} (ht : t∈J) : derivativeClass hJ hV B hB hK hUK hKV ht=ᵐ[
    domainMeasure U] velocityField B t := MemLp.coeFn_toLp _

/-- Zero extension is only a choice outside the genuine smooth time interval. -/
def path (t : ℝ) : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure U) := by
  classical
  exact if ht : t∈J then curvatureClass hV B hB hU hK hUK hKV ht else 0

theorem path_ae {t : ℝ} (ht : t∈J) : path hV B hB hU hK hUK hKV t=ᵐ[domainMeasure U]
    SmoothConnectionGauge.curvatureField (B t) := by
  rw [path,dite_eq_left ht]
  exact curvatureClass_ae hV B hB hU hK hUK hKV ht

/-- Actual strong L2 differentiation of the SAME constructed curvature
class; no source equation or derivative-identification premise occurs. -/
theorem hasDerivAt {t : ℝ} (ht : t∈J) :
    HasDerivAt (path hV B hB hU hK hUK hKV) (derivativeClass hJ hV B hB hK hUK hKV ht) t :=
  CompactLpTimeDerivative.hasDerivAt U K hU.measurableSet hK hUK
    (fun τ=>SmoothConnectionGauge.curvatureField (B τ)) (velocityField B)
    (path hV B hB hU hK hUK hKV) (derivativeClass hJ hV B hB hK hUK hKV ht)
    (hJ.mem_nhds ht) (fun _τ hτ=>path_ae hV B hB hU hK hUK hKV hτ)
    (derivativeClass_ae hJ hV B hB hK hUK hKV ht)
    (fun _τ hτ _x hx=>curvatureField_hasDerivAt hJ hV B hB hτ (hKV hx))
    (fun _x hx=>velocityField_continuousAt hJ hV B hB ht (hKV hx))

end
end YangMillsUniqueness.Geometry.CompactLocalCurvatureTime
