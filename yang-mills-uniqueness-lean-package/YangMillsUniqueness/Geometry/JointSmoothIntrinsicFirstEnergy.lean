import YangMillsUniqueness.Geometry.FixedRoughSmoothSourceEquation
import YangMillsUniqueness.Geometry.JointSmoothCurvatureTimeVariation
import YangMillsUniqueness.Geometry.IntrinsicWeightedScalarEnergy
import YangMillsUniqueness.Geometry.IntrinsicNodeSourceIndependence

/-! Actual positive-time continuity of the literal compact-patch source
first-curvature energy. No source PDE or initial trace is assumed. -/
namespace YangMillsUniqueness.Geometry.JointSmoothIntrinsicFirstEnergy
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric
open IntrinsicNodeSourceIndependence IntrinsicThreeTensorChartTransport
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {T : ℝ} {V : Set Domain} (hV : IsOpen V)
  (B : ℝ → MatrixConnection rank)
  (hB : ∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain => B z.1 z.2 j) (Ioo 0 T×ˢV))
  {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M)

def sourceField (n i j : Fin 4) (t : ℝ) (x : Domain) : MatrixFiber rank :=
  MetricChristoffelCurvature.derivativeCurvature (metric p) (B t) x n i j

include hV hB in
theorem sourceField_joint_continuousAt {t : ℝ} (ht : t∈Ioo 0 T) {x : Domain} (hx : x∈V)
    (hTarget : x∈(chartAt Domain p).target) (n i j : Fin 4) :
    ContinuousAt (fun w : ℝ×Domain => sourceField B p n i j w.1 w.2) (t,x) := by
  let W := V∩(chartAt Domain p).target
  have hW : IsOpen (Ioo (0 : ℝ) T×ˢW) := isOpen_Ioo.prod (hV.inter (chartAt Domain p).open_target)
  have hBW : ∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain => B z.1 z.2 j) (Ioo 0 T×ˢW) :=
    fun j => (hB j).mono (fun _ hz => ⟨hz.1,hz.2.1⟩)
  exact ((JointSmoothCurvatureTimeVariation.actual_joint_intrinsic_on B hW hBW p
    (fun _ hz => hz.2.2) n i j).contDiffAt (hW.mem_nhds ⟨ht,hx,hTarget⟩)).continuousAt

variable (s : IntrinsicMetricPatch.Patch p) (hKV : s.K⊆V)
local notation "μ" => domainMeasure s.U

include hV hB hKV in
theorem sourceField_memLp {t : ℝ} (ht : t∈Ioo 0 T) (n i j : Fin 4) :
    MemLp (sourceField B p n i j t) 2 μ := by
  have hc : ContinuousOn (sourceField B p n i j t) s.K := by
    intro x hx
    exact ((sourceField_joint_continuousAt hV B hB p ht (hKV hx) (s.compact_target hx) n i j).comp
      (f := fun y : Domain => (t,y)) (x := x) (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  obtain ⟨C,hC⟩ := s.compact.exists_bound_of_continuousOn hc
  letI : IsFiniteMeasure ((volume : Measure Domain).restrict s.U) :=
    show IsFiniteMeasure (domainMeasure s.U) from inferInstance
  apply MemLp.of_bound ((hc.mono s.patch_compact).aestronglyMeasurable s.open_patch.measurableSet) C
  filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with x hx
  exact hC x (s.patch_compact hx)

def sourceClass {t : ℝ} (ht : t∈Ioo 0 T) (n i j : Fin 4) : Lp (MatrixFiber rank) 2 μ :=
  (sourceField_memLp hV B hB p s hKV ht n i j).toLp (sourceField B p n i j t)

theorem sourceClass_ae {t : ℝ} (ht : t∈Ioo 0 T) (n i j : Fin 4) :
    sourceClass hV B hB p s hKV ht n i j =ᵐ[μ] sourceField B p n i j t := MemLp.coeFn_toLp _

def sourcePath (n i j : Fin 4) (t : ℝ) : Lp (MatrixFiber rank) 2 μ :=
  PositiveTimeExtension.value (fun _t ht => sourceClass hV B hB p s hKV ht n i j) t

theorem sourcePath_ae {t : ℝ} (ht : t∈Ioo 0 T) (n i j : Fin 4) :
    sourcePath hV B hB p s hKV n i j t =ᵐ[μ] sourceField B p n i j t := by
  rw [sourcePath,PositiveTimeExtension.value,dite_eq_left ht]
  exact sourceClass_ae hV B hB p s hKV ht n i j

theorem sourcePath_continuousOn (n i j : Fin 4) :
    ContinuousOn (sourcePath hV B hB p s hKV n i j) (Ioo 0 T) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  exact CompactLpFamilyContinuity.continuousAt s.U s.K s.open_patch.measurableSet s.compact s.patch_compact
    (sourceField B p n i j) (sourcePath hV B hB p s hKV n i j) (isOpen_Ioo.mem_nhds ht)
    (fun _ hτ => sourcePath_ae hV B hB p s hKV hτ n i j)
    (fun _ hx => sourceField_joint_continuousAt hV B hB p ht (hKV hx) (s.compact_target hx) n i j)

variable (φ : Domain → ℝ) (hφ : ContinuousOn φ (chartAt Domain p).target)
local notation "Q" => sourcePath hV B hB p s hKV

def energy (t : ℝ) : ℝ :=
  IntrinsicWeightedScalarEnergy.threeEnergy s (fun x => φ x^2) (hφ.pow 2)
    (fun z : IntrinsicWeightedScalarEnergy.Triple => Q z.1 z.2.1 z.2.2 t)

theorem energy_continuousOn : ContinuousOn (energy hV B hB p s hKV φ hφ) (Ioo 0 T) := by
  unfold energy IntrinsicWeightedScalarEnergy.threeEnergy IntrinsicWeightedScalarEnergy.finiteEnergy
  apply continuousOn_finsetSum
  intro z _
  let L := IntrinsicWeightedScalarEnergy.leftThree z
  let R := IntrinsicWeightedScalarEnergy.rightThree z
  have hL := sourcePath_continuousOn hV B hB p s hKV L.1 L.2.1 L.2.2
  have hR := sourcePath_continuousOn hV B hB p s hKV R.1 R.2.1 R.2.2
  exact hL.inner ((CompactScalarGradient.multiply s.window (IntrinsicWeightedScalarEnergy.threeCoefficient (p := p) (fun x => φ x^2) z)
    (IntrinsicWeightedScalarEnergy.threeCoefficient_continuous s (fun x => φ x^2) (hφ.pow 2) z) 2).continuous.comp_continuousOn hR)

theorem energy_eq_integral {t : ℝ} (ht : t∈Ioo 0 T) :
    energy hV B hB p s hKV φ hφ t=
      ∫ x,RiemannianChartVolume.density p x*φ x^2*firstSourceDensity (p := p) (B t) x ∂μ := by
  rw [energy,IntrinsicWeightedScalarEnergy.threeEnergy_eq_integral]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun n : Fin 4 => ae_all_iff.mpr (fun i : Fin 4 => ae_all_iff.mpr (fun j : Fin 4 =>
    sourcePath_ae hV B hB p s hKV ht n i j)))] with x hx
  simp only [hx,sourceField,firstSourceDensity]

theorem energy_eq_coordinate_integral {t : ℝ} (ht : t∈Ioo 0 T) :
    energy hV B hB p s hKV φ hφ t=
      ∫ x,φ x^2*firstSourceDensity (p := p) (B t) x ∂RiemannianChartVolume.coordinateMeasure p s.U := by
  rw [energy_eq_integral hV B hB p s hKV φ hφ ht,RiemannianChartVolume.coordinate_integral]
  apply integral_congr_ae
  exact Eventually.of_forall (fun _ => by simp only [smul_eq_mul,mul_assoc])

end
end YangMillsUniqueness.Geometry.JointSmoothIntrinsicFirstEnergy
