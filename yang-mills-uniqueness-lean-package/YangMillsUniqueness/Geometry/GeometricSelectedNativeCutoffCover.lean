import YangMillsUniqueness.Geometry.GeometricFiniteTemporalCutoffCover
import YangMillsUniqueness.Analysis.ConstructedGeneratorDifferenceFields
import YangMillsUniqueness.Spatial.HilbertArrayLp

/-! The actual selected scalar plateaux cover each FULL original native
ball in its OWN measure. No common-chart or volume comparison is used. -/
namespace YangMillsUniqueness.Geometry.GeometricSelectedNativeCutoffCover
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {T : ℝ} {z : Initial G c}
  (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (cap : Index G c → ℝ) (hcap : ∀ i,0<cap i)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)

abbrev Family := GeometricFiniteTemporalCutoffCover.indices G c u v hT cap hcap orbitU orbitV

local notation "selected" => GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV

variable {q : M} (D : GeometricFiniteTemporalCutoffCover.PointData G c u v hT cap q)

def nativeBall : Set Domain :=
  ball (chartAt Domain (CompactBundleCover.centers D.ball.index) q) D.ball.radius

def nativeMeasure : Measure Domain := domainMeasure (nativeBall G c u v hT cap D)

def inverse : Domain → M :=
  (chartAt Domain (CompactBundleCover.centers D.ball.index)).symm

theorem nativeBall_target : nativeBall G c u v hT cap D⊆
    (chartAt Domain (CompactBundleCover.centers D.ball.index)).target :=
  D.ball.inside.trans (CompactBundleCover.patches D.ball.index).patch_target

theorem inverse_mem_domain {y : Domain} (hy : y∈nativeBall G c u v hT cap D) :
    inverse G c u v hT cap D y∈GeometricFiniteTemporalCutoffCover.PointData.domain G c D := by
  have ht := nativeBall_target G c u v hT cap D hy
  apply (GeometricFiniteTemporalCutoffCover.PointData.sourcePatch G c D).mem_region_iff.mpr
  refine ⟨(chartAt Domain (CompactBundleCover.centers D.ball.index)).map_target ht,?_⟩
  change (chartAt Domain (CompactBundleCover.centers D.ball.index))
    ((chartAt Domain (CompactBundleCover.centers D.ball.index)).symm y)∈nativeBall G c u v hT cap D
  rwa [(chartAt Domain (CompactBundleCover.centers D.ball.index)).right_inv ht]

def scalar (j : Family G c u v hT cap hcap orbitU orbitV) (y : Domain) : ℝ :=
  GeometricFiniteTemporalCutoffCover.PointData.value G c (selected j) (inverse G c u v hT cap D y)

theorem scalar_nonneg (j : Family G c u v hT cap hcap orbitU orbitV) (y : Domain) :
    0≤scalar G c u v hT cap hcap orbitU orbitV D j y :=
  GeometricFiniteTemporalCutoffCover.PointData.value_nonneg G c _ _

theorem scalar_le_one (j : Family G c u v hT cap hcap orbitU orbitV) (y : Domain) :
    scalar G c u v hT cap hcap orbitU orbitV D j y≤1 :=
  GeometricFiniteTemporalCutoffCover.PointData.value_le_one G c _ _

theorem scalar_continuousOn (j : Family G c u v hT cap hcap orbitU orbitV) :
    ContinuousOn (scalar G c u v hT cap hcap orbitU orbitV D j) (nativeBall G c u v hT cap D) :=
  (GeometricFiniteTemporalCutoffCover.PointData.smooth_value G c (selected j)).continuous.comp_continuousOn
    ((chartAt Domain (CompactBundleCover.centers D.ball.index)).symm.continuousOn.mono
      (nativeBall_target G c u v hT cap D))

theorem scalar_vanishes (j : Family G c u v hT cap hcap orbitU orbitV) {y : Domain}
    (hy : inverse G c u v hT cap D y∉GeometricFiniteTemporalCutoffCover.PointData.domain G c (selected j)) :
    scalar G c u v hT cap hcap orbitU orbitV D j y=0 :=
  GeometricFiniteTemporalCutoffCover.PointData.vanishes G c _ hy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem scalar_smul_norm_le (j : Family G c u v hT cap hcap orbitU orbitV)
    (y : Domain) (a : V) :
    ‖scalar G c u v hT cap hcap orbitU orbitV D j y • a‖≤‖a‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (scalar_nonneg G c u v hT cap hcap orbitU orbitV D j y)]
  exact (mul_le_mul_of_nonneg_right (scalar_le_one G c u v hT cap hcap orbitU orbitV D j y)
    (norm_nonneg a)).trans_eq (one_mul _)

theorem piece_memLp (j : Family G c u v hT cap hcap orbitU orbitV)
    (F : Lp V 2 (nativeMeasure G c u v hT cap D)) :
    MemLp (fun y => scalar G c u v hT cap hcap orbitU orbitV D j y • F y) 2 (nativeMeasure G c u v hT cap D) := by
  apply (Lp.memLp F).of_le
  · exact ((scalar_continuousOn G c u v hT cap hcap orbitU orbitV D j).aestronglyMeasurable
      isOpen_ball.measurableSet).smul (Lp.aestronglyMeasurable F)
  · exact ae_of_all _ (fun y => scalar_smul_norm_le G c u v hT cap hcap orbitU orbitV D j y (F y))

def nativePiece (j : Family G c u v hT cap hcap orbitU orbitV)
    (F : Lp V 2 (nativeMeasure G c u v hT cap D)) : Lp V 2 (nativeMeasure G c u v hT cap D) :=
  (piece_memLp G c u v hT cap hcap orbitU orbitV D j F).toLp
    (fun y => scalar G c u v hT cap hcap orbitU orbitV D j y • F y)

theorem nativePiece_ae (j : Family G c u v hT cap hcap orbitU orbitV)
    (F : Lp V 2 (nativeMeasure G c u v hT cap D)) :
    nativePiece G c u v hT cap hcap orbitU orbitV D j F =ᵐ[nativeMeasure G c u v hT cap D]
      fun y => scalar G c u v hT cap hcap orbitU orbitV D j y • F y :=
  MemLp.coeFn_toLp _

theorem norm_nativePiece_le (j : Family G c u v hT cap hcap orbitU orbitV)
    (F : Lp V 2 (nativeMeasure G c u v hT cap D)) :
    ‖nativePiece G c u v hT cap hcap orbitU orbitV D j F‖≤‖F‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [nativePiece_ae G c u v hT cap hcap orbitU orbitV D j F] with y he
  rw [he]
  exact scalar_smul_norm_le G c u v hT cap hcap orbitU orbitV D j y (F y)

def physicalIntersection (j : Family G c u v hT cap hcap orbitU orbitV) : Set M :=
  GeometricFiniteTemporalCutoffCover.PointData.domain G c D∩
    GeometricFiniteTemporalCutoffCover.PointData.domain G c (selected j)

theorem nativePiece_vanishes_ae (j : Family G c u v hT cap hcap orbitU orbitV)
    (F : Lp V 2 (nativeMeasure G c u v hT cap D)) :
    ∀ᵐ y ∂nativeMeasure G c u v hT cap D,inverse G c u v hT cap D y∉physicalIntersection G c u v hT cap hcap orbitU orbitV D j→
      nativePiece G c u v hT cap hcap orbitU orbitV D j F y=0 := by
  filter_upwards [nativePiece_ae G c u v hT cap hcap orbitU orbitV D j F,
    ae_restrict_mem isOpen_ball.measurableSet] with y he hy hn
  have hj : inverse G c u v hT cap D y∉GeometricFiniteTemporalCutoffCover.PointData.domain G c (selected j) :=
    fun h => hn ⟨inverse_mem_domain G c u v hT cap D hy,h⟩
  rw [he,scalar_vanishes G c u v hT cap hcap orbitU orbitV D j hj,zero_smul]

theorem nativePiece_indicator_ae (j : Family G c u v hT cap hcap orbitU orbitV)
    (F : Lp V 2 (nativeMeasure G c u v hT cap D)) :
    nativePiece G c u v hT cap hcap orbitU orbitV D j F =ᵐ[nativeMeasure G c u v hT cap D]
      (inverse G c u v hT cap D ⁻¹' physicalIntersection G c u v hT cap hcap orbitU orbitV D j).indicator
        (fun y => scalar G c u v hT cap hcap orbitU orbitV D j y • F y) := by
  classical
  filter_upwards [nativePiece_ae G c u v hT cap hcap orbitU orbitV D j F,
    nativePiece_vanishes_ae G c u v hT cap hcap orbitU orbitV D j F] with y he hz
  by_cases hy : inverse G c u v hT cap D y∈physicalIntersection G c u v hT cap hcap orbitU orbitV D j
  · have hy' : y∈inverse G c u v hT cap D ⁻¹' physicalIntersection G c u v hT cap hcap orbitU orbitV D j := hy
    rw [indicator_of_mem hy']
    exact he
  · have hy' : y∉inverse G c u v hT cap D ⁻¹' physicalIntersection G c u v hT cap hcap orbitU orbitV D j := hy
    rw [indicator_of_notMem hy']
    exact hz hy

theorem norm_sq_le_sum_nativePiece (F : Lp V 2 (nativeMeasure G c u v hT cap D)) :
    ‖F‖^2≤∑ j : Family G c u v hT cap hcap orbitU orbitV,
      ‖nativePiece G c u v hT cap hcap orbitU orbitV D j F‖^2 := by
  have hint (Q : Lp V 2 (nativeMeasure G c u v hT cap D)) : Integrable (fun y => ‖Q y‖^2) (nativeMeasure G c u v hT cap D) := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) Q Q
  rw [HilbertArrayLp.norm_sq_eq_integral]
  simp_rw [HilbertArrayLp.norm_sq_eq_integral]
  rw [←integral_finsetSum _ (fun j _ => hint (nativePiece G c u v hT cap hcap orbitU orbitV D j F))]
  apply integral_mono_ae (hint F) (integrable_finsetSum _ (fun j _ => hint
    (nativePiece G c u v hT cap hcap orbitU orbitV D j F)))
  filter_upwards [ae_all_iff.mpr (fun j => nativePiece_ae G c u v hT cap hcap orbitU orbitV D j F)] with y hall
  obtain ⟨j,hj⟩ := GeometricFiniteTemporalCutoffCover.covers G c u v hT cap hcap orbitU orbitV (inverse G c u v hT cap D y)
  have hone : scalar G c u v hT cap hcap orbitU orbitV D j y=1 :=
    GeometricFiniteTemporalCutoffCover.PointData.plateau_one G c _ hj
  calc
    ‖F y‖^2=‖nativePiece G c u v hT cap hcap orbitU orbitV D j F y‖^2 := by
      rw [hall j,hone,one_smul]
    _≤_ := Finset.single_le_sum (fun k (_ : k∈Finset.univ) =>
      sq_nonneg ‖nativePiece G c u v hT cap hcap orbitU orbitV D k F y‖) (Finset.mem_univ j)

theorem curvatureDifference_norm_sq_le (t : ℝ) :
    ‖ConstructedGeneratorDifferenceFields.curvatureDifference D.pair.left D.pair.right t‖^2≤
      ∑ j : Family G c u v hT cap hcap orbitU orbitV,
        ‖nativePiece G c u v hT cap hcap orbitU orbitV D j
          (ConstructedGeneratorDifferenceFields.curvatureDifference D.pair.left D.pair.right t)‖^2 :=
  norm_sq_le_sum_nativePiece G c u v hT cap hcap orbitU orbitV D _

end
end YangMillsUniqueness.Geometry.GeometricSelectedNativeCutoffCover
