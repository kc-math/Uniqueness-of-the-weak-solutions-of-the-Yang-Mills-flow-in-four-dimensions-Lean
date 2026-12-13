import YangMillsUniqueness.Geometry.BundleChartRegion
import YangMillsUniqueness.Geometry.IntrinsicPatchLp
import YangMillsUniqueness.Geometry.RiemannianVolume
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# Null-set transport between actual patches and the manifold volume

Both extended chart maps are nonsingular for the actual Riemannian
volume and restricted Lebesgue measure. Consequently arbitrary AE
predicates, including equality of dependent bundle sections, transport
in both directions without a measurability hypothesis on the predicate.
-/

namespace YangMillsUniqueness.Geometry.RiemannianPatchAE
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial.WeakCoulombAlignment
open ManifoldTangentMetric RiemannianChartVolume
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]

def forward (p : M) (x : M) : Domain := by
  classical
  exact if x ∈ (chartAt Domain p).source then chartAt Domain p x else 0

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem forward_measurable (p : M) : Measurable (forward p) := by
  classical
  exact (chartAt Domain p).continuousOn.measurable_piecewise continuous_const.continuousOn
    (chartAt Domain p).open_source.measurableSet

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem forward_eq (p : M) {x : M} (hx : x ∈ (chartAt Domain p).source) :
    forward p x = chartAt Domain p x := by simp only [forward, ite_eq_left hx]

variable {p : M} (s : IntrinsicMetricPatch.Patch p)

theorem volume_region : (RiemannianVolume.volume (M := M)).restrict s.region = patchVolume p s.U := by
  rw [RiemannianVolume.volume_patch p s.region_open.measurableSet s.region_source, s.chart_region]

theorem map_forward : Measure.map (forward p) ((RiemannianVolume.volume (M := M)).restrict s.region) =
    coordinateMeasure p s.U := by
  rw [volume_region s, patchVolume, Measure.map_map (forward_measurable p) (inverse_measurable p)]
  have heq : forward p ∘ inverse p =ᵐ[coordinateMeasure p s.U] id := by
    apply (withDensity_absolutelyContinuous _ _).ae_eq
    filter_upwards [ae_restrict_mem s.open_patch.measurableSet] with y hy
    rw [Function.comp_apply, inverse_eq p (s.patch_target hy),
      forward_eq p ((chartAt Domain p).map_target (s.patch_target hy)),
      (chartAt Domain p).right_inv (s.patch_target hy)]
    rfl
  rw [Measure.map_congr heq, Measure.map_id]

theorem forward_quasi : QuasiMeasurePreserving (forward p)
    ((RiemannianVolume.volume (M := M)).restrict s.region) (domainMeasure s.U) := by
  refine ⟨forward_measurable p, ?_⟩
  rw [map_forward s]
  exact withDensity_absolutelyContinuous _ _

theorem inverse_quasi : QuasiMeasurePreserving (inverse p) (domainMeasure s.U)
    ((RiemannianVolume.volume (M := M)).restrict s.region) := by
  rw [volume_region s]
  exact ((inverse_measurable p).quasiMeasurePreserving (coordinateMeasure p s.U)).mono_left
    (Measure.absolutelyContinuous_of_le_smul s.source_le_inverse_density)

theorem ae_iff {P : M → Prop} :
    (∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict s.region, P x) ↔
      ∀ᵐ y ∂domainMeasure s.U, P ((chartAt Domain p).symm y) := by
  constructor
  · intro h
    filter_upwards [(inverse_quasi s).ae h, ae_restrict_mem s.open_patch.measurableSet] with y hy hu
    rwa [inverse_eq p (s.patch_target hu)] at hy
  · intro h
    filter_upwards [(forward_quasi s).ae h, ae_restrict_mem s.region_open.measurableSet] with x hx hu
    rwa [forward_eq p (s.region_source hu), (chartAt Domain p).left_inv (s.region_source hu)] at hx

end
end YangMillsUniqueness.Geometry.RiemannianPatchAE
