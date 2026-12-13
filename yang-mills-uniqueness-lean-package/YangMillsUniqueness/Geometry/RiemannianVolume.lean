import YangMillsUniqueness.Geometry.RiemannianChartVolume
import YangMillsUniqueness.Geometry.GluedLocalMeasure
import Mathlib.Topology.Compactness.Lindelof

/-!
# A manifold measure constructed from the actual Riemannian metric

Countable chart covers exist by second countability. Compatible local
metric measures are glued without double counting. The resulting measure
has the required chart restriction and is independent of the cover.
-/

namespace YangMillsUniqueness.Geometry.RiemannianVolume
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial.WeakCoulombAlignment
open ManifoldTangentMetric ManifoldSobolevChart RiemannianChartVolume
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

def localMeasure (p : M) : Measure M := patchVolume p (chartAt Domain p).target

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem patch_restrict (p : M) (U : Set Domain) {V : Set M} (hV : MeasurableSet V) :
    (patchVolume p U).restrict V = patchVolume p (U ∩ inverse p ⁻¹' V) := by
  rw [patchVolume, Measure.restrict_map (inverse_measurable p) hV]
  unfold coordinateMeasure
  rw [restrict_withDensity ((inverse_measurable p) hV)]
  change Measure.map (inverse p)
    ((((MeasureTheory.volume : Measure Domain).restrict U).restrict (inverse p ⁻¹' V)).withDensity _) = _
  rw [Measure.restrict_restrict ((inverse_measurable p) hV)]
  rw [inter_comm]
  rfl

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem local_restrict (p : M) {V : Set M} (hV : MeasurableSet V) (hVS : V ⊆ (chartAt Domain p).source) :
    (localMeasure p).restrict V = patchVolume p (chartAt Domain p '' V) := by
  rw [localMeasure, patch_restrict p _ hV]
  congr 1
  ext y
  constructor
  · rintro ⟨hy, hv⟩
    rw [mem_preimage, inverse_eq p hy] at hv
    exact ⟨(chartAt Domain p).symm y, hv, (chartAt Domain p).right_inv hy⟩
  · rintro ⟨x, hx, rfl⟩
    have ht := (chartAt Domain p).map_source (hVS hx)
    refine ⟨ht, ?_⟩
    rw [mem_preimage, inverse_eq p ht, (chartAt Domain p).left_inv (hVS hx)]
    exact hx

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem local_supported (p : M) : (localMeasure p).restrict (chartAt Domain p).source = localMeasure p := by
  rw [local_restrict p (chartAt Domain p).open_source.measurableSet Subset.rfl]
  have hi : chartAt Domain p '' (chartAt Domain p).source = (chartAt Domain p).target :=
    (chartAt Domain p).toPartialEquiv.image_source_eq_target
  rw [hi]
  rfl

theorem local_overlap (p q : M) :
    (localMeasure p).restrict ((chartAt Domain p).source ∩ (chartAt Domain q).source) =
      (localMeasure q).restrict ((chartAt Domain p).source ∩ (chartAt Domain q).source) := by
  let V := (chartAt Domain p).source ∩ (chartAt Domain q).source
  have hV : IsOpen V := (chartAt Domain p).open_source.inter (chartAt Domain q).open_source
  rw [local_restrict p hV.measurableSet inter_subset_left, local_restrict q hV.measurableSet inter_subset_right]
  have hU : IsOpen (chartAt Domain p '' V) :=
    (chartAt Domain p).isOpen_image_of_subset_source hV inter_subset_left
  have hUS : chartAt Domain p '' V ⊆ (transition p q).source := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(chartAt Domain p).map_source hx.1, ?_⟩
    change (chartAt Domain p).symm (chartAt Domain p x) ∈ (chartAt Domain q).source
    rw [(chartAt Domain p).left_inv hx.1]
    exact hx.2
  rw [patchVolume_change p q hU hUS]
  congr 1
  rw [← image_comp]
  exact image_congr fun x hx => by
    change chartAt Domain q ((chartAt Domain p).symm (chartAt Domain p x)) = _
    rw [(chartAt Domain p).left_inv hx.1]

theorem local_compatible (p q : M) :
    (localMeasure p).restrict (chartAt Domain q).source = (localMeasure q).restrict (chartAt Domain p).source := by
  calc
    _ = ((localMeasure p).restrict (chartAt Domain p).source).restrict (chartAt Domain q).source := by
      rw [local_supported]
    _ = (localMeasure p).restrict ((chartAt Domain p).source ∩ (chartAt Domain q).source) := by
      rw [Measure.restrict_restrict (chartAt Domain q).open_source.measurableSet, inter_comm]
    _ = (localMeasure q).restrict ((chartAt Domain p).source ∩ (chartAt Domain q).source) := local_overlap p q
    _ = ((localMeasure q).restrict (chartAt Domain q).source).restrict (chartAt Domain p).source := by
      rw [Measure.restrict_restrict (chartAt Domain p).open_source.measurableSet]
    _ = _ := by rw [local_supported]

variable [SecondCountableTopology M] [Nonempty M]

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem exists_chart_cover : ∃ p : ℕ → M, (⋃ i, (chartAt Domain (p i)).source) = univ := by
  obtain ⟨p, hp⟩ := isLindelof_univ.indexed_countable_subcover (fun p : M => (chartAt Domain p).source)
    (fun p => (chartAt Domain p).open_source) (show univ ⊆ ⋃ p : M, (chartAt Domain p).source from
      fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source Domain x⟩)
  exact ⟨p, eq_univ_of_univ_subset hp⟩

def chartCover : ℕ → M := Classical.choose (exists_chart_cover (M := M))
omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem chartCover_covers : (⋃ i, (chartAt Domain (chartCover i : M)).source) = univ :=
  Classical.choose_spec (exists_chart_cover (M := M))

def volume : Measure M := GluedLocalMeasure.glued (fun i => (chartAt Domain (chartCover i : M)).source)
  (fun i => localMeasure (chartCover i : M))

theorem volume_chartCover (i : ℕ) :
    (volume (M := M)).restrict (chartAt Domain (chartCover i : M)).source = localMeasure (chartCover i : M) :=
  GluedLocalMeasure.restrict_eq _ _ (fun i => (chartAt Domain (chartCover i : M)).open_source.measurableSet)
    chartCover_covers (fun i j => local_compatible (chartCover i) (chartCover j)) i

theorem volume_chart (p : M) : (volume (M := M)).restrict (chartAt Domain p).source = localMeasure p := by
  apply Measure.ext_of_iUnion_eq_univ chartCover_covers
  intro i
  rw [Measure.restrict_comm (chartAt Domain (chartCover i : M)).open_source.measurableSet,
    volume_chartCover, local_compatible]

theorem volume_unique (μ : Measure M)
    (hμ : ∀ p : M, μ.restrict (chartAt Domain p).source = localMeasure p) : μ = volume :=
  GluedLocalMeasure.unique _ _ (fun i => (chartAt Domain (chartCover i : M)).open_source.measurableSet)
    chartCover_covers (fun i j => local_compatible (chartCover i) (chartCover j)) μ (fun i => hμ (chartCover i))

theorem volume_patch (p : M) {V : Set M} (hV : MeasurableSet V) (hVS : V ⊆ (chartAt Domain p).source) :
    (volume (M := M)).restrict V = patchVolume p (chartAt Domain p '' V) := by
  rw [← Measure.restrict_restrict_of_subset hVS, volume_chart, local_restrict p hV hVS]

end
end YangMillsUniqueness.Geometry.RiemannianVolume
