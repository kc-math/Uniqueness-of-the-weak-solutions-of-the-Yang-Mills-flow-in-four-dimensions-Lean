import YangMillsUniqueness.Geometry.RiemannianPatchAE

/-! Exact change of variables for an integrable scalar field on the inverse
image of a compact coordinate support. The actual manifold volume is used,
and its density and inverse chart are the previously constructed ones. -/

namespace YangMillsUniqueness.Geometry.CompactChartIntegral
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial.WeakCoulombAlignment
open ManifoldTangentMetric RiemannianChartVolume
open scoped Bundle ContDiff Topology ENNReal
set_option maxHeartbeats 1800000
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] (p : M)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem chart_image_inverse {K : Set Domain} (hK : K⊆(chartAt Domain p).target) :
    chartAt Domain p '' ((chartAt Domain p).symm '' K)=K := by
  apply Subset.antisymm
  · rintro y ⟨x,⟨z,hz,rfl⟩,rfl⟩
    rwa [(chartAt Domain p).right_inv (hK hz)]
  · intro y hy
    exact ⟨(chartAt Domain p).symm y,⟨y,hy,rfl⟩,(chartAt Domain p).right_inv (hK hy)⟩

theorem volume_inverse_image {K : Set Domain} (hK : IsCompact K)
    (htarget : K⊆(chartAt Domain p).target) :
    (RiemannianVolume.volume (M := M)).restrict ((chartAt Domain p).symm '' K)=patchVolume p K := by
  have hV : IsCompact ((chartAt Domain p).symm '' K) :=
    hK.image_of_continuousOn ((chartAt Domain p).symm.continuousOn.mono htarget)
  have hsource : (chartAt Domain p).symm '' K⊆(chartAt Domain p).source := by
    rintro x ⟨y,hy,rfl⟩
    exact (chartAt Domain p).map_target (htarget hy)
  rw [RiemannianVolume.volume_patch p hV.isClosed.measurableSet hsource,chart_image_inverse p htarget]

theorem integral_on_compact {K : Set Domain} (hK : IsCompact K)
    (htarget : K⊆(chartAt Domain p).target) {f : M → ℝ}
    (hf : IntegrableOn f ((chartAt Domain p).symm '' K) RiemannianVolume.volume) :
    (∫ x in (chartAt Domain p).symm '' K, f x ∂RiemannianVolume.volume)=
      ∫ y in K, density p y*f ((chartAt Domain p).symm y) := by
  have hfm : AEStronglyMeasurable f (patchVolume p K) := by
    rw [← volume_inverse_image p hK htarget]
    exact hf.aestronglyMeasurable
  rw [volume_inverse_image p hK htarget,patchVolume,
    integral_map (inverse_measurable p).aemeasurable hfm,coordinate_integral]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  rw [inverse_eq p (htarget hy)]
  rfl

theorem integrable_on_compact {K : Set Domain} (hK : IsCompact K)
    (htarget : K⊆(chartAt Domain p).target) {f : M → ℝ}
    (hf : IntegrableOn f ((chartAt Domain p).symm '' K) RiemannianVolume.volume) :
    IntegrableOn (fun y => density p y*f ((chartAt Domain p).symm y)) K := by
  have hmap : Integrable f (Measure.map (inverse p) (coordinateMeasure p K)) := by
    change Integrable f (patchVolume p K)
    rw [← volume_inverse_image p hK htarget]
    exact hf
  have hco := hmap.comp_aemeasurable (inverse_measurable p).aemeasurable
  have hw := (integrable_withDensity_iff_integrable_smul'
    (density_measurable p).ennreal_ofReal (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp hco
  apply hw.congr
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (density_nonneg p y),inverse_eq p (htarget hy)]
  rfl

end
end YangMillsUniqueness.Geometry.CompactChartIntegral
