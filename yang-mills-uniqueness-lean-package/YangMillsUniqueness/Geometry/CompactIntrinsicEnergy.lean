import YangMillsUniqueness.Geometry.CompactReferenceMetric
import YangMillsUniqueness.Geometry.CompactWeakReferenceTensor
import YangMillsUniqueness.Geometry.BundleAtlasGluing
import YangMillsUniqueness.Geometry.IntrinsicCoefficientIntegral
import YangMillsUniqueness.Geometry.RiemannianPatchIntegral
import YangMillsUniqueness.Geometry.FiniteCoverIntegral
import YangMillsUniqueness.Geometry.ReferenceAtlasEnergy

/-! One intrinsic covariant H1 integral on the actual compact manifold.
The fiber metric is derived from actual orthogonal frame transitions.
Every patch integral is the proved local reference energy. Finite cover
multiplicity gives positive global graph bounds and Cauchy completeness. -/

namespace YangMillsUniqueness.Geometry.CompactIntrinsicEnergy
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]

abbrev Index := CompactBundleCover.indices (rank := rank) (E := E)
abbrev Atlas := CompactWeakReferenceTensor.Atlas (rank := rank) (E := E)
local instance : Nonempty (Index (rank := rank) (E := E)) := by
  obtain ⟨i,_⟩ := CompactBundleCover.covers (rank := rank) (E := E) (Classical.choice (inferInstance : Nonempty M))
  exact ⟨i⟩

def oneForm (z : Atlas (rank := rank) (E := E)) (x : M) : TangentSpace I x →L[ℝ] E x :=
  BundleAtlasGluing.glued (CompactBundleCover.centers (rank := rank) (E := E))
    CompactBundleCover.patches CompactBundleCover.frames CompactBundleCover.covers z x

def density (z : Atlas (rank := rank) (E := E)) (x : M) : ℝ :=
  CompactReferenceMetric.oneDensity (rank := rank) (oneForm z) x +
    CompactReferenceMetric.tensorDensity (rank := rank) (CompactWeakReferenceTensor.tensor z) x

def energy (z : Atlas (rank := rank) (E := E)) : ℝ := ∫ x, density z x ∂RiemannianVolume.volume

omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M] in
theorem density_nonneg (z : Atlas (rank := rank) (E := E)) (x : M) : 0 ≤ density z x :=
  add_nonneg (CompactReferenceMetric.oneDensity_nonneg _ _) (CompactReferenceMetric.tensorDensity_nonneg _ _)

variable (horth : CompactReferenceMetric.OrthogonalChanges (rank := rank) (E := E))

include horth in
theorem local_realization (z : Atlas (rank := rank) (E := E)) (i : Index (rank := rank) (E := E)) :
    ∀ᵐ y ∂domainMeasure (CompactBundleCover.patches i).U,
      density z ((chartAt Domain (CompactBundleCover.centers i)).symm y) =
        ManifoldIntrinsicEnergy.oneNormSq (CompactBundleCover.centers i) y
          (OneFormH1Space.value (CompactBundleCover.patches i).U
            (BundleAtlasH1Space.localValue CompactBundleCover.centers CompactBundleCover.patches CompactBundleCover.frames i z) y) +
        ManifoldIntrinsicEnergy.tensorNormSq (CompactBundleCover.centers i) y
          (fun a b => CompactReferenceWeakH1.covariant (CompactBundleCover.frames i) (CompactBundleCover.centers i)
            (CompactBundleCover.patches i) (CompactWeakReferenceTensor.frameDomain i)
            (BundleAtlasH1Space.localValue CompactBundleCover.centers CompactBundleCover.patches CompactBundleCover.frames i z) y a b) := by
  have ha := BundleAtlasGluing.glued_ae (CompactBundleCover.centers (rank := rank) (E := E))
    CompactBundleCover.patches CompactBundleCover.frames CompactBundleCover.covers CompactBundleCover.frame_domain z i
  have hb := CompactWeakReferenceTensor.local_realization z i
  filter_upwards [(RiemannianPatchAE.ae_iff (CompactBundleCover.patches i)).mp ha,
    (RiemannianPatchAE.ae_iff (CompactBundleCover.patches i)).mp hb,
    ae_restrict_mem (CompactBundleCover.patches i).open_patch.measurableSet] with y ha hb hy
  change oneForm z _ = LocalBundleH1Space.representative (CompactBundleCover.frames i)
    (CompactBundleCover.patches i)
    (BundleAtlasH1Space.localValue CompactBundleCover.centers CompactBundleCover.patches CompactBundleCover.frames i z) _ at ha
  dsimp only [density]
  rw [CompactReferenceMetric.oneDensity_congr ha, CompactReferenceMetric.tensorDensity_congr hb,
    CompactReferenceMetric.local_one_density horth i _ hy, CompactReferenceMetric.local_tensor_density horth i _ hy]

include horth in
theorem patch_integral (z : Atlas (rank := rank) (E := E)) (i : Index (rank := rank) (E := E)) :
    IntegrableOn (density z) (CompactBundleCover.patches i).region RiemannianVolume.volume ∧
      (∫ x in (CompactBundleCover.patches i).region, density z x ∂RiemannianVolume.volume) =
        ReferenceCovariantH1.energy (CompactBundleCover.patches i)
          (CompactReferenceWeakH1.targetL (CompactBundleCover.frames i) (CompactBundleCover.centers i)
            (CompactBundleCover.patches i) (CompactWeakReferenceTensor.frameDomain i))
          (BundleAtlasH1Space.localValue CompactBundleCover.centers CompactBundleCover.patches CompactBundleCover.frames i z) := by
  let s := CompactBundleCover.patches i
  let w := BundleAtlasH1Space.localValue CompactBundleCover.centers CompactBundleCover.patches CompactBundleCover.frames i z
  let A := OneFormH1Space.value s.U w
  let B := CompactReferenceWeakH1.covariant (CompactBundleCover.frames i) (CompactBundleCover.centers i) s
    (CompactWeakReferenceTensor.frameDomain i) w
  have hA := IntrinsicCoefficientIntegral.one s A
  have hB := IntrinsicCoefficientIntegral.tensor s B
  have h := RiemannianPatchIntegral.realization s (density z)
    (fun y => ManifoldIntrinsicEnergy.oneNormSq (CompactBundleCover.centers i) y (A y) +
      ManifoldIntrinsicEnergy.tensorNormSq (CompactBundleCover.centers i) y (fun a b => B y a b))
    (hA.add hB) (local_realization horth z i)
  refine ⟨h.1,h.2.trans ?_⟩
  rw [integral_add hA hB, ← s.oneEnergy_eq_volume A, ← s.tensorEnergy_eq_volume B]
  rfl

include horth in
theorem integrable (z : Atlas (rank := rank) (E := E)) : Integrable (density z) RiemannianVolume.volume :=
  FiniteCoverIntegral.integrable RiemannianVolume.volume
    (fun i : Index (rank := rank) (E := E) => (CompactBundleCover.patches i).region)
    CompactBundleCover.covers (density z) (fun i => (patch_integral horth z i).1)

include horth in
theorem cover_bounds (z : Atlas (rank := rank) (E := E)) :
    energy z ≤ ReferenceAtlasEnergy.energy (CompactBundleCover.centers (rank := rank) (E := E))
      CompactBundleCover.patches CompactBundleCover.frames CompactWeakReferenceTensor.frameDomain z ∧
    ReferenceAtlasEnergy.energy (CompactBundleCover.centers (rank := rank) (E := E))
      CompactBundleCover.patches CompactBundleCover.frames CompactWeakReferenceTensor.frameDomain z ≤
        (Fintype.card (Index (rank := rank) (E := E)) : ℝ) * energy z := by
  have hb := FiniteCoverIntegral.bounds RiemannianVolume.volume
    (fun i : Index (rank := rank) (E := E) => (CompactBundleCover.patches i).region)
    (fun i => (CompactBundleCover.patches i).region_open.measurableSet) CompactBundleCover.covers
    (density z) (fun i => (patch_integral horth z i).1) (density_nonneg z)
  have he : (∑ i : Index (rank := rank) (E := E),
      ∫ x in (CompactBundleCover.patches i).region, density z x ∂RiemannianVolume.volume) =
      ReferenceAtlasEnergy.energy CompactBundleCover.centers CompactBundleCover.patches CompactBundleCover.frames
        CompactWeakReferenceTensor.frameDomain z :=
    Finset.sum_congr rfl (fun i _ => (patch_integral horth z i).2)
  rwa [he] at hb

include horth in
theorem exists_uniform_bounds : ∃ l U : ℝ, 0 < l ∧ 0 < U ∧ ∀ z : Atlas (rank := rank) (E := E),
    l * ‖z‖ ^ 2 ≤ energy z ∧ energy z ≤ U * ‖z‖ ^ 2 := by
  obtain ⟨l,U,hl,hU,hb⟩ := ReferenceAtlasEnergy.exists_uniform_bounds
    (CompactBundleCover.centers (rank := rank) (E := E)) CompactBundleCover.patches CompactBundleCover.frames
      CompactWeakReferenceTensor.frameDomain
  have hN : 0 < (Fintype.card (Index (rank := rank) (E := E)) : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨l / Fintype.card (Index (rank := rank) (E := E)), U, div_pos hl hN, hU, fun z => ?_⟩
  have hc := cover_bounds horth z
  constructor
  · have hlower : l * ‖z‖ ^ 2 ≤ energy z * (Fintype.card (Index (rank := rank) (E := E)) : ℝ) := by
      calc
        _ ≤ _ := (hb z).1
        _ ≤ _ := hc.2
        _ = _ := mul_comm _ _
    have hd : l * ‖z‖ ^ 2 / (Fintype.card (Index (rank := rank) (E := E)) : ℝ) ≤ energy z :=
      (div_le_iff₀ hN).mpr hlower
    simpa only [div_mul_eq_mul_div] using hd
  · exact hc.1.trans (hb z).2

include horth in
theorem complete (z : ℕ → Atlas (rank := rank) (E := E))
    (hz : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, energy (z m-z n) < ε) :
    ∃ w : Atlas (rank := rank) (E := E), Tendsto (fun n => energy (z n-w)) atTop (𝓝 0) := by
  obtain ⟨l,U,hl,_,hb⟩ := exists_uniform_bounds horth
  exact CompleteEnergySpace.complete energy hl hb z hz

end
end YangMillsUniqueness.Geometry.CompactIntrinsicEnergy
