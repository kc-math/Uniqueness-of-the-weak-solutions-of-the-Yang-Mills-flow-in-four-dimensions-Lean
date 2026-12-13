import YangMillsUniqueness.Geometry.BundleChartBallWindows
import YangMillsUniqueness.Spatial.CompactH1Locality

/-!
# Local spatial bundle transport and H1 on a whole compact patch

The actual section is retained, including its AE class for the genuine
manifold volume. Finite cutoff gluing supplies the entire target-patch
H1 representative, rather than just an H1-local assertion.
-/

namespace YangMillsUniqueness.Geometry.BundleSpatialH1Locality
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Metric
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance (w : C2ChartCoefficients.Window2) : IsFiniteMeasure (domainMeasure w.U) := w.toWindow.source_finite
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas f]
  (p : M) (s : Patch p) (A : ∀ x : M, TangentSpace I x →L[ℝ] E x)

def array (y : Domain) : CoefficientFiber rank :=
  WithLp.toLp 2 (BundleOneFormCoordinates.coefficients f p A y)

omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem on_compact_patch (hK : MapsTo (chartAt Domain p).symm s.K f.baseSet)
    (h : ∀ y ∈ s.K, ∃ r : ℝ, 0 < r ∧ ∃ z : OneFormH1Space.Space (rank := rank) (ball y r),
      OneFormH1Space.value (ball y r) z =ᵐ[domainMeasure (ball y r)] array f p A) :
    ∃ z : OneFormH1Space.Space (rank := rank) s.U,
      ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict s.region,
        A x = LocalBundleH1Space.representative f s z x := by
  obtain ⟨z, hz⟩ := CompactH1Locality.exists_oneForm_of_local_balls s.compact s.open_patch s.patch_compact
    (array f p A) h
  refine ⟨z, (RiemannianPatchAE.ae_iff s).mpr ?_⟩
  filter_upwards [hz, ae_restrict_mem s.open_patch.measurableSet] with y he hy
  apply BundleOverlapCoefficients.coefficients_injective f p _ _ (s.patch_target hy) (hK (s.patch_compact hy))
  intro i
  rw [LocalBundleH1Space.coefficients_representative f s (fun _ h => hK (s.patch_compact h)) z hy i]
  exact (congrArg (fun a : CoefficientFiber rank => a i) he).symm

variable (e : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas e]
  (q : M) (t : Patch q) (hE : MapsTo (chartAt Domain q).symm t.U e.baseSet)

include hE in
theorem local_ball_from_patch (z : OneFormH1Space.Space (rank := rank) t.U)
    (hA : ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict t.region,
      A x = LocalBundleH1Space.representative e t z x)
    {y : Domain} (hyt : y ∈ (chartAt Domain p).target)
    (hy : (chartAt Domain p).symm y ∈ t.region) (hyf : (chartAt Domain p).symm y ∈ f.baseSet) :
    ∃ r : ℝ, 0 < r ∧ ∃ z' : OneFormH1Space.Space (rank := rank) (ball y r),
      OneFormH1Space.value (ball y r) z' =ᵐ[domainMeasure (ball y r)] array f p A := by
  obtain ⟨b⟩ := BundleChartBallWindows.nonempty_data e f p q t hE hyt hy hyf
  let w := b.ballWindow
  have him : w.toWindow.image ⊆ t.U := b.ball_image
  have hK : MapsTo (chartAt Domain p).symm w.K (e.baseSet ∩ f.baseSet) :=
    fun _ hz => b.frame_domain (w.compact_source hz)
  let z' := BundleChartWeakH1.map e f p q t w b.compact_target hK him z
  have hv := BundleChartWeakH1.coefficients_representative_ae e f p q t w b.compact_target hK him
    b.source_transition b.agrees b.base_continuous b.frame_domain hE z
  have hsub : (BundleChartWeakH1.patch p w b.compact_target).region ⊆ t.region :=
    BundleChartWeakH1.region_subset_source (p := p) (q := q) (s := t) (w := w)
      (hKT := b.compact_target) (himage := him) (hS := b.source_transition) (hA := b.agrees)
  have ha := (RiemannianPatchAE.ae_iff (BundleChartWeakH1.patch p w b.compact_target)).mp
    (ae_restrict_of_ae_restrict_of_subset hsub hA)
  have he : ∃ v : OneFormH1Space.Space (rank := rank) w.U,
      OneFormH1Space.value w.U v =ᵐ[domainMeasure w.U] array f p A := by
    refine ⟨z', ?_⟩
    filter_upwards [hv, ha] with u hv ha
    apply PiLp.ext
    intro i
    rw [hv i]
    change BundleOneFormCoordinates.coefficients f p (LocalBundleH1Space.representative e t z) u i =
      BundleOneFormCoordinates.coefficients f p A u i
    dsimp only [BundleOneFormCoordinates.coefficients]
    rw [ha]
  refine ⟨b.radius, b.positive, ?_⟩
  exact he

end
end YangMillsUniqueness.Geometry.BundleSpatialH1Locality
