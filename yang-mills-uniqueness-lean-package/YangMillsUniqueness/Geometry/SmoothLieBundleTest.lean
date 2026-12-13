import YangMillsUniqueness.Geometry.PrincipalH1GlobalCurvature
import Mathlib.Geometry.Manifold.VectorBundle.SmoothSection

/-! Genuine globally smooth adjoint Lie-valued bundle one-forms as spatial
tests. Smoothness is the actual manifold Hom-bundle condition. Compact
coordinate bounds and the same literal H1 graph are derived, not supplied
as extra analytic conditions on a test. -/

namespace YangMillsUniqueness.Geometry.SmoothLieBundleTest
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] [CompactSpace M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (G : ClosedMatrixGroup rank)

structure Test where
  oneForm : ∀ x : M, TangentSpace I x →L[ℝ] E x
  smooth : ContMDiff I (I.prod (modelWithCornersSelf ℝ (Domain →L[ℝ] MatrixFiber rank))) (⊤ : ℕ∞)
    (fun x => (⟨x,oneForm x⟩ : TotalSpace (Domain →L[ℝ] MatrixFiber rank)
      (fun x => TangentSpace I x →L[ℝ] E x)))
  lie : ∀ x : M, ∀ v : TangentSpace I x, oneForm x v∈AdjointLieFiber.fiber (E := E) G x

def zero : Test (E := E) G where
  oneForm _ := 0
  smooth := contMDiff_zeroSection ℝ (fun x : M => TangentSpace I x →L[ℝ] E x)
  lie x _ := (AdjointLieFiber.fiber (E := E) G x).zero_mem

instance nonempty : Nonempty (Test (E := E) G) := ⟨zero G⟩

abbrev Index := CompactBundleCover.indices (rank := rank) (E := E)
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := E)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := E)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := E)

theorem coordinates_smooth (ψ : Test (E := E) G) (p : M)
    (e : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas e] (a : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => BundleOneFormCoordinates.coefficients e p ψ.oneForm y a)
      (SmoothBundleFrame.source e e p) := by
  apply BundleOneFormCoordinates.coefficients_smooth e p ψ.oneForm ψ.smooth.contMDiffOn Subset.rfl
    (SmoothBundleFrame.source_target e e p) _ a
  intro y hy
  exact ⟨(chartAt Domain p).map_target (SmoothBundleFrame.source_target e e p hy),
    (SmoothBundleFrame.source_frames e e p hy).1⟩

def array (ψ : Test (E := E) G) (i : Index (rank := rank) (E := E)) (y : Domain) : CoefficientFiber rank :=
  WithLp.toLp 2 (BundleOneFormCoordinates.coefficients (frames i) (centers i) ψ.oneForm y)

theorem array_memLp (ψ : Test (E := E) G) (i : Index (rank := rank) (E := E)) (p : ℝ≥0∞) :
    MemLp (array G ψ i) p (domainMeasure (patches i).U) :=
  MemLp.of_eval_piLp fun a => CompactSmoothOneFormH1.memLp_of_continuous_compact (patches i).compact
    (patches i).patch_compact (fun y => BundleOneFormCoordinates.coefficients (frames i) (centers i) ψ.oneForm y a)
    (((coordinates_smooth G ψ (centers i) (frames i) a).continuousOn).mono
      (BundleFiniteCurvatureConnection.compact_reference_domain i)) p

def localGraph (ψ : Test (E := E) G) (i : Index (rank := rank) (E := E)) :
    OneFormH1Space.Space (rank := rank) (patches i).U :=
  CompactSmoothOneFormH1.graph (patches i).compact (patches i).open_patch
    (SmoothBundleFrame.source_open (frames i) (frames i) (centers i)) (patches i).patch_compact
    (BundleFiniteCurvatureConnection.compact_reference_domain i) (array G ψ i)
    (fun a => (coordinates_smooth G ψ (centers i) (frames i) a).of_le (by simp))

theorem localGraph_value_ae (ψ : Test (E := E) G) (i : Index (rank := rank) (E := E)) :
    OneFormH1Space.value (patches i).U (localGraph G ψ i) =ᵐ[domainMeasure (patches i).U] array G ψ i :=
  CompactSmoothOneFormH1.graph_value_ae (patches i).compact (patches i).open_patch
    (SmoothBundleFrame.source_open (frames i) (frames i) (centers i)) (patches i).patch_compact
    (BundleFiniteCurvatureConnection.compact_reference_domain i) (array G ψ i)
    (fun a => (coordinates_smooth G ψ (centers i) (frames i) a).of_le (by simp))

theorem localGraph_derivative_ae (ψ : Test (E := E) G) (i : Index (rank := rank) (E := E)) :
    OneFormH1Space.derivative (patches i).U (localGraph G ψ i) =ᵐ[domainMeasure (patches i).U]
      CompactSmoothOneFormH1.gradientField (array G ψ i) :=
  CompactSmoothOneFormH1.graph_derivative_ae (patches i).compact (patches i).open_patch
    (SmoothBundleFrame.source_open (frames i) (frames i) (centers i)) (patches i).patch_compact
    (BundleFiniteCurvatureConnection.compact_reference_domain i) (array G ψ i)
    (fun a => (coordinates_smooth G ψ (centers i) (frames i) a).of_le (by simp))

def boundedValue (ψ : Test (E := E) G) (i : Index (rank := rank) (E := E)) :
    Lp (CoefficientFiber rank) ∞ (domainMeasure (patches i).U) := (array_memLp G ψ i ∞).toLp (array G ψ i)

theorem boundedValue_ae (ψ : Test (E := E) G) (i : Index (rank := rank) (E := E)) :
    boundedValue G ψ i =ᵐ[domainMeasure (patches i).U] array G ψ i := MemLp.coeFn_toLp _

variable [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]

theorem local_representation (ψ : Test (E := E) G) (i : Index (rank := rank) (E := E)) :
    ∀ᵐ x ∂(RiemannianVolume.volume (M := M)).restrict (patches i).region,
      ψ.oneForm x=LocalBundleH1Space.representative (frames i) (patches i) (localGraph G ψ i) x := by
  apply (RiemannianPatchAE.ae_iff (patches i)).mpr
  filter_upwards [localGraph_value_ae G ψ i,ae_restrict_mem (patches i).open_patch.measurableSet] with y hv hy
  apply BundleOverlapCoefficients.coefficients_injective (frames i) (centers i) _ _
    ((patches i).patch_target hy) (CompactBundleCover.frame_domain i hy)
  intro a
  rw [LocalBundleH1Space.coefficients_representative (frames i) (patches i) (CompactBundleCover.frame_domain i)
    (localGraph G ψ i) hy a]
  exact (congrArg (fun v : CoefficientFiber rank => v a) hv).symm

def atlas (ψ : Test (E := E) G) : CompactBundleH1Space.Atlas (rank := rank) (E := E) :=
  BundleAtlasReconstruction.assemble centers patches frames CompactBundleCover.frame_domain ψ.oneForm
    (localGraph G ψ) (local_representation G ψ)

theorem atlas_local (ψ : Test (E := E) G) (i : Index (rank := rank) (E := E)) :
    BundleAtlasH1Space.localValue centers patches frames i (atlas G ψ)=localGraph G ψ i := rfl

variable (d : PrincipalFrameCocycle.Data G (CompactBundleCover.frames (rank := rank) (E := E)))

include d in
theorem atlas_lie (ψ : Test (E := E) G) : atlas G ψ∈PrincipalLieH1Atlas.space (E := E) G := by
  apply (PrincipalLieH1Atlas.mem_iff G (atlas G ψ)).mpr
  intro i
  filter_upwards [localGraph_value_ae G ψ i,ae_restrict_mem (patches i).open_patch.measurableSet] with y hv hy
  intro a
  have hl := (AdjointLieFiber.mem_iff G d i (CompactBundleCover.frame_domain i hy) _).mp
    (ψ.lie ((chartAt Domain (centers i)).symm y) (frame (centers i) _ a))
  change BundleOneFormCoordinates.coefficients (frames i) (centers i) ψ.oneForm y a∈G.lie at hl
  change OneFormH1Space.value (patches i).U (localGraph G ψ i) y a∈G.lie
  rw [hv]
  exact hl

def h1 (ψ : Test (E := E) G) : PrincipalLieH1Atlas.space (E := E) G := ⟨atlas G ψ,atlas_lie G d ψ⟩

theorem oneForm_ae (ψ : Test (E := E) G) :
    ∀ᵐ x ∂RiemannianVolume.volume, ψ.oneForm x=CompactIntrinsicEnergy.oneForm (h1 G d ψ).val x :=
  BundleAtlasGluing.unique centers patches frames CompactBundleCover.covers (atlas G ψ) (local_representation G ψ)

theorem h1_local_bounded_ae (ψ : Test (E := E) G) (i : Index (rank := rank) (E := E)) :
    boundedValue G ψ i =ᵐ[domainMeasure (patches i).U]
      OneFormH1Space.value (patches i).U (BundleAtlasH1Space.localValue centers patches frames i (h1 G d ψ).val) := by
  filter_upwards [boundedValue_ae G ψ i,localGraph_value_ae G ψ i] with y hb hv
  exact hb.trans hv.symm

end
end YangMillsUniqueness.Geometry.SmoothLieBundleTest
