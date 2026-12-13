import YangMillsUniqueness.Geometry.PrincipalReferenceOneForm
import YangMillsUniqueness.Geometry.LocalCoordinateGauge
import YangMillsUniqueness.Spatial.CompactSmoothOneFormH1
import YangMillsUniqueness.Spatial.WeakCurl

/-! Literal curvature of the constructed smooth principal reference.
Its frame covariance follows from the actual affine change law and local
matrix calculus. All identities concern genuine chart/frame domains. -/

namespace YangMillsUniqueness.Geometry.PrincipalReferenceCurvature
noncomputable section
open Bundle Manifold Set Filter Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric MeasureTheory
open scoped Bundle ContDiff Topology BigOperators ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  {ι : Type*} [Fintype ι] {G : ClosedMatrixGroup rank}
  {frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)}
  [∀ i, MemTrivializationAtlas (frames i)]
  (d : PrincipalFrameCocycle.Data G frames)
  (ρ : SmoothPartitionOfUnity ι I M univ) (hρ : ρ.IsSubordinate (fun k => (frames k).baseSet))

def field (j : ι) (p : M) : MatrixConnection rank :=
  fun y i => PrincipalReferenceCoefficients.potential d ρ j p y i

def curvature (j : ι) (p : M) (y : Domain) (a b : Fin 4) : MatrixFiber rank :=
  CoordinateCurvature.curvature (field d ρ j p) y a b

def array (j : ι) (p : M) (y : Domain) : HilbertCurvature.TensorFiber rank :=
  WithLp.toLp 2 (fun a => WithLp.toLp 2 (curvature d ρ j p y a))

omit [Fintype ι] [IsManifold I (⊤ : ℕ∞) M]
  [∀ x, NormedSpace ℝ (E x)] [VectorBundle ℝ (MatrixFiber rank) E]
  [∀ i, MemTrivializationAtlas (frames i)]
  [∀ x, NormedAddCommGroup (E x)] [FiberBundle (MatrixFiber rank) E] in
private theorem source_left (j m : ι) (p : M) :
    SmoothBundleFrame.source (frames j) (frames m) p ⊆
      SmoothBundleFrame.source (frames j) (frames j) p := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,⟨hx.1,hx.2.1,hx.2.1⟩,rfl⟩

include hρ in
theorem field_smooth (j : ι) (p : M) (a : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => field d ρ j p y a)
      (SmoothBundleFrame.source (frames j) (frames j) p) :=
  PrincipalReferenceSmooth.potential d ρ hρ j p a

include hρ in
theorem frame_covariance (j m : ι) (p : M) {y : Domain}
    (hy : y∈SmoothBundleFrame.source (frames j) (frames m) p) (a b : Fin 4) :
    curvature d ρ m p y a b=
      ClosedMatrixGroup.conjugate (PrincipalFrameCoordinates.coordinate d j m p y)
        (curvature d ρ j p y a b) := by
  apply LocalCoordinateGauge.curvature_affine_orthogonal_on (field d ρ j p) (field d ρ m p)
    (PrincipalFrameCoordinates.coordinate d j m p)
    (SmoothBundleFrame.source_open (frames j) (frames m) p)
    (fun i => (field_smooth d ρ hρ j p i).mono (source_left j m p))
    (PrincipalFrameCoordinates.smooth d j m p)
    (fun z hz => G.orthogonal _ (d.group_mem j m _ (SmoothBundleFrame.source_frames (frames j) (frames m) p hz)))
    (fun z hz i => PrincipalReferenceAffine.affine d ρ hρ j m p hz i) hy a b


include hρ in
theorem derivative_smooth (j : ι) (p : M) (a b : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => CoordinateCurvature.derivativeArray (field d ρ j p) y a b)
      (SmoothBundleFrame.source (frames j) (frames j) p) := by
  intro y hy
  exact ((((field_smooth d ρ hρ j p b).contDiffAt
    ((SmoothBundleFrame.source_open (frames j) (frames j) p).mem_nhds hy)).fderiv_right
      (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const).contDiffWithinAt

include hρ in
theorem curvature_smooth (j : ι) (p : M) (a b : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => curvature d ρ j p y a b)
      (SmoothBundleFrame.source (frames j) (frames j) p) := by
  exact ((derivative_smooth d ρ hρ j p a b).sub (derivative_smooth d ρ hρ j p b a)).add
    (((field_smooth d ρ hρ j p a).mul (field_smooth d ρ hρ j p b)).sub
      ((field_smooth d ρ hρ j p b).mul (field_smooth d ρ hρ j p a)))

include hρ in
theorem array_continuous (j : ι) (p : M) :
    ContinuousOn (array d ρ j p) (SmoothBundleFrame.source (frames j) (frames j) p) := by
  unfold array
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  intro a
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  exact continuousOn_pi.mpr fun b => (curvature_smooth d ρ hρ j p a b).continuousOn

include hρ in
theorem array_memLp_on_compact (j : ι) (p : M) {K U : Set Domain}
    (hK : IsCompact K) (hUK : U⊆K)
    (hKV : K⊆SmoothBundleFrame.source (frames j) (frames j) p) (q : ℝ≥0∞) :
    MemLp (array d ρ j p) q (domainMeasure U) :=
  CompactSmoothOneFormH1.memLp_of_continuous_compact hK hUK (array d ρ j p)
    ((array_continuous d ρ hρ j p).mono hKV) q

include hρ in
theorem weak_curvature (j : ι) (p : M) {U : Set Domain} (hU : IsOpen U)
    (hUV : U⊆SmoothBundleFrame.source (frames j) (frames j) p) :
    WeakExterior.WeakCurvature U (fun y => WithLp.toLp 2 (field d ρ j p y)) (array d ρ j p) := by
  have hgrad (a : Fin 4) : WeakGradient U (fun y => field d ρ j p y a)
      (BallPoincare.coordinateGradient (fun y => field d ρ j p y a)) :=
    LocalSmoothWeakGradient.weakGradient_coordinateGradient_on hU
      (((field_smooth d ρ hρ j p a).of_le (by simp)).mono hUV)
  apply (WeakExterior.weakCurl_of_component_gradients (fun y => WithLp.toLp 2 (field d ρ j p y))
    (fun a => BallPoincare.coordinateGradient (fun y => field d ρ j p y a)) hgrad).congr Filter.EventuallyEq.rfl
  filter_upwards with y
  ext a b
  change fderiv ℝ (fun z => field d ρ j p z b) y (EuclideanSpace.basisFun (Fin 4) ℝ a)-
      fderiv ℝ (fun z => field d ρ j p z a) y (EuclideanSpace.basisFun (Fin 4) ℝ b)=
    CoordinateCurvature.curvature (field d ρ j p) y a b-⁅field d ρ j p y a,field d ρ j p y b⁆
  simp only [CoordinateCurvature.curvature,CoordinateCurvature.derivativeArray]
  abel

end
end YangMillsUniqueness.Geometry.PrincipalReferenceCurvature
