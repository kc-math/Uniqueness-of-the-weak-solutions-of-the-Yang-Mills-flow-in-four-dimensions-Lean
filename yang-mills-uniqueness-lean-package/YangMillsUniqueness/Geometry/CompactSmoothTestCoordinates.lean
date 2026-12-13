import YangMillsUniqueness.Geometry.SmoothLieBundleTest
import YangMillsUniqueness.Geometry.CompactReferenceDerivative
import YangMillsUniqueness.Geometry.MetricOneFormCompactGreen

/-! Genuine compact coordinate zero extensions of a smooth global scalar
times a smooth bundle test, on an actual patch and the fixed canonical
partition. Literal values and ordinary derivative germs are retained. -/
namespace YangMillsUniqueness.Geometry.CompactSmoothTestCoordinates
noncomputable section
open Bundle Manifold Set Filter Spatial WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

section Support
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M] [T2Space M] [CompactSpace M]
  (p : M) (s : IntrinsicMetricPatch.Patch p) (φ : M→ℝ)
  (hφs : tsupport φ⊆s.region)

/-- The actual chart image of the manifold closed support. -/
def coordinateSupport : Set Domain := chartAt Domain p '' tsupport φ

include hφs in
omit [T2Space M] [CompactSpace M] in
theorem coordinateSupport_subset : coordinateSupport p φ⊆s.U := by
  rintro y ⟨x,hx,rfl⟩
  exact (s.mem_region_iff.mp (hφs hx)).2

include hφs in
omit [T2Space M] in
theorem coordinateSupport_compact : IsCompact (coordinateSupport p φ) :=
  (isClosed_tsupport φ).isCompact.image_of_continuousOn
    ((chartAt Domain p).continuousOn.mono (hφs.trans s.region_source))
end Support

section Test
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  {E : M→Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x,NormedAddCommGroup (E x)] [∀ x,NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (G : ClosedMatrixGroup rank)
  (e : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas e]
  {p : M} (s : IntrinsicMetricPatch.Patch p) (φ : M→ℝ)
  (ψ : SmoothLieBundleTest.Test (E := E) G)

/-- Zero is chosen off the working coordinate patch, not through a
possibly arbitrary totalized inverse-chart value. -/
def value (y : Domain) (n : Fin 4) : MatrixFiber rank := by
  classical
  exact if y∈s.U then φ ((chartAt Domain p).symm y) •
    BundleOneFormCoordinates.coefficients e p ψ.oneForm y n else 0

omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
omit [T2Space M] in
theorem value_eq {y : Domain} (hy : y∈s.U) (n : Fin 4) :
    value G e s φ ψ y n=φ ((chartAt Domain p).symm y) •
      BundleOneFormCoordinates.coefficients e p ψ.oneForm y n := by
  classical
  exact ite_eq_left hy

omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
omit [T2Space M] in
theorem value_eq_section {y : Domain} (hy : y∈s.U) (n : Fin 4) :
    value G e s φ ψ y n=BundleOneFormCoordinates.coefficients e p
      (fun x=>φ x • ψ.oneForm x) y n := by
  rw [value_eq G e s φ ψ hy]
  simp only [BundleOneFormCoordinates.coefficients,smul_apply,map_smul]

omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
omit [T2Space M] in
/-- Exact SAME-field identity on a genuine neighborhood inside the patch. -/
theorem value_germ {y : Domain} (hy : y∈s.U) (n : Fin 4) :
    (fun z=>value G e s φ ψ z n)=ᶠ[𝓝 y]
      fun z=>BundleOneFormCoordinates.coefficients e p (fun x=>φ x • ψ.oneForm x) z n := by
  filter_upwards [s.open_patch.mem_nhds hy] with z hz
  exact value_eq_section G e s φ ψ hz n

omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
omit [T2Space M] in
/-- Full ordinary Frechet derivatives agree by the genuine value germ. -/
theorem value_fderiv {y : Domain} (hy : y∈s.U) (n : Fin 4) (w : Domain) :
    fderiv ℝ (fun z=>value G e s φ ψ z n) y w=
      fderiv ℝ (fun z=>BundleOneFormCoordinates.coefficients e p
        (fun x=>φ x • ψ.oneForm x) z n) y w :=
  congrArg (fun L : Domain→L[ℝ] MatrixFiber rank=>L w) ((value_germ G e s φ ψ hy n).fderiv_eq (𝕜 := ℝ))

variable (hφs : tsupport φ⊆s.region)

omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
omit [T2Space M] in
theorem value_zero_off {y : Domain} (hy : y∉coordinateSupport p φ) (n : Fin 4) :
    value G e s φ ψ y n=0 := by
  classical
  by_cases hyU : y∈s.U
  · rw [value_eq G e s φ ψ hyU]
    have hz : φ ((chartAt Domain p).symm y)=0 := by
      by_contra hn
      exact hy ⟨(chartAt Domain p).symm y,subset_tsupport φ hn,(chartAt Domain p).right_inv (s.patch_target hyU)⟩
    rw [hz,zero_smul]
  · exact ite_eq_right hyU

omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
include hφs in
omit [T2Space M] in
theorem value_support (n : Fin 4) : tsupport (fun y=>value G e s φ ψ y n)⊆coordinateSupport p φ := by
  apply closure_minimal _ (coordinateSupport_compact p s φ hφs).isClosed
  intro y hy
  by_contra hn
  exact hy (value_zero_off G e s φ ψ hn n)

variable (hφ : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) φ)
  (hEK : s.K⊆SmoothBundleFrame.source e e p)

include hφs hφ hEK in
omit [T2Space M] in
/-- Genuine global coordinate smoothness and compact support are
constructed, with every boundary germ proved rather than supplied. -/
theorem value_smooth_compact (n : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y=>value G e s φ ψ y n)∧
      HasCompactSupport (fun y=>value G e s φ ψ y n) := by
  apply MetricOneFormCompactGreen.smooth_compact_of_local_zero s.open_patch
    (coordinateSupport_compact p s φ hφs) (coordinateSupport_subset p s φ hφs)
  · have hscalar : ContDiffOn ℝ (⊤ : ℕ∞) (fun y=>φ ((chartAt Domain p).symm y)) s.U :=
      (contMDiffOn_iff_contDiffOn.mp (hφ.comp_contMDiffOn contMDiffOn_chart_symm)).mono s.patch_target
    have hcoeff := (SmoothLieBundleTest.coordinates_smooth G ψ p e n).mono (s.patch_compact.trans hEK)
    apply (hscalar.smul hcoeff).congr
    intro y hy
    exact value_eq G e s φ ψ hy n
  · intro y hy
    exact value_zero_off G e s φ ψ hy n

include hφs in
omit [T2Space M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
/-- The closed support is genuinely inside the SAME open working patch. -/
theorem value_support_patch (n : Fin 4) : tsupport (fun y=>value G e s φ ψ y n)⊆s.U :=
  (value_support G e s φ ψ hφs n).trans (coordinateSupport_subset p s φ hφs)

local notation "Index" => CompactBundleCover.indices (rank := rank) (E := E)
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := E)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := E)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := E)
local notation "ρ" => CompactReferenceDerivative.partition (rank := rank) (E := E)

/-- This specializes to the actual constructed fixed canonical partition,
without any supplied cover, compact-support or analytic premise. -/
def partitionValue (a : Index) (Q : SmoothLieBundleTest.Test (E := E) G) : Domain→Fin 4→MatrixFiber rank :=
  value G (frames a) (patches a) (ρ a) Q

theorem partitionValue_smooth_compact (a : Index) (Q : SmoothLieBundleTest.Test (E := E) G) (n : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y=>partitionValue G a Q y n)∧
      HasCompactSupport (fun y=>partitionValue G a Q y n) :=
  value_smooth_compact G (frames a) (patches a) (ρ a) Q
    (CompactReferenceDerivative.partition_regions (rank := rank) (E := E) a)
    (ρ a).contMDiff (BundleFiniteCurvatureConnection.compact_reference_domain a) n

omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem partitionValue_support (a : Index) (Q : SmoothLieBundleTest.Test (E := E) G) (n : Fin 4) :
    tsupport (fun y=>partitionValue G a Q y n)⊆(patches a).U :=
  value_support_patch G (frames a) (patches a) (ρ a) Q
    (CompactReferenceDerivative.partition_regions (rank := rank) (E := E) a) n

omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem partitionValue_germ (a : Index) (Q : SmoothLieBundleTest.Test (E := E) G)
    {y : Domain} (hy : y∈(patches a).U) (n : Fin 4) :
    (fun z=>partitionValue G a Q z n)=ᶠ[𝓝 y]
      fun z=>BundleOneFormCoordinates.coefficients (frames a) (centers a)
        (fun x=>ρ a x • Q.oneForm x) z n :=
  value_germ G (frames a) (patches a) (ρ a) Q hy n

end Test
end
end YangMillsUniqueness.Geometry.CompactSmoothTestCoordinates
