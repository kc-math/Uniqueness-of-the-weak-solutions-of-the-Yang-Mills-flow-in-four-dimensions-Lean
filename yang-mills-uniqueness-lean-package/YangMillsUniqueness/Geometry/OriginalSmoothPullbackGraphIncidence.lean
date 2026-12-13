import YangMillsUniqueness.Geometry.OriginalSmoothPrincipalPullback
import YangMillsUniqueness.Spatial.CompactSmoothMatrixGraphDerivative
import YangMillsUniqueness.Geometry.BundleOneFormH1GraphRealization

/-! The particular smooth ORIGINAL gauge's supplied weak graph has its
actual ordinary derivative. Literal original trace graphs then recover
ONE typed global pullback deviation and satisfy the full inverse total
equation. No canonical H1, action, energy, or convergence input. -/
namespace YangMillsUniqueness.Geometry.OriginalSmoothPullbackGraphIncidence
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

variable {rank : ℕ} {M Z ι : Type*}
  [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] [TopologicalSpace Z]
  (G : ClosedMatrixGroup rank) (proj : Z→M) (d : PrincipalBundleAtlas.Data (ι := ι) G proj)
local notation "c" => PrincipalBundleAtlas.cocycle G proj d
variable (F : PrincipalGaugeOriginalClassification.Automorphism G proj d)
  (hF : PrincipalGaugeSmoothRealization.Smooth G proj d F)
  (i : ι) (p : M) (r : Patch p)
  (hframe : MapsTo (chartAt Domain p).symm r.K ((PrincipalBundleAtlas.cocycle G proj d).baseSet i))
local notation "Q" => OriginalSmoothPrincipalPullback.coordinate G proj d F i p
local notation "frames" => OriginalPrincipalReference.frame G c

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [CompactSpace M] [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
include hframe in
private theorem patch_source {y : Domain} (hy : y∈r.K) :
    y∈SmoothBundleFrame.source (frames i) (frames i) p :=
  ⟨(chartAt Domain p).symm y,⟨(chartAt Domain p).map_target (r.compact_target hy),
    hframe hy,hframe hy⟩,(chartAt Domain p).right_inv (r.compact_target hy)⟩

variable (g : WeakSobolevClosed.weakGraph (rank := rank) r.U)
  (hg : MatrixH1Restriction.value r.U g=ᵐ[domainMeasure r.U] fun y=>
    PrincipalGaugeSmoothRealization.coefficient G proj d F i ((chartAt Domain p).symm y))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
include hF hframe hg in
/-- The derivative of the SAME given original graph is forced by local
smoothness and genuine weak-gradient uniqueness. -/
theorem gauge_gradient_ae : ∀ᵐ y∂domainMeasure r.U,∀ n : Fin 4,
    MatrixH1Restriction.gradient r.U g y n=fderiv ℝ Q y (EuclideanSpace.single n 1) := by
  have hf : ContDiffOn ℝ 1 Q (SmoothBundleFrame.source (frames i) (frames i) p) :=
    (OriginalSmoothPrincipalPullback.coordinate_smooth G proj d F hF i p).of_le (by simp)
  have he := CompactSmoothMatrixGraphDerivative.derivative_ae r.compact
    (SmoothBundleFrame.source_open (frames i) (frames i) p) r.patch_compact
    (fun _ hy=>patch_source G proj d i p r hframe hy) Q hf r.open_patch g hg
  filter_upwards [he] with y hy
  intro n
  exact (congrArg (fun v : CoefficientFiber rank=>v n) hy).trans
    (SmoothWeakGradient.coordinateGradient_apply Q y n)

variable {J : Set ℝ}
  (s : OriginalPrincipalSmoothSourceDifference.Data G (PrincipalBundleAtlas.cocycle G proj d) J)
  {t : ℝ} (ht : t∈J)
  (q : OneFormH1Space.Space (rank := rank) r.U)
  (hq : ∀ᵐ y∂domainMeasure r.U,∀ n : Fin 4,
    OneFormH1Space.value r.U q y n=
      OriginalSmoothPrincipalPullback.potential G proj d F s t i ((chartAt Domain p).symm y)
          (frame p ((chartAt Domain p).symm y) n)-
        OriginalPrincipalReference.potential G (PrincipalBundleAtlas.cocycle G proj d) i p y n)

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
include hF hframe hq in
/-- The literal original pulled-back-minus-reference graph represents
ONE actual typed global Lie one-form, with no compatibility input. -/
theorem pullback_graph_value_ae : ∀ᵐ y∂domainMeasure r.U,∀ n : Fin 4,
    OneFormH1Space.value r.U q y n=
      BundleOneFormCoordinates.coefficients (frames i) p
        (CocycleOriginalOneFormH1Graph.ambient G c
          (OriginalSmoothPrincipalPullback.lieDeviation G proj d F hF s ht)) y n := by
  filter_upwards [hq,ae_restrict_mem r.open_patch.measurableSet] with y hy hmem
  intro n
  have hs := patch_source G proj d i p r hframe (r.patch_compact hmem)
  have he := OriginalSmoothPrincipalPullback.original_coordinates G proj d F hF s ht i
    (hframe (r.patch_compact hmem)) (frame p ((chartAt Domain p).symm y) n)
  rw [OriginalPrincipalReferenceOneForm.coordinates G c i p hs n] at he
  exact (hy n).trans he.symm

omit [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
include hF hframe hg hq in
/-- Literal original trace graphs and the actual smooth pullback imply
the full inverse TOTAL equation, including its actual derivative term. -/
theorem inverse_total_ae : ∀ᵐ y∂domainMeasure r.U,∀ n : Fin 4,
    s.potential t i ((chartAt Domain p).symm y) (frame p ((chartAt Domain p).symm y) n)=
      MatrixH1Restriction.value r.U g y*
        (OriginalPrincipalReference.potential G c i p y n+OneFormH1Space.value r.U q y n)*
          MatrixFiber.transpose (MatrixH1Restriction.value r.U g y)-
      MatrixH1Restriction.gradient r.U g y n*MatrixFiber.transpose (MatrixH1Restriction.value r.U g y) := by
  filter_upwards [hg,hq,gauge_gradient_ae G proj d F hF i p r hframe g hg,
    ae_restrict_mem r.open_patch.measurableSet] with y hg hq hd hmem
  intro n
  have hs := patch_source G proj d i p r hframe (r.patch_compact hmem)
  have he := OriginalSmoothPrincipalPullback.inverse_total_coordinate G proj d F hF s t i p hs n
  have hval : MatrixH1Restriction.value r.U g y=Q y := hg
  have htotal : OriginalPrincipalReference.potential G c i p y n+OneFormH1Space.value r.U q y n=
      OriginalSmoothPrincipalPullback.potential G proj d F s t i ((chartAt Domain p).symm y)
        (frame p ((chartAt Domain p).symm y) n) := by rw [hq n];abel
  rw [hval,htotal,hd n]
  exact he

end
end YangMillsUniqueness.Geometry.OriginalSmoothPullbackGraphIncidence
