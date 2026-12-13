import YangMillsUniqueness.Geometry.CompactBundleTwoFormL2Space
import YangMillsUniqueness.Geometry.CocycleLieL2TwoFormRealization
import YangMillsUniqueness.Geometry.CocycleIntrinsicLieEnergy

/-! The intrinsic complete Hilbert space of actual adjoint Lie-bundle
two-forms. The geometric inner product uses one half the ordered tensor
contraction. Orthogonality, positivity and completeness are derived
from the smooth proper-group cocycle and the actual compact cover. -/

namespace YangMillsUniqueness.Geometry.CocycleIntrinsicTwoFormL2Space
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

omit [T2Space M]

abbrev Raw : Type _ := CocycleLieL2TwoFormRealization.Space G c
abbrev Ambient : Type _ := CompactBundleTwoFormL2Space.Raw (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)

set_option linter.defProp false in
def orthogonalChanges : CompactReferenceMetric.OrthogonalChanges
    (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) :=
  CompactPrincipalReference.orthogonal_changes G (CocycleCanonicalFrames.frameData G c)

@[implicit_reducible] def core : InnerProductSpace.Core ℝ (Raw G c) where
  inner z w := (CompactBundleTwoFormL2Space.core (orthogonalChanges G c)).inner z.val w.val
  conj_inner_symm z w := (CompactBundleTwoFormL2Space.core (orthogonalChanges G c)).conj_inner_symm z.val w.val
  re_inner_nonneg z := (CompactBundleTwoFormL2Space.core (orthogonalChanges G c)).re_inner_nonneg z.val
  add_left z w v := (CompactBundleTwoFormL2Space.core (orthogonalChanges G c)).add_left z.val w.val v.val
  smul_left z w a := (CompactBundleTwoFormL2Space.core (orthogonalChanges G c)).smul_left z.val w.val a
  definite z hz := Subtype.ext ((CompactBundleTwoFormL2Space.core (orthogonalChanges G c)).definite z.val hz)

def data : CoerciveHilbertRenorming.Data (Raw G c) where
  core := core G c
  lower := (CompactBundleTwoFormL2Space.data (orthogonalChanges G c)).lower
  upper := (CompactBundleTwoFormL2Space.data (orthogonalChanges G c)).upper
  lower_pos := (CompactBundleTwoFormL2Space.data (orthogonalChanges G c)).lower_pos
  upper_pos := (CompactBundleTwoFormL2Space.data (orthogonalChanges G c)).upper_pos
  bounds z := (CompactBundleTwoFormL2Space.data (orthogonalChanges G c)).bounds z.val

abbrev Space : Type _ := CoerciveHilbertRenorming.Space (data G c)

instance completeSpace : CompleteSpace (Space G c) := by infer_instance

def equivalence : Raw G c ≃L[ℝ] Space G c := CoerciveHilbertRenorming.equivalence (data G c)

def twoForm (z : Space G c) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] (CocycleAdjointBundles.lieCore G c).Fiber x :=
  CocycleLieL2TwoFormRealization.twoForm G c ((equivalence G c).symm z) x

def density (z w : Space G c) (x : M) : ℝ :=
  (1/2 : ℝ)*(∑ a : Fin 4, ∑ b : Fin 4, inner ℝ (show G.lie from twoForm G c z x (orthonormalFrame x a) (orthonormalFrame x b))
    (show G.lie from twoForm G c w x (orthonormalFrame x a) (orthonormalFrame x b)))

theorem density_ae (z w : Space G c) :
    CompactBundleTwoFormL2Space.density ((equivalence G c).symm z).val ((equivalence G c).symm w).val =ᵐ[
      RiemannianVolume.volume] density G c z w := by
  filter_upwards [CocycleLieL2TwoFormRealization.twoForm_embedding G c ((equivalence G c).symm z),
    CocycleLieL2TwoFormRealization.twoForm_embedding G c ((equivalence G c).symm w)] with x hz hw
  simp only [CompactBundleTwoFormL2Space.density,CompactBundleL2TensorPairing.density,density,twoForm]
  change (1/2 : ℝ)*(∑ a : Fin 4, ∑ b : Fin 4, CompactReferenceMetric.form (rank := rank) x
    (PrincipalLieL2TwoFormAtlas.representative G ((equivalence G c).symm z) x (orthonormalFrame x a) (orthonormalFrame x b))
    (PrincipalLieL2TwoFormAtlas.representative G ((equivalence G c).symm w) x (orthonormalFrame x a) (orthonormalFrame x b)))=_
  simp_rw [← hz,← hw,CocycleIntrinsicLieEnergy.form_embed G c]

theorem integrable (z w : Space G c) : Integrable (density G c z w) RiemannianVolume.volume :=
  (CompactBundleTwoFormL2Space.integrable (orthogonalChanges G c)
    ((equivalence G c).symm z).val ((equivalence G c).symm w).val).congr (density_ae G c z w)

theorem inner_eq_integral (z w : Space G c) :
    inner ℝ z w=∫ x, density G c z w x ∂RiemannianVolume.volume := by
  change CompactBundleTwoFormL2Space.pairing ((equivalence G c).symm z).val
    ((equivalence G c).symm w).val=_
  rw [CompactBundleTwoFormL2Space.pairing_eq_integral]
  exact integral_congr_ae (density_ae G c z w)

theorem norm_sq_eq_integral (z : Space G c) :
    ‖z‖^2=∫ x, (1/2 : ℝ)*(∑ a : Fin 4, ∑ b : Fin 4, ‖twoForm G c z x (orthonormalFrame x a) (orthonormalFrame x b)‖^2) ∂RiemannianVolume.volume := by
  rw [← real_inner_self_eq_norm_sq,inner_eq_integral]
  simp only [density,real_inner_self_eq_norm_sq]

theorem twoForm_ae_injective {z w : Space G c}
    (he : ∀ᵐ x ∂RiemannianVolume.volume, twoForm G c z x=twoForm G c w x) : z=w :=
  (equivalence G c).symm.injective (CocycleLieL2TwoFormRealization.twoForm_ae_injective G c he)

abbrev Index := CompactBundleL2Space.Index (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)

def localValue (i : Index G c) : Space G c →L[ℝ]
    Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U) :=
  (PrincipalLieL2TwoFormAtlas.localValue (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).comp
    (((PrincipalLieL2TwoFormAtlas.space (E := CocycleCanonicalFrames.Ambient G c) G).subtypeL).comp
      (equivalence G c).symm.toContinuousLinearMap)

theorem localValue_ae_lie (z : Space G c) (i : Index G c) :
    ∀ᵐ y ∂domainMeasure (CompactBundleCover.patches i).U, ∀ a b : Fin 4, localValue G c i z y a b ∈ G.lie :=
  (PrincipalLieL2TwoFormAtlas.mem_iff G _).mp ((equivalence G c).symm z).property i

theorem norm_localValue_le (i : Index G c) (z : Space G c) :
    ‖localValue G c i z‖≤(Real.sqrt (data G c).lower)⁻¹*‖z‖ :=
  (BundleAtlasL2TensorSpace.norm_localValue_le CompactBundleCover.centers CompactBundleCover.patches
    CompactBundleCover.frames i ((equivalence G c).symm z).val.val).trans (CoerciveHilbertRenorming.norm_from_le (data G c) z)

theorem weak_time_local (i : Index G c) {A v : ℝ → Space G c} {T : ℝ}
    (h : Model.HasWeakTimeDerivative A v T) :
    Model.HasWeakTimeDerivative (fun t => localValue G c i (A t)) (fun t => localValue G c i (v t)) T :=
  WeakTimeDerivativeMap.map (localValue G c i) h

local instance rawNormedAddCommGroup : NormedAddCommGroup (Raw G c) :=
  (PrincipalLieL2TwoFormAtlas.space (E := CocycleCanonicalFrames.Ambient G c) G).normedAddCommGroup

local instance rawInnerProductSpace : InnerProductSpace ℝ (Raw G c) :=
  (PrincipalLieL2TwoFormAtlas.space (E := CocycleCanonicalFrames.Ambient G c) G).innerProductSpace

local instance rawCompleteSpace : CompleteSpace (Raw G c) :=
  PrincipalLieL2TwoFormAtlas.complete (E := CocycleCanonicalFrames.Ambient G c) G

theorem weak_time_to {A v : ℝ → Raw G c} {T : ℝ} (h : Model.HasWeakTimeDerivative A v T) :
    Model.HasWeakTimeDerivative (fun t => equivalence G c (A t)) (fun t => equivalence G c (v t)) T :=
  WeakTimeDerivativeMap.map (H := Raw G c) (K := Space G c) (equivalence G c).toContinuousLinearMap h

theorem weak_time_from {A v : ℝ → Space G c} {T : ℝ} (h : Model.HasWeakTimeDerivative A v T) :
    Model.HasWeakTimeDerivative (fun t => (equivalence G c).symm (A t))
      (fun t => (equivalence G c).symm (v t)) T :=
  WeakTimeDerivativeMap.map (H := Space G c) (K := Raw G c) (equivalence G c).symm.toContinuousLinearMap h

end
end YangMillsUniqueness.Geometry.CocycleIntrinsicTwoFormL2Space
