import YangMillsUniqueness.Geometry.CompactBundleIntrinsicL2Space
import YangMillsUniqueness.Geometry.CocycleLieL2Realization
import YangMillsUniqueness.Geometry.CocycleIntrinsicLieEnergy

/-!
# The intrinsic complete L2 Hilbert space of an actual adjoint Lie bundle

A genuine smooth proper-group cocycle constructs the orthogonal frame
changes. The closed global Lie coefficient space receives the actual
integral inner product. The associated Lie-bundle form, H1 inclusion,
bounded local restrictions and weak time derivatives all refer to the
same field; no positive-time spatial H1 assumption is imposed.
-/

namespace YangMillsUniqueness.Geometry.CocycleIntrinsicL2Space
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

abbrev Raw : Type _ := CocycleLieL2Realization.Space G c
abbrev Ambient : Type _ := CompactBundleL2Space.Space (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)

set_option linter.defProp false in
def orthogonalChanges : CompactReferenceMetric.OrthogonalChanges
    (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) :=
  CompactPrincipalReference.orthogonal_changes G (CocycleCanonicalFrames.frameData G c)

@[implicit_reducible] def core : InnerProductSpace.Core ℝ (Raw G c) where
  inner z w := CompactBundleL2Pairing.pairing z.val w.val
  conj_inner_symm z w := by
    simpa only [conj_trivial] using CompactBundleL2Pairing.pairing_symm w.val z.val
  re_inner_nonneg z := CompactBundleL2Pairing.pairing_self_nonneg z.val
  add_left z w v := CompactBundleL2Pairing.pairing_add_left (orthogonalChanges G c) z.val w.val v.val
  smul_left z w a := by
    change CompactBundleL2Pairing.pairing (a • z.val) w.val = _
    simpa only [conj_trivial] using CompactBundleL2Pairing.pairing_smul_left a z.val w.val
  definite z hz := Subtype.ext (CompactBundleL2Pairing.pairing_definite (orthogonalChanges G c) z.val hz)

def data : CoerciveHilbertRenorming.Data (Raw G c) where
  core := core G c
  lower := (CompactBundleIntrinsicL2Space.data (orthogonalChanges G c)).lower
  upper := (CompactBundleIntrinsicL2Space.data (orthogonalChanges G c)).upper
  lower_pos := (CompactBundleIntrinsicL2Space.data (orthogonalChanges G c)).lower_pos
  upper_pos := (CompactBundleIntrinsicL2Space.data (orthogonalChanges G c)).upper_pos
  bounds z := (CompactBundleIntrinsicL2Space.data (orthogonalChanges G c)).bounds z.val

abbrev Space : Type _ := CoerciveHilbertRenorming.Space (data G c)

instance completeSpace : CompleteSpace (Space G c) := by infer_instance

def equivalence : Raw G c ≃L[ℝ] Space G c := CoerciveHilbertRenorming.equivalence (data G c)

def oneForm (z : Space G c) (x : M) : TangentSpace I x →L[ℝ] (CocycleAdjointBundles.lieCore G c).Fiber x :=
  CocycleLieL2Realization.oneForm G c ((equivalence G c).symm z) x

def density (z w : Space G c) (x : M) : ℝ :=
  ∑ a : Fin 4, inner ℝ (show G.lie from oneForm G c z x (orthonormalFrame x a))
    (show G.lie from oneForm G c w x (orthonormalFrame x a))

theorem density_ae (z w : Space G c) :
    CompactBundleL2Pairing.density ((equivalence G c).symm z).val ((equivalence G c).symm w).val =ᵐ[
      RiemannianVolume.volume] density G c z w := by
  filter_upwards [CocycleLieL2Realization.oneForm_embedding G c ((equivalence G c).symm z),
    CocycleLieL2Realization.oneForm_embedding G c ((equivalence G c).symm w)] with x hz hw
  simp only [CompactBundleL2Pairing.density,density,oneForm]
  change (∑ a : Fin 4, CompactReferenceMetric.form (rank := rank) x
    (PrincipalLieL2Atlas.representative G ((equivalence G c).symm z) x (orthonormalFrame x a))
    (PrincipalLieL2Atlas.representative G ((equivalence G c).symm w) x (orthonormalFrame x a)))=_
  simp_rw [← hz,← hw,CocycleIntrinsicLieEnergy.form_embed G c]

theorem integrable (z w : Space G c) : Integrable (density G c z w) RiemannianVolume.volume :=
  (CompactBundleL2Pairing.integrable (orthogonalChanges G c)
    ((equivalence G c).symm z).val ((equivalence G c).symm w).val).congr (density_ae G c z w)

theorem inner_eq_integral (z w : Space G c) :
    inner ℝ z w=∫ x, density G c z w x ∂RiemannianVolume.volume :=
  integral_congr_ae (density_ae G c z w)

theorem norm_sq_eq_integral (z : Space G c) :
    ‖z‖^2=∫ x, (∑ a : Fin 4, ‖oneForm G c z x (orthonormalFrame x a)‖^2) ∂RiemannianVolume.volume := by
  rw [← real_inner_self_eq_norm_sq,inner_eq_integral]
  simp only [density,real_inner_self_eq_norm_sq]

theorem oneForm_ae_injective {z w : Space G c}
    (he : ∀ᵐ x ∂RiemannianVolume.volume, oneForm G c z x=oneForm G c w x) : z=w :=
  (equivalence G c).symm.injective (CocycleLieL2Realization.oneForm_ae_injective G c he)

def h1Coefficient : CocycleWeakLieRealization.Space G c →L[ℝ] Space G c :=
  (equivalence G c).toContinuousLinearMap.comp
    (PrincipalLieL2Atlas.h1Coefficient (E := CocycleCanonicalFrames.Ambient G c) G)

theorem h1Coefficient_injective : Function.Injective (h1Coefficient G c) :=
  (equivalence G c).injective.comp
    (PrincipalLieL2Atlas.h1Coefficient_injective (E := CocycleCanonicalFrames.Ambient G c) G)

theorem norm_h1Coefficient_le (z : CocycleWeakLieRealization.Space G c) :
    ‖h1Coefficient G c z‖≤Real.sqrt (data G c).upper*‖z‖ :=
  (CoerciveHilbertRenorming.norm_to_le (data G c) (PrincipalLieL2Atlas.h1Coefficient G z)).trans
    (mul_le_mul_of_nonneg_left (PrincipalLieL2Atlas.norm_h1Coefficient_le G z) (Real.sqrt_nonneg _))

theorem h1_oneForm (z : CocycleWeakLieRealization.Space G c) :
    oneForm G c (h1Coefficient G c z)=CocycleWeakLieRealization.oneForm G c z := rfl

abbrev Index := CompactBundleL2Space.Index (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)

def localValue (i : Index G c) : Space G c →L[ℝ]
    Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U) :=
  (CompactBundleL2Space.localValue (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).comp
    (((PrincipalLieL2Atlas.space (E := CocycleCanonicalFrames.Ambient G c) G).subtypeL).comp
      (equivalence G c).symm.toContinuousLinearMap)

theorem localValue_ae_lie (z : Space G c) (i : Index G c) :
    ∀ᵐ y ∂domainMeasure (CompactBundleCover.patches i).U, ∀ a : Fin 4, localValue G c i z y a ∈ G.lie :=
  (PrincipalLieL2Atlas.mem_iff G _).mp ((equivalence G c).symm z).property i

theorem norm_localValue_le (i : Index G c) (z : Space G c) :
    ‖localValue G c i z‖≤(Real.sqrt (data G c).lower)⁻¹*‖z‖ :=
  (CompactBundleL2Space.norm_localValue_le (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i
    ((equivalence G c).symm z).val).trans (CoerciveHilbertRenorming.norm_from_le (data G c) z)

theorem weak_time_local (i : Index G c) {A v : ℝ → Space G c} {T : ℝ}
    (h : Model.HasWeakTimeDerivative A v T) :
    Model.HasWeakTimeDerivative (fun t => localValue G c i (A t)) (fun t => localValue G c i (v t)) T :=
  WeakTimeDerivativeMap.map (localValue G c i) h

theorem weak_time_to {A v : ℝ → Raw G c} {T : ℝ} (h : Model.HasWeakTimeDerivative A v T) :
    Model.HasWeakTimeDerivative (fun t => equivalence G c (A t)) (fun t => equivalence G c (v t)) T :=
  CoerciveHilbertRenorming.weak_time_to (data G c) h

theorem weak_time_from {A v : ℝ → Space G c} {T : ℝ} (h : Model.HasWeakTimeDerivative A v T) :
    Model.HasWeakTimeDerivative (fun t => (equivalence G c).symm (A t))
      (fun t => (equivalence G c).symm (v t)) T :=
  CoerciveHilbertRenorming.weak_time_from (data G c) h

end
end YangMillsUniqueness.Geometry.CocycleIntrinsicL2Space
