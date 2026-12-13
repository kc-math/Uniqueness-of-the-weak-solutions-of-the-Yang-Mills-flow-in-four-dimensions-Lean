import YangMillsUniqueness.Geometry.CompactBundleL2TensorPairing
import YangMillsUniqueness.Analysis.CoerciveHilbertRenorming

/-!
# The intrinsic complete Hilbert space of bundle two-forms

The standard two-form inner product is one half the ordered two-tensor
contraction. Its complete Hilbert topology and local restrictions are
derived from the actual compatible atlas, bundle metric and volume.
-/

namespace YangMillsUniqueness.Geometry.CompactBundleTwoFormL2Space
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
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
  (horth : CompactReferenceMetric.OrthogonalChanges (rank := rank) (E := E))

omit [T2Space M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]

abbrev Raw : Type _ := BundleAtlasL2TensorSpace.compactTwoFormSpace (rank := rank) (E := E)
abbrev Index := CompactBundleL2TensorPairing.Index (rank := rank) (E := E)

def density (z w : Raw (rank := rank) (E := E)) (x : M) : ℝ :=
  (1/2 : ℝ) * CompactBundleL2TensorPairing.density z.val w.val x

def pairing (z w : Raw (rank := rank) (E := E)) : ℝ :=
  (1/2 : ℝ) * CompactBundleL2TensorPairing.pairing z.val w.val

omit [BorelSpace M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem pairing_eq_integral (z w : Raw (rank := rank) (E := E)) :
    pairing z w=∫ x, density z w x ∂RiemannianVolume.volume := by
  simp only [pairing,density,integral_const_mul,CompactBundleL2TensorPairing.pairing]

include horth in
theorem integrable (z w : Raw (rank := rank) (E := E)) :
    Integrable (density z w) RiemannianVolume.volume :=
  (CompactBundleL2TensorPairing.integrable horth z.val w.val).const_mul _

@[implicit_reducible] def core : InnerProductSpace.Core ℝ (Raw (rank := rank) (E := E)) where
  inner := pairing
  conj_inner_symm z w := by
    simp only [pairing,conj_trivial,CompactBundleL2TensorPairing.pairing_symm z.val w.val]
  re_inner_nonneg z := mul_nonneg (by norm_num) (CompactBundleL2TensorPairing.pairing_self_nonneg z.val)
  add_left z w v := by
    change (1/2 : ℝ)*CompactBundleL2TensorPairing.pairing (z.val+w.val) v.val=_
    rw [CompactBundleL2TensorPairing.pairing_add_left horth]
    exact mul_add _ _ _
  smul_left z w a := by
    change (1/2 : ℝ)*CompactBundleL2TensorPairing.pairing (a • z.val) w.val=_
    rw [CompactBundleL2TensorPairing.pairing_smul_left]
    simp only [pairing,conj_trivial]
    ring
  definite z hz := by
    apply Subtype.ext
    apply CompactBundleL2TensorPairing.pairing_definite horth z.val
    have hz' : (1/2 : ℝ)*CompactBundleL2TensorPairing.pairing z.val z.val=0 := hz
    exact (mul_eq_zero.mp hz').resolve_left (by norm_num)

private def constants : {p : ℝ × ℝ // 0<p.1 ∧ 0<p.2 ∧
    ∀ z : CompactBundleL2TensorPairing.Space (rank := rank) (E := E),
      p.1*‖z‖^2 ≤ CompactBundleL2TensorPairing.pairing z z ∧
      CompactBundleL2TensorPairing.pairing z z ≤ p.2*‖z‖^2} :=
  Classical.choice (by
    obtain ⟨l,U,hl,hU,hb⟩ := CompactBundleL2TensorPairing.exists_uniform_bounds horth
    exact ⟨⟨(l,U),hl,hU,hb⟩⟩)

def data : CoerciveHilbertRenorming.Data (Raw (rank := rank) (E := E)) where
  core := core horth
  lower := (constants horth).val.1/2
  upper := (constants horth).val.2/2
  lower_pos := div_pos (constants horth).property.1 (by norm_num)
  upper_pos := div_pos (constants horth).property.2.1 (by norm_num)
  bounds z := by
    have hb := (constants horth).property.2.2 z.val
    change (constants horth).val.1/2*‖z.val‖^2 ≤ (1/2 : ℝ)*CompactBundleL2TensorPairing.pairing z.val z.val ∧
      (1/2 : ℝ)*CompactBundleL2TensorPairing.pairing z.val z.val ≤ (constants horth).val.2/2*‖z.val‖^2
    constructor
    · calc
        _ = (1/2 : ℝ)*((constants horth).val.1*‖z.val‖^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hb.1 (by norm_num)
    · calc
        _ ≤ (1/2 : ℝ)*((constants horth).val.2*‖z.val‖^2) :=
          mul_le_mul_of_nonneg_left hb.2 (by norm_num)
        _ = _ := by ring

abbrev Space : Type _ := CoerciveHilbertRenorming.Space (data horth)
instance completeSpace : CompleteSpace (Space horth) := by infer_instance

def equivalence : Raw (rank := rank) (E := E) ≃L[ℝ] Space horth :=
  CoerciveHilbertRenorming.equivalence (data horth)

def representative (z : Space horth) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] E x :=
  BundleAtlasL2TensorGluing.compactGlued ((equivalence horth).symm z).val x

theorem inner_eq_integral (z w : Space horth) :
    inner ℝ z w=∫ x, (1/2 : ℝ)*(∑ a : Fin 4, ∑ b : Fin 4,
      CompactReferenceMetric.form (rank := rank) x
        (representative horth z x (orthonormalFrame x a) (orthonormalFrame x b))
        (representative horth w x (orthonormalFrame x a) (orthonormalFrame x b)))
      ∂RiemannianVolume.volume :=
  pairing_eq_integral ((equivalence horth).symm z) ((equivalence horth).symm w)

theorem norm_sq_eq_integral (z : Space horth) :
    ‖z‖^2=∫ x, (1/2 : ℝ)*CompactReferenceMetric.tensorDensity (rank := rank)
      (representative horth z) x ∂RiemannianVolume.volume :=
  (real_inner_self_eq_norm_sq z).symm.trans (inner_eq_integral horth z z)

theorem integral_integrable (z w : Space horth) :
    Integrable (fun x => (1/2 : ℝ)*(∑ a : Fin 4, ∑ b : Fin 4,
      CompactReferenceMetric.form (rank := rank) x
        (representative horth z x (orthonormalFrame x a) (orthonormalFrame x b))
        (representative horth w x (orthonormalFrame x a) (orthonormalFrame x b)))) RiemannianVolume.volume :=
  integrable horth ((equivalence horth).symm z) ((equivalence horth).symm w)

theorem representative_skew (z : Space horth) :
    ∀ᵐ x ∂RiemannianVolume.volume, ∀ v w : TangentSpace I x,
      representative horth z x v w= -representative horth z x w v :=
  BundleAtlasL2TensorGluing.compact_skew ((equivalence horth).symm z)

theorem representative_alternating (z : Space horth) :
    ∀ᵐ x ∂RiemannianVolume.volume, ∀ v : TangentSpace I x,
      representative horth z x v v=0 :=
  BundleAtlasL2TensorGluing.compact_alternating ((equivalence horth).symm z)

theorem representative_ae_injective {z w : Space horth}
    (he : ∀ᵐ x ∂RiemannianVolume.volume, representative horth z x=representative horth w x) : z=w := by
  apply (equivalence horth).symm.injective
  apply Subtype.ext
  exact BundleAtlasL2TensorGluing.glued_ae_injective CompactBundleCover.centers
    CompactBundleCover.patches CompactBundleCover.frames CompactBundleCover.frame_domain
    CompactBundleCover.covers he

def localValue (i : Index (rank := rank) (E := E)) : Space horth →L[ℝ]
    Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U) :=
  (CompactBundleL2TensorPairing.localValue (rank := rank) (E := E) i).comp
    ((BundleAtlasL2TensorSpace.skew CompactBundleCover.centers CompactBundleCover.patches
      CompactBundleCover.frames).subtypeL.comp (equivalence horth).symm.toContinuousLinearMap)

theorem norm_localValue_le (i : Index (rank := rank) (E := E)) (z : Space horth) :
    ‖localValue horth i z‖ ≤ (Real.sqrt (data horth).lower)⁻¹*‖z‖ :=
  (BundleAtlasL2TensorSpace.norm_localValue_le CompactBundleCover.centers
    CompactBundleCover.patches CompactBundleCover.frames i ((equivalence horth).symm z).val).trans
      (CoerciveHilbertRenorming.norm_from_le (data horth) z)

theorem representative_coefficients (z : Space horth) (i : Index (rank := rank) (E := E)) :
    ∀ᵐ y ∂domainMeasure (CompactBundleCover.patches i).U, ∀ a b : Fin 4,
      BundleTwoTensorCoordinates.coefficients (CompactBundleCover.frames i) (CompactBundleCover.centers i)
        (representative horth z) y a b=localValue horth i z y a b :=
  BundleAtlasL2TensorGluing.compact_coefficients ((equivalence horth).symm z).val i

end
end YangMillsUniqueness.Geometry.CompactBundleTwoFormL2Space
