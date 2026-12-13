import YangMillsUniqueness.Geometry.CompactBundleL2Pairing
import YangMillsUniqueness.Analysis.CoerciveHilbertRenorming

/-!
# A complete intrinsic L2 Hilbert space of actual bundle one-forms

The Hilbert inner product is the single geometric integral, rather than
the overlapping finite-atlas sum. Positive comparison constants and
completeness are constructed. Actual chart restrictions and the H1
inclusion are bounded maps, and weak time derivatives localize through
their genuine Hilbert adjoints.
-/

namespace YangMillsUniqueness.Geometry.CompactBundleIntrinsicL2Space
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
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (horth : CompactReferenceMetric.OrthogonalChanges (rank := rank) (E := E))

omit [T2Space M] [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]

abbrev Raw : Type _ := CompactBundleL2Space.Space (rank := rank) (E := E)

private def constants : {p : ℝ × ℝ // 0<p.1 ∧ 0<p.2 ∧ ∀ z : Raw (rank := rank) (E := E),
    p.1*‖z‖^2≤CompactBundleL2Pairing.pairing z z ∧
      CompactBundleL2Pairing.pairing z z≤p.2*‖z‖^2} :=
  Classical.choice (by
    obtain ⟨l,U,hl,hU,hb⟩ := CompactBundleL2Pairing.exists_uniform_bounds horth
    exact ⟨⟨(l,U),hl,hU,hb⟩⟩)

def data : CoerciveHilbertRenorming.Data (Raw (rank := rank) (E := E)) where
  core := CompactBundleL2Pairing.core horth
  lower := (constants horth).val.1
  upper := (constants horth).val.2
  lower_pos := (constants horth).property.1
  upper_pos := (constants horth).property.2.1
  bounds := (constants horth).property.2.2

abbrev Space : Type _ := CoerciveHilbertRenorming.Space (data horth)

instance completeSpace : CompleteSpace (Space horth) := by infer_instance

def equivalence : Raw (rank := rank) (E := E) ≃L[ℝ] Space horth :=
  CoerciveHilbertRenorming.equivalence (data horth)

def representative (z : Space horth) (x : M) : TangentSpace I x →L[ℝ] E x :=
  CompactBundleL2Space.representative (rank := rank) (E := E) ((equivalence horth).symm z) x

theorem inner_eq_integral (z w : Space horth) :
    inner ℝ z w = ∫ x, (∑ a : Fin 4, CompactReferenceMetric.form (rank := rank) x
      (representative horth z x (orthonormalFrame x a))
      (representative horth w x (orthonormalFrame x a))) ∂RiemannianVolume.volume := rfl

theorem norm_sq_eq_integral (z : Space horth) :
    ‖z‖^2 = ∫ x, CompactReferenceMetric.oneDensity (rank := rank) (representative horth z) x
      ∂RiemannianVolume.volume :=
  (real_inner_self_eq_norm_sq z).symm.trans (inner_eq_integral horth z z)

theorem integral_integrable (z w : Space horth) :
    Integrable (fun x => ∑ a : Fin 4, CompactReferenceMetric.form (rank := rank) x
      (representative horth z x (orthonormalFrame x a))
      (representative horth w x (orthonormalFrame x a))) RiemannianVolume.volume :=
  CompactBundleL2Pairing.integrable horth ((equivalence horth).symm z) ((equivalence horth).symm w)

theorem representative_ae_injective {z w : Space horth}
    (he : ∀ᵐ x ∂RiemannianVolume.volume, representative horth z x=representative horth w x) : z=w :=
  (equivalence horth).symm.injective (CompactBundleL2Space.representative_ae_injective he)

def localValue (i : CompactBundleL2Space.Index (rank := rank) (E := E)) : Space horth →L[ℝ]
    Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U) :=
  (CompactBundleL2Space.localValue (rank := rank) (E := E) i).comp (equivalence horth).symm.toContinuousLinearMap

theorem localValue_eq (i : CompactBundleL2Space.Index (rank := rank) (E := E)) (z : Space horth) :
    localValue horth i z=CompactBundleL2Space.localValue (rank := rank) (E := E) i ((equivalence horth).symm z) := rfl

theorem norm_localValue_le (i : CompactBundleL2Space.Index (rank := rank) (E := E)) (z : Space horth) :
    ‖localValue horth i z‖≤(Real.sqrt (data horth).lower)⁻¹*‖z‖ :=
  (CompactBundleL2Space.norm_localValue_le (rank := rank) (E := E) i ((equivalence horth).symm z)).trans
    (CoerciveHilbertRenorming.norm_from_le (data horth) z)

theorem representative_coefficients (z : Space horth)
    (i : CompactBundleL2Space.Index (rank := rank) (E := E)) :
    ∀ᵐ y ∂domainMeasure (CompactBundleCover.patches i).U, ∀ j : Fin 4,
      BundleOneFormCoordinates.coefficients (CompactBundleCover.frames i) (CompactBundleCover.centers i)
        (representative horth z) y j=localValue horth i z y j :=
  CompactBundleL2Space.representative_coefficients (rank := rank) (E := E) ((equivalence horth).symm z) i

def h1Coefficient : CompactBundleH1Space.Atlas (rank := rank) (E := E) →L[ℝ] Space horth :=
  (equivalence horth).toContinuousLinearMap.comp (CompactBundleL2Space.coefficient (rank := rank) (E := E))

theorem h1Coefficient_injective : Function.Injective (h1Coefficient horth) :=
  (equivalence horth).injective.comp (CompactBundleL2Space.coefficient_injective (rank := rank) (E := E))

theorem norm_h1Coefficient_le (z : CompactBundleH1Space.Atlas (rank := rank) (E := E)) :
    ‖h1Coefficient horth z‖≤Real.sqrt (data horth).upper*‖z‖ := by
  exact (CoerciveHilbertRenorming.norm_to_le (data horth)
    (CompactBundleL2Space.coefficient (rank := rank) (E := E) z)).trans
      (mul_le_mul_of_nonneg_left (CompactBundleL2Space.norm_coefficient_le (rank := rank) (E := E) z)
        (Real.sqrt_nonneg _))

def initialCoefficient (z : CompactBundleH1Space.Space (rank := rank) (E := E)) : Space horth :=
  equivalence horth (CompactBundleL2Space.initialCoefficient (rank := rank) (E := E) z)

theorem initialCoefficient_injective : Function.Injective (initialCoefficient horth) :=
  (equivalence horth).injective.comp (CompactBundleL2Space.initialCoefficient_injective (rank := rank) (E := E))

theorem initial_representative (z : CompactBundleH1Space.Space (rank := rank) (E := E)) :
    ∀ᵐ x ∂RiemannianVolume.volume,
      representative horth (initialCoefficient horth z) x=CompactBundleH1Space.representative z x := by
  change ∀ᵐ x ∂RiemannianVolume.volume,
    CompactBundleL2Space.representative (rank := rank) (E := E)
      ((equivalence horth).symm (equivalence horth
        (CompactBundleL2Space.initialCoefficient (rank := rank) (E := E) z))) x=_
  rw [(equivalence horth).symm_apply_apply]
  exact CompactBundleL2Space.initial_representative (rank := rank) (E := E) z

theorem weak_time_local (i : CompactBundleL2Space.Index (rank := rank) (E := E))
    {A v : ℝ → Space horth} {T : ℝ} (h : Model.HasWeakTimeDerivative A v T) :
    Model.HasWeakTimeDerivative (fun t => localValue horth i (A t)) (fun t => localValue horth i (v t)) T :=
  WeakTimeDerivativeMap.map (localValue horth i) h

theorem weak_time_to {A v : ℝ → Raw (rank := rank) (E := E)} {T : ℝ}
    (h : Model.HasWeakTimeDerivative A v T) :
    Model.HasWeakTimeDerivative (fun t => equivalence horth (A t)) (fun t => equivalence horth (v t)) T :=
  CoerciveHilbertRenorming.weak_time_to (data horth) h

theorem weak_time_from {A v : ℝ → Space horth} {T : ℝ}
    (h : Model.HasWeakTimeDerivative A v T) :
    Model.HasWeakTimeDerivative (fun t => (equivalence horth).symm (A t))
      (fun t => (equivalence horth).symm (v t)) T :=
  CoerciveHilbertRenorming.weak_time_from (data horth) h

end
end YangMillsUniqueness.Geometry.CompactBundleIntrinsicL2Space
