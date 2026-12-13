import YangMillsUniqueness.Analysis.PointwiseBochnerPrimitive

/-!
# Restriction of the literal weak derivative to an initial subinterval

The actual Bochner primitive proves the restricted weak derivative,
including zero-length prefixes, without a time-test extension contract.
-/

namespace YangMillsUniqueness.WeakTimeDerivativeRestriction
noncomputable section
open MeasureTheory Set
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem restrict {T τ : ℝ} (hT : 0<T) (hτ : τ∈Icc 0 T) {A v : ℝ → H}
    (hA : ContinuousOn A (Icc 0 T)) (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hweak : Model.HasWeakTimeDerivative A v T) :
    Model.HasWeakTimeDerivative A v τ := by
  have hsub : Icc (0 : ℝ) τ⊆Icc 0 T := Icc_subset_Icc_right hτ.2
  have hvτ := hv.mono_measure (Measure.restrict_mono_set volume hsub)
  have hp := RestrictedWeakTimePrimitive.primitive hT hA hv hweak
  exact PointwiseBochnerPrimitive.weak_derivative_of_primitive hτ.1 hvτ
    (fun t ht => hp t (hsub ht))

end
end YangMillsUniqueness.WeakTimeDerivativeRestriction
