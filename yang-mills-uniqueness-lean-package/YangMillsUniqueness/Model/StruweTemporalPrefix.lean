import YangMillsUniqueness.Analysis.WeakTimeDerivativeRestriction

/-! Restrict the actual temporal weak solution, keeping its literal
connection and velocity functions. This permits working below the open
upper endpoint of a Struwe smooth source, without a terminal smoothness
assumption or any new PDE contract. -/
namespace YangMillsUniqueness.Model.StruweTemporalSolution
noncomputable section
open MeasureTheory Set
open scoped Topology ContDiff
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {Conn H F Test H1 : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {S : WeakFlowSetting Conn H F Test H1} {A0 : H1} {T τ : ℝ}

theorem time_test_prefix (hτ : τ≤T) {η : ℝ → ℝ} (hη : IsTimeTest τ η) :
    IsTimeTest T η :=
  ⟨hη.1,hη.2.1,hη.2.2.trans (fun _ ht => ⟨ht.1,ht.2.trans_le hτ⟩)⟩

theorem time_test_integral_prefix (hτ : τ≤T) {η : ℝ → ℝ} (hη : IsTimeTest τ η)
    (f : ℝ → ℝ) : (∫ t in Icc 0 T,f t*η t)=(∫ t in Icc 0 τ,f t*η t) := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc (Icc_subset_Icc_right hτ)
  intro t ht
  have hnt : t∉tsupport η := fun hm =>
    ht.2 ⟨(hη.2.2 hm).1.le,(hη.2.2 hm).2.le⟩
  rw [image_eq_zero_of_notMem_tsupport hnt,mul_zero]

/-- A genuine prefix solution on the SAME connection and velocity.
Every weak derivative and variational identity is inherited by proof,
including a zero-length prefix. -/
def restrictTime (u : StruweTemporalSolution S A0 T) (hT : 0<T) (hτ : τ∈Icc 0 T) :
    StruweTemporalSolution S A0 τ where
  connection := u.connection
  velocity := u.velocity
  connection_continuous := u.connection_continuous.mono (Icc_subset_Icc_right hτ.2)
  velocity_square_integrable := u.velocity_square_integrable.mono_measure
    (Measure.restrict_mono_set volume (Icc_subset_Icc_right hτ.2))
  weak_time_derivative := WeakTimeDerivativeRestriction.restrict hT hτ
    u.connection_continuous u.velocity_square_integrable u.weak_time_derivative
  initial_value := u.initial_value
  curvature_continuous := u.curvature_continuous.mono (Icc_subset_Icc_right hτ.2)
  variational_integrable := fun ψ => (u.variational_integrable ψ).mono_set (Icc_subset_Icc_right hτ.2)
  variational_identity := by
    intro ψ η hη
    rw [←time_test_integral_prefix hτ.2 hη]
    exact u.variational_identity ψ η (time_test_prefix hτ.2 hη)

theorem restrictTime_connection (u : StruweTemporalSolution S A0 T) (hT : 0<T) (hτ : τ∈Icc 0 T) :
    (u.restrictTime hT hτ).connection=u.connection := rfl

theorem restrictTime_velocity (u : StruweTemporalSolution S A0 T) (hT : 0<T) (hτ : τ∈Icc 0 T) :
    (u.restrictTime hT hτ).velocity=u.velocity := rfl

end
end YangMillsUniqueness.Model.StruweTemporalSolution
