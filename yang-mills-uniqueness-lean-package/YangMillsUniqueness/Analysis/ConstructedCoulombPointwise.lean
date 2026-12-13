import YangMillsUniqueness.Analysis.PointwiseBochnerPrimitive
import YangMillsUniqueness.Analysis.PointwiseClosedConstraint
import YangMillsUniqueness.Analysis.ConstructedCoulombTemporal

/-!
# Actual pointwise temporal representatives of the constructed Coulomb gauge

The raw gauge and velocity are obtained from the same constructed Bochner
primitive.  Their continuity, weak time derivative, group constraints and
the generator equation are proved on common spatial full-measure sets.
No raw gauge, classical pointwise ODE or joint representative is an input.
-/

namespace YangMillsUniqueness.ConstructedCoulombPointwise
noncomputable section
open MeasureTheory Geometry Spatial Set Filter Metric
open WeakCoulombAlignment CoulombBallSobolev HilbertCurvature
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

variable {rank : ℕ} {c : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank}
  {hT : 0 < T}
  {A : C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))}
  {F : C(Icc (0 : ℝ) T, Lp (TensorFiber rank) 2 (domainMeasure (ball c r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G c r T ρ hT A F S₀ W)

/-- The raw gauge is the pointwise integral of the actual constructed velocity. -/
def gauge (t : ℝ) (x : Domain) : MatrixFiber rank :=
  PointwiseBochnerPrimitive.path S₀ O.velocity t x

/-- A jointly measurable representative of the same physical gauge velocity. -/
def velocity (t : ℝ) (x : Domain) : MatrixFiber rank :=
  PointwiseBochnerPrimitive.velocity O.velocity t x

/-- A jointly measurable representative of the same normalized generator. -/
def generator (t : ℝ) (x : Domain) : MatrixFiber rank :=
  PointwiseBochnerPrimitive.velocity O.generator t x

theorem gauge_joint : StronglyMeasurable (Function.uncurry (gauge O)) :=
  PointwiseBochnerPrimitive.path_joint S₀ O.velocity

theorem velocity_joint : StronglyMeasurable (Function.uncurry (velocity O)) :=
  PointwiseBochnerPrimitive.velocity_joint O.velocity

theorem generator_joint : StronglyMeasurable (Function.uncurry (generator O)) :=
  PointwiseBochnerPrimitive.velocity_joint O.generator

theorem velocity_ae (t : ℝ) : velocity O t =ᵐ[domainMeasure (ball c r)] O.velocity t :=
  PointwiseBochnerPrimitive.velocity_ae O.velocity t

theorem generator_ae (t : ℝ) : generator O t =ᵐ[domainMeasure (ball c r)] O.generator t :=
  PointwiseBochnerPrimitive.velocity_ae O.generator t

/-- At each time, the raw gauge is a representative of the actual
constructed gauge node, including the two endpoints. -/
theorem gauge_ae (t : Icc (0 : ℝ) T) :
    gauge O t =ᵐ[domainMeasure (ball c r)] (O.node t).gauge.val := by
  have hp : ∀ u ∈ Icc (0 : ℝ) T,
      (O.node (projIcc 0 T hT.le u)).gauge.val - S₀ = ∫ s in 0..u, O.velocity s := by
    intro u hu
    rw [projIcc_of_mem hT.le hu]
    exact O.gauge_primitive ⟨u, hu⟩
  have he := PointwiseBochnerPrimitive.path_ae S₀ O.velocity hp t.property
  rw [projIcc_of_mem hT.le t.property] at he
  exact he

/-- The prescribed initial gauge is retained pointwise for these raw representatives. -/
theorem gauge_initial (x : Domain) : gauge O 0 x = S₀ x :=
  PointwiseBochnerPrimitive.path_initial S₀ O.velocity x

/-- A single spatial full-measure set carries time-L2 velocity,
continuous gauge paths, and their primitive identity at every time. -/
theorem ae_time_regular : ∀ᵐ x ∂domainMeasure (ball c r),
    MemLp (fun t => velocity O t x) 2 (volume.restrict (Icc 0 T)) ∧
    ContinuousOn (fun t => gauge O t x) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, gauge O t x - gauge O 0 x = ∫ u in 0..t, velocity O u x :=
  PointwiseBochnerPrimitive.ae_time_regular hT.le S₀ O.velocity

theorem ae_generator_time_memLp : ∀ᵐ x ∂domainMeasure (ball c r),
    MemLp (fun t => generator O t x) 2 (volume.restrict (Icc 0 T)) := by
  filter_upwards [PointwiseBochnerPrimitive.ae_time_regular hT.le
    (0 : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) O.generator] with x hx
  exact hx.1

theorem ae_weak_time_derivative : ∀ᵐ x ∂domainMeasure (ball c r),
    Model.HasWeakTimeDerivative (fun t => gauge O t x) (fun t => velocity O t x) T :=
  PointwiseBochnerPrimitive.ae_time_weak_derivative hT.le S₀ O.velocity

/-- Proper-group membership and both orthogonality identities hold for
every time outside one spatial null set. -/
theorem ae_all_group_constraints : ∀ᵐ x ∂domainMeasure (ball c r),
    ∀ t : Icc (0 : ℝ) T, gauge O t x ∈ G.carrier ∧
      gauge O t x * MatrixFiber.transpose (gauge O t x) = 1 ∧
      MatrixFiber.transpose (gauge O t x) * gauge O t x = 1 := by
  have hm (t : Icc (0 : ℝ) T) :
      ∀ᵐ x ∂domainMeasure (ball c r), gauge O t x ∈ G.carrier := by
    filter_upwards [gauge_ae O t, (O.node t).gauge.property] with x hx hg
    rwa [hx]
  have hc : ∀ᵐ x ∂domainMeasure (ball c r),
      Continuous (fun t : Icc (0 : ℝ) T => gauge O t x) := by
    filter_upwards [ae_time_regular O] with x hx
    exact continuousOn_iff_continuous_domRestrict.mp hx.2.1
  exact PointwiseClosedConstraint.interval_ae_all_group_constraints hT.le G hm hc

/-- The normalized generator is in the proper Lie algebra for almost
every time on a common spatial full-measure set. -/
theorem ae_generator_lie : ∀ᵐ x ∂domainMeasure (ball c r),
    ∀ᵐ t ∂volume.restrict (Icc 0 T), generator O t x ∈ G.lie := by
  have hset : MeasurableSet {p : ℝ × Domain | generator O p.1 p.2 ∈ G.lie} :=
    G.closed_lie.measurableSet.preimage (generator_joint O).measurable
  have ht : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂domainMeasure (ball c r), generator O t x ∈ G.lie := by
    filter_upwards [O.generator_mem_lie] with t ht
    filter_upwards [generator_ae O t, ht] with x hx hg
    rwa [hx]
  rw [restrict_Ioo_eq_restrict_Icc] at ht
  exact (Measure.ae_ae_comm hset).mp ht

theorem ae_generator_skew : ∀ᵐ x ∂domainMeasure (ball c r),
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      MatrixFiber.transpose (generator O t x) = -generator O t x := by
  filter_upwards [ae_generator_lie O] with x hx
  exact hx.mono fun _ ht => G.lie_skew ht

/-- The actual generator reconstruction is a weak pointwise temporal
ODE, with AE time inside one spatial full-measure set. -/
theorem ae_generator_equation : ∀ᵐ x ∂domainMeasure (ball c r),
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      velocity O t x = gauge O t x * generator O t x := by
  have hset : MeasurableSet {p : ℝ × Domain |
      velocity O p.1 p.2 = gauge O p.1 p.2 * generator O p.1 p.2} :=
    measurableSet_eq_fun (velocity_joint O).measurable
      ((gauge_joint O).measurable.mul (generator_joint O).measurable)
  have ht : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂domainMeasure (ball c r),
        velocity O t x = gauge O t x * generator O t x := by
    filter_upwards [O.generator_reconstruct, ae_restrict_mem measurableSet_Ioo] with t ht hI
    have hproj := projIcc_of_mem hT.le (show t ∈ Icc (0 : ℝ) T from ⟨hI.1.le, hI.2.le⟩)
    have hg := gauge_ae O (projIcc 0 T hT.le t)
    rw [hproj] at hg
    filter_upwards [velocity_ae O t, generator_ae O t, hg, ht] with x hv hs hq he
    rw [hv, hs, hq]
    rw [hproj] at he
    exact he
  rw [restrict_Ioo_eq_restrict_Icc] at ht
  exact (Measure.ae_ae_comm hset).mp ht

end
end YangMillsUniqueness.ConstructedCoulombPointwise
