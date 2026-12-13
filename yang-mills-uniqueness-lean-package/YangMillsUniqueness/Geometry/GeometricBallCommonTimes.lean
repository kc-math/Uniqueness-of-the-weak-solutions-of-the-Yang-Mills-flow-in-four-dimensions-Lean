import YangMillsUniqueness.Geometry.GeometricBallVelocityEquation
import YangMillsUniqueness.Geometry.MetricBoundedTestParameterContinuity
import YangMillsUniqueness.Analysis.PointwiseClosedConstraint

/-! One exceptional time set for every compact bounded weak Lie test
with a fixed compact support on an actual physical ball. Fixed natural value bounds define separable
L2 value/derivative strata. Continuity on each stratum and a countable
intersection over those bounds prove the universal quantifier. -/

namespace YangMillsUniqueness.Geometry.GeometricBallCommonTimes
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting GeometricFlowEquation
open GeometricBallVelocityEquation
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 150000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ}
  (hBU : Metric.ball b r⊆(CompactBundleCover.patches i).U) {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  (hT0 : 0≤T)
  {K : Set Domain} (hK : IsCompact K) (hKU : K⊆(Metric.ball b r))

include hT0 hK hKU

theorem ae_stratum (n : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    ∀ P : BoundedWeakLieTestStratum.Test G (Metric.ball b r) K n,
      expression G c i hBU u P.two P.tensor P.bounded t=0 := by
  classical
  by_cases hne : Nonempty (BoundedWeakLieTestStratum.Test G (Metric.ball b r) K n)
  · letI := hne
    have hp (P : BoundedWeakLieTestStratum.Test G (Metric.ball b r) K n) :
        ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), expression G c i hBU u P.two P.tensor P.bounded t=0 := by
      have h := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
        (GeometricBallVelocityEquation.ae_velocity_equation G c i hBU u hT0 P.values P.gradients
          P.weak_gradient (Nat.cast_nonneg n) P.component_bound P.mem_lie hK hKU P.support P.bounded P.bounded_ae)
      filter_upwards [h,ae_restrict_mem measurableSet_Ioo] with t ht hI
      exact ht hI
    have hh := PointwiseClosedConstraint.ae_all_mem_of_continuous (K := {(0 : ℝ)}) isClosed_singleton
      (f := fun (P : BoundedWeakLieTestStratum.Test G (Metric.ball b r) K n) t =>
        expression G c i hBU u P.two P.tensor P.bounded t)
      (fun P => by simpa only [mem_singleton_iff] using hp P)
      (Eventually.of_forall (fun t => MetricBoundedTestParameterContinuity.continuous_expression
        (GeometricBallSmoothEquation.patch G c i hBU) G K n (GeometricPhysicalBallPath.velocity G c i hBU u t)
        (GeometricPhysicalBallData.connection G c i hBU ((setting G c).coefficient (u.connection t)))
        (GeometricPhysicalBallData.curvature G c i hBU ((setting G c).curvature (u.connection t)))))
    simpa only [mem_singleton_iff] using hh
  · exact Eventually.of_forall (fun _ P => False.elim (hne ⟨P⟩))

theorem ae_all_bounded_tests : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    ∀ (q : Fin 4 → Lp (MatrixFiber rank) 2 (domainMeasure (Metric.ball b r)))
      (D : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (Metric.ball b r))),
    (∀ j, WeakGradient (Metric.ball b r) (q j) (D j)) →
    ∀ (C : ℝ), 0≤C →
    (∀ j, ∀ᵐ x ∂domainMeasure (Metric.ball b r), ‖q j x‖≤C) →
    (∀ j, ∀ᵐ x ∂domainMeasure (Metric.ball b r), q j x∈G.lie) →
    (∀ j, ∀ᵐ x ∂domainMeasure (Metric.ball b r), x∉K → q j x=0) →
    ∀ (χ : Lp (CoefficientFiber rank) ∞ (domainMeasure (Metric.ball b r))),
    χ =ᵐ[domainMeasure (Metric.ball b r)]
      HilbertArrayLp.assemble (domainMeasure (Metric.ball b r)) 2 q →
    expression G c i hBU u (HilbertArrayLp.assemble (domainMeasure (Metric.ball b r)) 2 q)
      (HilbertArrayLp.assemble (domainMeasure (Metric.ball b r)) 2 D) χ t=0 := by
  have hall : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), ∀ n : ℕ,
      ∀ P : BoundedWeakLieTestStratum.Test G (Metric.ball b r) K n,
        expression G c i hBU u P.two P.tensor P.bounded t=0 :=
    ae_all_iff.mpr (fun n => ae_stratum G c i hBU u hT0 hK hKU n)
  filter_upwards [hall] with t ht
  intro q D hw C _hC hb hl hs χ hχ
  obtain ⟨n,hn⟩ := exists_nat_gt C
  let P : BoundedWeakLieTestStratum.Test G (Metric.ball b r) K n :=
    ⟨⟨q,D⟩,hw,fun j => (hb j).mono (fun _ hx => hx.trans hn.le),hl,hs⟩
  have he : P.bounded=χ := Lp.ext (P.bounded_ae.trans hχ.symm)
  have hE := ht n P
  change expression G c i hBU u (HilbertArrayLp.assemble (domainMeasure (Metric.ball b r)) 2 q)
    (HilbertArrayLp.assemble (domainMeasure (Metric.ball b r)) 2 D) P.bounded t=0 at hE
  rwa [he] at hE

end
end YangMillsUniqueness.Geometry.GeometricBallCommonTimes
