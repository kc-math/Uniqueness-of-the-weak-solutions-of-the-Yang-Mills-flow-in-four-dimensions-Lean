import YangMillsUniqueness.Geometry.GeometricSelectedGeneratorZero
import YangMillsUniqueness.Analysis.ConstructedCoulombPointwise
import YangMillsUniqueness.Analysis.IntegralGaugeRecovery

/-! SAME constructed temporal gauges coincide from vanishing selected
history. The common spatial full-measure set is obtained from genuine
joint generator representatives and the actual Bochner primitives. -/
namespace YangMillsUniqueness.Geometry.GeometricSelectedGaugeRecovery
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial Gauge Metric
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

private theorem right_integral_equation {R : Type*} [NormedRing R] [NormedSpace ℝ R]
    {f v s : ℝ→R} {τ : ℝ}
    (hp : ∀ t∈Icc 0 τ,f t-f 0=∫ u in 0..t,v u)
    (he : ∀ᵐ t∂volume.restrict (Icc 0 τ),v t=f t*s t) :
    ∀ t∈Icc 0 τ,f t=f 0+∫ u in Icc 0 t,f u*s u := by
  intro t ht
  calc
    _=f 0+∫ u in 0..t,v u := (eq_add_of_sub_eq (hp t ht)).trans (add_comm _ _)
    _=f 0+∫ u in Icc 0 t,v u := by
      rw [intervalIntegral.integral_of_le ht.1,integral_Icc_eq_integral_Ioc]
    _=_ := congrArg (fun q=>f 0+q) (integral_congr_ae
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) he))

section Temporal
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A B : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F Q : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W Z : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (U : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (V : ConstructedCoulombTemporal.Output G b r T ρ hT B Q S₀ Z)
local notation "μ" => domainMeasure (ball b r)
local instance : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

private theorem raw_generator_ae {τ : ℝ}
    (hs : ∀ᵐ t∂volume.restrict (Ioo 0 τ),U.generator t=V.generator t) :
    ∀ᵐ x∂μ,∀ᵐ t∂volume.restrict (Icc 0 τ),
      ConstructedCoulombPointwise.generator U t x=ConstructedCoulombPointwise.generator V t x := by
  have he : ∀ᵐ t∂volume.restrict (Ioo 0 τ),∀ᵐ x∂μ,
      ConstructedCoulombPointwise.generator U t x=ConstructedCoulombPointwise.generator V t x := by
    filter_upwards [hs] with t ht
    filter_upwards [ConstructedCoulombPointwise.generator_ae U t,
      ConstructedCoulombPointwise.generator_ae V t] with x hu hv
    exact hu.trans ((congrArg (fun q : Lp (MatrixFiber rank) 2 μ=>q x) ht).trans hv.symm)
  rw [restrict_Ioo_eq_restrict_Icc] at he
  apply (Measure.ae_ae_comm _).mp he
  exact measurableSet_eq_fun (ConstructedCoulombPointwise.generator_joint U).measurable
    (ConstructedCoulombPointwise.generator_joint V).measurable

private theorem raw_gauge_ae {τ : ℝ} (hτ : τ∈Icc 0 T)
    (hs : ∀ᵐ t∂volume.restrict (Ioo 0 τ),U.generator t=V.generator t) :
    ∀ᵐ x∂μ,∀ t∈Icc 0 τ,
      ConstructedCoulombPointwise.gauge U t x=ConstructedCoulombPointwise.gauge V t x := by
  have hsub : Icc (0 : ℝ) τ⊆Icc 0 T := Icc_subset_Icc_right hτ.2
  filter_upwards [ConstructedCoulombPointwise.ae_time_regular U,
    ConstructedCoulombPointwise.ae_time_regular V,
    ConstructedCoulombPointwise.ae_generator_time_memLp U,
    ConstructedCoulombPointwise.ae_generator_equation U,
    ConstructedCoulombPointwise.ae_generator_equation V,raw_generator_ae U V hs] with x hu hv hsm heu hev hsame
  have heu' := ae_restrict_of_ae_restrict_of_subset hsub heu
  have hev' := ae_restrict_of_ae_restrict_of_subset hsub hev
  have hevSame : ∀ᵐ t∂volume.restrict (Icc 0 τ),
      ConstructedCoulombPointwise.velocity V t x=
        ConstructedCoulombPointwise.gauge V t x*ConstructedCoulombPointwise.generator U t x := by
    filter_upwards [hev',hsame] with t hv hs
    exact hv.trans (congrArg (fun q=>ConstructedCoulombPointwise.gauge V t x*q) hs.symm)
  apply eq_of_integrated_right_multiplication (hu.2.1.mono hsub) (hv.2.1.mono hsub)
    ((hsm.mono_measure (Measure.restrict_mono_set volume hsub)).integrable (by norm_num))
    (right_integral_equation (fun t ht=>hu.2.2 t (hsub ht)) heu')
    (right_integral_equation (fun t ht=>hv.2.2 t (hsub ht)) hevSame)
  rw [ConstructedCoulombPointwise.gauge_initial U,ConstructedCoulombPointwise.gauge_initial V]

end Temporal

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (cap : Index G c→ℝ) (hcap : ∀ i,0<cap i)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
local notation "selected" => GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV
local notation "H" => GeometricSelectedDerivativeEndpointCausal.history G c u v hT cap hcap orbitU orbitV
variable (a : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)
/-- A SINGLE spatial full-measure set carries equality at EVERY prefix
time for the actual retained raw temporal gauge representatives. -/
theorem raw_gauge_eq_of_history_zero {τ : ℝ} (hτ : τ∈Icc 0 T) (hH : H τ=0) :
    ∀ᵐ x∂domainMeasure (ball
      (chartAt Domain (CompactBundleCover.centers (selected a).ball.index) a.val) (selected a).ball.radius),
      ∀ t∈Icc 0 τ,
      ConstructedCoulombPointwise.gauge (selected a).pair.left t x=
        ConstructedCoulombPointwise.gauge (selected a).pair.right t x := by
  apply raw_gauge_ae (selected a).pair.left (selected a).pair.right hτ
  filter_upwards [GeometricSelectedGeneratorZero.sigma_eq_zero_of_history_zero G c u v hT cap hcap orbitU orbitV
    a hτ.2 hH] with t ht
  exact sub_eq_zero.mp ht

/-- The literal selected node gauge L2 classes agree, including both
prefix endpoints, with the SAME prescribed initial gauge. -/
theorem node_gauge_eq_of_history_zero {τ : ℝ} (hτ : τ∈Icc 0 T) (hH : H τ=0)
    (t : Icc (0 : ℝ) T) (ht : (t : ℝ)≤τ) :
    ((selected a).pair.left.node t).gauge.val=((selected a).pair.right.node t).gauge.val := by
  apply Lp.ext
  filter_upwards [raw_gauge_eq_of_history_zero G c u v hT cap hcap orbitU orbitV a hτ hH,
    ConstructedCoulombPointwise.gauge_ae (selected a).pair.left t,
    ConstructedCoulombPointwise.gauge_ae (selected a).pair.right t] with x he hu hv
  exact hu.symm.trans ((he t ⟨t.property.1,ht⟩).trans hv)

end
end YangMillsUniqueness.Geometry.GeometricSelectedGaugeRecovery
