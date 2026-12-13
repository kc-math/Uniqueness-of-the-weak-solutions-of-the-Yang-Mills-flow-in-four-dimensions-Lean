import YangMillsUniqueness.Analysis.ConstructedCoulombTemporal
import YangMillsUniqueness.Analysis.RestrictedWeakTimePrimitive
import YangMillsUniqueness.Spatial.WeakCurvatureTestPolynomial

/-! Fixed compact spatial tests of the actual curvature have a genuine
time primitive, derived from the same constructed connection velocity.
The tested bracket is a bounded bilinear form on spatial L2. No weak
time derivative or spatial derivative of curvature is assumed. This is
a distributional curvature identity, not a curvature energy chain rule. -/

namespace YangMillsUniqueness.ConstructedCurvatureTestTimePrimitive
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment HilbertCurvature
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
local notation "μ" => domainMeasure (ball b r)

def connection (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  (O.node (projIcc 0 T hT.le t)).connection.two

def curvature (t : ℝ) : Lp (TensorFiber rank) 2 μ :=
  (O.node (projIcc 0 T hT.le t)).connection.curvature

theorem continuous_connection : Continuous (connection O) :=
  RelativeGaugePath.two_continuous O.intervalPath

theorem velocity_integrable : IntegrableOn O.temporal.velocity (Icc (0 : ℝ) T) :=
  integrableOn_Lp_of_measure_ne_top _ (by norm_num) measure_Icc_lt_top.ne

theorem connection_primitive {t : ℝ} (ht : t∈Icc 0 T) :
    connection O t-connection O 0=∫ τ in 0..t,O.temporal.velocity τ := by
  change (O.node (projIcc 0 T hT.le t)).connection.two-
    (O.node (projIcc 0 T hT.le 0)).connection.two=_
  rw [projIcc_of_mem hT.le ht,projIcc_of_mem hT.le (show (0 : ℝ)∈Icc 0 T from ⟨le_rfl,hT.le⟩)]
  exact O.connection_primitive ⟨t,ht⟩

variable (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (i j : Fin 4)

def tested (t : ℝ) : MatrixFiber rank :=
  CurvatureScalarTestForms.curvatureTest b r φ hφ.continuous i j (curvature O t)

def rate (t : ℝ) : MatrixFiber rank :=
  BilinearPolynomialPrimitive.rate (WeakCurvatureTestPolynomial.linear b r φ hφ i j)
    (CurvatureScalarTestForms.quadratic b r φ hφ.continuous i j) (connection O) O.temporal.velocity t

theorem rate_integrable : IntegrableOn (rate O φ hφ i j) (Icc (0 : ℝ) T) :=
  BilinearPolynomialPrimitive.rate_integrable _ _ (continuous_connection O).continuousOn (velocity_integrable O)

theorem rate_memLp : MemLp (rate O φ hφ i j) 2 (volume.restrict (Icc (0 : ℝ) T)) :=
  BilinearPolynomialPrimitive.rate_memLp _ _ (continuous_connection O).continuousOn
    ((Lp.memLp O.temporal.velocity).mono_measure Measure.restrict_le_self)

def rateVelocity : Lp (MatrixFiber rank) 2 (volume : Measure ℝ) :=
  RestrictedWeakTimePrimitive.velocity (rate_memLp O φ hφ i j)

theorem rateVelocity_ae : rateVelocity O φ hφ i j =ᵐ[volume.restrict (Icc (0 : ℝ) T)] rate O φ hφ i j :=
  RestrictedWeakTimePrimitive.velocity_ae _

theorem rate_apply (t : ℝ) : rate O φ hφ i j t=
    ((∫ x,testDerivative φ x j • O.temporal.velocity t x i ∂μ)-
      (∫ x,testDerivative φ x i • O.temporal.velocity t x j ∂μ))+
    ((∫ x,φ x • ⁅O.temporal.velocity t x i,connection O t x j⁆ ∂μ)+
      (∫ x,φ x • ⁅connection O t x i,O.temporal.velocity t x j⁆ ∂μ)) := by
  rw [rate,BilinearPolynomialPrimitive.rate,WeakCurvatureTestPolynomial.linear_apply,
    CurvatureScalarTestForms.quadratic_apply,CurvatureScalarTestForms.quadratic_apply]

include hφ in
theorem rate_spatial_integrable (t : ℝ) :
    Integrable (fun x => testDerivative φ x j • O.temporal.velocity t x i) μ ∧
    Integrable (fun x => testDerivative φ x i • O.temporal.velocity t x j) μ ∧
    Integrable (fun x => φ x • ⁅O.temporal.velocity t x i,connection O t x j⁆) μ ∧
    Integrable (fun x => φ x • ⁅connection O t x i,O.temporal.velocity t x j⁆) μ :=
  ⟨CurvatureScalarTestForms.oneTest_integrable b r _ (WeakCurvatureTestPolynomial.derivative_continuous φ hφ j) i _,
    CurvatureScalarTestForms.oneTest_integrable b r _ (WeakCurvatureTestPolynomial.derivative_continuous φ hφ i) j _,
    CurvatureScalarTestForms.quadratic_integrable b r φ hφ.continuous i j _ _,
    CurvatureScalarTestForms.quadratic_integrable b r φ hφ.continuous i j _ _⟩

theorem tested_polynomial (hr : 0<r) (hc : HasCompactSupport φ) (hs : tsupport φ⊆ball b r) (t : ℝ) :
    tested O φ hφ i j t=WeakCurvatureTestPolynomial.polynomial b r φ hφ i j (connection O t) :=
  WeakCurvatureTestPolynomial.tested_eq b r φ hφ i j _ _
    ((O.node (projIcc 0 T hT.le t)).connection.weak_curvature hr) hc hs

theorem continuous_tested (hr : 0<r) (hc : HasCompactSupport φ) (hs : tsupport φ⊆ball b r) :
    Continuous (tested O φ hφ i j) :=
  ((WeakCurvatureTestPolynomial.continuous_polynomial b r φ hφ i j).comp
    (continuous_connection O)).congr (fun t => (tested_polynomial O φ hφ i j hr hc hs t).symm)

theorem primitive (hr : 0<r) (hc : HasCompactSupport φ) (hs : tsupport φ⊆ball b r)
    {t : ℝ} (ht : t∈Icc 0 T) :
    tested O φ hφ i j t-tested O φ hφ i j 0=∫ τ in Icc 0 t,rate O φ hφ i j τ := by
  rw [tested_polynomial O φ hφ i j hr hc hs t,tested_polynomial O φ hφ i j hr hc hs 0]
  exact BilinearPolynomialPrimitive.primitive _ _ ht.1 (continuous_connection O).continuousOn
    ((velocity_integrable O).mono_set (Icc_subset_Icc le_rfl ht.2))
    (fun τ hτ => connection_primitive O ⟨hτ.1,hτ.2.trans ht.2⟩)

theorem interval_primitive (hr : 0<r) (hc : HasCompactSupport φ) (hs : tsupport φ⊆ball b r)
    {t : ℝ} (ht : t∈Icc 0 T) :
    tested O φ hφ i j t-tested O φ hφ i j 0=∫ τ in 0..t,rate O φ hφ i j τ := by
  rw [intervalIntegral.integral_of_le ht.1,←integral_Icc_eq_integral_Ioc]
  exact primitive O φ hφ i j hr hc hs ht

theorem velocity_primitive (hr : 0<r) (hc : HasCompactSupport φ) (hs : tsupport φ⊆ball b r)
    {t : ℝ} (ht : t∈Icc 0 T) :
    tested O φ hφ i j t-tested O φ hφ i j 0=∫ τ in 0..t,rateVelocity O φ hφ i j τ := by
  rw [interval_primitive O φ hφ i j hr hc hs ht,
    intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  have he : rateVelocity O φ hφ i j =ᵐ[volume.restrict (Ioc (0 : ℝ) t)] rate O φ hφ i j :=
    ae_restrict_of_ae_restrict_of_subset
    (show Ioc (0 : ℝ) t⊆Icc 0 T from fun _ hτ => ⟨hτ.1.le,hτ.2.trans ht.2⟩)
    (rateVelocity_ae O φ hφ i j)
  exact (integral_congr_ae he).symm

theorem weak_time_derivative (hr : 0<r) (hc : HasCompactSupport φ) (hs : tsupport φ⊆ball b r) :
    Model.HasWeakTimeDerivative (tested O φ hφ i j) (rate O φ hφ i j) T := by
  have hd := PrimitiveWeakDerivative.hasWeakTimeDerivative_of_primitive hT.le (rateVelocity O φ hφ i j)
    (fun _ ht => velocity_primitive O φ hφ i j hr hc hs ht)
  intro w η hη
  rw [hd w η hη]
  congr 1
  apply integral_congr_ae
  filter_upwards [rateVelocity_ae O φ hφ i j] with t ht
  rw [ht]

theorem absolutelyContinuous (hr : 0<r) (hc : HasCompactSupport φ) (hs : tsupport φ⊆ball b r) :
    PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval (tested O φ hφ i j) 0 T :=
  PrimitiveWeakDerivative.absolutelyContinuousOnInterval_of_primitive (rateVelocity O φ hφ i j)
    (fun _ ht => velocity_primitive O φ hφ i j hr hc hs ht)

theorem ae_hasDerivAt (hr : 0<r) (hc : HasCompactSupport φ) (hs : tsupport φ⊆ball b r) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), HasDerivAt (tested O φ hφ i j) (rate O φ hφ i j t) t := by
  have hd := BochnerPrimitiveDerivative.ae_hasDerivAt_of_primitive (rateVelocity O φ hφ i j)
    (fun _ ht => velocity_primitive O φ hφ i j hr hc hs ht)
  have he := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self) (rateVelocity_ae O φ hφ i j)
  filter_upwards [hd,he] with t hd he
  rwa [he] at hd

end
end YangMillsUniqueness.ConstructedCurvatureTestTimePrimitive
