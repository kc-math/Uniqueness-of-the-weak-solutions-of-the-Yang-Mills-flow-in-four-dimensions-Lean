import YangMillsUniqueness.Geometry.NormalizedCompactCovariantFlux
import YangMillsUniqueness.Spatial.SupportedScalarExtension

/-! The cutoff metric-flux divergence is an actual bounded linear
combination of the SAME normalized divergence and flux values. This
operator identity permits time transport without assuming gradient
time estimates. The differentiated-cutoff error has an explicit bound. -/

namespace YangMillsUniqueness.Geometry.NormalizedCompactFluxOperators
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric SmoothChartTwoFormH1
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {rank : ℕ} {p q : M} {b : Domain} {r : ℝ} (d : NormalizedChartTransitionWindow.Data p q b r)
local notation "w" => NormalizedChartTransitionWindow.window d
variable {χ : Domain → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
  (hχU : tsupport χ⊆(NormalizedChartTransitionWindow.window d).U)
  (hχbound : ∀ x∈(NormalizedChartTransitionWindow.window d).U,‖χ x‖≤1)
  {L : ℝ} (hL : 0≤L) (hdχ : ∀ x∈(NormalizedChartTransitionWindow.window d).U,‖WeakCutoff.scalarGradient χ x‖≤L)

include hdχ in
theorem derivative_bound (j : Fin 4) (x : Domain) (hx : x∈(w).U) : ‖testDerivative χ x j‖≤L :=
  (PiLp.norm_apply_le (WeakCutoff.scalarGradient χ x) j).trans (hdχ x hx)

def valueOperator : Lp (MatrixFiber rank) 2 (w).sourceMeasure →L[ℝ] Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  SupportedScalarExtension.operator (w).open_patch.measurableSet hχ.continuous (by norm_num : (0 : ℝ)≤1) hχbound 2

def derivativeOperator (j : Fin 4) : Lp (MatrixFiber rank) 2 (w).sourceMeasure →L[ℝ] Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  SupportedScalarExtension.operator (w).open_patch.measurableSet
    (((hχ.continuous_fderiv (by simp)).clm_apply continuous_const) : Continuous (fun x => testDerivative χ x j))
    hL (derivative_bound d hdχ j) 2

include hχU in
theorem valueOperator_ae (Q : Lp (MatrixFiber rank) 2 (w).sourceMeasure) :
    valueOperator d hχ hχbound Q =ᵐ[volume] fun x => χ x • Q x :=
  SupportedScalarExtension.product_ae (w).open_patch.measurableSet hχ.continuous (by norm_num : (0 : ℝ)≤1) hχbound
    (fun x hx => image_eq_zero_of_notMem_tsupport (fun ht => hx (hχU ht))) 2 Q

include hχU in
theorem derivativeOperator_ae (j : Fin 4) (Q : Lp (MatrixFiber rank) 2 (w).sourceMeasure) :
    derivativeOperator d hχ hL hdχ j Q =ᵐ[volume] fun x => testDerivative χ x j • Q x := by
  apply SupportedScalarExtension.product_ae
  intro x hx
  rw [fderiv_of_notMem_tsupport ℝ (fun ht => hx (hχU ht)),zero_apply]

theorem norm_valueOperator_apply_le (Q : Lp (MatrixFiber rank) 2 (w).sourceMeasure) :
    ‖valueOperator d hχ hχbound Q‖≤‖Q‖ := by
  exact (SupportedScalarExtension.norm_apply_le (H := MatrixFiber rank) (B := (1 : ℝ))
    (w).open_patch.measurableSet hχ.continuous (by norm_num : (0 : ℝ)≤1) hχbound 2 Q).trans_eq
      (one_mul _)

theorem norm_derivativeOperator_apply_le (j : Fin 4) (Q : Lp (MatrixFiber rank) 2 (w).sourceMeasure) :
    ‖derivativeOperator d hχ hL hdχ j Q‖≤L*‖Q‖ :=
  SupportedScalarExtension.norm_apply_le (w).open_patch.measurableSet _ hL (derivative_bound d hdχ j) 2 Q

theorem norm_project_le (Q : Lp (CoefficientFiber rank) 2 (w).sourceMeasure) (l : Fin 4) :
    ‖CompactScalarGradient.project (w).toWindow l Q‖≤‖Q‖ := by
  have hb : ‖CompactScalarGradient.project (w).toWindow l Q‖≤1*‖Q‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [CompactScalarGradient.project_ae (w).toWindow l Q] with x he
    rw [he,one_mul]
    exact PiLp.norm_apply_le (Q x) l
  simpa only [one_mul] using hb

def forcingOperator (l : Fin 4) : Lp (CoefficientFiber rank) 2 (w).sourceMeasure →L[ℝ]
    Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  (valueOperator d hχ hχbound).comp (CompactScalarGradient.project (w).toWindow l)

theorem norm_forcingOperator_le (l : Fin 4) : ‖forcingOperator (rank := rank) d hχ hχbound l‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro Q
  change ‖valueOperator d hχ hχbound (CompactScalarGradient.project (w).toWindow l Q)‖≤1*‖Q‖
  rw [one_mul]
  exact (norm_valueOperator_apply_le d hχ hχbound _).trans (norm_project_le d Q l)

theorem norm_derivativeOperator_le (j : Fin 4) : ‖derivativeOperator (rank := rank) d hχ hL hdχ j‖≤L :=
  SupportedScalarExtension.norm_operator_le (w).open_patch.measurableSet _ hL (derivative_bound d hdχ j) 2

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

def rightHandSide (Q : Lp (CoefficientFiber rank) 2 (w).sourceMeasure) (F : Fields rank 2 (w).U) (l : Fin 4) :
    Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  valueOperator d hχ hχbound (CompactScalarGradient.project (w).toWindow l Q)+
    ∑ j : Fin 4,derivativeOperator d hχ hL hdχ j (NormalizedWindowTwoFormFlux.flux d F j l)

include hχU in
theorem rightHandSide_ae (Q : Lp (CoefficientFiber rank) 2 (w).sourceMeasure) (F : Fields rank 2 (w).U) (l : Fin 4) :
    rightHandSide d hχ hχbound hL hdχ Q F l =ᵐ[volume] fun x => χ x • Q x l+
      ∑ j : Fin 4,testDerivative χ x j • NormalizedWindowTwoFormFlux.flux d F j l x := by
  have hp := (ae_restrict_iff' (w).open_patch.measurableSet).mp (CompactScalarGradient.project_ae (w).toWindow l Q)
  filter_upwards [Lp.coeFn_add (valueOperator d hχ hχbound (CompactScalarGradient.project (w).toWindow l Q))
      (∑ j : Fin 4,derivativeOperator d hχ hL hdχ j (NormalizedWindowTwoFormFlux.flux d F j l)),
    valueOperator_ae d hχ hχU hχbound (CompactScalarGradient.project (w).toWindow l Q),
    HilbertArrayLp.lp_sum_ae volume 2 Finset.univ (fun j => derivativeOperator d hχ hL hdχ j (NormalizedWindowTwoFormFlux.flux d F j l)),
    ae_all_iff.mpr (fun j => derivativeOperator_ae d hχ hχU hL hdχ j (NormalizedWindowTwoFormFlux.flux d F j l)),hp]
      with x he hv hs hd hp
  change rightHandSide d hχ hχbound hL hdχ Q F l x=_ at he
  rw [he]
  change valueOperator d hχ hχbound (CompactScalarGradient.project (w).toWindow l Q) x+
    (∑ j : Fin 4,derivativeOperator d hχ hL hdχ j (NormalizedWindowTwoFormFlux.flux d F j l)) x=_
  rw [hv,hs]
  simp only [hd]
  by_cases hx : x∈(w).U
  · rw [hp hx]
  · rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hχU ht)),zero_smul,zero_smul]

theorem norm_rightHandSide_le (Q : Lp (CoefficientFiber rank) 2 (w).sourceMeasure) (F : Fields rank 2 (w).U) (l : Fin 4) :
    ‖rightHandSide d hχ hχbound hL hdχ Q F l‖≤‖Q‖+L*(∑ j : Fin 4,‖NormalizedWindowTwoFormFlux.flux d F j l‖) := by
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (norm_valueOperator_apply_le d hχ hχbound _).trans (norm_project_le d Q l)
  · calc
      _ ≤ ∑ j : Fin 4,‖derivativeOperator d hχ hL hdχ j (NormalizedWindowTwoFormFlux.flux d F j l)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin 4,L*‖NormalizedWindowTwoFormFlux.flux d F j l‖ :=
        Finset.sum_le_sum (fun j _ => norm_derivativeOperator_apply_le d hχ hL hdχ j _)
      _ = _ := (Finset.mul_sum _ _ _).symm

variable {δ : ℝ} (s : NormalizedTwoFormFluxSmallness.SmallBall q δ) (hsχ : HasCompactSupport χ)

include hχU in
theorem divergence_eq (F : Fields rank 2 (NormalizedChartTransitionWindow.window d).U)
    (D C : Gradients rank (NormalizedChartTransitionWindow.window d).U)
    (hw : ∀ i k,WeakGradient (NormalizedChartTransitionWindow.window d).U (F i k) (D i k))
    (a : Lp (CoefficientFiber rank) 4 (NormalizedChartTransitionWindow.window d).sourceMeasure)
    (hC : ∀ i k,C i k =ᵐ[(NormalizedChartTransitionWindow.window d).sourceMeasure]
      fun x => D i k x+WeakNeumannSolver.coefficientBracket (a x) (F i k x))
    (hχS : tsupport χ⊆ball (0 : Domain) (s.radius/4)) (l : Fin 4) :
    NormalizedCompactCovariantFlux.divergence d s hχ hsχ hχU hχbound hL hdχ F D hw a l=
      rightHandSide d hχ hχbound hL hdχ (NormalizedMetricFluxDivergence.divergence d F C) F l := by
  apply Lp.ext
  have hd := (ae_restrict_iff' (w).open_patch.measurableSet).mp (NormalizedMetricFluxDivergence.divergence_component_ae d F C)
  filter_upwards [NormalizedCompactCovariantFlux.divergence_ae d s hχ hsχ hχU hχbound hL hdχ F D hw a C hC hχS l,
    rightHandSide_ae d hχ hχU hχbound hL hdχ (NormalizedMetricFluxDivergence.divergence d F C) F l,hd] with x hc hr hd
  rw [hc,hr]
  by_cases hx : x∈(w).U
  · rw [hd hx l]
  · rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hχU ht)),zero_smul,zero_smul]

end
end YangMillsUniqueness.Geometry.NormalizedCompactFluxOperators
