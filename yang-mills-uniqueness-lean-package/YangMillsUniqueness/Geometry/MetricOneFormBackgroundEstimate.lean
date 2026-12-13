import YangMillsUniqueness.Geometry.MetricOneFormWeitzenbock
import YangMillsUniqueness.Geometry.MetricPatchSymmetricForm
import YangMillsUniqueness.Geometry.MetricCoulombFlux
import YangMillsUniqueness.Spatial.CompactChartOperatorEvaluation

/-! The literal background action in the actual one-form Hodge identity
has a constructed fixed-parent compact multiplier and metric energy bound. -/
namespace YangMillsUniqueness.Geometry.MetricOneFormBackgroundEstimate
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric Filter
open WeakCoulombAlignment ManifoldTangentMetric MetricOneFormWeitzenbock
open MetricTensorCovariantCommutation MetricCodifferentialFluxIdentity
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M)

theorem oneCurvature_smooth (i j a b : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => backgroundCurvature (oneBackground (metric p)) x i j a b)
      (chartAt Domain p).target := by
  have hK (n c d : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞)
      (oneBackground (metric p) n c d) (chartAt Domain p).target :=
    NodeIntrinsicCurvatureDerivative.gamma_smooth (p := p) d n c
  have hd (n c d l : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => testDerivative (oneBackground (metric p) n c d) x l) (chartAt Domain p).target := by
    have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (oneBackground (metric p) n c d))
        (chartAt Domain p).target := by
      intro x hx
      exact (((hK n c d).contDiffAt ((chartAt Domain p).open_target.mem_nhds hx)).fderiv_right
        (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
    exact hf.clm_apply contDiffOn_const
  exact ((hd j a b i).sub (hd i a b j)).sub (ContDiffOn.sum (fun c _ =>
    ((hK i a c).mul (hK j c b)).sub ((hK j a c).mul (hK i c b))))

def coefficient (j a : Fin 4) (x : Domain) : ℝ :=
  -(∑ n : Fin 4,∑ m : Fin 4,(metric p x)⁻¹ n m*
    backgroundCurvature (oneBackground (metric p)) x n j m a)

theorem coefficient_smooth (j a : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coefficient p j a) (chartAt Domain p).target :=
  ContDiffOn.neg (ContDiffOn.sum (fun n _ => ContDiffOn.sum (fun m _ =>
    (SmoothMetricFluxCoefficients.inverse_smooth (metric p) (metric_smooth_entry p)
      (fun _x hx => (metric_posDef p hx).det_pos.ne') n m).mul (oneCurvature_smooth p n j m a))))

def field (x : Domain) : CoefficientFiber rank →L[ℝ] CoefficientFiber rank :=
  MetricDensityPullback.act (fun j a => coefficient p j a x)

theorem field_continuousOn : ContinuousOn (field (rank := rank) p) (chartAt Domain p).target :=
  MetricCoulombFlux.continuous_matrixAction.comp_continuousOn
    (continuousOn_pi.mpr (fun a => continuousOn_pi.mpr (fun j => (coefficient_smooth p j a).continuousOn)))

theorem sum_neg_contract (C : Fin 4 → Fin 4 → Fin 4 → ℝ) (P : Fin 4 → MatrixFiber rank) :
    (∑ a : Fin 4,(-(∑ n : Fin 4,∑ m : Fin 4,C a n m)) • P a)=
      -(∑ n : Fin 4,∑ m : Fin 4,∑ a : Fin 4,C a n m • P a) := by
  simp only [Finset.sum_smul,neg_smul,Finset.sum_neg_distrib]
  exact congrArg Neg.neg (sum_first_last_three _)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem field_apply (x : Domain) (P : CoefficientFiber rank) (j : Fin 4) :
    field p x P j= -(∑ n : Fin 4,∑ m : Fin 4,∑ a : Fin 4,
      ((metric p x)⁻¹ n m*backgroundCurvature (oneBackground (metric p)) x n j m a) • P a) := by
  rw [field,MetricDensityPullback.act_apply]
  exact sum_neg_contract (fun a n m =>
    (metric p x)⁻¹ n m*backgroundCurvature (oneBackground (metric p)) x n j m a) (fun a => P a)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem field_source_apply (P : Domain → Fin 4 → MatrixFiber rank) (x : Domain) (j : Fin 4) :
    field p x (WithLp.toLp 2 (P x)) j=MetricOneFormWeitzenbock.backgroundAction p P x j :=
  field_apply p x _ j

variable (s : IntrinsicMetricPatch.Patch p)
local notation "μ" => domainMeasure s.U

def bound : ℝ := CompactChartOperator.bound s.window (field (rank := rank) p)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem bound_nonneg : 0≤bound (rank := rank) p s := CompactChartOperator.bound_nonneg _ _

theorem field_norm_le {x : Domain} (hx : x∈s.K) : ‖field (rank := rank) p x‖≤bound (rank := rank) p s :=
  CompactChartOperator.norm_le_bound s.window (field p) (field_continuousOn p) hx

def multiplier : Lp (CoefficientFiber rank) 2 μ →L[ℝ] Lp (CoefficientFiber rank) 2 μ :=
  CompactChartOperator.multiplyL s.window (field p) (field_continuousOn p) 2

theorem multiplier_ae (P : Lp (CoefficientFiber rank) 2 μ) :
    multiplier p s P =ᵐ[μ] fun x => field p x (P x) :=
  CompactChartOperator.multiplyL_ae s.window (field p) (field_continuousOn p) 2 P

theorem norm_multiplier_le (P : Lp (CoefficientFiber rank) 2 μ) :
    ‖multiplier p s P‖≤bound (rank := rank) p s*‖P‖ :=
  CompactChartOperator.norm_multiplyL_le s.window (field p) (field_continuousOn p) 2 P

theorem abs_pair_le_norm_sq (P : Lp (CoefficientFiber rank) 2 μ) :
    |MetricPatchWeakPairing.onePair s P (multiplier p s P)|≤
      (MetricPatchWeakPairing.oneBound (V := MatrixFiber rank) s*bound (rank := rank) p s)*‖P‖^2 := by
  calc
    _ = ‖MetricPatchWeakPairing.onePair s P (multiplier p s P)‖ := (Real.norm_eq_abs _).symm
    _ ≤ MetricPatchWeakPairing.oneBound (V := MatrixFiber rank) s*‖P‖*‖multiplier p s P‖ :=
      MetricPatchWeakPairing.one_norm_le s P _
    _ ≤ MetricPatchWeakPairing.oneBound (V := MatrixFiber rank) s*‖P‖*(bound (rank := rank) p s*‖P‖) :=
      mul_le_mul_of_nonneg_left (norm_multiplier_le p s P)
        (mul_nonneg (MetricPatchWeakPairing.oneBound_nonneg s) (norm_nonneg P))
    _ = _ := by ring

def energyBound : ℝ :=
  (MetricPatchWeakPairing.oneBound (V := MatrixFiber rank) s*bound (rank := rank) p s)/(s.densityLower/s.traceBound)

theorem energyBound_nonneg : 0≤energyBound (rank := rank) p s :=
  div_nonneg (mul_nonneg (MetricPatchWeakPairing.oneBound_nonneg s) (bound_nonneg p s))
    (div_nonneg s.densityLower_pos.le s.traceBound_pos.le)

theorem abs_pair_le_energy (P : Lp (CoefficientFiber rank) 2 μ) :
    |MetricPatchWeakPairing.onePair s P (multiplier p s P)|≤energyBound (rank := rank) p s*s.oneEnergy P := by
  have hc : 0<s.densityLower/s.traceBound := div_pos s.densityLower_pos s.traceBound_pos
  have hn : ‖P‖^2≤s.oneEnergy P/(s.densityLower/s.traceBound) := by
    apply (le_div_iff₀ hc).mpr
    simpa only [MetricPatchSymmetricForm.diagonal_eq_energy,mul_comm] using
      (MetricPatchSymmetricForm.diagonal_bounds s P).1
  exact (abs_pair_le_norm_sq p s P).trans ((mul_le_mul_of_nonneg_left hn
    (mul_nonneg (MetricPatchWeakPairing.oneBound_nonneg s) (bound_nonneg p s))).trans_eq (by
      dsimp only [energyBound]
      ring))

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem bound_subdomain_eq {U : Set Domain} (hU : IsOpen U) (hUS : U⊆s.U) :
    bound (rank := rank) p (MetricPatchSubdomain.patch s hU hUS)=bound (rank := rank) p s := rfl

end
end YangMillsUniqueness.Geometry.MetricOneFormBackgroundEstimate
