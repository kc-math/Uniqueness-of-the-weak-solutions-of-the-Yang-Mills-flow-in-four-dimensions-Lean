import YangMillsUniqueness.Spatial.WeightedThirdNeumannSource

/-! A precise geometric boundary condition under which the weighted
conormal and coordinate normal domains agree. It is a pointwise property
of the actual coefficient, not an assumed elliptic estimate. -/

namespace YangMillsUniqueness.Spatial.WeightedThirdNeumannBoundary
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdNeumannOperator SobolevTraceLinear BallTraceEstimate
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (hr : 0 < r)
  (B : Fin 4 → Fin 4 → Domain → ℝ)
  (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (B i j))
  (weight : Domain → ℝ) (hweight : Continuous weight)

def NormalAdapted : Prop := ∀ θ : UnitSphere, ∀ j : Fin 4,
  (∑ i : Fin 4, θ.val i * B i j (r • θ.val)) = weight (r • θ.val) * θ.val j

theorem normal_ae (z : Graph rank r) :
    normal hr z =ᵐ[sphereMeasure] fun θ => ∑ j : Fin 4, θ.val j • traceL hr (derivativeGraph j z) θ := by
  filter_upwards [HilbertArrayLp.lp_sum_ae sphereMeasure 2 Finset.univ
      (fun j => WeakBallGreen.normalMultiply j (traceL hr (derivativeGraph j z))),
    ae_all_iff.mpr (fun j => WeakBallGreen.normalMultiply_ae j (traceL hr (derivativeGraph j z)))] with θ hs hn
  change (∑ j : Fin 4, WeakBallGreen.normalMultiply j (traceL hr (derivativeGraph j z))) θ = _
  exact hs.trans (Finset.sum_congr rfl fun j _ => hn j)

theorem conormal_eq_product (h : NormalAdapted (r := r) B weight) (z : Graph rank r) :
    WeightedThirdNeumannFlux.conormal hr B hB z =
      SmoothBallMultiplier.boundaryMultiply 0 r weight hweight (normal hr z) := by
  apply Lp.ext
  filter_upwards [WeightedThirdNeumannFlux.conormal_ae hr B hB z,
    SmoothBallMultiplier.boundaryMultiply_ae 0 r weight hweight (normal hr z),normal_ae hr z] with θ hc hm hn
  rw [hc,hm,hn,zero_add,Finset.sum_comm,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul,h θ j,smul_smul]

include hweight

theorem conormal_zero_of_normal_zero (h : NormalAdapted (r := r) B weight)
    (z : Graph rank r) (hz : normal hr z = 0) : WeightedThirdNeumannFlux.conormal hr B hB z = 0 := by
  rw [conormal_eq_product hr B hB weight hweight h z,hz,map_zero]

theorem normal_zero_of_conormal_zero (h : NormalAdapted (r := r) B weight)
    (hweight0 : ∀ θ : UnitSphere, weight (r • θ.val) ≠ 0)
    (z : Graph rank r) (hz : WeightedThirdNeumannFlux.conormal hr B hB z = 0) : normal hr z = 0 := by
  have he : SmoothBallMultiplier.boundaryMultiply 0 r weight hweight (normal hr z) = 0 :=
    (conormal_eq_product hr B hB weight hweight h z).symm.trans hz
  apply Lp.ext
  filter_upwards [SmoothBallMultiplier.boundaryMultiply_ae 0 r weight hweight (normal hr z),
    Lp.coeFn_zero (E := MatrixFiber rank) (p := (2 : ℝ≥0∞)) (μ := sphereMeasure)] with θ hm h0
  rw [he,h0,zero_add] at hm
  exact (smul_eq_zero.mp hm.symm).resolve_left (hweight0 θ) |>.trans h0.symm

theorem full_variational (h : NormalAdapted (r := r) B weight)
    (z : ThirdNeumannOperator.Space rank hr) (w : SobolevTraceLinear.Space rank (0 : Domain) r) :
    inner ℝ (WeightedThirdNeumannFlux.flux hr B hB z.val) (graphGradient w) =
      inner ℝ (FiniteMeasureThree.lower _ (WeightedThirdNeumannSource.source B hB z.val)) (graphValue w) := by
  have hg := WeightedThirdNeumannSource.green B hB hr z.val w
  rw [conormal_zero_of_normal_zero hr B hB weight hweight h z.val (normal_eq_zero hr z),inner_zero_left,mul_zero] at hg
  exact sub_eq_zero.mp hg

theorem source_compatible (h : NormalAdapted (r := r) B weight)
    (z : ThirdNeumannOperator.Space rank hr) : integralL (WeightedThirdNeumannSource.source B hB z.val) = 0 := by
  apply ext_inner_left ℝ
  intro v
  have hv := full_variational hr B hB weight hweight h z (SobolevMeanDecomposition.constant v)
  rw [SobolevMeanDecomposition.graphGradient_constant,inner_zero_right,
    SobolevMeanDecomposition.graphValue_constant,NeumannBoundaryData.inner_const] at hv
  simpa only [integralL,ContinuousLinearMap.comp_apply,real_inner_comm,inner_zero_right] using hv.symm

def operator (h : NormalAdapted (r := r) B weight) :
    ThirdNeumannOperator.Space rank hr →L[ℝ] ThirdNeumannOperator.Forcing rank r :=
  ((WeightedThirdNeumannSource.source B hB).comp (neumannDomain hr).subtypeL).codRestrict
    compatibleForcing (source_compatible hr B hB weight hweight h)

theorem operator_val (h : NormalAdapted (r := r) B weight) (z : ThirdNeumannOperator.Space rank hr) :
    (operator hr B hB weight hweight h z).val = WeightedThirdNeumannSource.source B hB z.val := rfl

end
end YangMillsUniqueness.Spatial.WeightedThirdNeumannBoundary
