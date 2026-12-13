import YangMillsUniqueness.Spatial.WeightedThirdNeumannFlux

/-! The literal L3 operator -div(B Du), retaining differentiated weights,
and its full Green identity with the actual weighted canonical conormal. -/

namespace YangMillsUniqueness.Spatial.WeightedThirdNeumannSource
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdNeumannOperator SobolevTraceLinear
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}

def multiply (f : Domain → ℝ) (hf : Continuous f) : ForcingValue rank r →L[ℝ] ForcingValue rank r :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL (domainMeasure (ball (0 : Domain) r)) ∞ 3 3
    ((SmoothBallMultiplier.memLp_top_ball_of_continuous 0 r hf).toLp f)

theorem multiply_ae (f : Domain → ℝ) (hf : Continuous f) (q : ForcingValue rank r) :
    multiply f hf q =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => f x • q x := by
  have h := (ContinuousLinearMap.lsmul ℝ ℝ (E := MatrixFiber rank)).coeFn_holder (r := 3)
    ((SmoothBallMultiplier.memLp_top_ball_of_continuous 0 r hf).toLp f) q
  filter_upwards [h,(SmoothBallMultiplier.memLp_top_ball_of_continuous 0 r hf).coeFn_toLp] with x he hf
  simpa only [multiply,ContinuousLinearMap.holderL_apply_apply,ContinuousLinearMap.lsmul_apply,hf] using he

def gradientComponent (j : Fin 4) : Graph rank r →L[ℝ] ForcingValue rank r :=
  (ThirdSobolevGraph.component (ball (0 : Domain) r) j).comp (ThirdSobolevGraph.gradient (ball (0 : Domain) r))

def hessianComponent (j k : Fin 4) : Graph rank r →L[ℝ] ForcingValue rank r :=
  (ThirdSobolevGraph.component (ball (0 : Domain) r) k).comp
    ((ThirdSobolevGraph.row (ball (0 : Domain) r) j).comp (ThirdSobolevGraph.hessian (ball (0 : Domain) r)))

theorem gradientComponent_ae (z : Graph rank r) (j : Fin 4) :
    gradientComponent j z =ᵐ[domainMeasure (ball (0 : Domain) r)]
      fun x => ThirdSobolevGraph.gradient (ball (0 : Domain) r) z x j :=
  ThirdSobolevGraph.component_ae _ _ _

theorem hessianComponent_ae (z : Graph rank r) (j k : Fin 4) :
    hessianComponent j k z =ᵐ[domainMeasure (ball (0 : Domain) r)]
      fun x => ThirdSobolevGraph.hessian (ball (0 : Domain) r) z x j k := by
  filter_upwards [ThirdSobolevGraph.component_ae _ k
      (ThirdSobolevGraph.row (ball (0 : Domain) r) j (ThirdSobolevGraph.hessian (ball (0 : Domain) r) z)),
    ThirdSobolevGraph.row_ae _ j (ThirdSobolevGraph.hessian (ball (0 : Domain) r) z)] with x hc hr
  exact hc.trans (congrArg (fun H : CoefficientFiber rank => H k) hr)

variable (B : Fin 4 → Fin 4 → Domain → ℝ)
  (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (B i j))

include hB in
theorem derivative_continuous (i j k : Fin 4) : Continuous (fun x => testDerivative (B i j) x k) :=
  ((hB i j).continuous_fderiv (by simp)).clm_apply continuous_const

def term (i j : Fin 4) : Graph rank r →L[ℝ] ForcingValue rank r :=
  (multiply (B i j) (hB i j).continuous).comp (hessianComponent j i) +
    (multiply (fun x => testDerivative (B i j) x i) (derivative_continuous B hB i j i)).comp (gradientComponent j)

def source : Graph rank r →L[ℝ] ForcingValue rank r :=
  -(∑ i : Fin 4, ∑ j : Fin 4, term (rank := rank) (r := r) B hB i j)

theorem term_ae (z : Graph rank r) (i j : Fin 4) :
    term B hB i j z =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x =>
      B i j x • ThirdSobolevGraph.hessian (ball (0 : Domain) r) z x j i +
        testDerivative (B i j) x i • ThirdSobolevGraph.gradient (ball (0 : Domain) r) z x j := by
  filter_upwards [Lp.coeFn_add
      (multiply (B i j) (hB i j).continuous (hessianComponent j i z))
      (multiply (fun x => testDerivative (B i j) x i) (derivative_continuous B hB i j i) (gradientComponent j z)),
    multiply_ae (B i j) (hB i j).continuous (hessianComponent j i z),
    multiply_ae (fun x => testDerivative (B i j) x i) (derivative_continuous B hB i j i) (gradientComponent j z),
    hessianComponent_ae z j i,gradientComponent_ae z j] with x ha hm hd hH hD
  refine ha.trans ?_
  change multiply (B i j) (hB i j).continuous (hessianComponent j i z) x +
    multiply (fun x => testDerivative (B i j) x i) (derivative_continuous B hB i j i) (gradientComponent j z) x = _
  rw [hm,hd,hH,hD]

theorem source_ae (z : Graph rank r) :
    source B hB z =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => -∑ i : Fin 4, ∑ j : Fin 4,
      (B i j x • ThirdSobolevGraph.hessian (ball (0 : Domain) r) z x j i +
        testDerivative (B i j) x i • ThirdSobolevGraph.gradient (ball (0 : Domain) r) z x j) := by
  have hs (i : Fin 4) := HilbertArrayLp.lp_sum_ae _ 3 Finset.univ (fun j => term B hB i j z)
  filter_upwards [Lp.coeFn_neg (∑ i : Fin 4, ∑ j : Fin 4, term B hB i j z),
    HilbertArrayLp.lp_sum_ae _ 3 Finset.univ (fun i => ∑ j : Fin 4, term B hB i j z),
    ae_all_iff.mpr hs,ae_all_iff.mpr (fun i => ae_all_iff.mpr (term_ae B hB z i))] with x hn ho hi ht
  change (-(∑ i : Fin 4, ∑ j : Fin 4, term B hB i j z)) x = _
  rw [hn]
  change -((∑ i : Fin 4, ∑ j : Fin 4, term B hB i j z) x) = _
  rw [ho]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (hi i).trans (Finset.sum_congr rfl fun j _ => ht i j)

variable (hr : 0 < r)

theorem divergence_eq (z : Graph rank r) :
    WeakNormalBallTrace.weakDivergence (fun i => WeightedThirdNeumannFlux.componentGradient hr B hB i z) =
      -FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (source B hB z) := by
  apply Lp.ext
  filter_upwards [NeumannBoundaryH2Trace.weakDivergence_ae
      (fun i => WeightedThirdNeumannFlux.componentGradient hr B hB i z),
    ae_all_iff.mpr (WeightedThirdNeumannFlux.componentGradient_ae hr B hB z),
    Lp.coeFn_neg (FiniteMeasureThree.lower _ (source B hB z)),
    FiniteMeasureThree.lower_ae _ (source B hB z),source_ae B hB z] with x hd hg hn hl hs
  rw [hd,hn]
  change _ = -FiniteMeasureThree.lower _ (source B hB z) x
  rw [hl,hs,neg_neg]
  apply Finset.sum_congr rfl
  intro i _
  rw [hg i]
  simp only [PiLp.toLp_apply]
  exact Finset.sum_congr rfl fun j _ => add_comm _ _

theorem pairing_eq (z : Graph rank r)
    (Q : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r))) :
    WeakNormalBallTrace.gradientPairing (fun i => WeightedThirdNeumannFlux.componentValue hr B hB i z) Q =
      inner ℝ (WeightedThirdNeumannFlux.flux hr B hB z) Q := by
  rw [WeakNormalBallTrace.gradientPairing_eq_integral,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [HilbertArrayLp.assemble_ae _ 2 (fun i => WeightedThirdNeumannFlux.componentValue hr B hB i z)] with x he
  change inner ℝ _ _ = inner ℝ (HilbertArrayLp.assemble _ 2 _ x) _
  rw [he]
  rfl

theorem green (z : Graph rank r) (w : SobolevTraceLinear.Space rank (0 : Domain) r) :
    inner ℝ (WeightedThirdNeumannFlux.flux hr B hB z) (graphGradient w) -
      inner ℝ (FiniteMeasureThree.lower _ (source B hB z)) (graphValue w) =
      r^3 * inner ℝ (WeightedThirdNeumannFlux.conormal hr B hB z) (traceL hr w) := by
  have hg := WeakNormalBallTrace.green 0 hr
    (fun i => WeightedThirdNeumannFlux.componentValue hr B hB i z)
    (fun i => WeightedThirdNeumannFlux.componentGradient hr B hB i z)
    (WeightedThirdNeumannFlux.component_weak hr B hB z) (graphValue w) (graphGradient w)
    (SobolevTraceLinear.weak_gradient w)
  rw [pairing_eq B hB hr,divergence_eq B hB hr,inner_neg_left,
    ← WeightedThirdNeumannFlux.conormal_apply hr B hB] at hg
  exact hg

end
end YangMillsUniqueness.Spatial.WeightedThirdNeumannSource
