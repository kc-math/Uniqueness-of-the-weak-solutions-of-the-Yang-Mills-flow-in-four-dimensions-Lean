import YangMillsUniqueness.Spatial.SmoothBallGraphMultiplier
import YangMillsUniqueness.Spatial.ThirdNeumannOperator

/-! Actual smooth spatial weights on a W2,3 gradient. The flux has a
genuine H1 graph in every component; its canonical conormal trace is
constructed and identified, without imposing a coordinate normal condition. -/

namespace YangMillsUniqueness.Spatial.WeightedThirdNeumannFlux
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdNeumannOperator SobolevTraceLinear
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

def componentGraph (i : Fin 4) : Graph rank r →L[ℝ] SobolevTraceLinear.Space rank (0 : Domain) r :=
  ∑ j : Fin 4, (SmoothBallGraphMultiplier.multiply 0 hr (B i j) (hB i j)).comp (derivativeGraph j)

def componentValue (i : Fin 4) : Graph rank r →L[ℝ]
    Lp (MatrixFiber rank) 2 (domainMeasure (ball (0 : Domain) r)) :=
  graphValue.comp (componentGraph hr B hB i)

def componentGradient (i : Fin 4) : Graph rank r →L[ℝ]
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)) :=
  graphGradient.comp (componentGraph hr B hB i)

theorem component_weak (z : Graph rank r) (i : Fin 4) :
    WeakGradient (ball (0 : Domain) r) (componentValue hr B hB i z) (componentGradient hr B hB i z) :=
  SobolevTraceLinear.weak_gradient _

def flux (z : Graph rank r) : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)) :=
  HilbertArrayLp.assemble _ 2 (fun i => componentValue hr B hB i z)

def conormal : Graph rank r →L[ℝ] WeakBallTrace.BoundaryL2 rank :=
  ∑ i : Fin 4, (WeakBallGreen.normalMultiply i).comp ((traceL hr).comp (componentGraph hr B hB i))

theorem conormal_apply (z : Graph rank r) :
    conormal hr B hB z = WeakNormalBallTrace.normalTrace 0 hr
      (fun i => componentValue hr B hB i z) (fun i => componentGradient hr B hB i z)
      (component_weak hr B hB z) := by
  simp only [conormal,sum_apply,ContinuousLinearMap.comp_apply,WeakNormalBallTrace.normalTrace]
  rfl

theorem trace_component (z : Graph rank r) (i : Fin 4) :
    traceL hr (componentGraph hr B hB i z) =
      ∑ j : Fin 4, SmoothBallMultiplier.boundaryMultiply 0 r (B i j) (hB i j).continuous
        (traceL hr (derivativeGraph j z)) := by
  simp only [componentGraph,sum_apply,ContinuousLinearMap.comp_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ => SmoothBallGraphMultiplier.trace_multiply 0 hr (B i j) (hB i j) _

theorem componentValue_ae (z : Graph rank r) (i : Fin 4) :
    componentValue hr B hB i z =ᵐ[domainMeasure (ball (0 : Domain) r)]
      fun x => ∑ j : Fin 4, B i j x • ThirdSobolevGraph.gradient (ball (0 : Domain) r) z x j := by
  have hs : componentValue hr B hB i z =
      ∑ j : Fin 4, SmoothBallMultiplier.multiply 0 r (B i j) (hB i j).continuous (derivativeValueTwo j z) := by
    simp only [componentValue,componentGraph,ContinuousLinearMap.comp_apply,sum_apply,
      map_sum,SmoothBallGraphMultiplier.graphValue_multiply]
    rfl
  rw [hs]
  filter_upwards [HilbertArrayLp.lp_sum_ae _ 2 Finset.univ
      (fun j => SmoothBallMultiplier.multiply 0 r (B i j) (hB i j).continuous (derivativeValueTwo j z)),
    ae_all_iff.mpr (fun j => SmoothBallMultiplier.multiply_ae 0 r (B i j) (hB i j).continuous (derivativeValueTwo j z)),
    ae_all_iff.mpr (fun j => FiniteMeasureThree.lower_ae _
      (ThirdSobolevGraph.component (ball (0 : Domain) r) j (ThirdSobolevGraph.gradient (ball (0 : Domain) r) z))),
    ae_all_iff.mpr (fun j => ThirdSobolevGraph.component_ae (ball (0 : Domain) r) j
      (ThirdSobolevGraph.gradient (ball (0 : Domain) r) z))] with x hs hm hl hc
  exact hs.trans (Finset.sum_congr rfl fun j _ => (hm j).trans (by rw [show derivativeValueTwo j z x = _ from hl j,hc j]))

theorem flux_ae (z : Graph rank r) :
    flux hr B hB z =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x =>
      WithLp.toLp 2 (fun i => ∑ j : Fin 4, B i j x • ThirdSobolevGraph.gradient (ball (0 : Domain) r) z x j) := by
  filter_upwards [HilbertArrayLp.assemble_ae _ 2 (fun i => componentValue hr B hB i z),
    ae_all_iff.mpr (componentValue_ae hr B hB z)] with x he hi
  exact he.trans (PiLp.ext fun i => hi i)

theorem componentGradient_ae (z : Graph rank r) (i : Fin 4) :
    componentGradient hr B hB i z =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x =>
      WithLp.toLp 2 (fun k => ∑ j : Fin 4,
        (testDerivative (B i j) x k • ThirdSobolevGraph.gradient (ball (0 : Domain) r) z x j +
        B i j x • ThirdSobolevGraph.hessian (ball (0 : Domain) r) z x j k)) := by
  have he : componentGradient hr B hB i z = ∑ j : Fin 4,
      SmoothBallMultiplier.productGradient 0 r (B i j) ((hB i j).of_le (by simp))
        (derivativeValueTwo j z) (hessianRowTwo j z) := by
    simp only [componentGradient,componentGraph,ContinuousLinearMap.comp_apply,sum_apply,
      map_sum,SmoothBallGraphMultiplier.graphGradient_multiply]
    rfl
  rw [he]
  filter_upwards [HilbertArrayLp.lp_sum_ae _ 2 Finset.univ (fun j =>
      SmoothBallMultiplier.productGradient 0 r (B i j) ((hB i j).of_le (by simp))
        (derivativeValueTwo j z) (hessianRowTwo j z)),
    ae_all_iff.mpr (fun j => SmoothBallMultiplier.productGradient_ae 0 r (B i j) ((hB i j).of_le (by simp))
      (derivativeValueTwo j z) (hessianRowTwo j z)),
    ae_all_iff.mpr (fun j => FiniteMeasureThree.lower_ae _
      (ThirdSobolevGraph.component (ball (0 : Domain) r) j (ThirdSobolevGraph.gradient (ball (0 : Domain) r) z))),
    ae_all_iff.mpr (fun j => ThirdSobolevGraph.component_ae (ball (0 : Domain) r) j
      (ThirdSobolevGraph.gradient (ball (0 : Domain) r) z)),
    ae_all_iff.mpr (fun j => FiniteMeasureThree.lower_ae _
      (ThirdSobolevGraph.row (ball (0 : Domain) r) j (ThirdSobolevGraph.hessian (ball (0 : Domain) r) z))),
    ae_all_iff.mpr (fun j => ThirdSobolevGraph.row_ae (ball (0 : Domain) r) j
      (ThirdSobolevGraph.hessian (ball (0 : Domain) r) z))] with x hs hm hl hc hH hR
  rw [hs]
  apply PiLp.ext
  intro k
  have hsum (v : Fin 4 → CoefficientFiber rank) : (∑ j : Fin 4, v j) k = ∑ j : Fin 4, v j k :=
    map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) k) v Finset.univ
  rw [hsum]
  simp only [PiLp.toLp_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [hm j,WeakCutoff.cutoffGradient_apply]
  change _ • derivativeValueTwo j z x + _ • hessianRowTwo j z x k = _
  rw [show derivativeValueTwo j z x = _ from hl j,hc j,
    show hessianRowTwo j z x = _ from hH j,hR j]

theorem conormal_ae (z : Graph rank r) :
    conormal hr B hB z =ᵐ[BallTraceEstimate.sphereMeasure] fun θ =>
      ∑ i : Fin 4, ∑ j : Fin 4,
        (θ.val i * B i j (r • θ.val)) • traceL hr (derivativeGraph j z) θ := by
  have ht (i : Fin 4) := trace_component hr B hB z i
  have hs (i : Fin 4) := HilbertArrayLp.lp_sum_ae BallTraceEstimate.sphereMeasure 2 Finset.univ
    (fun j => SmoothBallMultiplier.boundaryMultiply 0 r (B i j) (hB i j).continuous (traceL hr (derivativeGraph j z)))
  have hm (i j : Fin 4) := SmoothBallMultiplier.boundaryMultiply_ae 0 r (B i j) (hB i j).continuous
    (traceL hr (derivativeGraph j z))
  filter_upwards [HilbertArrayLp.lp_sum_ae BallTraceEstimate.sphereMeasure 2 Finset.univ
      (fun i => WeakBallGreen.normalMultiply i (traceL hr (componentGraph hr B hB i z))),
    ae_all_iff.mpr (fun i => WeakBallGreen.normalMultiply_ae i (traceL hr (componentGraph hr B hB i z))),
    ae_all_iff.mpr hs,ae_all_iff.mpr (fun i => ae_all_iff.mpr (hm i))] with θ hs0 hn hs1 hm
  change (∑ i : Fin 4, WeakBallGreen.normalMultiply i (traceL hr (componentGraph hr B hB i z))) θ = _
  rw [hs0]
  apply Finset.sum_congr rfl
  intro i _
  rw [hn i,ht i,hs1 i,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hm i j,smul_smul,zero_add]

end
end YangMillsUniqueness.Spatial.WeightedThirdNeumannFlux
