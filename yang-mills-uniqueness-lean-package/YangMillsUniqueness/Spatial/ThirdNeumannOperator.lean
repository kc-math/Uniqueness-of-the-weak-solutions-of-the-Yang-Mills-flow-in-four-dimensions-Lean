import YangMillsUniqueness.Spatial.ThirdSobolevGraph
import YangMillsUniqueness.Spatial.NeumannHessianOperator
import YangMillsUniqueness.Spatial.SobolevMeanDecomposition

/-!
# The actual homogeneous Neumann operator on the W2,3 graph

The domain fixes the actual matrix integral and canonical normal trace.
Both are continuous linear constraints on genuine L3 derivative triples.
The literal negative Hessian trace is a bounded L3 operator. Green's
identity supplies its all-H1-test formulation and integral compatibility.
No L3 elliptic bound, closed range or surjectivity is assumed here.
-/

namespace YangMillsUniqueness.Spatial.ThirdNeumannOperator
noncomputable section
open MeasureTheory Geometry Set Metric Filter WithLp
open WeakCoulombAlignment ThirdSobolevGraph
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}

abbrev Graph (rank : ℕ) (r : ℝ) := ThirdSobolevGraph.Space (rank := rank) (ball (0 : Domain) r)
abbrev ForcingValue (rank : ℕ) (r : ℝ) := ThirdSobolevGraph.Value (rank := rank) (ball (0 : Domain) r)

def valueTwo : Graph rank r →L[ℝ] Lp (MatrixFiber rank) 2 (domainMeasure (ball (0 : Domain) r)) :=
  (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r))).comp (value (ball (0 : Domain) r))
def gradientTwo : Graph rank r →L[ℝ] Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)) :=
  (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r))).comp (gradient (ball (0 : Domain) r))
def derivativeValueTwo (i : Fin 4) : Graph rank r →L[ℝ]
    Lp (MatrixFiber rank) 2 (domainMeasure (ball (0 : Domain) r)) :=
  (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r))).comp
    ((component (ball (0 : Domain) r) i).comp (gradient (ball (0 : Domain) r)))
def hessianRowTwo (i : Fin 4) : Graph rank r →L[ℝ]
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)) :=
  (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r))).comp
    ((row (ball (0 : Domain) r) i).comp (hessian (ball (0 : Domain) r)))

theorem weak_gradient_two (z : Graph rank r) : WeakGradient (ball (0 : Domain) r) (valueTwo z) (gradientTwo z) :=
  SmoothWeakGradient.weakGradient_congr (weak_gradient (ball (0 : Domain) r) z)
    (FiniteMeasureThree.lower_ae _ _).symm (FiniteMeasureThree.lower_ae _ _).symm

theorem weak_row_two (z : Graph rank r) (i : Fin 4) :
    WeakGradient (ball (0 : Domain) r) (derivativeValueTwo i z) (hessianRowTwo i z) :=
  SmoothWeakGradient.weakGradient_congr (weak_hessian_component (ball (0 : Domain) r) z i)
    (FiniteMeasureThree.lower_ae _ _).symm (FiniteMeasureThree.lower_ae _ _).symm

def derivativeGraph (i : Fin 4) : Graph rank r →L[ℝ] SobolevTraceLinear.Space rank (0 : Domain) r :=
  (((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap).comp
    ((derivativeValueTwo i).prod (hessianRowTwo i))).codRestrict
      (WeakSobolevClosed.weakGraph (ball (0 : Domain) r))
      (fun z => (WeakSobolevClosed.mem_weakGraph_iff _ _).mpr (weak_row_two z i))

def normal (hr : 0 < r) : Graph rank r →L[ℝ] WeakBallTrace.BoundaryL2 rank :=
  ∑ i : Fin 4, (Geometry.WeakBallGreen.normalMultiply i).comp
    ((SobolevTraceLinear.traceL hr).comp (derivativeGraph i))

theorem normal_apply (hr : 0 < r) (z : Graph rank r) : normal hr z =
    Geometry.WeakNormalBallTrace.normalTrace 0 hr (fun i => derivativeValueTwo i z)
      (fun i => hessianRowTwo i z) (weak_row_two z) := by
  simp only [normal,sum_apply,ContinuousLinearMap.comp_apply,
    Geometry.WeakNormalBallTrace.normalTrace]
  rfl

def integralL : ForcingValue rank r →L[ℝ] MatrixFiber rank :=
  (NeumannBoundaryData.integralL (domainMeasure (ball (0 : Domain) r))).comp
    (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)))

theorem integralL_apply (f : ForcingValue rank r) :
    integralL f = ∫ x, f x ∂domainMeasure (ball (0 : Domain) r) := by
  rw [integralL, ContinuousLinearMap.comp_apply, NeumannBoundaryData.integralL_apply]
  exact integral_congr_ae (FiniteMeasureThree.lower_ae _ _)

def mean : Graph rank r →L[ℝ] MatrixFiber rank := integralL.comp (value (ball (0 : Domain) r))

def neumannDomain (hr : 0 < r) : Submodule ℝ (Graph rank r) :=
  LinearMap.ker (mean (rank := rank) (r := r)).toLinearMap ⊓
    LinearMap.ker (normal (rank := rank) hr).toLinearMap

theorem neumannDomain_isClosed (hr : 0 < r) :
    IsClosed (neumannDomain (rank := rank) hr : Set (Graph rank r)) :=
  (ContinuousLinearMap.isClosed_ker mean).inter (ContinuousLinearMap.isClosed_ker (normal hr))

abbrev Space (rank : ℕ) (hr : 0 < r) := neumannDomain (rank := rank) hr
instance completeSpace (hr : 0 < r) : CompleteSpace (Space rank hr) :=
  (neumannDomain_isClosed hr).completeSpace_coe

theorem mean_eq_zero (hr : 0 < r) (z : Space rank hr) :
    (∫ x, value (ball (0 : Domain) r) z.val x ∂domainMeasure (ball (0 : Domain) r)) = 0 := by
  have hm : mean z.val = 0 := z.property.1
  exact (integralL_apply _).symm.trans hm

theorem normal_eq_zero (hr : 0 < r) (z : Space rank hr) : normal hr z.val = 0 := z.property.2

def negativeLaplacian : Graph rank r →L[ℝ] ForcingValue rank r where
  toFun z := -∑ i : Fin 4, component (ball (0 : Domain) r) i
    (row (ball (0 : Domain) r) i (hessian (ball (0 : Domain) r) z))
  map_add' z w := by simp only [map_add, Finset.sum_add_distrib, neg_add]
  map_smul' s z := by simp only [map_smul, RingHom.id_apply, Finset.smul_sum, smul_neg]
  cont := by fun_prop

theorem negativeLaplacian_ae (z : Graph rank r) :
    negativeLaplacian z =ᵐ[domainMeasure (ball (0 : Domain) r)]
      fun x => -∑ i : Fin 4, hessian (ball (0 : Domain) r) z x i i := by
  filter_upwards [Lp.coeFn_neg (∑ i : Fin 4, component (ball (0 : Domain) r) i
      (row (ball (0 : Domain) r) i (hessian (ball (0 : Domain) r) z))),
    HilbertArrayLp.lp_sum_ae (domainMeasure (ball (0 : Domain) r)) 3 Finset.univ
      (fun i => component (ball (0 : Domain) r) i (row (ball (0 : Domain) r) i (hessian (ball (0 : Domain) r) z))),
    ae_all_iff.mpr (fun i => component_ae (ball (0 : Domain) r) i
      (row (ball (0 : Domain) r) i (hessian (ball (0 : Domain) r) z))),
    ae_all_iff.mpr (fun i => row_ae (ball (0 : Domain) r) i (hessian (ball (0 : Domain) r) z))]
      with x hn hs hc hH
  exact hn.trans (congrArg Neg.neg (hs.trans (Finset.sum_congr rfl fun i _ => by rw [hc i,hH i])))

theorem norm_negativeLaplacian_le (z : Graph rank r) : ‖negativeLaplacian z‖ ≤ 4*‖z‖ := by
  change ‖-(∑ i : Fin 4, component (ball (0 : Domain) r) i
    (row (ball (0 : Domain) r) i (hessian (ball (0 : Domain) r) z)))‖ ≤ _
  rw [norm_neg]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin 4, ‖z‖ := Finset.sum_le_sum fun i _ =>
      (norm_component_le _ _ _).trans ((norm_row_le _ _ _).trans (norm_hessian_le _ z))
    _ = _ := by simp

theorem gradientPairing_eq (z : Graph rank r)
    (G : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r))) :
    Geometry.WeakNormalBallTrace.gradientPairing (fun i => derivativeValueTwo i z) G =
      inner ℝ (gradientTwo z) G := by
  rw [Geometry.WeakNormalBallTrace.gradientPairing_eq_integral,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i => FiniteMeasureThree.lower_ae
      (domainMeasure (ball (0 : Domain) r)) (component (ball (0 : Domain) r) i (gradient (ball (0 : Domain) r) z))),
    ae_all_iff.mpr (fun i => component_ae (ball (0 : Domain) r) i (gradient (ball (0 : Domain) r) z)),
    FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r)) (gradient (ball (0 : Domain) r) z)]
    with x hl hc hD
  congr 1
  apply PiLp.ext
  intro i
  exact (hl i).trans ((hc i).trans (congrArg (fun v : CoefficientFiber rank => v i) hD.symm))

theorem divergence_eq (z : Graph rank r) :
    Geometry.WeakNormalBallTrace.weakDivergence (fun i => hessianRowTwo i z) =
      -FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (negativeLaplacian z) := by
  apply Lp.ext
  filter_upwards [NeumannBoundaryH2Trace.weakDivergence_ae (fun i => hessianRowTwo i z),
    Lp.coeFn_neg (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (negativeLaplacian z)),
    FiniteMeasureThree.lower_ae (domainMeasure (ball (0 : Domain) r)) (negativeLaplacian z),
    negativeLaplacian_ae z,
    ae_all_iff.mpr (fun i => FiniteMeasureThree.lower_ae
      (domainMeasure (ball (0 : Domain) r)) (row (ball (0 : Domain) r) i (hessian (ball (0 : Domain) r) z))),
    ae_all_iff.mpr (fun i => row_ae (ball (0 : Domain) r) i (hessian (ball (0 : Domain) r) z))]
    with x hd hn hl hf hrow hH
  rw [hd,hn]
  change _ = -FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (negativeLaplacian z) x
  rw [hl,hf,neg_neg]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun v : CoefficientFiber rank => v i) ((hrow i).trans (hH i))

theorem full_variational (hr : 0 < r) (z : Space rank hr)
    (w : SobolevTraceLinear.Space rank (0 : Domain) r) :
    inner ℝ (gradientTwo z.val) (SobolevTraceLinear.graphGradient w) =
      inner ℝ (FiniteMeasureThree.lower (domainMeasure (ball (0 : Domain) r)) (negativeLaplacian z.val))
        (SobolevTraceLinear.graphValue w) := by
  have hg := Geometry.WeakNormalBallTrace.green 0 hr (fun i => derivativeValueTwo i z.val)
    (fun i => hessianRowTwo i z.val) (weak_row_two z.val)
    (SobolevTraceLinear.graphValue w) (SobolevTraceLinear.graphGradient w) (SobolevTraceLinear.weak_gradient w)
  rw [gradientPairing_eq,divergence_eq,← normal_apply,normal_eq_zero,inner_zero_left,mul_zero,
    inner_neg_left] at hg
  linarith

theorem source_mean_eq_zero (hr : 0 < r) (z : Space rank hr) : integralL (negativeLaplacian z.val) = 0 := by
  apply ext_inner_left ℝ
  intro v
  have hg := full_variational hr z (SobolevMeanDecomposition.constant v)
  rw [SobolevMeanDecomposition.graphGradient_constant,inner_zero_right,
    SobolevMeanDecomposition.graphValue_constant,NeumannBoundaryData.inner_const] at hg
  simpa only [integralL,ContinuousLinearMap.comp_apply,real_inner_comm,inner_zero_right] using hg.symm

def compatibleForcing : Submodule ℝ (ForcingValue rank r) := LinearMap.ker (integralL (rank := rank) (r := r)).toLinearMap
abbrev Forcing (rank : ℕ) (r : ℝ) := compatibleForcing (rank := rank) (r := r)
instance forcingCompleteSpace : CompleteSpace (Forcing rank r) :=
  (ContinuousLinearMap.isClosed_ker integralL).completeSpace_coe

def operator (hr : 0 < r) : Space rank hr →L[ℝ] Forcing rank r :=
  ((negativeLaplacian (rank := rank) (r := r)).comp (neumannDomain hr).subtypeL).codRestrict
    compatibleForcing (source_mean_eq_zero hr)

end
end YangMillsUniqueness.Spatial.ThirdNeumannOperator
