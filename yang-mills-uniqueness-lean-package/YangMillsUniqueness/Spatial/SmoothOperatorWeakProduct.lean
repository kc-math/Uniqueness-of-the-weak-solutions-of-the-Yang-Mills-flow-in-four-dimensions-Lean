import YangMillsUniqueness.Spatial.LocalSmoothScalarMultiplier
import YangMillsUniqueness.Spatial.WeakGradientLinearCalculus
import YangMillsUniqueness.Geometry.FiniteOperatorCoordinates
import YangMillsUniqueness.Geometry.BundleFrameLpTransport

/-!
# The actual weak product rule for smooth operator fields

Finite rank-one expansion reduces the rule to the proved scalar-test
calculus. It applies on arbitrary finite-volume open domains, not only
balls, and assumes no smooth approximation on that domain.
-/

namespace YangMillsUniqueness.Spatial.SmoothOperatorWeakProduct
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment FiniteOperatorCoordinates
open scoped ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
variable {rank : ℕ} {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]
  (F : Domain → MatrixFiber rank →L[ℝ] MatrixFiber rank)

def derivative (x : Domain) (i : Fin 4) : MatrixFiber rank →L[ℝ] MatrixFiber rank :=
  fderiv ℝ F x (EuclideanSpace.single i 1)

omit [IsFiniteMeasure (domainMeasure U)] in
theorem entry_derivative {κ : Type*} [Fintype κ] (u : OrthonormalBasis κ ℝ (MatrixFiber rank))
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) {x : Domain} (hx : x ∈ U) (k : κ × κ) (i : Fin 4) :
    testDerivative (fun y => entryL u k (F y)) x i = entryL u k (derivative F x i) := by
  have h := (entryL u k).hasFDerivAt.comp x
    ((hF.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  exact congrArg (fun L => L (EuclideanSpace.single i 1)) h.fderiv

def productGradient (q : Domain → MatrixFiber rank) (D : Domain → CoefficientFiber rank) (x : Domain) : CoefficientFiber rank :=
  WithLp.toLp 2 (fun i => derivative F x i (q x) + F x (D x i))

theorem weakGradient (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    (hq : MemLp q 2 (domainMeasure U)) (hD : MemLp D 2 (domainMeasure U))
    (hw : WeakGradient U q D) :
    WeakGradient U (fun x => F x (q x)) (productGradient F q D) := by
  let u := stdOrthonormalBasis ℝ (MatrixFiber rank)
  let c := fun k x => entryL u k (F x)
  let v := fun k x => rankOne u k (q x)
  let E := fun k x => BundleFrameLpTransport.actionL (rankOne u k) (D x)
  have hc (k) : ContDiffOn ℝ (⊤ : ℕ∞) (c k) U := (entryL u k).contDiff.comp_contDiffOn hF
  have hv (k) : MemLp (v k) 2 (domainMeasure U) := (rankOne u k).comp_memLp' hq
  have hE (k) : MemLp (E k) 2 (domainMeasure U) := (BundleFrameLpTransport.actionL (rankOne u k)).comp_memLp' hD
  have hwk (k) : WeakGradient U (v k) (E k) := WeakGradientLinearCalculus.map (rankOne u k) hw
  have hs := WeakGradientLinearCalculus.sum Finset.univ
    (fun k x => c k x • v k x) (fun k => WeakCutoff.cutoffGradient (c k) (v k) (E k))
    (fun k _ => LocalSmoothScalarMultiplier.weakGradient_product hU (hc k) (hv k) (hE k) (hwk k))
  apply SmoothWeakGradient.weakGradient_congr hs
  · exact Eventually.of_forall fun x => expansion u (F x) (q x)
  · filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    apply PiLp.ext
    intro i
    simp only [PiLp.toLp_apply, WeakCutoff.cutoffGradient_apply, c, v, E,
      BundleFrameLpTransport.actionL_apply, entry_derivative F u hU hF hx,
      Finset.sum_add_distrib, productGradient, expansion u]

end
end YangMillsUniqueness.Spatial.SmoothOperatorWeakProduct
