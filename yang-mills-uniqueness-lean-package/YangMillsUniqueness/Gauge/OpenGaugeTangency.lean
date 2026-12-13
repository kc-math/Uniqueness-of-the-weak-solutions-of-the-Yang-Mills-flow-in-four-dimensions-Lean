import YangMillsUniqueness.Spatial.WeakClosedGroupTangent
import YangMillsUniqueness.Spatial.WeakGradientOpenLocalization
import YangMillsUniqueness.Spatial.OpenDomainAE
import YangMillsUniqueness.Gauge.WeakMaurerCartan

/-! Proper-group tangency and differentiated orthogonality for actual
W1,2 gauges on arbitrary open domains. The ball theorem is restricted
to a countable open subcover and its representatives are identified.
No tangency premise or additional derivative regularity is supplied. -/

namespace YangMillsUniqueness.Gauge.OpenGaugeTangency
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain}

theorem logarithmicDerivative_mem_lie (G : ClosedMatrixGroup rank) (hU : IsOpen U)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : WeakGradient U S D) (hG : ∀ᵐ x ∂domainMeasure U, S x ∈ G.carrier) :
    ∀ᵐ x ∂domainMeasure U, ∀ i, MatrixFiber.transpose (S x)*D x i ∈ G.lie := by
  apply OpenDomainAE.of_open_neighborhoods volume
  intro x hx
  obtain ⟨r,hr,hBU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  refine ⟨ball x r,isOpen_ball,mem_ball_self hr,?_⟩
  have hμ : domainMeasure (ball x r) ≤ domainMeasure U := Measure.restrict_mono hBU le_rfl
  have hq := (Lp.memLp S).mono_measure hμ
  have hd := (Lp.memLp D).mono_measure hμ
  let Sv := hq.toLp S
  let Dv := hd.toLp D
  have hwv : WeakGradient (ball x r) Sv Dv :=
    SmoothWeakGradient.weakGradient_congr (WeakGradientOpenLocalization.restrict hw hBU)
      hq.coeFn_toLp.symm hd.coeFn_toLp.symm
  have hGv : ∀ᵐ y ∂domainMeasure (ball x r), Sv y ∈ G.carrier := by
    filter_upwards [hq.coeFn_toLp,hG.filter_mono (ae_mono hμ)] with y he hg
    change Sv y=S y at he
    rwa [he]
  filter_upwards [WeakClosedGroupTangent.logarithmicDerivative_mem_lie G hr Sv Dv hwv hGv,
    hq.coeFn_toLp,hd.coeFn_toLp] with y ht hs hd
  change Sv y=S y at hs
  change Dv y=D y at hd
  simpa only [hs,hd] using ht

theorem logarithmicDerivative_skew (hU : IsOpen U)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : WeakGradient U S D) (hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1) :
    ∀ᵐ x ∂domainMeasure U, ∀ i,
      MatrixFiber.transpose (MatrixFiber.transpose (S x)*D x i)=-(MatrixFiber.transpose (S x)*D x i) :=
  (logarithmicDerivative_mem_lie (ClosedMatrixGroup.fullOrthogonal rank) hU S D hw hS).mono
    (fun _ hx i => (ClosedMatrixGroup.fullOrthogonal rank).lie_skew (hx i))

theorem inverse_direction (hU : IsOpen U)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : WeakGradient U S D) (hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1) :
    ∀ᵐ x ∂domainMeasure U, ∀ i,
      MatrixFiber.transpose (D x i)=-(MatrixFiber.transpose (S x)*D x i*MatrixFiber.transpose (S x)) := by
  filter_upwards [logarithmicDerivative_skew hU S D hw hS,hS] with x ht hs
  intro i
  exact WeakMaurerCartan.transpose_direction_eq (S x) (D x i) hs (ht i)

end
end YangMillsUniqueness.Gauge.OpenGaugeTangency
