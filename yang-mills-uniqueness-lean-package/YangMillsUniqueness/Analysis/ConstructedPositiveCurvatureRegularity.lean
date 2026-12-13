import YangMillsUniqueness.Gauge.NodeSmoothOrbitCurvatureRegularity
import YangMillsUniqueness.Analysis.ConstructedCurvatureTestTimePrimitive
import YangMillsUniqueness.Analysis.StaticIntervalCoulombSources
import YangMillsUniqueness.Gauge.TensorCurvatureLimit

/-! Every positive-time curvature component of the same constructed
temporal output has an actual L2 spatial weak gradient and an L4 value.
These are derived from the retained positive-time proper smooth orbit.
The actual curvature path and its component paths are strongly L2
continuous. No regularity is asserted at the initial curvature trace. -/

namespace YangMillsUniqueness.ConstructedPositiveCurvatureRegularity
noncomputable section
open MeasureTheory Geometry Spatial Gauge Set Metric Filter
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

def component (i j : Fin 4) (t : ℝ) : Lp (MatrixFiber rank) 2 μ :=
  NodeSmoothOrbitCurvatureRegularity.component (O.node (projIcc 0 T hT.le t)) i j

theorem component_ae (i j : Fin 4) (t : ℝ) : component O i j t
    =ᵐ[μ] fun x => (O.node (projIcc 0 T hT.le t)).connection.curvature x i j :=
  NodeSmoothOrbitCurvatureRegularity.component_ae _ _ _

theorem continuous_curvature : Continuous (ConstructedCurvatureTestTimePrimitive.curvature O) := by
  have hg : Continuous (fun t : ℝ => (O.node (projIcc 0 T hT.le t)).orthogonal) :=
    CoulombPathTimeFields.continuous_orthogonal O.intervalPath
  have hF := F.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := T) (h := hT.le))
  have hc := (TensorCurvatureLimit.continuous_conjugate (rank := rank) («μ» := domainMeasure (ball b r))).comp (hg.prodMk hF)
  exact hc.congr (fun t => (O.curvature (projIcc 0 T hT.le t)).symm)

theorem component_continuous (i j : Fin 4) : Continuous (component O i j) :=
  (CurvatureScalarTestForms.tensorCoefficient b r i j).continuous.comp (continuous_curvature O)

variable (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
  StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t))

include hpositive in
theorem node_has_representative {t : ℝ} (ht : t∈Ioc 0 T) :
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
      (O.node (projIcc 0 T hT.le t)).physical := by
  have hp : 0<((projIcc 0 T hT.le t : Icc (0 : ℝ) T) : ℝ) := by
    rw [projIcc_of_mem hT.le ⟨ht.1.le,ht.2⟩]
    exact ht.1
  have he := hpositive (projIcc 0 T hT.le t) hp
  rwa [←O.physical (projIcc 0 T hT.le t)] at he

include hpositive in
theorem exists_gradient (hr : 0<r) {t : ℝ} (ht : t∈Ioc 0 T) (i j : Fin 4) :
    ∃ E : Lp (CoefficientFiber rank) 2 μ,WeakGradient (ball b r) (component O i j t) E := by
  obtain ⟨R,B,hB,_hLie,hImage⟩ := node_has_representative O hpositive ht
  obtain ⟨E,hw,_he⟩ := NodeSmoothOrbitCurvatureRegularity.exists_gradient
    (O.node (projIcc 0 T hT.le t)) R B hB hImage hr i j
  exact ⟨E,hw⟩

include hpositive in
theorem exists_covariant_gradient (hr : 0<r) {t : ℝ} (ht : t∈Ioc 0 T) (i j : Fin 4) :
    ∃ C : Lp (CoefficientFiber rank) 2 μ,WeakCovariantGauge.HasCovariantGradient (ball b r)
      (O.node (projIcc 0 T hT.le t)).connection.two (component O i j t) C := by
  obtain ⟨R,B,hB,_hLie,hImage⟩ := node_has_representative O hpositive ht
  refine ⟨NodeSmoothOrbitCurvatureRegularity.covariant (O.node (projIcc 0 T hT.le t)) R B hB i j,?_⟩
  exact (NodeSmoothOrbitCurvatureRegularity.hasCovariantGradient
    (O.node (projIcc 0 T hT.le t)) R B hB hImage hr i j).congr
      (EventuallyEq.refl _ _) (component_ae O i j t).symm (EventuallyEq.refl _ _)

include hpositive in
theorem component_memLp_four (hr : 0<r) {t : ℝ} (ht : t∈Ioc 0 T) (i j : Fin 4) :
    MemLp (component O i j t) 4 μ := by
  obtain ⟨E,hw⟩ := exists_gradient O hpositive hr ht i j
  exact WeakBallCritical.memLp_four b hr _ E hw

theorem gradient_unique {t : ℝ} (i j : Fin 4) (E D : Lp (CoefficientFiber rank) 2 μ)
    (hE : WeakGradient (ball b r) (component O i j t) E)
    (hD : WeakGradient (ball b r) (component O i j t) D) : E=D :=
  LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball _ _ _ hE hD

end
end YangMillsUniqueness.ConstructedPositiveCurvatureRegularity
