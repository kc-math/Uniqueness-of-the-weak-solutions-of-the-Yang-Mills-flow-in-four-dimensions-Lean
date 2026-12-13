import YangMillsUniqueness.Analysis.ConstructedCurvatureLieFields
import YangMillsUniqueness.Gauge.NodeSmoothOrbitCovariantBianchi

/-! The same constructed L2 coordinate covariant curvature derivatives
satisfy Bianchi as an actual almost-everywhere coefficient equality.
Their unique identification with the genuine smooth source derivatives
transfers the pointwise source equation. Zero extension retains it at
all other times. -/

namespace YangMillsUniqueness.ConstructedCovariantCurvatureBianchi
noncomputable section
open MeasureTheory Geometry Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t)) (hr : 0<r)
local notation "μ" => domainMeasure (ball b r)

theorem cyclic_at {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4) : ∀ᵐ x ∂μ,
    ConstructedCurvatureGradientFields.covariant O hpositive hr j k t x i+
    ConstructedCurvatureGradientFields.covariant O hpositive hr k i t x j+
    ConstructedCurvatureGradientFields.covariant O hpositive hr i j t x k=0 := by
  obtain ⟨R,B,hB,_hLie,hImage⟩ := ConstructedPositiveCurvatureRegularity.node_has_representative O hpositive ht
  have he := NodeSmoothOrbitCovariantBianchi.cyclic (O.node (projIcc 0 T hT.le t)) R B hB i j k
  rw [←ConstructedCurvatureGradientFields.covariant_eq_source O hpositive hr ht j k R B hB hImage,
    ←ConstructedCurvatureGradientFields.covariant_eq_source O hpositive hr ht k i R B hB hImage,
    ←ConstructedCurvatureGradientFields.covariant_eq_source O hpositive hr ht i j R B hB hImage] at he
  exact he

theorem cyclic (t : ℝ) (i j k : Fin 4) : ∀ᵐ x ∂μ,
    ConstructedCurvatureGradientFields.covariant O hpositive hr j k t x i+
    ConstructedCurvatureGradientFields.covariant O hpositive hr k i t x j+
    ConstructedCurvatureGradientFields.covariant O hpositive hr i j t x k=0 := by
  by_cases ht : t∈Ioc 0 T
  · exact cyclic_at O hpositive hr ht i j k
  · rw [ConstructedCurvatureGradientFields.covariant_zero O hpositive hr ht,
      ConstructedCurvatureGradientFields.covariant_zero O hpositive hr ht,
      ConstructedCurvatureGradientFields.covariant_zero O hpositive hr ht]
    filter_upwards [Lp.coeFn_zero (CoefficientFiber rank) 2 μ] with x hx
    simp only [hx,Pi.zero_apply,PiLp.zero_apply,add_zero]

theorem cyclic_all (t : ℝ) : ∀ᵐ x ∂μ,∀ i j k,
    ConstructedCurvatureGradientFields.covariant O hpositive hr j k t x i+
    ConstructedCurvatureGradientFields.covariant O hpositive hr k i t x j+
    ConstructedCurvatureGradientFields.covariant O hpositive hr i j t x k=0 :=
  ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun k => cyclic O hpositive hr t i j k)))

end
end YangMillsUniqueness.ConstructedCovariantCurvatureBianchi
