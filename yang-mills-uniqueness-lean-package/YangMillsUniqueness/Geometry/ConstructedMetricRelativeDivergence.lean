import YangMillsUniqueness.Geometry.MetricCurvatureFlux
import YangMillsUniqueness.Geometry.MetricPatchSubdomain
import YangMillsUniqueness.Analysis.ConstructedCovariantCurvatureDifference
import YangMillsUniqueness.Analysis.ConstructedCurvatureTensorSkew

/-! The SAME first-connection curvature-difference flux divergence
is the difference of the two actual metric divergences minus the exact
connection perturbation acting on the second curvature. -/

namespace YangMillsUniqueness.Geometry.ConstructedMetricRelativeDivergence
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment HilbertCurvature
open Bundle Manifold ManifoldTangentMetric
open scoped Bundle ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A B : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F H : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W Z : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (U : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (V : ConstructedCoulombTemporal.Output G b r T ρ hT B H S₀ Z)
  (hU : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t))
  (hV : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (B t))
  (hr : 0<r)
local notation "μ" => domainMeasure (ball b r)


variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (parent : IntrinsicMetricPatch.Patch p) (hBU : ball b r⊆parent.U)
local notation "s" => MetricPatchSubdomain.patch parent isOpen_ball hBU
local notation "Fδ" => ConstructedCovariantCurvatureDifference.value U V
local notation "Cδ" => ConstructedCovariantCurvatureDifference.difference U V hU hV hr
local notation "Rδ" => ConstructedCovariantCurvatureDifference.relative U V hU hV hr
local notation "Eδ" => ConstructedCovariantCurvatureDifference.perturbation U V hV hr

def relative (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  MetricCurvatureFlux.divergence s (fun i j => Fδ i j t) (fun i j => Rδ i j t)

def error (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  MetricCurvatureFlux.divergence s (fun _ _ => (0 : Lp (MatrixFiber rank) 2 μ)) (fun i j => Eδ i j t)

def first (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  MetricCurvatureFlux.divergence s (fun i j => ConstructedCurvatureGradientFields.value U i j t)
    (fun i j => ConstructedCurvatureGradientFields.covariant U hU hr i j t)

def second (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  MetricCurvatureFlux.divergence s (fun i j => ConstructedCurvatureGradientFields.value V i j t)
    (fun i j => ConstructedCurvatureGradientFields.covariant V hV hr i j t)

theorem relative_eq (t : ℝ) : relative U V hU hV hr parent hBU t=
    first U hU hr parent hBU t-second V hV hr parent hBU t-error U V hV hr parent hBU t := by
  have hd := MetricCurvatureFlux.divergence_sub s
    (fun i j => ConstructedCurvatureGradientFields.value U i j t)
    (fun i j => ConstructedCurvatureGradientFields.value V i j t)
    (fun i j => ConstructedCurvatureGradientFields.covariant U hU hr i j t)
    (fun i j => ConstructedCurvatureGradientFields.covariant V hV hr i j t)
  change MetricCurvatureFlux.divergence s (fun i j => Fδ i j t) (fun i j => Cδ i j t)=
    first U hU hr parent hBU t-second V hV hr parent hBU t at hd
  have he := MetricCurvatureFlux.divergence_sub s (fun i j => Fδ i j t)
    (fun _ _ => (0 : Lp (MatrixFiber rank) 2 μ)) (fun i j => Cδ i j t) (fun i j => Eδ i j t)
  have hC : (fun i j => Cδ i j t-Eδ i j t)=(fun i j => Rδ i j t) := by
    funext i j
    rw [ConstructedCovariantCurvatureDifference.difference_eq]
    exact add_sub_cancel_right _ _
  simp only [sub_zero] at he
  rw [hC] at he
  exact he.trans (congrArg (fun D : Lp (CoefficientFiber rank) 2 μ => D-error U V hV hr parent hBU t) hd)

theorem norm_error_le (t : ℝ) : ‖error U V hV hr parent hBU t‖≤
    ∑ l : Fin 4,∑ j : Fin 4,∑ z : MetricCurvatureFlux.Pair,
      MetricCurvatureFluxCoefficients.bound (V := MatrixFiber rank) s z.1 z.2 j l*
        ‖CompactScalarGradient.project (s).window j (Eδ z.1 z.2 t)‖ := by
  exact (MetricCurvatureFlux.norm_divergence_le s
    (fun _ _ => (0 : Lp (MatrixFiber rank) 2 μ)) (fun i j => Eδ i j t)).trans_eq
      (by simp only [norm_zero,mul_zero,zero_add])

end
end YangMillsUniqueness.Geometry.ConstructedMetricRelativeDivergence
