import YangMillsUniqueness.Geometry.IntrinsicFourTensorChartTransport
import YangMillsUniqueness.Geometry.IntrinsicNodeSourceIndependence
import YangMillsUniqueness.Analysis.ConstructedHigherCurvatureMeasurability

/-! Strongly measurable canonical intrinsic curvature derivatives, matched
to the SAME actual firstMetric/secondMetric for every genuine source. -/
namespace YangMillsUniqueness.Geometry.IntrinsicCurvatureTimeFields
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric
open NodeIntrinsicCurvatureDerivative IntrinsicFourTensorChartTransport
open scoped Bundle ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)
  {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (hBU : ball b r⊆s.U) (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t))
  (hr : 0<r)
local notation "μ" => domainMeasure (ball b r)
local notation "F₀" => ConstructedCurvatureGradientFields.value O

theorem gammaMultiply_stronglyMeasurable {J : Type*} [MeasurableSpace J]
    (q : J → Lp (MatrixFiber rank) 2 μ) (hq : StronglyMeasurable q) (l i j : Fin 4) :
    StronglyMeasurable (fun t => gammaMultiply s hBU 2 l i j (q t)) :=
  (CompactScalarGradient.multiply (MetricPatchSubdomain.patch s isOpen_ball hBU).window
    (fun x => MetricChristoffelCurvature.christoffel (metric p) x l i j)
      (gamma_smooth (p := p) l i j).continuousOn 2).continuous.comp_stronglyMeasurable hq

def first (i j k : Fin 4) (t : ℝ) : Lp (MatrixFiber rank) 2 μ :=
  NodeHigherCovariantCurvatureRegularity.component k (ConstructedCurvatureGradientFields.covariant O hpositive hr i j t)-
    (∑ l : Fin 4,gammaMultiply s hBU 2 l k i (F₀ l j t))-
    ∑ l : Fin 4,gammaMultiply s hBU 2 l k j (F₀ i l t)

theorem first_stronglyMeasurable (i j k : Fin 4) : StronglyMeasurable (first s hBU O hpositive hr i j k) :=
  ((ConstructedHigherCurvatureMeasurability.component_stronglyMeasurable O hpositive hr i j k).sub
    (Finset.stronglyMeasurable_fun_sum Finset.univ (fun (l : Fin 4) _ =>
      gammaMultiply_stronglyMeasurable s hBU _ (ConstructedCurvatureGradientFields.value_stronglyMeasurable O l j) l k i))).sub
    (Finset.stronglyMeasurable_fun_sum Finset.univ (fun (l : Fin 4) _ =>
      gammaMultiply_stronglyMeasurable s hBU _ (ConstructedCurvatureGradientFields.value_stronglyMeasurable O i l) l k j))

theorem first_at {t : ℝ} (ht : t∈Ioc 0 T) (Q : NodeSource (O.node (projIcc 0 T hT.le t))) (i j k : Fin 4) :
    first s hBU O hpositive hr i j k t=firstMetric s hBU (O.node (projIcc 0 T hT.le t)) Q.gauge Q.image Q.smooth i j k := by
  unfold first firstMetric NodeHigherCovariantCurvatureRegularity.first
  rw [ConstructedCurvatureGradientFields.covariant_eq_source O hpositive hr ht i j Q.gauge Q.image Q.smooth Q.equation]
  simp only [ConstructedCurvatureGradientFields.value_at O ht,ConstructedPositiveCurvatureRegularity.component]

theorem first_zero {t : ℝ} (ht : t∉Ioc 0 T) (i j k : Fin 4) : first s hBU O hpositive hr i j k t=0 := by
  simp only [first,ConstructedCurvatureGradientFields.covariant_zero O hpositive hr ht,
    NodeHigherCovariantCurvatureRegularity.component,ConstructedCurvatureGradientFields.value_zero O ht,
    gammaMultiply,map_zero,Finset.sum_const_zero,sub_zero]

def chosen (t : ℝ) (ht : t∈Ioc 0 T) : NodeSource (O.node (projIcc 0 T hT.le t)) :=
  nodeSource O hpositive (projIcc 0 T hT.le t) (by simpa only [projIcc_of_mem hT.le ⟨ht.1.le,ht.2⟩] using ht.1)

def gradient (i j k : Fin 4) (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  if ht : t∈Ioc 0 T then firstGradient s hBU (O.node (projIcc 0 T hT.le t))
    (chosen O hpositive t ht).gauge (chosen O hpositive t ht).image (chosen O hpositive t ht).smooth
    (chosen O hpositive t ht).equation hr i j k else 0

theorem gradient_weak (i j k : Fin 4) (t : ℝ) :
    WeakGradient (ball b r) (first s hBU O hpositive hr i j k t) (gradient s hBU O hpositive hr i j k t) := by
  by_cases ht : t∈Ioc 0 T
  · rw [gradient,dite_eq_left ht,first_at s hBU O hpositive hr ht (chosen O hpositive t ht)]
    exact firstGradient_weak s hBU _ _ _ _ (chosen O hpositive t ht).equation hr i j k
  · rw [first_zero s hBU O hpositive hr ht,gradient,dite_eq_right ht]
    exact ConstructedCurvatureGradientFields.weak_gradient_zero

theorem gradient_stronglyMeasurable (i j k : Fin 4) : StronglyMeasurable (gradient s hBU O hpositive hr i j k) :=
  UnboundedSpatialGradientMeasurability.stronglyMeasurable_gradient isOpen_ball _
    (first_stronglyMeasurable s hBU O hpositive hr i j k) _ (gradient_weak s hBU O hpositive hr i j k)

theorem gradient_at {t : ℝ} (ht : t∈Ioc 0 T) (Q : NodeSource (O.node (projIcc 0 T hT.le t))) (i j k : Fin 4) :
    gradient s hBU O hpositive hr i j k t=firstGradient s hBU (O.node (projIcc 0 T hT.le t))
      Q.gauge Q.image Q.smooth Q.equation hr i j k := by
  exact LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball _ _ _
    (gradient_weak s hBU O hpositive hr i j k t)
    (by rw [first_at s hBU O hpositive hr ht Q];exact firstGradient_weak s hBU _ _ _ _ Q.equation hr i j k)

theorem gradient_zero {t : ℝ} (ht : t∉Ioc 0 T) (i j k : Fin 4) : gradient s hBU O hpositive hr i j k t=0 :=
  dite_eq_right ht

def critical (i j k : Fin 4) : ℝ → Lp (MatrixFiber rank) 4 μ :=
  SpatialCriticalPathMeasurability.four b hr (first s hBU O hpositive hr i j k)
    (gradient s hBU O hpositive hr i j k) (gradient_weak s hBU O hpositive hr i j k)

theorem critical_stronglyMeasurable (i j k : Fin 4) : StronglyMeasurable (critical s hBU O hpositive hr i j k) :=
  SpatialCriticalPathMeasurability.four_stronglyMeasurable b hr _ _ _
    (first_stronglyMeasurable s hBU O hpositive hr i j k) (gradient_stronglyMeasurable s hBU O hpositive hr i j k)

theorem critical_at {t : ℝ} (ht : t∈Ioc 0 T) (Q : NodeSource (O.node (projIcc 0 T hT.le t))) (i j k : Fin 4) :
    critical s hBU O hpositive hr i j k t=firstMetricFour s hBU (O.node (projIcc 0 T hT.le t))
      Q.gauge Q.image Q.smooth Q.equation hr i j k := by
  apply Lp.ext
  have he := SpatialCriticalPathMeasurability.four_ae b hr (first s hBU O hpositive hr i j k)
    (gradient s hBU O hpositive hr i j k) (gradient_weak s hBU O hpositive hr i j k) t
  rw [first_at s hBU O hpositive hr ht Q] at he
  exact he.trans (firstMetricFour_ae s hBU _ _ _ _ Q.equation hr i j k).symm

theorem critical_zero {t : ℝ} (ht : t∉Ioc 0 T) (i j k : Fin 4) : critical s hBU O hpositive hr i j k t=0 := by
  apply Lp.ext
  have he := SpatialCriticalPathMeasurability.four_ae b hr (first s hBU O hpositive hr i j k)
    (gradient s hBU O hpositive hr i j k) (gradient_weak s hBU O hpositive hr i j k) t
  rwa [first_zero s hBU O hpositive hr ht] at he

def correction (i j k : Fin 4) (t : ℝ) : Lp (CoefficientFiber rank) 2 μ := HilbertArrayLp.assemble μ 2
  (fun n : Fin 4 => (∑ l : Fin 4,gammaMultiply s hBU 2 l n k (first s hBU O hpositive hr i j l t))+
    (∑ l : Fin 4,gammaMultiply s hBU 2 l n i (first s hBU O hpositive hr l j k t))+
    ∑ l : Fin 4,gammaMultiply s hBU 2 l n j (first s hBU O hpositive hr i l k t))

theorem correction_stronglyMeasurable (i j k : Fin 4) : StronglyMeasurable (correction s hBU O hpositive hr i j k) := by
  apply CompactScalarGradient.stronglyMeasurable_assemble
  intro n
  apply StronglyMeasurable.add
  · apply StronglyMeasurable.add
    · exact Finset.stronglyMeasurable_fun_sum Finset.univ (fun (l : Fin 4) _ =>
        gammaMultiply_stronglyMeasurable s hBU _ (first_stronglyMeasurable s hBU O hpositive hr i j l) l n k)
    · exact Finset.stronglyMeasurable_fun_sum Finset.univ (fun (l : Fin 4) _ =>
        gammaMultiply_stronglyMeasurable s hBU _ (first_stronglyMeasurable s hBU O hpositive hr l j k) l n i)
  · exact Finset.stronglyMeasurable_fun_sum Finset.univ (fun (l : Fin 4) _ =>
      gammaMultiply_stronglyMeasurable s hBU _ (first_stronglyMeasurable s hBU O hpositive hr i l k) l n j)

theorem correction_at {t : ℝ} (ht : t∈Ioc 0 T) (Q : NodeSource (O.node (projIcc 0 T hT.le t))) (i j k : Fin 4) :
    correction s hBU O hpositive hr i j k t=secondCorrection s hBU (O.node (projIcc 0 T hT.le t))
      Q.gauge Q.image Q.smooth i j k := by
  unfold correction secondCorrection
  simp_rw [first_at s hBU O hpositive hr ht Q]

theorem correction_zero {t : ℝ} (ht : t∉Ioc 0 T) (i j k : Fin 4) : correction s hBU O hpositive hr i j k t=0 := by
  simp only [correction,first_zero s hBU O hpositive hr ht,gammaMultiply,map_zero,Finset.sum_const_zero,add_zero,
    HilbertArrayLp.assemble_eq_sum]

def second (i j k : Fin 4) (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  gradient s hBU O hpositive hr i j k t+WeakNeumannSolver.bracketL μ
    (O.node (projIcc 0 T hT.le t)).connection.four (critical s hBU O hpositive hr i j k t)-
    correction s hBU O hpositive hr i j k t

theorem second_stronglyMeasurable (i j k : Fin 4) : StronglyMeasurable (second s hBU O hpositive hr i j k) := by
  have ha := (O.four_continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := T) (h := hT.le))).stronglyMeasurable
  exact ((gradient_stronglyMeasurable s hBU O hpositive hr i j k).add
    (SpatialCriticalPathMeasurability.stronglyMeasurable_bilinear (WeakNeumannSolver.bracketL μ) ha
      (critical_stronglyMeasurable s hBU O hpositive hr i j k))).sub
    (correction_stronglyMeasurable s hBU O hpositive hr i j k)

theorem second_at {t : ℝ} (ht : t∈Ioc 0 T) (Q : NodeSource (O.node (projIcc 0 T hT.le t))) (i j k : Fin 4) :
    second s hBU O hpositive hr i j k t=secondMetric s hBU (O.node (projIcc 0 T hT.le t))
      Q.gauge Q.image Q.smooth i j k := by
  unfold second
  rw [gradient_at s hBU O hpositive hr ht Q,critical_at s hBU O hpositive hr ht Q,correction_at s hBU O hpositive hr ht Q]
  simp only [firstGradient,sub_add_cancel,secondMetric]

theorem second_zero {t : ℝ} (ht : t∉Ioc 0 T) (i j k : Fin 4) : second s hBU O hpositive hr i j k t=0 := by
  simp only [second,gradient_zero s hBU O hpositive hr ht,critical_zero s hBU O hpositive hr ht,
    correction_zero s hBU O hpositive hr ht,map_zero,add_zero,sub_zero]

end
end YangMillsUniqueness.Geometry.IntrinsicCurvatureTimeFields
