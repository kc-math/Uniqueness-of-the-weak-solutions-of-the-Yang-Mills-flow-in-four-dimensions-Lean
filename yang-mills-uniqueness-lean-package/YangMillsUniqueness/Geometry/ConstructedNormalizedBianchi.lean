import YangMillsUniqueness.Spatial.H1WeakBianchi
import YangMillsUniqueness.Spatial.CovariantBianchiFromWeak
import YangMillsUniqueness.Geometry.ConstructedNormalizedCompactHodge

/-! The SAME normalized curvature satisfies actual distributional and
L2 covariant Bianchi. The pulled connection's genuine H1 rows and its
actual weak curvature prove distributional Bianchi. The fundamental
lemma identifies the SAME actual L2 covariant cyclic derivative. The
cutoff product retains exactly dchi wedge F. -/

namespace YangMillsUniqueness.Geometry.ConstructedNormalizedBianchi
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric SmoothChartTwoFormH1
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {rank : ℕ} {p q : M} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t))
  (hr : 0<r) (d : NormalizedChartTransitionWindow.Data p q b r)
local notation "w" => NormalizedChartTransitionWindow.window d
local notation "hw" => NormalizedChartTransitionWindow.window_image d
local instance finite_window : IsFiniteMeasure (domainMeasure (NormalizedChartTransitionWindow.window d).U) := (w).toWindow.source_finite

def connectionRows (t : ℝ) : WeakNormalBallTrace.Values (rank := rank) (0 : Domain) d.radius := fun i =>
  WeakSobolevClosed.coefficientProjection (w).U i (ConstructedNormalizedCovariantFlux.connection O d t)

def connectionGradients (t : ℝ) : WeakNormalBallTrace.Gradients (rank := rank) (0 : Domain) d.radius := fun i =>
  C2ChartOneForm.row (w).sourceMeasure i (ConstructedConnectionC2Chart.gradient w hw O (projIcc 0 T hT.le t))

theorem connection_ae_rows (t : ℝ) : ConstructedNormalizedCovariantFlux.connection O d t =ᵐ[(w).sourceMeasure]
    WeakNormalBallTrace.coefficientField (connectionRows O d t) := by
  filter_upwards [ae_all_iff.mpr (fun i => WeakSobolevClosed.coefficientProjection_ae (w).U i
    (ConstructedNormalizedCovariantFlux.connection O d t))] with x he
  apply PiLp.ext
  intro i
  exact (he i).symm

include hr in
theorem connection_weakGradient (t : ℝ) (i : Fin 4) : WeakGradient (w).U (connectionRows O d t i) (connectionGradients O d t i) :=
  ConstructedConnectionC2Chart.weakGradient w hw O hr (projIcc 0 T hT.le t) i

include hr in
theorem weakBianchi_at {t : ℝ} (ht : t∈Ioc 0 T) : WeakBianchi.Holds (w).U (ConstructedNormalizedCovariantFlux.connection O d t)
    (SmoothChartTwoFormCompatibility.tensor (w).U 2 (ConstructedNormalizedCurvatureFlux.curvature O d t)) :=
  H1WeakBianchi.of_weak_curvature (0 : Domain) d.positive (connectionRows O d t) (connectionGradients O d t)
    (connection_weakGradient O hr d t) (ConstructedNormalizedCovariantFlux.connection O d t)
    (SmoothChartTwoFormCompatibility.tensor (w).U 2 (ConstructedNormalizedCurvatureFlux.curvature O d t))
    (connection_ae_rows O d t) (NormalizedChartTransitionWindow.curvature_of_same_connection d O hr ht)

theorem cyclic_at {t : ℝ} (ht : t∈Ioc 0 T) : ∀ᵐ x ∂(w).sourceMeasure,∀ i j k,
    ConstructedNormalizedCovariantFlux.covariant O hpositive hr d t j k x i+
      ConstructedNormalizedCovariantFlux.covariant O hpositive hr d t k i x j+
      ConstructedNormalizedCovariantFlux.covariant O hpositive hr d t i j x k=0 :=
  CovariantBianchiFromWeak.cyclic_all (w).open_patch (ConstructedNormalizedCovariantFlux.connection O d t)
    (ConstructedNormalizedCurvatureFlux.curvature O d t) (ConstructedNormalizedCurvatureFlux.curvatureGradient O hpositive hr d t)
    (ConstructedNormalizedCovariantFlux.covariant O hpositive hr d t) (NormalizedChartTransitionWindow.curvature_weakGradient d O hpositive hr t)
    (ConstructedNormalizedCovariantFlux.covariant_ae O hpositive hr d t) (weakBianchi_at O hr d ht)

variable {χ : Domain → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hsχ : HasCompactSupport χ)
  (hχU : tsupport χ⊆(NormalizedChartTransitionWindow.window d).U)
  (hχbound : ∀ x∈(NormalizedChartTransitionWindow.window d).U,‖χ x‖≤1)
  {L : ℝ} (hL : 0≤L) (hdχ : ∀ x∈(NormalizedChartTransitionWindow.window d).U,‖WeakCutoff.scalarGradient χ x‖≤L)

theorem cutoff_cyclic_at {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4) : ∀ᵐ x ∂volume,
    ConstructedNormalizedCompactHodge.covariant O hpositive hr d hχ hsχ hχU hχbound hL hdχ t i j x k+
      ConstructedNormalizedCompactHodge.covariant O hpositive hr d hχ hsχ hχU hχbound hL hdχ t j k x i+
      ConstructedNormalizedCompactHodge.covariant O hpositive hr d hχ hsχ hχU hχbound hL hdχ t k i x j=
    testDerivative χ x k • ConstructedNormalizedCurvatureFlux.curvature O d t i j x+
      testDerivative χ x i • ConstructedNormalizedCurvatureFlux.curvature O d t j k x+
      testDerivative χ x j • ConstructedNormalizedCurvatureFlux.curvature O d t k i x := by
  have hb := (ae_restrict_iff' (w).open_patch.measurableSet).mp (cyclic_at O hpositive hr d ht)
  filter_upwards [CompactCovariantTwoForm.cyclic_ae (w).open_patch.measurableSet hχ hsχ hχU hχbound hL hdχ
      (ConstructedNormalizedCurvatureFlux.curvature O d t) (ConstructedNormalizedCurvatureFlux.curvatureGradient O hpositive hr d t)
      (NormalizedChartTransitionWindow.curvature_weakGradient d O hpositive hr t) (ConstructedNormalizedCompactHodge.connectionFour O d t)
      (ConstructedNormalizedCovariantFlux.covariant O hpositive hr d t) (ConstructedNormalizedCompactHodge.covariant_ae_four O hpositive hr d t) i j k,
    hb] with x he hb
  change ConstructedNormalizedCompactHodge.covariant O hpositive hr d hχ hsχ hχU hχbound hL hdχ t i j x k+
    ConstructedNormalizedCompactHodge.covariant O hpositive hr d hχ hsχ hχU hχbound hL hdχ t j k x i+
    ConstructedNormalizedCompactHodge.covariant O hpositive hr d hχ hsχ hχU hχbound hL hdχ t k i x j=_ at he
  rw [he]
  by_cases hx : x∈(w).U
  · have hz : ConstructedNormalizedCovariantFlux.covariant O hpositive hr d t i j x k+
        ConstructedNormalizedCovariantFlux.covariant O hpositive hr d t j k x i+
        ConstructedNormalizedCovariantFlux.covariant O hpositive hr d t k i x j=0 := by
      calc
        _ = ConstructedNormalizedCovariantFlux.covariant O hpositive hr d t j k x i+
            ConstructedNormalizedCovariantFlux.covariant O hpositive hr d t k i x j+
            ConstructedNormalizedCovariantFlux.covariant O hpositive hr d t i j x k := by abel
        _ = 0 := hb hx i j k
    rw [hz,smul_zero,zero_add]
  · rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hχU ht)),zero_smul,zero_add]

end
end YangMillsUniqueness.Geometry.ConstructedNormalizedBianchi
