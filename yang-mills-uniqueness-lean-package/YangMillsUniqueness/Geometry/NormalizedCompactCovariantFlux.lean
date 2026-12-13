import YangMillsUniqueness.Geometry.NormalizedMetricFluxDivergence
import YangMillsUniqueness.Geometry.NormalizedSmoothTwoFormFlux
import YangMillsUniqueness.Spatial.CompactCovariantTwoForm
import YangMillsUniqueness.Spatial.GlobalSmoothTwoFormFluxRepresentative

/-! The actual smooth-extension metric flux of a genuine compact
curvature product. Its covariant divergence is exactly chi times the
actual normalized divergence plus dchi contracted with the SAME flux.
All differentiated metric coefficients are kept and identified on the
actual cutoff support. No divergence product rule is assumed. -/

namespace YangMillsUniqueness.Geometry.NormalizedCompactCovariantFlux
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment ManifoldTangentMetric SmoothChartTwoFormH1
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem point_product (β dβ : Fin 4 → Pair → ℝ) (F : Pair → MatrixFiber rank)
    (C : Pair → Fin 4 → MatrixFiber rank) (χ : ℝ) (dχ : Fin 4 → ℝ) :
    (∑ j : Fin 4,∑ z : Pair,(dβ j z • (χ • F z)+β j z • (dχ j • F z+χ • C z j)))=
      χ • (∑ j : Fin 4,∑ z : Pair,(dβ j z • F z+β j z • C z j))+
        ∑ j : Fin 4,dχ j • (∑ z : Pair,β j z • F z) := by
  calc
    _ = ∑ j : Fin 4,(χ • (∑ z : Pair,(dβ j z • F z+β j z • C z j))+
        dχ j • (∑ z : Pair,β j z • F z)) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.smul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      simp only [smul_add,smul_smul]
      rw [mul_comm (dβ j z) χ,mul_comm (β j z) χ,mul_comm (β j z) (dχ j)]
      abel
    _ = _ := by simp only [Finset.sum_add_distrib,Finset.smul_sum,smul_add]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p q : M} {b : Domain} {r δ : ℝ} (d : NormalizedChartTransitionWindow.Data p q b r)
  (s : NormalizedTwoFormFluxSmallness.SmallBall q δ)
local notation "w" => NormalizedChartTransitionWindow.window d
local instance finite_window : IsFiniteMeasure (domainMeasure (NormalizedChartTransitionWindow.window d).U) := (w).toWindow.source_finite

variable {χ : Domain → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hsχ : HasCompactSupport χ)
  (hχU : tsupport χ⊆(NormalizedChartTransitionWindow.window d).U)
  (hχbound : ∀ x∈(NormalizedChartTransitionWindow.window d).U,‖χ x‖≤1)
  {L : ℝ} (hL : 0≤L) (hdχ : ∀ x∈(NormalizedChartTransitionWindow.window d).U,‖WeakCutoff.scalarGradient χ x‖≤L)
  (F : Fields rank 2 (NormalizedChartTransitionWindow.window d).U)
  (D : Gradients rank (NormalizedChartTransitionWindow.window d).U)
  (hw : ∀ i k,WeakGradient (NormalizedChartTransitionWindow.window d).U (F i k) (D i k))
  (a : Lp (CoefficientFiber rank) 4 (NormalizedChartTransitionWindow.window d).sourceMeasure)

def cutoffValue : GlobalH1TwoFormHodge.Values rank :=
  CompactTwoFormHodge.value (w).open_patch.measurableSet hχ hχU hχbound F

def cutoffGradient : GlobalH1TwoFormHodge.Gradients rank :=
  CompactTwoFormHodge.gradient (w).open_patch.measurableSet hχ hχU hχbound hL hdχ F D

def cutoffCovariant : GlobalH1TwoFormHodge.Gradients rank :=
  CompactCovariantTwoForm.covariant (w).open_patch.measurableSet hχ hsχ hχU hχbound hL hdχ F D hw a

def divergence (l : Fin 4) : Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  GlobalSmoothTwoFormFlux.divergence (NormalizedSmoothTwoFormFlux.productData s)
    (cutoffValue d hχ hχU hχbound F) (cutoffCovariant d hχ hsχ hχU hχbound hL hdχ F D hw a) l

theorem local_divergence_ae (C : Gradients rank (NormalizedChartTransitionWindow.window d).U) (l : Fin 4) :
    NormalizedMetricFluxDivergence.component d F C l =ᵐ[(w).sourceMeasure] fun x =>
      ∑ j : Fin 4,∑ z : Pair,
        (testDerivative (NormalizedTwoFormFluxSmallness.coefficient q z.1 z.2 j l) x j • F z.1 z.2 x+
          NormalizedTwoFormFluxSmallness.coefficient q z.1 z.2 j l x • C z.1 z.2 x j) := by
  filter_upwards [NormalizedMetricFluxDivergence.component_ae d F C l,
    ae_all_iff.mpr (fun j => NormalizedWindowTwoFormFlux.gradient_ae d F C j l)] with x he hg
  rw [he]
  exact Finset.sum_congr rfl (fun j _ => by rw [hg j])

theorem divergence_ae (C : Gradients rank (NormalizedChartTransitionWindow.window d).U)
    (hC : ∀ i k,C i k =ᵐ[(NormalizedChartTransitionWindow.window d).sourceMeasure]
      fun x => D i k x+WeakNeumannSolver.coefficientBracket (a x) (F i k x))
    (hχS : tsupport χ⊆ball (0 : Domain) (s.radius/4)) (l : Fin 4) :
    divergence d s hχ hsχ hχU hχbound hL hdχ F D hw a l =ᵐ[volume] fun x =>
      χ x • NormalizedMetricFluxDivergence.component d F C l x+
        ∑ j : Fin 4,testDerivative χ x j • NormalizedWindowTwoFormFlux.flux d F j l x := by
  have hd := (ae_restrict_iff' (w).open_patch.measurableSet).mp (local_divergence_ae d F C l)
  have hf (j : Fin 4) := (ae_restrict_iff' (w).open_patch.measurableSet).mp (NormalizedWindowTwoFormFlux.flux_ae d F j l)
  filter_upwards [GlobalSmoothTwoFormFluxRepresentative.divergence_ae (NormalizedSmoothTwoFormFlux.productData s)
      (cutoffValue d hχ hχU hχbound F) (cutoffCovariant d hχ hsχ hχU hχbound hL hdχ F D hw a) l,
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun k =>
      CompactTwoFormHodge.value_ae (w).open_patch.measurableSet hχ hχU hχbound F i k)),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun k =>
      CompactCovariantTwoForm.covariant_ae (w).open_patch.measurableSet hχ hsχ hχU hχbound hL hdχ F D hw a C hC i k)),
    hd,ae_all_iff.mpr hf] with x he hv hc hd hf
  change divergence d s hχ hsχ hχU hχbound hL hdχ F D hw a l x=_ at he
  change (∀ i k,cutoffValue d hχ hχU hχbound F i k x=χ x • F i k x) at hv
  change (∀ i k,cutoffCovariant d hχ hsχ hχU hχbound hL hdχ F D hw a i k x=
    WithLp.toLp 2 (fun m : Fin 4 => testDerivative χ x m • F i k x+χ x • C i k x m)) at hc
  rw [he]
  by_cases hx : x∈tsupport χ
  · have hxu := hχU hx
    have hxs := hχS hx
    rw [hd hxu]
    have hflux (j : Fin 4) : NormalizedWindowTwoFormFlux.flux d F j l x=
        ∑ z : Pair,NormalizedTwoFormFluxSmallness.coefficient q z.1 z.2 j l x • F z.1 z.2 x := by
      rw [hf j hxu,TwoFormPiolaAlgebra.flux_apply]
      rfl
    simp only [hflux]
    calc
      _ = ∑ j : Fin 4,∑ z : Pair,
          (testDerivative (NormalizedTwoFormFluxSmallness.coefficient q z.1 z.2 j l) x j • (χ x • F z.1 z.2 x)+
            NormalizedTwoFormFluxSmallness.coefficient q z.1 z.2 j l x •
              (testDerivative χ x j • F z.1 z.2 x+χ x • C z.1 z.2 x j)) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro z _
        rw [hv z.1 z.2,hc z.1 z.2]
        change testDerivative (NormalizedSmoothTwoFormFlux.coefficient s z.1 z.2 j l) x j • (χ x • F z.1 z.2 x)+
            NormalizedSmoothTwoFormFlux.coefficient s z.1 z.2 j l x •
              (testDerivative χ x j • F z.1 z.2 x+χ x • C z.1 z.2 x j)=_
        rw [NormalizedSmoothTwoFormFlux.derivative_eq s hxs,
          NormalizedSmoothTwoFormFlux.coefficient_eq s (ball_subset_closedBall hxs)]
      _ = _ := point_product _ _ _ _ _ _
  · have hz := image_eq_zero_of_notMem_tsupport hx
    have hdχzero (m : Fin 4) : testDerivative χ x m=0 := by
      unfold testDerivative
      rw [fderiv_of_notMem_tsupport ℝ hx,zero_apply]
    simp only [hv,hc,PiLp.toLp_apply,hz,hdχzero,zero_smul,add_zero,smul_zero,Finset.sum_const_zero]

end
end YangMillsUniqueness.Geometry.NormalizedCompactCovariantFlux
