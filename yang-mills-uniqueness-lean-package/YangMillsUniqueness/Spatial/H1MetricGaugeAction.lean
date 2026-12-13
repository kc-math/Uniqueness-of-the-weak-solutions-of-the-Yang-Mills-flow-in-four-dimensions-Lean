import YangMillsUniqueness.Spatial.H1CoulombGaugeAction
import YangMillsUniqueness.Spatial.CoulombFluxFour
import YangMillsUniqueness.Spatial.SmoothSpatialFlux
import YangMillsUniqueness.Spatial.OpenWeakGradientSubspace

/-!
# Genuine H1 metric-normal gauge representatives

The input is an arbitrary genuine H1 connection with its actual L4 class.
The W2,3 exponential gives a genuine H1 transformed connection by the
proved weak product rule. Full weighted H1 pairings identify its literal
metric normal condition. No Euclidean Coulomb condition is imposed on
the input, and no H1 regularity is assumed for the transformed field.
-/

namespace YangMillsUniqueness.Spatial.H1MetricGaugeAction
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}

structure Representative (rank : ℕ) (r : ℝ) (B : Fin 4 → Fin 4 → Domain → ℝ) where
  values : Values (rank := rank) (0 : Domain) r
  gradient : Gradients (rank := rank) (0 : Domain) r
  four : NonlinearCoulombData.Coefficient rank (0 : Domain) r
  weak_gradient : ∀ i, WeakGradient (ball (0 : Domain) r) (values i) (gradient i)
  four_ae : four =ᵐ[domainMeasure (ball (0 : Domain) r)] coefficientField values
  metricNormal : WeakNormalCoulomb (ball (0 : Domain) r)
    (fun x => SmoothSpatialFlux.field B x (coefficientField values x))

namespace Representative
variable {B : Fin 4 → Fin 4 → Domain → ℝ}

def two (A : Representative rank r B) := WeakConnectionSobolev.valueTwo A.values

def tensor (A : Representative rank r B) := HilbertCurvature.gradientTensor A.gradient

def curvature (A : Representative rank r B) := HilbertCurvature.curvature A.four A.gradient

theorem two_ae (A : Representative rank r B) :
    A.two =ᵐ[domainMeasure (ball (0 : Domain) r)] coefficientField A.values :=
  WeakConnectionSobolev.valueTwo_ae A.values

theorem fourToTwo (A : Representative rank r B) :
    FiniteMeasureLp.fourToTwo (domainMeasure (ball (0 : Domain) r)) A.four = A.two :=
  Lp.ext ((FiniteMeasureLp.fourToTwo_ae _ A.four).trans (A.four_ae.trans A.two_ae.symm))

theorem weak_curvature (hr : 0 < r) (A : Representative rank r B) :
    WeakExterior.WeakCurvature (ball (0 : Domain) r) A.two A.curvature := by
  have he : WeakConnectionSobolev.valueFour 0 hr A.values A.gradient A.weak_gradient = A.four :=
    Lp.ext ((WeakConnectionSobolev.valueFour_ae 0 hr A.values A.gradient A.weak_gradient).trans A.four_ae.symm)
  have h := WeakConnectionSobolev.weakCurvature 0 hr A.values A.gradient A.weak_gradient
  change WeakExterior.WeakCurvature (ball (0 : Domain) r) A.two
    (HilbertCurvature.curvature
      (WeakConnectionSobolev.valueFour 0 hr A.values A.gradient A.weak_gradient) A.gradient) at h
  simpa only [he,Representative.curvature] using h

theorem values_mem_lie (A : Representative rank r B) (G : ClosedMatrixGroup rank)
    (hLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, A.four x i ∈ G.lie) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, A.values i x ∈ G.lie := by
  filter_upwards [A.four_ae,hLie] with x hA hx
  intro i
  have hi : A.four x i = A.values i x := congrArg (fun v : CoefficientFiber rank => v i) hA
  rw [← hi]
  exact hx i

theorem gradient_mem_lie (A : Representative rank r B) (G : ClosedMatrixGroup rank)
    (hLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, A.four x i ∈ G.lie) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i j : Fin 4, A.gradient i x j ∈ G.lie := by
  have hv := A.values_mem_lie G hLie
  have hD (i : Fin 4) : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r),
      ∀ j : Fin 4, A.gradient i x j ∈ G.lie :=
    OpenWeakGradientSubspace.gradient_mem (ball (0 : Domain) r) G.lie isOpen_ball
      (A.values i) (A.gradient i) (A.weak_gradient i) (hv.mono fun _ hx => hx i)
  exact (ae_all_iff.mpr hD).mono fun _ hx i j => hx i j

end Representative

variable (hr : 0 < r) (B : Fin 4 → Fin 4 → Domain → ℝ)
  (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (B i j))

theorem metricNormal_of_pairing
    (q : Values (rank := rank) (0 : Domain) r)
    (hz : ∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
      inner ℝ (SmoothSpatialFlux.flux hr B hB 2 (WeakConnectionSobolev.valueTwo q))
        (SobolevTraceLinear.graphGradient w) = 0) :
    WeakNormalCoulomb (ball (0 : Domain) r)
      (fun x => SmoothSpatialFlux.field B x (coefficientField q x)) := by
  have hn := H1CoulombGaugeAction.weakNormalCoulomb_of_pairing
    (SmoothSpatialFlux.flux hr B hB 2 (WeakConnectionSobolev.valueTwo q)) hz
  apply WeakCoulombSubtraction.weakNormalCoulomb_congr hn
  filter_upwards [SmoothSpatialFlux.flux_ae hr B hB 2 (WeakConnectionSobolev.valueTwo q),
    WeakConnectionSobolev.valueTwo_ae q] with x hf hq
  exact hf.trans (congrArg (SmoothSpatialFlux.field B x) hq)

theorem four_eq_flux
    (q : Values (rank := rank) (0 : Domain) r) (D : Gradients (rank := rank) (0 : Domain) r)
    (hw : ∀ i, WeakGradient (ball (0 : Domain) r) (q i) (D i))
    (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : a =ᵐ[domainMeasure (ball (0 : Domain) r)] coefficientField q)
    (u : H1CoulombGaugeAction.Strong rank r) :
    H1CoulombGaugeAction.four hr q D hw u = CoulombFluxFour.gaugeFlux hr a u := by
  apply Lp.ext
  filter_upwards [H1StrongGaugeAction.four_formula_ae 0 hr q D hw
    (ThirdSobolevAlgebra.exponential 0 hr (-u)) (ThirdSobolevAlgebra.exponential 0 hr u),
    CoulombFluxFour.gaugeFlux_ae hr a u,ha] with x hv hf hx
  apply PiLp.ext
  intro i
  have hqi : a x i = q i x := congrArg (fun v : CoefficientFiber rank => v i) hx
  exact (hv i).trans (by rw [← hqi]; exact (hf i).symm)

def representativeOfPairing
    (q : Values (rank := rank) (0 : Domain) r) (D : Gradients (rank := rank) (0 : Domain) r)
    (hw : ∀ i, WeakGradient (ball (0 : Domain) r) (q i) (D i))
    (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : a =ᵐ[domainMeasure (ball (0 : Domain) r)] coefficientField q)
    (u : H1CoulombGaugeAction.Strong rank r)
    (hz : ∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
      inner ℝ (SmoothSpatialFlux.flux hr B hB 2
        (NonlinearCoulombWeakConstraint.gaugeFlux hr a u))
        (SobolevTraceLinear.graphGradient w) = 0) : Representative rank r B where
  values := H1CoulombGaugeAction.values hr q D hw u
  gradient := H1CoulombGaugeAction.gradient hr q D hw u
  four := H1CoulombGaugeAction.four hr q D hw u
  weak_gradient := H1CoulombGaugeAction.weak_gradient hr q D hw u
  four_ae := H1CoulombGaugeAction.four_ae hr q D hw u
  metricNormal := metricNormal_of_pairing hr B hB _ (fun w =>
    (congrArg (fun A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)) =>
      inner ℝ (SmoothSpatialFlux.flux hr B hB 2 A) (SobolevTraceLinear.graphGradient w))
      (H1CoulombGaugeAction.two_eq_flux hr q D hw a ha u)).trans (hz w))

def representative (G : ClosedMatrixGroup rank)
    (q : Values (rank := rank) (0 : Domain) r) (D : Gradients (rank := rank) (0 : Domain) r)
    (hw : ∀ i, WeakGradient (ball (0 : Domain) r) (q i) (D i))
    (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : a =ᵐ[domainMeasure (ball (0 : Domain) r)] coefficientField q)
    (u : LieNeumannSpaces.LieX G hr)
    (hz : ∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
      inner ℝ (SmoothSpatialFlux.flux hr B hB 2
        (NonlinearCoulombWeakConstraint.gaugeFlux hr a u.val.val))
        (SobolevTraceLinear.graphGradient w) = 0) : Representative rank r B :=
  representativeOfPairing hr B hB q D hw a ha u.val.val hz

theorem representative_two_eq_flux (G : ClosedMatrixGroup rank)
    (q : Values (rank := rank) (0 : Domain) r) (D : Gradients (rank := rank) (0 : Domain) r)
    (hw : ∀ i, WeakGradient (ball (0 : Domain) r) (q i) (D i))
    (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : a =ᵐ[domainMeasure (ball (0 : Domain) r)] coefficientField q)
    (u : LieNeumannSpaces.LieX G hr)
    (hz : ∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
      inner ℝ (SmoothSpatialFlux.flux hr B hB 2
        (NonlinearCoulombWeakConstraint.gaugeFlux hr a u.val.val))
        (SobolevTraceLinear.graphGradient w) = 0) :
    (representative hr B hB G q D hw a ha u hz).two =
      NonlinearCoulombWeakConstraint.gaugeFlux hr a u.val.val :=
  H1CoulombGaugeAction.two_eq_flux hr q D hw a ha u.val.val

theorem representative_four_eq_flux (G : ClosedMatrixGroup rank)
    (q : Values (rank := rank) (0 : Domain) r) (D : Gradients (rank := rank) (0 : Domain) r)
    (hw : ∀ i, WeakGradient (ball (0 : Domain) r) (q i) (D i))
    (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : a =ᵐ[domainMeasure (ball (0 : Domain) r)] coefficientField q)
    (u : LieNeumannSpaces.LieX G hr)
    (hz : ∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
      inner ℝ (SmoothSpatialFlux.flux hr B hB 2
        (NonlinearCoulombWeakConstraint.gaugeFlux hr a u.val.val))
        (SobolevTraceLinear.graphGradient w) = 0) :
    (representative hr B hB G q D hw a ha u hz).four =
      CoulombFluxFour.gaugeFlux hr a u.val.val :=
  four_eq_flux hr q D hw a ha u.val.val

theorem representative_lie (G : ClosedMatrixGroup rank)
    (q : Values (rank := rank) (0 : Domain) r) (D : Gradients (rank := rank) (0 : Domain) r)
    (hw : ∀ i, WeakGradient (ball (0 : Domain) r) (q i) (D i))
    (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : a =ᵐ[domainMeasure (ball (0 : Domain) r)] coefficientField q)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (u : LieNeumannSpaces.LieX G hr)
    (hz : ∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
      inner ℝ (SmoothSpatialFlux.flux hr B hB 2
        (NonlinearCoulombWeakConstraint.gaugeFlux hr a u.val.val))
        (SobolevTraceLinear.graphGradient w) = 0) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4,
      (representative hr B hB G q D hw a ha u hz).four x i ∈ G.lie :=
  H1CoulombGaugeAction.four_mem_lie hr G q D hw a ha haLie u.val.val
    (LieNeumannSpaces.value_mem G hr u)

end
end YangMillsUniqueness.Spatial.H1MetricGaugeAction
