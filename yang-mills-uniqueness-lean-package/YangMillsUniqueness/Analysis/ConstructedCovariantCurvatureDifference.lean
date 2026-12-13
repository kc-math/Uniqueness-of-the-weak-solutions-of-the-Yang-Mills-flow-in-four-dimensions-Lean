import YangMillsUniqueness.Analysis.ConstructedCovariantCurvatureBianchi
import YangMillsUniqueness.Analysis.ConstructedGeneratorDifferenceFields

/-! The actual curvature difference has a genuine coordinate covariant
derivative with respect to the first constructed connection. The
difference of the two separate covariant derivatives retains the exact
connection-difference times second-curvature commutator. -/

namespace YangMillsUniqueness.ConstructedCovariantCurvatureDifference
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment HilbertCurvature
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2800000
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

def value (i j : Fin 4) (t : ℝ) : Lp (MatrixFiber rank) 2 μ :=
  ConstructedCurvatureGradientFields.value U i j t-ConstructedCurvatureGradientFields.value V i j t

def ordinary (i j : Fin 4) (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  ConstructedCurvatureGradientFields.gradient U hU hr i j t-ConstructedCurvatureGradientFields.gradient V hV hr i j t

def critical (i j : Fin 4) (t : ℝ) : Lp (MatrixFiber rank) 4 μ :=
  ConstructedCurvatureGradientFields.critical U hU hr i j t-ConstructedCurvatureGradientFields.critical V hV hr i j t

def relative (i j : Fin 4) (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  ordinary U V hU hV hr i j t+WeakNeumannSolver.bracketL μ
    (U.node (projIcc 0 T hT.le t)).connection.four (critical U V hU hV hr i j t)

def difference (i j : Fin 4) (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  ConstructedCurvatureGradientFields.covariant U hU hr i j t-ConstructedCurvatureGradientFields.covariant V hV hr i j t

def perturbation (i j : Fin 4) (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  WeakNeumannSolver.bracketL μ (ConstructedGeneratorDifferenceFields.connectionDifference U V t)
    (ConstructedCurvatureGradientFields.critical V hV hr i j t)

theorem critical_ae (i j : Fin 4) (t : ℝ) : critical U V hU hV hr i j t =ᵐ[μ] value U V i j t := by
  filter_upwards [Lp.coeFn_sub (ConstructedCurvatureGradientFields.critical U hU hr i j t)
      (ConstructedCurvatureGradientFields.critical V hV hr i j t),
    Lp.coeFn_sub (ConstructedCurvatureGradientFields.value U i j t) (ConstructedCurvatureGradientFields.value V i j t),
    ConstructedCurvatureGradientFields.critical_ae U hU hr i j t,
    ConstructedCurvatureGradientFields.critical_ae V hV hr i j t] with x hc hv hU hV
  change critical U V _ _ _ i j t x=_ at hc
  change value U V i j t x=_ at hv
  simp only [Pi.sub_apply] at hc hv
  rw [hc,hv,hU,hV]

theorem ordinary_weak (i j : Fin 4) (t : ℝ) :
    WeakGradient (ball b r) (value U V i j t) (ordinary U V hU hV hr i j t) :=
  WeakCoulombSubtraction.weakGradient_lp_sub _ _ _ _
    (ConstructedCurvatureGradientFields.gradient_weak U hU hr i j t)
    (ConstructedCurvatureGradientFields.gradient_weak V hV hr i j t)

theorem relative_ae (i j : Fin 4) (t : ℝ) : relative U V hU hV hr i j t =ᵐ[μ] fun x =>
    ordinary U V hU hV hr i j t x+WeakNeumannSolver.coefficientBracket
      ((U.node (projIcc 0 T hT.le t)).connection.four x) (value U V i j t x) := by
  filter_upwards [Lp.coeFn_add (ordinary U V hU hV hr i j t) (WeakNeumannSolver.bracketL μ
      (U.node (projIcc 0 T hT.le t)).connection.four (critical U V hU hV hr i j t)),
    WeakNeumannSolver.bracketL_ae μ (U.node (projIcc 0 T hT.le t)).connection.four (critical U V hU hV hr i j t),
    critical_ae U V hU hV hr i j t] with x hs hb hc
  change relative U V hU hV hr i j t x=_ at hs
  rw [hs]
  change ordinary U V hU hV hr i j t x+WeakNeumannSolver.bracketL μ
    (U.node (projIcc 0 T hT.le t)).connection.four (critical U V hU hV hr i j t) x=_
  rw [hb,hc]

theorem relative_has_covariantGradient (i j : Fin 4) (t : ℝ) :
    Gauge.WeakCovariantGauge.HasCovariantGradient (ball b r)
      (U.node (projIcc 0 T hT.le t)).connection.four (value U V i j t) (relative U V hU hV hr i j t) := by
  apply SmoothWeakGradient.weakGradient_congr (ordinary_weak U V hU hV hr i j t) (EventuallyEq.refl _ _)
  filter_upwards [relative_ae U V hU hV hr i j t] with x he
  rw [he,add_sub_cancel_right]

theorem difference_eq (i j : Fin 4) (t : ℝ) :
    difference U V hU hV hr i j t=relative U V hU hV hr i j t+perturbation U V hV hr i j t := by
  simp only [difference,relative,ordinary,perturbation,critical,ConstructedCurvatureGradientFields.covariant,
    ConstructedGeneratorDifferenceFields.connectionDifference,map_sub,sub_apply]
  abel

theorem norm_difference_le (i j : Fin 4) (t : ℝ) : ‖difference U V hU hV hr i j t‖≤
    ‖relative U V hU hV hr i j t‖+2*‖ConstructedGeneratorDifferenceFields.connectionDifference U V t‖*
      ‖ConstructedCurvatureGradientFields.critical V hV hr i j t‖ := by
  rw [difference_eq]
  exact (norm_add_le _ _).trans (add_le_add_right (WeakNeumannSolver.norm_bracketL_le μ _ _) _)

theorem relative_stronglyMeasurable (i j : Fin 4) : StronglyMeasurable (relative U V hU hV hr i j) := by
  let J := WeakNeumannSolver.bracketL (rank := rank) μ
  have ha := (U.four_continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := T) (h := hT.le))).stronglyMeasurable
  have hF := (ConstructedCurvatureGradientFields.critical_stronglyMeasurable U hU hr i j).sub
    (ConstructedCurvatureGradientFields.critical_stronglyMeasurable V hV hr i j)
  have hD := (ConstructedCurvatureGradientFields.gradient_stronglyMeasurable U hU hr i j).sub
    (ConstructedCurvatureGradientFields.gradient_stronglyMeasurable V hV hr i j)
  exact hD.add (SpatialCriticalPathMeasurability.stronglyMeasurable_bilinear J ha hF)

theorem difference_cyclic (t : ℝ) (i j k : Fin 4) : ∀ᵐ x ∂μ,
    difference U V hU hV hr j k t x i+difference U V hU hV hr k i t x j+
      difference U V hU hV hr i j t x k=0 := by
  filter_upwards [ConstructedCovariantCurvatureBianchi.cyclic U hU hr t i j k,
    ConstructedCovariantCurvatureBianchi.cyclic V hV hr t i j k,
    Lp.coeFn_sub (ConstructedCurvatureGradientFields.covariant U hU hr j k t)
      (ConstructedCurvatureGradientFields.covariant V hV hr j k t),
    Lp.coeFn_sub (ConstructedCurvatureGradientFields.covariant U hU hr k i t)
      (ConstructedCurvatureGradientFields.covariant V hV hr k i t),
    Lp.coeFn_sub (ConstructedCurvatureGradientFields.covariant U hU hr i j t)
      (ConstructedCurvatureGradientFields.covariant V hV hr i j t)] with x hu hv h₁ h₂ h₃
  change difference U V hU hV hr j k t x=_ at h₁
  change difference U V hU hV hr k i t x=_ at h₂
  change difference U V hU hV hr i j t x=_ at h₃
  rw [h₁,h₂,h₃]
  simp only [Pi.sub_apply,PiLp.sub_apply]
  calc
    _ = (ConstructedCurvatureGradientFields.covariant U hU hr j k t x i+
        ConstructedCurvatureGradientFields.covariant U hU hr k i t x j+
        ConstructedCurvatureGradientFields.covariant U hU hr i j t x k)-
        (ConstructedCurvatureGradientFields.covariant V hV hr j k t x i+
        ConstructedCurvatureGradientFields.covariant V hV hr k i t x j+
        ConstructedCurvatureGradientFields.covariant V hV hr i j t x k) := by abel
    _ = 0 := by rw [hu,hv,sub_self]

theorem relative_cyclic (t : ℝ) (i j k : Fin 4) : ∀ᵐ x ∂μ,
    relative U V hU hV hr j k t x i+relative U V hU hV hr k i t x j+
      relative U V hU hV hr i j t x k=
    -(perturbation U V hV hr j k t x i+perturbation U V hV hr k i t x j+
      perturbation U V hV hr i j t x k) := by
  have he (a b : Fin 4) : difference U V hU hV hr a b t =ᵐ[μ] fun x =>
      relative U V hU hV hr a b t x+perturbation U V hV hr a b t x := by
    rw [difference_eq]
    exact Lp.coeFn_add _ _
  filter_upwards [difference_cyclic U V hU hV hr t i j k,he j k,he k i,he i j] with x hd h₁ h₂ h₃
  rw [h₁,h₂,h₃] at hd
  simp only [PiLp.add_apply] at hd
  apply eq_neg_iff_add_eq_zero.mpr
  calc
    _ = (relative U V hU hV hr j k t x i+perturbation U V hV hr j k t x i)+
        (relative U V hU hV hr k i t x j+perturbation U V hV hr k i t x j)+
        (relative U V hU hV hr i j t x k+perturbation U V hV hr i j t x k) := by abel
    _ = 0 := hd

end
end YangMillsUniqueness.ConstructedCovariantCurvatureDifference
