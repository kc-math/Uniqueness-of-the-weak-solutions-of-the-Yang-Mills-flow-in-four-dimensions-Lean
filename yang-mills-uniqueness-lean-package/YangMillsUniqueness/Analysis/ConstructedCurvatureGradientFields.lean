import YangMillsUniqueness.Analysis.ConstructedPositiveCurvatureRegularity
import YangMillsUniqueness.Analysis.UnboundedSpatialGradientMeasurability
import YangMillsUniqueness.Analysis.SpatialCriticalPathMeasurability

/-! Actual strongly measurable spatial curvature-gradient, critical
curvature and covariant-gradient fields for the same temporal output.
They equal the actual curvature data at positive interval times and are
zero outside that interval. Measurability is derived without a uniform
gradient bound. No time L2 gradient estimate is claimed here. -/

namespace YangMillsUniqueness.ConstructedCurvatureGradientFields
noncomputable section
open MeasureTheory Geometry Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature WeakSobolevClosed
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
local notation "μ" => domainMeasure (ball b r)

def value (i j : Fin 4) : ℝ → Lp (MatrixFiber rank) 2 μ :=
  (Ioc (0 : ℝ) T).indicator (ConstructedPositiveCurvatureRegularity.component O i j)

theorem value_at {t : ℝ} (ht : t∈Ioc 0 T) (i j : Fin 4) :
    value O i j t=ConstructedPositiveCurvatureRegularity.component O i j t := indicator_of_mem ht _

theorem value_zero {t : ℝ} (ht : t∉Ioc 0 T) (i j : Fin 4) : value O i j t=0 := indicator_of_notMem ht _

theorem value_stronglyMeasurable (i j : Fin 4) : StronglyMeasurable (value O i j) :=
  (ConstructedPositiveCurvatureRegularity.component_continuous O i j).stronglyMeasurable.indicator measurableSet_Ioc

theorem weak_gradient_zero : WeakGradient (ball b r) (0 : Lp (MatrixFiber rank) 2 μ)
    (0 : Lp (CoefficientFiber rank) 2 μ) :=
  (mem_weakGraph_iff (ball b r) (0 : Ambient (rank := rank) (ball b r))).mp (weakGraph (ball b r)).zero_mem

variable (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
  StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t)) (hr : 0<r)

include hpositive hr in
theorem exists_value_gradient (i j : Fin 4) (t : ℝ) : ∃ E : Lp (CoefficientFiber rank) 2 μ,
    WeakGradient (ball b r) (value O i j t) E := by
  by_cases ht : t∈Ioc 0 T
  · rw [value_at O ht]
    exact ConstructedPositiveCurvatureRegularity.exists_gradient O hpositive hr ht i j
  · rw [value_zero O ht]
    exact ⟨0,weak_gradient_zero⟩

def gradient (i j : Fin 4) (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  Classical.choose (exists_value_gradient O hpositive hr i j t)

theorem gradient_weak (i j : Fin 4) (t : ℝ) : WeakGradient (ball b r) (value O i j t) (gradient O hpositive hr i j t) :=
  Classical.choose_spec (exists_value_gradient O hpositive hr i j t)

theorem gradient_stronglyMeasurable (i j : Fin 4) : StronglyMeasurable (gradient O hpositive hr i j) :=
  UnboundedSpatialGradientMeasurability.stronglyMeasurable_gradient isOpen_ball
    (value O i j) (value_stronglyMeasurable O i j) _ (gradient_weak O hpositive hr i j)

theorem gradient_at {t : ℝ} (ht : t∈Ioc 0 T) (i j : Fin 4) :
    WeakGradient (ball b r) (ConstructedPositiveCurvatureRegularity.component O i j t) (gradient O hpositive hr i j t) := by
  have hw := gradient_weak O hpositive hr i j t
  rwa [value_at O ht] at hw

theorem gradient_zero {t : ℝ} (ht : t∉Ioc 0 T) (i j : Fin 4) : gradient O hpositive hr i j t=0 := by
  have hw := gradient_weak O hpositive hr i j t
  rw [value_zero O ht] at hw
  exact LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball _ _ _ hw weak_gradient_zero

def critical (i j : Fin 4) : ℝ → Lp (MatrixFiber rank) 4 μ :=
  SpatialCriticalPathMeasurability.four b hr (value O i j) (gradient O hpositive hr i j) (gradient_weak O hpositive hr i j)

theorem critical_ae (i j : Fin 4) (t : ℝ) : critical O hpositive hr i j t =ᵐ[μ] value O i j t :=
  SpatialCriticalPathMeasurability.four_ae b hr _ _ _ t

theorem critical_at {t : ℝ} (ht : t∈Ioc 0 T) (i j : Fin 4) :
    critical O hpositive hr i j t =ᵐ[μ] ConstructedPositiveCurvatureRegularity.component O i j t := by
  have he := critical_ae O hpositive hr i j t
  rwa [value_at O ht] at he

theorem critical_stronglyMeasurable (i j : Fin 4) : StronglyMeasurable (critical O hpositive hr i j) :=
  SpatialCriticalPathMeasurability.four_stronglyMeasurable b hr _ _ _ (value_stronglyMeasurable O i j)
    (gradient_stronglyMeasurable O hpositive hr i j)

theorem norm_critical_le (i j : Fin 4) (t : ℝ) : ‖critical O hpositive hr i j t‖≤
    (SmoothBallSobolev.smoothConstant : ℝ)*(‖gradient O hpositive hr i j t‖+(2/r)*‖value O i j t‖) :=
  SpatialCriticalPathMeasurability.norm_four_le b hr _ _ _ t

theorem critical_zero {t : ℝ} (ht : t∉Ioc 0 T) (i j : Fin 4) : critical O hpositive hr i j t=0 := by
  apply norm_eq_zero.mp
  have hb := norm_critical_le O hpositive hr i j t
  simp only [gradient_zero O hpositive hr ht,value_zero O ht,norm_zero,mul_zero,add_zero] at hb
  exact le_antisymm hb (norm_nonneg _)

def covariant (i j : Fin 4) (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  gradient O hpositive hr i j t+WeakNeumannSolver.bracketL μ
    (O.node (projIcc 0 T hT.le t)).connection.four (critical O hpositive hr i j t)

theorem covariant_stronglyMeasurable (i j : Fin 4) : StronglyMeasurable (covariant O hpositive hr i j) := by
  let B : Lp (CoefficientFiber rank) 4 μ →L[ℝ] Lp (MatrixFiber rank) 4 μ →L[ℝ] Lp (CoefficientFiber rank) 2 μ :=
    WeakNeumannSolver.bracketL μ
  have ha := (O.four_continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := T) (h := hT.le))).stronglyMeasurable
  exact (gradient_stronglyMeasurable O hpositive hr i j).add
    (SpatialCriticalPathMeasurability.stronglyMeasurable_bilinear B ha
      (critical_stronglyMeasurable O hpositive hr i j))

theorem covariant_ae {t : ℝ} (ht : t∈Ioc 0 T) (i j : Fin 4) : ∀ᵐ x ∂μ,
    covariant O hpositive hr i j t x=gradient O hpositive hr i j t x+
      WeakNeumannSolver.coefficientBracket ((O.node (projIcc 0 T hT.le t)).connection.two x)
        (ConstructedPositiveCurvatureRegularity.component O i j t x) := by
  filter_upwards [Lp.coeFn_add (gradient O hpositive hr i j t) (WeakNeumannSolver.bracketL μ
      (O.node (projIcc 0 T hT.le t)).connection.four (critical O hpositive hr i j t)),
    WeakNeumannSolver.bracketL_ae μ (O.node (projIcc 0 T hT.le t)).connection.four (critical O hpositive hr i j t),
    critical_at O hpositive hr ht i j,
    (O.node (projIcc 0 T hT.le t)).connection.four_ae.trans
      (O.node (projIcc 0 T hT.le t)).connection.two_ae.symm] with x hc hb hf ha
  dsimp only [covariant]
  rw [hc]
  simp only [Pi.add_apply]
  rw [hb,hf,ha]

theorem has_covariant_gradient {t : ℝ} (ht : t∈Ioc 0 T) (i j : Fin 4) :
    WeakCovariantGauge.HasCovariantGradient (ball b r) (O.node (projIcc 0 T hT.le t)).connection.two
      (ConstructedPositiveCurvatureRegularity.component O i j t) (covariant O hpositive hr i j t) := by
  apply SmoothWeakGradient.weakGradient_congr (gradient_at O hpositive hr ht i j) (EventuallyEq.refl _ _)
  filter_upwards [covariant_ae O hpositive hr ht i j] with x he
  rw [he,add_sub_cancel_right]

theorem commutator_ae {t : ℝ} (ht : t∈Ioc 0 T) (i j : Fin 4) :
    WeakNeumannSolver.bracketL μ (O.node (projIcc 0 T hT.le t)).connection.four (critical O hpositive hr i j t)
      =ᵐ[μ] fun x => WeakNeumannSolver.coefficientBracket ((O.node (projIcc 0 T hT.le t)).connection.two x)
        (ConstructedPositiveCurvatureRegularity.component O i j t x) := by
  filter_upwards [WeakNeumannSolver.bracketL_ae μ (O.node (projIcc 0 T hT.le t)).connection.four
      (critical O hpositive hr i j t),critical_at O hpositive hr ht i j,
    (O.node (projIcc 0 T hT.le t)).connection.four_ae.trans
      (O.node (projIcc 0 T hT.le t)).connection.two_ae.symm] with x hb hf ha
  rw [hb,hf,ha]

theorem covariant_unique {t : ℝ} (ht : t∈Ioc 0 T) (i j : Fin 4) (C : Lp (CoefficientFiber rank) 2 μ)
    (hC : WeakCovariantGauge.HasCovariantGradient (ball b r) (O.node (projIcc 0 T hT.le t)).connection.two
      (ConstructedPositiveCurvatureRegularity.component O i j t) C) : C=covariant O hpositive hr i j t := by
  let J := WeakNeumannSolver.bracketL μ (O.node (projIcc 0 T hT.le t)).connection.four (critical O hpositive hr i j t)
  have hw : WeakGradient (ball b r) (ConstructedPositiveCurvatureRegularity.component O i j t)
      (C-J : Lp (CoefficientFiber rank) 2 μ) := by
    apply SmoothWeakGradient.weakGradient_congr hC (EventuallyEq.refl _ _)
    filter_upwards [commutator_ae O hpositive hr ht i j,Lp.coeFn_sub C J] with x hj hs
    rw [hs]
    simp only [Pi.sub_apply]
    rw [hj]
  have he := LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball
    (ConstructedPositiveCurvatureRegularity.component O i j t) (C-J) (gradient O hpositive hr i j t)
    hw (gradient_at O hpositive hr ht i j)
  exact sub_eq_iff_eq_add.mp he

theorem covariant_eq_source {t : ℝ} (ht : t∈Ioc 0 T) (i j : Fin 4)
    (R : SobolevGroupGauge.Data G b r) (B : MatrixConnection rank)
    (hB : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
    (hImage : R.gauged (O.node (projIcc 0 T hT.le t)).physical=SmoothConnectionGauge.valueLp b r B hB) :
    covariant O hpositive hr i j t=NodeSmoothOrbitCurvatureRegularity.covariant
      (O.node (projIcc 0 T hT.le t)) R B hB i j := by
  apply (covariant_unique O hpositive hr ht i j _ ?_).symm
  exact (NodeSmoothOrbitCurvatureRegularity.hasCovariantGradient
    (O.node (projIcc 0 T hT.le t)) R B hB hImage hr i j).congr
      (EventuallyEq.refl _ _) (ConstructedPositiveCurvatureRegularity.component_ae O i j t).symm (EventuallyEq.refl _ _)

theorem norm_covariant_source {t : ℝ} (ht : t∈Ioc 0 T) (i j : Fin 4)
    (R : SobolevGroupGauge.Data G b r) (B : MatrixConnection rank)
    (hB : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
    (hImage : R.gauged (O.node (projIcc 0 T hT.le t)).physical=SmoothConnectionGauge.valueLp b r B hB) :
    ‖covariant O hpositive hr i j t‖=‖SmoothConnectionGauge.valueLp b r
      (WeakCovariantGauge.covariantCoefficients B (fun x => CoordinateCurvature.curvature B x i j))
      (WeakCovariantGauge.smooth_covariantCoefficients B hB _ (CoordinateCovariant.contDiff_curvature B hB i j))‖ := by
  rw [covariant_eq_source O hpositive hr ht i j R B hB hImage]
  exact NodeSmoothOrbitCurvatureRegularity.norm_covariant _ _ _ _ _ _

theorem covariant_zero {t : ℝ} (ht : t∉Ioc 0 T) (i j : Fin 4) : covariant O hpositive hr i j t=0 := by
  rw [covariant,gradient_zero O hpositive hr ht,critical_zero O hpositive hr ht,map_zero,add_zero]

theorem norm_covariant_le (i j : Fin 4) (t : ℝ) : ‖covariant O hpositive hr i j t‖≤
    ‖gradient O hpositive hr i j t‖+2*ρ*‖critical O hpositive hr i j t‖ := by
  apply (norm_add_le _ _).trans
  apply add_le_add_right
  exact (WeakNeumannSolver.norm_bracketL_le _ _ _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (O.small _) (by norm_num)) (norm_nonneg _))

end
end YangMillsUniqueness.ConstructedCurvatureGradientFields
