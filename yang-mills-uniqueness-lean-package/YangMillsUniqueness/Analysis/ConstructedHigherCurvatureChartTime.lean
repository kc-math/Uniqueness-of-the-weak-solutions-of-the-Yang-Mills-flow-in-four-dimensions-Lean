import YangMillsUniqueness.Analysis.ConstructedHigherCurvatureChartCritical
import YangMillsUniqueness.Analysis.ConstructedHigherCurvatureMeasurability

/-! Strongly measurable common-chart critical derivatives of the SAME
curvature. Both differentiated-Jacobian terms are retained in the frozen
critical chart formula. No time L1 bound is asserted. -/
namespace YangMillsUniqueness.ConstructedHigherCurvatureChartTime
noncomputable section
open MeasureTheory Geometry Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature C2ChartCoefficients SmoothChartTwoFormCoefficients
open scoped ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t))
  (hr : 0<r) (w : Window2) (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source)
  (hImage : w.toWindow.image⊆ball b r)
local notation "μ" => domainMeasure (ball b r)
local notation "Ffour" => ConstructedCurvatureGradientFields.critical O hpositive hr
local notation "Cfour" => ConstructedHigherCurvatureMeasurability.critical O hpositive hr
open ConstructedHigherCurvatureChartCritical

theorem scalarPull_stronglyMeasurable {J : Type*} [MeasurableSpace J]
    (f : Domain → ℝ) (hf : ContinuousOn f w.chart.source)
    (q : J → Lp (MatrixFiber rank) 4 μ) (hq : StronglyMeasurable q) :
    StronglyMeasurable (fun t => scalarPull w hImage f hf (q t)) :=
  (CompactScalarGradient.multiply w.toWindow f hf 4).continuous.comp_stronglyMeasurable
    ((NonlinearChartRestriction.pullFrom w.toWindow (NonlinearChartSobolev.image_measure_le w.toWindow hImage)
      4 (by norm_num)).continuous.comp_stronglyMeasurable hq)

def term (i j k a c : Fin 4) (t : ℝ) : Lp (MatrixFiber rank) 4 w.sourceMeasure :=
  scalarPull w hImage (lowerCoefficient w i j k a c) (lowerCoefficient_continuous w hSmooth i j k a c) (Ffour a c t)+
    ∑ m : Fin 4,scalarPull w hImage (principalCoefficient w i j k a c m)
      (principalCoefficient_continuous w hSmooth i j k a c m) (Cfour a c m t)

def critical (i j k : Fin 4) (t : ℝ) : Lp (MatrixFiber rank) 4 w.sourceMeasure :=
  ∑ z : Pair,term O hpositive hr w hSmooth hImage i j k z.1 z.2 t

theorem term_stronglyMeasurable (i j k a c : Fin 4) :
    StronglyMeasurable (term O hpositive hr w hSmooth hImage i j k a c) := by
  apply StronglyMeasurable.add
  · exact scalarPull_stronglyMeasurable w hImage _ _ _
      (ConstructedCurvatureGradientFields.critical_stronglyMeasurable O hpositive hr a c)
  · exact Finset.stronglyMeasurable_fun_sum Finset.univ (fun (m : Fin 4) _ =>
      scalarPull_stronglyMeasurable w hImage _ _ _
        (ConstructedHigherCurvatureMeasurability.critical_stronglyMeasurable O hpositive hr a c m))

theorem critical_stronglyMeasurable (i j k : Fin 4) :
    StronglyMeasurable (critical O hpositive hr w hSmooth hImage i j k) :=
  Finset.stronglyMeasurable_fun_sum Finset.univ (fun (z : Pair) _ =>
    term_stronglyMeasurable O hpositive hr w hSmooth hImage i j k z.1 z.2)

theorem critical_at {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4) :
    critical O hpositive hr w hSmooth hImage i j k t=
      ConstructedHigherCurvatureChartCritical.critical O hpositive hr w hSmooth hImage ht i j k := by
  simp only [critical,term,ConstructedHigherCurvatureChartCritical.critical,ConstructedHigherCurvatureChartCritical.term,
    ConstructedHigherCurvatureMeasurability.critical_at O hpositive hr ht]

theorem critical_ae {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4) :
    critical O hpositive hr w hSmooth hImage i j k t =ᵐ[w.sourceMeasure]
      fun y => ConstructedCurvatureChartCovariant.covariant O hpositive hr w hSmooth hImage t i j y k := by
  rw [critical_at O hpositive hr w hSmooth hImage ht]
  exact ConstructedHigherCurvatureChartCritical.critical_ae O hpositive hr w hSmooth hImage ht i j k

theorem critical_zero {t : ℝ} (ht : t∉Ioc 0 T) (i j k : Fin 4) :
    critical O hpositive hr w hSmooth hImage i j k t=0 := by
  simp only [critical,term,ConstructedCurvatureGradientFields.critical_zero O hpositive hr ht,
    ConstructedHigherCurvatureMeasurability.critical_zero O hpositive hr ht,
    scalarPull,map_zero,Finset.sum_const_zero,add_zero]

def energy (t : ℝ) : ℝ := ∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,
  ‖critical O hpositive hr w hSmooth hImage i j k t‖^2

theorem energy_stronglyMeasurable : StronglyMeasurable (energy O hpositive hr w hSmooth hImage) :=
  Finset.stronglyMeasurable_fun_sum Finset.univ (fun (i : Fin 4) _ =>
    Finset.stronglyMeasurable_fun_sum Finset.univ (fun (j : Fin 4) _ =>
      Finset.stronglyMeasurable_fun_sum Finset.univ (fun (k : Fin 4) _ =>
        (critical_stronglyMeasurable O hpositive hr w hSmooth hImage i j k).norm.pow 2)))

theorem norm_critical_le (i j k : Fin 4) (t : ℝ) :
    ‖critical O hpositive hr w hSmooth hImage i j k t‖≤∑ z : Pair,
      (scalarBound (rank := rank) w (lowerCoefficient w i j k z.1 z.2)*‖Ffour z.1 z.2 t‖+
        ∑ m : Fin 4,scalarBound (rank := rank) w (principalCoefficient w i j k z.1 z.2 m)*‖Cfour z.1 z.2 m t‖) := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro z _
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact norm_scalarPull_le w hImage _ _ _
  · apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum (fun m _ => norm_scalarPull_le w hImage _ _ _)

abbrev TermIndex := Pair×Option (Fin 4)

def coefficient (i j k : Fin 4) (z : TermIndex) : ℝ := match z.2 with
  | none => scalarBound (rank := rank) w (lowerCoefficient w i j k z.1.1 z.1.2)
  | some m => scalarBound (rank := rank) w (principalCoefficient w i j k z.1.1 z.1.2 m)

def nativeNorm (t : ℝ) (z : TermIndex) : ℝ := match z.2 with
  | none => ‖Ffour z.1.1 z.1.2 t‖
  | some m => ‖Cfour z.1.1 z.1.2 m t‖

def coefficientEnergy (i j k : Fin 4) : ℝ := ∑ z : TermIndex,(coefficient (rank := rank) w i j k z)^2

def nativeCriticalEnergy (t : ℝ) : ℝ := ∑ z : Pair,‖Ffour z.1 z.2 t‖^2

theorem nativeNorm_sum_sq (t : ℝ) :
    (∑ z : TermIndex,(nativeNorm O hpositive hr t z)^2)=
      nativeCriticalEnergy O hpositive hr t+ConstructedHigherCurvatureMeasurability.criticalEnergy O hpositive hr t := by
  simp only [TermIndex,Fintype.sum_prod_type,Fintype.sum_option,nativeNorm,
    nativeCriticalEnergy,ConstructedHigherCurvatureMeasurability.criticalEnergy,Finset.sum_add_distrib]

theorem norm_critical_sq_le (i j k : Fin 4) (t : ℝ) :
    ‖critical O hpositive hr w hSmooth hImage i j k t‖^2≤coefficientEnergy (rank := rank) w i j k*
      (nativeCriticalEnergy O hpositive hr t+ConstructedHigherCurvatureMeasurability.criticalEnergy O hpositive hr t) := by
  have hn : ‖critical O hpositive hr w hSmooth hImage i j k t‖≤
      ∑ z : TermIndex,coefficient (rank := rank) w i j k z*nativeNorm O hpositive hr t z := by
    simpa only [TermIndex,Fintype.sum_prod_type,Fintype.sum_option,coefficient,nativeNorm] using
      norm_critical_le O hpositive hr w hSmooth hImage i j k t
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (coefficient (rank := rank) w i j k) (nativeNorm O hpositive hr t)
  rw [nativeNorm_sum_sq O hpositive hr t] at hc
  exact hs.trans hc

def chartConstant : ℝ := ∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,coefficientEnergy (rank := rank) w i j k

theorem chartConstant_nonneg : 0≤chartConstant (rank := rank) w :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))))

theorem energy_le (t : ℝ) : energy O hpositive hr w hSmooth hImage t≤chartConstant (rank := rank) w*
    (nativeCriticalEnergy O hpositive hr t+ConstructedHigherCurvatureMeasurability.criticalEnergy O hpositive hr t) := by
  calc
    _ ≤ ∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,coefficientEnergy (rank := rank) w i j k*
        (nativeCriticalEnergy O hpositive hr t+ConstructedHigherCurvatureMeasurability.criticalEnergy O hpositive hr t) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => Finset.sum_le_sum
        (fun k _ => norm_critical_sq_le O hpositive hr w hSmooth hImage i j k t)))
    _ = _ := by simp only [←Finset.sum_mul,chartConstant]

theorem energy_le_second (hρ : ρ≤UniformSmoothCoulombBall.rho rank) (t : ℝ) :
    energy O hpositive hr w hSmooth hImage t≤chartConstant (rank := rank) w*
      (nativeCriticalEnergy O hpositive hr t+8*(SmoothBallSobolev.smoothConstant : ℝ)^2*
        (ConstructedHigherCurvatureMeasurability.secondEnergy O hpositive hr t+
          (2/r)^2*ConstructedHigherCurvatureMeasurability.firstEnergy O hpositive hr t)) :=
  (energy_le O hpositive hr w hSmooth hImage t).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (ConstructedHigherCurvatureMeasurability.criticalEnergy_le_uniform O hpositive hr hρ t) _)
    (chartConstant_nonneg (rank := rank) w))

end
end YangMillsUniqueness.ConstructedHigherCurvatureChartTime
