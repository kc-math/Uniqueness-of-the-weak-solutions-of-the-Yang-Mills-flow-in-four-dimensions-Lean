import YangMillsUniqueness.Gauge.NodeHigherCovariantCurvatureRegularity

/-! Strongly measurable time extensions of the SAME canonical higher
curvature classes. No time integrability or differentiated PDE estimate. -/
namespace YangMillsUniqueness.ConstructedHigherCurvatureMeasurability
noncomputable section
open MeasureTheory Geometry Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature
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
  (hr : 0<r)
local notation "μ" => domainMeasure (ball b r)
local notation "C" => ConstructedHigherCovariantCurvatureRegularity.component O hpositive hr

theorem component_stronglyMeasurable (i j k : Fin 4) : StronglyMeasurable (C i j k) :=
  ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) k).compLpL 2 μ).continuous.comp_stronglyMeasurable
    (ConstructedCurvatureGradientFields.covariant_stronglyMeasurable O hpositive hr i j)

theorem component_zero {t : ℝ} (ht : t∉Ioc 0 T) (i j k : Fin 4) : C i j k t=0 := by
  unfold ConstructedHigherCovariantCurvatureRegularity.component NodeHigherCovariantCurvatureRegularity.component
  rw [ConstructedCurvatureGradientFields.covariant_zero O hpositive hr ht i j,map_zero]

def gradient (i j k : Fin 4) (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  if ht : t∈Ioc 0 T then ConstructedHigherCovariantCurvatureRegularity.gradient O hpositive hr ht i j k else 0

theorem gradient_at {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4) :
    gradient O hpositive hr i j k t=ConstructedHigherCovariantCurvatureRegularity.gradient O hpositive hr ht i j k := dite_eq_left ht

theorem gradient_zero {t : ℝ} (ht : t∉Ioc 0 T) (i j k : Fin 4) : gradient O hpositive hr i j k t=0 := dite_eq_right ht

theorem gradient_weak (i j k : Fin 4) (t : ℝ) : WeakGradient (ball b r) (C i j k t) (gradient O hpositive hr i j k t) := by
  by_cases ht : t∈Ioc 0 T
  · rw [gradient_at O hpositive hr ht]
    exact ConstructedHigherCovariantCurvatureRegularity.gradient_weak O hpositive hr ht i j k
  · rw [component_zero O hpositive hr ht,gradient_zero O hpositive hr ht]
    exact ConstructedCurvatureGradientFields.weak_gradient_zero

theorem gradient_stronglyMeasurable (i j k : Fin 4) : StronglyMeasurable (gradient O hpositive hr i j k) :=
  UnboundedSpatialGradientMeasurability.stronglyMeasurable_gradient isOpen_ball
    (C i j k) (component_stronglyMeasurable O hpositive hr i j k) _ (gradient_weak O hpositive hr i j k)

def critical (i j k : Fin 4) : ℝ → Lp (MatrixFiber rank) 4 μ :=
  SpatialCriticalPathMeasurability.four b hr (C i j k) (gradient O hpositive hr i j k) (gradient_weak O hpositive hr i j k)

theorem critical_ae (i j k : Fin 4) (t : ℝ) : critical O hpositive hr i j k t =ᵐ[μ] C i j k t :=
  SpatialCriticalPathMeasurability.four_ae b hr _ _ _ t

theorem critical_stronglyMeasurable (i j k : Fin 4) : StronglyMeasurable (critical O hpositive hr i j k) :=
  SpatialCriticalPathMeasurability.four_stronglyMeasurable b hr _ _ _
    (component_stronglyMeasurable O hpositive hr i j k) (gradient_stronglyMeasurable O hpositive hr i j k)

theorem critical_at {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4) :
    critical O hpositive hr i j k t=ConstructedHigherCovariantCurvatureRegularity.critical O hpositive hr ht i j k := by
  apply Lp.ext
  exact (critical_ae O hpositive hr i j k t).trans
    (ConstructedHigherCovariantCurvatureRegularity.critical_ae O hpositive hr ht i j k).symm

theorem critical_zero {t : ℝ} (ht : t∉Ioc 0 T) (i j k : Fin 4) : critical O hpositive hr i j k t=0 := by
  apply Lp.ext
  have hc := critical_ae O hpositive hr i j k t
  rwa [component_zero O hpositive hr ht] at hc

def second (i j k : Fin 4) (t : ℝ) : Lp (CoefficientFiber rank) 2 μ :=
  gradient O hpositive hr i j k t+WeakNeumannSolver.bracketL μ
    (O.node (projIcc 0 T hT.le t)).connection.four (critical O hpositive hr i j k t)

theorem second_stronglyMeasurable (i j k : Fin 4) : StronglyMeasurable (second O hpositive hr i j k) := by
  let B : Lp (CoefficientFiber rank) 4 μ →L[ℝ] Lp (MatrixFiber rank) 4 μ →L[ℝ] Lp (CoefficientFiber rank) 2 μ :=
    WeakNeumannSolver.bracketL μ
  have ha := (O.four_continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := T) (h := hT.le))).stronglyMeasurable
  exact (gradient_stronglyMeasurable O hpositive hr i j k).add
    (SpatialCriticalPathMeasurability.stronglyMeasurable_bilinear B ha
      (critical_stronglyMeasurable O hpositive hr i j k))

theorem second_at {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4) :
    second O hpositive hr i j k t=ConstructedHigherCovariantCurvatureRegularity.second O hpositive hr ht i j k := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (gradient O hpositive hr i j k t)
      (WeakNeumannSolver.bracketL μ (O.node (projIcc 0 T hT.le t)).connection.four (critical O hpositive hr i j k t)),
    WeakNeumannSolver.bracketL_ae μ (O.node (projIcc 0 T hT.le t)).connection.four (critical O hpositive hr i j k t),
    critical_ae O hpositive hr i j k t,
    (O.node (projIcc 0 T hT.le t)).connection.four_ae.trans
      (O.node (projIcc 0 T hT.le t)).connection.two_ae.symm,
    ConstructedHigherCovariantCurvatureRegularity.second_relation O hpositive hr ht i j k] with x ha hb hc hn hs
  change (gradient O hpositive hr i j k t+_ : Lp (CoefficientFiber rank) 2 μ) x=_
  rw [ha]
  simp only [Pi.add_apply]
  rw [hb,hc,hn,gradient_at O hpositive hr ht]
  exact hs

theorem second_zero {t : ℝ} (ht : t∉Ioc 0 T) (i j k : Fin 4) : second O hpositive hr i j k t=0 := by
  unfold second
  rw [gradient_zero O hpositive hr ht,critical_zero O hpositive hr ht,map_zero,add_zero]

def firstEnergy (t : ℝ) : ℝ := ConstructedHigherCovariantCurvatureRegularity.firstEnergy O hpositive hr t

def secondEnergy (t : ℝ) : ℝ := ∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,‖second O hpositive hr i j k t‖^2

def criticalEnergy (t : ℝ) : ℝ := ∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,‖critical O hpositive hr i j k t‖^2

theorem firstEnergy_stronglyMeasurable : StronglyMeasurable (firstEnergy O hpositive hr) :=
  Finset.stronglyMeasurable_fun_sum Finset.univ (fun (i : Fin 4) _ =>
    Finset.stronglyMeasurable_fun_sum Finset.univ (fun (j : Fin 4) _ =>
      (ConstructedCurvatureGradientFields.covariant_stronglyMeasurable O hpositive hr i j).norm.pow 2))

theorem secondEnergy_stronglyMeasurable : StronglyMeasurable (secondEnergy O hpositive hr) :=
  Finset.stronglyMeasurable_fun_sum Finset.univ (fun (i : Fin 4) _ =>
    Finset.stronglyMeasurable_fun_sum Finset.univ (fun (j : Fin 4) _ =>
      Finset.stronglyMeasurable_fun_sum Finset.univ (fun (k : Fin 4) _ =>
        (second_stronglyMeasurable O hpositive hr i j k).norm.pow 2)))

theorem criticalEnergy_stronglyMeasurable : StronglyMeasurable (criticalEnergy O hpositive hr) :=
  Finset.stronglyMeasurable_fun_sum Finset.univ (fun (i : Fin 4) _ =>
    Finset.stronglyMeasurable_fun_sum Finset.univ (fun (j : Fin 4) _ =>
      Finset.stronglyMeasurable_fun_sum Finset.univ (fun (k : Fin 4) _ =>
        (critical_stronglyMeasurable O hpositive hr i j k).norm.pow 2)))

theorem secondEnergy_at {t : ℝ} (ht : t∈Ioc 0 T) :
    secondEnergy O hpositive hr t=ConstructedHigherCovariantCurvatureRegularity.secondEnergy O hpositive hr ht := by
  simp only [secondEnergy,ConstructedHigherCovariantCurvatureRegularity.secondEnergy,second_at O hpositive hr ht]

theorem criticalEnergy_at {t : ℝ} (ht : t∈Ioc 0 T) :
    criticalEnergy O hpositive hr t=ConstructedHigherCovariantCurvatureRegularity.criticalEnergy O hpositive hr ht := by
  simp only [criticalEnergy,ConstructedHigherCovariantCurvatureRegularity.criticalEnergy,critical_at O hpositive hr ht]

theorem criticalEnergy_le {t : ℝ} (ht : t∈Ioc 0 T)
    (hsmall : 2*(SmoothBallSobolev.smoothConstant : ℝ)*ρ≤(1/2 : ℝ)) :
    criticalEnergy O hpositive hr t≤8*(SmoothBallSobolev.smoothConstant : ℝ)^2*
      (secondEnergy O hpositive hr t+(2/r)^2*firstEnergy O hpositive hr t) := by
  rw [criticalEnergy_at O hpositive hr ht,secondEnergy_at O hpositive hr ht]
  exact ConstructedHigherCovariantCurvatureRegularity.criticalEnergy_le_of_small O hpositive hr ht hsmall

theorem firstEnergy_zero {t : ℝ} (ht : t∉Ioc 0 T) : firstEnergy O hpositive hr t=0 := by
  simp only [firstEnergy,ConstructedHigherCovariantCurvatureRegularity.firstEnergy,
    ConstructedCurvatureGradientFields.covariant_zero O hpositive hr ht,norm_zero,zero_pow (by decide : 2≠0),
    Finset.sum_const_zero]

theorem secondEnergy_zero {t : ℝ} (ht : t∉Ioc 0 T) : secondEnergy O hpositive hr t=0 := by
  simp only [secondEnergy,second_zero O hpositive hr ht,norm_zero,zero_pow (by decide : 2≠0),Finset.sum_const_zero]

theorem criticalEnergy_zero {t : ℝ} (ht : t∉Ioc 0 T) : criticalEnergy O hpositive hr t=0 := by
  simp only [criticalEnergy,critical_zero O hpositive hr ht,norm_zero,zero_pow (by decide : 2≠0),Finset.sum_const_zero]

theorem uniform_smallness (n : ℕ) :
    2*(SmoothBallSobolev.smoothConstant : ℝ)*UniformSmoothCoulombBall.rho n≤(1/2 : ℝ) := by
  have ha := UniformSmoothCoulombBall.absorption n
  unfold CoulombBallSobolev.criticalConstant at ha
  have hp := mul_nonneg SmoothBallSobolev.smoothConstant.coe_nonneg (UniformSmoothCoulombBall.rho_pos n).le
  nlinarith

theorem criticalEnergy_le_uniform (hρ : ρ≤UniformSmoothCoulombBall.rho rank) (t : ℝ) :
    criticalEnergy O hpositive hr t≤8*(SmoothBallSobolev.smoothConstant : ℝ)^2*
      (secondEnergy O hpositive hr t+(2/r)^2*firstEnergy O hpositive hr t) := by
  by_cases ht : t∈Ioc 0 T
  · apply criticalEnergy_le O hpositive hr ht
    exact (mul_le_mul_of_nonneg_left hρ (by positivity)).trans (uniform_smallness rank)
  · rw [criticalEnergy_zero O hpositive hr ht,secondEnergy_zero O hpositive hr ht,firstEnergy_zero O hpositive hr ht]
    simp only [mul_zero,add_zero,le_refl]

end
end YangMillsUniqueness.ConstructedHigherCurvatureMeasurability
