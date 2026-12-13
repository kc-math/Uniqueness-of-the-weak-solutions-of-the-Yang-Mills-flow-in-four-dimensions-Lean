import YangMillsUniqueness.Spatial.WeakGradientLie
import YangMillsUniqueness.Analysis.ConstructedCurvatureGradientFields

/-! The same actual temporal curvature, its ordinary spatial gradient,
critical representative and coordinate covariant derivative remain in
the proper closed matrix Lie algebra. The curvature is also genuinely
antisymmetric in its two coordinate indices. -/

namespace YangMillsUniqueness.ConstructedCurvatureLieFields
noncomputable section
open MeasureTheory Geometry Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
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

theorem connection_mem (t : ℝ) : ∀ᵐ x ∂μ,∀ i,(O.node (projIcc 0 T hT.le t)).connection.two x i∈G.lie := by
  filter_upwards [(O.node (projIcc 0 T hT.le t)).lie,
    (O.node (projIcc 0 T hT.le t)).connection.four_ae.trans
      (O.node (projIcc 0 T hT.le t)).connection.two_ae.symm] with x hl he
  rw [←he]
  exact hl

theorem curvature_mem (hr : 0<r) (t : ℝ) : ∀ᵐ x ∂μ,∀ i j,
    (O.node (projIcc 0 T hT.le t)).connection.curvature x i j∈G.lie :=
  WeakCurvatureLie.curvature_mem G (ball b r) isOpen_ball _ _ (connection_mem O t)
    ((O.node (projIcc 0 T hT.le t)).connection.weak_curvature hr)

theorem curvature_skew (t : ℝ) : ∀ᵐ x ∂μ,∀ i j,
    (O.node (projIcc 0 T hT.le t)).connection.curvature x i j=
      -(O.node (projIcc 0 T hT.le t)).connection.curvature x j i := by
  filter_upwards [HilbertCurvature.curvature_ae_components
    (O.node (projIcc 0 T hT.le t)).connection.four (O.node (projIcc 0 T hT.le t)).connection.gradient] with x hx
  intro i j
  dsimp only [SmallCoulombClosure.Representative.curvature]
  rw [hx i j,hx j i]
  simp only [Ring.lie_def]
  abel

theorem component_mem (hr : 0<r) (i j : Fin 4) (t : ℝ) :
    ∀ᵐ x ∂μ,ConstructedPositiveCurvatureRegularity.component O i j t x∈G.lie := by
  filter_upwards [curvature_mem O hr t,ConstructedPositiveCurvatureRegularity.component_ae O i j t] with x hl he
  rw [he]
  exact hl i j

theorem value_mem (hr : 0<r) (i j : Fin 4) (t : ℝ) : ∀ᵐ x ∂μ,ConstructedCurvatureGradientFields.value O i j t x∈G.lie := by
  by_cases ht : t∈Ioc 0 T
  · rw [ConstructedCurvatureGradientFields.value_at O ht]
    exact component_mem O hr i j t
  · rw [ConstructedCurvatureGradientFields.value_zero O ht]
    filter_upwards [Lp.coeFn_zero (MatrixFiber rank) 2 μ] with x hx
    rw [hx]
    exact G.lie.zero_mem

variable (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
  StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t)) (hr : 0<r)

theorem gradient_mem (i j : Fin 4) (t : ℝ) : ∀ᵐ x ∂μ,∀ k,
    ConstructedCurvatureGradientFields.gradient O hpositive hr i j t x k∈G.lie :=
  WeakGradientLie.gradient_mem G (ball b r) isOpen_ball _ _ (value_mem O hr i j t)
    (ConstructedCurvatureGradientFields.gradient_weak O hpositive hr i j t)

theorem critical_mem (i j : Fin 4) (t : ℝ) : ∀ᵐ x ∂μ,
    ConstructedCurvatureGradientFields.critical O hpositive hr i j t x∈G.lie := by
  filter_upwards [value_mem O hr i j t,ConstructedCurvatureGradientFields.critical_ae O hpositive hr i j t] with x hl he
  rwa [he]

theorem covariant_mem (i j : Fin 4) (t : ℝ) : ∀ᵐ x ∂μ,∀ k,
    ConstructedCurvatureGradientFields.covariant O hpositive hr i j t x k∈G.lie :=
  WeakGradientLie.covariant_mem G (ball b r) isOpen_ball (O.node (projIcc 0 T hT.le t)).connection.four
    _ _ _ (O.node (projIcc 0 T hT.le t)).lie (value_mem O hr i j t)
    (ConstructedCurvatureGradientFields.critical_ae O hpositive hr i j t)
    (ConstructedCurvatureGradientFields.gradient_weak O hpositive hr i j t)

end
end YangMillsUniqueness.ConstructedCurvatureLieFields
