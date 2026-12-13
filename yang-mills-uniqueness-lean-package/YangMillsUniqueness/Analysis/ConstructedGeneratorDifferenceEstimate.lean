import YangMillsUniqueness.Analysis.ConstructedGeneratorDifferenceFields
import YangMillsUniqueness.Analysis.QuadraticAbsorption

/-! The actual evolution equation, exact Euclidean orthogonality and
small Coulomb branch give a velocity and generator-gradient comparison.
The forcing is the actual transformed physical velocity. Its further
identification and estimates through curvature derivatives are separate
obligations; no such estimate is supplied as an analytic hypothesis. -/

namespace YangMillsUniqueness.ConstructedGeneratorDifferenceEstimate
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ConstructedGeneratorDifferenceFields
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A B : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F H : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W Z : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (U : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (V : ConstructedCoulombTemporal.Output G b r T ρ hT B H S₀ Z)
local notation "μ" => domainMeasure (ball b r)
local notation "ν" => volume.restrict (Ioo (0 : ℝ) T)

theorem residual_eq : ∀ᵐ t ∂ν, residual U V t=forcing U V t+
    WeakNeumannSolver.bracketL μ (U.node (projIcc 0 T hT.le t)).connection.four (critical U V t)+
    WeakNeumannSolver.bracketL μ (connectionDifference U V t) (V.temporal.critical t) := by
  have hU := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
    (ConstructedTemporalEvolutionFields.velocity_eq U)
  have hV := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
    (ConstructedTemporalEvolutionFields.velocity_eq V)
  have hcu := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
    (Lp.coeFn_add U.temporal.spatial (ConstructedTemporalEvolutionFields.bracket U))
  have hcv := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
    (Lp.coeFn_add V.temporal.spatial (ConstructedTemporalEvolutionFields.bracket V))
  have hbu := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
    (ConstructedTemporalEvolutionFields.bracket_ae U)
  have hbv := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
    (ConstructedTemporalEvolutionFields.bracket_ae V)
  filter_upwards [hU,hV,hcu,hcv,hbu,hbv] with t hu hv hcu hcv hbu hbv
  change ConstructedTemporalEvolutionFields.covariant U t=_ at hcu
  change ConstructedTemporalEvolutionFields.covariant V t=_ at hcv
  simp only [Pi.add_apply] at hcu hcv
  dsimp only [ConstructedGeneratorDifferenceFields.residual,velocity,gradient,
    ConstructedGeneratorDifferenceFields.forcing,critical,connectionDifference]
  rw [hu,hv,hcu,hcv,hbu,hbv]
  simp only [map_sub,sub_apply]
  abel

theorem small_bracket_bound (hr : 0<r) (hρ : 8*CoulombBallSobolev.criticalConstant*ρ≤1) :
    ∀ᵐ t ∂ν, ‖WeakNeumannSolver.bracketL μ
      (U.node (projIcc 0 T hT.le t)).connection.four (critical U V t)‖≤(1/2)*‖gradient U V t‖ := by
  filter_upwards [critical_bound U V hr] with t hb
  have hρ0 : 0≤ρ := (norm_nonneg _).trans (U.small (projIcc 0 T hT.le t))
  calc
    _ ≤ 2*‖(U.node (projIcc 0 T hT.le t)).connection.four‖*‖critical U V t‖ :=
      WeakNeumannSolver.norm_bracketL_le _ _ _
    _ ≤ 2*ρ*‖critical U V t‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (U.small _) (by norm_num)) (norm_nonneg _)
    _ ≤ 2*ρ*((17*(SmoothBallSobolev.smoothConstant : ℝ))*‖gradient U V t‖) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) hρ0)
    _ = ((34*(SmoothBallSobolev.smoothConstant : ℝ))*ρ)*‖gradient U V t‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (ConstructedCoulombTemporal.temporal_smallness hρ) (norm_nonneg _)

theorem residual_bound (hr : 0<r) (hρ : 8*CoulombBallSobolev.criticalConstant*ρ≤1) :
    ∀ᵐ t ∂ν, ‖residual U V t‖≤2*‖forcing U V t‖+
      4*‖connectionDifference U V t‖*‖V.temporal.critical t‖ := by
  filter_upwards [residual_eq U V,small_bracket_bound U V hr hρ,gradient_le_residual U V] with t he hs hg
  have hb : ‖residual U V t‖≤‖forcing U V t‖+(1/2)*‖residual U V t‖+
      2*‖connectionDifference U V t‖*‖V.temporal.critical t‖ := by
    calc
      _ = ‖forcing U V t+WeakNeumannSolver.bracketL μ
          (U.node (projIcc 0 T hT.le t)).connection.four (critical U V t)+
          WeakNeumannSolver.bracketL μ (connectionDifference U V t) (V.temporal.critical t)‖ := congrArg norm he
      _ ≤ (‖forcing U V t‖+‖WeakNeumannSolver.bracketL μ
          (U.node (projIcc 0 T hT.le t)).connection.four (critical U V t)‖)+
          ‖WeakNeumannSolver.bracketL μ (connectionDifference U V t) (V.temporal.critical t)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ _ := add_le_add (add_le_add_right (hs.trans (by gcongr)) _)
        (WeakNeumannSolver.norm_bracketL_le _ _ _)
  linarith

theorem energy_bound (hr : 0<r) (hρ : 8*CoulombBallSobolev.criticalConstant*ρ≤1) :
    ∀ᵐ t ∂ν, ‖velocity U V t‖^2+‖gradient U V t‖^2≤8*‖forcing U V t‖^2+
      32*‖connectionDifference U V t‖^2*‖V.temporal.critical t‖^2 := by
  filter_upwards [residual_bound U V hr hρ,pythagorean U V] with t hb hp
  calc
    _ = ‖residual U V t‖^2 := hp
    _ ≤ 2*(2*‖forcing U V t‖)^2+2*(4*‖connectionDifference U V t‖*‖V.temporal.critical t‖)^2 :=
      QuadraticAbsorption.square_sum (norm_nonneg _) (by positivity) (by positivity) hb
    _ = _ := by ring

theorem branch_small (hρ : 8*CoulombBallSobolev.criticalConstant*ρ≤1) (t : ℝ) :
    4*CoulombBallSobolev.criticalConstant*
      (‖(U.node (projIcc 0 T hT.le t)).connection.four‖+
        ‖(V.node (projIcc 0 T hT.le t)).connection.four‖)≤1 := by
  have hb := mul_le_mul_of_nonneg_left
    (add_le_add (U.small (projIcc 0 T hT.le t)) (V.small (projIcc 0 T hT.le t)))
    (mul_nonneg (by norm_num : (0 : ℝ)≤4) CoulombBallSobolev.criticalConstant_nonneg)
  nlinarith

theorem connection_difference_bound (hr : 0<r) (hρ : 8*CoulombBallSobolev.criticalConstant*ρ≤1) (t : ℝ) :
    ‖connectionDifference U V t‖≤2*CoulombBallSobolev.criticalConstant*‖curvatureDifference U V t‖ :=
  ((U.node (projIcc 0 T hT.le t)).connection.difference_bounds hr
    (V.node (projIcc 0 T hT.le t)).connection (branch_small U V hρ t)).2.2

theorem curvature_energy_bound (hr : 0<r) (hρ : 8*CoulombBallSobolev.criticalConstant*ρ≤1) :
    ∀ᵐ t ∂ν, ‖velocity U V t‖^2+‖gradient U V t‖^2≤8*‖forcing U V t‖^2+
      128*CoulombBallSobolev.criticalConstant^2*‖curvatureDifference U V t‖^2*‖V.temporal.critical t‖^2 := by
  filter_upwards [energy_bound U V hr hρ] with t he
  have hC := CoulombBallSobolev.criticalConstant_nonneg
  have hb := (sq_le_sq₀ (norm_nonneg _) (by positivity :
      0≤2*CoulombBallSobolev.criticalConstant*‖curvatureDifference U V t‖)).mpr
    (connection_difference_bound U V hr hρ t)
  calc
    _ ≤ _ := he
    _ ≤ 8*‖forcing U V t‖^2+32*(2*CoulombBallSobolev.criticalConstant*‖curvatureDifference U V t‖)^2*
        ‖V.temporal.critical t‖^2 := by gcongr
    _ = _ := by ring

end
end YangMillsUniqueness.ConstructedGeneratorDifferenceEstimate
