import YangMillsUniqueness.Analysis.SmallCoulombPath
import YangMillsUniqueness.Analysis.DiscreteGaugeSampling
import YangMillsUniqueness.Analysis.ContinuousTimeLpTest
import YangMillsUniqueness.Gauge.TensorCurvatureLimit

/-!
# Strong Sobolev closure of the actual discrete temporal gauge construction

Sampling the previously constructed uniform gauge limit gives the same
gauge at every time. Actual node covariance and physical L2 curvature
continuity give strong limits of the full conjugated curvature tensor.
Small-Coulomb completeness constructs the H1/L4 canonical connection,
including endpoints, and proves its strong graph continuity. The static
small regular nodes and their actual covariance are explicit inputs.
-/

namespace YangMillsUniqueness.DiscreteSmallCoulombPath

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace HilbertCurvature CoulombBallSobolev SmallCoulombClosure
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}

theorem exists_continuous_graph (hr : 0 < r) {T E ρ : ℝ} (hT : 0 < T)
    (time : ℕ → ℕ → ℝ) (S : ℕ → ℕ → Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (Rnode : ℕ → ℕ → Representative (rank := rank) c r) (N : ℕ → ℕ)
    (htime : ∀ m, StrictMono (time m)) (hstart : ∀ m, time m 0 = 0)
    (hfinish : ∀ m, time m (N m) = T)
    (mesh : ℕ → ℝ) (hmesh : ∀ m j, j < N m → time m (j+1)-time m j ≤ mesh m)
    (hmeshlim : Tendsto mesh atTop (𝓝 0))
    (henergy : ∀ m, (∑ j ∈ Finset.range (N m), ‖S m (j+1)-S m j‖^2/(time m (j+1)-time m j)) ≤ E)
    (A : C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))))
    (F : C(Icc (0 : ℝ) T, Lp (TensorFiber rank) 2 (domainMeasure (ball c r))))
    (hnodeO : ∀ m j, j ≤ N m → ∀ᵐ x ∂domainMeasure (ball c r),
      S m j x*MatrixFiber.transpose (S m j x) = 1)
    (hnodeGauge : ∀ m j, j ≤ N m → WeakGradient (ball c r) (S m j)
      (fun x => GaugeGradientBound.firstOrder (S m j x)
        (ContinuousTimeLpTest.clamped hT.le A (time m j) x) ((Rnode m j).two x)))
    (hnodeCurvature : ∀ m j (hj : j ≤ N m), (Rnode m j).curvature =
      Gauge.TensorCurvatureTransfer.conjugate (S m j)
        (ContinuousTimeLpTest.clamped hT.le F (time m j)) (hnodeO m j hj))
    (hbound : ∀ m j, j ≤ N m → ‖(Rnode m j).four‖ ≤ ρ)
    (hρ : 8*criticalConstant*ρ ≤ 1)
    (f : C(Icc (0 : ℝ) T, Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))))
    (D : Icc (0 : ℝ) T → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hD : ∀ t, WeakGradient (ball c r) (f t) (D t))
    (hfO : ∀ t, ∀ᵐ x ∂domainMeasure (ball c r), f t x*MatrixFiber.transpose (f t x) = 1)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : TendstoUniformly (fun m (t : Icc (0 : ℝ) T) =>
      DiscreteInterpolation.path (time (φ m)) (S (φ m)) (N (φ m)) t) f atTop) :
    ∃ R : Icc (0 : ℝ) T → Representative (rank := rank) c r,
      (∀ t, (R t).two = OrthogonalConnectionTransform.gauged ⟨f t, hfO t⟩ (A t) (D t)) ∧
      (∀ t, ‖(R t).four‖ ≤ ρ) ∧
      (∀ t, (R t).curvature = Gauge.TensorCurvatureTransfer.conjugate (f t) (F t) (hfO t)) ∧
      Continuous (fun t => (R t).two) ∧ Continuous (fun t => (R t).tensor) ∧
      Continuous (fun t => (R t).four) ∧ Continuous (fun t => (R t).graph) ∧ Continuous D := by
  let Q : C(Icc (0 : ℝ) T, OrthogonalCoefficientAction.Value (rank := rank)
      (μ := domainMeasure (ball c r))) := ⟨fun t => ⟨f t, hfO t⟩, f.continuous.subtype_mk _⟩
  have hK : Continuous (fun t : Icc (0 : ℝ) T =>
      Gauge.TensorCurvatureTransfer.conjugate (Q t).val (F t) (Q t).property) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact Gauge.TensorCurvatureLimit.tendsto_conjugate (rank := rank) (μ := domainMeasure (ball c r))
      (Q.continuous.tendsto t) (F.continuous.tendsto t)
  let K : C(Icc (0 : ℝ) T, Lp (TensorFiber rank) 2 (domainMeasure (ball c r))) :=
    ⟨fun t => Gauge.TensorCurvatureTransfer.conjugate (Q t).val (F t) (Q t).property, hK⟩
  let j : Icc (0 : ℝ) T → ℕ → ℕ := fun t m => DiscreteGaugeSampling.cellIndex hT
    (time (φ m)) (N (φ m)) (hstart (φ m)) (hfinish (φ m)) t
  have hj (t : Icc (0 : ℝ) T) (m : ℕ) : j t m < N (φ m) :=
    (DiscreteGaugeSampling.cellIndex_spec hT (time (φ m)) (N (φ m))
      (hstart (φ m)) (hfinish (φ m)) t).1
  let Sn : Icc (0 : ℝ) T → ℕ → OrthogonalCoefficientAction.Value (rank := rank)
      (μ := domainMeasure (ball c r)) := fun t m =>
    ⟨S (φ m) (j t m), hnodeO (φ m) (j t m) (hj t m).le⟩
  let Rn := fun t m => Rnode (φ m) (j t m)
  let An := fun t m => ContinuousTimeLpTest.clamped hT.le A (time (φ m) (j t m))
  have hsample (t : Icc (0 : ℝ) T) := DiscreteGaugeSampling.sampled_nodes_converge hT time S N
    htime hstart hfinish mesh hmesh hmeshlim henergy hφ hlim t
  have hSn (t : Icc (0 : ℝ) T) : Tendsto (Sn t) atTop (𝓝 (Q t)) :=
    tendsto_subtype_rng.mpr (hsample t).2
  have hAn (t : Icc (0 : ℝ) T) : Tendsto (An t) atTop (𝓝 (A t)) := by
    simpa only [An, j, Function.comp_def, ContinuousTimeLpTest.clamped, projIcc_val] using
      ((ContinuousTimeLpTest.continuous_clamped hT.le A).tendsto (t : ℝ)).comp (hsample t).1
  have hFn (t : Icc (0 : ℝ) T) : Tendsto (fun m => (Rn t m).curvature) atTop (𝓝 (K t)) := by
    have hphys : Tendsto (fun m => ContinuousTimeLpTest.clamped hT.le F (time (φ m) (j t m)))
        atTop (𝓝 (F t)) := by
      simpa only [j, Function.comp_def, ContinuousTimeLpTest.clamped, projIcc_val] using
        ((ContinuousTimeLpTest.continuous_clamped hT.le F).tendsto (t : ℝ)).comp (hsample t).1
    have hh := Gauge.TensorCurvatureLimit.tendsto_conjugate (hSn t) hphys
    have he (m : ℕ) : (Rn t m).curvature = Gauge.TensorCurvatureTransfer.conjugate
        (Sn t m).val (ContinuousTimeLpTest.clamped hT.le F (time (φ m) (j t m))) (Sn t m).property :=
      hnodeCurvature (φ m) (j t m) (hj t m).le
    simpa only [← he, K, ContinuousMap.coe_mk] using hh
  exact SmallCoulombPath.exists_continuous_graph hr Q A D hD K Rn Sn An
    (fun t m => hbound (φ m) (j t m) (hj t m).le) hρ hSn hAn hFn
    (fun t m => hnodeGauge (φ m) (j t m) (hj t m).le)

end
end YangMillsUniqueness.DiscreteSmallCoulombPath
