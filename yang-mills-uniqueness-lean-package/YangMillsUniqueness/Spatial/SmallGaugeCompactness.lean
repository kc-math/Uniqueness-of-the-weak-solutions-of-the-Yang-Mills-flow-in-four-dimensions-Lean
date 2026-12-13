import YangMillsUniqueness.Analysis.DiscreteRelativeGenerator
import YangMillsUniqueness.Spatial.BallRellich
import YangMillsUniqueness.Spatial.SmallCoulombClosure
import YangMillsUniqueness.Spatial.WeakGaugeLimit
import YangMillsUniqueness.Gauge.TensorCurvatureLimit

/-!
# Compactness of actual small Coulomb gauge representatives

Strong convergence of the physical L2 connection and curvature produces
a subsequence of actual group-valued gauges converging in H1, with their
small normal Coulomb connections converging in H1 and critical L4.
The limit gauge, its spatial equation, Lie constraint and curvature
identity are constructed. None of them is a premise of the limit theorem.
This is the closedness step for the static small-gauge existence class;
it does not supply the nonlinear openness step of Uhlenbeck's theorem.
-/

namespace YangMillsUniqueness.Spatial.SmallGaugeCompactness

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment DiscreteRelativeGenerator SmallCoulombClosure CoulombBallSobolev HilbertCurvature
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {c : Domain} {r ρ : ℝ} {G : ClosedMatrixGroup rank}
local notation "μₓ" => domainMeasure (ball c r)

theorem isClosed_lieCoefficients (G : ClosedMatrixGroup rank) :
    IsClosed {v : CoefficientFiber rank | ∀ i, v i ∈ G.lie} := by
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro i
  exact G.closed_lie.preimage (PiLp.continuous_apply 2 (fun _ : Fin 4 => MatrixFiber rank) i)

/-- Relative compactness includes construction of the target gauge and
strong convergence of its actual first weak derivative. -/
theorem exists_subsequence (hr : 0 < r)
    (P : ℕ → Node G c r)
    (F : ℕ → Lp (TensorFiber rank) 2 μₓ)
    (A₀ : Lp (CoefficientFiber rank) 2 μₓ) (F₀ : Lp (TensorFiber rank) 2 μₓ)
    (hA : Tendsto (fun n => (P n).physical) atTop (𝓝 A₀))
    (hF : Tendsto F atTop (𝓝 F₀))
    (hb : ∀ n, ‖(P n).connection.four‖ ≤ ρ) (hρ : 8*criticalConstant*ρ ≤ 1)
    (hcurv : ∀ n, (P n).connection.curvature =
      Gauge.TensorCurvatureTransfer.conjugate (P n).gauge.val (F n) (P n).orthogonal.property) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ P₀ : Node G c r,
      P₀.physical = A₀ ∧ ‖P₀.connection.four‖ ≤ ρ ∧
      P₀.connection.curvature = Gauge.TensorCurvatureTransfer.conjugate P₀.gauge.val F₀ P₀.orthogonal.property ∧
      Tendsto (fun n => (P (φ n)).gauge.val) atTop (𝓝 P₀.gauge.val) ∧
      Tendsto (fun n => (P (φ n)).derivative) atTop (𝓝 P₀.derivative) ∧
      Tendsto (fun n => (P (φ n)).connection.two) atTop (𝓝 P₀.connection.two) ∧
      Tendsto (fun n => (P (φ n)).connection.tensor) atTop (𝓝 P₀.connection.tensor) ∧
      Tendsto (fun n => (P (φ n)).connection.four) atTop (𝓝 P₀.connection.four) ∧
      Tendsto (fun n => (P (φ n)).connection.graph) atTop (𝓝 P₀.connection.graph) := by
  obtain ⟨M, _hM, hMbound⟩ :=
    (isBounded_range_of_tendsto (fun n => (P n).physical) hA).exists_pos_norm_le
  let J := FiniteMeasureLp.fourToTwo (V := CoefficientFiber rank) μₓ
  have htwo (n : ℕ) : ‖(P n).connection.two‖ ≤ ‖J‖*ρ := by
    rw [← (P n).connection.fourToTwo]
    exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg J))
  let S := fun n => (P n).gauge.val
  have htarget : ∀ q ∈ range S, ∀ᵐ x ∂μₓ, q x ∈ G.carrier := by
    rintro _ ⟨n, rfl⟩
    exact (P n).gauge.property
  have hgrad : ∀ q ∈ range S, ∃ D : Lp (CoefficientFiber rank) 2 μₓ,
      WeakGradient (ball c r) q D ∧ ‖D‖ ≤ ‖J‖*ρ+M := by
    rintro _ ⟨n, rfl⟩
    refine ⟨(P n).derivative, (P n).weak_gradient, ?_⟩
    exact (OrthogonalFirstOrderLimit.norm_firstOrder_le (P n).orthogonal
      (P n).physical (P n).connection.two).trans
        (add_le_add (htwo n) (hMbound _ (mem_range_self n)))
  obtain ⟨hcompact, hgroup⟩ := BallRellich.compact_target_closure c hr G.isCompact_carrier
    (range S) htarget hgrad
  obtain ⟨S₀, hS₀, φ, hφ, hS⟩ := hcompact.tendsto_subseq
    (fun n => subset_closure (mem_range_self (f := S) n))
  have hG₀ : ∀ᵐ x ∂μₓ, S₀ x ∈ G.carrier := hgroup S₀ hS₀
  let Q₀ : OrthogonalCoefficientAction.Value (rank := rank) (μ := μₓ) :=
    ⟨S₀, hG₀.mono fun _ hx => G.orthogonal _ hx⟩
  have hQ : Tendsto (fun n => (P (φ n)).orthogonal) atTop (𝓝 Q₀) :=
    tendsto_subtype_rng.mpr hS
  have hconj : Tendsto (fun n => (P (φ n)).connection.curvature) atTop
      (𝓝 (Gauge.TensorCurvatureTransfer.conjugate Q₀.val F₀ Q₀.property)) := by
    have h := Gauge.TensorCurvatureLimit.tendsto_conjugate hQ (hF.comp hφ.tendsto_atTop)
    simpa only [hcurv, Function.comp_def, Node.orthogonal] using h
  obtain ⟨R₀, hb₀, hRcurv, hu, hD, hfour, hgraph⟩ :=
    exists_limit_of_curvature hr (fun n => (P (φ n)).connection)
      (fun n => hb (φ n)) hρ _ hconj
  have hAlim := hA.comp hφ.tendsto_atTop
  have hweak := (WeakGaugeLimit.weakGauge_of_strong_tendsto (ball c r)
    (fun n => (P (φ n)).orthogonal.property) (fun n => (P (φ n)).weak_equation)
    hS hAlim hu).2
  have hLie : ∀ᵐ x ∂μₓ, ∀ i, R₀.four x i ∈ G.lie :=
    ClosedTargetLimit.ae_mem_of_tendsto (isClosed_lieCoefficients G)
      (fun n => (P (φ n)).lie) hfour
  let P₀ : Node G c r := ⟨⟨S₀, hG₀⟩, A₀, R₀, hweak, hLie⟩
  have hderiv : Tendsto (fun n => (P (φ n)).derivative) atTop (𝓝 P₀.derivative) := by
    have h := WeakGaugeLimit.tendsto_gradientLp (fun n => (P (φ n)).orthogonal.property)
      P₀.orthogonal.property hS hAlim hu
    simpa only [Node.derivative, OrthogonalFirstOrderLimit.firstOrder_eq_gradientLp,
      Function.comp_def, P₀] using h
  exact ⟨φ, hφ, P₀, rfl, hb₀, hRcurv, hS, hderiv, hu, hD, hfour, hgraph⟩

end
end YangMillsUniqueness.Spatial.SmallGaugeCompactness
