import YangMillsUniqueness.Analysis.IntervalCoulombTemporal
import YangMillsUniqueness.Analysis.NormalizedTemporalGaugeLimit
import YangMillsUniqueness.Analysis.SmallCoulombTrace
import YangMillsUniqueness.Gauge.ClosedGroupCoulomb

/-!
# Temporal evolution of the constructed normalized Coulomb limit

Actual selected small Coulomb nodes construct the continuous gauge and
the same strong H1/L4 connection. Their physical velocity and minimizing
rotations supply the same mean-zero generator. The relative-difference
theorem then constructs its spatial derivative and the actual Coulomb
connection velocity. No temporal equation or regularity of the limiting
Coulomb connection is an input. Static small-node existence remains open.
-/

namespace YangMillsUniqueness.ConstructedCoulombTemporal

noncomputable section
open MeasureTheory Geometry Spatial Filter Set Metric
open WeakCoulombAlignment DiscreteRelativeGenerator SmallCoulombClosure CoulombBallSobolev HilbertCurvature
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r T ρ C : ℝ} {G : ClosedMatrixGroup rank}
local notation "μₓ" => domainMeasure (ball c r)

theorem temporal_smallness (hρ : 8*criticalConstant*ρ ≤ 1) :
    (34*(SmoothBallSobolev.smoothConstant : ℝ))*ρ ≤ 1/2 := by
  dsimp only [criticalConstant] at hρ
  nlinarith

theorem logarithm_eq_generator (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, Lp (MatrixFiber rank) 2 μₓ))
    (hfG : ∀ t, ∀ᵐ x ∂μₓ, f t x ∈ G.carrier)
    (S₀ : Lp (MatrixFiber rank) 2 μₓ)
    (v s : Lp (Lp (MatrixFiber rank) 2 μₓ) 2 (volume : Measure ℝ))
    (hs : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ∀ᵐ x ∂μₓ, s t x = MatrixFiber.transpose (DiscreteTemporalRegularity.extendPath f S₀ t x)*v t x) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ClosedGroupLogarithmLp.logarithm G
        ⟨f (projIcc 0 T hT t), hfG _⟩ (v t) = s t := by
  filter_upwards [hs, ae_restrict_mem measurableSet_Ioo] with t hst ht
  have he : f (projIcc 0 T hT t) = DiscreteTemporalRegularity.extendPath f S₀ t := by
    rw [projIcc_of_mem hT ⟨ht.1.le, ht.2.le⟩,
      DiscreteTemporalRegularity.extendPath_of_mem f S₀ t ⟨ht.1.le, ht.2.le⟩]
  apply Lp.ext
  filter_upwards [ClosedGroupLogarithmLp.logarithm_ae G
    ⟨f (projIcc 0 T hT t), hfG _⟩ (v t), hst] with x hx hy
  change _ = MatrixFiber.transpose (f (projIcc 0 T hT t) x)*v t x at hx
  rw [← he] at hy
  exact hx.trans hy.symm

theorem mean_zero_logarithm (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, Lp (MatrixFiber rank) 2 μₓ))
    (hfG : ∀ t, ∀ᵐ x ∂μₓ, f t x ∈ G.carrier)
    (S₀ : Lp (MatrixFiber rank) 2 μₓ)
    (v s : Lp (Lp (MatrixFiber rank) 2 μₓ) 2 (volume : Measure ℝ))
    (hm : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), (∫ x, s t x ∂μₓ) = 0)
    (hs : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ∀ᵐ x ∂μₓ, s t x = MatrixFiber.transpose (DiscreteTemporalRegularity.extendPath f S₀ t x)*v t x) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (∫ x, ClosedGroupLogarithmLp.logarithm G
        ⟨f (projIcc 0 T hT t), hfG _⟩ (v t) x ∂μₓ) = 0 := by
  filter_upwards [hm, logarithm_eq_generator hT f hfG S₀ v s hs] with t hmt hst
  rw [hst]
  exact hmt

/-- The canonical strong Sobolev representative forms an actual group
node. Lie membership follows from weak tangency of the same gauge. -/
def nodeOfCanonical (hr : 0 < r)
    (S : ClosedGroupLogarithmLp.Value (μ := μₓ) G)
    (A D : Lp (CoefficientFiber rank) 2 μₓ)
    (hA : ∀ᵐ x ∂μₓ, ∀ i, A x i ∈ G.lie)
    (hD : WeakGradient (ball c r) S.val D)
    (R : Representative (rank := rank) c r)
    (he : R.two = OrthogonalConnectionTransform.gauged
      ⟨S.val, S.property.mono (fun _ hx => G.orthogonal _ hx)⟩ A D) : Node G c r := by
  let Q : OrthogonalCoefficientAction.Value (rank := rank) (μ := μₓ) :=
    ⟨S.val, S.property.mono (fun _ hx => G.orthogonal _ hx)⟩
  have hd : D =ᵐ[μₓ] fun x => GaugeGradientBound.firstOrder (S.val x) (A x) (R.two x) := by
    have hg : OrthogonalFirstOrderLimit.firstOrder Q A R.two = D := by
      rw [he, OrthogonalConnectionTransform.firstOrder_gauged]
    have hh := OrthogonalFirstOrderLimit.firstOrder_ae Q A R.two
    rw [hg] at hh
    exact hh
  have hrel : ∀ᵐ x ∂μₓ, ∀ i, D x i = S.val x*R.two x i-A x i*S.val x := by
    filter_upwards [hd] with x hx
    intro i
    exact congrArg (fun z : CoefficientFiber rank => z i) hx
  have hl := Gauge.ClosedGroupCoulomb.transformed_mem_lie G hr A hA S D R.two hD hrel
  exact ⟨S, A, R, SmoothWeakGradient.weakGradient_congr hD (EventuallyEq.refl _ _) hd,
    by
      filter_upwards [hl, R.four_ae, R.two_ae] with x hx hf ht
      rw [hf, ← ht]
      exact hx⟩

/-- The discrete input uses actual nodes, actual physical sampling and
curvature covariance. Neither a limiting path nor its generator is given. -/
structure Data (G : ClosedMatrixGroup rank) (c : Domain) (r T ρ C : ℝ) (hT : 0 < T)
    (A : C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))))
    (F : C(Icc (0 : ℝ) T, Lp (TensorFiber rank) 2 (domainMeasure (ball c r))))
    (S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) where
  time : ℕ → ℕ → ℝ
  node : ℕ → ℕ → Node G c r
  count : ℕ → ℕ
  strict : ∀ m, StrictMono (time m)
  start : ∀ m, time m 0 = 0
  finish : ∀ m, time m (count m) = T
  mesh : ℕ → ℝ
  mesh_bound : ∀ m j, j < count m → time m (j+1)-time m j ≤ mesh m
  mesh_zero : Tendsto mesh atTop (𝓝 0)
  physical : ∀ m j, j ≤ count m → (node m j).physical =
    ContinuousTimeLpTest.clamped hT.le A (time m j)
  curvature : ∀ m j, j ≤ count m → (node m j).connection.curvature =
    Gauge.TensorCurvatureTransfer.conjugate (node m j).gauge.val
      (ContinuousTimeLpTest.clamped hT.le F (time m j)) (node m j).orthogonal.property
  small : ∀ m j, j ≤ count m → ‖(node m j).connection.four‖ ≤ ρ
  stability : ∀ m j, j < count m → ‖(node m (j+1)).gauge.val-(node m j).gauge.val‖ ≤
    C*‖(node m (j+1)).physical-(node m j).physical‖
  minimizing : ∀ m j, j < count m → ∀ b ∈ G.carrier,
    (∫ x, ‖MatrixFiber.transpose ((node m j).gauge.val x)*(node m (j+1)).gauge.val x-1‖^2
      ∂domainMeasure (ball c r)) ≤
    ∫ x, ‖MatrixFiber.transpose ((node m j).gauge.val x)*(node m (j+1)).gauge.val x-b‖^2
      ∂domainMeasure (ball c r)
  initial : ∀ m, (node m 0).gauge.val = S₀

structure Output (G : ClosedMatrixGroup rank) (c : Domain) (r T ρ : ℝ) (hT : 0 < T)
    (A : C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))))
    (F : C(Icc (0 : ℝ) T, Lp (TensorFiber rank) 2 (domainMeasure (ball c r))))
    (S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) 2 (volume : Measure ℝ)) where
  node : Icc (0 : ℝ) T → Node G c r
  gauge_continuous : Continuous (fun t => (node t).gauge)
  physical_continuous : Continuous (fun t => (node t).physical)
  four_continuous : Continuous (fun t => (node t).connection.four)
  graph_continuous : Continuous (fun t => (node t).connection.graph)
  small : ∀ t, ‖(node t).connection.four‖ ≤ ρ
  physical : ∀ t, (node t).physical = A t
  curvature : ∀ t, (node t).connection.curvature =
    Gauge.TensorCurvatureTransfer.conjugate (node t).gauge.val (F t) (node t).orthogonal.property
  initial : (node ⟨0, le_rfl, hT.le⟩).gauge.val = S₀
  velocity : Lp (Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) 2 (volume : Measure ℝ)
  gauge_primitive : ∀ t : Icc (0 : ℝ) T, (node t).gauge.val-S₀ = ∫ u in 0..(t : ℝ), velocity u
  generator : Lp (Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) 2 (volume : Measure ℝ)
  generator_logarithm : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    generator t = ClosedGroupLogarithmLp.logarithm G (node (projIcc 0 T hT.le t)).gauge (velocity t)
  generator_mean_zero : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    (∫ x, generator t x ∂domainMeasure (ball c r)) = 0
  generator_mem_lie : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    ∀ᵐ x ∂domainMeasure (ball c r), generator t x ∈ G.lie
  temporal : CoulombTemporalRegularity.Result
    (IntervalCoulombTemporal.fromInterval hT.le node gauge_continuous physical_continuous four_continuous small)
    T (ClampedPrimitive.cut T velocity) (ClampedPrimitive.cut T W)

/-- Actual normalized discrete gauges construct a strong Sobolev path
and its genuine temporal evolution on the same interval. -/
theorem nonempty_output (hr : 0 < r) (hT : 0 < T) (hC : 0 ≤ C)
    (hρ : 8*criticalConstant*ρ ≤ 1)
    (A : C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 μₓ))
    (F : C(Icc (0 : ℝ) T, Lp (TensorFiber rank) 2 μₓ))
    (hALie : ∀ t, ∀ᵐ x ∂μₓ, ∀ i, A t x i ∈ G.lie)
    (S₀ : Lp (MatrixFiber rank) 2 μₓ)
    (W : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 (volume : Measure ℝ))
    (hW : ∀ t : Icc (0 : ℝ) T, A t-A ⟨0, le_rfl, hT.le⟩ = ∫ u in 0..(t : ℝ), W u)
    (B : Data G c r T ρ C hT A F S₀) : Nonempty (Output G c r T ρ hT A F S₀ W) := by
  let q := ClampedPrimitive.cut T W
  let S := fun m j => (B.node m j).gauge.val
  let a := fun m j => (B.node m j).physical
  have hq : MemLp q 2 (volume.restrict (Icc (0 : ℝ) T)) :=
    (Lp.memLp q).mono_measure Measure.restrict_le_self
  have hprim (t : ℝ) : ContinuousTimeLpTest.clamped hT.le A t-A ⟨0, le_rfl, hT.le⟩ =
      ∫ u in 0..t, q u := ClampedPrimitive.primitive hT.le A W hW t
  have hinc (m j : ℕ) (hj : j < B.count m) :
      a m (j+1)-a m j = ∫ u in B.time m j..B.time m (j+1), q u := by
    change (B.node m (j+1)).physical-(B.node m j).physical = _
    rw [B.physical m (j+1) (Nat.succ_le_of_lt hj), B.physical m j hj.le]
    exact TimeDifferenceQuotient.primitive_increment q hprim _ _
  have hlocal (m j : ℕ) (hj : j < B.count m) :
      MemLp q 2 (volume.restrict (Icc (B.time m j) (B.time m (j+1)))) := by
    apply hq.mono_measure
    apply Measure.restrict_mono_set
    apply Icc_subset_Icc
    · rw [← B.start m]
      exact (B.strict m).monotone (Nat.zero_le j)
    · exact ((B.strict m).monotone (Nat.succ_le_of_lt hj)).trans_eq (B.finish m)
  have henergy (m : ℕ) : (∑ j ∈ Finset.range (B.count m),
      ‖S m (j+1)-S m j‖^2/(B.time m (j+1)-B.time m j)) ≤ C^2*(∫ u in 0..T, ‖q u‖^2) := by
    simpa only [B.start m, B.finish m] using
      DiscreteGroupLimit.discrete_energy_le_physical_energy hC (B.strict m)
        (hlocal m) (hinc m) (B.stability m)
  let M := ‖FiniteMeasureLp.fourToTwo (V := CoefficientFiber rank) μₓ‖*ρ+‖A‖
  have hnodegrad (m j : ℕ) (hj : j ≤ B.count m) :
      ∃ D : Lp (CoefficientFiber rank) 2 μₓ, WeakGradient (ball c r) (S m j) D ∧ ‖D‖ ≤ M := by
    refine ⟨(B.node m j).derivative, (B.node m j).weak_gradient, ?_⟩
    have hb : ‖(B.node m j).connection.two‖ ≤
        ‖FiniteMeasureLp.fourToTwo (V := CoefficientFiber rank) μₓ‖*ρ := by
      rw [← (B.node m j).connection.fourToTwo]
      exact ((FiniteMeasureLp.fourToTwo (V := CoefficientFiber rank) μₓ).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (B.small m j hj) (norm_nonneg _))
    have hA : ‖(B.node m j).physical‖ ≤ ‖A‖ := by
      rw [B.physical m j hj]
      exact A.norm_coe_le_norm _
    exact (OrthogonalFirstOrderLimit.norm_firstOrder_le (B.node m j).orthogonal
      (B.node m j).physical (B.node m j).connection.two).trans (add_le_add hb hA)
  obtain ⟨f, φ, v, D, s, hφ, hlim, hf₀, hfG, _hDm, hD, _hDb, _hDlp, _hv,
    _hsb, _hsv, _hsn, hmean, hseq, l, _hl, _hle, _hweak, hrep, _hreg⟩ :=
    NormalizedTemporalGaugeLimit.exists_path_with_mean_zero_generator G c hr hT hC
      B.time S a B.count B.strict B.start B.finish q hq hinc B.stability hnodegrad
      (fun m j _ => (B.node m j).gauge.property) B.minimizing B.mesh B.mesh_bound B.mesh_zero S₀ B.initial
  have hfO (t : Icc (0 : ℝ) T) : ∀ᵐ x ∂μₓ, f t x*MatrixFiber.transpose (f t x) = 1 :=
    (hfG t).mono (fun _ hx => G.orthogonal _ hx)
  have hnO (m j : ℕ) (_hj : j ≤ B.count m) : ∀ᵐ x ∂μₓ,
      S m j x*MatrixFiber.transpose (S m j x) = 1 := (B.node m j).orthogonal.property
  have hnGauge (m j : ℕ) (hj : j ≤ B.count m) : WeakGradient (ball c r) (S m j)
      (fun x => GaugeGradientBound.firstOrder (S m j x)
        (ContinuousTimeLpTest.clamped hT.le A (B.time m j) x) ((B.node m j).connection.two x)) := by
    have hh := (B.node m j).weak_equation
    rw [B.physical m j hj] at hh
    exact hh
  obtain ⟨R, he, hb, hF, _htwo, _htensor, hfour, hgraph, _hDc⟩ :=
    DiscreteSmallCoulombPath.exists_continuous_graph hr hT B.time S
      (fun m j => (B.node m j).connection) B.count B.strict B.start B.finish
      B.mesh B.mesh_bound B.mesh_zero henergy A F hnO hnGauge B.curvature B.small hρ f D hD hfO hφ hlim
  let N : Icc (0 : ℝ) T → Node G c r := fun t =>
    nodeOfCanonical hr ⟨f t, hfG t⟩ (A t) (D t) (hALie t) (hD t) (R t) (he t)
  have hg : Continuous (fun t => (N t).gauge) := f.continuous.subtype_mk _
  have hAc : Continuous (fun t => (N t).physical) := A.continuous
  have h4 : Continuous (fun t => (N t).connection.four) := hfour
  have hbound (t : Icc (0 : ℝ) T) : ‖(N t).connection.four‖ ≤ ρ := hb t
  have hvprim (t : Icc (0 : ℝ) T) : (N t).gauge.val-(N ⟨0, le_rfl, hT.le⟩).gauge.val =
      ∫ u in 0..(t : ℝ), v u := by
    change f t-f ⟨0, le_rfl, hT.le⟩ = _
    rw [hf₀]
    exact hrep t
  have hm := mean_zero_logarithm hT.le f hfG S₀ v s hmean
    (hseq.mono fun t ht => ht.2.mono fun x hx => hx.1)
  obtain ⟨E⟩ := IntervalCoulombTemporal.nonempty_result hT.le N hg hAc h4 hbound hr
    (temporal_smallness hρ) v W hvprim hW hm
  exact ⟨{
    node := N
    gauge_continuous := hg
    physical_continuous := hAc
    four_continuous := h4
    graph_continuous := hgraph
    small := hbound
    physical := fun _ => rfl
    curvature := hF
    initial := hf₀
    velocity := v
    gauge_primitive := hrep
    generator := s
    generator_logarithm := (logarithm_eq_generator hT.le f hfG S₀ v s
      (hseq.mono fun t ht => ht.2.mono fun x hx => hx.1)).mono fun _ ht => ht.symm
    generator_mean_zero := hmean
    generator_mem_lie := hseq.mono fun t ht => ht.2.mono fun x hx => hx.2.1
    temporal := E }⟩

namespace Output
variable {hT : 0 < T}
    {A : C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))}
    {F : C(Icc (0 : ℝ) T, Lp (TensorFiber rank) 2 (domainMeasure (ball c r)))}
    {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))}
    {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) 2 (volume : Measure ℝ)}
    (O : Output G c r T ρ hT A F S₀ W)

def intervalPath : RelativeGaugePath.Path G c r
    ‖IntervalCoulombTemporal.physicalMap O.node O.physical_continuous‖ ρ :=
  IntervalCoulombTemporal.fromInterval hT.le O.node O.gauge_continuous
    O.physical_continuous O.four_continuous O.small

def temporalGenerator : Lp (Lp (MatrixFiber rank) 2 μₓ) 2 (volume.restrict (Icc (0 : ℝ) T)) :=
  RelativeQuotientCompactness.generator O.intervalPath T (ClampedPrimitive.cut T O.velocity)

/-- The generator used for the temporal PDE is the same normalized
generator retained from compactness, not a newly extracted witness. -/
theorem temporalGenerator_eq : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    O.temporalGenerator t = O.generator t := by
  have hg := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
    (RelativeQuotientCompactness.generator_ae O.intervalPath T (ClampedPrimitive.cut T O.velocity))
  filter_upwards [hg, ae_restrict_of_ae (ClampedPrimitive.cut_ae T O.velocity),
    ae_restrict_mem measurableSet_Ioo, O.generator_logarithm] with t ht hc hI hl
  change O.temporalGenerator t = ClosedGroupLogarithmLp.logarithm G
    (O.node (projIcc 0 T hT.le t)).gauge (ClampedPrimitive.cut T O.velocity t) at ht
  rw [ht, hc, indicator_of_mem (show t ∈ Icc 0 T from ⟨hI.1.le, hI.2.le⟩)]
  exact hl.symm

theorem temporalGenerator_mean_zero : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    (∫ x, O.temporalGenerator t x ∂μₓ) = 0 := by
  filter_upwards [O.temporalGenerator_eq, O.generator_mean_zero] with t ht hm
  rw [ht]
  exact hm

theorem temporalGenerator_mem_lie : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    ∀ᵐ x ∂μₓ, O.temporalGenerator t x ∈ G.lie := by
  filter_upwards [O.temporalGenerator_eq, O.generator_mem_lie] with t ht hl
  rw [ht]
  exact hl

theorem critical_generator_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    O.temporal.critical t =ᵐ[μₓ] O.generator t := by
  have hc := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self) O.temporal.compatible
  filter_upwards [hc, O.temporalGenerator_eq] with t ht he
  change O.temporal.critical t =ᵐ[μₓ] O.temporalGenerator t at ht
  rwa [he] at ht

theorem critical_mean_zero : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    (∫ x, O.temporal.critical t x ∂μₓ) = 0 := by
  filter_upwards [O.critical_generator_ae, O.generator_mean_zero] with t ht hm
  exact (integral_congr_ae ht).trans hm

theorem critical_mem_lie : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    ∀ᵐ x ∂μₓ, O.temporal.critical t x ∈ G.lie := by
  filter_upwards [O.critical_generator_ae, O.generator_mem_lie] with t ht hl
  filter_upwards [ht, hl] with x hx hg
  rwa [hx]

theorem generator_reconstruct : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    ∀ᵐ x ∂μₓ, O.velocity t x = (O.node (projIcc 0 T hT.le t)).gauge.val x*O.generator t x := by
  filter_upwards [O.generator_logarithm] with t ht
  rw [ht]
  exact ClosedGroupLogarithmLp.reconstruct G (O.node (projIcc 0 T hT.le t)).gauge (O.velocity t)

theorem gauge_ae_hasDerivAt : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    HasDerivAt (fun u => (O.node (projIcc 0 T hT.le u)).gauge.val) (O.velocity t) t := by
  apply BochnerPrimitiveDerivative.ae_hasDerivAt_of_primitive (A₀ := S₀) O.velocity
  intro t ht
  rw [projIcc_of_mem hT.le ht]
  exact O.gauge_primitive ⟨t, ht⟩

theorem norm_spatial_le : ‖O.temporal.spatial‖ ≤ 2*‖W‖ :=
  O.temporal.spatial_bound.trans
    (mul_le_mul_of_nonneg_left (ClampedPrimitive.norm_cut_le T W) (by norm_num))

theorem norm_velocity_le : ‖O.temporal.velocity‖ ≤ 4*‖W‖ :=
  O.temporal.norm_velocity_le.trans
    (mul_le_mul_of_nonneg_left (ClampedPrimitive.norm_cut_le T W) (by norm_num))

theorem norm_critical_le : ‖O.temporal.critical‖ ≤
    (34*(SmoothBallSobolev.smoothConstant : ℝ))*‖W‖ := by
  have hh := O.temporal.critical_bound.trans
    (mul_le_mul_of_nonneg_left O.norm_spatial_le
      (mul_nonneg (by norm_num) SmoothBallSobolev.smoothConstant.coe_nonneg))
  nlinarith

theorem connection_primitive (t : Icc (0 : ℝ) T) :
    (O.node t).connection.two-(O.node ⟨0, le_rfl, hT.le⟩).connection.two =
      ∫ u in 0..(t : ℝ), O.temporal.velocity u := by
  have ht := O.temporal.primitive (t : ℝ) t.property
  change ((IntervalCoulombTemporal.fromInterval hT.le O.node O.gauge_continuous
    O.physical_continuous O.four_continuous O.small).node (t : ℝ)).connection.two
    -((IntervalCoulombTemporal.fromInterval hT.le O.node O.gauge_continuous
    O.physical_continuous O.four_continuous O.small).node 0).connection.two =
      ∫ u in 0..(t : ℝ), O.temporal.velocity u at ht
  rw [IntervalCoulombTemporal.fromInterval_node hT.le O.node O.gauge_continuous
      O.physical_continuous O.four_continuous O.small t.property,
    IntervalCoulombTemporal.fromInterval_node hT.le O.node O.gauge_continuous
      O.physical_continuous O.four_continuous O.small (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.le⟩)] at ht
  exact ht

end Output

end
end YangMillsUniqueness.ConstructedCoulombTemporal
