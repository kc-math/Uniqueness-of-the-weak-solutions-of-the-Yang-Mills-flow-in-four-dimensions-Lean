import YangMillsUniqueness.Spatial.WeightedThirdNeumannBounds
import YangMillsUniqueness.Spatial.AffineBallWeakGradient
import Mathlib.Topology.ContinuousMap.Compact

/-! The actual compact C1 coefficient envelope on a rescaled unit ball.
Continuity into continuous functions on the compact closed unit ball
derives uniform smallness. No coefficient bound is supplied as a premise. -/

namespace YangMillsUniqueness.Spatial.ScaledCoefficientEnvelope
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000

abbrev UnitBall := ↥(closedBall (0 : Domain) 1)
instance : CompactSpace UnitBall := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

def pull (f : Domain → ℝ) (hf : Continuous f) (r : ℝ) : C(UnitBall, ℝ) :=
  ⟨fun x => f (r • x.val),hf.comp (by fun_prop)⟩

theorem pull_continuous (f : Domain → ℝ) (hf : Continuous f) : Continuous (pull f hf) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × UnitBall => f (p.1 • p.2.val))
  fun_prop

def rescaled (B : Fin 4 → Fin 4 → Domain → ℝ) (r : ℝ) (i j : Fin 4) (x : Domain) : ℝ :=
  B i j (r • x)

variable (B : Fin 4 → Fin 4 → Domain → ℝ) (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (B i j))

include hB in
theorem rescaled_smooth (r : ℝ) (i j : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (rescaled B r i j) :=
  (hB i j).comp (contDiff_id.const_smul r)

include hB in
theorem rescaled_derivative (r : ℝ) (x : Domain) (i j k : Fin 4) :
    testDerivative (rescaled B r i j) x k = r*testDerivative (B i j) (r • x) k := by
  change testDerivative (fun y => B i j (r • y)) x k = _
  simpa only [Function.comp_def,AffineBallLp.forward,zero_add] using
    AffineBallWeakGradient.testDerivative_comp_forward (hB i j) (0 : Domain) r x k

def value (r : ℝ) (i j : Fin 4) : C(UnitBall, ℝ) :=
  pull (fun x => B i j x-if i=j then 1 else 0) ((hB i j).continuous.sub continuous_const) r

def derivative (r : ℝ) (i j : Fin 4) : C(UnitBall, ℝ) :=
  r • pull (fun x => testDerivative (B i j) x i) (WeightedThirdNeumannSource.derivative_continuous B hB i j i) r

def size (r : ℝ) : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, (‖value B hB r i j‖+‖derivative B hB r i j‖)

theorem size_nonneg (r : ℝ) : 0 ≤ size B hB r := by unfold size; positivity

theorem size_continuous : Continuous (size B hB) := by
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact (pull_continuous _ ((hB i j).continuous.sub continuous_const)).norm.add
    (continuous_id.smul (pull_continuous _ (WeightedThirdNeumannSource.derivative_continuous B hB i j i))).norm

theorem size_zero (h0 : ∀ i j, B i j 0 = if i=j then 1 else 0) : size B hB 0 = 0 := by
  have hv (i j : Fin 4) : value B hB 0 i j = 0 := by
    ext x
    simp only [value,pull,ContinuousMap.coe_mk,zero_smul,h0,sub_self,ContinuousMap.zero_apply]
  simp only [size,hv,derivative,zero_smul,norm_zero,add_zero,Finset.sum_const_zero]

theorem value_bound (r : ℝ) {x : Domain} (hx : x ∈ closedBall (0 : Domain) 1) (i j : Fin 4) :
    |B i j (r • x)-(if i=j then 1 else 0)| ≤ ‖value B hB r i j‖ := by
  have h := (value B hB r i j).norm_coe_le_norm ⟨x,hx⟩
  change ‖B i j (r • x)-(if i=j then 1 else 0)‖ ≤ ‖value B hB r i j‖ at h
  simpa only [Real.norm_eq_abs] using h

theorem derivative_bound (r : ℝ) {x : Domain} (hx : x ∈ closedBall (0 : Domain) 1) (i j : Fin 4) :
    |r*testDerivative (B i j) (r • x) i| ≤ ‖derivative B hB r i j‖ := by
  have h := (derivative B hB r i j).norm_coe_le_norm ⟨x,hx⟩
  change ‖r*testDerivative (B i j) (r • x) i‖ ≤ ‖derivative B hB r i j‖ at h
  simpa only [Real.norm_eq_abs] using h

theorem tendsto_zero (h0 : ∀ i j, B i j 0 = if i=j then 1 else 0) :
    Tendsto (size B hB) (𝓝 0) (𝓝 0) := by
  simpa only [size_zero B hB h0] using (size_continuous B hB).tendsto 0

theorem eventually_lt (h0 : ∀ i j, B i j 0 = if i=j then 1 else 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝 0, size B hB r < ε :=
  (tendsto_zero B hB h0).eventually (gt_mem_nhds hε)

theorem exists_radius (h0 : ∀ i j, B i j 0 = if i=j then 1 else 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R → size B hB r < ε := by
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp (eventually_lt B hB h0 hε)
  refine ⟨R,hR,fun r hpos hsmall => hr ?_⟩
  simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hpos] using hsmall

end
end YangMillsUniqueness.Spatial.ScaledCoefficientEnvelope
