import YangMillsUniqueness.Analysis.CoulombTemporalRegularity

/-!
# Temporal verification for an actual closed-interval Coulomb path

Endpoint clamping and velocity cutting discharge the global primitive
inputs of the temporal identity. Compactness supplies the physical path
bound. The mean-zero normalization is used only almost everywhere in the
open interval, as delivered by the existing normalized gauge construction.
No continuation or velocity assumption outside the interval is needed.
-/

namespace YangMillsUniqueness.IntervalCoulombTemporal

noncomputable section
open MeasureTheory Geometry Spatial Filter Set Metric
open WeakCoulombAlignment DiscreteRelativeGenerator RelativeGaugePath
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank}
    (hT : 0 ≤ T) (N : Icc (0 : ℝ) T → Node G c r)
    (hg : Continuous (fun t => (N t).gauge))
    (hA : Continuous (fun t => (N t).physical))
    (ha : Continuous (fun t => (N t).connection.four))
    (hb : ∀ t, ‖(N t).connection.four‖ ≤ ρ)
local notation "μₓ" => domainMeasure (ball c r)

def physicalMap : C(Icc (0 : ℝ) T, Lp (CoefficientFiber rank) 2 μₓ) := ⟨fun t => (N t).physical, hA⟩

def fromInterval : Path G c r ‖physicalMap N hA‖ ρ where
  node := fun t => N (projIcc 0 T hT t)
  gauge_continuous := hg.comp continuous_projIcc
  physical_continuous := hA.comp continuous_projIcc
  four_continuous := ha.comp continuous_projIcc
  physical_bound := fun t => (physicalMap N hA).norm_coe_le_norm (projIcc 0 T hT t)
  four_bound := fun t => hb (projIcc 0 T hT t)

theorem fromInterval_node {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (fromInterval hT N hg hA ha hb).node t = N ⟨t, ht⟩ := by
  change N (projIcc 0 T hT t) = _
  rw [projIcc_of_mem hT ht]

theorem nonempty_result (hr : 0 < r)
    (hρ : (34*(SmoothBallSobolev.smoothConstant : ℝ))*ρ ≤ 1/2)
    (v : Lp (Lp (MatrixFiber rank) 2 μₓ) 2 (volume : Measure ℝ))
    (W : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 (volume : Measure ℝ))
    (hv : ∀ t : Icc (0 : ℝ) T, (N t).gauge.val-(N ⟨0, le_rfl, hT⟩).gauge.val = ∫ u in 0..(t : ℝ), v u)
    (hW : ∀ t : Icc (0 : ℝ) T, (N t).physical-(N ⟨0, le_rfl, hT⟩).physical = ∫ u in 0..(t : ℝ), W u)
    (hm : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (∫ x, ClosedGroupLogarithmLp.logarithm G (N (projIcc 0 T hT t)).gauge (v t) x ∂μₓ) = 0) :
    Nonempty (CoulombTemporalRegularity.Result (fromInterval hT N hg hA ha hb) T
      (ClampedPrimitive.cut T v) (ClampedPrimitive.cut T W)) := by
  let P := fromInterval hT N hg hA ha hb
  let f : C(Icc (0 : ℝ) T, Lp (MatrixFiber rank) 2 μₓ) :=
    ⟨fun t => (N t).gauge.val, continuous_subtype_val.comp hg⟩
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hvglobal (t : ℝ) : (P.node t).gauge.val-(P.node 0).gauge.val = ∫ u in 0..t, ClampedPrimitive.cut T v u := by
    change (N (projIcc 0 T hT t)).gauge.val-(N (projIcc 0 T hT 0)).gauge.val = _
    rw [projIcc_of_mem hT hzero]
    exact ClampedPrimitive.primitive hT f v hv t
  have hWglobal (t : ℝ) : (P.node t).physical-(P.node 0).physical = ∫ u in 0..t, ClampedPrimitive.cut T W u := by
    change (N (projIcc 0 T hT t)).physical-(N (projIcc 0 T hT 0)).physical = _
    rw [projIcc_of_mem hT hzero]
    exact ClampedPrimitive.primitive hT (physicalMap N hA) W hW t
  have hcut : ClampedPrimitive.cut T v =ᵐ[volume.restrict (Icc (0 : ℝ) T)] v := by
    filter_upwards [ae_restrict_of_ae (ClampedPrimitive.cut_ae T v), self_mem_ae_restrict measurableSet_Icc] with t ht hIt
    exact ht.trans (indicator_of_mem hIt v)
  have hmeas : (volume : Measure ℝ).restrict (Ioo 0 T) = volume.restrict (Icc 0 T) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  have hmcc : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      (∫ x, ClosedGroupLogarithmLp.logarithm G (N (projIcc 0 T hT t)).gauge (v t) x ∂μₓ) = 0 := by
    rwa [← hmeas]
  apply CoulombTemporalRegularity.nonempty_result P T hr hρ (ClampedPrimitive.cut T v)
    (ClampedPrimitive.cut T W) hvglobal hWglobal
  filter_upwards [RelativeQuotientCompactness.generator_ae P T (ClampedPrimitive.cut T v), hcut, hmcc] with t ht hvt hmt
  rw [ht, hvt]
  exact hmt

end
end YangMillsUniqueness.IntervalCoulombTemporal
