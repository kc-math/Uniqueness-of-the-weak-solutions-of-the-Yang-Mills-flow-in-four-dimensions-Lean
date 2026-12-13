import YangMillsUniqueness.Spatial.SmallGaugeBranch
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# The closed and open argument for an actual physical path

The physical path need not be literal dilation. Actual strong continuity
and the proved small-node compactness supply closedness. Genuine local
existence neighborhoods, when constructed, supply relative openness.
Connectedness then gives every path parameter without a gauge-limit
premise or a separate closedness contract.
-/

namespace YangMillsUniqueness.Gauge.SmallGaugeContinuityPath
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment CoulombBallSobolev
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r ρ : ℝ} {G : ClosedMatrixGroup rank}

theorem all_parameters_of_eventual (hr : 0 < r) (hρ : 8*criticalConstant*ρ≤1)
    (A : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (F : ℝ → Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball c r)))
    (hA : Continuous A) (hF : Continuous F)
    (hzero : SmallGaugeBranch.Admits G c r ρ (A 0) (F 0))
    (hlocal : ∀ t ∈ Icc (0 : ℝ) 1, SmallGaugeBranch.Admits G c r ρ (A t) (F t) →
      ∀ᶠ s in 𝓝 t, SmallGaugeBranch.Admits G c r ρ (A s) (F s)) :
    ∀ t ∈ Icc (0 : ℝ) 1, SmallGaugeBranch.Admits G c r ρ (A t) (F t) := by
  let M : Set (Icc (0 : ℝ) 1) := {t | SmallGaugeBranch.Admits G c r ρ (A t.val) (F t.val)}
  have hc : IsClosed M := SmallGaugeBranch.isClosed_parameters hr hρ
    (fun t : Icc (0 : ℝ) 1 => A t.val) (fun t : Icc (0 : ℝ) 1 => F t.val)
    (hA.comp continuous_subtype_val) (hF.comp continuous_subtype_val)
  have ho : IsOpen M := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have he := hlocal t.val t.property ht
    exact continuous_subtype_val.continuousAt.tendsto.eventually he
  letI : PreconnectedSpace (Icc (0 : ℝ) 1) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have he : M=univ := (show IsClopen M from ⟨hc,ho⟩).eq_univ
    ⟨⟨0,le_rfl,zero_le_one⟩,hzero⟩
  intro t ht
  have hm : (⟨t,ht⟩ : Icc (0 : ℝ) 1) ∈ M := he.symm ▸ mem_univ _
  exact hm

end
end YangMillsUniqueness.Gauge.SmallGaugeContinuityPath
