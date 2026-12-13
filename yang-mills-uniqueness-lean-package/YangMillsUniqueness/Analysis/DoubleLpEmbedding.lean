import YangMillsUniqueness.Analysis.FiniteMeasureLp

/-!
# Faithful lower-exponent maps on time-space L2 classes

On finite time and spatial measure sets, the actual L2-to-L1 maps compose
to an injective bounded linear map between the nested Bochner spaces.
This identifies weak L2 limits using strong L1 matrix product limits.
-/

namespace YangMillsUniqueness.DoubleLpEmbedding

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {Ω J V : Type*} [MeasurableSpace Ω] [MeasurableSpace J]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem twoToOne_injective (μ : Measure Ω) [IsFiniteMeasure μ] :
    Function.Injective (FiniteMeasureLp.twoToOne (V := V) μ) := by
  intro u v he
  apply Lp.ext
  filter_upwards [FiniteMeasureLp.twoToOne_ae μ u, FiniteMeasureLp.twoToOne_ae μ v] with x hu hv
  rw [he] at hu
  exact hu.symm.trans hv

def lower (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure J) [IsFiniteMeasure ν] :
    Lp (Lp V 2 μ) 2 ν →L[ℝ] Lp (Lp V 1 μ) 1 ν :=
  (FiniteMeasureLp.twoToOne (V := Lp V 1 μ) ν).comp ((FiniteMeasureLp.twoToOne (V := V) μ).compLpL 2 ν)

theorem lower_ae (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure J) [IsFiniteMeasure ν]
    (u : Lp (Lp V 2 μ) 2 ν) : lower μ ν u =ᵐ[ν] fun t => FiniteMeasureLp.twoToOne μ (u t) :=
  (FiniteMeasureLp.twoToOne_ae ν ((FiniteMeasureLp.twoToOne (V := V) μ).compLpL 2 ν u)).trans
    ((FiniteMeasureLp.twoToOne (V := V) μ).coeFn_compLpL u)

theorem lower_injective (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure J) [IsFiniteMeasure ν] :
    Function.Injective (lower (V := V) μ ν) := by
  intro u v he
  apply Lp.ext
  filter_upwards [lower_ae μ ν u, lower_ae μ ν v] with t hu hv
  rw [he] at hu
  exact twoToOne_injective (V := V) μ (hu.symm.trans hv)

end
end YangMillsUniqueness.DoubleLpEmbedding
