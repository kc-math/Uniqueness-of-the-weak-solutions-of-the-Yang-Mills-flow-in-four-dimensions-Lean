import YangMillsUniqueness.Analysis.LpClosedGroupTangent
import YangMillsUniqueness.Analysis.BoundedMultiplierLimit

/-!
# Actual L2 logarithmic velocities and their continuity

Multiplication of a spatial L2 velocity by a group-valued field's
transpose is an exact Frobenius isometry. The resulting L2 class depends
jointly continuously on the group-valued field and the velocity. This
supplies genuine time measurability and integrability for temporal gauge
generators, without a pointwise representative hypothesis.
-/

namespace YangMillsUniqueness.ClosedGroupLogarithmLp

noncomputable section
open MeasureTheory Geometry Filter Set
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {rank : ℕ}
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

abbrev Value (G : ClosedMatrixGroup rank) :=
  {Q : Lp (MatrixFiber rank) 2 μ // ∀ᵐ x ∂μ, Q x ∈ G.carrier}

theorem memLp (G : ClosedMatrixGroup rank) (Q : Value (μ := μ) G)
    (V : Lp (MatrixFiber rank) 2 μ) :
    MemLp (fun x => MatrixFiber.transpose (Q.val x)*V x) 2 μ := by
  have hm := (MatrixFiber.transposeL.continuous.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable Q.val)).mul (Lp.aestronglyMeasurable V)
  apply (Lp.memLp V).congr_norm hm
  filter_upwards [Q.property] with x hx
  exact (Gauge.norm_left_mul_orthogonal (MatrixFiber.transpose (Q.val x)) (V x)
    (by simpa only [MatrixFiber.transpose_transpose] using G.orthogonal _ hx)).symm

def logarithm (G : ClosedMatrixGroup rank) (Q : Value (μ := μ) G)
    (V : Lp (MatrixFiber rank) 2 μ) : Lp (MatrixFiber rank) 2 μ :=
  (memLp G Q V).toLp (fun x => MatrixFiber.transpose (Q.val x)*V x)

theorem logarithm_ae (G : ClosedMatrixGroup rank) (Q : Value (μ := μ) G)
    (V : Lp (MatrixFiber rank) 2 μ) :
    logarithm G Q V =ᵐ[μ] fun x => MatrixFiber.transpose (Q.val x)*V x := MemLp.coeFn_toLp _

theorem norm_logarithm (G : ClosedMatrixGroup rank) (Q : Value (μ := μ) G)
    (V : Lp (MatrixFiber rank) 2 μ) : ‖logarithm G Q V‖ = ‖V‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [logarithm_ae G Q V, Q.property] with x hx hG
  rw [hx]
  exact Gauge.norm_left_mul_orthogonal _ _
    (by simpa only [MatrixFiber.transpose_transpose] using G.orthogonal _ hG)

theorem reconstruct (G : ClosedMatrixGroup rank) (Q : Value (μ := μ) G)
    (V : Lp (MatrixFiber rank) 2 μ) :
    ∀ᵐ x ∂μ, V x = Q.val x*logarithm G Q V x := by
  filter_upwards [logarithm_ae G Q V, Q.property] with x hx hG
  rw [hx, ← mul_assoc, G.orthogonal _ hG, one_mul]

theorem continuous_logarithm (G : ClosedMatrixGroup rank) :
    Continuous (fun z : Value (μ := μ) G × Lp (MatrixFiber rank) 2 μ => logarithm G z.1 z.2) := by
  obtain ⟨K, hK, hbound⟩ := G.isCompact_carrier.isBounded.exists_pos_norm_le
  apply continuous_iff_seqContinuous.mpr
  intro z z₀ hz
  have hQ : Tendsto (fun n => (z n).1.val) atTop (𝓝 z₀.1.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp hz.fst_nhds
  have hV := hz.snd_nhds
  have hraw := BoundedMultiplierLimit.tendsto_l2_transpose_sandwich hK.le
    (fun n => Lp.aestronglyMeasurable (z n).1.val)
    (fun _ => aestronglyMeasurable_const)
    (Lp.aestronglyMeasurable z₀.1.val) aestronglyMeasurable_const
    (fun n => Lp.memLp (z n).2) (Lp.memLp z₀.2)
    (fun n => (z n).1.property.mono (fun x hx => hbound _ hx))
    (fun _ => Eventually.of_forall (fun _ => hbound 1 G.one_mem))
    (z₀.1.property.mono (fun x hx => hbound _ hx))
    (Eventually.of_forall (fun _ => hbound 1 G.one_mem))
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hQ)
    (by simpa only [sub_self, eLpNorm_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)))
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hV)
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun n x => MatrixFiber.transpose ((z n).1.val x)*(z n).2 x)
    (fun n => memLp G (z n).1 (z n).2)
    (fun x => MatrixFiber.transpose (z₀.1.val x)*z₀.2 x) (memLp G z₀.1 z₀.2)).mpr
  simpa only [Pi.sub_def, mul_one] using hraw

theorem stronglyMeasurable_logarithm {ι : Type*} [MeasurableSpace ι]
    (G : ClosedMatrixGroup rank) (Q : ι → Value (μ := μ) G)
    (V : ι → Lp (MatrixFiber rank) 2 μ)
    (hQ : StronglyMeasurable Q) (hV : StronglyMeasurable V) :
    StronglyMeasurable (fun t => logarithm G (Q t) (V t)) := by
  have hp : StronglyMeasurable (fun t : ι => (Q t, V t)) := hQ.prodMk hV
  exact Continuous.comp_stronglyMeasurable
    (g := fun z : Value (μ := μ) G × Lp (MatrixFiber rank) 2 μ => logarithm G z.1 z.2)
    (f := fun t : ι => (Q t, V t)) (continuous_logarithm (μ := μ) G) hp

end
end YangMillsUniqueness.ClosedGroupLogarithmLp
