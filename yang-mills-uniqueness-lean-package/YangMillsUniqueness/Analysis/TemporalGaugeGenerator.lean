import YangMillsUniqueness.Analysis.TemporalGaugeLie
import YangMillsUniqueness.Analysis.ClosedGroupLogarithmLp
import Mathlib.Topology.Order.ProjIcc

/-!
# Construction of the Lie-valued L2 temporal gauge generator

For the same continuous spatial L2 path and Bochner velocity, construct
the actual time-space L2 class of S-transpose times its velocity. Joint
continuity of the logarithmic multiplication proves measurability, exact
Frobenius isometry preserves the energy, and the proved time-tangency
theorem identifies its Lie algebra and the literal gauge evolution.

The path is clamped to its endpoint values only to define the auxiliary
global L2 class. All asserted evolution identities use the original
path on its prescribed time interval.
-/

namespace YangMillsUniqueness.TemporalGaugeGenerator

noncomputable section
open MeasureTheory Geometry Filter Set
open scoped Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {rank : ℕ}
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem exists_generator (G : ClosedMatrixGroup rank) {T : ℝ} (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, Lp (MatrixFiber rank) 2 μ))
    (S₀ : Lp (MatrixFiber rank) 2 μ)
    (v : Lp (Lp (MatrixFiber rank) 2 μ) 2 volume)
    (hf₀ : f ⟨0, le_rfl, hT⟩ = S₀)
    (hG : ∀ t, ∀ᵐ x ∂μ, f t x ∈ G.carrier)
    (hprimitive : ∀ t : Icc (0 : ℝ) T, f t-S₀ = ∫ u in 0..(t : ℝ), v u) :
    ∃ s : Lp (Lp (MatrixFiber rank) 2 μ) 2 volume,
      ‖s‖ = ‖v‖ ∧
      (∀ᵐ t, ‖s t‖ = ‖v t‖) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        HasDerivAt (DiscreteTemporalRegularity.extendPath f S₀) (v t) t ∧
        ∀ᵐ x ∂μ,
          s t x = MatrixFiber.transpose (DiscreteTemporalRegularity.extendPath f S₀ t x)*v t x ∧
          s t x ∈ G.lie ∧
          v t x = DiscreteTemporalRegularity.extendPath f S₀ t x*s t x := by
  let q : ℝ → ClosedGroupLogarithmLp.Value (μ := μ) G := fun t =>
    ⟨f (projIcc 0 T hT t), hG _⟩
  have hq : Continuous q := (f.continuous.comp continuous_projIcc).subtype_mk _
  let g : ℝ → Lp (MatrixFiber rank) 2 μ := fun t => ClosedGroupLogarithmLp.logarithm G (q t) (v t)
  have hqm : StronglyMeasurable q := hq.stronglyMeasurable
  have hvm : StronglyMeasurable (fun t : ℝ => v t) := Lp.stronglyMeasurable v
  have hgm : StronglyMeasurable g :=
    ClosedGroupLogarithmLp.stronglyMeasurable_logarithm G q (fun t => v t) hqm hvm
  have hn (t : ℝ) : ‖g t‖ = ‖v t‖ := ClosedGroupLogarithmLp.norm_logarithm G (q t) (v t)
  have hgp : MemLp g 2 volume := (Lp.memLp v).congr_norm hgm.aestronglyMeasurable
    (Eventually.of_forall (fun t => (hn t).symm))
  let s := hgp.toLp g
  have hsae : s =ᵐ[volume] g := MemLp.coeFn_toLp _
  have hs : ‖s‖ = ‖v‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    filter_upwards [hsae] with t ht
    rw [ht, hn]
  have hsn : ∀ᵐ t, ‖s t‖ = ‖v t‖ := hsae.mono (fun t ht => (congrArg norm ht).trans (hn t))
  refine ⟨s, hs, hsn, ?_⟩
  have hLie := TemporalGaugeLie.ae_logarithmicDerivative_of_subtype_primitive G hT f S₀ v hf₀ hG hprimitive
  filter_upwards [hLie, ae_restrict_of_ae hsae, ae_restrict_mem measurableSet_Ioo] with t ht hst htI
  refine ⟨ht.1, ?_⟩
  have htime : (q t).val = DiscreteTemporalRegularity.extendPath f S₀ t := by
    dsimp only [q]
    rw [projIcc_of_mem hT ⟨htI.1.le, htI.2.le⟩,
      DiscreteTemporalRegularity.extendPath_of_mem f S₀ t ⟨htI.1.le, htI.2.le⟩]
  have hsform := ClosedGroupLogarithmLp.logarithm_ae G (q t) (v t)
  have hrecon := ClosedGroupLogarithmLp.reconstruct G (q t) (v t)
  filter_upwards [ht.2, hsform, hrecon] with x hx hfx hrx
  have hstx : s t x = g t x := congrArg (fun z : Lp (MatrixFiber rank) 2 μ => z x) hst
  have hformula : s t x = MatrixFiber.transpose (DiscreteTemporalRegularity.extendPath f S₀ t x)*v t x := by
    rw [hstx]
    exact hfx.trans (congrArg (fun z : Lp (MatrixFiber rank) 2 μ => MatrixFiber.transpose (z x)*v t x) htime)
  refine ⟨hformula, ?_, ?_⟩
  · rw [hformula]
    exact hx
  · calc
      v t x = (q t).val x*ClosedGroupLogarithmLp.logarithm G (q t) (v t) x := hrx
      _ = DiscreteTemporalRegularity.extendPath f S₀ t x*g t x :=
        congrArg (fun z : Lp (MatrixFiber rank) 2 μ => z x*g t x) htime
      _ = DiscreteTemporalRegularity.extendPath f S₀ t x*s t x :=
        congrArg (fun z : MatrixFiber rank => DiscreteTemporalRegularity.extendPath f S₀ t x*z) hstx.symm

end
end YangMillsUniqueness.TemporalGaugeGenerator
