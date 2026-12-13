import YangMillsUniqueness.Gauge.CompactSmoothTestLp
import YangMillsUniqueness.Spatial.NonlinearChartRestriction
import YangMillsUniqueness.Geometry.HilbertCurvature

/-! Construct the actual Lp value and L2 derivative tensor of a compact
smooth one-form test. Both representatives vanish off its support, and
the same classes commute with actual measure restriction. -/

namespace YangMillsUniqueness.Spatial.CompactSmoothOneFormLp
noncomputable section
open MeasureTheory Geometry Gauge Set Filter WeakCoulombAlignment
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (μ : Measure Domain) [IsFiniteMeasure μ]
  (f : Domain → CoefficientFiber rank) (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun x => f x j))
  (hc : HasCompactSupport f)

include hc in
private theorem component_compact (j : Fin 4) : HasCompactSupport (fun x => f x j) :=
  hc.comp_left (g := fun a : CoefficientFiber rank => a j) rfl

def value (q : ℝ≥0∞) [Fact (1 ≤ q)] : Lp (CoefficientFiber rank) q μ :=
  HilbertArrayLp.assemble μ q (fun j => CompactSmoothTestLp.value μ q
    (fun x => f x j) (hf j).continuous (component_compact f hc j))

def derivative : Lp (HilbertCurvature.TensorFiber rank) 2 μ :=
  HilbertArrayLp.assemble μ 2 (fun j => CompactSmoothTestLp.gradient μ
    (fun x => f x j) (hf j) (component_compact f hc j))

theorem value_ae (q : ℝ≥0∞) [Fact (1 ≤ q)] : value μ f hf hc q =ᵐ[μ] f := by
  filter_upwards [HilbertArrayLp.assemble_ae μ q (fun j => CompactSmoothTestLp.value μ q
      (fun x => f x j) (hf j).continuous (component_compact f hc j)),
    ae_all_iff.mpr (fun j => CompactSmoothTestLp.value_ae μ q (fun x => f x j) (hf j).continuous
      (component_compact f hc j))] with x ha hv
  change value μ f hf hc q x=_ at ha
  rw [ha]
  exact PiLp.ext hv

theorem derivative_ae : derivative μ f hf hc =ᵐ[μ] fun x => WithLp.toLp 2 (fun j : Fin 4 => WithLp.toLp 2
    (fun k : Fin 4 => fderiv ℝ (fun y => f y j) x (EuclideanSpace.single k 1))) := by
  filter_upwards [HilbertArrayLp.assemble_ae μ 2 (fun j => CompactSmoothTestLp.gradient μ
      (fun x => f x j) (hf j) (component_compact f hc j)),
    ae_all_iff.mpr (fun j => CompactSmoothTestLp.gradient_ae μ (fun x => f x j) (hf j)
      (component_compact f hc j))] with x ha hd
  change derivative μ f hf hc x=_ at ha
  rw [ha]
  apply PiLp.ext
  intro j
  change CompactSmoothTestLp.gradient μ (fun x => f x j) (hf j) (component_compact f hc j) x=_
  rw [hd j]
  apply PiLp.ext
  intro k
  rw [SmoothWeakGradient.coordinateGradient_apply]

theorem value_support (q : ℝ≥0∞) [Fact (1 ≤ q)] {W : Set Domain} (hs : tsupport f ⊆ W) :
    ∀ᵐ x ∂μ, x ∉ W → value μ f hf hc q x=0 := by
  filter_upwards [value_ae μ f hf hc q] with x he
  intro hn
  rw [he]
  exact image_eq_zero_of_notMem_tsupport (fun h => hn (hs h))

theorem derivative_support {W : Set Domain} (hs : tsupport f ⊆ W) :
    ∀ᵐ x ∂μ, x ∉ W → derivative μ f hf hc x=0 := by
  filter_upwards [derivative_ae μ f hf hc] with x he
  intro hn
  rw [he]
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro k
  change fderiv ℝ (fun y => f y j) x (EuclideanSpace.single k 1)=0
  have hzero : (fun y => f y j) =ᶠ[𝓝 x] (fun _ : Domain => (0 : MatrixFiber rank)) := by
    filter_upwards [isClosed_tsupport f |>.isOpen_compl.mem_nhds (show x ∉ tsupport f from fun h => hn (hs h))] with y hy
    simp only [image_eq_zero_of_notMem_tsupport hy,PiLp.zero_apply]
  simpa only [fderiv_const_apply,zero_apply] using
    congrArg (fun L : Domain →L[ℝ] MatrixFiber rank => L (EuclideanSpace.single k 1)) hzero.fderiv_eq

theorem value_restrict {ν : Measure Domain} [IsFiniteMeasure ν] (hν : ν ≤ μ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    NonlinearChartRestriction.restrictL hν q (value μ f hf hc q)=value ν f hf hc q := by
  apply Lp.ext
  filter_upwards [NonlinearChartRestriction.restrictL_ae hν q (value μ f hf hc q),
    (value_ae μ f hf hc q).filter_mono (ae_mono hν),value_ae ν f hf hc q] with x hm hs ht
  exact hm.trans (hs.trans ht.symm)

theorem derivative_restrict {ν : Measure Domain} [IsFiniteMeasure ν] (hν : ν ≤ μ) :
    NonlinearChartRestriction.restrictL hν 2 (derivative μ f hf hc)=derivative ν f hf hc := by
  apply Lp.ext
  filter_upwards [NonlinearChartRestriction.restrictL_ae hν 2 (derivative μ f hf hc),
    (derivative_ae μ f hf hc).filter_mono (ae_mono hν),derivative_ae ν f hf hc] with x hm hs ht
  exact hm.trans (hs.trans ht.symm)

end
end YangMillsUniqueness.Spatial.CompactSmoothOneFormLp
