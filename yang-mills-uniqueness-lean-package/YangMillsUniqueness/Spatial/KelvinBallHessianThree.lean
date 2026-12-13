import YangMillsUniqueness.Spatial.KelvinLocalMollification
import YangMillsUniqueness.Spatial.ScalarWeakLaplacianHessianThree

/-!
# Actual ball Hessian L3 control by the constructed Kelvin source

The compact C1 Kelvin extension is mollified. Its genuine weak Laplacian
and the whole-space compact-smooth Hessian estimate give uniform bounds
for these actual mollifications. Interior localization proves their
pointwise Hessian limit. Fatou on the full open ball therefore controls
the original Hessian by the constructed source, with no asserted W2,3
extension or boundary regularity. Quantitative source and lower-order
Neumann estimates are separate inputs to the final ball estimate.
-/

namespace YangMillsUniqueness.Spatial.KelvinBallHessianThree
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment NewtonFundamentalSolutionDistribution NewtonCompactHessianIdentity
open KelvinBallExtension KelvinBallWeakLaplacian KelvinLocalMollification
open scoped ENNReal Topology ContDiff Convolution
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

def mollified (φ : ContDiffBump (0 : Domain)) (u : Domain → ℝ) : Domain → ℝ :=
  ScalarWeakLaplacianMollification.smooth (φ.normed volume) (extension u)

theorem extension_locallyIntegrable {u : Domain → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hν : ∀ x, ‖x‖=1 → fderiv ℝ u x x=0) :
    LocallyIntegrable (extension u) (volume : Measure Domain) :=
  (extension_contDiff_one hu hν).continuous.locallyIntegrable

theorem mollified_contDiff (φ : ContDiffBump (0 : Domain)) {u : Domain → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hν : ∀ x, ‖x‖=1 → fderiv ℝ u x x=0) :
    ContDiff ℝ (⊤ : ℕ∞) (mollified φ u) :=
  ScalarWeakLaplacianMollification.contDiff_smooth φ.contDiff_normed φ.hasCompactSupport_normed
    (extension_locallyIntegrable hu hν)

theorem mollified_compact (φ : ContDiffBump (0 : Domain)) (u : Domain → ℝ) :
    HasCompactSupport (mollified φ u) :=
  ScalarWeakLaplacianMollification.compact_smooth φ.hasCompactSupport_normed (extension_hasCompactSupport u)

theorem second_mollified_tendsto {ι : Type*} {l : Filter ι}
    {φ : ι → ContDiffBump (0 : Domain)} (hφ : Tendsto (fun n => (φ n).rOut) l (𝓝 0))
    {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : ∀ x, ‖x‖=1 → fderiv ℝ u x x=0) (i j : Fin 4) {x : Domain} (hx : ‖x‖<1) :
    Tendsto (fun n => second (mollified (φ n) u) i j x) l (𝓝 (second u i j x)) := by
  have h := normalized_kernel_second_tendsto hφ hu i j hx
  apply h.congr'
  apply Eventually.of_forall
  intro n
  exact (ScalarWeakLaplacianMollification.second_smooth_apply (φ n).contDiff_normed
    (φ n).hasCompactSupport_normed (extension_locallyIntegrable hu hν) i j x).symm

theorem hessian_mollified_tendsto {ι : Type*} {l : Filter ι}
    {φ : ι → ContDiffBump (0 : Domain)} (hφ : Tendsto (fun n => (φ n).rOut) l (𝓝 0))
    {u : Domain → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hν : ∀ x, ‖x‖=1 → fderiv ℝ u x x=0) {x : Domain} (hx : ‖x‖<1) :
    Tendsto (fun n => NewtonCompactHessianThree.hessian (mollified (φ n) u) x) l
      (𝓝 (NewtonCompactHessianThree.hessian u x)) := by
  have hrow (i : Fin 4) : Tendsto
      (fun n => WithLp.toLp 2 (fun j : Fin 4 => second (mollified (φ n) u) i j x)) l
      (𝓝 (WithLp.toLp 2 (fun j : Fin 4 => second u i j x))) := by
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).continuousAt.tendsto).comp
      (tendsto_pi_nhds.mpr fun j => second_mollified_tendsto hφ hu hν i j hx)
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => HilbertArrayLp.Array (Fin 4) ℝ)).continuousAt.tendsto).comp
    (tendsto_pi_nhds.mpr hrow)

theorem mollified_hessian_eLpNorm_le (φ : ContDiffBump (0 : Domain)) {u : Domain → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hν : ∀ x, ‖x‖=1 → fderiv ℝ u x x=0)
    (hf : MemLp (source u) 3 (volume : Measure Domain)) :
    eLpNorm (NewtonCompactHessianThree.hessian (mollified φ u)) 3 volume ≤
      ENNReal.ofReal NewtonCompactHessianThree.constant*eLpNorm (source u) 3 volume :=
  ScalarWeakLaplacianHessianThree.hessian_eLpNorm_le φ (extension_locallyIntegrable hu hν)
    (extension_hasCompactSupport u) (weak_laplacian hu hν) hf

/-- Actual full-ball Hessian control by the actual Kelvin source. -/
theorem hessian_eLpNorm_le_source {u : Domain → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hν : ∀ x, ‖x‖=1 → fderiv ℝ u x x=0)
    (hf : MemLp (source u) 3 (volume : Measure Domain)) :
    eLpNorm (NewtonCompactHessianThree.hessian u) 3 (domainMeasure (ball (0 : Domain) 1)) ≤
      ENNReal.ofReal NewtonCompactHessianThree.constant*eLpNorm (source u) 3 volume := by
  let φ := LpMollification.shrinkingBump
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := LpMollification.shrinkingBump_radius_tendsto
  have hF (n : ℕ) : AEStronglyMeasurable
      (NewtonCompactHessianThree.hessian (mollified (φ n) u)) (domainMeasure (ball (0 : Domain) 1)) :=
    (NewtonCompactHessianThree.hessian_memLp_three _ (mollified_contDiff (φ n) hu hν)
      (mollified_compact (φ n) u)).aestronglyMeasurable.restrict
  have hlim : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) 1),
      Tendsto (fun n => NewtonCompactHessianThree.hessian (mollified (φ n) u) x) atTop
        (𝓝 (NewtonCompactHessianThree.hessian u x)) := by
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure Domain)) measurableSet_ball] with x hx
    exact hessian_mollified_tendsto hφ hu hν (by simpa only [mem_ball,dist_zero_right] using hx)
  have hb (n : ℕ) : eLpNorm (NewtonCompactHessianThree.hessian (mollified (φ n) u)) 3
      (domainMeasure (ball (0 : Domain) 1)) ≤
      ENNReal.ofReal NewtonCompactHessianThree.constant*eLpNorm (source u) 3 volume := by
    exact (MeasureTheory.eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (mollified_hessian_eLpNorm_le (φ n) hu hν hf)
  calc
    _ ≤ atTop.liminf (fun n => eLpNorm (NewtonCompactHessianThree.hessian (mollified (φ n) u)) 3
        (domainMeasure (ball (0 : Domain) 1))) := Lp.eLpNorm_lim_le_liminf_eLpNorm hF _
        (aestronglyMeasurable_of_tendsto_ae atTop hF hlim) hlim
    _ ≤ atTop.liminf (fun _ : ℕ => ENNReal.ofReal NewtonCompactHessianThree.constant*
        eLpNorm (source u) 3 volume) := liminf_le_liminf (Eventually.of_forall hb)
    _ = _ := by rw [liminf_const]

end
end YangMillsUniqueness.Spatial.KelvinBallHessianThree
