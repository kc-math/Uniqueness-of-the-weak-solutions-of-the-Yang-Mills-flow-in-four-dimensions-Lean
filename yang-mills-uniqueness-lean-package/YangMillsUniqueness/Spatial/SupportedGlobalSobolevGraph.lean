import YangMillsUniqueness.Spatial.GlobalSobolevGraph
import YangMillsUniqueness.Spatial.SupportedSobolevDensity

/-! The actual closed Hilbert space of global H1 fields supported on a
closed ball, and actual compact smooth interior graph approximation.
The support condition and its density theorem are proved, not supplied. -/

namespace YangMillsUniqueness.Spatial.SupportedGlobalSobolevGraph
noncomputable section
open MeasureTheory Geometry Set Metric Filter WithLp
open WeakCoulombAlignment
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (b : Domain) (r : ℝ)

def outside : GlobalSobolevGraph.Space rank →L[ℝ]
    Lp (MatrixFiber rank) 2 (volume.restrict (closedBall b r)ᶜ) :=
  (LpToLpRestrictCLM Domain (MatrixFiber rank) ℝ volume 2 (closedBall b r)ᶜ).comp GlobalSobolevGraph.value

def space : Submodule ℝ (GlobalSobolevGraph.Space rank) := LinearMap.ker (outside b r).toLinearMap

theorem space_closed : IsClosed (space (rank := rank) b r : Set (GlobalSobolevGraph.Space rank)) :=
  ContinuousLinearMap.isClosed_ker (outside b r)

abbrev Space := space (rank := rank) b r
instance completeSpace : CompleteSpace (Space (rank := rank) b r) := (space_closed b r).completeSpace_coe

def inclusion : Space (rank := rank) b r →L[ℝ] GlobalSobolevGraph.Space rank := (space b r).subtypeL
def value : Space (rank := rank) b r →L[ℝ] GlobalSobolevGraph.Value rank := GlobalSobolevGraph.value.comp (inclusion b r)
def gradient : Space (rank := rank) b r →L[ℝ] GlobalSobolevGraph.Gradient rank := GlobalSobolevGraph.gradient.comp (inclusion b r)

theorem supported (z : Space (rank := rank) b r) :
    ∀ᵐ x ∂volume,x∉closedBall b r → value b r z x=0 := by
  have he : outside b r z.val=0 := z.property
  have hz := Lp.coeFn_zero (MatrixFiber rank) 2 (volume.restrict (closedBall b r)ᶜ)
  rw [←he] at hz
  have hs : ∀ᵐ x ∂volume.restrict (closedBall b r)ᶜ,value b r z x=0 := by
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ (closedBall b r)ᶜ (value b r z),hz] with x hv hz
    change outside b r z.val x=(0 : Domain → MatrixFiber rank) x at hz
    exact hv.symm.trans hz
  exact (ae_restrict_iff' isClosed_closedBall.measurableSet.compl).mp hs

theorem mem_space_iff (z : GlobalSobolevGraph.Space rank) : z∈space b r ↔
    ∀ᵐ x ∂volume,x∉closedBall b r → GlobalSobolevGraph.value z x=0 := by
  constructor
  · intro hz
    exact supported b r ⟨z,hz⟩
  · intro hz
    change outside b r z=0
    apply Lp.ext
    have hs := (ae_restrict_iff' isClosed_closedBall.measurableSet.compl).mpr hz
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ (closedBall b r)ᶜ (GlobalSobolevGraph.value z),hs,
      Lp.coeFn_zero (MatrixFiber rank) 2 (volume.restrict (closedBall b r)ᶜ)] with x hv hs hzero
    exact hv.trans (hs.trans hzero.symm)

theorem weakGradient (z : Space (rank := rank) b r) : WeakGradient univ (value b r z) (gradient b r z) :=
  GlobalSobolevGraph.weak_gradient z.val

theorem norm_sq (z : Space (rank := rank) b r) : ‖z‖^2=‖value b r z‖^2+‖gradient b r z‖^2 :=
  GlobalSobolevGraph.norm_sq z.val

theorem exists_compact_smooth_approximation (hr : 0<r) (z : Space (rank := rank) b r) :
    ∃ (f : ℕ → Domain → MatrixFiber rank) (Z : ℕ → Space (rank := rank) b r),
      (∀ n,ContDiff ℝ (⊤ : ℕ∞) (f n)) ∧ (∀ n,HasCompactSupport (f n)) ∧
      (∀ n,tsupport (f n)⊆ball b r) ∧
      (∀ n,value b r (Z n) =ᵐ[volume] f n) ∧
      (∀ n,gradient b r (Z n) =ᵐ[volume] BallPoincare.coordinateGradient (f n)) ∧
      Tendsto Z atTop (𝓝 z) := by
  obtain ⟨f,v,D,hf,hc,hs,hv,hD,hvlim,hDlim⟩ :=
    SupportedSobolevDensity.exists_compact_smooth_approximation b hr
      (value b r z) (gradient b r z) (weakGradient b r z) (supported b r z)
  have hw (n : ℕ) : WeakGradient univ (v n) (D n) :=
    SmoothWeakGradient.weakGradient_congr
      (SmoothWeakGradient.weakGradient_coordinateGradient ((hf n).of_le (by simp)) univ)
      (by simpa only [domainMeasure,Measure.restrict_univ] using (hv n).symm)
      (by simpa only [domainMeasure,Measure.restrict_univ] using (hD n).symm)
  let W := fun n => GlobalSobolevGraph.ofWeakGradient (v n) (D n) (hw n)
  have hW (n : ℕ) : W n∈space b r := by
    apply (mem_space_iff b r (W n)).mpr
    filter_upwards [hv n] with x hx
    intro hnx
    exact hx.trans (image_eq_zero_of_notMem_tsupport (fun ht => hnx (ball_subset_closedBall (hs n ht))))
  let Z := fun n => (⟨W n,hW n⟩ : Space (rank := rank) b r)
  refine ⟨f,Z,hf,hc,hs,hv,hD,?_⟩
  apply tendsto_subtype_rng.mpr
  apply tendsto_subtype_rng.mpr
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.tendsto _).comp
    (hvlim.prodMk_nhds hDlim)

end
end YangMillsUniqueness.Spatial.SupportedGlobalSobolevGraph
