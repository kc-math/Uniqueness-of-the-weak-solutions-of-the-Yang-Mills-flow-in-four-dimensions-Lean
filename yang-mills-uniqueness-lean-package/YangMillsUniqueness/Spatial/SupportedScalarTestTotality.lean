import YangMillsUniqueness.Spatial.SupportedScalarTestGraph
import YangMillsUniqueness.Spatial.GlobalWeakGradientUniqueness

/-! Actual compact scalar-times-constant tests determine every bounded
functional on the supported H1 space. The genuine finite matrix basis
and proved compact smooth graph approximation establish totality. -/

namespace YangMillsUniqueness.Spatial.SupportedScalarTestTotality
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment SupportedGlobalSobolevGraph
open scoped ENNReal Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (b : Domain) (r : ℝ)

theorem value_injective : Function.Injective (SupportedGlobalSobolevGraph.value (rank := rank) b r) := by
  intro z w he
  have hw : WeakGradient univ (SupportedGlobalSobolevGraph.value b r z) (SupportedGlobalSobolevGraph.gradient b r w) := by
    rw [he]
    exact SupportedGlobalSobolevGraph.weakGradient b r w
  have hD := GlobalWeakGradientUniqueness.weakGradient_unique _ _ _
    (SupportedGlobalSobolevGraph.weakGradient b r z) hw
  apply Subtype.ext
  apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ (GlobalSobolevGraph.Value rank) (GlobalSobolevGraph.Gradient rank)).injective
  exact Prod.ext he hD

variable (L K : StrongDual ℝ (Space (rank := rank) b r))
  (h : ∀ (τ : GlobalSobolevGraph.Test) (M : MatrixFiber rank) (hs : tsupport τ.fn⊆ball b r),
    L (SupportedScalarTestGraph.test τ M b r hs)=K (SupportedScalarTestGraph.test τ M b r hs))

include h in
theorem agree_smooth (f : Domain → MatrixFiber rank) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) (hs : tsupport f⊆ball b r)
    (z : Space (rank := rank) b r) (hz : SupportedGlobalSobolevGraph.value b r z =ᵐ[volume] f) : L z=K z := by
  let E : OrthonormalBasis (Fin (Module.finrank ℝ (MatrixFiber rank))) ℝ (MatrixFiber rank) := stdOrthonormalBasis ℝ (MatrixFiber rank)
  let τ := fun k : Fin (Module.finrank ℝ (MatrixFiber rank)) => (⟨fun x => inner ℝ (E k) (f x),
    (contDiff_const (c := E k)).inner ℝ hf,hc.comp_left (show inner ℝ (E k) (0 : MatrixFiber rank)=0 from inner_zero_right _)⟩ : GlobalSobolevGraph.Test)
  have ht (k : Fin (Module.finrank ℝ (MatrixFiber rank))) : tsupport (τ k).fn⊆tsupport f := by
    apply closure_minimal _ (isClosed_tsupport f)
    intro x hx
    by_contra hn
    apply hx
    change inner ℝ (E k) (f x)=0
    rw [image_eq_zero_of_notMem_tsupport hn,inner_zero_right]
  let Z := fun k => SupportedScalarTestGraph.test (τ k) (E k) b r ((ht k).trans hs)
  have he : (∑ k,Z k)=z := by
    apply value_injective b r
    rw [map_sum]
    apply Lp.ext
    filter_upwards [HilbertArrayLp.lp_sum_ae volume 2 Finset.univ
      (fun k => SupportedGlobalSobolevGraph.value b r (Z k)),
      ae_all_iff.mpr (fun k => SupportedScalarTestGraph.value_ae (τ k) (E k) b r ((ht k).trans hs)),hz] with x hsum hv hz
    rw [hsum,hz]
    exact (Finset.sum_congr rfl (fun k _ => hv k)).trans (E.sum_repr' (f x))
  rw [←he,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun k _ => h (τ k) (E k) ((ht k).trans hs))

include h in
theorem eq_of_scalar (hr : 0<r) : L=K := by
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨f,Z,hf,hc,hs,hv,_hD,hlim⟩ := SupportedGlobalSobolevGraph.exists_compact_smooth_approximation b r hr z
  have he (n : ℕ) : L (Z n)=K (Z n) := agree_smooth b r L K h (f n) (hf n) (hc n) (hs n) (Z n) (hv n)
  have hL := (L.continuous.tendsto z).comp hlim
  have hK := (K.continuous.tendsto z).comp hlim
  have hef : (fun n => L (Z n))=fun n => K (Z n) := funext he
  change Tendsto (fun n => L (Z n)) atTop (𝓝 (L z)) at hL
  rw [hef] at hL
  exact tendsto_nhds_unique hL hK

end
end YangMillsUniqueness.Spatial.SupportedScalarTestTotality
