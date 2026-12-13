import YangMillsUniqueness.Spatial.LocalChartCompactPush
import YangMillsUniqueness.Geometry.CollarOneFormRoundtrip

/-! An actual compact smooth inverse-chart one-form test. The inverse
differential is retained. Its support lies in the actual compact chart
image; proper Lie membership and pointwise covector recovery are proved. -/

namespace YangMillsUniqueness.Spatial.LocalChartCompactOneForm
noncomputable section
open Set Filter Geometry WeakCoulombAlignment NonlinearChartDifferential
open scoped ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
variable {rank : ℕ} (e : OpenPartialHomeomorph Domain Domain)

def raw (v : CoefficientFiber rank) (x : Domain) : CoefficientFiber rank := action (fderiv ℝ e.symm x) v
def field (φ : Domain → ℝ) (v : CoefficientFiber rank) : Domain → CoefficientFiber rank :=
  LocalChartCompactPush.push e φ (raw e v)

theorem inverse_coefficient_smooth (hi : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target) (i a : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (fderiv ℝ e.symm x (EuclideanSpace.single i 1)) a) e.target := by
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ e.symm) e.target := by
    intro x hx
    exact ((hi.contDiffAt (e.open_target.mem_nhds hx)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt
  exact (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) a).contDiff.comp_contDiffOn
    (hd.clm_apply contDiffOn_const)

theorem raw_smooth (hi : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target) (v : CoefficientFiber rank) :
    ContDiffOn ℝ (⊤ : ℕ∞) (raw e v) e.target := by
  apply contDiffOn_piLp' 2
  intro i
  change ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∑ a : Fin 4,
    (fderiv ℝ e.symm x (EuclideanSpace.single i 1)) a • v a) e.target
  apply ContDiffOn.sum
  intro a _
  exact (inverse_coefficient_smooth e hi i a).smul contDiffOn_const

theorem smooth (hi : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target)
    (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ⊆e.source) (v : CoefficientFiber rank) :
    ContDiff ℝ (⊤ : ℕ∞) (field e φ v) :=
  LocalChartCompactPush.smooth e φ (raw e v) hi hφ hc hs (raw_smooth e hi v)

theorem smooth_component (hi : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target)
    (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ⊆e.source) (v : CoefficientFiber rank) (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => field e φ v x i) :=
  (contDiff_piLp 2).mp (smooth e hi φ hφ hc hs v) i

theorem support_subset (φ : Domain → ℝ) (hc : HasCompactSupport φ)
    (hs : tsupport φ⊆e.source) (v : CoefficientFiber rank) :
    tsupport (field e φ v)⊆e '' tsupport φ := LocalChartCompactPush.tsupport_subset e φ (raw e v) hc hs

theorem compact_support (φ : Domain → ℝ) (hc : HasCompactSupport φ)
    (hs : tsupport φ⊆e.source) (v : CoefficientFiber rank) : HasCompactSupport (field e φ v) :=
  LocalChartCompactPush.compact_support e φ (raw e v) hc hs

theorem field_of_mem (φ : Domain → ℝ) (v : CoefficientFiber rank) {x : Domain} (hx : x∈e.target) :
    field e φ v x=action (fderiv ℝ e.symm x) (φ (e.symm x) • v) := by
  rw [field,LocalChartCompactPush.push_of_mem e φ (raw e v) hx]
  exact (map_smul (actionL (fderiv ℝ e.symm x)) _ v).symm

theorem mem_lie (G : ClosedMatrixGroup rank) (φ : Domain → ℝ) (v : CoefficientFiber rank)
    (hv : ∀ a,v a∈G.lie) (x : Domain) (i : Fin 4) : field e φ v x i∈G.lie := by
  by_cases hx : x∈e.target
  · rw [field_of_mem e φ v hx,action_apply]
    exact G.lie.sum_mem (fun a _ => G.lie.smul_mem _ (G.lie.smul_mem _ (hv a)))
  · have hz := LocalChartCompactPush.push_of_notMem e φ (raw e v) hx
    change field e φ v x=0 at hz
    rw [hz,PiLp.zero_apply]
    exact G.lie.zero_mem

theorem roundtrip (w : NonlinearChartMeasure.Window) (φ : Domain → ℝ) (v : CoefficientFiber rank)
    {y : Domain} (hy : y∈w.chart.source) :
    action (fderiv ℝ w.chart y) (field w.chart φ v (w.chart y))=φ y • v := by
  rw [field_of_mem w.chart φ v (w.chart.map_source hy),w.chart.left_inv hy,
    CollarOneFormRoundtrip.action_comp,w.inverse_derivative hy,CollarOneFormRoundtrip.action_id]

end
end YangMillsUniqueness.Spatial.LocalChartCompactOneForm
