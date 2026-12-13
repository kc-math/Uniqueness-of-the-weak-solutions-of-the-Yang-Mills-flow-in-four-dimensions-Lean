import YangMillsUniqueness.Geometry.BundleChartWeakH1

/-!
# Compact ball comparison windows in any prescribed bundle chart

The new center of coordinates is prescribed, rather than chosen as the
manifold point. The actual coordinate transition is restricted to the
old patch and both actual frames. Continuity constructs a positive ball
whose entire compact closure remains in this common domain.
-/

namespace YangMillsUniqueness.Geometry.BundleChartBallWindows
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Metric
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch ManifoldSobolevChart
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  (e f : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) (p q : M) (s : Patch q)

structure Data (y : Domain) where
  window : C2ChartCoefficients.Window2
  radius : ℝ
  positive : 0 < radius
  open_ball : window.U = ball y radius
  closed_ball : window.K = closedBall y radius
  compact_target : window.K ⊆ (chartAt Domain p).target
  source_transition : window.chart.source ⊆ (transition p q).source
  agrees : EqOn window.chart (transition p q) window.chart.source
  base_continuous : ContinuousOn (chartAt Domain p).symm window.chart.source
  frame_domain : MapsTo (chartAt Domain p).symm window.chart.source (e.baseSet ∩ f.baseSet)
  image_patch : window.toWindow.image ⊆ s.U

def Data.ballWindow {y : Domain} (b : Data e f p q s y) : C2ChartCoefficients.Window2 :=
  { b.window with
    U := ball y b.radius
    open_patch := isOpen_ball
    patch_compact := fun _ hz => b.window.patch_compact (b.open_ball.symm ▸ hz) }

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E] in
theorem Data.ball_image {y : Domain} (b : Data e f p q s y) : b.ballWindow.toWindow.image ⊆ s.U := by
  rintro _ ⟨z, hz, rfl⟩
  exact b.image_patch ⟨z, b.open_ball.symm ▸ hz, rfl⟩

omit [RiemannianBundle (fun x : M => TangentSpace I x)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E] in
theorem nonempty_data (hE : MapsTo (chartAt Domain q).symm s.U e.baseSet)
    {y : Domain} (hyt : y ∈ (chartAt Domain p).target)
    (hy : (chartAt Domain p).symm y ∈ s.region) (hyf : (chartAt Domain p).symm y ∈ f.baseSet) :
    Nonempty (Data e f p q s y) := by
  let S := chartAt Domain p '' ((chartAt Domain p).source ∩ (s.region ∩ f.baseSet))
  have hSo : IsOpen S := (chartAt Domain p).isOpen_image_of_subset_source
    ((chartAt Domain p).open_source.inter (s.region_open.inter f.open_baseSet)) inter_subset_left
  have hST : S ⊆ (chartAt Domain p).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (chartAt Domain p).map_source hx.1
  have hSV : MapsTo (chartAt Domain p).symm S (s.region ∩ f.baseSet) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [(chartAt Domain p).left_inv hx.1]
    exact hx.2
  have hSE : MapsTo (chartAt Domain p).symm S (e.baseSet ∩ f.baseSet) := by
    intro z hz
    have hzs := (hSV hz).1
    have he := hE (s.mem_region_iff.mp hzs).2
    rw [(chartAt Domain q).left_inv (s.region_source hzs)] at he
    exact ⟨he, (hSV hz).2⟩
  have hSi : S ⊆ (transition p q).source := fun z hz => ⟨hST hz, s.region_source (hSV hz).1⟩
  have hyS : y ∈ S := ⟨(chartAt Domain p).symm y, ⟨(chartAt Domain p).map_target hyt, hy, hyf⟩,
    (chartAt Domain p).right_inv hyt⟩
  let l := (transition p q).restrOpen S hSo
  have hyl : y ∈ l.source := ⟨hSi hyS, hyS⟩
  let w : NonlinearChartMeasure.Window :=
    { chart := l
      smooth := ((transition_smooth p q).of_le (by simp)).mono inter_subset_left
      inverse_smooth := ((inverse_transition_smooth p q).of_le (by simp)).mono inter_subset_left
      K := {y}
      compact := isCompact_singleton
      nonempty := singleton_nonempty y
      compact_source := fun z hz => (mem_singleton_iff.mp hz) ▸ hyl
      U := ∅
      open_patch := isOpen_empty
      patch_compact := empty_subset _ }
  have hyimage : w.chart y ∈ s.U := (s.mem_region_iff.mp hy).2
  obtain ⟨v, r, hr, hv, hU, hK, him⟩ := ChartLocalWindows.exists_ball_window w hyl s.open_patch hyimage
  have hv' : v.chart = l := hv
  let v2 : C2ChartCoefficients.Window2 := { v with
    smooth_two := by
      rw [hv']
      exact ((transition_smooth p q).of_le
        (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from
          WithTop.coe_le_coe.mpr le_top)).mono inter_subset_left }
  have hsub : v2.chart.source ⊆ S := by rw [show v2.chart = l from hv']; exact inter_subset_right
  refine ⟨{
    window := v2
    radius := r
    positive := hr
    open_ball := hU
    closed_ball := hK
    compact_target := fun z hz => hST (hsub (v2.compact_source hz))
    source_transition := by rw [show v2.chart = l from hv']; exact inter_subset_left
    agrees := by intro z _hz; rw [show v2.chart = l from hv']; rfl
    base_continuous := (chartAt Domain p).continuousOn_symm.mono (hsub.trans hST)
    frame_domain := fun z hz => hSE (hsub hz)
    image_patch := him }⟩

end
end YangMillsUniqueness.Geometry.BundleChartBallWindows
