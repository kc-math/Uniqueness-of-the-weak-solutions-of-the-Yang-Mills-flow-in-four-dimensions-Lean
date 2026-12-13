import YangMillsUniqueness.Geometry.BundleOverlapWindows

/-! Actual overlap windows can be refined to literal common coordinate
balls whose two images lie inside the prescribed physical source balls.
All data are constructed from open containment at the chosen point. -/
namespace YangMillsUniqueness.Geometry.BundleOverlapBallRefinement
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Metric
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch ManifoldSobolevChart BundleAtlasH1Space
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [FiberBundle (MatrixFiber rank) E]
  {ι : Type*} {centers : ι → M} {patches : ∀ i, Patch (centers i)}
  {frames : ι → Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)}
  {i j : ι} (o : Overlap centers patches frames i j)
  (y bL bR : Domain) (rL rR : ℝ)

structure Data where
  radius : ℝ
  positive : 0<radius
  within : closedBall y radius⊆o.U
  left : ∀ z∈closedBall y radius,o.leftChart z∈ball bL rL
  right : ∀ z∈closedBall y radius,o.rightChart z∈ball bR rR

theorem nonempty_data (hy : y∈o.U) (hL : o.leftChart y∈ball bL rL)
    (hR : o.rightChart y∈ball bR rR) : Nonempty (Data o y bL bR rL rR) := by
  have hyL := o.compact_left (o.patch_compact hy)
  have hyR := o.compact_right (o.patch_compact hy)
  have hn : (o.U∩o.leftChart ⁻¹' ball bL rL)∩o.rightChart ⁻¹' ball bR rR∈𝓝 y :=
    inter_mem (inter_mem (o.open_patch.mem_nhds hy)
      ((o.leftChart.continuousAt hyL).preimage_mem_nhds (isOpen_ball.mem_nhds hL)))
      ((o.rightChart.continuousAt hyR).preimage_mem_nhds (isOpen_ball.mem_nhds hR))
  obtain ⟨R,hRpos,hsub⟩ := Metric.mem_nhds_iff.mp hn
  have hs : closedBall y (R/2)⊆ball y R := closedBall_subset_ball (by linarith)
  exact ⟨⟨R/2,by positivity,fun _ hz => (hsub (hs hz)).1.1,
    fun _ hz => (hsub (hs hz)).1.2,fun _ hz => (hsub (hs hz)).2⟩⟩

def choose (hy : y∈o.U) (hL : o.leftChart y∈ball bL rL)
    (hR : o.rightChart y∈ball bR rR) : Data o y bL bR rL rR :=
  Classical.choice (nonempty_data o y bL bR rL rR hy hL hR)

variable (d : Data o y bL bR rL rR)

def window : Overlap centers patches frames i j :=
  { o with
    K := closedBall y d.radius
    U := ball y d.radius
    compact := isCompact_closedBall _ _
    nonempty := ⟨y,mem_closedBall_self d.positive.le⟩
    open_patch := isOpen_ball
    patch_compact := ball_subset_closedBall
    compact_left := fun _ hz => o.compact_left (o.patch_compact (d.within hz))
    compact_right := fun _ hz => o.compact_right (o.patch_compact (d.within hz))
    left_image := by
      rintro _ ⟨z,hz,rfl⟩
      exact o.left_image ⟨z,d.within (ball_subset_closedBall hz),rfl⟩
    right_image := by
      rintro _ ⟨z,hz,rfl⟩
      exact o.right_image ⟨z,d.within (ball_subset_closedBall hz),rfl⟩ }

theorem window_domain : (window o y bL bR rL rR d).U=ball y d.radius := rfl

theorem window_subset : (window o y bL bR rL rR d).U⊆o.U :=
  ball_subset_closedBall.trans d.within

theorem center_mem : y∈(window o y bL bR rL rR d).U := mem_ball_self d.positive

theorem left_image : (window o y bL bR rL rR d).leftWindow.image⊆ball bL rL := by
  rintro _ ⟨z,hz,rfl⟩
  exact d.left z (ball_subset_closedBall hz)

theorem right_image : (window o y bL bR rL rR d).rightWindow.image⊆ball bR rR := by
  rintro _ ⟨z,hz,rfl⟩
  exact d.right z (ball_subset_closedBall hz)

theorem left_chart : (window o y bL bR rL rR d).leftChart=o.leftChart := rfl

theorem right_chart : (window o y bL bR rL rR d).rightChart=o.rightChart := rfl

end
end YangMillsUniqueness.Geometry.BundleOverlapBallRefinement
