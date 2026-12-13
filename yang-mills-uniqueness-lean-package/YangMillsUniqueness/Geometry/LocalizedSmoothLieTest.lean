import YangMillsUniqueness.Geometry.ChartScalarTestExtension
import YangMillsUniqueness.Geometry.SmoothLieBundleTest

/-! Genuine global smooth Lie bundle tests from arbitrary smooth local
arrays multiplied by compact-support Euclidean scalar tests. Lie values
and smoothness across the chart boundary are derived, and the exact local
coordinates are the original scalar-array product. -/

namespace YangMillsUniqueness.Geometry.LocalizedSmoothLieTest
noncomputable section
open Bundle Manifold Set Function Filter Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [T2Space M] [CompactSpace M]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (G : ClosedMatrixGroup rank)
  (d : PrincipalFrameCocycle.Data G (CompactBundleCover.frames (rank := rank) (E := E)))
  (j : CompactBundleCover.indices (rank := rank) (E := E)) (p : M)
local notation "e" => CompactBundleCover.frames j

omit [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [∀ x, NormedSpace ℝ (E x)] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem scalar_support_domain (η : Domain → ℝ) (hcompact : HasCompactSupport η)
    (htarget : tsupport η ⊆ (chartAt Domain p).target)
    (hframe : MapsTo (chartAt Domain p).symm (tsupport η) (CompactBundleCover.frames j).baseSet) :
    tsupport (ChartScalarTestExtension.pullback p η) ⊆ (chartAt Domain p).source ∩ (CompactBundleCover.frames j).baseSet := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := ChartScalarTestExtension.tsupport_subset p η hcompact htarget hx
  exact ⟨(chartAt Domain p).map_target (htarget hy),hframe hy⟩

def test (η : Domain → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcompact : HasCompactSupport η)
    (htarget : tsupport η ⊆ (chartAt Domain p).target)
    (hframe : MapsTo (chartAt Domain p).symm (tsupport η) (CompactBundleCover.frames j).baseSet)
    (q : Domain → Fin 4 → MatrixFiber rank) (hq : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (fun y => q y a))
    (hLie : ∀ y ∈ tsupport η, ∀ a, q y a∈G.lie) : SmoothLieBundleTest.Test (E := E) G where
  oneForm x := ChartScalarTestExtension.pullback p η x • BundleOneFormCoordinates.lift e p q x
  smooth := (ChartScalarTestExtension.smooth p η hη hcompact htarget).contMDiffOn.smul_section_of_tsupport
    ((chartAt Domain p).open_source.inter (CompactBundleCover.frames j).open_baseSet)
    (scalar_support_domain j p η hcompact htarget hframe) (SmoothOneFormLift.smoothOn e p q hq)
  lie x v := by
    by_cases hz : ChartScalarTestExtension.pullback p η x=0
    · simp only [hz,zero_smul,zero_apply]
      exact (AdjointLieFiber.fiber (E := E) G x).zero_mem
    · have hx := scalar_support_domain j p η hcompact htarget hframe (subset_tsupport _ hz)
      have hηx : chartAt Domain p x∈tsupport η := by
        have hn : η (chartAt Domain p x)≠0 := by
          rwa [ChartScalarTestExtension.pullback_of_mem p η hx.1] at hz
        exact subset_tsupport _ hn
      change ChartScalarTestExtension.pullback p η x • BundleOneFormCoordinates.lift e p q x v∈_
      apply (AdjointLieFiber.fiber (E := E) G x).smul_mem
      apply (AdjointLieFiber.mem_iff G d j hx.2 _).mpr
      change (CompactBundleCover.frames j).continuousLinearMapAt ℝ x
        ((CompactBundleCover.frames j).symmL ℝ x (BundleCotangentMetric.form (trivializationAt Domain (TangentSpace I) p) x
          (q (chartAt Domain p x)) v))∈G.lie
      rw [(CompactBundleCover.frames j).continuousLinearMapAt_symmL hx.2,BundleCotangentMetric.form_apply]
      exact G.lie.sum_mem (fun a _ => G.lie.smul_mem _ (hLie _ hηx a))

theorem coefficients (η : Domain → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcompact : HasCompactSupport η)
    (htarget : tsupport η ⊆ (chartAt Domain p).target)
    (hframe : MapsTo (chartAt Domain p).symm (tsupport η) (CompactBundleCover.frames j).baseSet)
    (q : Domain → Fin 4 → MatrixFiber rank) (hq : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (fun y => q y a))
    (hLie : ∀ y ∈ tsupport η, ∀ a, q y a∈G.lie) {y : Domain}
    (hy : y∈(chartAt Domain p).target) (he : (chartAt Domain p).symm y∈(CompactBundleCover.frames j).baseSet) (a : Fin 4) :
    BundleOneFormCoordinates.coefficients e p (test G d j p η hη hcompact htarget hframe q hq hLie).oneForm y a=
      η y • q y a := by
  change (CompactBundleCover.frames j).continuousLinearMapAt ℝ ((chartAt Domain p).symm y)
    ((ChartScalarTestExtension.pullback p η ((chartAt Domain p).symm y) •
      BundleOneFormCoordinates.lift e p q ((chartAt Domain p).symm y))
      (frame p ((chartAt Domain p).symm y) a))=_
  rw [smul_apply,map_smul,ChartScalarTestExtension.pullback_inverse p η hy]
  congr 1
  exact BundleOneFormCoordinates.coefficients_lift e p q hy he a

theorem zero_outside (η : Domain → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcompact : HasCompactSupport η)
    (htarget : tsupport η ⊆ (chartAt Domain p).target)
    (hframe : MapsTo (chartAt Domain p).symm (tsupport η) (CompactBundleCover.frames j).baseSet)
    (q : Domain → Fin 4 → MatrixFiber rank) (hq : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (fun y => q y a))
    (hLie : ∀ y ∈ tsupport η, ∀ a, q y a∈G.lie) {x : M}
    (hx : x∉(chartAt Domain p).symm '' tsupport η) :
    (test G d j p η hη hcompact htarget hframe q hq hLie).oneForm x=0 := by
  have hz : ChartScalarTestExtension.pullback p η x=0 := by
    by_contra h
    exact hx (ChartScalarTestExtension.support_subset p η h)
  change ChartScalarTestExtension.pullback p η x • BundleOneFormCoordinates.lift e p q x=0
  rw [hz,zero_smul]

include d in
theorem exists_prescribed_coordinates {y : Domain}
    (hy : y∈SmoothBundleFrame.source e e p) (Q : Fin 4 → MatrixFiber rank)
    (hQ : ∀ a, Q a∈G.lie) :
    ∃ ψ : SmoothLieBundleTest.Test (E := E) G,
      ∀ a, BundleOneFormCoordinates.coefficients e p ψ.oneForm y a=Q a := by
  obtain ⟨η,hs,hcompact,hη,_,hone⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    ((SmoothBundleFrame.source_open e e p).mem_nhds hy)
  have htarget : tsupport η⊆(chartAt Domain p).target := fun _ hz =>
    SmoothBundleFrame.source_target e e p (hs hz)
  have hframe : MapsTo (chartAt Domain p).symm (tsupport η) (CompactBundleCover.frames j).baseSet :=
    fun _ hz => (SmoothBundleFrame.source_frames e e p (hs hz)).1
  refine ⟨test G d j p η hη hcompact htarget hframe (fun _ => Q) (fun _ => contDiff_const)
    (fun _ _ a => hQ a),?_⟩
  intro a
  rw [coefficients G d j p η hη hcompact htarget hframe (fun _ => Q) (fun _ => contDiff_const)
    (fun _ _ a => hQ a) (SmoothBundleFrame.source_target e e p hy)
    (SmoothBundleFrame.source_frames e e p hy).1 a,hone,one_smul]

include d in
theorem exists_nonzero_at {y : Domain} (hy : y∈SmoothBundleFrame.source e e p)
    (Q : Fin 4 → MatrixFiber rank) (hQ : ∀ a, Q a∈G.lie) {a : Fin 4} (hQa : Q a≠0) :
    ∃ ψ : SmoothLieBundleTest.Test (E := E) G, ψ.oneForm ((chartAt Domain p).symm y)≠0 := by
  obtain ⟨ψ,hψ⟩ := exists_prescribed_coordinates G d j p hy Q hQ
  refine ⟨ψ,?_⟩
  intro hzero
  apply hQa
  rw [← hψ a]
  simp only [BundleOneFormCoordinates.coefficients,hzero,zero_apply,map_zero]

end
end YangMillsUniqueness.Geometry.LocalizedSmoothLieTest
