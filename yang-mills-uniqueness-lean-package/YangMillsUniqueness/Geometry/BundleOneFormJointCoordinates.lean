import YangMillsUniqueness.Geometry.BundleOneFormCoordinates

/-! Joint spacetime smoothness of actual Hom-bundle one-forms gives
joint smoothness of their coefficients in the same spatial chart/frame. -/
namespace YangMillsUniqueness.Geometry.BundleOneFormJointCoordinates
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment
open ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {E : M → Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (e : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E))
  [e.IsLinear ℝ] [MemTrivializationAtlas e]

theorem coefficients_smooth (p : M)
    (A : ℝ → ∀ x : M, TangentSpace I x →L[ℝ] E x)
    {J : Set ℝ} {V : Set M} {U : Set Domain}
    (hA : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      (I.prod (modelWithCornersSelf ℝ (Domain →L[ℝ] MatrixFiber rank))) (⊤ : ℕ∞)
      (fun z : ℝ × M => (⟨z.2, A z.1 z.2⟩ :
        TotalSpace (Domain →L[ℝ] MatrixFiber rank)
          (fun x => TangentSpace I x →L[ℝ] E x))) (J ×ˢ V))
    (hV : V ⊆ (chartAt Domain p).source ∩ e.baseSet)
    (hU : U ⊆ (chartAt Domain p).target)
    (hUV : MapsTo (chartAt Domain p).symm U V) (i : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × Domain => BundleOneFormCoordinates.coefficients e p (A z.1) z.2 i)
      (J ×ˢ U) := by
  let eh := (trivializationAt Domain (TangentSpace I) p).continuousLinearMap (RingHom.id ℝ) e
  have hc := (eh.contMDiffOn_iff (show MapsTo
      (fun z : ℝ × M => (⟨z.2, A z.1 z.2⟩ :
        TotalSpace (Domain →L[ℝ] MatrixFiber rank)
          (fun x => TangentSpace I x →L[ℝ] E x)))
      (J ×ˢ V) eh.source from fun z hz => hV hz.2)).mp hA
  have hs : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod (modelWithCornersSelf ℝ Domain))
      ((modelWithCornersSelf ℝ ℝ).prod I) (⊤ : ℕ∞)
      (fun z : ℝ × Domain => (z.1, (chartAt Domain p).symm z.2)) (J ×ˢ U) :=
    contMDiffOn_fst.prodMk
      (((contMDiffOn_chart_symm (x := p)).mono hU).comp contMDiffOn_snd
        (fun _ hz => hz.2))
  have hf := (hc.2.comp hs (fun z hz => ⟨hz.1, hUV hz.2⟩)).clm_apply
    (show ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod (modelWithCornersSelf ℝ Domain))
      (modelWithCornersSelf ℝ Domain) (⊤ : ℕ∞)
      (fun _ : ℝ × Domain => EuclideanSpace.single i 1) (J ×ˢ U) from contMDiffOn_const)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hf
  exact contMDiffOn_iff_contDiffOn.mp hf

end
end YangMillsUniqueness.Geometry.BundleOneFormJointCoordinates
