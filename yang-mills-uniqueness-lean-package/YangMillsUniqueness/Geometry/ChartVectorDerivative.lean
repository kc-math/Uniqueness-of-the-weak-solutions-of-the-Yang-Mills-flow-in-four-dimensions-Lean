import YangMillsUniqueness.Geometry.ManifoldVectorDerivative

/-! Actual coordinate components of the manifold derivative. The frame
is the inverse tangent chart, so this follows from the manifold chain
rule and the ordinary Euclidean derivative identity. -/

namespace YangMillsUniqueness.Geometry.ChartVectorDerivative
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment ManifoldTangentMetric ManifoldVectorDerivative
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem coordinate (p : M) {q : M → V} {x : M} (hx : x ∈ (chartAt Domain p).source)
    (hq : MDifferentiableAt I 𝓘(ℝ, V) q x) (i : Fin 4) :
    derivative q x (frame p x i) =
      fderiv ℝ (fun y => q ((chartAt Domain p).symm y)) (chartAt Domain p x)
        (EuclideanSpace.single i 1) := by
  have hx' : x ∈ (extChartAt I p).source := by simpa only [extChartAt_source] using hx
  have hinv : MDifferentiableAt I I (extChartAt I p).symm (extChartAt I p x) := by
    simpa only [I, mfld_simps, mdifferentiableWithinAt_univ] using
      (mdifferentiableWithinAt_extChartAt_symm (I := I) ((extChartAt I p).map_source hx'))
  have h := mfderiv_comp_apply_of_eq (extChartAt I p x) hq hinv
    ((extChartAt I p).left_inv hx') (EuclideanSpace.single i 1)
  rw [frame_eq_inverse_chart p hx i]
  have hh := h.symm
  simp only [ManifoldVectorDerivative.derivative, I, mfld_simps, mfderivWithin_univ,
    mfderiv_eq_fderiv, NormedSpace.fromTangentSpace, tangentSpaceCastModel, ContinuousLinearMap.comp_apply,
    (chartAt Domain p).left_inv hx, Function.comp_def] at hh
  convert hh using 1
  · rfl
  · simp only [ManifoldVectorDerivative.derivative, I, mfld_simps, mfderivWithin_univ]
    rfl
  · rfl

end
end YangMillsUniqueness.Geometry.ChartVectorDerivative
