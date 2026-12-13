import YangMillsUniqueness.Geometry.IntrinsicPatchDensity

/-! Genuine measurability of the intrinsic contractions of rough
coefficient fields. Only the actual local inverse metric is used. -/

namespace YangMillsUniqueness.Geometry.IntrinsicMetricPatch.Patch
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial.WeakCoulombAlignment
open ManifoldTangentMetric ManifoldIntrinsicEnergy
open scoped Bundle ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem one_aestronglyMeasurable (a : Domain → Fin 4 → V)
    (ha : ∀ i, AEStronglyMeasurable (fun y => a y i) (domainMeasure s.U)) :
    AEStronglyMeasurable (fun y => oneNormSq p y (a y)) (domainMeasure s.U) := by
  have h : AEStronglyMeasurable (fun y => ∑ i : Fin 4, ∑ j : Fin 4,
      s.inverseCoefficient i j y * inner ℝ (a y i) (a y j)) (domainMeasure s.U) :=
    Finset.aestronglyMeasurable_fun_sum _ (fun i _ => Finset.aestronglyMeasurable_fun_sum _ (fun j _ =>
      (s.inverseCoefficient_measurable i j).aestronglyMeasurable.mul ((ha i).inner (ha j))))
  apply h.congr
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => s.inverseCoefficient_ae i j))] with y hy
  simp only [oneNormSq]
  simp_rw [hy]

theorem tensor_aestronglyMeasurable (F : Domain → Fin 4 → Fin 4 → V)
    (hF : ∀ i j, AEStronglyMeasurable (fun y => F y i j) (domainMeasure s.U)) :
    AEStronglyMeasurable (fun y => tensorNormSq p y (F y)) (domainMeasure s.U) := by
  have h : AEStronglyMeasurable (fun y => ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      (s.inverseCoefficient i j y * s.inverseCoefficient k l y) * inner ℝ (F y i k) (F y j l)) (domainMeasure s.U) :=
    Finset.aestronglyMeasurable_fun_sum _ (fun i _ => Finset.aestronglyMeasurable_fun_sum _ (fun j _ =>
      Finset.aestronglyMeasurable_fun_sum _ (fun k _ => Finset.aestronglyMeasurable_fun_sum _ (fun l _ =>
        ((s.inverseCoefficient_measurable i j).aestronglyMeasurable.mul
          (s.inverseCoefficient_measurable k l).aestronglyMeasurable).mul ((hF i k).inner (hF j l))))))
  apply h.congr
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => s.inverseCoefficient_ae i j))] with y hy
  simp only [tensorNormSq]
  simp_rw [hy]

end
end YangMillsUniqueness.Geometry.IntrinsicMetricPatch.Patch
