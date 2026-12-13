import YangMillsUniqueness.Analysis.BilinearPrimitiveChain
import YangMillsUniqueness.Analysis.PointwiseBochnerPrimitive
import YangMillsUniqueness.Analysis.WeakTimeDerivativeMap
import YangMillsUniqueness.Geometry.MatrixFiber

/-!
# Actual weak time product rule for matrix paths

The product velocity is constructed in interval L2. Its primitive is
derived by bilinear Fubini from the original scalar-test weak derivatives.
This applies to the continuous raw gauge paths, without classical time
differentiability or a product primitive premise.
-/

namespace YangMillsUniqueness.WeakTimeMatrixProducts
noncomputable section
open MeasureTheory Set Filter Geometry
open scoped Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {rank : ℕ}

theorem memLp_mul_continuous {T : ℝ} {v g : ℝ → MatrixFiber rank}
    (hv : MemLp v 2 (volume.restrict (Icc 0 T))) (hg : ContinuousOn g (Icc 0 T)) :
    MemLp (fun t => v t*g t) 2 (volume.restrict (Icc 0 T)) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  apply hv.of_le_mul (hv.aestronglyMeasurable.mul (hg.aestronglyMeasurable measurableSet_Icc))
  filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t ht
  exact (norm_mul_le _ _).trans (by
    calc
      ‖v t‖*‖g t‖≤‖v t‖*C := mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _)
      _ = C*‖v t‖ := mul_comm _ _)

theorem memLp_continuous_mul {T : ℝ} {f w : ℝ → MatrixFiber rank}
    (hf : ContinuousOn f (Icc 0 T)) (hw : MemLp w 2 (volume.restrict (Icc 0 T))) :
    MemLp (fun t => f t*w t) 2 (volume.restrict (Icc 0 T)) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply hw.of_le_mul ((hf.aestronglyMeasurable measurableSet_Icc).mul hw.aestronglyMeasurable)
  filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t ht
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hC t ht) (norm_nonneg _))

def velocity (f g v w : ℝ → MatrixFiber rank) (t : ℝ) : MatrixFiber rank :=
  v t*g t+f t*w t

theorem memLp_velocity {T : ℝ} {f g v w : ℝ → MatrixFiber rank}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hw : MemLp w 2 (volume.restrict (Icc 0 T))) :
    MemLp (velocity f g v w) 2 (volume.restrict (Icc 0 T)) :=
  (memLp_mul_continuous hv hg).add (memLp_continuous_mul hf hw)

theorem primitive {T : ℝ} (hT : 0<T) {f g v w : ℝ → MatrixFiber rank}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hw : MemLp w 2 (volume.restrict (Icc 0 T)))
    (hfv : Model.HasWeakTimeDerivative f v T) (hgw : Model.HasWeakTimeDerivative g w T) :
    ∀ t∈Icc 0 T,f t*g t-f 0*g 0=∫ u in 0..t,velocity f g v w u := by
  have hpf := RestrictedWeakTimePrimitive.primitive hT hf hv hfv
  have hpg := RestrictedWeakTimePrimitive.primitive hT hg hw hgw
  have hvi : IntegrableOn v (Icc 0 T) := hv.integrable (by norm_num)
  have hwi : IntegrableOn w (Icc 0 T) := hw.integrable (by norm_num)
  intro t ht
  have hsub : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc_right ht.2
  have he := BilinearPrimitiveChain.chain (Reuse.realMultiplication (V := MatrixFiber rank)) ht.1
    (hf.mono hsub) (hg.mono hsub) (hvi.mono_set hsub) (hwi.mono_set hsub)
    (fun u hu => hpf u (hsub hu)) (fun u hu => hpg u (hsub hu))
  rw [intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc]
  exact he

theorem weak_derivative {T : ℝ} (hT : 0<T) {f g v w : ℝ → MatrixFiber rank}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hw : MemLp w 2 (volume.restrict (Icc 0 T)))
    (hfv : Model.HasWeakTimeDerivative f v T) (hgw : Model.HasWeakTimeDerivative g w T) :
    Model.HasWeakTimeDerivative (fun t => f t*g t) (velocity f g v w) T :=
  PointwiseBochnerPrimitive.weak_derivative_of_primitive hT.le (memLp_velocity hf hg hv hw)
    (primitive hT hf hg hv hw hfv hgw)

theorem sub_primitive {T : ℝ} (hT : 0<T) {f g v w : ℝ → MatrixFiber rank}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hw : MemLp w 2 (volume.restrict (Icc 0 T)))
    (hfv : Model.HasWeakTimeDerivative f v T) (hgw : Model.HasWeakTimeDerivative g w T) :
    ∀ t∈Icc 0 T,(f t-g t)-(f 0-g 0)=∫ u in 0..t,(v u-w u) := by
  have hp := RestrictedWeakTimePrimitive.primitive hT hf hv hfv
  have hq := RestrictedWeakTimePrimitive.primitive hT hg hw hgw
  have hviT : IntegrableOn v (Icc 0 T) := hv.integrable (by norm_num)
  have hwiT : IntegrableOn w (Icc 0 T) := hw.integrable (by norm_num)
  intro t ht
  have hvi : IntervalIntegrable v volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hviT.mono_set (Icc_subset_Icc_right ht.2))
  have hwi : IntervalIntegrable w volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hwiT.mono_set (Icc_subset_Icc_right ht.2))
  rw [intervalIntegral.integral_sub hvi hwi,← hp t ht,← hq t ht]
  abel

theorem sub_weak_derivative {T : ℝ} (hT : 0<T) {f g v w : ℝ → MatrixFiber rank}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hw : MemLp w 2 (volume.restrict (Icc 0 T)))
    (hfv : Model.HasWeakTimeDerivative f v T) (hgw : Model.HasWeakTimeDerivative g w T) :
    Model.HasWeakTimeDerivative (fun t => f t-g t) (fun t => v t-w t) T :=
  PointwiseBochnerPrimitive.weak_derivative_of_primitive hT.le (hv.sub hw)
    (sub_primitive hT hf hg hv hw hfv hgw)

end
end YangMillsUniqueness.WeakTimeMatrixProducts
