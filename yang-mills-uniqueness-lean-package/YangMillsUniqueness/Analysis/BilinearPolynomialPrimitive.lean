import YangMillsUniqueness.Analysis.BilinearPrimitiveChain

/-! The tested linear-plus-quadratic curvature polynomial has a genuine
Bochner time primitive, derived from that of its argument. The bounded
bilinear rule is proved by Fubini; no curvature derivative is assumed. -/

namespace YangMillsUniqueness.BilinearPolynomialPrimitive
noncomputable section
open MeasureTheory Set
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
variable {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  (L : H →L[ℝ] F) (B : H →L[ℝ] H →L[ℝ] F)

def polynomial (x : H) : F := L x+B x x
def rate (a v : ℝ → H) (t : ℝ) : F := L (v t)+(B (v t) (a t)+B (a t) (v t))

omit [CompleteSpace H] [CompleteSpace F] in
theorem continuous_polynomial : Continuous (polynomial L B) :=
  L.continuous.add (B.continuous₂.comp (continuous_id.prodMk continuous_id))

omit [CompleteSpace H] [CompleteSpace F] in
theorem rate_integrable {s t : ℝ} {a v : ℝ → H} (ha : ContinuousOn a (Icc s t))
    (hv : IntegrableOn v (Icc s t)) : IntegrableOn (rate L B a v) (Icc s t) :=
  (L.integrable_comp hv).add ((BilinearPrimitiveChain.integrable_right B hv ha).add
    (BilinearPrimitiveChain.integrable_left B ha hv))

omit [CompleteSpace H] [CompleteSpace F] in
theorem rate_memLp {s t : ℝ} {a v : ℝ → H} (ha : ContinuousOn a (Icc s t))
    (hv : MemLp v 2 (volume.restrict (Icc s t))) :
    MemLp (rate L B a v) 2 (volume.restrict (Icc s t)) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  have hm : AEStronglyMeasurable a (volume.restrict (Icc s t)) :=
    ha.aestronglyMeasurable measurableSet_Icc
  have hvm := hv.aestronglyMeasurable
  have hrm : AEStronglyMeasurable (rate L B a v) (volume.restrict (Icc s t)) :=
    (L.continuous.comp_aestronglyMeasurable hvm).add
      ((B.continuous₂.comp_aestronglyMeasurable (hvm.prodMk hm)).add
        (B.continuous₂.comp_aestronglyMeasurable (hm.prodMk hvm)))
  apply hv.of_le_mul hrm (c := ‖L‖+2*‖B‖*C)
  filter_upwards [self_mem_ae_restrict measurableSet_Icc] with τ hτ
  calc
    _ ≤ ‖L (v τ)‖+(‖B (v τ) (a τ)‖+‖B (a τ) (v τ)‖) :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ ‖L‖*‖v τ‖+(‖B‖*‖v τ‖*‖a τ‖+‖B‖*‖a τ‖*‖v τ‖) :=
      add_le_add (L.le_opNorm _) (add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _))
    _ ≤ ‖L‖*‖v τ‖+(‖B‖*‖v τ‖*C+‖B‖*C*‖v τ‖) := by
      gcongr <;> exact hC τ hτ
    _ = _ := by ring

theorem primitive {s t : ℝ} (hst : s≤t) {a v : ℝ → H} (ha : ContinuousOn a (Icc s t))
    (hv : IntegrableOn v (Icc s t)) (hp : ∀ τ∈Icc s t,a τ-a s=∫ u in s..τ,v u) :
    polynomial L B (a t)-polynomial L B (a s)=∫ τ in Icc s t,rate L B a v τ := by
  have hlin : L (a t)-L (a s)=∫ τ in Icc s t,L (v τ) := by
    rw [←map_sub,hp t ⟨hst,le_rfl⟩,intervalIntegral.integral_of_le hst,←integral_Icc_eq_integral_Ioc]
    exact (L.integral_comp_comm hv).symm
  have hquad := BilinearPrimitiveChain.chain B hst ha ha hv hv hp hp
  calc
    _ = (L (a t)-L (a s))+(B (a t) (a t)-B (a s) (a s)) := by dsimp only [polynomial]; abel
    _ = (∫ τ in Icc s t,L (v τ))+(∫ τ in Icc s t,(B (v τ) (a τ)+B (a τ) (v τ))) := by rw [hlin,hquad]
    _ = _ := (integral_add (L.integrable_comp hv)
      ((BilinearPrimitiveChain.integrable_right B hv ha).add (BilinearPrimitiveChain.integrable_left B ha hv))).symm

end
end YangMillsUniqueness.BilinearPolynomialPrimitive
