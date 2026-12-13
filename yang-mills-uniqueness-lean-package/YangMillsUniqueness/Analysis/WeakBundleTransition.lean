import YangMillsUniqueness.Analysis.WeakTimeMatrixProducts
import YangMillsUniqueness.Geometry.CoordinateGauge
import YangMillsUniqueness.Geometry.ClosedMatrixGroup
import Mathlib.Tactic.NoncommRing

/-!
# Weak evolution through a fixed bundle transition

For a time-independent transition K, the actual path f^T K g has a
constructed L2 weak velocity and primitive. Gauge reconstruction and
skewness derive its two-sided generator equation. The forced equation
for the difference of two such paths is a proved matrix identity, not
an overlap-equation premise. Coordinate/bundle source realization is
separate from this temporal transition calculation.
-/

namespace YangMillsUniqueness.WeakBundleTransition
noncomputable section
open MeasureTheory Set Filter Geometry
open scoped Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {rank : ℕ}

def left (K : MatrixFiber rank) : MatrixFiber rank →L[ℝ] MatrixFiber rank :=
  ((Reuse.realMultiplication (V := MatrixFiber rank)).flip K).comp MatrixFiber.transposeL

@[simp] theorem left_apply (K f : MatrixFiber rank) : left K f=MatrixFiber.transpose f*K := rfl

def path (K : MatrixFiber rank) (f g : ℝ → MatrixFiber rank) (t : ℝ) : MatrixFiber rank :=
  MatrixFiber.transpose (f t)*K*g t

def velocity (K : MatrixFiber rank) (f g v w : ℝ → MatrixFiber rank) (t : ℝ) : MatrixFiber rank :=
  (MatrixFiber.transpose (v t)*K)*g t+(MatrixFiber.transpose (f t)*K)*w t

theorem continuous {T : ℝ} (K : MatrixFiber rank) {f g : ℝ → MatrixFiber rank}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (path K f g) (Icc 0 T) :=
  ((left K).continuous.comp_continuousOn hf).mul hg

theorem memLp_velocity {T : ℝ} (K : MatrixFiber rank) {f g v w : ℝ → MatrixFiber rank}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hw : MemLp w 2 (volume.restrict (Icc 0 T))) :
    MemLp (velocity K f g v w) 2 (volume.restrict (Icc 0 T)) :=
  WeakTimeMatrixProducts.memLp_velocity ((left K).continuous.comp_continuousOn hf) hg
    (WeakTimeDerivativeMap.memLp_map (left K) hv) hw

theorem primitive {T : ℝ} (hT : 0<T) (K : MatrixFiber rank) {f g v w : ℝ → MatrixFiber rank}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hw : MemLp w 2 (volume.restrict (Icc 0 T)))
    (hfv : Model.HasWeakTimeDerivative f v T) (hgw : Model.HasWeakTimeDerivative g w T) :
    ∀ t∈Icc 0 T,path K f g t-path K f g 0=∫ u in 0..t,velocity K f g v w u :=
  WeakTimeMatrixProducts.primitive hT ((left K).continuous.comp_continuousOn hf) hg
    (WeakTimeDerivativeMap.memLp_map (left K) hv) hw
    (WeakTimeDerivativeMap.map (left K) hfv) hgw

theorem weak_derivative {T : ℝ} (hT : 0<T) (K : MatrixFiber rank) {f g v w : ℝ → MatrixFiber rank}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hv : MemLp v 2 (volume.restrict (Icc 0 T)))
    (hw : MemLp w 2 (volume.restrict (Icc 0 T)))
    (hfv : Model.HasWeakTimeDerivative f v T) (hgw : Model.HasWeakTimeDerivative g w T) :
    Model.HasWeakTimeDerivative (path K f g) (velocity K f g v w) T :=
  PointwiseBochnerPrimitive.weak_derivative_of_primitive hT.le (memLp_velocity K hf hg hv hw)
    (primitive hT K hf hg hv hw hfv hgw)

theorem generator_equation (K f g v w si sj : MatrixFiber rank)
    (hv : v=f*si) (hw : w=g*sj) (hsi : MatrixFiber.transpose si= -si) :
    (MatrixFiber.transpose v*K)*g+(MatrixFiber.transpose f*K)*w=
      (MatrixFiber.transpose f*K*g)*sj-si*(MatrixFiber.transpose f*K*g) := by
  rw [hv,hw,MatrixFiber.transpose_mul,hsi]
  simp only [neg_mul,mul_assoc,sub_eq_add_neg]
  abel

theorem mem_group (G : ClosedMatrixGroup rank) {K f g : MatrixFiber rank}
    (hK : K∈G.carrier) (hf : f∈G.carrier) (hg : g∈G.carrier) :
    MatrixFiber.transpose f*K*g∈G.carrier :=
  G.mul_mem (G.mul_mem (G.transpose_mem hf) hK) hg

theorem orthogonal (G : ClosedMatrixGroup rank) {K f g : MatrixFiber rank}
    (hK : K∈G.carrier) (hf : f∈G.carrier) (hg : g∈G.carrier) :
    (MatrixFiber.transpose f*K*g)*MatrixFiber.transpose (MatrixFiber.transpose f*K*g)=1 ∧
      MatrixFiber.transpose (MatrixFiber.transpose f*K*g)*(MatrixFiber.transpose f*K*g)=1 := by
  have hq := G.orthogonal _ (mem_group G hK hf hg)
  exact ⟨hq,CoordinateGauge.orthogonal_inverse _ hq⟩

theorem discrepancy_equation (q1 q2 v1 v2 si1 sj1 si2 sj2 : MatrixFiber rank)
    (h1 : v1=q1*sj1-si1*q1) (h2 : v2=q2*sj2-si2*q2) :
    v1-v2=(q1-q2)*sj1-si1*(q1-q2)+(q2*(sj1-sj2)-(si1-si2)*q2) := by
  rw [h1,h2]
  noncomm_ring

end
end YangMillsUniqueness.WeakBundleTransition
