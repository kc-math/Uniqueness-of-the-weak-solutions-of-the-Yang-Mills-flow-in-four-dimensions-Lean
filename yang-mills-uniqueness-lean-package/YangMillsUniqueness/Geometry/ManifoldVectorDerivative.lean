import YangMillsUniqueness.Geometry.ManifoldTangentMetric
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! Actual manifold derivative of a scalar times a vector field with
fixed target. This is used in the constructed bundle reference derivative. -/

namespace YangMillsUniqueness.Geometry.ManifoldVectorDerivative
noncomputable section
open Bundle Manifold Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def derivative (q : M → V) (x : M) : TangentSpace I x →L[ℝ] V := mfderiv I 𝓘(ℝ, V) q x

theorem smul {φ : M → ℝ} {q : M → V} {x : M}
    (hφ : MDifferentiableAt I 𝓘(ℝ) φ x) (hq : MDifferentiableAt I 𝓘(ℝ, V) q x)
    (v : TangentSpace I x) :
    derivative (fun y => φ y • q y) x v =
      derivative φ x v • q x + φ x • derivative q x v := by
  let B := (ContinuousLinearMap.lsmul ℝ ℝ (E := V)).isBoundedBilinearMap
  have hb : HasMFDerivAt (𝓘(ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V)
      (fun p : ℝ × V => p.1 • p.2) (φ x, q x) (B.deriv (φ x, q x)) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr (B.hasFDerivAt (φ x, q x))
  have h := (hb.comp x (hφ.hasMFDerivAt.prodMk hq.hasMFDerivAt)).mfderiv
  have he := congrArg (fun L => L v) h
  change derivative (fun y => φ y • q y) x v =
    B.deriv (φ x, q x) (derivative φ x v, derivative q x v) at he
  rw [IsBoundedBilinearMap.deriv_apply] at he
  simpa only [B, ContinuousLinearMap.lsmul_apply, add_comm] using he

end
end YangMillsUniqueness.Geometry.ManifoldVectorDerivative
