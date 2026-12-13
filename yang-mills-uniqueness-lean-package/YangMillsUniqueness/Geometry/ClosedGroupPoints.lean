import YangMillsUniqueness.Geometry.ClosedGroupChart
import Mathlib.Topology.Algebra.Group.Defs

/-!
# The actual compact topological group of matrix points

The closed orthogonal carrier carries its literal matrix product and
transpose inverse. Its ambient inclusion is continuous and injective,
and compactness follows from the already proved carrier compactness.

Adapted from the matrix-group interfaces in YM/Gauge/MatrixGroup.lean,
OpenAI-YM-20261028 revision 3456e5e75cf8d4cd558955a5c7638fba2d68f464,
Apache-2.0. This version uses real MatrixFiber and its actual closed carrier.
See OPENAI_YM_REUSE.md and third_party_licenses/OpenAI-YM-Apache-2.0.txt.
-/

namespace YangMillsUniqueness.Geometry.ClosedMatrixGroup

noncomputable section
open Set Filter
open scoped Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {rank : ℕ} (G : ClosedMatrixGroup rank)

def Point := {Q : MatrixFiber rank // Q ∈ G.carrier}

instance pointMetricSpace : MetricSpace G.Point := inferInstanceAs (MetricSpace ↥G.carrier)

instance pointGroup : Group G.Point where
  mul Q R := ⟨Q.1*R.1, G.mul_mem Q.2 R.2⟩
  one := ⟨1, G.one_mem⟩
  inv Q := ⟨MatrixFiber.transpose Q.1, G.transpose_mem Q.2⟩
  mul_assoc Q R T := Subtype.ext (mul_assoc Q.1 R.1 T.1)
  one_mul Q := Subtype.ext (one_mul Q.1)
  mul_one Q := Subtype.ext (mul_one Q.1)
  inv_mul_cancel Q := Subtype.ext (G.left_inverse Q.2)

def mat (Q : G.Point) : MatrixFiber rank := Q.1

theorem mat_mem (Q : G.Point) : G.mat Q ∈ G.carrier := Q.2

@[simp] theorem mat_one : G.mat 1 = 1 := rfl
@[simp] theorem mat_mul (Q R : G.Point) : G.mat (Q*R) = G.mat Q*G.mat R := rfl
@[simp] theorem mat_inv (Q : G.Point) : G.mat Q⁻¹ = MatrixFiber.transpose (G.mat Q) := rfl

theorem mat_injective : Function.Injective G.mat := fun _ _ h => Subtype.ext h

theorem continuous_mat : Continuous G.mat := continuous_subtype_val

instance pointCompactSpace : CompactSpace G.Point :=
  isCompact_iff_compactSpace.mp G.isCompact_carrier

instance pointTopologicalGroup : IsTopologicalGroup G.Point where
  continuous_mul := by
    change Continuous (fun p : G.Point × G.Point =>
      (⟨G.mat p.1*G.mat p.2, G.mul_mem p.1.2 p.2.2⟩ : ↥G.carrier))
    exact ((G.continuous_mat.comp continuous_fst).mul (G.continuous_mat.comp continuous_snd)).subtype_mk _
  continuous_inv := by
    change Continuous (fun Q : G.Point => (⟨MatrixFiber.transpose (G.mat Q), G.transpose_mem Q.2⟩ : ↥G.carrier))
    exact (MatrixFiber.transposeL.continuous.comp G.continuous_mat).subtype_mk _

@[simp] theorem mat_mul_transpose (Q : G.Point) : G.mat Q*MatrixFiber.transpose (G.mat Q) = 1 :=
  G.orthogonal _ Q.2

@[simp] theorem transpose_mul_mat (Q : G.Point) : MatrixFiber.transpose (G.mat Q)*G.mat Q = 1 :=
  G.left_inverse Q.2

def expPoint (X : G.lie) : G.Point := ⟨G.lieExp X, G.lieExp_mem X⟩

@[simp] theorem mat_expPoint (X : G.lie) : G.mat (G.expPoint X) = G.lieExp X := rfl

@[simp] theorem expPoint_zero : G.expPoint 0 = 1 := G.mat_injective G.lieExp_zero

theorem plog_right_point : ∀ᶠ Q : G.Point in 𝓝 1, G.expPoint (G.plog (G.mat Q)) = Q := by
  have h : Tendsto G.mat (𝓝 1) (𝓝 (1 : MatrixFiber rank)) := by
    simpa only [mat_one] using G.continuous_mat.tendsto (1 : G.Point)
  filter_upwards [h.eventually G.plog_right] with Q hQ
  exact G.mat_injective (hQ Q.2)

end
end YangMillsUniqueness.Geometry.ClosedMatrixGroup
