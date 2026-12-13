import YangMillsUniqueness.Geometry.ClosedGroupSlice
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Actual local exponential coordinates for closed matrix groups

The inverse function theorem is applied to Lie and normal directions in
the actual Frobenius matrix space. Normal isolation proves that the normal
coordinate of a nearby group element vanishes, giving both local inverse
identities. The ambient coordinate map is analytic near identity.

Adapted from YM/Gauge/Chart.lean in OpenAI-YM-20261028, revision
3456e5e75cf8d4cd558955a5c7638fba2d68f464, Apache-2.0. Lie coordinates here
are the constructed real Lie subspace itself, with no chosen color basis.
See OPENAI_YM_REUSE.md and third_party_licenses/OpenAI-YM-Apache-2.0.txt.
-/

namespace YangMillsUniqueness.Geometry.ClosedMatrixGroup

noncomputable section
open Function Filter Set NormedSpace Submodule
open scoped Topology InnerProductSpace ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {rank : ℕ} (G : ClosedMatrixGroup rank)

def addNormal : (G.lie × G.Normal) ≃L[ℝ] MatrixFiber rank :=
  (G.lie.prodEquivOfIsCompl G.lieᗮ G.lie.isCompl_orthogonal).toContinuousLinearEquiv

@[simp] theorem addNormal_apply (x : G.lie × G.Normal) : G.addNormal x = (x.1 : MatrixFiber rank)+x.2 := rfl

def lieExp (X : G.lie) : MatrixFiber rank := exp (X : MatrixFiber rank)

theorem lieExp_mem (X : G.lie) : G.lieExp X ∈ G.carrier := by
  simpa only [lieExp, one_smul] using X.property (1 : ℝ)

@[simp] theorem lieExp_zero : G.lieExp 0 = 1 := by simp only [lieExp, coe_zero, exp_zero]

theorem contDiff_matrixExp : ContDiff ℝ ω (exp : MatrixFiber rank → MatrixFiber rank) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (exp_analytic x).contDiffAt

theorem contDiff_lieExp : ContDiff ℝ ω G.lieExp :=
  contDiff_matrixExp.comp G.lie.subtypeL.contDiff

theorem lieExp_derivative_zero : HasFDerivAt G.lieExp G.lie.subtypeL 0 := by
  have he : HasFDerivAt (exp) (1 : MatrixFiber rank →L[ℝ] MatrixFiber rank)
      (G.lie.subtypeL (0 : G.lie)) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  change HasFDerivAt (fun X : G.lie => exp (X : MatrixFiber rank)) G.lie.subtypeL 0
  simpa only [Function.comp_def, Submodule.subtypeL_apply, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp] using he.comp (0 : G.lie) G.lie.subtypeL.hasFDerivAt

def expSplit (x : G.lie × G.Normal) : MatrixFiber rank := G.lieExp x.1*exp (x.2 : MatrixFiber rank)

@[simp] theorem expSplit_zero : G.expSplit 0 = 1 := by
  simp only [expSplit, Prod.fst_zero, Prod.snd_zero, lieExp_zero, coe_zero, exp_zero, mul_one]

theorem expSplit_diff : ContDiffAt ℝ ω G.expSplit 0 := by
  apply ContDiff.contDiffAt
  exact (G.contDiff_lieExp.comp contDiff_fst).mul (contDiff_matrixExp.comp (G.lieᗮ.subtypeL.contDiff.comp contDiff_snd))

theorem expSplit_derivative : HasFDerivAt G.expSplit (G.addNormal : (G.lie × G.Normal) →L[ℝ] MatrixFiber rank) 0 := by
  let d := G.lieᗮ.subtypeL ∘L ContinuousLinearMap.snd ℝ G.lie G.Normal
  have he : HasFDerivAt (exp) (1 : MatrixFiber rank →L[ℝ] MatrixFiber rank) (d 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  have hn := he.comp (0 : G.lie × G.Normal) d.hasFDerivAt
  have hh := (G.lieExp_derivative_zero.comp (0 : G.lie × G.Normal) hasFDerivAt_fst).mul' hn
  have hd : d+G.lie.subtypeL.comp (ContinuousLinearMap.fst ℝ G.lie G.Normal) =
      (G.addNormal : (G.lie × G.Normal) →L[ℝ] MatrixFiber rank) := by
    apply ContinuousLinearMap.ext
    intro p
    change (p.2 : MatrixFiber rank)+(p.1 : MatrixFiber rank) = (p.1 : MatrixFiber rank)+p.2
    exact add_comm _ _
  change HasFDerivAt G.expSplit _ 0 at hh
  simpa only [Function.comp_apply, Prod.fst_zero, lieExp_zero, map_zero, exp_zero, one_smul,
    MulOpposite.op_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, hd] using hh

private abbrev expCoordinates : OpenPartialHomeomorph (G.lie × G.Normal) (MatrixFiber rank) :=
  G.expSplit_diff.toOpenPartialHomeomorph _ G.expSplit_derivative (by simp)

def plog (X : MatrixFiber rank) : G.lie := (G.expCoordinates.symm X).1

private theorem coordinates_source : (0 : G.lie × G.Normal) ∈ G.expCoordinates.source :=
  ContDiffAt.mem_toOpenPartialHomeomorph_source ..

private theorem coordinates_target : (1 : MatrixFiber rank) ∈ G.expCoordinates.target := by
  rw [← G.expSplit_zero]
  exact ContDiffAt.image_mem_toOpenPartialHomeomorph_target ..

private theorem coordinates_one : G.expCoordinates.symm 1 = 0 := by
  rw [← G.expSplit_zero]
  exact G.expCoordinates.left_inv G.coordinates_source

@[simp] theorem plog_one : G.plog 1 = 0 := by simp only [plog, G.coordinates_one, Prod.fst_zero]

theorem plog_diff : ContDiffAt ℝ ω G.plog 1 := by
  have h := G.expSplit_diff.to_localInverse G.expSplit_derivative (by simp)
  rw [G.expSplit_zero] at h
  exact contDiffAt_fst.comp (1 : MatrixFiber rank) h

theorem plog_left : ∀ᶠ X : G.lie in 𝓝 0, G.plog (G.lieExp X) = X := by
  have h : Tendsto (fun X : G.lie => (X, (0 : G.Normal))) (𝓝 0) (𝓝 (0 : G.lie × G.Normal)) :=
    continuous_id.tendsto _ |>.prodMk_nhds tendsto_const_nhds
  filter_upwards [h.eventually (G.expCoordinates.open_source.mem_nhds G.coordinates_source)] with X hx
  have hh := G.expCoordinates.left_inv hx
  change G.expCoordinates.symm (G.expSplit (X, 0)) = _ at hh
  simpa only [plog, expSplit, coe_zero, exp_zero, mul_one] using congrArg Prod.fst hh

theorem plog_right : ∀ᶠ Q : MatrixFiber rank in 𝓝 1, Q ∈ G.carrier → G.lieExp (G.plog Q) = Q := by
  have he : Tendsto G.expCoordinates.symm (𝓝 1) (𝓝 (0 : G.lie × G.Normal)) := by
    rw [← G.coordinates_one]
    exact (G.expCoordinates.symm.continuousAt G.coordinates_target).tendsto
  have hn := (continuous_snd.tendsto (0 : G.lie × G.Normal)).comp he
  filter_upwards [hn.eventually G.normal_isolation,
    G.expCoordinates.open_target.mem_nhds G.coordinates_target] with Q hN hQtarget
  intro hQ
  let p := G.expCoordinates.symm Q
  have hg : G.lieExp p.1*exp (p.2 : MatrixFiber rank) = Q := G.expCoordinates.right_inv hQtarget
  have hexp : exp (p.2 : MatrixFiber rank) ∈ G.carrier := by
    have heq : exp (p.2 : MatrixFiber rank) = MatrixFiber.transpose (G.lieExp p.1)*Q := by
      rw [← hg, ← mul_assoc, G.left_inverse (G.lieExp_mem p.1), one_mul]
    rw [heq]
    exact G.mul_mem (G.transpose_mem (G.lieExp_mem p.1)) hQ
  have hs : p.2 = 0 := hN hexp
  change G.lieExp p.1 = Q
  simpa only [hs, coe_zero, exp_zero, mul_one] using hg

end
end YangMillsUniqueness.Geometry.ClosedMatrixGroup
