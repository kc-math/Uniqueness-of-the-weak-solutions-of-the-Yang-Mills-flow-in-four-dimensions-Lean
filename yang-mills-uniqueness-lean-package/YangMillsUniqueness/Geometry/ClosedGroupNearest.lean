import YangMillsUniqueness.Geometry.ClosedGroupPoints
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Actual nearest group points and tubular coordinates

Compactness constructs a nearest matrix-group point. Its normal equation
is derived from the actual exponential variation. The inverse function
theorem constructs an analytic local projection in the Frobenius metric.

Adapted from YM/Gauge/Nearest.lean in OpenAI-YM-20261028, revision
3456e5e75cf8d4cd558955a5c7638fba2d68f464, Apache-2.0. This version uses
real MatrixFiber, the actual closed carrier and Lie-subspace coordinates.
See OPENAI_YM_REUSE.md and third_party_licenses/OpenAI-YM-Apache-2.0.txt.
-/

namespace YangMillsUniqueness.Geometry.ClosedMatrixGroup

noncomputable section
open Function Filter Set NormedSpace Submodule
open scoped Topology InnerProductSpace ContDiff NNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {rank : ℕ} (G : ClosedMatrixGroup rank)

def Nearest (u : G.Point) (X : MatrixFiber rank) : Prop := ∀ v : G.Point, ‖X-G.mat u‖ ≤ ‖X-G.mat v‖

theorem nearest_exists (X : MatrixFiber rank) : ∃ u, G.Nearest u X := by
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (f := fun v : G.Point => ‖X-G.mat v‖) (continuous_const.sub G.continuous_mat).norm.continuousOn
  exact ⟨u, fun v => hu (Set.mem_univ v)⟩

theorem nearest_left (v u : G.Point) (X : MatrixFiber rank) :
    G.Nearest (v*u) (G.mat v*X) ↔ G.Nearest u X := by
  unfold Nearest
  rw [(Equiv.mulLeft v).surjective.forall]
  simp only [Equiv.coe_mulLeft, G.mat_mul, ← mul_sub,
    Gauge.norm_left_mul_orthogonal _ _ (G.transpose_mul_mat v)]

theorem nearest_right (v u : G.Point) (X : MatrixFiber rank) :
    G.Nearest (u*v) (X*G.mat v) ↔ G.Nearest u X := by
  unfold Nearest
  rw [(Equiv.mulRight v).surjective.forall]
  simp only [Equiv.coe_mulRight, G.mat_mul, ← sub_mul,
    Gauge.norm_right_mul_orthogonal _ _ (G.mat_mul_transpose v)]

theorem nearest_normal_one {X : MatrixFiber rank} (h : G.Nearest 1 X) : X-1 ∈ G.lieᗮ := by
  intro Y hY
  let y : G.lie := ⟨Y, hY⟩
  let f := fun t : ℝ => exp (t • Y)
  have he : f 0 = 1 := by simp only [f, zero_smul, exp_zero]
  have hd : HasDerivAt f Y 0 := by
    simpa only [f, zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const Y (0 : ℝ)
  have hg : IsLocalMin (fun t => ‖f t-X‖^2) 0 := by
    refine Eventually.of_forall fun t => ?_
    dsimp only
    rw [he, norm_sub_rev, norm_sub_rev (f t)]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    exact h (G.expPoint (t • y))
  have hh := hg.hasDerivAt_eq_zero (hd.sub_const X).norm_sq
  have h0 : inner ℝ (1-X) Y = 0 := by simpa only [he, sub_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] using hh
  rwa [← neg_sub, inner_neg_right, real_inner_comm, neg_eq_zero]

theorem nearest_normal {u : G.Point} {X : MatrixFiber rank} (h : G.Nearest u X) :
    MatrixFiber.transpose (G.mat u)*X-1 ∈ G.lieᗮ := by
  have hd := (G.nearest_left u⁻¹ u X).mpr h
  rw [inv_mul_cancel, G.mat_inv] at hd
  exact G.nearest_normal_one hd

def tubular (x : G.lie × G.Normal) : MatrixFiber rank := G.lieExp x.1*(1+(x.2 : MatrixFiber rank))

@[simp] theorem tubular_zero : G.tubular 0 = 1 := by
  simp only [tubular, Prod.fst_zero, Prod.snd_zero, lieExp_zero, coe_zero, add_zero, mul_one]

theorem tubular_diff : ContDiffAt ℝ ω G.tubular 0 := by
  apply ContDiff.contDiffAt
  exact (G.contDiff_lieExp.comp contDiff_fst).mul
    (contDiff_const.add (G.lieᗮ.subtypeL.contDiff.comp contDiff_snd))

theorem tubular_derivative : HasFDerivAt G.tubular (G.addNormal : (G.lie × G.Normal) →L[ℝ] MatrixFiber rank) 0 := by
  let d := G.lieᗮ.subtypeL ∘L ContinuousLinearMap.snd ℝ G.lie G.Normal
  have he : HasFDerivAt (fun p : G.lie × G.Normal => (1 : MatrixFiber rank)+(p.2 : MatrixFiber rank)) d 0 :=
    d.hasFDerivAt.const_add _
  have hh := (G.lieExp_derivative_zero.comp (0 : G.lie × G.Normal) hasFDerivAt_fst).mul' he
  have hd : d+G.lie.subtypeL.comp (ContinuousLinearMap.fst ℝ G.lie G.Normal) =
      (G.addNormal : (G.lie × G.Normal) →L[ℝ] MatrixFiber rank) := by
    apply ContinuousLinearMap.ext
    intro p
    change (p.2 : MatrixFiber rank)+(p.1 : MatrixFiber rank) = (p.1 : MatrixFiber rank)+p.2
    exact add_comm _ _
  change HasFDerivAt G.tubular _ 0 at hh
  simpa only [Function.comp_apply, Prod.fst_zero, Prod.snd_zero, lieExp_zero, coe_zero,
    add_zero, one_smul, MulOpposite.op_one, hd] using hh

private abbrev tube : OpenPartialHomeomorph (G.lie × G.Normal) (MatrixFiber rank) :=
  G.tubular_diff.toOpenPartialHomeomorph _ G.tubular_derivative (by simp)

def focus (X : MatrixFiber rank) : G.Point := G.expPoint (G.tube.symm X).1

private theorem tube_source : (0 : G.lie × G.Normal) ∈ G.tube.source :=
  ContDiffAt.mem_toOpenPartialHomeomorph_source ..

private theorem tube_target : (1 : MatrixFiber rank) ∈ G.tube.target := by
  rw [← G.tubular_zero]
  exact ContDiffAt.image_mem_toOpenPartialHomeomorph_target ..

private theorem tube_one : G.tube.symm 1 = 0 := by
  rw [← G.tubular_zero]
  exact G.tube.left_inv G.tube_source

@[simp] theorem focus_one : G.focus 1 = 1 := by simp only [focus, G.tube_one, Prod.fst_zero, expPoint_zero]

theorem focus_diff : ContDiffAt ℝ ω (fun X => G.mat (G.focus X)) 1 := by
  have h := G.tubular_diff.to_localInverse G.tubular_derivative (by simp)
  rw [G.tubular_zero] at h
  exact G.contDiff_lieExp.contDiffAt.comp (1 : MatrixFiber rank) (contDiffAt_fst.comp (1 : MatrixFiber rank) h)


private theorem nearest_focuses (b : MatrixFiber rank → G.Point) (h : ∀ X, G.Nearest (b X) X) :
    b =ᶠ[𝓝 1] G.focus := by
  let m (X : MatrixFiber rank) := G.mat (b X)
  have hj : Tendsto m (𝓝 (1 : MatrixFiber rank)) (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun X => norm_nonneg _) (g := fun X => 2*‖X-1‖)
    · intro X
      have he : ‖m X-X‖ ≤ ‖X-1‖ := by
        rw [norm_sub_rev]
        exact h X 1
      exact (norm_sub_le_norm_sub_add_norm_sub _ X _).trans (by linarith)
    · have hc : Continuous (fun X : MatrixFiber rank => 2*‖X-1‖) :=
        continuous_const.mul (continuous_id.sub continuous_const).norm
      simpa only [sub_self, norm_zero, mul_zero] using hc.tendsto (1 : MatrixFiber rank)
  have hn : Tendsto b (𝓝 (1 : MatrixFiber rank)) (𝓝 1) :=
    (G.continuous_mat.isClosedEmbedding G.mat_injective).tendsto_nhds_iff.mpr hj
  have hg : Tendsto G.plog (𝓝 1) (𝓝 0) := by
    simpa only [plog_one] using G.plog_diff.continuousAt.tendsto
  let u (X : MatrixFiber rank) : G.Normal := ⟨MatrixFiber.transpose (m X)*X-1, G.nearest_normal (h X)⟩
  have hu : Tendsto u (𝓝 1) (𝓝 0) := by
    apply (show Topology.IsEmbedding (Subtype.val : G.Normal → MatrixFiber rank) from
      Topology.IsEmbedding.subtypeVal).tendsto_nhds_iff.mpr
    have ht : Tendsto (fun X => MatrixFiber.transpose (m X)) (𝓝 (1 : MatrixFiber rank)) (𝓝 1) := by
      simpa only [MatrixFiber.transposeL_apply, MatrixFiber.transpose_one, Function.comp_def] using
        (MatrixFiber.transposeL.continuous.tendsto (1 : MatrixFiber rank)).comp hj
    simpa only [one_mul, sub_self, coe_zero, Function.comp_def, u, id_eq] using
      (ht.mul (tendsto_id (x := 𝓝 (1 : MatrixFiber rank)))).sub (tendsto_const_nhds (x := (1 : MatrixFiber rank)))
  let q (X : MatrixFiber rank) := (G.plog (m X), u X)
  have hq : Tendsto q (𝓝 1) (𝓝 (0 : G.lie × G.Normal)) := (hg.comp hj).prodMk_nhds hu
  filter_upwards [hq.eventually (G.tube.open_source.mem_nhds G.tube_source),
    hn.eventually G.plog_right_point] with X hx hz
  have ht : G.tubular (q X) = X := by
    change G.mat (G.expPoint (G.plog (G.mat (b X))))*
      (1+(MatrixFiber.transpose (G.mat (b X))*X-1)) = X
    rw [hz, add_sub_cancel, ← mul_assoc, G.mat_mul_transpose, one_mul]
  unfold focus
  rw [show G.tube.symm X = q X from by
    calc
      _ = G.tube.symm (G.tubular (q X)) := by rw [ht]
      _ = q X := G.tube.left_inv hx]
  exact hz.symm

theorem nearest_is_focus : ∀ᶠ X : MatrixFiber rank in 𝓝 1, ∀ u, G.Nearest u X → u = G.focus X := by
  classical
  let H (X : MatrixFiber rank) : Prop := ∃ u, G.Nearest u X ∧ u ≠ G.focus X
  let b (X : MatrixFiber rank) := if h : H X then h.choose else (G.nearest_exists X).choose
  have he (X : MatrixFiber rank) : G.Nearest (b X) X := by
    unfold b
    split
    next h => exact (Exists.choose_spec h).1
    exact (G.nearest_exists X).choose_spec
  filter_upwards [G.nearest_focuses b he] with X hx u hu
  by_contra hne
  have hd : H X := ⟨u, hu, hne⟩
  exact (Exists.choose_spec hd).2 (by simpa only [b, dite_eq_left hd] using hx)

/-- A single positive tube radius works around every group component. -/
theorem nearest_tube : ∃ δ : ℝ, 0 < δ ∧ ∀ X : MatrixFiber rank, ∀ v : G.Point,
    ‖X-G.mat v‖ < δ → ∃! u, G.Nearest u X := by
  obtain ⟨δ, hδ, hin⟩ := Metric.mem_nhds_iff.mp G.nearest_is_focus
  refine ⟨δ, hδ, fun X v hx => ?_⟩
  let U := G.mat v⁻¹*X
  have he : U ∈ Metric.ball 1 δ := by
    rw [Metric.mem_ball, dist_eq_norm, ← G.mat_one, ← inv_mul_cancel v, G.mat_mul]
    change ‖G.mat v⁻¹*X-G.mat v⁻¹*G.mat v‖ < δ
    rw [← mul_sub, Gauge.norm_left_mul_orthogonal _ _ (G.transpose_mul_mat v⁻¹)]
    exact hx
  obtain ⟨u, hu⟩ := G.nearest_exists X
  refine ⟨u, hu, fun z hz => ?_⟩
  exact mul_left_cancel ((hin he _ ((G.nearest_left v⁻¹ _ _).mpr hz)).trans
    (hin he _ ((G.nearest_left v⁻¹ _ _).mpr hu)).symm)

theorem focus_derivative : HasStrictFDerivAt (fun X => G.mat (G.focus X)) G.lie.starProjection 1 := by
  apply G.focus_diff.hasStrictFDerivAt' _ (by simp)
  have h : HasFDerivAt G.tube.symm (G.addNormal.symm : MatrixFiber rank →L[ℝ] (G.lie × G.Normal)) 1 := by
    rw [← G.tubular_zero]
    exact (G.tubular_diff.hasStrictFDerivAt' G.tubular_derivative (by simp)).to_localInverse.hasFDerivAt
  have hz : G.tube.symm 1 = 0 := G.tube_one
  have he : HasFDerivAt G.lieExp G.lie.subtypeL ((Prod.fst ∘ G.tube.symm) 1) := by
    rw [Function.comp_apply, hz]
    exact G.lieExp_derivative_zero
  have hu := he.comp 1 (hasFDerivAt_fst.comp 1 h)
  convert hu using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro X
    obtain ⟨⟨a, b⟩, rfl⟩ := G.addNormal.surjective X
    change G.lie.starProjection (G.addNormal (a, b)) =
      ((G.addNormal.symm (G.addNormal (a, b))).1 : MatrixFiber rank)
    rw [G.addNormal.symm_apply_apply, G.addNormal_apply, map_add,
      starProjection_eq_self_iff.mpr a.property, (G.lie.starProjection_apply_eq_zero_iff).mpr b.property, add_zero]

/-- The actual nearest-point increments approximate orthogonal Lie
projection uniformly on a sufficiently small identity neighborhood. -/
theorem nearest_approximate (ε : ℝ≥0) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ X Y : MatrixFiber rank, ‖X-1‖ < δ → ‖Y-1‖ < δ → ∀ u v,
      G.Nearest u X → G.Nearest v Y →
        ‖G.mat u-G.mat v-G.lie.starProjection (X-Y)‖ ≤ (ε : ℝ)*‖X-Y‖ := by
  obtain ⟨s, hs, H⟩ := G.focus_derivative.approximates_deriv_on_nhds (Or.inr hε)
  obtain ⟨δ, hp, hδ⟩ := Metric.mem_nhds_iff.mp (inter_mem hs G.nearest_is_focus)
  refine ⟨δ, hp, fun X Y hx hy u v hu hv => ?_⟩
  have hi := hδ (show X ∈ Metric.ball (1 : MatrixFiber rank) δ from by rwa [Metric.mem_ball, dist_eq_norm])
  have hj := hδ (show Y ∈ Metric.ball (1 : MatrixFiber rank) δ from by rwa [Metric.mem_ball, dist_eq_norm])
  rw [hi.2 u hu, hj.2 v hv]
  exact H X hi.1 Y hj.1

end
end YangMillsUniqueness.Geometry.ClosedMatrixGroup
