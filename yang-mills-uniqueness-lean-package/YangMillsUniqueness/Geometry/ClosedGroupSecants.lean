import YangMillsUniqueness.Geometry.ClosedGroupProjection

/-!
# Tangency of limits of actual group secants

Only countably many group points are needed. The proved derivative of
the nearest projection identifies each rescaled secant limit with its
tangent projection, without constructing an interpolating group curve.
-/

namespace YangMillsUniqueness.Geometry.ClosedMatrixGroup

noncomputable section
open Filter Set
open scoped Topology
variable {rank : ℕ} (G : ClosedMatrixGroup rank)

theorem secant_limit_mem_lie (u : G.Point) {c : ℕ → ℝ}
    {d : ℕ → MatrixFiber rank} {V : MatrixFiber rank}
    (hG : ∀ᶠ n in atTop, G.mat u+d n ∈ G.carrier)
    (hc : Tendsto (fun n => ‖c n‖) atTop atTop)
    (hd : Tendsto (fun n => c n • d n) atTop (𝓝 V)) :
    MatrixFiber.transpose (G.mat u)*V ∈ G.lie := by
  have hd0 : Tendsto d atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hz := (tendsto_inv_atTop_zero.comp hc).mul hd.norm
    have hz' : Tendsto (fun n => (‖c n‖)⁻¹ * ‖c n • d n‖) atTop (𝓝 0) := by
      simpa only [zero_mul, Function.comp_def] using hz
    apply hz'.congr'
    filter_upwards [hc.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    rw [norm_smul, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hn), one_mul]
  have hp := (G.nearestProjection_derivative u).hasFDerivAt.hasFDerivWithinAt.lim
    hd0 hG hd
  have heq : (fun n => c n • (G.nearestProjection (G.mat u+d n)-G.nearestProjection (G.mat u)))
      =ᶠ[atTop] fun n => c n • d n := by
    filter_upwards [hG] with n hn
    have hfix := G.nearestProjection_self (⟨G.mat u+d n, hn⟩ : G.Point)
    change G.nearestProjection (G.mat u+d n) = G.mat u+d n at hfix
    rw [hfix, G.nearestProjection_self, add_sub_cancel_left]
  have hp' : Tendsto (fun n => c n • d n) atTop (𝓝 (G.projectionDerivative u V)) :=
    hp.congr' heq
  have he : V = G.projectionDerivative u V := tendsto_nhds_unique hd hp'
  exact he ▸ G.projectionDerivative_mem_lie u V

end
end YangMillsUniqueness.Geometry.ClosedMatrixGroup
