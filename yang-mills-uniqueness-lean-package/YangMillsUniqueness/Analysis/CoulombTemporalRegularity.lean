import YangMillsUniqueness.Analysis.CoulombTemporalIdentity

/-!
# Verified temporal regularity and the full weak Neumann identity

The result data below are constructed by the proved relative-difference
limit theorem. Their actual velocity has the full scalar-test weak time
derivative, the strong derivative almost everywhere, absolute continuity,
and the normal Coulomb condition. Testing the latter proves the genuine
weak Neumann equation for the same temporal generator.
-/

namespace YangMillsUniqueness.CoulombTemporalRegularity

noncomputable section
open MeasureTheory Geometry Spatial Filter Set Metric
open WeakCoulombAlignment RelativeGaugePath CoulombPathTimeFields RelativeQuotientCompactness
open CoulombTemporalIdentity
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r M ρ : ℝ} {G : ClosedMatrixGroup rank}
    (P : Path G c r M ρ) (T : ℝ)
local notation "μₓ" => domainMeasure (ball c r)
local notation "νₜ" => volume.restrict (Icc (0 : ℝ) T)

structure Result (v : Lp (Lp (MatrixFiber rank) 2 μₓ) 2 (volume : Measure ℝ))
    (W : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 (volume : Measure ℝ)) where
  spatial : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 νₜ
  critical : Lp (Lp (MatrixFiber rank) 4 μₓ) 2 νₜ
  weak_spatial : ∀ᵐ t ∂νₜ, WeakGradient (ball c r) (generator P T v t) (spatial t)
  spatial_bound : ‖spatial‖ ≤ 2*‖W‖
  compatible : ∀ᵐ t ∂νₜ, critical t =ᵐ[μₓ] generator P T v t
  critical_bound : ‖critical‖ ≤ (17*(SmoothBallSobolev.smoothConstant : ℝ))*‖spatial‖
  evolution_bound : ‖evolution P T W spatial critical‖ ≤ 4*‖W‖
  primitive : ∀ t ∈ Icc (0 : ℝ) T, (P.node t).connection.two-(P.node 0).connection.two =
    ∫ u in 0..t, L2ZeroExtension.extend volume (Icc (0 : ℝ) T) measurableSet_Icc (evolution P T W spatial critical) u

theorem nonempty_result (hr : 0 < r)
    (hρ : (34*(SmoothBallSobolev.smoothConstant : ℝ))*ρ ≤ 1/2)
    (v : Lp (Lp (MatrixFiber rank) 2 μₓ) 2 (volume : Measure ℝ))
    (W : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 (volume : Measure ℝ))
    (hv : ∀ t, (P.node t).gauge.val-(P.node 0).gauge.val = ∫ u in 0..t, v u)
    (hW : ∀ t, (P.node t).physical-(P.node 0).physical = ∫ u in 0..t, W u)
    (hm : ∀ᵐ t ∂νₜ, (∫ x, generator P T v t x ∂μₓ) = 0) : Nonempty (Result P T v W) := by
  obtain ⟨D, s₄, hw, hD, hs, hsn, hvel, hprim⟩ := exists_primitive P T hr hρ v W hv hW hm
  exact ⟨⟨D, s₄, hw, hD, hs, hsn, hvel, hprim⟩⟩

namespace Result
variable {P T}
    {v : Lp (Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) 2 (volume : Measure ℝ)}
    {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) 2 (volume : Measure ℝ)}
    (E : Result P T v W)

def velocity : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 (volume : Measure ℝ) :=
  L2ZeroExtension.extend volume (Icc (0 : ℝ) T) measurableSet_Icc (evolution P T W E.spatial E.critical)

theorem velocity_ae : velocity E =ᵐ[νₜ] evolution P T W E.spatial E.critical :=
  L2ZeroExtension.extend_ae_restrict volume (Icc (0 : ℝ) T) measurableSet_Icc _

theorem norm_velocity_le : ‖velocity E‖ ≤ 4*‖W‖ := by
  rw [velocity, L2ZeroExtension.norm_extend]
  exact E.evolution_bound

theorem ae_hasDerivAt : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    HasDerivAt (fun u => (P.node u).connection.two) (evolution P T W E.spatial E.critical t) t := by
  have hd := BochnerPrimitiveDerivative.ae_hasDerivAt_of_primitive (velocity E) E.primitive
  have he := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self) (velocity_ae E)
  filter_upwards [hd, he] with t ht hv
  rw [hv] at ht
  exact ht

theorem weak_time_derivative (hT : 0 ≤ T) :
    Model.HasWeakTimeDerivative (fun t => (P.node t).connection.two) (velocity E) T :=
  PrimitiveWeakDerivative.hasWeakTimeDerivative_of_primitive hT (velocity E) E.primitive

include E in
theorem absolutelyContinuous : PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval
    (fun t => (P.node t).connection.two) 0 T :=
  PrimitiveWeakDerivative.absolutelyContinuousOnInterval_of_primitive (velocity E) E.primitive

theorem ae_normalCoulomb : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    WeakNormalCoulomb (ball c r) (evolution P T W E.spatial E.critical t) := by
  filter_upwards [ae_hasDerivAt E] with t ht
  apply CoulombTimeDerivative.of_hasDerivAt (ball c r) _ ht
  exact Eventually.of_forall fun u => WeakCoulombSubtraction.weakNormalCoulomb_congr
    (P.node u).connection.coulomb (P.node u).connection.two_ae.symm

theorem ae_neumann : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    ∀ (φ : Lp (MatrixFiber rank) 2 μₓ) (Dφ : Lp (CoefficientFiber rank) 2 μₓ),
      WeakGradient (ball c r) φ Dφ →
      inner ℝ (E.spatial t+CoulombEvolutionRHS.bracket νₜ (connectionFour P T 0) E.critical t) Dφ =
        -inner ℝ (CoulombEvolutionRHS.conjugate νₜ (orthogonal P) (continuous_orthogonal P).stronglyMeasurable
          (LpToLpRestrictCLM ℝ (Lp (CoefficientFiber rank) 2 μₓ) ℝ volume 2 (Icc (0 : ℝ) T) W) t) Dφ := by
  let B := CoulombEvolutionRHS.conjugate νₜ (orthogonal P) (continuous_orthogonal P).stronglyMeasurable
    (LpToLpRestrictCLM ℝ (Lp (CoefficientFiber rank) 2 μₓ) ℝ volume 2 (Icc (0 : ℝ) T) W)
  let C := CoulombEvolutionRHS.bracket νₜ (connectionFour P T 0) E.critical
  have ha := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
    (Lp.coeFn_add (B+E.spatial) C)
  have hb := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self) (Lp.coeFn_add B E.spatial)
  filter_upwards [ae_normalCoulomb E, ha, hb] with t ht haₜ hbₜ
  intro φ Dφ hφ
  have hz := CoulombTimeDerivative.inner_gradient_eq_zero (ball c r)
    (evolution P T W E.spatial E.critical t) ht φ Dφ hφ
  change inner ℝ ((B+E.spatial+C) t) Dφ = 0 at hz
  rw [haₜ] at hz
  change inner ℝ ((B+E.spatial) t+C t) Dφ = 0 at hz
  rw [hbₜ] at hz
  change inner ℝ (B t+E.spatial t+C t) Dφ = 0 at hz
  simp only [inner_add_left] at hz ⊢
  linarith

end Result
end
end YangMillsUniqueness.CoulombTemporalRegularity
