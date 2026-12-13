import YangMillsUniqueness.Gauge.VariationalStationarity
import YangMillsUniqueness.Geometry.WeakNormalBallGreen
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Full weak normal Coulomb tests from exponential stationarity

A finite orthonormal basis decomposes every smooth matrix potential into
scalar tests. Stationarity in a prescribed subspace makes the projection
of the transformed connection weak normal Coulomb. Actual Sobolev density
extends the conclusion to every W1,2 potential, including boundary tests.
If the connection itself takes values in that subspace, it is weak normal
Coulomb. That Lie-valuedness is explicit and is not inferred here.
-/

namespace YangMillsUniqueness.Gauge.VariationalGauge

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment BallPoincare
open scoped ENNReal Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ} {G : Set (MatrixFiber rank)}

def projectedConnection (L : Submodule ℝ (MatrixFiber rank))
    (a : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  (mapCoefficientsCLM L.starProjection).compLpL 2 (domainMeasure (ball c r)) a

theorem projectedConnection_ae (L : Submodule ℝ (MatrixFiber rank))
    (a : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    projectedConnection L a =ᵐ[domainMeasure (ball c r)]
      fun x => mapCoefficients L.starProjection (a x) :=
  (mapCoefficientsCLM L.starProjection).coeFn_compLpL a

private theorem inner_projection (L : Submodule ℝ (MatrixFiber rank))
    (D E : CoefficientFiber rank) :
    inner ℝ (mapCoefficients L.starProjection D) E =
      inner ℝ D (mapCoefficients L.starProjection E) := by
  simp only [PiLp.inner_apply, mapCoefficients_apply]
  exact Finset.sum_congr rfl fun i _ => L.inner_starProjection_left_eq_right (D i) (E i)

/-- Scalar exponential tests suffice for the complete normal Coulomb
identity of the Lie-subspace projection, with no smooth-test premise left. -/
theorem weakNormalCoulomb_projected_of_stationary (hr : 0 < r)
    (L : Submodule ℝ (MatrixFiber rank))
    (hExp : ∀ V ∈ L, ExponentialDirection G V)
    (a : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (ha : ExponentialStationary (G := G) a) :
    WeakNormalCoulomb (ball c r) (projectedConnection L a) := by
  apply WeakNormalBallGreen.weakNormalCoulomb_of_smooth_tests c hr _ (Lp.memLp _)
  intro f hf
  let b := stdOrthonormalBasis ℝ (MatrixFiber rank)
  let ψ := fun j (x : Domain) => inner ℝ (b j) (f x)
  have hψ (j) : ContDiff ℝ (⊤ : ℕ∞) (ψ j) := (innerSL ℝ (b j)).contDiff.comp hf
  have hderiv (j) (x : Domain) (i : Fin 4) :
      testDerivative (ψ j) x i = inner ℝ (b j) (coordinateGradient f x i) := by
    have hd : HasFDerivAt (ψ j) ((innerSL ℝ (b j)).comp (fderiv ℝ f x)) x :=
      (innerSL ℝ (b j)).hasFDerivAt.comp x ((hf.differentiable (by simp) x).hasFDerivAt)
    rw [testDerivative, hd.fderiv, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, SmoothWeakGradient.coordinateGradient_apply]
  let B := fun j (x : Domain) => WithLp.toLp 2
    (fun i => testDerivative (ψ j) x i • L.starProjection (b j))
  have hsum (x : Domain) : mapCoefficients L.starProjection (coordinateGradient f x) =
      ∑ j, B j x := by
    ext i
    have heval : (∑ j, B j x) i = ∑ j, B j x i :=
      map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i)
        (fun j : Fin (Module.finrank ℝ (MatrixFiber rank)) => B j x) Finset.univ
    rw [heval]
    change L.starProjection (coordinateGradient f x i) =
      ∑ j, testDerivative (ψ j) x i • L.starProjection (b j)
    simp_rw [hderiv]
    simpa only [map_sum, map_smul] using
      (congrArg L.starProjection (b.sum_repr' (coordinateGradient f x i))).symm
  have hpair (x : Domain) :
      inner ℝ (mapCoefficients L.starProjection (a x)) (coordinateGradient f x) =
        ∑ j, inner ℝ (a x) (B j x) := by
    rw [inner_projection, hsum, inner_sum]
  have hj (j) : Integrable (fun x => inner ℝ (a x) (B j x)) (domainMeasure (ball c r)) ∧
      (∫ x, inner ℝ (a x) (B j x) ∂domainMeasure (ball c r)) = 0 :=
    integral_direction_eq_zero a ha _ (hExp _ (L.starProjection_apply_mem (b j))) _ (hψ j)
  calc
    (∫ x in ball c r, inner ℝ (projectedConnection L a x) (coordinateGradient f x)) =
        ∫ x, ∑ j, inner ℝ (a x) (B j x) ∂domainMeasure (ball c r) := by
      apply integral_congr_ae
      filter_upwards [projectedConnection_ae L a] with x hx
      rw [hx, hpair]
    _ = ∑ j, ∫ x, inner ℝ (a x) (B j x) ∂domainMeasure (ball c r) :=
      integral_finsetSum Finset.univ (fun j _ => (hj j).1)
    _ = 0 := Finset.sum_eq_zero (fun j _ => (hj j).2)

theorem projectedConnection_eq_of_mem (L : Submodule ℝ (MatrixFiber rank))
    (a : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (haL : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, a x i ∈ L) : projectedConnection L a = a := by
  apply Lp.ext
  filter_upwards [projectedConnection_ae L a, haL] with x hx hL
  rw [hx]
  ext i
  exact L.starProjection_eq_self_iff.mpr (hL i)

/-- For an actual Lie-valued transformed field, the projection can be
removed and the full normal Coulomb condition follows. -/
theorem weakNormalCoulomb_of_stationary_of_mem (hr : 0 < r)
    (L : Submodule ℝ (MatrixFiber rank))
    (hExp : ∀ V ∈ L, ExponentialDirection G V)
    (a : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (haL : ∀ᵐ x ∂domainMeasure (ball c r), ∀ i, a x i ∈ L)
    (ha : ExponentialStationary (G := G) a) : WeakNormalCoulomb (ball c r) a := by
  simpa only [projectedConnection_eq_of_mem L a haL] using
    weakNormalCoulomb_projected_of_stationary hr L hExp a ha

/-- The same constructed minimizer has a normal Coulomb Lie projection.
The conclusion concerns that projection until actual Lie-valuedness of
the transformed connection is established. -/
theorem exists_stationary_projected_coulomb
    (hMul : ∀ g ∈ G, ∀ h ∈ G, g * h ∈ G)
    (horth : ∀ g ∈ G, g * MatrixFiber.transpose g = 1)
    (hr : 0 < r) (hG : IsCompact G) (hOne : (1 : MatrixFiber rank) ∈ G)
    (L : Submodule ℝ (MatrixFiber rank)) (hExp : ∀ V ∈ L, ExponentialDirection G V)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    ∃ (S : Value c r G)
      (D a : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))),
      WeakGradient (ball c r) S.val D ∧ ‖a‖ ≤ ‖A‖ ∧ ‖D‖ ≤ 2 * ‖A‖ ∧
      (∀ᵐ x ∂domainMeasure (ball c r), ∀ i,
        D x i = S.val x * a x i - A x i*S.val x) ∧
      ExponentialStationary (G := G) a ∧
      WeakNormalCoulomb (ball c r) (projectedConnection L a) := by
  obtain ⟨S, D, a, hw, hb, hd, hg, hs, _hm⟩ := exists_stationary_transformed hMul horth hr hG hOne A
  exact ⟨S, D, a, hw, hb, hd, hg, hs, weakNormalCoulomb_projected_of_stationary hr L hExp a hs⟩

end
end YangMillsUniqueness.Gauge.VariationalGauge
