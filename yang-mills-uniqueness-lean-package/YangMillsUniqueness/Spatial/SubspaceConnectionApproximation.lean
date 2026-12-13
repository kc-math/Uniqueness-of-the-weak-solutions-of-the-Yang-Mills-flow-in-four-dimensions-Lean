import YangMillsUniqueness.Spatial.WeakConnectionSobolev
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Smooth connection approximation preserving the actual coefficient subspace

Orthogonal projection of the constructed critical smooth approximations
preserves any prescribed matrix subspace, including a compact group's
actual Lie algebra. Weak derivative uniqueness proves that the source
gradients already lie in that subspace; this is not an extra premise.
Values converge in L2 and critical L4, gradients and curvatures in L2.
-/

namespace YangMillsUniqueness.Spatial.SubspaceConnectionApproximation

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace WeakConnectionSobolev
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}
local notation "μₓ" => domainMeasure (ball c r)

def project (L : Submodule ℝ (MatrixFiber rank)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp (CoefficientFiber rank) p μₓ →L[ℝ] Lp (CoefficientFiber rank) p μₓ :=
  (mapCoefficientsCLM L.starProjection).compLpL p μₓ

theorem project_ae (L : Submodule ℝ (MatrixFiber rank)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : Lp (CoefficientFiber rank) p μₓ) :
    project L p a =ᵐ[μₓ] fun x => mapCoefficients L.starProjection (a x) :=
  (mapCoefficientsCLM L.starProjection).coeFn_compLpL a

theorem project_eq (L : Submodule ℝ (MatrixFiber rank)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : Lp (CoefficientFiber rank) p μₓ) (ha : ∀ᵐ x ∂μₓ, ∀ i, a x i ∈ L) :
    project L p a = a := by
  apply Lp.ext
  filter_upwards [project_ae L p a, ha] with x hx hmem
  rw [hx]
  ext i
  exact L.starProjection_eq_self_iff.mpr (hmem i)

/-- A subspace-valued function has its actual weak derivative in the
same subspace, by linear transport and uniqueness on the open ball. -/
theorem project_gradient_eq (L : Submodule ℝ (MatrixFiber rank))
    (q : Lp (MatrixFiber rank) 2 μₓ) (D : Lp (CoefficientFiber rank) 2 μₓ)
    (hw : WeakGradient (ball c r) q D) (hq : ∀ᵐ x ∂μₓ, q x ∈ L) :
    project L 2 D = D := by
  have hproj : WeakGradient (ball c r) q (project L 2 D) := by
    apply SmoothWeakGradient.weakGradient_congr (hw.map (ball c r) L.starProjection)
    · exact hq.mono fun x hx => L.starProjection_eq_self_iff.mpr hx
    · exact (project_ae L 2 D).mono fun x hx => hx.symm
  exact LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball q _ _ hproj hw

structure Approximation (L : Submodule ℝ (MatrixFiber rank)) (c : Domain) {r : ℝ} (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i)) extends SmoothApproximation c hr q D hw where
  field_mem : ∀ n x i, field n x i ∈ L

theorem nonempty_approximation (L : Submodule ℝ (MatrixFiber rank)) (hr : 0 < r)
    (q : Values (rank := rank) c r) (D : Gradients (rank := rank) c r)
    (hw : ∀ i, WeakGradient (ball c r) (q i) (D i))
    (hq : ∀ᵐ x ∂μₓ, ∀ i, q i x ∈ L) : Nonempty (Approximation L c hr q D hw) := by
  obtain ⟨B⟩ := nonempty_smoothApproximation c hr q D hw
  have htwo : project L 2 (valueTwo q) = valueTwo q := by
    apply project_eq
    filter_upwards [valueTwo_ae q, hq] with x hx hmem
    rw [hx]
    exact hmem
  have hfour : project L 4 (valueFour c hr q D hw) = valueFour c hr q D hw := by
    apply project_eq
    filter_upwards [valueFour_ae c hr q D hw, hq] with x hx hmem
    rw [hx]
    exact hmem
  have hD (i : Fin 4) : project L 2 (D i) = D i :=
    project_gradient_eq L (q i) (D i) (hw i) (hq.mono fun _ hx => hx i)
  refine ⟨{
    field := fun n x i => L.starProjection (B.field n x i)
    smooth := fun n i => L.starProjection.contDiff.comp (B.smooth n i)
    two := fun n => project L 2 (B.two n)
    four := fun n => project L 4 (B.four n)
    gradient := fun n i => project L 2 (B.gradient n i)
    two_ae := ?_
    four_ae := ?_
    gradient_ae := ?_
    two_tendsto := ?_
    four_tendsto := ?_
    gradient_tendsto := ?_
    field_mem := fun _ _ _ => L.starProjection_apply_mem _ }⟩
  · intro n
    filter_upwards [project_ae L 2 (B.two n), B.two_ae n] with x hx hb
    rw [hx, hb]
    rfl
  · intro n
    filter_upwards [project_ae L 4 (B.four n), B.four_ae n] with x hx hb
    rw [hx, hb]
    rfl
  · intro n i
    filter_upwards [project_ae L 2 (B.gradient n i), B.gradient_ae n i] with x hx hb
    rw [hx, hb]
    ext j
    change L.starProjection (BallPoincare.coordinateGradient (fun y => B.field n y i) x j) =
      BallPoincare.coordinateGradient (fun y => L.starProjection (B.field n y i)) x j
    have hd := L.starProjection.hasFDerivAt.comp x ((B.smooth n i).differentiable (by simp) x).hasFDerivAt
    change HasFDerivAt (fun y => L.starProjection (B.field n y i)) _ x at hd
    rw [SmoothWeakGradient.coordinateGradient_apply, SmoothWeakGradient.coordinateGradient_apply, hd.fderiv]
    rfl
  · have h := (project L 2).continuous.tendsto (valueTwo q) |>.comp B.two_tendsto
    simpa only [htwo, Function.comp_def] using h
  · have h := (project L 4).continuous.tendsto (valueFour c hr q D hw) |>.comp B.four_tendsto
    simpa only [hfour, Function.comp_def] using h
  · intro i
    have h := (project L 2).continuous.tendsto (D i) |>.comp (B.gradient_tendsto i)
    simpa only [hD i, Function.comp_def] using h

namespace Approximation
variable {L : Submodule ℝ (MatrixFiber rank)} {hr : 0 < r}
    {q : Values (rank := rank) c r} {D : Gradients (rank := rank) c r}
    {hw : ∀ i, WeakGradient (ball c r) (q i) (D i)} (B : Approximation L c hr q D hw)

theorem curvature_tendsto : Tendsto (fun n => HilbertCurvature.curvature (B.four n) (B.gradient n))
    atTop (𝓝 (WeakConnectionSobolev.curvature c hr q D hw)) :=
  WeakConnectionSobolev.tendsto_curvature B.four_tendsto B.gradient_tendsto

theorem curvature_ae (n : ℕ) : ∀ᵐ x ∂μₓ, ∀ i j,
    HilbertCurvature.curvature (B.four n) (B.gradient n) x i j =
      CoordinateCurvature.curvature (B.field n) x i j :=
  HilbertCurvature.curvature_ae_coordinate _ _ _ (B.four_ae n) (B.gradient_ae n)

end Approximation
end
end YangMillsUniqueness.Spatial.SubspaceConnectionApproximation
