import YangMillsUniqueness.Spatial.BallPoincare
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Classical gradients are genuine weak gradients

Integration by parts against actual compact smooth scalar tests proves
that the coordinate derivative of a globally C1 matrix field is its weak
gradient on every domain. Almost-everywhere changes of representatives
preserve this property. Consequently the closure of the smooth mean-zero
graph is contained in the actual mean-zero weak graph. The reverse
inclusion, namely density on a ball, is a separate assertion.
-/

namespace YangMillsUniqueness.Spatial.SmoothWeakGradient
noncomputable section
open MeasureTheory Geometry Set
open WeakCoulombAlignment BallPoincare WeakSobolevClosed
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2

variable {rank : ℕ}

@[simp] theorem coordinateGradient_apply (f : Domain → MatrixFiber rank)
    (x : Domain) (i : Fin 4) :
    coordinateGradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  change fderiv ℝ f x (EuclideanSpace.basisFun (Fin 4) ℝ i) = _
  rw [EuclideanSpace.basisFun_apply]

/-- Ordinary C1 derivatives satisfy the full smooth-test weak identity. -/
theorem weakGradient_coordinateGradient {f : Domain → MatrixFiber rank}
    (hf : ContDiff ℝ 1 f) (U : Set Domain) :
    WeakGradient U f (coordinateGradient f) := by
  intro φ hφ hs hu i
  let v : Domain := EuclideanSpace.single i 1
  have hcφ : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcf : Continuous (fun x => fderiv ℝ f x v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi1 : Integrable (fun x => fderiv ℝ φ x v • f x) volume :=
    (hcφ.smul hf.continuous).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ v).smul_right
  have hi2 : Integrable (fun x => φ x • fderiv ℝ f x v) volume :=
    (hφ.continuous.smul hcf).integrable_of_hasCompactSupport hs.smul_right
  have hi0 : Integrable (fun x => φ x • f x) volume :=
    (hφ.continuous.smul hf.continuous).integrable_of_hasCompactSupport hs.smul_right
  have hz1 : ∀ x, x ∉ U → fderiv ℝ φ x v • f x = 0 := by
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun hmem => hx (hu hmem)),
      zero_apply, zero_smul]
  have hz2 : ∀ x, x ∉ U → φ x • fderiv ℝ f x v = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hmem => hx (hu hmem)), zero_smul]
  have heq := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    hi1 hi2 hi0 (fun x _ => hφ.differentiable (by simp) x)
      (fun x _ => hf.differentiable (by simp) x)
  have heq' : (∫ x, fderiv ℝ φ x v • f x) = -(∫ x, φ x • fderiv ℝ f x v) := by
    rw [heq, neg_neg]
  refine ⟨hi1.restrict, ?_, ?_⟩
  · simpa only [coordinateGradient_apply, v, domainMeasure]
      using hi2.restrict (s := U)
  · change (∫ x in U, fderiv ℝ φ x v • f x) =
      -(∫ x in U, φ x • coordinateGradient f x i)
    simp only [coordinateGradient_apply]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
      setIntegral_eq_integral_of_forall_compl_eq_zero hz2]
    exact heq'

/-- The weak derivative predicate depends only on the two a.e. classes. -/
theorem weakGradient_congr {U : Set Domain}
    {q q' : Domain → MatrixFiber rank} {D D' : Domain → CoefficientFiber rank}
    (h : WeakGradient U q D)
    (hq : q =ᵐ[domainMeasure U] q') (hD : D =ᵐ[domainMeasure U] D') :
    WeakGradient U q' D' := by
  intro φ hφ hs hu i
  obtain ⟨hi1, hi2, heq⟩ := h φ hφ hs hu i
  have he1 : (fun x => testDerivative φ x i • q x) =ᵐ[domainMeasure U]
      (fun x => testDerivative φ x i • q' x) := hq.mono fun _ hx => by dsimp only; rw [hx]
  have he2 : (fun x => φ x • D x i) =ᵐ[domainMeasure U]
      (fun x => φ x • D' x i) := hD.mono fun _ hx => by dsimp only; rw [hx]
  exact ⟨hi1.congr he1, hi2.congr he2,
    (integral_congr_ae he1).symm.trans (heq.trans (congrArg Neg.neg (integral_congr_ae he2)))⟩

local instance ballFinite (x₀ : Domain) (r : ℝ) :
    IsFiniteMeasure (domainMeasure (Metric.ball x₀ r)) := ⟨by
  change volume.restrict (Metric.ball x₀ r) univ < (⊤ : ℝ≥0∞)
  rw [Measure.restrict_apply_univ]
  exact Metric.isBounded_ball.measure_lt_top⟩

/-- Smooth approximating pairs really belong to the mean-zero weak graph. -/
theorem smoothMeanZeroPairs_subset_meanZeroGraph (x₀ : Domain) (r : ℝ) :
    smoothMeanZeroPairs (rank := rank) x₀ r ⊆
      (meanZeroGraph (rank := rank) (Metric.ball x₀ r) : Set (Ambient (Metric.ball x₀ r))) := by
  rintro z ⟨f, hf, hq, hD, hm⟩
  exact (mem_meanZeroGraph_iff _ z).mpr
    ⟨weakGradient_congr (weakGradient_coordinateGradient hf _) hq.symm hD.symm, hm⟩

/-- One inclusion of the Sobolev density theorem, with the actual full
smooth-test weak graph on the right. -/
theorem smooth_graphClosure_subset_meanZeroGraph (x₀ : Domain) (r : ℝ) :
    closure (smoothMeanZeroPairs (rank := rank) x₀ r) ⊆
      (meanZeroGraph (rank := rank) (Metric.ball x₀ r) : Set (Ambient (Metric.ball x₀ r))) :=
  closure_minimal (smoothMeanZeroPairs_subset_meanZeroGraph x₀ r) (meanZeroGraph_isClosed _)

end
end YangMillsUniqueness.Spatial.SmoothWeakGradient
