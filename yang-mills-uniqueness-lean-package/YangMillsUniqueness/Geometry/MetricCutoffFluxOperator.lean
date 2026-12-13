import YangMillsUniqueness.Geometry.MetricCurvatureLinearContraction
import YangMillsUniqueness.Geometry.MetricCurvatureSignedRate
import YangMillsUniqueness.Spatial.WeakCurvatureTestPolynomial

/-! The differentiated-cutoff remainder is a genuine L2 pairing with
an actual bounded linear operator on the native curvature tensor.
Only the derivative of the fixed cutoff is used, never forcing derivatives. -/
namespace YangMillsUniqueness.Geometry.MetricCutoffFluxOperator
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial WeakCoulombAlignment ManifoldTangentMetric
open NativeCurvatureDualPairing
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (parent : IntrinsicMetricPatch.Patch p) {b : Domain} {r : ℝ}
  (hBU : ball b r⊆parent.U)
local notation "s" => MetricPatchSubdomain.patch parent isOpen_ball hBU
local notation "μ" => domainMeasure (ball b r)
variable {a : Domain} (χ : ContDiffBump a)

def operator : NativeCurvature rank b r →L[ℝ] NativeOne rank b r :=
  ∑ l : Fin 4,∑ j : Fin 4,(NativeCoefficientOperators.inject b r l).comp
    ((SmoothBallMultiplier.multiply b r (fun x => testDerivative χ x j)
      (WeakCurvatureTestPolynomial.derivative_continuous χ χ.contDiff j)).comp
        (MetricCurvatureLinearContraction.flux parent hBU j l))

def row (F : NativeCurvature rank b r) (l : Fin 4) : Lp (MatrixFiber rank) 2 μ :=
  ∑ j : Fin 4,SmoothBallMultiplier.multiply b r (fun x => testDerivative χ x j)
    (WeakCurvatureTestPolynomial.derivative_continuous χ χ.contDiff j)
      (MetricCurvatureLinearContraction.flux parent hBU j l F)

theorem operator_eq_assemble (F : NativeCurvature rank b r) : operator parent hBU χ F=
    HilbertArrayLp.assemble μ 2 (row parent hBU χ F) := by
  calc
    _ = ∑ l : Fin 4,NativeCoefficientOperators.inject b r l (row parent hBU χ F l) := by
      simp only [operator,sum_apply,ContinuousLinearMap.comp_apply,row]
      exact Finset.sum_congr rfl (fun l _ => (map_sum (NativeCoefficientOperators.inject b r l) _ _).symm)
    _ = _ := (HilbertArrayLp.assemble_eq_sum μ 2 _).symm

theorem operator_ae (F : NativeCurvature rank b r) : ∀ᵐ x ∂μ,∀ l : Fin 4,
    operator parent hBU χ F x l=∑ j : Fin 4,testDerivative χ x j •
      MetricCurvatureFlux.flux s (fun i k => CurvatureScalarTestForms.tensorCoefficient b r i k F) j l x := by
  rw [operator_eq_assemble]
  filter_upwards [HilbertArrayLp.assemble_ae μ 2 (row parent hBU χ F),
    ae_all_iff.mpr (fun l : Fin 4 => HilbertArrayLp.lp_sum_ae μ 2 Finset.univ (fun j : Fin 4 =>
      SmoothBallMultiplier.multiply b r (fun x => testDerivative χ x j)
        (WeakCurvatureTestPolynomial.derivative_continuous χ χ.contDiff j)
          (MetricCurvatureLinearContraction.flux parent hBU j l F))),
    ae_all_iff.mpr (fun l : Fin 4 => ae_all_iff.mpr (fun j : Fin 4 =>
      SmoothBallMultiplier.multiply_ae b r (fun x => testDerivative χ x j)
        (WeakCurvatureTestPolynomial.derivative_continuous χ χ.contDiff j)
          (MetricCurvatureLinearContraction.flux parent hBU j l F)))] with x ha hs hm
  rw [ha]
  intro l
  change row parent hBU χ F l x=_
  have hs₁ : row parent hBU χ F l x=∑ j : Fin 4,
      SmoothBallMultiplier.multiply b r (fun x => testDerivative χ x j)
        (WeakCurvatureTestPolynomial.derivative_continuous χ χ.contDiff j)
          (MetricCurvatureLinearContraction.flux parent hBU j l F) x := hs l
  rw [hs₁]
  exact Finset.sum_congr rfl (fun j _ => by
    rw [hm l j,MetricCurvatureLinearContraction.flux_apply parent hBU j l F])

theorem integrand_ae (F : NativeCurvature rank b r) (X : NativeOne rank b r) :
    (fun x => inner ℝ (SmoothBallMultiplier.multiply b r χ χ.continuous X x) (operator parent hBU χ F x)) =ᵐ[μ]
      MetricCurvatureSignedRate.cutoff parent hBU χ
        (fun i k => CurvatureScalarTestForms.tensorCoefficient b r i k F) X := by
  filter_upwards [SmoothBallMultiplier.multiply_ae b r χ χ.continuous X,operator_ae parent hBU χ F] with x hX hF
  rw [hX,real_inner_smul_left,PiLp.inner_apply]
  change _=χ x*(∑ l : Fin 4,∑ j : Fin 4,testDerivative χ x j*inner ℝ (X x l)
    (MetricCurvatureFlux.flux s (fun i k => CurvatureScalarTestForms.tensorCoefficient b r i k F) j l x))
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [hF l,inner_sum]
  exact Finset.sum_congr rfl (fun j _ => real_inner_smul_right _ _ _)

theorem cutoff_eq_inner (F : NativeCurvature rank b r) (X : NativeOne rank b r) :
    (∫ x,MetricCurvatureSignedRate.cutoff parent hBU χ
      (fun i k => CurvatureScalarTestForms.tensorCoefficient b r i k F) X x ∂μ)=
        inner ℝ (SmoothBallMultiplier.multiply b r χ χ.continuous X) (operator parent hBU χ F) :=
  (integral_congr_ae (EventuallyEq.symm (integrand_ae parent hBU χ F X))).trans (L2.inner_def _ _).symm

end
end YangMillsUniqueness.Geometry.MetricCutoffFluxOperator
