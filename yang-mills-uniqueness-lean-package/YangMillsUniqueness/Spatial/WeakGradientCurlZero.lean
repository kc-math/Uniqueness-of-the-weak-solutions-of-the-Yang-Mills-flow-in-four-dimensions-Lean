import YangMillsUniqueness.Spatial.WeakCurl
import YangMillsUniqueness.Geometry.CoordinateGauge

/-! The actual distributional curl of a genuine weak gradient is zero.
Mixed derivatives fall on the compact smooth test, so no second weak
derivative of the original potential is assumed. -/
namespace YangMillsUniqueness.Spatial.WeakGradientCurlZero
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open scoped ContDiff Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {U : Set Domain}

theorem holds (q : Domain → MatrixFiber rank) (D : Domain → CoefficientFiber rank)
    (hw : WeakGradient U q D) : WeakExterior.WeakCurl U D (fun _ => (0 : HilbertCurvature.TensorFiber rank)) := by
  intro φ hφ hc hs i j
  have hd (k : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun x => testDerivative φ x k) :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hsupport (k : Fin 4) : tsupport (fun x => testDerivative φ x k)⊆U := by
    apply Set.Subset.trans ?_ hs
    apply closure_minimal
    · intro x hx
      by_contra hn
      exact hx (by simp only [testDerivative,fderiv_of_notMem_tsupport ℝ hn,zero_apply])
    · exact isClosed_tsupport φ
  have h₁ := hw (fun x => testDerivative φ x i) (hd i) (hc.fderiv_apply ℝ _) (hsupport i) j
  have h₂ := hw (fun x => testDerivative φ x j) (hd j) (hc.fderiv_apply ℝ _) (hsupport j) i
  have hm : (∫ x,testDerivative (fun y => testDerivative φ y i) x j • q x ∂domainMeasure U)=
      ∫ x,testDerivative (fun y => testDerivative φ y j) x i • q x ∂domainMeasure U := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => congrArg (fun a : ℝ => a • q x)
      (CoordinateGauge.Calculus.directional_commute hφ x
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))
  have he := neg_injective (h₁.2.2.symm.trans (hm.trans h₂.2.2))
  refine ⟨h₁.2.1,h₂.2.1,?_,?_⟩
  · simp only [PiLp.zero_apply,smul_zero]
    exact integrable_zero Domain (MatrixFiber rank) (domainMeasure U)
  · simp only [PiLp.zero_apply,smul_zero,integral_zero,neg_zero]
    exact sub_eq_zero.mpr he

end
end YangMillsUniqueness.Spatial.WeakGradientCurlZero
