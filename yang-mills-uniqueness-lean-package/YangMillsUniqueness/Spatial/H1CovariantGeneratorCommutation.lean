import YangMillsUniqueness.Spatial.WeakCovariantGeneratorCurl
import YangMillsUniqueness.Spatial.WeakCovariantCurlDual
import YangMillsUniqueness.Spatial.SmallCoulombRepresentative

/-! Actual H1 covariant commutation in the full supported H1 dual.
The weak curl identity is proved from the genuine H1 fields, not given
as an extra analytic hypothesis. The representative specialization uses
the SAME native critical class and actual curvature. -/
namespace YangMillsUniqueness.Spatial.H1CovariantGeneratorCommutation
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment WeakNormalBallTrace
open NativeCurvatureDualPairing
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (b : Domain) {r : ℝ} (hr : 0<r)
  (q : Values (rank := rank) b r) (D : Gradients (rank := rank) b r)
  (hq : ∀ i,WeakGradient (ball b r) (q i) (D i))
  (s : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r)))
  (E : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))
  (hs : WeakGradient (ball b r) s E)
local notation "μ" => domainMeasure (ball b r)

theorem canonical
    (hskew : ∀ᵐ x ∂μ,∀ i,MatrixFiber.transpose (WeakConnectionSobolev.valueFour b hr q D hq x i)=
      -WeakConnectionSobolev.valueFour b hr q D hq x i) (i j : Fin 4) :
    NativeCurvatureDualPairing.rateL b r (WeakConnectionSobolev.valueFour b hr q D hq) i j
      (WeakCovariantGeneratorCurl.covariant b hr q D hq s E hs)=
    NativeCurvatureGeneratorDual.native b r
      (CurvatureScalarTestForms.tensorCoefficient b r i j (WeakConnectionSobolev.curvature b hr q D hq))
      (WeakBallCritical.valueFour b hr s E hs) :=
  WeakCovariantCurlDual.commutator b r hr (WeakConnectionSobolev.valueFour b hr q D hq)
    (WeakConnectionSobolev.valueTwo q) (WeakConnectionSobolev.curvature b hr q D hq)
    s (WeakBallCritical.valueFour b hr s E hs) (WeakCovariantGeneratorCurl.covariant b hr q D hq s E hs)
    ((WeakConnectionSobolev.valueFour_ae b hr q D hq).trans (WeakConnectionSobolev.valueTwo_ae q).symm)
    (WeakBallCritical.valueFour_ae b hr s E hs) hskew
    (WeakCovariantGeneratorCurl.holds b hr q D hq s E hs) i j

omit q D hq in
include hr hs in
theorem representative (A : SmallCoulombClosure.Representative (rank := rank) b r)
    (s₄ : Lp (MatrixFiber rank) 4 μ) (hs₄ : s₄ =ᵐ[μ] s)
    (hskew : ∀ᵐ x ∂μ,∀ i,MatrixFiber.transpose (A.four x i)= -A.four x i) (i j : Fin 4) :
    NativeCurvatureDualPairing.rateL b r A.four i j (E+WeakNeumannSolver.bracketL μ A.four s₄)=
      NativeCurvatureGeneratorDual.native b r (CurvatureScalarTestForms.tensorCoefficient b r i j A.curvature) s₄ := by
  have ha : WeakConnectionSobolev.valueFour b hr A.values A.gradient A.weak_gradient=A.four :=
    Lp.ext ((WeakConnectionSobolev.valueFour_ae b hr A.values A.gradient A.weak_gradient).trans A.four_ae.symm)
  have hfour : WeakBallCritical.valueFour b hr s E hs=s₄ :=
    Lp.ext ((WeakBallCritical.valueFour_ae b hr s E hs).trans hs₄.symm)
  have hcurv : WeakConnectionSobolev.curvature b hr A.values A.gradient A.weak_gradient=A.curvature :=
    congrArg (fun a : NativeFour rank b r => HilbertCurvature.curvature a A.gradient) ha
  have hX : WeakCovariantGeneratorCurl.covariant b hr A.values A.gradient A.weak_gradient s E hs=
      E+WeakNeumannSolver.bracketL μ A.four s₄ := by
    change E+WeakNeumannSolver.bracketL μ
      (WeakConnectionSobolev.valueFour b hr A.values A.gradient A.weak_gradient)
      (WeakBallCritical.valueFour b hr s E hs)=_
    rw [ha,hfour]
  have hsk : ∀ᵐ x ∂μ,∀ i,MatrixFiber.transpose
      (WeakConnectionSobolev.valueFour b hr A.values A.gradient A.weak_gradient x i)=
      -WeakConnectionSobolev.valueFour b hr A.values A.gradient A.weak_gradient x i := by
    rw [ha]
    exact hskew
  have he := canonical b hr A.values A.gradient A.weak_gradient s E hs hsk i j
  simpa only [ha,hfour,hcurv,hX] using he

end
end YangMillsUniqueness.Spatial.H1CovariantGeneratorCommutation
