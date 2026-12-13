import YangMillsUniqueness.Spatial.WeakGradientCommutator
import YangMillsUniqueness.Spatial.WeakGradientCurlZero
import YangMillsUniqueness.Spatial.WeakConnectionSobolev

/-! Actual weak covariant commutation for a genuine H1 connection and
H1 potential. The zero curl of its weak gradient and the actual L1
commutator product rule give the identity directly. No second weak
derivatives, weak commutation premise or smooth orbit are assumed. -/
namespace YangMillsUniqueness.Spatial.WeakCovariantGeneratorCurl
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment WeakNormalBallTrace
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

def covariant : Lp (CoefficientFiber rank) 2 μ :=
  E+WeakNeumannSolver.bracketL μ (WeakConnectionSobolev.valueFour b hr q D hq)
    (WeakBallCritical.valueFour b hr s E hs)

theorem covariant_ae : covariant b hr q D hq s E hs =ᵐ[μ]
    fun x => E x+WithLp.toLp 2 (fun i : Fin 4 => ⁅q i x,s x⁆) := by
  filter_upwards [Lp.coeFn_add E (WeakNeumannSolver.bracketL μ
      (WeakConnectionSobolev.valueFour b hr q D hq) (WeakBallCritical.valueFour b hr s E hs)),
    WeakNeumannSolver.bracketL_ae μ (WeakConnectionSobolev.valueFour b hr q D hq) (WeakBallCritical.valueFour b hr s E hs),
    WeakConnectionSobolev.valueFour_ae b hr q D hq,WeakBallCritical.valueFour_ae b hr s E hs] with x he hB ha hs
  exact he.trans (congrArg (fun a : CoefficientFiber rank => E x+a)
    (hB.trans (congrArg₂ WeakNeumannSolver.coefficientBracket ha hs)))

theorem holds : WeakExterior.WeakCurl (ball b r) (covariant b hr q D hq s E hs)
    (fun x => WithLp.toLp 2 (fun i : Fin 4 => WithLp.toLp 2 (fun j : Fin 4 =>
      ⁅WeakConnectionSobolev.curvature b hr q D hq x i j,s x⁆-
        ⁅WeakConnectionSobolev.valueTwo q x i,covariant b hr q D hq s E hs x j⁆+
        ⁅WeakConnectionSobolev.valueTwo q x j,covariant b hr q D hq s E hs x i⁆))) := by
  let B : Domain → CoefficientFiber rank := fun x => WithLp.toLp 2 (fun i : Fin 4 => ⁅q i x,s x⁆)
  let J : Fin 4 → Domain → CoefficientFiber rank :=
    fun j x => WithLp.toLp 2 (fun i : Fin 4 => ⁅D j x i,s x⁆+⁅q j x,E x i⁆)
  have hJ (j : Fin 4) : WeakGradient (ball b r) (fun x => B x j) (J j) :=
    WeakGradientCommutator.weak_pointwise hr (q j) (D j) s E (hq j) hs
  have hB := WeakExterior.weakCurl_of_component_gradients B J hJ
  have hE := WeakGradientCurlZero.holds s E hs
  apply (hE.add hB).congr (covariant_ae b hr q D hq s E hs).symm
  filter_upwards [covariant_ae b hr q D hq s E hs,WeakConnectionSobolev.valueTwo_ae q,
    WeakConnectionSobolev.valueFour_ae b hr q D hq,
    HilbertCurvature.curvature_ae_components (WeakConnectionSobolev.valueFour b hr q D hq) D] with x hX h₂ h₄ hF
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  simp only [PiLp.add_apply,PiLp.zero_apply,zero_add,PiLp.toLp_apply]
  change J j x i-J i x j=_
  have hi : covariant b hr q D hq s E hs x i=E x i+⁅q i x,s x⁆ :=
    congrArg (fun a : CoefficientFiber rank => a i) hX
  have hj : covariant b hr q D hq s E hs x j=E x j+⁅q j x,s x⁆ :=
    congrArg (fun a : CoefficientFiber rank => a j) hX
  change ∀ i j,WeakConnectionSobolev.curvature b hr q D hq x i j=
    D j x i-D i x j+⁅WeakConnectionSobolev.valueFour b hr q D hq x i,WeakConnectionSobolev.valueFour b hr q D hq x j⁆ at hF
  rw [hF i j,h₂,h₄,hi,hj]
  change (⁅D j x i,s x⁆+⁅q j x,E x i⁆)-(⁅D i x j,s x⁆+⁅q i x,E x j⁆)=_
  simp only [coefficientField,PiLp.toLp_apply,Ring.lie_def]
  noncomm_ring

end
end YangMillsUniqueness.Spatial.WeakCovariantGeneratorCurl
