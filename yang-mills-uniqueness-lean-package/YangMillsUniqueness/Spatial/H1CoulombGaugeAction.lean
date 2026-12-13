import YangMillsUniqueness.Spatial.H1StrongGaugeAction
import YangMillsUniqueness.Spatial.LieParametricCoulombMap
import YangMillsUniqueness.Spatial.SmallCoulombRepresentative

/-!
# Genuine H1 representatives of the solved Coulomb action

The actual H1 construction is identified with the same nonlinear L2
gauge flux. Vanishing of its full H1 pairings gives the full normal
Coulomb predicate and an actual H1/L4 representative. Lie membership is
derived from the actual group exponential, not imposed on the output.
-/

namespace YangMillsUniqueness.Spatial.H1CoulombGaugeAction
noncomputable section
open MeasureTheory Geometry Set Metric Filter WithLp
open WeakCoulombAlignment WeakNormalBallTrace
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ} (hr : 0 < r)

abbrev Strong (rank : ℕ) (r : ℝ) := NonlinearCoulombData.Space rank 0 r

def values (q : Values (rank := rank) (0 : Domain) r) (D : Gradients (rank := rank) (0 : Domain) r)
    (hw : ∀ i, WeakGradient (ball (0 : Domain) r) (q i) (D i)) (u : Strong rank r) :
    Values (rank := rank) (0 : Domain) r :=
  H1StrongGaugeAction.values 0 hr q D hw
    (ThirdSobolevAlgebra.exponential 0 hr (-u)) (ThirdSobolevAlgebra.exponential 0 hr u)

def gradient (q : Values (rank := rank) (0 : Domain) r) (D : Gradients (rank := rank) (0 : Domain) r)
    (hw : ∀ i, WeakGradient (ball (0 : Domain) r) (q i) (D i)) (u : Strong rank r) :
    Gradients (rank := rank) (0 : Domain) r :=
  H1StrongGaugeAction.gradient 0 hr q D hw
    (ThirdSobolevAlgebra.exponential 0 hr (-u)) (ThirdSobolevAlgebra.exponential 0 hr u)

theorem weak_gradient (q : Values (rank := rank) (0 : Domain) r) (D : Gradients (rank := rank) (0 : Domain) r)
    (hw : ∀ i, WeakGradient (ball (0 : Domain) r) (q i) (D i)) (u : Strong rank r) (i : Fin 4) :
    WeakGradient (ball (0 : Domain) r) (values hr q D hw u i) (gradient hr q D hw u i) :=
  H1StrongGaugeAction.weak_gradient 0 hr q D hw _ _ i

def four (q : Values (rank := rank) (0 : Domain) r) (D : Gradients (rank := rank) (0 : Domain) r)
    (hw : ∀ i, WeakGradient (ball (0 : Domain) r) (q i) (D i)) (u : Strong rank r) :
    NonlinearCoulombData.Coefficient rank 0 r :=
  H1StrongGaugeAction.four 0 hr q D hw
    (ThirdSobolevAlgebra.exponential 0 hr (-u)) (ThirdSobolevAlgebra.exponential 0 hr u)

theorem four_ae (q : Values (rank := rank) (0 : Domain) r) (D : Gradients (rank := rank) (0 : Domain) r)
    (hw : ∀ i, WeakGradient (ball (0 : Domain) r) (q i) (D i)) (u : Strong rank r) :
    four hr q D hw u =ᵐ[domainMeasure (ball (0 : Domain) r)] coefficientField (values hr q D hw u) :=
  H1StrongGaugeAction.four_ae 0 hr q D hw _ _

theorem two_eq_flux (q : Values (rank := rank) (0 : Domain) r) (D : Gradients (rank := rank) (0 : Domain) r)
    (hw : ∀ i, WeakGradient (ball (0 : Domain) r) (q i) (D i))
    (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : a =ᵐ[domainMeasure (ball (0 : Domain) r)] coefficientField q) (u : Strong rank r) :
    WeakConnectionSobolev.valueTwo (values hr q D hw u) = NonlinearCoulombWeakConstraint.gaugeFlux hr a u := by
  apply Lp.ext
  filter_upwards [WeakConnectionSobolev.valueTwo_ae (values hr q D hw u),
    H1StrongGaugeAction.values_ae 0 hr q D hw
      (ThirdSobolevAlgebra.exponential 0 hr (-u)) (ThirdSobolevAlgebra.exponential 0 hr u),
    NonlinearCoulombWeakConstraint.gaugeFlux_ae hr a u,ha] with x htwo hv hf ha
  apply PiLp.ext
  intro i
  have hqi : a x i=q i x := congrArg (fun v : CoefficientFiber rank => v i) ha
  exact (congrArg (fun v : CoefficientFiber rank => v i) htwo).trans
    ((hv i).trans (by rw [← hqi]; exact (hf i).symm))

theorem fourToTwo (q : Values (rank := rank) (0 : Domain) r) (D : Gradients (rank := rank) (0 : Domain) r)
    (hw : ∀ i, WeakGradient (ball (0 : Domain) r) (q i) (D i)) (u : Strong rank r) :
    FiniteMeasureLp.fourToTwo (domainMeasure (ball (0 : Domain) r)) (four hr q D hw u) =
      WeakConnectionSobolev.valueTwo (values hr q D hw u) :=
  Lp.ext ((FiniteMeasureLp.fourToTwo_ae _ _).trans
    ((four_ae hr q D hw u).trans (WeakConnectionSobolev.valueTwo_ae _).symm))

theorem weakNormalCoulomb_of_pairing
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)))
    (hz : ∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
      inner ℝ A (SobolevTraceLinear.graphGradient w) = 0) :
    WeakNormalCoulomb (ball (0 : Domain) r) A := by
  intro ψ Dψ htest _hint
  let V := htest.function_memLp.toLp ψ
  let Z := htest.gradient_memLp.toLp Dψ
  have hV : V =ᵐ[domainMeasure (ball (0 : Domain) r)] ψ := MemLp.coeFn_toLp _
  have hZ : Z =ᵐ[domainMeasure (ball (0 : Domain) r)] Dψ := MemLp.coeFn_toLp _
  have hw : WeakGradient (ball (0 : Domain) r) V Z :=
    SmoothWeakGradient.weakGradient_congr htest.weak_gradient hV.symm hZ.symm
  let w : SobolevTraceLinear.Space rank (0 : Domain) r :=
    ⟨toLp 2 (V,Z),(WeakSobolevClosed.mem_weakGraph_iff _ _).mpr hw⟩
  have he : inner ℝ A Z=0 := hz w
  rw [L2.inner_def] at he
  exact (integral_congr_ae (hZ.mono fun x hx => congrArg (inner ℝ (A x)) hx.symm)).trans he

theorem coulomb_of_pairing
    (q : Values (rank := rank) (0 : Domain) r) (D : Gradients (rank := rank) (0 : Domain) r)
    (hw : ∀ i, WeakGradient (ball (0 : Domain) r) (q i) (D i))
    (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : a =ᵐ[domainMeasure (ball (0 : Domain) r)] coefficientField q) (u : Strong rank r)
    (hz : ∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
      inner ℝ (NonlinearCoulombWeakConstraint.gaugeFlux hr a u) (SobolevTraceLinear.graphGradient w)=0) :
    WeakNormalCoulomb (ball (0 : Domain) r) (coefficientField (values hr q D hw u)) := by
  have htwo := weakNormalCoulomb_of_pairing (WeakConnectionSobolev.valueTwo (values hr q D hw u))
    (fun w => (congrArg (fun f : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)) =>
      inner ℝ f (SobolevTraceLinear.graphGradient w)) (two_eq_flux hr q D hw a ha u)).trans (hz w))
  exact WeakCoulombSubtraction.weakNormalCoulomb_congr htwo (WeakConnectionSobolev.valueTwo_ae _)

def representativeOfPairing
    (q : Values (rank := rank) (0 : Domain) r) (D : Gradients (rank := rank) (0 : Domain) r)
    (hw : ∀ i, WeakGradient (ball (0 : Domain) r) (q i) (D i))
    (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : a =ᵐ[domainMeasure (ball (0 : Domain) r)] coefficientField q) (u : Strong rank r)
    (hz : ∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
      inner ℝ (NonlinearCoulombWeakConstraint.gaugeFlux hr a u) (SobolevTraceLinear.graphGradient w)=0) :
    SmallCoulombClosure.Representative (rank := rank) 0 r where
  values := values hr q D hw u
  gradient := gradient hr q D hw u
  four := four hr q D hw u
  weak_gradient := weak_gradient hr q D hw u
  four_ae := four_ae hr q D hw u
  coulomb := coulomb_of_pairing hr q D hw a ha u hz

theorem four_mem_lie (G : ClosedMatrixGroup rank)
    (q : Values (rank := rank) (0 : Domain) r) (D : Gradients (rank := rank) (0 : Domain) r)
    (hw : ∀ i, WeakGradient (ball (0 : Domain) r) (q i) (D i))
    (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : a =ᵐ[domainMeasure (ball (0 : Domain) r)] coefficientField q)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (u : Strong rank r)
    (hu : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ThirdSobolevGraph.value (ball (0 : Domain) r) u x ∈ G.lie) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, four hr q D hw u x i ∈ G.lie := by
  filter_upwards [H1StrongGaugeAction.four_formula_ae 0 hr q D hw
      (ThirdSobolevAlgebra.exponential 0 hr (-u)) (ThirdSobolevAlgebra.exponential 0 hr u),
    NonlinearCoulombWeakConstraint.gaugeFlux_ae hr a u,
    NonlinearCoulombLie.gaugeFlux_mem hr G a haLie u hu,ha] with x hv hf hmem ha
  intro i
  have hqi : a x i=q i x := congrArg (fun v : CoefficientFiber rank => v i) ha
  change H1StrongGaugeAction.four 0 hr q D hw _ _ x i ∈ G.lie
  rw [hv i,← hqi,← hf i]
  exact hmem i


theorem representativeOfPairing_two
    (q : Values (rank := rank) (0 : Domain) r) (D : Gradients (rank := rank) (0 : Domain) r)
    (hw : ∀ i, WeakGradient (ball (0 : Domain) r) (q i) (D i))
    (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : a =ᵐ[domainMeasure (ball (0 : Domain) r)] coefficientField q) (u : Strong rank r)
    (hz : ∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
      inner ℝ (NonlinearCoulombWeakConstraint.gaugeFlux hr a u) (SobolevTraceLinear.graphGradient w)=0) :
    (representativeOfPairing hr q D hw a ha u hz).two = NonlinearCoulombWeakConstraint.gaugeFlux hr a u :=
  two_eq_flux hr q D hw a ha u

def representative (G : ClosedMatrixGroup rank)
    (q : Values (rank := rank) (0 : Domain) r) (D : Gradients (rank := rank) (0 : Domain) r)
    (hw : ∀ i, WeakGradient (ball (0 : Domain) r) (q i) (D i))
    (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : a =ᵐ[domainMeasure (ball (0 : Domain) r)] coefficientField q) (u : LieNeumannSpaces.LieX G hr)
    (hz : ∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
      inner ℝ (NonlinearCoulombWeakConstraint.gaugeFlux hr a u.val.val) (SobolevTraceLinear.graphGradient w)=0) :
    SmallCoulombClosure.Representative (rank := rank) 0 r :=
  representativeOfPairing hr q D hw a ha u.val.val hz

theorem representative_two_eq_flux (G : ClosedMatrixGroup rank)
    (q : Values (rank := rank) (0 : Domain) r) (D : Gradients (rank := rank) (0 : Domain) r)
    (hw : ∀ i, WeakGradient (ball (0 : Domain) r) (q i) (D i))
    (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : a =ᵐ[domainMeasure (ball (0 : Domain) r)] coefficientField q) (u : LieNeumannSpaces.LieX G hr)
    (hz : ∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
      inner ℝ (NonlinearCoulombWeakConstraint.gaugeFlux hr a u.val.val) (SobolevTraceLinear.graphGradient w)=0) :
    (representative hr G q D hw a ha u hz).two = NonlinearCoulombWeakConstraint.gaugeFlux hr a u.val.val :=
  two_eq_flux hr q D hw a ha u.val.val

theorem representative_lie (G : ClosedMatrixGroup rank)
    (q : Values (rank := rank) (0 : Domain) r) (D : Gradients (rank := rank) (0 : Domain) r)
    (hw : ∀ i, WeakGradient (ball (0 : Domain) r) (q i) (D i))
    (a : NonlinearCoulombData.Coefficient rank 0 r)
    (ha : a =ᵐ[domainMeasure (ball (0 : Domain) r)] coefficientField q)
    (haLie : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4, a x i ∈ G.lie)
    (u : LieNeumannSpaces.LieX G hr)
    (hz : ∀ w : SobolevTraceLinear.Space rank (0 : Domain) r,
      inner ℝ (NonlinearCoulombWeakConstraint.gaugeFlux hr a u.val.val) (SobolevTraceLinear.graphGradient w)=0) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4,
      (representative hr G q D hw a ha u hz).four x i ∈ G.lie :=
  four_mem_lie hr G q D hw a ha haLie u.val.val (LieNeumannSpaces.value_mem G hr u)

end
end YangMillsUniqueness.Spatial.H1CoulombGaugeAction
