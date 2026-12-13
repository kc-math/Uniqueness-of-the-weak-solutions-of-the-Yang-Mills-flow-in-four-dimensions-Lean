import YangMillsUniqueness.Spatial.BoundedCriticalFieldAlgebra
import YangMillsUniqueness.Spatial.BoundedGaugeConjugationLie

/-!
# Actual H1 regularity of physical variations through the rough gauge

Each component of S-transpose B S is a bounded W1,4 product whenever S
is the actual bounded critical gauge field and B is C1. Its retained H1
value and weak derivative are constructed, including all three literal
product-rule terms. The L4 one-form is exactly the coefficient already
used by the normal-divergence graph, including the existing-node map.
-/

namespace YangMillsUniqueness.Spatial.BoundedGaugePerturbationH1
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment BoundedCriticalH1Multiplier BoundedCriticalFieldAlgebra
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

def conjugatedComponent (S : Field rank c r) (B : MatrixConnection rank)
    (hB : ∀ i, ContDiff ℝ 1 (fun x => B x i)) (i : Fin 4) : Field rank c r :=
  product c hr
    (product c hr (BoundedCriticalGaugeField.transpose S) (ofSmooth c (fun x => B x i) (hB i))) S

def values (S : Field rank c r) (B : MatrixConnection rank)
    (hB : ∀ i, ContDiff ℝ 1 (fun x => B x i)) (i : Fin 4) :
    Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)) :=
  valueTwo c (conjugatedComponent c hr S B hB i)

def gradients (S : Field rank c r) (B : MatrixConnection rank)
    (hB : ∀ i, ContDiff ℝ 1 (fun x => B x i)) (i : Fin 4) :
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)) :=
  gradientTwo c (conjugatedComponent c hr S B hB i)

theorem weak_gradients (S : Field rank c r) (B : MatrixConnection rank)
    (hB : ∀ i, ContDiff ℝ 1 (fun x => B x i)) (i : Fin 4) :
    WeakGradient (ball c r) (values c hr S B hB i) (gradients c hr S B hB i) :=
  weak_gradient_two c (conjugatedComponent c hr S B hB i)

theorem component_value_ae (S : Field rank c r) (B : MatrixConnection rank)
    (hB : ∀ i, ContDiff ℝ 1 (fun x => B x i)) (i : Fin 4) :
    (conjugatedComponent c hr S B hB i).value =ᵐ[domainMeasure (ball c r)]
      fun x => MatrixFiber.transpose (S.value x)*B x i*S.value x := by
  filter_upwards [product_value_ae c hr
      (product c hr (BoundedCriticalGaugeField.transpose S) (ofSmooth c (fun x => B x i) (hB i))) S,
    product_value_ae c hr (BoundedCriticalGaugeField.transpose S) (ofSmooth c (fun x => B x i) (hB i)),
    BoundedCriticalGaugeField.transpose_value_ae S,ofSmooth_value_ae c (fun x => B x i) (hB i)]
      with x hp hL hT hBv
  exact hp.trans (congrArg (· * S.value x) (hL.trans (congrArg₂ (· * ·) hT hBv)))

theorem values_ae (S : Field rank c r) (B : MatrixConnection rank)
    (hB : ∀ i, ContDiff ℝ 1 (fun x => B x i)) (i : Fin 4) :
    values c hr S B hB i =ᵐ[domainMeasure (ball c r)]
      fun x => MatrixFiber.transpose (S.value x)*B x i*S.value x :=
  (valueTwo_ae c _).trans (component_value_ae c hr S B hB i)

theorem gradients_ae (S : Field rank c r) (B : MatrixConnection rank)
    (hB : ∀ i, ContDiff ℝ 1 (fun x => B x i)) (i : Fin 4) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ j : Fin 4,
      gradients c hr S B hB i x j =
        MatrixFiber.transpose (S.gradient x j)*B x i*S.value x +
        MatrixFiber.transpose (S.value x)*CoordinateCurvature.derivativeArray B x j i*S.value x +
        MatrixFiber.transpose (S.value x)*B x i*S.gradient x j := by
  let T := BoundedCriticalGaugeField.transpose S
  let F := ofSmooth (r := r) c (fun x => B x i) (hB i)
  let L := product c hr T F
  filter_upwards [gradientTwo_ae c (conjugatedComponent c hr S B hB i),
    product_gradient_ae c hr L S,product_gradient_ae c hr T F,product_value_ae c hr T F,
    BoundedCriticalGaugeField.transpose_value_ae S,BoundedCriticalGaugeField.transpose_gradient_ae S,
    ofSmooth_value_ae c (fun x => B x i) (hB i),ofSmooth_gradient_ae c (fun x => B x i) (hB i)]
      with x hl hp hDL hL hT hDT hF hDF
  intro j
  have htj := congrArg (fun D : CoefficientFiber rank => D j) hDT
  have hfj := congrArg (fun D : CoefficientFiber rank => D j) hDF
  change T.gradient x j=MatrixFiber.transpose (S.gradient x j) at htj
  change F.gradient x j=CoordinateCurvature.derivativeArray B x j i at hfj
  change gradientTwo c (conjugatedComponent c hr S B hB i) x j = _
  rw [hl]
  change (product c hr L S).gradient x j = _
  rw [hp j,hDL j,hL,hT,htj,hF,hfj]
  noncomm_ring

def coefficientFour (S : Field rank c r) (B : MatrixConnection rank)
    (hB : ∀ i, ContDiff ℝ 1 (fun x => B x i)) :
    Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r)) :=
  HilbertArrayLp.assemble (domainMeasure (ball c r)) 4 (fun i =>
    FiniteMeasureTop.lower (domainMeasure (ball c r)) 4 (conjugatedComponent c hr S B hB i).value)

theorem coefficientFour_ae (S : Field rank c r) (B : MatrixConnection rank)
    (hB : ∀ i, ContDiff ℝ 1 (fun x => B x i)) :
    ∀ᵐ x ∂domainMeasure (ball c r), ∀ i : Fin 4,
      coefficientFour c hr S B hB x i=MatrixFiber.transpose (S.value x)*B x i*S.value x := by
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball c r)) 4 (fun i =>
      FiniteMeasureTop.lower (domainMeasure (ball c r)) 4 (conjugatedComponent c hr S B hB i).value),
    ae_all_iff.mpr (fun i => FiniteMeasureTop.lower_ae (domainMeasure (ball c r)) 4
      (conjugatedComponent c hr S B hB i).value),
    ae_all_iff.mpr (component_value_ae c hr S B hB)] with x ha hl hv
  intro i
  exact (congrArg (fun D : CoefficientFiber rank => D i) ha).trans ((hl i).trans (hv i))

theorem weak_gradients_coefficientFour (S : Field rank c r) (B : MatrixConnection rank)
    (hB : ∀ i, ContDiff ℝ 1 (fun x => B x i)) (i : Fin 4) :
    WeakGradient (ball c r) (fun x => coefficientFour c hr S B hB x i) (gradients c hr S B hB i) := by
  apply SmoothWeakGradient.weakGradient_congr (weak_gradients c hr S B hB i) _ (EventuallyEq.refl _ _)
  exact (values_ae c hr S B hB i).trans ((coefficientFour_ae c hr S B hB).mono fun x hx => (hx i).symm)

theorem coefficientFour_eq_graph (S : Field rank (0 : Domain) r) (B : MatrixConnection rank)
    (hB : ∀ i, ContDiff ℝ 1 (fun x => B x i)) (p : BoundedNeumannPerturbationGraph.Space rank hr)
    (hp : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4,
      BoundedNeumannPerturbationGraph.coefficient hr p x i=B x i) :
    coefficientFour 0 hr S B hB = NeumannPerturbationGraph.coefficient hr
      (BoundedGaugeConjugationGraph.conjugation hr (BoundedCriticalGaugeField.transpose S) S p) := by
  apply Lp.ext
  filter_upwards [coefficientFour_ae 0 hr S B hB,
    BoundedGaugeConjugationGraph.conjugation_coefficient_ae hr (BoundedCriticalGaugeField.transpose S) S p,
    BoundedCriticalGaugeField.transpose_value_ae S,hp] with x hf hg hT hb
  apply PiLp.ext
  intro i
  exact (hf i).trans ((hg i).trans (by rw [hT,hb i])).symm

theorem coefficientFour_eq_ofNode (G : ClosedMatrixGroup rank)
    (P : DiscreteRelativeGenerator.Node G (0 : Domain) r)
    (A : NeumannPerturbationGraph.Coefficient rank r)
    (hA : A =ᵐ[domainMeasure (ball (0 : Domain) r)] P.physical)
    (B : MatrixConnection rank) (hB : ∀ i, ContDiff ℝ 1 (fun x => B x i))
    (p : BoundedNeumannPerturbationGraph.LieSpace G hr)
    (hp : ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i : Fin 4,
      BoundedNeumannPerturbationGraph.coefficient hr p.val x i=B x i) :
    coefficientFour 0 hr (BoundedCriticalGaugeField.ofNode P A hA) B hB =
      NeumannPerturbationGraph.lieCoefficient G hr (BoundedGaugeConjugationLie.ofNode G hr P A hA p) :=
  coefficientFour_eq_graph hr (BoundedCriticalGaugeField.ofNode P A hA) B hB p.val hp

end
end YangMillsUniqueness.Spatial.BoundedGaugePerturbationH1
