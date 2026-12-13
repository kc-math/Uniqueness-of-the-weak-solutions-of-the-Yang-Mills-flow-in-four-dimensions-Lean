import YangMillsUniqueness.Gauge.OpenGaugeOneFormTests
import YangMillsUniqueness.Gauge.OpenGaugeOneFormCovariance

/-! Constructed bounded proper-Lie weak tests through an actual W1,2
gauge, together with source realizations and exact full covariant-tensor
covariance at every L2 physical connection. The covariant L2 norm is
preserved; neither derivative data nor stronger gauge regularity is assumed. -/

namespace YangMillsUniqueness.Gauge.OpenGaugeCovariantTests
noncomputable section
open MeasureTheory Geometry Spatial Set Filter
open WeakCoulombAlignment
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
variable {rank : ℕ} {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]

theorem exists_data (G : ClosedMatrixGroup rank) (hU : IsOpen U)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : WeakGradient U S D) (hG : ∀ᵐ x ∂domainMeasure U, S x ∈ G.carrier)
    (f : Domain → CoefficientFiber rank) (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun x => f x j))
    (hc : HasCompactSupport f) (hl : ∀ x j, f x j ∈ G.lie) :
    ∃ (C : ℝ) (q : Fin 4 → Lp (MatrixFiber rank) 2 (domainMeasure U))
      (E : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure U))
      (χ P : Lp (CoefficientFiber rank) ∞ (domainMeasure U))
      (L : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure U))
      (hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1),
      0 ≤ C ∧ (∀ j, WeakGradient U (q j) (E j)) ∧
      (∀ j, ∀ᵐ x ∂domainMeasure U, ‖q j x‖ ≤ C) ∧
      (∀ j, ∀ᵐ x ∂domainMeasure U, q j x ∈ G.lie) ∧
      (∀ j, ∀ᵐ x ∂domainMeasure U, x ∉ tsupport f → q j x = 0) ∧
      (∀ j, q j =ᵐ[domainMeasure U] OpenWeakGaugeConjugation.rawValue S (fun x => f x j)) ∧
      (∀ j, E j =ᵐ[domainMeasure U] OpenWeakGaugeConjugation.rawGradient S D (fun x => f x j)) ∧
      (χ =ᵐ[domainMeasure U] HilbertArrayLp.assemble (domainMeasure U) 2 q) ∧
      (∀ᵐ x ∂domainMeasure U, ‖χ x‖ ≤ 2*C) ∧
      (χ =ᵐ[domainMeasure U] fun x => GaugeForcing.action (S x) (S x) (f x)) ∧
      (P =ᵐ[domainMeasure U] f) ∧
      (L =ᵐ[domainMeasure U] fun x => WithLp.toLp 2 (fun j : Fin 4 => WithLp.toLp 2
        (fun k : Fin 4 => fderiv ℝ (fun y => f y j) x (EuclideanSpace.single k 1)))) ∧
      (∀ A : Lp (CoefficientFiber rank) 2 (domainMeasure U),
        BoundedTestCovariantTensor.full (domainMeasure U) (HilbertArrayLp.assemble (domainMeasure U) 2 E)
          (OpenGaugeTestCovariance.transformedConnection S D hS A) χ =
          TensorCurvatureTransfer.conjugate S (BoundedTestCovariantTensor.full (domainMeasure U) L A P) hS) ∧
      (∀ A : Lp (CoefficientFiber rank) 2 (domainMeasure U),
        ‖BoundedTestCovariantTensor.full (domainMeasure U) (HilbertArrayLp.assemble (domainMeasure U) 2 E)
          (OpenGaugeTestCovariance.transformedConnection S D hS A) χ‖ =
          ‖BoundedTestCovariantTensor.full (domainMeasure U) L A P‖) := by
  have hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1 :=
    hG.mono fun x hx => G.orthogonal (S x) hx
  obtain ⟨C,q,E,χ,hC,hwq,hb,hLie,hSupp,hq,hE,hχ,hBound,hRaw⟩ :=
    OpenGaugeOneFormTests.exists_data G hU S D hw hG f hf hc hl
  have hcj (j : Fin 4) : HasCompactSupport (fun x => f x j) := hc.comp_left (g := fun A : CoefficientFiber rank => A j) rfl
  let P := HilbertArrayLp.assemble (domainMeasure U) ∞ (fun j =>
    CompactSmoothTestLp.value (domainMeasure U) ∞ (fun x => f x j) (hf j).continuous (hcj j))
  let L := HilbertArrayLp.assemble (domainMeasure U) 2 (fun j =>
    CompactSmoothTestLp.gradient (domainMeasure U) (fun x => f x j) (hf j) (hcj j))
  have hP : P =ᵐ[domainMeasure U] f := by
    filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure U) ∞ (fun j =>
      CompactSmoothTestLp.value (domainMeasure U) ∞ (fun x => f x j) (hf j).continuous (hcj j)),
      ae_all_iff.mpr (fun j => CompactSmoothTestLp.value_ae (domainMeasure U) ∞ (fun x => f x j) (hf j).continuous (hcj j))]
      with x ha hv
    rw [ha]
    exact PiLp.ext hv
  have hL : L =ᵐ[domainMeasure U] fun x => WithLp.toLp 2 (fun j : Fin 4 => WithLp.toLp 2
      (fun k : Fin 4 => fderiv ℝ (fun y => f y j) x (EuclideanSpace.single k 1))) := by
    filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure U) 2 (fun j =>
      CompactSmoothTestLp.gradient (domainMeasure U) (fun x => f x j) (hf j) (hcj j)),
      ae_all_iff.mpr (fun j => CompactSmoothTestLp.gradient_ae (domainMeasure U) (fun x => f x j) (hf j) (hcj j))]
      with x ha hg
    rw [ha]
    apply PiLp.ext
    intro j
    change CompactSmoothTestLp.gradient (domainMeasure U) (fun x => f x j) (hf j) (hcj j) x=_
    rw [hg j]
    apply PiLp.ext
    intro k
    rw [SmoothWeakGradient.coordinateGradient_apply]
  have hcov (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) :=
    OpenGaugeOneFormCovariance.covariance S D hS f P L E χ hP hL hE hRaw A
  refine ⟨C,q,E,χ,P,L,hS,hC,hwq,hb,hLie,hSupp,hq,hE,hχ,hBound,hRaw,hP,hL,hcov,?_⟩
  intro A
  rw [hcov A]
  exact TensorCurvatureTransfer.norm_conjugate S _ hS

end
end YangMillsUniqueness.Gauge.OpenGaugeCovariantTests
