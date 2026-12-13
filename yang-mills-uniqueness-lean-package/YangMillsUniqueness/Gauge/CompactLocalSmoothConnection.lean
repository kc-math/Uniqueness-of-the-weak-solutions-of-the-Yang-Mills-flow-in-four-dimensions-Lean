import YangMillsUniqueness.Spatial.CompactPatchSmoothExtension
import YangMillsUniqueness.Gauge.OpenSmoothOrbitCurvature

/-! Actual smooth value and curvature classes from coefficients smooth
only near a compact coordinate window. A constructed fixed cutoff supplies
the global extension; its curvature agrees on the working open patch. -/

namespace YangMillsUniqueness.Gauge.CompactLocalSmoothConnection
noncomputable section
open MeasureTheory Geometry Spatial Set Filter
open WeakCoulombAlignment WeakExterior
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {U K V : Set Domain}

theorem compact_closure (hK : IsCompact K) (hUK : U ⊆ K) : IsCompact (closure U) :=
  hK.of_isClosed_subset isClosed_closure (closure_minimal hUK hK.isClosed)

variable {rank : ℕ} [IsFiniteMeasure (domainMeasure U)]
  (hU : IsOpen U) (hK : IsCompact K) (hUK : U ⊆ K) (hV : IsOpen V) (hKV : K ⊆ V)
  (B : MatrixConnection rank) (hB : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => B x i) V)

def value : Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  CompactOpenSmoothConnection.value hU (compact_closure hK hUK)
    (CompactPatchSmoothExtension.extend hK hV hKV B)
    (CompactPatchSmoothExtension.extend_smooth hK hV hKV B hB)

def curvature : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure U) :=
  CompactOpenSmoothConnection.curvature hU (compact_closure hK hUK)
    (CompactPatchSmoothExtension.extend hK hV hKV B)
    (CompactPatchSmoothExtension.extend_smooth hK hV hKV B hB)

theorem value_ae : value hU hK hUK hV hKV B hB =ᵐ[domainMeasure U] SmoothConnectionGauge.valueField B := by
  filter_upwards [CompactOpenSmoothConnection.value_ae hU (compact_closure hK hUK)
    (CompactPatchSmoothExtension.extend hK hV hKV B)
    (CompactPatchSmoothExtension.extend_smooth hK hV hKV B hB),self_mem_ae_restrict hU.measurableSet] with x he hx
  change value hU hK hUK hV hKV B hB x=_ at he
  rw [he]
  apply PiLp.ext
  intro i
  exact CompactPatchSmoothExtension.extend_eq hK hV hKV B (hUK hx) i

theorem curvature_ae : curvature hU hK hUK hV hKV B hB =ᵐ[domainMeasure U] SmoothConnectionGauge.curvatureField B := by
  filter_upwards [CompactOpenSmoothConnection.curvature_ae hU (compact_closure hK hUK)
    (CompactPatchSmoothExtension.extend hK hV hKV B)
    (CompactPatchSmoothExtension.extend_smooth hK hV hKV B hB),self_mem_ae_restrict hU.measurableSet] with x he hx
  change curvature hU hK hUK hV hKV B hB x=_ at he
  rw [he]
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  exact CompactPatchSmoothExtension.curvature_eq_on hK hV hKV hU hUK B hx i j

theorem value_mem_lie (G : ClosedMatrixGroup rank) (hLie : ∀ x ∈ V, ∀ i, B x i ∈ G.lie) :
    ∀ᵐ x ∂domainMeasure U, ∀ i, value hU hK hUK hV hKV B hB x i ∈ G.lie := by
  filter_upwards [value_ae hU hK hUK hV hKV B hB,self_mem_ae_restrict hU.measurableSet] with x he hx
  rw [he]
  exact hLie x (hKV (hUK hx))

theorem weakCurvature : WeakCurvature U (value hU hK hUK hV hKV B hB) (curvature hU hK hUK hV hKV B hB) :=
  CompactOpenSmoothConnection.weakCurvature hU (compact_closure hK hUK)
    (CompactPatchSmoothExtension.extend hK hV hKV B)
    (CompactPatchSmoothExtension.extend_smooth hK hV hKV B hB)

theorem weakCurvature_gauged
    (S : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : WeakGradient U S D) (hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1) :
    WeakCurvature U (OpenGaugeTestCovariance.transformedConnection S D hS (value hU hK hUK hV hKV B hB))
      (TensorCurvatureTransfer.conjugate S (curvature hU hK hUK hV hKV B hB) hS) :=
  CompactOpenSmoothConnection.weakCurvature_gauged hU (compact_closure hK hUK)
    (CompactPatchSmoothExtension.extend hK hV hKV B)
    (CompactPatchSmoothExtension.extend_smooth hK hV hKV B hB) S D hw hS

theorem inverse_curvature_identified
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure U)) (hF : WeakCurvature U A F)
    (S : Lp (MatrixFiber rank) 2 (domainMeasure U)) (D : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hw : WeakGradient U S D) (hS : ∀ᵐ x ∂domainMeasure U, S x*MatrixFiber.transpose (S x)=1)
    (hImage : OpenGaugeConnectionPreimage.connection S D hS A=value hU hK hUK hV hKV B hB) :
    FixedOrthogonalConjugationInverse.tensor S hS F=curvature hU hK hUK hV hKV B hB :=
  OpenSmoothOrbitCurvature.transformed_curvature_identified hU (compact_closure hK hUK) A F hF S D hw hS
    (CompactPatchSmoothExtension.extend hK hV hKV B)
    (CompactPatchSmoothExtension.extend_smooth hK hV hKV B hB) hImage

end
end YangMillsUniqueness.Gauge.CompactLocalSmoothConnection
