import YangMillsUniqueness.Spatial.SmallGaugeCompactness
import YangMillsUniqueness.Gauge.WeakGaugeComposition
import YangMillsUniqueness.Spatial.WeakCurvatureUniqueness

/-!
# Closedness of the actual small-gauge existence class

The ambient data are a physical L2 connection and an L2 curvature field.
Membership means existence of an actual group-valued weak gauge with a
small H1/L4 normal Coulomb representative and the literal curvature
covariance identity. Compactness constructs the gauge at every strong
limit, proving closedness of this existence class. The quantitative
connection estimates use the physical curvature norm.
-/

namespace YangMillsUniqueness.Spatial.SmallGaugeBranch

noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment DiscreteRelativeGenerator SmallCoulombClosure CoulombBallSobolev HilbertCurvature
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r ρ : ℝ} {G : ClosedMatrixGroup rank}
local notation "μₓ" => domainMeasure (ball c r)

def Admits (G : ClosedMatrixGroup rank) (c : Domain) (r ρ : ℝ)
    (A : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (F : Lp (TensorFiber rank) 2 (domainMeasure (ball c r))) : Prop :=
  ∃ P : Node G c r, P.physical = A ∧ ‖P.connection.four‖ ≤ ρ ∧
    P.connection.curvature = Gauge.TensorCurvatureTransfer.conjugate P.gauge.val F P.orthogonal.property

theorem node_gauged_eq (P : Node G c r) :
    Gauge.SobolevConnectionGauge.gauged P.physical P.gauge.val P.derivative P.orthogonal.property =
      P.connection.two := by
  apply Lp.ext
  filter_upwards [Gauge.SobolevConnectionGauge.gauged_ae P.physical P.gauge.val P.derivative
    P.orthogonal.property, P.derivative_ae, P.gauge.property] with x hg hd hG
  ext i
  rw [hg i, hd i]
  have hi := G.left_inverse hG
  simp only [mul_sub, ← mul_assoc, hi, one_mul, sub_add_cancel]

/-- Admissibility forces the prescribed field to be the genuine
distributional curvature of the original physical L2 connection.
The inverse weak gauge starts from the actual H1 Coulomb form. -/
theorem Admits.weakCurvature (hr : 0 < r)
    {A : Lp (CoefficientFiber rank) 2 μₓ} {F : Lp (TensorFiber rank) 2 μₓ}
    (h : Admits G c r ρ A F) : WeakExterior.WeakCurvature (ball c r) A F := by
  obtain ⟨P, rfl, _hb, hF⟩ := h
  let S := P.gauge.val
  let T := WeakOrthogonalTangent.transposeValue S
  let E := WeakOrthogonalTangent.transposeGradient P.derivative
  have hT := Gauge.WeakGaugeComposition.inverse_orthogonal S P.orthogonal.property
  have hwT : WeakGradient (ball c r) T E :=
    WeakOrthogonalTangent.weakGradient_transpose S P.derivative P.weak_gradient
  have hfour : WeakConnectionSobolev.valueFour c hr P.connection.values P.connection.gradient
      P.connection.weak_gradient = P.connection.four :=
    Lp.ext ((WeakConnectionSobolev.valueFour_ae c hr P.connection.values P.connection.gradient
      P.connection.weak_gradient).trans P.connection.four_ae.symm)
  have hcurv : WeakConnectionSobolev.curvature c hr P.connection.values P.connection.gradient
      P.connection.weak_gradient = P.connection.curvature := by
    change HilbertCurvature.curvature _ _ = _
    rw [hfour]
    rfl
  have hh := Gauge.SobolevConnectionGauge.weakCurvature_gauged hr P.connection.values
    P.connection.gradient P.connection.weak_gradient T E hwT hT
  change WeakExterior.WeakCurvature (ball c r)
    (Gauge.SobolevConnectionGauge.gauged P.connection.two T E hT)
    (Gauge.TensorCurvatureTransfer.conjugate T
      (WeakConnectionSobolev.curvature c hr P.connection.values P.connection.gradient P.connection.weak_gradient) hT) at hh
  rw [hcurv] at hh
  have hinv := Gauge.WeakGaugeComposition.gauged_inverse S P.orthogonal.property hr
    P.physical P.derivative P.weak_gradient
  rw [node_gauged_eq P] at hinv
  rw [hinv] at hh
  have hundo : Gauge.TensorCurvatureTransfer.conjugate T P.connection.curvature hT = F := by
    apply Lp.ext
    rw [hF]
    filter_upwards [Gauge.TensorCurvatureTransfer.conjugate_ae T
        (Gauge.TensorCurvatureTransfer.conjugate S F P.orthogonal.property) hT,
      Gauge.TensorCurvatureTransfer.conjugate_ae S F P.orthogonal.property,
      WeakOrthogonalTangent.transposeValue_ae S, P.orthogonal.property] with x ho hi ht hs
    change S x*MatrixFiber.transpose (S x) = 1 at hs
    rw [ho, hi, ht]
    ext i j
    change S x*(MatrixFiber.transpose (S x)*F x i j*S x)*MatrixFiber.transpose (S x) = F x i j
    have hc (z : MatrixFiber rank) : S x*(MatrixFiber.transpose (S x)*z) = z := by
      rw [← mul_assoc, hs, one_mul]
    simp only [mul_assoc, hc, hs, mul_one]
  rwa [hundo] at hh

theorem curvature_unique (hr : 0 < r)
    {A : Lp (CoefficientFiber rank) 2 μₓ} {F K : Lp (TensorFiber rank) 2 μₓ}
    (hF : Admits G c r ρ A F) (hK : Admits G c r ρ A K) : F = K :=
  WeakExterior.weakCurvature_unique A F K (hF.weakCurvature hr) (hK.weakCurvature hr)

/-- No target gauge or target regularity is supplied to this closedness
theorem: the strong-limit representative is constructed by compactness. -/
theorem isClosed_admits (hr : 0 < r) (hρ : 8*criticalConstant*ρ ≤ 1) :
    IsClosed {z : Lp (CoefficientFiber rank) 2 μₓ × Lp (TensorFiber rank) 2 μₓ |
      Admits G c r ρ z.1 z.2} := by
  classical
  apply isSeqClosed_iff_isClosed.mp
  intro z z₀ hz hlim
  choose P hP hsmall hcurv using hz
  have hA : Tendsto (fun n => (P n).physical) atTop (𝓝 z₀.1) := by
    simpa only [hP] using hlim.fst_nhds
  obtain ⟨_φ, _hφ, P₀, hA₀, hb₀, hF₀, _⟩ := SmallGaugeCompactness.exists_subsequence hr
    P (fun n => (z n).2) z₀.1 z₀.2 hA hlim.snd_nhds hsmall hρ hcurv
  exact ⟨P₀, hA₀, hb₀, hF₀⟩

theorem admits_of_tendsto (hr : 0 < r) (hρ : 8*criticalConstant*ρ ≤ 1)
    {ι : Type*} {l : Filter ι} [NeBot l]
    {A : ι → Lp (CoefficientFiber rank) 2 μₓ} {F : ι → Lp (TensorFiber rank) 2 μₓ}
    {A₀ : Lp (CoefficientFiber rank) 2 μₓ} {F₀ : Lp (TensorFiber rank) 2 μₓ}
    (hA : Tendsto A l (𝓝 A₀)) (hF : Tendsto F l (𝓝 F₀))
    (hadmits : ∀ᶠ n in l, Admits G c r ρ (A n) (F n)) : Admits G c r ρ A₀ F₀ :=
  (isClosed_admits hr hρ).mem_of_tendsto (hA.prodMk_nhds hF) hadmits

/-- The actual curvature covariance converts all three connection
estimates to the prescribed physical curvature, preserving constants. -/
theorem exists_with_curvature_bounds (hr : 0 < r) (hρ : 8*criticalConstant*ρ ≤ 1)
    {A : Lp (CoefficientFiber rank) 2 μₓ} {F : Lp (TensorFiber rank) 2 μₓ}
    (h : Admits G c r ρ A F) :
    ∃ P : Node G c r, P.physical = A ∧ ‖P.connection.four‖ ≤ ρ ∧
      P.connection.curvature = Gauge.TensorCurvatureTransfer.conjugate P.gauge.val F P.orthogonal.property ∧
      ‖P.connection.tensor‖ ≤ 2*‖F‖ ∧
      ‖P.connection.two‖ ≤ 16*r*‖F‖ ∧
      ‖P.connection.four‖ ≤ 2*criticalConstant*‖F‖ := by
  obtain ⟨P, hA, hb, hF⟩ := h
  have hsmall : 4*criticalConstant*‖P.connection.four‖ ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hb
      (mul_nonneg (show (0 : ℝ) ≤ 8 by norm_num) criticalConstant_nonneg)
    have hz : 0 ≤ criticalConstant*‖P.connection.four‖ :=
      mul_nonneg criticalConstant_nonneg (norm_nonneg _)
    nlinarith
  have hnorm : ‖P.connection.curvature‖ = ‖F‖ := by
    rw [hF, Gauge.TensorCurvatureTransfer.norm_conjugate]
  have hh := SmallCoulombBall.small_connection_bounds c hr P.connection.values P.connection.gradient
    P.connection.weak_gradient P.connection.coulomb P.connection.four P.connection.four_ae hsmall
  change ‖P.connection.tensor‖ ≤ 2*‖P.connection.curvature‖ ∧
    ‖P.connection.two‖ ≤ 16*r*‖P.connection.curvature‖ ∧
    ‖P.connection.four‖ ≤ 2*criticalConstant*‖P.connection.curvature‖ at hh
  rw [hnorm] at hh
  exact ⟨P, hA, hb, hF, hh⟩

/-- For any continuous family of actual physical data, its small-gauge
admissible parameter set is closed. Openness is a separate analytic task. -/
theorem isClosed_parameters {X : Type*} [TopologicalSpace X]
    (hr : 0 < r) (hρ : 8*criticalConstant*ρ ≤ 1)
    (A : X → Lp (CoefficientFiber rank) 2 μₓ) (F : X → Lp (TensorFiber rank) 2 μₓ)
    (hA : Continuous A) (hF : Continuous F) :
    IsClosed {t | Admits G c r ρ (A t) (F t)} :=
  (isClosed_admits hr hρ).preimage (hA.prodMk hF)

end
end YangMillsUniqueness.Spatial.SmallGaugeBranch
