import YangMillsUniqueness.Analysis.ConstructedCurvatureGradientFields
import YangMillsUniqueness.Spatial.HilbertArrayLp

/-! Higher spatial covariant curvature derivatives of the SAME node on its
retained proper smooth orbit. All derivatives are actual weak derivatives.
These are coordinate gauge-covariant derivatives; no intrinsic Christoffel
identification, time estimate or smoothness of the rough gauge is asserted. -/

namespace YangMillsUniqueness.Gauge.NodeHigherCovariantCurvatureRegularity
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakCovariantGauge WeakNeumannSolver
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {b : Domain} {r : ℝ} {G : ClosedMatrixGroup rank}
  (P : DiscreteRelativeGenerator.Node G b r) (R : SobolevGroupGauge.Data G b r)
  (B : MatrixConnection rank) (hB : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
  (hImage : R.gauged P.physical=SmoothConnectionGauge.valueLp b r B hB)
local notation "μ" => domainMeasure (ball b r)
local notation "Ri" => NodeSmoothOrbitCurvatureRegularity.inverseValue R
local notation "DRi" => NodeSmoothOrbitCurvatureRegularity.inverseGradient R
local notation "hRi" => NodeSmoothOrbitCurvatureRegularity.inverse_orthogonal R

def effective : Lp (MatrixFiber rank) 2 μ :=
  WeakOrthogonalProduct.value Ri P.gauge.val P.orthogonal.property

def effectiveGradient : Lp (CoefficientFiber rank) 2 μ :=
  WeakOrthogonalProduct.gradient Ri P.gauge.val hRi P.orthogonal.property DRi P.derivative

theorem effective_orthogonal : ∀ᵐ x ∂μ,effective P R x*MatrixFiber.transpose (effective P R x)=1 :=
  WeakOrthogonalProduct.orthogonal Ri P.gauge.val hRi P.orthogonal.property

theorem effective_weakGradient (hr : 0<r) :
    WeakGradient (ball b r) (effective P R) (effectiveGradient P R) :=
  WeakOrthogonalProduct.weakGradient Ri P.gauge.val hRi P.orthogonal.property hr DRi P.derivative
    (NodeSmoothOrbitCurvatureRegularity.inverse_weak_gradient R) P.weak_gradient

include hImage in
theorem effective_target (hr : 0<r) : SmoothConnectionGauge.gauged B hB
    (effective P R) (effectiveGradient P R) (effective_orthogonal P R)=P.connection.two := by
  have he := NodeSmoothOrbitCurvatureRegularity.target_eq P R B hB hImage hr
  change SobolevConnectionGauge.gauged
    (SobolevConnectionGauge.gauged (SmoothConnectionGauge.valueLp b r B hB) Ri DRi hRi)
    P.gauge.val P.derivative P.orthogonal.property=P.connection.two at he
  rw [WeakGaugeComposition.gauged_compose Ri P.gauge.val hRi P.orthogonal.property] at he
  exact he

def sourceFirst (i j k : Fin 4) : Domain → MatrixFiber rank :=
  fun x => covariantCoefficients B (fun y => CoordinateCurvature.curvature B y i j) x k

include hB in
theorem sourceFirst_smooth (i j k : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (sourceFirst B i j k) :=
  smooth_covariantCoefficients B hB _ (CoordinateCovariant.contDiff_curvature B hB i j) k

def component {p : ℝ≥0∞} [Fact (1≤p)] (k : Fin 4) (C : Lp (CoefficientFiber rank) p μ) :
    Lp (MatrixFiber rank) p μ :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) k).compLpL p μ C

theorem component_ae {p : ℝ≥0∞} [Fact (1≤p)] (k : Fin 4) (C : Lp (CoefficientFiber rank) p μ) :
    component k C =ᵐ[μ] fun x => C x k :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) k).coeFn_compLpL C

theorem sum_component_norm_sq (C : Lp (CoefficientFiber rank) 2 μ) :
    (∑ k : Fin 4,‖component k C‖^2)=‖C‖^2 := by
  have he : HilbertArrayLp.assemble μ 2 (fun k : Fin 4 => component k C)=C := by
    apply Lp.ext
    filter_upwards [HilbertArrayLp.assemble_ae μ 2 (fun k : Fin 4 => component k C),
      ae_all_iff.mpr (fun k : Fin 4 => component_ae k C)] with x ha hc
    rw [ha]
    exact PiLp.ext hc
  have hn := HilbertArrayLp.norm_assemble_two_sq μ (fun k : Fin 4 => component k C)
  rw [he] at hn
  exact hn.symm

def first (i j k : Fin 4) : Lp (MatrixFiber rank) 2 μ :=
  component k (NodeSmoothOrbitCurvatureRegularity.covariant P R B hB i j)

theorem first_ae (i j k : Fin 4) : first P R B hB i j k =ᵐ[μ]
    fun x => NodeSmoothOrbitCurvatureRegularity.covariant P R B hB i j x k :=
  component_ae k _

theorem first_eq_value (i j k : Fin 4) : first P R B hB i j k=
    value (sourceFirst B i j k) (sourceFirst_smooth B hB i j k).continuous
      (effective P R) (effective_orthogonal P R) := by
  apply Lp.ext
  filter_upwards [first_ae P R B hB i j k,
    covariant_ae B hB (fun x => CoordinateCurvature.curvature B x i j)
      (CoordinateCovariant.contDiff_curvature B hB i j) (effective P R) (effective_orthogonal P R),
    value_ae (sourceFirst B i j k) (sourceFirst_smooth B hB i j k).continuous
      (effective P R) (effective_orthogonal P R)] with x hf hc hv
  exact hf.trans ((hc k).trans hv.symm)

def second (i j k : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  covariant B hB (sourceFirst B i j k) (sourceFirst_smooth B hB i j k)
    (effective P R) (effective_orthogonal P R)

theorem second_ae (i j k : Fin 4) : ∀ᵐ x ∂μ,∀ l,
    second P R B hB i j k x l=MatrixFiber.transpose (effective P R x)*
      CoordinateCovariant.derivative B (sourceFirst B i j k) x l*effective P R x :=
  covariant_ae B hB (sourceFirst B i j k) (sourceFirst_smooth B hB i j k)
    (effective P R) (effective_orthogonal P R)

theorem norm_second_source (i j k : Fin 4) : ‖second P R B hB i j k‖=
    ‖SmoothConnectionGauge.valueLp b r (covariantCoefficients B (sourceFirst B i j k))
      (smooth_covariantCoefficients B hB _ (sourceFirst_smooth B hB i j k))‖ :=
  norm_covariant B hB _ _ (effective P R) (effective_orthogonal P R)

include hImage in
theorem first_hasCovariantGradient (hr : 0<r) (i j k : Fin 4) :
    HasCovariantGradient (ball b r) P.connection.two (first P R B hB i j k) (second P R B hB i j k) := by
  have he := hasCovariantGradient hr B hB (sourceFirst B i j k) (sourceFirst_smooth B hB i j k)
    (effective P R) (effectiveGradient P R) (effective_weakGradient P R hr) (effective_orthogonal P R)
  rw [effective_target P R B hB hImage hr,←first_eq_value P R B hB i j k] at he
  exact he

include hImage in
theorem exists_first_gradient (hr : 0<r) (i j k : Fin 4) : ∃ E : Lp (CoefficientFiber rank) 2 μ,
    WeakGradient (ball b r) (first P R B hB i j k) E ∧
      ∀ᵐ x ∂μ,E x+coefficientBracket (P.connection.two x) (first P R B hB i j k x)=second P R B hB i j k x := by
  have he := exists_weakGradient hr B hB (sourceFirst B i j k) (sourceFirst_smooth B hB i j k)
    (effective P R) (effectiveGradient P R) (effective_weakGradient P R hr) (effective_orthogonal P R)
  rw [effective_target P R B hB hImage hr,←first_eq_value P R B hB i j k] at he
  exact he

def gradient (hr : 0<r) (i j k : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  (exists_first_gradient P R B hB hImage hr i j k).choose

theorem gradient_weak (hr : 0<r) (i j k : Fin 4) :
    WeakGradient (ball b r) (first P R B hB i j k) (gradient P R B hB hImage hr i j k) :=
  (exists_first_gradient P R B hB hImage hr i j k).choose_spec.1

theorem gradient_relation (hr : 0<r) (i j k : Fin 4) : ∀ᵐ x ∂μ,
    gradient P R B hB hImage hr i j k x+coefficientBracket (P.connection.two x)
      (first P R B hB i j k x)=second P R B hB i j k x :=
  (exists_first_gradient P R B hB hImage hr i j k).choose_spec.2

def critical (hr : 0<r) (i j k : Fin 4) : Lp (MatrixFiber rank) 4 μ :=
  WeakBallCritical.valueFour b hr (first P R B hB i j k) (gradient P R B hB hImage hr i j k)
    (gradient_weak P R B hB hImage hr i j k)

theorem critical_ae (hr : 0<r) (i j k : Fin 4) :
    critical P R B hB hImage hr i j k =ᵐ[μ] first P R B hB i j k :=
  WeakBallCritical.valueFour_ae b hr _ _ _

theorem norm_critical_le (hr : 0<r) (i j k : Fin 4) :
    ‖critical P R B hB hImage hr i j k‖≤(SmoothBallSobolev.smoothConstant : ℝ)*
      (‖gradient P R B hB hImage hr i j k‖+(2/r)*‖first P R B hB i j k‖) :=
  WeakBallCritical.norm_valueFour_le b hr _ _ _

theorem second_eq_gradient_add_bracket (hr : 0<r) (i j k : Fin 4) :
    second P R B hB i j k=gradient P R B hB hImage hr i j k+
      bracketL μ P.connection.four (critical P R B hB hImage hr i j k) := by
  apply Lp.ext
  filter_upwards [gradient_relation P R B hB hImage hr i j k,
    Lp.coeFn_add (gradient P R B hB hImage hr i j k)
      (bracketL μ P.connection.four (critical P R B hB hImage hr i j k)),
    bracketL_ae μ P.connection.four (critical P R B hB hImage hr i j k),
    critical_ae P R B hB hImage hr i j k,
    P.connection.four_ae.trans P.connection.two_ae.symm] with x he ha hb hc hconn
  rw [ha]
  simp only [Pi.add_apply]
  rw [hb,hc,hconn]
  exact he.symm

theorem norm_gradient_le (hr : 0<r) (i j k : Fin 4) :
    ‖gradient P R B hB hImage hr i j k‖≤‖second P R B hB i j k‖+
      2*‖P.connection.four‖*‖critical P R B hB hImage hr i j k‖ := by
  have he : gradient P R B hB hImage hr i j k=second P R B hB i j k-
      bracketL μ P.connection.four (critical P R B hB hImage hr i j k) := by
    rw [second_eq_gradient_add_bracket P R B hB hImage hr i j k,add_sub_cancel_right]
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add_right (norm_bracketL_le μ _ _) _)

theorem norm_critical_le_second (hr : 0<r)
    (hsmall : 2*(SmoothBallSobolev.smoothConstant : ℝ)*‖P.connection.four‖≤(1/2 : ℝ))
    (i j k : Fin 4) : ‖critical P R B hB hImage hr i j k‖≤
      2*(SmoothBallSobolev.smoothConstant : ℝ)*(‖second P R B hB i j k‖+(2/r)*‖first P R B hB i j k‖) := by
  have hS := SmoothBallSobolev.smoothConstant.coe_nonneg
  have hg := norm_gradient_le P R B hB hImage hr i j k
  have hc := norm_critical_le P R B hB hImage hr i j k
  have hm := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (critical P R B hB hImage hr i j k))
  have hh := mul_le_mul_of_nonneg_left hg hS
  nlinarith

theorem norm_critical_sq_le_second (hr : 0<r)
    (hsmall : 2*(SmoothBallSobolev.smoothConstant : ℝ)*‖P.connection.four‖≤(1/2 : ℝ))
    (i j k : Fin 4) : ‖critical P R B hB hImage hr i j k‖^2≤
      8*(SmoothBallSobolev.smoothConstant : ℝ)^2*
        (‖second P R B hB i j k‖^2+(2/r)^2*‖first P R B hB i j k‖^2) := by
  have hn := norm_critical_le_second P R B hB hImage hr hsmall i j k
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hsum : (‖second P R B hB i j k‖+(2/r)*‖first P R B hB i j k‖)^2≤
      2*(‖second P R B hB i j k‖^2+((2/r)*‖first P R B hB i j k‖)^2) := by
    nlinarith [sq_nonneg (‖second P R B hB i j k‖-(2/r)*‖first P R B hB i j k‖)]
  calc
    _ ≤ (2*(SmoothBallSobolev.smoothConstant : ℝ)*
        (‖second P R B hB i j k‖+(2/r)*‖first P R B hB i j k‖))^2 := hs
    _ = 4*(SmoothBallSobolev.smoothConstant : ℝ)^2*
        (‖second P R B hB i j k‖+(2/r)*‖first P R B hB i j k‖)^2 := by ring
    _ ≤ 4*(SmoothBallSobolev.smoothConstant : ℝ)^2*
        (2*(‖second P R B hB i j k‖^2+((2/r)*‖first P R B hB i j k‖)^2)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end
end YangMillsUniqueness.Gauge.NodeHigherCovariantCurvatureRegularity

namespace YangMillsUniqueness.ConstructedHigherCovariantCurvatureRegularity
noncomputable section
open MeasureTheory Geometry Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t))
  (hr : 0<r)
local notation "μ" => domainMeasure (ball b r)
local notation "P" => O.node
local notation "C" => ConstructedCurvatureGradientFields.covariant O hpositive hr

def component (i j k : Fin 4) (t : ℝ) : Lp (MatrixFiber rank) 2 μ :=
  NodeHigherCovariantCurvatureRegularity.component k (C i j t)

theorem component_ae (i j k : Fin 4) (t : ℝ) : component O hpositive hr i j k t =ᵐ[μ]
    fun x => C i j t x k := NodeHigherCovariantCurvatureRegularity.component_ae k _

theorem component_eq_source {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4)
    (R : SobolevGroupGauge.Data G b r) (B : MatrixConnection rank)
    (hB : ∀ l,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x l))
    (hImage : R.gauged (P (projIcc 0 T hT.le t)).physical=SmoothConnectionGauge.valueLp b r B hB) :
    component O hpositive hr i j k t=NodeHigherCovariantCurvatureRegularity.first
      (P (projIcc 0 T hT.le t)) R B hB i j k := by
  unfold component NodeHigherCovariantCurvatureRegularity.first
  rw [ConstructedCurvatureGradientFields.covariant_eq_source O hpositive hr ht i j R B hB hImage]

theorem exists_higher_derivative {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4) :
    ∃ (E D : Lp (CoefficientFiber rank) 2 μ),
      WeakGradient (ball b r) (component O hpositive hr i j k t) E ∧
      WeakCovariantGauge.HasCovariantGradient (ball b r) (P (projIcc 0 T hT.le t)).connection.two
        (component O hpositive hr i j k t) D ∧
      ∀ᵐ x ∂μ,E x+WeakNeumannSolver.coefficientBracket ((P (projIcc 0 T hT.le t)).connection.two x)
        (component O hpositive hr i j k t x)=D x := by
  obtain ⟨R,B,hB,_hLie,hImage⟩ := ConstructedPositiveCurvatureRegularity.node_has_representative O hpositive ht
  rw [component_eq_source O hpositive hr ht i j k R B hB hImage]
  refine ⟨NodeHigherCovariantCurvatureRegularity.gradient _ R B hB hImage hr i j k,
    NodeHigherCovariantCurvatureRegularity.second _ R B hB i j k,
    NodeHigherCovariantCurvatureRegularity.gradient_weak _ R B hB hImage hr i j k,
    NodeHigherCovariantCurvatureRegularity.first_hasCovariantGradient _ R B hB hImage hr i j k,
    NodeHigherCovariantCurvatureRegularity.gradient_relation _ R B hB hImage hr i j k⟩

theorem component_memLp_four {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4) :
    MemLp (component O hpositive hr i j k t) 4 μ := by
  obtain ⟨E,_D,hw,_hD,_he⟩ := exists_higher_derivative O hpositive hr ht i j k
  exact WeakBallCritical.memLp_four b hr _ E hw

def gradient {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  (exists_higher_derivative O hpositive hr ht i j k).choose

def second {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4) : Lp (CoefficientFiber rank) 2 μ :=
  (exists_higher_derivative O hpositive hr ht i j k).choose_spec.choose

theorem gradient_weak {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4) :
    WeakGradient (ball b r) (component O hpositive hr i j k t) (gradient O hpositive hr ht i j k) :=
  (exists_higher_derivative O hpositive hr ht i j k).choose_spec.choose_spec.1

theorem second_covariant {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4) :
    WeakCovariantGauge.HasCovariantGradient (ball b r) (P (projIcc 0 T hT.le t)).connection.two
      (component O hpositive hr i j k t) (second O hpositive hr ht i j k) :=
  (exists_higher_derivative O hpositive hr ht i j k).choose_spec.choose_spec.2.1

theorem second_relation {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4) : ∀ᵐ x ∂μ,
    gradient O hpositive hr ht i j k x+
      WeakNeumannSolver.coefficientBracket ((P (projIcc 0 T hT.le t)).connection.two x)
        (component O hpositive hr i j k t x)=second O hpositive hr ht i j k x :=
  (exists_higher_derivative O hpositive hr ht i j k).choose_spec.choose_spec.2.2

def critical {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4) : Lp (MatrixFiber rank) 4 μ :=
  WeakBallCritical.valueFour b hr (component O hpositive hr i j k t) (gradient O hpositive hr ht i j k)
    (gradient_weak O hpositive hr ht i j k)

theorem critical_ae {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4) :
    critical O hpositive hr ht i j k =ᵐ[μ] component O hpositive hr i j k t :=
  WeakBallCritical.valueFour_ae b hr _ _ _

theorem gradient_eq_source {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4)
    (R : SobolevGroupGauge.Data G b r) (B : MatrixConnection rank)
    (hB : ∀ l,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x l))
    (hImage : R.gauged (P (projIcc 0 T hT.le t)).physical=SmoothConnectionGauge.valueLp b r B hB) :
    gradient O hpositive hr ht i j k=NodeHigherCovariantCurvatureRegularity.gradient
      (P (projIcc 0 T hT.le t)) R B hB hImage hr i j k := by
  have hw := gradient_weak O hpositive hr ht i j k
  rw [component_eq_source O hpositive hr ht i j k R B hB hImage] at hw
  exact LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball _ _ _ hw
    (NodeHigherCovariantCurvatureRegularity.gradient_weak _ R B hB hImage hr i j k)

theorem second_eq_source {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4)
    (R : SobolevGroupGauge.Data G b r) (B : MatrixConnection rank)
    (hB : ∀ l,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x l))
    (hImage : R.gauged (P (projIcc 0 T hT.le t)).physical=SmoothConnectionGauge.valueLp b r B hB) :
    second O hpositive hr ht i j k=NodeHigherCovariantCurvatureRegularity.second
      (P (projIcc 0 T hT.le t)) R B hB i j k := by
  apply Lp.ext
  filter_upwards [second_relation O hpositive hr ht i j k,
    NodeHigherCovariantCurvatureRegularity.gradient_relation
      (P (projIcc 0 T hT.le t)) R B hB hImage hr i j k] with x hc hs
  rw [gradient_eq_source O hpositive hr ht i j k R B hB hImage,
    component_eq_source O hpositive hr ht i j k R B hB hImage] at hc
  exact hc.symm.trans hs

theorem norm_second_source {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4)
    (R : SobolevGroupGauge.Data G b r) (B : MatrixConnection rank)
    (hB : ∀ l,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x l))
    (hImage : R.gauged (P (projIcc 0 T hT.le t)).physical=SmoothConnectionGauge.valueLp b r B hB) :
    ‖second O hpositive hr ht i j k‖=‖SmoothConnectionGauge.valueLp b r
      (WeakCovariantGauge.covariantCoefficients B (NodeHigherCovariantCurvatureRegularity.sourceFirst B i j k))
      (WeakCovariantGauge.smooth_covariantCoefficients B hB _
        (NodeHigherCovariantCurvatureRegularity.sourceFirst_smooth B hB i j k))‖ := by
  rw [second_eq_source O hpositive hr ht i j k R B hB hImage]
  exact NodeHigherCovariantCurvatureRegularity.norm_second_source _ R B hB i j k

theorem critical_eq_source {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4)
    (R : SobolevGroupGauge.Data G b r) (B : MatrixConnection rank)
    (hB : ∀ l,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x l))
    (hImage : R.gauged (P (projIcc 0 T hT.le t)).physical=SmoothConnectionGauge.valueLp b r B hB) :
    critical O hpositive hr ht i j k=NodeHigherCovariantCurvatureRegularity.critical
      (P (projIcc 0 T hT.le t)) R B hB hImage hr i j k := by
  apply Lp.ext
  filter_upwards [critical_ae O hpositive hr ht i j k,
    NodeHigherCovariantCurvatureRegularity.critical_ae
      (P (projIcc 0 T hT.le t)) R B hB hImage hr i j k] with x hc hs
  rw [component_eq_source O hpositive hr ht i j k R B hB hImage] at hc
  exact hc.trans hs.symm

theorem norm_critical_le_second {t : ℝ} (ht : t∈Ioc 0 T)
    (hsmall : 2*(SmoothBallSobolev.smoothConstant : ℝ)*
      ‖(P (projIcc 0 T hT.le t)).connection.four‖≤(1/2 : ℝ)) (i j k : Fin 4) :
    ‖critical O hpositive hr ht i j k‖≤2*(SmoothBallSobolev.smoothConstant : ℝ)*
      (‖second O hpositive hr ht i j k‖+(2/r)*‖component O hpositive hr i j k t‖) := by
  obtain ⟨R,B,hB,_hLie,hImage⟩ := ConstructedPositiveCurvatureRegularity.node_has_representative O hpositive ht
  rw [critical_eq_source O hpositive hr ht i j k R B hB hImage,
    second_eq_source O hpositive hr ht i j k R B hB hImage,
    component_eq_source O hpositive hr ht i j k R B hB hImage]
  exact NodeHigherCovariantCurvatureRegularity.norm_critical_le_second _ R B hB hImage hr hsmall i j k

theorem norm_critical_sq_le_second {t : ℝ} (ht : t∈Ioc 0 T)
    (hsmall : 2*(SmoothBallSobolev.smoothConstant : ℝ)*
      ‖(P (projIcc 0 T hT.le t)).connection.four‖≤(1/2 : ℝ)) (i j k : Fin 4) :
    ‖critical O hpositive hr ht i j k‖^2≤8*(SmoothBallSobolev.smoothConstant : ℝ)^2*
      (‖second O hpositive hr ht i j k‖^2+(2/r)^2*‖component O hpositive hr i j k t‖^2) := by
  obtain ⟨R,B,hB,_hLie,hImage⟩ := ConstructedPositiveCurvatureRegularity.node_has_representative O hpositive ht
  rw [critical_eq_source O hpositive hr ht i j k R B hB hImage,
    second_eq_source O hpositive hr ht i j k R B hB hImage,
    component_eq_source O hpositive hr ht i j k R B hB hImage]
  exact NodeHigherCovariantCurvatureRegularity.norm_critical_sq_le_second _ R B hB hImage hr hsmall i j k

def criticalEnergy {t : ℝ} (ht : t∈Ioc 0 T) : ℝ :=
  ∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,‖critical O hpositive hr ht i j k‖^2

def secondEnergy {t : ℝ} (ht : t∈Ioc 0 T) : ℝ :=
  ∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,‖second O hpositive hr ht i j k‖^2

def firstEnergy (t : ℝ) : ℝ := ∑ i : Fin 4,∑ j : Fin 4,‖C i j t‖^2

theorem firstEnergy_eq_source {t : ℝ} (ht : t∈Ioc 0 T)
    (R : SobolevGroupGauge.Data G b r) (B : MatrixConnection rank)
    (hB : ∀ l,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x l))
    (hImage : R.gauged (P (projIcc 0 T hT.le t)).physical=SmoothConnectionGauge.valueLp b r B hB) :
    firstEnergy O hpositive hr t=∑ i : Fin 4,∑ j : Fin 4,
      ‖SmoothConnectionGauge.valueLp b r
        (WeakCovariantGauge.covariantCoefficients B (fun x => CoordinateCurvature.curvature B x i j))
        (WeakCovariantGauge.smooth_covariantCoefficients B hB _
          (CoordinateCovariant.contDiff_curvature B hB i j))‖^2 := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [ConstructedCurvatureGradientFields.norm_covariant_source O hpositive hr ht i j R B hB hImage]

theorem sum_component_norm_sq (i j : Fin 4) (t : ℝ) :
    (∑ k : Fin 4,‖component O hpositive hr i j k t‖^2)=‖C i j t‖^2 :=
  NodeHigherCovariantCurvatureRegularity.sum_component_norm_sq _

theorem criticalEnergy_le {t : ℝ} (ht : t∈Ioc 0 T)
    (hsmall : 2*(SmoothBallSobolev.smoothConstant : ℝ)*
      ‖(P (projIcc 0 T hT.le t)).connection.four‖≤(1/2 : ℝ)) :
    criticalEnergy O hpositive hr ht≤8*(SmoothBallSobolev.smoothConstant : ℝ)^2*
      (secondEnergy O hpositive hr ht+(2/r)^2*firstEnergy O hpositive hr t) := by
  calc
    _ ≤ ∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,8*(SmoothBallSobolev.smoothConstant : ℝ)^2*
        (‖second O hpositive hr ht i j k‖^2+(2/r)^2*‖component O hpositive hr i j k t‖^2) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => Finset.sum_le_sum
        (fun k _ => norm_critical_sq_le_second O hpositive hr ht hsmall i j k)))
    _ = _ := by
      simp only [Finset.sum_add_distrib,←Finset.mul_sum,secondEnergy,firstEnergy,
        sum_component_norm_sq O hpositive hr]

theorem criticalEnergy_le_of_small {t : ℝ} (ht : t∈Ioc 0 T)
    (hsmall : 2*(SmoothBallSobolev.smoothConstant : ℝ)*ρ≤(1/2 : ℝ)) :
    criticalEnergy O hpositive hr ht≤8*(SmoothBallSobolev.smoothConstant : ℝ)^2*
      (secondEnergy O hpositive hr ht+(2/r)^2*firstEnergy O hpositive hr t) := by
  apply criticalEnergy_le O hpositive hr ht
  exact (mul_le_mul_of_nonneg_left (O.small _) (by positivity)).trans hsmall

end
end YangMillsUniqueness.ConstructedHigherCovariantCurvatureRegularity
