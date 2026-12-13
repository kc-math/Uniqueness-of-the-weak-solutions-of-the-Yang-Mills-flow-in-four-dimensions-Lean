import YangMillsUniqueness.Gauge.NodeHigherCovariantCurvatureRegularity
import YangMillsUniqueness.Analysis.ConstructedCurvatureChartCovariant

/-! Critical representatives of the SAME actual chart covariant curvature
derivative. The source is the actual canonical higher-curvature field; both
Hessian contributions from the two curvature covector slots are retained.
No new time estimate, PDE contract or intrinsic identification is assumed. -/
namespace YangMillsUniqueness.ConstructedHigherCurvatureChartCritical
noncomputable section
open MeasureTheory Geometry Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature C2ChartCoefficients SmoothChartTwoFormCoefficients
open scoped ENNReal ContDiff Topology BigOperators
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
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b (A t)) (hr : 0<r)
  (w : Window2) (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w.chart w.chart.source)
  (hImage : w.toWindow.image⊆ball b r)
local notation "μ" => domainMeasure (ball b r)
local notation "P" => O.node
local notation "qF" => ConstructedCurvatureGradientFields.value O
local notation "DF" => ConstructedCurvatureGradientFields.gradient O hpositive hr
local notation "CF" => ConstructedCurvatureGradientFields.covariant O hpositive hr
local notation "Ffour" => ConstructedCurvatureGradientFields.critical O hpositive hr
local notation "Cfour" => ConstructedHigherCovariantCurvatureRegularity.critical O hpositive hr
local notation "hμ" => NonlinearChartSobolev.image_measure_le w.toWindow hImage
abbrev Pair := Fin 4×Fin 4

def scalarPull (f : Domain → ℝ) (hf : ContinuousOn f w.chart.source)
    (q : Lp (MatrixFiber rank) 4 μ) : Lp (MatrixFiber rank) 4 w.sourceMeasure :=
  CompactScalarGradient.multiply w.toWindow f hf 4 (NonlinearChartRestriction.pullFrom w.toWindow hμ 4 (by norm_num) q)

theorem scalarPull_ae (f : Domain → ℝ) (hf : ContinuousOn f w.chart.source)
    (q : Lp (MatrixFiber rank) 4 μ) : scalarPull w hImage f hf q =ᵐ[w.sourceMeasure]
      fun y => f y • q (NonlinearChartMeasure.point w.chart y) := by
  filter_upwards [CompactScalarGradient.multiply_ae w.toWindow f hf 4
      (NonlinearChartRestriction.pullFrom w.toWindow hμ 4 (by norm_num) q),
    NonlinearChartRestriction.pullFrom_ae w.toWindow hμ 4 (by norm_num) q] with y hm hq
  exact hm.trans (congrArg (fun v : MatrixFiber rank => f y • v) hq)

theorem norm_scalarPull_le (f : Domain → ℝ) (hf : ContinuousOn f w.chart.source)
    (q : Lp (MatrixFiber rank) 4 μ) : ‖scalarPull w hImage f hf q‖≤
      (CompactScalarGradient.bound (V := MatrixFiber rank) w.toWindow f*NonlinearChartLp.pullBound w.toWindow 4)*‖q‖ := by
  have hm := CompactScalarGradient.norm_multiply_le w.toWindow f hf 4
    (NonlinearChartRestriction.pullFrom w.toWindow hμ 4 (by norm_num) q)
  have hp := mul_le_mul_of_nonneg_left (NonlinearChartRestriction.norm_pullFrom_le w.toWindow hμ 4 (by norm_num) q)
    (CompactScalarGradient.bound_nonneg (V := MatrixFiber rank) w.toWindow f)
  exact hm.trans (by simpa only [mul_assoc] using hp)

def lowerCoefficient (i j k a c : Fin 4) : Domain → ℝ := fun y => testDerivative (coefficient w i j a c) y k
def principalCoefficient (i j k a c m : Fin 4) : Domain → ℝ :=
  fun y => coefficient w i j a c y*jacobian w y k m

include hSmooth in
theorem lowerCoefficient_continuous (i j k a c : Fin 4) :
    ContinuousOn (lowerCoefficient w i j k a c) w.chart.source :=
  CompactScalarGradient.derivative_continuousOn w.toWindow _ (coefficient_smooth w hSmooth i j a c) k

include hSmooth in
theorem principalCoefficient_continuous (i j k a c m : Fin 4) :
    ContinuousOn (principalCoefficient w i j k a c m) w.chart.source :=
  ((coefficient_smooth w hSmooth i j a c).mul (jacobian_smooth w hSmooth k m)).continuousOn

theorem higher_ae {t : ℝ} (ht : t∈Ioc 0 T) (a c m : Fin 4) : Cfour ht a c m =ᵐ[μ] fun x => CF a c t x m :=
  (ConstructedHigherCovariantCurvatureRegularity.critical_ae O hpositive hr ht a c m).trans
    (ConstructedHigherCovariantCurvatureRegularity.component_ae O hpositive hr a c m t)

def term {t : ℝ} (ht : t∈Ioc 0 T) (i j k a c : Fin 4) : Lp (MatrixFiber rank) 4 w.sourceMeasure :=
  scalarPull w hImage (lowerCoefficient w i j k a c) (lowerCoefficient_continuous w hSmooth i j k a c) (Ffour a c t)+
    ∑ m : Fin 4,scalarPull w hImage (principalCoefficient w i j k a c m)
      (principalCoefficient_continuous w hSmooth i j k a c m) (Cfour ht a c m)

def critical {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4) : Lp (MatrixFiber rank) 4 w.sourceMeasure :=
  ∑ z : Pair,term O hpositive hr w hSmooth hImage ht i j k z.1 z.2

theorem term_ae {t : ℝ} (ht : t∈Ioc 0 T) (i j k a c : Fin 4) :
    term O hpositive hr w hSmooth hImage ht i j k a c =ᵐ[w.sourceMeasure] fun y =>
      lowerCoefficient w i j k a c y • qF a c t (NonlinearChartMeasure.point w.chart y)+
        ∑ m : Fin 4,principalCoefficient w i j k a c m y • CF a c t (NonlinearChartMeasure.point w.chart y) m := by
  have hF := (NonlinearChartRestriction.quasiFrom w.toWindow hμ).ae
    (ConstructedCurvatureGradientFields.critical_ae O hpositive hr a c t)
  have hC := (NonlinearChartRestriction.quasiFrom w.toWindow hμ).ae
    (ae_all_iff.mpr (higher_ae O hpositive hr ht a c))
  filter_upwards [Lp.coeFn_add
      (scalarPull w hImage (lowerCoefficient w i j k a c) (lowerCoefficient_continuous w hSmooth i j k a c) (Ffour a c t))
      (∑ m : Fin 4,scalarPull w hImage (principalCoefficient w i j k a c m)
        (principalCoefficient_continuous w hSmooth i j k a c m) (Cfour ht a c m)),
    scalarPull_ae w hImage (lowerCoefficient w i j k a c) (lowerCoefficient_continuous w hSmooth i j k a c) (Ffour a c t),
    HilbertArrayLp.lp_sum_ae w.sourceMeasure 4 Finset.univ (fun m : Fin 4 =>
      scalarPull w hImage (principalCoefficient w i j k a c m)
        (principalCoefficient_continuous w hSmooth i j k a c m) (Cfour ht a c m)),
    ae_all_iff.mpr (fun m : Fin 4 => scalarPull_ae w hImage (principalCoefficient w i j k a c m)
      (principalCoefficient_continuous w hSmooth i j k a c m) (Cfour ht a c m)),hF,hC] with y ha hl hs hp hf hc
  dsimp only [term]
  rw [ha]
  simp only [Pi.add_apply]
  rw [hl,hs,hf]
  exact congrArg (fun z : MatrixFiber rank => lowerCoefficient w i j k a c y • qF a c t
    (NonlinearChartMeasure.point w.chart y)+z) (Finset.sum_congr rfl fun m _ =>
      (hp m).trans (congrArg (fun v : MatrixFiber rank => principalCoefficient w i j k a c m y • v) (hc m)))

theorem critical_formula {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4) :
    critical O hpositive hr w hSmooth hImage ht i j k =ᵐ[w.sourceMeasure] fun y => ∑ z : Pair,
      (lowerCoefficient w i j k z.1 z.2 y • qF z.1 z.2 t (NonlinearChartMeasure.point w.chart y)+
        ∑ m : Fin 4,principalCoefficient w i j k z.1 z.2 m y • CF z.1 z.2 t (NonlinearChartMeasure.point w.chart y) m) := by
  filter_upwards [HilbertArrayLp.lp_sum_ae w.sourceMeasure 4 Finset.univ
      (fun z : Pair => term O hpositive hr w hSmooth hImage ht i j k z.1 z.2),
    ae_all_iff.mpr (fun z : Pair => term_ae O hpositive hr w hSmooth hImage ht i j k z.1 z.2)] with y hs ht
  exact hs.trans (Finset.sum_congr rfl fun z _ => ht z)

theorem covariant_algebra (L : Domain →L[ℝ] Domain) (a : CoefficientFiber rank)
    (q : Pair → MatrixFiber rank) (E C : Pair → CoefficientFiber rank)
    (f h : Pair → ℝ) (k : Fin 4)
    (hC : ∀ z : Pair,C z=E z+WeakNeumannSolver.coefficientBracket a (q z)) :
    (∑ z : Pair,(h z • q z+f z • NonlinearChartDifferential.action L (E z) k))+
      ⁅NonlinearChartDifferential.action L a k,∑ z : Pair,f z • q z⁆=
      ∑ z : Pair,(h z • q z+∑ m : Fin 4,(f z*(L (EuclideanSpace.single k 1)) m) • C z m) := by
  have hsumR (v : MatrixFiber rank) (q : Pair → MatrixFiber rank) :
      ⁅v,∑ z : Pair,q z⁆ = ∑ z : Pair,⁅v,q z⁆ := by
    simp only [Ring.lie_def,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
  have hsumL (a : Fin 4 → MatrixFiber rank) (v : MatrixFiber rank) :
      ⁅∑ m : Fin 4,a m,v⁆ = ∑ m : Fin 4,⁅a m,v⁆ := by
    simp only [Ring.lie_def,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
  have hsmulL (r : ℝ) (a v : MatrixFiber rank) : ⁅r • a,v⁆ = r • ⁅a,v⁆ := by
    simp only [Ring.lie_def,Reuse.real_smul_mul,Reuse.mul_real_smul,smul_sub]
  have hsmulR (r : ℝ) (a v : MatrixFiber rank) : ⁅a,r • v⁆ = r • ⁅a,v⁆ := by
    simp only [Ring.lie_def,Reuse.real_smul_mul,Reuse.mul_real_smul,smul_sub]
  simp only [NonlinearChartDifferential.action_apply,hsumR,hsmulR,hsumL,hsmulL,
    Finset.smul_sum,smul_smul,hC,PiLp.add_apply,WeakNeumannSolver.coefficientBracket_apply,
    smul_add,Finset.sum_add_distrib]
  abel

theorem critical_ae {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4) :
    critical O hpositive hr w hSmooth hImage ht i j k =ᵐ[w.sourceMeasure]
      fun y => ConstructedCurvatureChartCovariant.covariant O hpositive hr w hSmooth hImage t i j y k := by
  have hC0 (a c : Fin 4) : CF a c t =ᵐ[μ] fun x => DF a c t x+
      WeakNeumannSolver.coefficientBracket ((P (projIcc 0 T hT.le t)).connection.two x) (qF a c t x) := by
    filter_upwards [ConstructedCurvatureGradientFields.covariant_ae O hpositive hr ht a c] with x hx
    simpa only [ConstructedCurvatureGradientFields.value_at O ht] using hx
  have hC := (NonlinearChartRestriction.quasiFrom w.toWindow hμ).ae
    (ae_all_iff.mpr (fun a : Fin 4 => ae_all_iff.mpr (hC0 a)))
  filter_upwards [critical_formula O hpositive hr w hSmooth hImage ht i j k,
    ConstructedCurvatureChartCovariant.covariant_ae O hpositive hr w hSmooth hImage t i j,
    SmoothChartTwoFormH1.derivatives_ae w hSmooth hImage (ConstructedCompactCurvatureHodge.values O t)
      (ConstructedCompactCurvatureHodge.gradients O hpositive hr t) i j,
    SmoothChartTwoFormH1.values_ae w hSmooth hImage 2 (by norm_num) (ConstructedCompactCurvatureHodge.values O t) i j,
    ChartSobolevGauge.oneFormL_ae w.toWindow hImage (P (projIcc 0 T hT.le t)).connection.two,hC] with y hc hcov hd hf ha hsrc
  have hsrc' : ∀ z : Pair,CF z.1 z.2 t (NonlinearChartMeasure.point w.chart y)=
      DF z.1 z.2 t (NonlinearChartMeasure.point w.chart y)+WeakNeumannSolver.coefficientBracket
        ((P (projIcc 0 T hT.le t)).connection.two (NonlinearChartMeasure.point w.chart y))
        (qF z.1 z.2 t (NonlinearChartMeasure.point w.chart y)) := fun z => hsrc z.1 z.2
  have halg := covariant_algebra (fderiv ℝ w.chart y)
    ((P (projIcc 0 T hT.le t)).connection.two (NonlinearChartMeasure.point w.chart y))
    (fun z : Pair => qF z.1 z.2 t (NonlinearChartMeasure.point w.chart y))
    (fun z : Pair => DF z.1 z.2 t (NonlinearChartMeasure.point w.chart y))
    (fun z : Pair => CF z.1 z.2 t (NonlinearChartMeasure.point w.chart y))
    (fun z : Pair => coefficient w i j z.1 z.2 y) (fun z : Pair => lowerCoefficient w i j k z.1 z.2 y) k hsrc'
  rw [hc,hcov]
  change _=(ConstructedCurvatureSmoothChart.gradient O hpositive hr w hSmooth hImage t i j y) k+
    ⁅ConstructedCurvatureChartCovariant.connectionTwo O w hImage t y k,
      ConstructedCurvatureSmoothChart.value O w hSmooth hImage t i j y⁆
  change ConstructedCurvatureSmoothChart.gradient O hpositive hr w hSmooth hImage t i j y=_ at hd
  change ConstructedCurvatureSmoothChart.value O w hSmooth hImage t i j y=_ at hf
  change ConstructedCurvatureChartCovariant.connectionTwo O w hImage t y=_ at ha
  rw [hd,hf,ha]
  exact halg.symm

theorem critical_explicit {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4) :
    critical O hpositive hr w hSmooth hImage ht i j k =ᵐ[w.sourceMeasure] fun y => ∑ z : Pair,
      ((hessian w y i k z.1*jacobian w y j z.2+jacobian w y i z.1*hessian w y j k z.2) •
        qF z.1 z.2 t (NonlinearChartMeasure.point w.chart y)+
      ∑ m : Fin 4,(jacobian w y i z.1*jacobian w y j z.2*jacobian w y k m) •
        CF z.1 z.2 t (NonlinearChartMeasure.point w.chart y) m) := by
  filter_upwards [critical_formula O hpositive hr w hSmooth hImage ht i j k,
    ae_restrict_mem w.open_patch.measurableSet] with y hc hy
  rw [hc]
  apply Finset.sum_congr rfl
  intro z _
  rw [show lowerCoefficient w i j k z.1 z.2 y=
    hessian w y i k z.1*jacobian w y j z.2+jacobian w y i z.1*hessian w y j k z.2 from
    coefficient_derivative w hSmooth (w.patch_source hy) i j z.1 z.2 k]
  rfl

def scalarBound (f : Domain → ℝ) : ℝ :=
  CompactScalarGradient.bound (V := MatrixFiber rank) w.toWindow f*NonlinearChartLp.pullBound w.toWindow 4

theorem norm_critical_le {t : ℝ} (ht : t∈Ioc 0 T) (i j k : Fin 4) :
    ‖critical O hpositive hr w hSmooth hImage ht i j k‖≤∑ z : Pair,
      (scalarBound (rank := rank) w (lowerCoefficient w i j k z.1 z.2)*‖Ffour z.1 z.2 t‖+
        ∑ m : Fin 4,scalarBound (rank := rank) w (principalCoefficient w i j k z.1 z.2 m)*‖Cfour ht z.1 z.2 m‖) := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro z _
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact norm_scalarPull_le w hImage _ _ _
  · apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum (fun m _ => norm_scalarPull_le w hImage _ _ _)

end
end YangMillsUniqueness.ConstructedHigherCurvatureChartCritical
