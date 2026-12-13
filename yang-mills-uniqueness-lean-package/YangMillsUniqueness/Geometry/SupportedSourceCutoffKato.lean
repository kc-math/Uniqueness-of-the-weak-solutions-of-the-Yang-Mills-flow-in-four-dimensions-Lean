import YangMillsUniqueness.Spatial.CovariantKatoSobolev
import YangMillsUniqueness.Geometry.MetricSourceCurvatureReactionEstimate

/-! The same compact source cutoff is a genuine global smooth field. Its
actual gauge-covariant first derivatives define native L2 classes, and the
Kato estimate applies with proper Lie skewness only on the source patch.
No norm or smallness of the source connection is assumed. -/
namespace YangMillsUniqueness.Spatial.SupportedSourceCutoffKato
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment CovariantKatoSobolev
open scoped Topology ENNReal NNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain}

def field (φ : Domain → ℝ) (P : Domain → CoefficientFiber rank) : Domain → CoefficientFiber rank :=
  fun x => φ x • P x

theorem field_support (φ : Domain → ℝ) (P : Domain → CoefficientFiber rank) :
    tsupport (field φ P) ⊆ tsupport φ := tsupport_smul_subset_left φ P

theorem field_compact (φ : Domain → ℝ) (hc : HasCompactSupport φ)
    (P : Domain → CoefficientFiber rank) : HasCompactSupport (field φ P) := hc.smul_right

theorem field_smooth (hU : IsOpen U) (φ : Domain → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hs : tsupport φ ⊆ U) (P : Domain → CoefficientFiber rank) (hP : ContDiffOn ℝ 1 P U) :
    ContDiff ℝ 1 (field φ P) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hφ.contDiffAt.smul ((hP x hx).contDiffAt (hU.mem_nhds hx))
  · have hn : x ∉ tsupport φ := fun h => hx (hs h)
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hn] with y hy
    rw [field, image_eq_zero_of_notMem_tsupport hy, zero_smul]

variable (hU : IsOpen U) (B : MatrixConnection rank)
  (hB : ∀ n, ContDiffOn ℝ 1 (fun x => B x n) U)
  (φ : Domain → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
  (hs : tsupport φ ⊆ U) (P : Domain → CoefficientFiber rank) (hP : ContDiffOn ℝ 1 P U)

include hU hB hφ hs hP in
theorem rows_continuous : Continuous (coefficientRows B (field φ P)) := by
  have hX := field_smooth hU φ hφ hs P hP
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · apply (PiLp.continuous_toLp 2 _).continuousAt.comp
    apply continuousAt_pi.mpr
    intro n
    apply ((hX.continuous_fderiv (by simp)).continuousAt.clm_apply continuousAt_const).add
    apply (PiLp.continuous_toLp 2 _).continuousAt.comp
    apply continuousAt_pi.mpr
    intro j
    have hb := ((hB n x hx).contDiffAt (hU.mem_nhds hx)).continuousAt
    have hp : ContinuousAt (fun y => field φ P y j) x :=
      (PiLp.continuous_apply 2 (fun _ : Fin 4 => MatrixFiber rank) j).continuousAt.comp hX.continuous.continuousAt
    exact (hb.mul hp).sub (hp.mul hb)
  · have hn : x ∉ tsupport (field φ P) := fun h => hx (hs (field_support φ P h))
    apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport (field φ P)).isOpen_compl.mem_nhds hn] with y hy
    exact coefficientRows_zero_off B (field φ P) hy

include hU hB hφ hc hs hP in
theorem rows_memLp : MemLp (coefficientRows B (field φ P)) 2 volume :=
  (rows_continuous hU B hB φ hφ hs P hP).memLp_of_hasCompactSupport
    (rows_compact (field φ P) (field_compact φ hc P)
      (fun x n => mapCoefficientsCLM (Reuse.realCommutator (B x n))))

def rowsClass (W : Set Domain) : Lp (PiLp 2 (fun _ : Fin 4 => CoefficientFiber rank)) 2 (domainMeasure W) :=
  ((rows_memLp hU B hB φ hφ hc hs P hP).restrict W).toLp (coefficientRows B (field φ P))

theorem rowsClass_ae (W : Set Domain) : rowsClass hU B hB φ hφ hc hs P hP W =ᵐ[domainMeasure W]
    coefficientRows B (field φ P) := MemLp.coeFn_toLp _

def rowDensity (x : Domain) : ℝ := ∑ n : Fin 4, ∑ i : Fin 4,
  ‖CoordinateCovariant.derivative B (fun y => φ y • P y i) x n‖ ^ 2

theorem rowsClass_components (W : Set Domain) :
    ∀ᵐ x ∂domainMeasure W, ∀ n i, rowsClass hU B hB φ hφ hc hs P hP W x n i =
      CoordinateCovariant.derivative B (fun y => φ y • P y i) x n := by
  filter_upwards [rowsClass_ae hU B hB φ hφ hc hs P hP W] with x hx
  intro n i
  rw [hx, coefficientRows_apply B (field φ P) (field_smooth hU φ hφ hs P hP)]
  rfl

theorem rowsClass_norm_sq_ae (W : Set Domain) :
    (fun x => ‖rowsClass hU B hB φ hφ hc hs P hP W x‖ ^ 2) =ᵐ[domainMeasure W] rowDensity B φ P := by
  filter_upwards [rowsClass_components hU B hB φ hφ hc hs P hP W] with x hx
  simp only [PiLp.norm_sq_eq_of_L2, rowDensity, hx]

include hU hB hφ hc hs hP in
theorem rowDensity_integrable (W : Set Domain) : Integrable (rowDensity B φ P) (domainMeasure W) := by
  have hi : Integrable (fun x => ‖rowsClass hU B hB φ hφ hc hs P hP W x‖ ^ 2) (domainMeasure W) := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ)
      (rowsClass hU B hB φ hφ hc hs P hP W) (rowsClass hU B hB φ hφ hc hs P hP W)
  exact hi.congr (rowsClass_norm_sq_ae hU B hB φ hφ hc hs P hP W)

theorem norm_rowsClass_sq (W : Set Domain) :
    ‖rowsClass hU B hB φ hφ hc hs P hP W‖ ^ 2 = ∫ x, rowDensity B φ P x ∂domainMeasure W := by
  rw [HilbertArrayLp.norm_sq_eq_integral]
  exact integral_congr_ae (rowsClass_norm_sq_ae hU B hB φ hφ hc hs P hP W)

include hU hB hφ hc hs hP in
theorem norm_le (G : ClosedMatrixGroup rank) (hLie : ∀ x ∈ U, ∀ n, B x n ∈ G.lie)
    (W : Set Domain) (hW : tsupport φ ⊆ W)
    (Xq : Lp (CoefficientFiber rank) 4 (domainMeasure W))
    (hXq : Xq =ᵐ[domainMeasure W] field φ P) :
    ‖Xq‖ ≤ (scalarConstant : ℝ) * ‖rowsClass hU B hB φ hφ hc hs P hP W‖ :=
  norm_local_class_le_covariant U W B (fun x hx n => G.lie_skew (hLie x hx n))
    (field φ P) (field_smooth hU φ hφ hs P hP) (field_compact φ hc P)
    ((field_support φ P).trans hs) ((field_support φ P).trans hW)
    Xq (rowsClass hU B hB φ hφ hc hs P hP W) hXq (rowsClass_ae hU B hB φ hφ hc hs P hP W)

include hU hB hφ hc hs hP in
theorem norm_sq_le (G : ClosedMatrixGroup rank) (hLie : ∀ x ∈ U, ∀ n, B x n ∈ G.lie)
    (W : Set Domain) (hW : tsupport φ ⊆ W)
    (Xq : Lp (CoefficientFiber rank) 4 (domainMeasure W))
    (hXq : Xq =ᵐ[domainMeasure W] field φ P) :
    ‖Xq‖ ^ 2 ≤ (scalarConstant : ℝ) ^ 2 * (∫ x, rowDensity B φ P x ∂domainMeasure W) := by
  have h := pow_le_pow_left₀ (norm_nonneg Xq)
    (norm_le hU B hB φ hφ hc hs P hP G hLie W hW Xq hXq) 2
  simpa only [mul_pow, norm_rowsClass_sq] using h

end
end YangMillsUniqueness.Spatial.SupportedSourceCutoffKato


namespace YangMillsUniqueness.Geometry.ActualSourceCutoffKato
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {T : ℝ}
  {V : Set Domain} (hV : IsOpen V) (hKV : (CompactBundleCover.patches i).K ⊆ V)
  (B : ℝ → MatrixConnection rank)
  (hB : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × Domain => B z.1 z.2 j) (Ioo 0 T ×ˢ V))
local notation "s" => CompactBundleCover.patches i
def rawVelocity (t : ℝ) (x : Domain) : CoefficientFiber rank :=
  WithLp.toLp 2 (JointSmoothCurvatureTimeVariation.velocity B t x)
local notation "P" => rawVelocity B

include hV hB in
omit [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem rawVelocity_eq {t : ℝ} (ht : t ∈ Ioo 0 T) {x : Domain} (hx : x ∈ V) :
    rawVelocity B t x = JointSmoothSourceVelocity.velocityField B t x :=
  PiLp.ext (fun j => (JointSmoothMetricVelocityEnergy.velocityField_component_eq hV B hB ht hx j).symm)

include hV hKV hB in
omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem velocity_smooth {t : ℝ} (ht : t ∈ Ioo 0 T) : ContDiffOn ℝ 1 (P t) (s).U := by
  intro x hx
  have hd := (JointSmoothMetricVelocityEnergy.velocityField_contDiffAt hV B hB ht
    (hKV ((s).patch_compact hx))).comp x
    (show ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Domain => (t,y)) x from
      (contDiff_const.prodMk contDiff_id).contDiffAt)
  have he : (fun y => rawVelocity B t y) =ᶠ[𝓝 x] JointSmoothSourceVelocity.velocityField B t := by
    filter_upwards [(s).open_patch.mem_nhds hx] with y hy
    exact rawVelocity_eq hV B hB ht (hKV ((s).patch_compact hy))
  exact ((hd.of_le (by simp)).congr_of_eventuallyEq he).contDiffWithinAt

include hKV hB in
omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem connection_smooth {t : ℝ} (ht : t ∈ Ioo 0 T) (n : Fin 4) :
    ContDiffOn ℝ 1 (fun x => B t x n) (s).U :=
  ((JointSmoothSourceVelocity.spatial_smooth B hB ht n).of_le (by simp)).mono
    ((s).patch_compact.trans hKV)

variable (φ : Domain → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
  (hs : tsupport φ ⊆ (CompactBundleCover.patches i).U)

def rowsClass {t : ℝ} (ht : t ∈ Ioo 0 T) (W : Set Domain) :
    Lp (PiLp 2 (fun _ : Fin 4 => CoefficientFiber rank)) 2 (domainMeasure W) :=
  SupportedSourceCutoffKato.rowsClass (s).open_patch (B t) (connection_smooth G c i hKV B hB ht)
    φ hφ hc hs (P t) (velocity_smooth G c i hV hKV B hB ht) W

variable (hLie : ∀ t ∈ Ioo 0 T, ∀ x ∈ (CompactBundleCover.patches i).U, ∀ n, B t x n ∈ G.lie)
  {W : Set Domain} (hW : IsOpen W) (hWU : W ⊆ (CompactBundleCover.patches i).U)
  (hφW : tsupport φ ⊆ W)
local notation "Xw" => fun (t : ℝ) (ht : t ∈ Ioo 0 T) => MetricPatchSubdomain.mapLp (s) hW hWU 4
  (ActualSourceCurvatureReaction.cutoffFour G c i hV hKV B hB φ hφ.continuous ht)

include hW hWU hφW hLie hc hs in
omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem norm_actual_cutoff_le {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ‖Xw t ht‖ ≤ (CovariantKatoSobolev.scalarConstant : ℝ) *
      ‖rowsClass G c i hV hKV B hB φ hφ hc hs ht W‖ := by
  have hn := (MetricPatchSubdomain.mapLp_ae (s) hW hWU 4
    (ActualSourceCurvatureReaction.cutoffFour G c i hV hKV B hB φ hφ.continuous ht)).trans
    (ae_restrict_of_ae_restrict_of_subset hWU
      (ActualSourceCurvatureReaction.cutoffFour_ae G c i hV hKV B hB φ hφ.continuous ht))
  have hx : Xw t ht =ᵐ[domainMeasure W] SupportedSourceCutoffKato.field φ (P t) := by
    filter_upwards [hn, ae_restrict_mem hW.measurableSet] with x hxx hx
    rw [hxx]
    exact congrArg (fun v => φ x • v) (rawVelocity_eq hV B hB ht (hKV ((s).patch_compact (hWU hx)))) |>.symm
  exact SupportedSourceCutoffKato.norm_le (s).open_patch (B t) (connection_smooth G c i hKV B hB ht)
    φ hφ hc hs (P t) (velocity_smooth G c i hV hKV B hB ht) G (hLie t ht) W hφW (Xw t ht) hx

include hW hWU hφW hLie hc hs in
omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem norm_actual_cutoff_sq_le {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ‖Xw t ht‖ ^ 2 ≤ (CovariantKatoSobolev.scalarConstant : ℝ) ^ 2 *
      (∫ x, (∑ n : Fin 4, ∑ j : Fin 4,
        ‖CoordinateCovariant.derivative (B t)
          (fun y => φ y • JointSmoothCurvatureTimeVariation.velocity B t y j) x n‖ ^ 2) ∂domainMeasure W) := by
  have hn := (MetricPatchSubdomain.mapLp_ae (s) hW hWU 4
    (ActualSourceCurvatureReaction.cutoffFour G c i hV hKV B hB φ hφ.continuous ht)).trans
    (ae_restrict_of_ae_restrict_of_subset hWU
      (ActualSourceCurvatureReaction.cutoffFour_ae G c i hV hKV B hB φ hφ.continuous ht))
  have hx : Xw t ht =ᵐ[domainMeasure W] SupportedSourceCutoffKato.field φ (P t) := by
    filter_upwards [hn, ae_restrict_mem hW.measurableSet] with x hxx hx
    rw [hxx]
    exact congrArg (fun v => φ x • v) (rawVelocity_eq hV B hB ht (hKV ((s).patch_compact (hWU hx)))) |>.symm
  simpa only [SupportedSourceCutoffKato.rowDensity, rawVelocity, PiLp.toLp_apply] using
    SupportedSourceCutoffKato.norm_sq_le (s).open_patch (B t) (connection_smooth G c i hKV B hB ht)
      φ hφ hc hs (P t) (velocity_smooth G c i hV hKV B hB ht) G (hLie t ht) W hφW (Xw t ht) hx

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem norm_actual_rows_sq {t : ℝ} (ht : t ∈ Ioo 0 T) (W : Set Domain) :
    ‖rowsClass G c i hV hKV B hB φ hφ hc hs ht W‖ ^ 2 =
      ∫ x, (∑ n : Fin 4, ∑ j : Fin 4,
        ‖CoordinateCovariant.derivative (B t)
          (fun y => φ y • JointSmoothCurvatureTimeVariation.velocity B t y j) x n‖ ^ 2) ∂domainMeasure W := by
  simpa only [rowsClass,SupportedSourceCutoffKato.rowDensity, rawVelocity, PiLp.toLp_apply] using
    SupportedSourceCutoffKato.norm_rowsClass_sq (s).open_patch (B t) (connection_smooth G c i hKV B hB ht)
      φ hφ hc hs (P t) (velocity_smooth G c i hV hKV B hB ht) W

include hV hKV hB hφ hc hs in
omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem actual_rowDensity_integrable {t : ℝ} (ht : t ∈ Ioo 0 T) (W : Set Domain) :
    Integrable (fun x => ∑ n : Fin 4, ∑ j : Fin 4,
      ‖CoordinateCovariant.derivative (B t)
        (fun y => φ y • JointSmoothCurvatureTimeVariation.velocity B t y j) x n‖ ^ 2) (domainMeasure W) := by
  have h := SupportedSourceCutoffKato.rowDensity_integrable (s).open_patch (B t)
    (connection_smooth G c i hKV B hB ht) φ hφ hc hs (P t)
    (velocity_smooth G c i hV hKV B hB ht) W
  change Integrable (fun x => ∑ n : Fin 4,∑ j : Fin 4,
    ‖CoordinateCovariant.derivative (B t) (fun y => φ y • rawVelocity B t y j) x n‖^2)
    (domainMeasure W) at h
  simpa only [rawVelocity,PiLp.toLp_apply] using h

end
end YangMillsUniqueness.Geometry.ActualSourceCutoffKato
