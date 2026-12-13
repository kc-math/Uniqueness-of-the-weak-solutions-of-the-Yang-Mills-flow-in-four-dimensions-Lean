import YangMillsUniqueness.Spatial.CovariantSquaredNormGNS
import YangMillsUniqueness.Geometry.MetricSourceCurvatureReactionEstimate

/-! Genuine same-field curvature cutoff GN interpolation in the ordered
TensorFiber norm. The exact gauge-coordinate derivative rows retain the
cutoff derivative; Christoffel conversion is separate. -/
namespace YangMillsUniqueness.Spatial.SupportedCurvatureCutoffGNS
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment HilbertCurvature CovariantKatoSobolev CovariantSquaredNormGNS
open scoped Topology ENNReal NNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞)≤4) := ⟨by norm_num⟩
variable {rank : ℕ}

def tensorAction (a : MatrixFiber rank) (F : TensorFiber rank) : TensorFiber rank :=
  WithLp.toLp 2 (fun i : Fin 4 => WithLp.toLp 2 (fun j : Fin 4 => ⁅a,F i j⁆))

theorem norm_tensorAction_le (a : MatrixFiber rank) (F : TensorFiber rank) :
    ‖tensorAction a F‖≤2*‖a‖*‖F‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [tensorAction,PiLp.norm_sq_eq_of_L2,PiLp.toLp_apply,mul_pow,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (Reuse.LpCommutator.norm_commutator_le a (F i j)) 2

private def tensorActionLinear : MatrixFiber rank →ₗ[ℝ] TensorFiber rank →ₗ[ℝ] TensorFiber rank :=
  LinearMap.mk₂ ℝ tensorAction
    (by intro a b F; ext i j
        simp only [tensorAction,PiLp.toLp_apply,PiLp.add_apply,Ring.lie_def,add_mul,mul_add]
        abel)
    (by intro r a F; ext i j
        simp only [tensorAction,PiLp.toLp_apply,PiLp.smul_apply,Ring.lie_def,
          Reuse.real_smul_mul,Reuse.mul_real_smul,smul_sub])
    (by intro a F H; ext i j
        simp only [tensorAction,PiLp.toLp_apply,PiLp.add_apply,Ring.lie_def,add_mul,mul_add]
        abel)
    (by intro r a F; ext i j
        simp only [tensorAction,PiLp.toLp_apply,PiLp.smul_apply,Ring.lie_def,
          Reuse.real_smul_mul,Reuse.mul_real_smul,smul_sub])

def tensorActionBilin : MatrixFiber rank →L[ℝ] TensorFiber rank →L[ℝ] TensorFiber rank :=
  tensorActionLinear.mkContinuous₂ 2 norm_tensorAction_le

@[simp] theorem tensorActionBilin_apply (a : MatrixFiber rank) (F : TensorFiber rank) (i j : Fin 4) :
    tensorActionBilin a F i j=⁅a,F i j⁆ := rfl

theorem inner_tensorAction_self (a : MatrixFiber rank) (ha : MatrixFiber.transpose a = -a)
    (F : TensorFiber rank) : inner ℝ F (tensorActionBilin a F)=0 := by
  simp only [PiLp.inner_apply,tensorActionBilin_apply,inner_commutator_self a _ ha,Finset.sum_const_zero]

def tensorRows (A : MatrixConnection rank) (X : Domain → TensorFiber rank) :
    Domain → PiLp 2 (fun _ : Fin 4 => TensorFiber rank) :=
  rows X (fun x n => tensorActionBilin (A x n))

def tensorProjection (i j : Fin 4) : TensorFiber rank →L[ℝ] MatrixFiber rank :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j).comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i)

theorem tensorRows_apply (A : MatrixConnection rank) (X : Domain → TensorFiber rank)
    (hX : ContDiff ℝ 1 X) (x : Domain) (n i j : Fin 4) :
    tensorRows A X x n i j=CoordinateCovariant.derivative A (fun y => X y i j) x n := by
  have hd := ((tensorProjection (rank := rank) i j).hasFDerivAt.comp x
    (hX.differentiable (by simp) x).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => X y i j) x = _ at hd
  rw [CoordinateCovariant.derivative,hd]
  rfl

def field (ψ : Domain → ℝ) (F : Domain → TensorFiber rank) : Domain → TensorFiber rank :=
  fun x => ψ x • F x

theorem field_support (ψ : Domain → ℝ) (F : Domain → TensorFiber rank) :
    tsupport (field ψ F)⊆tsupport ψ := tsupport_smul_subset_left ψ F

theorem field_compact (ψ : Domain → ℝ) (hc : HasCompactSupport ψ) (F : Domain → TensorFiber rank) :
    HasCompactSupport (field ψ F) := hc.smul_right

theorem field_smooth {U : Set Domain} (hU : IsOpen U) (ψ : Domain → ℝ)
    (hψ : ContDiff ℝ 1 ψ) (hs : tsupport ψ⊆U) (F : Domain → TensorFiber rank)
    (hF : ContDiffOn ℝ 1 F U) : ContDiff ℝ 1 (field ψ F) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x∈U
  · exact hψ.contDiffAt.smul ((hF x hx).contDiffAt (hU.mem_nhds hx))
  · have hn : x∉tsupport ψ := fun h => hx (hs h)
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hn] with y hy
    rw [field,image_eq_zero_of_notMem_tsupport hy,zero_smul]

variable {U : Set Domain} (hU : IsOpen U) (A : MatrixConnection rank)
  (hA : ∀ n,ContinuousOn (fun x => A x n) U)
  (ψ : Domain → ℝ) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
  (hs : tsupport ψ⊆U) (F : Domain → TensorFiber rank) (hF : ContDiffOn ℝ 1 F U)

include hA in
theorem action_continuous (n : Fin 4) : ContinuousOn (fun x => tensorActionBilin (A x n)) U :=
  tensorActionBilin.continuous.comp_continuousOn (hA n)

include hU hA hψ hc hs hF in
theorem rows_memLp : MemLp (tensorRows A (field ψ F)) 4 (volume : Measure Domain) :=
  rows_memLp_four_on hU (field ψ F) (field_smooth hU ψ hψ hs F hF) (field_compact ψ hc F)
    (fun x n => tensorActionBilin (A x n)) (action_continuous A hA)
    ((field_support ψ F).trans hs)

def rowsFour (W : Set Domain) : Lp (PiLp 2 (fun _ : Fin 4 => TensorFiber rank)) 4 (domainMeasure W) :=
  ((rows_memLp hU A hA ψ hψ hc hs F hF).restrict W).toLp (tensorRows A (field ψ F))

theorem rowsFour_ae (W : Set Domain) : rowsFour hU A hA ψ hψ hc hs F hF W =ᵐ[domainMeasure W]
    tensorRows A (field ψ F) := MemLp.coeFn_toLp _

def cutoffTwo (W : Set Domain) : Lp (TensorFiber rank) 2 (domainMeasure W) :=
  (((field_smooth hU ψ hψ hs F hF).continuous.memLp_of_hasCompactSupport (field_compact ψ hc F)).restrict W).toLp (field ψ F)

def cutoffFour (W : Set Domain) : Lp (TensorFiber rank) 4 (domainMeasure W) :=
  (((field_smooth hU ψ hψ hs F hF).continuous.memLp_of_hasCompactSupport (field_compact ψ hc F)).restrict W).toLp (field ψ F)

theorem cutoffTwo_ae (W : Set Domain) : cutoffTwo hU ψ hψ hc hs F hF W =ᵐ[domainMeasure W] field ψ F :=
  MemLp.coeFn_toLp _

theorem cutoffFour_ae (W : Set Domain) : cutoffFour hU ψ hψ hc hs F hF W =ᵐ[domainMeasure W] field ψ F :=
  MemLp.coeFn_toLp _

include hU hψ hc hs hF in
theorem norm_cutoffTwo_le (W : Set Domain) (Fq : Lp (TensorFiber rank) 2 (domainMeasure W))
    (hFq : Fq =ᵐ[domainMeasure W] F) (hψb : ∀ x∈W,abs (ψ x)≤1) (hW : MeasurableSet W) :
    ‖cutoffTwo hU ψ hψ hc hs F hF W‖≤‖Fq‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cutoffTwo_ae hU ψ hψ hc hs F hF W,hFq,ae_restrict_mem hW] with x hx hf hw
  rw [hx,hf,field,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (hψb x hw) (norm_nonneg _)).trans_eq (one_mul _)

include hU hA hψ hc hs hF in
theorem norm_cutoffFour_sq_le (G : ClosedMatrixGroup rank) (hLie : ∀ x∈U,∀ n,A x n∈G.lie)
    (W : Set Domain) (hW : MeasurableSet W) (hψW : tsupport ψ⊆W) (hψb : ∀ x∈W,abs (ψ x)≤1)
    (Fq : Lp (TensorFiber rank) 2 (domainMeasure W)) (hFq : Fq =ᵐ[domainMeasure W] F) :
    ‖cutoffFour hU ψ hψ hc hs F hF W‖^2≤(interpolationConstant : ℝ)*‖Fq‖*
      ‖rowsFour hU A hA ψ hψ hc hs F hF W‖ := by
  have h := norm_local_class_four_sq_le hU (field ψ F) (field_smooth hU ψ hψ hs F hF)
    (field_compact ψ hc F) (fun x n => tensorActionBilin (A x n)) (action_continuous A hA)
    (fun x hx n v => inner_tensorAction_self _ (G.lie_skew (hLie x hx n)) v)
    ((field_support ψ F).trans hs) ((field_support ψ F).trans hψW)
    (cutoffTwo hU ψ hψ hc hs F hF W) (cutoffFour hU ψ hψ hc hs F hF W)
    (rowsFour hU A hA ψ hψ hc hs F hF W) (cutoffTwo_ae hU ψ hψ hc hs F hF W)
    (cutoffFour_ae hU ψ hψ hc hs F hF W) (rowsFour_ae hU A hA ψ hψ hc hs F hF W)
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (norm_cutoffTwo_le hU ψ hψ hc hs F hF W Fq hFq hψb hW) (by positivity)) (norm_nonneg _))

include hU hA hψ hc hs hF in
theorem norm_cutoffFour_four_le (G : ClosedMatrixGroup rank) (hLie : ∀ x∈U,∀ n,A x n∈G.lie)
    (W : Set Domain) (hW : MeasurableSet W) (hψW : tsupport ψ⊆W) (hψb : ∀ x∈W,abs (ψ x)≤1)
    (Fq : Lp (TensorFiber rank) 2 (domainMeasure W)) (hFq : Fq =ᵐ[domainMeasure W] F) :
    ‖cutoffFour hU ψ hψ hc hs F hF W‖^4≤(interpolationConstant : ℝ)^2*‖Fq‖^2*
      ‖rowsFour hU A hA ψ hψ hc hs F hF W‖^2 := by
  have h := pow_le_pow_left₀ (sq_nonneg _) (norm_cutoffFour_sq_le hU A hA ψ hψ hc hs F hF G hLie W hW hψW hψb Fq hFq) 2
  convert h using 1 <;> ring

end
end YangMillsUniqueness.Spatial.SupportedCurvatureCutoffGNS

namespace YangMillsUniqueness.Spatial.SupportedCurvatureCutoffGNS
noncomputable section
open MeasureTheory Geometry Set Filter Gauge
open WeakCoulombAlignment HilbertCurvature
open scoped Topology ContDiff
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {T : ℝ} {V : Set Domain} (hV : IsOpen V) (B : ℝ → MatrixConnection rank)
  (hB : ∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain => B z.1 z.2 j) (Ioo 0 T×ˢV))

include hV hB in
theorem source_curvature_smooth {t : ℝ} (ht : t∈Ioo 0 T) :
    ContDiffOn ℝ 1 (SmoothConnectionGauge.curvatureField (B t)) V := by
  intro x hx
  have hi (i j : Fin 4) : ContDiffAt ℝ 1 (fun y => CoordinateCurvature.curvature (B t) y i j) x := by
    have h := ((JointSmoothCurvatureTimeVariation.joint_curvature_on B (isOpen_Ioo.prod hV) hB i j).contDiffAt
      ((isOpen_Ioo.prod hV).mem_nhds (show (t,x)∈Ioo 0 T×ˢV from ⟨ht,hx⟩))).comp x
      (show ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Domain => (t,y)) x from
        (contDiff_const.prodMk contDiff_id).contDiffAt)
    exact h.of_le (by simp)
  have hc (i : Fin 4) : ContDiffAt ℝ 1 (fun y => WithLp.toLp 2 (fun j =>
      CoordinateCurvature.curvature (B t) y i j)) x :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => MatrixFiber rank)).symm.contDiff.contDiffAt.comp x
      ((contDiffAt_pi (F' := fun _ : Fin 4 => MatrixFiber rank)
        (Φ := fun y : Domain => fun j : Fin 4 => CoordinateCurvature.curvature (B t) y i j)).mpr (hi i))
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => CoefficientFiber rank)).symm.contDiff.contDiffAt.comp x
    ((contDiffAt_pi (F' := fun _ : Fin 4 => CoefficientFiber rank)
      (Φ := fun y : Domain => fun i : Fin 4 => WithLp.toLp 2 (fun j : Fin 4 => CoordinateCurvature.curvature (B t) y i j))).mpr hc)).contDiffWithinAt

end
end YangMillsUniqueness.Spatial.SupportedCurvatureCutoffGNS

namespace YangMillsUniqueness.Geometry.ActualSourceCurvatureGNS
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞)≤4) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {T : ℝ}
  {V : Set Domain} (hV : IsOpen V) (hKV : (CompactBundleCover.patches i).K⊆V)
  (B : ℝ → MatrixConnection rank)
  (hB : ∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain => B z.1 z.2 j) (Ioo 0 T×ˢV))
local notation "s" => CompactBundleCover.patches i
local notation "F" => fun t => SmoothConnectionGauge.curvatureField (B t)

include hV hKV hB in
omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem curvature_smooth {t : ℝ} (ht : t∈Ioo 0 T) : ContDiffOn ℝ 1 (F t) (s).U :=
  (SupportedCurvatureCutoffGNS.source_curvature_smooth hV B hB ht).mono ((s).patch_compact.trans hKV)

include hKV hB in
omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem connection_continuous {t : ℝ} (ht : t∈Ioo 0 T) (n : Fin 4) :
    ContinuousOn (fun x => B t x n) (s).U :=
  (JointSmoothSourceVelocity.spatial_smooth B hB ht n).continuousOn.mono ((s).patch_compact.trans hKV)

variable (ψ : Domain → ℝ) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
  (hs : tsupport ψ⊆(CompactBundleCover.patches i).U)

def cutoffFour {t : ℝ} (ht : t∈Ioo 0 T) (W : Set Domain) : Lp (TensorFiber rank) 4 (domainMeasure W) :=
  SupportedCurvatureCutoffGNS.cutoffFour (s).open_patch ψ hψ hc hs (F t)
    (curvature_smooth G c i hV hKV B hB ht) W

def rowsFour {t : ℝ} (ht : t∈Ioo 0 T) (W : Set Domain) :
    Lp (PiLp 2 (fun _ : Fin 4 => TensorFiber rank)) 4 (domainMeasure W) :=
  SupportedCurvatureCutoffGNS.rowsFour (s).open_patch (B t) (connection_continuous G c i hKV B hB ht)
    ψ hψ hc hs (F t) (curvature_smooth G c i hV hKV B hB ht) W

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem cutoffFour_ae {t : ℝ} (ht : t∈Ioo 0 T) (W : Set Domain) :
    cutoffFour G c i hV hKV B hB ψ hψ hc hs ht W =ᵐ[domainMeasure W]
      fun x => ψ x • F t x :=
  SupportedCurvatureCutoffGNS.cutoffFour_ae (s).open_patch ψ hψ hc hs (F t)
    (curvature_smooth G c i hV hKV B hB ht) W

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem rowsFour_ae {t : ℝ} (ht : t∈Ioo 0 T) (W : Set Domain) :
    rowsFour G c i hV hKV B hB ψ hψ hc hs ht W =ᵐ[domainMeasure W]
      SupportedCurvatureCutoffGNS.tensorRows (B t) (SupportedCurvatureCutoffGNS.field ψ (F t)) :=
  SupportedCurvatureCutoffGNS.rowsFour_ae (s).open_patch (B t) (connection_continuous G c i hKV B hB ht)
    ψ hψ hc hs (F t) (curvature_smooth G c i hV hKV B hB ht) W

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem rowsFour_components {t : ℝ} (ht : t∈Ioo 0 T) (W : Set Domain) :
    ∀ᵐ x ∂domainMeasure W,∀ n a b,rowsFour G c i hV hKV B hB ψ hψ hc hs ht W x n a b=
      CoordinateCovariant.derivative (B t) (fun y => ψ y • CoordinateCurvature.curvature (B t) y a b) x n := by
  filter_upwards [rowsFour_ae G c i hV hKV B hB ψ hψ hc hs ht W] with x hx
  intro n a b
  rw [hx,SupportedCurvatureCutoffGNS.tensorRows_apply (B t) _
    (SupportedCurvatureCutoffGNS.field_smooth (s).open_patch ψ hψ hs (F t)
      (curvature_smooth G c i hV hKV B hB ht))]
  rfl

variable (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U,S x∈G.carrier)
  {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  (hw : WeakGradient (CompactBundleCover.patches i).U S D)
  (hImage : ∀ t∈Ioo 0 T,MetricRoughGaugeLocalEquation.localConnection G c i S D hG
    (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)) =ᵐ[
      domainMeasure (CompactBundleCover.patches i).U] SmoothConnectionGauge.valueField (B t))
  (hLie : ∀ t∈Ioo 0 T,∀ x∈(CompactBundleCover.patches i).U,∀ n,B t x n∈G.lie)
  {W : Set Domain} (hW : IsOpen W) (hWU : W⊆(CompactBundleCover.patches i).U)
  (hψW : tsupport ψ⊆W) (hψb : ∀ x∈W,abs (ψ x)≤1)
local notation "Fw" => fun t => MetricPatchSubdomain.mapLp s hW hWU 2
  (MetricRoughGaugeLocalEquation.localCurvature G c i S hG
    (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t)))

include hW hWU hψW hψb hLie hw hImage in
theorem norm_cutoffFour_four_le {t : ℝ} (ht : t∈Ioo 0 T) :
    ‖cutoffFour G c i hV hKV B hB ψ hψ hc hs ht W‖^4≤
      (CovariantSquaredNormGNS.interpolationConstant : ℝ)^2*‖Fw t‖^2*
        ‖rowsFour G c i hV hKV B hB ψ hψ hc hs ht W‖^2 := by
  have hf : Fw t =ᵐ[domainMeasure W] F t :=
    (MetricPatchSubdomain.mapLp_ae s hW hWU 2 _).trans
      (ae_restrict_of_ae_restrict_of_subset hWU
        (ActualSourceCurvatureReaction.native_curvature_ae G c i S D hG u hV hKV B hB hw hImage ht))
  exact SupportedCurvatureCutoffGNS.norm_cutoffFour_four_le (s).open_patch (B t)
    (connection_continuous G c i hKV B hB ht) ψ hψ hc hs (F t)
    (curvature_smooth G c i hV hKV B hB ht) G (hLie t ht) W hW.measurableSet hψW hψb (Fw t) hf

end
end YangMillsUniqueness.Geometry.ActualSourceCurvatureGNS
