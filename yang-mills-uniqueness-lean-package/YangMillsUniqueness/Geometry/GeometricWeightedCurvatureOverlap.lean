import YangMillsUniqueness.Geometry.GeometricCurvatureOverlapEnergy
import YangMillsUniqueness.Geometry.GeometricPhysicalHodgeCutoffData
import YangMillsUniqueness.Spatial.C2TensorCutoffTransport

/-! Actual scalar-weighted VALUE curvature transfer on the SAME whole
principal overlap. The scalar is the left physical bump composed with
the actual left chart. Both two-form Jacobians and the genuine native
left original-ball cutoff class are retained. -/
namespace YangMillsUniqueness.Geometry.GeometricWeightedCurvatureOverlap
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section ScalarMatrix
variable {rank : ℕ} (w : C2ChartCoefficients.Window2) {a : Domain} (χ : ContDiffBump a)

def matrixField (x : Domain) : MatrixFiber rank→L[ℝ] MatrixFiber rank :=
  χ (w.chart x) • ContinuousLinearMap.id ℝ (MatrixFiber rank)

theorem matrixField_continuousOn :
    ContinuousOn (matrixField (rank := rank) w χ) w.chart.source :=
  (χ.continuous.continuousOn.comp w.chart.continuousOn (fun _ _ => mem_univ _)).smul continuousOn_const

def multiply (p : ℝ≥0∞) [Fact (1≤p)] :
    Lp (MatrixFiber rank) p w.sourceMeasure→L[ℝ] Lp (MatrixFiber rank) p w.sourceMeasure :=
  CompactChartOperator.multiplyL w.toWindow (matrixField w χ) (matrixField_continuousOn w χ) p

theorem multiply_ae (p : ℝ≥0∞) [Fact (1≤p)] (F : Lp (MatrixFiber rank) p w.sourceMeasure) :
    multiply w χ p F =ᵐ[w.sourceMeasure] fun y => χ (w.chart y) • F y :=
  CompactChartOperator.multiply_ae w.toWindow (matrixField w χ) (matrixField_continuousOn w χ) p F

theorem norm_multiply_le (p : ℝ≥0∞) [Fact (1≤p)] (F : Lp (MatrixFiber rank) p w.sourceMeasure) :
    ‖multiply w χ p F‖≤‖F‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [multiply_ae w χ p F] with y hy
  rw [hy,norm_smul,Real.norm_of_nonneg χ.nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
end ScalarMatrix

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {i j : Index G c} (o : GeometricTemporalCurvatureOverlap.Overlap G c i j)
  {bL bR : Domain} {rL rR : ℝ}
  (hBL : ball bL rL⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).U)
  (hBR : ball bR rR⊆(CompactBundleCover.patches (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) j).U)
  (hwL : o.leftWindow.image⊆ball bL rL) (hwR : o.rightWindow.image⊆ball bR rR)
  {T : ℝ} {z : Initial G c} (u : Fin 2 → Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {PL : DiscreteRelativeGenerator.Node G bL rL} {PR : DiscreteRelativeGenerator.Node G bR rR}
  (U : ∀ k,GeometricBallTemporalCoulomb.Output G c i hBL (u k) hT PL)
  (V : ∀ k,GeometricBallTemporalCoulomb.Output G c j hBR (u k) hT PR)
  {a : Domain} (χ : ContDiffBump a)
local notation "μ" => domainMeasure o.U
local notation "wL" => BundleOverlapWeakH1.leftWindow2 o
local notation "Q" => GeometricCurvatureOverlapEnergy.overlapClass G c o hBL hBR hwL hwR u U V
local notation "hQ" => GeometricCurvatureOverlapEnergy.overlapClass_orthogonal G c o hBL hBR hwL hwR u U V
local notation "H" => GeometricCurvatureOverlapEnergy.endpoint G c o hBL hBR hwL hwR u U V
local notation "LT" => GeometricCurvatureOverlapEnergy.leftTensor G c o hBL hwL u U
local notation "RT" => GeometricCurvatureOverlapEnergy.rightTensor G c o hBR hwR u V
local notation "LC" => GeometricCurvatureOverlapEnergy.leftComponent G c o hBL hwL u U
local notation "RC" => GeometricCurvatureOverlapEnergy.rightComponent G c o hBR hwR u V
local notation "smulL" => C2TensorCutoffTransport.sourceMultiply wL χ χ.continuous

def leftTensor (k : Fin 2) (t : Icc (0 : ℝ) T) : Lp (TensorFiber rank) 2 μ := smulL (LT k t)

def rightTensor (k : Fin 2) (t : Icc (0 : ℝ) T) : Lp (TensorFiber rank) 2 μ := smulL (RT k t)

theorem leftTensor_ae (k : Fin 2) (t : Icc (0 : ℝ) T) :
    leftTensor G c o hBL hwL u U χ k t =ᵐ[μ] fun y => χ ((wL).chart y) • LT k t y :=
  C2TensorCutoffTransport.sourceMultiply_ae wL χ χ.continuous (LT k t)

theorem rightTensor_ae (k : Fin 2) (t : Icc (0 : ℝ) T) :
    rightTensor G c o hBR hwR u V χ k t =ᵐ[μ] fun y => χ ((wL).chart y) • RT k t y :=
  C2TensorCutoffTransport.sourceMultiply_ae wL χ χ.continuous (RT k t)

theorem right_difference_ae (t : Icc (0 : ℝ) T) :
    rightTensor G c o hBR hwR u V χ 1 t-rightTensor G c o hBR hwR u V χ 0 t =ᵐ[μ]
      fun y => χ ((wL).chart y) • (RT 1 t y-RT 0 t y) := by
  filter_upwards [Lp.coeFn_sub (rightTensor G c o hBR hwR u V χ 1 t)
      (rightTensor G c o hBR hwR u V χ 0 t),
    rightTensor_ae G c o hBR hwR u V χ 1 t,rightTensor_ae G c o hBR hwR u V χ 0 t] with y hs h1 h0
  rw [hs,Pi.sub_apply,h1,h0,smul_sub]

def leftComponent (k : Fin 2) (t : Icc (0 : ℝ) T) (b d : Fin 4) : Lp (MatrixFiber rank) 2 μ :=
  GeometricCurvatureOverlapEnergy.component μ b d (leftTensor G c o hBL hwL u U χ k t)

def rightComponent (k : Fin 2) (t : Icc (0 : ℝ) T) (b d : Fin 4) : Lp (MatrixFiber rank) 2 μ :=
  GeometricCurvatureOverlapEnergy.component μ b d (rightTensor G c o hBR hwR u V χ k t)
local notation "Lχ" => leftComponent G c o hBL hwL u U χ
local notation "Rχ" => rightComponent G c o hBR hwR u V χ

theorem leftComponent_ae (k : Fin 2) (t : Icc (0 : ℝ) T) (b d : Fin 4) :
    Lχ k t b d =ᵐ[μ] fun y => χ ((wL).chart y) • LC k t b d y := by
  filter_upwards [GeometricCurvatureOverlapEnergy.component_ae μ b d (leftTensor G c o hBL hwL u U χ k t),
    C2TensorCutoffTransport.sourceMultiply_ae wL χ χ.continuous (LT k t),
    GeometricCurvatureOverlapEnergy.component_ae μ b d (LT k t)] with y hc ht ho
  exact hc.trans ((congrArg (fun F : TensorFiber rank => F b d) ht).trans (congrArg (fun A : MatrixFiber rank => χ ((wL).chart y) • A) ho.symm))

theorem rightComponent_ae (k : Fin 2) (t : Icc (0 : ℝ) T) (b d : Fin 4) :
    Rχ k t b d =ᵐ[μ] fun y => χ ((wL).chart y) • RC k t b d y := by
  filter_upwards [GeometricCurvatureOverlapEnergy.component_ae μ b d (rightTensor G c o hBR hwR u V χ k t),
    C2TensorCutoffTransport.sourceMultiply_ae wL χ χ.continuous (RT k t),
    GeometricCurvatureOverlapEnergy.component_ae μ b d (RT k t)] with y hc ht ho
  exact hc.trans ((congrArg (fun F : TensorFiber rank => F b d) ht).trans (congrArg (fun A : MatrixFiber rank => χ ((wL).chart y) • A) ho.symm))

theorem component_conjugate (hrL : 0<rL) (hrR : 0<rR)
    (k : Fin 2) (t : Icc (0 : ℝ) T) (b d : Fin 4) :
    Rχ k t b d=ContinuousCurvatureTransfer.curvatureL2 (Q k t) (Lχ k t b d) (hQ k t) := by
  apply Lp.ext
  filter_upwards [leftComponent_ae G c o hBL hwL u U χ k t b d,
    rightComponent_ae G c o hBR hwR u V χ k t b d,
    Lp.ext_iff.mp (GeometricCurvatureOverlapEnergy.component_conjugate G c o hBL hBR hwL hwR u U V hrL hrR k t b d),
    ContinuousCurvatureTransfer.curvatureL2_ae (Q k t) (LC k t b d) (hQ k t),
    ContinuousCurvatureTransfer.curvatureL2_ae (Q k t) (Lχ k t b d) (hQ k t)] with y hl hr he hc hw
  rw [hr,he,hc,hw,hl]
  simp only [mul_smul_comm,smul_mul_assoc]

variable (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) →
    StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G bL
      (GeometricPhysicalBallPath.connectionPath G c i hBL (u 1) t)) (hrL : 0<rL)
local notation "F4" => GeometricCurvatureOverlapEnergy.secondCritical G c o hBL hwL u U hpositive hrL

def critical (t : Icc (0 : ℝ) T) (b d : Fin 4) : Lp (MatrixFiber rank) 4 μ :=
  multiply wL χ 4 (F4 t b d)

theorem critical_ae (t : Icc (0 : ℝ) T) (b d : Fin 4) :
    critical G c o hBL hwL u U χ hpositive hrL t b d =ᵐ[μ]
      fun y => χ ((wL).chart y) • F4 t b d y :=
  multiply_ae wL χ 4 (F4 t b d)

theorem critical_compatible (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (b d : Fin 4) :
    critical G c o hBL hwL u U χ hpositive hrL t b d =ᵐ[μ] Lχ 1 t b d := by
  filter_upwards [multiply_ae wL χ 4 (F4 t b d),
    GeometricCurvatureOverlapEnergy.secondCritical_ae G c o hBL hwL u U hpositive hrL t ht b d,
    leftComponent_ae G c o hBL hwL u U χ 1 t b d] with y hw hf hl
  exact hw.trans ((congrArg (fun A : MatrixFiber rank => χ ((wL).chart y) • A) hf).trans hl.symm)

theorem norm_critical_le (t : Icc (0 : ℝ) T) (b d : Fin 4) :
    ‖critical G c o hBL hwL u U χ hpositive hrL t b d‖≤‖F4 t b d‖ :=
  norm_multiply_le wL χ 4 (F4 t b d)

theorem component_energy_le (hrR : 0<rR) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) (b d : Fin 4) :
    ‖Rχ 1 t b d-Rχ 0 t b d‖^2≤2*‖Lχ 1 t b d-Lχ 0 t b d‖^2+
      8*‖H t‖^2*‖F4 t b d‖^2 := by
  have he := LpCurvatureOverlapEstimate.norm_sq_curvature_difference_le
    (Q 0 t) (Q 1 t) (Lχ 0 t b d) (Lχ 1 t b d) (hQ 0 t) (hQ 1 t) (-H t)
    (critical G c o hBL hwL u U χ hpositive hrL t b d)
    (GeometricCurvatureOverlapEnergy.endpoint_negative_ae G c o hBL hBR hwL hwR u U V t)
    (critical_compatible G c o hBL hwL u U χ hpositive hrL t ht b d)
  rw [←component_conjugate G c o hBL hBR hwL hwR u U V χ hrL hrR 1 t b d,
    ←component_conjugate G c o hBL hBR hwL hwR u U V χ hrL hrR 0 t b d,norm_neg] at he
  have hn := pow_le_pow_left₀ (norm_nonneg _)
    (norm_critical_le G c o hBL hwL u U χ hpositive hrL t b d) 2
  exact he.trans (add_le_add_right (mul_le_mul_of_nonneg_left hn (by positivity)) _)

theorem tensor_energy_le (hrR : 0<rR) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ‖rightTensor G c o hBR hwR u V χ 1 t-rightTensor G c o hBR hwR u V χ 0 t‖^2≤
      2*‖leftTensor G c o hBL hwL u U χ 1 t-leftTensor G c o hBL hwL u U χ 0 t‖^2+
      8*‖H t‖^2*GeometricCurvatureOverlapEnergy.secondCriticalEnergy G c o hBL hwL u U hpositive hrL t := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun b _ => Finset.sum_le_sum (s := Finset.univ) (fun d _ =>
    component_energy_le G c o hBL hBR hwL hwR u U V χ hpositive hrL hrR t ht b d))
  rw [GeometricCurvatureOverlapEnergy.norm_tensor_sq μ,GeometricCurvatureOverlapEnergy.norm_tensor_sq μ]
  simpa only [GeometricCurvatureOverlapEnergy.component_sub,leftComponent,rightComponent,
    GeometricCurvatureOverlapEnergy.secondCriticalEnergy,Finset.sum_add_distrib,←Finset.mul_sum] using hs

theorem left_difference_pull (t : Icc (0 : ℝ) T) :
    leftTensor G c o hBL hwL u U χ 1 t-leftTensor G c o hBL hwL u U χ 0 t=
      C2ChartOneForm.principalPull wL hwL (SmoothBallMultiplier.multiply bL rL χ χ.continuous
        (GeometricCurvatureOverlapEnergy.nativeLeftDifference G c hBL u U t)) := by
  have hc := C2TensorCutoffTransport.tensorPull_multiply wL hwL χ χ.continuous
    (GeometricCurvatureOverlapEnergy.nativeLeftDifference G c hBL u U t)
  change C2ChartOneForm.principalPull wL hwL (SmoothBallMultiplier.multiply bL rL χ χ.continuous
    (GeometricCurvatureOverlapEnergy.nativeLeftDifference G c hBL u U t))=
    smulL (C2ChartOneForm.principalPull wL hwL
      (GeometricCurvatureOverlapEnergy.nativeLeftDifference G c hBL u U t)) at hc
  change smulL (C2ChartOneForm.principalPull wL hwL (((U 1).node t).connection.curvature))-
    smulL (C2ChartOneForm.principalPull wL hwL (((U 0).node t).connection.curvature))=_
  rw [←map_sub,←map_sub]
  exact hc.symm

theorem norm_left_difference_le (t : Icc (0 : ℝ) T) :
    ‖leftTensor G c o hBL hwL u U χ 1 t-leftTensor G c o hBL hwL u U χ 0 t‖≤
      GeometricCurvatureOverlapEnergy.leftPullNorm G c o hwL*
        ‖SmoothBallMultiplier.multiply bL rL χ χ.continuous
          (GeometricCurvatureOverlapEnergy.nativeLeftDifference G c hBL u U t)‖ := by
  rw [left_difference_pull G c o hBL hwL u U χ t]
  exact (C2ChartOneForm.principalPull wL hwL).le_opNorm _

theorem native_energy_le (hrR : 0<rR) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    ‖rightTensor G c o hBR hwR u V χ 1 t-rightTensor G c o hBR hwR u V χ 0 t‖^2≤
      2*(GeometricCurvatureOverlapEnergy.leftPullNorm G c o hwL)^2*
        ‖SmoothBallMultiplier.multiply bL rL χ χ.continuous
          (GeometricCurvatureOverlapEnergy.nativeLeftDifference G c hBL u U t)‖^2+
      8*‖H t‖^2*GeometricCurvatureOverlapEnergy.secondCriticalEnergy G c o hBL hwL u U hpositive hrL t := by
  have he := tensor_energy_le G c o hBL hBR hwL hwR u U V χ hpositive hrL hrR t ht
  have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_left_difference_le G c o hBL hwL u U χ t) 2
  rw [mul_pow] at hn
  exact he.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hn (by norm_num)) _).trans_eq (by ring))

variable {q : M}
  (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers (rank := rank)
    (E := CocycleCanonicalFrames.Ambient G c) i) q bL rL)

theorem physical_energy_cutoff_native_energy_le (hrR : 0<rR)
    (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    let φ := GeometricPhysicalHodgeCutoffData.energyCutoff G c i hBL (u 0) (u 1) (U 0) (U 1) d
    ‖rightTensor G c o hBR hwR u V φ 1 t-rightTensor G c o hBR hwR u V φ 0 t‖^2≤
      2*(GeometricCurvatureOverlapEnergy.leftPullNorm G c o hwL)^2*
        ‖SmoothBallMultiplier.multiply bL rL φ φ.continuous
          (GeometricCurvatureOverlapEnergy.nativeLeftDifference G c hBL u U t)‖^2+
      8*‖H t‖^2*GeometricCurvatureOverlapEnergy.secondCriticalEnergy G c o hBL hwL u U hpositive hrL t :=
  native_energy_le G c o hBL hBR hwL hwR u U V
    (GeometricPhysicalHodgeCutoffData.energyCutoff G c i hBL (u 0) (u 1) (U 0) (U 1) d)
    hpositive hrL hrR t ht

end
end YangMillsUniqueness.Geometry.GeometricWeightedCurvatureOverlap
