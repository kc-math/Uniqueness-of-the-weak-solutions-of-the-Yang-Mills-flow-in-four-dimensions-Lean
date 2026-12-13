import YangMillsUniqueness.Geometry.IntrinsicPatchEnergy
import YangMillsUniqueness.Spatial.CompactChartOperator
import YangMillsUniqueness.Spatial.WeakCoulombClosed

/-! The actual coordinate metric flux sqrt(det g) g^{-1} a. Its full
weak normal Coulomb equation includes all H1 tests, including boundary
tests. A Euclidean Coulomb field has an explicit, quantitatively bounded
metric defect; it is not asserted to be Riemannian Coulomb. -/

namespace YangMillsUniqueness.Geometry.MetricCoulombFlux
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric IntrinsicMetricPatch
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

private def matrixLinear (B : Matrix (Fin 4) (Fin 4) ℝ) :
    CoefficientFiber rank →ₗ[ℝ] CoefficientFiber rank where
  toFun A := WithLp.toLp 2 (fun j => ∑ i : Fin 4, B i j • A i)
  map_add' A D := by ext j; simp only [PiLp.add_apply,smul_add,Finset.sum_add_distrib]
  map_smul' t A := by
    ext j
    change (∑ i : Fin 4, B i j • (t • A i)) = t • ∑ i : Fin 4, B i j • A i
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _

def matrixAction (B : Matrix (Fin 4) (Fin 4) ℝ) :
    CoefficientFiber rank →L[ℝ] CoefficientFiber rank := (matrixLinear B).toContinuousLinearMap

theorem continuous_matrixAction : Continuous (matrixAction (rank := rank)) := by
  apply continuous_clm_apply.mpr
  intro A
  change Continuous (fun B : Matrix (Fin 4) (Fin 4) ℝ => WithLp.toLp 2 (fun j => ∑ i : Fin 4, B i j • A i))
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    continuous_finsetSum _ fun i _ => by fun_prop)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : Patch p)

def field (p : M) (y : Domain) : CoefficientFiber rank →L[ℝ] CoefficientFiber rank :=
  RiemannianChartVolume.density p y • matrixAction (metric p y)⁻¹

theorem field_continuousOn : ContinuousOn (field (rank := rank) p) (chartAt Domain p).target := by
  have hd : ContinuousOn (RiemannianChartVolume.density p) (chartAt Domain p).target :=
    (density_continuousOn p).congr (fun y hy => RiemannianChartVolume.density_eq p hy)
  exact hd.smul (continuous_matrixAction.comp_continuousOn (Patch.inverse_continuousOn (p := p)))

def flux : Lp (CoefficientFiber rank) 2 (domainMeasure s.U) →L[ℝ]
    Lp (CoefficientFiber rank) 2 (domainMeasure s.U) :=
  CompactChartOperator.multiplyL s.window (field p) (field_continuousOn (rank := rank)) 2

def defectField (p : M) (y : Domain) : CoefficientFiber rank →L[ℝ] CoefficientFiber rank :=
  field p y - ContinuousLinearMap.id ℝ (CoefficientFiber rank)

theorem defect_continuousOn : ContinuousOn (defectField (rank := rank) p) (chartAt Domain p).target :=
  field_continuousOn.sub continuousOn_const

def defect : Lp (CoefficientFiber rank) 2 (domainMeasure s.U) →L[ℝ]
    Lp (CoefficientFiber rank) 2 (domainMeasure s.U) :=
  CompactChartOperator.multiplyL s.window (defectField p) (defect_continuousOn (rank := rank)) 2

def delta : ℝ := CompactChartOperator.bound s.window (defectField (rank := rank) p)

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem delta_nonneg : 0 ≤ delta (rank := rank) s := CompactChartOperator.bound_nonneg _ _

theorem flux_ae (a : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) :
    flux s a =ᵐ[domainMeasure s.U] fun y => field p y (a y) :=
  CompactChartOperator.multiply_ae s.window (field p) field_continuousOn 2 a

theorem flux_eq (a : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) : flux s a = a + defect s a := by
  apply Lp.ext
  filter_upwards [flux_ae s a,
    CompactChartOperator.multiply_ae s.window (defectField p) defect_continuousOn 2 a,
    Lp.coeFn_add a (defect s a)] with y hf hd ha
  rw [hf,ha]
  change field p y (a y) = a y + defect s a y
  rw [show defect s a y = defectField p y (a y) from hd]
  simp only [defectField,sub_apply,ContinuousLinearMap.id_apply,add_sub_cancel]

theorem norm_defect_le (a : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) :
    ‖defect s a‖ ≤ delta (rank := rank) s * ‖a‖ :=
  CompactChartOperator.norm_multiply_le s.window (defectField p) defect_continuousOn 2 a

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem pairing_pointwise (y : Domain) (a D : CoefficientFiber rank) :
    inner ℝ (field p y a) D = RiemannianChartVolume.density p y *
      (∑ j : Fin 4, ∑ i : Fin 4, (metric p y)⁻¹ i j * inner ℝ (a i) (D j)) := by
  rw [field,smul_apply,real_inner_smul_left]
  simp only [PiLp.inner_apply]
  change RiemannianChartVolume.density p y * (∑ j : Fin 4, inner ℝ (∑ i : Fin 4, (metric p y)⁻¹ i j • a i) (D j)) = _
  simp only [sum_inner,real_inner_smul_left]

def WeakNormal (a : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) : Prop :=
  WeakNormalCoulomb s.U (flux s a)

theorem pairing_self (a : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) :
    inner ℝ (flux s a) a = s.oneEnergy a := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [flux_ae s a] with y he
  rw [he,pairing_pointwise]
  change RiemannianChartVolume.density p y * (∑ j : Fin 4, ∑ i : Fin 4,
    (metric p y)⁻¹ i j * inner ℝ (a y i) (a y j)) =
    RiemannianChartVolume.density p y * (∑ i : Fin 4, ∑ j : Fin 4,
      (metric p y)⁻¹ i j * inner ℝ (a y i) (a y j))
  rw [Finset.sum_comm]

theorem pairing_eq_defect (a : Lp (CoefficientFiber rank) 2 (domainMeasure s.U))
    (ha : WeakNormalCoulomb s.U a)
    (ψ : Lp (MatrixFiber rank) 2 (domainMeasure s.U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) (hD : WeakGradient s.U ψ D) :
    inner ℝ (flux s a) D = inner ℝ (defect s a) D := by
  have hz : inner ℝ a D = 0 := by
    rw [L2.inner_def]
    exact ha ψ D ⟨Lp.memLp ψ,Lp.memLp D,hD⟩ (L2.integrable_inner a D)
  rw [flux_eq,inner_add_left,hz,zero_add]

theorem abs_pairing_le (a : Lp (CoefficientFiber rank) 2 (domainMeasure s.U))
    (ha : WeakNormalCoulomb s.U a)
    (ψ : Lp (MatrixFiber rank) 2 (domainMeasure s.U))
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure s.U)) (hD : WeakGradient s.U ψ D) :
    |inner ℝ (flux s a) D| ≤ delta (rank := rank) s * ‖a‖ * ‖D‖ := by
  rw [pairing_eq_defect s a ha ψ D hD]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_defect_le s a) (norm_nonneg _))

end
end YangMillsUniqueness.Geometry.MetricCoulombFlux
