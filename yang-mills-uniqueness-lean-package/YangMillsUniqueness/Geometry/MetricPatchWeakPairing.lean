import YangMillsUniqueness.Geometry.ChartMetricPairingOperator
import YangMillsUniqueness.Spatial.CompactChartOperatorEvaluation

/-! Continuous bilinear metric-volume pairings on the actual coordinate
L2 spaces of a compact metric patch. Their integrands are precisely the
inverse-metric contractions, with the half-ordered two-form normalization.
Integrability and operator bounds are constructed from the patch. -/

namespace YangMillsUniqueness.Geometry.MetricPatchWeakPairing
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric ChartMetricPairingOperator
open scoped Bundle ContDiff Topology BigOperators ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)

abbrev OneSpace := Lp (One (V := V)) 2 (domainMeasure s.U)
abbrev TwoSpace := Lp (Two (V := V)) 2 (domainMeasure s.U)

def oneOperator : OneSpace (V := V) s →L[ℝ] OneSpace (V := V) s :=
  CompactChartOperator.multiplyL s.window (oneField (V := V) p) (one_continuousOn p) 2

def twoOperator : TwoSpace (V := V) s →L[ℝ] TwoSpace (V := V) s :=
  CompactChartOperator.multiplyL s.window (twoField (V := V) p) (two_continuousOn p) 2

def onePair (A B : OneSpace (V := V) s) : ℝ := inner ℝ A (oneOperator (V := V) s B)
def twoPair (F H : TwoSpace (V := V) s) : ℝ := (1/2 : ℝ)*inner ℝ F (twoOperator (V := V) s H)

def oneIntegrand (A B : OneSpace (V := V) s) (y : Domain) : ℝ :=
  RiemannianChartVolume.density p y*(∑ i : Fin 4, ∑ j : Fin 4,
    (metric p y)⁻¹ i j*inner ℝ (A y i) (B y j))

def twoIntegrand (F H : TwoSpace (V := V) s) (y : Domain) : ℝ :=
  RiemannianChartVolume.density p y*((1/2 : ℝ)*(∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
    ((metric p y)⁻¹ i j*(metric p y)⁻¹ k l)*inner ℝ (F y i k) (H y j l)))

theorem oneOperator_ae (B : OneSpace (V := V) s) :
    oneOperator (V := V) s B =ᵐ[domainMeasure s.U] fun y => oneField p y (B y) :=
  CompactChartOperator.multiplyL_ae s.window (oneField (V := V) p) (one_continuousOn p) 2 B

theorem twoOperator_ae (H : TwoSpace (V := V) s) :
    twoOperator (V := V) s H =ᵐ[domainMeasure s.U] fun y => twoField p y (H y) :=
  CompactChartOperator.multiplyL_ae s.window (twoField (V := V) p) (two_continuousOn p) 2 H

private theorem one_density_ae (A B : OneSpace (V := V) s) :
    (fun y => inner ℝ (A y) (oneOperator (V := V) s B y)) =ᵐ[domainMeasure s.U] oneIntegrand s A B := by
  filter_upwards [oneOperator_ae s B,self_mem_ae_restrict s.open_patch.measurableSet] with y he hy
  dsimp only [oneIntegrand]
  rw [he,one_inner,RiemannianChartVolume.density_eq p (s.patch_target hy)]

private theorem two_density_ae (F H : TwoSpace (V := V) s) :
    (fun y => (1/2 : ℝ)*inner ℝ (F y) (twoOperator (V := V) s H y)) =ᵐ[domainMeasure s.U] twoIntegrand s F H := by
  filter_upwards [twoOperator_ae s H,self_mem_ae_restrict s.open_patch.measurableSet] with y he hy
  dsimp only [twoIntegrand]
  rw [he,two_inner,RiemannianChartVolume.density_eq p (s.patch_target hy)]
  ring

theorem one_integrable (A B : OneSpace (V := V) s) :
    Integrable (oneIntegrand s A B) (domainMeasure s.U) :=
  (L2.integrable_inner (𝕜 := ℝ) A (oneOperator (V := V) s B)).congr (one_density_ae s A B)

theorem two_integrable (F H : TwoSpace (V := V) s) :
    Integrable (twoIntegrand s F H) (domainMeasure s.U) :=
  ((L2.integrable_inner (𝕜 := ℝ) F (twoOperator (V := V) s H)).const_mul (1/2)).congr (two_density_ae s F H)

theorem one_eq_integral (A B : OneSpace (V := V) s) :
    onePair s A B = ∫ y, oneIntegrand s A B y ∂domainMeasure s.U := by
  rw [onePair,L2.inner_def]
  exact integral_congr_ae (one_density_ae s A B)

theorem two_eq_integral (F H : TwoSpace (V := V) s) :
    twoPair s F H = ∫ y, twoIntegrand s F H y ∂domainMeasure s.U := by
  rw [twoPair,L2.inner_def,← integral_const_mul]
  exact integral_congr_ae (two_density_ae s F H)

def oneBound : ℝ := CompactChartOperator.bound s.window (oneField (V := V) p)
def twoBound : ℝ := (1/2 : ℝ)*CompactChartOperator.bound s.window (twoField (V := V) p)

omit [FiniteDimensional ℝ V]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem oneBound_nonneg : 0 ≤ oneBound (V := V) s := CompactChartOperator.bound_nonneg _ _
omit [FiniteDimensional ℝ V]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem twoBound_nonneg : 0 ≤ twoBound (V := V) s :=
  mul_nonneg (by norm_num) (CompactChartOperator.bound_nonneg _ _)

theorem one_norm_le (A B : OneSpace (V := V) s) :
    ‖onePair s A B‖ ≤ oneBound (V := V) s*‖A‖*‖B‖ := by
  have hb : ‖oneOperator (V := V) s B‖ ≤ oneBound (V := V) s*‖B‖ :=
    CompactChartOperator.norm_multiplyL_le s.window (oneField (V := V) p) (one_continuousOn p) 2 B
  calc
    _ ≤ ‖A‖*‖oneOperator (V := V) s B‖ := norm_inner_le_norm _ _
    _ ≤ ‖A‖*(oneBound (V := V) s*‖B‖) := mul_le_mul_of_nonneg_left hb (norm_nonneg A)
    _ = _ := (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

theorem two_norm_le (F H : TwoSpace (V := V) s) :
    ‖twoPair s F H‖ ≤ twoBound (V := V) s*‖F‖*‖H‖ := by
  have hb : ‖twoOperator (V := V) s H‖ ≤ CompactChartOperator.bound s.window (twoField (V := V) p)*‖H‖ :=
    CompactChartOperator.norm_multiplyL_le s.window (twoField (V := V) p) (two_continuousOn p) 2 H
  rw [twoPair,norm_mul,show ‖(1/2 : ℝ)‖=1/2 by norm_num]
  calc
    _ ≤ (1/2 : ℝ)*(‖F‖*‖twoOperator (V := V) s H‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num)
    _ ≤ (1/2 : ℝ)*(‖F‖*(CompactChartOperator.bound s.window (twoField (V := V) p)*‖H‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (norm_nonneg F)) (by norm_num)
    _ = _ := by
      change (1/2 : ℝ)*(‖F‖*(CompactChartOperator.bound s.window (twoField (V := V) p)*‖H‖)) =
        ((1/2 : ℝ)*CompactChartOperator.bound s.window (twoField (V := V) p))*‖F‖*‖H‖
      generalize CompactChartOperator.bound s.window (twoField (V := V) p) = K
      ring

theorem continuous_onePair : Continuous (fun z : OneSpace (V := V) s × OneSpace (V := V) s => onePair s z.1 z.2) :=
  continuous_fst.inner ((oneOperator (V := V) s).continuous.comp continuous_snd)

theorem continuous_twoPair : Continuous (fun z : TwoSpace (V := V) s × TwoSpace (V := V) s => twoPair s z.1 z.2) :=
  continuous_const.mul (continuous_fst.inner ((twoOperator (V := V) s).continuous.comp continuous_snd))

end
end YangMillsUniqueness.Geometry.MetricPatchWeakPairing
