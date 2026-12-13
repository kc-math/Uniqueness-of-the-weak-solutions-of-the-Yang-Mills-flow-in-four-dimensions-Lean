import YangMillsUniqueness.Geometry.MetricCurvatureCoefficientData
import YangMillsUniqueness.Geometry.MetricTensorCutoffEnergy
import YangMillsUniqueness.Geometry.MetricPatchSubdomain
import YangMillsUniqueness.Geometry.MetricFluxAlgebra
import YangMillsUniqueness.Spatial.LocalizedCurvatureDualPairing
import YangMillsUniqueness.Spatial.BumpScalarProductData

/-! The finite global scalar pairings used for weak time testing equal
the actual intrinsic metric two-form energy of the SAME native cutoff
field. Both inverse metric factors, volume weight and ordered half are
retained. The larger cutoff is removed by its actual weighted equality. -/
namespace YangMillsUniqueness.Geometry.MetricCurvatureCutoffPairing
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (parent : IntrinsicMetricPatch.Patch p) {b : Domain} {r : ℝ}
  (hBU : ball b r⊆parent.U) {a : Domain} (χ η : ContDiffBump a)
  (hχ : tsupport χ⊆ball b r) (hη : tsupport η⊆(chartAt Domain p).target)
  (hone : ∀ x∈tsupport χ,η x=1)
local notation "s" => MetricPatchSubdomain.patch parent isOpen_ball hBU
abbrev Pair := Fin 4×Fin 4
variable (F : Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball b r)))

def weight (i j : Pair) : GlobalSmoothScalarProduct.Data :=
  MetricCurvatureCoefficientData.data p η hη i.1 i.2 j.1 j.2

def component (i : Pair) : GlobalSobolevGraph.Value rank :=
  LocalizedCurvatureDualPairing.cutoffL (rank := rank) b r (BumpScalarProductData.data χ) i.1 i.2 F

def native : MetricPatchWeakPairing.TwoSpace (V := MatrixFiber rank) s :=
  SmoothBallMultiplier.multiply (V := HilbertCurvature.TensorFiber rank) b r χ χ.continuous F

def pair (i j : Pair) : ℝ :=
  inner ℝ (component χ F i) (GlobalSmoothScalarProduct.value (weight η hη i j) (component χ F j))

def integrand (i j : Pair) (x : Domain) : ℝ :=
  χ x^2*MetricCurvatureFluxCoefficients.coefficient p i.1 i.2 j.1 j.2 x*inner ℝ (F x i.1 i.2) (F x j.1 j.2)

include hχ hone in
theorem integrand_ae (i j : Pair) :
    (fun x => inner ℝ (component χ F i x)
      (GlobalSmoothScalarProduct.value (weight η hη i j) (component χ F j) x)) =ᵐ[volume]
        integrand (p := p) χ F i j := by
  filter_upwards [LocalizedCurvatureDualPairing.cutoffL_ae (rank := rank) b r (BumpScalarProductData.data χ) hχ i.1 i.2 F,
    LocalizedCurvatureDualPairing.cutoffL_ae (rank := rank) b r (BumpScalarProductData.data χ) hχ j.1 j.2 F,
    GlobalSmoothScalarProduct.value_ae (weight η hη i j) (component χ F j)] with x hi hj hv
  change component χ F i x=χ x • F x i.1 i.2 at hi
  change component χ F j x=χ x • F x j.1 j.2 at hj
  rw [hi,hv,hj]
  simp only [real_inner_smul_left,real_inner_smul_right]
  have hw := MetricCurvatureCoefficientData.weighted_value p η χ hone i.1 i.2 j.1 j.2 x
  change MetricCurvatureCoefficientData.field p η i.1 i.2 j.1 j.2 x*
    (χ x*(χ x*inner ℝ (F x i.1 i.2) (F x j.1 j.2)))=_
  calc
    _ = (χ x*MetricCurvatureCoefficientData.field p η i.1 i.2 j.1 j.2 x)*
        (χ x*inner ℝ (F x i.1 i.2) (F x j.1 j.2)) := by ring
    _ = (χ x*MetricCurvatureFluxCoefficients.coefficient p i.1 i.2 j.1 j.2 x)*
        (χ x*inner ℝ (F x i.1 i.2) (F x j.1 j.2)) :=
      congrArg (fun z : ℝ => z*(χ x*inner ℝ (F x i.1 i.2) (F x j.1 j.2))) hw
    _ = _ := by dsimp only [integrand];ring

include hχ hη hone in
theorem integrand_integrable (i j : Pair) : Integrable (integrand (p := p) χ F i j) (domainMeasure (ball b r)) :=
  ((L2.integrable_inner (𝕜 := ℝ) (component χ F i)
    (GlobalSmoothScalarProduct.value (weight η hη i j) (component χ F j))).congr
      (integrand_ae χ η hχ hη hone F i j)).mono_measure Measure.restrict_le_self

include hχ hone in
theorem pair_eq_integral (i j : Pair) : pair χ η hη F i j=
    ∫ x,integrand (p := p) χ F i j x ∂domainMeasure (ball b r) := by
  rw [pair,L2.inner_def,integral_congr_ae (integrand_ae χ η hχ hη hone F i j)]
  apply (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)).symm
  have hz : χ x=0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hχ h))
  simp only [integrand,hz,zero_pow (by norm_num : (2 : ℕ)≠0),zero_mul]

include hχ hone in
theorem sum_pair_eq_metric :
    (1/2 : ℝ)*(∑ i : Pair,∑ j : Pair,pair χ η hη F i j)=
      MetricPatchWeakPairing.twoPair s (native parent hBU χ F) (native parent hBU χ F) := by
  have he : (fun x => (1/2 : ℝ)*(∑ i : Pair,∑ j : Pair,integrand (p := p) χ F i j x)) =ᵐ[
      domainMeasure (ball b r)] MetricPatchWeakPairing.twoIntegrand s (native parent hBU χ F) (native parent hBU χ F) := by
    filter_upwards [SmoothBallMultiplier.multiply_ae (V := HilbertCurvature.TensorFiber rank) b r χ χ.continuous F,
      self_mem_ae_restrict measurableSet_ball] with x hx hxB
    change native parent hBU χ F x=χ x • F x at hx
    dsimp only [MetricPatchWeakPairing.twoIntegrand]
    rw [hx,RiemannianChartVolume.density_eq p (parent.patch_target (hBU hxB))]
    simp only [PiLp.smul_apply,real_inner_smul_left,real_inner_smul_right]
    dsimp only [integrand]
    rw [←MetricFluxAlgebra.interleaved_sum (fun i k j l => χ x^2*
      MetricCurvatureFluxCoefficients.coefficient p i k j l x*inner ℝ (F x i k) (F x j l))]
    simp only [MetricCurvatureFluxCoefficients.coefficient]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  calc
    _ = (1/2 : ℝ)*(∑ i : Pair,∑ j : Pair,∫ x,integrand (p := p) χ F i j x ∂domainMeasure (ball b r)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl (fun j _ => pair_eq_integral χ η hχ hη hone F i j)
    _ = ∫ x,(1/2 : ℝ)*(∑ i : Pair,∑ j : Pair,integrand (p := p) χ F i j x) ∂domainMeasure (ball b r) := by
      rw [integral_const_mul,integral_finsetSum _ (fun i _ => integrable_finsetSum _
        (fun j _ => integrand_integrable χ η hχ hη hone F i j))]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact (integral_finsetSum _ (fun j _ => integrand_integrable χ η hχ hη hone F i j)).symm
    _ = _ := (integral_congr_ae he).trans (MetricPatchWeakPairing.two_eq_integral s _ _).symm

end
end YangMillsUniqueness.Geometry.MetricCurvatureCutoffPairing
