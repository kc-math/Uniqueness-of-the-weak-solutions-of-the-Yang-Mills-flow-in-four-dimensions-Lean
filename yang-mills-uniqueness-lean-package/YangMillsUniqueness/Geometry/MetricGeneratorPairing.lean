import YangMillsUniqueness.Spatial.WeightedGeneratorDualPairing
import YangMillsUniqueness.Spatial.BumpScalarProductData
import YangMillsUniqueness.Geometry.MetricCurvatureCoefficientData
import YangMillsUniqueness.Geometry.MetricCurvatureGeneratorAlgebra

/-! Actual finite metric-weighted H1 generator tests cancel the common
skew generator inside genuine native integrals. The surviving cross-index
reaction contains the second curvature and the generator difference. -/
namespace YangMillsUniqueness.Geometry.MetricGeneratorPairing
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (p : M) (b : Domain) (r : ℝ) {a : Domain} (χ η : ContDiffBump a)
  (hχ : tsupport χ⊆ball b r) (hη : tsupport η⊆(chartAt Domain p).target)
  (hone : ∀ x∈tsupport χ,η x=1)
  (F H : Fin 4 → Fin 4 → Lp (MatrixFiber rank) 2 (domainMeasure (ball b r)))
  (s t : Lp (MatrixFiber rank) 4 (domainMeasure (ball b r)))
  (Z : Fin 4 → Fin 4 → GlobalSobolevGraph.Space rank)
  (hZ : ∀ i k,GlobalSobolevGraph.value (Z i k) =ᵐ[domainMeasure (ball b r)]
    fun x => χ x • (F i k x-H i k x))
  (hskew : ∀ᵐ x ∂domainMeasure (ball b r),MatrixFiber.transpose (s x)= -s x)
local notation "μ" => domainMeasure (ball b r)
local notation "κ" => BumpScalarProductData.data χ
abbrev Pair := Fin 4×Fin 4

def weight (α β : Pair) : GlobalSmoothScalarProduct.Data :=
  MetricCurvatureCoefficientData.data p η hη α.1 α.2 β.1 β.2

def pairing (α β : Pair) : ℝ := WeightedGeneratorDualPairing.pairing b r κ (weight p η hη α β) hχ
  (F α.1 α.2) (H α.1 α.2) s t (Z β.1 β.2)

def crossIntegrand (α β : Pair) : Domain → ℝ :=
  WeightedGeneratorDualPairing.integrand b r κ (weight p η hη α β) (F α.1 α.2) (H α.1 α.2) s t
    (fun x => F β.1 β.2 x-H β.1 β.2 x)

def reactionComponent (α β : Pair) (x : Domain) : ℝ := χ x^2*(weight p η hη α β).scalar.value x*
  inner ℝ ⁅H α.1 α.2 x,s x-t x⁆ (F β.1 β.2 x-H β.1 β.2 x)

def reaction (x : Domain) : ℝ := ∑ α : Pair,∑ β : Pair,reactionComponent p b r χ η hη F H s t α β x

include hχ hZ in
theorem cross_integrable (α β : Pair) : Integrable (crossIntegrand p b r χ η hη F H s t α β) μ :=
  WeightedGeneratorDualPairing.integrable b r κ (weight p η hη α β) hχ (F α.1 α.2) (H α.1 α.2) s t
    _ (Z β.1 β.2) (hZ β.1 β.2)

include hZ in
theorem pairing_eq_integral (α β : Pair) : pairing p b r χ η hχ hη F H s t Z α β=
    ∫ x,crossIntegrand p b r χ η hη F H s t α β x ∂μ :=
  WeightedGeneratorDualPairing.pairing_eq_integral b r κ (weight p η hη α β) hχ (F α.1 α.2) (H α.1 α.2) s t
    _ (Z β.1 β.2) (hZ β.1 β.2)

include hχ hZ in
theorem reaction_component_integrable (α β : Pair) :
    Integrable (reactionComponent p b r χ η hη F H s t α β) μ := by
  have hi := WeightedGeneratorDualPairing.single_integrable b r κ (weight p η hη α β) hχ
    (H α.1 α.2) (s-t) (fun x => F β.1 β.2 x-H β.1 β.2 x) (Z β.1 β.2) (hZ β.1 β.2)
  apply hi.congr
  filter_upwards [Lp.coeFn_sub s t] with x hσ
  dsimp only [WeightedGeneratorDualPairing.singleIntegrand,reactionComponent]
  rw [hσ]
  rfl

include hχ hZ in
theorem reaction_integrable : Integrable (reaction p b r χ η hη F H s t) μ :=
  integrable_finsetSum Finset.univ (fun α _ => integrable_finsetSum Finset.univ
    (fun β _ => reaction_component_integrable p b r χ η hχ hη F H s t Z hZ α β))

include hskew in
theorem cross_sum_ae_reaction : (fun x => ∑ α : Pair,∑ β : Pair,crossIntegrand p b r χ η hη F H s t α β x) =ᵐ[μ]
    reaction p b r χ η hη F H s t := by
  filter_upwards [hskew] with x hs
  have hβ (α β : Pair) : (weight p η hη α β).scalar.value x=(weight p η hη β α).scalar.value x :=
    MetricCurvatureCoefficientData.transpose_pairs p η hη α.1 α.2 β.1 β.2 x
  have he := MetricCurvatureGeneratorAlgebra.weighted_difference
    (fun α β : Pair => (weight p η hη α β).scalar.value x) hβ
    (fun α : Pair => F α.1 α.2 x) (fun α : Pair => H α.1 α.2 x) (s x) (t x) hs
  have hm := congrArg (fun y : ℝ => χ x^2*y) he
  simpa only [crossIntegrand,WeightedGeneratorDualPairing.integrand,reaction,reactionComponent,
    MetricCurvatureGeneratorAlgebra.weighted,BumpScalarProductData.data_value,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc] using hm

include hZ hskew in
theorem sum_pairing_eq_reaction :
    (∑ α : Pair,∑ β : Pair,pairing p b r χ η hχ hη F H s t Z α β)=
      ∫ x,reaction p b r χ η hη F H s t x ∂μ := by
  calc
    _ = ∑ α : Pair,∑ β : Pair,∫ x,crossIntegrand p b r χ η hη F H s t α β x ∂μ :=
      Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl
        (fun β _ => pairing_eq_integral p b r χ η hχ hη F H s t Z hZ α β))
    _ = ∫ x,∑ α : Pair,∑ β : Pair,crossIntegrand p b r χ η hη F H s t α β x ∂μ := by
      rw [integral_finsetSum Finset.univ (fun α _ => integrable_finsetSum Finset.univ
        (fun β _ => cross_integrable p b r χ η hχ hη F H s t Z hZ α β))]
      exact Finset.sum_congr rfl (fun α _ => (integral_finsetSum Finset.univ
        (fun β _ => cross_integrable p b r χ η hχ hη F H s t Z hZ α β)).symm)
    _ = _ := integral_congr_ae (cross_sum_ae_reaction p b r χ η hη F H s t hskew)

include hone in
theorem reaction_eq_raw (x : Domain) : reaction p b r χ η hη F H s t x=χ x^2*
    MetricCurvatureGeneratorAlgebra.weighted
      (fun α β : Pair => MetricCurvatureFluxCoefficients.coefficient p α.1 α.2 β.1 β.2 x)
      (fun α : Pair => ⁅H α.1 α.2 x,s x-t x⁆) (fun β : Pair => F β.1 β.2 x-H β.1 β.2 x) := by
  simp only [reaction,MetricCurvatureGeneratorAlgebra.weighted,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  let Q := inner ℝ ⁅H α.1 α.2 x,s x-t x⁆ (F β.1 β.2 x-H β.1 β.2 x)
  change χ x^2*MetricCurvatureCoefficientData.field p η α.1 α.2 β.1 β.2 x*Q=
    χ x^2*(MetricCurvatureFluxCoefficients.coefficient p α.1 α.2 β.1 β.2 x*Q)
  calc
    _ = (χ x*Q)*(χ x*MetricCurvatureCoefficientData.field p η α.1 α.2 β.1 β.2 x) := by ring
    _ = (χ x*Q)*(χ x*MetricCurvatureFluxCoefficients.coefficient p α.1 α.2 β.1 β.2 x) :=
      congrArg (fun v : ℝ => (χ x*Q)*v) (MetricCurvatureCoefficientData.weighted_value p η χ hone α.1 α.2 β.1 β.2 x)
    _ = _ := by ring

end
end YangMillsUniqueness.Geometry.MetricGeneratorPairing
