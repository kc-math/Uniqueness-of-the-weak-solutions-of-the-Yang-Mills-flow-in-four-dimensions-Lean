import YangMillsUniqueness.Geometry.IntrinsicFourTensorEnergyTransport
import YangMillsUniqueness.Spatial.CompactScalarGradient

namespace YangMillsUniqueness.Geometry.IntrinsicWeightedScalarEnergy
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric
open IntrinsicThreeTensorChartTransport IntrinsicFourTensorEnergy
open scoped Bundle ENNReal ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

section FinitePair
variable {rank : ℕ} (w : NonlinearChartMeasure.Window) {J K : Type*} [Fintype K]
  (L R : K → J) (f : K → Domain → ℝ) (hf : ∀ z,ContinuousOn (f z) w.chart.source)
local notation "μ" => w.sourceMeasure

def pair (f : Domain → ℝ) (hf : ContinuousOn f w.chart.source)
    (q r : Lp (MatrixFiber rank) 2 μ) : ℝ := inner ℝ q (CompactScalarGradient.multiply w f hf 2 r)

theorem pair_ae (f : Domain → ℝ) (hf : ContinuousOn f w.chart.source) (q r : Lp (MatrixFiber rank) 2 μ) :
    (fun x => inner ℝ (q x) (CompactScalarGradient.multiply w f hf 2 r x)) =ᵐ[μ]
      fun x => f x*inner ℝ (q x) (r x) := by
  filter_upwards [CompactScalarGradient.multiply_ae w f hf 2 r] with x hx
  rw [hx,real_inner_smul_right]

theorem pair_integrable (f : Domain → ℝ) (hf : ContinuousOn f w.chart.source)
    (q r : Lp (MatrixFiber rank) 2 μ) : Integrable (fun x => f x*inner ℝ (q x) (r x)) μ :=
  (L2.integrable_inner (𝕜 := ℝ) q (CompactScalarGradient.multiply w f hf 2 r)).congr (pair_ae w f hf q r)

theorem pair_eq_integral (f : Domain → ℝ) (hf : ContinuousOn f w.chart.source)
    (q r : Lp (MatrixFiber rank) 2 μ) : pair w f hf q r=∫ x,f x*inner ℝ (q x) (r x) ∂μ := by
  rw [pair,L2.inner_def]
  exact integral_congr_ae (pair_ae w f hf q r)

def finiteEnergy (q : J → Lp (MatrixFiber rank) 2 μ) : ℝ := ∑ z : K,pair w (f z) (hf z) (q (L z)) (q (R z))

theorem finiteEnergy_zero : finiteEnergy (rank := rank) w L R f hf (fun _ : J => 0)=0 := by
  simp only [finiteEnergy,pair,inner_zero_left,Finset.sum_const_zero]

theorem finiteEnergy_eq_integral (q : J → Lp (MatrixFiber rank) 2 μ) :
    finiteEnergy w L R f hf q=∫ x,∑ z : K,f z x*inner ℝ (q (L z) x) (q (R z) x) ∂μ := by
  rw [integral_finsetSum _ (fun z _ => pair_integrable w (f z) (hf z) (q (L z)) (q (R z)))]
  exact Finset.sum_congr rfl (fun z _ => pair_eq_integral w (f z) (hf z) (q (L z)) (q (R z)))

theorem finiteEnergy_stronglyMeasurable {X : Type*} [MeasurableSpace X]
    (q : X → J → Lp (MatrixFiber rank) 2 μ) (hq : ∀ j,StronglyMeasurable (fun t => q t j)) :
    StronglyMeasurable (fun t => finiteEnergy w L R f hf (q t)) :=
  Finset.stronglyMeasurable_fun_sum Finset.univ (fun (z : K) _ =>
    (hq (L z)).inner ((CompactScalarGradient.multiply w (f z) (hf z) 2).continuous.comp_stronglyMeasurable (hq (R z))))
end FinitePair

abbrev Pair := Fin 4×Fin 4
abbrev Triple := Fin 4×Fin 4×Fin 4
abbrev Four := Fin 4×Triple
abbrev ThreeKey := Pair×Pair×Pair
abbrev FourKey := Pair×ThreeKey
def leftThree (z : ThreeKey) : Triple := (z.1.1,z.2.1.1,z.2.2.1)
def rightThree (z : ThreeKey) : Triple := (z.1.2,z.2.1.2,z.2.2.2)
def leftFour (z : FourKey) : Four := (z.1.1,leftThree z.2)
def rightFour (z : FourKey) : Four := (z.1.2,rightThree z.2)

section Metric
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p) (φ : Domain → ℝ) (hφ : ContinuousOn φ (chartAt Domain p).target)
local notation "μ" => domainMeasure s.U

def threeCoefficient (z : ThreeKey) (x : Domain) : ℝ :=
  RiemannianChartVolume.density p x*φ x*((metric p x)⁻¹ z.1.1 z.1.2*
    (metric p x)⁻¹ z.2.1.1 z.2.1.2*(metric p x)⁻¹ z.2.2.1 z.2.2.2)

include hφ in
theorem threeCoefficient_continuous (z : ThreeKey) : ContinuousOn (threeCoefficient (p := p) φ z) s.window.chart.source := by
  have hg (i j : Fin 4) := continuousOn_pi.mp (continuousOn_pi.mp (IntrinsicMetricPatch.Patch.inverse_continuousOn (p := p)) i) j
  have hρ : ContinuousOn (RiemannianChartVolume.density p) (chartAt Domain p).target :=
    (ManifoldTangentMetric.density_continuousOn p).congr (fun x hx => RiemannianChartVolume.density_eq p hx)
  exact (hρ.mul hφ).mul
    (((hg z.1.1 z.1.2).mul (hg z.2.1.1 z.2.1.2)).mul (hg z.2.2.1 z.2.2.2))

def fourCoefficient (z : FourKey) (x : Domain) : ℝ :=
  (metric p x)⁻¹ z.1.1 z.1.2*threeCoefficient (p := p) φ z.2 x

include hφ in
theorem fourCoefficient_continuous (z : FourKey) : ContinuousOn (fourCoefficient (p := p) φ z) s.window.chart.source :=
  (continuousOn_pi.mp (continuousOn_pi.mp (IntrinsicMetricPatch.Patch.inverse_continuousOn (p := p)) z.1.1) z.1.2).mul
    (threeCoefficient_continuous s φ hφ z.2)

def threeEnergy (q : Triple → Lp (MatrixFiber rank) 2 μ) : ℝ :=
  finiteEnergy s.window leftThree rightThree (threeCoefficient (p := p) φ) (threeCoefficient_continuous s φ hφ) q

def fourEnergy (q : Four → Lp (MatrixFiber rank) 2 μ) : ℝ :=
  finiteEnergy s.window leftFour rightFour (fourCoefficient (p := p) φ) (fourCoefficient_continuous s φ hφ) q

theorem threeEnergy_zero : threeEnergy (rank := rank) s φ hφ (fun _ : Triple => 0)=0 :=
  finiteEnergy_zero _ _ _ _ _

theorem fourEnergy_zero : fourEnergy (rank := rank) s φ hφ (fun _ : Four => 0)=0 :=
  finiteEnergy_zero _ _ _ _ _

theorem threeEnergy_eq_integral (q : Triple → Lp (MatrixFiber rank) 2 μ) :
    threeEnergy s φ hφ q=∫ x,RiemannianChartVolume.density p x*φ x*
      threeContraction ((metric p x)⁻¹) (fun k i j => q (k,i,j) x) (fun k i j => q (k,i,j) x) ∂μ := by
  rw [threeEnergy,finiteEnergy_eq_integral]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    simp only [Fintype.sum_prod_type,threeCoefficient,leftThree,rightThree,threeContraction,Finset.mul_sum,mul_assoc])

theorem fourEnergy_eq_integral (q : Four → Lp (MatrixFiber rank) 2 μ) :
    fourEnergy s φ hφ q=∫ x,RiemannianChartVolume.density p x*φ x*
      fourContraction ((metric p x)⁻¹) (fun n k i j => q (n,k,i,j) x) (fun n k i j => q (n,k,i,j) x) ∂μ := by
  rw [fourEnergy,finiteEnergy_eq_integral]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    simp only [Fintype.sum_prod_type,fourCoefficient,threeCoefficient,leftFour,rightFour,leftThree,rightThree,
      fourContraction,threeContraction,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro d _
    ring)

theorem threeEnergy_stronglyMeasurable {X : Type*} [MeasurableSpace X]
    (q : X → Triple → Lp (MatrixFiber rank) 2 μ) (hq : ∀ j,StronglyMeasurable (fun t => q t j)) :
    StronglyMeasurable (fun t => threeEnergy s φ hφ (q t)) :=
  finiteEnergy_stronglyMeasurable s.window leftThree rightThree _ _ q hq

theorem fourEnergy_stronglyMeasurable {X : Type*} [MeasurableSpace X]
    (q : X → Four → Lp (MatrixFiber rank) 2 μ) (hq : ∀ j,StronglyMeasurable (fun t => q t j)) :
    StronglyMeasurable (fun t => fourEnergy s φ hφ (q t)) :=
  finiteEnergy_stronglyMeasurable s.window leftFour rightFour _ _ q hq
end Metric

end
end YangMillsUniqueness.Geometry.IntrinsicWeightedScalarEnergy
