import YangMillsUniqueness.Geometry.ChartMetricLp
import YangMillsUniqueness.Geometry.HilbertCurvature
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-!
# The actual determinant volume density of a coordinate metric

A continuous positive-definite four-dimensional Gram field gives the
literal density sqrt(det g). Compact coordinate closures supply actual
positive extrema and hence faithful L2 classes with two-sided bounds.
The energy here uses the Euclidean coordinate coefficient norm weighted
by this density; contraction with the inverse metric is a separate step.
No pullback identity for a manifold volume measure is asserted.
-/

namespace YangMillsUniqueness.Geometry.ChartMetricGram
noncomputable section
open MeasureTheory Set Filter Spatial.WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

abbrev GramField := Domain → Matrix (Fin 4) (Fin 4) ℝ
def density (g : GramField) (x : Domain) : ℝ := Real.sqrt (g x).det
def volume (g : GramField) (U : Set Domain) : Measure Domain := ChartMetricDensity.measure (density g) U

theorem continuous_density {g : GramField} (hg : Continuous g) : Continuous (density g) :=
  Real.continuous_sqrt.comp hg.matrix_det

theorem density_pos {g : GramField} {x : Domain} (hg : (g x).PosDef) : 0<density g x :=
  Real.sqrt_pos.mpr hg.det_pos

theorem density_nonneg (g : GramField) (x : Domain) : 0≤density g x := Real.sqrt_nonneg _

variable {g : GramField} {K U : Set Domain}
variable (hK : IsCompact K) (hne : K.Nonempty) (hg : Continuous g)
variable (hpos : ∀ x∈K,(g x).PosDef) (hU : MeasurableSet U) (hUK : U⊆K)

include hK hne hg hpos in
theorem lower_pos : 0<ChartMetricDensity.lower (density g) K :=
  ChartMetricDensity.lower_pos hK hne (continuous_density hg) (fun x hx => density_pos (hpos x hx))

include hK hne hg hpos in
theorem upper_pos : 0<ChartMetricDensity.upper (density g) K :=
  ChartMetricDensity.upper_pos hK hne (continuous_density hg) (fun x hx => density_pos (hpos x hx))

include hK hg hU hUK in
theorem measure_bounds :
    ENNReal.ofReal (ChartMetricDensity.lower (density g) K) • domainMeasure U≤volume g U ∧
      volume g U≤ENNReal.ofReal (ChartMetricDensity.upper (density g) K) • domainMeasure U :=
  ⟨ChartMetricDensity.lower_smul_le hK (continuous_density hg) hU hUK,
    ChartMetricDensity.measure_le_upper_smul hK (continuous_density hg) hU hUK⟩

include hg hpos hU hUK in
theorem ae_iff {P : Domain → Prop} : (∀ᵐ x ∂volume g U,P x)↔∀ᵐ x ∂domainMeasure U,P x :=
  ChartMetricDensity.ae_iff (continuous_density hg) hU (fun x hx => density_pos (hpos x (hUK hx)))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def equivalence : Lp V 2 (domainMeasure U) ≃L[ℝ] Lp V 2 (volume g U) :=
  ChartMetricLp.equivalence hK hne (continuous_density hg) (fun x hx => density_pos (hpos x hx)) hU hUK

theorem equivalence_ae (q : Lp V 2 (domainMeasure U)) :
    equivalence hK hne hg hpos hU hUK q =ᵐ[volume g U] q :=
  ChartMetricLp.equivalence_ae hK hne (continuous_density hg) (fun x hx => density_pos (hpos x hx)) hU hUK q

theorem norm_equivalence_le (q : Lp V 2 (domainMeasure U)) :
    ‖equivalence hK hne hg hpos hU hUK q‖≤Real.sqrt (ChartMetricDensity.upper (density g) K)*‖q‖ :=
  ChartMetricLp.norm_toWeighted_two_le hK hne (continuous_density hg) (fun x hx => density_pos (hpos x hx)) hU hUK q

theorem norm_equivalence_ge (q : Lp V 2 (domainMeasure U)) :
    Real.sqrt (ChartMetricDensity.lower (density g) K)*‖q‖≤‖equivalence hK hne hg hpos hU hUK q‖ := by
  have hm := lower_pos hK hne hg hpos
  have hi := ChartMetricLp.norm_toEuclidean_two_le hK hne (continuous_density hg)
    (fun x hx => density_pos (hpos x hx)) hU hUK
    (ChartMetricLp.toWeighted hK (continuous_density hg) hU hUK 2 q)
  rw [ChartMetricLp.toEuclidean_toWeighted] at hi
  have he : Real.sqrt (ChartMetricDensity.lower (density g) K)*
      Real.sqrt ((ChartMetricDensity.lower (density g) K)⁻¹)=1 := by
    rw [← Real.sqrt_mul hm.le,mul_inv_cancel₀ hm.ne',Real.sqrt_one]
  calc
    _ ≤ Real.sqrt (ChartMetricDensity.lower (density g) K)*
        (Real.sqrt ((ChartMetricDensity.lower (density g) K)⁻¹)*
          ‖ChartMetricLp.toWeighted hK (continuous_density hg) hU hUK 2 q‖) :=
      mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg _)
    _ = _ := by rw [← mul_assoc,he,one_mul]; rfl

include hg hU in
theorem integral_volume (f : Domain → V) :
    (∫ x,f x ∂volume g U)=∫ x,density g x • f x ∂domainMeasure U :=
  ChartMetricDensity.integral_weighted (continuous_density hg) hU (fun x _ => density_nonneg g x) f

theorem weighted_energy_eq (q : Lp V 2 (domainMeasure U)) :
    (∫ x,‖equivalence hK hne hg hpos hU hUK q x‖^2 ∂volume g U)=
      ∫ x,density g x*‖q x‖^2 ∂domainMeasure U := by
  calc
    _ = ∫ x,‖q x‖^2 ∂volume g U := by
      apply integral_congr_ae
      filter_upwards [equivalence_ae hK hne hg hpos hU hUK q] with x hx
      rw [hx]
    _ = _ := by simpa only [smul_eq_mul] using integral_volume hg hU (fun x => ‖q x‖^2)

end
end YangMillsUniqueness.Geometry.ChartMetricGram
