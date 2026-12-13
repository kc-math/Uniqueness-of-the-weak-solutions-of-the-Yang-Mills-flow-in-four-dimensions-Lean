import YangMillsUniqueness.Spatial.WeakCoulombAlignment
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Order.Compact

/-!
# Actual positive chart densities on compact coordinate closures

The positive lower and upper constants are the actual extrema of the
continuous density. They imply measure domination in both directions,
equivalent null sets, genuine Lp equivalence and the exact weighted
Bochner integral. No measure-comparison estimate is assumed.
-/

namespace YangMillsUniqueness.Geometry.ChartMetricDensity
noncomputable section
open MeasureTheory Set Filter Spatial.WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000

def lower (j : Domain → ℝ) (K : Set Domain) : ℝ := sInf (j '' K)
def upper (j : Domain → ℝ) (K : Set Domain) : ℝ := sSup (j '' K)
def measure (j : Domain → ℝ) (U : Set Domain) : Measure Domain :=
  (domainMeasure U).withDensity (fun x => ENNReal.ofReal (j x))

variable {j : Domain → ℝ} {K U : Set Domain}

theorem lower_pos (hK : IsCompact K) (hne : K.Nonempty) (hj : Continuous j)
    (hpos : ∀ x∈K,0<j x) : 0<lower j K := by
  obtain ⟨x,hx,he⟩ := (hK.image hj).sInf_mem (hne.image j)
  change 0<sInf (j '' K)
  rw [← he]
  exact hpos x hx

theorem upper_pos (hK : IsCompact K) (hne : K.Nonempty) (hj : Continuous j)
    (hpos : ∀ x∈K,0<j x) : 0<upper j K := by
  obtain ⟨x,hx,he⟩ := (hK.image hj).sSup_mem (hne.image j)
  change 0<sSup (j '' K)
  rw [← he]
  exact hpos x hx

theorem lower_le (hK : IsCompact K) (hj : Continuous j) {x : Domain} (hx : x∈K) :
    lower j K≤j x := csInf_le (hK.image hj).bddBelow (mem_image_of_mem j hx)

theorem le_upper (hK : IsCompact K) (hj : Continuous j) {x : Domain} (hx : x∈K) :
    j x≤upper j K := le_csSup (hK.image hj).bddAbove (mem_image_of_mem j hx)

theorem lower_smul_le (hK : IsCompact K) (hj : Continuous j)
    (hU : MeasurableSet U) (hUK : U⊆K) :
    ENNReal.ofReal (lower j K) • domainMeasure U≤measure j U := by
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hU] with x hx
  exact ENNReal.ofReal_le_ofReal (lower_le hK hj (hUK hx))

theorem measure_le_upper_smul (hK : IsCompact K) (hj : Continuous j)
    (hU : MeasurableSet U) (hUK : U⊆K) :
    measure j U≤ENNReal.ofReal (upper j K) • domainMeasure U := by
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hU] with x hx
  exact ENNReal.ofReal_le_ofReal (le_upper hK hj (hUK hx))

theorem euclidean_le_inverse_lower_smul (hK : IsCompact K) (hne : K.Nonempty) (hj : Continuous j)
    (hpos : ∀ x∈K,0<j x) (hU : MeasurableSet U) (hUK : U⊆K) :
    domainMeasure U≤ENNReal.ofReal ((lower j K)⁻¹) • measure j U := by
  have hm := lower_pos hK hne hj hpos
  have hm0 : ENNReal.ofReal (lower j K)≠0 := (ENNReal.ofReal_pos.mpr hm).ne'
  rw [ENNReal.ofReal_inv_of_pos hm]
  calc
    domainMeasure U=(ENNReal.ofReal (lower j K))⁻¹ •
        (ENNReal.ofReal (lower j K) • domainMeasure U) := by
      rw [smul_smul,ENNReal.inv_mul_cancel hm0 ENNReal.ofReal_ne_top,one_smul]
    _ ≤ _ := by
      intro s
      exact mul_le_mul_right ((lower_smul_le hK hj hU hUK) s) _

theorem measure_absolutelyContinuous : measure j U≪domainMeasure U :=
  withDensity_absolutelyContinuous _ _

theorem euclidean_absolutelyContinuous (hj : Continuous j) (hU : MeasurableSet U)
    (hpos : ∀ x∈U,0<j x) : domainMeasure U≪measure j U := by
  apply withDensity_absolutelyContinuous' (hj.measurable.ennreal_ofReal.aemeasurable)
  filter_upwards [ae_restrict_mem hU] with x hx
  exact (ENNReal.ofReal_pos.mpr (hpos x hx)).ne'

theorem ae_iff (hj : Continuous j) (hU : MeasurableSet U) (hpos : ∀ x∈U,0<j x)
    {P : Domain → Prop} : (∀ᵐ x ∂measure j U,P x)↔∀ᵐ x ∂domainMeasure U,P x :=
  ⟨fun h => (euclidean_absolutelyContinuous hj hU hpos).ae_le h,
    fun h => (measure_absolutelyContinuous (j := j) (U := U)).ae_le h⟩

variable {V : Type*} [NormedAddCommGroup V]

theorem memLp_weighted {p : ℝ≥0∞} {f : Domain → V} (hK : IsCompact K) (hj : Continuous j)
    (hU : MeasurableSet U) (hUK : U⊆K) (hf : MemLp f p (domainMeasure U)) :
    MemLp f p (measure j U) :=
  hf.of_measure_le_smul ENNReal.ofReal_ne_top (measure_le_upper_smul hK hj hU hUK)

theorem memLp_euclidean {p : ℝ≥0∞} {f : Domain → V} (hK : IsCompact K) (hne : K.Nonempty)
    (hj : Continuous j) (hpos : ∀ x∈K,0<j x) (hU : MeasurableSet U) (hUK : U⊆K)
    (hf : MemLp f p (measure j U)) : MemLp f p (domainMeasure U) :=
  hf.of_measure_le_smul ENNReal.ofReal_ne_top (euclidean_le_inverse_lower_smul hK hne hj hpos hU hUK)

theorem memLp_iff {p : ℝ≥0∞} {f : Domain → V} (hK : IsCompact K) (hne : K.Nonempty)
    (hj : Continuous j) (hpos : ∀ x∈K,0<j x) (hU : MeasurableSet U) (hUK : U⊆K) :
    MemLp f p (measure j U)↔MemLp f p (domainMeasure U) :=
  ⟨memLp_euclidean hK hne hj hpos hU hUK,memLp_weighted hK hj hU hUK⟩

variable [NormedSpace ℝ V]

theorem integral_weighted (hj : Continuous j) (hU : MeasurableSet U) (hpos : ∀ x∈U,0≤j x)
    (f : Domain → V) :
    (∫ x,f x ∂measure j U)=∫ x,j x • f x ∂domainMeasure U := by
  rw [measure,integral_withDensity_eq_integral_toReal_smul hj.measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hU] with x hx
  rw [ENNReal.toReal_ofReal (hpos x hx)]

end
end YangMillsUniqueness.Geometry.ChartMetricDensity
