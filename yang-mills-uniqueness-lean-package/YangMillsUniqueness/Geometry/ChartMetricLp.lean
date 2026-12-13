import YangMillsUniqueness.Geometry.ChartMetricDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Faithful Lp transport under the constructed chart density

The actual Lp classes have the same almost-everywhere representatives.
Their inverse maps and the sharp square-root density constants are
proved. At exponent two they form an actual continuous linear equivalence.
-/

namespace YangMillsUniqueness.Geometry.ChartMetricLp
noncomputable section
open MeasureTheory Set Filter Spatial.WeakCoulombAlignment ChartMetricDensity
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {V : Type*} [NormedAddCommGroup V]
variable {j : Domain → ℝ} {K U : Set Domain}

def toWeighted (hK : IsCompact K) (hj : Continuous j) (hU : MeasurableSet U) (hUK : U⊆K)
    (p : ℝ≥0∞) [Fact (1≤p)] (q : Lp V p (domainMeasure U)) : Lp V p (ChartMetricDensity.measure j U) :=
  (memLp_weighted hK hj hU hUK (Lp.memLp q)).toLp q

theorem toWeighted_ae (hK : IsCompact K) (hj : Continuous j) (hU : MeasurableSet U) (hUK : U⊆K)
    (p : ℝ≥0∞) [Fact (1≤p)] (q : Lp V p (domainMeasure U)) :
    toWeighted hK hj hU hUK p q =ᵐ[ChartMetricDensity.measure j U] q :=
  (memLp_weighted hK hj hU hUK (Lp.memLp q)).coeFn_toLp

def toEuclidean (hK : IsCompact K) (hne : K.Nonempty) (hj : Continuous j) (hpos : ∀x∈K,0<j x)
    (hU : MeasurableSet U) (hUK : U⊆K) (p : ℝ≥0∞) [Fact (1≤p)]
    (q : Lp V p (ChartMetricDensity.measure j U)) : Lp V p (domainMeasure U) :=
  (memLp_euclidean hK hne hj hpos hU hUK (Lp.memLp q)).toLp q

theorem toEuclidean_ae (hK : IsCompact K) (hne : K.Nonempty) (hj : Continuous j) (hpos : ∀x∈K,0<j x)
    (hU : MeasurableSet U) (hUK : U⊆K) (p : ℝ≥0∞) [Fact (1≤p)]
    (q : Lp V p (ChartMetricDensity.measure j U)) :
    toEuclidean hK hne hj hpos hU hUK p q =ᵐ[domainMeasure U] q :=
  (memLp_euclidean hK hne hj hpos hU hUK (Lp.memLp q)).coeFn_toLp

theorem toEuclidean_toWeighted (hK : IsCompact K) (hne : K.Nonempty) (hj : Continuous j)
    (hpos : ∀x∈K,0<j x) (hU : MeasurableSet U) (hUK : U⊆K)
    (p : ℝ≥0∞) [Fact (1≤p)] (q : Lp V p (domainMeasure U)) :
    toEuclidean hK hne hj hpos hU hUK p (toWeighted hK hj hU hUK p q)=q := by
  apply Lp.ext
  exact (toEuclidean_ae hK hne hj hpos hU hUK p _).trans
    ((ChartMetricDensity.ae_iff hj hU (fun x hx => hpos x (hUK hx))).mp (toWeighted_ae hK hj hU hUK p q))

theorem toWeighted_toEuclidean (hK : IsCompact K) (hne : K.Nonempty) (hj : Continuous j)
    (hpos : ∀x∈K,0<j x) (hU : MeasurableSet U) (hUK : U⊆K)
    (p : ℝ≥0∞) [Fact (1≤p)] (q : Lp V p (ChartMetricDensity.measure j U)) :
    toWeighted hK hj hU hUK p (toEuclidean hK hne hj hpos hU hUK p q)=q := by
  apply Lp.ext
  exact (toWeighted_ae hK hj hU hUK p _).trans
    ((ChartMetricDensity.measure_absolutelyContinuous (j := j) (U := U)).ae_eq
      (toEuclidean_ae hK hne hj hpos hU hUK p q))

private theorem sqrt_factor {C : ℝ} (hC : 0≤C) :
    (ENNReal.ofReal C^((1/(2 : ℝ≥0∞)).toReal)).toReal=Real.sqrt C := by
  rw [← ENNReal.toReal_rpow,ENNReal.toReal_ofReal hC]
  norm_num only [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat]
  exact (Real.sqrt_eq_rpow C).symm

private theorem norm_two_le_of_measure_le_smul {μ ν : Measure Domain} {C : ℝ}
    (hC : 0≤C) (hν : ν≤ENNReal.ofReal C • μ) (q : Lp V 2 μ) (q' : Lp V 2 ν)
    (hae : q' =ᵐ[ν] q) : ‖q'‖≤Real.sqrt C*‖q‖ := by
  have hle : eLpNorm q' 2 ν≤eLpNorm q 2 (ENNReal.ofReal C • μ) := by
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_mono_measure q hν
  have hfin := ((Lp.memLp q).smul_measure (c := ENNReal.ofReal C) ENNReal.ofReal_ne_top).ne
  have hreal := ENNReal.toReal_mono hfin hle
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num) q (ENNReal.ofReal C)
    (Lp.aestronglyMeasurable q),smul_eq_mul,ENNReal.toReal_mul,sqrt_factor hC] at hreal
  exact hreal

theorem norm_toWeighted_two_le (hK : IsCompact K) (hne : K.Nonempty) (hj : Continuous j)
    (hpos : ∀x∈K,0<j x) (hU : MeasurableSet U) (hUK : U⊆K) (q : Lp V 2 (domainMeasure U)) :
    ‖toWeighted hK hj hU hUK 2 q‖≤Real.sqrt (upper j K)*‖q‖ :=
  norm_two_le_of_measure_le_smul (upper_pos hK hne hj hpos).le (measure_le_upper_smul hK hj hU hUK)
    q _ (toWeighted_ae hK hj hU hUK 2 q)

theorem norm_toEuclidean_two_le (hK : IsCompact K) (hne : K.Nonempty) (hj : Continuous j)
    (hpos : ∀x∈K,0<j x) (hU : MeasurableSet U) (hUK : U⊆K)
    (q : Lp V 2 (ChartMetricDensity.measure j U)) :
    ‖toEuclidean hK hne hj hpos hU hUK 2 q‖≤Real.sqrt ((lower j K)⁻¹)*‖q‖ :=
  norm_two_le_of_measure_le_smul (inv_nonneg.mpr (lower_pos hK hne hj hpos).le)
    (euclidean_le_inverse_lower_smul hK hne hj hpos hU hUK) q _
    (toEuclidean_ae hK hne hj hpos hU hUK 2 q)

variable [NormedSpace ℝ V]

private def linearEquiv (hK : IsCompact K) (hne : K.Nonempty) (hj : Continuous j)
    (hpos : ∀x∈K,0<j x) (hU : MeasurableSet U) (hUK : U⊆K) :
    Lp V 2 (domainMeasure U) ≃ₗ[ℝ] Lp V 2 (ChartMetricDensity.measure j U) where
  toFun := toWeighted hK hj hU hUK 2
  invFun := toEuclidean hK hne hj hpos hU hUK 2
  left_inv := toEuclidean_toWeighted hK hne hj hpos hU hUK 2
  right_inv := toWeighted_toEuclidean hK hne hj hpos hU hUK 2
  map_add' q z := by
    apply Lp.ext
    filter_upwards [toWeighted_ae hK hj hU hUK 2 (q+z),toWeighted_ae hK hj hU hUK 2 q,
      toWeighted_ae hK hj hU hUK 2 z,Lp.coeFn_add (toWeighted hK hj hU hUK 2 q) (toWeighted hK hj hU hUK 2 z),
      (ChartMetricDensity.measure_absolutelyContinuous (j := j) (U := U)).ae_eq (Lp.coeFn_add q z)]
      with x hqz hq hz hout hin
    rw [hqz,hout,hin]
    change q x+z x=toWeighted hK hj hU hUK 2 q x+toWeighted hK hj hU hUK 2 z x
    rw [hq,hz]
  map_smul' s q := by
    apply Lp.ext
    filter_upwards [toWeighted_ae hK hj hU hUK 2 (s • q),toWeighted_ae hK hj hU hUK 2 q,
      Lp.coeFn_smul s (toWeighted hK hj hU hUK 2 q),
      (ChartMetricDensity.measure_absolutelyContinuous (j := j) (U := U)).ae_eq (Lp.coeFn_smul s q)]
      with x hsq hq hout hin
    change toWeighted hK hj hU hUK 2 (s • q) x=(s • toWeighted hK hj hU hUK 2 q) x
    rw [hsq,hout,hin]
    change s • q x=s • toWeighted hK hj hU hUK 2 q x
    rw [hq]

def equivalence (hK : IsCompact K) (hne : K.Nonempty) (hj : Continuous j)
    (hpos : ∀x∈K,0<j x) (hU : MeasurableSet U) (hUK : U⊆K) :
    Lp V 2 (domainMeasure U) ≃L[ℝ] Lp V 2 (ChartMetricDensity.measure j U) :=
  (linearEquiv hK hne hj hpos hU hUK).toContinuousLinearEquivOfBounds
    (Real.sqrt (upper j K)) (Real.sqrt ((lower j K)⁻¹))
    (norm_toWeighted_two_le hK hne hj hpos hU hUK)
    (norm_toEuclidean_two_le hK hne hj hpos hU hUK)

theorem equivalence_ae (hK : IsCompact K) (hne : K.Nonempty) (hj : Continuous j)
    (hpos : ∀x∈K,0<j x) (hU : MeasurableSet U) (hUK : U⊆K) (q : Lp V 2 (domainMeasure U)) :
    equivalence hK hne hj hpos hU hUK q =ᵐ[ChartMetricDensity.measure j U] q :=
  toWeighted_ae hK hj hU hUK 2 q

end
end YangMillsUniqueness.Geometry.ChartMetricLp
