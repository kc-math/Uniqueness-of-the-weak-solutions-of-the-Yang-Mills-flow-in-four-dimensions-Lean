import YangMillsUniqueness.Spatial.ParametricCoulombData
import YangMillsUniqueness.Spatial.ThirdSobolevLogarithm
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Strict derivatives of the actual connection and source perturbations

All three varying fields are supplied by bounded linear maps from an
arbitrary real normed parameter space. Actual Holder multiplication and
the actual Sobolev exponential show that the coefficient correction has
zero strict derivative at zero, whereas conjugation of the source has
the literal source map as its strict derivative.
-/

namespace YangMillsUniqueness.Spatial.ParametricCoulombDifferential
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph NonlinearCoulombData ThirdSobolevProductDataLp
open ParametricCoulombData
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 12) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 12 3 := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num⟩
local instance : ENNReal.HolderTriple (12 : ℝ≥0∞) 4 3 := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

private theorem bilinear_both_zero
    {V E F H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : E →L[ℝ] F →L[ℝ] H) {f : V → E} {g : V → F}
    {df : V →L[ℝ] E} {dg : V →L[ℝ] F}
    (hf : HasStrictFDerivAt f df 0) (hg : HasStrictFDerivAt g dg 0)
    (hf0 : f 0=0) (hg0 : g 0=0) :
    HasStrictFDerivAt (fun v => B (f v) (g v)) (0 : V →L[ℝ] H) 0 := by
  convert B.hasStrictFDerivAt_of_bilinear hf hg using 1
  ext v
  change 0 = B (f 0) (dg v)+B (df v) (g 0)
  simp [hf0,hg0]

private theorem bilinear_left_zero
    {V E F H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : E →L[ℝ] F →L[ℝ] H) {f : V → E} {g : V → F} {dg : V →L[ℝ] F}
    (hf : HasStrictFDerivAt f (0 : V →L[ℝ] E) 0) (hg : HasStrictFDerivAt g dg 0) (hf0 : f 0=0) :
    HasStrictFDerivAt (fun v => B (f v) (g v)) (0 : V →L[ℝ] H) 0 := by
  convert B.hasStrictFDerivAt_of_bilinear hf hg using 1
  ext v
  change 0 = B (f 0) (dg v)+B 0 (g 0)
  simp [hf0]

private theorem bilinear_right_zero
    {V E F H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : E →L[ℝ] F →L[ℝ] H) {f : V → E} {g : V → F} {df : V →L[ℝ] E}
    (hf : HasStrictFDerivAt f df 0) (hg : HasStrictFDerivAt g (0 : V →L[ℝ] F) 0) (hg0 : g 0=0) :
    HasStrictFDerivAt (fun v => B (f v) (g v)) (0 : V →L[ℝ] H) 0 := by
  convert B.hasStrictFDerivAt_of_bilinear hf hg using 1
  ext v
  change 0 = B (f 0) 0+B (df v) (g 0)
  simp [hg0]

variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

theorem componentL_unit (i : Fin 4) :
    ThirdSobolevDrift.componentL (rank := rank) c hr i (ThirdSobolevAlgebra.unit c) = 0 := by
  apply Lp.ext
  filter_upwards [ThirdSobolevDrift.componentTwelve_gradient_ae c hr i (ThirdSobolevAlgebra.unit c),
    Lp.coeFn_zero (E := CoefficientFiber rank) (p := (3 : ℝ≥0∞)) (μ := domainMeasure (ball c r)),
    Lp.coeFn_zero (E := MatrixFiber rank) (p := (12 : ℝ≥0∞)) (μ := domainMeasure (ball c r))]
      with x hd h0 hz
  change ThirdSobolevDrift.componentTwelve c hr i (ThirdSobolevAlgebra.unit c) x = _
  rw [hd]
  simp only [ThirdSobolevAlgebra.unit,ThirdSobolevExt.gradient_constant,h0,hz,Pi.zero_apply,PiLp.zero_apply]

theorem mul_unit_left (g : MatrixThree rank c r) :
    mulLp (domainMeasure (ball c r)) ∞ 3 3
      (ThirdSobolevBounded.valueInfinityL c hr (ThirdSobolevAlgebra.unit c)) g = g := by
  apply Lp.ext
  filter_upwards [mulLp_ae (domainMeasure (ball c r)) ∞ 3 3
      (ThirdSobolevBounded.valueInfinityL c hr (ThirdSobolevAlgebra.unit c)) g,
    ThirdSobolevBounded.valueInfinityL_ae (rank := rank) c hr (ThirdSobolevAlgebra.unit c),
    ThirdSobolevAlgebra.unit_ae (rank := rank) c (r := r)] with x hm hv hu
  exact hm.trans (by rw [hv,hu,one_mul])

theorem mul_unit_right (g : MatrixThree rank c r) :
    mulLp (domainMeasure (ball c r)) 3 ∞ 3 g
      (ThirdSobolevBounded.valueInfinityL c hr (ThirdSobolevAlgebra.unit c)) = g := by
  apply Lp.ext
  filter_upwards [mulLp_ae (domainMeasure (ball c r)) 3 ∞ 3 g
      (ThirdSobolevBounded.valueInfinityL c hr (ThirdSobolevAlgebra.unit c)),
    ThirdSobolevBounded.valueInfinityL_ae (rank := rank) c hr (ThirdSobolevAlgebra.unit c),
    ThirdSobolevAlgebra.unit_ae (rank := rank) c (r := r)] with x hm hv hu
  exact hm.trans (by rw [hv,hu,mul_one])

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem exponential_comp_strict_zero (J : V →L[ℝ] Space rank c r) :
    HasStrictFDerivAt (fun v => ThirdSobolevAlgebra.exponential c hr (J v)) J 0 := by
  have he : HasStrictFDerivAt (ThirdSobolevAlgebra.exponential c hr)
      (ContinuousLinearMap.id ℝ (Space rank c r)) (J (0 : V)) := by
    simpa only [map_zero] using ThirdSobolevLogarithm.exponential_strict_zero (rank := rank) c hr
  simpa only [ContinuousLinearMap.id_comp] using he.comp (0 : V) J.hasStrictFDerivAt

theorem exponential_neg_comp_strict_zero (J : V →L[ℝ] Space rank c r) :
    HasStrictFDerivAt (fun v => ThirdSobolevAlgebra.exponential c hr (-J v)) (-J) 0 := by
  exact exponential_comp_strict_zero c hr (-J)

theorem coefficientTerm_strict_zero (b : V →L[ℝ] Coefficient rank c r)
    (J : V →L[ℝ] Space rank c r) :
    HasStrictFDerivAt (fun v => coefficientTerm c hr (b v)
      (ThirdSobolevAlgebra.exponential c hr (-J v)) (ThirdSobolevAlgebra.exponential c hr (J v)))
      (0 : V →L[ℝ] MatrixThree rank c r) 0 := by
  let T := fun v => ThirdSobolevAlgebra.exponential c hr (-J v)
  let S := fun v => ThirdSobolevAlgebra.exponential c hr (J v)
  have hT := exponential_neg_comp_strict_zero c hr J
  have hS := exponential_comp_strict_zero c hr J
  have ht0 : T 0=ThirdSobolevAlgebra.unit c := by simp [T]
  have hs0 : S 0=ThirdSobolevAlgebra.unit c := by simp [S]
  have hi (i : Fin 4) : HasStrictFDerivAt (fun v => coefficientEntry c hr (b v) (T v) (S v) i)
      (0 : V →L[ℝ] MatrixThree rank c r) 0 := by
    have hb := (coefficientComponent (rank := rank) c i).hasStrictFDerivAt.comp (0 : V) b.hasStrictFDerivAt
    have hDT := (ThirdSobolevDrift.componentL (rank := rank) c hr i).hasStrictFDerivAt.comp (0 : V) hT
    have hDS := (ThirdSobolevDrift.componentL (rank := rank) c hr i).hasStrictFDerivAt.comp (0 : V) hS
    have hTv := (ThirdSobolevBounded.valueInfinityL (rank := rank) c hr).hasStrictFDerivAt.comp (0 : V) hT
    have hSv := (ThirdSobolevBounded.valueInfinityL (rank := rank) c hr).hasStrictFDerivAt.comp (0 : V) hS
    have hR := bilinear_both_zero (mulLp (rank := rank) (domainMeasure (ball c r)) 12 4 3)
      hDT hb (by change ThirdSobolevDrift.componentL c hr i (T 0)=0; rw [ht0,componentL_unit])
      (by simp only [map_zero])
    have hL := bilinear_both_zero (mulLp (rank := rank) (domainMeasure (ball c r)) 4 12 3)
      hb hDS (by simp only [map_zero])
      (by change ThirdSobolevDrift.componentL c hr i (S 0)=0; rw [hs0,componentL_unit])
    have hR' := bilinear_left_zero (mulLp (rank := rank) (domainMeasure (ball c r)) 3 ∞ 3) hR hSv
      (by simp only [map_zero])
    have hL' := bilinear_right_zero (mulLp (rank := rank) (domainMeasure (ball c r)) ∞ 3 3) hTv hL
      (by simp only [map_zero,zero_apply])
    simpa only [T,S,coefficientEntry,zero_add,Pi.add_def] using hR'.add hL'
  have hsum := HasStrictFDerivAt.sum (u := Finset.univ) (fun i _ => hi i)
  have hsumFn : (∑ i : Fin 4, fun v => coefficientEntry c hr (b v) (T v) (S v) i) =
      (fun v => coefficientTerm c hr (b v) (T v) (S v)) := by
    funext v
    simp only [coefficientTerm,Finset.sum_apply]
  rw [hsumFn] at hsum
  simpa only [T,S,Finset.sum_const_zero] using hsum

theorem sourceTerm_strict_zero (g : V →L[ℝ] MatrixThree rank c r)
    (J : V →L[ℝ] Space rank c r) :
    HasStrictFDerivAt (fun v => sourceTerm c hr (g v)
      (ThirdSobolevAlgebra.exponential c hr (-J v)) (ThirdSobolevAlgebra.exponential c hr (J v))) g 0 := by
  have hT := exponential_neg_comp_strict_zero c hr J
  have hS := exponential_comp_strict_zero c hr J
  have hTv := (ThirdSobolevBounded.valueInfinityL (rank := rank) c hr).hasStrictFDerivAt.comp (0 : V) hT
  have hSv := (ThirdSobolevBounded.valueInfinityL (rank := rank) c hr).hasStrictFDerivAt.comp (0 : V) hS
  have hL : HasStrictFDerivAt (fun v => mulLp (domainMeasure (ball c r)) ∞ 3 3
      (ThirdSobolevBounded.valueInfinityL c hr (ThirdSobolevAlgebra.exponential c hr (-J v))) (g v)) g 0 := by
    convert (mulLp (rank := rank) (domainMeasure (ball c r)) ∞ 3 3).hasStrictFDerivAt_of_bilinear hTv g.hasStrictFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro v
    change g v = mulLp (domainMeasure (ball c r)) ∞ 3 3
      (ThirdSobolevBounded.valueInfinityL c hr (ThirdSobolevAlgebra.exponential c hr (-J 0))) (g v) + _
    simp only [map_zero,neg_zero,ThirdSobolevAlgebra.exponential_zero,mul_unit_left]
    change g v = g v+0
    rw [add_zero]
  convert (mulLp (rank := rank) (domainMeasure (ball c r)) 3 ∞ 3).hasStrictFDerivAt_of_bilinear hL hSv using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    change g v = mulLp (domainMeasure (ball c r)) 3 ∞ 3
      (mulLp (domainMeasure (ball c r)) ∞ 3 3
        (ThirdSobolevBounded.valueInfinityL c hr (ThirdSobolevAlgebra.exponential c hr (-J 0))) (g 0)) _ +
      mulLp (domainMeasure (ball c r)) 3 ∞ 3 (g v)
        (ThirdSobolevBounded.valueInfinityL c hr (ThirdSobolevAlgebra.exponential c hr (J 0)))
    simp only [map_zero,neg_zero,ThirdSobolevAlgebra.exponential_zero,zero_apply,
      mul_unit_right,zero_add]

end
end YangMillsUniqueness.Spatial.ParametricCoulombDifferential
