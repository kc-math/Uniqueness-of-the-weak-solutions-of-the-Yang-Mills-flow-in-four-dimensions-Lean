import YangMillsUniqueness.Analysis.ForcedSkewEstimate
import YangMillsUniqueness.Geometry.MatrixFiber
import YangMillsUniqueness.Gauge.MatrixEnergy
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The forced matrix overlap estimate

This connects the actual Frobenius matrix norm and skew cancellation to
the time-integral estimate (4.48). The forcing is the actual matrix
`Q σj - σi Q`; its norm is bounded by `‖σi‖ + ‖σj‖` using orthogonality
of the overlap matrix Q, rather than by a dimension-dependent ring norm.
The initial trace, interior derivative equations, and integrability of
temporal differences remain explicit regularity hypotheses.
-/

open Set MeasureTheory
open YangMillsUniqueness.Geometry

namespace YangMillsUniqueness.Gauge

variable {rank : ℕ}

/-- Left multiplication by an orthogonal matrix is an exact Frobenius isometry. -/
theorem norm_left_mul_orthogonal (Q A : MatrixFiber rank)
    (hQ : MatrixFiber.transpose Q * Q = 1) : ‖Q * A‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, MatrixFiber.inner_mul_left,
    ← mul_assoc, hQ, one_mul, real_inner_self_eq_norm_sq]

/-- Right multiplication by an orthogonal matrix is an exact Frobenius isometry. -/
theorem norm_right_mul_orthogonal (A Q : MatrixFiber rank)
    (hQ : Q * MatrixFiber.transpose Q = 1) : ‖A * Q‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, MatrixFiber.inner_mul_right,
    mul_assoc, hQ, mul_one, real_inner_self_eq_norm_sq]

/-- The actual Frobenius Hilbert pairing cancels the two skew velocity terms. -/
theorem inner_two_sided_skew_zero (H si sj : MatrixFiber rank)
    (hi : MatrixFiber.transpose si = -si) (hj : MatrixFiber.transpose sj = -sj) :
    inner ℝ H (H * sj - si * H) = 0 := by
  rw [MatrixFiber.inner_eq_trace]
  change frobeniusPair (MatrixFiber.toMatrix H)
    (MatrixFiber.toMatrix H * MatrixFiber.toMatrix sj -
      MatrixFiber.toMatrix si * MatrixFiber.toMatrix H) = 0
  apply frobenius_skew_difference_zero
  · exact congrArg MatrixFiber.toMatrix hi
  · exact congrArg MatrixFiber.toMatrix hj

/-- The forcing term in (4.45) is bounded without a rank-dependent constant. -/
theorem norm_overlap_forcing_le (Q σi σj : MatrixFiber rank)
    (hQleft : MatrixFiber.transpose Q * Q = 1)
    (hQright : Q * MatrixFiber.transpose Q = 1) :
    ‖Q * σj - σi * Q‖ ≤ ‖σi‖ + ‖σj‖ := by
  calc
    _ ≤ ‖Q * σj‖ + ‖σi * Q‖ := norm_sub_le _ _
    _ = ‖σi‖ + ‖σj‖ := by
      rw [norm_left_mul_orthogonal Q σj hQleft,
        norm_right_mul_orthogonal σi Q hQright, add_comm]

/-- Pointwise version of (4.48), derived from the actual forced matrix ODE.
The temporal differences may be unbounded at the initial time. -/
theorem overlap_norm_le_integral_temporal_difference
    {H Q si sj σi σj : ℝ → MatrixFiber rank} {a b : ℝ}
    (hH : ContinuousOn H (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (hσic : ContinuousOn σi (Ioo a b)) (hσjc : ContinuousOn σj (Ioo a b))
    (hσii : IntegrableOn σi (Icc a b)) (hσji : IntegrableOn σj (Icc a b))
    (hQleft : ∀ t ∈ Icc a b, MatrixFiber.transpose (Q t) * Q t = 1)
    (hQright : ∀ t ∈ Icc a b, Q t * MatrixFiber.transpose (Q t) = 1)
    (hsi : ∀ t ∈ Ioo a b, MatrixFiber.transpose (si t) = -(si t))
    (hsj : ∀ t ∈ Ioo a b, MatrixFiber.transpose (sj t) = -(sj t))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt H
      (H t * sj t - si t * H t + (Q t * σj t - σi t * Q t)) t)
    (hzero : H a = 0) :
    ∀ t ∈ Icc a b, ‖H t‖ ≤ ∫ u in a..t, (‖σi u‖ + ‖σj u‖) := by
  intro t ht
  have hab := ht.1.trans ht.2
  have hFc : ContinuousOn (fun u => Q u * σj u - σi u * Q u) (Ioo a b) :=
    ((hQ.mono Ioo_subset_Icc_self).mul hσjc).sub
      (hσic.mul (hQ.mono Ioo_subset_Icc_self))
  have hFi : IntegrableOn (fun u => Q u * σj u - σi u * Q u) (Icc a b) :=
    (hσji.continuousOn_mul hQ isCompact_Icc).sub
      (hσii.mul_continuousOn hQ isCompact_Icc)
  have hFint : IntervalIntegrable (fun u => ‖Q u * σj u - σi u * Q u‖) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hFi.norm
  have hb := norm_le_integral_of_zero_initial_orthogonal_velocity hH hderiv
    (fun u hu => inner_two_sided_skew_zero (H u) (si u) (sj u) (hsi u hu) (hsj u hu))
    hFc.norm hFint hzero t ht
  apply hb.trans
  apply intervalIntegral.integral_mono_on ht.1
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    exact (hFi.mono_set (Icc_subset_Icc_right ht.2)).norm
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    exact (hσii.mono_set (Icc_subset_Icc_right ht.2)).norm.add
      (hσji.mono_set (Icc_subset_Icc_right ht.2)).norm
  · intro u hu
    have hub : u ∈ Icc a b := ⟨hu.1, hu.2.trans ht.2⟩
    exact norm_overlap_forcing_le (Q u) (σi u) (σj u) (hQleft u hub) (hQright u hub)

/-- The pointwise squared overlap estimate obtained by Cauchy--Schwarz in
time. Spatial Minkowski and Poincare estimates are not assumed here. -/
theorem overlap_norm_sq_le_integrated_temporal_energy
    {H Q si sj σi σj : ℝ → MatrixFiber rank} {a b : ℝ}
    (hH : ContinuousOn H (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (hσic : ContinuousOn σi (Ioo a b)) (hσjc : ContinuousOn σj (Ioo a b))
    (hσi : MemLp σi 2 (volume.restrict (Icc a b)))
    (hσj : MemLp σj 2 (volume.restrict (Icc a b)))
    (hQleft : ∀ t ∈ Icc a b, MatrixFiber.transpose (Q t) * Q t = 1)
    (hQright : ∀ t ∈ Icc a b, Q t * MatrixFiber.transpose (Q t) = 1)
    (hsi : ∀ t ∈ Ioo a b, MatrixFiber.transpose (si t) = -(si t))
    (hsj : ∀ t ∈ Ioo a b, MatrixFiber.transpose (sj t) = -(sj t))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt H
      (H t * sj t - si t * H t + (Q t * σj t - σi t * Q t)) t)
    (hzero : H a = 0) :
    ∀ t ∈ Icc a b, ‖H t‖ ^ 2 ≤
      2 * (t - a) * ∫ u in a..t, (‖σi u‖ ^ 2 + ‖σj u‖ ^ 2) := by
  intro t ht
  have hb := overlap_norm_le_integral_temporal_difference hH hQ hσic hσjc
    (hσi.integrable (by norm_num)) (hσj.integrable (by norm_num))
    hQleft hQright hsi hsj hderiv hzero t ht
  have hσit : MemLp σi 2 (volume.restrict (Icc a t)) :=
    hσi.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right ht.2))
  have hσjt : MemLp σj 2 (volume.restrict (Icc a t)) :=
    hσj.mono_measure (Measure.restrict_mono_set _ (Icc_subset_Icc_right ht.2))
  have hg : MemLp (fun u => ‖σi u‖ + ‖σj u‖) 2 (volume.restrict (Icc a t)) :=
    hσit.norm.add hσjt.norm
  have hcs : (∫ u in a..t, (‖σi u‖ + ‖σj u‖)) ^ 2 ≤
      (t - a) * ∫ u in a..t, (‖σi u‖ + ‖σj u‖) ^ 2 := by
    have h := integral_norm_sq_le_length_mul_integral_sq ht.1 hg
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using h
  have hgi : IntervalIntegrable (fun u => (‖σi u‖ + ‖σj u‖) ^ 2) volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    change Integrable (fun u => (‖σi u‖ + ‖σj u‖) ^ 2) (volume.restrict (Icc a t))
    simpa only [Real.norm_eq_abs, sq_abs] using hg.integrable_norm_pow (by decide : 2 ≠ 0)
  have hsi2 : IntervalIntegrable (fun u => ‖σi u‖ ^ 2) volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    exact hσit.integrable_norm_pow (by decide : 2 ≠ 0)
  have hsj2 : IntervalIntegrable (fun u => ‖σj u‖ ^ 2) volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    exact hσjt.integrable_norm_pow (by decide : 2 ≠ 0)
  have hJ : (∫ u in a..t, (‖σi u‖ + ‖σj u‖) ^ 2) ≤
      2 * ∫ u in a..t, (‖σi u‖ ^ 2 + ‖σj u‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht.1 hgi ((hsi2.add hsj2).const_mul 2)
    intro u _
    nlinarith [sq_nonneg (‖σi u‖ - ‖σj u‖)]
  have hI : 0 ≤ ∫ u in a..t, (‖σi u‖ + ‖σj u‖) :=
    intervalIntegral.integral_nonneg_of_ae ht.1
      (Filter.Eventually.of_forall fun u => add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsq := (sq_le_sq₀ (norm_nonneg (H t)) hI).mpr hb
  have hmul := mul_le_mul_of_nonneg_left hJ (sub_nonneg.mpr ht.1)
  nlinarith

end YangMillsUniqueness.Gauge
