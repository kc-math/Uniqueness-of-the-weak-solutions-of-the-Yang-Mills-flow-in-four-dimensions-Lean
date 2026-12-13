import YangMillsUniqueness.Geometry.CoordinateCurvature
import YangMillsUniqueness.Spatial.WeakGradientDilation

/-!
# The actual small-curvature dilation path

Pulling a connection back by a positive affine dilation scales its actual
coordinate curvature by the square of the dilation factor. In dimension
four the factor cancels the volume Jacobian exactly. Its curvature energy
on a fixed ball is the original energy on the smaller concentric ball.
For C1 data its actual value/derivative jets also form a continuous curve
in the uniform norm on every compact ball. These are the connectedness
ingredients in the static Uhlenbeck continuity method; no Coulomb gauge
existence is asserted.
-/

namespace YangMillsUniqueness.Gauge.CurvatureDilation

noncomputable section
open MeasureTheory Geometry Spatial Set Metric
open CoordinateCurvature LpDilation WeakGradientDilation
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

variable {rank : ℕ}

/-- The coefficient of the pulled-back one-form, including its factor `t`. -/
def connection (A : MatrixConnection rank) (c : EuclideanFour) (t : ℝ) :
    MatrixConnection rank := fun x i => t • A (dilate c t x) i

@[simp] theorem connection_zero (A : MatrixConnection rank) (c : EuclideanFour) :
    connection A c 0 = 0 := by
  funext x i
  simp [connection]

@[simp] theorem connection_one (A : MatrixConnection rank) (c : EuclideanFour) :
    connection A c 1 = A := by
  funext x i
  simp [connection]

theorem contDiff_connection (A : MatrixConnection rank) (c : EuclideanFour) (t : ℝ)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) (i : Fin 4) :
    ContDiff ℝ 1 (fun x => connection A c t x i) :=
  ((hA i).comp ((contDiff_dilate c t).of_le (by simp))).const_smul t

theorem derivativeArray_connection (A : MatrixConnection rank) (c : EuclideanFour) (t : ℝ)
    (hA : ∀ i, Differentiable ℝ (fun x => A x i)) (x : EuclideanFour) (i j : Fin 4) :
    derivativeArray (connection A c t) x i j =
      t^2 • derivativeArray A (dilate c t x) i j := by
  have hd : HasFDerivAt (dilate c t) (t • ContinuousLinearMap.id ℝ EuclideanFour) x := by
    unfold dilate
    simpa only [Pi.smul_apply, id_eq] using
      (((hasFDerivAt_id x).sub_const c).const_smul t).const_add c
  have hf := (((hA j (dilate c t x)).hasFDerivAt).comp x hd).const_smul t
  change HasFDerivAt (fun y => t • A (dilate c t y) j) _ x at hf
  change fderiv ℝ (fun y => t • A (dilate c t y) j) x
    (EuclideanSpace.basisFun (Fin 4) ℝ i) = _
  rw [hf.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_smul, pow_two, derivativeArray]

/-- Curvature covariance is proved from the actual Frechet derivatives. -/
theorem curvature_connection (A : MatrixConnection rank) (c : EuclideanFour) (t : ℝ)
    (hA : ∀ i, Differentiable ℝ (fun x => A x i)) (x : EuclideanFour) (i j : Fin 4) :
    curvature (connection A c t) x i j = t^2 • curvature A (dilate c t x) i j := by
  rw [curvature, derivativeArray_connection A c t hA, derivativeArray_connection A c t hA]
  have hb (u v : MatrixFiber rank) : ⁅t • u, t • v⁆ = t^2 • ⁅u, v⁆ := by
    change (Reuse.realCommutator (V := MatrixFiber rank)) (t • u) (t • v) =
      t^2 • (Reuse.realCommutator (V := MatrixFiber rank)) u v
    simp only [map_smul, smul_apply, smul_smul, pow_two]
  simp only [connection, hb, curvature, smul_add, smul_sub]

theorem dilate_mem_ball_iff (c x : EuclideanFour) (r : ℝ) {t : ℝ} (ht : 0 < t) :
    dilate c t x ∈ ball c (t*r) ↔ x ∈ ball c r := by
  simp only [mem_ball, dist_eq_norm, dilate, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  exact mul_lt_mul_iff_right₀ ht

/-- Actual change of variables for any integrand on concentric balls. -/
theorem integral_comp_dilate_ball (c : EuclideanFour) (r : ℝ) {t : ℝ} (ht : 0 < t)
    (f : EuclideanFour → ℝ) :
    (∫ x in ball c r, f (dilate c t x)) =
      t⁻¹^4 * ∫ x in ball c (t*r), f x := by
  have he : (fun x => (ball c (t*r)).indicator f (dilate c t x)) =
      (ball c r).indicator (fun x => f (dilate c t x)) := by
    funext x
    by_cases hx : x ∈ ball c r
    · simp only [indicator_of_mem hx, indicator_of_mem ((dilate_mem_ball_iff c x r ht).mpr hx)]
    · simp only [indicator_of_notMem hx,
        indicator_of_notMem (mt (dilate_mem_ball_iff c x r ht).mp hx)]
  have h := integral_comp_dilate c ht ((ball c (t*r)).indicator f)
  rw [he, integral_indicator measurableSet_ball, integral_indicator measurableSet_ball] at h
  exact h

theorem twoFormNormSq_smul (t : ℝ) (F : Fin 4 → Fin 4 → MatrixFiber rank) :
    twoFormNormSq (fun i j => t^2 • F i j) = t^4 * twoFormNormSq F := by
  simp only [twoFormNormSq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t),
    mul_pow, ← Finset.mul_sum]
  ring

/-- The usual geometric Yang--Mills energy, with the two-form factor 1/2. -/
def energy (A : MatrixConnection rank) (c : EuclideanFour) (r : ℝ) : ℝ :=
  ∫ x in ball c r, twoFormNormSq (curvature A x)

theorem energy_nonneg (A : MatrixConnection rank) (c : EuclideanFour) (r : ℝ) :
    0 ≤ energy A c r := integral_nonneg (fun x => twoFormNormSq_nonneg (curvature A x))

/-- Critical four-dimensional curvature energy is exactly the original
energy on the smaller ball; no energy estimate is assumed. -/
theorem energy_connection (A : MatrixConnection rank) (c : EuclideanFour) (r : ℝ)
    {t : ℝ} (ht : 0 < t) (hA : ∀ i, Differentiable ℝ (fun x => A x i)) :
    energy (connection A c t) c r = energy A c (t*r) := by
  unfold energy
  have he (x : EuclideanFour) :
      twoFormNormSq (curvature (connection A c t) x) =
        t^4 * twoFormNormSq (curvature A (dilate c t x)) := by
    have hp : curvature (connection A c t) x = fun i j => t^2 • curvature A (dilate c t x) i j := by
      funext i j
      exact curvature_connection A c t hA x i j
    rw [hp, twoFormNormSq_smul]
  simp_rw [he]
  rw [integral_const_mul, integral_comp_dilate_ball c r ht (fun x => twoFormNormSq (curvature A x))]
  have ht4 : t^4 * t⁻¹^4 = (1 : ℝ) := by
    rw [← mul_pow, mul_inv_cancel₀ ht.ne', one_pow]
  rw [← mul_assoc, ht4, one_mul]

theorem continuous_energyDensity (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) :
    Continuous (fun x => twoFormNormSq (curvature A x)) := by
  unfold twoFormNormSq
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact (((continuous_apply j).comp ((continuous_apply i).comp (continuous_curvature A hA))).norm).pow 2

theorem integrableOn_energyDensity (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) (c : EuclideanFour) (r : ℝ) :
    IntegrableOn (fun x => twoFormNormSq (curvature A x)) (ball c r) volume :=
  ((continuous_energyDensity A hA).continuousOn.integrableOn_compact (isCompact_closedBall c r)).mono_set
    ball_subset_closedBall

/-- The curvature threshold is preserved along the actual inward path. -/
theorem energy_connection_le (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) (c : EuclideanFour)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (ht₁ : t ≤ 1) :
    energy (connection A c t) c r ≤ energy A c r := by
  rw [energy_connection A c r ht (fun i => (hA i).differentiable (by norm_num))]
  apply setIntegral_mono_set (integrableOn_energyDensity A hA c r)
    (Filter.Eventually.of_forall (fun x => twoFormNormSq_nonneg (curvature A x)))
  apply Filter.Eventually.of_forall
  exact ball_subset_ball (by nlinarith)

@[simp] theorem energy_zero (c : EuclideanFour) (r : ℝ) :
    energy (0 : MatrixConnection rank) c r = 0 := by
  have hb : ⁅(0 : MatrixFiber rank), (0 : MatrixFiber rank)⁆ = 0 := by
    change (Reuse.realCommutator (V := MatrixFiber rank)) 0 0 = 0
    simp only [map_zero, zero_apply]
  simp [energy, curvature, derivativeArray, twoFormNormSq, hb]

theorem energy_connection_le_of_mem_Icc (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) (c : EuclideanFour)
    {r t : ℝ} (hr : 0 ≤ r) (ht : t ∈ Icc (0 : ℝ) 1) :
    energy (connection A c t) c r ≤ energy A c r := by
  rcases ht.1.eq_or_lt with hzero | hpos
  · rw [← hzero, connection_zero, energy_zero]
    exact energy_nonneg A c r
  · exact energy_connection_le A hA c hr hpos ht.2

/-- The geometric L2 curvature seminorm obeys the same critical bound. -/
theorem sqrt_energy_connection_le (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) (c : EuclideanFour)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (ht₁ : t ≤ 1) :
    Real.sqrt (energy (connection A c t) c r) ≤ Real.sqrt (energy A c r) :=
  Real.sqrt_le_sqrt (energy_connection_le A hA c hr ht ht₁)

abbrev Jet (rank : ℕ) := (Fin 4 → MatrixFiber rank) × (Fin 4 → Fin 4 → MatrixFiber rank)

/-- Actual values and first derivatives along the dilation path, recorded
on a compact ball with the uniform topology. -/
def jetMap (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) (c : EuclideanFour) (r t : ℝ) :
    C(closedBall c r, Jet rank) := by
  let hd : Continuous (fun x : closedBall c r => dilate c t x.val) :=
    (continuous_dilate c t).comp continuous_subtype_val
  exact ⟨fun x => (t • A (dilate c t x.val), t^2 • derivativeArray A (dilate c t x.val)),
    by
      simpa only [_root_.smul_apply, Pi.smul_apply, Pi.smul_apply', Function.comp_def] using
        ((continuous_const (y := t)).smul ((continuous_pi (fun i => (hA i).continuous)).comp hd)).prodMk
          ((continuous_const (y := t^2)).smul ((continuous_derivativeArray A hA).comp hd))⟩

theorem jetMap_eq_actual (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) (c : EuclideanFour) (r t : ℝ)
    (x : closedBall c r) :
    jetMap A hA c r t x = (connection A c t x.val, derivativeArray (connection A c t) x.val) := by
  apply Prod.ext
  · rfl
  · funext i j
    exact (derivativeArray_connection A c t (fun i => (hA i).differentiable (by norm_num)) x.val i j).symm

/-- The smooth dilation curve is continuous together with its actual
first derivatives, including at the zero connection. -/
theorem continuous_jetMap (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) (c : EuclideanFour) (r : ℝ) :
    Continuous (jetMap A hA c r) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hd : Continuous (fun z : ℝ × closedBall c r => dilate c z.1 z.2.val) := by
    unfold dilate
    exact continuous_const.add (continuous_fst.smul
      ((continuous_subtype_val.comp continuous_snd).sub continuous_const))
  change Continuous (fun z : ℝ × closedBall c r =>
    (z.1 • A (dilate c z.1 z.2.val), z.1^2 • derivativeArray A (dilate c z.1 z.2.val)))
  simpa only [Pi.smul_apply', Pi.pow_apply, Function.comp_def] using
    (continuous_fst.smul ((continuous_pi (fun i => (hA i).continuous)).comp hd)).prodMk
      ((continuous_fst.pow 2).smul ((continuous_derivativeArray A hA).comp hd))

@[simp] theorem jetMap_zero (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) (c : EuclideanFour) (r : ℝ) :
    jetMap A hA c r 0 = 0 := by
  apply ContinuousMap.ext
  intro x
  change ((0 : ℝ) • A (dilate c 0 x.val), (0 : ℝ)^2 • derivativeArray A (dilate c 0 x.val)) = (0, 0)
  simp

theorem jetMap_one (A : MatrixConnection rank)
    (hA : ∀ i, ContDiff ℝ 1 (fun x => A x i)) (c : EuclideanFour) (r : ℝ)
    (x : closedBall c r) :
    jetMap A hA c r 1 x = (A x.val, derivativeArray A x.val) := by
  simp [jetMap]

end
end YangMillsUniqueness.Gauge.CurvatureDilation
