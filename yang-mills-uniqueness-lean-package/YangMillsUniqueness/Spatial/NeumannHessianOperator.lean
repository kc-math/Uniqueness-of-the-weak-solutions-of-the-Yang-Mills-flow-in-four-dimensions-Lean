import YangMillsUniqueness.Spatial.NeumannBoundaryH2Trace
import YangMillsUniqueness.Spatial.WeakBallTraceSums
import YangMillsUniqueness.Spatial.WeakLinearCoulombAlignment

/-!
# The constructed Neumann Hessian as an actual bounded linear operator

Compatible forcing is the closed kernel of the genuine matrix integral.
The constructed weak Hessian is unique. The linear weak derivative graph
therefore proves linearity of the selected rows, with their proved norm
bounds. Assembly gives an actual bounded L2 Hessian operator, rather than
an assumed bounded choice of second derivatives.
-/

namespace YangMillsUniqueness.Spatial.NeumannHessianOperator
noncomputable section
open MeasureTheory Geometry Set Metric Filter WithLp
open WeakCoulombAlignment WeakSobolevClosed NeumannSmoothIdentification
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}

def compatibleForcing (rank : ℕ) (r : ℝ) : Submodule ℝ (Value rank (0 : Domain) r) :=
  LinearMap.ker (NeumannBoundaryData.integralL (rank := rank) (domainMeasure (ball (0 : Domain) r))).toLinearMap

abbrev Forcing (rank : ℕ) (r : ℝ) := compatibleForcing rank r

theorem forcing_mean (f : Forcing rank r) : (∫ x, f.val x ∂domainMeasure (ball (0 : Domain) r)) = 0 := by
  have h : NeumannBoundaryData.integralL (domainMeasure (ball (0 : Domain) r)) f.val = 0 := f.property
  rwa [NeumannBoundaryData.integralL_apply] at h

def selectedRows (hr : 0 < r) (f : Forcing rank r) :
    Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)) :=
  Classical.choose (NeumannBoundaryH2.exists_hessian hr f.val (forcing_mean f))

theorem selectedRows_weak (hr : 0 < r) (f : Forcing rank r) (j : Fin 4) :
    WeakGradient (ball (0 : Domain) r) (fun x => baseGradient hr f.val x j) (selectedRows hr f j) :=
  (Classical.choose_spec (NeumannBoundaryH2.exists_hessian hr f.val (forcing_mean f))).1 j |>.1

theorem norm_selectedRows_le (hr : 0 < r) (f : Forcing rank r) (j : Fin 4) : ‖selectedRows hr f j‖ ≤ ‖f‖ :=
  (Classical.choose_spec (NeumannBoundaryH2.exists_hessian hr f.val (forcing_mean f))).1 j |>.2

def derivativeValue (hr : 0 < r) (j : Fin 4) : Forcing rank r →L[ℝ] Value rank (0 : Domain) r :=
  (coefficientProjection (ball (0 : Domain) r) j).comp
    ((baseGradient hr).comp (compatibleForcing rank r).subtypeL)

theorem selectedRows_weak_projection (hr : 0 < r) (f : Forcing rank r) (j : Fin 4) :
    WeakGradient (ball (0 : Domain) r) (derivativeValue hr j f) (selectedRows hr f j) := by
  apply SmoothWeakGradient.weakGradient_congr (selectedRows_weak hr f j) _ (EventuallyEq.refl _ _)
  exact (coefficientProjection_ae (ball (0 : Domain) r) j (baseGradient hr f.val)).symm

theorem weak_add (hr : 0 < r) (q v : Value rank (0 : Domain) r)
    (D G : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)))
    (hq : WeakGradient (ball (0 : Domain) r) q D) (hv : WeakGradient (ball (0 : Domain) r) v G) :
    WeakGradient (ball (0 : Domain) r) (q+v : Value rank (0 : Domain) r)
      (D+G : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r))) := by
  have hw : ∀ j : Fin 2, WeakGradient (ball (0 : Domain) r) (![q,v] j) (![D,G] j) := by
    intro j
    fin_cases j
    · exact hq
    · exact hv
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using
    WeakBallTraceSums.weakGradient_sum Finset.univ (0 : Domain) hr ![q,v] ![D,G] hw

theorem weak_smul (s : ℝ) (q : Value rank (0 : Domain) r)
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)))
    (hq : WeakGradient (ball (0 : Domain) r) q D) :
    WeakGradient (ball (0 : Domain) r) (s • q : Value rank (0 : Domain) r)
      (s • D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r))) := by
  let P : MatrixFiber rank →L[ℝ] MatrixFiber rank := s • ContinuousLinearMap.id ℝ _
  apply SmoothWeakGradient.weakGradient_congr (hq.map (ball (0 : Domain) r) P)
  · exact (Lp.coeFn_smul s q).symm
  · filter_upwards [Lp.coeFn_smul s D] with x hx
    rw [hx]
    exact PiLp.ext fun i => rfl

theorem selectedRows_add (hr : 0 < r) (f g : Forcing rank r) (j : Fin 4) :
    selectedRows hr (f+g) j = selectedRows hr f j + selectedRows hr g j := by
  apply LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball (derivativeValue hr j (f+g))
  · exact selectedRows_weak_projection hr (f+g) j
  · rw [map_add]
    exact weak_add hr _ _ _ _ (selectedRows_weak_projection hr f j) (selectedRows_weak_projection hr g j)

theorem selectedRows_smul (hr : 0 < r) (s : ℝ) (f : Forcing rank r) (j : Fin 4) :
    selectedRows hr (s • f) j = s • selectedRows hr f j := by
  apply LocalWeakGradientUniqueness.weakGradient_unique isOpen_ball (derivativeValue hr j (s • f))
  · exact selectedRows_weak_projection hr (s • f) j
  · rw [map_smul]
    exact weak_smul s _ _ (selectedRows_weak_projection hr f j)

def rowLinear (hr : 0 < r) (j : Fin 4) : Forcing rank r →ₗ[ℝ]
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)) where
  toFun f := selectedRows hr f j
  map_add' f g := selectedRows_add hr f g j
  map_smul' s f := by simpa only [RingHom.id_apply] using selectedRows_smul hr s f j

def rowL (hr : 0 < r) (j : Fin 4) : Forcing rank r →L[ℝ]
    Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)) :=
  (rowLinear hr j).mkContinuous 1 (fun f => by simpa only [one_mul, rowLinear, LinearMap.coe_mk, AddHom.coe_mk] using norm_selectedRows_le hr f j)

def hessianL (hr : 0 < r) : Forcing rank r →L[ℝ]
    Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball (0 : Domain) r)) :=
  ∑ j : Fin 4, ((HilbertArrayLp.single (V := CoefficientFiber rank) j).compLpL 2
    (domainMeasure (ball (0 : Domain) r))).comp (rowL hr j)

theorem hessianL_assemble (hr : 0 < r) (f : Forcing rank r) :
    hessianL hr f = HilbertArrayLp.assemble (domainMeasure (ball (0 : Domain) r)) 2 (selectedRows hr f) := by
  rw [HilbertArrayLp.assemble_eq_sum]
  simp only [hessianL, sum_apply, ContinuousLinearMap.comp_apply]
  rfl

theorem norm_hessianL_apply_le (hr : 0 < r) (f : Forcing rank r) : ‖hessianL hr f‖ ≤ ‖f‖ := by
  rw [hessianL_assemble]
  exact NeumannBoundaryH2Trace.norm_hessian_le hr f.val (forcing_mean f) (selectedRows hr f) (selectedRows_weak hr f)

theorem norm_hessianL_le (hr : 0 < r) : ‖hessianL (rank := rank) hr‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun f => by simpa only [one_mul] using norm_hessianL_apply_le hr f)

end
end YangMillsUniqueness.Spatial.NeumannHessianOperator
