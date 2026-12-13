import YangMillsUniqueness.Spatial.GlobalWeakHodge
import YangMillsUniqueness.Spatial.HilbertArrayLp

/-! The sharp whole-space one-form Hodge energy identity for genuine
H1 fields. The same actual weak derivatives are recovered from their
strong convolution averages. No finite Euclidean volume or supplied
energy estimate is assumed. The half-ordered curl factor is retained. -/

namespace YangMillsUniqueness.Spatial.GlobalH1OneFormHodge
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open GlobalWeakGradientLimit LpMollification WeakDerivativeConvolution WeakDivergence
open BallPoincare CompactSupportHodge CompactHodgeSmoothing
open scoped ENNReal Topology ContDiff Convolution BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}
abbrev Gradients (rank : ℕ) := Fin 4 → Lp (CoefficientFiber rank) 2 (volume : Measure Domain)

def curl (D : Gradients rank) : Lp (HilbertCurvature.TensorFiber rank) 2 (volume : Measure Domain) :=
  HilbertArrayLp.assemble volume 2 (fun i : Fin 4 => HilbertArrayLp.assemble volume 2
    (fun j : Fin 4 => projection i (D j)-projection j (D i)))

def div (D : Gradients rank) : Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  ∑ i : Fin 4,projection i (D i)

theorem curl_ae (D : Gradients rank) : curl D =ᵐ[volume] fun x =>
    WithLp.toLp 2 (fun i : Fin 4 => WithLp.toLp 2 (fun j : Fin 4 => D j x i-D i x j)) := by
  filter_upwards [HilbertArrayLp.assemble_ae volume 2 (fun i : Fin 4 => HilbertArrayLp.assemble volume 2
      (fun j : Fin 4 => projection i (D j)-projection j (D i))),
    ae_all_iff.mpr (fun i : Fin 4 => HilbertArrayLp.assemble_ae volume 2
      (fun j : Fin 4 => projection i (D j)-projection j (D i))),
    ae_all_iff.mpr (fun i : Fin 4 => ae_all_iff.mpr (fun j : Fin 4 => Lp.coeFn_sub (projection i (D j)) (projection j (D i)))),
    ae_all_iff.mpr (fun i : Fin 4 => ae_all_iff.mpr (fun j : Fin 4 => projection_ae i (D j)))] with x hA hB hS hP
  change curl D x=_ at hA
  rw [hA]
  apply PiLp.ext
  intro i
  change HilbertArrayLp.assemble volume 2 (fun j : Fin 4 => projection i (D j)-projection j (D i)) x=_
  rw [hB i]
  apply PiLp.ext
  intro j
  change (projection i (D j)-projection j (D i)) x=_
  rw [hS i j]
  change projection i (D j) x-projection j (D i) x=_
  rw [hP i j,hP j i]

theorem div_ae (D : Gradients rank) : div D =ᵐ[volume] fun x => ∑ i : Fin 4,D i x i := by
  filter_upwards [HilbertArrayLp.lp_sum_ae volume 2 Finset.univ (fun i : Fin 4 => projection i (D i)),
    ae_all_iff.mpr (fun i : Fin 4 => projection_ae i (D i))] with x hs hp
  change div D x=_ at hs
  rw [hs]
  exact Finset.sum_congr rfl (fun i _ => hp i)

theorem norm_curl_sq (D : Gradients rank) :
    ‖curl D‖^2=∑ i : Fin 4,∑ j : Fin 4,‖projection i (D j)-projection j (D i)‖^2 := by
  rw [curl,HilbertArrayLp.norm_assemble_two_sq]
  exact Finset.sum_congr rfl (fun i _ => HilbertArrayLp.norm_assemble_two_sq volume _)

theorem weakCurl (a : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) (D : Gradients rank)
    (hw : ∀ i,WeakGradient univ (fun x => a x i) (D i)) : WeakExterior.WeakCurl univ a (curl D) := by
  apply (WeakExterior.weakCurl_of_component_gradients a (fun i => D i) hw).congr (EventuallyEq.refl _ _) _
  simpa only [domainMeasure,Measure.restrict_univ] using (curl_ae D).symm

theorem weakDiv (a : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) (D : Gradients rank)
    (hw : ∀ i,WeakGradient univ (fun x => a x i) (D i)) : HasDivergence univ a (div D) := by
  apply WeakDivergence.congr_ae
    (WeakPoissonCalculus.divergence_of_component_gradients a (fun i => D i) hw) (EventuallyEq.refl _ _) _
  simpa only [domainMeasure,Measure.restrict_univ] using (div_ae D).symm

theorem gradientLp_eq_average (φ : ContDiffBump (0 : Domain))
    (a : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) (D : Gradients rank)
    (hw : ∀ i,WeakGradient univ (fun x => a x i) (D i)) (i : Fin 4) :
    GlobalWeakHodge.gradientLp φ a i=average φ (D i) := by
  have hp := projection_ae i a
  have hwp : WeakGradient univ (projection i a) (D i) := by
    apply SmoothWeakGradient.weakGradient_congr (hw i) _ (EventuallyEq.refl _ _)
    simpa only [domainMeasure,Measure.restrict_univ] using hp.symm
  have he : smooth (φ.normed volume) (projection i a)=smooth (φ.normed volume) (fun x => a x i) :=
    convolution_congr ((ContinuousLinearMap.lsmul ℝ ℝ).flip) hp (EventuallyEq.refl _ _)
  have hAv := average_gradient_ae φ (projection i a) (D i) hwp
  rw [he] at hAv
  apply Lp.ext
  filter_upwards [GlobalWeakHodge.gradientLp_ae φ a i,hAv] with x hG hD
  rw [hG,hD]
  apply PiLp.ext
  intro j
  rw [SmoothWeakGradient.coordinateGradient_apply]
  rfl

theorem smoothing_gradient_energy (φ : ContDiffBump (0 : Domain))
    (a : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) :
    (∑ j : Fin 4,‖GlobalWeakHodge.gradientLp φ a j‖^2)=
      ∫ x,gradientNormSq (smoothing (φ.normed volume) a) x := by
  have hi (j : Fin 4) : Integrable (fun x => ‖coordinateGradient (fun y => smoothing (φ.normed volume) a y j) x‖^2) volume :=
    (GlobalWeakHodge.smoothing_gradient_memLp φ a j).integrable_norm_pow (by norm_num : (2 : ℕ)≠0)
  calc
    _ = ∑ j : Fin 4,∫ x,‖coordinateGradient (fun y => smoothing (φ.normed volume) a y j) x‖^2 :=
      Finset.sum_congr rfl (fun j _ => norm_sq_of_ae _ (GlobalWeakHodge.gradientLp_ae φ a j))
    _ = ∫ x,∑ j : Fin 4,‖coordinateGradient (fun y => smoothing (φ.normed volume) a y j) x‖^2 :=
      (integral_finsetSum Finset.univ (fun j _ => hi j)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [coordinateGradient,PiLp.norm_sq_eq_of_L2,PiLp.toLp_apply,gradientNormSq]
      change (∑ j : Fin 4,∑ i : Fin 4,‖CoordinateCurvature.derivativeArray (smoothing (φ.normed volume) a) x i j‖^2)=_
      exact Finset.sum_comm

theorem energy_eq (a : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) (D : Gradients rank)
    (hw : ∀ i,WeakGradient univ (fun x => a x i) (D i)) :
    (∑ i : Fin 4,‖D i‖^2)=(1/2 : ℝ)*‖curl D‖^2+‖div D‖^2 := by
  have he (n : ℕ) : (∑ i : Fin 4,‖average (shrinkingBump n) (D i)‖^2)=
      (1/2 : ℝ)*‖average (shrinkingBump n) (curl D)‖^2+‖average (shrinkingBump n) (div D)‖^2 := by
    have h := (smoothing_gradient_energy (shrinkingBump n) a).trans
      (GlobalWeakHodge.smoothing_energy_eq (shrinkingBump n) a (curl D) (div D) (weakCurl a D hw) (weakDiv a D hw))
    simpa only [gradientLp_eq_average _ a D hw] using h
  have hL := tendsto_finsetSum Finset.univ (fun i _ =>
    (average_tendsto shrinkingBump_radius_tendsto (D i)).norm.pow 2)
  have hR := ((average_tendsto shrinkingBump_radius_tendsto (curl D)).norm.pow 2).const_mul (1/2 : ℝ) |>.add
    ((average_tendsto shrinkingBump_radius_tendsto (div D)).norm.pow 2)
  exact tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall (fun n => (he n).symm)))

theorem energy_eq_components (a : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) (D : Gradients rank)
    (hw : ∀ i,WeakGradient univ (fun x => a x i) (D i)) :
    (∑ i : Fin 4,‖D i‖^2)=(1/2 : ℝ)*(∑ i : Fin 4,∑ j : Fin 4,‖projection i (D j)-projection j (D i)‖^2)+
      ‖∑ i : Fin 4,projection i (D i)‖^2 := by
  rw [←norm_curl_sq]
  exact energy_eq a D hw

end
end YangMillsUniqueness.Spatial.GlobalH1OneFormHodge
