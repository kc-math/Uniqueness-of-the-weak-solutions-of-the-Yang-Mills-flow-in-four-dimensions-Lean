import YangMillsUniqueness.Spatial.NeumannBoundaryH2
import YangMillsUniqueness.Spatial.NeumannInteriorH2
import YangMillsUniqueness.Geometry.InhomogeneousNormalBallTrace
import YangMillsUniqueness.Geometry.WeakNormalBallHodge
import YangMillsUniqueness.Spatial.WeakHessianSymmetry

/-!
# Exact full-ball Neumann Hessian divergence and canonical normal trace

The constructed Hessian has its exact L2 trace -f, by uniqueness of the
genuine compact-test divergence. The full variational identity then forces
the constructed canonical normal trace of the gradient to vanish. No
normal trace or divergence identity is a new analytic assumption.
-/

namespace YangMillsUniqueness.Spatial.NeumannBoundaryH2Trace
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakSobolevClosed NeumannSmoothIdentification
open Geometry.WeakNormalBallTrace
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}

theorem divergence_unique {U : Set Domain} [IsFiniteMeasure (domainMeasure U)] (hU : IsOpen U)
    (A : Domain → CoefficientFiber rank) (f g : Lp (MatrixFiber rank) 2 (domainMeasure U))
    (hf : WeakDivergence.HasDivergence U A f) (hg : WeakDivergence.HasDivergence U A g) : f = g := by
  have hi := (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hj := (Lp.memLp g).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hz : ∀ᵐ x ∂domainMeasure U, x ∈ U → f x-g x = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hi.sub hj).locallyIntegrable.locallyIntegrableOn U)
    intro φ hφ hs hu
    obtain ⟨_,hfi,he⟩ := hf φ hφ hs hu
    obtain ⟨_,hgi,hge⟩ := hg φ hφ hs hu
    have heq : (∫ x, φ x • f x ∂domainMeasure U) = ∫ x, φ x • g x ∂domainMeasure U :=
      neg_injective (he.symm.trans hge)
    change (∫ x, φ x • (f x-g x) ∂domainMeasure U) = 0
    simp_rw [smul_sub]
    rw [integral_sub hfi hgi, heq, sub_self]
  apply Lp.ext
  filter_upwards [hz,self_mem_ae_restrict hU.measurableSet] with x hx hxu
  exact sub_eq_zero.mp (hx hxu)

theorem weakDivergence_ae {c : Domain}
    (H : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) :
    weakDivergence H =ᵐ[domainMeasure (ball c r)] fun x => ∑ i : Fin 4, H i x i := by
  filter_upwards [HilbertArrayLp.lp_sum_ae (domainMeasure (ball c r)) 2 Finset.univ
      (fun i => coefficientProjection (ball c r) i (H i)),
    ae_all_iff.mpr (fun i => coefficientProjection_ae (ball c r) i (H i))] with x hs hi
  change (∑ i : Fin 4, coefficientProjection (ball c r) i (H i)) x = _
  exact hs.trans (Finset.sum_congr rfl fun i _ => hi i)

theorem hasDivergence_weakDivergence {c : Domain}
    (D : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (H : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hH : ∀ j, WeakGradient (ball c r) (fun x => D x j) (H j)) :
    WeakDivergence.HasDivergence (ball c r) D (weakDivergence H) := by
  apply WeakDivergence.congr_ae (WeakPoissonCalculus.divergence_of_component_gradients
    D (fun i => (H i : Domain → CoefficientFiber rank)) hH) (EventuallyEq.refl _ _)
  exact (weakDivergence_ae H).symm

theorem divergence_eq_neg (hr : 0 < r) (f : MatrixPolynomialBallDensity.MatrixL2 rank r)
    (hf : (∫ x, f x ∂domainMeasure (ball (0 : Domain) r)) = 0)
    (H : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)))
    (hH : ∀ j, WeakGradient (ball (0 : Domain) r) (fun x => baseGradient hr f x j) (H j)) :
    weakDivergence H = -f := by
  have h₁ := hasDivergence_weakDivergence (baseGradient hr f) H hH
  have hraw : WeakDivergence.HasDivergence (ball (0 : Domain) r) (baseGradient hr f) (fun x => -f x) :=
    NeumannInteriorH2.hasDivergence_of_variational (baseInverse hr f) f
    (baseInverse_full_spec hr f hf)
  have h₂ : WeakDivergence.HasDivergence (ball (0 : Domain) r) (baseGradient hr f)
      ((-f : MatrixPolynomialBallDensity.MatrixL2 rank r)) :=
    WeakDivergence.congr_ae hraw (EventuallyEq.refl _ _) (Lp.coeFn_neg f).symm
  exact divergence_unique isOpen_ball (baseGradient hr f) _ _ h₁ h₂

def gradientValues (hr : 0 < r) (f : MatrixPolynomialBallDensity.MatrixL2 rank r) : Values (rank := rank) 0 r :=
  fun i => coefficientProjection (ball (0 : Domain) r) i (baseGradient hr f)

theorem gradientValues_weak (hr : 0 < r) (f : MatrixPolynomialBallDensity.MatrixL2 rank r)
    (H : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)))
    (hH : ∀ j, WeakGradient (ball (0 : Domain) r) (fun x => baseGradient hr f x j) (H j)) :
    ∀ j, WeakGradient (ball (0 : Domain) r) (gradientValues hr f j) (H j) := by
  intro j
  apply SmoothWeakGradient.weakGradient_congr (hH j) _ (EventuallyEq.refl _ _)
  exact (coefficientProjection_ae (ball (0 : Domain) r) j (baseGradient hr f)).symm

theorem gradientPairing_eq (hr : 0 < r) (f : MatrixPolynomialBallDensity.MatrixL2 rank r)
    (G : Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r))) :
    gradientPairing (gradientValues hr f) G = inner ℝ (baseGradient hr f) G := by
  rw [gradientPairing_eq_integral,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i => coefficientProjection_ae (ball (0 : Domain) r) i (baseGradient hr f))] with x hx
  congr 1
  exact PiLp.ext fun i => hx i

theorem normalTrace_eq_zero (hr : 0 < r) (f : MatrixPolynomialBallDensity.MatrixL2 rank r)
    (hf : (∫ x, f x ∂domainMeasure (ball (0 : Domain) r)) = 0)
    (H : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)))
    (hH : ∀ j, WeakGradient (ball (0 : Domain) r) (fun x => baseGradient hr f x j) (H j)) :
    normalTrace 0 hr (gradientValues hr f) H (gradientValues_weak hr f H hH) = 0 := by
  apply InhomogeneousNormalBallTrace.normalTrace_eq_zero_of_divergence_pairing 0 hr
    (gradientValues hr f) H (gradientValues_weak hr f H hH) (-f) (divergence_eq_neg hr f hf H hH)
  intro w
  calc
    _ = inner ℝ (baseGradient hr f) (SobolevTraceLinear.graphGradient w) := gradientPairing_eq hr f _
    _ = inner ℝ f (SobolevTraceLinear.graphValue w) := baseInverse_full_spec hr f hf w
    _ = _ := by rw [inner_neg_left,neg_neg]

theorem norm_hessian_le (hr : 0 < r) (f : MatrixPolynomialBallDensity.MatrixL2 rank r)
    (hf : (∫ x, f x ∂domainMeasure (ball (0 : Domain) r)) = 0)
    (H : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)))
    (hH : ∀ j, WeakGradient (ball (0 : Domain) r) (fun x => baseGradient hr f x j) (H j)) :
    ‖HilbertArrayLp.assemble (domainMeasure (ball (0 : Domain) r)) 2 H‖ ≤ ‖f‖ := by
  have hw : WeakGradient (ball (0 : Domain) r)
      (WeakSobolevClosed.value (ball (0 : Domain) r) (baseInverse hr f)) (baseGradient hr f) :=
    ((mem_meanZeroGraph_iff (ball (0 : Domain) r) (baseInverse hr f).val).mp (baseInverse hr f).property).1
  have hc := WeakHessianSymmetry.curlEnergy_eq_zero 0 r hw H hH
  have hν := normalTrace_eq_zero hr f hf H hH
  have he := WeakNormalBallHodge.gradientEnergy_le_curl_add_divergence 0 hr
    (gradientValues hr f) H (gradientValues_weak hr f H hH) hν
  rw [hc,divergence_eq_neg hr f hf H hH,norm_neg,zero_add] at he
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg f)).mp
  rw [HilbertArrayLp.norm_assemble_two_sq]
  exact he

theorem exists_hessian_with_trace (hr : 0 < r) (f : MatrixPolynomialBallDensity.MatrixL2 rank r)
    (hf : (∫ x, f x ∂domainMeasure (ball (0 : Domain) r)) = 0) :
    ∃ (H : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball (0 : Domain) r)))
      (hH : ∀ j, WeakGradient (ball (0 : Domain) r) (fun x => baseGradient hr f x j) (H j)),
      weakDivergence H = -f ∧
      normalTrace 0 hr (gradientValues hr f) H (gradientValues_weak hr f H hH) = 0 ∧
      ‖HilbertArrayLp.assemble (domainMeasure (ball (0 : Domain) r)) 2 H‖ ≤ ‖f‖ := by
  obtain ⟨H,hH,_⟩ := NeumannBoundaryH2.exists_hessian hr f hf
  let hw := fun j => (hH j).1
  exact ⟨H,hw,divergence_eq_neg hr f hf H hw,normalTrace_eq_zero hr f hf H hw,norm_hessian_le hr f hf H hw⟩

end
end YangMillsUniqueness.Spatial.NeumannBoundaryH2Trace
