import YangMillsUniqueness.Geometry.NormalizedTwoFormFluxSmallness
import YangMillsUniqueness.Spatial.GlobalTwoFormPrincipalHodge

/-! A constructed small normalized-metric principal Hodge estimate for
genuine H1 two-forms. The actual coefficient contraction is identified
inside the constructed ball. Outside it the principal coefficients are
Euclidean. This is not yet the full differentiated metric flux or its
covariant divergence, nor transport of the original physical fields. -/

namespace YangMillsUniqueness.Geometry.NormalizedTwoFormPrincipalHodge
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric TwoFormHodgeAlgebra TwoFormPrincipalPerturbation
open GlobalH1TwoFormHodge GlobalWeakGradientLimit NormalizedTwoFormFluxSmallness
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} {δ : ℝ} (s : SmallBall p δ) {rank : ℕ}

def principal (D : Gradients rank) (l : Fin 4) : Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  TwoFormPrincipalPerturbation.principal (errorOperator s rank) (derivative D) l

theorem ordinaryDiv_ae (D : Gradients rank) (l : Fin 4) :
    (ordinaryDiv (derivative D) l : Lp (MatrixFiber rank) 2 (volume : Measure Domain)) =ᵐ[volume]
    fun x => ∑ i : Fin 4,D i l x i := by
  filter_upwards [HilbertArrayLp.lp_sum_ae volume 2 Finset.univ (fun i : Fin 4 => derivative D i l i),
    ae_all_iff.mpr (fun i : Fin 4 => projection_ae i (D i l))] with x hs hp
  change ordinaryDiv (derivative D) l x=_ at hs
  rw [hs]
  exact Finset.sum_congr rfl (fun i _ => hp i)

theorem error_ae (D : Gradients rank) (l : Fin 4) :
    (error (errorOperator s rank) (derivative D) l : Lp (MatrixFiber rank) 2 (volume : Measure Domain)) =ᵐ[volume]
      fun x => ∑ q : Triple,errorValue s q.1 q.2.1 q.2.2 l x • D q.1 q.2.1 x q.2.2 := by
  have hp (q : Triple) : derivative D q.1 q.2.1 q.2.2 =ᵐ[volume] fun x => D q.1 q.2.1 x q.2.2 :=
    projection_ae q.2.2 (D q.1 q.2.1)
  filter_upwards [HilbertArrayLp.lp_sum_ae volume 2 Finset.univ (fun q : Triple =>
      errorOperator s rank q.1 q.2.1 q.2.2 l (derivative D q.1 q.2.1 q.2.2)),
    ae_all_iff.mpr (fun q : Triple => errorOperator_ae s q.1 q.2.1 q.2.2 l (derivative D q.1 q.2.1 q.2.2)),
    ae_all_iff.mpr hp] with x hs he hp
  change error (errorOperator s rank) (derivative D) l x=_ at hs
  rw [hs]
  apply Finset.sum_congr rfl
  intro q _
  rw [he q,hp q]

theorem principal_ae (D : Gradients rank) (l : Fin 4) : principal s D l =ᵐ[volume]
    fun x => ∑ i : Fin 4,∑ k : Fin 4,∑ j : Fin 4,
      (identityCoefficient i k j l+errorValue s i k j l x) • D i k x j := by
  filter_upwards [Lp.coeFn_add (ordinaryDiv (derivative D) l) (error (errorOperator s rank) (derivative D) l),
    ordinaryDiv_ae D l,error_ae s D l] with x ha ho he
  change principal s D l x=_ at ha
  rw [ha]
  change ordinaryDiv (derivative D) l x+error (errorOperator s rank) (derivative D) l x=_
  rw [ho,he]
  simp only [add_smul,Finset.sum_add_distrib]
  rw [identity_contraction (fun i k j => D i k x j) l]
  simp only [ordinaryDiv,Fintype.sum_prod_type]

theorem principal_on_ball (D : Gradients rank) (l : Fin 4) : principal s D l =ᵐ[domainMeasure (ball (0 : Domain) s.radius)]
    fun x => ∑ i : Fin 4,∑ k : Fin 4,∑ j : Fin 4,coefficient p i k j l x • D i k x j := by
  filter_upwards [ae_restrict_of_ae (principal_ae s D l),self_mem_ae_restrict measurableSet_ball] with x he hx
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  have hc : identityCoefficient i k j l+errorValue s i k j l x=coefficient p i k j l x := by
    rw [errorValue_eq s hx]
    ring
  rw [hc]

variable (F : Values rank) (D : Gradients rank)
    (hw : ∀ i j,WeakGradient univ (F i j) (D i j)) (hF : ∀ i j,F i j=-(F j i))

include F hw hF in
theorem energy_small (hsmall : 1024*δ^2≤(1/2 : ℝ)) :
    (∑ i : Fin 4,∑ j : Fin 4,‖D i j‖^2)≤
      (2/3 : ℝ)*cyclicEnergy (derivative D)+8*(∑ l : Fin 4,‖principal s D l‖^2) := by
  have h := GlobalTwoFormPrincipalHodge.energy_le F D hw hF (errorOperator s rank) s.nonneg
    (norm_errorOperator_le s rank) hsmall
  simpa only [gradientEnergy_eq,principalEnergy,principal] using h

include hF in
theorem criticalEnergy_small (hsmall : 1024*δ^2≤(1/2 : ℝ)) :
    (∑ i : Fin 4,∑ j : Fin 4,‖TwoFormCriticalHodge.four F D hw i j‖^2)≤
      (SmoothBallSobolev.smoothConstant : ℝ)^2*
        ((2/3 : ℝ)*cyclicEnergy (derivative D)+8*(∑ l : Fin 4,‖principal s D l‖^2)) := by
  have h := GlobalTwoFormPrincipalHodge.criticalEnergy_le F D hw hF (errorOperator s rank) s.nonneg
    (norm_errorOperator_le s rank) hsmall
  simpa only [principalEnergy,principal] using h

def workingBall (p : M) : SmallBall p (1/64 : ℝ) :=
  Classical.choice (nonempty_smallBall p (by norm_num : (0 : ℝ)<1/64))

include hw hF in
theorem energy_le (p : M) :
    (∑ i : Fin 4,∑ j : Fin 4,‖D i j‖^2)≤
      (2/3 : ℝ)*cyclicEnergy (derivative D)+8*(∑ l : Fin 4,‖principal (workingBall p) D l‖^2) :=
  energy_small (workingBall p) F D hw hF (by norm_num)

include hF in
theorem criticalEnergy_le (p : M) :
    (∑ i : Fin 4,∑ j : Fin 4,‖TwoFormCriticalHodge.four F D hw i j‖^2)≤
      (SmoothBallSobolev.smoothConstant : ℝ)^2*
        ((2/3 : ℝ)*cyclicEnergy (derivative D)+8*(∑ l : Fin 4,‖principal (workingBall p) D l‖^2)) :=
  criticalEnergy_small (workingBall p) F D hw hF (by norm_num)

end
end YangMillsUniqueness.Geometry.NormalizedTwoFormPrincipalHodge
