import YangMillsUniqueness.Geometry.NormalizedSmoothTwoFormFlux
import YangMillsUniqueness.Geometry.NormalizedTwoFormPrincipalHodge
import YangMillsUniqueness.Spatial.GlobalCovariantTwoFormFlux

/-! The smooth normalized metric full covariant flux is compared with
its genuine principal contraction. Differentiated metric coefficients
and connection commutators are retained, estimated, and quantitatively
absorbed for a small actual L4 connection. These are spatial estimates;
transport and time regularity for the original temporal fields remain. -/

namespace YangMillsUniqueness.Geometry.NormalizedSmoothMetricHodge
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric TwoFormHodgeAlgebra TwoFormPrincipalPerturbation
open GlobalH1TwoFormHodge GlobalWeakGradientLimit
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} {δ : ℝ} (s : NormalizedTwoFormFluxSmallness.SmallBall p δ) {rank : ℕ}

theorem sum_interleaved {V : Type*} [AddCommMonoid V] (f : Fin 4 → Fin 4 → Fin 4 → V) :
    (∑ j : Fin 4,∑ i : Fin 4,∑ k : Fin 4,f i k j)=∑ i : Fin 4,∑ k : Fin 4,∑ j : Fin 4,f i k j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem value_eq (i k j l : Fin 4) (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain)) :
    GlobalSmoothScalarProduct.value (NormalizedSmoothTwoFormFlux.productData s i k j l) q=
      identityCoefficient i k j l • q+NormalizedSmoothTwoFormFlux.errorOperator s rank i k j l q := by
  apply Lp.ext
  filter_upwards [GlobalSmoothScalarProduct.value_ae (NormalizedSmoothTwoFormFlux.productData s i k j l) q,
    BoundedScalarLpOperator.operator_ae (NormalizedSmoothTwoFormFlux.errorScalar s i k j l) 2 q,
    Lp.coeFn_add (identityCoefficient i k j l • q) (NormalizedSmoothTwoFormFlux.errorOperator s rank i k j l q),
    Lp.coeFn_smul (identityCoefficient i k j l) q] with x hv he ha hc
  change NormalizedSmoothTwoFormFlux.errorOperator s rank i k j l q x=_ at he
  rw [hv,ha]
  change (NormalizedSmoothTwoFormFlux.coefficient s i k j l x) • q x=
    (identityCoefficient i k j l • q) x+NormalizedSmoothTwoFormFlux.errorOperator s rank i k j l q x
  rw [hc,he]
  exact add_smul _ _ _

theorem principal_eq (D : Gradients rank) (l : Fin 4) :
    GlobalSmoothTwoFormFlux.principal (NormalizedSmoothTwoFormFlux.productData s) D l=
      TwoFormPrincipalPerturbation.principal (NormalizedSmoothTwoFormFlux.errorOperator s rank) (derivative D) l := by
  calc
    _ = (∑ j : Fin 4,∑ i : Fin 4,∑ k : Fin 4,identityCoefficient i k j l • derivative D i k j)+
        ∑ j : Fin 4,∑ i : Fin 4,∑ k : Fin 4,
          NormalizedSmoothTwoFormFlux.errorOperator s rank i k j l (derivative D i k j) := by
      simp only [GlobalSmoothTwoFormFlux.principal,value_eq,Fintype.sum_prod_type,Finset.sum_add_distrib,derivative]
    _ = ordinaryDiv (derivative D) l+error (NormalizedSmoothTwoFormFlux.errorOperator s rank) (derivative D) l := by
      have hbase := (sum_interleaved (fun i k j => identityCoefficient i k j l • derivative D i k j)).trans
        (identity_contraction (derivative D) l)
      have herr : (∑ j : Fin 4,∑ i : Fin 4,∑ k : Fin 4,
          NormalizedSmoothTwoFormFlux.errorOperator s rank i k j l (derivative D i k j))=
          error (NormalizedSmoothTwoFormFlux.errorOperator s rank) (derivative D) l := by
        rw [sum_interleaved]
        simp only [error,Fintype.sum_prod_type]
      exact congrArg₂ (fun u v : Lp (MatrixFiber rank) 2 (volume : Measure Domain) => u+v) hbase herr
    _ = _ := rfl

def lowerEnergy (F : Values rank) : ℝ := ∑ l : Fin 4,
  ‖GlobalSmoothTwoFormFlux.lower (NormalizedSmoothTwoFormFlux.productData s) F l‖^2

theorem lowerEnergy_le (F : Values rank) : lowerEnergy s F≤∑ l : Fin 4,
    (∑ j : Fin 4,∑ z : GlobalSmoothTwoFormFlux.Pair,
      NormalizedSmoothTwoFormFlux.derivativeBound s z.1 z.2 j l j*‖F z.1 z.2‖)^2 := by
  apply Finset.sum_le_sum
  intro l _
  exact pow_le_pow_left₀ (norm_nonneg _)
    (GlobalSmoothTwoFormFlux.lower_norm_le (NormalizedSmoothTwoFormFlux.productData s) F l) 2

variable (F : Values rank) (D : Gradients rank)
    (hw : ∀ i k,WeakGradient univ (F i k) (D i k))
    (a : Lp (CoefficientFiber rank) 4 (volume : Measure Domain))

def covariantEnergy : ℝ := cyclicEnergy (derivative (GlobalCovariantTwoFormFlux.covariant F D hw a))

def divergenceEnergy : ℝ := ∑ l : Fin 4,
  ‖GlobalSmoothTwoFormFlux.divergence (NormalizedSmoothTwoFormFlux.productData s) F
    (GlobalCovariantTwoFormFlux.covariant F D hw a) l‖^2

theorem principal_eq_covariant (l : Fin 4) :
    GlobalSmoothTwoFormFlux.principal (NormalizedSmoothTwoFormFlux.productData s) D l=
      GlobalSmoothTwoFormFlux.divergence (NormalizedSmoothTwoFormFlux.productData s) F
        (GlobalCovariantTwoFormFlux.covariant F D hw a) l-
      GlobalSmoothTwoFormFlux.lower (NormalizedSmoothTwoFormFlux.productData s) F l-
      GlobalSmoothTwoFormFlux.principal (NormalizedSmoothTwoFormFlux.productData s)
        (GlobalCovariantTwoFormFlux.bracket F D hw a) l := by
  rw [GlobalSmoothTwoFormFlux.divergence_split]
  have he := GlobalSmoothTwoFormFlux.principal_add (NormalizedSmoothTwoFormFlux.productData s) D
    (GlobalCovariantTwoFormFlux.bracket F D hw a) l
  change GlobalSmoothTwoFormFlux.principal (NormalizedSmoothTwoFormFlux.productData s)
    (GlobalCovariantTwoFormFlux.covariant F D hw a) l=_ at he
  rw [he]
  abel

theorem principal_energy_le :
    (∑ l : Fin 4,‖GlobalSmoothTwoFormFlux.principal (NormalizedSmoothTwoFormFlux.productData s) D l‖^2)≤
      3*divergenceEnergy s F D hw a+3*lowerEnergy s F+
        3*(∑ l : Fin 4,‖GlobalSmoothTwoFormFlux.principal (NormalizedSmoothTwoFormFlux.productData s)
          (GlobalCovariantTwoFormFlux.bracket F D hw a) l‖^2) := by
  have hp (l : Fin 4) :
      ‖GlobalSmoothTwoFormFlux.principal (NormalizedSmoothTwoFormFlux.productData s) D l‖^2≤
      3*‖GlobalSmoothTwoFormFlux.divergence (NormalizedSmoothTwoFormFlux.productData s) F
        (GlobalCovariantTwoFormFlux.covariant F D hw a) l‖^2+
      3*‖GlobalSmoothTwoFormFlux.lower (NormalizedSmoothTwoFormFlux.productData s) F l‖^2+
      3*‖GlobalSmoothTwoFormFlux.principal (NormalizedSmoothTwoFormFlux.productData s)
        (GlobalCovariantTwoFormFlux.bracket F D hw a) l‖^2 := by
    rw [principal_eq_covariant s F D hw a l]
    simpa only [sub_eq_add_neg,norm_neg] using GlobalCovariantTwoFormFlux.norm_three_sq_le
      (GlobalSmoothTwoFormFlux.divergence (NormalizedSmoothTwoFormFlux.productData s) F
        (GlobalCovariantTwoFormFlux.covariant F D hw a) l)
      (-(GlobalSmoothTwoFormFlux.lower (NormalizedSmoothTwoFormFlux.productData s) F l))
      (-(GlobalSmoothTwoFormFlux.principal (NormalizedSmoothTwoFormFlux.productData s)
        (GlobalCovariantTwoFormFlux.bracket F D hw a) l))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hp l)
  simpa only [Finset.sum_add_distrib,←Finset.mul_sum,divergenceEnergy,lowerEnergy] using hs

include hw in
theorem energy_with_commutator (hF : ∀ i k,F i k=-(F k i)) (hsmall : 1024*δ^2≤(1/2 : ℝ)) :
    (∑ i : Fin 4,∑ k : Fin 4,‖D i k‖^2)≤
      (4/3 : ℝ)*covariantEnergy F D hw a+24*divergenceEnergy s F D hw a+24*lowerEnergy s F+
        (48+98304*(1+δ)^2)*‖a‖^2*GlobalCovariantTwoFormFlux.criticalEnergy F D hw := by
  have h := GlobalTwoFormPrincipalHodge.energy_le F D hw hF (NormalizedSmoothTwoFormFlux.errorOperator s rank)
    s.nonneg (NormalizedSmoothTwoFormFlux.norm_errorOperator_le s rank) hsmall
  simp only [gradientEnergy_eq,principalEnergy,←principal_eq s D] at h
  have hc := GlobalCovariantTwoFormFlux.ordinary_cyclic_energy_le F D hw a
  have hp := principal_energy_le s F D hw a
  have hL : 0≤1+δ := by linarith [s.nonneg]
  have hb := GlobalCovariantTwoFormFlux.principal_bracket_energy_le F D hw a
    (NormalizedSmoothTwoFormFlux.productData s) hL (fun _ _ _ _ => le_rfl)
  calc
    _ ≤ (2/3 : ℝ)*cyclicEnergy (derivative D)+8*(∑ l : Fin 4,
        ‖GlobalSmoothTwoFormFlux.principal (NormalizedSmoothTwoFormFlux.productData s) D l‖^2) := h
    _ ≤ (2/3 : ℝ)*(2*covariantEnergy F D hw a+72*‖a‖^2*GlobalCovariantTwoFormFlux.criticalEnergy F D hw)+
        8*(3*divergenceEnergy s F D hw a+3*lowerEnergy s F+
          3*(∑ l : Fin 4,‖GlobalSmoothTwoFormFlux.principal (NormalizedSmoothTwoFormFlux.productData s)
            (GlobalCovariantTwoFormFlux.bracket F D hw a) l‖^2)) :=
      add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num)) (mul_le_mul_of_nonneg_left hp (by norm_num))
    _ ≤ (2/3 : ℝ)*(2*covariantEnergy F D hw a+72*‖a‖^2*GlobalCovariantTwoFormFlux.criticalEnergy F D hw)+
        8*(3*divergenceEnergy s F D hw a+3*lowerEnergy s F+
          3*(4096*(1+δ)^2*‖a‖^2*GlobalCovariantTwoFormFlux.criticalEnergy F D hw)) := by gcongr
    _ = _ := by ring

theorem energy_small (hF : ∀ i k,F i k=-(F k i)) (hsmall : 1024*δ^2≤(1/2 : ℝ))
    (ha : (48+98304*(1+δ)^2)*(SmoothBallSobolev.smoothConstant : ℝ)^2*‖a‖^2≤(1/2 : ℝ)) :
    (∑ i : Fin 4,∑ k : Fin 4,‖D i k‖^2)≤
      (8/3 : ℝ)*covariantEnergy F D hw a+48*divergenceEnergy s F D hw a+48*lowerEnergy s F := by
  have h := energy_with_commutator s F D hw a hF hsmall
  have hcrit := TwoFormCriticalHodge.criticalEnergy_le_gradient F D hw
  rw [gradientEnergy_eq] at hcrit
  change GlobalCovariantTwoFormFlux.criticalEnergy F D hw≤
    (SmoothBallSobolev.smoothConstant : ℝ)^2*(∑ i : Fin 4,∑ k : Fin 4,‖D i k‖^2) at hcrit
  have hX : 0≤∑ i : Fin 4,∑ k : Fin 4,‖D i k‖^2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hK : 0≤48+98304*(1+δ)^2 := by positivity
  have habs : (48+98304*(1+δ)^2)*‖a‖^2*GlobalCovariantTwoFormFlux.criticalEnergy F D hw≤
      (1/2 : ℝ)*(∑ i : Fin 4,∑ k : Fin 4,‖D i k‖^2) := by
    calc
      _ ≤ (48+98304*(1+δ)^2)*‖a‖^2*((SmoothBallSobolev.smoothConstant : ℝ)^2*
          (∑ i : Fin 4,∑ k : Fin 4,‖D i k‖^2)) :=
        mul_le_mul_of_nonneg_left hcrit (mul_nonneg hK (sq_nonneg _))
      _ = ((48+98304*(1+δ)^2)*(SmoothBallSobolev.smoothConstant : ℝ)^2*‖a‖^2)*
          (∑ i : Fin 4,∑ k : Fin 4,‖D i k‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha hX
  linarith

theorem criticalEnergy_small (hF : ∀ i k,F i k=-(F k i)) (hsmall : 1024*δ^2≤(1/2 : ℝ))
    (ha : (48+98304*(1+δ)^2)*(SmoothBallSobolev.smoothConstant : ℝ)^2*‖a‖^2≤(1/2 : ℝ)) :
    GlobalCovariantTwoFormFlux.criticalEnergy F D hw≤(SmoothBallSobolev.smoothConstant : ℝ)^2*
      ((8/3 : ℝ)*covariantEnergy F D hw a+48*divergenceEnergy s F D hw a+48*lowerEnergy s F) := by
  have h := TwoFormCriticalHodge.criticalEnergy_le_gradient F D hw
  rw [gradientEnergy_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (energy_small s F D hw a hF hsmall ha) (sq_nonneg _))

theorem energy_bianchi (hF : ∀ i k,F i k=-(F k i)) (hsmall : 1024*δ^2≤(1/2 : ℝ))
    (ha : (48+98304*(1+δ)^2)*(SmoothBallSobolev.smoothConstant : ℝ)^2*‖a‖^2≤(1/2 : ℝ))
    (hB : ∀ i j k,derivative (GlobalCovariantTwoFormFlux.covariant F D hw a) i j k+
      derivative (GlobalCovariantTwoFormFlux.covariant F D hw a) j k i+
      derivative (GlobalCovariantTwoFormFlux.covariant F D hw a) k i j=0) :
    (∑ i : Fin 4,∑ k : Fin 4,‖D i k‖^2)≤48*divergenceEnergy s F D hw a+48*lowerEnergy s F := by
  have hC : covariantEnergy F D hw a=0 := by simp [covariantEnergy,cyclicEnergy,hB]
  have h := energy_small s F D hw a hF hsmall ha
  simpa only [hC,mul_zero,zero_add] using h

theorem energy_le (p : M) (hF : ∀ i k,F i k=-(F k i))
    (ha : (48+98304*(1+(1/64 : ℝ))^2)*(SmoothBallSobolev.smoothConstant : ℝ)^2*‖a‖^2≤(1/2 : ℝ)) :
    (∑ i : Fin 4,∑ k : Fin 4,‖D i k‖^2)≤(8/3 : ℝ)*covariantEnergy F D hw a+
      48*divergenceEnergy (NormalizedTwoFormPrincipalHodge.workingBall p) F D hw a+
      48*lowerEnergy (NormalizedTwoFormPrincipalHodge.workingBall p) F :=
  energy_small (NormalizedTwoFormPrincipalHodge.workingBall p) F D hw a hF (by norm_num) ha

end
end YangMillsUniqueness.Geometry.NormalizedSmoothMetricHodge
