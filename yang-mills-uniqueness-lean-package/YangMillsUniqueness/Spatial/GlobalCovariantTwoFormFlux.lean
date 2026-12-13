import YangMillsUniqueness.Spatial.GlobalSmoothTwoFormFlux
import YangMillsUniqueness.Spatial.TwoFormCriticalHodge
import YangMillsUniqueness.Geometry.TwoFormPrincipalPerturbation

/-! Actual coordinate covariant derivatives of genuine global H1
two-forms with an L4 connection. The commutators and full metric flux
are genuine L2 classes. Quantitative cyclic and principal commutator
bounds retain explicit dimension-four constants. -/

namespace YangMillsUniqueness.Spatial.GlobalCovariantTwoFormFlux
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open GlobalWeakGradientLimit GlobalH1TwoFormHodge TwoFormHodgeAlgebra TwoFormPrincipalPerturbation
open scoped ENNReal Topology ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem norm_projection_le (i : Fin 4) (H : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) :
    ‖projection i H‖≤‖H‖ := by
  have hb : ‖projection i H‖≤1*‖H‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [projection_ae i H] with x hx
    rw [hx,one_mul]
    exact PiLp.norm_apply_le (H x) i
  simpa only [one_mul] using hb

theorem norm_three_sq_le {V : Type*} [NormedAddCommGroup V] (u v w : V) :
    ‖u+v+w‖^2≤3*‖u‖^2+3*‖v‖^2+3*‖w‖^2 := by
  have hn := (norm_add_le (u+v) w).trans (add_le_add_left (norm_add_le u v) ‖w‖)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith [sq_nonneg (‖u‖-‖v‖),sq_nonneg (‖v‖-‖w‖),sq_nonneg (‖w‖-‖u‖)]

theorem cyclicEnergy_le (H : Gradients rank) : cyclicEnergy (derivative H)≤9*(∑ i : Fin 4,∑ k : Fin 4,‖H i k‖^2) := by
  let T := derivative H
  have hp (i j k : Fin 4) := norm_three_sq_le (T i j k) (T j k i) (T k i j)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => Finset.sum_le_sum (s := Finset.univ) (fun k _ => hp i j k)))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hs
  have h₁ := sum_cycle (fun i j k => ‖T i j k‖^2)
  have h₂ := sum_cycle (fun i j k => ‖T j k i‖^2)
  rw [h₂,h₁] at hs
  change cyclicEnergy (derivative H)≤3*gradientEnergy (derivative H)+
    3*gradientEnergy (derivative H)+3*gradientEnergy (derivative H) at hs
  rw [gradientEnergy_eq] at hs
  linarith

variable (F : Values rank) (D : Gradients rank)
    (hw : ∀ i k,WeakGradient univ (F i k) (D i k))
    (a : Lp (CoefficientFiber rank) 4 (volume : Measure Domain))

def criticalEnergy : ℝ := ∑ i : Fin 4,∑ k : Fin 4,‖TwoFormCriticalHodge.four F D hw i k‖^2

def bracket (i k : Fin 4) : Lp (CoefficientFiber rank) 2 (volume : Measure Domain) :=
  WeakNeumannSolver.bracketL volume a (TwoFormCriticalHodge.four F D hw i k)

def covariant (i k : Fin 4) : Lp (CoefficientFiber rank) 2 (volume : Measure Domain) := D i k+bracket F D hw a i k

theorem covariant_ae (i k : Fin 4) : covariant F D hw a i k =ᵐ[volume]
    fun x => D i k x+WeakNeumannSolver.coefficientBracket (a x) (F i k x) := by
  filter_upwards [Lp.coeFn_add (D i k) (bracket F D hw a i k),
    WeakNeumannSolver.bracketL_ae volume a (TwoFormCriticalHodge.four F D hw i k),
    TwoFormCriticalHodge.four_ae F D hw i k] with x hc hb hf
  change covariant F D hw a i k x=_ at hc
  rw [hc]
  change D i k x+WeakNeumannSolver.bracketL volume a (TwoFormCriticalHodge.four F D hw i k) x=_
  rw [hb,hf]

theorem has_covariantGradient (i k : Fin 4) :
    Gauge.WeakCovariantGauge.HasCovariantGradient univ a (F i k) (covariant F D hw a i k) := by
  apply SmoothWeakGradient.weakGradient_congr (hw i k) (EventuallyEq.refl _ _)
  simp only [domainMeasure,Measure.restrict_univ]
  filter_upwards [covariant_ae F D hw a i k] with x hx
  rw [hx,add_sub_cancel_right]

theorem bracket_energy_le : (∑ i : Fin 4,∑ k : Fin 4,‖bracket F D hw a i k‖^2)≤4*‖a‖^2*criticalEnergy F D hw := by
  simp only [criticalEnergy,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro k _
  have h := pow_le_pow_left₀ (norm_nonneg _) (WeakNeumannSolver.norm_bracketL_le volume a (TwoFormCriticalHodge.four F D hw i k)) 2
  exact h.trans_eq (by ring)

theorem bracket_cyclic_energy_le : cyclicEnergy (derivative (bracket F D hw a))≤36*‖a‖^2*criticalEnergy F D hw := by
  have hc := cyclicEnergy_le (bracket F D hw a)
  have hb := bracket_energy_le F D hw a
  linarith

theorem ordinary_cyclic_energy_le : cyclicEnergy (derivative D)≤
    2*cyclicEnergy (derivative (covariant F D hw a))+72*‖a‖^2*criticalEnergy F D hw := by
  have hp (i j k : Fin 4) :
      ‖derivative D i j k+derivative D j k i+derivative D k i j‖^2≤
      2*‖derivative (covariant F D hw a) i j k+derivative (covariant F D hw a) j k i+
        derivative (covariant F D hw a) k i j‖^2+
      2*‖derivative (bracket F D hw a) i j k+derivative (bracket F D hw a) j k i+
        derivative (bracket F D hw a) k i j‖^2 := by
    have he : derivative D i j k+derivative D j k i+derivative D k i j=
        (derivative (covariant F D hw a) i j k+derivative (covariant F D hw a) j k i+
          derivative (covariant F D hw a) k i j)-
        (derivative (bracket F D hw a) i j k+derivative (bracket F D hw a) j k i+
          derivative (bracket F D hw a) k i j) := by
      simp only [derivative,covariant,map_add]
      abel
    rw [he]
    exact norm_sub_sq_le _ _
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => Finset.sum_le_sum (s := Finset.univ) (fun k _ => hp i j k)))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hs
  change cyclicEnergy (derivative D)≤2*cyclicEnergy (derivative (covariant F D hw a))+
    2*cyclicEnergy (derivative (bracket F D hw a)) at hs
  have hb := bracket_cyclic_energy_le F D hw a
  linarith

variable (B : GlobalSmoothTwoFormFlux.Coefficients)

theorem flux_covariant (j l : Fin 4) : Gauge.WeakCovariantGauge.HasCovariantGradient univ a
    (GlobalSmoothTwoFormFlux.flux B F j l) (GlobalSmoothTwoFormFlux.fluxGradient B F (covariant F D hw a) j l) :=
  GlobalSmoothTwoFormFlux.flux_covariant B a F D _ hw (covariant_ae F D hw a) j l

theorem principal_bracket_sq_le {L : ℝ} (hL : 0≤L) (hB : ∀ i k j l,(B i k j l).scalar.bound≤L) (l : Fin 4) :
    ‖GlobalSmoothTwoFormFlux.principal B (bracket F D hw a) l‖^2≤1024*L^2*‖a‖^2*criticalEnergy F D hw := by
  let f := fun q : Fin 4 × GlobalSmoothTwoFormFlux.Pair => GlobalSmoothScalarProduct.value (B q.2.1 q.2.2 q.1 l)
    (projection q.1 (bracket F D hw a q.2.1 q.2.2))
  have hp (q : Fin 4 × GlobalSmoothTwoFormFlux.Pair) : ‖f q‖≤2*L*‖a‖*‖TwoFormCriticalHodge.four F D hw q.2.1 q.2.2‖ := by
    calc
      _ ≤ (B q.2.1 q.2.2 q.1 l).scalar.bound*‖projection q.1 (bracket F D hw a q.2.1 q.2.2)‖ :=
        BoundedScalarLpOperator.norm_multiply_le _ 2 _
      _ ≤ L*‖bracket F D hw a q.2.1 q.2.2‖ := mul_le_mul (hB _ _ _ _)
        (norm_projection_le _ _) (norm_nonneg _) hL
      _ ≤ L*(2*‖a‖*‖TwoFormCriticalHodge.four F D hw q.2.1 q.2.2‖) :=
        mul_le_mul_of_nonneg_left (WeakNeumannSolver.norm_bracketL_le volume _ _) hL
      _ = _ := by ring
  have hs := norm_sum_sq_le f
  norm_num only [Fintype.card_prod,Fintype.card_fin,Nat.cast_ofNat] at hs
  have hsum : (∑ q : Fin 4 × GlobalSmoothTwoFormFlux.Pair,‖f q‖^2)≤
      ∑ q : Fin 4 × GlobalSmoothTwoFormFlux.Pair,4*L^2*‖a‖^2*‖TwoFormCriticalHodge.four F D hw q.2.1 q.2.2‖^2 := by
    apply Finset.sum_le_sum
    intro q _
    exact (pow_le_pow_left₀ (norm_nonneg _) (hp q) 2).trans_eq (by ring)
  have he : (∑ q : Fin 4 × GlobalSmoothTwoFormFlux.Pair,
      4*L^2*‖a‖^2*‖TwoFormCriticalHodge.four F D hw q.2.1 q.2.2‖^2)=16*L^2*‖a‖^2*criticalEnergy F D hw := by
    simp only [Fintype.sum_prod_type,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,criticalEnergy]
    ring
  have hpdef : (∑ q : Fin 4 × GlobalSmoothTwoFormFlux.Pair,f q)=GlobalSmoothTwoFormFlux.principal B (bracket F D hw a) l := by
    simp only [Fintype.sum_prod_type,f,GlobalSmoothTwoFormFlux.principal]
  rw [hpdef] at hs
  rw [he] at hsum
  linarith

theorem principal_bracket_energy_le {L : ℝ} (hL : 0≤L) (hB : ∀ i k j l,(B i k j l).scalar.bound≤L) :
    (∑ l : Fin 4,‖GlobalSmoothTwoFormFlux.principal B (bracket F D hw a) l‖^2)≤
      4096*L^2*‖a‖^2*criticalEnergy F D hw := by
  calc
    _ ≤ ∑ l : Fin 4,1024*L^2*‖a‖^2*criticalEnergy F D hw :=
      Finset.sum_le_sum (fun l _ => principal_bracket_sq_le F D hw a B hL hB l)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end
end YangMillsUniqueness.Spatial.GlobalCovariantTwoFormFlux
