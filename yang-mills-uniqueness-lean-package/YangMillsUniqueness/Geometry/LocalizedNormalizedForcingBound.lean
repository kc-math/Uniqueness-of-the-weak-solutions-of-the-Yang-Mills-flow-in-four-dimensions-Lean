import YangMillsUniqueness.Geometry.NormalizedDifferenceFluxOperators

/-! The actual compact normalized forcing retains the same scalar cutoff
before its coefficient components are projected. The quantitative compact
right-hand-side bound therefore uses the localized coefficient L2 class. -/

namespace YangMillsUniqueness.Geometry.LocalizedNormalizedForcingBound
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric SmoothChartTwoFormH1
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {rank : ℕ} {p q : M} {b : Domain} {r : ℝ}
  (d : NormalizedChartTransitionWindow.Data p q b r)
local notation "w" => NormalizedChartTransitionWindow.window d
variable {χ : Domain → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
  (hχU : tsupport χ⊆(NormalizedChartTransitionWindow.window d).U)
  (hχbound : ∀ x∈(NormalizedChartTransitionWindow.window d).U,‖χ x‖≤1)

def localizedOperator : Lp (CoefficientFiber rank) 2 (w).sourceMeasure →L[ℝ]
    Lp (CoefficientFiber rank) 2 (volume : Measure Domain) :=
  SupportedScalarExtension.operator (w).open_patch.measurableSet hχ.continuous
    (by norm_num : (0 : ℝ)≤1) hχbound 2

include hχU in
theorem localizedOperator_ae (Q : Lp (CoefficientFiber rank) 2 (w).sourceMeasure) :
    localizedOperator d hχ hχbound Q =ᵐ[volume] fun x => χ x • Q x :=
  SupportedScalarExtension.product_ae (w).open_patch.measurableSet hχ.continuous
    (by norm_num : (0 : ℝ)≤1) hχbound
    (fun x hx => image_eq_zero_of_notMem_tsupport (fun ht => hx (hχU ht))) 2 Q

include hχU in
theorem forcingOperator_eq_projection (Q : Lp (CoefficientFiber rank) 2 (w).sourceMeasure)
    (l : Fin 4) :
    NormalizedCompactFluxOperators.forcingOperator d hχ hχbound l Q=
      GlobalWeakGradientLimit.projection l (localizedOperator d hχ hχbound Q) := by
  apply Lp.ext
  have hp := (ae_restrict_iff' (w).open_patch.measurableSet).mp
    (CompactScalarGradient.project_ae (w).toWindow l Q)
  filter_upwards [NormalizedCompactFluxOperators.valueOperator_ae d hχ hχU hχbound
      (CompactScalarGradient.project (w).toWindow l Q),
    GlobalWeakGradientLimit.projection_ae l (localizedOperator d hχ hχbound Q),
    localizedOperator_ae d hχ hχU hχbound Q,hp] with x hv hg hl hp
  change NormalizedCompactFluxOperators.valueOperator d hχ hχbound
    (CompactScalarGradient.project (w).toWindow l Q) x=_
  rw [hv,hg,hl]
  by_cases hx : x∈(w).U
  · rw [hp hx]
    rfl
  · rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hχU ht)),zero_smul,zero_smul]
    rfl

include hχU in
theorem norm_forcingOperator_apply_le (Q : Lp (CoefficientFiber rank) 2 (w).sourceMeasure)
    (l : Fin 4) :
    ‖NormalizedCompactFluxOperators.forcingOperator d hχ hχbound l Q‖≤
      ‖localizedOperator d hχ hχbound Q‖ := by
  rw [forcingOperator_eq_projection d hχ hχU hχbound Q l]
  exact GlobalCovariantTwoFormFlux.norm_projection_le l _

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
variable {L : ℝ} (hL : 0≤L)
  (hdχ : ∀ x∈(NormalizedChartTransitionWindow.window d).U,
    ‖WeakCutoff.scalarGradient χ x‖≤L)

include hχU in
theorem norm_rightHandSide_le (Q : Lp (CoefficientFiber rank) 2 (w).sourceMeasure)
    (F : Fields rank 2 (w).U) (l : Fin 4) :
    ‖NormalizedCompactFluxOperators.rightHandSide d hχ hχbound hL hdχ Q F l‖≤
      ‖localizedOperator d hχ hχbound Q‖+
        L*(∑ j : Fin 4,‖NormalizedWindowTwoFormFlux.flux d F j l‖) := by
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact norm_forcingOperator_apply_le d hχ hχU hχbound Q l
  · calc
      _ ≤ ∑ j : Fin 4,‖NormalizedCompactFluxOperators.derivativeOperator d hχ hL hdχ j
          (NormalizedWindowTwoFormFlux.flux d F j l)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin 4,L*‖NormalizedWindowTwoFormFlux.flux d F j l‖ :=
        Finset.sum_le_sum (fun j _ =>
          NormalizedCompactFluxOperators.norm_derivativeOperator_apply_le d hχ hL hdχ j _)
      _ = _ := (Finset.mul_sum _ _ _).symm

include hχU in
theorem energy_le (Q : Lp (CoefficientFiber rank) 2 (w).sourceMeasure)
    (F : Fields rank 2 (w).U) :
    (∑ l : Fin 4,‖NormalizedCompactFluxOperators.rightHandSide d hχ hχbound hL hdχ Q F l‖^2)≤
      8*‖localizedOperator d hχ hχbound Q‖^2+
        NormalizedDifferenceFluxOperators.curvatureConstant (rank := rank) d (L := L)*
          (∑ z : Pair,‖F z.1 z.2‖^2) := by
  have hM := NormalizedDifferenceFluxOperators.fluxBound_nonneg (rank := rank) d
  have hS : 0≤∑ z : Pair,‖F z.1 z.2‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hb (l : Fin 4) :
      ‖NormalizedCompactFluxOperators.rightHandSide d hχ hχbound hL hdχ Q F l‖≤
        ‖localizedOperator d hχ hχbound Q‖+
          4*L*NormalizedDifferenceFluxOperators.fluxBound (rank := rank) d*
            (∑ z : Pair,‖F z.1 z.2‖) := by
    have hf : (∑ j : Fin 4,‖NormalizedWindowTwoFormFlux.flux d F j l‖)≤
        4*(NormalizedDifferenceFluxOperators.fluxBound (rank := rank) d*
          (∑ z : Pair,‖F z.1 z.2‖)) := by
      have he := Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => NormalizedDifferenceFluxOperators.norm_flux_le d F j l)
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using he
    exact (norm_rightHandSide_le d hχ hχU hχbound hL hdχ Q F l).trans
      ((add_le_add_right (mul_le_mul_of_nonneg_left hf hL) _).trans_eq (by ring))
  have hp (l : Fin 4) :
      ‖NormalizedCompactFluxOperators.rightHandSide d hχ hχbound hL hdχ Q F l‖^2≤
        2*‖localizedOperator d hχ hχbound Q‖^2+
          32*L^2*(NormalizedDifferenceFluxOperators.fluxBound (rank := rank) d)^2*
            (∑ z : Pair,‖F z.1 z.2‖)^2 := by
    have hn := pow_le_pow_left₀ (norm_nonneg _) (hb l) 2
    nlinarith [sq_nonneg (‖localizedOperator d hχ hχbound Q‖-
      4*L*NormalizedDifferenceFluxOperators.fluxBound (rank := rank) d*
        (∑ z : Pair,‖F z.1 z.2‖))]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hp l)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
  have hCS := FiniteReactionAbsorption.sum_sq_le_card (fun z : Pair => ‖F z.1 z.2‖)
  norm_num only [Fintype.card_prod,Fintype.card_fin,Nat.cast_ofNat] at hCS
  calc
    _ ≤ 8*‖localizedOperator d hχ hχbound Q‖^2+
        128*L^2*(NormalizedDifferenceFluxOperators.fluxBound (rank := rank) d)^2*
          (∑ z : Pair,‖F z.1 z.2‖)^2 := by nlinarith [hs]
    _ ≤ 8*‖localizedOperator d hχ hχbound Q‖^2+
        128*L^2*(NormalizedDifferenceFluxOperators.fluxBound (rank := rank) d)^2*
          (16*(∑ z : Pair,‖F z.1 z.2‖^2)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hCS (by positivity)) _
    _ = _ := by unfold NormalizedDifferenceFluxOperators.curvatureConstant;ring

end
end YangMillsUniqueness.Geometry.LocalizedNormalizedForcingBound
