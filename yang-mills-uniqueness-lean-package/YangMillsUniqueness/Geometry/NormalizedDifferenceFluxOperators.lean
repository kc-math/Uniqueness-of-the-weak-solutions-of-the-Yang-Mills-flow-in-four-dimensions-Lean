import YangMillsUniqueness.Geometry.NormalizedCompactFluxOperators
import YangMillsUniqueness.Analysis.FiniteReactionAbsorption

/-! Exact subtraction and quantitative bounds for the SAME native
normalized curvature flux and compact forcing operator. Constants are
constructed from actual bounded metric multipliers; all cutoff errors
retain the native curvature difference. -/
namespace YangMillsUniqueness.Geometry.NormalizedDifferenceFluxOperators
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric SmoothChartTwoFormH1
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
private theorem entry_le_sum {J : Type*} [Fintype J] (f : J → ℝ) (hf : ∀ j,0≤f j) (j : J) :
    f j≤∑ k,f k := Finset.single_le_sum (fun k _ => hf k) (Finset.mem_univ j)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {rank : ℕ} {p q : M} {b : Domain} {r : ℝ} (d : NormalizedChartTransitionWindow.Data p q b r)
local notation "w" => NormalizedChartTransitionWindow.window d
abbrev Index := (Fin 4×Fin 4)×(Fin 4×Fin 4)

def fluxBound : ℝ := ∑ z : Index,‖NormalizedWindowTwoFormFlux.multiply (rank := rank) d z.2.1 z.2.2 z.1.1 z.1.2‖

theorem fluxBound_nonneg : 0≤fluxBound (rank := rank) d := Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem multiplier_le_bound (i k j l : Fin 4) : ‖NormalizedWindowTwoFormFlux.multiply (rank := rank) d i k j l‖≤fluxBound (rank := rank) d :=
  entry_le_sum (fun z : Index =>
    ‖NormalizedWindowTwoFormFlux.multiply (rank := rank) d z.2.1 z.2.2 z.1.1 z.1.2‖)
    (fun _ => norm_nonneg _) (((j,l),(i,k)) : Index)

theorem flux_sub (F H : Fields rank 2 (NormalizedChartTransitionWindow.window d).U) (j l : Fin 4) :
    NormalizedWindowTwoFormFlux.flux d (fun i k => F i k-H i k) j l=
      NormalizedWindowTwoFormFlux.flux d F j l-NormalizedWindowTwoFormFlux.flux d H j l := by
  simp only [NormalizedWindowTwoFormFlux.flux,map_sub,Finset.sum_sub_distrib]

theorem norm_flux_le (F : Fields rank 2 (NormalizedChartTransitionWindow.window d).U) (j l : Fin 4) :
    ‖NormalizedWindowTwoFormFlux.flux d F j l‖≤fluxBound (rank := rank) d*(∑ z : Pair,‖F z.1 z.2‖) := by
  calc
    _ ≤ ∑ z : Pair,‖NormalizedWindowTwoFormFlux.multiply (rank := rank) d z.1 z.2 j l (F z.1 z.2)‖ := norm_sum_le _ _
    _ ≤ ∑ z : Pair,‖NormalizedWindowTwoFormFlux.multiply (rank := rank) d z.1 z.2 j l‖*‖F z.1 z.2‖ :=
      Finset.sum_le_sum (fun z _ => (NormalizedWindowTwoFormFlux.multiply d z.1 z.2 j l).le_opNorm _)
    _ ≤ ∑ z : Pair,fluxBound (rank := rank) d*‖F z.1 z.2‖ :=
      Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_right (multiplier_le_bound d z.1 z.2 j l) (norm_nonneg _))
    _ = _ := (Finset.mul_sum _ _ _).symm

variable {χ : Domain → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
  (hχbound : ∀ x∈(NormalizedChartTransitionWindow.window d).U,‖χ x‖≤1)
  {L : ℝ} (hL : 0≤L)
  (hdχ : ∀ x∈(NormalizedChartTransitionWindow.window d).U,‖WeakCutoff.scalarGradient χ x‖≤L)

theorem rightHandSide_sub (Q R : Lp (CoefficientFiber rank) 2 (NormalizedChartTransitionWindow.window d).sourceMeasure)
    (F H : Fields rank 2 (NormalizedChartTransitionWindow.window d).U) (l : Fin 4) :
    NormalizedCompactFluxOperators.rightHandSide d hχ hχbound hL hdχ (Q-R) (fun i k => F i k-H i k) l=
      NormalizedCompactFluxOperators.rightHandSide d hχ hχbound hL hdχ Q F l-
        NormalizedCompactFluxOperators.rightHandSide d hχ hχbound hL hdχ R H l := by
  simp only [NormalizedCompactFluxOperators.rightHandSide,map_sub,flux_sub,Finset.sum_sub_distrib]
  abel

def curvatureConstant : ℝ := 2048*L^2*(fluxBound (rank := rank) d)^2

theorem curvatureConstant_nonneg : 0≤curvatureConstant (rank := rank) d (L := L) := by
  unfold curvatureConstant
  positivity

theorem energy_le (Q : Lp (CoefficientFiber rank) 2 (NormalizedChartTransitionWindow.window d).sourceMeasure)
    (F : Fields rank 2 (NormalizedChartTransitionWindow.window d).U) :
    (∑ l : Fin 4,‖NormalizedCompactFluxOperators.rightHandSide d hχ hχbound hL hdχ Q F l‖^2)≤
      8*‖Q‖^2+curvatureConstant (rank := rank) d (L := L)*(∑ z : Pair,‖F z.1 z.2‖^2) := by
  have hM := fluxBound_nonneg (rank := rank) d
  have hS : 0≤∑ z : Pair,‖F z.1 z.2‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hb (l : Fin 4) : ‖NormalizedCompactFluxOperators.rightHandSide d hχ hχbound hL hdχ Q F l‖≤
      ‖Q‖+4*L*fluxBound (rank := rank) d*(∑ z : Pair,‖F z.1 z.2‖) := by
    have hf : (∑ j : Fin 4,‖NormalizedWindowTwoFormFlux.flux d F j l‖)≤
        4*(fluxBound (rank := rank) d*(∑ z : Pair,‖F z.1 z.2‖)) := by
      have he := Finset.sum_le_sum (s := Finset.univ) (fun j _ => norm_flux_le d F j l)
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using he
    exact (NormalizedCompactFluxOperators.norm_rightHandSide_le d hχ hχbound hL hdχ Q F l).trans
      ((add_le_add_right (mul_le_mul_of_nonneg_left hf hL) _).trans_eq (by ring))
  have hp (l : Fin 4) : ‖NormalizedCompactFluxOperators.rightHandSide d hχ hχbound hL hdχ Q F l‖^2≤
      2*‖Q‖^2+32*L^2*(fluxBound (rank := rank) d)^2*(∑ z : Pair,‖F z.1 z.2‖)^2 := by
    have hn := pow_le_pow_left₀ (norm_nonneg _) (hb l) 2
    nlinarith [sq_nonneg (‖Q‖-4*L*fluxBound (rank := rank) d*(∑ z : Pair,‖F z.1 z.2‖))]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hp l)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
  have hCS := FiniteReactionAbsorption.sum_sq_le_card (fun z : Pair => ‖F z.1 z.2‖)
  norm_num only [Fintype.card_prod,Fintype.card_fin,Nat.cast_ofNat] at hCS
  calc
    _ ≤ 8*‖Q‖^2+128*L^2*(fluxBound (rank := rank) d)^2*(∑ z : Pair,‖F z.1 z.2‖)^2 := by nlinarith [hs]
    _ ≤ 8*‖Q‖^2+128*L^2*(fluxBound (rank := rank) d)^2*(16*(∑ z : Pair,‖F z.1 z.2‖^2)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hCS (by positivity)) _
    _ = _ := by unfold curvatureConstant;ring

end
end YangMillsUniqueness.Geometry.NormalizedDifferenceFluxOperators
