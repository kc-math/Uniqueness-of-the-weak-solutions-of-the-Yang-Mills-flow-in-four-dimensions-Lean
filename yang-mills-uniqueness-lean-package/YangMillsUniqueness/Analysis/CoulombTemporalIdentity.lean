import YangMillsUniqueness.Analysis.CoulombDifferenceEquation
import YangMillsUniqueness.Analysis.TimeProductLimits
import YangMillsUniqueness.Analysis.PrimitiveOfDifferenceLimit
import YangMillsUniqueness.Analysis.CoulombTimeDerivative

/-!
# The genuine temporal Coulomb connection identity

Actual time differences, closed spatial weak graphs, and strong L1
product limits prove the Bochner primitive of the Coulomb connection.
The same logarithmic temporal generator supplies its spatial derivative
and critical representative. No time derivative, primitive, or evolution
equation of the Coulomb connection is an assumption.

This theorem is conditional on the chosen actual small spatial Coulomb
path and its normalized gauge velocity. Small-gauge existence from
curvature alone and the final geometric flow comparison remain separate.
-/

namespace YangMillsUniqueness.CoulombTemporalIdentity

noncomputable section
open MeasureTheory Geometry Spatial Filter Set Metric
open WeakCoulombAlignment RelativeGaugePath CoulombPathTimeFields RelativeQuotientCompactness
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r M ρ : ℝ} {G : ClosedMatrixGroup rank}
    (P : Path G c r M ρ) (T : ℝ)
local notation "μₓ" => domainMeasure (ball c r)
local notation "νₜ" => volume.restrict (Icc (0 : ℝ) T)

def evolution (W : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 (volume : Measure ℝ))
    (D : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 νₜ) (s₄ : Lp (Lp (MatrixFiber rank) 4 μₓ) 2 νₜ) :
    Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 νₜ :=
  CoulombEvolutionRHS.rhs νₜ (orthogonal P) (continuous_orthogonal P).stronglyMeasurable
    (LpToLpRestrictCLM ℝ (Lp (CoefficientFiber rank) 2 μₓ) ℝ volume 2 (Icc (0 : ℝ) T) W)
    D (connectionFour P T 0) s₄

theorem norm_evolution_le
    (hρ : (34*(SmoothBallSobolev.smoothConstant : ℝ))*ρ ≤ 1/2)
    (W : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 (volume : Measure ℝ))
    (D : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 νₜ) (s₄ : Lp (Lp (MatrixFiber rank) 4 μₓ) 2 νₜ)
    (hD : ‖D‖ ≤ 2*‖W‖) (hs : ‖s₄‖ ≤ (17*(SmoothBallSobolev.smoothConstant : ℝ))*‖D‖) :
    ‖evolution P T W D s₄‖ ≤ 4*‖W‖ := by
  have hρ₀ : 0 ≤ ρ := (norm_nonneg (P.node 0).connection.four).trans (P.four_bound 0)
  have hbr : 2*‖connectionFour P T 0‖*‖s₄‖ ≤
      (34*(SmoothBallSobolev.smoothConstant : ℝ)*ρ)*‖D‖ := by
    calc
      _ ≤ 2*ρ*((17*(SmoothBallSobolev.smoothConstant : ℝ))*‖D‖) := by
        gcongr
        exact norm_connectionFour_le P T 0
      _ = _ := by ring
  have hb := CoulombEvolutionRHS.norm_rhs_le νₜ (orthogonal P)
    (continuous_orthogonal P).stronglyMeasurable
    (LpToLpRestrictCLM ℝ (Lp (CoefficientFiber rank) 2 μₓ) ℝ volume 2 (Icc (0 : ℝ) T) W)
    D (connectionFour P T 0) s₄
  have hWb := norm_Lp_toLp_restrict_le (Icc (0 : ℝ) T) W
  change ‖LpToLpRestrictCLM ℝ (Lp (CoefficientFiber rank) 2 μₓ) ℝ volume 2 (Icc (0 : ℝ) T) W‖ ≤ ‖W‖ at hWb
  change ‖evolution P T W D s₄‖ ≤ _ at hb
  have hmargin := mul_le_mul_of_nonneg_right hρ (norm_nonneg D)
  nlinarith

theorem exists_primitive (hr : 0 < r)
    (hρ : (34*(SmoothBallSobolev.smoothConstant : ℝ))*ρ ≤ 1/2)
    (v : Lp (Lp (MatrixFiber rank) 2 μₓ) 2 (volume : Measure ℝ))
    (W : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 (volume : Measure ℝ))
    (hv : ∀ t, (P.node t).gauge.val-(P.node 0).gauge.val = ∫ u in 0..t, v u)
    (hW : ∀ t, (P.node t).physical-(P.node 0).physical = ∫ u in 0..t, W u)
    (hm : ∀ᵐ t ∂νₜ, (∫ x, generator P T v t x ∂μₓ) = 0) :
    ∃ D : Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 νₜ,
      ∃ s₄ : Lp (Lp (MatrixFiber rank) 4 μₓ) 2 νₜ,
        (∀ᵐ t ∂νₜ, WeakGradient (ball c r) (generator P T v t) (D t)) ∧
        ‖D‖ ≤ 2*‖W‖ ∧
        (∀ᵐ t ∂νₜ, s₄ t =ᵐ[μₓ] generator P T v t) ∧
        ‖s₄‖ ≤ (17*(SmoothBallSobolev.smoothConstant : ℝ))*‖D‖ ∧
        ‖evolution P T W D s₄‖ ≤ 4*‖W‖ ∧
        ∀ t ∈ Icc (0 : ℝ) T, (P.node t).connection.two-(P.node 0).connection.two =
          ∫ u in 0..t, L2ZeroExtension.extend volume (Icc (0 : ℝ) T) measurableSet_Icc (evolution P T W D s₄) u := by
  let h : ℕ → ℝ := fun n => 1/((n : ℝ)+1)
  have hh (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  have hlim : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨Dseq, hDseq, hDb, D, hD, hDnorm, f, hf, hfle, hDweak⟩ :=
    RelativeQuotientCompactness.exists_derivative P T hr hρ v W hv hW hh hlim
  letI : NeBot f := hf
  obtain ⟨q₄, hq₄, hqbound⟩ := exists_four_quotients P T hr v W hv hh Dseq hDseq hDb
  obtain ⟨s₄, hs₄, hsnorm⟩ := TimeSobolevCritical.exists_four νₜ c hr (generator P T v) D hD hm
  let C := ((SmoothBallSobolev.smoothConstant : ℝ)*(1+2/r))*(‖v‖+2*‖W‖)
  let u : ℕ → Lp (Lp (CoefficientFiber rank) 2 μₓ) 2 νₜ :=
    fun n => CoulombDifferenceEquation.candidate P T (Dseq n) W (q₄ n) (h n)
  change ∀ n, ‖q₄ n‖ ≤ C at hqbound
  have hρ₀ : 0 ≤ ρ := (norm_nonneg (P.node 0).connection.four).trans (P.four_bound 0)
  have hub (n : ℕ) : ‖u n‖ ≤ 3*‖W‖+2*ρ*C := by
    have hn := CoulombDifferenceEquation.norm_candidate_le P T (Dseq n) W (q₄ n) (hh n)
    have hp := mul_le_mul_of_nonneg_left (hqbound n) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hρ₀)
    change ‖u n‖ ≤ _ at hn
    nlinarith [hDb n]
  obtain ⟨u₀, _hunorm, g, hg, hgf, huweak⟩ := HilbertWeakCompactness.exists_weak_limit_refinement
    (f := f) (u := u) (Eventually.of_forall hub)
  letI : NeBot g := hg
  have hgat : g ≤ atTop := hgf.trans hfle
  have heq : u₀ = evolution P T W D s₄ := by
    apply TimeProductLimits.identify (rank := rank) μₓ νₜ u Dseq (fun n => forcing P T W (h n))
      u₀ D (CoulombEvolutionRHS.conjugate νₜ (orthogonal P) (continuous_orthogonal P).stronglyMeasurable
        (LpToLpRestrictCLM ℝ (Lp (CoefficientFiber rank) 2 μₓ) ℝ volume 2 (Icc (0 : ℝ) T) W))
      (fun n => connectionTwo P T (h n)) (fun _ => connectionTwo P T 0) (connectionTwo P T 0)
      (fun n => quotient P (Icc (0 : ℝ) T) v (h n)) (generator P T v)
      (fun n => connectionFour P T (h n)) (fun _ => connectionFour P T 0) (connectionFour P T 0) q₄ s₄
      (fun n => connection_compatible P T (h n)) (fun _ => connection_compatible P T 0)
      (connection_compatible P T 0) hq₄ hs₄
      (fun n => CoulombDifferenceEquation.candidate_sub P T (Dseq n) W (q₄ n) (h n))
      huweak (fun Z => (hDweak Z).mono_left hgf)
      ((tendsto_forcing P T W hh hlim).mono_left hgat)
      ((tendsto_connectionTwo P T hlim).mono_left hgat) tendsto_const_nhds
      ((tendsto_quotient P (Icc (0 : ℝ) T) v hh hlim).mono_left hgat)
  have hprim := PrimitiveOfDifferenceLimit.of_weak_limit (two_continuous P) hh hlim u u₀ hgat
    (fun n => CoulombDifferenceEquation.candidate_ae P T hr v W hv hW (hh n) (Dseq n) (hDseq n) (q₄ n) (hq₄ n)) huweak
  rw [heq] at hprim
  exact ⟨D, s₄, hD, hDnorm, hs₄, hsnorm, norm_evolution_le P T hρ W D s₄ hDnorm hsnorm, hprim⟩

end
end YangMillsUniqueness.CoulombTemporalIdentity
