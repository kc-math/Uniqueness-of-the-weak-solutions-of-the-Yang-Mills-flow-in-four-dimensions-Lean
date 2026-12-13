import YangMillsUniqueness.Analysis.TimeCoefficientProducts

/-!
# Identifying the nonlinear term of a weak L2 evolution limit

The actual critical products have the same faithful nested-L1 image as
their L2-by-L2 products. The latter converge strongly. Dual separation
then identifies the nonlinear term of the retained weak L2 limit with
the actual commutator of the same limiting connection and generator.
-/

namespace YangMillsUniqueness.TimeProductLimits

noncomputable section
open MeasureTheory Geometry Spatial Filter
open TimeCoefficientProducts
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {Ω J : Type*} [MeasurableSpace Ω] [MeasurableSpace J]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure J) [IsFiniteMeasure ν]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem lowLeft_ae (a : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν)
    (z : Lp (Lp (MatrixFiber rank) 2 μ) 2 ν) :
    ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, ∀ i, lowLeft (rank := rank) μ ν a z t x i = a t x i*z t x := by
  filter_upwards [((leftFiber (rank := rank)).holderL μ 2 2 1).coeFn_holder (r := (1 : ℝ≥0∞)) a z] with t ht
  change lowLeft (rank := rank) μ ν a z t = _ at ht
  rw [ht]
  filter_upwards [(leftFiber (rank := rank)).coeFn_holder (r := (1 : ℝ≥0∞)) (a t) (z t)] with x hx
  change ((leftFiber (rank := rank)).holderL μ 2 2 1 (a t) (z t)) x = _ at hx
  intro i
  rw [hx, leftFiber_apply]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem lowRight_ae (a : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν)
    (z : Lp (Lp (MatrixFiber rank) 2 μ) 2 ν) :
    ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, ∀ i, lowRight (rank := rank) μ ν a z t x i = z t x*a t x i := by
  filter_upwards [((rightFiber (rank := rank)).holderL μ 2 2 1).coeFn_holder (r := (1 : ℝ≥0∞)) a z] with t ht
  change lowRight (rank := rank) μ ν a z t = _ at ht
  rw [ht]
  filter_upwards [(rightFiber (rank := rank)).coeFn_holder (r := (1 : ℝ≥0∞)) (a t) (z t)] with x hx
  change ((rightFiber (rank := rank)).holderL μ 2 2 1 (a t) (z t)) x = _ at hx
  intro i
  rw [hx, rightFiber_apply]

theorem lower_left
    (a₄ : Lp (Lp (CoefficientFiber rank) 4 μ) ∞ ν) (a₂ : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν)
    (z₄ : Lp (Lp (MatrixFiber rank) 4 μ) 2 ν) (z₂ : Lp (Lp (MatrixFiber rank) 2 μ) 2 ν)
    (ha : ∀ᵐ t ∂ν, a₄ t =ᵐ[μ] a₂ t) (hz : ∀ᵐ t ∂ν, z₄ t =ᵐ[μ] z₂ t) :
    DoubleLpEmbedding.lower μ ν (criticalLeft (rank := rank) μ ν a₄ z₄) = lowLeft (rank := rank) μ ν a₂ z₂ := by
  apply Lp.ext
  filter_upwards [DoubleLpEmbedding.lower_ae μ ν (criticalLeft (rank := rank) μ ν a₄ z₄),
    criticalLeft_ae μ ν a₄ z₄, lowLeft_ae μ ν a₂ z₂, ha, hz] with t ht hc hl hat hzt
  rw [ht]
  apply Lp.ext
  filter_upwards [FiniteMeasureLp.twoToOne_ae μ (criticalLeft (rank := rank) μ ν a₄ z₄ t),
    hc, hl, hat, hzt] with x hx hcx hlx hax hzx
  rw [hx]
  ext i
  rw [hcx i, hlx i, hax, hzx]

theorem lower_right
    (a₄ : Lp (Lp (CoefficientFiber rank) 4 μ) ∞ ν) (a₂ : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν)
    (z₄ : Lp (Lp (MatrixFiber rank) 4 μ) 2 ν) (z₂ : Lp (Lp (MatrixFiber rank) 2 μ) 2 ν)
    (ha : ∀ᵐ t ∂ν, a₄ t =ᵐ[μ] a₂ t) (hz : ∀ᵐ t ∂ν, z₄ t =ᵐ[μ] z₂ t) :
    DoubleLpEmbedding.lower μ ν (criticalRight (rank := rank) μ ν a₄ z₄) = lowRight (rank := rank) μ ν a₂ z₂ := by
  apply Lp.ext
  filter_upwards [DoubleLpEmbedding.lower_ae μ ν (criticalRight (rank := rank) μ ν a₄ z₄),
    criticalRight_ae μ ν a₄ z₄, lowRight_ae μ ν a₂ z₂, ha, hz] with t ht hc hl hat hzt
  rw [ht]
  apply Lp.ext
  filter_upwards [FiniteMeasureLp.twoToOne_ae μ (criticalRight (rank := rank) μ ν a₄ z₄ t),
    hc, hl, hat, hzt] with x hx hcx hlx hax hzx
  rw [hx]
  ext i
  rw [hcx i, hlx i, hax, hzx]

theorem identify {l : Filter ℕ} [NeBot l]
    (u D B : ℕ → Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν)
    (u₀ D₀ B₀ : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν)
    (a b : ℕ → Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν)
    (a₀ : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν)
    (z : ℕ → Lp (Lp (MatrixFiber rank) 2 μ) 2 ν) (s : Lp (Lp (MatrixFiber rank) 2 μ) 2 ν)
    (a₄ b₄ : ℕ → Lp (Lp (CoefficientFiber rank) 4 μ) ∞ ν)
    (a₀₄ : Lp (Lp (CoefficientFiber rank) 4 μ) ∞ ν)
    (z₄ : ℕ → Lp (Lp (MatrixFiber rank) 4 μ) 2 ν) (s₄ : Lp (Lp (MatrixFiber rank) 4 μ) 2 ν)
    (ha : ∀ n, ∀ᵐ t ∂ν, a₄ n t =ᵐ[μ] a n t)
    (hb : ∀ n, ∀ᵐ t ∂ν, b₄ n t =ᵐ[μ] b n t)
    (ha₀ : ∀ᵐ t ∂ν, a₀₄ t =ᵐ[μ] a₀ t)
    (hz : ∀ n, ∀ᵐ t ∂ν, z₄ n t =ᵐ[μ] z n t)
    (hs : ∀ᵐ t ∂ν, s₄ t =ᵐ[μ] s t)
    (he : ∀ n, u n-D n-B n = criticalLeft (rank := rank) μ ν (a₄ n) (z₄ n)-
      criticalRight (rank := rank) μ ν (b₄ n) (z₄ n))
    (hu : ∀ Z, Tendsto (fun n => inner ℝ (u n) Z) l (𝓝 (inner ℝ u₀ Z)))
    (hD : ∀ Z, Tendsto (fun n => inner ℝ (D n) Z) l (𝓝 (inner ℝ D₀ Z)))
    (hB : Tendsto B l (𝓝 B₀))
    (haL : Tendsto a l (𝓝 a₀)) (hbL : Tendsto b l (𝓝 a₀)) (hzL : Tendsto z l (𝓝 s)) :
    u₀ = B₀+D₀+CoulombEvolutionRHS.bracket ν a₀₄ s₄ := by
  let L := DoubleLpEmbedding.lower (V := CoefficientFiber rank) μ ν
  have hweak : ∀ Z, Tendsto (fun n => inner ℝ (u n-D n-B n) Z) l (𝓝 (inner ℝ (u₀-D₀-B₀) Z)) := by
    intro Z
    simpa only [inner_sub_left] using ((hu Z).sub (hD Z)).sub (hB.inner tendsto_const_nhds)
  have hstrong : Tendsto (fun n => L (u n-D n-B n)) l
      (𝓝 (L (CoulombEvolutionRHS.bracket ν a₀₄ s₄))) := by
    have hleft := ((lowLeft (rank := rank) μ ν).continuous₂.tendsto (a₀,s)).comp (haL.prodMk_nhds hzL)
    have hright := ((lowRight (rank := rank) μ ν).continuous₂.tendsto (a₀,s)).comp (hbL.prodMk_nhds hzL)
    have hh := hleft.sub hright
    have hn (n : ℕ) : L (u n-D n-B n) = lowLeft (rank := rank) μ ν (a n) (z n)-lowRight (rank := rank) μ ν (b n) (z n) := by
      calc
        _ = L (criticalLeft (rank := rank) μ ν (a₄ n) (z₄ n)-criticalRight (rank := rank) μ ν (b₄ n) (z₄ n)) := congrArg L (he n)
        _ = L (criticalLeft (rank := rank) μ ν (a₄ n) (z₄ n))-L (criticalRight (rank := rank) μ ν (b₄ n) (z₄ n)) := map_sub L _ _
        _ = _ := congrArg₂ (·-·)
          (lower_left (rank := rank) μ ν (a₄ n) (a n) (z₄ n) (z n) (ha n) (hz n))
          (lower_right (rank := rank) μ ν (b₄ n) (b n) (z₄ n) (z n) (hb n) (hz n))
    have hzero : L (CoulombEvolutionRHS.bracket ν a₀₄ s₄) =
        lowLeft (rank := rank) μ ν a₀ s-lowRight (rank := rank) μ ν a₀ s := by
      calc
        _ = L (criticalLeft (rank := rank) μ ν a₀₄ s₄-criticalRight (rank := rank) μ ν a₀₄ s₄) :=
          congrArg L (critical_bracket μ ν a₀₄ s₄).symm
        _ = L (criticalLeft (rank := rank) μ ν a₀₄ s₄)-L (criticalRight (rank := rank) μ ν a₀₄ s₄) := map_sub L _ _
        _ = _ := congrArg₂ (·-·) (lower_left (rank := rank) μ ν a₀₄ a₀ s₄ s ha₀ hs)
          (lower_right (rank := rank) μ ν a₀₄ a₀ s₄ s ha₀ hs)
    have hraw : Tendsto (fun n => lowLeft (rank := rank) μ ν (a n) (z n)-
        lowRight (rank := rank) μ ν (b n) (z n)) l
        (𝓝 (lowLeft (rank := rank) μ ν a₀ s-lowRight (rank := rank) μ ν a₀ s)) := hh
    rw [← hzero] at hraw
    exact hraw.congr' (Eventually.of_forall fun n => (hn n).symm)
  have heq := WeakBanachImage.image_eq_of_weak_and_strong L hweak hstrong
  have hv := DoubleLpEmbedding.lower_injective (V := CoefficientFiber rank) μ ν heq
  have hsum := (sub_eq_iff_eq_add.mp hv.symm)
  exact (sub_eq_iff_eq_add.mp hsum).trans (by abel)

end
end YangMillsUniqueness.TimeProductLimits
