import YangMillsUniqueness.Analysis.L2ClosedSubmodule
import YangMillsUniqueness.Spatial.WeakSobolevClosed
import YangMillsUniqueness.Spatial.HilbertArrayLp

/-!
# Actual spatial weak derivatives in Bochner L2 and their weak closure

Values and gradients form one actual Hilbert-valued time field. Its
almost-everywhere spatial weak graph is a closed linear constraint in
Bochner L2. Hilbert compactness therefore constructs a genuine L2 spatial
gradient of the same weak value limit, retaining the limiting filter.
The limit is not assumed to have spatial Sobolev regularity.
-/

namespace YangMillsUniqueness.TimeSobolevGraph

noncomputable section
open MeasureTheory Geometry Spatial Filter Set WithLp
open WeakCoulombAlignment WeakSobolevClosed
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    (U : Set Domain) (ν : Measure Ω)

def pair (q : Lp (Lp (MatrixFiber rank) 2 (domainMeasure U)) 2 ν)
    (D : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure U)) 2 ν) :
    Lp (Ambient (rank := rank) U) 2 ν :=
  (memLp_prodLp_iff.mpr ⟨Lp.memLp q, Lp.memLp D⟩).toLp (fun t => toLp 2 (q t, D t))

theorem pair_ae (q : Lp (Lp (MatrixFiber rank) 2 (domainMeasure U)) 2 ν)
    (D : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure U)) 2 ν) :
    pair U ν q D =ᵐ[ν] fun t => toLp 2 (q t, D t) := MemLp.coeFn_toLp _

def value : Lp (Ambient (rank := rank) U) 2 ν →L[ℝ]
    Lp (Lp (MatrixFiber rank) 2 (domainMeasure U)) 2 ν := (valueProjection U).compLpL 2 ν

def gradient : Lp (Ambient (rank := rank) U) 2 ν →L[ℝ]
    Lp (Lp (CoefficientFiber rank) 2 (domainMeasure U)) 2 ν := (gradientProjection U).compLpL 2 ν

theorem value_ae (Z : Lp (Ambient (rank := rank) U) 2 ν) :
    value U ν Z =ᵐ[ν] fun t => (Z t).fst := (valueProjection U).coeFn_compLpL Z

theorem gradient_ae (Z : Lp (Ambient (rank := rank) U) 2 ν) :
    gradient U ν Z =ᵐ[ν] fun t => (Z t).snd := (gradientProjection U).coeFn_compLpL Z

theorem value_pair (q : Lp (Lp (MatrixFiber rank) 2 (domainMeasure U)) 2 ν)
    (D : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure U)) 2 ν) : value U ν (pair U ν q D) = q := by
  apply Lp.ext
  filter_upwards [value_ae U ν (pair U ν q D), pair_ae U ν q D] with t ht hp
  rw [ht, hp]
  rfl

theorem gradient_pair (q : Lp (Lp (MatrixFiber rank) 2 (domainMeasure U)) 2 ν)
    (D : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure U)) 2 ν) : gradient U ν (pair U ν q D) = D := by
  apply Lp.ext
  filter_upwards [gradient_ae U ν (pair U ν q D), pair_ae U ν q D] with t ht hp
  rw [ht, hp]
  rfl

theorem norm_pair_sq (q : Lp (Lp (MatrixFiber rank) 2 (domainMeasure U)) 2 ν)
    (D : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure U)) 2 ν) :
    ‖pair U ν q D‖^2 = ‖q‖^2+‖D‖^2 := by
  have hq : Integrable (fun t => ‖q t‖^2) ν := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) q q
  have hD : Integrable (fun t => ‖D t‖^2) ν := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) D D
  calc
    _ = ∫ t, ‖pair U ν q D t‖^2 ∂ν := HilbertArrayLp.norm_sq_eq_integral ν _
    _ = ∫ t, (‖q t‖^2+‖D t‖^2) ∂ν := by
      apply integral_congr_ae
      filter_upwards [pair_ae U ν q D] with t ht
      rw [ht]
      exact WithLp.prod_norm_sq_eq_of_L2 _
    _ = (∫ t, ‖q t‖^2 ∂ν)+(∫ t, ‖D t‖^2 ∂ν) := integral_add hq hD
    _ = _ := by rw [← HilbertArrayLp.norm_sq_eq_integral ν q, ← HilbertArrayLp.norm_sq_eq_integral ν D]

theorem pair_value_gradient (Z : Lp (Ambient (rank := rank) U) 2 ν) :
    pair U ν (value U ν Z) (gradient U ν Z) = Z := by
  apply Lp.ext
  filter_upwards [pair_ae U ν (value U ν Z) (gradient U ν Z), value_ae U ν Z, gradient_ae U ν Z] with t hp hv hd
  rw [hp, hv, hd]
  rfl

theorem norm_gradient_le (Z : Lp (Ambient (rank := rank) U) 2 ν) : ‖gradient U ν Z‖ ≤ ‖Z‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [gradient_ae U ν Z] with t ht
  rw [ht]
  exact WithLp.norm_snd_le (p := 2) (α := Lp (MatrixFiber rank) 2 (domainMeasure U))
    (β := Lp (CoefficientFiber rank) 2 (domainMeasure U)) (Z t)

variable [IsFiniteMeasure (domainMeasure U)]

theorem pair_mem_weakGraph (q : Lp (Lp (MatrixFiber rank) 2 (domainMeasure U)) 2 ν)
    (D : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure U)) 2 ν)
    (h : ∀ᵐ t ∂ν, WeakGradient U (q t) (D t)) : ∀ᵐ t ∂ν, pair U ν q D t ∈ weakGraph U := by
  filter_upwards [pair_ae U ν q D, h] with t ht hw
  rw [ht]
  exact (mem_weakGraph_iff U _).mpr hw

theorem weakGradient_of_mem (Z : Lp (Ambient (rank := rank) U) 2 ν)
    (h : ∀ᵐ t ∂ν, Z t ∈ weakGraph U) :
    ∀ᵐ t ∂ν, WeakGradient U (value U ν Z t) (gradient U ν Z t) := by
  filter_upwards [h, value_ae U ν Z, gradient_ae U ν Z] with t ht hv hd
  rw [hv, hd]
  exact (mem_weakGraph_iff U _).mp ht

/-- Bounded actual graph fields construct a spatial L2 gradient for the
same weak value limit. No pointwise weak convergence is presumed. -/
theorem exists_gradient_of_weak_limit {l : Filter ι} [NeBot l]
    (q : ι → Lp (Lp (MatrixFiber rank) 2 (domainMeasure U)) 2 ν)
    (D : ι → Lp (Lp (CoefficientFiber rank) 2 (domainMeasure U)) 2 ν)
    (q₀ : Lp (Lp (MatrixFiber rank) 2 (domainMeasure U)) 2 ν) {M : ℝ}
    (hgrad : ∀ᶠ n in l, ∀ᵐ t ∂ν, WeakGradient U (q n t) (D n t))
    (hbound : ∀ᶠ n in l, ‖pair U ν (q n) (D n)‖ ≤ M)
    (hw : ∀ Z : Lp (Lp (MatrixFiber rank) 2 (domainMeasure U)) 2 ν,
      Tendsto (fun n => inner ℝ (q n) Z) l (𝓝 (inner ℝ q₀ Z))) :
    ∃ D₀ : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure U)) 2 ν,
      (∀ᵐ t ∂ν, WeakGradient U (q₀ t) (D₀ t)) ∧ ‖D₀‖ ≤ M ∧
      ∃ f : Filter ι, f.NeBot ∧ f ≤ l ∧
        ∀ Z : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure U)) 2 ν,
          Tendsto (fun n => inner ℝ (D n) Z) f (𝓝 (inner ℝ D₀ Z)) := by
  obtain ⟨Z₀, hb, f, hf, hle, hweak⟩ := HilbertWeakCompactness.exists_weak_limit_refinement hbound
  letI : NeBot f := hf
  letI : CompleteSpace (weakGraph (rank := rank) U) := (weakGraph_isClosed U).completeSpace_coe
  have hz : ∀ᵐ t ∂ν, Z₀ t ∈ weakGraph U :=
    L2ClosedSubmodule.of_weak_limit ν (weakGraph U)
      ((hgrad.mono fun n hn => pair_mem_weakGraph U ν (q n) (D n) hn).filter_mono hle) hweak
  have hq : q₀ = value U ν Z₀ := by
    apply ext_inner_right ℝ
    intro W
    have hp := WeakTimeDerivative.map_weak_limit (value U ν) hweak W
    simp only [value_pair] at hp
    exact tendsto_nhds_unique ((hw W).mono_left hle) hp
  refine ⟨gradient U ν Z₀, ?_, (norm_gradient_le U ν Z₀).trans hb, f, hf, hle, ?_⟩
  · rw [hq]
    exact weakGradient_of_mem U ν Z₀ hz
  · intro W
    simpa only [gradient_pair] using WeakTimeDerivative.map_weak_limit (gradient U ν) hweak W

end
end YangMillsUniqueness.TimeSobolevGraph
