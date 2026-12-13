import YangMillsUniqueness.Spatial.WeakGradientLimit
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Constructed weak derivatives on all Euclidean space

Compact smooth tests are genuinely in global L2 although Euclidean
volume is infinite. Pairing with these tests passes the weak derivative
through strong-value/weak-gradient limits without a finite-volume
assumption. Hilbert weak compactness constructs the bounded derivative.
-/

namespace YangMillsUniqueness.Spatial.GlobalWeakGradientLimit

noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

def scalarTest (f : Domain → ℝ) (hf : MemLp f 2 volume) :
    Lp (MatrixFiber rank) 2 (volume : Measure Domain) →L[ℝ] MatrixFiber rank :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing volume 2 2 (hf.toLp f)

theorem scalarTest_integrable (f : Domain → ℝ) (hf : MemLp f 2 volume)
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain)) : Integrable (fun x => f x • q x) volume :=
  memLp_one_iff_integrable.mp ((ContinuousLinearMap.lsmul ℝ ℝ).memLp_of_bilin 1 hf (Lp.memLp q))

theorem scalarTest_apply (f : Domain → ℝ) (hf : MemLp f 2 volume)
    (q : Lp (MatrixFiber rank) 2 (volume : Measure Domain)) :
    scalarTest f hf q = ∫ x, f x • q x := by
  rw [scalarTest, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp only [ContinuousLinearMap.lsmul_apply, hx]

def projection (i : Fin 4) : Lp (CoefficientFiber rank) 2 (volume : Measure Domain) →L[ℝ]
    Lp (MatrixFiber rank) 2 (volume : Measure Domain) :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).compLpL 2 volume

theorem projection_ae (i : Fin 4) (D : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) :
    projection i D =ᵐ[volume] fun x => D x i :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).coeFn_compLpL D

theorem weakGradient_of_strong_weak {ι : Type*} {l : Filter ι} [NeBot l]
    {q : ι → Lp (MatrixFiber rank) 2 (volume : Measure Domain)}
    {D : ι → Lp (CoefficientFiber rank) 2 (volume : Measure Domain)}
    {q₀ : Lp (MatrixFiber rank) 2 (volume : Measure Domain)}
    {D₀ : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)}
    (hgrad : ∀ᶠ n in l, WeakGradient univ (q n) (D n))
    (hq : Tendsto q l (𝓝 q₀))
    (hD : ∀ z : Lp (CoefficientFiber rank) 2 (volume : Measure Domain),
      Tendsto (fun n => inner ℝ (D n) z) l (𝓝 (inner ℝ D₀ z))) :
    WeakGradient univ q₀ D₀ := by
  intro φ hφ hs hu i
  have hφ₂ : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hs
  have hdφ₂ : MemLp (fun x => testDerivative φ x i) 2 volume :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hs.fderiv_apply ℝ (EuclideanSpace.single i 1))
  let J : Lp (MatrixFiber rank) 2 (volume : Measure Domain) →L[ℝ] MatrixFiber rank := scalarTest _ hdφ₂
  let K : Lp (CoefficientFiber rank) 2 (volume : Measure Domain) →L[ℝ] MatrixFiber rank :=
    (scalarTest φ hφ₂).comp (projection i)
  have hJ (v : Lp (MatrixFiber rank) 2 (volume : Measure Domain)) :
      J v = ∫ x, testDerivative φ x i • v x := scalarTest_apply _ _ v
  have hK (v : Lp (CoefficientFiber rank) 2 (volume : Measure Domain)) :
      K v = ∫ x, φ x • v x i := by
    rw [show K v = scalarTest φ hφ₂ (projection i v) from rfl, scalarTest_apply]
    apply integral_congr_ae
    filter_upwards [projection_ae i v] with x hx
    rw [hx]
  have he : (fun n => K (D n)) =ᶠ[l] fun n => -J (q n) := by
    filter_upwards [hgrad] with n hn
    rw [hK, hJ]
    have ht := (hn φ hφ hs hu i).2.2
    simp only [domainMeasure, Measure.restrict_univ] at ht
    exact (neg_eq_iff_eq_neg.mpr ht).symm
  have hsK : Tendsto (fun n => K (D n)) l (𝓝 (-J q₀)) :=
    ((J.continuous.tendsto q₀).comp hq).neg.congr' he.symm
  have hid : -J q₀ = K D₀ := WeakTimeDerivative.image_eq_of_weak_and_strong K hD hsK
  simp only [domainMeasure, Measure.restrict_univ]
  refine ⟨scalarTest_integrable _ hdφ₂ q₀, ?_, ?_⟩
  · apply (scalarTest_integrable φ hφ₂ (projection i D₀)).congr
    filter_upwards [projection_ae i D₀] with x hx
    rw [hx]
  · rw [← hJ, ← hK]
    exact neg_eq_iff_eq_neg.mp hid

theorem exists_weakGradient_limit {ι : Type*} {l : Filter ι} [NeBot l]
    {q : ι → Lp (MatrixFiber rank) 2 (volume : Measure Domain)}
    {D : ι → Lp (CoefficientFiber rank) 2 (volume : Measure Domain)}
    {q₀ : Lp (MatrixFiber rank) 2 (volume : Measure Domain)} {M : ℝ}
    (hgrad : ∀ᶠ n in l, WeakGradient univ (q n) (D n))
    (hbound : ∀ᶠ n in l, ‖D n‖ ≤ M) (hq : Tendsto q l (𝓝 q₀)) :
    ∃ D₀ : Lp (CoefficientFiber rank) 2 (volume : Measure Domain),
      WeakGradient univ q₀ D₀ ∧ ‖D₀‖ ≤ M := by
  obtain ⟨D₀, hb, f, hf, hfl, hw⟩ := HilbertWeakCompactness.exists_weak_limit_refinement hbound
  letI : NeBot f := hf
  exact ⟨D₀, weakGradient_of_strong_weak (hgrad.filter_mono hfl) (hq.mono_left hfl) hw, hb⟩

end
end YangMillsUniqueness.Spatial.GlobalWeakGradientLimit
