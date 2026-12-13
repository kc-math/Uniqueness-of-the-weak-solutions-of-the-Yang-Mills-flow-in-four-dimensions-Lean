import YangMillsUniqueness.Spatial.SubspaceConnectionApproximation
import YangMillsUniqueness.Spatial.SmoothBallCriticalMultiplier

/-! Actual compact smooth Lie approximation of an arbitrary compactly
supported H1 one-form test. Values converge in L2 and critical L4, and
its full genuine derivative tensor converges in L2. Every approximant
has the same compact support bound, chosen before the test. -/

namespace YangMillsUniqueness.Spatial.CompactCriticalLieApproximation
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment WeakNormalBallTrace WeakConnectionSobolev
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 4000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance finite_ball (b : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball b r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {b : Domain} {r : ℝ} {K : Set Domain}

theorem exists_approximation (G : ClosedMatrixGroup rank) (hr : 0<r)
    (C : CompactInteriorCutoff.Data K (ball b r))
    (q : Values (rank := rank) b r) (D : Gradients (rank := rank) b r)
    (hw : ∀ j, WeakGradient (ball b r) (q j) (D j))
    (hl : ∀ᵐ x ∂domainMeasure (ball b r), ∀ j, q j x∈G.lie)
    (hs : ∀ j, ∀ᵐ x ∂domainMeasure (ball b r), x∉K → q j x=0) :
    ∃ (f : ℕ → Domain → CoefficientFiber rank)
      (Q₂ : ℕ → Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))
      (Q₄ : ℕ → Lp (CoefficientFiber rank) 4 (domainMeasure (ball b r)))
      (Dn : ℕ → Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (ball b r))),
      (∀ n j, ContDiff ℝ (⊤ : ℕ∞) (fun x => f n x j)) ∧
      (∀ n, HasCompactSupport (f n)) ∧ (∀ n, tsupport (f n)⊆tsupport C.value) ∧
      (∀ n x j, f n x j∈G.lie) ∧
      (∀ n, Q₂ n =ᵐ[domainMeasure (ball b r)] f n) ∧
      (∀ n, Q₄ n =ᵐ[domainMeasure (ball b r)] f n) ∧
      (∀ n, Dn n =ᵐ[domainMeasure (ball b r)] fun x => WithLp.toLp 2 (fun j : Fin 4 => WithLp.toLp 2
        (fun k : Fin 4 => fderiv ℝ (fun y => f n y j) x (EuclideanSpace.single k 1)))) ∧
      Tendsto Q₂ atTop (𝓝 (valueTwo q)) ∧ Tendsto Q₄ atTop (𝓝 (valueFour b hr q D hw)) ∧
      Tendsto Dn atTop (𝓝 (HilbertArrayLp.assemble (domainMeasure (ball b r)) 2 D)) := by
  obtain ⟨B⟩ := SubspaceConnectionApproximation.nonempty_approximation G.lie hr q D hw hl
  let f : ℕ → Domain → CoefficientFiber rank := fun n x => WithLp.toLp 2 (fun j => C.value x • B.field n x j)
  let Q₂ := fun n => SmoothBallMultiplier.multiply b r C.value C.smooth.continuous (B.two n)
  let Q₄ := fun n => SmoothBallCriticalMultiplier.multiplyFour b r C.value C.smooth.continuous (B.four n)
  let qn := fun n j => WeakSobolevClosed.coefficientProjection (ball b r) j (B.two n)
  let En := fun n j => SmoothBallMultiplier.productGradient b r C.value (C.smooth.of_le (by simp)) (qn n j) (B.gradient n j)
  let Dn := fun n => HilbertArrayLp.assemble (domainMeasure (ball b r)) 2 (En n)
  have hqn (n : ℕ) (j : Fin 4) : qn n j =ᵐ[domainMeasure (ball b r)] fun x => B.field n x j := by
    filter_upwards [WeakSobolevClosed.coefficientProjection_ae (ball b r) j (B.two n),B.two_ae n] with x hp hb
    rw [hp,hb]
  have hEn (n : ℕ) (j : Fin 4) : En n j =ᵐ[domainMeasure (ball b r)]
      BallPoincare.coordinateGradient (fun x => C.value x • B.field n x j) := by
    filter_upwards [SmoothBallMultiplier.productGradient_ae b r C.value (C.smooth.of_le (by simp))
      (qn n j) (B.gradient n j),hqn n j,B.gradient_ae n j] with x he hq hd
    change En n j x=_ at he
    rw [he,SmoothBallMultiplier.coordinateGradient_smul C.value (C.smooth.of_le (by simp))
      (fun y => B.field n y j) ((B.smooth n j).of_le (by simp)) x]
    apply PiLp.ext
    intro k
    simp only [WeakCutoff.cutoffGradient_apply,hq,hd]
  have hfs (n : ℕ) : tsupport (f n)⊆tsupport C.value := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    apply hx
    change WithLp.toLp 2 (fun j => C.value x • B.field n x j)=0
    rw [image_eq_zero_of_notMem_tsupport hn]
    ext j
    simp only [PiLp.toLp_apply,zero_smul,PiLp.zero_apply]
  have hqs : ∀ᵐ x ∂domainMeasure (ball b r), x∉K → valueTwo q x=0 := by
    filter_upwards [valueTwo_ae q,ae_all_iff.mpr hs] with x hv hz
    intro hx
    rw [hv]
    ext j
    exact hz j hx
  have hq4s : ∀ᵐ x ∂domainMeasure (ball b r), x∉K → valueFour b hr q D hw x=0 := by
    filter_upwards [valueFour_ae b hr q D hw,ae_all_iff.mpr hs] with x hv hz
    intro hx
    rw [hv]
    ext j
    exact hz j hx
  have hqnt (j : Fin 4) : Tendsto (fun n => qn n j) atTop (𝓝 (q j)) := by
    have ht := ((WeakSobolevClosed.coefficientProjection (ball b r) j).continuous.tendsto (valueTwo q)).comp B.two_tendsto
    simpa only [qn,valueTwo,WeakSobolevClosed.coefficientProjection,HilbertArrayLp.project_assemble,
      Function.comp_def] using ht
  have hEnt (j : Fin 4) : Tendsto (fun n => En n j) atTop (𝓝 (D j)) := by
    have ht := (((SmoothBallMultiplier.derivativeTerm b r C.value (C.smooth.of_le (by simp))).continuous.tendsto (q j)).comp (hqnt j)).add
      (((SmoothBallMultiplier.multiply b r C.value C.smooth.continuous).continuous.tendsto (D j)).comp (B.gradient_tendsto j))
    change Tendsto (fun n => En n j) atTop
      (𝓝 (SmoothBallMultiplier.productGradient b r C.value (C.smooth.of_le (by simp)) (q j) (D j))) at ht
    rwa [SmoothBallCriticalMultiplier.productGradient_eq C hr (q j) (D j) (hw j) (hs j)] at ht
  refine ⟨f,Q₂,Q₄,Dn,fun n j => C.smooth.smul (B.smooth n j),
    fun n => C.compact_support.of_isClosed_subset (isClosed_tsupport _) (hfs n),hfs,
    fun n x j => G.lie.smul_mem _ (B.field_mem n x j),?_,?_,?_,?_,?_,?_⟩
  · intro n
    filter_upwards [SmoothBallMultiplier.multiply_ae b r C.value C.smooth.continuous (B.two n),B.two_ae n] with x hm hb
    change Q₂ n x=f n x
    rw [hm,hb]
    ext j
    rfl
  · intro n
    filter_upwards [SmoothBallCriticalMultiplier.multiplyFour_ae b r C.value C.smooth.continuous (B.four n),B.four_ae n] with x hm hb
    change Q₄ n x=f n x
    rw [hm,hb]
    ext j
    rfl
  · intro n
    filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball b r)) 2 (En n),ae_all_iff.mpr (hEn n)] with x ha hd
    change Dn n x=_
    rw [ha]
    apply PiLp.ext
    intro j
    change En n j x=_
    rw [hd j]
    apply PiLp.ext
    intro k
    rw [SmoothWeakGradient.coordinateGradient_apply]
  · have ht := ((SmoothBallMultiplier.multiply b r C.value C.smooth.continuous).continuous.tendsto (valueTwo q)).comp B.two_tendsto
    rwa [SmoothBallCriticalMultiplier.multiplyTwo_eq C (valueTwo q) hqs] at ht
  · have ht := ((SmoothBallCriticalMultiplier.multiplyFour b r C.value C.smooth.continuous).continuous.tendsto (valueFour b hr q D hw)).comp B.four_tendsto
    rwa [SmoothBallCriticalMultiplier.multiplyFour_eq C (valueFour b hr q D hw) hq4s] at ht
  · exact HilbertArrayLp.tendsto_assemble (domainMeasure (ball b r)) 2 hEnt

end
end YangMillsUniqueness.Spatial.CompactCriticalLieApproximation
