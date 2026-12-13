import YangMillsUniqueness.Spatial.WeakGradientL1
import YangMillsUniqueness.Geometry.HilbertCurvature

/-!
# Actual distributional exterior derivatives at L1

The curl identity uses all compact C∞ scalar tests and Bochner integrals.
Strong L1 limits preserve it through bounded linear test maps. The
curvature predicate is the literal curl-plus-matrix-commutator equation;
it does not assume full weak derivatives of the connection.
-/

namespace YangMillsUniqueness.Spatial.WeakExterior

noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
variable {rank : ℕ}

def WeakCurl (U : Set Domain) (a : Domain → CoefficientFiber rank)
    (C : Domain → HilbertCurvature.TensorFiber rank) : Prop :=
  ∀ φ : Domain → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ i j : Fin 4,
      Integrable (fun x => testDerivative φ x i • a x j) (domainMeasure U) ∧
      Integrable (fun x => testDerivative φ x j • a x i) (domainMeasure U) ∧
      Integrable (fun x => φ x • C x i j) (domainMeasure U) ∧
      (∫ x, testDerivative φ x i • a x j ∂domainMeasure U) -
        (∫ x, testDerivative φ x j • a x i ∂domainMeasure U) =
          -(∫ x, φ x • C x i j ∂domainMeasure U)

def WeakCurvature (U : Set Domain) (a : Domain → CoefficientFiber rank)
    (F : Domain → HilbertCurvature.TensorFiber rank) : Prop :=
  WeakCurl U a (fun x => F x - HilbertCurvature.bracketFiber (a x) (a x))

theorem WeakCurl.congr {U : Set Domain} {a b : Domain → CoefficientFiber rank}
    {C E : Domain → HilbertCurvature.TensorFiber rank} (h : WeakCurl U a C)
    (hab : a =ᵐ[domainMeasure U] b) (hCE : C =ᵐ[domainMeasure U] E) : WeakCurl U b E := by
  intro φ hφ hs hu i j
  obtain ⟨h₁, h₂, h₃, he⟩ := h φ hφ hs hu i j
  have e₁ := hab.mono (fun x hx => congrArg (fun v : CoefficientFiber rank => testDerivative φ x i • v j) hx)
  have e₂ := hab.mono (fun x hx => congrArg (fun v : CoefficientFiber rank => testDerivative φ x j • v i) hx)
  have e₃ := hCE.mono (fun x hx => congrArg (fun v : HilbertCurvature.TensorFiber rank => φ x • v i j) hx)
  exact ⟨h₁.congr e₁, h₂.congr e₂, h₃.congr e₃, by
    rw [← integral_congr_ae e₁, ← integral_congr_ae e₂, ← integral_congr_ae e₃]
    exact he⟩

theorem WeakCurl.add {U : Set Domain} {a b : Domain → CoefficientFiber rank}
    {C E : Domain → HilbertCurvature.TensorFiber rank} (h : WeakCurl U a C) (k : WeakCurl U b E) :
    WeakCurl U (fun x => a x + b x) (fun x => C x + E x) := by
  intro φ hφ hs hu i j
  obtain ⟨h₁, h₂, h₃, he⟩ := h φ hφ hs hu i j
  obtain ⟨k₁, k₂, k₃, ke⟩ := k φ hφ hs hu i j
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [PiLp.add_apply, smul_add, Pi.add_def] using h₁.add k₁
  · simpa only [PiLp.add_apply, smul_add, Pi.add_def] using h₂.add k₂
  · simpa only [PiLp.add_apply, smul_add, Pi.add_def] using h₃.add k₃
  · simp only [PiLp.add_apply, smul_add]
    rw [integral_add h₁ k₁, integral_add h₂ k₂, integral_add h₃ k₃]
    rw [show (∫ x, testDerivative φ x i • a x j ∂domainMeasure U) +
        (∫ x, testDerivative φ x i • b x j ∂domainMeasure U) -
        ((∫ x, testDerivative φ x j • a x i ∂domainMeasure U) +
          (∫ x, testDerivative φ x j • b x i ∂domainMeasure U)) =
        ((∫ x, testDerivative φ x i • a x j ∂domainMeasure U) -
          (∫ x, testDerivative φ x j • a x i ∂domainMeasure U)) +
        ((∫ x, testDerivative φ x i • b x j ∂domainMeasure U) -
          (∫ x, testDerivative φ x j • b x i ∂domainMeasure U)) by abel, he, ke]
    abel

/-- Genuine componentwise weak derivatives imply the exterior equation. -/
theorem weakCurl_of_component_gradients {U : Set Domain} (a : Domain → CoefficientFiber rank)
    (D : Fin 4 → Domain → CoefficientFiber rank)
    (hD : ∀ k, WeakGradient U (fun x => a x k) (D k)) :
    WeakCurl U a (fun x => WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => D j x i - D i x j))) := by
  intro φ hφ hs hu i j
  obtain ⟨h₁, h₃, he⟩ := hD j φ hφ hs hu i
  obtain ⟨h₂, h₄, ke⟩ := hD i φ hφ hs hu j
  refine ⟨h₁, h₂, ?_, ?_⟩
  · simpa only [PiLp.toLp_apply, smul_sub, Pi.sub_def] using h₃.sub h₄
  · simp only [PiLp.toLp_apply, smul_sub]
    rw [integral_sub h₃ h₄, he, ke]
    abel

variable {c : Domain} {r : ℝ}

private def weightedTest {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Domain → ℝ) (hf : MemLp f ∞ (domainMeasure (ball c r))) (P : V →L[ℝ] MatrixFiber rank) :
    Lp V 1 (domainMeasure (ball c r)) →L[ℝ] MatrixFiber rank :=
  (WeakGradientL1.scalarTest f hf).comp (P.compLpL 1 (domainMeasure (ball c r)))

private theorem weightedTest_integrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Domain → ℝ) (hf : MemLp f ∞ (domainMeasure (ball c r))) (P : V →L[ℝ] MatrixFiber rank)
    (q : Lp V 1 (domainMeasure (ball c r))) :
    Integrable (fun x => f x • P (q x)) (domainMeasure (ball c r)) :=
  (WeakGradientL1.scalarTest_integrable f hf (P.compLpL 1 (domainMeasure (ball c r)) q)).congr
    ((P.coeFn_compLpL q).mono fun x hx => congrArg (f x • ·) hx)

private theorem weightedTest_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Domain → ℝ) (hf : MemLp f ∞ (domainMeasure (ball c r))) (P : V →L[ℝ] MatrixFiber rank)
    (q : Lp V 1 (domainMeasure (ball c r))) :
    weightedTest f hf P q = ∫ x, f x • P (q x) ∂domainMeasure (ball c r) := by
  rw [weightedTest, ContinuousLinearMap.comp_apply, WeakGradientL1.scalarTest_apply]
  apply integral_congr_ae
  filter_upwards [P.coeFn_compLpL q] with x hx
  rw [hx]

/-- Strong L1 convergence suffices for the exterior derivative; no full
gradient of the one-form is supplied as a convergence hypothesis. -/
theorem weakCurl_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {a : ι → Lp (CoefficientFiber rank) 1 (domainMeasure (ball c r))}
    {C : ι → Lp (HilbertCurvature.TensorFiber rank) 1 (domainMeasure (ball c r))}
    {a₀ : Lp (CoefficientFiber rank) 1 (domainMeasure (ball c r))}
    {C₀ : Lp (HilbertCurvature.TensorFiber rank) 1 (domainMeasure (ball c r))}
    (hcurl : ∀ᶠ n in l, WeakCurl (ball c r) (a n) (C n))
    (ha : Tendsto a l (𝓝 a₀)) (hC : Tendsto C l (𝓝 C₀)) :
    WeakCurl (ball c r) a₀ C₀ := by
  intro φ hφ hs hu i j
  have hm := SmoothBallMultiplier.memLp_top_ball_of_continuous c r hφ.continuous
  have hdm (k : Fin 4) : MemLp (fun x => testDerivative φ x k) ∞ (domainMeasure (ball c r)) :=
    SmoothBallMultiplier.memLp_top_ball_of_continuous c r
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  let P (k : Fin 4) := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) k
  let T := (P j).comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i)
  let J := weightedTest (fun x => testDerivative φ x i) (hdm i) (P j)
  let K := weightedTest (fun x => testDerivative φ x j) (hdm j) (P i)
  let L := weightedTest φ hm T
  have heq : (fun n => J (a n) - K (a n)) =ᶠ[l] fun n => -L (C n) := by
    filter_upwards [hcurl] with n hn
    simp only [J, K, L, weightedTest_apply]
    exact (hn φ hφ hs hu i j).2.2.2
  have hid : J a₀ - K a₀ = -L C₀ := tendsto_nhds_unique
    (((J.continuous.tendsto _).comp ha).sub ((K.continuous.tendsto _).comp ha))
    ((((L.continuous.tendsto _).comp hC).neg).congr' heq.symm)
  refine ⟨weightedTest_integrable _ (hdm i) (P j) a₀,
    weightedTest_integrable _ (hdm j) (P i) a₀, weightedTest_integrable φ hm T C₀, ?_⟩
  simpa only [J, K, L, P, T, weightedTest_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply] using hid

end
end YangMillsUniqueness.Spatial.WeakExterior
