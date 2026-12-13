import YangMillsUniqueness.Spatial.CurvatureBianchiTestForms

/-! Actual distributional Bianchi tests, including integrability of
every term. The equation uses compact smooth scalar tests and literal
matrix commutators. Strong spatial L2 convergence of both the connection
and curvature preserves it through constructed bounded test forms. -/

namespace YangMillsUniqueness.Spatial.WeakBianchi
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment HilbertCurvature
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ}

def Holds (U : Set Domain) (a : Domain → CoefficientFiber rank) (F : Domain → TensorFiber rank) : Prop :=
  ∀ φ : Domain → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ⊆U → ∀ i j k : Fin 4,
    Integrable (fun x => testDerivative φ x i • F x j k) (domainMeasure U) ∧
    Integrable (fun x => testDerivative φ x j • F x k i) (domainMeasure U) ∧
    Integrable (fun x => testDerivative φ x k • F x i j) (domainMeasure U) ∧
    Integrable (fun x => φ x • ⁅a x i,F x j k⁆) (domainMeasure U) ∧
    Integrable (fun x => φ x • ⁅a x j,F x k i⁆) (domainMeasure U) ∧
    Integrable (fun x => φ x • ⁅a x k,F x i j⁆) (domainMeasure U) ∧
    (∫ x,testDerivative φ x i • F x j k ∂domainMeasure U)+
      (∫ x,testDerivative φ x j • F x k i ∂domainMeasure U)+
      (∫ x,testDerivative φ x k • F x i j ∂domainMeasure U)=
    (∫ x,φ x • ⁅a x i,F x j k⁆ ∂domainMeasure U)+
      (∫ x,φ x • ⁅a x j,F x k i⁆ ∂domainMeasure U)+
      (∫ x,φ x • ⁅a x k,F x i j⁆ ∂domainMeasure U)

theorem Holds.congr {U : Set Domain} {a b : Domain → CoefficientFiber rank} {F E : Domain → TensorFiber rank}
    (h : Holds U a F) (ha : a =ᵐ[domainMeasure U] b) (hF : F =ᵐ[domainMeasure U] E) : Holds U b E := by
  intro φ hφ hc hs i j k
  obtain ⟨hi,hj,hk,hai,haj,hak,he⟩ := h φ hφ hc hs i j k
  have hl (p q s : Fin 4) : (fun x => testDerivative φ x p • F x q s)
      =ᵐ[domainMeasure U] fun x => testDerivative φ x p • E x q s :=
    hF.mono (fun _ hx => by dsimp only; rw [hx])
  have hn (p q s : Fin 4) : (fun x => φ x • ⁅a x p,F x q s⁆)
      =ᵐ[domainMeasure U] fun x => φ x • ⁅b x p,E x q s⁆ := by
    filter_upwards [ha,hF] with x ha hF
    rw [ha,hF]
  refine ⟨hi.congr (hl i j k),hj.congr (hl j k i),hk.congr (hl k i j),
    hai.congr (hn i j k),haj.congr (hn j k i),hak.congr (hn k i j),?_⟩
  rw [←integral_congr_ae (hl i j k),←integral_congr_ae (hl j k i),←integral_congr_ae (hl k i j),
    ←integral_congr_ae (hn i j k),←integral_congr_ae (hn j k i),←integral_congr_ae (hn k i j)]
  exact he

variable {b : Domain} {r : ℝ}
local notation "μ" => domainMeasure (ball b r)

theorem holds_iff_residual (a : Lp (CoefficientFiber rank) 2 μ) (F : Lp (TensorFiber rank) 2 μ) :
    Holds (ball b r) a F ↔ ∀ (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ),
      HasCompactSupport φ → tsupport φ⊆ball b r → ∀ i j k : Fin 4,
      CurvatureBianchiTestForms.residual b r φ hφ i j k a F=0 := by
  constructor
  · intro h φ hφ hc hs i j k
    obtain ⟨_hi,_hj,_hk,_hai,_haj,_hak,he⟩ := h φ hφ hc hs i j k
    rw [CurvatureBianchiTestForms.residual_apply]
    exact sub_eq_zero.mpr he
  · intro h φ hφ hc hs i j k
    refine ⟨CurvatureScalarTestForms.curvatureTest_integrable b r _
        (WeakCurvatureTestPolynomial.derivative_continuous φ hφ i) j k F,
      CurvatureScalarTestForms.curvatureTest_integrable b r _
        (WeakCurvatureTestPolynomial.derivative_continuous φ hφ j) k i F,
      CurvatureScalarTestForms.curvatureTest_integrable b r _
        (WeakCurvatureTestPolynomial.derivative_continuous φ hφ k) i j F,
      CurvatureBianchiTestForms.commutatorTest_integrable b r φ hφ i j k a F,
      CurvatureBianchiTestForms.commutatorTest_integrable b r φ hφ j k i a F,
      CurvatureBianchiTestForms.commutatorTest_integrable b r φ hφ k i j a F,?_⟩
    have he := h φ hφ hc hs i j k
    rw [CurvatureBianchiTestForms.residual_apply] at he
    exact sub_eq_zero.mp he

theorem of_tendsto {J : Type*} {l : Filter J} [NeBot l]
    {a : J → Lp (CoefficientFiber rank) 2 μ} {F : J → Lp (TensorFiber rank) 2 μ}
    {a₀ : Lp (CoefficientFiber rank) 2 μ} {F₀ : Lp (TensorFiber rank) 2 μ}
    (hB : ∀ᶠ n in l,Holds (ball b r) (a n) (F n))
    (ha : Tendsto a l (𝓝 a₀)) (hF : Tendsto F l (𝓝 F₀)) : Holds (ball b r) a₀ F₀ := by
  apply (holds_iff_residual a₀ F₀).mpr
  intro φ hφ hc hs i j k
  have hz : ∀ᶠ n in l,CurvatureBianchiTestForms.residual b r φ hφ i j k (a n) (F n)=0 :=
    hB.mono (fun n hn => (holds_iff_residual (a n) (F n)).mp hn φ hφ hc hs i j k)
  exact tendsto_nhds_unique (CurvatureBianchiTestForms.tendsto_residual b r φ hφ i j k ha hF)
    (tendsto_const_nhds.congr' (hz.mono (fun _ hn => hn.symm)))

end
end YangMillsUniqueness.Spatial.WeakBianchi
