import YangMillsUniqueness.Geometry.MetricPatchSymmetricForm
import YangMillsUniqueness.Spatial.CompactSingleLieOneForm

/-! Actual one-form metric operator coefficients preserve the proper
Lie algebra. Compact single-coefficient tests detect its literal scalar
pairing. The compact metric coercivity gives its quantitative lower bound. -/

namespace YangMillsUniqueness.Geometry.MetricOneFormScalarTesting
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial WeakCoulombAlignment ManifoldTangentMetric
open MetricPatchWeakPairing ChartMetricPairingOperator
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem norm_compLpL_le {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (p : ℝ≥0∞) [Fact (1≤p)] (μ : Measure Ω) (q : Lp E p μ) :
    ‖L.compLpL p μ q‖≤‖L‖*‖q‖ := L.norm_compLp_le q

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {p : M}

theorem oneField_apply (x : Domain) (A : CoefficientFiber rank) (i : Fin 4) :
    oneField p x A i=∑ j : Fin 4,(ChartMetricGram.density (metric p) x*(metric p x)⁻¹ i j) • A j := by
  simp only [oneField,sum_apply,smul_apply]
  change (∑ k : Fin 4,∑ j : Fin 4,(ChartMetricGram.density (metric p) x*(metric p x)⁻¹ k j) •
    HilbertArrayLp.single k (A j)) i=_
  have he : (∑ k : Fin 4,∑ j : Fin 4,(ChartMetricGram.density (metric p) x*(metric p x)⁻¹ k j) •
      HilbertArrayLp.single k (A j)) i=
      ∑ k : Fin 4,∑ j : Fin 4,((ChartMetricGram.density (metric p) x*(metric p x)⁻¹ k j) •
        HilbertArrayLp.single k (A j)) i := by
    have ho : (∑ k : Fin 4,∑ j : Fin 4,(ChartMetricGram.density (metric p) x*(metric p x)⁻¹ k j) •
        HilbertArrayLp.single k (A j)) i=
        ∑ k : Fin 4,(∑ j : Fin 4,(ChartMetricGram.density (metric p) x*(metric p x)⁻¹ k j) •
          HilbertArrayLp.single k (A j)) i :=
      map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i)
        (fun k : Fin 4 => ∑ j : Fin 4,(ChartMetricGram.density (metric p) x*(metric p x)⁻¹ k j) •
          HilbertArrayLp.single k (A j)) Finset.univ
    rw [ho]
    exact Finset.sum_congr rfl (fun k _ => map_sum
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i)
      (fun j : Fin 4 => (ChartMetricGram.density (metric p) x*(metric p x)⁻¹ k j) •
        HilbertArrayLp.single k (A j)) Finset.univ)
  rw [he,Finset.sum_comm]
  simp only [PiLp.smul_apply,HilbertArrayLp.single_apply,PiLp.toLp_apply,Pi.single_apply,smul_ite,smul_zero]
  simp

theorem inner_single (l : Fin 4) (v : MatrixFiber rank) (A : CoefficientFiber rank) :
    inner ℝ (HilbertArrayLp.single l v) A=inner ℝ v (A l) := by
  simp only [PiLp.inner_apply,HilbertArrayLp.single_apply,PiLp.toLp_apply,Pi.single_apply]
  rw [Finset.sum_eq_single l]
  · rw [ite_eq_left rfl]
  · intro j _ hj
    rw [ite_eq_right hj,inner_zero_left]
  · simp

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (s : IntrinsicMetricPatch.Patch p)
local notation "μ" => domainMeasure s.U

theorem oneOperator_mem_lie (G : ClosedMatrixGroup rank) (q : OneSpace (V := MatrixFiber rank) s)
    (hq : ∀ᵐ x ∂μ,∀ j,q x j∈G.lie) : ∀ᵐ x ∂μ,∀ j,oneOperator (V := MatrixFiber rank) s q x j∈G.lie := by
  filter_upwards [oneOperator_ae s q,hq] with x he hq
  rw [he]
  intro j
  rw [oneField_apply]
  exact G.lie.sum_mem (fun k _ => G.lie.smul_mem _ (hq k))

theorem test_integrable (q : OneSpace (V := MatrixFiber rank) s)
    (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ)
    (l : Fin 4) (v : MatrixFiber rank) :
    Integrable (fun x => φ x*inner ℝ (oneOperator (V := MatrixFiber rank) s q x l) v) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (CompactSingleLieOneForm.value φ l v hφ hs μ 2) (oneOperator (V := MatrixFiber rank) s q)).congr
  filter_upwards [CompactSingleLieOneForm.value_ae φ l v hφ hs μ 2] with x he
  rw [he]
  change inner ℝ (HilbertArrayLp.single l (φ x • v)) (oneOperator (V := MatrixFiber rank) s q x)=_
  rw [inner_single,real_inner_smul_left,real_inner_comm v]

theorem pair_eq_scalar_integral (q : OneSpace (V := MatrixFiber rank) s)
    (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ)
    (l : Fin 4) (v : MatrixFiber rank) :
    onePair s q (CompactSingleLieOneForm.value φ l v hφ hs μ 2)=
      ∫ x,φ x*inner ℝ (oneOperator (V := MatrixFiber rank) s q x l) v ∂μ := by
  rw [MetricPatchSymmetricForm.onePair_symm,onePair,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [CompactSingleLieOneForm.value_ae φ l v hφ hs μ 2] with x he
  rw [he]
  change inner ℝ (HilbertArrayLp.single l (φ x • v)) (oneOperator (V := MatrixFiber rank) s q x)=_
  rw [inner_single,real_inner_smul_left,real_inner_comm v]

theorem weighted_norm_lower (q : OneSpace (V := MatrixFiber rank) s) :
    (s.densityLower/s.traceBound)*‖q‖≤‖oneOperator (V := MatrixFiber rank) s q‖ := by
  have hb : (s.densityLower/s.traceBound)*‖q‖^2≤‖q‖*‖oneOperator (V := MatrixFiber rank) s q‖ :=
    (MetricPatchSymmetricForm.diagonal_bounds s q).1.trans
      ((le_abs_self (inner ℝ q (oneOperator (V := MatrixFiber rank) s q))).trans (abs_real_inner_le_norm _ _))
  by_cases hq : ‖q‖=0
  · simp only [hq,mul_zero]
    exact norm_nonneg _
  · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq))).mp
    nlinarith [hb]

theorem norm_le_div_weighted (q : OneSpace (V := MatrixFiber rank) s) :
    ‖q‖≤‖oneOperator (V := MatrixFiber rank) s q‖/(s.densityLower/s.traceBound) :=
  (le_div_iff₀ (div_pos s.densityLower_pos s.traceBound_pos)).mpr
    (by simpa only [mul_comm] using weighted_norm_lower s q)

end
end YangMillsUniqueness.Geometry.MetricOneFormScalarTesting
