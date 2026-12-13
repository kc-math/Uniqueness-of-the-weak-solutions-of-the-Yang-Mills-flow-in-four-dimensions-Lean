import YangMillsUniqueness.Spatial.LocalBoundedOneFormApproximation
import YangMillsUniqueness.Spatial.BoundedTestCovariantLimit

/-! Constructed compact smooth bounded Lie one-form tests on an arbitrary
open finite-volume domain have the same actual covariant-tensor and
curvature-pairing limits at every bare L2 physical coefficient. The input
is only the local bounded weak-Sobolev pair with compact interior support;
no global extension, boundary trace or physical spatial H1 is assumed. -/

namespace YangMillsUniqueness.Spatial.LocalBoundedCovariantApproximation
noncomputable section
open MeasureTheory Geometry Set Function Filter WeakCoulombAlignment HilbertCurvature
open scoped ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {U : Set Domain} [IsFiniteMeasure (domainMeasure U)]

private theorem component_inMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Q : ℕ → Lp (CoefficientFiber rank) 2 μ) (Q₀ : Lp (CoefficientFiber rank) 2 μ)
    (ψ : ℕ → Lp (CoefficientFiber rank) ∞ μ) (ψ₀ : Lp (CoefficientFiber rank) ∞ μ)
    (hQ : Tendsto Q atTop (𝓝 Q₀)) (he : ∀ n, Q n =ᵐ[μ] ψ n) (he₀ : Q₀ =ᵐ[μ] ψ₀) (j : Fin 4) :
    TendstoInMeasure μ (fun n x => ψ n x j) atTop (fun x => ψ₀ x j) := by
  let L := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j).compLpL 2 μ
  have hl : Tendsto (fun n => L (Q n)) atTop (𝓝 (L Q₀)) := (L.continuous.tendsto _).comp hQ
  apply (tendstoInMeasure_of_tendsto_Lp hl).congr
  · intro n
    filter_upwards [(PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j).coeFn_compLpL (Q n),he n]
      with x hp hx
    change L (Q n) x=ψ n x j
    rw [hp,hx]
    rfl
  · filter_upwards [(PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j).coeFn_compLpL Q₀,he₀]
      with x hp hx
    change L Q₀ x=ψ₀ x j
    rw [hp,hx]
    rfl

theorem exists_approximation (G : ClosedMatrixGroup rank)
    (a : Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (q : Fin 4 → Lp (MatrixFiber rank) 2 (domainMeasure U))
    (D : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure U))
    (hweak : ∀ i, WeakGradient U (q i) (D i)) {C : ℝ} (hC : 0≤C)
    (hbound : ∀ i, ∀ᵐ x ∂domainMeasure U, ‖q i x‖≤C) (hLie : ∀ i, ∀ᵐ x ∂domainMeasure U, q i x∈G.lie)
    {K : Set Domain} (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U)
    (hsupport : ∀ i, ∀ᵐ x ∂domainMeasure U, x∉K → q i x=0) :
    ∃ (f : ℕ → Domain → CoefficientFiber rank)
      (Q : ℕ → Lp (CoefficientFiber rank) 2 (domainMeasure U))
      (Dₙ : ℕ → Lp (TensorFiber rank) 2 (domainMeasure U))
      (ψ : ℕ → Lp (CoefficientFiber rank) ∞ (domainMeasure U))
      (ψ₀ : Lp (CoefficientFiber rank) ∞ (domainMeasure U)),
      (∀ n i, ContDiff ℝ (⊤ : ℕ∞) (fun x => f n x i)) ∧
      (∀ n x, ‖f n x‖≤2*C) ∧ (∀ n x i, f n x i∈G.lie) ∧
      (∀ n, HasCompactSupport (f n)) ∧ (∀ n, tsupport (f n)⊆U) ∧
      (∀ n, Q n =ᵐ[domainMeasure U] f n) ∧ (∀ n, ψ n =ᵐ[domainMeasure U] f n) ∧
      (ψ₀ =ᵐ[domainMeasure U] HilbertArrayLp.assemble (domainMeasure U) 2 q) ∧
      (∀ n, Dₙ n =ᵐ[domainMeasure U] fun x => WithLp.toLp 2 (fun i : Fin 4 =>
        WithLp.toLp 2 (fun j : Fin 4 => fderiv ℝ (fun y => f n y i) x (EuclideanSpace.single j 1)))) ∧
      Tendsto Q atTop (𝓝 (HilbertArrayLp.assemble (domainMeasure U) 2 q)) ∧
      Tendsto Dₙ atTop (𝓝 (HilbertArrayLp.assemble (domainMeasure U) 2 D)) ∧
      Tendsto (fun n => BoundedTestCovariantTensor.full (domainMeasure U) (Dₙ n) a (ψ n)) atTop
        (𝓝 (BoundedTestCovariantTensor.full (domainMeasure U) (HilbertArrayLp.assemble (domainMeasure U) 2 D) a ψ₀)) ∧
      ∀ F : Lp (TensorFiber rank) 2 (domainMeasure U),
        Tendsto (fun n => inner ℝ F (BoundedTestCovariantTensor.full (domainMeasure U) (Dₙ n) a (ψ n))) atTop
          (𝓝 (inner ℝ F (BoundedTestCovariantTensor.full (domainMeasure U) (HilbertArrayLp.assemble (domainMeasure U) 2 D) a ψ₀))) := by
  obtain ⟨f,Q,Dn,hs,hb,hl,hc,hu,hv,hd,hQt,hDt⟩ :=
    LocalBoundedOneFormApproximation.exists_approximation G q D hweak hC hbound hLie hK hU hKU hsupport
  have hTop (n : ℕ) : MemLp (f n) ∞ (domainMeasure U) :=
    memLp_top_of_bound ((Lp.aestronglyMeasurable (Q n)).congr (hv n)) (2*C) (Eventually.of_forall (hb n))
  let ψ : ℕ → Lp (CoefficientFiber rank) ∞ (domainMeasure U) := fun n => (hTop n).toLp (f n)
  have hψ (n : ℕ) : ψ n =ᵐ[domainMeasure U] f n := (hTop n).coeFn_toLp
  let Q₀ := HilbertArrayLp.assemble (domainMeasure U) 2 q
  have hb₀ : ∀ᵐ x ∂domainMeasure U, ‖Q₀ x‖≤2*C := by
    filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure U) 2 q,ae_all_iff.mpr hbound] with x hq hb
    rw [hq]
    exact BoundedCompactOneFormApproximation.norm_array_le hC _ hb
  have hTopZero : MemLp Q₀ ∞ (domainMeasure U) :=
    memLp_top_of_bound (Lp.aestronglyMeasurable Q₀) (2*C) hb₀
  let ψ₀ := hTopZero.toLp Q₀
  have hψ₀ : ψ₀ =ᵐ[domainMeasure U] Q₀ := hTopZero.coeFn_toLp
  have hbψ (n : ℕ) : ∀ᵐ x ∂domainMeasure U, ‖ψ n x‖≤2*C := by
    filter_upwards [hψ n] with x hx
    rw [hx]
    exact hb n x
  have hbψ₀ : ∀ᵐ x ∂domainMeasure U, ‖ψ₀ x‖≤2*C := by
    filter_upwards [hψ₀,hb₀] with x hx hb
    rwa [hx]
  have he (n : ℕ) : Q n =ᵐ[domainMeasure U] ψ n := (hv n).trans (hψ n).symm
  have hm (j : Fin 4) : TendstoInMeasure (domainMeasure U) (fun n x => ψ n x j) atTop (fun x => ψ₀ x j) :=
    component_inMeasure (domainMeasure U) Q Q₀ ψ ψ₀ hQt he hψ₀.symm j
  refine ⟨f,Q,Dn,ψ,ψ₀,hs,hb,hl,hc,hu,hv,hψ,hψ₀,hd,hQt,hDt,
    BoundedTestCovariantLimit.tendsto_full (domainMeasure U) a Dn _ ψ ψ₀ hbψ hbψ₀ hm hDt,?_⟩
  intro F
  exact BoundedTestCovariantLimit.tendsto_curvature_pairing (domainMeasure U) F a Dn _ ψ ψ₀ hbψ hbψ₀ hm hDt

end
end YangMillsUniqueness.Spatial.LocalBoundedCovariantApproximation
