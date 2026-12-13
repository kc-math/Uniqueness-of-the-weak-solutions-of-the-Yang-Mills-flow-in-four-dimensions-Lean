import YangMillsUniqueness.Geometry.MetricFluxAlgebra
import YangMillsUniqueness.Geometry.MetricCurvatureFlux
import YangMillsUniqueness.Geometry.MetricPatchCovariantPairing

/-! The actual metric curvature pairing equals the pairing of its
constructed flux with the unalternated covariant test derivative.
Curvature skewness proves the exact cancellation of the half factor. -/

namespace YangMillsUniqueness.Geometry.MetricFluxPairing
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial WeakCoulombAlignment ManifoldTangentMetric
open MetricCurvatureFluxCoefficients MetricPatchCovariantPairing
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {p : M}

theorem algebra {x : Domain} (hx : x∈(chartAt Domain p).target)
    (F : Fin 4 → Fin 4 → MatrixFiber rank) (D : Fin 4 → Fin 4 → MatrixFiber rank)
    (a ψ : Fin 4 → MatrixFiber rank) (hF : ∀ i k,F i k = -F k i) :
    RiemannianChartVolume.density p x*((1/2 : ℝ)*(∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,∑ l : Fin 4,
      ((metric p x)⁻¹ i j*(metric p x)⁻¹ k l)*inner ℝ (F i k)
        (D l j-D j l+⁅a j,ψ l⁆-⁅a l,ψ j⁆)))=
      ∑ w : Fin 4×Fin 4,inner ℝ
        (MetricFluxAlgebra.flux (fun i k j l => coefficient p i k j l x) F w.1 w.2)
        (D w.2 w.1+⁅a w.1,ψ w.2⁆) := by
  let β := fun i k j l => coefficient p i k j l x
  let P := fun j l => D l j+⁅a j,ψ l⁆
  have hE (j l : Fin 4) : D l j-D j l+⁅a j,ψ l⁆-⁅a l,ψ j⁆=
      (D l j+⁅a j,ψ l⁆)-(D j l+⁅a l,ψ j⁆) := by abel
  have he : RiemannianChartVolume.density p x*((1/2 : ℝ)*(∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,∑ l : Fin 4,
      ((metric p x)⁻¹ i j*(metric p x)⁻¹ k l)*inner ℝ (F i k)
        (D l j-D j l+⁅a j,ψ l⁆-⁅a l,ψ j⁆)))=
      (1/2 : ℝ)*(∑ i : Fin 4,∑ j : Fin 4,∑ k : Fin 4,∑ l : Fin 4,β i k j l*inner ℝ (F i k) (P j l-P l j)) := by
    rw [RiemannianChartVolume.density_eq p hx,mul_left_comm]
    dsimp only [β,P,coefficient]
    simp only [Finset.mul_sum,mul_assoc,hE]
  exact he.trans (MetricFluxAlgebra.weighted_half β F P (fun i k j l => pair_swap p i k j l x) hF)

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  (s : IntrinsicMetricPatch.Patch p)
local notation "μ" => domainMeasure s.U

theorem integrand_ae (F D : TwoSpace (rank := rank) s) (a : OneSpace (rank := rank) s)
    (ψ : BoundedSpace (rank := rank) s) (f : MetricCurvatureFlux.Values (rank := rank) s)
    (hf : ∀ i k,f i k =ᵐ[μ] fun x => F x i k)
    (hF : ∀ᵐ x ∂μ,∀ i k,F x i k = -F x k i) :
    integrand s F D a ψ =ᵐ[μ] fun x => ∑ w : Fin 4×Fin 4,
      inner ℝ (MetricCurvatureFlux.flux s f w.1 w.2 x) (D x w.2 w.1+⁅a x w.1,ψ x w.2⁆) := by
  filter_upwards [ae_restrict_mem s.open_patch.measurableSet,hF,
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hf i)),
    ae_all_iff.mpr (fun j => ae_all_iff.mpr (MetricCurvatureFlux.flux_ae s f j))] with x hx hF hf hH
  have he (j l : Fin 4) : MetricCurvatureFlux.flux s f j l x=
      MetricFluxAlgebra.flux (fun i k j l => coefficient p i k j l x) (fun i k => F x i k) j l := by
    rw [hH j l]
    exact Finset.sum_congr rfl (fun z _ => by rw [hf z.1 z.2])
  exact (algebra (s.patch_target hx) (fun i k => F x i k) (fun j l => D x j l)
    (fun j => a x j) (fun j => ψ x j) hF).trans
      (Finset.sum_congr rfl (fun w _ => by rw [he w.1 w.2]))

theorem flux_integrable (F D : TwoSpace (rank := rank) s) (a : OneSpace (rank := rank) s)
    (ψ : BoundedSpace (rank := rank) s) (f : MetricCurvatureFlux.Values (rank := rank) s)
    (hf : ∀ i k,f i k =ᵐ[μ] fun x => F x i k)
    (hF : ∀ᵐ x ∂μ,∀ i k,F x i k = -F x k i) :
    Integrable (fun x => ∑ w : Fin 4×Fin 4,
      inner ℝ (MetricCurvatureFlux.flux s f w.1 w.2 x) (D x w.2 w.1+⁅a x w.1,ψ x w.2⁆)) μ :=
  (MetricPatchCovariantPairing.integrable s F D a ψ).congr (integrand_ae s F D a ψ f hf hF)

theorem pair_eq_flux_integral (F D : TwoSpace (rank := rank) s) (a : OneSpace (rank := rank) s)
    (ψ : BoundedSpace (rank := rank) s) (f : MetricCurvatureFlux.Values (rank := rank) s)
    (hf : ∀ i k,f i k =ᵐ[μ] fun x => F x i k)
    (hF : ∀ᵐ x ∂μ,∀ i k,F x i k = -F x k i) :
    curvaturePair s F D a ψ=∫ x,∑ w : Fin 4×Fin 4,
      inner ℝ (MetricCurvatureFlux.flux s f w.1 w.2 x) (D x w.2 w.1+⁅a x w.1,ψ x w.2⁆) ∂μ :=
  (MetricPatchCovariantPairing.eq_integral s F D a ψ).trans (integral_congr_ae (integrand_ae s F D a ψ f hf hF))

end
end YangMillsUniqueness.Geometry.MetricFluxPairing
