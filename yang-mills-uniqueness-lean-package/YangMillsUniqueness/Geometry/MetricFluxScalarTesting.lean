import YangMillsUniqueness.Geometry.MetricFluxPairing
import YangMillsUniqueness.Spatial.CovariantCompactScalarTesting
import YangMillsUniqueness.Spatial.CompactSingleLieOneForm

/-! Actual integration by parts of the metric curvature pairing against
compact one-coefficient tests. The resulting divergence is the SAME
constructed metric flux divergence, with all integrabilities derived. -/

namespace YangMillsUniqueness.Geometry.MetricFluxScalarTesting
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial WeakCoulombAlignment ManifoldTangentMetric
open MetricPatchCovariantPairing
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)
local notation "μ" => domainMeasure s.U

theorem divergenceComponent_ae_gradient (f : MetricCurvatureFlux.Values (rank := rank) s)
    (C : MetricCurvatureFlux.Derivatives (rank := rank) s) (l : Fin 4) :
    MetricCurvatureFlux.divergenceComponent s f C l =ᵐ[μ] fun x =>
      ∑ j : Fin 4,MetricCurvatureFlux.fluxGradient s f C j l x j := by
  rw [MetricCurvatureFlux.divergenceComponent_eq]
  filter_upwards [HilbertArrayLp.lp_sum_ae μ 2 Finset.univ
      (fun j : Fin 4 => CompactScalarGradient.project s.window j (MetricCurvatureFlux.fluxGradient s f C j l)),
    ae_all_iff.mpr (fun j : Fin 4 => CompactScalarGradient.project_ae s.window j (MetricCurvatureFlux.fluxGradient s f C j l))]
      with x hs hp
  rw [hs]
  exact Finset.sum_congr rfl (fun j _ => hp j)

theorem single_sum (H D : Fin 4 → Fin 4 → MatrixFiber rank) (a ψ : Fin 4 → MatrixFiber rank)
    (l : Fin 4) (v : MatrixFiber rank) (φ : ℝ) (d : Fin 4 → ℝ)
    (hψ : ∀ m,ψ m=if m=l then φ • v else 0)
    (hD : ∀ m j,D m j=if m=l then d j • v else 0) :
    (∑ w : Fin 4×Fin 4,inner ℝ (H w.1 w.2) (D w.2 w.1+⁅a w.1,ψ w.2⁆))=
      ∑ j : Fin 4,inner ℝ (H j l) (d j • v+⁅a j,φ • v⁆) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single l]
  · simp only [hD l j,hψ l,ite_true]
  · intro m _ hml
    simp only [hD m j,hψ m,ite_eq_right hml,lie_zero,zero_add,inner_zero_right]
    simp [Ring.lie_def]
  · simp

theorem pair_tested (F : TwoSpace (rank := rank) s) (a : OneSpace (rank := rank) s)
    (f : MetricCurvatureFlux.Values (rank := rank) s)
    (D C : MetricCurvatureFlux.Derivatives (rank := rank) s)
    (hf : ∀ i k,f i k =ᵐ[μ] fun x => F x i k)
    (hF : ∀ᵐ x ∂μ,∀ i k,F x i k = -F x k i)
    (hw : ∀ i k,WeakGradient s.U (f i k) (D i k))
    (hC : ∀ i k,C i k =ᵐ[μ] fun x => D i k x+WeakNeumannSolver.coefficientBracket (a x) (f i k x))
    (ha : ∀ᵐ x ∂μ,∀ j,MatrixFiber.transpose (a x j) = -a x j)
    (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ) (hu : tsupport φ⊆s.U)
    (l : Fin 4) (v : MatrixFiber rank) :
    Integrable (fun x => φ x*inner ℝ (MetricCurvatureFlux.divergenceComponent s f C l x) v) μ ∧
    curvaturePair s F (CompactSingleLieOneForm.derivative φ l v hφ hs μ) a
      (CompactSingleLieOneForm.value φ l v hφ hs μ ∞)=
      -(∫ x,φ x*inner ℝ (MetricCurvatureFlux.divergenceComponent s f C l x) v ∂μ) := by
  have ht (j : Fin 4) := CovariantCompactScalarTesting.tested a (MetricCurvatureFlux.flux s f j l)
    (MetricCurvatureFlux.fluxGradient s f C j l)
    (MetricCurvatureFlux.flux_has_covariantGradient s a f D C hw hC j l) ha φ hφ hs hu j v
  have hdiv : (fun x => φ x*inner ℝ (MetricCurvatureFlux.divergenceComponent s f C l x) v) =ᵐ[μ]
      fun x => ∑ j : Fin 4,φ x*inner ℝ (MetricCurvatureFlux.fluxGradient s f C j l x j) v := by
    filter_upwards [divergenceComponent_ae_gradient s f C l] with x he
    rw [he,sum_inner,Finset.mul_sum]
  have hi : Integrable (fun x => φ x*inner ℝ (MetricCurvatureFlux.divergenceComponent s f C l x) v) μ :=
    (integrable_finsetSum Finset.univ (fun j _ => (ht j).2.1)).congr hdiv.symm
  have hdivI : (∫ x,φ x*inner ℝ (MetricCurvatureFlux.divergenceComponent s f C l x) v ∂μ)=
      ∑ j : Fin 4,∫ x,φ x*inner ℝ (MetricCurvatureFlux.fluxGradient s f C j l x j) v ∂μ :=
    (integral_congr_ae hdiv).trans (integral_finsetSum Finset.univ (fun j _ => (ht j).2.1))
  have htest : (fun x => ∑ w : Fin 4×Fin 4,inner ℝ (MetricCurvatureFlux.flux s f w.1 w.2 x)
      (CompactSingleLieOneForm.derivative φ l v hφ hs μ x w.2 w.1+
        ⁅a x w.1,CompactSingleLieOneForm.value φ l v hφ hs μ ∞ x w.2⁆)) =ᵐ[μ]
      fun x => ∑ j : Fin 4,inner ℝ (MetricCurvatureFlux.flux s f j l x)
        (testDerivative φ x j • v+⁅a x j,φ x • v⁆) := by
    filter_upwards [CompactSingleLieOneForm.value_components φ l v hφ hs μ ∞,
      CompactSingleLieOneForm.derivative_components φ l v hφ hs μ] with x hψ hD
    exact single_sum (fun j m => MetricCurvatureFlux.flux s f j m x)
      (fun m j => CompactSingleLieOneForm.derivative φ l v hφ hs μ x m j)
      (fun j => a x j) (fun m => CompactSingleLieOneForm.value φ l v hφ hs μ ∞ x m)
      l v (φ x) (testDerivative φ x) hψ hD
  refine ⟨hi,?_⟩
  calc
    _ = ∫ x,∑ j : Fin 4,inner ℝ (MetricCurvatureFlux.flux s f j l x)
        (testDerivative φ x j • v+⁅a x j,φ x • v⁆) ∂μ :=
      (MetricFluxPairing.pair_eq_flux_integral s F (CompactSingleLieOneForm.derivative φ l v hφ hs μ) a
        (CompactSingleLieOneForm.value φ l v hφ hs μ ∞) f hf hF).trans (integral_congr_ae htest)
    _ = ∑ j : Fin 4,∫ x,inner ℝ (MetricCurvatureFlux.flux s f j l x)
        (testDerivative φ x j • v+⁅a x j,φ x • v⁆) ∂μ := integral_finsetSum Finset.univ (fun j _ => (ht j).1)
    _ = ∑ j : Fin 4,-(∫ x,φ x*inner ℝ (MetricCurvatureFlux.fluxGradient s f C j l x j) v ∂μ) :=
      Finset.sum_congr rfl (fun j _ => (ht j).2.2)
    _ = _ := by rw [Finset.sum_neg_distrib,←hdivI]

end
end YangMillsUniqueness.Geometry.MetricFluxScalarTesting
