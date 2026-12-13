import YangMillsUniqueness.Geometry.MetricCurvatureLinearContraction
import YangMillsUniqueness.Analysis.CompactTimeBilinear
import YangMillsUniqueness.Analysis.FiniteReactionAbsorption
import YangMillsUniqueness.Spatial.WeakNeumannSolver

/-! The actual localized connection-curvature perturbation is built
from metric contraction and genuine L4 commutators. A continuous L4
connection difference and local L2-time/L4-space curvature classes give
its genuine L2 time class, without full-ball critical curvature input. -/
namespace YangMillsUniqueness.Geometry.MetricConnectionRemainderOperator
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial WeakCoulombAlignment ManifoldTangentMetric
open NativeCurvatureDualPairing
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (parent : IntrinsicMetricPatch.Patch p) {b : Domain} {r : ℝ}
  (hBU : ball b r⊆parent.U)
local notation "s" => MetricPatchSubdomain.patch parent isOpen_ball hBU
local notation "μ" => domainMeasure (ball b r)
abbrev Pair := Fin 4×Fin 4
variable {a : Domain} (χ : ContDiffBump a)

def weightBound : ℝ := ∑ α : Pair,‖MetricCurvatureLinearContraction.row (rank := rank) parent hBU α‖

theorem weightBound_nonneg : 0≤weightBound (rank := rank) parent hBU := Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem row_le_bound (α : Pair) : ‖MetricCurvatureLinearContraction.row (rank := rank) parent hBU α‖≤
    weightBound (rank := rank) parent hBU := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ α)

def field (A : NativeFour rank b r)
    (K : Fin 4 → Fin 4 → Lp (MatrixFiber rank) 4 (domainMeasure (ball b r))) : NativeOne rank b r :=
  SmoothBallMultiplier.multiply b r χ χ.continuous (MetricCurvatureLinearContraction.contraction parent hBU
    (fun i k => WeakNeumannSolver.bracketL μ A (K i k)))

theorem field_eq_divergence (A : NativeFour rank b r)
    (K : Fin 4 → Fin 4 → Lp (MatrixFiber rank) 4 (domainMeasure (ball b r))) : field parent hBU χ A K=
    SmoothBallMultiplier.multiply b r χ χ.continuous (MetricCurvatureFlux.divergence s
      (fun _ _ => (0 : Lp (MatrixFiber rank) 2 μ)) (fun i k => WeakNeumannSolver.bracketL μ A (K i k))) := by
  rw [field,MetricCurvatureLinearContraction.contraction_eq_divergence_zero]

theorem field_congr (A : NativeFour rank b r)
    (K Q : Fin 4 → Fin 4 → Lp (MatrixFiber rank) 4 (domainMeasure (ball b r)))
    (he : ∀ i k,(fun x => χ x • K i k x) =ᵐ[μ] fun x => χ x • Q i k x) :
    field parent hBU χ A K=field parent hBU χ A Q := by
  apply MetricCurvatureLinearContraction.cutoff_congr parent hBU χ
  intro i k
  filter_upwards [WeakNeumannSolver.bracketL_ae μ A (K i k),WeakNeumannSolver.bracketL_ae μ A (Q i k),he i k] with x hK hQ hE
  rw [hK,hQ]
  apply PiLp.ext
  intro j
  simp only [PiLp.smul_apply,WeakNeumannSolver.coefficientBracket_apply]
  have hsm (X Y : MatrixFiber rank) : χ x • ⁅X, Y⁆ = ⁅X, χ x • Y⁆ := by
    simp only [Ring.lie_def, smul_sub, mul_smul_comm, smul_mul_assoc]
  rw [hsm, hE, ← hsm]

theorem norm_field_le (A : NativeFour rank b r)
    (K : Fin 4 → Fin 4 → Lp (MatrixFiber rank) 4 (domainMeasure (ball b r))) :
    ‖field parent hBU χ A K‖≤2*weightBound (rank := rank) parent hBU*‖A‖*(∑ α : Pair,‖K α.1 α.2‖) := by
  calc
    _ ≤ ‖MetricCurvatureLinearContraction.contraction parent hBU (fun i k => WeakNeumannSolver.bracketL μ A (K i k))‖ :=
      NativeCoefficientOperators.norm_cutoff_le b r χ _
    _ ≤ ∑ α : Pair,‖MetricCurvatureLinearContraction.row (rank := rank) parent hBU α‖*
        ‖WeakNeumannSolver.bracketL μ A (K α.1 α.2)‖ := MetricCurvatureLinearContraction.norm_contraction_le parent hBU _
    _ ≤ ∑ α : Pair,‖MetricCurvatureLinearContraction.row (rank := rank) parent hBU α‖*(2*‖A‖*‖K α.1 α.2‖) :=
      Finset.sum_le_sum (fun α _ => mul_le_mul_of_nonneg_left (WeakNeumannSolver.norm_bracketL_le μ A _) (norm_nonneg _))
    _ ≤ ∑ α : Pair,weightBound (rank := rank) parent hBU*(2*‖A‖*‖K α.1 α.2‖) :=
      Finset.sum_le_sum (fun α _ => mul_le_mul_of_nonneg_right (row_le_bound parent hBU α) (by positivity))
    _ = _ := by rw [Finset.mul_sum];exact Finset.sum_congr rfl (fun _ _ => by ring)

def normConstant : ℝ := 4*(Fintype.card Pair : ℝ)*(weightBound (rank := rank) parent hBU)^2

theorem normConstant_nonneg : 0≤normConstant (rank := rank) parent hBU := by unfold normConstant;positivity

theorem norm_field_sq_le (A : NativeFour rank b r)
    (K : Fin 4 → Fin 4 → Lp (MatrixFiber rank) 4 (domainMeasure (ball b r))) :
    ‖field parent hBU χ A K‖^2≤normConstant (rank := rank) parent hBU*‖A‖^2*(∑ α : Pair,‖K α.1 α.2‖^2) := by
  have hW := weightBound_nonneg (rank := rank) parent hBU
  have hb := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_field_le parent hBU χ A K)
  have hc := FiniteReactionAbsorption.sum_sq_le_card (fun α : Pair => ‖K α.1 α.2‖)
  calc
    _ ≤ (2*weightBound (rank := rank) parent hBU*‖A‖*(∑ α : Pair,‖K α.1 α.2‖))^2 := hb
    _ = (4*(weightBound (rank := rank) parent hBU)^2*‖A‖^2)*(∑ α : Pair,‖K α.1 α.2‖)^2 := by ring
    _ ≤ (4*(weightBound (rank := rank) parent hBU)^2*‖A‖^2)*
        ((Fintype.card Pair : ℝ)*(∑ α : Pair,‖K α.1 α.2‖^2)) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by unfold normConstant;ring

include χ in
theorem field_memLp {T : ℝ} (A : ℝ → NativeFour rank b r) (hA : ContinuousOn A (Icc (0 : ℝ) T))
    (K : ℝ → Fin 4 → Fin 4 → Lp (MatrixFiber rank) 4 (domainMeasure (ball b r)))
    (hK : ∀ i k,MemLp (fun t => K t i k) 2 (volume.restrict (Icc (0 : ℝ) T))) :
    MemLp (fun t => field parent hBU χ (A t) (K t)) 2 (volume.restrict (Icc (0 : ℝ) T)) := by
  have hi (α : Pair) := (CompactTimeBilinear.memLp A hA (WeakNeumannSolver.bracketL μ)
    (fun t => K t α.1 α.2) (hK α.1 α.2)).continuousLinearMap_comp (MetricCurvatureLinearContraction.row parent hBU α)
  have hs := memLp_finsetSum Finset.univ (fun (α : Pair) _ => hi α)
  exact hs.continuousLinearMap_comp (SmoothBallMultiplier.multiply b r χ χ.continuous)

end
end YangMillsUniqueness.Geometry.MetricConnectionRemainderOperator
