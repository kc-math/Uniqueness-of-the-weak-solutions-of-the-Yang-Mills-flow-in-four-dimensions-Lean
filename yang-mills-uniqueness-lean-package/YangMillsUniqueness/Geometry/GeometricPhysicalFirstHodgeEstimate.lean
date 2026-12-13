import YangMillsUniqueness.Geometry.GeometricPhysicalFirstEnergyComparison
import YangMillsUniqueness.Geometry.GeometricPhysicalHodgeGraphBound

/-! A genuine fixed-in-time curvature remainder in the SAME physical
intrinsic first-energy Hodge estimate. No source P or trace is assumed. -/
namespace YangMillsUniqueness.Geometry.GeometricPhysicalFirstHodgeEstimate
noncomputable section
open Bundle Manifold MeasureTheory Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ENNReal ContDiff Topology BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
abbrev Pair := Fin 4 × Fin 4

private theorem sum_operator_energy {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : Pair → E →L[ℝ] F) (q : E)
    {R : ℝ} (hq : ‖q‖≤R) : (∑ z,‖L z q‖^2)≤(∑ z,‖L z‖^2)*R^2 := by
  calc
    _ ≤ ∑ z,(‖L z‖*R)^2 := Finset.sum_le_sum (fun z _ => pow_le_pow_left₀ (norm_nonneg _)
      ((L z).le_opNorm q |>.trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))) 2)
    _ = _ := by simp only [mul_pow,Finset.sum_mul]

private theorem finish_hodge {E H K V D C A B R : ℝ}
    (hC : 0≤C)
    (hE : E≤C*(H+K)) (hH : H≤A*(B*V+48*D))
    (hK : K≤R) : E≤(48*C*A)*D+C*(A*B*V+R) := by
  exact (hE.trans (mul_le_mul_of_nonneg_left (add_le_add hH hK) hC)).trans_eq (by ring)

private theorem scalar_remainder_nonneg {C A B N K R : ℝ}
    (hC : 0≤C) (hA : 0≤A) (hB : 0≤B) (hN : 0≤N) (hK : 0≤K) :
    0≤C*(A*B*N+K)*R^2 :=
  mul_nonneg (mul_nonneg hC (add_nonneg (mul_nonneg (mul_nonneg hA hB) hN) hK)) (sq_nonneg R)

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c) {b : Domain} {r : ℝ} (hBU : ball b r⊆(CompactBundleCover.patches i).U)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {hT : 0<T} {P₀ : DiscreteRelativeGenerator.Node G b r}
  (O : GeometricBallTemporalCoulomb.Output G c i hBU u hT P₀)
  {q : M} (d : NormalizedChartTransitionWindow.Data (CompactBundleCover.centers i) q b r)
  {a : Domain} (φ : ContDiffBump a)
  (hφ : tsupport φ⊆(GeometricNormalizedNativeComponents.window G c i hBU u O d).toWindow.image)
  (hpositive : ∀ t : Icc (0 : ℝ) T,0<(t : ℝ) → StaticIntervalCoulombSources.HasSmoothGaugeRepresentative G b
    (GeometricPhysicalBallPath.connectionPath G c i hBU u t)) (hr : 0<r)

local notation "e" => NormalizedInteriorTransitionWindow.inner (NormalizedSmallHodgeWindow.window O d (1/64 : ℝ))
local notation "CF" => GeometricTemporalCurvatureContinuity.curvature G c i hBU u O
local notation "F" => ConstructedCurvatureGradientFields.value O
local notation "C" => GeometricPhysicalFirstEnergyComparison.comparisonConstant (rank := rank) G c i (b := b) (r := r) φ
local notation "A" => GeometricPhysicalHodgeGraphBound.inverseConstant G c i hBU u O d φ hφ
local notation "B₀" => GeometricPhysicalHodgeGraphBound.valueCoefficient G c i hBU u O d

def curvatureBound : ℝ := ‖GeometricPhysicalBallPath.curvaturePath G c i hBU u‖
def normalizedCoefficient : ℝ := ∑ z : Pair,‖GeometricNormalizedCurvatureTime.componentL (rank := rank) e z.1 z.2‖^2
def nativeCoefficient : ℝ := ∑ z : Pair,‖CurvatureScalarTestForms.tensorCoefficient (rank := rank) b r z.1 z.2‖^2

theorem normalizedCoefficient_nonneg : 0≤normalizedCoefficient G c i hBU u O d :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)
theorem nativeCoefficient_nonneg : 0≤nativeCoefficient (rank := rank) (b := b) (r := r) :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem normalized_value_energy_le {t : ℝ} (ht : t∈Ioc 0 T) :
    NormalizedSmallHodgeWindow.valueEnergy O d t≤normalizedCoefficient G c i hBU u O d*
      (curvatureBound G c i hBU u)^2 := by
  have he (j k : Fin 4) := GeometricNormalizedCurvatureTime.value_eq_at G c i hBU u O e ht j k
  change (∑ j : Fin 4,∑ k : Fin 4,‖ConstructedNormalizedCurvatureFlux.curvature O e t j k‖^2)≤_
  simp_rw [he]
  simpa only [Fintype.sum_prod_type,normalizedCoefficient,curvatureBound] using sum_operator_energy
    (fun z : Pair => GeometricNormalizedCurvatureTime.componentL (rank := rank) e z.1 z.2) (CF t)
    (GeometricTemporalCurvatureContinuity.norm_curvature_le G c i hBU u O t)

theorem native_value_energy_le {t : ℝ} (ht : t∈Ioc 0 T) :
    GeometricPhysicalFirstEnergyComparison.curvatureEnergy G c i hBU u O t≤
      nativeCoefficient (rank := rank) (b := b) (r := r)*(curvatureBound G c i hBU u)^2 := by
  have he (j k : Fin 4) : F j k t=CurvatureScalarTestForms.tensorCoefficient b r j k (CF t) := by
    rw [ConstructedCurvatureGradientFields.value_at O ht]
    rfl
  change (∑ z : Pair,‖F z.1 z.2 t‖^2)≤_
  simp_rw [he]
  exact sum_operator_energy (fun z : Pair => CurvatureScalarTestForms.tensorCoefficient (rank := rank) b r z.1 z.2)
    (CF t) (GeometricTemporalCurvatureContinuity.norm_curvature_le G c i hBU u O t)

def divergenceCoefficient : ℝ := 48*C*A
def curvatureRemainder : ℝ := C*(A*B₀*normalizedCoefficient G c i hBU u O d+
  nativeCoefficient (rank := rank) (b := b) (r := r))*(curvatureBound G c i hBU u)^2

theorem divergenceCoefficient_nonneg : 0≤divergenceCoefficient G c i hBU u O d φ hφ :=
  mul_nonneg (mul_nonneg (by norm_num) (GeometricPhysicalFirstEnergyComparison.comparisonConstant_nonneg G c i φ))
    (GeometricPhysicalHodgeGraphBound.inverseConstant_nonneg G c i hBU u O d φ hφ)

theorem curvatureRemainder_nonneg : 0≤curvatureRemainder G c i hBU u O d φ hφ := by
  have hC := GeometricPhysicalFirstEnergyComparison.comparisonConstant_nonneg (rank := rank) G c i (b := b) (r := r) φ
  have hA := GeometricPhysicalHodgeGraphBound.inverseConstant_nonneg G c i hBU u O d φ hφ
  have hB := GeometricPhysicalHodgeGraphBound.valueCoefficient_nonneg G c i hBU u O d
  have hN := normalizedCoefficient_nonneg G c i hBU u O d
  have hK := nativeCoefficient_nonneg (rank := rank) (b := b) (r := r)
  exact scalar_remainder_nonneg hC hA hB hN hK

theorem cutoffFirstEnergy_le_divergence_add_remainder {t : ℝ} (ht : t∈Ioc 0 T) :
    GeometricPhysicalIntrinsicFirstTime.cutoffFirstEnergy G c i hBU u O φ hpositive hr t≤
      divergenceCoefficient G c i hBU u O d φ hφ*NormalizedSmallHodgeWindow.divergenceEnergy O d hpositive hr t+
        curvatureRemainder G c i hBU u O d φ hφ := by
  have hE := GeometricPhysicalFirstEnergyComparison.cutoffFirstEnergy_le_graph G c i hBU u O d φ hφ hpositive hr ht
  have hH := GeometricPhysicalHodgeGraphBound.graph_energy_le_hodge G c i hBU u O d φ hφ hpositive hr ht
  have hK := native_value_energy_le G c i hBU u O ht
  have hV := normalized_value_energy_le G c i hBU u O d ht
  have hA := GeometricPhysicalHodgeGraphBound.inverseConstant_nonneg G c i hBU u O d φ hφ
  have hB := GeometricPhysicalHodgeGraphBound.valueCoefficient_nonneg G c i hBU u O d
  have hC := GeometricPhysicalFirstEnergyComparison.comparisonConstant_nonneg (rank := rank) G c i (b := b) (r := r) φ
  have h := finish_hodge hC hE hH hK
  have h' := h.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left hV (mul_nonneg hA hB)) _) hC) _)
  exact h'.trans_eq (by unfold divergenceCoefficient curvatureRemainder;ring)

end
end YangMillsUniqueness.Geometry.GeometricPhysicalFirstHodgeEstimate
