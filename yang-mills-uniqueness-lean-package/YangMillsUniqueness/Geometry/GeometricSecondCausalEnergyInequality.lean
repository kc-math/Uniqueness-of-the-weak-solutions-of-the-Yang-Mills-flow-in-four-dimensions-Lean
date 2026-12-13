import YangMillsUniqueness.Geometry.GeometricGeneratorCoefficientIntegrable
import YangMillsUniqueness.Geometry.GeometricRelativePhysicalNativeWeight
import YangMillsUniqueness.Geometry.GeometricWeightedNativeCausalValue
import YangMillsUniqueness.Geometry.GeometricSelectedDerivativeOverlapCausal

/-! Actual SECOND finite causal inequality, retaining every Hessian,
connection and current-history contribution on the SAME selected family. -/
namespace YangMillsUniqueness.Geometry.GeometricSecondCausalEnergyInequality
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

private theorem finite_combine {J : Type*} [Fintype J]
    (G C Ds E H : ℝ) (x N D c l : J→ℝ) (p w y z : J→J→ℝ)
    (hDs : 0≤Ds) (hp : ∀ a b,0≤p a b) (hD : ∀ b,D b≤Ds)
    (hG : G≤C*(∑ a : J,x a)+∑ a : J,c a*N a)
    (hX : ∀ a,C*x a≤
      (∑ b : J,(p a b*D b+w a b*N b+y a b*E+z a b*H))+l a*N a) :
    G≤(1+∑ a : J,∑ b : J,p a b)*Ds+
      (∑ a : J,∑ b : J,y a b)*E+(∑ a : J,∑ b : J,z a b)*H+
      ∑ b : J,(c b+l b+∑ a : J,w a b)*N b := by
  have hs := Finset.sum_le_sum (fun a (_ : a∈(Finset.univ : Finset J))=>hX a)
  have hg : G≤(∑ a : J,((∑ b : J,
      (p a b*D b+w a b*N b+y a b*E+z a b*H))+l a*N a))+∑ a : J,c a*N a := by
    rw [←Finset.mul_sum] at hs
    exact hG.trans (add_le_add_left hs _)
  have hd : (∑ a : J,∑ b : J,p a b*D b)≤(∑ a : J,∑ b : J,p a b)*Ds := by
    calc
      _≤∑ a : J,∑ b : J,p a b*Ds := Finset.sum_le_sum (fun a _=>
        Finset.sum_le_sum (fun b _=>mul_le_mul_of_nonneg_left (hD b) (hp a b)))
      _=_ := by simp_rw [Finset.sum_mul]
  have hd' : (∑ a : J,∑ b : J,p a b*D b)≤(1+∑ a : J,∑ b : J,p a b)*Ds := by
    nlinarith only [hd,hDs]
  have hw : (∑ a : J,∑ b : J,w a b*N b)=∑ b : J,(∑ a : J,w a b)*N b := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  have hy : (∑ a : J,∑ b : J,y a b*E)=(∑ a : J,∑ b : J,y a b)*E := by
    simp_rw [Finset.sum_mul]
  have hz : (∑ a : J,∑ b : J,z a b*H)=(∑ a : J,∑ b : J,z a b)*H := by
    simp_rw [Finset.sum_mul]
  simp only [Finset.sum_add_distrib] at hg
  rw [hw,hy,hz] at hg
  have heq :
      (∑ b : J,(∑ a : J,w a b)*N b)+(∑ a : J,l a*N a)+(∑ a : J,c a*N a)=
      ∑ b : J,(c b+l b+∑ a : J,w a b)*N b := by
    simp_rw [add_mul,Finset.sum_add_distrib]
    ring
  calc
    _≤(∑ a : J,∑ b : J,p a b*D b)+(∑ a : J,∑ b : J,y a b)*E+
        (∑ a : J,∑ b : J,z a b)*H+
        ((∑ b : J,(∑ a : J,w a b)*N b)+(∑ a : J,l a*N a)+(∑ a : J,c a*N a)) :=
      hg.trans_eq (by ring)
    _≤_ := (add_le_add_left (add_le_add_left (add_le_add_left hd' _) _) _).trans_eq (by rw [heq])


private theorem scalar_piece {C L d w m y z PB R D N El E H : ℝ}
    (hC : 0≤C) (hL : 0≤L) (hm : 0≤m) (hE : 0≤E) (hH : 0≤H)
    (hPB : PB≤d*D+w*N+m*El) (hR : R≤y*E+z*H) (hEl : El≤E) :
    C*(L*(4*PB+R))≤(4*C*L*d)*D+(4*C*L*w)*N+
      (C*L*(4*m+|y|))*E+(C*L*|z|)*H := by
  have hM := mul_le_mul_of_nonneg_left hEl hm
  have hY := mul_le_mul_of_nonneg_right (le_abs_self y) hE
  have hZ := mul_le_mul_of_nonneg_right (le_abs_self z) hH
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hPB (by norm_num : (0 : ℝ)≤4)) hR)
    (mul_nonneg hC hL)
  have h' := mul_le_mul_of_nonneg_left
    (show 4*(d*D+w*N+m*El)+(y*E+z*H)≤4*(d*D+w*N+m*E)+(|y| * E+|z| * H) by linarith)
    (mul_nonneg hC hL)
  nlinarith only [h,h']

variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (hT : 0<T)
  (cap : Index G c→ℝ) (hcap : ∀ i,0<cap i)
  (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)
local notation "J" => GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV
local notation "selected" => GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV
local notation "pt" => (Subtype.val : J→M)
local notation "E" => GeometricFiniteHodgeEnergy.selectedEnergy G c u v hT cap orbitU orbitV hcap
local notation "Dsum" => GeometricFiniteHodgeEnergy.selectedDissipation G c u v hT cap orbitU orbitV hcap
local notation "Gsum" => GeometricFiniteHodgeEnergy.selectedGradientSum G c u v hT cap orbitU orbitV hcap
local notation "H" => GeometricSelectedDerivativeEndpointCausal.history G c u v hT cap hcap orbitU orbitV
local notation "C" => GeometricFiniteHodgeEnergy.parentGeneratorSum G c
local notation "N" => GeometricNativeCurvatureCoveredTime.nativeEnergy G c u v hT cap
local notation "X" => GeometricNativeRelativeDerivativePiece.nativeDerivative G c u v hT cap orbitU orbitV
local notation "dl" => GeometricPointDataRelativeDerivativeDissipation.dissipation G c u v hT cap
local notation "El" => GeometricPointDataCurvatureCoercivity.energy G c u v hT cap
local notation "inter" => GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV

section Pair
variable (a b : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)
  (hne : (GeometricSelectedNativeCutoffCover.physicalIntersection G c u v hT cap hcap orbitU orbitV
    (GeometricFiniteTemporalCutoffCover.selected G c u v hT cap hcap orbitU orbitV a) b).Nonempty)
local notation "L" => GeometricNativeRelativeDerivativePiece.leadingConstant G c u v hT cap hcap orbitU orbitV (selected a) b hne
local notation "wL" => GeometricNativeOverlapWindow.leftWindow G c u v hT cap hcap orbitU orbitV (selected a) b hne

def pairDissipation : ℝ := 4*C*L*GeometricRelativePhysicalNativeWeight.dissipationConstant G c u v hT cap (selected b) wL

def pairNativeWeight (t : ℝ) : ℝ := 4*C*L*
  GeometricRelativePhysicalNativeWeight.nativeWeight G c u v hT cap orbitU orbitV (selected b) wL t

/-- Explicit nonnegative envelopes preserve BOTH actual overlap costs. -/
def pairEnergyWeight (t : ℝ) : ℝ := C*L*
  (4*GeometricPointDataRelativeDerivativeDissipation.metricConstant G c u v hT cap (selected b) wL+
    |GeometricSelectedDerivativeOverlapCausal.energyCoefficient G c u v hT cap hcap orbitU orbitV a b hne t|)

def pairHistoryWeight (t : ℝ) : ℝ := C*L*
  |GeometricSelectedDerivativeOverlapCausal.historyCoefficient G c u v hT cap hcap orbitU orbitV a b hne t|

private theorem leading_nonneg : 0≤C*L := mul_nonneg
  (GeometricFiniteHodgeEnergy.parentGeneratorSum_nonneg G c)
  (GeometricNativeRelativeDerivativePiece.leadingConstant_nonneg G c u v hT cap hcap orbitU orbitV (selected a) b hne)

theorem pairDissipation_nonneg : 0≤pairDissipation G c u v hT cap hcap orbitU orbitV a b hne := by
  have h := leading_nonneg G c u v hT cap hcap orbitU orbitV a b hne
  unfold pairDissipation
  have hd := GeometricRelativePhysicalNativeWeight.dissipationConstant_nonneg G c u v hT cap (selected b) wL
  nlinarith only [mul_nonneg h hd]

theorem pairNativeWeight_nonneg (t : ℝ) : 0≤pairNativeWeight G c u v hT cap hcap orbitU orbitV a b hne t := by
  have h := leading_nonneg G c u v hT cap hcap orbitU orbitV a b hne
  have hw := GeometricRelativePhysicalNativeWeight.nativeWeight_nonneg G c u v hT cap orbitU orbitV (selected b) wL t
  dsimp only [pairNativeWeight]
  nlinarith only [mul_nonneg h hw]

theorem pairEnergyWeight_nonneg (t : ℝ) : 0≤pairEnergyWeight G c u v hT cap hcap orbitU orbitV a b hne t :=
  mul_nonneg (leading_nonneg G c u v hT cap hcap orbitU orbitV a b hne)
    (add_nonneg (mul_nonneg (by norm_num) (GeometricPointDataRelativeDerivativeDissipation.metricConstant_nonneg G c u v hT cap (selected b) wL)) (abs_nonneg _))

theorem pairHistoryWeight_nonneg (t : ℝ) : 0≤pairHistoryWeight G c u v hT cap hcap orbitU orbitV a b hne t :=
  mul_nonneg (leading_nonneg G c u v hT cap hcap orbitU orbitV a b hne) (abs_nonneg _)

theorem pairNativeWeight_integrable : IntegrableOn
    (pairNativeWeight G c u v hT cap hcap orbitU orbitV a b hne) (Icc 0 T) volume :=
  (GeometricRelativePhysicalNativeWeight.nativeWeight_integrable G c u v hT cap orbitU orbitV (selected b) wL).const_mul _

theorem pairEnergyWeight_integrable : IntegrableOn
    (pairEnergyWeight G c u v hT cap hcap orbitU orbitV a b hne) (Icc 0 T) volume :=
  ((integrableOn_const (measure_Icc_lt_top.ne)).add
    (GeometricSelectedDerivativeOverlapCausal.energyCoefficient_integrable G c u v hT cap hcap orbitU orbitV a b hne).abs).const_mul _

theorem pairHistoryWeight_integrable
    (hJoint : UniformParentJointSourceRealization.Joint G c u v orbitU orbitV)
    {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) : IntegrableOn
    (pairHistoryWeight G c u v hT cap hcap orbitU orbitV a b hne) (Icc 0 τ) volume :=
  (GeometricSelectedDerivativeOverlapCausal.historyCoefficient_integrable G c u v hT cap hcap orbitU orbitV a b hne hJoint hτ0 hτT).abs.const_mul _
end Pair

variable (a b : GeometricSelectedNativeCutoffCover.Family G c u v hT cap hcap orbitU orbitV)

def dissipationPiece : ℝ := if h : (inter (selected a) b).Nonempty then pairDissipation G c u v hT cap hcap orbitU orbitV a b h else 0

theorem dissipationPiece_nonneg : 0≤dissipationPiece G c u v hT cap hcap orbitU orbitV a b := by
  unfold dissipationPiece
  split_ifs with h
  · exact pairDissipation_nonneg G c u v hT cap hcap orbitU orbitV a b h
  · exact le_rfl

def nativePiece (t : ℝ) : ℝ := if h : (inter (selected a) b).Nonempty then pairNativeWeight G c u v hT cap hcap orbitU orbitV a b h t else 0

theorem nativePiece_nonneg (t : ℝ) : 0≤nativePiece G c u v hT cap hcap orbitU orbitV a b t := by
  unfold nativePiece
  split_ifs with h
  · exact pairNativeWeight_nonneg G c u v hT cap hcap orbitU orbitV a b h t
  · exact le_rfl

def energyPiece (t : ℝ) : ℝ := if h : (inter (selected a) b).Nonempty then pairEnergyWeight G c u v hT cap hcap orbitU orbitV a b h t else 0

theorem energyPiece_nonneg (t : ℝ) : 0≤energyPiece G c u v hT cap hcap orbitU orbitV a b t := by
  unfold energyPiece
  split_ifs with h
  · exact pairEnergyWeight_nonneg G c u v hT cap hcap orbitU orbitV a b h t
  · exact le_rfl

def historyPiece (t : ℝ) : ℝ := if h : (inter (selected a) b).Nonempty then pairHistoryWeight G c u v hT cap hcap orbitU orbitV a b h t else 0

theorem historyPiece_nonneg (t : ℝ) : 0≤historyPiece G c u v hT cap hcap orbitU orbitV a b t := by
  unfold historyPiece
  split_ifs with h
  · exact pairHistoryWeight_nonneg G c u v hT cap hcap orbitU orbitV a b h t
  · exact le_rfl

private theorem branch_integrable (p : Prop) [Decidable p] (f : p→ℝ→ℝ) {s : Set ℝ}
    (hf : ∀ h,IntegrableOn (f h) s volume) : IntegrableOn (fun t=>if h : p then f h t else 0) s volume := by
  by_cases h : p
  · simpa only [dite_eq_left h] using hf h
  · simpa only [dite_eq_right h,IntegrableOn,Pi.zero_def] using (integrable_zero ℝ ℝ (volume.restrict s))

theorem nativePiece_integrable : IntegrableOn
    (nativePiece G c u v hT cap hcap orbitU orbitV a b) (Icc 0 T) volume :=
  branch_integrable _ _ (fun h=>pairNativeWeight_integrable G c u v hT cap hcap orbitU orbitV a b h)

theorem energyPiece_integrable : IntegrableOn
    (energyPiece G c u v hT cap hcap orbitU orbitV a b) (Icc 0 T) volume :=
  branch_integrable _ _ (fun h=>pairEnergyWeight_integrable G c u v hT cap hcap orbitU orbitV a b h)

theorem historyPiece_integrable
    (hJoint : UniformParentJointSourceRealization.Joint G c u v orbitU orbitV)
    {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) : IntegrableOn
    (historyPiece G c u v hT cap hcap orbitU orbitV a b) (Icc 0 τ) volume :=
  branch_integrable _ _ (fun h=>pairHistoryWeight_integrable G c u v hT cap hcap orbitU orbitV a b h hJoint hτ0 hτT)

def constant : ℝ := 1+∑ a : J,∑ b : J,dissipationPiece G c u v hT cap hcap orbitU orbitV a b

theorem one_le_constant : 1≤constant G c u v hT cap hcap orbitU orbitV := by
  have hs : 0≤∑ a : J,∑ b : J,dissipationPiece G c u v hT cap hcap orbitU orbitV a b :=
    Finset.sum_nonneg (fun a _=>Finset.sum_nonneg (fun b _=>dissipationPiece_nonneg G c u v hT cap hcap orbitU orbitV a b))
  unfold constant
  linarith

def nativeWeight (t : ℝ) : ℝ := GeometricNativeGeneratorComparison.coefficient G c u v hT cap orbitU orbitV (selected b) t+
  C*GeometricNativeRelativeDerivativePiece.lowerTotal G c u v hT cap hcap orbitU orbitV (selected b)+
  ∑ a : J,nativePiece G c u v hT cap hcap orbitU orbitV a b t

theorem nativeWeight_nonneg (t : ℝ) : 0≤nativeWeight G c u v hT cap hcap orbitU orbitV b t :=
  add_nonneg (add_nonneg (GeometricNativeGeneratorComparison.coefficient_nonneg G c u v hT cap orbitU orbitV (selected b) t)
    (mul_nonneg (GeometricFiniteHodgeEnergy.parentGeneratorSum_nonneg G c)
      (GeometricNativeRelativeDerivativePiece.lowerTotal_nonneg G c u v hT cap hcap orbitU orbitV (selected b))))
    (Finset.sum_nonneg (fun a _=>nativePiece_nonneg G c u v hT cap hcap orbitU orbitV a b t))

theorem nativeWeight_integrable : IntegrableOn
    (nativeWeight G c u v hT cap hcap orbitU orbitV b) (Icc 0 T) volume :=
  ((GeometricGeneratorCoefficientIntegrable.generatorCoefficient_integrable G c u v hT orbitU orbitV
    (selected b).ball.index (selected b).ball.inside (selected b).pair.right
    (GeometricPointDataRelativeDerivativeDissipation.positiveV G c u v hT cap (selected b) orbitU orbitV) (selected b).ball.positive).add
      (integrableOn_const (measure_Icc_lt_top.ne))).add
        (integrable_finsetSum Finset.univ (fun a _=>nativePiece_integrable G c u v hT cap hcap orbitU orbitV a b))

private theorem local_energy_le (b : J) (t : ℝ) : El (selected b) t≤E t := by
  exact Finset.single_le_sum
    (fun a _=>GeometricFiniteHodgeEnergy.localEnergy_nonneg G c u v hT cap pt selected a t) (Finset.mem_univ b)

private theorem local_dissipation_le (b : J) (t : ℝ) : dl (selected b) t≤Dsum t := by
  exact Finset.single_le_sum
    (fun a _=>GeometricFiniteHodgeEnergy.localDissipation_nonneg G c u v hT cap pt selected a t) (Finset.mem_univ b)

private theorem piece_bound_ae (a b : J) : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    C*GeometricNativeDerivativeCoveredComparison.pieceBound G c u v hT cap hcap orbitU orbitV (selected a) b t≤
      dissipationPiece G c u v hT cap hcap orbitU orbitV a b*dl (selected b) t+
      nativePiece G c u v hT cap hcap orbitU orbitV a b t*N (selected b) t+
      energyPiece G c u v hT cap hcap orbitU orbitV a b t*E t+
      historyPiece G c u v hT cap hcap orbitU orbitV a b t*H t := by
  by_cases h : (inter (selected a) b).Nonempty
  · have htime : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),t∈Ioc (0 : ℝ) T := by
      rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [htime,GeometricSelectedDerivativeOverlapCausal.overlapError_le_causal_ae
      G c u v hT cap hcap orbitU orbitV a b h] with t ht he
    let wL := GeometricNativeOverlapWindow.leftWindow G c u v hT cap hcap orbitU orbitV (selected a) b h
    have hp := GeometricRelativePhysicalNativeWeight.pointDataBound_le G c u v hT cap orbitU orbitV (selected b) wL ht
    have hs := scalar_piece
      (GeometricFiniteHodgeEnergy.parentGeneratorSum_nonneg G c)
      (GeometricNativeRelativeDerivativePiece.leadingConstant_nonneg G c u v hT cap hcap orbitU orbitV (selected a) b h)
      (GeometricPointDataRelativeDerivativeDissipation.metricConstant_nonneg G c u v hT cap (selected b) wL)
      (GeometricFiniteHodgeEnergy.energy_nonneg G c u v hT cap pt selected t)
      (GeometricSelectedDerivativeEndpointCausal.history_nonneg G c u v hT cap hcap orbitU orbitV t)
      hp he (local_energy_le G c u v hT cap hcap orbitU orbitV b t)
    simpa only [GeometricNativeDerivativeCoveredComparison.pieceBound,dissipationPiece,nativePiece,energyPiece,
      historyPiece,dite_eq_left h,pairDissipation,pairNativeWeight,pairEnergyWeight,pairHistoryWeight,
      GeometricNativeDerivativeCoveredComparison.physicalBound,
      GeometricNativeCurvatureCoveredTime.nativeEnergy,GeometricFirstEnergyNativeRemainders.nativeEnergy,
      GeometricFiniteHodgeEnergy.selectedEnergy,wL] using hs
  · filter_upwards [] with t
    simp only [GeometricNativeDerivativeCoveredComparison.pieceBound,dissipationPiece,nativePiece,energyPiece,
      historyPiece,dite_eq_right h,mul_zero,zero_mul,add_zero,le_refl]

private theorem native_bound_ae (a : J) : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    C*‖X (selected a) t‖^2≤
      (∑ b : J,(dissipationPiece G c u v hT cap hcap orbitU orbitV a b*dl (selected b) t+
        nativePiece G c u v hT cap hcap orbitU orbitV a b t*N (selected b) t+
        energyPiece G c u v hT cap hcap orbitU orbitV a b t*E t+
        historyPiece G c u v hT cap hcap orbitU orbitV a b t*H t))+
      (C*GeometricNativeRelativeDerivativePiece.lowerTotal G c u v hT cap hcap orbitU orbitV (selected a))*N (selected a) t := by
  filter_upwards [GeometricNativeDerivativeCoveredComparison.native_energy_le_ae
    G c u v hT cap hcap orbitU orbitV (selected a),
    ae_all_iff.mpr (fun b : J=>piece_bound_ae G c u v hT cap hcap orbitU orbitV a b)] with t hn hp
  have hs := Finset.sum_le_sum (fun b (_ : b∈(Finset.univ : Finset J))=>hp b)
  have hc := mul_le_mul_of_nonneg_left hn (GeometricFiniteHodgeEnergy.parentGeneratorSum_nonneg G c)
  rw [GeometricNativeDerivativeCoveredComparison.bound,mul_add,Finset.mul_sum] at hc
  exact hc.trans ((add_le_add_left hs _).trans_eq (by dsimp only [GeometricNativeCurvatureCoveredTime.nativeEnergy];ring))

def directEnergyCoefficient (t : ℝ) : ℝ := ∑ a : J,∑ b : J,energyPiece G c u v hT cap hcap orbitU orbitV a b t

def directHistoryCoefficient (t : ℝ) : ℝ := ∑ a : J,∑ b : J,historyPiece G c u v hT cap hcap orbitU orbitV a b t

private theorem generator_le_native_weights_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    Gsum t≤constant G c u v hT cap hcap orbitU orbitV*Dsum t+
      directEnergyCoefficient G c u v hT cap hcap orbitU orbitV t*E t+
      directHistoryCoefficient G c u v hT cap hcap orbitU orbitV t*H t+
      ∑ b : J,nativeWeight G c u v hT cap hcap orbitU orbitV b t*N (selected b) t := by
  filter_upwards [GeometricNativeGeneratorComparison.selected_gradient_le_ae G c u v hT cap orbitU orbitV hcap,
    ae_all_iff.mpr (fun a : J=>native_bound_ae G c u v hT cap hcap orbitU orbitV a)] with t hg hx
  have h := finite_combine (Gsum t) C (Dsum t) (E t) (H t)
    (fun a : J=>‖X (selected a) t‖^2) (fun a : J=>N (selected a) t)
    (fun a : J=>dl (selected a) t)
    (fun a : J=>GeometricNativeGeneratorComparison.coefficient G c u v hT cap orbitU orbitV (selected a) t)
    (fun a : J=>C*GeometricNativeRelativeDerivativePiece.lowerTotal G c u v hT cap hcap orbitU orbitV (selected a))
    (dissipationPiece G c u v hT cap hcap orbitU orbitV)
    (fun a b : J=>nativePiece G c u v hT cap hcap orbitU orbitV a b t)
    (fun a b : J=>energyPiece G c u v hT cap hcap orbitU orbitV a b t)
    (fun a b : J=>historyPiece G c u v hT cap hcap orbitU orbitV a b t)
    (GeometricFiniteHodgeEnergy.dissipation_nonneg G c u v hT cap pt selected t)
    (fun a b=>dissipationPiece_nonneg G c u v hT cap hcap orbitU orbitV a b)
    (fun b=>local_dissipation_le G c u v hT cap hcap orbitU orbitV b t) hg hx
  exact h

def energyCoefficient (t : ℝ) : ℝ := directEnergyCoefficient G c u v hT cap hcap orbitU orbitV t+
  ∑ b : J,GeometricWeightedNativeCausalValue.energyWeight G c u v hT cap hcap orbitU orbitV b
    (nativeWeight G c u v hT cap hcap orbitU orbitV b) t

def historyCoefficient (t : ℝ) : ℝ := directHistoryCoefficient G c u v hT cap hcap orbitU orbitV t+
  ∑ b : J,GeometricWeightedNativeCausalValue.coefficient G c u v hT cap hcap orbitU orbitV b
    (nativeWeight G c u v hT cap hcap orbitU orbitV b) t

theorem energyCoefficient_nonneg (t : ℝ) : 0≤energyCoefficient G c u v hT cap hcap orbitU orbitV t :=
  add_nonneg
    (Finset.sum_nonneg (fun a _=>Finset.sum_nonneg (fun b _=>energyPiece_nonneg G c u v hT cap hcap orbitU orbitV a b t)))
    (Finset.sum_nonneg (fun b _=>GeometricWeightedNativeCausalValue.energyWeight_nonneg G c u v hT cap hcap orbitU orbitV b
      (nativeWeight G c u v hT cap hcap orbitU orbitV b) (nativeWeight_nonneg G c u v hT cap hcap orbitU orbitV b) t))

theorem historyCoefficient_nonneg {t : ℝ} (ht : 0≤t) : 0≤historyCoefficient G c u v hT cap hcap orbitU orbitV t :=
  add_nonneg
    (Finset.sum_nonneg (fun a _=>Finset.sum_nonneg (fun b _=>historyPiece_nonneg G c u v hT cap hcap orbitU orbitV a b t)))
    (Finset.sum_nonneg (fun b _=>GeometricWeightedNativeCausalValue.coefficient_nonneg G c u v hT cap hcap orbitU orbitV b
      (nativeWeight G c u v hT cap hcap orbitU orbitV b) (nativeWeight_nonneg G c u v hT cap hcap orbitU orbitV b) ht))

theorem energyCoefficient_integrable : IntegrableOn
    (energyCoefficient G c u v hT cap hcap orbitU orbitV) (Icc 0 T) volume :=
  (integrable_finsetSum Finset.univ (fun a _=>integrable_finsetSum Finset.univ
    (fun b _=>energyPiece_integrable G c u v hT cap hcap orbitU orbitV a b))).add
    (integrable_finsetSum Finset.univ (fun b _=>GeometricWeightedNativeCausalValue.energyWeight_integrable G c u v hT cap hcap orbitU orbitV b
      (nativeWeight G c u v hT cap hcap orbitU orbitV b) (nativeWeight_integrable G c u v hT cap hcap orbitU orbitV b)))

variable (hJoint : UniformParentJointSourceRealization.Joint G c u v orbitU orbitV)
include hJoint in
theorem historyCoefficient_integrable {τ : ℝ} (hτ0 : 0<τ) (hτT : τ<T) : IntegrableOn
    (historyCoefficient G c u v hT cap hcap orbitU orbitV) (Icc 0 τ) volume :=
  (integrable_finsetSum Finset.univ (fun a _=>integrable_finsetSum Finset.univ
    (fun b _=>historyPiece_integrable G c u v hT cap hcap orbitU orbitV a b hJoint hτ0 hτT))).add
    (integrable_finsetSum Finset.univ (fun b _=>GeometricWeightedNativeCausalValue.coefficient_integrable G c u v hT cap hcap orbitU orbitV b
      (nativeWeight G c u v hT cap hcap orbitU orbitV b) (nativeWeight_nonneg G c u v hT cap hcap orbitU orbitV b)
      (nativeWeight_integrable G c u v hT cap hcap orbitU orbitV b) hJoint hτ0 hτT))

omit hJoint in
theorem generator_le_causal_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    Gsum t≤constant G c u v hT cap hcap orbitU orbitV*Dsum t+
      energyCoefficient G c u v hT cap hcap orbitU orbitV t*E t+
      historyCoefficient G c u v hT cap hcap orbitU orbitV t*H t := by
  filter_upwards [generator_le_native_weights_ae G c u v hT cap hcap orbitU orbitV,
    ae_restrict_mem measurableSet_Icc] with t hg ht
  have hs := Finset.sum_le_sum (fun b (_ : b∈(Finset.univ : Finset J))=>
    GeometricWeightedNativeCausalValue.weighted_nativeEnergy_le_causal G c u v hT cap hcap orbitU orbitV b
      (nativeWeight G c u v hT cap hcap orbitU orbitV b) (nativeWeight_nonneg G c u v hT cap hcap orbitU orbitV b) ht)
  have h := hg.trans (add_le_add_right hs _)
  simp only [Finset.sum_add_distrib] at h
  simp_rw [←mul_assoc] at h
  simp only [←Finset.sum_mul] at h
  exact h.trans_eq (by dsimp only [energyCoefficient,historyCoefficient,GeometricWeightedNativeCausalValue.energyWeight];ring)

include hJoint in
theorem second_coupled_inequality {τ t : ℝ} (hτ0 : 0<τ) (hτT : τ<T) (ht : t∈Icc 0 τ) :
    H t≤constant G c u v hT cap hcap orbitU orbitV*
      (∫ s in Icc 0 t,Dsum s)+
      (∫ s in Icc 0 t,energyCoefficient G c u v hT cap hcap orbitU orbitV s*E s)+
      ∫ s in Icc 0 t,historyCoefficient G c u v hT cap hcap orbitU orbitV s*H s := by
  have hs : Icc (0 : ℝ) t⊆Icc 0 T := Icc_subset_Icc_right (ht.2.trans hτT.le)
  have hiG := (GeometricSelectedOverlapGeneratorSource.gradientSum_integrable G c u v hT cap hcap orbitU orbitV).mono_set hs
  have hiD := ((GeometricFiniteHodgeEnergy.dissipation_integrable G c u v hT cap pt selected).mono_set hs).const_mul
    (constant G c u v hT cap hcap orbitU orbitV)
  have hiE := ((energyCoefficient_integrable G c u v hT cap hcap orbitU orbitV).mul_continuousOn
    (GeometricFiniteHodgeEnergy.energy_continuous G c u v hT cap pt selected).continuousOn isCompact_Icc).mono_set hs
  have hiH := ((historyCoefficient_integrable G c u v hT cap hcap orbitU orbitV hJoint hτ0 hτT).mul_continuousOn
    ((GeometricSelectedDerivativeEndpointCausal.history_continuousOn G c u v hT cap hcap orbitU orbitV).mono
      (Icc_subset_Icc_right hτT.le)) isCompact_Icc).mono_set (Icc_subset_Icc_right ht.2)
  have hb := ae_mono (Measure.restrict_mono_set volume hs) (generator_le_causal_ae G c u v hT cap hcap orbitU orbitV)
  have h := integral_mono_ae hiG ((hiD.add hiE).add hiH) hb
  have hAdd₂ := integral_add (hiD.add hiE) hiH
  have hAdd₁ := integral_add hiD hiE
  simp only [Pi.add_apply] at h hAdd₂ hAdd₁
  exact h.trans_eq (by
    rw [hAdd₂,hAdd₁,integral_const_mul]
    rfl)

end
end YangMillsUniqueness.Geometry.GeometricSecondCausalEnergyInequality
