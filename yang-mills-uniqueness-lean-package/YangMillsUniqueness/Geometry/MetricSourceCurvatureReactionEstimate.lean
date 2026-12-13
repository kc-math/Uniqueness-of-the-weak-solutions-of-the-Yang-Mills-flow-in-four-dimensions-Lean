import YangMillsUniqueness.Geometry.SmoothMetricSourceEquationRecovery
import YangMillsUniqueness.Analysis.OverlapLpEstimate
import YangMillsUniqueness.Geometry.MetricOneFormFluxCoefficients
import YangMillsUniqueness.Geometry.JointSmoothMetricVelocityEnergy

/-! Genuine local metric curvature-reaction energy control for the same
smooth source velocity. Parent constants are constructed from the actual
density-cometric operator and cometric entries and persist on open
subregions. No bound or smallness of the source connection is assumed. -/

namespace YangMillsUniqueness.NormSquaredHolder
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := by
  convert Reuse.LpCommutator.holderTriple_double 2 using 1 <;> norm_num
variable {Ω V W : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedAddCommGroup W]
  {μ : Measure Ω}

theorem integral_norm_mul_square (F : Lp V 2 μ) (X : Lp W 4 μ) :
    Integrable (fun x => ‖F x‖*‖X x‖^2) μ ∧
      (∫ x,‖F x‖*‖X x‖^2 ∂μ)≤‖F‖*‖X‖^2 := by
  let f : Lp ℝ 2 μ := (Lp.memLp F).norm.toLp (fun x => ‖F x‖)
  let z : Lp ℝ 4 μ := (Lp.memLp X).norm.toLp (fun x => ‖X x‖)
  let zz : Lp ℝ 2 μ := (ContinuousLinearMap.mul ℝ ℝ).holder 2 z z
  have he : (fun x => inner ℝ (f x) (zz x)) =ᵐ[μ] fun x => ‖F x‖*‖X x‖^2 := by
    filter_upwards [(Lp.memLp F).norm.coeFn_toLp,(Lp.memLp X).norm.coeFn_toLp,
      (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := (2 : ℝ≥0∞)) z z] with x hf hx hzz
    change f x=‖F x‖ at hf
    change z x=‖X x‖ at hx
    change zz x=z x*z x at hzz
    rw [hf,hzz,hx]
    simp only [RCLike.inner_apply,RCLike.conj_to_real]
    ring
  have hf : ‖f‖=‖F‖ := by dsimp only [f];rw [Lp.norm_toLp,eLpNorm_norm F (Lp.aestronglyMeasurable F),Lp.norm_def]
  have hz : ‖z‖=‖X‖ := by dsimp only [z];rw [Lp.norm_toLp,eLpNorm_norm X (Lp.aestronglyMeasurable X),Lp.norm_def]
  have hzz : ‖zz‖≤‖X‖^2 := by
    apply ((ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le (r := (2 : ℝ≥0∞)) z z).trans
    calc
      _ ≤ 1*‖z‖*‖z‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) (norm_nonneg z)) (norm_nonneg z)
      _ = _ := by rw [hz];ring
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) f zz).congr he,?_⟩
  rw [← integral_congr_ae he,← L2.inner_def]
  exact (real_inner_le_norm f zz).trans ((mul_le_mul_of_nonneg_left hzz (norm_nonneg f)).trans_eq (by rw [hf]))

theorem clm_apply_bound {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (L : E →L[ℝ] H) {C : ℝ}
    (hL : ‖L‖≤C) (X : E) : ‖L X‖≤C*‖X‖ :=
  (L.le_opNorm X).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg X))

end
end YangMillsUniqueness.NormSquaredHolder

namespace YangMillsUniqueness.Geometry.MetricSourceCurvatureReactionEstimate
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric ChartMetricPairingOperator
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem fiber_norm_le_sum (P : CoefficientFiber rank) : ‖P‖≤∑ j : Fin 4,‖P j‖ := by
  have he : P=∑ j : Fin 4,HilbertArrayLp.single j (P j) := by
    apply PiLp.ext
    intro k
    have hp : (∑ j : Fin 4,HilbertArrayLp.single j (P j)) k=
        ∑ j : Fin 4,(HilbertArrayLp.single j (P j)) k :=
      map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) k)
        (fun j : Fin 4 => HilbertArrayLp.single j (P j)) Finset.univ
    rw [hp]
    simp [HilbertArrayLp.single_apply,Pi.single_apply]
  calc
    ‖P‖ = ‖∑ j : Fin 4,HilbertArrayLp.single j (P j)‖ := congrArg norm he
    _ ≤ ∑ j : Fin 4,‖HilbertArrayLp.single j (P j)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 4,‖P j‖ := Finset.sum_le_sum (fun j _ =>
      ((HilbertArrayLp.single (V := MatrixFiber rank) j).le_opNorm (P j)).trans
        (by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (HilbertArrayLp.norm_single_le (V := MatrixFiber rank) j)
              (norm_nonneg (P j))))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)

def inverseEntryBound (i k : Fin 4) : ℝ := CompactScalarGradient.bound (V := ℝ) s.window
  (fun x => (metric p x)⁻¹ i k)
def inverseTotal : ℝ := ∑ i : Fin 4,∑ k : Fin 4,inverseEntryBound s i k

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem inverseEntryBound_nonneg (i k : Fin 4) : (0 : ℝ) ≤ inverseEntryBound s i k :=
  CompactScalarGradient.bound_nonneg (V := ℝ) _ _

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem inverseTotal_nonneg : (0 : ℝ) ≤ inverseTotal s :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun k _ => inverseEntryBound_nonneg s i k))

theorem inverse_entry_le {x : Domain} (hx : x∈s.K) (i k : Fin 4) :
    abs ((metric p x)⁻¹ i k) ≤ inverseEntryBound s i k := by
  have hc : ContinuousOn (fun y => (metric p y)⁻¹ i k) (chartAt Domain p).target :=
    continuousOn_pi.mp (continuousOn_pi.mp (IntrinsicMetricPatch.Patch.inverse_continuousOn (p := p)) i) k
  have hb := CompactChartOperator.norm_le_bound s.window (CompactScalarGradient.scalarField (V := ℝ)
    (fun y => (metric p y)⁻¹ i k)) (CompactScalarGradient.scalarField_continuousOn s.window hc) hx
  simpa only [inverseEntryBound,CompactScalarGradient.bound,CompactScalarGradient.scalarField,
    norm_smul,ContinuousLinearMap.norm_id,Real.norm_eq_abs,mul_one] using hb

def reactionField (x : Domain) (P : CoefficientFiber rank) (F : TensorFiber rank) : CoefficientFiber rank :=
  WithLp.toLp 2 (fun j : Fin 4 => ∑ i : Fin 4,∑ k : Fin 4,(metric p x)⁻¹ i k • ⁅P i,F k j⁆)

theorem reaction_component_le {x : Domain} (hx : x∈s.K) (P : CoefficientFiber rank) (F : TensorFiber rank)
    (j : Fin 4) : ‖reactionField (p := p) x P F j‖≤2*inverseTotal s*‖P‖*‖F‖ := by
  change ‖∑ i : Fin 4,∑ k : Fin 4,(metric p x)⁻¹ i k • ⁅P i,F k j⁆‖≤_
  calc
    _ ≤ ∑ i : Fin 4,∑ k : Fin 4,‖(metric p x)⁻¹ i k • ⁅P i,F k j⁆‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
    _ ≤ ∑ i : Fin 4,∑ k : Fin 4,inverseEntryBound s i k*(2*‖P‖*‖F‖) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul,Real.norm_eq_abs]
      apply mul_le_mul (inverse_entry_le s hx i k) _ (norm_nonneg _) (inverseEntryBound_nonneg s i k)
      exact (Reuse.LpCommutator.norm_commutator_le (P i) (F k j)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le P i) (by norm_num))
          ((PiLp.norm_apply_le (F k) j).trans (PiLp.norm_apply_le F k)) (norm_nonneg _) (by positivity))
    _ = _ := by simp only [← Finset.sum_mul,inverseTotal];ring

theorem reaction_norm_le {x : Domain} (hx : x∈s.K) (P : CoefficientFiber rank) (F : TensorFiber rank) :
    ‖reactionField (p := p) x P F‖≤8*inverseTotal s*‖P‖*‖F‖ :=
  (fiber_norm_le_sum _).trans ((Finset.sum_le_sum (fun j _ => reaction_component_le s hx P F j)).trans_eq (by simp;ring))

def parentConstant : ℝ := 8*MetricPatchWeakPairing.oneBound (V := MatrixFiber rank) s*inverseTotal s+1

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem parentConstant_pos : 0<parentConstant (rank := rank) s := by
  have h1 := MetricPatchWeakPairing.oneBound_nonneg (V := MatrixFiber rank) s
  have h2 := inverseTotal_nonneg s
  dsimp only [parentConstant]
  positivity

def density (η : Domain → ℝ) (P : Domain → CoefficientFiber rank) (F : Domain → TensorFiber rank)
    (x : Domain) : ℝ := inner ℝ (reactionField (p := p) x (P x) (F x)) (oneField (V := MatrixFiber rank) p x ((η x)^2 • P x))

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem reaction_smul (x : Domain) (P : CoefficientFiber rank) (F : TensorFiber rank) (c : ℝ) :
    reactionField (p := p) x (c • P) F=c • reactionField (p := p) x P F := by
  apply PiLp.ext
  intro j
  simp only [reactionField,PiLp.toLp_apply,PiLp.smul_apply,Ring.lie_def,
    Reuse.real_smul_mul,Reuse.mul_real_smul,smul_sub,← smul_assoc,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => by simp only [smul_eq_mul,mul_comm]))

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem density_eq_cutoff (η : Domain → ℝ) (P : Domain → CoefficientFiber rank) (F : Domain → TensorFiber rank)
    (x : Domain) : density (p := p) η P F x=
      inner ℝ (reactionField (p := p) x (η x • P x) (F x)) (oneField (V := MatrixFiber rank) p x (η x • P x)) := by
  rw [reaction_smul,map_smul]
  simp only [density,map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

theorem one_field_norm_bound {x : Domain} (hx : x∈s.K) :
    ‖oneField (V := MatrixFiber rank) p x‖≤MetricPatchWeakPairing.oneBound (V := MatrixFiber rank) s :=
  CompactChartOperator.norm_le_bound s.window (oneField (V := MatrixFiber rank) p)
    (one_continuousOn (V := MatrixFiber rank) p) hx

theorem one_field_bound {x : Domain} (hx : x∈s.K) (X : CoefficientFiber rank) :
    ‖oneField (V := MatrixFiber rank) p x X‖≤MetricPatchWeakPairing.oneBound (V := MatrixFiber rank) s*‖X‖ :=
  NormSquaredHolder.clm_apply_bound (oneField (V := MatrixFiber rank) p x)
    (one_field_norm_bound (rank := rank) s hx) X

theorem density_abs_le {x : Domain} (hx : x∈s.K) (η : Domain → ℝ)
    (P : Domain → CoefficientFiber rank) (F : Domain → TensorFiber rank) :
    abs (density (p := p) η P F x) ≤ parentConstant (rank := rank) s*‖F x‖*‖η x • P x‖^2 := by
  rw [density_eq_cutoff]
  have ho := one_field_bound s hx (η x • P x)
  have hI := inverseTotal_nonneg s
  have hB := MetricPatchWeakPairing.oneBound_nonneg (V := MatrixFiber rank) s
  calc
    _ ≤ ‖reactionField (p := p) x (η x • P x) (F x)‖*‖oneField (V := MatrixFiber rank) p x (η x • P x)‖ := abs_real_inner_le_norm _ _
    _ ≤ (8*inverseTotal s*‖η x • P x‖*‖F x‖)*
        (MetricPatchWeakPairing.oneBound (V := MatrixFiber rank) s*‖η x • P x‖) :=
      mul_le_mul (reaction_norm_le s hx _ _) ho (norm_nonneg _) (by positivity)
    _ = (parentConstant (rank := rank) s-1)*‖F x‖*‖η x • P x‖^2 := by dsimp only [parentConstant];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith :
      parentConstant (rank := rank) s-1≤parentConstant (rank := rank) s) (norm_nonneg _)) (sq_nonneg _)

theorem reaction_continuousOn (P : Domain → CoefficientFiber rank) (F : Domain → TensorFiber rank)
    (hP : ContinuousOn P s.K) (hF : ContinuousOn F s.K) :
    ContinuousOn (fun x => reactionField (p := p) x (P x) (F x)) s.K := by
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  intro j
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro k _
  have hpi := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).continuous.comp_continuousOn hP
  have hfk := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) k).continuous.comp_continuousOn hF
  have hfkj := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) j).continuous.comp_continuousOn hfk
  have hg : ContinuousOn (fun y => (metric p y)⁻¹ i k) s.K :=
    (continuousOn_pi.mp (continuousOn_pi.mp (IntrinsicMetricPatch.Patch.inverse_continuousOn (p := p)) i) k).mono s.compact_target
  exact hg.smul (((Reuse.realCommutator (V := MatrixFiber rank)).continuous.comp_continuousOn hpi).clm_apply hfkj)

theorem density_continuousOn (η : Domain → ℝ) (hη : Continuous η)
    (P : Domain → CoefficientFiber rank) (F : Domain → TensorFiber rank)
    (hP : ContinuousOn P s.K) (hF : ContinuousOn F s.K) :
    ContinuousOn (density (p := p) η P F) s.K :=
  (reaction_continuousOn s P F hP hF).inner
    (((one_continuousOn p).mono s.compact_target).clm_apply ((hη.pow 2).continuousOn.smul hP))

theorem density_integrable (η : Domain → ℝ) (hη : Continuous η)
    (P : Domain → CoefficientFiber rank) (F : Domain → TensorFiber rank)
    (hP : ContinuousOn P s.K) (hF : ContinuousOn F s.K) :
    Integrable (density (p := p) η P F) (domainMeasure s.U) :=
  ((density_continuousOn s η hη P F hP hF).integrableOn_compact s.compact).mono_set s.patch_compact

theorem norm_integral_le (η : Domain → ℝ) (hη : Continuous η)
    (P : Domain → CoefficientFiber rank) (F : Domain → TensorFiber rank)
    (hP : ContinuousOn P s.K) (hF : ContinuousOn F s.K)
    (Fq : Lp (TensorFiber rank) 2 (domainMeasure s.U))
    (Xq : Lp (CoefficientFiber rank) 4 (domainMeasure s.U))
    (hFq : Fq =ᵐ[domainMeasure s.U] F)
    (hXq : Xq =ᵐ[domainMeasure s.U] fun x => η x • P x) :
    ‖∫ x,density (p := p) η P F x ∂domainMeasure s.U‖≤
      parentConstant (rank := rank) s*‖Fq‖*‖Xq‖^2 := by
  have hi := NormSquaredHolder.integral_norm_mul_square Fq Xq
  have hd := density_integrable s η hη P F hP hF
  have hb : ∀ᵐ x ∂domainMeasure s.U,‖density (p := p) η P F x‖≤
      parentConstant (rank := rank) s*(‖Fq x‖*‖Xq x‖^2) := by
    filter_upwards [hFq,hXq,ae_restrict_mem s.open_patch.measurableSet] with x hf hx hu
    rw [hf,hx,Real.norm_eq_abs]
    exact (density_abs_le s (s.patch_compact hu) η P F).trans_eq (by ring)
  calc
    _ ≤ ∫ x,‖density (p := p) η P F x‖ ∂domainMeasure s.U := norm_integral_le_integral_norm _
    _ ≤ ∫ x,parentConstant (rank := rank) s*(‖Fq x‖*‖Xq x‖^2) ∂domainMeasure s.U :=
      integral_mono_ae hd.norm (hi.1.const_mul _) hb
    _ = parentConstant (rank := rank) s*(∫ x,‖Fq x‖*‖Xq x‖^2 ∂domainMeasure s.U) := integral_const_mul _ _
    _ ≤ parentConstant (rank := rank) s*(‖Fq‖*‖Xq‖^2) :=
      mul_le_mul_of_nonneg_left hi.2 (parentConstant_pos s).le
    _ = _ := by ring

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem density_eq_metric_contraction {x : Domain} (hx : x∈s.U)
    (η : Domain → ℝ) (P : Domain → CoefficientFiber rank) (F : Domain → TensorFiber rank) :
    density (p := p) η P F x=RiemannianChartVolume.density p x*
      (∑ j : Fin 4,∑ l : Fin 4,(metric p x)⁻¹ j l*
        inner ℝ (JointSmoothMetricCodifferentialTime.reaction (metric p)
          (fun y k => P y k) (fun y i k => F y i k) x j) ((η x)^2 • P x l)) := by
  rw [density,one_inner,RiemannianChartVolume.density_eq p (s.patch_target hx)]
  rfl

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem parentConstant_subpatch {U : Set Domain} (hU : IsOpen U) (hUs : U⊆s.U) :
    parentConstant (rank := rank) (MetricPatchSubdomain.patch s hU hUs)=parentConstant (rank := rank) s := rfl

def curvatureMetricFactor : ℝ := Real.sqrt (s.traceBound^2/s.densityLower)

theorem norm_curvature_le_metric (Fq : Lp (TensorFiber rank) 2 (domainMeasure s.U)) :
    ‖Fq‖≤curvatureMetricFactor s*Real.sqrt (s.tensorEnergy Fq) := by
  have hl : 0<s.densityLower/s.traceBound^2 := div_pos s.densityLower_pos (sq_pos_of_pos s.traceBound_pos)
  have hb := (s.tensor_integrable_and_bounds Fq).2.1
  have hn : ‖Fq‖^2≤s.tensorEnergy Fq/(s.densityLower/s.traceBound^2) :=
    (le_div_iff₀ hl).mpr (by simpa only [mul_comm] using hb)
  have hfrac : s.tensorEnergy Fq/(s.densityLower/s.traceBound^2)=
      (s.traceBound^2/s.densityLower)*s.tensorEnergy Fq := by
    field_simp [s.densityLower_pos.ne',s.traceBound_pos.ne']
  rw [hfrac] at hn
  have hh := Real.le_sqrt_of_sq_le hn
  rw [Real.sqrt_mul (div_nonneg (sq_nonneg _) s.densityLower_pos.le)] at hh
  exact hh

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)] in
theorem curvatureMetricFactor_subpatch {U : Set Domain} (hU : IsOpen U) (hUs : U⊆s.U) :
    curvatureMetricFactor (MetricPatchSubdomain.patch s hU hUs)=curvatureMetricFactor s := rfl

theorem metric_bound_of_native (Fq : Lp (TensorFiber rank) 2 (domainMeasure s.U))
    (I C a : ℝ) (hC : 0≤C) (hI : ‖I‖≤C*‖Fq‖*a^2) :
    ‖I‖≤(C*curvatureMetricFactor s)*Real.sqrt (s.tensorEnergy Fq)*a^2 := by
  calc
    _ ≤ C*‖Fq‖*a^2 := hI
    _ ≤ C*(curvatureMetricFactor s*Real.sqrt (s.tensorEnergy Fq))*a^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_curvature_le_metric s Fq) hC) (sq_nonneg a)
    _ = _ := by ring

end
end YangMillsUniqueness.Geometry.MetricSourceCurvatureReactionEstimate

namespace YangMillsUniqueness.Geometry.ActualSourceCurvatureReaction
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle Topology ENNReal ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (i : Index G c)
  (S : Lp (MatrixFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (D : Lp (CoefficientFiber rank) 2 (domainMeasure (CompactBundleCover.patches i).U))
  (hG : ∀ᵐ x ∂domainMeasure (CompactBundleCover.patches i).U,S x∈G.carrier)
  {T : ℝ} {z : Initial G c} (u : Model.StruweTemporalSolution (setting G c) z T)
  {V : Set Domain} (hV : IsOpen V) (hKV : (CompactBundleCover.patches i).K⊆V)
  (B : ℝ → MatrixConnection rank)
  (hB : ∀ j,ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ×Domain => B z.1 z.2 j) (Ioo 0 T×ˢV))
local notation "s" => CompactBundleCover.patches i
local notation "center" => CompactBundleCover.centers i
local notation "P" => JointSmoothSourceVelocity.velocityField B
local notation "F" => fun t => SmoothConnectionGauge.curvatureField (B t)
local notation "Fq" => fun t => MetricRoughGaugeLocalEquation.localCurvature G c i S hG
  (CocycleFiniteCurvatureHilbert.curvature G c (u.connection t))

include hV hKV hB in
omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem velocity_continuousOn {t : ℝ} (ht : t∈Ioo 0 T) : ContinuousOn (P t) (s).K := by
  intro x hx
  exact ((JointSmoothSourceVelocity.velocity_continuousAt hV B hB ht (hKV hx)).comp
    (f := fun y : Domain => (t,y)) (x := x) (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

include hV hB hKV in
omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem curvature_continuousOn {t : ℝ} (ht : t∈Ioo 0 T) : ContinuousOn (F t) (s).K := by
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  intro j
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  intro k x hx
  have hc := ((JointSmoothCurvatureTimeVariation.joint_curvature_on B (isOpen_Ioo.prod hV) hB j k).contDiffAt
    ((isOpen_Ioo.prod hV).mem_nhds (show (t,x)∈Ioo 0 T×ˢV from ⟨ht,hKV hx⟩))).continuousAt
  exact (hc.comp (f := fun y : Domain => (t,y)) (x := x)
    (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt

variable (η : Domain → ℝ) (hη : Continuous η)

include hV hKV hB hη in
omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem cutoff_memLp {t : ℝ} (ht : t∈Ioo 0 T) : MemLp (fun x => η x • P t x) 4 (domainMeasure (s).U) := by
  have hc := hη.continuousOn.smul (velocity_continuousOn G c i hV hKV B hB ht)
  obtain ⟨C,hC⟩ := (s).compact.exists_bound_of_continuousOn hc
  letI : IsFiniteMeasure ((volume : Measure Domain).restrict (s).U) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (s).patch_compact).trans_lt (s).compact.measure_lt_top⟩
  apply MemLp.of_bound ((hc.mono (s).patch_compact).aestronglyMeasurable (s).open_patch.measurableSet) C
  filter_upwards [ae_restrict_mem (s).open_patch.measurableSet] with x hx
  exact hC x ((s).patch_compact hx)

def cutoffFour {t : ℝ} (ht : t∈Ioo 0 T) : Lp (CoefficientFiber rank) 4 (domainMeasure (s).U) :=
  (cutoff_memLp G c i hV hKV B hB η hη ht).toLp (fun x => η x • P t x)

omit [MeasurableSpace M] [BorelSpace M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem cutoffFour_ae {t : ℝ} (ht : t∈Ioo 0 T) : cutoffFour G c i hV hKV B hB η hη ht =ᵐ[domainMeasure (s).U]
    fun x => η x • P t x := MemLp.coeFn_toLp _

variable (hw : WeakGradient (CompactBundleCover.patches i).U S D)
  (hImage : ∀ t∈Ioo 0 T,MetricRoughGaugeLocalEquation.localConnection G c i S D hG
    (CocycleFiniteCurvatureHilbert.coefficient G c (u.connection t)) =ᵐ[
      domainMeasure (CompactBundleCover.patches i).U] SmoothConnectionGauge.valueField (B t))

include hV hKV hB hw hImage in
theorem native_curvature_ae {t : ℝ} (ht : t∈Ioo 0 T) : Fq t =ᵐ[domainMeasure (s).U] F t :=
  CompactRoughFrameSmoothImage.local_curvature_ae G c i S D hG (u.connection t) hw hV hKV (B t)
    (fun j => JointSmoothSourceVelocity.spatial_smooth B hB ht j) (hImage t ht)

variable {W : Set Domain} (hW : IsOpen W) (hWU : W⊆(CompactBundleCover.patches i).U)
local notation "Fw" => fun t => MetricPatchSubdomain.mapLp s hW hWU 2 (Fq t)
local notation "Xw" => fun (t : ℝ) (ht : t∈Ioo 0 T) => MetricPatchSubdomain.mapLp s hW hWU 4
  (cutoffFour G c i hV hKV B hB η hη ht)

include hW hWU hw hImage in
theorem norm_integral_le {t : ℝ} (ht : t∈Ioo 0 T) :
    ‖∫ x,MetricSourceCurvatureReactionEstimate.density (p := center) η (P t) (F t) x ∂domainMeasure W‖≤
      MetricSourceCurvatureReactionEstimate.parentConstant (rank := rank) s*‖Fw t‖*‖Xw t ht‖^2 := by
  have hf : Fw t =ᵐ[domainMeasure W] F t :=
    (MetricPatchSubdomain.mapLp_ae s hW hWU 2 (Fq t)).trans
      (ae_restrict_of_ae_restrict_of_subset hWU (native_curvature_ae G c i S D hG u hV hKV B hB hw hImage ht))
  have hx : Xw t ht =ᵐ[domainMeasure W] fun x => η x • P t x :=
    (MetricPatchSubdomain.mapLp_ae s hW hWU 4 (cutoffFour G c i hV hKV B hB η hη ht)).trans
      (ae_restrict_of_ae_restrict_of_subset hWU (cutoffFour_ae G c i hV hKV B hB η hη ht))
  have he := MetricSourceCurvatureReactionEstimate.norm_integral_le (MetricPatchSubdomain.patch s hW hWU)
    η hη (P t) (F t) (velocity_continuousOn G c i hV hKV B hB ht)
    (curvature_continuousOn G c i hV hKV B hB ht) (Fw t) (Xw t ht) hf hx
  rw [MetricSourceCurvatureReactionEstimate.parentConstant_subpatch] at he
  exact he

def rawDensity (t : ℝ) (x : Domain) : ℝ := RiemannianChartVolume.density center x*
  (∑ j : Fin 4,∑ l : Fin 4,(metric center x)⁻¹ j l*
    inner ℝ (JointSmoothMetricCodifferentialTime.reaction (metric center)
      (JointSmoothCurvatureTimeVariation.velocity B t) (fun y a b => CoordinateCurvature.curvature (B t) y a b) x j)
      ((η x)^2 • JointSmoothCurvatureTimeVariation.velocity B t x l))

include hV hKV hB in
omit [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem density_eq_raw {t : ℝ} (ht : t∈Ioo 0 T) {x : Domain} (hx : x∈(s).U) :
    MetricSourceCurvatureReactionEstimate.density (p := center) η (P t) (F t) x=
      rawDensity G c i B η t x := by
  rw [MetricSourceCurvatureReactionEstimate.density_eq_metric_contraction s hx]
  have he (j : Fin 4) := JointSmoothMetricVelocityEnergy.velocityField_component_eq hV B hB ht
    (hKV ((s).patch_compact hx)) j
  simp only [rawDensity,JointSmoothMetricCodifferentialTime.reaction,he,
    SmoothConnectionGauge.curvatureField,PiLp.toLp_apply]

include hV hKV hB hη hW hWU in
omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M] [Nonempty M] in
theorem raw_integrable {t : ℝ} (ht : t∈Ioo 0 T) :
    Integrable (rawDensity G c i B η t) (domainMeasure W) := by
  have hd := MetricSourceCurvatureReactionEstimate.density_integrable (MetricPatchSubdomain.patch s hW hWU)
    η hη (P t) (F t) (velocity_continuousOn G c i hV hKV B hB ht)
    (curvature_continuousOn G c i hV hKV B hB ht)
  apply hd.congr
  filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
  exact density_eq_raw G c i hV hKV B hB η ht (hWU hx)

include hW hWU hw hImage in
theorem norm_raw_integral_le {t : ℝ} (ht : t∈Ioo 0 T) :
    ‖∫ x,rawDensity G c i B η t x ∂domainMeasure W‖≤
      MetricSourceCurvatureReactionEstimate.parentConstant (rank := rank) s*‖Fw t‖*‖Xw t ht‖^2 := by
  have he : MetricSourceCurvatureReactionEstimate.density (p := center) η (P t) (F t) =ᵐ[domainMeasure W]
      rawDensity G c i B η t := by
    filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
    exact density_eq_raw G c i hV hKV B hB η ht (hWU hx)
  rw [← integral_congr_ae he]
  exact norm_integral_le G c i S D hG u hV hKV B hB η hη hw hImage hW hWU ht

include hW hWU hw hImage in
theorem norm_raw_integral_le_metric {t : ℝ} (ht : t∈Ioo 0 T) :
    ‖∫ x,rawDensity G c i B η t x ∂domainMeasure W‖≤
      (MetricSourceCurvatureReactionEstimate.parentConstant (rank := rank) s*
        MetricSourceCurvatureReactionEstimate.curvatureMetricFactor s)*
        Real.sqrt ((MetricPatchSubdomain.patch s hW hWU).tensorEnergy (Fw t))*‖Xw t ht‖^2 := by
  have hb := MetricSourceCurvatureReactionEstimate.metric_bound_of_native
    (MetricPatchSubdomain.patch s hW hWU) (Fw t) (∫ x,rawDensity G c i B η t x ∂domainMeasure W)
    (MetricSourceCurvatureReactionEstimate.parentConstant (rank := rank) s) ‖Xw t ht‖
    (MetricSourceCurvatureReactionEstimate.parentConstant_pos (rank := rank) s).le
    (norm_raw_integral_le G c i S D hG u hV hKV B hB η hη hw hImage hW hWU ht)
  rw [MetricSourceCurvatureReactionEstimate.curvatureMetricFactor_subpatch] at hb
  exact hb

end
end YangMillsUniqueness.Geometry.ActualSourceCurvatureReaction
