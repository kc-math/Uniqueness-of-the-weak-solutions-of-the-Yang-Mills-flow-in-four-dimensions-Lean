import YangMillsUniqueness.Geometry.IntrinsicThreeTensorEnergyTransport

/-! Actual four-covector scalar energy and fixed-parent volume comparisons.
The index convention is C n k i j for the second derivative in n of the
first curvature derivative in k. All inverse metrics are actual matrices. -/
namespace YangMillsUniqueness.Geometry.IntrinsicFourTensorEnergy
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial Gauge
open WeakCoulombAlignment HilbertCurvature ManifoldTangentMetric ManifoldSobolevChart
open IntrinsicThreeTensorChartTransport IntrinsicThreeTensorEnergyTransport
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def rawFour (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) : ℝ :=
  ∑ n : Fin 4,∑ k : Fin 4,∑ i : Fin 4,∑ j : Fin 4,‖C n k i j‖^2

omit [InnerProductSpace ℝ V] in
theorem rawFour_nonneg (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) : 0≤rawFour C := by
  exact Finset.sum_nonneg (fun _ _ => rawNormSq_nonneg _)

def fourContraction (g : Matrix (Fin 4) (Fin 4) ℝ)
    (C D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) : ℝ :=
  ∑ n : Fin 4,∑ m : Fin 4,g n m*threeContraction g (C n) (D m)

theorem fourContraction_conjugate {rank : ℕ} (g : Matrix (Fin 4) (Fin 4) ℝ)
    (Q : MatrixFiber rank) (hQ : Q*MatrixFiber.transpose Q=1)
    (C D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → MatrixFiber rank) :
    fourContraction g (fun n k i j => CoulombNodeRotation.conjugationL Q (C n k i j))
      (fun n k i j => CoulombNodeRotation.conjugationL Q (D n k i j))=fourContraction g C D := by
  simp only [fourContraction,threeContraction_conjugate g Q hQ]

theorem sum_first_last_four {W : Type*} [AddCommMonoid W]
    (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → W) :
    (∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,∑ d : Fin 4,f a b c d)=
      ∑ b : Fin 4,∑ c : Fin 4,∑ d : Fin 4,∑ a : Fin 4,f a b c d := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b _ => sum_first_last (fun a c d => f a b c d))

theorem sum_last_first_four {W : Type*} [AddCommMonoid W]
    (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → W) :
    (∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,∑ d : Fin 4,f a b c d)=
      ∑ d : Fin 4,∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,f a b c d :=
  (sum_first_last_four (fun d a b c => f a b c d)).symm

theorem three_two_sum_comm {W : Type*} [AddCommMonoid W]
    (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → W) :
    (∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,∑ d : Fin 4,∑ e : Fin 4,f a b c d e)=
      ∑ d : Fin 4,∑ e : Fin 4,∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,f a b c d e := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (a : Fin 4×Fin 4×Fin 4) (z : Fin 4×Fin 4) => f a.1 a.2.1 a.2.2 z.1 z.2))

section Frame
variable {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [TopologicalSpace (TotalSpace Domain E)] [∀ b,NormedAddCommGroup (E b)]
  [∀ b,InnerProductSpace ℝ (E b)] [∀ b,CompleteSpace (E b)] [FiberBundle Domain E]
  (e : Trivialization Domain (π Domain E)) [e.IsLinear ℝ]

def fourTensor (b : B) (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) :
    E b →L[ℝ] E b →L[ℝ] E b →L[ℝ] E b →L[ℝ] V :=
  letI : NormedAddCommGroup (E b →L[ℝ] V) := inferInstance
  letI : NormedSpace ℝ (E b →L[ℝ] V) := inferInstance
  letI : NormedAddCommGroup (E b →L[ℝ] E b →L[ℝ] V) := inferInstance
  letI : NormedSpace ℝ (E b →L[ℝ] E b →L[ℝ] V) := inferInstance
  letI : NormedAddCommGroup (E b →L[ℝ] E b →L[ℝ] E b →L[ℝ] V) := inferInstance
  letI : NormedSpace ℝ (E b →L[ℝ] E b →L[ℝ] E b →L[ℝ] V) := inferInstance
  let q : Fin 4 → (E b →L[ℝ] E b →L[ℝ] E b →L[ℝ] V) := fun n => threeTensor e b (C n)
  ∑ n : Fin 4,(BundleCotangentMetric.coform e b n).smulRight (q n)

omit [∀ b,CompleteSpace (E b)] in
theorem fourTensor_apply (b : B) (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) (v₁ v₂ v₃ v₄ : E b) :
    fourTensor e b C v₁ v₂ v₃ v₄=
      BundleCotangentMetric.form e b (fun n => threeTensor e b (C n) v₂ v₃ v₄) v₁ := by
  simp only [fourTensor,sum_apply,ContinuousLinearMap.smulRight_apply,
    smul_apply,BundleCotangentMetric.form_apply,BundleCotangentMetric.coform,
    ContinuousLinearMap.comp_apply,PiLp.proj_apply]

omit [∀ b,CompleteSpace (E b)] in
theorem fourTensor_on_frame {b : B} (hb : b∈e.baseSet)
    (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) (n k i j : Fin 4) :
    fourTensor e b C (BundleCoordinateGram.frame e b n) (BundleCoordinateGram.frame e b k)
      (BundleCoordinateGram.frame e b i) (BundleCoordinateGram.frame e b j)=C n k i j := by
  rw [fourTensor_apply,BundleCotangentMetric.form_on_frame e hb,threeTensor_on_frame e hb]

theorem fourTensor_pairing {x₀ : B} (hb : x₀∈e.baseSet)
    (u : OrthonormalBasis (Fin 4) ℝ (E x₀)) (C D : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) :
    (∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,∑ d : Fin 4,
      inner ℝ (fourTensor e x₀ C (u a) (u b) (u c) (u d))
        (fourTensor e x₀ D (u a) (u b) (u c) (u d)))=
      fourContraction ((BundleCoordinateGram.gram e x₀)⁻¹ : Matrix (Fin 4) (Fin 4) ℝ) C D := by
  simp_rw [fourTensor_apply]
  rw [sum_first_last_four]
  simp_rw [BundleCotangentMetric.hilbertPairing_eq_inverse e hb u]
  rw [three_two_sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  calc
    _ = (BundleCoordinateGram.gram e x₀)⁻¹ n m*
      (∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,inner ℝ
        (threeTensor e x₀ (C n) (u a) (u b) (u c))
        (threeTensor e x₀ (D m) (u a) (u b) (u c))) := by simp only [Finset.mul_sum]
    _ = _ := congrArg (fun z => (BundleCoordinateGram.gram e x₀)⁻¹ n m*z)
      (threeTensor_pairing_eq_inverse e hb u (C n) (D m))

theorem four_upper {x₀ : B} (hb : x₀∈e.baseSet) (u : OrthonormalBasis (Fin 4) ℝ (E x₀))
    (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) :
    (∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,∑ d : Fin 4,
      ‖fourTensor e x₀ C (u a) (u b) (u c) (u d)‖^2)≤
      (FrameTraceComparison.inverseTrace e x₀)^4*rawFour C := by
  rw [sum_first_last_four]
  simp_rw [fourTensor_apply]
  calc
    _ ≤ ∑ b : Fin 4,∑ c : Fin 4,∑ d : Fin 4,FrameTraceComparison.inverseTrace e x₀*
      (∑ n : Fin 4,‖threeTensor e x₀ (C n) (u b) (u c) (u d)‖^2) :=
      Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun c _ => Finset.sum_le_sum
        (fun d _ => FrameTraceComparison.one_upper e hb u _)))
    _ = FrameTraceComparison.inverseTrace e x₀*
      (∑ n : Fin 4,∑ b : Fin 4,∑ c : Fin 4,∑ d : Fin 4,
        ‖threeTensor e x₀ (C n) (u b) (u c) (u d)‖^2) := by
      simp_rw [←Finset.mul_sum]
      rw [sum_last_first_four]
    _ ≤ FrameTraceComparison.inverseTrace e x₀*
      (∑ n : Fin 4,(FrameTraceComparison.inverseTrace e x₀)^3*rawNormSq (C n)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun n _ => three_upper e hb u (C n)))
        (FrameTraceComparison.inverseTrace_nonneg e hb)
    _ = _ := by rw [←Finset.mul_sum]; simp only [rawFour,rawNormSq]; ring

omit [∀ b,CompleteSpace (E b)] in
theorem four_lower {x₀ : B} (hb : x₀∈e.baseSet) (u : OrthonormalBasis (Fin 4) ℝ (E x₀))
    (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) : rawFour C≤
      (FrameTraceComparison.trace e x₀)^4*
        (∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,∑ d : Fin 4,
          ‖fourTensor e x₀ C (u a) (u b) (u c) (u d)‖^2) := by
  calc
    _ ≤ ∑ n : Fin 4,(FrameTraceComparison.trace e x₀)^3*
      (∑ b : Fin 4,∑ c : Fin 4,∑ d : Fin 4,‖threeTensor e x₀ (C n) (u b) (u c) (u d)‖^2) :=
      Finset.sum_le_sum (fun n _ => three_lower e hb u (C n))
    _ = (FrameTraceComparison.trace e x₀)^3*
      (∑ b : Fin 4,∑ c : Fin 4,∑ d : Fin 4,∑ n : Fin 4,
        ‖threeTensor e x₀ (C n) (u b) (u c) (u d)‖^2) := by
      rw [←Finset.mul_sum,sum_first_last_four]
    _ ≤ (FrameTraceComparison.trace e x₀)^3*
      (∑ b : Fin 4,∑ c : Fin 4,∑ d : Fin 4,FrameTraceComparison.trace e x₀*
        (∑ a : Fin 4,‖fourTensor e x₀ C (u a) (u b) (u c) (u d)‖^2)) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (FrameTraceComparison.trace_nonneg e x₀) 3)
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro c _
      apply Finset.sum_le_sum
      intro d _
      simpa only [fourTensor_apply] using FrameTraceComparison.one_lower e hb u
        (fun n => threeTensor e x₀ (C n) (u b) (u c) (u d))
    _ = _ := by
      simp_rw [←Finset.mul_sum]
      rw [sum_last_first_four]
      ring
omit [∀ b,CompleteSpace (E b)] in
theorem fourTensor_conjugate {rank : ℕ} (b : B) (Q : MatrixFiber rank)
    (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → MatrixFiber rank) (v₁ v₂ v₃ v₄ : E b) :
    fourTensor e b (fun n k i j => CoulombNodeRotation.conjugationL Q (C n k i j)) v₁ v₂ v₃ v₄=
      CoulombNodeRotation.conjugationL Q (fourTensor e b C v₁ v₂ v₃ v₄) := by
  simp only [fourTensor_apply,threeTensor_conjugate,BundleCotangentMetric.form_apply,map_sum,map_smul]
end Frame

section Metric
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  (p : M)
local instance tangentComplete (x : M) : CompleteSpace (TangentSpace I x) := tangent_completeSpace x

theorem four_intrinsic {x : Domain} (hx : x∈(chartAt Domain p).target)
    (u : OrthonormalBasis (Fin 4) ℝ (TangentSpace I ((chartAt Domain p).symm x)))
    (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) :
    fourContraction ((metric p x)⁻¹) C C=
      ∑ a : Fin 4,∑ b : Fin 4,∑ c : Fin 4,∑ d : Fin 4,
        ‖fourTensor (trivializationAt Domain (TangentSpace I) p) ((chartAt Domain p).symm x)
          C (u a) (u b) (u c) (u d)‖^2 := by
  change fourContraction (BundleCoordinateGram.gram
    (trivializationAt Domain (TangentSpace I) p) ((chartAt Domain p).symm x))⁻¹ C C=_
  rw [←fourTensor_pairing (trivializationAt Domain (TangentSpace I) p)
    ((chartAt Domain p).map_target hx) u C C]
  simp only [real_inner_self_eq_norm_sq]

theorem four_nonneg {x : Domain} (hx : x∈(chartAt Domain p).target)
    (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) : 0≤fourContraction ((metric p x)⁻¹) C C := by
  rw [four_intrinsic p hx (orthonormalFrame _) C]
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))))
end Metric

section ParentPatch
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p)
local instance tangentCompletePatch (x : M) : CompleteSpace (TangentSpace I x) := tangent_completeSpace x

theorem parent_lower_coefficient_pos : 0<s.densityLower/s.traceBound^4 :=
  div_pos s.densityLower_pos (pow_pos s.traceBound_pos 4)

theorem parent_four_lower {y : Domain} (hy : y∈s.K)
    (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) :
    rawFour C≤s.traceBound^4*fourContraction ((metric p y)⁻¹) C C := by
  have h := four_lower (trivializationAt Domain (TangentSpace I) p)
    ((chartAt Domain p).map_target (s.compact_target hy)) (orthonormalFrame _) C
  rw [←four_intrinsic p (s.compact_target hy)] at h
  change rawFour C≤(s.trace y)^4*fourContraction ((metric p y)⁻¹) C C at h
  have htrace : 0≤s.trace y := FrameTraceComparison.trace_nonneg
    (trivializationAt Domain (TangentSpace I) p) ((chartAt Domain p).symm y)
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ htrace (s.trace_le_bound hy) 4) (four_nonneg p (s.compact_target hy) C))

theorem parent_four_upper {y : Domain} (hy : y∈s.K)
    (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) :
    fourContraction ((metric p y)⁻¹) C C≤s.inverseTraceBound^4*rawFour C := by
  have h := four_upper (trivializationAt Domain (TangentSpace I) p)
    ((chartAt Domain p).map_target (s.compact_target hy)) (orthonormalFrame _) C
  rw [←four_intrinsic p (s.compact_target hy)] at h
  change fourContraction ((metric p y)⁻¹) C C≤(s.inverseTrace y)^4*rawFour C at h
  have htrace : 0≤s.inverseTrace y := FrameTraceComparison.inverseTrace_nonneg
    (trivializationAt Domain (TangentSpace I) p) ((chartAt Domain p).map_target (s.compact_target hy))
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ htrace (s.inverseTrace_le_bound hy) 4) (rawFour_nonneg C))

theorem parent_weighted_bounds {y : Domain} (hy : y∈s.K)
    (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) :
    (s.densityLower/s.traceBound^4)*rawFour C≤
      RiemannianChartVolume.density p y*fourContraction ((metric p y)⁻¹) C C ∧
    RiemannianChartVolume.density p y*fourContraction ((metric p y)⁻¹) C C≤
      (s.densityUpper*s.inverseTraceBound^4)*rawFour C :=
  WeightedQuadraticEnergy.weighted_bounds (pow_pos s.traceBound_pos 4) s.densityLower_pos s.densityUpper_pos
    (four_nonneg p (s.compact_target hy) C) (s.densityLower_le hy) (s.density_le_upper hy)
    (parent_four_lower s hy C) (parent_four_upper s hy C)

variable {Ω : Set Domain} (hΩ : MeasurableSet Ω) (hΩK : Ω⊆s.K)

include s hΩ hΩK in
theorem contraction_aestronglyMeasurable (C : Domain → Fin 4 → Fin 4 → Fin 4 → Fin 4 → V)
    (hC : ∀ n k i j,AEStronglyMeasurable (fun y => C y n k i j) (domainMeasure Ω)) :
    AEStronglyMeasurable (fun y => fourContraction ((metric p y)⁻¹) (C y) (C y)) (domainMeasure Ω) := by
  let g : Domain → Matrix (Fin 4) (Fin 4) ℝ := fun y i j => s.inverseCoefficient i j y
  have hm : AEStronglyMeasurable (fun y => fourContraction (g y) (C y) (C y)) (domainMeasure Ω) := by
    unfold fourContraction threeContraction
    apply Finset.aestronglyMeasurable_fun_sum
    intro n _
    apply Finset.aestronglyMeasurable_fun_sum
    intro m _
    apply (s.inverseCoefficient_measurable n m).aestronglyMeasurable.mul
    apply Finset.aestronglyMeasurable_fun_sum
    intro k _
    apply Finset.aestronglyMeasurable_fun_sum
    intro l _
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    apply Finset.aestronglyMeasurable_fun_sum
    intro a _
    apply Finset.aestronglyMeasurable_fun_sum
    intro j _
    apply Finset.aestronglyMeasurable_fun_sum
    intro b _
    exact (((s.inverseCoefficient_measurable k l).aestronglyMeasurable.mul
      (s.inverseCoefficient_measurable i a).aestronglyMeasurable).mul
      (s.inverseCoefficient_measurable j b).aestronglyMeasurable).mul ((hC n k i j).inner (hC m l a b))
  apply hm.congr
  filter_upwards [ae_restrict_mem hΩ] with y hy
  have hg : g y=(metric p y)⁻¹ := by
    funext i j
    dsimp only [g,IntrinsicMetricPatch.Patch.inverseCoefficient]
    rw [ite_eq_left (s.compact_target (hΩK hy))]
  rw [hg]

/-- Storage keeps the actual node's derivative-vector index innermost. -/
abbrev FourFiber (V : Type*) := PiLp 2 (fun _ : Fin 4 => PiLp 2
  (fun _ : Fin 4 => PiLp 2 (fun _ : Fin 4 => PiLp 2 (fun _ : Fin 4 => V))))
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩

def coefficients (C : FourFiber V) (n k i j : Fin 4) : V := C k i j n

omit [InnerProductSpace ℝ V] in
theorem rawFour_coefficients (C : FourFiber V) : rawFour (coefficients C)=‖C‖^2 := by
  unfold rawFour coefficients
  rw [sum_first_last_four]
  simp only [PiLp.norm_sq_eq_of_L2]

def energyIntegrand (C : Lp (FourFiber V) 2 (domainMeasure Ω)) (y : Domain) : ℝ :=
  RiemannianChartVolume.density p y*fourContraction ((metric p y)⁻¹) (coefficients (C y)) (coefficients (C y))
def energy (C : Lp (FourFiber V) 2 (domainMeasure Ω)) : ℝ := ∫ y,energyIntegrand (p := p) C y ∂domainMeasure Ω

include hΩ hΩK in
theorem energy_integrable_and_bounds (C : Lp (FourFiber V) 2 (domainMeasure Ω)) :
    Integrable (energyIntegrand (p := p) C) (domainMeasure Ω) ∧
      (s.densityLower/s.traceBound^4)*‖C‖^2≤energy (p := p) C ∧
      energy (p := p) C≤(s.densityUpper*s.inverseTraceBound^4)*‖C‖^2 := by
  have hC (n k i j : Fin 4) : AEStronglyMeasurable (fun y => coefficients (C y) n k i j) (domainMeasure Ω) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => V) n).continuous.comp_aestronglyMeasurable
      ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => PiLp 2 (fun _ : Fin 4 => V)) j).continuous.comp_aestronglyMeasurable
        ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => PiLp 2 (fun _ : Fin 4 => PiLp 2 (fun _ : Fin 4 => V))) i).continuous.comp_aestronglyMeasurable
          ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => PiLp 2 (fun _ : Fin 4 => PiLp 2
            (fun _ : Fin 4 => PiLp 2 (fun _ : Fin 4 => V)))) k).continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable C))))
  have hm := (RiemannianChartVolume.density_measurable p).aestronglyMeasurable.mul
    (contraction_aestronglyMeasurable s hΩ hΩK (fun y => coefficients (C y)) hC)
  apply WeightedQuadraticEnergy.integral_bounds (domainMeasure Ω) C (energyIntegrand (p := p) C) hm
    (div_nonneg s.densityLower_pos.le (pow_pos s.traceBound_pos 4).le)
  filter_upwards [ae_restrict_mem hΩ] with y hy
  simpa only [rawFour_coefficients,energyIntegrand] using parent_weighted_bounds s (hΩK hy) (coefficients (C y))

theorem energy_eq_coordinate_integral (C : Lp (FourFiber V) 2 (domainMeasure Ω)) :
    energy (p := p) C=∫ y,fourContraction ((metric p y)⁻¹) (coefficients (C y)) (coefficients (C y))
      ∂RiemannianChartVolume.coordinateMeasure p Ω := by
  simpa only [energy,energyIntegrand,smul_eq_mul] using
    (RiemannianChartVolume.coordinate_integral p Ω
      (fun y => fourContraction ((metric p y)⁻¹) (coefficients (C y)) (coefficients (C y)))).symm

include hΩ hΩK in
theorem coordinate_integrable (C : Lp (FourFiber V) 2 (domainMeasure Ω)) :
    Integrable (fun y => fourContraction ((metric p y)⁻¹) (coefficients (C y)) (coefficients (C y)))
      (RiemannianChartVolume.coordinateMeasure p Ω) := by
  apply (integrable_withDensity_iff_integrable_smul'
    (RiemannianChartVolume.density_measurable p).ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mpr
  apply (energy_integrable_and_bounds s hΩ hΩK C).1.congr
  exact Eventually.of_forall (fun y => by
    simp only [ENNReal.toReal_ofReal (RiemannianChartVolume.density_nonneg p y),smul_eq_mul,energyIntegrand])
end ParentPatch

section ActualNode
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (s : IntrinsicMetricPatch.Patch p) {b : Domain} {r : ℝ}
  (hBU : ball b r⊆s.U) {G : ClosedMatrixGroup rank}
  (P : DiscreteRelativeGenerator.Node G b r) (R : SobolevGroupGauge.Data G b r)
  (B : MatrixConnection rank) (hB : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i))
local notation "μ" => domainMeasure (ball b r)
local notation "N" => NodeIntrinsicCurvatureDerivative.secondMetric s hBU P R B hB
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩

def nodeArray : Lp (FourFiber (MatrixFiber rank)) 2 μ :=
  HilbertArrayLp.assemble μ 2 (fun k : Fin 4 => HilbertArrayLp.assemble μ 2 (fun i : Fin 4 =>
    HilbertArrayLp.assemble μ 2 (fun j : Fin 4 => N i j k)))

theorem nodeArray_ae : ∀ᵐ y ∂μ,∀ n k i j : Fin 4,coefficients (nodeArray s hBU P R B hB y) n k i j=N i j k y n := by
  filter_upwards [HilbertArrayLp.assemble_ae μ 2 (fun k : Fin 4 => HilbertArrayLp.assemble μ 2 (fun i : Fin 4 =>
      HilbertArrayLp.assemble μ 2 (fun j : Fin 4 => N i j k))),
    ae_all_iff.mpr (fun k : Fin 4 => HilbertArrayLp.assemble_ae μ 2 (fun i : Fin 4 =>
      HilbertArrayLp.assemble μ 2 (fun j : Fin 4 => N i j k))),
    ae_all_iff.mpr (fun k : Fin 4 => ae_all_iff.mpr (fun i : Fin 4 =>
      HilbertArrayLp.assemble_ae μ 2 (fun j : Fin 4 => N i j k)))] with y h1 h2 h3
  intro n k i j
  dsimp only [nodeArray,coefficients]
  rw [h1]
  simp only [PiLp.toLp_apply]
  rw [h2 k]
  simp only [PiLp.toLp_apply]
  rw [h3 k i]

theorem norm_nodeArray_sq : ‖nodeArray s hBU P R B hB‖^2=∑ k : Fin 4,∑ i : Fin 4,∑ j : Fin 4,‖N i j k‖^2 := by
  dsimp only [nodeArray]
  simp_rw [HilbertArrayLp.norm_assemble_two_sq]

theorem node_energy_bounds :
    (s.densityLower/s.traceBound^4)*(∑ k : Fin 4,∑ i : Fin 4,∑ j : Fin 4,‖N i j k‖^2)≤
      energy (p := p) (nodeArray s hBU P R B hB) ∧
    energy (p := p) (nodeArray s hBU P R B hB)≤
      (s.densityUpper*s.inverseTraceBound^4)*(∑ k : Fin 4,∑ i : Fin 4,∑ j : Fin 4,‖N i j k‖^2) := by
  have h := (energy_integrable_and_bounds s measurableSet_ball (hBU.trans s.patch_compact) (nodeArray s hBU P R B hB)).2
  rwa [norm_nodeArray_sq s hBU P R B hB] at h

theorem node_energy_eq_actual_integral :
    energy (p := p) (nodeArray s hBU P R B hB)=
      ∫ y,fourContraction ((metric p y)⁻¹) (fun n k i j => N i j k y n) (fun n k i j => N i j k y n)
        ∂RiemannianChartVolume.coordinateMeasure p (ball b r) := by
  rw [energy_eq_coordinate_integral]
  apply integral_congr_ae
  apply (withDensity_absolutelyContinuous _ _).ae_eq
  filter_upwards [nodeArray_ae s hBU P R B hB] with y hy
  have he : coefficients (nodeArray s hBU P R B hB y)=(fun n k i j => N i j k y n) :=
    funext (fun n => funext (fun k => funext (fun i => funext (fun j => hy n k i j))))
  rw [he]

section Source
variable (hImage : R.gauged P.physical=SmoothConnectionGauge.valueLp b r B hB)
local notation "Q" => NodeHigherCovariantCurvatureRegularity.effective P R

def sourceDensity (y : Domain) : ℝ := fourContraction ((metric p y)⁻¹)
  (fun n k i j => NodeIntrinsicCurvatureDerivative.secondSource (p := p) B y i j k n)
  (fun n k i j => NodeIntrinsicCurvatureDerivative.secondSource (p := p) B y i j k n)

include hImage in
theorem node_source_density_ae (hr : 0<r) :
    (fun y => fourContraction ((metric p y)⁻¹) (coefficients (nodeArray s hBU P R B hB y))
      (coefficients (nodeArray s hBU P R B hB y))) =ᵐ[μ] sourceDensity (p := p) B := by
  filter_upwards [nodeArray_ae s hBU P R B hB,
    ae_all_iff.mpr (fun i : Fin 4 => ae_all_iff.mpr (fun j : Fin 4 => ae_all_iff.mpr (fun k : Fin 4 =>
      NodeIntrinsicCurvatureDerivative.secondMetric_source_ae s hBU P R B hB hImage hr i j k))),
    NodeHigherCovariantCurvatureRegularity.effective_orthogonal P R] with y hc hs hQ
  have he : coefficients (nodeArray s hBU P R B hB y)=
      fun n k i j => CoulombNodeRotation.conjugationL (Q y)
        (NodeIntrinsicCurvatureDerivative.secondSource (p := p) B y i j k n) := by
    funext n k i j
    rw [hc n k i j,hs i j k]
    rfl
  rw [he,fourContraction_conjugate _ _ hQ]
  rfl

include s hBU hImage in
theorem source_coordinate_integrable (hr : 0<r) :
    Integrable (sourceDensity (p := p) B) (RiemannianChartVolume.coordinateMeasure p (ball b r)) :=
  (coordinate_integrable s measurableSet_ball (hBU.trans s.patch_compact) (nodeArray s hBU P R B hB)).congr
    ((withDensity_absolutelyContinuous _ _).ae_eq (node_source_density_ae s hBU P R B hB hImage hr))

include hImage in
theorem node_energy_eq_source (hr : 0<r) :
    energy (p := p) (nodeArray s hBU P R B hB)=
      ∫ y,sourceDensity (p := p) B y ∂RiemannianChartVolume.coordinateMeasure p (ball b r) := by
  rw [energy_eq_coordinate_integral]
  exact integral_congr_ae ((withDensity_absolutelyContinuous _ _).ae_eq
    (node_source_density_ae s hBU P R B hB hImage hr))

include hImage in
theorem source_energy_bounds (hr : 0<r) :
    (s.densityLower/s.traceBound^4)*(∑ k : Fin 4,∑ i : Fin 4,∑ j : Fin 4,‖N i j k‖^2)≤
      (∫ y,sourceDensity (p := p) B y ∂RiemannianChartVolume.coordinateMeasure p (ball b r)) ∧
    (∫ y,sourceDensity (p := p) B y ∂RiemannianChartVolume.coordinateMeasure p (ball b r))≤
      (s.densityUpper*s.inverseTraceBound^4)*(∑ k : Fin 4,∑ i : Fin 4,∑ j : Fin 4,‖N i j k‖^2) := by
  rw [←node_energy_eq_source s hBU P R B hB hImage hr]
  exact node_energy_bounds s hBU P R B hB

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M]

include hImage in
theorem source_manifold_integral (hr : 0<r) :
    IntegrableOn (fun x : M => sourceDensity (p := p) B (chartAt Domain p x))
      (MetricPatchSubdomain.patch s isOpen_ball hBU).region (RiemannianVolume.volume (M := M)) ∧
    (∫ x in (MetricPatchSubdomain.patch s isOpen_ball hBU).region,
      sourceDensity (p := p) B (chartAt Domain p x) ∂RiemannianVolume.volume)=
      energy (p := p) (nodeArray s hBU P R B hB) := by
  have h := RiemannianPatchIntegral.realization (MetricPatchSubdomain.patch s isOpen_ball hBU)
    (fun x : M => sourceDensity (p := p) B (chartAt Domain p x)) (sourceDensity (p := p) B)
    (source_coordinate_integrable s hBU P R B hB hImage hr) (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [(chartAt Domain p).right_inv (s.patch_target (hBU hy))])
  exact ⟨h.1,h.2.trans (node_energy_eq_source s hBU P R B hB hImage hr).symm⟩
end Source

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [Nonempty M]

def manifoldDensity (x : M) : ℝ := fourContraction ((metric p (chartAt Domain p x))⁻¹)
  (coefficients (nodeArray s hBU P R B hB (chartAt Domain p x)))
  (coefficients (nodeArray s hBU P R B hB (chartAt Domain p x)))

theorem node_manifold_integral :
    IntegrableOn (manifoldDensity s hBU P R B hB) (MetricPatchSubdomain.patch s isOpen_ball hBU).region
      (RiemannianVolume.volume (M := M)) ∧
    (∫ x in (MetricPatchSubdomain.patch s isOpen_ball hBU).region,manifoldDensity s hBU P R B hB x
      ∂RiemannianVolume.volume)=energy (p := p) (nodeArray s hBU P R B hB) := by
  have hi := coordinate_integrable s measurableSet_ball (hBU.trans s.patch_compact) (nodeArray s hBU P R B hB)
  have h := RiemannianPatchIntegral.realization (MetricPatchSubdomain.patch s isOpen_ball hBU)
    (manifoldDensity s hBU P R B hB)
    (fun y => fourContraction ((metric p y)⁻¹) (coefficients (nodeArray s hBU P R B hB y))
      (coefficients (nodeArray s hBU P R B hB y))) hi (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      dsimp only [manifoldDensity]
      rw [(chartAt Domain p).right_inv (s.patch_target (hBU hy))])
  exact ⟨h.1,h.2.trans (energy_eq_coordinate_integral (p := p) (nodeArray s hBU P R B hB)).symm⟩

theorem node_manifold_integral_bounds :
    (s.densityLower/s.traceBound^4)*(∑ k : Fin 4,∑ i : Fin 4,∑ j : Fin 4,‖N i j k‖^2)≤
      (∫ x in (MetricPatchSubdomain.patch s isOpen_ball hBU).region,manifoldDensity s hBU P R B hB x
        ∂RiemannianVolume.volume) ∧
    (∫ x in (MetricPatchSubdomain.patch s isOpen_ball hBU).region,manifoldDensity s hBU P R B hB x
      ∂RiemannianVolume.volume)≤
      (s.densityUpper*s.inverseTraceBound^4)*(∑ k : Fin 4,∑ i : Fin 4,∑ j : Fin 4,‖N i j k‖^2) := by
  rw [(node_manifold_integral s hBU P R B hB).2]
  exact node_energy_bounds s hBU P R B hB

end ActualNode

end
end YangMillsUniqueness.Geometry.IntrinsicFourTensorEnergy
