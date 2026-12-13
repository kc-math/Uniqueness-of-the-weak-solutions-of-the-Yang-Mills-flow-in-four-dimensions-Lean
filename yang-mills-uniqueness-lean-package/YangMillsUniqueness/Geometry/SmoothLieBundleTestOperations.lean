import YangMillsUniqueness.Geometry.CocycleWeakFlowSetting

/-! Genuine smooth scalar multiplication and finite reconstruction of
smooth Lie bundle tests, with their literal coordinate derivatives. -/
namespace YangMillsUniqueness.Geometry.SmoothLieBundleTestOperations
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

section Tests
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M=>TangentSpace I x)] [CompactSpace M]
  {E : M→Type*} [TopologicalSpace (TotalSpace (MatrixFiber rank) E)]
  [∀ x,NormedAddCommGroup (E x)] [∀ x,NormedSpace ℝ (E x)]
  [FiberBundle (MatrixFiber rank) E] [VectorBundle ℝ (MatrixFiber rank) E]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I]
  (G : ClosedMatrixGroup rank)

omit [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
/-- Equality of genuine tests is equality of their actual bundle one-forms. -/
theorem ext {ψ χ : SmoothLieBundleTest.Test (E := E) G} (h : ψ.oneForm=χ.oneForm) : ψ=χ := by
  cases ψ
  cases χ
  cases h
  rfl

/-- Variable smooth scalar multiplication preserves the actual Lie test class. -/
def smul (φ : M→ℝ) (hφ : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) φ)
    (ψ : SmoothLieBundleTest.Test (E := E) G) : SmoothLieBundleTest.Test (E := E) G where
  oneForm x := φ x • ψ.oneForm x
  smooth := hφ.smul_section ψ.smooth
  lie x v := (AdjointLieFiber.fiber (E := E) G x).smul_mem _ (ψ.lie x v)

omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem smul_oneForm (φ : M→ℝ) (hφ : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) φ)
    (ψ : SmoothLieBundleTest.Test (E := E) G) (x : M) :
    (smul G φ hφ ψ).oneForm x=φ x • ψ.oneForm x := rfl

/-- A finite sum has exactly the finite sum of the genuine sections. -/
def sum {α : Type*} (s : Finset α) (ψ : α→SmoothLieBundleTest.Test (E := E) G) :
    SmoothLieBundleTest.Test (E := E) G where
  oneForm x := ∑ a∈s,(ψ a).oneForm x
  smooth := ContMDiff.sum_section (fun a _=> (ψ a).smooth)
  lie x v := by
    simp only [sum_apply]
    exact (AdjointLieFiber.fiber (E := E) G x).sum_mem (fun a _=> (ψ a).lie x v)

omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem sum_oneForm {α : Type*} (s : Finset α) (ψ : α→SmoothLieBundleTest.Test (E := E) G) (x : M) :
    (sum G s ψ).oneForm x=∑ a∈s,(ψ a).oneForm x := rfl

variable (e : Trivialization (MatrixFiber rank) (π (MatrixFiber rank) E)) [MemTrivializationAtlas e] (p : M)

omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
/-- All chart and principal frame actions remain in the actual coefficient. -/
theorem smul_coefficients (φ : M→ℝ) (hφ : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) φ)
    (ψ : SmoothLieBundleTest.Test (E := E) G) (y : Domain) (n : Fin 4) :
    BundleOneFormCoordinates.coefficients e p (smul G φ hφ ψ).oneForm y n=
      φ ((chartAt Domain p).symm y) • BundleOneFormCoordinates.coefficients e p ψ.oneForm y n := by
  simp only [BundleOneFormCoordinates.coefficients,smul,smul_apply,map_smul]

omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
theorem sum_coefficients {α : Type*} (s : Finset α) (ψ : α→SmoothLieBundleTest.Test (E := E) G)
    (y : Domain) (n : Fin 4) :
    BundleOneFormCoordinates.coefficients e p (sum G s ψ).oneForm y n=
      ∑ a∈s,BundleOneFormCoordinates.coefficients e p (ψ a).oneForm y n := by
  simp only [BundleOneFormCoordinates.coefficients,sum,sum_apply,map_sum]

omit [RiemannianBundle (fun x : M=>TangentSpace I x)] [CompactSpace M] in
private theorem scalar_smooth (φ : M→ℝ) (hφ : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) φ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y=>φ ((chartAt Domain p).symm y)) (chartAt Domain p).target := by
  exact contMDiffOn_iff_contDiffOn.mp (hφ.comp_contMDiffOn contMDiffOn_chart_symm)

/-- The literal ordinary chart derivative has both scalar-product terms. -/
theorem smul_coefficients_fderiv (φ : M→ℝ) (hφ : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) φ)
    (ψ : SmoothLieBundleTest.Test (E := E) G) {y : Domain}
    (hy : y∈SmoothBundleFrame.source e e p) (n : Fin 4) (w : Domain) :
    fderiv ℝ (fun z=>BundleOneFormCoordinates.coefficients e p (smul G φ hφ ψ).oneForm z n) y w=
      φ ((chartAt Domain p).symm y) •
        fderiv ℝ (fun z=>BundleOneFormCoordinates.coefficients e p ψ.oneForm z n) y w+
      fderiv ℝ (fun z=>φ ((chartAt Domain p).symm z)) y w •
        BundleOneFormCoordinates.coefficients e p ψ.oneForm y n := by
  simp_rw [smul_coefficients G e p φ hφ ψ]
  rw [fderiv_fun_smul
    (((scalar_smooth p φ hφ).contDiffAt ((chartAt Domain p).open_target.mem_nhds
      (SmoothBundleFrame.source_target e e p hy))).differentiableAt (by simp))
    (((SmoothLieBundleTest.coordinates_smooth G ψ p e n).contDiffAt
      ((SmoothBundleFrame.source_open e e p).mem_nhds hy)).differentiableAt (by simp))]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply]

/-- Every ordinary derivative of the finite section sum is the actual finite sum. -/
theorem sum_coefficients_fderiv {α : Type*} (s : Finset α)
    (ψ : α→SmoothLieBundleTest.Test (E := E) G) {y : Domain}
    (hy : y∈SmoothBundleFrame.source e e p) (n : Fin 4) (w : Domain) :
    fderiv ℝ (fun z=>BundleOneFormCoordinates.coefficients e p (sum G s ψ).oneForm z n) y w=
      ∑ a∈s,fderiv ℝ (fun z=>BundleOneFormCoordinates.coefficients e p (ψ a).oneForm z n) y w := by
  simp_rw [sum_coefficients G e p s ψ]
  rw [fderiv_fun_sum (fun a _=>
    ((SmoothLieBundleTest.coordinates_smooth G (ψ a) p e n).contDiffAt
      ((SmoothBundleFrame.source_open e e p).mem_nhds hy)).differentiableAt (by simp))]
  exact sum_apply _ _ _

variable [T2Space M]
omit [ContMDiffVectorBundle (⊤ : ℕ∞) (MatrixFiber rank) E I] in
/-- The SAME constructed canonical partition reconstructs every test exactly. -/
theorem partition_reconstruct (ψ : SmoothLieBundleTest.Test (E := E) G) :
    sum G Finset.univ (fun a : CompactBundleCover.indices (rank := rank) (E := E)=>
      smul G (CompactReferenceDerivative.partition (rank := rank) (E := E) a)
        (CompactReferenceDerivative.partition (rank := rank) (E := E) a).contMDiff ψ)=ψ := by
  apply ext G
  funext x
  change (∑ a,CompactReferenceDerivative.partition (rank := rank) (E := E) a x • ψ.oneForm x)=ψ.oneForm x
  rw [← Finset.sum_smul]
  have hsum : (∑ a,CompactReferenceDerivative.partition (rank := rank) (E := E) a x)=1 := by
    simpa only [finsum_eq_sum_of_fintype] using
      (CompactReferenceDerivative.partition (rank := rank) (E := E)).sum_eq_one (mem_univ x)
  rw [hsum,one_smul]

end Tests

section Cocycle
variable {rank : ℕ} {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "Index" => CocycleWeakFlowSetting.Index G c
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := AmbientFiber)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩

omit [T2Space M] in
private theorem two_ext {F H : CocycleIntrinsicTwoFormL2Space.Space G c}
    (h : ∀ i : Index,CocycleIntrinsicTwoFormL2Space.localValue G c i F=
      CocycleIntrinsicTwoFormL2Space.localValue G c i H) : F=H := by
  apply (CocycleIntrinsicTwoFormL2Space.equivalence G c).symm.injective
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact PiLp.ext h

private theorem tensor_sum_apply {α : Type*} (s : Finset α)
    (f : α→HilbertCurvature.TensorFiber rank) (j k : Fin 4) :
    (∑ a∈s,f a) j k=∑ a∈s,f a j k := by
  let L := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4=>MatrixFiber rank) k).comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4=>CoefficientFiber rank) j)
  exact map_sum L f s

/-- Finite linearity for the ACTUAL intrinsic covariant test derivative,
proved from every genuine native formula and native-value injectivity. -/
theorem covariant_sum {α : Type*} [Fintype α]
    (A : CocycleWeakFlowSetting.Connection G c) (ψ : α→CocycleWeakFlowSetting.Test G c) :
    CocycleWeakFlowSetting.covariantTestDerivative G c A (sum G Finset.univ ψ)=
      ∑ a,CocycleWeakFlowSetting.covariantTestDerivative G c A (ψ a) := by
  classical
  apply two_ext G c
  intro i
  rw [map_sum]
  apply Lp.ext
  filter_upwards [CocycleWeakFlowSetting.covariantTestDerivative_formula G c A (sum G Finset.univ ψ) i,
    ae_all_iff.mpr (fun a=>CocycleWeakFlowSetting.covariantTestDerivative_formula G c A (ψ a) i),
    HilbertArrayLp.lp_sum_ae (domainMeasure (patches i).U) 2 Finset.univ
      (fun a=>CocycleIntrinsicTwoFormL2Space.localValue G c i
        (CocycleWeakFlowSetting.covariantTestDerivative G c A (ψ a))),
    ae_restrict_mem (patches i).open_patch.measurableSet] with y hsum hψ hLp hy
  have hyV := BundleFiniteCurvatureConnection.compact_reference_domain i ((patches i).patch_compact hy)
  rw [hLp]
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro k
  rw [hsum j k,tensor_sum_apply]
  simp_rw [sum_coefficients_fderiv G (frames i) (centers i) Finset.univ ψ hyV,
    sum_coefficients G (frames i) (centers i) Finset.univ ψ,hψ]
  simp only [Ring.lie_def,Finset.mul_sum,Finset.sum_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]

/-- The exact scalar Leibniz identity, including BOTH exterior scalar
terms, for the SAME two actual covariant derivative classes. -/
theorem covariant_smul_ae (A : CocycleWeakFlowSetting.Connection G c)
    (φ : M→ℝ) (hφ : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) φ)
    (ψ : CocycleWeakFlowSetting.Test G c) (i : Index) :
    ∀ᵐ y ∂domainMeasure (patches i).U,∀ j k : Fin 4,
      CocycleIntrinsicTwoFormL2Space.localValue G c i
        (CocycleWeakFlowSetting.covariantTestDerivative G c A (smul G φ hφ ψ)) y j k=
      φ ((chartAt Domain (centers i)).symm y) •
        CocycleIntrinsicTwoFormL2Space.localValue G c i
          (CocycleWeakFlowSetting.covariantTestDerivative G c A ψ) y j k+
      fderiv ℝ (fun z=>φ ((chartAt Domain (centers i)).symm z)) y (EuclideanSpace.basisFun (Fin 4) ℝ j) •
        BundleOneFormCoordinates.coefficients (frames i) (centers i) ψ.oneForm y k-
      fderiv ℝ (fun z=>φ ((chartAt Domain (centers i)).symm z)) y (EuclideanSpace.basisFun (Fin 4) ℝ k) •
        BundleOneFormCoordinates.coefficients (frames i) (centers i) ψ.oneForm y j := by
  filter_upwards [CocycleWeakFlowSetting.covariantTestDerivative_formula G c A (smul G φ hφ ψ) i,
    CocycleWeakFlowSetting.covariantTestDerivative_formula G c A ψ i,
    ae_restrict_mem (patches i).open_patch.measurableSet] with y hmul hψ hy
  have hyV := BundleFiniteCurvatureConnection.compact_reference_domain i ((patches i).patch_compact hy)
  intro j k
  rw [hmul j k,hψ j k,
    smul_coefficients_fderiv G (frames i) (centers i) φ hφ ψ hyV,
    smul_coefficients_fderiv G (frames i) (centers i) φ hφ ψ hyV,
    smul_coefficients G (frames i) (centers i) φ hφ ψ,
    smul_coefficients G (frames i) (centers i) φ hφ ψ]
  simp only [Ring.lie_def,Reuse.mul_real_smul,Reuse.real_smul_mul,smul_add,smul_sub]
  abel

/-- The fixed actual canonical partition reconstructs the intrinsic
covariant derivative without any partition derivative error or PDE input. -/
theorem partition_covariant_reconstruct (A : CocycleWeakFlowSetting.Connection G c)
    (ψ : CocycleWeakFlowSetting.Test G c) :
    (∑ a : Index,CocycleWeakFlowSetting.covariantTestDerivative G c A
      (smul G (CompactReferenceDerivative.partition (rank := rank) (E := AmbientFiber) a)
        (CompactReferenceDerivative.partition (rank := rank) (E := AmbientFiber) a).contMDiff ψ))=
      CocycleWeakFlowSetting.covariantTestDerivative G c A ψ := by
  rw [← covariant_sum G c A,partition_reconstruct G ψ]

end Cocycle
end
end YangMillsUniqueness.Geometry.SmoothLieBundleTestOperations
