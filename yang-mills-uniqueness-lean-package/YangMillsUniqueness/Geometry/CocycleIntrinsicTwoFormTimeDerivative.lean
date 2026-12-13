import YangMillsUniqueness.Geometry.CocycleIntrinsicTwoFormL2Space
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Actual native derivatives determine the strong derivative in the SAME
complete intrinsic two-form Hilbert space, retaining its metric/volume
renorming and all finite-atlas compatibility constraints. -/
namespace YangMillsUniqueness.Geometry.CocycleIntrinsicTwoFormTimeDerivative
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞)≤2) := ⟨by norm_num⟩

private theorem subtype_derivative {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : Submodule ℝ H) {f : ℝ→P} {v : P} {t : ℝ}
    (h : HasDerivAt (fun τ=>(f τ).val) v.val t) : HasDerivAt f v t := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff] at h ⊢
  exact h

private theorem piLp_derivative {J : Type*} [Fintype J] (H : J→Type*)
    [∀ i,NormedAddCommGroup (H i)] [∀ i,NormedSpace ℝ (H i)]
    {f : ℝ→PiLp 2 H} {v : PiLp 2 H} {t : ℝ}
    (h : ∀ i,HasDerivAt (fun τ=>f τ i) (v i) t) : HasDerivAt f v t :=
  (PiLp.continuousLinearEquiv 2 ℝ H).symm.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr h)

private theorem derivative_of_equiv_inverse {H K : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]
    (e : H≃L[ℝ]K) {f : ℝ→K} {v : K} {t : ℝ}
    (h : HasDerivAt (fun τ=>e.symm (f τ)) (e.symm v) t) : HasDerivAt f v t := by
  have hd := e.hasFDerivAt.comp_hasDerivAt t h
  change HasDerivAt (fun τ=>e (e.symm (f τ))) (e (e.symm v)) t at hd
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hd

private theorem derivative_nested_equiv {H K : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]
    (P₀ : Submodule ℝ H) (P₁ : Submodule ℝ P₀) (P₂ : Submodule ℝ P₁)
    (e : P₂≃L[ℝ]K) {f : ℝ→K} {v : K} {t : ℝ}
    (h : HasDerivAt (fun τ=>(e.symm (f τ)).val.val.val) (e.symm v).val.val.val t) : HasDerivAt f v t := by
  apply derivative_of_equiv_inverse e
  apply subtype_derivative P₂
  apply subtype_derivative P₁
  exact subtype_derivative P₀ h

variable {rank : ℕ} {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c
local notation "Index" => CocycleIntrinsicTwoFormL2Space.Index G c
local notation "Space" => CocycleIntrinsicTwoFormL2Space.Space G c
local notation "centers" => CompactBundleCover.centers (rank := rank) (E := AmbientFiber)
local notation "frames" => CompactBundleCover.frames (rank := rank) (E := AmbientFiber)
local notation "patches" => CompactBundleCover.patches (rank := rank) (E := AmbientFiber)

private abbrev Native (i : CocycleIntrinsicTwoFormL2Space.Index G c) : Type _ :=
  Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (patches i).U)
local instance : ∀ i : Index,SeminormedAddCommGroup (Native G c i) := fun _=>inferInstance
local instance : SeminormedAddCommGroup (PiLp 2 (Native G c)) := PiLp.seminormedAddCommGroup 2 (Native G c)
/-- Genuine native strong L2 derivatives yield the actual intrinsic
strong derivative. Compatibility and metric identification are not premises. -/
theorem hasDerivAt_of_native {f : ℝ→CocycleIntrinsicTwoFormL2Space.Space G c}
    {v : CocycleIntrinsicTwoFormL2Space.Space G c} {t : ℝ}
    (h : ∀ i : Index,HasDerivAt (fun τ=>CocycleIntrinsicTwoFormL2Space.localValue G c i (f τ))
      (CocycleIntrinsicTwoFormL2Space.localValue G c i v) t) : HasDerivAt f v t := by
  apply derivative_nested_equiv (BundleAtlasL2TensorSpace.compatible centers patches frames)
    (BundleAtlasL2TensorSpace.skew centers patches frames) (PrincipalLieL2TwoFormAtlas.space (E := AmbientFiber) G)
    (CocycleIntrinsicTwoFormL2Space.equivalence G c)
  exact piLp_derivative (fun i : Index=>Lp (HilbertCurvature.TensorFiber rank) 2 (domainMeasure (patches i).U)) h

end
end YangMillsUniqueness.Geometry.CocycleIntrinsicTwoFormTimeDerivative
