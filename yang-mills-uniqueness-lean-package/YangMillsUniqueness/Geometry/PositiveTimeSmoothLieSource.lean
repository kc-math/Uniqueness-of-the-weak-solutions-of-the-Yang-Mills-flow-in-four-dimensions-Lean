import YangMillsUniqueness.Geometry.GlobalSmoothSourceLocalization

/-! A genuine jointly smooth global Lie-valued Hom field on the open
positive-time interval gives the SAME Test-valued source there. Its
extension outside that interval imposes no endpoint smoothness. -/
namespace YangMillsUniqueness.Geometry.PositiveTimeSmoothLieSource
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M=>TangentSpace I x)] [CompactSpace M]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
local notation "AmbientFiber" => CocycleCanonicalFrames.Ambient G c

/-- Actual global Hom-bundle spacetime regularity, before packaging a
spatial slice as a smooth Lie-valued test. -/
def JointField (A : ℝ→∀ x : M,TangentSpace I x→L[ℝ] AmbientFiber x) (J : Set ℝ) : Prop :=
  ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
    (I.prod (modelWithCornersSelf ℝ (Domain→L[ℝ] MatrixFiber rank))) (⊤ : ℕ∞)
    (fun z : ℝ×M=>(⟨z.2,A z.1 z.2⟩ : TotalSpace (Domain→L[ℝ] MatrixFiber rank)
      (fun x=>TangentSpace I x→L[ℝ] AmbientFiber x))) (J×ˢ(univ : Set M))

variable (A : ℝ→∀ x : M,TangentSpace I x→L[ℝ] CocycleCanonicalFrames.Ambient G c x)
  (J : Set ℝ) (hA : JointField G c A J)
  (hLie : ∀ t∈J,∀ x : M,∀ v : TangentSpace I x,A t x v∈AdjointLieFiber.fiber G x)

omit [RiemannianBundle (fun x : M=>TangentSpace I x)] [CompactSpace M] in
include hA in
theorem slice_smooth {t : ℝ} (ht : t∈J) :
    ContMDiff I (I.prod (modelWithCornersSelf ℝ (Domain→L[ℝ] MatrixFiber rank))) (⊤ : ℕ∞)
      (fun x=>(⟨x,A t x⟩ : TotalSpace (Domain→L[ℝ] MatrixFiber rank)
        (fun x=>TangentSpace I x→L[ℝ] AmbientFiber x))) := by
  have hc : ContMDiff I ((modelWithCornersSelf ℝ ℝ).prod I) (⊤ : ℕ∞)
      (fun x : M=>(t,x)) := contMDiff_const.prodMk contMDiff_id
  exact contMDiffOn_univ.mp (hA.comp hc.contMDiffOn (fun x _=>⟨ht,mem_univ x⟩))

/-- Zero extension is only a choice of representatives outside J; the
source is required to be jointly smooth on J alone. -/
def source (t : ℝ) : CocycleWeakFlowSetting.Test G c := by
  classical
  exact if ht : t∈J then
    ⟨A t,slice_smooth G c A J hA ht,hLie t ht⟩
  else SmoothLieBundleTest.zero G

theorem source_value {t : ℝ} (ht : t∈J) :
    (source G c A J hA hLie t).oneForm=A t := by
  simp only [source,dite_eq_left ht]

theorem source_zero {t : ℝ} (ht : t∉J) :
    source G c A J hA hLie t=SmoothLieBundleTest.zero G := by
  simp only [source,dite_eq_right ht]

/-- The SAME actual global Hom field supplies precisely the existing
Joint property, without a new local smooth-image hypothesis. -/
theorem source_joint :
    GlobalSmoothSourceLocalization.Joint G c (source G c A J hA hLie) J := by
  apply hA.congr
  rintro ⟨t,x⟩ ht
  change (⟨x,(source G c A J hA hLie t).oneForm x⟩ :
    TotalSpace (Domain→L[ℝ] MatrixFiber rank) (fun x=>TangentSpace I x→L[ℝ] AmbientFiber x))=⟨x,A t x⟩
  rw [source_value G c A J hA hLie ht.1]

end
end YangMillsUniqueness.Geometry.PositiveTimeSmoothLieSource
