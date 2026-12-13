import YangMillsUniqueness.Geometry.MetricCurvatureFlux
import YangMillsUniqueness.Geometry.MetricPatchSubdomain
import YangMillsUniqueness.Spatial.NativeCoefficientOperators
import YangMillsUniqueness.Spatial.SmoothBallMultiplier

/-! Concrete bounded linear native metric contractions. The zero-value
flux divergence is an algebraic contraction of the derivative data,
not an asserted derivative of zero. Actual coefficient representatives
identify both this contraction and the tensor-value flux. -/
namespace YangMillsUniqueness.Geometry.MetricCurvatureLinearContraction
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial WeakCoulombAlignment ManifoldTangentMetric
open NativeCurvatureDualPairing
open scoped Bundle ContDiff Topology ENNReal BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  {p : M} (parent : IntrinsicMetricPatch.Patch p) {b : Domain} {r : ℝ}
  (hBU : ball b r⊆parent.U)
local notation "s" => MetricPatchSubdomain.patch parent isOpen_ball hBU
local notation "μ" => domainMeasure (ball b r)
abbrev Pair := Fin 4×Fin 4

def row (α : Pair) : NativeOne rank b r →L[ℝ] NativeOne rank b r :=
  ∑ l : Fin 4,∑ j : Fin 4,(NativeCoefficientOperators.inject b r l).comp
    ((MetricCurvatureFluxCoefficients.multiply (V := MatrixFiber rank) s α.1 α.2 j l).comp
      (NativeCoefficientOperators.project b r j))

theorem row_eq_assemble (α : Pair) (D : NativeOne rank b r) : row parent hBU α D=
    HilbertArrayLp.assemble μ 2 (fun l : Fin 4 => ∑ j : Fin 4,
      MetricCurvatureFluxCoefficients.multiply s α.1 α.2 j l (NativeCoefficientOperators.project b r j D)) := by
  calc
    _ = ∑ l : Fin 4,NativeCoefficientOperators.inject b r l (∑ j : Fin 4,
        MetricCurvatureFluxCoefficients.multiply s α.1 α.2 j l (NativeCoefficientOperators.project b r j D)) := by
      simp only [row,sum_apply,ContinuousLinearMap.comp_apply]
      exact Finset.sum_congr rfl (fun l _ => (map_sum (NativeCoefficientOperators.inject b r l) _ _).symm)
    _ = _ := (HilbertArrayLp.assemble_eq_sum μ 2 _).symm

theorem row_ae (α : Pair) (D : NativeOne rank b r) : ∀ᵐ x ∂μ,∀ l : Fin 4,
    row parent hBU α D x l=∑ j : Fin 4,MetricCurvatureFluxCoefficients.coefficient p α.1 α.2 j l x • D x j := by
  rw [row_eq_assemble]
  filter_upwards [HilbertArrayLp.assemble_ae μ 2 (fun l : Fin 4 => ∑ j : Fin 4,
      MetricCurvatureFluxCoefficients.multiply s α.1 α.2 j l (NativeCoefficientOperators.project b r j D)),
    ae_all_iff.mpr (fun l : Fin 4 => HilbertArrayLp.lp_sum_ae μ 2 Finset.univ (fun j : Fin 4 =>
      MetricCurvatureFluxCoefficients.multiply s α.1 α.2 j l (NativeCoefficientOperators.project b r j D))),
    ae_all_iff.mpr (fun l : Fin 4 => ae_all_iff.mpr (fun j : Fin 4 =>
      MetricCurvatureFluxCoefficients.multiply_ae s α.1 α.2 j l (NativeCoefficientOperators.project b r j D))),
    ae_all_iff.mpr (fun j : Fin 4 => NativeCoefficientOperators.project_ae b r j D)] with x ha hs hm hp
  rw [ha]
  intro l
  change (∑ j : Fin 4,MetricCurvatureFluxCoefficients.multiply s α.1 α.2 j l (NativeCoefficientOperators.project b r j D)) x=_
  rw [hs l]
  exact Finset.sum_congr rfl (fun j _ => (hm l j).trans
    (congrArg (fun v : MatrixFiber rank => MetricCurvatureFluxCoefficients.coefficient p α.1 α.2 j l x • v) (hp j)))

def contraction (C : Fin 4 → Fin 4 → NativeOne rank b r) : NativeOne rank b r :=
  ∑ α : Pair,row parent hBU α (C α.1 α.2)

theorem contraction_ae (C : Fin 4 → Fin 4 → NativeOne rank b r) : ∀ᵐ x ∂μ,∀ l : Fin 4,
    contraction parent hBU C x l=∑ α : Pair,∑ j : Fin 4,
      MetricCurvatureFluxCoefficients.coefficient p α.1 α.2 j l x • C α.1 α.2 x j := by
  filter_upwards [HilbertArrayLp.lp_sum_ae μ 2 Finset.univ (fun α : Pair => row parent hBU α (C α.1 α.2)),
    ae_all_iff.mpr (fun α : Pair => row_ae parent hBU α (C α.1 α.2))] with x hs hr
  change contraction parent hBU C x=_ at hs
  rw [hs]
  intro l
  have hp : (∑ α : Pair,row parent hBU α (C α.1 α.2) x) l=
      ∑ α : Pair,row parent hBU α (C α.1 α.2) x l :=
    map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) l)
      (fun α : Pair => row parent hBU α (C α.1 α.2) x) Finset.univ
  rw [hp]
  exact Finset.sum_congr rfl (fun α _ => hr α l)

theorem contraction_eq_divergence_zero (C : Fin 4 → Fin 4 → NativeOne rank b r) :
    contraction parent hBU C=MetricCurvatureFlux.divergence s
      (fun _ _ => (0 : Lp (MatrixFiber rank) 2 μ)) C := by
  apply Lp.ext
  filter_upwards [contraction_ae parent hBU C,
    HilbertArrayLp.assemble_ae μ 2 (MetricCurvatureFlux.divergenceComponent s (fun _ _ => (0 : Lp (MatrixFiber rank) 2 μ)) C),
    ae_all_iff.mpr (MetricCurvatureFlux.divergenceComponent_ae s (fun _ _ => (0 : Lp (MatrixFiber rank) 2 μ)) C),
    Lp.coeFn_zero (MatrixFiber rank) 2 μ] with x hc ha hd hz
  change MetricCurvatureFlux.divergence s _ C x=_ at ha
  rw [ha]
  apply PiLp.ext
  intro l
  rw [hc l]
  change _=MetricCurvatureFlux.divergenceComponent s _ C l x
  rw [hd l]
  simp only [hz,Pi.zero_apply,smul_zero,zero_add]
  exact Finset.sum_comm

theorem norm_contraction_le (C : Fin 4 → Fin 4 → NativeOne rank b r) :
    ‖contraction parent hBU C‖≤∑ α : Pair,‖row (rank := rank) parent hBU α‖*‖C α.1 α.2‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum (fun α _ => (row parent hBU α).le_opNorm _))

theorem cutoff_congr {a : Domain} (χ : ContDiffBump a)
    (C D : Fin 4 → Fin 4 → NativeOne rank b r)
    (hCD : ∀ i k,(fun x => χ x • C i k x) =ᵐ[μ] fun x => χ x • D i k x) :
    SmoothBallMultiplier.multiply b r χ χ.continuous (contraction parent hBU C)=
      SmoothBallMultiplier.multiply b r χ χ.continuous (contraction parent hBU D) := by
  apply Lp.ext
  filter_upwards [SmoothBallMultiplier.multiply_ae b r χ χ.continuous (contraction parent hBU C),
    SmoothBallMultiplier.multiply_ae b r χ χ.continuous (contraction parent hBU D),
    contraction_ae parent hBU C,contraction_ae parent hBU D,
    ae_all_iff.mpr (fun i : Fin 4 => ae_all_iff.mpr (hCD i))] with x hC hD hc hd he
  rw [hC,hD]
  apply PiLp.ext
  intro l
  simp only [PiLp.smul_apply]
  rw [hc l,hd l,Finset.smul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [Finset.smul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj := congrArg (fun v : CoefficientFiber rank => v j) (he α.1 α.2)
  simp only [PiLp.smul_apply] at hj
  rw [smul_comm (χ x) _ _,hj,smul_comm _ (χ x)]

def flux (j l : Fin 4) : NativeCurvature rank b r →L[ℝ] Lp (MatrixFiber rank) 2 μ :=
  ∑ α : Pair,(MetricCurvatureFluxCoefficients.multiply s α.1 α.2 j l).comp
    (CurvatureScalarTestForms.tensorCoefficient b r α.1 α.2)

theorem flux_apply (j l : Fin 4) (F : NativeCurvature rank b r) : flux parent hBU j l F=
    MetricCurvatureFlux.flux s (fun i k => CurvatureScalarTestForms.tensorCoefficient b r i k F) j l := by
  unfold flux MetricCurvatureFlux.flux
  simp only [sum_apply, ContinuousLinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro α _
  rfl

theorem flux_ae (j l : Fin 4) (F : NativeCurvature rank b r) : flux parent hBU j l F =ᵐ[μ] fun x =>
    ∑ α : Pair,MetricCurvatureFluxCoefficients.coefficient p α.1 α.2 j l x • F x α.1 α.2 := by
  rw [flux_apply]
  filter_upwards [MetricCurvatureFlux.flux_ae s (fun i k => CurvatureScalarTestForms.tensorCoefficient b r i k F) j l,
    ae_all_iff.mpr (fun i : Fin 4 => ae_all_iff.mpr (fun k : Fin 4 =>
      CurvatureScalarTestForms.tensorCoefficient_ae b r i k F))] with x hf hc
  rw [hf]
  exact Finset.sum_congr rfl (fun α _ => congrArg
    (fun v : MatrixFiber rank => MetricCurvatureFluxCoefficients.coefficient p α.1 α.2 j l x • v) (hc α.1 α.2))

end
end YangMillsUniqueness.Geometry.MetricCurvatureLinearContraction
