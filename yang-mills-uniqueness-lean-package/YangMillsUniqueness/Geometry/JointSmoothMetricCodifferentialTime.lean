import YangMillsUniqueness.Geometry.JointSmoothCurvatureTimeVariation

/-! Literal time variation of the full metric codifferential of curvature.
The optional velocity equation retains the actual smooth-source Yang--Mills
equation as an explicit premise; no original weak-source realization is claimed. -/
namespace YangMillsUniqueness.Geometry.JointSmoothMetricCodifferentialTime
noncomputable section
open CoordinateCurvature CoordinateCovariant CoordinateGauge Set Filter
open JointSmoothCurvatureTimeVariation
open scoped ContDiff Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ}

/-- The negative inverse-metric trace of the full covariant two-tensor
derivative, including both curvature-slot Christoffel corrections. -/
def codifferential (g : MetricChristoffelCurvature.MetricField)
    (a : MatrixConnection rank) (F : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank)
    (x : EuclideanFour) (j : Fin 4) : MatrixFiber rank :=
  -∑ i : Fin 4,∑ k : Fin 4,(g x)⁻¹ i k • tensorDerivative g a F x i k j

def curvatureCodifferential (g : MetricChristoffelCurvature.MetricField)
    (a : MatrixConnection rank) (x : EuclideanFour) (j : Fin 4) : MatrixFiber rank :=
  -∑ i : Fin 4,∑ k : Fin 4,(g x)⁻¹ i k •
    MetricChristoffelCurvature.derivativeCurvature g a x i k j

theorem curvatureCodifferential_eq (g : MetricChristoffelCurvature.MetricField)
    (a : MatrixConnection rank) (x : EuclideanFour) (j : Fin 4) :
    curvatureCodifferential g a x j=
      codifferential g a (fun y k l => curvature a y k l) x j := rfl

theorem codifferential_explicit (g : MetricChristoffelCurvature.MetricField)
    (a : MatrixConnection rank) (F : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank)
    (x : EuclideanFour) (j : Fin 4) :
    codifferential g a F x j=
      -∑ i : Fin 4,∑ k : Fin 4,(g x)⁻¹ i k •
        (derivative a (fun y => F y k j) x i-
          (∑ l : Fin 4,MetricChristoffelCurvature.christoffel g x l i k • F x l j)-
          ∑ l : Fin 4,MetricChristoffelCurvature.christoffel g x l i j • F x k l) := rfl

/-- The actual curvature reaction in the linearized negative gradient flow. -/
def reaction (g : MetricChristoffelCurvature.MetricField) (P : MatrixConnection rank)
    (F : EuclideanFour → Fin 4 → Fin 4 → MatrixFiber rank)
    (x : EuclideanFour) (j : Fin 4) : MatrixFiber rank :=
  ∑ i : Fin 4,∑ k : Fin 4,(g x)⁻¹ i k • ⁅P x i,F x k j⁆

section Local
variable (A : ℝ → MatrixConnection rank) {U : Set SpaceTime} (hU : IsOpen U)
  (hA : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun z : SpaceTime => A z.1 z.2 i) U)
  (g : MetricChristoffelCurvature.MetricField)

include hU hA in
theorem curvatureCodifferential_hasDerivAt_on {t : ℝ} {x : EuclideanFour}
    (hz : (t,x)∈U) (j : Fin 4) :
    HasDerivAt (fun τ => curvatureCodifferential g (A τ) x j)
      (codifferential g (A t) (fun y k l => curvatureVelocity A t y k l) x j-
        reaction g (velocity A t) (fun y k l => curvature (A t) y k l) x j) t := by
  have h : HasDerivAt
      (fun τ => ∑ i : Fin 4,∑ k : Fin 4,(g x)⁻¹ i k •
        MetricChristoffelCurvature.derivativeCurvature g (A τ) x i k j)
      (∑ i : Fin 4,∑ k : Fin 4,(g x)⁻¹ i k •
        (tensorDerivative g (A t) (fun y a b => curvatureVelocity A t y a b) x i k j+
          ⁅velocity A t x i,curvature (A t) x k j⁆)) t :=
    HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun k _ =>
      HasDerivAt.fun_const_smul _ (intrinsic_hasDerivAt_on A hU hA g hz i k j)))
  convert h.neg using 1
  · funext τ
    rfl
  · simp only [codifferential,reaction,smul_add,Finset.sum_add_distrib]
    abel

include hU hA in
theorem curvatureCodifferential_deriv_on {t : ℝ} {x : EuclideanFour}
    (hz : (t,x)∈U) (j : Fin 4) :
    deriv (fun τ => curvatureCodifferential g (A τ) x j) t=
      codifferential g (A t) (fun y k l => curvatureVelocity A t y k l) x j-
        reaction g (velocity A t) (fun y k l => curvature (A t) y k l) x j :=
  (curvatureCodifferential_hasDerivAt_on A hU hA g hz j).deriv

include hU hA in
theorem joint_curvatureCodifferential_on {W : Set EuclideanFour}
    (hInv : ∀ i k,ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (g x)⁻¹ i k) W)
    (hΓ : ∀ l a b,ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => MetricChristoffelCurvature.christoffel g x l a b) W)
    (hUW : ∀ z∈U,z.2∈W) (j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : SpaceTime =>
      curvatureCodifferential g (A z.1) z.2 j) U := by
  apply ContDiffOn.neg
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro k _
  exact ((hInv i k).comp contDiff_snd.contDiffOn hUW).smul
    (joint_intrinsic_on A hU hA g hΓ hUW i k j)

/-- This premise is the actual classical source equation on the open region.
It is not supplied by per-time smooth representatives alone. -/
def SourceYangMills : Prop :=
  ∀ z∈U,∀ j : Fin 4,velocity A z.1 z.2 j= -curvatureCodifferential g (A z.1) z.2 j

include hU hA in
theorem velocity_hasDerivAt_of_source_yangMills
    (hYM : SourceYangMills A (U := U) g) {t : ℝ} {x : EuclideanFour}
    (hz : (t,x)∈U) (j : Fin 4) :
    HasDerivAt (fun τ => velocity A τ x j)
      (-codifferential g (A t) (fun y k l => curvatureVelocity A t y k l) x j+
        reaction g (velocity A t) (fun y k l => curvature (A t) y k l) x j) t := by
  have he : (fun τ => velocity A τ x j) =ᶠ[𝓝 t]
      fun τ => -curvatureCodifferential g (A τ) x j := by
    have hmem : ∀ᶠ τ in 𝓝 t,(τ,x)∈U :=
      ((continuous_id.prodMk continuous_const).tendsto t) (hU.mem_nhds hz)
    filter_upwards [hmem] with τ hτ
    exact hYM (τ,x) hτ j
  have h := (curvatureCodifferential_hasDerivAt_on A hU hA g hz j).neg
  convert h.congr_of_eventuallyEq he using 1
  abel

include hU hA in
theorem velocity_deriv_of_source_yangMills
    (hYM : SourceYangMills A (U := U) g) {t : ℝ} {x : EuclideanFour}
    (hz : (t,x)∈U) (j : Fin 4) :
    deriv (fun τ => velocity A τ x j) t=
      -codifferential g (A t) (fun y k l => curvatureVelocity A t y k l) x j+
        reaction g (velocity A t) (fun y k l => curvature (A t) y k l) x j :=
  (velocity_hasDerivAt_of_source_yangMills A hU hA g hYM hz j).deriv

end Local

section Manifold
open Bundle Manifold ManifoldTangentMetric
open scoped Bundle
variable {M : Type*} [TopologicalSpace M] [ChartedSpace EuclideanFour M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)]
  (p : M) (A : ℝ → MatrixConnection rank) {U : Set SpaceTime} (hU : IsOpen U)
  (hA : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun z : SpaceTime => A z.1 z.2 i) U)

include hU hA in
theorem actual_joint_curvatureCodifferential_on
    (hUtarget : ∀ z∈U,z.2∈(chartAt EuclideanFour p).target) (j : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : SpaceTime =>
      curvatureCodifferential (metric p) (A z.1) z.2 j) U :=
  joint_curvatureCodifferential_on A hU hA (metric p)
    (SmoothMetricFluxCoefficients.inverse_smooth (metric p) (metric_smooth_entry p)
      (fun _x hx => (metric_posDef p hx).det_pos.ne'))
    (fun l a b => NodeIntrinsicCurvatureDerivative.gamma_smooth (p := p) l a b) hUtarget j

end Manifold
end
end YangMillsUniqueness.Geometry.JointSmoothMetricCodifferentialTime
