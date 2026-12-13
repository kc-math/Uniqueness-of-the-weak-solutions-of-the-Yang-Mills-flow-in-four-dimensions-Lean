import YangMillsUniqueness.Geometry.MetricOneFormCompactGreen
import YangMillsUniqueness.Geometry.ManifoldIntrinsicEnergy
import YangMillsUniqueness.Geometry.MetricPatchSubdomain

/-! Genuine intrinsic Young control of the compact rough-trace annular term. -/
namespace YangMillsUniqueness.Geometry.MetricOneFormAnnularYoung
noncomputable section
open CoordinateCurvature CoordinateCovariant CoordinateGauge Set Filter MeasureTheory
open MetricCurvatureNoether MetricCodifferentialFluxIdentity MetricOneFormWeitzenbock
open JointSmoothCurvatureTimeVariation JointSmoothMetricCodifferentialTime
open Spatial WeakCoulombAlignment
open scoped ContDiff Topology BigOperators Matrix
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ}

/-- One genuine cometric contraction, before multiplying the volume density. -/
def onePair (H : Mat) (P Q : Fin 4 → MatrixFiber rank) : ℝ :=
  ∑ i : Fin 4,∑ j : Fin 4,H i j*inner ℝ (P i) (Q j)

/-- The ordered full two-tensor pairing, without a two-form factor 1/2. -/
def tensorPair (H : Mat) (S T : Fin 4 → Fin 4 → MatrixFiber rank) : ℝ :=
  ∑ n : Fin 4,∑ m : Fin 4,H n m*onePair H (S n) (T m)

theorem onePair_symm (H : Mat) (hH : ∀ i j,H i j=H j i)
    (P Q : Fin 4 → MatrixFiber rank) : onePair H P Q=onePair H Q P := by
  unfold onePair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hH j i,real_inner_comm]

theorem tensorPair_symm (H : Mat) (hH : ∀ i j,H i j=H j i)
    (S T : Fin 4 → Fin 4 → MatrixFiber rank) : tensorPair H S T=tensorPair H T S := by
  unfold tensorPair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  rw [hH m n,onePair_symm H hH]

theorem tensorPair_add_left (H : Mat) (S T U : Fin 4 → Fin 4 → MatrixFiber rank) :
    tensorPair H (fun n i => S n i+T n i) U=tensorPair H S U+tensorPair H T U := by
  simp only [tensorPair,onePair,inner_add_left,mul_add,Finset.sum_add_distrib]

theorem tensorPair_add_right (H : Mat) (S T U : Fin 4 → Fin 4 → MatrixFiber rank) :
    tensorPair H S (fun n i => T n i+U n i)=tensorPair H S T+tensorPair H S U := by
  simp only [tensorPair,onePair,inner_add_right,mul_add,Finset.sum_add_distrib]

theorem onePair_smul_left (H : Mat) (P Q : Fin 4 → MatrixFiber rank) (a : ℝ) :
    onePair H (fun i => a • P i) Q=a*onePair H P Q := by
  simp only [onePair,real_inner_smul_left,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem onePair_smul_right (H : Mat) (P Q : Fin 4 → MatrixFiber rank) (a : ℝ) :
    onePair H P (fun i => a • Q i)=a*onePair H P Q := by
  simp only [onePair,real_inner_smul_right,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem tensorPair_smul_left (H : Mat) (S T : Fin 4 → Fin 4 → MatrixFiber rank) (a : ℝ) :
    tensorPair H (fun n i => a • S n i) T=a*tensorPair H S T := by
  simp only [tensorPair,onePair_smul_left,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem tensorPair_smul_right (H : Mat) (S T : Fin 4 → Fin 4 → MatrixFiber rank) (a : ℝ) :
    tensorPair H S (fun n i => a • T n i)=a*tensorPair H S T := by
  simp only [tensorPair,onePair_smul_right,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem tensorPair_quadratic (H : Mat) (hH : ∀ i j,H i j=H j i)
    (S T : Fin 4 → Fin 4 → MatrixFiber rank) (a b : ℝ) :
    tensorPair H (fun n i => a • S n i+b • T n i) (fun n i => a • S n i+b • T n i)=
      a^2*tensorPair H S S+2*a*b*tensorPair H S T+b^2*tensorPair H T T := by
  rw [tensorPair_add_left,tensorPair_add_right,tensorPair_add_right]
  simp_rw [tensorPair_smul_left,tensorPair_smul_right,tensorPair_symm H hH T S]
  ring

/-- The rank-one two-tensor norm factors into the actual two one-form norms. -/
theorem tensorPair_rankOne (H : Mat) (d : Fin 4 → ℝ) (P : Fin 4 → MatrixFiber rank) :
    tensorPair H (fun n i => d n • P i) (fun n i => d n • P i)=
      (∑ n : Fin 4,∑ m : Fin 4,H n m*(d n*d m))*onePair H P P := by
  simp only [tensorPair,onePair_smul_left,onePair_smul_right,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  ring

section Manifold
open Bundle Manifold ManifoldTangentMetric
open scoped Bundle
variable {M : Type*} [TopologicalSpace M] [ChartedSpace EuclideanFour M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  (p : M)

theorem tensorPair_eq_normSq (S : Fin 4 → Fin 4 → MatrixFiber rank) (x : EuclideanFour) :
    tensorPair ((metric p x)⁻¹) S S=ManifoldIntrinsicEnergy.tensorNormSq p x S := by
  simp only [tensorPair,onePair,ManifoldIntrinsicEnergy.tensorNormSq,Finset.mul_sum,mul_assoc]

theorem tensorPair_nonneg (S : Fin 4 → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target) : 0≤tensorPair ((metric p x)⁻¹) S S := by
  rw [tensorPair_eq_normSq p S x]
  exact ManifoldIntrinsicEnergy.tensor_nonneg p hx S

/-- Actual full cometric positivity implies Young's inequality; no
Cauchy/Young or desired annular identity is supplied as a contract. -/
theorem intrinsic_young (S T : Fin 4 → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target) {ε : ℝ} (hε : 0<ε) (φ : ℝ) :
    |2*φ*tensorPair ((metric p x)⁻¹) T S|≤
      ε*φ^2*tensorPair ((metric p x)⁻¹) S S+ε⁻¹*tensorPair ((metric p x)⁻¹) T T := by
  have hH := MetricOneFormFluxCoefficients.inverse_symmetric p hx
  have hne : ε≠0 := ne_of_gt hε
  have hp := mul_nonneg (inv_nonneg.mpr hε.le)
    (tensorPair_nonneg p (fun n i => (ε*φ) • S n i+(1 : ℝ) • T n i) hx)
  have hn := mul_nonneg (inv_nonneg.mpr hε.le)
    (tensorPair_nonneg p (fun n i => (ε*φ) • S n i+(-1 : ℝ) • T n i) hx)
  rw [tensorPair_quadratic _ hH] at hp hn
  have heplus : ε⁻¹*((ε*φ)^2*tensorPair ((metric p x)⁻¹) S S+
      2*(ε*φ)*1*tensorPair ((metric p x)⁻¹) S T+1^2*tensorPair ((metric p x)⁻¹) T T)=
      ε*φ^2*tensorPair ((metric p x)⁻¹) S S+
        2*φ*tensorPair ((metric p x)⁻¹) T S+ε⁻¹*tensorPair ((metric p x)⁻¹) T T := by
    rw [tensorPair_symm _ hH S T]
    field_simp
  have heminus : ε⁻¹*((ε*φ)^2*tensorPair ((metric p x)⁻¹) S S+
      2*(ε*φ)*(-1)*tensorPair ((metric p x)⁻¹) S T+(-1)^2*tensorPair ((metric p x)⁻¹) T T)=
      ε*φ^2*tensorPair ((metric p x)⁻¹) S S-
        2*φ*tensorPair ((metric p x)⁻¹) T S+ε⁻¹*tensorPair ((metric p x)⁻¹) T T := by
    rw [tensorPair_symm _ hH S T]
    field_simp
    ring
  rw [heplus] at hp
  rw [heminus] at hn
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Actual squared cometric norm of the scalar cutoff differential. -/
def scalarGradientNormSq (φ : EuclideanFour → ℝ) (x : EuclideanFour) : ℝ :=
  ∑ n : Fin 4,∑ m : Fin 4,(metric p x)⁻¹ n m*(testDerivative φ x n*testDerivative φ x m)

/-- The explicit annular cost; the actual cutoff derivative is retained. -/
def annularError (φ : EuclideanFour → ℝ) (P : EuclideanFour → Fin 4 → MatrixFiber rank)
    (x : EuclideanFour) : ℝ :=
  ChartMetricGram.density (metric p) x*scalarGradientNormSq p φ x*onePair ((metric p x)⁻¹) (P x) (P x)

theorem annularError_eq_rankOne (φ : EuclideanFour → ℝ)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) (x : EuclideanFour) :
    annularError p φ P x=ChartMetricGram.density (metric p) x*
      tensorPair ((metric p x)⁻¹) (fun n i => testDerivative φ x n • P x i)
        (fun n i => testDerivative φ x n • P x i) := by
  rw [tensorPair_rankOne]
  dsimp only [annularError,scalarGradientNormSq]
  ring

theorem annularError_nonneg (φ : EuclideanFour → ℝ)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target) : 0≤annularError p φ P x := by
  rw [annularError_eq_rankOne]
  exact mul_nonneg (ChartMetricGram.density_nonneg _ _) (tensorPair_nonneg p _ hx)

theorem annularDensity_eq_pair (A : MatrixConnection rank) (φ : EuclideanFour → ℝ)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target) :
    MetricOneFormCompactGreen.annularDensity p A φ P x=
      (2*φ x*ChartMetricGram.density (metric p) x)*
        tensorPair ((metric p x)⁻¹) (fun n i => testDerivative φ x n • P x i)
          (fun n i => oneDerivative (metric p) A P x n i) := by
  simp only [MetricOneFormCompactGreen.annularDensity,metricFluxTensor,inner_sum,
    real_inner_smul_right,tensorPair,onePair,real_inner_smul_left,Finset.mul_sum,
    MetricCurvatureFluxCoefficients.coefficient]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [MetricOneFormFluxCoefficients.inverse_symmetric p hx m n,
    MetricOneFormFluxCoefficients.inverse_symmetric p hx j i]
  ring

/-- Universal intrinsic Young bound, with no fixed-frame connection
smallness, no skewness of the gradient tensor and no cutoff derivative bound. -/
theorem annularDensity_abs_le (A : MatrixConnection rank) (φ : EuclideanFour → ℝ)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) {x : EuclideanFour}
    (hx : x∈(chartAt EuclideanFour p).target) {ε : ℝ} (hε : 0<ε) :
    |MetricOneFormCompactGreen.annularDensity p A φ P x|≤
      ε*(φ x^2*MetricOneFormCompactGreen.gradientDensity p A P x)+ε⁻¹*annularError p φ P x := by
  have hy := intrinsic_young p (fun n i => oneDerivative (metric p) A P x n i)
    (fun n i => testDerivative φ x n • P x i) hx hε (φ x)
  have hρ := ChartMetricGram.density_nonneg (metric p) x
  calc
    _ = ChartMetricGram.density (metric p) x*
        |2*φ x*tensorPair ((metric p x)⁻¹) (fun n i => testDerivative φ x n • P x i)
          (fun n i => oneDerivative (metric p) A P x n i)| := by
      rw [annularDensity_eq_pair p A φ P hx]
      rw [show (2*φ x*ChartMetricGram.density (metric p) x)*
          tensorPair ((metric p x)⁻¹) (fun n i => testDerivative φ x n • P x i)
            (fun n i => oneDerivative (metric p) A P x n i)=
          ChartMetricGram.density (metric p) x*(2*φ x*
            tensorPair ((metric p x)⁻¹) (fun n i => testDerivative φ x n • P x i)
              (fun n i => oneDerivative (metric p) A P x n i)) by ring,
        abs_mul,abs_of_nonneg hρ]
    _ ≤ _ := mul_le_mul_of_nonneg_left hy hρ
    _ = _ := by
      rw [MetricOneFormCompactGreen.gradientDensity_eq_normSq p A P hx,
        annularError_eq_rankOne,tensorPair_eq_normSq]
      ring

theorem scalarGradientNormSq_eq_oneNorm (φ : EuclideanFour → ℝ) (x : EuclideanFour) :
    scalarGradientNormSq p φ x=ManifoldIntrinsicEnergy.oneNormSq p x (fun n => testDerivative φ x n) := by
  simp only [scalarGradientNormSq,ManifoldIntrinsicEnergy.oneNormSq,RCLike.inner_apply,conj_trivial]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem onePair_eq_oneNorm (P : Fin 4 → MatrixFiber rank) (x : EuclideanFour) :
    onePair ((metric p x)⁻¹) P P=ManifoldIntrinsicEnergy.oneNormSq p x P := rfl

theorem annularError_eq_intrinsic (φ : EuclideanFour → ℝ)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) (x : EuclideanFour) :
    annularError p φ P x=ChartMetricGram.density (metric p) x*
      ManifoldIntrinsicEnergy.oneNormSq p x (fun n => testDerivative φ x n)*
        ManifoldIntrinsicEnergy.oneNormSq p x (P x) := by
  rw [annularError,scalarGradientNormSq_eq_oneNorm,onePair_eq_oneNorm]

/-- A fully explicit coordinate error with the actual cutoff gradient. -/
def coordinateError (φ : EuclideanFour → ℝ) (P : EuclideanFour → Fin 4 → MatrixFiber rank)
    (x : EuclideanFour) : ℝ :=
  (∑ n : Fin 4,(testDerivative φ x n)^2)*(∑ i : Fin 4,‖P x i‖^2)

omit [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I (⊤ : ℕ∞) M] in
theorem coordinateError_nonneg (φ : EuclideanFour → ℝ)
    (P : EuclideanFour → Fin 4 → MatrixFiber rank) (x : EuclideanFour) : 0≤coordinateError φ P x := by
  exact mul_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

section Smooth
variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)]
  {U : Set EuclideanFour} (hU : IsOpen U) (hTarget : U⊆(chartAt EuclideanFour p).target)
  (φ : EuclideanFour → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
  (P : EuclideanFour → Fin 4 → MatrixFiber rank)
  (hP : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => P y i) U)
  (hφs : HasCompactSupport φ) (hφU : tsupport φ⊆U)

include hTarget hφ in
theorem scalarGradientNormSq_smoothOn : ContDiffOn ℝ (⊤ : ℕ∞) (scalarGradientNormSq p φ) U := by
  have hd (n : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun y => testDerivative φ y n) :=
    (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  exact ContDiffOn.sum (fun n _ => ContDiffOn.sum (fun m _ =>
    ((SmoothMetricFluxCoefficients.inverse_smooth (metric p) (metric_smooth_entry p)
      (fun _ hx => (metric_posDef p hx).det_pos.ne') n m).mono hTarget).mul
      ((hd n).contDiffOn.mul (hd m).contDiffOn)))

include hTarget hφ hP in
theorem annularError_smoothOn : ContDiffOn ℝ (⊤ : ℕ∞) (annularError p φ P) U := by
  have hp : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => onePair ((metric p x)⁻¹) (P x) (P x)) U :=
    ContDiffOn.sum (fun i _ => ContDiffOn.sum (fun j _ =>
      ((SmoothMetricFluxCoefficients.inverse_smooth (metric p) (metric_smooth_entry p)
        (fun _ hx => (metric_posDef p hx).det_pos.ne') i j).mono hTarget).mul
        ((hP i).inner ℝ (hP j))))
  exact (((SmoothMetricFluxCoefficients.density_smooth p).mono hTarget).mul
    (scalarGradientNormSq_smoothOn p hTarget φ hφ)).mul hp

include hU hTarget hφ hP hφs hφU in
theorem annularError_smooth_compact : ContDiff ℝ (⊤ : ℕ∞) (annularError p φ P)∧
    HasCompactSupport (annularError p φ P) := by
  apply MetricOneFormCompactGreen.smooth_compact_of_local_zero hU hφs hφU
    (annularError_smoothOn p hTarget φ hφ P hP)
  intro x hx
  have hd (n : Fin 4) : testDerivative φ x n=0 := by
    rw [testDerivative,fderiv_of_notMem_tsupport ℝ hx]
    rfl
  simp only [annularError,scalarGradientNormSq,hd,zero_mul,mul_zero,Finset.sum_const_zero]

include hU hTarget hφ hP hφs hφU in
theorem annularError_integrable : Integrable (annularError p φ P) volume := by
  obtain ⟨hf,hs⟩ := annularError_smooth_compact p hU hTarget φ hφ P hP hφs hφU
  exact hf.continuous.integrable_of_hasCompactSupport hs

include hTarget hφU in
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem annularError_global_nonneg (x : EuclideanFour) : 0≤annularError p φ P x := by
  by_cases hx : x∈U
  · exact annularError_nonneg p φ P (hTarget hx)
  · have hn : x∉tsupport φ := fun h => hx (hφU h)
    have hd (n : Fin 4) : testDerivative φ x n=0 := by
      rw [testDerivative,fderiv_of_notMem_tsupport ℝ hn]
      rfl
    simp only [annularError,scalarGradientNormSq,hd,zero_mul,mul_zero,Finset.sum_const_zero,le_refl]

include hTarget hφU in
omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem annularDensity_abs_le_global (A : MatrixConnection rank) {ε : ℝ} (hε : 0<ε)
    (x : EuclideanFour) :
    |MetricOneFormCompactGreen.annularDensity p A φ P x|≤
      ε*(φ x^2*MetricOneFormCompactGreen.gradientDensity p A P x)+ε⁻¹*annularError p φ P x := by
  by_cases hx : x∈U
  · exact annularDensity_abs_le p A φ P (hTarget hx) hε
  · have hn : x∉tsupport φ := fun h => hx (hφU h)
    have hz : φ x=0 := image_eq_zero_of_notMem_tsupport hn
    have hd (n : Fin 4) : testDerivative φ x n=0 := by
      rw [testDerivative,fderiv_of_notMem_tsupport ℝ hn]
      rfl
    simp only [MetricOneFormCompactGreen.annularDensity,annularError,scalarGradientNormSq,
      hz,hd,mul_zero,zero_mul,zero_pow (by norm_num : 2≠0),Finset.sum_const_zero,abs_zero,add_zero,le_refl]

include hU hTarget hφ hP hφs hφU in
/-- The same exact annular integral has universal intrinsic Young constant 1.
The cutoff differential is present in the actual integrable error field. -/
theorem integral_annular_abs_le (A : MatrixConnection rank)
    (hA : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => A y i) U) {ε : ℝ} (hε : 0<ε) :
    |∫ x,MetricOneFormCompactGreen.annularDensity p A φ P x|≤
      ε*(∫ x,φ x^2*MetricOneFormCompactGreen.gradientDensity p A P x)+
        ε⁻¹*(∫ x,annularError p φ P x) := by
  have hi := MetricOneFormCompactGreen.cutoff_gradient_integrable p hU hTarget A P hA hP φ hφ hφs hφU
  have hj := MetricOneFormCompactGreen.cutoff_annular_integrable p hU hTarget A P hA hP φ hφ hφs hφU
  have hk := annularError_integrable p hU hTarget φ hφ P hP hφs hφU
  calc
    _ ≤ ∫ x,|MetricOneFormCompactGreen.annularDensity p A φ P x| := abs_integral_le_integral_abs
    _ ≤ ∫ x,ε*(φ x^2*MetricOneFormCompactGreen.gradientDensity p A P x)+ε⁻¹*annularError p φ P x :=
      integral_mono hj.abs ((hi.const_mul ε).add (hk.const_mul ε⁻¹))
        (annularDensity_abs_le_global p hTarget φ P hφU A hε)
    _ = _ := by rw [integral_add (hi.const_mul ε) (hk.const_mul ε⁻¹),
      integral_const_mul,integral_const_mul]

include hU hTarget hφ hP hφs hφU in
theorem cutoff_rough_le (A : MatrixConnection rank)
    (hA : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => A y i) U)
    (hSkew : ∀ x∈U,∀ n,(A x n).transpose= -A x n) {ε : ℝ} (hε : 0<ε) :
    (∫ x,φ x^2*MetricOneFormCompactGreen.oneDensity p P (roughTrace p A P) x)≤
      -(1-ε)*(∫ x,φ x^2*MetricOneFormCompactGreen.gradientDensity p A P x)+
        ε⁻¹*(∫ x,annularError p φ P x) := by
  have hg := MetricOneFormCompactGreen.cutoff_rough_green_split p hU hTarget A P hA hP φ hφ hφs hφU hSkew
  have hy := integral_annular_abs_le p hU hTarget φ hφ P hP hφs hφU A hA hε
  have hn := neg_le_abs (∫ x,MetricOneFormCompactGreen.annularDensity p A φ P x)
  nlinarith
include hU hφ hP hφs hφU in
theorem coordinateError_smooth_compact : ContDiff ℝ (⊤ : ℕ∞) (coordinateError φ P)∧
    HasCompactSupport (coordinateError φ P) := by
  have hd (n : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun y => testDerivative φ y n) :=
    (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  apply MetricOneFormCompactGreen.smooth_compact_of_local_zero hU hφs hφU
  · exact (ContDiffOn.sum (fun n _ => ((hd n).pow 2).contDiffOn)).mul
      (ContDiffOn.sum (fun i _ => by
        simpa only [real_inner_self_eq_norm_sq] using (hP i).inner ℝ (hP i)))
  · intro x hx
    have hz (n : Fin 4) : testDerivative φ x n=0 := by
      rw [testDerivative,fderiv_of_notMem_tsupport ℝ hx]
      rfl
    simp only [coordinateError,hz,zero_pow (by norm_num : 2≠0),Finset.sum_const_zero,zero_mul]

include hU hφ hP hφs hφU in
theorem coordinateError_integrable : Integrable (coordinateError φ P) volume := by
  obtain ⟨hf,hs⟩ := coordinateError_smooth_compact hU φ hφ P hP hφs hφU
  exact hf.continuous.integrable_of_hasCompactSupport hs

variable (s : IntrinsicMetricPatch.Patch p)

def parentConstant : ℝ := s.densityUpper*s.inverseTraceBound^2

theorem parentConstant_nonneg : 0≤parentConstant p s :=
  mul_nonneg s.densityUpper_pos.le (sq_nonneg _)

/-- The error has an actual fixed-parent bound. This constant is chosen
before the source, the cutoff and any smaller support radius. -/
theorem annularError_le_coordinate {x : EuclideanFour} (hx : x∈s.K) :
    annularError p φ P x≤parentConstant p s*coordinateError φ P x := by
  have hd : scalarGradientNormSq p φ x≤s.inverseTraceBound*(∑ n : Fin 4,(testDerivative φ x n)^2) := by
    rw [scalarGradientNormSq_eq_oneNorm]
    simpa only [Real.norm_eq_abs,sq_abs] using s.one_upper hx (fun n => testDerivative φ x n)
  have hp : onePair ((metric p x)⁻¹) (P x) (P x)≤s.inverseTraceBound*(∑ i : Fin 4,‖P x i‖^2) :=
    s.one_upper hx (P x)
  have hpn : 0≤onePair ((metric p x)⁻¹) (P x) (P x) :=
    ManifoldIntrinsicEnergy.one_nonneg p (s.compact_target hx) _
  have hdn : 0≤s.inverseTraceBound*(∑ n : Fin 4,(testDerivative φ x n)^2) :=
    mul_nonneg s.inverseTraceBound_pos.le (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hpn' : 0≤s.inverseTraceBound*(∑ i : Fin 4,‖P x i‖^2) :=
    mul_nonneg s.inverseTraceBound_pos.le (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hρ : ChartMetricGram.density (metric p) x≤s.densityUpper := by
    simpa only [RiemannianChartVolume.density_eq p (s.compact_target hx)] using s.density_le_upper hx
  calc
    _ = ChartMetricGram.density (metric p) x*(scalarGradientNormSq p φ x*
        onePair ((metric p x)⁻¹) (P x) (P x)) := by unfold annularError; ring
    _ ≤ ChartMetricGram.density (metric p) x*((s.inverseTraceBound*(∑ n : Fin 4,(testDerivative φ x n)^2))*
        (s.inverseTraceBound*(∑ i : Fin 4,‖P x i‖^2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hd hp hpn hdn) (ChartMetricGram.density_nonneg _ _)
    _ ≤ s.densityUpper*((s.inverseTraceBound*(∑ n : Fin 4,(testDerivative φ x n)^2))*
        (s.inverseTraceBound*(∑ i : Fin 4,‖P x i‖^2))) :=
      mul_le_mul_of_nonneg_right hρ (mul_nonneg hdn hpn')
    _ = _ := by unfold parentConstant coordinateError; ring

include hφU in
theorem annularError_le_coordinate_global (hUS : U⊆s.K) (x : EuclideanFour) :
    annularError p φ P x≤parentConstant p s*coordinateError φ P x := by
  by_cases hx : x∈U
  · exact annularError_le_coordinate p φ P s (hUS hx)
  · have hn : x∉tsupport φ := fun h => hx (hφU h)
    have hd (n : Fin 4) : testDerivative φ x n=0 := by
      rw [testDerivative,fderiv_of_notMem_tsupport ℝ hn]
      rfl
    simp only [annularError,coordinateError,scalarGradientNormSq,hd,mul_zero,zero_mul,
      zero_pow (by norm_num : 2≠0),Finset.sum_const_zero,le_refl]

include hU hTarget hφ hP hφs hφU in
theorem integral_annularError_le_coordinate (hUS : U⊆s.K) :
    (∫ x,annularError p φ P x)≤parentConstant p s*(∫ x,coordinateError φ P x) := by
  have he := annularError_integrable p hU hTarget φ hφ P hP hφs hφU
  have hc := coordinateError_integrable hU φ hφ P hP hφs hφU
  calc
    _ ≤ ∫ x,parentConstant p s*coordinateError φ P x :=
      integral_mono he (hc.const_mul _) (annularError_le_coordinate_global p φ P hφU s hUS)
    _ = _ := integral_const_mul _ _

include hU hTarget hφ hP hφs hφU in
/-- The actual integrated annular Young inequality with a fixed-parent
coordinate constant and the literal cutoff derivative error. -/
theorem integral_annular_abs_le_coordinate (hUS : U⊆s.K) (A : MatrixConnection rank)
    (hA : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => A y i) U) {ε : ℝ} (hε : 0<ε) :
    |∫ x,MetricOneFormCompactGreen.annularDensity p A φ P x|≤
      ε*(∫ x,φ x^2*MetricOneFormCompactGreen.gradientDensity p A P x)+
        (parentConstant p s/ε)*(∫ x,coordinateError φ P x) := by
  have hy := integral_annular_abs_le p hU hTarget φ hφ P hP hφs hφU A hA hε
  have hc := integral_annularError_le_coordinate p hU hTarget φ hφ P hP hφs hφU s hUS
  calc
    _ ≤ _ := hy
    _ ≤ ε*(∫ x,φ x^2*MetricOneFormCompactGreen.gradientDensity p A P x)+
        ε⁻¹*(parentConstant p s*(∫ x,coordinateError φ P x)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hε.le)) _
    _ = _ := by rw [div_eq_mul_inv]; ring

include hU hTarget hφ hP hφs hφU in
theorem cutoff_rough_le_coordinate (hUS : U⊆s.K) (A : MatrixConnection rank)
    (hA : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (fun y => A y i) U)
    (hSkew : ∀ x∈U,∀ n,(A x n).transpose= -A x n) {ε : ℝ} (hε : 0<ε) :
    (∫ x,φ x^2*MetricOneFormCompactGreen.oneDensity p P (roughTrace p A P) x)≤
      -(1-ε)*(∫ x,φ x^2*MetricOneFormCompactGreen.gradientDensity p A P x)+
        (parentConstant p s/ε)*(∫ x,coordinateError φ P x) := by
  have hg := MetricOneFormCompactGreen.cutoff_rough_green_split p hU hTarget A P hA hP φ hφ hφs hφU hSkew
  have hy := integral_annular_abs_le_coordinate p hU hTarget φ hφ P hP hφs hφU s hUS A hA hε
  have hn := neg_le_abs (∫ x,MetricOneFormCompactGreen.annularDensity p A φ P x)
  nlinarith

omit [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) EuclideanFour (fun x : M => TangentSpace I x)] in
theorem parentConstant_subdomain_eq {W : Set EuclideanFour} (hW : IsOpen W) (hWS : W⊆s.U) :
    parentConstant p (MetricPatchSubdomain.patch s hW hWS)=parentConstant p s := rfl

end Smooth

end Manifold
end
end YangMillsUniqueness.Geometry.MetricOneFormAnnularYoung
