import YangMillsUniqueness.Geometry.NormalizedChartMetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A literal radial-transverse field built from the actual metric flux.
Its radial component agrees with the coordinate radius, and it is exactly
the identity vector field for Euclidean coefficients. These facts supply
the boundary direction for a collar adaptation; no chart is assumed here. -/

namespace YangMillsUniqueness.Geometry.MetricRadialTransverse
noncomputable section
open Bundle Manifold Set Filter Metric Spatial Spatial.WeakCoulombAlignment ManifoldTangentMetric
open scoped ContDiff Topology Matrix
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

abbrev Coefficients := Fin 4 → Fin 4 → Domain → ℝ

def raised (B : Coefficients) (y : Domain) : Domain :=
  WithLp.toLp 2 (fun i => ∑ j : Fin 4, B j i y * y j)

def denominator (B : Coefficients) (y : Domain) : ℝ := inner ℝ y (raised B y)

def transverse (B : Coefficients) (y : Domain) : Domain :=
  (‖y‖^2 / denominator B y) • raised B y

theorem inner_transverse (B : Coefficients) (y : Domain) (hd : denominator B y ≠ 0) :
    inner ℝ y (transverse B y) = ‖y‖^2 := by
  rw [transverse, real_inner_smul_right]
  exact div_mul_cancel₀ _ hd

theorem inner_defect (B : Coefficients) (y : Domain) (hd : denominator B y ≠ 0) :
    inner ℝ y (transverse B y-y) = 0 := by
  rw [inner_sub_right,inner_transverse B y hd,real_inner_self_eq_norm_sq,sub_self]

theorem raised_identity (y : Domain) : raised (fun i j _ => if i=j then 1 else 0) y = y := by
  ext i
  simp [raised]

theorem denominator_identity (y : Domain) :
    denominator (fun i j _ => if i=j then 1 else 0) y = ‖y‖^2 := by
  rw [denominator,raised_identity,real_inner_self_eq_norm_sq]

theorem transverse_identity (y : Domain) :
    transverse (fun i j _ => if i=j then 1 else 0) y = y := by
  by_cases hy : y=0
  · simp [hy,transverse,raised_identity]
  · rw [transverse,raised_identity,denominator_identity,
      div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)),one_smul]

theorem denominator_pos (B : Coefficients) {y : Domain}
    (hB : Matrix.PosDef (fun i j => B i j y)) (hy : y ≠ 0) :
    0 < denominator B y := by
  have hv : (fun i => y i) ≠ 0 := by
    intro hz
    apply hy
    apply PiLp.ext
    intro i
    exact congrFun hz i
  have hp := hB.transpose.dotProduct_mulVec_pos hv
  simpa only [denominator,raised,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,
    Matrix.mulVec,Matrix.transpose_apply,dotProduct,Pi.star_apply,star_trivial,
    PiLp.toLp_apply,mul_comm] using hp

theorem raised_smooth_at (B : Coefficients) {y : Domain}
    (hB : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (B i j) y) :
    ContDiffAt ℝ (⊤ : ℕ∞) (raised B) y := by
  apply (contDiffAt_piLp 2).mpr
  intro i
  change ContDiffAt ℝ (⊤ : ℕ∞) (fun x => ∑ j : Fin 4, B j i x*x j) y
  exact ContDiffAt.sum fun j _ => (hB j i).mul (contDiffAt_piLp_apply 2 (i := j))

theorem denominator_smooth_at (B : Coefficients) {y : Domain}
    (hB : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (B i j) y) :
    ContDiffAt ℝ (⊤ : ℕ∞) (denominator B) y :=
  contDiffAt_id.inner ℝ (raised_smooth_at B hB)

theorem transverse_smooth_at (B : Coefficients) {y : Domain}
    (hB : ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞) (B i j) y) (hd : denominator B y ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (transverse B) y :=
  ((contDiff_norm_sq (𝕜 := ℝ)).contDiffAt.div (denominator_smooth_at B hB) hd).smul
    (raised_smooth_at B hB)

def scaled (B : Coefficients) (r : ℝ) : Coefficients := fun i j y => B i j (r • y)

def jointRaised (B : Coefficients) (z : ℝ × Domain) : Domain := raised (scaled B z.1) z.2
def jointDenominator (B : Coefficients) (z : ℝ × Domain) : ℝ := inner ℝ z.2 (jointRaised B z)
def jointTransverse (B : Coefficients) (z : ℝ × Domain) : Domain := transverse (scaled B z.1) z.2

theorem jointRaised_smooth (B : Coefficients) (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (B i j)) :
    ContDiff ℝ (⊤ : ℕ∞) (jointRaised B) := by
  apply (contDiff_piLp 2).mpr
  intro i
  change ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × Domain => ∑ j : Fin 4, B j i (z.1 • z.2)*z.2 j)
  apply ContDiff.sum
  intro j _
  exact ((hB j i).comp (contDiff_fst.smul contDiff_snd)).mul
    ((contDiff_piLp_apply 2 (i := j)).comp contDiff_snd)

theorem jointDenominator_smooth (B : Coefficients) (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (B i j)) :
    ContDiff ℝ (⊤ : ℕ∞) (jointDenominator B) :=
  contDiff_snd.inner ℝ (jointRaised_smooth B hB)

theorem jointTransverse_smooth_at (B : Coefficients) (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (B i j))
    {z : ℝ × Domain} (hd : jointDenominator B z ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (jointTransverse B) z :=
  ((contDiff_snd.norm_sq ℝ).contDiffAt.div (jointDenominator_smooth B hB).contDiffAt hd).smul
    (jointRaised_smooth B hB).contDiffAt

theorem raised_scaled_zero (B : Coefficients) (h0 : ∀ i j, B i j 0 = if i=j then 1 else 0)
    (y : Domain) : raised (scaled B 0) y = y := by
  have he : scaled B 0 = (fun i j _ => if i=j then 1 else 0) := by
    funext i j x
    simp only [scaled,zero_smul,h0]
  rw [he,raised_identity]

theorem jointDenominator_zero (B : Coefficients) (h0 : ∀ i j, B i j 0 = if i=j then 1 else 0)
    (y : Domain) : jointDenominator B (0,y) = ‖y‖^2 := by
  rw [jointDenominator,jointRaised,raised_scaled_zero B h0,real_inner_self_eq_norm_sq]

theorem jointTransverse_zero (B : Coefficients) (h0 : ∀ i j, B i j 0 = if i=j then 1 else 0)
    (y : Domain) : jointTransverse B (0,y) = y := by
  have he : scaled B 0 = (fun i j _ => if i=j then 1 else 0) := by
    funext i j x
    simp only [scaled,zero_smul,h0]
  exact (congrArg (fun C => transverse C y) he).trans (transverse_identity y)

theorem jointTransverse_smooth_at_zero (B : Coefficients) (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (B i j))
    (h0 : ∀ i j, B i j 0 = if i=j then 1 else 0) {y : Domain} (hy : y ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (jointTransverse B) (0,y) :=
  jointTransverse_smooth_at B hB (by
    rw [jointDenominator_zero B h0]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))

theorem exists_positive_tube (B : Coefficients) (hB : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (B i j))
    (h0 : ∀ i j, B i j 0 = if i=j then 1 else 0) {K : Set Domain} (hK : IsCompact K)
    (hK0 : ∀ y ∈ K, y ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∃ V : Set Domain, IsOpen V ∧ K ⊆ V ∧
      ∀ r ∈ ball (0 : ℝ) R, ∀ y ∈ V, 0 < jointDenominator B (r,y) := by
  have hopen : IsOpen {z : ℝ × Domain | 0 < jointDenominator B z} :=
    isOpen_lt continuous_const (jointDenominator_smooth B hB).continuous
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ {z : ℝ × Domain | 0 < jointDenominator B z} := by
    rintro ⟨r,y⟩ ⟨hr,hy⟩
    have hr0 : r=0 := mem_singleton_iff.mp hr
    subst r
    change 0 < jointDenominator B (0,y)
    rw [jointDenominator_zero B h0]
    exact pow_pos (norm_pos_iff.mpr (hK0 y hy)) 2
  obtain ⟨u,V,hu,hV,hu0,hKV,hprod⟩ := generalized_tube_lemma isCompact_singleton hK hopen hsub
  obtain ⟨R,hR,hRu⟩ := Metric.isOpen_iff.mp hu 0 (hu0 (mem_singleton 0))
  exact ⟨R,hR,V,hV,hKV,fun r hr y hy => hprod ⟨hRu hr,hy⟩⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)] (p : M)

theorem actual_coefficient_posDef {y : Domain} (hy : y ∈ (OrthonormalChartCoordinates.chart p).target) :
    Matrix.PosDef (fun i j => NormalizedChartMetric.coefficient p i j y) := by
  have hg := NormalizedChartMetric.metric_posDef p hy
  have hd : 0 < ChartMetricGram.density (NormalizedChartMetric.metric p) y :=
    Real.sqrt_pos.mpr hg.det_pos
  change Matrix.PosDef (ChartMetricGram.density (NormalizedChartMetric.metric p) y •
    ((NormalizedChartMetric.metric p y)⁻¹)ᵀ)
  exact hg.inv.transpose.smul hd

theorem actual_denominator_pos {y : Domain} (hy : y ∈ (OrthonormalChartCoordinates.chart p).target)
    (hy0 : y ≠ 0) : 0 < denominator (NormalizedChartMetric.coefficient p) y :=
  denominator_pos _ (actual_coefficient_posDef p hy) hy0

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

theorem actual_transverse_smooth_at {y : Domain} (hy : y ∈ (OrthonormalChartCoordinates.chart p).target)
    (hy0 : y ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (transverse (NormalizedChartMetric.coefficient p)) y :=
  transverse_smooth_at _
    (fun i j => (NormalizedChartMetric.coefficient_smooth p i j).contDiffAt
      ((OrthonormalChartCoordinates.chart p).open_target.mem_nhds hy))
    (actual_denominator_pos p hy hy0).ne'

end
end YangMillsUniqueness.Geometry.MetricRadialTransverse
