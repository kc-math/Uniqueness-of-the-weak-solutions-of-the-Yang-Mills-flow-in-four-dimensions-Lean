import YangMillsUniqueness.Geometry.ManifoldTangentMetric
import YangMillsUniqueness.Geometry.BundleCotangentMetric
import YangMillsUniqueness.Geometry.HilbertCurvature

/-!
# Inverse-metric contractions are the actual intrinsic fiber energies

These are evaluated on genuine tangent orthonormal bases. The identities
prove independence of the orthonormal basis and nonnegativity. Ordered
two-tensor energy is twice the two-form convention. Uniform compact
coercivity and the global bundle L2 completion are separate steps.
-/

namespace YangMillsUniqueness.Geometry.ManifoldIntrinsicEnergy
noncomputable section
open Bundle Manifold Set Spatial.WeakCoulombAlignment
open ManifoldTangentMetric
open scoped Bundle ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local instance (x : M) : CompleteSpace (TangentSpace I x) := tangent_completeSpace x

def oneNormSq (p : M) (y : Domain) (A : Fin 4 → V) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, (metric p y)⁻¹ i j * inner ℝ (A i) (A j)
def tensorNormSq (p : M) (y : Domain) (F : Fin 4 → Fin 4 → V) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
    ((metric p y)⁻¹ i j * (metric p y)⁻¹ k l) * inner ℝ (F i k) (F j l)
def twoFormNormSq (p : M) (y : Domain) (F : Fin 4 → Fin 4 → V) : ℝ := tensorNormSq p y F / 2

theorem one_intrinsic (p : M) {y : Domain} (hy : y ∈ (chartAt Domain p).target)
    (u : OrthonormalBasis (Fin 4) ℝ (TangentSpace I ((chartAt Domain p).symm y))) (A : Fin 4 → V) :
    oneNormSq p y A = ∑ a : Fin 4,
      ‖BundleCotangentMetric.form (trivializationAt Domain (TangentSpace I) p) ((chartAt Domain p).symm y) A (u a)‖ ^ 2 :=
  (BundleCotangentMetric.hilbertSchmidt_eq_inverse (trivializationAt Domain (TangentSpace I) p)
    ((chartAt Domain p).map_target hy) u A).symm

theorem tensor_intrinsic (p : M) {y : Domain} (hy : y ∈ (chartAt Domain p).target)
    (u : OrthonormalBasis (Fin 4) ℝ (TangentSpace I ((chartAt Domain p).symm y))) (F : Fin 4 → Fin 4 → V) :
    tensorNormSq p y F = ∑ a : Fin 4, ∑ d : Fin 4,
      ‖BundleCotangentMetric.tensor (trivializationAt Domain (TangentSpace I) p) ((chartAt Domain p).symm y) F (u a) (u d)‖ ^ 2 :=
  (BundleCotangentMetric.tensor_hilbertSchmidt_eq_inverse (trivializationAt Domain (TangentSpace I) p)
    ((chartAt Domain p).map_target hy) u F).symm

theorem one_nonneg (p : M) {y : Domain} (hy : y ∈ (chartAt Domain p).target) (A : Fin 4 → V) :
    0 ≤ oneNormSq p y A := by
  rw [one_intrinsic p hy (orthonormalFrame _) A]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem tensor_nonneg (p : M) {y : Domain} (hy : y ∈ (chartAt Domain p).target) (F : Fin 4 → Fin 4 → V) :
    0 ≤ tensorNormSq p y F := by
  rw [tensor_intrinsic p hy (orthonormalFrame _) F]
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem twoForm_nonneg (p : M) {y : Domain} (hy : y ∈ (chartAt Domain p).target) (F : Fin 4 → Fin 4 → V) :
    0 ≤ twoFormNormSq p y F := div_nonneg (tensor_nonneg p hy F) (by norm_num)

theorem ordered_eq_twice_twoForm (p : M) (y : Domain) (F : Fin 4 → Fin 4 → V) :
    tensorNormSq p y F = 2 * twoFormNormSq p y F := by unfold twoFormNormSq; ring

end
end YangMillsUniqueness.Geometry.ManifoldIntrinsicEnergy
