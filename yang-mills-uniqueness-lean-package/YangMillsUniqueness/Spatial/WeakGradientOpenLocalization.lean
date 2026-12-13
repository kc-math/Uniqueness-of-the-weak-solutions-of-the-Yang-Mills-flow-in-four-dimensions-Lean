import YangMillsUniqueness.Spatial.SmoothWeakGradient
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Weak gradients restrict and patch on arbitrary open covers

Each compact smooth test is split by an actual finite smooth partition
of unity. Its pieces have support in the local domains, and their sum
is the original test as a global function. Integrability and the weak
identity both patch; no extension of the weak field across a boundary
and no assumed distributional sheaf theorem is used.
-/

namespace YangMillsUniqueness.Spatial.WeakGradientOpenLocalization
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open scoped ContDiff Topology ENNReal BigOperators Manifold
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
variable {rank : ℕ} {U V : Set Domain} {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}

theorem supported_test_transfer (hw : WeakGradient V q D)
    (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ)
    (hV : tsupport φ ⊆ V) (hU : tsupport φ ⊆ U) (i : Fin 4) :
    Integrable (fun x => testDerivative φ x i • q x) (domainMeasure U) ∧
      Integrable (fun x => φ x • D x i) (domainMeasure U) ∧
      (∫ x, testDerivative φ x i • q x ∂domainMeasure U) = -(∫ x, φ x • D x i ∂domainMeasure U) := by
  obtain ⟨hi, hj, he⟩ := hw φ hφ hs hV i
  have hz1 (W : Set Domain) (hW : tsupport φ ⊆ W) (x : Domain) (hx : x ∉ W) : testDerivative φ x i • q x = 0 := by
    rw [testDerivative, fderiv_of_notMem_tsupport ℝ (fun h => hx (hW h)), zero_apply, zero_smul]
  have hz2 (W : Set Domain) (hW : tsupport φ ⊆ W) (x : Domain) (hx : x ∉ W) : φ x • D x i = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hW h)), zero_smul]
  have hiV : IntegrableOn (fun x => testDerivative φ x i • q x) V := hi
  have hjV : IntegrableOn (fun x => φ x • D x i) V := hj
  refine ⟨(hiV.integrable_of_forall_notMem_eq_zero (hz1 V hV)).restrict,
    (hjV.integrable_of_forall_notMem_eq_zero (hz2 V hV)).restrict, ?_⟩
  change (∫ x in U, testDerivative φ x i • q x) = -(∫ x in U, φ x • D x i)
  change (∫ x in V, testDerivative φ x i • q x) = -(∫ x in V, φ x • D x i) at he
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hz1 U hU),
    setIntegral_eq_integral_of_forall_compl_eq_zero (hz2 U hU)]
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (hz1 V hV),
    setIntegral_eq_integral_of_forall_compl_eq_zero (hz2 V hV)] at he

theorem restrict (hw : WeakGradient U q D) (hVU : V ⊆ U) : WeakGradient V q D :=
  fun φ hφ hs hV i => supported_test_transfer hw φ hφ hs (hV.trans hVU) hV i

theorem testDerivative_sum {κ : Type*} [Fintype κ] (ψ : κ → Domain → ℝ)
    (hψ : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (ψ k)) (x : Domain) (i : Fin 4) :
    testDerivative (fun y => ∑ k : κ, ψ k y) x i = ∑ k : κ, testDerivative (ψ k) x i := by
  unfold testDerivative
  rw [fderiv_fun_sum (fun k _ => (hψ k).differentiable (by simp) x), sum_apply]

theorem of_open_cover {κ : Type*} (W : κ → Set Domain) (hW : ∀ k, IsOpen (W k))
    (hcover : U ⊆ ⋃ k, W k) (hw : ∀ k, WeakGradient (W k) q D) : WeakGradient U q D := by
  intro φ hφ hs hU i
  obtain ⟨F, hF⟩ := hs.elim_finite_subcover W hW (hU.trans hcover)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, Domain))
    (isClosed_tsupport φ) (fun k : F => W k.val) (fun k => hW k.val)
    (show tsupport φ ⊆ ⋃ k : F, W k.val from fun x hx => by
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp (hF hx)
      exact mem_iUnion.mpr ⟨⟨k, hk⟩, hxk⟩)
  let ψ := fun k : F => fun x => ρ k x * φ x
  have hψ (k : F) : ContDiff ℝ (⊤ : ℕ∞) (ψ k) := (ρ k).contMDiff.contDiff.mul hφ
  have hsψ (k : F) : HasCompactSupport (ψ k) := hs.mul_left
  have hψU (k : F) : tsupport (ψ k) ⊆ U := tsupport_mul_subset_right.trans hU
  have hψW (k : F) : tsupport (ψ k) ⊆ W k.val := tsupport_mul_subset_left.trans (hρ k)
  have hsum : (fun x => ∑ k : F, ψ k x) = φ := by
    funext x
    change (∑ k : F, ρ k x * φ x) = φ x
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ tsupport φ
    · have ht : ∑ k : F, ρ k x = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx
      rw [ht, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hd (x : Domain) : (∑ k : F, testDerivative (ψ k) x i) = testDerivative φ x i := by
    rw [← testDerivative_sum ψ hψ, hsum]
  have ht (k : F) := supported_test_transfer (hw k.val) (ψ k) (hψ k) (hsψ k) (hψW k) (hψU k) i
  have hi : Integrable (fun x => ∑ k : F, testDerivative (ψ k) x i • q x) (domainMeasure U) :=
    integrable_finsetSum _ (fun k _ => (ht k).1)
  have hj : Integrable (fun x => ∑ k : F, ψ k x • D x i) (domainMeasure U) :=
    integrable_finsetSum _ (fun k _ => (ht k).2.1)
  have he1 : (fun x => ∑ k : F, testDerivative (ψ k) x i • q x) = fun x => testDerivative φ x i • q x := by
    funext x
    rw [← Finset.sum_smul, hd]
  have he2 : (fun x => ∑ k : F, ψ k x • D x i) = fun x => φ x • D x i := by
    funext x
    rw [← Finset.sum_smul, congrFun hsum x]
  refine ⟨he1 ▸ hi, he2 ▸ hj, ?_⟩
  rw [← he1, ← he2, integral_finsetSum _ (fun k _ => (ht k).1),
    integral_finsetSum _ (fun k _ => (ht k).2.1), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun k _ => (ht k).2.2)

theorem of_open_neighborhoods
    (h : ∀ x ∈ U, ∃ W : Set Domain, IsOpen W ∧ x ∈ W ∧ WeakGradient W q D) : WeakGradient U q D := by
  choose W ho hx hw using fun x : U => h x.val x.property
  apply of_open_cover W ho _ hw
  intro x hxU
  exact mem_iUnion.mpr ⟨⟨x, hxU⟩, hx ⟨x, hxU⟩⟩

end
end YangMillsUniqueness.Spatial.WeakGradientOpenLocalization
