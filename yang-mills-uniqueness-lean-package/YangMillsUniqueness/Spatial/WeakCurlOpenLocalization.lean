import YangMillsUniqueness.Spatial.WeakCurl
import YangMillsUniqueness.Spatial.WeakGradientOpenLocalization

/-! Literal compact-test curl and curvature equations restrict and glue
on arbitrary open coordinate covers. A finite smooth partition of each
compact test proves integrability and the integral identity. -/

namespace YangMillsUniqueness.Spatial.WeakCurlOpenLocalization
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment WeakExterior
open scoped ContDiff Topology ENNReal BigOperators Manifold
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
variable {rank : ℕ} {U V : Set Domain} {a : Domain → CoefficientFiber rank}
  {C : Domain → HilbertCurvature.TensorFiber rank}

theorem supported_test_transfer (hw : WeakCurl V a C)
    (φ : Domain → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ)
    (hV : tsupport φ ⊆ V) (hU : tsupport φ ⊆ U) (i j : Fin 4) :
    Integrable (fun x => testDerivative φ x i • a x j) (domainMeasure U) ∧
      Integrable (fun x => testDerivative φ x j • a x i) (domainMeasure U) ∧
      Integrable (fun x => φ x • C x i j) (domainMeasure U) ∧
      (∫ x, testDerivative φ x i • a x j ∂domainMeasure U)-
        (∫ x, testDerivative φ x j • a x i ∂domainMeasure U) =
          -(∫ x, φ x • C x i j ∂domainMeasure U) := by
  obtain ⟨hi,hj,hc,he⟩ := hw φ hφ hs hV i j
  have hz1 (W : Set Domain) (hW : tsupport φ ⊆ W) (k l : Fin 4) (x : Domain) (hx : x ∉ W) :
      testDerivative φ x k • a x l=0 := by
    rw [testDerivative,fderiv_of_notMem_tsupport ℝ (fun h => hx (hW h)),
      zero_apply,zero_smul]
  have hz2 (W : Set Domain) (hW : tsupport φ ⊆ W) (x : Domain) (hx : x ∉ W) : φ x • C x i j=0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hW h)),zero_smul]
  have e1 (W : Set Domain) (hW : tsupport φ ⊆ W) (k l : Fin 4) :
      (∫ x, testDerivative φ x k • a x l ∂domainMeasure W)=∫ x, testDerivative φ x k • a x l :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (hz1 W hW k l)
  have e2 (W : Set Domain) (hW : tsupport φ ⊆ W) :
      (∫ x, φ x • C x i j ∂domainMeasure W)=∫ x, φ x • C x i j :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (hz2 W hW)
  have hiV : IntegrableOn (fun x => testDerivative φ x i • a x j) V := hi
  have hjV : IntegrableOn (fun x => testDerivative φ x j • a x i) V := hj
  have hcV : IntegrableOn (fun x => φ x • C x i j) V := hc
  refine ⟨(hiV.integrable_of_forall_notMem_eq_zero (hz1 V hV i j)).restrict,
    (hjV.integrable_of_forall_notMem_eq_zero (hz1 V hV j i)).restrict,
    (hcV.integrable_of_forall_notMem_eq_zero (hz2 V hV)).restrict,?_⟩
  rw [e1 U hU i j,e1 U hU j i,e2 U hU]
  rwa [e1 V hV i j,e1 V hV j i,e2 V hV] at he

theorem restrict (hw : WeakCurl U a C) (hVU : V ⊆ U) : WeakCurl V a C :=
  fun φ hφ hs hV i j => supported_test_transfer hw φ hφ hs (hV.trans hVU) hV i j

theorem of_open_cover {κ : Type*} (W : κ → Set Domain) (hW : ∀ k, IsOpen (W k))
    (hcover : U ⊆ ⋃ k, W k) (hw : ∀ k, WeakCurl (W k) a C) : WeakCurl U a C := by
  intro φ hφ hs hU i j
  obtain ⟨F,hF⟩ := hs.elim_finite_subcover W hW (hU.trans hcover)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ,Domain))
    (isClosed_tsupport φ) (fun k : F => W k.val) (fun k => hW k.val)
    (show tsupport φ ⊆ ⋃ k : F, W k.val from fun x hx => by
      obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp (hF hx)
      exact mem_iUnion.mpr ⟨⟨k,hk⟩,hxk⟩)
  let ψ := fun k : F => fun x => ρ k x*φ x
  have hψ (k : F) : ContDiff ℝ (⊤ : ℕ∞) (ψ k) := (ρ k).contMDiff.contDiff.mul hφ
  have hsψ (k : F) : HasCompactSupport (ψ k) := hs.mul_left
  have hψU (k : F) : tsupport (ψ k) ⊆ U := tsupport_mul_subset_right.trans hU
  have hψW (k : F) : tsupport (ψ k) ⊆ W k.val := tsupport_mul_subset_left.trans (hρ k)
  have hsum : (fun x => ∑ k : F, ψ k x)=φ := by
    funext x
    change (∑ k : F, ρ k x*φ x)=φ x
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ tsupport φ
    · have he : ∑ k : F, ρ k x=1 := by
        simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx
      rw [he,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]
  have hd (x : Domain) (l : Fin 4) : (∑ k : F, testDerivative (ψ k) x l)=testDerivative φ x l := by
    rw [← WeakGradientOpenLocalization.testDerivative_sum ψ hψ,hsum]
  have ht (k : F) := supported_test_transfer (hw k.val) (ψ k) (hψ k) (hsψ k) (hψW k) (hψU k) i j
  have hi := integrable_finsetSum (Finset.univ : Finset F) (fun k _ => (ht k).1)
  have hj := integrable_finsetSum (Finset.univ : Finset F) (fun k _ => (ht k).2.1)
  have hc := integrable_finsetSum (Finset.univ : Finset F) (fun k _ => (ht k).2.2.1)
  have e1 (k l : Fin 4) : (fun x => ∑ m : F, testDerivative (ψ m) x k • a x l)=
      fun x => testDerivative φ x k • a x l := by
    funext x
    rw [← Finset.sum_smul,hd]
  have e2 : (fun x => ∑ k : F, ψ k x • C x i j)=fun x => φ x • C x i j := by
    funext x
    rw [← Finset.sum_smul,congrFun hsum x]
  refine ⟨e1 i j ▸ hi,e1 j i ▸ hj,e2 ▸ hc,?_⟩
  rw [← e1 i j,← e1 j i,← e2,integral_finsetSum _ (fun k _ => (ht k).1),
    integral_finsetSum _ (fun k _ => (ht k).2.1),integral_finsetSum _ (fun k _ => (ht k).2.2.1),
    ← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun k _ => (ht k).2.2.2)

theorem of_open_neighborhoods
    (h : ∀ x ∈ U, ∃ W : Set Domain, IsOpen W ∧ x ∈ W ∧ WeakCurl W a C) : WeakCurl U a C := by
  choose W ho hx hw using fun x : U => h x.val x.property
  apply of_open_cover W ho _ hw
  intro x hxU
  exact mem_iUnion.mpr ⟨⟨x,hxU⟩,hx ⟨x,hxU⟩⟩

theorem curvature_restrict {F : Domain → HilbertCurvature.TensorFiber rank}
    (hw : WeakCurvature U a F) (hVU : V ⊆ U) : WeakCurvature V a F := restrict hw hVU

theorem curvature_of_open_neighborhoods {F : Domain → HilbertCurvature.TensorFiber rank}
    (h : ∀ x ∈ U, ∃ W : Set Domain, IsOpen W ∧ x ∈ W ∧ WeakCurvature W a F) :
    WeakCurvature U a F := of_open_neighborhoods h

end
end YangMillsUniqueness.Spatial.WeakCurlOpenLocalization
