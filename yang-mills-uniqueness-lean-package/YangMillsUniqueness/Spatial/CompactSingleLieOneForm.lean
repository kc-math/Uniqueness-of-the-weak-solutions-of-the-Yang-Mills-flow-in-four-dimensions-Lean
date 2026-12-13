import YangMillsUniqueness.Spatial.CompactSmoothOneFormLp
import YangMillsUniqueness.Geometry.ClosedMatrixLie

/-! Actual compact smooth one-form tests with one coefficient phi*v.
The genuine Lp value and derivative tensor have their literal single
coefficient formulas and preserve the proper matrix Lie algebra. -/

namespace YangMillsUniqueness.Spatial.CompactSingleLieOneForm
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1600000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (φ : Domain → ℝ) (l : Fin 4) (v : MatrixFiber rank)

def field (x : Domain) : CoefficientFiber rank := HilbertArrayLp.single l (φ x • v)

theorem field_apply (x : Domain) (j : Fin 4) : field φ l v x j=if j=l then φ x • v else 0 := by
  simp only [field,HilbertArrayLp.single_apply,PiLp.toLp_apply,Pi.single_apply]

theorem support_subset : tsupport (field φ l v)⊆tsupport φ := by
  apply closure_minimal
  · intro x hx
    by_contra hn
    have he : φ x=0 := image_eq_zero_of_notMem_tsupport hn
    exact hx (by simp only [field,he,zero_smul,map_zero])
  · exact isClosed_tsupport φ

theorem compact (hs : HasCompactSupport φ) : HasCompactSupport (field φ l v) :=
  hs.of_isClosed_subset (isClosed_tsupport _) (support_subset φ l v)

theorem smooth (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (j : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => field φ l v x j) := by
  by_cases hj : j=l
  · subst j
    simpa only [field_apply,ite_eq_left rfl, ite_true, Pi.smul_def'] using hφ.smul contDiff_const
  · simpa only [field_apply,ite_eq_right hj] using
      (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Domain => (0 : MatrixFiber rank)))

theorem mem_lie (G : ClosedMatrixGroup rank) (hv : v∈G.lie) (x : Domain) (j : Fin 4) :
    field φ l v x j∈G.lie := by
  rw [field_apply]
  split_ifs
  · exact G.lie.smul_mem _ hv
  · exact G.lie.zero_mem

variable (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hs : HasCompactSupport φ)
  (μ : Measure Domain) [IsFiniteMeasure μ]

def value (p : ℝ≥0∞) [Fact (1≤p)] : Lp (CoefficientFiber rank) p μ :=
  CompactSmoothOneFormLp.value μ (field φ l v) (smooth φ l v hφ) (compact φ l v hs) p

def derivative : Lp (HilbertCurvature.TensorFiber rank) 2 μ :=
  CompactSmoothOneFormLp.derivative μ (field φ l v) (smooth φ l v hφ) (compact φ l v hs)

theorem value_ae (p : ℝ≥0∞) [Fact (1≤p)] : value φ l v hφ hs μ p =ᵐ[μ] field φ l v :=
  CompactSmoothOneFormLp.value_ae μ (field φ l v) (smooth φ l v hφ) (compact φ l v hs) p

theorem value_components (p : ℝ≥0∞) [Fact (1≤p)] : ∀ᵐ x ∂μ,∀ j,
    value φ l v hφ hs μ p x j=if j=l then φ x • v else 0 := by
  filter_upwards [value_ae φ l v hφ hs μ p] with x he
  rw [he]
  exact field_apply φ l v x

theorem derivative_components : ∀ᵐ x ∂μ,∀ m j,
    derivative φ l v hφ hs μ x m j=if m=l then testDerivative φ x j • v else 0 := by
  filter_upwards [CompactSmoothOneFormLp.derivative_ae μ (field φ l v) (smooth φ l v hφ) (compact φ l v hs)] with x he
  intro m j
  change derivative φ l v hφ hs μ x=_ at he
  rw [he]
  change fderiv ℝ (fun y => field φ l v y m) x (EuclideanSpace.single j 1)=_
  by_cases hm : m=l
  · subst m
    have hf : (fun y => field φ l v y l)=fun y => φ y • v := funext (fun y => by rw [field_apply,ite_eq_left rfl])
    rw [hf,fderiv_smul_const (hφ.differentiable (by simp) x),ite_eq_left rfl]
    rfl
  · have hf : (fun y => field φ l v y m)=fun _ => 0 := funext (fun y => by rw [field_apply,ite_eq_right hm])
    rw [hf,fderiv_const_apply,zero_apply,ite_eq_right hm]

end
end YangMillsUniqueness.Spatial.CompactSingleLieOneForm
