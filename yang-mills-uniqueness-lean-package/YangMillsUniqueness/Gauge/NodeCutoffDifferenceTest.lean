import YangMillsUniqueness.Gauge.GaugeNodeAssembly
import YangMillsUniqueness.Spatial.SmoothBallCriticalMultiplier
import YangMillsUniqueness.Spatial.WeakConnectionSobolev
import YangMillsUniqueness.Spatial.WeakCoulombSubtraction

/-! The actual cutoff difference of two Coulomb nodes is a genuine
compact H1 Lie test with its critical L4 class and full product-rule
derivative. No pointwise bound on either connection is required. -/

namespace YangMillsUniqueness.Gauge.NodeCutoffDifferenceTest
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment HilbertCurvature
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3200000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {b : Domain} {r : ℝ} {G : ClosedMatrixGroup rank}
  (χ : Domain → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
  (P Q : DiscreteRelativeGenerator.Node G b r)

def values (j : Fin 4) : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r)) :=
  SmoothBallMultiplier.multiply b r χ hχ.continuous (P.connection.values j-Q.connection.values j)

def gradients (j : Fin 4) : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)) :=
  SmoothBallMultiplier.productGradient b r χ (hχ.of_le (by simp))
    (P.connection.values j-Q.connection.values j) (P.connection.gradient j-Q.connection.gradient j)

theorem weak_gradients (hr : 0<r) (j : Fin 4) :
    WeakGradient (ball b r) (values χ hχ P Q j) (gradients χ hχ P Q j) :=
  SmoothBallMultiplier.weakGradient_product b hr χ hχ _ _
    (WeakCoulombSubtraction.weakGradient_lp_sub _ _ _ _ (P.connection.weak_gradient j) (Q.connection.weak_gradient j))

def two : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)) :=
  WeakConnectionSobolev.valueTwo (values χ hχ P Q)

def four (hr : 0<r) : Lp (CoefficientFiber rank) 4 (domainMeasure (ball b r)) :=
  WeakConnectionSobolev.valueFour b hr (values χ hχ P Q) (gradients χ hχ P Q) (weak_gradients χ hχ P Q hr)

def tensor : Lp (TensorFiber rank) 2 (domainMeasure (ball b r)) :=
  HilbertArrayLp.assemble (domainMeasure (ball b r)) 2 (gradients χ hχ P Q)

theorem values_ae (j : Fin 4) : ∀ᵐ x ∂domainMeasure (ball b r),
    values χ hχ P Q j x=χ x • (P.connection.values j x-Q.connection.values j x) := by
  filter_upwards [SmoothBallMultiplier.multiply_ae b r χ hχ.continuous (P.connection.values j-Q.connection.values j),
    Lp.coeFn_sub (P.connection.values j) (Q.connection.values j)] with x hm hs
  change values χ hχ P Q j x=_ at hm
  simp only [Pi.sub_apply] at hs
  rw [hm,hs]

theorem node_values_mem_lie (P : DiscreteRelativeGenerator.Node G b r) :
    ∀ᵐ x ∂domainMeasure (ball b r), ∀ j, P.connection.values j x∈G.lie := by
  filter_upwards [P.lie,P.connection.four_ae] with x hl he
  intro j
  have hj := hl j
  rw [he] at hj
  exact hj

theorem mem_lie : ∀ᵐ x ∂domainMeasure (ball b r), ∀ j, values χ hχ P Q j x∈G.lie := by
  filter_upwards [ae_all_iff.mpr (values_ae χ hχ P Q),node_values_mem_lie P,node_values_mem_lie Q] with x he hp hq
  intro j
  rw [he j]
  exact G.lie.smul_mem _ (G.lie.sub_mem (hp j) (hq j))

theorem support (j : Fin 4) : ∀ᵐ x ∂domainMeasure (ball b r), x∉tsupport χ → values χ hχ P Q j x=0 := by
  filter_upwards [values_ae χ hχ P Q j] with x he
  intro hx
  rw [he,image_eq_zero_of_notMem_tsupport hx,zero_smul]

theorem two_eq : two χ hχ P Q=
    SmoothBallMultiplier.multiply b r χ hχ.continuous (P.connection.two-Q.connection.two) := by
  apply Lp.ext
  filter_upwards [WeakConnectionSobolev.valueTwo_ae (values χ hχ P Q),ae_all_iff.mpr (values_ae χ hχ P Q),
    SmoothBallMultiplier.multiply_ae b r χ hχ.continuous (P.connection.two-Q.connection.two),
    Lp.coeFn_sub P.connection.two Q.connection.two,P.connection.two_ae,Q.connection.two_ae] with x hv he hm hs hp hq
  change two χ hχ P Q x=_ at hv
  simp only [Pi.sub_apply] at hs
  rw [hv,hm,hs,hp,hq]
  apply PiLp.ext
  intro j
  exact he j

theorem four_eq (hr : 0<r) : four χ hχ P Q hr=
    SmoothBallCriticalMultiplier.multiplyFour b r χ hχ.continuous (P.connection.four-Q.connection.four) := by
  apply Lp.ext
  filter_upwards [WeakConnectionSobolev.valueFour_ae b hr (values χ hχ P Q) (gradients χ hχ P Q) (weak_gradients χ hχ P Q hr),
    ae_all_iff.mpr (values_ae χ hχ P Q),
    SmoothBallCriticalMultiplier.multiplyFour_ae b r χ hχ.continuous (P.connection.four-Q.connection.four),
    Lp.coeFn_sub P.connection.four Q.connection.four,P.connection.four_ae,Q.connection.four_ae] with x hv he hm hs hp hq
  change four χ hχ P Q hr x=_ at hv
  simp only [Pi.sub_apply] at hs
  rw [hv,hm,hs,hp,hq]
  apply PiLp.ext
  intro j
  exact he j

theorem tensor_ae : ∀ᵐ x ∂domainMeasure (ball b r), ∀ j k,
    tensor χ hχ P Q x j k=testDerivative χ x k • (P.connection.values j x-Q.connection.values j x)+
      χ x • (P.connection.gradient j x k-Q.connection.gradient j x k) := by
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure (ball b r)) 2 (gradients χ hχ P Q),
    ae_all_iff.mpr (fun j => SmoothBallMultiplier.productGradient_ae b r χ (hχ.of_le (by simp))
      (P.connection.values j-Q.connection.values j) (P.connection.gradient j-Q.connection.gradient j)),
    ae_all_iff.mpr (fun j => Lp.coeFn_sub (P.connection.values j) (Q.connection.values j)),
    ae_all_iff.mpr (fun j => Lp.coeFn_sub (P.connection.gradient j) (Q.connection.gradient j))] with x ha hg hv hd
  change ∀ j, gradients χ hχ P Q j x=WeakCutoff.cutoffGradient χ
    (P.connection.values j-Q.connection.values j : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r)))
    (P.connection.gradient j-Q.connection.gradient j : Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) x at hg
  simp only [Pi.sub_apply] at hv hd
  intro j k
  change tensor χ hχ P Q x=_ at ha
  rw [ha]
  change gradients χ hχ P Q j x k=_
  rw [hg j,WeakCutoff.cutoffGradient_apply,hv j,hd j]
  rfl

end
end YangMillsUniqueness.Gauge.NodeCutoffDifferenceTest
