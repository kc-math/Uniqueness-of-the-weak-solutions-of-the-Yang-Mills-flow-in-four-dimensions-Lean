import YangMillsUniqueness.Spatial.LocalWeakGradientUniqueness
import YangMillsUniqueness.Geometry.HilbertCurvature

/-!
# Complete Hilbert space of actual H1 one-forms

All components satisfy the genuine compact smooth-test weak derivative
identity. This is a closed linear graph in the L2 value/derivative product.
The value projection is injective on open domains, by weak derivative
uniqueness. No mean-zero, Coulomb or boundary condition is imposed.
-/

namespace YangMillsUniqueness.Spatial.OneFormH1Space
noncomputable section
open MeasureTheory Geometry WithLp Set Filter
open WeakCoulombAlignment HilbertCurvature
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]

abbrev Ambient := WithLp 2 (Lp (CoefficientFiber rank) 2 (domainMeasure U) × Lp (TensorFiber rank) 2 (domainMeasure U))

def valueProjection : Ambient (rank := rank) U →L[ℝ] Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap
def derivativeProjection : Ambient (rank := rank) U →L[ℝ] Lp (TensorFiber rank) 2 (domainMeasure U) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap
def row (i : Fin 4) : Lp (TensorFiber rank) 2 (domainMeasure U) →L[ℝ] Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i).compLpL 2 (domainMeasure U)

def component (i : Fin 4) : Ambient (rank := rank) U →L[ℝ] WeakSobolevClosed.Ambient (rank := rank) U :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (((WeakSobolevClosed.coefficientProjection U i).comp (valueProjection U)).prod
      ((row U i).comp (derivativeProjection U)))

def graph : Submodule ℝ (Ambient (rank := rank) U) :=
  ⨅ i : Fin 4, (WeakSobolevClosed.weakGraph U).comap (component U i).toLinearMap

theorem mem_graph_iff (z : Ambient (rank := rank) U) :
    z ∈ graph U ↔ ∀ i : Fin 4,
      WeakGradient U (WeakSobolevClosed.coefficientProjection U i z.fst) (row U i z.snd) := by
  simp only [graph, Submodule.mem_iInf, Submodule.mem_comap, WeakSobolevClosed.mem_weakGraph_iff]
  rfl

theorem graph_isClosed : IsClosed (graph (rank := rank) U : Set (Ambient (rank := rank) U)) := by
  simp only [graph, Submodule.coe_iInf]
  exact isClosed_iInter fun i => (WeakSobolevClosed.weakGraph_isClosed (rank := rank) U).preimage (component U i).continuous

abbrev Space := graph (rank := rank) U
instance completeSpace : CompleteSpace (Space (rank := rank) U) := (graph_isClosed U).completeSpace_coe

def value : Space (rank := rank) U →L[ℝ] Lp (CoefficientFiber rank) 2 (domainMeasure U) :=
  (valueProjection U).comp (graph U).subtypeL
def derivative : Space (rank := rank) U →L[ℝ] Lp (TensorFiber rank) 2 (domainMeasure U) :=
  (derivativeProjection U).comp (graph U).subtypeL

theorem weakGradient (z : Space (rank := rank) U) (i : Fin 4) :
    WeakGradient U (WeakSobolevClosed.coefficientProjection U i (value U z)) (row U i (derivative U z)) :=
  (mem_graph_iff U z.val).mp z.property i

theorem graph_norm_sq (z : Space (rank := rank) U) :
    ‖z‖ ^ 2 = ‖value U z‖ ^ 2 + ‖derivative U z‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 z.val

def ofWeakGradient (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) (D : Lp (TensorFiber rank) 2 (domainMeasure U))
    (hD : ∀ i : Fin 4, WeakGradient U (WeakSobolevClosed.coefficientProjection U i A) (row U i D)) : Space (rank := rank) U :=
  ⟨WithLp.toLp 2 (A, D), (mem_graph_iff U _).mpr hD⟩

@[simp] theorem value_ofWeakGradient (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) (D : Lp (TensorFiber rank) 2 (domainMeasure U))
    (hD : ∀ i : Fin 4, WeakGradient U (WeakSobolevClosed.coefficientProjection U i A) (row U i D)) :
    value U (ofWeakGradient U A D hD) = A := rfl
@[simp] theorem derivative_ofWeakGradient (A : Lp (CoefficientFiber rank) 2 (domainMeasure U)) (D : Lp (TensorFiber rank) 2 (domainMeasure U))
    (hD : ∀ i : Fin 4, WeakGradient U (WeakSobolevClosed.coefficientProjection U i A) (row U i D)) :
    derivative U (ofWeakGradient U A D hD) = D := rfl

theorem value_injective (hU : IsOpen U) : Function.Injective (value (rank := rank) U) := by
  intro z w hA
  have hr (i : Fin 4) : row U i (derivative U z) = row U i (derivative U w) := by
    apply LocalWeakGradientUniqueness.weakGradient_unique hU (WeakSobolevClosed.coefficientProjection U i (value U z))
    · exact weakGradient U z i
    · rw [hA]
      exact weakGradient U w i
  have hD : derivative U z = derivative U w := by
    have he (i : Fin 4) : (fun x => derivative U z x i) =ᵐ[domainMeasure U] fun x => derivative U w x i := by
      have hz := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i).coeFn_compLpL (derivative U z)
      have hw := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i).coeFn_compLpL (derivative U w)
      change row U i (derivative U z) =ᵐ[domainMeasure U] _ at hz
      rw [hr i] at hz
      exact hz.symm.trans hw
    apply Lp.ext
    filter_upwards [ae_all_iff.mpr he] with x hx
    exact PiLp.ext hx
  apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  exact Prod.ext hA hD

end
end YangMillsUniqueness.Spatial.OneFormH1Space
