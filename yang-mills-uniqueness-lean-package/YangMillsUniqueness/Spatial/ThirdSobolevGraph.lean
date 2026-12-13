import YangMillsUniqueness.Analysis.FiniteMeasureThree
import YangMillsUniqueness.Spatial.WeakSobolevClosed
import YangMillsUniqueness.Spatial.HilbertArrayLp
import YangMillsUniqueness.Geometry.HilbertCurvature

/-!
# A complete actual W2,3 derivative graph on finite domains

Values, gradients and Hessians are genuine L3 classes. The distributional
equations are closed because the faithful finite-volume L3-to-L2 maps pull
back the proved closed H1 graph. Completeness proves no gain of derivatives
for an elliptic solution; it supplies the space in which such a gain still
has to be constructed.
-/

namespace YangMillsUniqueness.Spatial.ThirdSobolevGraph
noncomputable section
open MeasureTheory Geometry Set Filter WithLp
open WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
variable {rank : ℕ} (U : Set Domain) [IsFiniteMeasure (domainMeasure U)]

abbrev Value := Lp (MatrixFiber rank) 3 (domainMeasure U)
abbrev Gradient := Lp (CoefficientFiber rank) 3 (domainMeasure U)
abbrev Hessian := Lp (HilbertCurvature.TensorFiber rank) 3 (domainMeasure U)
abbrev Ambient := Value (rank := rank) U × (Gradient (rank := rank) U × Hessian (rank := rank) U)

def valueProjection : Ambient (rank := rank) U →L[ℝ] Value (rank := rank) U :=
  ContinuousLinearMap.fst ℝ _ _
def gradientProjection : Ambient (rank := rank) U →L[ℝ] Gradient (rank := rank) U :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
def hessianProjection : Ambient (rank := rank) U →L[ℝ] Hessian (rank := rank) U :=
  (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

def component (i : Fin 4) : Gradient (rank := rank) U →L[ℝ] Value (rank := rank) U :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).compLpL 3 (domainMeasure U)

def row (i : Fin 4) : Hessian (rank := rank) U →L[ℝ] Gradient (rank := rank) U :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i).compLpL 3 (domainMeasure U)

omit [IsFiniteMeasure (domainMeasure U)] in
theorem component_ae (i : Fin 4) (D : Gradient (rank := rank) U) :
    component U i D =ᵐ[domainMeasure U] fun x => D x i :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).coeFn_compLpL D

omit [IsFiniteMeasure (domainMeasure U)] in
theorem row_ae (i : Fin 4) (H : Hessian (rank := rank) U) :
    row U i H =ᵐ[domainMeasure U] fun x => H x i :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i).coeFn_compLpL H

def lowerPair (q : Ambient (rank := rank) U →L[ℝ] Value (rank := rank) U)
    (D : Ambient (rank := rank) U →L[ℝ] Gradient (rank := rank) U) :
    Ambient (rank := rank) U →L[ℝ] WeakSobolevClosed.Ambient (rank := rank) U :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (((FiniteMeasureThree.lower (domainMeasure U)).comp q).prod
      ((FiniteMeasureThree.lower (domainMeasure U)).comp D))

theorem lowerPair_weak_iff
    (q : Ambient (rank := rank) U →L[ℝ] Value (rank := rank) U)
    (D : Ambient (rank := rank) U →L[ℝ] Gradient (rank := rank) U)
    (z : Ambient (rank := rank) U) :
    lowerPair U q D z ∈ WeakSobolevClosed.weakGraph U ↔ WeakGradient U (q z) (D z) := by
  rw [WeakSobolevClosed.mem_weakGraph_iff]
  change WeakGradient U (FiniteMeasureThree.lower (domainMeasure U) (q z))
    (FiniteMeasureThree.lower (domainMeasure U) (D z)) ↔ _
  constructor
  · intro hw
    exact SmoothWeakGradient.weakGradient_congr hw
      (FiniteMeasureThree.lower_ae (domainMeasure U) (q z))
      (FiniteMeasureThree.lower_ae (domainMeasure U) (D z))
  · intro hw
    exact SmoothWeakGradient.weakGradient_congr hw
      (FiniteMeasureThree.lower_ae (domainMeasure U) (q z)).symm
      (FiniteMeasureThree.lower_ae (domainMeasure U) (D z)).symm

def graph : Submodule ℝ (Ambient (rank := rank) U) :=
  (WeakSobolevClosed.weakGraph U).comap (lowerPair U (valueProjection U) (gradientProjection U)).toLinearMap ⊓
    ⨅ i : Fin 4, (WeakSobolevClosed.weakGraph U).comap
      (lowerPair U ((component U i).comp (gradientProjection U)) ((row U i).comp (hessianProjection U))).toLinearMap

theorem mem_graph_iff (z : Ambient (rank := rank) U) : z ∈ graph U ↔
    WeakGradient U z.1 z.2.1 ∧ ∀ i : Fin 4,
      WeakGradient U (component U i z.2.1) (row U i z.2.2) := by
  simp only [graph, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap,
    ContinuousLinearMap.coe_coe, lowerPair_weak_iff, ContinuousLinearMap.comp_apply]
  rfl

theorem graph_isClosed : IsClosed (graph (rank := rank) U : Set (Ambient (rank := rank) U)) := by
  simp only [graph, Submodule.coe_inf, Submodule.coe_iInf]
  apply IsClosed.inter
  · exact (WeakSobolevClosed.weakGraph_isClosed U).preimage
      (lowerPair U (valueProjection U) (gradientProjection U)).continuous
  · apply isClosed_iInter
    intro i
    exact (WeakSobolevClosed.weakGraph_isClosed U).preimage
      (lowerPair U ((component U i).comp (gradientProjection U))
        ((row U i).comp (hessianProjection U))).continuous

abbrev Space := graph (rank := rank) U
instance completeSpace : CompleteSpace (Space (rank := rank) U) := (graph_isClosed U).completeSpace_coe

def value : Space (rank := rank) U →L[ℝ] Value (rank := rank) U :=
  (valueProjection U).comp (graph U).subtypeL
def gradient : Space (rank := rank) U →L[ℝ] Gradient (rank := rank) U :=
  (gradientProjection U).comp (graph U).subtypeL
def hessian : Space (rank := rank) U →L[ℝ] Hessian (rank := rank) U :=
  (hessianProjection U).comp (graph U).subtypeL

theorem weak_gradient (z : Space (rank := rank) U) : WeakGradient U (value U z) (gradient U z) :=
  ((mem_graph_iff U z.val).mp z.property).1

theorem weak_hessian (z : Space (rank := rank) U) (i : Fin 4) :
    WeakGradient U (fun x => gradient U z x i) (row U i (hessian U z)) := by
  apply SmoothWeakGradient.weakGradient_congr
    (((mem_graph_iff U z.val).mp z.property).2 i) _ (EventuallyEq.refl _ _)
  exact component_ae U i (gradient U z)

def ofWeakHessian (q : Value (rank := rank) U) (D : Gradient (rank := rank) U)
    (H : Hessian (rank := rank) U) (hq : WeakGradient U q D)
    (hH : ∀ i : Fin 4, WeakGradient U (fun x => D x i) (row U i H)) : Space (rank := rank) U :=
  ⟨(q,D,H), (mem_graph_iff U _).mpr ⟨hq, fun i => SmoothWeakGradient.weakGradient_congr
    (hH i) (component_ae U i D).symm (EventuallyEq.refl _ _)⟩⟩

@[simp] theorem value_ofWeakHessian (q : Value (rank := rank) U) (D : Gradient (rank := rank) U)
    (H : Hessian (rank := rank) U) (hq : WeakGradient U q D)
    (hH : ∀ i : Fin 4, WeakGradient U (fun x => D x i) (row U i H)) :
    value U (ofWeakHessian U q D H hq hH) = q := rfl

@[simp] theorem gradient_ofWeakHessian (q : Value (rank := rank) U) (D : Gradient (rank := rank) U)
    (H : Hessian (rank := rank) U) (hq : WeakGradient U q D)
    (hH : ∀ i : Fin 4, WeakGradient U (fun x => D x i) (row U i H)) :
    gradient U (ofWeakHessian U q D H hq hH) = D := rfl

@[simp] theorem hessian_ofWeakHessian (q : Value (rank := rank) U) (D : Gradient (rank := rank) U)
    (H : Hessian (rank := rank) U) (hq : WeakGradient U q D)
    (hH : ∀ i : Fin 4, WeakGradient U (fun x => D x i) (row U i H)) :
    hessian U (ofWeakHessian U q D H hq hH) = H := rfl


theorem norm_value_le (z : Space (rank := rank) U) : ‖value U z‖ ≤ ‖z‖ :=
  norm_fst_le z.val

theorem norm_gradient_le (z : Space (rank := rank) U) : ‖gradient U z‖ ≤ ‖z‖ :=
  (norm_fst_le z.val.2).trans (norm_snd_le z.val)

theorem norm_hessian_le (z : Space (rank := rank) U) : ‖hessian U z‖ ≤ ‖z‖ :=
  (norm_snd_le z.val.2).trans (norm_snd_le z.val)

omit [IsFiniteMeasure (domainMeasure U)] in
theorem norm_component_le (i : Fin 4) (D : Gradient (rank := rank) U) : ‖component U i D‖ ≤ ‖D‖ := by
  have hp : ‖PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun v => by simpa only [one_mul, PiLp.proj_apply] using PiLp.norm_apply_le v i)
  exact ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).norm_compLp_le D).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (norm_nonneg D))

omit [IsFiniteMeasure (domainMeasure U)] in
theorem norm_row_le (i : Fin 4) (H : Hessian (rank := rank) U) : ‖row U i H‖ ≤ ‖H‖ := by
  have hp : ‖PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun v => by simpa only [one_mul, PiLp.proj_apply] using PiLp.norm_apply_le v i)
  exact ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) i).norm_compLp_le H).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (norm_nonneg H))

theorem weak_hessian_component (z : Space (rank := rank) U) (i : Fin 4) :
    WeakGradient U (component U i (gradient U z)) (row U i (hessian U z)) :=
  ((mem_graph_iff U z.val).mp z.property).2 i

end
end YangMillsUniqueness.Spatial.ThirdSobolevGraph
