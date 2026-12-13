import YangMillsUniqueness.Spatial.OneFormWeakComponents
import YangMillsUniqueness.Spatial.OpenWeakCurvatureUniqueness

/-! Literal curl-plus-commutator L2 curvature of an actual H1 one-form
on any finite-volume open set when its value belongs to L4. This file
uses neither a Coulomb condition nor a ball boundary assumption. -/

namespace YangMillsUniqueness.Spatial.OpenOneFormCurvature
noncomputable section
open MeasureTheory Geometry Set Filter
open WeakCoulombAlignment HilbertCurvature WeakExterior
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1800000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} (U : Set Domain)

def entry (a b : Fin 4) : Lp (TensorFiber rank) 2 (domainMeasure U) →L[ℝ]
    Lp (MatrixFiber rank) 2 (domainMeasure U) :=
  (((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) b).comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) a)).compLpL 2 (domainMeasure U))

theorem entry_ae (a b : Fin 4) (D : Lp (TensorFiber rank) 2 (domainMeasure U)) :
    entry U a b D =ᵐ[domainMeasure U] fun x => D x a b :=
  ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) b).comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => CoefficientFiber rank) a)).coeFn_compLpL D

def curl (D : Lp (TensorFiber rank) 2 (domainMeasure U)) : Lp (TensorFiber rank) 2 (domainMeasure U) :=
  HilbertArrayLp.assemble (domainMeasure U) 2 (fun a =>
    HilbertArrayLp.assemble (domainMeasure U) 2 (fun b => entry U b a D-entry U a b D))

theorem curl_ae (D : Lp (TensorFiber rank) 2 (domainMeasure U)) :
    ∀ᵐ x ∂domainMeasure U, ∀ a b : Fin 4, curl U D x a b=D x b a-D x a b := by
  have houter := HilbertArrayLp.assemble_ae (domainMeasure U) 2 (fun a =>
    HilbertArrayLp.assemble (domainMeasure U) 2 (fun b => entry U b a D-entry U a b D))
  have hinner (a : Fin 4) := HilbertArrayLp.assemble_ae (domainMeasure U) 2
    (fun b => entry U b a D-entry U a b D)
  have hsub (a b : Fin 4) := Lp.coeFn_sub (entry U b a D) (entry U a b D)
  filter_upwards [houter,ae_all_iff.mpr hinner,
    ae_all_iff.mpr (fun a => ae_all_iff.mpr (hsub a)),
    ae_all_iff.mpr (fun a => ae_all_iff.mpr (entry_ae U a · D))] with x ho hi hs he
  intro a b
  change curl U D x=_ at ho
  rw [ho]
  change (HilbertArrayLp.assemble (domainMeasure U) 2 (fun b => entry U b a D-entry U a b D)) x b=_
  rw [hi a]
  change (entry U b a D-entry U a b D) x=_
  rw [hs a b]
  change entry U b a D x-entry U a b D x=_
  rw [he b a,he a b]

variable [IsFiniteMeasure (domainMeasure U)]
  (z : OneFormH1Space.Space (rank := rank) U)
  (h4 : MemLp (OneFormH1Space.value U z) 4 (domainMeasure U))

def four : Lp (CoefficientFiber rank) 4 (domainMeasure U) := h4.toLp (OneFormH1Space.value U z)

def curvature : Lp (TensorFiber rank) 2 (domainMeasure U) :=
  curl U (OneFormH1Space.derivative U z)+HilbertCurvature.bracket (domainMeasure U) (four U z h4) (four U z h4)

theorem curvature_ae : ∀ᵐ x ∂domainMeasure U, ∀ a b : Fin 4,
    curvature U z h4 x a b=OneFormH1Space.derivative U z x b a-OneFormH1Space.derivative U z x a b+
      ⁅OneFormH1Space.value U z x a,OneFormH1Space.value U z x b⁆ := by
  filter_upwards [Lp.coeFn_add (curl U (OneFormH1Space.derivative U z))
      (HilbertCurvature.bracket (domainMeasure U) (four U z h4) (four U z h4)),
    curl_ae U (OneFormH1Space.derivative U z),
    HilbertCurvature.bracket_ae (domainMeasure U) (four U z h4) (four U z h4),h4.coeFn_toLp]
      with x ha hc hb hv
  intro a b
  change curvature U z h4 x=_ at ha
  rw [ha]
  change curl U (OneFormH1Space.derivative U z) x a b+
    HilbertCurvature.bracket (domainMeasure U) (four U z h4) (four U z h4) x a b=_
  rw [hc a b,hb]
  change _+⁅four U z h4 x a,four U z h4 x b⁆=_
  change four U z h4 x=_ at hv
  rw [hv]

theorem weak_curvature : WeakCurvature U (OneFormH1Space.value U z) (curvature U z h4) := by
  apply (weakCurl_of_component_gradients (OneFormH1Space.value U z)
    (fun a x => OneFormH1Space.derivative U z x a)
    (OneFormWeakComponents.weakGradient U z)).congr Filter.EventuallyEq.rfl
  filter_upwards [curvature_ae U z h4] with x hx
  ext a b
  change OneFormH1Space.derivative U z x b a-OneFormH1Space.derivative U z x a b=
    curvature U z h4 x a b-⁅OneFormH1Space.value U z x a,OneFormH1Space.value U z x b⁆
  rw [hx a b]
  abel

theorem curvature_skew : ∀ᵐ x ∂domainMeasure U, ∀ a b : Fin 4,
    curvature U z h4 x a b= -curvature U z h4 x b a := by
  filter_upwards [curvature_ae U z h4] with x hx
  intro a b
  rw [hx a b,hx b a]
  change _-_+(_*_-_*_)= -(_-_+(_*_-_*_))
  abel

theorem curvature_unique (hU : IsOpen U) (F : Lp (TensorFiber rank) 2 (domainMeasure U))
    (hF : WeakCurvature U (OneFormH1Space.value U z) F) : curvature U z h4=F :=
  weakCurvature_unique_open U hU (OneFormH1Space.value U z) (curvature U z h4) F (weak_curvature U z h4) hF

end
end YangMillsUniqueness.Spatial.OpenOneFormCurvature
