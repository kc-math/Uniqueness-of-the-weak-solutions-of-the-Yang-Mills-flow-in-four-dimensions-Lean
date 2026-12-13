import YangMillsUniqueness.Spatial.ThirdSobolevProductData
import YangMillsUniqueness.Spatial.ThirdSobolevLogarithm
import YangMillsUniqueness.Spatial.ThirdSobolevExponentialPointwise
import YangMillsUniqueness.Spatial.CoulombDriftThree

/-!
# Actual L3 data for the nonlinear Coulomb divergence expression

The rough connection coefficient is only L4. Each term in the actual
divergence expansion is constructed by Holder multiplication from the
same W2,3 values, first derivatives and Hessians. This file does not yet
identify the expansion as a distributional divergence.
-/

namespace YangMillsUniqueness.Spatial.NonlinearCoulombData
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph ThirdSobolevProductDataLp
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 12) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
local instance : ENNReal.HolderTriple (4 : ℝ≥0∞) 12 3 := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num⟩
local instance : ENNReal.HolderTriple (12 : ℝ≥0∞) 4 3 := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num⟩
local instance : ENNReal.HolderTriple (6 : ℝ≥0∞) 6 3 := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

abbrev Space (rank : ℕ) (c : Domain) (r : ℝ) := ThirdSobolevGraph.Space (rank := rank) (ball c r)
abbrev MatrixThree (rank : ℕ) (c : Domain) (r : ℝ) := Lp (MatrixFiber rank) 3 (domainMeasure (ball c r))
abbrev Coefficient (rank : ℕ) (c : Domain) (r : ℝ) := Lp (CoefficientFiber rank) 4 (domainMeasure (ball c r))

def coefficientComponent (i : Fin 4) : Coefficient rank c r →L[ℝ]
    Lp (MatrixFiber rank) 4 (domainMeasure (ball c r)) :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).compLpL 4 (domainMeasure (ball c r))

theorem coefficientComponent_ae (a : Coefficient rank c r) (i : Fin 4) :
    coefficientComponent c i a =ᵐ[domainMeasure (ball c r)] fun x => a x i :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).coeFn_compLpL a

def derivativeRight (a : Coefficient rank c r) (i : Fin 4) : Space rank c r →L[ℝ] MatrixThree rank c r :=
  ((mulLp (rank := rank) (domainMeasure (ball c r)) 12 4 3).flip (coefficientComponent c i a)).comp
    (ThirdSobolevDrift.componentL c hr i)

def derivativeLeft (a : Coefficient rank c r) (i : Fin 4) : Space rank c r →L[ℝ] MatrixThree rank c r :=
  (mulLp (rank := rank) (domainMeasure (ball c r)) 4 12 3 (coefficientComponent c i a)).comp
    (ThirdSobolevDrift.componentL c hr i)

theorem derivativeRight_ae (a : Coefficient rank c r) (i : Fin 4) (u : Space rank c r) :
    derivativeRight c hr a i u =ᵐ[domainMeasure (ball c r)] fun x => gradient (ball c r) u x i*a x i := by
  filter_upwards [mulLp_ae (domainMeasure (ball c r)) 12 4 3
      (ThirdSobolevDrift.componentL c hr i u) (coefficientComponent c i a),
    ThirdSobolevDrift.componentTwelve_gradient_ae c hr i u,coefficientComponent_ae c a i] with x hp hD ha
  exact hp.trans (congrArg₂ (· * ·) hD ha)

theorem derivativeLeft_ae (a : Coefficient rank c r) (i : Fin 4) (u : Space rank c r) :
    derivativeLeft c hr a i u =ᵐ[domainMeasure (ball c r)] fun x => a x i*gradient (ball c r) u x i := by
  filter_upwards [mulLp_ae (domainMeasure (ball c r)) 4 12 3
      (coefficientComponent c i a) (ThirdSobolevDrift.componentL c hr i u),
    ThirdSobolevDrift.componentTwelve_gradient_ae c hr i u,coefficientComponent_ae c a i] with x hp hD ha
  exact hp.trans (congrArg₂ (· * ·) ha hD)

def entry (a : Coefficient rank c r) (i : Fin 4) :
    Space rank c r →L[ℝ] Space rank c r →L[ℝ] MatrixThree rank c r :=
  (mulLp (rank := rank) (domainMeasure (ball c r)) 3 ∞ 3).bilinearComp
    (derivativeRight c hr a i) (ThirdSobolevBounded.valueInfinityL c hr) +
  (mulLp (rank := rank) (domainMeasure (ball c r)) ∞ 3 3).bilinearComp
    (ThirdSobolevBounded.valueInfinityL c hr) (derivativeLeft c hr a i) +
  (mulLp (rank := rank) (domainMeasure (ball c r)) 6 6 3).bilinearComp
    (ThirdSobolevProductData.componentSix c hr i) (ThirdSobolevProductData.componentSix c hr i) +
  (mulLp (rank := rank) (domainMeasure (ball c r)) ∞ 3 3).bilinearComp
    (ThirdSobolevBounded.valueInfinityL c hr) (ThirdSobolevProductData.hessianComponent c i i)

theorem entry_ae (a : Coefficient rank c r) (i : Fin 4) (T S : Space rank c r) :
    entry c hr a i T S =ᵐ[domainMeasure (ball c r)] fun x =>
      gradient (ball c r) T x i*a x i*value (ball c r) S x +
      value (ball c r) T x*(a x i*gradient (ball c r) S x i) +
      gradient (ball c r) T x i*gradient (ball c r) S x i +
      value (ball c r) T x*hessian (ball c r) S x i i := by
  let μ := domainMeasure (ball c r)
  let R := mulLp (rank := rank) μ 3 ∞ 3 (derivativeRight c hr a i T) (ThirdSobolevBounded.valueInfinityL c hr S)
  let L := mulLp (rank := rank) μ ∞ 3 3 (ThirdSobolevBounded.valueInfinityL c hr T) (derivativeLeft c hr a i S)
  let Q := mulLp (rank := rank) μ 6 6 3 (ThirdSobolevProductData.componentSix c hr i T) (ThirdSobolevProductData.componentSix c hr i S)
  let H := mulLp (rank := rank) μ ∞ 3 3 (ThirdSobolevBounded.valueInfinityL c hr T) (ThirdSobolevProductData.hessianComponent c i i S)
  filter_upwards [Lp.coeFn_add (R+L+Q) H,Lp.coeFn_add (R+L) Q,Lp.coeFn_add R L,
    mulLp_ae μ 3 ∞ 3 (derivativeRight c hr a i T) (ThirdSobolevBounded.valueInfinityL c hr S),
    mulLp_ae μ ∞ 3 3 (ThirdSobolevBounded.valueInfinityL c hr T) (derivativeLeft c hr a i S),
    mulLp_ae μ 6 6 3 (ThirdSobolevProductData.componentSix c hr i T) (ThirdSobolevProductData.componentSix c hr i S),
    mulLp_ae μ ∞ 3 3 (ThirdSobolevBounded.valueInfinityL c hr T) (ThirdSobolevProductData.hessianComponent c i i S),
    derivativeRight_ae c hr a i T,derivativeLeft_ae c hr a i S,
    ThirdSobolevBounded.valueInfinityL_ae c hr T,ThirdSobolevBounded.valueInfinityL_ae c hr S,
    ThirdSobolevProductData.componentSix_ae c hr i T,ThirdSobolevProductData.componentSix_ae c hr i S,
    ThirdSobolevProductData.hessianComponent_ae c i i S] with x h1 h2 h3 hR hL hQ hH hdR hdL hT hS hDT hDS hHS
  change (R+L+Q+H) x = _
  rw [h1]
  change (R+L+Q) x+H x = _
  rw [h2]
  change (R+L) x+Q x+H x = _
  rw [h3]
  change R x+L x+Q x+H x = _
  have hRv : R x = gradient (ball c r) T x i*a x i*value (ball c r) S x :=
    hR.trans (congrArg₂ (· * ·) hdR hS)
  have hLv : L x = value (ball c r) T x*(a x i*gradient (ball c r) S x i) :=
    hL.trans (congrArg₂ (· * ·) hT hdL)
  have hQv : Q x = gradient (ball c r) T x i*gradient (ball c r) S x i :=
    hQ.trans (congrArg₂ (· * ·) hDT hDS)
  have hHv : H x = value (ball c r) T x*hessian (ball c r) S x i i :=
    hH.trans (congrArg₂ (· * ·) hT hHS)
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) hRv hLv) hQv) hHv

def expansion (a : Coefficient rank c r) : Space rank c r →L[ℝ] Space rank c r →L[ℝ] MatrixThree rank c r :=
  ∑ i : Fin 4, entry c hr a i

theorem expansion_ae (a : Coefficient rank c r) (T S : Space rank c r) :
    expansion c hr a T S =ᵐ[domainMeasure (ball c r)] fun x => ∑ i : Fin 4,
      (gradient (ball c r) T x i*a x i*value (ball c r) S x +
      value (ball c r) T x*(a x i*gradient (ball c r) S x i) +
      gradient (ball c r) T x i*gradient (ball c r) S x i +
      value (ball c r) T x*hessian (ball c r) S x i i) := by
  filter_upwards [HilbertArrayLp.lp_sum_ae (domainMeasure (ball c r)) 3 Finset.univ
      (fun i => entry c hr a i T S),ae_all_iff.mpr (fun i => entry_ae c hr a i T S)] with x hs hi
  change (∑ i : Fin 4, entry c hr a i T S) x = _
  exact hs.trans (Finset.sum_congr rfl fun i _ => hi i)

end
end YangMillsUniqueness.Spatial.NonlinearCoulombData
