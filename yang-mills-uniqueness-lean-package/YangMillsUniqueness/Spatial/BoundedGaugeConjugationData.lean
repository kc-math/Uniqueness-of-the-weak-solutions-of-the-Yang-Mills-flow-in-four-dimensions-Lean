import YangMillsUniqueness.Spatial.BoundedCriticalGaugeField
import YangMillsUniqueness.Spatial.BoundedNeumannPerturbationGraph
import YangMillsUniqueness.Analysis.FiniteMeasureFourToThree

/-!
# Actual conjugation data through a bounded W1,4 gauge

Bounded physical coefficients and their L3 divergence are mapped to actual
L4 coefficients and L3 product-rule sources. All maps in the physical data
are bounded linear maps. No W2,3 regularity of the fixed gauge is used.
-/

namespace YangMillsUniqueness.Spatial.BoundedGaugeConjugationData
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevProductDataLp
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} {r : ℝ}
abbrev Field (rank : ℕ) (r : ℝ) := BoundedCriticalH1Multiplier.Field rank (0 : Domain) r
abbrev Coefficient (rank : ℕ) (r : ℝ) := BoundedNeumannPerturbationGraph.Coefficient rank r

def component (i : Fin 4) : Coefficient rank r →L[ℝ]
    Lp (MatrixFiber rank) ∞ (domainMeasure (ball (0 : Domain) r)) :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).compLpL ∞ _
theorem component_ae (b : Coefficient rank r) (i : Fin 4) :
    component i b =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => b x i :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => MatrixFiber rank) i).coeFn_compLpL b

def boundedFlux (T S : Field rank r) : Coefficient rank r →L[ℝ] Coefficient rank r :=
  (SmoothMatrixMultiplier.rightCoefficients.holderL (domainMeasure (ball (0 : Domain) r)) ∞ ∞ ∞ S.value).comp
    (WeakMatrixProduct.leftCoefficients.holderL (domainMeasure (ball (0 : Domain) r)) ∞ ∞ ∞ T.value)
def flux (T S : Field rank r) : Coefficient rank r →L[ℝ] NeumannPerturbationGraph.Coefficient rank r :=
  (FiniteMeasureTop.lower (domainMeasure (ball (0 : Domain) r)) 4).comp (boundedFlux T S)

theorem boundedFlux_ae (T S : Field rank r) (b : Coefficient rank r) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i,
      boundedFlux T S b x i = T.value x*b x i*S.value x := by
  filter_upwards [SmoothMatrixMultiplier.rightCoefficients.coeFn_holder (r := (∞ : ℝ≥0∞)) S.value
      (WeakMatrixProduct.leftCoefficients.holderL (domainMeasure (ball (0 : Domain) r)) ∞ ∞ ∞ T.value b),
    WeakMatrixProduct.leftCoefficients.coeFn_holder (r := (∞ : ℝ≥0∞)) T.value b] with x hR hL
  intro i
  change boundedFlux T S b x = _ at hR
  change (WeakMatrixProduct.leftCoefficients.holderL (domainMeasure (ball (0 : Domain) r)) ∞ ∞ ∞ T.value b) x = _ at hL
  rw [hR]
  rw [SmoothMatrixMultiplier.rightCoefficients_apply,hL,WeakMatrixProduct.leftCoefficients_apply]
theorem flux_ae (T S : Field rank r) (b : Coefficient rank r) :
    ∀ᵐ x ∂domainMeasure (ball (0 : Domain) r), ∀ i,
      flux T S b x i = T.value x*b x i*S.value x := by
  filter_upwards [FiniteMeasureTop.lower_ae (domainMeasure (ball (0 : Domain) r)) 4 (boundedFlux T S b),
    boundedFlux_ae T S b] with x hl hb
  simpa only [flux,ContinuousLinearMap.comp_apply,hl] using hb

def leftCross (T S : Field rank r) (i : Fin 4) : Coefficient rank r →L[ℝ]
    Lp (MatrixFiber rank) 4 (domainMeasure (ball (0 : Domain) r)) :=
  ((mulLp (domainMeasure (ball (0 : Domain) r)) 4 ∞ 4).flip S.value).comp
    ((mulLp (domainMeasure (ball (0 : Domain) r)) 4 ∞ 4
      (BoundedCriticalH1Multiplier.component 0 T i)).comp (component i))
def rightCross (T S : Field rank r) (i : Fin 4) : Coefficient rank r →L[ℝ]
    Lp (MatrixFiber rank) 4 (domainMeasure (ball (0 : Domain) r)) :=
  (mulLp (domainMeasure (ball (0 : Domain) r)) ∞ 4 4 T.value).comp
    (((mulLp (domainMeasure (ball (0 : Domain) r)) ∞ 4 4).flip
      (BoundedCriticalH1Multiplier.component 0 S i)).comp (component i))
def cross (T S : Field rank r) : Coefficient rank r →L[ℝ] NeumannPerturbationGraph.Source rank r :=
  (FiniteMeasureFourToThree.lower (domainMeasure (ball (0 : Domain) r))).comp
    (∑ i : Fin 4, (leftCross T S i + rightCross T S i))
def sourceTerm (T S : Field rank r) : NeumannPerturbationGraph.Source rank r →L[ℝ]
    NeumannPerturbationGraph.Source rank r :=
  ((mulLp (domainMeasure (ball (0 : Domain) r)) 3 ∞ 3).flip S.value).comp
    (mulLp (domainMeasure (ball (0 : Domain) r)) ∞ 3 3 T.value)

theorem leftCross_ae (T S : Field rank r) (b : Coefficient rank r) (i : Fin 4) :
    leftCross T S i b =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => T.gradient x i*b x i*S.value x := by
  filter_upwards [mulLp_ae (domainMeasure (ball (0 : Domain) r)) 4 ∞ 4
      (mulLp (domainMeasure (ball (0 : Domain) r)) 4 ∞ 4
        (BoundedCriticalH1Multiplier.component 0 T i) (component i b)) S.value,
    mulLp_ae (domainMeasure (ball (0 : Domain) r)) 4 ∞ 4
      (BoundedCriticalH1Multiplier.component 0 T i) (component i b),
    BoundedCriticalH1Multiplier.component_ae 0 T i,component_ae b i] with x h1 h2 hT hb
  exact h1.trans (congrArg (· * S.value x) (h2.trans (congrArg₂ (· * ·) hT hb)))
theorem rightCross_ae (T S : Field rank r) (b : Coefficient rank r) (i : Fin 4) :
    rightCross T S i b =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => T.value x*(b x i*S.gradient x i) := by
  filter_upwards [mulLp_ae (domainMeasure (ball (0 : Domain) r)) ∞ 4 4 T.value
      (mulLp (domainMeasure (ball (0 : Domain) r)) ∞ 4 4 (component i b)
        (BoundedCriticalH1Multiplier.component 0 S i)),
    mulLp_ae (domainMeasure (ball (0 : Domain) r)) ∞ 4 4 (component i b)
      (BoundedCriticalH1Multiplier.component 0 S i),
    BoundedCriticalH1Multiplier.component_ae 0 S i,component_ae b i] with x h1 h2 hS hb
  exact h1.trans (congrArg (T.value x * ·) (h2.trans (congrArg₂ (· * ·) hb hS)))
theorem cross_ae (T S : Field rank r) (b : Coefficient rank r) :
    cross T S b =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => ∑ i : Fin 4,
      (T.gradient x i*b x i*S.value x+T.value x*(b x i*S.gradient x i)) := by
  have he : ∀ i : Fin 4, (leftCross T S i+rightCross T S i) b =ᵐ[domainMeasure (ball (0 : Domain) r)]
      fun x => T.gradient x i*b x i*S.value x+T.value x*(b x i*S.gradient x i) := by
    intro i
    filter_upwards [Lp.coeFn_add (leftCross T S i b) (rightCross T S i b),
      leftCross_ae T S b i,rightCross_ae T S b i] with x ha hl hr
    exact ha.trans (congrArg₂ (· + ·) hl hr)
  filter_upwards [FiniteMeasureFourToThree.lower_ae (domainMeasure (ball (0 : Domain) r))
      ((∑ i : Fin 4, (leftCross T S i+rightCross T S i)) b),
    HilbertArrayLp.lp_sum_ae (domainMeasure (ball (0 : Domain) r)) 4 Finset.univ
      (fun i => (leftCross T S i+rightCross T S i) b),ae_all_iff.mpr he] with x hl hs hi
  change ((FiniteMeasureFourToThree.lower _) ((∑ i : Fin 4, (leftCross T S i+rightCross T S i)) b)) x = _
  rw [hl]
  simp only [sum_apply] at *
  exact hs.trans (Finset.sum_congr rfl fun i _ => hi i)
theorem sourceTerm_ae (T S : Field rank r) (g : NeumannPerturbationGraph.Source rank r) :
    sourceTerm T S g =ᵐ[domainMeasure (ball (0 : Domain) r)] fun x => T.value x*g x*S.value x := by
  filter_upwards [mulLp_ae (domainMeasure (ball (0 : Domain) r)) 3 ∞ 3
      (mulLp (domainMeasure (ball (0 : Domain) r)) ∞ 3 3 T.value g) S.value,
    mulLp_ae (domainMeasure (ball (0 : Domain) r)) ∞ 3 3 T.value g] with x h1 h2
  exact h1.trans (congrArg (· * S.value x) h2)

end
end YangMillsUniqueness.Spatial.BoundedGaugeConjugationData
