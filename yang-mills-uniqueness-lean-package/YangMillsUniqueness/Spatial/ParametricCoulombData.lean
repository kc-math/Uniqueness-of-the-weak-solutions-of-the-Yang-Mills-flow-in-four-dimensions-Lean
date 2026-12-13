import YangMillsUniqueness.Spatial.NonlinearCoulombConnection

/-!
# Actual Holder products for variation of the connection

The connection variation is L4 and its genuine divergence is L3.
All three factors in the weighted divergence are actual Lp classes.
-/

namespace YangMillsUniqueness.Spatial.ParametricCoulombData
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment ThirdSobolevGraph NonlinearCoulombData ThirdSobolevProductDataLp
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ} (c : Domain) {r : ℝ} (hr : 0 < r)

def coefficientEntry (b : Coefficient rank c r) (T S : Space rank c r) (i : Fin 4) :
    MatrixThree rank c r :=
  mulLp (domainMeasure (ball c r)) 3 ∞ 3
    (mulLp (domainMeasure (ball c r)) 12 4 3 (ThirdSobolevDrift.componentL c hr i T)
      (coefficientComponent c i b)) (ThirdSobolevBounded.valueInfinityL c hr S) +
  mulLp (domainMeasure (ball c r)) ∞ 3 3 (ThirdSobolevBounded.valueInfinityL c hr T)
    (mulLp (domainMeasure (ball c r)) 4 12 3 (coefficientComponent c i b)
      (ThirdSobolevDrift.componentL c hr i S))

def coefficientTerm (b : Coefficient rank c r) (T S : Space rank c r) : MatrixThree rank c r :=
  ∑ i : Fin 4, coefficientEntry c hr b T S i

theorem coefficientEntry_ae (b : Coefficient rank c r) (T S : Space rank c r) (i : Fin 4) :
    coefficientEntry c hr b T S i =ᵐ[domainMeasure (ball c r)] fun x =>
      gradient (ball c r) T x i*b x i*value (ball c r) S x +
        value (ball c r) T x*(b x i*gradient (ball c r) S x i) := by
  let μ := domainMeasure (ball c r)
  let R := mulLp μ 12 4 3 (ThirdSobolevDrift.componentL c hr i T) (coefficientComponent c i b)
  let L := mulLp μ 4 12 3 (coefficientComponent c i b) (ThirdSobolevDrift.componentL c hr i S)
  filter_upwards [Lp.coeFn_add (mulLp μ 3 ∞ 3 R (ThirdSobolevBounded.valueInfinityL c hr S))
      (mulLp μ ∞ 3 3 (ThirdSobolevBounded.valueInfinityL c hr T) L),
    mulLp_ae μ 3 ∞ 3 R (ThirdSobolevBounded.valueInfinityL c hr S),
    mulLp_ae μ ∞ 3 3 (ThirdSobolevBounded.valueInfinityL c hr T) L,
    mulLp_ae μ 12 4 3 (ThirdSobolevDrift.componentL c hr i T) (coefficientComponent c i b),
    mulLp_ae μ 4 12 3 (coefficientComponent c i b) (ThirdSobolevDrift.componentL c hr i S),
    ThirdSobolevDrift.componentTwelve_gradient_ae c hr i T,
    ThirdSobolevDrift.componentTwelve_gradient_ae c hr i S,coefficientComponent_ae c b i,
    ThirdSobolevBounded.valueInfinityL_ae c hr T,ThirdSobolevBounded.valueInfinityL_ae c hr S]
      with x hsum hR hL hdR hdL hDT hDS hb hT hS
  change (mulLp μ 3 ∞ 3 R (ThirdSobolevBounded.valueInfinityL c hr S) +
    mulLp μ ∞ 3 3 (ThirdSobolevBounded.valueInfinityL c hr T) L) x = _
  rw [hsum]
  change mulLp μ 3 ∞ 3 R (ThirdSobolevBounded.valueInfinityL c hr S) x +
    mulLp μ ∞ 3 3 (ThirdSobolevBounded.valueInfinityL c hr T) L x = _
  exact congrArg₂ (· + ·)
    (hR.trans (congrArg₂ (· * ·) (hdR.trans (congrArg₂ (· * ·) hDT hb)) hS))
    (hL.trans (congrArg₂ (· * ·) hT (hdL.trans (congrArg₂ (· * ·) hb hDS))))

theorem coefficientTerm_ae (b : Coefficient rank c r) (T S : Space rank c r) :
    coefficientTerm c hr b T S =ᵐ[domainMeasure (ball c r)] fun x => ∑ i : Fin 4,
      (gradient (ball c r) T x i*b x i*value (ball c r) S x +
        value (ball c r) T x*(b x i*gradient (ball c r) S x i)) := by
  filter_upwards [HilbertArrayLp.lp_sum_ae (domainMeasure (ball c r)) 3 Finset.univ
    (fun i => coefficientEntry c hr b T S i),
    ae_all_iff.mpr (fun i => coefficientEntry_ae c hr b T S i)] with x hs hi
  exact hs.trans (Finset.sum_congr rfl fun i _ => hi i)

theorem coefficientTerm_eq (b : Coefficient rank c r) (T S : Space rank c r) :
    coefficientTerm c hr b T S = NonlinearCoulombConnection.coefficientExpansion c hr b T S := by
  apply Lp.ext
  exact (coefficientTerm_ae c hr b T S).trans
    (NonlinearCoulombConnection.coefficientExpansion_ae c hr b T S).symm

def sourceTerm (g : MatrixThree rank c r) (T S : Space rank c r) : MatrixThree rank c r :=
  mulLp (domainMeasure (ball c r)) 3 ∞ 3
    (mulLp (domainMeasure (ball c r)) ∞ 3 3 (ThirdSobolevBounded.valueInfinityL c hr T) g)
    (ThirdSobolevBounded.valueInfinityL c hr S)

theorem sourceTerm_ae (g : MatrixThree rank c r) (T S : Space rank c r) :
    sourceTerm c hr g T S =ᵐ[domainMeasure (ball c r)] fun x =>
      value (ball c r) T x*g x*value (ball c r) S x := by
  filter_upwards [mulLp_ae (domainMeasure (ball c r)) 3 ∞ 3
      (mulLp (domainMeasure (ball c r)) ∞ 3 3 (ThirdSobolevBounded.valueInfinityL c hr T) g)
      (ThirdSobolevBounded.valueInfinityL c hr S),
    mulLp_ae (domainMeasure (ball c r)) ∞ 3 3 (ThirdSobolevBounded.valueInfinityL c hr T) g,
    ThirdSobolevBounded.valueInfinityL_ae c hr T,ThirdSobolevBounded.valueInfinityL_ae c hr S]
      with x h1 h2 hT hS
  exact h1.trans (congrArg₂ (· * ·) (h2.trans (congrArg₂ (· * ·) hT rfl)) hS)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem coefficientTerm_analytic {b : V → Coefficient rank c r} {T S : V → Space rank c r} {v : V}
    (hb : AnalyticAt ℝ b v) (hT : AnalyticAt ℝ T v) (hS : AnalyticAt ℝ S v) :
    AnalyticAt ℝ (fun v => coefficientTerm c hr (b v) (T v) (S v)) v := by
  change AnalyticAt ℝ (∑ i : Fin 4, fun v => coefficientEntry c hr (b v) (T v) (S v) i) v
  apply Finset.analyticAt_sum
  intro i _
  have hb' := ((coefficientComponent (rank := rank) c i).analyticAt (b v)).comp hb
  have hDT := ((ThirdSobolevDrift.componentL (rank := rank) c hr i).analyticAt (T v)).comp hT
  have hDS := ((ThirdSobolevDrift.componentL (rank := rank) c hr i).analyticAt (S v)).comp hS
  have hTv := ((ThirdSobolevBounded.valueInfinityL (rank := rank) c hr).analyticAt (T v)).comp hT
  have hSv := ((ThirdSobolevBounded.valueInfinityL (rank := rank) c hr).analyticAt (S v)).comp hS
  have hR := ((mulLp (rank := rank) (domainMeasure (ball c r)) 12 4 3).analyticAt_bilinear
    (_, _)).comp (f := fun v => (ThirdSobolevDrift.componentL c hr i (T v),coefficientComponent c i (b v))) (hDT.prod hb')
  have hL := ((mulLp (rank := rank) (domainMeasure (ball c r)) 4 12 3).analyticAt_bilinear
    (_, _)).comp (f := fun v => (coefficientComponent c i (b v),ThirdSobolevDrift.componentL c hr i (S v))) (hb'.prod hDS)
  unfold coefficientEntry
  exact (((mulLp (rank := rank) (domainMeasure (ball c r)) 3 ∞ 3).analyticAt_bilinear (_, _)).comp
    (f := fun v => (mulLp (domainMeasure (ball c r)) 12 4 3 (ThirdSobolevDrift.componentL c hr i (T v)) (coefficientComponent c i (b v)),ThirdSobolevBounded.valueInfinityL c hr (S v))) (hR.prod hSv)).add
      (((mulLp (rank := rank) (domainMeasure (ball c r)) ∞ 3 3).analyticAt_bilinear (_, _)).comp
        (f := fun v => (ThirdSobolevBounded.valueInfinityL c hr (T v),mulLp (domainMeasure (ball c r)) 4 12 3 (coefficientComponent c i (b v)) (ThirdSobolevDrift.componentL c hr i (S v)))) (hTv.prod hL))

theorem sourceTerm_analytic {g : V → MatrixThree rank c r} {T S : V → Space rank c r} {v : V}
    (hg : AnalyticAt ℝ g v) (hT : AnalyticAt ℝ T v) (hS : AnalyticAt ℝ S v) :
    AnalyticAt ℝ (fun v => sourceTerm c hr (g v) (T v) (S v)) v := by
  have hTv := ((ThirdSobolevBounded.valueInfinityL (rank := rank) c hr).analyticAt (T v)).comp hT
  have hSv := ((ThirdSobolevBounded.valueInfinityL (rank := rank) c hr).analyticAt (S v)).comp hS
  have hL := ((mulLp (rank := rank) (domainMeasure (ball c r)) ∞ 3 3).analyticAt_bilinear (_, _)).comp
    (f := fun v => (ThirdSobolevBounded.valueInfinityL c hr (T v),g v)) (hTv.prod hg)
  exact ((mulLp (rank := rank) (domainMeasure (ball c r)) 3 ∞ 3).analyticAt_bilinear (_, _)).comp
    (f := fun v => (mulLp (domainMeasure (ball c r)) ∞ 3 3 (ThirdSobolevBounded.valueInfinityL c hr (T v)) (g v),ThirdSobolevBounded.valueInfinityL c hr (S v)))
    (hL.prod hSv)

end
end YangMillsUniqueness.Spatial.ParametricCoulombData
