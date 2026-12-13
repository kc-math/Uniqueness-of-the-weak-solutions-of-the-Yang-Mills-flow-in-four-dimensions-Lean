import YangMillsUniqueness.Geometry.IntrinsicPatchDensity
import YangMillsUniqueness.Spatial.HilbertArrayLp
import YangMillsUniqueness.Spatial.CompactChartOperator

/-! Actual continuous operator fields representing the volume-weighted
inverse-metric pairings. One-forms use one inverse metric and two-tensors
use two. No metric multiplier or pairing-continuity contract is assumed. -/

namespace YangMillsUniqueness.Geometry.ChartMetricPairingOperator
noncomputable section
open Bundle Manifold MeasureTheory Set Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric
open scoped Bundle ContDiff Topology BigOperators ENNReal
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2800000
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev One := HilbertArrayLp.Array (Fin 4) V
abbrev Two := HilbertArrayLp.Array (Fin 4) (One (V := V))

private theorem inner_single (A : One (V := V)) (i : Fin 4) (v : V) :
    inner ℝ A (HilbertArrayLp.single i v) = inner ℝ (A i) v := by
  simp [PiLp.inner_apply, HilbertArrayLp.single_apply, Pi.single_apply, apply_ite]

private def oneEntry (i j : Fin 4) : One (V := V) →L[ℝ] One (V := V) :=
  (HilbertArrayLp.single i).comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => V) j)

private def twoEntry (i j k l : Fin 4) : Two (V := V) →L[ℝ] Two (V := V) :=
  (HilbertArrayLp.single i).comp ((HilbertArrayLp.single k).comp
    ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => V) l).comp
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 4 => One (V := V)) j)))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Domain M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  (p : M)

def oneField (y : Domain) : One (V := V) →L[ℝ] One (V := V) :=
  ∑ i : Fin 4, ∑ j : Fin 4, (ChartMetricGram.density (metric p) y*(metric p y)⁻¹ i j) • oneEntry i j

def twoField (y : Domain) : Two (V := V) →L[ℝ] Two (V := V) :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
    (ChartMetricGram.density (metric p) y*((metric p y)⁻¹ i j*(metric p y)⁻¹ k l)) • twoEntry i j k l

theorem one_inner (y : Domain) (A B : One (V := V)) :
    inner ℝ A (oneField p y B) = ChartMetricGram.density (metric p) y*
      (∑ i : Fin 4, ∑ j : Fin 4, (metric p y)⁻¹ i j*inner ℝ (A i) (B j)) := by
  simp only [oneField,sum_apply,smul_apply,
    inner_sum,real_inner_smul_right,oneEntry,ContinuousLinearMap.comp_apply,PiLp.proj_apply,
    inner_single,Finset.mul_sum]
  simp only [mul_assoc]

theorem two_inner (y : Domain) (F H : Two (V := V)) :
    inner ℝ F (twoField p y H) = ChartMetricGram.density (metric p) y*
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        ((metric p y)⁻¹ i j*(metric p y)⁻¹ k l)*inner ℝ (F i k) (H j l)) := by
  simp only [twoField,sum_apply,smul_apply,
    inner_sum,real_inner_smul_right,twoEntry,ContinuousLinearMap.comp_apply,PiLp.proj_apply,
    inner_single,Finset.mul_sum]
  simp only [mul_assoc]

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]

theorem one_continuousOn : ContinuousOn (oneField (V := V) p) (chartAt Domain p).target := by
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  exact ((density_continuousOn p).mul (continuousOn_pi.mp
    (continuousOn_pi.mp (IntrinsicMetricPatch.Patch.inverse_continuousOn (p := p)) i) j)).smul continuousOn_const

theorem two_continuousOn : ContinuousOn (twoField (V := V) p) (chartAt Domain p).target := by
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  apply continuousOn_finsetSum
  intro k _
  apply continuousOn_finsetSum
  intro l _
  have hc (a b : Fin 4) := continuousOn_pi.mp
    (continuousOn_pi.mp (IntrinsicMetricPatch.Patch.inverse_continuousOn (p := p)) a) b
  exact ((density_continuousOn p).mul ((hc i j).mul (hc k l))).smul continuousOn_const

end
end YangMillsUniqueness.Geometry.ChartMetricPairingOperator
