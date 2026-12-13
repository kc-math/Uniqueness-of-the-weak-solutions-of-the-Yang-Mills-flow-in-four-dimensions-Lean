import YangMillsUniqueness.Spatial.PolynomialNeumannCalculus
import YangMillsUniqueness.Geometry.CoordinateCurvature
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Actual scalar polynomial L2 density on Euclidean four-balls

The polynomial coordinate algebra separates the points of the compact
closed ball. Stone--Weierstrass and the proved density of bounded
continuous functions in L2 give density of the actual polynomial L2
classes on the open ball. No polynomial density premise is supplied.
-/

namespace YangMillsUniqueness.Spatial.PolynomialBallDensity
noncomputable section
open MeasureTheory Geometry Set Metric Filter MvPolynomial
open WeakCoulombAlignment PolynomialNeumannAlgebra PolynomialNeumannCalculus
open scoped ENNReal Topology BoundedContinuousFunction
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (r : ℝ) : IsFiniteMeasure (domainMeasure (ball (0 : Domain) r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

abbrev CompactBall (r : ℝ) := closedBall (0 : Domain) r
abbrev ScalarL2 (r : ℝ) := Lp ℝ 2 (domainMeasure (ball (0 : Domain) r))

def compactCoordinates (r : ℝ) (i : Fin 4) : C(CompactBall r, ℝ) :=
  ⟨fun x => x.val i, (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val⟩

def compactEvaluation (r : ℝ) : Poly (Fin 4) →ₐ[ℝ] C(CompactBall r, ℝ) :=
  MvPolynomial.aeval (compactCoordinates r)

theorem compactEvaluation_apply (r : ℝ) (p : Poly (Fin 4)) (x : CompactBall r) :
    compactEvaluation r p x = realize p x.val := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [compactEvaluation, realize, evaluate]
  | add p q hp hq => simp only [map_add, ContinuousMap.add_apply, hp, hq, realize, evaluate]
  | mul_X p i hp =>
      rw [map_mul, ContinuousMap.mul_apply, hp]
      have hx : compactEvaluation r (X i) x = x.val i := by simp [compactEvaluation, compactCoordinates]
      rw [hx]
      simp only [realize, evaluate, map_mul, eval_X]
      rfl

theorem separatesPoints (r : ℝ) : (compactEvaluation r).range.SeparatesPoints := by
  intro x y hxy
  have hi : ∃ i : Fin 4, x.val i ≠ y.val i := by
    by_contra hn
    push Not at hn
    apply hxy
    exact Subtype.ext (PiLp.ext hn)
  obtain ⟨i,hi⟩ := hi
  refine ⟨compactEvaluation r (X i), ⟨_, ⟨⟨X i,rfl⟩,rfl⟩⟩, ?_⟩
  simpa only [compactEvaluation, aeval_X, compactCoordinates, ContinuousMap.coe_mk] using hi

theorem compact_polynomial_dense (r : ℝ) : DenseRange (compactEvaluation r) := by
  have h := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (compactEvaluation r).range (separatesPoints r)
  change Dense ((compactEvaluation r).range : Set C(CompactBall r, ℝ))
  rw [dense_iff_closure_eq, ← Subalgebra.topologicalClosure_coe, h]
  rfl

theorem polynomial_memLp (r : ℝ) (p : Poly (Fin 4)) :
    MemLp (realize p) 2 (domainMeasure (ball (0 : Domain) r)) :=
  (CoordinateCurvature.memLp_restrict_compact (realize p) (contDiff_realize p).continuous
    (closedBall 0 r) (isCompact_closedBall 0 r) 2).mono_measure
    (Measure.restrict_mono ball_subset_closedBall le_rfl)

def polynomialL2 (r : ℝ) (p : Poly (Fin 4)) : ScalarL2 r :=
  (polynomial_memLp r p).toLp (realize p)

theorem polynomialL2_ae (r : ℝ) (p : Poly (Fin 4)) :
    polynomialL2 r p =ᵐ[domainMeasure (ball (0 : Domain) r)] realize p := MemLp.coeFn_toLp _

theorem bounded_continuous_mem_closure (r : ℝ) (g : Domain →ᵇ ℝ) :
    BoundedContinuousFunction.toLp 2 (domainMeasure (ball (0 : Domain) r)) ℝ g ∈
      closure (Set.range (polynomialL2 r)) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let μ := domainMeasure (ball (0 : Domain) r)
  let M : ℝ := (measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal⁻¹)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let δ := ε/(M+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let gc : C(CompactBall r, ℝ) := ⟨fun x => g x.val, g.continuous.comp continuous_subtype_val⟩
  obtain ⟨p,hp⟩ := (compact_polynomial_dense r).exists_dist_lt gc hδ
  have hp' : dist (compactEvaluation r p) gc < δ := by simpa only [dist_comm] using hp
  refine ⟨polynomialL2 r p, ⟨p,rfl⟩, ?_⟩
  have hb : ‖polynomialL2 r p - BoundedContinuousFunction.toLp 2 μ ℝ g‖ ≤ M*δ := by
    apply Lp.norm_le_of_ae_bound hδ.le
    filter_upwards [polynomialL2_ae r p, BoundedContinuousFunction.coeFn_toLp 2 μ ℝ g,
      Lp.coeFn_sub (polynomialL2 r p) (BoundedContinuousFunction.toLp 2 μ ℝ g),
      ae_restrict_mem (μ := (volume : Measure Domain)) measurableSet_ball] with x hpol hg hx hxball
    rw [hx]
    change ‖polynomialL2 r p x - BoundedContinuousFunction.toLp 2 μ ℝ g x‖ ≤ δ
    rw [hpol,hg]
    have he := ContinuousMap.dist_apply_le_dist (f := compactEvaluation r p) (g := gc) ⟨x,ball_subset_closedBall hxball⟩
    rw [compactEvaluation_apply] at he
    exact he.trans hp'.le
  rw [dist_eq_norm, norm_sub_rev]
  have hlt : M*δ < (M+1)*δ := mul_lt_mul_of_pos_right (by linarith) hδ
  have he : (M+1)*δ = ε := by dsimp [δ]; field_simp
  exact hb.trans_lt (hlt.trans_eq he)

theorem polynomialL2_denseRange (r : ℝ) : DenseRange (polynomialL2 r) := by
  have h := BoundedContinuousFunction.toLp_denseRange ℝ
    (domainMeasure (ball (0 : Domain) r)) (p := 2) ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  apply dense_iff_closure_eq.mpr
  apply Set.eq_univ_of_univ_subset
  rw [← h.closure_range]
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨g,rfl⟩
  exact bounded_continuous_mem_closure r g

end
end YangMillsUniqueness.Spatial.PolynomialBallDensity
