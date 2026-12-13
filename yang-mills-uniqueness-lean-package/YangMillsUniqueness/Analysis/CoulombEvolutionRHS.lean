import YangMillsUniqueness.Analysis.SobolevTemporalGenerator
import YangMillsUniqueness.Spatial.OrthogonalCoefficientLimit

/-!
# An actual L2 right-hand side for the Coulomb evolution identity

Orthogonal conjugation of the physical velocity, the constructed spatial
generator derivative and the actual commutator all give Bochner L2
classes. The full coefficient formula and norm bound are proved. This
constructs the right-hand side; identifying it with the distributional
time derivative of the connection is a separate, still open step.
-/

namespace YangMillsUniqueness.CoulombEvolutionRHS

noncomputable section
open MeasureTheory Geometry Spatial Filter
open WeakCoulombAlignment OrthogonalCoefficientAction
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {Ω J : Type*} [MeasurableSpace Ω] [MeasurableSpace J]
    {μ : Measure Ω} (ν : Measure J)

def boundedConnection (a : J → Lp (CoefficientFiber rank) 4 μ) (hm : StronglyMeasurable a)
    (ρ : ℝ) (hb : ∀ᵐ t ∂ν, ‖a t‖ ≤ ρ) : Lp (Lp (CoefficientFiber rank) 4 μ) ∞ ν :=
  (memLp_top_of_bound hm.aestronglyMeasurable ρ hb).toLp a

theorem boundedConnection_ae (a : J → Lp (CoefficientFiber rank) 4 μ) (hm : StronglyMeasurable a)
    (ρ : ℝ) (hb : ∀ᵐ t ∂ν, ‖a t‖ ≤ ρ) : boundedConnection ν a hm ρ hb =ᵐ[ν] a := MemLp.coeFn_toLp _

theorem norm_boundedConnection_le (a : J → Lp (CoefficientFiber rank) 4 μ) (hm : StronglyMeasurable a)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hb : ∀ᵐ t ∂ν, ‖a t‖ ≤ ρ) : ‖boundedConnection ν a hm ρ hb‖ ≤ ρ := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  apply ENNReal.toReal_le_of_le_ofReal hρ
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [boundedConnection_ae ν a hm ρ hb, hb] with t ht hbound
  rw [ht]
  exact hbound

theorem memLp_conjugate (Q : J → Value (rank := rank) (μ := μ)) (hQ : StronglyMeasurable Q)
    (W : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν) :
    MemLp (fun t => action (Q t) (Q t) (W t)) 2 ν := by
  have hm := (OrthogonalCoefficientLimit.continuous_action (rank := rank) (μ := μ)).comp_stronglyMeasurable
    ((hQ.prodMk hQ).prodMk (Lp.stronglyMeasurable W))
  exact (Lp.memLp W).congr_norm hm.aestronglyMeasurable
    (Eventually.of_forall fun t => (norm_action (Q t) (Q t) (W t)).symm)

def conjugate (Q : J → Value (rank := rank) (μ := μ)) (hQ : StronglyMeasurable Q)
    (W : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν) : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν :=
  (memLp_conjugate ν Q hQ W).toLp (fun t => action (Q t) (Q t) (W t))

theorem conjugate_ae (Q : J → Value (rank := rank) (μ := μ)) (hQ : StronglyMeasurable Q)
    (W : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν) :
    conjugate ν Q hQ W =ᵐ[ν] fun t => action (Q t) (Q t) (W t) := MemLp.coeFn_toLp _

theorem norm_conjugate (Q : J → Value (rank := rank) (μ := μ)) (hQ : StronglyMeasurable Q)
    (W : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν) : ‖conjugate ν Q hQ W‖ = ‖W‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
  filter_upwards [conjugate_ae ν Q hQ W] with t ht
  rw [ht, norm_action]

def bracket (a : Lp (Lp (CoefficientFiber rank) 4 μ) ∞ ν)
    (s : Lp (Lp (MatrixFiber rank) 4 μ) 2 ν) : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν :=
  (WeakNeumannSolver.bracketL (rank := rank) μ).holderL ν ∞ 2 2 a s

theorem bracket_ae (a : Lp (Lp (CoefficientFiber rank) 4 μ) ∞ ν)
    (s : Lp (Lp (MatrixFiber rank) 4 μ) 2 ν) :
    bracket ν a s =ᵐ[ν] fun t => WeakNeumannSolver.bracketL (rank := rank) μ (a t) (s t) :=
  (WeakNeumannSolver.bracketL (rank := rank) μ).coeFn_holder (r := (2 : ℝ≥0∞)) a s

theorem norm_bracket_le (a : Lp (Lp (CoefficientFiber rank) 4 μ) ∞ ν)
    (s : Lp (Lp (MatrixFiber rank) 4 μ) 2 ν) : ‖bracket ν a s‖ ≤ 2*‖a‖*‖s‖ := by
  have hb : ‖WeakNeumannSolver.bracketL (rank := rank) μ‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro b
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    exact WeakNeumannSolver.norm_bracketL_le μ b v
  exact ((WeakNeumannSolver.bracketL (rank := rank) μ).norm_holder_apply_apply_le (r := (2 : ℝ≥0∞)) a s).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (norm_nonneg a)) (norm_nonneg s))

def rhs (Q : J → Value (rank := rank) (μ := μ)) (hQ : StronglyMeasurable Q)
    (W D : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν)
    (a : Lp (Lp (CoefficientFiber rank) 4 μ) ∞ ν)
    (s : Lp (Lp (MatrixFiber rank) 4 μ) 2 ν) : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν :=
  conjugate ν Q hQ W+D+bracket ν a s

theorem norm_rhs_le (Q : J → Value (rank := rank) (μ := μ)) (hQ : StronglyMeasurable Q)
    (W D : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν)
    (a : Lp (Lp (CoefficientFiber rank) 4 μ) ∞ ν)
    (s : Lp (Lp (MatrixFiber rank) 4 μ) 2 ν) :
    ‖rhs ν Q hQ W D a s‖ ≤ ‖W‖+‖D‖+2*‖a‖*‖s‖ := by
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans_eq (by rw [norm_conjugate])) (norm_bracket_le ν a s))

theorem rhs_ae (Q : J → Value (rank := rank) (μ := μ)) (hQ : StronglyMeasurable Q)
    (W D : Lp (Lp (CoefficientFiber rank) 2 μ) 2 ν)
    (a : Lp (Lp (CoefficientFiber rank) 4 μ) ∞ ν)
    (s : Lp (Lp (MatrixFiber rank) 4 μ) 2 ν) :
    ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, ∀ i,
      rhs ν Q hQ W D a s t x i = MatrixFiber.transpose ((Q t).val x)*W t x i*(Q t).val x+
        D t x i+⁅a t x i, s t x⁆ := by
  filter_upwards [Lp.coeFn_add (conjugate ν Q hQ W+D) (bracket ν a s),
    Lp.coeFn_add (conjugate ν Q hQ W) D, conjugate_ae ν Q hQ W, bracket_ae ν a s] with t ho hi hc hb
  change (conjugate ν Q hQ W+D+bracket ν a s) t = _ at ho
  change ∀ᵐ x ∂μ, ∀ i, (conjugate ν Q hQ W+D+bracket ν a s) t x i = _
  rw [ho]
  change ∀ᵐ x ∂μ, ∀ i, ((conjugate ν Q hQ W+D) t+bracket ν a s t) x i = _
  rw [hi]
  change ∀ᵐ x ∂μ, ∀ i, (conjugate ν Q hQ W t+D t+bracket ν a s t) x i = _
  rw [hc, hb]
  filter_upwards [Lp.coeFn_add (action (Q t) (Q t) (W t)+D t) (WeakNeumannSolver.bracketL (rank := rank) μ (a t) (s t)),
    Lp.coeFn_add (action (Q t) (Q t) (W t)) (D t), action_ae (Q t) (Q t) (W t),
    WeakNeumannSolver.bracketL_ae μ (a t) (s t)] with x hs hsum hact hbr
  intro i
  rw [hs]
  change (action (Q t) (Q t) (W t)+D t) x i+WeakNeumannSolver.bracketL (rank := rank) μ (a t) (s t) x i = _
  rw [hsum]
  change action (Q t) (Q t) (W t) x i+D t x i+WeakNeumannSolver.bracketL (rank := rank) μ (a t) (s t) x i = _
  rw [hact i, hbr, WeakNeumannSolver.coefficientBracket_apply]

end
end YangMillsUniqueness.CoulombEvolutionRHS
