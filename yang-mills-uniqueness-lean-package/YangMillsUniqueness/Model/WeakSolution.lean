import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Support

/-!
# A temporal weak-solution interface

This records the weak time derivative, the flow's variational identity, and
curvature continuity. It does NOT yet realize the spaces as bundle-valued
Sobolev spaces on a closed four-manifold. Nor does it prove uniqueness.

The explicit interface is intended to prevent the eventual weak-solution
class from being weakened to arbitrary finite-energy distributional curves.
-/

open Set MeasureTheory

namespace YangMillsUniqueness.Model

variable {Conn H F Test H1 : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- To be constructed from the actual bundle and Riemannian geometry.

`Conn` will be admissible finite-curvature connections with an injective
coefficient map into `H`. This avoids assigning an L2 curvature to every L2
one-form. `H` will be the L2 space of one-forms, `F` the L2 space of two-forms,
`H1` the W1,2 initial connections, and `Test` the smooth spatial test forms.
The present interface by itself imposes no geometric laws on these maps.
-/
structure WeakFlowSetting (Conn H F Test H1 : Type*) where
  coefficient : Conn → H
  coefficient_injective : Function.Injective coefficient
  initialEmbedding : H1 → Conn
  curvature : Conn → F
  testEmbedding : Test → H
  covariantTestDerivative : Conn → Test → F

/-- Smooth scalar test functions compactly supported away from the time endpoints. -/
def IsTimeTest (T : ℝ) (η : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ Ioo 0 T

/-- A distributional time derivative specified through scalar Hilbert pairings. -/
def HasWeakTimeDerivative (A v : ℝ → H) (T : ℝ) : Prop :=
  ∀ (w : H) (η : ℝ → ℝ), IsTimeTest T η →
    (∫ t in Icc 0 T, inner ℝ (A t) w * deriv η t) =
      -(∫ t in Icc 0 T, inner ℝ (v t) w * η t)

/-- The temporal regularity and variational equation needed from a Struwe solution.

The geometric realization must additionally establish gauge regularity and
positive-time smoothness. Those properties are not disguised as proved fields.
-/
structure StruweTemporalSolution (S : WeakFlowSetting Conn H F Test H1) (A0 : H1) (T : ℝ) where
  connection : ℝ → Conn
  velocity : ℝ → H
  connection_continuous : ContinuousOn (fun t => S.coefficient (connection t)) (Icc 0 T)
  velocity_square_integrable : MemLp velocity 2 (volume.restrict (Icc 0 T))
  weak_time_derivative : HasWeakTimeDerivative (fun t => S.coefficient (connection t)) velocity T
  initial_value : connection 0 = S.initialEmbedding A0
  curvature_continuous : ContinuousOn (fun t => S.curvature (connection t)) (Icc 0 T)
  variational_integrable : ∀ ψ : Test,
    IntegrableOn (fun t =>
      inner ℝ (S.curvature (connection t)) (S.covariantTestDerivative (connection t) ψ))
        (Icc 0 T)
  variational_identity : ∀ (ψ : Test) (η : ℝ → ℝ), IsTimeTest T η →
    (∫ t in Icc 0 T,
      (inner ℝ (velocity t) (S.testEmbedding ψ) +
        inner ℝ (S.curvature (connection t)) (S.covariantTestDerivative (connection t) ψ)) *
          η t) = 0

/-- A proposition to prove after the setting is realized geometrically.

This is a definition of an open target, not a theorem and not an axiom.
It is not claimed for arbitrary `WeakFlowSetting`s.
-/
def TemporalUniquenessGoal (S : WeakFlowSetting Conn H F Test H1) : Prop :=
  ∀ (A0 : H1) (T : ℝ), 0 < T →
    ∀ (A B : StruweTemporalSolution S A0 T),
      ∀ t ∈ Icc 0 T, A.connection t = B.connection t

end YangMillsUniqueness.Model
