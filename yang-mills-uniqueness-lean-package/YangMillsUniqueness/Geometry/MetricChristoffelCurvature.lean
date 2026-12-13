import YangMillsUniqueness.Geometry.CoordinateBianchi
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Actual metric Christoffel terms in curvature and Bianchi

The Christoffel formula uses the actual inverse metric and actual Frechet
derivatives of its entries. Symmetry is derived from the metric, including
for every positive-definite metric field. The one-form exterior curvature
and cyclic curvature derivative retain the exact cancellation of these
terms. This verifies coordinate identities; it does not construct the
manifold connection or a weak bundle integration-by-parts theorem.
-/

namespace YangMillsUniqueness.Geometry.MetricChristoffelCurvature
noncomputable section
open CoordinateCurvature
open scoped ContDiff BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1500000
variable {rank : ℕ}

abbrev MetricField := EuclideanFour → Matrix (Fin 4) (Fin 4) ℝ

def metricDerivative (g : MetricField) (x : EuclideanFour) (i j k : Fin 4) : ℝ :=
  fderiv ℝ (fun y => g y j k) x (EuclideanSpace.basisFun (Fin 4) ℝ i)

def christoffel (g : MetricField) (x : EuclideanFour) (k i j : Fin 4) : ℝ :=
  (1/2 : ℝ)*∑ l,(g x)⁻¹ k l*
    (metricDerivative g x i j l+metricDerivative g x j i l-metricDerivative g x l i j)

theorem metricDerivative_sym (g : MetricField)
    (hg : ∀ x i j,g x i j=g x j i) (x : EuclideanFour) (i j k : Fin 4) :
    metricDerivative g x i j k=metricDerivative g x i k j := by
  unfold metricDerivative
  rw [show (fun y => g y j k)=(fun y => g y k j) from funext (fun y => hg y j k)]

theorem christoffel_sym (g : MetricField)
    (hg : ∀ x i j,g x i j=g x j i) (x : EuclideanFour) (k i j : Fin 4) :
    christoffel g x k i j=christoffel g x k j i := by
  unfold christoffel
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [metricDerivative_sym g hg x l i j]
  ring

theorem metric_sym_of_posDef (g : MetricField) (hg : ∀ x,(g x).PosDef)
    (x : EuclideanFour) (i j : Fin 4) : g x i j=g x j i := by
  simpa only [star_trivial] using ((hg x).isHermitian.apply j i)

theorem christoffel_sym_of_posDef (g : MetricField) (hg : ∀ x,(g x).PosDef)
    (x : EuclideanFour) (k i j : Fin 4) :
    christoffel g x k i j=christoffel g x k j i :=
  christoffel_sym g (metric_sym_of_posDef g hg) x k i j

def derivativeOne (g : MetricField) (A : MatrixConnection rank)
    (x : EuclideanFour) (i j : Fin 4) : MatrixFiber rank :=
  derivativeArray A x i j-∑ k,christoffel g x k i j • A x k

def curvature (g : MetricField) (A : MatrixConnection rank)
    (x : EuclideanFour) (i j : Fin 4) : MatrixFiber rank :=
  derivativeOne g A x i j-derivativeOne g A x j i+⁅A x i,A x j⁆

theorem curvature_eq (g : MetricField) (hg : ∀ x i j,g x i j=g x j i)
    (A : MatrixConnection rank) (x : EuclideanFour) (i j : Fin 4) :
    curvature g A x i j=CoordinateCurvature.curvature A x i j := by
  unfold curvature derivativeOne
  simp only [christoffel_sym g hg x _ i j,CoordinateCurvature.curvature]
  abel

theorem curvature_eq_of_posDef (g : MetricField) (hg : ∀ x,(g x).PosDef)
    (A : MatrixConnection rank) (x : EuclideanFour) (i j : Fin 4) :
    curvature g A x i j=CoordinateCurvature.curvature A x i j :=
  curvature_eq g (metric_sym_of_posDef g hg) A x i j

def derivativeCurvature (g : MetricField) (A : MatrixConnection rank)
    (x : EuclideanFour) (i j k : Fin 4) : MatrixFiber rank :=
  CoordinateCovariant.derivative A (fun y => CoordinateCurvature.curvature A y j k) x i-
    (∑ l,christoffel g x l i j • CoordinateCurvature.curvature A x l k)-
    ∑ l,christoffel g x l i k • CoordinateCurvature.curvature A x j l

theorem bianchi (g : MetricField) (hg : ∀ x i j,g x i j=g x j i)
    (A : MatrixConnection rank) (hA : ∀ a,ContDiff ℝ ∞ (fun x => A x a))
    (x : EuclideanFour) (i j k : Fin 4) :
    derivativeCurvature g A x i j k+derivativeCurvature g A x j k i+
      derivativeCurvature g A x k i j=0 := by
  have hc (l : Fin 4) :
      christoffel g x l i j • CoordinateCurvature.curvature A x l k+
      christoffel g x l i k • CoordinateCurvature.curvature A x j l+
      christoffel g x l j k • CoordinateCurvature.curvature A x l i+
      christoffel g x l j i • CoordinateCurvature.curvature A x k l+
      christoffel g x l k i • CoordinateCurvature.curvature A x l j+
      christoffel g x l k j • CoordinateCurvature.curvature A x i l=0 := by
    rw [christoffel_sym g hg x l j i,christoffel_sym g hg x l k i,
      christoffel_sym g hg x l k j,CoordinateCurvature.curvature_skew A x k l,
      CoordinateCurvature.curvature_skew A x j l,CoordinateCurvature.curvature_skew A x i l]
    simp only [smul_neg]
    abel
  have hs := Finset.sum_eq_zero (s := Finset.univ) (fun l _ => hc l)
  simp only [Finset.sum_add_distrib] at hs
  have hb := CoordinateBianchi.bianchi A hA x i j k
  calc
    _ = (CoordinateCovariant.derivative A (fun y => CoordinateCurvature.curvature A y j k) x i+
        CoordinateCovariant.derivative A (fun y => CoordinateCurvature.curvature A y k i) x j+
        CoordinateCovariant.derivative A (fun y => CoordinateCurvature.curvature A y i j) x k)-
      ((∑ l,christoffel g x l i j • CoordinateCurvature.curvature A x l k)+
       (∑ l,christoffel g x l i k • CoordinateCurvature.curvature A x j l)+
       (∑ l,christoffel g x l j k • CoordinateCurvature.curvature A x l i)+
       (∑ l,christoffel g x l j i • CoordinateCurvature.curvature A x k l)+
       (∑ l,christoffel g x l k i • CoordinateCurvature.curvature A x l j)+
       (∑ l,christoffel g x l k j • CoordinateCurvature.curvature A x i l)) := by
      unfold derivativeCurvature
      abel
    _ = 0 := by rw [hb,hs,sub_self]

theorem bianchi_of_posDef (g : MetricField) (hg : ∀ x,(g x).PosDef)
    (A : MatrixConnection rank) (hA : ∀ a,ContDiff ℝ ∞ (fun x => A x a))
    (x : EuclideanFour) (i j k : Fin 4) :
    derivativeCurvature g A x i j k+derivativeCurvature g A x j k i+
      derivativeCurvature g A x k i j=0 :=
  bianchi g (metric_sym_of_posDef g hg) A hA x i j k

end
end YangMillsUniqueness.Geometry.MetricChristoffelCurvature
