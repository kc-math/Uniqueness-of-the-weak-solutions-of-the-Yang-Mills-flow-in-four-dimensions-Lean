import YangMillsUniqueness.Spatial.WeakBianchi
import YangMillsUniqueness.Geometry.CoordinateBianchi

/-! Genuine smooth coordinate curvature satisfies the literal weak
Bianchi equation on every domain. Compact integration by parts and the
proved pointwise Bianchi identity supply the equation; integrability of
all six tested terms is derived. -/

namespace YangMillsUniqueness.Spatial.SmoothWeakBianchi
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment HilbertCurvature
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 3000000
variable {rank : ℕ}

def connection (A : MatrixConnection rank) (x : Domain) : CoefficientFiber rank := WithLp.toLp 2 (A x)
def curvature (A : MatrixConnection rank) (x : Domain) : TensorFiber rank :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => CoordinateCurvature.curvature A x i j))

theorem holds (A : MatrixConnection rank) (hA : ∀ i,ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i))
    (U : Set Domain) : WeakBianchi.Holds U (connection A) (curvature A) := by
  intro φ hφ hc hs i j k
  have hg (p q : Fin 4) := SmoothWeakGradient.weakGradient_coordinateGradient
    ((CoordinateCovariant.contDiff_curvature A hA p q).of_le (by simp)) U
  obtain ⟨hi,hdi,hei⟩ := hg j k φ hφ hc hs i
  obtain ⟨hj,hdj,hej⟩ := hg k i φ hφ hc hs j
  obtain ⟨hk,hdk,hek⟩ := hg i j φ hφ hc hs k
  have hn (p q s : Fin 4) : Integrable
      (fun x => φ x • ⁅A x p,CoordinateCurvature.curvature A x q s⁆) (domainMeasure U) := by
    let C : MatrixFiber rank →L[ℝ] MatrixFiber rank →L[ℝ] MatrixFiber rank := Reuse.realCommutator
    have hm : Continuous (fun x => C (A x p) (CoordinateCurvature.curvature A x q s)) :=
      C.continuous₂.comp ((hA p).continuous.prodMk (CoordinateCovariant.contDiff_curvature A hA q s).continuous)
    exact ((hφ.continuous.smul hm).integrable_of_hasCompactSupport hc.smul_right).restrict
  have hpoint (x : Domain) :
      fderiv ℝ (fun y => CoordinateCurvature.curvature A y j k) x (EuclideanSpace.basisFun (Fin 4) ℝ i)+
      fderiv ℝ (fun y => CoordinateCurvature.curvature A y k i) x (EuclideanSpace.basisFun (Fin 4) ℝ j)+
      fderiv ℝ (fun y => CoordinateCurvature.curvature A y i j) x (EuclideanSpace.basisFun (Fin 4) ℝ k)=
      -(⁅A x i,CoordinateCurvature.curvature A x j k⁆+⁅A x j,CoordinateCurvature.curvature A x k i⁆+
        ⁅A x k,CoordinateCurvature.curvature A x i j⁆) := by
    have he := CoordinateBianchi.bianchi A hA x i j k
    dsimp only [CoordinateCovariant.derivative] at he
    apply eq_neg_iff_add_eq_zero.mpr
    calc
      _ = (fderiv ℝ (fun y => CoordinateCurvature.curvature A y j k) x (EuclideanSpace.basisFun (Fin 4) ℝ i)+
            ⁅A x i,CoordinateCurvature.curvature A x j k⁆)+
          (fderiv ℝ (fun y => CoordinateCurvature.curvature A y k i) x (EuclideanSpace.basisFun (Fin 4) ℝ j)+
            ⁅A x j,CoordinateCurvature.curvature A x k i⁆)+
          (fderiv ℝ (fun y => CoordinateCurvature.curvature A y i j) x (EuclideanSpace.basisFun (Fin 4) ℝ k)+
            ⁅A x k,CoordinateCurvature.curvature A x i j⁆) := by abel
      _ = 0 := he
  have heint :
      (∫ x,φ x • BallPoincare.coordinateGradient (fun y => CoordinateCurvature.curvature A y j k) x i ∂domainMeasure U)+
      (∫ x,φ x • BallPoincare.coordinateGradient (fun y => CoordinateCurvature.curvature A y k i) x j ∂domainMeasure U)+
      (∫ x,φ x • BallPoincare.coordinateGradient (fun y => CoordinateCurvature.curvature A y i j) x k ∂domainMeasure U)=
      -((∫ x,φ x • ⁅A x i,CoordinateCurvature.curvature A x j k⁆ ∂domainMeasure U)+
        (∫ x,φ x • ⁅A x j,CoordinateCurvature.curvature A x k i⁆ ∂domainMeasure U)+
        (∫ x,φ x • ⁅A x k,CoordinateCurvature.curvature A x i j⁆ ∂domainMeasure U)) := by
    rw [←integral_add hdi hdj]
    rw [←integral_add
      (f := fun x => φ x • BallPoincare.coordinateGradient (fun y => CoordinateCurvature.curvature A y j k) x i+
        φ x • BallPoincare.coordinateGradient (fun y => CoordinateCurvature.curvature A y k i) x j)
      (hdi.add hdj) hdk]
    rw [←integral_add (hn i j k) (hn j k i)]
    rw [←integral_add
      (f := fun x => φ x • ⁅A x i,CoordinateCurvature.curvature A x j k⁆+
        φ x • ⁅A x j,CoordinateCurvature.curvature A x k i⁆)
      ((hn i j k).add (hn j k i)) (hn k i j),←integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change φ x • (fderiv ℝ (fun y => CoordinateCurvature.curvature A y j k) x (EuclideanSpace.basisFun (Fin 4) ℝ i))+
        φ x • (fderiv ℝ (fun y => CoordinateCurvature.curvature A y k i) x (EuclideanSpace.basisFun (Fin 4) ℝ j))+
        φ x • (fderiv ℝ (fun y => CoordinateCurvature.curvature A y i j) x (EuclideanSpace.basisFun (Fin 4) ℝ k))=_
      rw [←smul_add,←smul_add,hpoint,smul_neg,smul_add,smul_add]
  simp only [connection,curvature,PiLp.toLp_apply]
  refine ⟨hi,hj,hk,hn i j k,hn j k i,hn k i j,?_⟩
  rw [hei,hej,hek,←neg_add,←neg_add,heint,neg_neg]

end
end YangMillsUniqueness.Spatial.SmoothWeakBianchi
