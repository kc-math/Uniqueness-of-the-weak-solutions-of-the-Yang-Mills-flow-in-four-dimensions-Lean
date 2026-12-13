import YangMillsUniqueness.Analysis.ConstructedNativeCurvatureDualPrimitive
import YangMillsUniqueness.Spatial.LocalizedCurvatureDualPairing

/-! The SAME actual global cutoff curvature has a literal primitive in
the global H1 dual. Its actual localized native rate has a genuine L2
time class. Every global H1 test is admitted for this time identity,
with the differentiated-cutoff contribution retained. No curvature
energy chain rule or physical curvature H1-time estimate is assumed. -/

namespace YangMillsUniqueness.ConstructedLocalizedCurvatureDualPrimitive
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment HilbertCurvature NativeCurvatureDualPairing
open scoped ENNReal ContDiff Topology
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2400000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (d : GlobalSmoothScalarProduct.Data) (hs : tsupport d.scalar.value⊆ball b r)
local notation "ν" => volume.restrict (Icc (0 : ℝ) T)
local notation "L" => LocalizedCurvatureDualPairing.localization (rank := rank) b r d hs
local notation "Tχ" => GlobalSobolevScalarOperator.supportedOperator (rank := rank) d b r (hs.trans ball_subset_closedBall)

def curvature (i j : Fin 4) (t : ℝ) : GlobalSobolevGraph.Value rank :=
  LocalizedCurvatureDualPairing.cutoffL (rank := rank) b r d i j (ConstructedCurvatureTestTimePrimitive.curvature O t)

def dualValue (i j : Fin 4) (t : ℝ) : StrongDual ℝ (GlobalSobolevGraph.Space rank) :=
  LocalizedCurvatureDualPairing.embed (rank := rank) (curvature O d i j t)

include hs in
theorem curvature_ae (i j : Fin 4) (t : ℝ) : curvature O d i j t =ᵐ[volume]
    fun x => d.scalar.value x • ConstructedCurvatureTestTimePrimitive.curvature O t x i j :=
  LocalizedCurvatureDualPairing.cutoffL_ae b r d hs i j _

theorem dualValue_eq (i j : Fin 4) (t : ℝ) : dualValue O d i j t=L (ConstructedNativeCurvatureDualPrimitive.curvature O i j t) :=
  (LocalizedCurvatureDualPairing.localization_value b r d hs i j _).symm

theorem dualValue_apply (i j : Fin 4) (t : ℝ) (z : GlobalSobolevGraph.Space rank) :
    dualValue O d i j t z=ConstructedNativeCurvatureDualPrimitive.curvature O i j t (Tχ z) := by
  rw [dualValue_eq O d hs]
  rfl

def rate (i j : Fin 4) (t : ℝ) : StrongDual ℝ (GlobalSobolevGraph.Space rank) :=
  L (ConstructedNativeCurvatureDualTime.rate O i j t)

theorem rate_memLp (i j : Fin 4) : MemLp (rate O d hs i j) 2 ν :=
  (ConstructedNativeCurvatureDualTime.rate_memLp O i j).continuousLinearMap_comp L

theorem rate_integrable (i j : Fin 4) : IntegrableOn (rate O d hs i j) (Icc 0 T) :=
  (rate_memLp O d hs i j).integrable (by norm_num)

def rateClass (i j : Fin 4) : Lp (StrongDual ℝ (GlobalSobolevGraph.Space rank)) 2 ν :=
  (L).compLpL 2 ν (ConstructedNativeCurvatureDualTime.rateClass O i j)

theorem rateClass_ae (i j : Fin 4) : rateClass O d hs i j =ᵐ[ν] rate O d hs i j :=
  LocalizedCurvatureDualPairing.localization_class_ae b r d hs _ _
    (ConstructedNativeCurvatureDualTime.rateClass_ae O i j)

theorem norm_rateClass_le (i j : Fin 4) : ‖rateClass O d hs i j‖≤
    LocalizedCurvatureDualPairing.localizationNorm (rank := rank) b r d hs*
      ConstructedNativeCurvatureDualTime.bound (ρ := ρ)*‖ConstructedNativeCurvatureDualTime.velocityClass O‖ := by
  apply (LocalizedCurvatureDualPairing.localization_class_norm_le b r d hs (ConstructedNativeCurvatureDualTime.rateClass O i j)).trans
  exact (mul_le_mul_of_nonneg_left (ConstructedNativeCurvatureDualTime.norm_rateClass_le O i j)
    (LocalizedCurvatureDualPairing.localizationNorm_nonneg b r d hs)).trans_eq
    (mul_assoc _ _ _).symm

theorem primitive (hr : 0<r) (i j : Fin 4) {t : ℝ} (ht : t∈Icc 0 T) :
    dualValue O d i j t-dualValue O d i j 0=∫ τ in Icc 0 t,rate O d hs i j τ := by
  apply ContinuousLinearMap.ext
  intro z
  let w := Tχ z
  have hp := congrArg (fun K : StrongDual ℝ (Test rank b r) => K w)
    (ConstructedNativeCurvatureDualPrimitive.primitive O hr i j ht)
  have hi := (ConstructedNativeCurvatureDualPrimitive.rate_integrable O i j).mono_set (Icc_subset_Icc le_rfl ht.2)
  have hχ := (rate_integrable O d hs i j).mono_set (Icc_subset_Icc le_rfl ht.2)
  calc
    _ = (ConstructedNativeCurvatureDualPrimitive.curvature O i j t-
        ConstructedNativeCurvatureDualPrimitive.curvature O i j 0) w := by
      rw [sub_apply,dualValue_apply O d hs,dualValue_apply O d hs,sub_apply]
    _ = (∫ τ in Icc 0 t,ConstructedNativeCurvatureDualTime.rate O i j τ) w := hp
    _ = ∫ τ in Icc 0 t,ConstructedNativeCurvatureDualTime.rate O i j τ w := ContinuousLinearMap.integral_apply hi w
    _ = ∫ τ in Icc 0 t,rate O d hs i j τ z := rfl
    _ = (∫ τ in Icc 0 t,rate O d hs i j τ) z := (ContinuousLinearMap.integral_apply hχ z).symm

theorem tested_weak_time_derivative (hr : 0<r) (i j : Fin 4) (z : GlobalSobolevGraph.Space rank) :
    Model.HasWeakTimeDerivative (fun t => inner ℝ (curvature O d i j t) (GlobalSobolevGraph.value z))
      (fun t => rate O d hs i j t z) T := by
  have he : (fun t => dualValue O d i j t z)=fun t =>
      ConstructedNativeCurvatureDualPrimitive.curvature O i j t (Tχ z) :=
    funext (fun t => dualValue_apply O d hs i j t z)
  change Model.HasWeakTimeDerivative (fun t => dualValue O d i j t z) _ T
  rw [he]
  exact ConstructedNativeCurvatureDualPrimitive.tested_weak_time_derivative O hr i j (Tχ z)

end
end YangMillsUniqueness.ConstructedLocalizedCurvatureDualPrimitive
