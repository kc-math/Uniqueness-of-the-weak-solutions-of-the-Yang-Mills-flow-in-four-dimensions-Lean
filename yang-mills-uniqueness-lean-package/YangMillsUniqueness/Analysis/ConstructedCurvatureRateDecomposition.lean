import YangMillsUniqueness.Analysis.LocalizedNativeRateTime
import YangMillsUniqueness.Analysis.ConstructedTemporalEvolutionFields
import YangMillsUniqueness.Analysis.ConstructedLocalizedCurvatureDualPrimitive

/-! The SAME actual localized curvature-difference time rate splits
into transformed forcing, covariant temporal-generator, and connection
perturbation terms. All three have constructed genuine L2 dual time
classes; no formal curvature evolution or integrability is presumed. -/
namespace YangMillsUniqueness.ConstructedCurvatureRateDecomposition
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment HilbertCurvature NativeCurvatureDualPairing
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem three_classes_ae {E J : Type*} [NormedAddCommGroup E]
    [MeasurableSpace J] {μ : Measure J} (p q r : Lp E 2 μ) (f g h : J → E)
    (hp : p =ᵐ[μ] f) (hq : q =ᵐ[μ] g) (hr : r =ᵐ[μ] h) :
    p+q+r =ᵐ[μ] fun t => f t+g t+h t := by
  filter_upwards [Lp.coeFn_add (p+q) r,Lp.coeFn_add p q,hp,hq,hr] with t h₁ h₂ hf hg hh
  exact h₁.trans (congrArg₂ (fun x y : E => x+y) (h₂.trans (congrArg₂ (fun x y : E => x+y) hf hg)) hh)

variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A B : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F H : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W Z : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (U : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (V : ConstructedCoulombTemporal.Output G b r T ρ hT B H S₀ Z)
  (d : GlobalSmoothScalarProduct.Data)
local notation "ν" => volume.restrict (Icc (0 : ℝ) T)
local notation "a₁" => ConstructedNativeCurvatureDualTime.connection U
local notation "a₂" => ConstructedNativeCurvatureDualTime.connection V

def forcing (i j : Fin 4) (t : ℝ) : StrongDual ℝ (GlobalSobolevGraph.Space rank) :=
  LocalizedNativeRateComparison.rateL b r d (a₁ t) i j
    (ConstructedTemporalEvolutionFields.forcing U t-ConstructedTemporalEvolutionFields.forcing V t)

def generator (i j : Fin 4) (t : ℝ) : StrongDual ℝ (GlobalSobolevGraph.Space rank) :=
  LocalizedNativeRateComparison.rateL b r d (a₁ t) i j
    (ConstructedTemporalEvolutionFields.covariant U t-ConstructedTemporalEvolutionFields.covariant V t)

def error (i j : Fin 4) (t : ℝ) : StrongDual ℝ (GlobalSobolevGraph.Space rank) :=
  LocalizedNativeRateComparison.errorL b r d (a₁ t) (a₂ t) i j (V.temporal.velocity t)

theorem actual_rate_eq (hs : tsupport d.scalar.value⊆ball b r) (i j : Fin 4) (t : ℝ) :
    ConstructedLocalizedCurvatureDualPrimitive.rate U d hs i j t=
      LocalizedNativeRateComparison.rateL b r d (a₁ t) i j (U.temporal.velocity t) := by
  apply ContinuousLinearMap.ext
  intro z
  rfl

theorem rate_split (hs : tsupport d.scalar.value⊆ball b r) (i j : Fin 4) : ∀ᵐ t ∂ν,
    ConstructedLocalizedCurvatureDualPrimitive.rate U d hs i j t-
      ConstructedLocalizedCurvatureDualPrimitive.rate V d hs i j t=
        forcing U V d i j t+generator U V d i j t+error U V d i j t := by
  filter_upwards [ConstructedTemporalEvolutionFields.velocity_eq U,
    ConstructedTemporalEvolutionFields.velocity_eq V] with t hU hV
  have hvel : U.temporal.velocity t-V.temporal.velocity t=
      (ConstructedTemporalEvolutionFields.forcing U t-ConstructedTemporalEvolutionFields.forcing V t)+
      (ConstructedTemporalEvolutionFields.covariant U t-ConstructedTemporalEvolutionFields.covariant V t) := by
    rw [hU,hV]
    abel
  calc
    _ = LocalizedNativeRateComparison.rateL b r d (a₁ t) i j (U.temporal.velocity t-V.temporal.velocity t)+
        error U V d i j t :=
      (congrArg₂ (fun x y : StrongDual ℝ (GlobalSobolevGraph.Space rank) => x-y)
        (actual_rate_eq U d hs i j t) (actual_rate_eq V d hs i j t)).trans
        (LocalizedNativeRateComparison.difference_apply b r d _ _ i j _ _)
    _ = LocalizedNativeRateComparison.rateL b r d (a₁ t) i j
        ((ConstructedTemporalEvolutionFields.forcing U t-ConstructedTemporalEvolutionFields.forcing V t)+
          (ConstructedTemporalEvolutionFields.covariant U t-ConstructedTemporalEvolutionFields.covariant V t))+
        error U V d i j t := congrArg (fun X => LocalizedNativeRateComparison.rateL b r d (a₁ t) i j X+error U V d i j t) hvel
    _ = _ := congrArg (fun X : StrongDual ℝ (GlobalSobolevGraph.Space rank) => X+error U V d i j t)
      ((LocalizedNativeRateComparison.rateL b r d (a₁ t) i j).map_add _ _)

theorem forcing_memLp (i j : Fin 4) : MemLp (forcing U V d i j) 2 ν :=
  LocalizedNativeRateTime.rate_memLp b r d a₁ (ConstructedNativeCurvatureDualTime.continuous_connection U).continuousOn
    (fun t => ConstructedTemporalEvolutionFields.forcing U t-ConstructedTemporalEvolutionFields.forcing V t)
    ((Lp.memLp (ConstructedTemporalEvolutionFields.forcing U)).sub (Lp.memLp (ConstructedTemporalEvolutionFields.forcing V))) i j

theorem generator_memLp (i j : Fin 4) : MemLp (generator U V d i j) 2 ν :=
  LocalizedNativeRateTime.rate_memLp b r d a₁ (ConstructedNativeCurvatureDualTime.continuous_connection U).continuousOn
    (fun t => ConstructedTemporalEvolutionFields.covariant U t-ConstructedTemporalEvolutionFields.covariant V t)
    ((Lp.memLp (ConstructedTemporalEvolutionFields.covariant U)).sub (Lp.memLp (ConstructedTemporalEvolutionFields.covariant V))) i j

theorem error_eq_difference (i j : Fin 4) (t : ℝ) : error U V d i j t=
    LocalizedNativeRateComparison.rateL b r d (a₁ t) i j (V.temporal.velocity t)-
      LocalizedNativeRateComparison.rateL b r d (a₂ t) i j (V.temporal.velocity t) := by
  have he := LocalizedNativeRateComparison.difference_apply b r d (a₁ t) (a₂ t) i j
    (V.temporal.velocity t) (V.temporal.velocity t)
  simpa only [error,sub_self,map_zero,zero_add] using he.symm

theorem error_memLp (i j : Fin 4) : MemLp (error U V d i j) 2 ν := by
  have hU := LocalizedNativeRateTime.rate_memLp b r d a₁
    (ConstructedNativeCurvatureDualTime.continuous_connection U).continuousOn
    (fun t => V.temporal.velocity t) (ConstructedNativeCurvatureDualTime.velocity_memLp V) i j
  have hV := LocalizedNativeRateTime.rate_memLp b r d a₂
    (ConstructedNativeCurvatureDualTime.continuous_connection V).continuousOn
    (fun t => V.temporal.velocity t) (ConstructedNativeCurvatureDualTime.velocity_memLp V) i j
  exact MemLp.ae_eq (Eventually.of_forall (fun t => (error_eq_difference U V d i j t).symm)) (hU.sub hV)

def forcingClass (i j : Fin 4) : Lp (StrongDual ℝ (GlobalSobolevGraph.Space rank)) 2 ν :=
  (forcing_memLp U V d i j).toLp (forcing U V d i j)

def generatorClass (i j : Fin 4) : Lp (StrongDual ℝ (GlobalSobolevGraph.Space rank)) 2 ν :=
  (generator_memLp U V d i j).toLp (generator U V d i j)

def errorClass (i j : Fin 4) : Lp (StrongDual ℝ (GlobalSobolevGraph.Space rank)) 2 ν :=
  (error_memLp U V d i j).toLp (error U V d i j)

theorem forcingClass_ae (i j : Fin 4) : forcingClass U V d i j =ᵐ[ν] forcing U V d i j := MemLp.coeFn_toLp _
theorem generatorClass_ae (i j : Fin 4) : generatorClass U V d i j =ᵐ[ν] generator U V d i j := MemLp.coeFn_toLp _
theorem errorClass_ae (i j : Fin 4) : errorClass U V d i j =ᵐ[ν] error U V d i j := MemLp.coeFn_toLp _

theorem class_split (hs : tsupport d.scalar.value⊆ball b r) (i j : Fin 4) :
    ConstructedLocalizedCurvatureDualPrimitive.rateClass U d hs i j-
      ConstructedLocalizedCurvatureDualPrimitive.rateClass V d hs i j=
        forcingClass U V d i j+generatorClass U V d i j+errorClass U V d i j := by
  apply Lp.ext
  have hleft := EventuallyEq.trans (Lp.coeFn_sub
    (ConstructedLocalizedCurvatureDualPrimitive.rateClass U d hs i j)
    (ConstructedLocalizedCurvatureDualPrimitive.rateClass V d hs i j))
      (EventuallyEq.sub (ConstructedLocalizedCurvatureDualPrimitive.rateClass_ae U d hs i j)
        (ConstructedLocalizedCurvatureDualPrimitive.rateClass_ae V d hs i j))
  have hright := three_classes_ae _ _ _ _ _ _
    (forcingClass_ae U V d i j) (generatorClass_ae U V d i j) (errorClass_ae U V d i j)
  exact EventuallyEq.trans hleft (EventuallyEq.trans (rate_split U V d hs i j) (EventuallyEq.symm hright))

theorem norm_error_le (i j : Fin 4) (t : ℝ) : ‖error U V d i j t‖≤
    4*(SmoothBallSobolev.smoothConstant : ℝ)*‖GlobalSobolevScalarOperator.operator (rank := rank) d‖*
      ‖a₁ t-a₂ t‖*‖V.temporal.velocity t‖ :=
  LocalizedNativeRateComparison.norm_errorL_apply_le b r d _ _ i j _

end
end YangMillsUniqueness.ConstructedCurvatureRateDecomposition
