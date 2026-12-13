import YangMillsUniqueness.Analysis.ConstructedCurvatureGeneratorCommutation

/-! The actual two-flow curvature time rate contains forcing curl and
curvature-generator commutators. Its connection perturbation acts on
the second physical forcing, rather than its generator derivative. -/
namespace YangMillsUniqueness.ConstructedCurvatureCommutatorDifference
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter WeakCoulombAlignment HilbertCurvature
open NativeCurvatureDualPairing
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A B : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F H : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W Z : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (U : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (V : ConstructedCoulombTemporal.Output G b r T ρ hT B H S₀ Z)
  (d : GlobalSmoothScalarProduct.Data) (hs : tsupport d.scalar.value⊆ball b r)
local notation "ν" => volume.restrict (Icc (0 : ℝ) T)
local notation "a₁" => ConstructedNativeCurvatureDualTime.connection U
local notation "a₂" => ConstructedNativeCurvatureDualTime.connection V
local notation "f₁" => ConstructedTemporalEvolutionFields.forcing U
local notation "f₂" => ConstructedTemporalEvolutionFields.forcing V

def error (i j : Fin 4) (t : ℝ) : StrongDual ℝ (GlobalSobolevGraph.Space rank) :=
  LocalizedNativeRateComparison.errorL b r d (a₁ t) (a₂ t) i j (f₂ t)

def commutator (i j : Fin 4) (t : ℝ) : StrongDual ℝ (GlobalSobolevGraph.Space rank) :=
  ConstructedCurvatureGeneratorCommutation.localized U d hs i j t-
    ConstructedCurvatureGeneratorCommutation.localized V d hs i j t

theorem rate_split (hr : 0<r) (i j : Fin 4) : ∀ᵐ t ∂ν,
    ConstructedLocalizedCurvatureDualPrimitive.rate U d hs i j t-
      ConstructedLocalizedCurvatureDualPrimitive.rate V d hs i j t=
        ConstructedCurvatureRateDecomposition.forcing U V d i j t+error U V d i j t+commutator U V d hs i j t := by
  filter_upwards [ConstructedCurvatureGeneratorCommutation.curvature_rate_eq U d hs hr i j,
    ConstructedCurvatureGeneratorCommutation.curvature_rate_eq V d hs hr i j] with t hU hV
  calc
    _ = (LocalizedNativeRateComparison.rateL b r d (a₁ t) i j (f₁ t)+
          ConstructedCurvatureGeneratorCommutation.localized U d hs i j t)-
        (LocalizedNativeRateComparison.rateL b r d (a₂ t) i j (f₂ t)+
          ConstructedCurvatureGeneratorCommutation.localized V d hs i j t) :=
      congrArg₂ (fun x y : StrongDual ℝ (GlobalSobolevGraph.Space rank) => x-y) hU hV
    _ = (LocalizedNativeRateComparison.rateL b r d (a₁ t) i j (f₁ t)-
          LocalizedNativeRateComparison.rateL b r d (a₂ t) i j (f₂ t))+commutator U V d hs i j t := by
      change (_+_)-(_+_)=(_-_)+(_-_)
      abel
    _ = _ := congrArg (fun R : StrongDual ℝ (GlobalSobolevGraph.Space rank) => R+commutator U V d hs i j t)
      (LocalizedNativeRateComparison.difference_apply b r d (a₁ t) (a₂ t) i j (f₁ t) (f₂ t))

theorem error_eq_difference (i j : Fin 4) (t : ℝ) : error U V d i j t=
    LocalizedNativeRateComparison.rateL b r d (a₁ t) i j (f₂ t)-
      LocalizedNativeRateComparison.rateL b r d (a₂ t) i j (f₂ t) := by
  have he := LocalizedNativeRateComparison.difference_apply b r d (a₁ t) (a₂ t) i j (f₂ t) (f₂ t)
  simpa only [error,sub_self,map_zero,zero_add] using he.symm

theorem error_memLp (i j : Fin 4) : MemLp (error U V d i j) 2 ν := by
  have hU := LocalizedNativeRateTime.rate_memLp b r d a₁
    (ConstructedNativeCurvatureDualTime.continuous_connection U).continuousOn
    (fun t => f₂ t) (Lp.memLp f₂) i j
  have hV := LocalizedNativeRateTime.rate_memLp b r d a₂
    (ConstructedNativeCurvatureDualTime.continuous_connection V).continuousOn
    (fun t => f₂ t) (Lp.memLp f₂) i j
  exact MemLp.ae_eq (Eventually.of_forall (fun t => (error_eq_difference U V d i j t).symm)) (hU.sub hV)

theorem commutator_memLp (hr : 0<r) (i j : Fin 4) : MemLp (commutator U V d hs i j) 2 ν :=
  (ConstructedCurvatureGeneratorCommutation.localized_memLp U d hs hr i j).sub
    (ConstructedCurvatureGeneratorCommutation.localized_memLp V d hs hr i j)

theorem norm_error_le (i j : Fin 4) (t : ℝ) : ‖error U V d i j t‖≤
    4*(SmoothBallSobolev.smoothConstant : ℝ)*‖GlobalSobolevScalarOperator.operator (rank := rank) d‖*
      ‖a₁ t-a₂ t‖*‖f₂ t‖ := LocalizedNativeRateComparison.norm_errorL_apply_le b r d _ _ i j _

def errorClass (i j : Fin 4) : Lp (StrongDual ℝ (GlobalSobolevGraph.Space rank)) 2 ν :=
  (error_memLp U V d i j).toLp (error U V d i j)

theorem errorClass_ae (i j : Fin 4) : errorClass U V d i j =ᵐ[ν] error U V d i j := MemLp.coeFn_toLp _

def commutatorClass (hr : 0<r) (i j : Fin 4) : Lp (StrongDual ℝ (GlobalSobolevGraph.Space rank)) 2 ν :=
  ConstructedCurvatureGeneratorCommutation.localizedClass U d hs hr i j-
    ConstructedCurvatureGeneratorCommutation.localizedClass V d hs hr i j

theorem commutatorClass_ae (hr : 0<r) (i j : Fin 4) :
    commutatorClass U V d hs hr i j =ᵐ[ν] commutator U V d hs i j :=
  EventuallyEq.trans (Lp.coeFn_sub _ _) (EventuallyEq.sub
    (ConstructedCurvatureGeneratorCommutation.localizedClass_ae U d hs hr i j)
    (ConstructedCurvatureGeneratorCommutation.localizedClass_ae V d hs hr i j))

theorem class_split (hr : 0<r) (i j : Fin 4) :
    ConstructedLocalizedCurvatureDualPrimitive.rateClass U d hs i j-
      ConstructedLocalizedCurvatureDualPrimitive.rateClass V d hs i j=
        ConstructedCurvatureRateDecomposition.forcingClass U V d i j+errorClass U V d i j+
          commutatorClass U V d hs hr i j := by
  apply Lp.ext
  have hleft := EventuallyEq.trans (Lp.coeFn_sub _ _) (EventuallyEq.sub
    (ConstructedLocalizedCurvatureDualPrimitive.rateClass_ae U d hs i j)
    (ConstructedLocalizedCurvatureDualPrimitive.rateClass_ae V d hs i j))
  have hpair := EventuallyEq.trans (Lp.coeFn_add _ _) (EventuallyEq.add
    (ConstructedCurvatureRateDecomposition.forcingClass_ae U V d i j) (errorClass_ae U V d i j))
  have hright := EventuallyEq.trans (Lp.coeFn_add _ _) (EventuallyEq.add hpair (commutatorClass_ae U V d hs hr i j))
  exact EventuallyEq.trans hleft (EventuallyEq.trans (rate_split U V d hs hr i j) (EventuallyEq.symm hright))

end
end YangMillsUniqueness.ConstructedCurvatureCommutatorDifference
