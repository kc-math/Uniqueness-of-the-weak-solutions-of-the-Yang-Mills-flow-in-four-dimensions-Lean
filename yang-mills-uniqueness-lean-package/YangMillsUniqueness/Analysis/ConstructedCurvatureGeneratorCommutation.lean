import YangMillsUniqueness.Spatial.H1CovariantGeneratorCommutation
import YangMillsUniqueness.Analysis.ConstructedTemporalEvolutionFields
import YangMillsUniqueness.Analysis.ConstructedNativeCurvatureDualTime
import YangMillsUniqueness.Analysis.LocalizedNativeRateTime
import YangMillsUniqueness.Analysis.ConstructedCurvatureRateDecomposition

/-! The SAME constructed temporal generator satisfies actual weak
curvature commutation for all supported H1 tests. The localized
curvature-generator commutator has a genuine closed-interval L2 dual
time class and a quantitative bound by the actual generator derivative. -/
namespace YangMillsUniqueness.ConstructedCurvatureGeneratorCommutation
noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter WeakCoulombAlignment HilbertCurvature
open NativeCurvatureDualPairing
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
private theorem transfer_ae {E : Type*} {μ ν : Measure ℝ} {f g : ℝ → E}
    (hμ : μ=ν) (he : f =ᵐ[μ] g) : f =ᵐ[ν] g := by
  cases hμ
  exact he
variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
local notation "ν" => volume.restrict (Icc (0 : ℝ) T)

def native (i j : Fin 4) (t : ℝ) : StrongDual ℝ (Test rank b r) :=
  NativeCurvatureGeneratorDual.native b r
    (CurvatureScalarTestForms.tensorCoefficient b r i j (ConstructedCurvatureTestTimePrimitive.curvature O t))
    (O.temporal.critical t)

theorem native_commutation (hr : 0<r) (i j : Fin 4) : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    NativeCurvatureDualPairing.rateL b r (ConstructedNativeCurvatureDualTime.connection O t) i j
      (ConstructedTemporalEvolutionFields.covariant O t)=native O i j t := by
  have hsum := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
    (Lp.coeFn_add O.temporal.spatial (ConstructedTemporalEvolutionFields.bracket O))
  have hbracket := ae_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self)
    (ConstructedTemporalEvolutionFields.bracket_ae O)
  filter_upwards [ConstructedTemporalEvolutionFields.generator_weak_gradient O,
    O.critical_generator_ae,hsum,hbracket] with t hw hs hsum hB
  have hc : ConstructedTemporalEvolutionFields.covariant O t=O.temporal.spatial t+
      WeakNeumannSolver.bracketL (domainMeasure (ball b r))
        (ConstructedNativeCurvatureDualTime.connection O t) (O.temporal.critical t) :=
    hsum.trans (congrArg (fun X : NativeOne rank b r => O.temporal.spatial t+X) hB)
  exact (congrArg (NativeCurvatureDualPairing.rateL b r (ConstructedNativeCurvatureDualTime.connection O t) i j) hc).trans
    (H1CovariantGeneratorCommutation.representative b hr (O.generator t) (O.temporal.spatial t) hw
      (O.node (projIcc 0 T hT.le t)).connection (O.temporal.critical t) hs
      (ConstructedNativeCurvatureDualTime.connection_skew O t) i j)

variable (d : GlobalSmoothScalarProduct.Data) (hs : tsupport d.scalar.value⊆ball b r)

def localized (i j : Fin 4) (t : ℝ) : StrongDual ℝ (GlobalSobolevGraph.Space rank) :=
  LocalizedCurvatureDualPairing.localization (rank := rank) b r d hs (native O i j t)

theorem localized_commutation (hr : 0<r) (i j : Fin 4) : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    LocalizedNativeRateComparison.rateL b r d (ConstructedNativeCurvatureDualTime.connection O t) i j
      (ConstructedTemporalEvolutionFields.covariant O t)=localized O d hs i j t := by
  filter_upwards [native_commutation O hr i j] with t ht
  exact (congrArg (fun L : NativeOne rank b r →L[ℝ] StrongDual ℝ (GlobalSobolevGraph.Space rank) =>
      L (ConstructedTemporalEvolutionFields.covariant O t))
      (LocalizedNativeRateComparison.rateL_eq_localized b r d hs (ConstructedNativeCurvatureDualTime.connection O t) i j)).trans
    (congrArg (LocalizedCurvatureDualPairing.localization (rank := rank) b r d hs) ht)

theorem localized_commutation_closed (hr : 0<r) (i j : Fin 4) :
    (fun t => LocalizedNativeRateComparison.rateL b r d (ConstructedNativeCurvatureDualTime.connection O t) i j
      (ConstructedTemporalEvolutionFields.covariant O t)) =ᵐ[ν] localized O d hs i j := by
  have hμ : volume.restrict (Ioo (0 : ℝ) T)=volume.restrict (Icc (0 : ℝ) T) := Measure.restrict_congr_set Ioo_ae_eq_Icc
  exact transfer_ae hμ (localized_commutation O d hs hr i j)

theorem curvature_rate_eq (hr : 0<r) (i j : Fin 4) : ∀ᵐ t ∂ν,
    ConstructedLocalizedCurvatureDualPrimitive.rate O d hs i j t=
      LocalizedNativeRateComparison.rateL b r d (ConstructedNativeCurvatureDualTime.connection O t) i j
        (ConstructedTemporalEvolutionFields.forcing O t)+localized O d hs i j t := by
  filter_upwards [ConstructedTemporalEvolutionFields.velocity_eq O,localized_commutation_closed O d hs hr i j]
    with t hv hg
  exact (ConstructedCurvatureRateDecomposition.actual_rate_eq O d hs i j t).trans
    ((congrArg (LocalizedNativeRateComparison.rateL b r d (ConstructedNativeCurvatureDualTime.connection O t) i j) hv).trans
      (((LocalizedNativeRateComparison.rateL b r d (ConstructedNativeCurvatureDualTime.connection O t) i j).map_add
        (ConstructedTemporalEvolutionFields.forcing O t) (ConstructedTemporalEvolutionFields.covariant O t)).trans
        (congrArg (fun X : StrongDual ℝ (GlobalSobolevGraph.Space rank) =>
          LocalizedNativeRateComparison.rateL b r d (ConstructedNativeCurvatureDualTime.connection O t) i j
            (ConstructedTemporalEvolutionFields.forcing O t)+X) hg)))

theorem localized_memLp (hr : 0<r) (i j : Fin 4) : MemLp (localized O d hs i j) 2 ν :=
  MemLp.ae_eq (localized_commutation_closed O d hs hr i j)
    (LocalizedNativeRateTime.rate_memLp b r d (ConstructedNativeCurvatureDualTime.connection O)
      (ConstructedNativeCurvatureDualTime.continuous_connection O).continuousOn
      (fun t => ConstructedTemporalEvolutionFields.covariant O t)
      (Lp.memLp (ConstructedTemporalEvolutionFields.covariant O)) i j)

def localizedClass (hr : 0<r) (i j : Fin 4) : Lp (StrongDual ℝ (GlobalSobolevGraph.Space rank)) 2 ν :=
  (localized_memLp O d hs hr i j).toLp (localized O d hs i j)

theorem localizedClass_ae (hr : 0<r) (i j : Fin 4) : localizedClass O d hs hr i j =ᵐ[ν] localized O d hs i j :=
  MemLp.coeFn_toLp _

theorem localizedClass_eq_rateClass (hr : 0<r) (i j : Fin 4) : localizedClass O d hs hr i j=
    LocalizedNativeRateTime.classOf b r d (ConstructedNativeCurvatureDualTime.connection O)
      (ConstructedNativeCurvatureDualTime.continuous_connection O).continuousOn
      (fun t => ConstructedTemporalEvolutionFields.covariant O t)
      (Lp.memLp (ConstructedTemporalEvolutionFields.covariant O)) i j := by
  apply Lp.ext
  exact EventuallyEq.trans (localizedClass_ae O d hs hr i j) (EventuallyEq.symm
    (EventuallyEq.trans (LocalizedNativeRateTime.classOf_ae b r d (ConstructedNativeCurvatureDualTime.connection O)
      (ConstructedNativeCurvatureDualTime.continuous_connection O).continuousOn
      (fun t => ConstructedTemporalEvolutionFields.covariant O t)
      (Lp.memLp (ConstructedTemporalEvolutionFields.covariant O)) i j)
      (localized_commutation_closed O d hs hr i j)))

theorem norm_localizedClass_le (hr : 0<r) (i j : Fin 4) : ‖localizedClass O d hs hr i j‖≤
    LocalizedNativeRateTime.bound (T := T) b r d (ConstructedNativeCurvatureDualTime.connection O)
      (ConstructedNativeCurvatureDualTime.continuous_connection O).continuousOn*
      ‖ConstructedTemporalEvolutionFields.covariant O‖ := by
  have hX : (Lp.memLp (ConstructedTemporalEvolutionFields.covariant O)).toLp
      (fun t => ConstructedTemporalEvolutionFields.covariant O t)=ConstructedTemporalEvolutionFields.covariant O :=
    Lp.ext (MemLp.coeFn_toLp _)
  have hn := LocalizedNativeRateTime.norm_classOf_le b r d (ConstructedNativeCurvatureDualTime.connection O)
    (ConstructedNativeCurvatureDualTime.continuous_connection O).continuousOn
    (fun t => ConstructedTemporalEvolutionFields.covariant O t)
    (Lp.memLp (ConstructedTemporalEvolutionFields.covariant O)) i j
  exact (congrArg (fun R : Lp (StrongDual ℝ (GlobalSobolevGraph.Space rank)) 2 ν => ‖R‖)
    (localizedClass_eq_rateClass O d hs hr i j)).trans_le (hn.trans_eq
      (congrArg (fun X : Lp (NativeOne rank b r) 2 ν =>
        LocalizedNativeRateTime.bound (T := T) b r d (ConstructedNativeCurvatureDualTime.connection O)
          (ConstructedNativeCurvatureDualTime.continuous_connection O).continuousOn*‖X‖) hX))

theorem norm_localized_le (i j : Fin 4) (t : ℝ) : ‖localized O d hs i j t‖≤
    LocalizedCurvatureDualPairing.localizationNorm (rank := rank) b r d hs*
      (2*(SmoothBallSobolev.smoothConstant : ℝ)*
        ‖CurvatureScalarTestForms.tensorCoefficient b r i j (ConstructedCurvatureTestTimePrimitive.curvature O t)‖*
        ‖O.temporal.critical t‖) :=
  ((LocalizedCurvatureDualPairing.localization (rank := rank) b r d hs).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (NativeCurvatureGeneratorDual.norm_native_le b r _ _)
      (LocalizedCurvatureDualPairing.localizationNorm_nonneg b r d hs))

end
end YangMillsUniqueness.ConstructedCurvatureGeneratorCommutation
