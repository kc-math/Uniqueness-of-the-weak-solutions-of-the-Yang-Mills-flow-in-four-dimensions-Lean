import YangMillsUniqueness.Analysis.ConstructedLocalizedCurvatureDualPrimitive
import YangMillsUniqueness.Analysis.ConstructedPositiveCurvatureRegularity
import YangMillsUniqueness.Analysis.HilbertTripleEnergy

/-! Apply the proved Hilbert-triple energy theorem to the SAME actual
localized constructed curvature and its literal dual time rate. The
spatial class is explicit; geometric realization is supplied separately. -/
namespace YangMillsUniqueness.ConstructedLocalizedCurvatureEnergy
noncomputable section
open MeasureTheory Geometry Spatial Gauge Set Metric Filter
open WeakCoulombAlignment HilbertCurvature
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
private theorem interval_same_rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} (R : ℝ → E) (Q : Lp E 2 (volume.restrict (Icc (0 : ℝ) T)))
    (hQ : Q =ᵐ[volume.restrict (Icc (0 : ℝ) T)] R) (ht : t∈Icc 0 T) :
    (∫ s in Icc 0 t,R s)=∫ s in 0..t,Q s := by
  have he : Q =ᵐ[volume.restrict (Icc (0 : ℝ) t)] R :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht.2) hQ
  calc
    _ = ∫ s in Icc 0 t,Q s := integral_congr_ae he.symm
    _ = ∫ s in Ioc 0 t,Q s := integral_Icc_eq_integral_Ioc
    _ = _ := (intervalIntegral.integral_of_le ht.1).symm

variable {rank : ℕ} {b : Domain} {r T ρ : ℝ} {G : ClosedMatrixGroup rank} {hT : 0<T}
  {A : C(Icc (0 : ℝ) T,Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r)))}
  {F : C(Icc (0 : ℝ) T,Lp (TensorFiber rank) 2 (domainMeasure (ball b r)))}
  {S₀ : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r))}
  {W : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball b r))) 2 (volume : Measure ℝ)}
  (O : ConstructedCoulombTemporal.Output G b r T ρ hT A F S₀ W)
  (d : GlobalSmoothScalarProduct.Data) (hs : tsupport d.scalar.value⊆ball b r)


theorem pivot_eq (i j : Fin 4) (t : ℝ) :
    HilbertTripleDuality.pivot (GlobalSobolevGraph.value (rank := rank))
      (ConstructedLocalizedCurvatureDualPrimitive.curvature O d i j t)=
        ConstructedLocalizedCurvatureDualPrimitive.dualValue O d i j t := rfl

theorem continuous_curvature (i j : Fin 4) :
    Continuous (ConstructedLocalizedCurvatureDualPrimitive.curvature O d i j) :=
  (LocalizedCurvatureDualPairing.cutoffL (rank := rank) b r d i j).continuous.comp
    (ConstructedPositiveCurvatureRegularity.continuous_curvature O)

theorem primitive_rateClass (hr : 0<r) (i j : Fin 4) {t : ℝ} (ht : t∈Icc 0 T) :
    HilbertTripleDuality.pivot (GlobalSobolevGraph.value (rank := rank))
      (ConstructedLocalizedCurvatureDualPrimitive.curvature O d i j t)-
    HilbertTripleDuality.pivot (GlobalSobolevGraph.value (rank := rank))
      (ConstructedLocalizedCurvatureDualPrimitive.curvature O d i j 0)=
        ∫ s in 0..t,ConstructedLocalizedCurvatureDualPrimitive.rateClass O d hs i j s := by
  change ConstructedLocalizedCurvatureDualPrimitive.dualValue O d i j t-
    ConstructedLocalizedCurvatureDualPrimitive.dualValue O d i j 0=_
  exact (ConstructedLocalizedCurvatureDualPrimitive.primitive O d hs hr i j ht).trans
    (interval_same_rate _ _ (ConstructedLocalizedCurvatureDualPrimitive.rateClass_ae O d hs i j) ht)

variable (hr : 0<r) (i j : Fin 4)
  (Q : Lp (GlobalSobolevGraph.Space rank) 2 (volume.restrict (Icc (0 : ℝ) T)))
  (hQ : (fun t => GlobalSobolevGraph.value (Q t)) =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
    ConstructedLocalizedCurvatureDualPrimitive.curvature O d i j)

include hs hr hQ in
theorem energy_between {s t : ℝ} (hsT : s∈Icc 0 T) (htT : t∈Icc 0 T) :
    ‖ConstructedLocalizedCurvatureDualPrimitive.curvature O d i j t‖^2-
      ‖ConstructedLocalizedCurvatureDualPrimitive.curvature O d i j s‖^2=
        2*∫ a in s..t,ConstructedLocalizedCurvatureDualPrimitive.rateClass O d hs i j a (Q a) :=
  HilbertTripleEnergy.energy_between (GlobalSobolevGraph.value (rank := rank)) _
    (continuous_curvature O d i j).continuousOn Q
    (ConstructedLocalizedCurvatureDualPrimitive.rateClass O d hs i j) hQ
    (fun _ ha => primitive_rateClass O d hs hr i j ha) hT hsT htT

include hs hr hQ in
theorem energy_absolutelyContinuous :
    PrimitiveWeakDerivative.AbsolutelyContinuousOnInterval
      (fun t => ‖ConstructedLocalizedCurvatureDualPrimitive.curvature O d i j t‖^2) 0 T :=
  HilbertTripleEnergy.energy_absolutelyContinuous (GlobalSobolevGraph.value (rank := rank)) _
    (continuous_curvature O d i j).continuousOn Q
    (ConstructedLocalizedCurvatureDualPrimitive.rateClass O d hs i j) hQ
    (fun _ ha => primitive_rateClass O d hs hr i j ha) hT

end
end YangMillsUniqueness.ConstructedLocalizedCurvatureEnergy
