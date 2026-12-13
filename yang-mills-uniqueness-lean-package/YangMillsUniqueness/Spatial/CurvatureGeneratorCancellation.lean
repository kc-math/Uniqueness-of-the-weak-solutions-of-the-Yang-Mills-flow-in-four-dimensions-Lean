import YangMillsUniqueness.Spatial.NativeCurvatureGeneratorDual
import YangMillsUniqueness.Spatial.LocalizedCurvatureDualPairing

/-! Actual skew cancellation for the localized curvature-difference
energy test. The SAME H1 test value supplies both scalar cutoff factors;
the remaining term contains only the generator difference. -/
namespace YangMillsUniqueness.Spatial.CurvatureGeneratorCancellation
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment
open NativeCurvatureDualPairing
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ}

theorem skew_energy (F s : MatrixFiber rank) (hs : MatrixFiber.transpose s= -s) : inner ℝ ⁅F,s⁆ F=0 := by
  have he := SkewLieProjection.inner_commutator_skew s F F hs
  have hz : inner ℝ ⁅s,F⁆ F=0 := by
    have hsym : inner ℝ F ⁅s,F⁆=inner ℝ ⁅s,F⁆ F := real_inner_comm _ _
    linarith
  have hflip : ⁅F,s⁆= -⁅s,F⁆ := by
    simp only [Ring.lie_def]
    abel
  rw [hflip,inner_neg_left,hz,neg_zero]

theorem difference_energy (F H s t : MatrixFiber rank) (hs : MatrixFiber.transpose s= -s) :
    inner ℝ ⁅F,s⁆ (F-H)-inner ℝ ⁅H,t⁆ (F-H)=inner ℝ ⁅H,s-t⁆ (F-H) := by
  have he : ⁅F,s⁆-⁅H,t⁆=⁅F-H,s⁆+⁅H,s-t⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  rw [←inner_sub_left,he,inner_add_left,skew_energy (F-H) s hs,zero_add]

theorem weighted_difference_energy (F H s t : MatrixFiber rank) (c : ℝ) (hs : MatrixFiber.transpose s= -s) :
    inner ℝ F ⁅c • (c • (F-H)),MatrixFiber.transpose s⁆-
      inner ℝ H ⁅c • (c • (F-H)),MatrixFiber.transpose t⁆=c^2*inner ℝ ⁅H,s-t⁆ (F-H) := by
  rw [←CoulombDriftPairing.inner_commutator_test F s (c • (c • (F-H))),
    ←CoulombDriftPairing.inner_commutator_test H t (c • (c • (F-H))),smul_smul]
  simp only [real_inner_smul_right]
  rw [←mul_sub,difference_energy F H s t hs]
  ring

variable (b : Domain) (r : ℝ) (d : GlobalSmoothScalarProduct.Data) (hd : tsupport d.scalar.value⊆ball b r)
  (F H : Lp (MatrixFiber rank) 2 (domainMeasure (ball b r)))
  (s t : Lp (MatrixFiber rank) 4 (domainMeasure (ball b r)))
  (z : GlobalSobolevGraph.Space rank)
  (hz : GlobalSobolevGraph.value z =ᵐ[domainMeasure (ball b r)] fun x => d.scalar.value x • (F x-H x))
  (hskew : ∀ᵐ x ∂domainMeasure (ball b r),MatrixFiber.transpose (s x)= -s x)
local notation "μ" => domainMeasure (ball b r)
local notation "zχ" => GlobalSobolevScalarOperator.supportedOperator (rank := rank) d b r (hd.trans ball_subset_closedBall) z

def residual (x : Domain) : ℝ := d.scalar.value x^2*inner ℝ ⁅H x,s x-t x⁆ (F x-H x)

include hz hskew in
theorem integrand_ae : (fun x =>
    inner ℝ (F x) ⁅GlobalSobolevGraph.value (zχ).val x,MatrixFiber.transpose (s x)⁆-
      inner ℝ (H x) ⁅GlobalSobolevGraph.value (zχ).val x,MatrixFiber.transpose (t x)⁆) =ᵐ[μ]
    residual b r d F H s t := by
  filter_upwards [ae_restrict_of_ae (GlobalSobolevScalarOperator.value_ae d z),hz,hskew] with x hp hq hs
  have hvalue : GlobalSobolevGraph.value (zχ).val x=d.scalar.value x • (d.scalar.value x • (F x-H x)) :=
    hp.trans (congrArg (fun q : MatrixFiber rank => d.scalar.value x • q) hq)
  exact (congrArg (fun q : MatrixFiber rank => inner ℝ (F x) ⁅q,MatrixFiber.transpose (s x)⁆-
    inner ℝ (H x) ⁅q,MatrixFiber.transpose (t x)⁆) hvalue).trans
    (weighted_difference_energy (F x) (H x) (s x) (t x) (d.scalar.value x) hs)

include hd hz hskew in
theorem residual_integrable : Integrable (residual b r d F H s t) μ :=
  ((NativeCurvatureGeneratorDual.native_integrable b r F s zχ).sub
    (NativeCurvatureGeneratorDual.native_integrable b r H t zχ)).congr
    (integrand_ae b r d hd F H s t z hz hskew)

include hz hskew in
theorem localized_difference_eq :
    (LocalizedCurvatureDualPairing.localization (rank := rank) b r d hd (NativeCurvatureGeneratorDual.native b r F s)-
      LocalizedCurvatureDualPairing.localization (rank := rank) b r d hd (NativeCurvatureGeneratorDual.native b r H t)) z=
        ∫ x,residual b r d F H s t x ∂μ := by
  change NativeCurvatureGeneratorDual.native b r F s zχ-NativeCurvatureGeneratorDual.native b r H t zχ=_
  exact (congrArg₂ (fun a b : ℝ => a-b)
    (NativeCurvatureGeneratorDual.native_integral b r F s zχ)
    (NativeCurvatureGeneratorDual.native_integral b r H t zχ)).trans
    ((integral_sub (NativeCurvatureGeneratorDual.native_integrable b r F s zχ)
      (NativeCurvatureGeneratorDual.native_integrable b r H t zχ)).symm.trans
      (integral_congr_ae (integrand_ae b r d hd F H s t z hz hskew)))

include hd in
theorem cutoff_test_value (A B : NativeCurvature rank b r) (v : GlobalSobolevGraph.Space rank) (i j : Fin 4)
    (hv : GlobalSobolevGraph.value v=LocalizedCurvatureDualPairing.cutoffL (rank := rank) b r d i j (A-B)) :
    GlobalSobolevGraph.value v =ᵐ[μ] fun x => d.scalar.value x •
      (CurvatureScalarTestForms.tensorCoefficient b r i j A x-CurvatureScalarTestForms.tensorCoefficient b r i j B x) := by
  filter_upwards [ae_restrict_of_ae (LocalizedCurvatureDualPairing.cutoffL_ae (rank := rank) b r d hd i j (A-B)),
    Lp.coeFn_sub A B,CurvatureScalarTestForms.tensorCoefficient_ae b r i j A,
    CurvatureScalarTestForms.tensorCoefficient_ae b r i j B] with x hc hAB hA hB
  have hp := congrArg (fun Q : GlobalSobolevGraph.Value rank => Q x) hv
  have hcomp : (A-B) x i j=A x i j-B x i j := congrArg (fun T : HilbertCurvature.TensorFiber rank => T i j) hAB
  exact hp.trans (hc.trans (congrArg (fun q : MatrixFiber rank => d.scalar.value x • q)
    (hcomp.trans (congrArg₂ (fun p q : MatrixFiber rank => p-q) hA.symm hB.symm))))

end
end YangMillsUniqueness.Spatial.CurvatureGeneratorCancellation
