import YangMillsUniqueness.Spatial.LocalizedCurvatureDualPairing
import YangMillsUniqueness.Spatial.BumpScalarProductData
import YangMillsUniqueness.Spatial.SmoothBallMultiplier

/-! Exact finite component norm identities for the SAME native cutoff
curvature tensor and its genuine global zero extensions. This connects
cross-component estimates to an actual tensor energy, without an
independent family of unrelated component representatives. -/
namespace YangMillsUniqueness.Spatial.CutoffCurvatureComponentNorm
noncomputable section
open MeasureTheory Geometry Set Metric Filter WeakCoulombAlignment HilbertCurvature
open NativeCurvatureDualPairing
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} (b : Domain) (r : ℝ)
local notation "μ" => domainMeasure (ball b r)
abbrev Pair := Fin 4×Fin 4

theorem component_integrable (F : NativeCurvature rank b r) (i j : Fin 4) :
    Integrable (fun x => ‖F x i j‖^2) μ := by
  have hi := L2.integrable_inner (𝕜 := ℝ) (CurvatureScalarTestForms.tensorCoefficient b r i j F)
    (CurvatureScalarTestForms.tensorCoefficient b r i j F)
  simp only [real_inner_self_eq_norm_sq] at hi
  apply hi.congr
  filter_upwards [CurvatureScalarTestForms.tensorCoefficient_ae b r i j F] with x he
  rw [he]

theorem norm_component_sq (F : NativeCurvature rank b r) (i j : Fin 4) :
    ‖CurvatureScalarTestForms.tensorCoefficient b r i j F‖^2=∫ x,‖F x i j‖^2 ∂μ :=
  (HilbertArrayLp.norm_sq_eq_integral μ _).trans (integral_congr_ae
    ((CurvatureScalarTestForms.tensorCoefficient_ae b r i j F).mono (fun _ he => congrArg (fun v : MatrixFiber rank => ‖v‖^2) he)))

theorem tensor_norm_sq (F : NativeCurvature rank b r) :
    ‖F‖^2=∑ α : Pair,‖CurvatureScalarTestForms.tensorCoefficient b r α.1 α.2 F‖^2 := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∫ x,‖F x‖^2 ∂μ := HilbertArrayLp.norm_sq_eq_integral μ F
    _ = ∫ x,∑ i : Fin 4,∑ j : Fin 4,‖F x i j‖^2 ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by simp only [PiLp.norm_sq_eq_of_L2])
    _ = ∑ i : Fin 4,∑ j : Fin 4,∫ x,‖F x i j‖^2 ∂μ := by
      rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ
        (fun j _ => component_integrable b r F i j))]
      exact Finset.sum_congr rfl (fun i _ => integral_finsetSum Finset.univ
        (fun j _ => component_integrable b r F i j))
    _ = _ := Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
      (fun j _ => (norm_component_sq b r F i j).symm))

variable {a : Domain} (χ : ContDiffBump a) (hχ : tsupport χ⊆ball b r)
  (F : NativeCurvature rank b r)

def native : NativeCurvature rank b r := SmoothBallMultiplier.multiply b r χ χ.continuous F

def component (i j : Fin 4) : GlobalSobolevGraph.Value rank :=
  LocalizedCurvatureDualPairing.cutoffL b r (BumpScalarProductData.data χ) i j F

include hχ in
theorem component_eq_extend (i j : Fin 4) : component b r χ F i j=
    LpZeroExtensionLinear.map volume (ball b r) measurableSet_ball 2
      (CurvatureScalarTestForms.tensorCoefficient b r i j (native b r χ F)) := by
  have hn : CurvatureScalarTestForms.tensorCoefficient b r i j (native b r χ F) =ᵐ[μ]
      fun x => χ x • F x i j := by
    filter_upwards [CurvatureScalarTestForms.tensorCoefficient_ae b r i j (native b r χ F),
      SmoothBallMultiplier.multiply_ae b r χ χ.continuous F] with x hc hm
    change native b r χ F x=_ at hm
    rw [hc,hm]
    rfl
  have hp := (ae_restrict_iff' measurableSet_ball).mp hn
  apply Lp.ext
  filter_upwards [LocalizedCurvatureDualPairing.cutoffL_ae b r (BumpScalarProductData.data χ) hχ i j F,
    LpZeroExtensionLinear.map_ae volume (ball b r) measurableSet_ball 2
      (CurvatureScalarTestForms.tensorCoefficient b r i j (native b r χ F)),hp] with x hc he hp
  change component b r χ F i j x=χ x • F x i j at hc
  rw [hc,he]
  by_cases hx : x∈ball b r
  · rw [indicator_of_mem hx _,hp hx]
  · have hz : χ x=0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hχ h))
    rw [indicator_of_notMem hx _,hz,zero_smul]

include hχ in
theorem component_norm (i j : Fin 4) : ‖component b r χ F i j‖=
    ‖CurvatureScalarTestForms.tensorCoefficient b r i j (native b r χ F)‖ := by
  rw [component_eq_extend b r χ hχ F i j,LpZeroExtensionLinear.norm_map]

include hχ in
theorem sum_component_sq : (∑ α : Pair,‖component b r χ F α.1 α.2‖^2)=‖native b r χ F‖^2 := by
  calc
    _ = ∑ α : Pair,‖CurvatureScalarTestForms.tensorCoefficient b r α.1 α.2 (native b r χ F)‖^2 :=
      Finset.sum_congr rfl (fun α _ => congrArg (fun v : ℝ => v^2) (component_norm b r χ hχ F α.1 α.2))
    _ = _ := (tensor_norm_sq b r (native b r χ F)).symm

end
end YangMillsUniqueness.Spatial.CutoffCurvatureComponentNorm
