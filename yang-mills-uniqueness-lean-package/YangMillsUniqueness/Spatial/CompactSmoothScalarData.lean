import YangMillsUniqueness.Spatial.GlobalSmoothScalarProduct

/-! A smooth compact scalar function supplies its OWN finite value and
derivative bounds, hence genuine global completed-H1 multiplication
data. No multiplier norm or derivative bound is an application premise. -/
namespace YangMillsUniqueness.Spatial.CompactSmoothScalarData
noncomputable section
open MeasureTheory Geometry Set Filter WeakCoulombAlignment
open scoped ENNReal Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable (f : Domain → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)

def valueBound : ℝ := Classical.choose (hf.continuous.bounded_above_of_compact_support hc)

theorem value_le (x : Domain) : ‖f x‖≤valueBound f hf hc :=
  Classical.choose_spec (hf.continuous.bounded_above_of_compact_support hc) x

theorem valueBound_nonneg : 0≤valueBound f hf hc := (norm_nonneg (f 0)).trans (value_le f hf hc 0)

def derivativeBound : ℝ := Classical.choose
  (WeakCutoff.exists_scalarGradient_bound (hf.of_le (by simp)) hc)

theorem derivativeBound_nonneg : 0≤derivativeBound f hf hc :=
  (Classical.choose_spec (WeakCutoff.exists_scalarGradient_bound (hf.of_le (by simp)) hc)).1

theorem derivative_le (i : Fin 4) (x : Domain) : ‖testDerivative f x i‖≤derivativeBound f hf hc :=
  (PiLp.norm_apply_le (WeakCutoff.scalarGradient f x) i).trans
    ((Classical.choose_spec (WeakCutoff.exists_scalarGradient_bound (hf.of_le (by simp)) hc)).2 x)

def data : GlobalSmoothScalarProduct.Data where
  scalar := {
    value := f
    measurable := hf.continuous.aestronglyMeasurable
    bound := valueBound f hf hc
    nonneg := valueBound_nonneg f hf hc
    bounded := Eventually.of_forall (value_le f hf hc) }
  smooth := hf
  derivative := fun i => {
    value := fun x => testDerivative f x i
    measurable := ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
    bound := derivativeBound f hf hc
    nonneg := derivativeBound_nonneg f hf hc
    bounded := Eventually.of_forall (derivative_le f hf hc i) }
  derivative_eq := fun _ _ => rfl

theorem data_value : (data f hf hc).scalar.value=f := rfl

theorem data_derivative (i : Fin 4) : ((data f hf hc).derivative i).value=fun x => testDerivative f x i := rfl

end
end YangMillsUniqueness.Spatial.CompactSmoothScalarData
