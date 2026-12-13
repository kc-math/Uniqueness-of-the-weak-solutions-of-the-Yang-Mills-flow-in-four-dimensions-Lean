import YangMillsUniqueness.Analysis.WeakTimeDerivative
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Closed spatial constraints in actual Bochner L2 spaces

The orthogonal projection expresses almost-everywhere membership in a
closed Hilbert subspace as one bounded linear kernel on time-space L2.
Actual weak L2 limits preserve this constraint. This passes an entire
spatial Sobolev graph, without an uncountable intersection of null sets.
-/

namespace YangMillsUniqueness.L2ClosedSubmodule

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
variable {H Ω ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace Ω] (μ : Measure Ω)
    (K : Submodule ℝ H) [K.HasOrthogonalProjection]
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

def residual : Lp H 2 μ →L[ℝ] Lp H 2 μ :=
  (ContinuousLinearMap.id ℝ H-K.starProjection).compLpL 2 μ

theorem residual_ae (u : Lp H 2 μ) : residual μ K u =ᵐ[μ] fun x => u x-K.starProjection (u x) :=
  (ContinuousLinearMap.id ℝ H-K.starProjection).coeFn_compLpL u

def space : Submodule ℝ (Lp H 2 μ) := LinearMap.ker (residual μ K).toLinearMap

theorem mem_space_iff (u : Lp H 2 μ) : u ∈ space μ K ↔ ∀ᵐ x ∂μ, u x ∈ K := by
  change residual μ K u = 0 ↔ _
  constructor
  · intro he
    filter_upwards [residual_ae μ K u, Lp.coeFn_zero H 2 μ] with x hx hz
    simp only [Pi.zero_apply] at hz
    rw [he, hz] at hx
    exact K.starProjection_eq_self_iff.mp (eq_of_sub_eq_zero hx.symm).symm
  · intro hu
    apply Lp.ext
    filter_upwards [residual_ae μ K u, Lp.coeFn_zero H 2 μ, hu] with x hx hz hK
    simp only [Pi.zero_apply] at hz
    rw [hx, hz, K.starProjection_eq_self_iff.mpr hK, sub_self]

theorem isClosed_space : IsClosed (space μ K : Set (Lp H 2 μ)) :=
  ContinuousLinearMap.isClosed_ker (residual μ K)

def retract : Lp H 2 μ →L[ℝ] Lp K 2 μ := K.orthogonalProjectionOnto.compLpL 2 μ

theorem retract_ae (u : Lp H 2 μ) (hu : ∀ᵐ x ∂μ, u x ∈ K) :
    ∀ᵐ x ∂μ, (retract μ K u x : H) = u x := by
  filter_upwards [K.orthogonalProjectionOnto.coeFn_compLpL (p := 2) (μ := μ) u, hu] with x hx hK
  exact (congrArg (fun z : K => (z : H)) hx).trans (K.starProjection_eq_self_iff.mpr hK)

variable [CompleteSpace H]

theorem of_weak_limit {l : Filter ι} [NeBot l]
    {u : ι → Lp H 2 μ} {u₀ : Lp H 2 μ}
    (hu : ∀ᶠ n in l, ∀ᵐ x ∂μ, u n x ∈ K)
    (hw : ∀ Z : Lp H 2 μ, Tendsto (fun n => inner ℝ (u n) Z) l (𝓝 (inner ℝ u₀ Z))) :
    ∀ᵐ x ∂μ, u₀ x ∈ K := by
  have he : (fun n => residual μ K (u n)) =ᶠ[l] fun _ => (0 : Lp H 2 μ) :=
    hu.mono (fun n hn => (mem_space_iff μ K (u n)).mpr hn)
  have hs : Tendsto (fun n => residual μ K (u n)) l (𝓝 0) :=
    tendsto_const_nhds.congr' he.symm
  have hzero : residual μ K u₀ = 0 :=
    (WeakTimeDerivative.image_eq_of_weak_and_strong (residual μ K) hw hs).symm
  exact (mem_space_iff μ K u₀).mp hzero

end
end YangMillsUniqueness.L2ClosedSubmodule
