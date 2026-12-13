/- Adapted from the existing ApproxYangMills project, snapshot 2026-11-10.
See REUSE_PROVENANCE.json for exact source hashes and extraction scope. -/
import YangMillsUniqueness.Reuse.LpCommutator
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Actual curvature as a map on integral first-derivative data

The map `(A,D) ↦ D - Dᵀ + [A,A]` is constructed on genuine Lp spaces.
It is infinitely differentiable and has an explicit norm difference
bound. The input D is a first-derivative array. Its identification with the weak
spatial derivative of a Sobolev connection is not proved in this module.

For the Holder triple `(2p,2p,p)`, strong L^(2p) convergence of connections
and strong L^p convergence of their actual derivatives implies strong
L^p curvature convergence. These convergence hypotheses are not proved
for the finite flows. No Sobolev embedding or weak derivative theorem is
assumed or asserted here.
-/

namespace YangMillsUniqueness.Reuse

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace LpCurvature

set_option maxSynthPendingDepth 2
set_option maxHeartbeats 600000

variable {I V : Type*} [Fintype I] [NormedRing V] [InnerProductSpace ℝ V]

/-- Antisymmetrization of the actual derivative array, without a factor
of one half, exactly as in the coordinate curvature definition. -/
def antisymmetrize : (I → I → V) →L[ℝ] (I → I → V) :=
  ContinuousLinearMap.id ℝ (I → I → V) - ContinuousLinearMap.pi (fun i : I =>
    ContinuousLinearMap.pi (fun j : I =>
      (ContinuousLinearMap.proj i : (I → V) →L[ℝ] V).comp
        (ContinuousLinearMap.proj j : (I → I → V) →L[ℝ] (I → V))))

omit [Fintype I] in
@[simp] theorem antisymmetrize_apply (D : I → I → V) (i j : I) :
    antisymmetrize D i j = D i j - D j i := rfl

theorem norm_antisymmetrize_apply_le (D : I → I → V) :
    ‖antisymmetrize D‖ ≤ 2 * ‖D‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have hi : ‖D i j‖ ≤ ‖D‖ := (norm_le_pi_norm (D i) j).trans (norm_le_pi_norm D i)
  have hj : ‖D j i‖ ≤ ‖D‖ := (norm_le_pi_norm (D j) i).trans (norm_le_pi_norm D j)
  have h := (norm_sub_le (D i j) (D j i)).trans (add_le_add hi hj)
  simpa only [antisymmetrize_apply, two_mul] using h

theorem norm_antisymmetrize_le : ‖antisymmetrize (I := I) (V := V)‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) norm_antisymmetrize_apply_le

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (p r : ℝ≥0∞) [ENNReal.HolderTriple p p r] [Fact (1 ≤ p)] [Fact (1 ≤ r)]

/-- The actual curvature polynomial on Lebesgue classes of connection
coefficients and derivative arrays. -/
def curvatureOfJets (A : Lp (I → V) p μ) (D : Lp (I → I → V) r μ) : Lp (I → I → V) r μ :=
  (antisymmetrize (I := I) (V := V)).compLpL r μ D + LpCommutator.bracket (I := I) (V := V) μ p p r A A

theorem coeFn_curvatureOfJets (A : Lp (I → V) p μ) (D : Lp (I → I → V) r μ) :
    curvatureOfJets (I := I) (V := V) μ p r A D =ᵐ[μ] fun x i j => D x i j - D x j i + ⁅A x i, A x j⁆ := by
  filter_upwards [Lp.coeFn_add ((antisymmetrize (I := I) (V := V)).compLpL r μ D)
      (LpCommutator.bracket (I := I) (V := V) μ p p r A A),
    (antisymmetrize (I := I) (V := V)).coeFn_compLpL D,
    LpCommutator.coeFn_bracket μ p p r A A] with x hadd hD hA
  change (((antisymmetrize (I := I) (V := V)).compLpL r μ D) +
    LpCommutator.bracket (I := I) (V := V) μ p p r A A) x = _
  rw [hadd]
  funext i j
  simp only [Pi.add_apply, hD, hA, antisymmetrize_apply]

/-- The quadratic curvature map is smooth in the actual integral norms. -/
theorem contDiff_curvatureOfJets :
    ContDiff ℝ ∞ (fun z : Lp (I → V) p μ × Lp (I → I → V) r μ =>
      curvatureOfJets (I := I) (V := V) μ p r z.1 z.2) := by
  let L : Lp (I → I → V) r μ →L[ℝ] Lp (I → I → V) r μ :=
    (antisymmetrize (I := I) (V := V)).compLpL r μ
  let B : Lp (I → V) p μ →L[ℝ] Lp (I → V) p μ →L[ℝ] Lp (I → I → V) r μ :=
    LpCommutator.bracket (I := I) (V := V) μ p p r
  have hL : ContDiff ℝ ∞ (fun z : Lp (I → V) p μ × Lp (I → I → V) r μ => L z.2) :=
    L.contDiff.comp contDiff_snd
  have hB : ContDiff ℝ ∞ (fun z : Lp (I → V) p μ × Lp (I → I → V) r μ => B z.1) :=
    B.contDiff.comp contDiff_fst
  exact hL.add (hB.clm_apply contDiff_fst)

/-- Explicit norm stability, with constants independent of array size. -/
theorem norm_curvatureOfJets_sub_le
    (A A₀ : Lp (I → V) p μ) (D D₀ : Lp (I → I → V) r μ) :
    ‖curvatureOfJets (I := I) (V := V) μ p r A D - curvatureOfJets (I := I) (V := V) μ p r A₀ D₀‖ ≤
      2 * ‖D - D₀‖ + 2 * (‖A‖ + ‖A₀‖) * ‖A - A₀‖ := by
  have he : curvatureOfJets (I := I) (V := V) μ p r A D - curvatureOfJets (I := I) (V := V) μ p r A₀ D₀ =
      (antisymmetrize (I := I) (V := V)).compLpL r μ (D - D₀) +
        (LpCommutator.bracket (I := I) (V := V) μ p p r A A - LpCommutator.bracket (I := I) (V := V) μ p p r A₀ A₀) := by
    simp only [curvatureOfJets, map_sub]
    abel
  have hn : ‖(antisymmetrize (I := I) (V := V)).compLpL r μ (D - D₀)‖ ≤ 2 * ‖D - D₀‖ :=
    (((antisymmetrize (I := I) (V := V)).compLpL r μ).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right
        ((antisymmetrize (I := I) (V := V)).norm_compLpL_le.trans norm_antisymmetrize_le)
        (norm_nonneg _))
  rw [he]
  have h := (norm_add_le _ _).trans (add_le_add hn
    (LpCommutator.norm_bracket_sub_le μ p p r A A₀ A A₀))
  convert h using 1
  ring

/-- Strong convergence, expressed by vanishing norm differences, passes
through the curvature polynomial. No separate boundedness premise is needed. -/
theorem norm_curvatureOfJets_sub_tendsto_zero {α : Type*} {l : Filter α}
    (A : α → Lp (I → V) p μ) (A₀ : Lp (I → V) p μ)
    (D : α → Lp (I → I → V) r μ) (D₀ : Lp (I → I → V) r μ)
    (hA : Tendsto (fun n => ‖A n - A₀‖) l (𝓝 0))
    (hD : Tendsto (fun n => ‖D n - D₀‖) l (𝓝 0)) :
    Tendsto (fun n => ‖curvatureOfJets (I := I) (V := V) μ p r (A n) (D n) -
      curvatureOfJets (I := I) (V := V) μ p r A₀ D₀‖) l (𝓝 0) := by
  have hmajor : Tendsto (fun n => 2 * ‖D n - D₀‖ +
      (2 * (2 * ‖A₀‖ + 1)) * ‖A n - A₀‖) l (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hD.const_mul 2).add (hA.const_mul (2 * (2 * ‖A₀‖ + 1)))
  apply squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) ?_ hmajor
  filter_upwards [hA.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with n hn
  have hbound : ‖A n‖ ≤ ‖A₀‖ + 1 := by
    have ht := norm_sub_norm_le (A n) A₀
    linarith
  exact (norm_curvatureOfJets_sub_le μ p r (A n) A₀ (D n) D₀).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) _)

end LpCurvature

end

end YangMillsUniqueness.Reuse
