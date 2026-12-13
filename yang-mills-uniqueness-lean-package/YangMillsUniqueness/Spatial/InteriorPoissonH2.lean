import YangMillsUniqueness.Spatial.WeakPoissonLocalization

/-!
# Constructed second weak derivatives on every inner ball

Every actual H1 solution with L2 distributional Laplacian on B_R has
L2 second weak derivatives on B_r for 0<r<R. The cutoff, the L2 localized
forcing and the second derivatives are constructed. This is interior
regularity only; no full-ball Neumann boundary regularity is claimed.
-/

namespace YangMillsUniqueness.Spatial.InteriorPoissonH2

noncomputable section
open MeasureTheory Geometry Set Filter Metric
open WeakCoulombAlignment WeakDivergence WeakPoissonCalculus WeakCutoff WeakPoissonLocalization
open scoped ENNReal Topology ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance finite_ball (c : Domain) (r : ℝ) : IsFiniteMeasure (domainMeasure (ball c r)) :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
variable {rank : ℕ}

theorem weakGradient_restrict {q : Domain → MatrixFiber rank} {D : Domain → CoefficientFiber rank}
    (hw : WeakGradient univ q D) (V : Set Domain) : WeakGradient V q D := by
  intro φ hφ hs hv i
  have ht := hw φ hφ hs (subset_univ _) i
  simp only [domainMeasure, Measure.restrict_univ] at ht
  have hz₁ (x : Domain) (hx : x ∉ V) : testDerivative φ x i • q x = 0 := by
    rw [testDerivative, fderiv_of_notMem_tsupport ℝ (fun h => hx (hv h)),
      zero_apply, zero_smul]
  have hz₂ (x : Domain) (hx : x ∉ V) : φ x • D x i = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hv h)), zero_smul]
  refine ⟨ht.1.restrict, ht.2.1.restrict, ?_⟩
  change (∫ x in V, testDerivative φ x i • q x) = -(∫ x in V, φ x • D x i)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz₁,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz₂]
  exact ht.2.2

def cutoff (c : Domain) {r R : ℝ} (hr : 0 < r) (hrR : r < R) : ContDiffBump c where
  rIn := r
  rOut := (r+R)/2
  rIn_pos := hr
  rIn_lt_rOut := by linarith

theorem cutoff_supported (c : Domain) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    tsupport (cutoff c hr hrR) ⊆ ball c R := by
  rw [ContDiffBump.tsupport_eq]
  exact closedBall_subset_ball (by change (r+R)/2 < R; linarith)

theorem cutoffGradient_eq_on_inner (c : Domain) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (q : Domain → MatrixFiber rank) (D : Domain → CoefficientFiber rank) {x : Domain} (hx : x ∈ ball c r) :
    cutoffGradient (cutoff c hr hrR) q D x = D x := by
  have he : (cutoff c hr hrR) =ᶠ[𝓝 x] (1 : Domain → ℝ) :=
    (cutoff c hr hrR).eventuallyEq_one_of_mem_ball hx
  have hv : (cutoff c hr hrR) x = 1 := he.eq_of_nhds
  have hd : fderiv ℝ (cutoff c hr hrR) x = 0 := by
    rw [he.fderiv_eq]
    change fderiv ℝ (fun _ : Domain => (1 : ℝ)) x = 0
    exact fderiv_const_apply 1
  ext i
  simp only [cutoffGradient_apply, testDerivative, hd, zero_apply,
    zero_smul, hv, one_smul, zero_add]

theorem exists_second_derivatives (c : Domain) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (q : Domain → MatrixFiber rank) (D : Domain → CoefficientFiber rank) (f : Domain → MatrixFiber rank)
    (hq : MemLp q 2 (domainMeasure (ball c R))) (hD : MemLp D 2 (domainMeasure (ball c R)))
    (hf : MemLp f 2 (domainMeasure (ball c R))) (hw : WeakGradient (ball c R) q D)
    (hdiv : HasDivergence (ball c R) D f) :
    let χ := cutoff c hr hrR
    let g := (localizedForcing_memLp measurableSet_ball χ.contDiff χ.hasCompactSupport
      (cutoff_supported c hr hrR) hq hD hf).toLp (localizedForcing χ q D f)
    ∃ H : Fin 4 → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)),
      ∀ i, WeakGradient (ball c r) (fun x => D x i) (H i) ∧ ‖H i‖ ≤ ‖g‖ := by
  intro χ g
  obtain ⟨HG, hHG⟩ := exists_cutoff_second_derivatives measurableSet_ball χ.contDiff χ.hasCompactSupport
    (cutoff_supported c hr hrR) hq hD hf hw hdiv
  let H (i : Fin 4) := LpToLpRestrictCLM Domain (CoefficientFiber rank) ℝ volume 2 (ball c r) (HG i)
  refine ⟨H, fun i => ⟨?_, ?_⟩⟩
  · apply SmoothWeakGradient.weakGradient_congr (weakGradient_restrict (hHG i).1 (ball c r)) _ _
    · filter_upwards [self_mem_ae_restrict measurableSet_ball] with x hx
      change cutoffGradient χ q D x i = D x i
      rw [cutoffGradient_eq_on_inner c hr hrR q D hx]
    · exact (LpToLpRestrictCLM_coeFn ℝ (ball c r) (HG i)).symm
  · exact (norm_Lp_toLp_restrict_le (ball c r) (HG i)).trans (hHG i).2

end
end YangMillsUniqueness.Spatial.InteriorPoissonH2
