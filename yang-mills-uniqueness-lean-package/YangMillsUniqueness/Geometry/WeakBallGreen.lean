import YangMillsUniqueness.Geometry.BallDivergence
import YangMillsUniqueness.Spatial.WeakBallTrace

/-!
# Green's formula for actual weak Sobolev pairs

Every boundary value below is the trace constructed by full-ball smooth
density. Multiplication by the unit normal is a bounded operator on the
actual sphere L2 space. No boundary formula is included as a hypothesis.
-/

namespace YangMillsUniqueness.Geometry.WeakBallGreen

noncomputable section
open MeasureTheory Filter Set Metric Spatial
open WeakCoulombAlignment BallPoincare BallTraceEstimate WeakBallTrace
open scoped Topology ENNReal ContDiff
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

variable {rank : ℕ}

private theorem normalCoordinate_memLp (i : Fin 4) :
    MemLp (fun θ : UnitSphere => θ.1 i) ∞ sphereMeasure := by
  have hc : Continuous (fun θ : UnitSphere => θ.1 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp continuous_subtype_val
  apply memLp_top_of_bound hc.aestronglyMeasurable 1
  exact Eventually.of_forall fun θ => by
    have h := PiLp.norm_apply_le (p := (2 : ENNReal)) θ.1 i
    simpa only [mem_sphere_zero_iff_norm.1 θ.prop] using h

private def normalCoordinate (i : Fin 4) : Lp ℝ ∞ sphereMeasure :=
  (normalCoordinate_memLp i).toLp (fun θ => θ.1 i)

/-- Multiplication by the i-th component of the actual outward unit normal. -/
def normalMultiply (i : Fin 4) : BoundaryL2 rank →L[ℝ] BoundaryL2 rank :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL sphereMeasure ∞ 2 2 (normalCoordinate i)

theorem normalMultiply_ae (i : Fin 4) (v : BoundaryL2 rank) :
    normalMultiply i v =ᵐ[sphereMeasure] fun θ => θ.1 i • v θ := by
  have h := (ContinuousLinearMap.lsmul ℝ ℝ (E := MatrixFiber rank)).coeFn_holder
    (r := 2) (normalCoordinate i) v
  change normalMultiply i v =ᵐ[sphereMeasure] _ at h
  have he : normalCoordinate i =ᵐ[sphereMeasure] fun θ => θ.1 i :=
    (normalCoordinate_memLp i).coeFn_toLp
  filter_upwards [h, he] with θ hθ he
  simpa only [ContinuousLinearMap.lsmul_apply, he] using hθ

theorem normalMultiply_inner (i : Fin 4) (q v : BoundaryL2 rank) :
    inner ℝ q (normalMultiply i v) = inner ℝ (normalMultiply i q) v := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [normalMultiply_ae i q, normalMultiply_ae i v] with θ hq hv
  simp only [hq, hv, real_inner_smul_left, real_inner_smul_right]

/-- Converting genuine L2 representatives into their integral pairing. -/
theorem inner_eq_integral_of_ae {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {μ : Measure Ω}
    {q v : Lp V 2 μ} {f g : Ω → V}
    (hq : q =ᵐ[μ] f) (hv : v =ᵐ[μ] g) :
    inner ℝ q v = ∫ x, inner ℝ (f x) (g x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hq, hv] with x hx hy
  simp only [hx, hy]

/-- Directional Green identity for two globally C1 matrix fields. -/
theorem smooth_directional (c : Domain) {r : ℝ} (hr : 0 < r)
    (f g : Domain → MatrixFiber rank) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (i : Fin 4) :
    (∫ x in ball c r, inner ℝ (f x) (BallFluxSign.directional g i x)) +
      (∫ x in ball c r, inner ℝ (BallFluxSign.directional f i x) (g x)) =
      r ^ 3 * ∫ θ : UnitSphere, θ.1 i * inner ℝ (f (c + r • θ.1)) (g (c + r • θ.1))
        ∂sphereMeasure := by
  let F : Domain → Fin 4 → ℝ := fun x j => if j = i then inner ℝ (f x) (g x) else 0
  have hF (j : Fin 4) : ContDiff ℝ 1 (fun x => F x j) := by
    by_cases h : j = i
    · simpa only [F, ite_eq_left h] using hf.inner ℝ hg
    · simpa only [F, ite_eq_right h] using (contDiff_const : ContDiff ℝ 1 (fun _ : Domain => (0 : ℝ)))
  have hd (x : Domain) : BallFluxSign.divergence F x =
      inner ℝ (f x) (BallFluxSign.directional g i x) +
        inner ℝ (BallFluxSign.directional f i x) (g x) := by
    rw [BallFluxSign.divergence, Finset.sum_eq_single i]
    · simp only [F, ite_true]
      exact fderiv_inner_apply ℝ (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
        (BallFluxSign.e i)
    · intro j _ hji
      simp [F, hji, BallFluxSign.directional]
    · simp
  have hi (h : Domain → ℝ) (hh : Continuous h) : IntegrableOn h (ball c r) :=
    (hh.continuousOn.integrableOn_compact (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have h₁ : IntegrableOn (fun x => inner ℝ (f x) (BallFluxSign.directional g i x)) (ball c r) :=
    hi _ (hf.continuous.inner
    ((hg.continuous_fderiv (by simp)).clm_apply continuous_const))
  have h₂ : IntegrableOn (fun x => inner ℝ (BallFluxSign.directional f i x) (g x)) (ball c r) :=
    hi _ (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).inner hg.continuous)
  have h := BallDivergence.integral_divergence hF c hr
  simp_rw [hd] at h
  rw [integral_add h₁ h₂] at h
  simpa only [F, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h

/-- Green's formula for any two genuine weak L2 Sobolev pairs on the full
ball. All three pairings are continuous Hilbert-space pairings. -/
theorem directional (c : Domain) {r : ℝ} (hr : 0 < r)
    (q v : Lp (MatrixFiber rank) 2 (domainMeasure (ball c r)))
    (D G : Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hq : WeakGradient (ball c r) q D) (hv : WeakGradient (ball c r) v G) (i : Fin 4) :
    inner ℝ q (WeakSobolevClosed.coefficientProjection (ball c r) i G) +
      inner ℝ (WeakSobolevClosed.coefficientProjection (ball c r) i D) v =
      r ^ 3 * inner ℝ (trace c hr q D hq) (normalMultiply i (trace c hr v G hv)) := by
  obtain ⟨A⟩ := nonempty_smoothApproximation c hr q D hq
  obtain ⟨B⟩ := nonempty_smoothApproximation c hr v G hv
  let P := WeakSobolevClosed.coefficientProjection (rank := rank) (ball c r) i
  have hproj (n : ℕ) : P (B.gradient n) =ᵐ[domainMeasure (ball c r)]
      fun x => BallFluxSign.directional (B.field n) i x := by
    filter_upwards [WeakSobolevClosed.coefficientProjection_ae (ball c r) i (B.gradient n),
      B.gradient_ae n] with x hx hy
    rw [hx, hy]
    rfl
  have haproj (n : ℕ) : P (A.gradient n) =ᵐ[domainMeasure (ball c r)]
      fun x => BallFluxSign.directional (A.field n) i x := by
    filter_upwards [WeakSobolevClosed.coefficientProjection_ae (ball c r) i (A.gradient n),
      A.gradient_ae n] with x hx hy
    rw [hx, hy]
    rfl
  have hboundary (n : ℕ) : inner ℝ (A.boundary n) (normalMultiply i (B.boundary n)) =
      ∫ θ : UnitSphere, θ.1 i * inner ℝ (A.field n (c + r • θ.1))
        (B.field n (c + r • θ.1)) ∂sphereMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    have ha : A.boundary n =ᵐ[sphereMeasure] fun θ => A.field n (c + r • θ.1) :=
      smoothTrace_coe_ae c r (A.field n) ((A.smooth n).of_le (by simp))
    have hb : B.boundary n =ᵐ[sphereMeasure] fun θ => B.field n (c + r • θ.1) :=
      smoothTrace_coe_ae c r (B.field n) ((B.smooth n).of_le (by simp))
    filter_upwards [ha, hb, normalMultiply_ae i (B.boundary n)]
      with θ ha hb hm
    simp only [hm, ha, hb, real_inner_smul_right]
  have he (n : ℕ) : inner ℝ (A.value n) (P (B.gradient n)) +
      inner ℝ (P (A.gradient n)) (B.value n) =
        r ^ 3 * inner ℝ (A.boundary n) (normalMultiply i (B.boundary n)) := by
    rw [inner_eq_integral_of_ae (A.value_ae n) (hproj n),
      inner_eq_integral_of_ae (haproj n) (B.value_ae n), hboundary n]
    exact smooth_directional c hr (A.field n) (B.field n)
      ((A.smooth n).of_le (by simp)) ((B.smooth n).of_le (by simp)) i
  have hleft : Tendsto (fun n => inner ℝ (A.value n) (P (B.gradient n)) +
      inner ℝ (P (A.gradient n)) (B.value n)) atTop
      (𝓝 (inner ℝ q (P G) + inner ℝ (P D) v)) :=
    (A.value_tendsto.inner (P.continuous.tendsto G |>.comp B.gradient_tendsto)).add
      ((P.continuous.tendsto D |>.comp A.gradient_tendsto).inner B.value_tendsto)
  have hright : Tendsto (fun n => r ^ 3 * inner ℝ (A.boundary n)
      (normalMultiply i (B.boundary n))) atTop
      (𝓝 (r ^ 3 * inner ℝ (trace c hr q D hq) (normalMultiply i (trace c hr v G hv)))) :=
    ((trace_isTrace c hr q D hq A).inner
      ((normalMultiply i).continuous.tendsto _ |>.comp (trace_isTrace c hr v G hv B))).const_mul _
  exact tendsto_nhds_unique hleft (hright.congr' (Eventually.of_forall fun n => (he n).symm))

end
end YangMillsUniqueness.Geometry.WeakBallGreen
