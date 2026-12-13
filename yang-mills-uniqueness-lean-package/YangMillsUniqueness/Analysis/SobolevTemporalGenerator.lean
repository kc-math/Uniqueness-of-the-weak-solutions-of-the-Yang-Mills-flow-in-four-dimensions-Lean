import YangMillsUniqueness.Analysis.DiscreteGeneratorIdentification
import YangMillsUniqueness.Analysis.TimeSobolevCritical
import YangMillsUniqueness.Spatial.SmallCoulombClosure

/-!
# Spatial Sobolev and critical regularity of the same temporal generator

Actual small normal Coulomb nodes construct discrete relative generators
with a bounded spatial graph energy. Their weak limit is identified with
the logarithmic action on the same retained time velocity. Weak graph
closure constructs a genuine spatial gradient, and the already proved
mean-zero identity constructs its measurable critical L4 representative.
Neither spatial derivative nor critical membership of the target is an
input. Static small-node existence and the temporal flow equation remain
separate obligations.
-/

namespace YangMillsUniqueness.SobolevTemporalGenerator

noncomputable section
open MeasureTheory Geometry Spatial Set Metric Filter
open WeakCoulombAlignment WeakSobolevClosed ClosedGroupLogarithmLp DiscreteRelativeGenerator
open scoped ENNReal Topology BigOperators
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1000000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {rank : ℕ} {c : Domain} {r : ℝ}

theorem exists_spatial_gradient_and_four (G : ClosedMatrixGroup rank) (hr : 0 < r)
    {T C ρ : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (time : ℕ → ℕ → ℝ) (P : ℕ → ℕ → Node G c r) (N : ℕ → ℕ)
    (htime : ∀ m, StrictMono (time m)) (hstart : ∀ m, time m 0 = 0) (hfinish : ∀ m, time m (N m) = T)
    (W : ℝ → Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r)))
    (hW : MemLp W 2 (volume.restrict (Icc 0 T)))
    (hinc : ∀ m j, j < N m → (P m (j+1)).physical-(P m j).physical = ∫ t in time m j..time m (j+1), W t)
    (hstability : ∀ m j, j < N m → ‖(P m (j+1)).gauge.val-(P m j).gauge.val‖ ≤
      C*‖(P m (j+1)).physical-(P m j).physical‖)
    (hbound : ∀ m j, j ≤ N m → ‖(P m j).connection.four‖ ≤ ρ)
    (hρ : 8*CoulombBallSobolev.criticalConstant*ρ ≤ 1)
    (mesh : ℕ → ℝ) (hmesh : ∀ m j, j < N m → time m (j+1)-time m j ≤ mesh m)
    (hmeshlim : Tendsto mesh atTop (𝓝 0))
    (f : C(Icc (0 : ℝ) T, Value (μ := domainMeasure (ball c r)) G))
    (S₀ : Value (μ := domainMeasure (ball c r)) G) (hinitial : ∀ m, (P m 0).gauge = S₀)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : TendstoUniformly (fun m (t : Icc (0 : ℝ) T) =>
      DiscreteInterpolation.path (time (φ m)) (fun j => (P (φ m) j).gauge.val) (N (φ m)) t)
      (fun t => (f t).val) atTop)
    (v s : Lp (Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) 2 (volume : Measure ℝ))
    {l : Filter ℕ} [NeBot l] (hle : l ≤ atTop)
    (hw : ∀ Z : Lp (Lp (MatrixFiber rank) 2 (domainMeasure (ball c r))) 2 (volume : Measure ℝ),
      Tendsto (fun m => inner ℝ
        (DiscreteVelocityLimit.velocityLp (time (φ m)) (fun j => (P (φ m) j).gauge.val) (N (φ m))) Z)
        l (𝓝 (inner ℝ v Z)))
    (hgen : ∀ᵐ t ∂volume.restrict (Ioo 0 T), s t =ᵐ[domainMeasure (ball c r)] fun x =>
      MatrixFiber.transpose ((f (projIcc 0 T hT.le t)).val x)*v t x)
    (hmean : ∀ᵐ t ∂volume.restrict (Ioo 0 T), (∫ x, s t x ∂domainMeasure (ball c r)) = 0) :
    ∃ D : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) 2 (volume.restrict (Ioo 0 T)),
      ∃ s₄ : Lp (Lp (MatrixFiber rank) 4 (domainMeasure (ball c r))) 2 (volume.restrict (Ioo 0 T)),
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), WeakGradient (ball c r) (s t) (D t)) ∧
      ‖D‖^2 ≤ (C^2+4)*(∫ t in 0..T, ‖W t‖^2) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), s₄ t =ᵐ[domainMeasure (ball c r)] s t) ∧
      ‖s₄‖ ≤ (17*(SmoothBallSobolev.smoothConstant : ℝ))*‖D‖ ∧
      ∃ k : Filter ℕ, k.NeBot ∧ k ≤ l ∧
        ∀ Z : Lp (Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) 2 (volume.restrict (Ioo 0 T)),
          Tendsto (fun m => inner ℝ
            (LpToLpRestrictCLM ℝ (Lp (CoefficientFiber rank) 2 (domainMeasure (ball c r))) ℝ volume 2 (Ioo 0 T)
              (TimeSobolevGraph.gradient (ball c r) volume (field G (time (φ m)) (P (φ m)) (N (φ m))))) Z)
            k (𝓝 (inner ℝ D Z)) := by
  let U := ball c r
  let E := ∫ t in 0..T, ‖W t‖^2
  let M := Real.sqrt ((C^2+4)*E)
  have hlocal (m j : ℕ) (hj : j < N m) : MemLp W 2 (volume.restrict (Icc (time m j) (time m (j+1)))) := by
    apply hW.mono_measure
    apply Measure.restrict_mono_set
    apply Icc_subset_Icc
    · rw [← hstart m]
      exact (htime m).monotone (Nat.zero_le j)
    · rw [← hfinish m]
      exact (htime m).monotone (Nat.succ_le_of_lt hj)
  have hsmall (m j : ℕ) (hj : j < N m) :
      (17*(SmoothBallSobolev.smoothConstant : ℝ))*
        (‖(P m j).connection.four‖+‖(P m (j+1)).connection.four‖) ≤ 1/2 := by
    have hh := SmallCoulombClosure.pairwise_small hρ (hbound m j hj.le) (hbound m (j+1) (Nat.succ_le_of_lt hj))
    unfold CoulombBallSobolev.criticalConstant at hh
    nlinarith
  have he (m : ℕ) : (∑ j ∈ Finset.range (N m), ‖(P m (j+1)).gauge.val-(P m j).gauge.val‖^2/
      (time m (j+1)-time m j)) ≤ C^2*E := by
    simpa only [hstart m, hfinish m] using DiscreteGroupLimit.discrete_energy_le_physical_energy
      hC (htime m) (hlocal m) (hinc m) (hstability m)
  let Z := fun m => field G (time (φ m)) (P (φ m)) (N (φ m))
  let q := fun m => TimeSobolevGraph.value U volume (Z m)
  let d := fun m => TimeSobolevGraph.gradient U volume (Z m)
  have hZ (m : ℕ) : ‖Z m‖ ≤ M := by
    apply Real.le_sqrt_of_sq_le
    simpa only [hstart (φ m), hfinish (φ m)] using energy_le_physical G hr (time (φ m)) (P (φ m)) (N (φ m))
      (htime (φ m)) hC (hstability (φ m)) (hsmall (φ m)) W (hlocal (φ m)) (hinc (φ m))
  let Q := fun m => DiscreteGeneratorIdentification.multiplier G (time (φ m)) (P (φ m)) (N (φ m))
  let Q₀ := DiscreteGeneratorIdentification.limitMultiplier G hT.le f S₀
  have hQ (m : ℕ) : StronglyMeasurable (Q m) :=
    DiscreteGeneratorIdentification.measurable_multiplier G (time (φ m)) (P (φ m)) (N (φ m))
  have hQ₀ : StronglyMeasurable Q₀ := DiscreteGeneratorIdentification.measurable_limitMultiplier G hT.le f S₀
  have hQl : ∀ᵐ t, Tendsto (fun m => Q m t) atTop (𝓝 (Q₀ t)) := Eventually.of_forall fun t =>
    DiscreteGeneratorIdentification.multiplier_tendsto G hT time P N htime hstart hfinish mesh hmesh hmeshlim
      he f S₀ hinitial hφ hlim t
  let g := ClosedGroupTimeAction.action volume G Q₀ hQ₀ v
  have hvb (m : ℕ) : ‖DiscreteVelocityLimit.velocityLp (time (φ m)) (fun j => (P (φ m) j).gauge.val) (N (φ m))‖ ≤
      Real.sqrt (C^2*E) := by
    apply Real.le_sqrt_of_sq_le
    rw [DiscreteVelocityLimit.velocityLp_norm_sq _ _ _ (htime (φ m))]
    exact he (φ m)
  have hq : ∀ W₀, Tendsto (fun m => inner ℝ (q m) W₀) l (𝓝 (inner ℝ g W₀)) := by
    intro W₀
    have hh := ClosedGroupTimeAction.weak_action volume G Q Q₀ hQ hQ₀ hQl hle (Eventually.of_forall hvb) hw W₀
    have hid (m : ℕ) : q m = ClosedGroupTimeAction.action volume G (Q m) (hQ m)
        (DiscreteVelocityLimit.velocityLp (time (φ m)) (fun j => (P (φ m) j).gauge.val) (N (φ m))) :=
      DiscreteGeneratorIdentification.value_eq_action G (time (φ m)) (P (φ m)) (N (φ m)) (htime (φ m))
    simpa only [← hid] using hh
  obtain ⟨D₀, hD₀, hb₀, k, hk, hkl, hDweak⟩ := TimeSobolevGraph.exists_gradient_of_weak_limit U volume q d g
    (Eventually.of_forall fun m => field_weakGradient G hr (time (φ m)) (P (φ m)) (N (φ m)))
    (Eventually.of_forall fun m => by
      change ‖TimeSobolevGraph.pair U volume (TimeSobolevGraph.value U volume (Z m))
        (TimeSobolevGraph.gradient U volume (Z m))‖ ≤ M
      rw [TimeSobolevGraph.pair_value_gradient]
      exact hZ m) hq
  let ν := volume.restrict (Ioo 0 T)
  let qlocal := LpToLpRestrictCLM ℝ (Lp (MatrixFiber rank) 2 (domainMeasure U)) ℝ volume 2 (Ioo 0 T) s
  let L := LpToLpRestrictCLM ℝ (Lp (CoefficientFiber rank) 2 (domainMeasure U)) ℝ volume 2 (Ioo 0 T)
  let D := L D₀
  have hg : ∀ᵐ t ∂ν, g t = s t := by
    filter_upwards [ae_restrict_of_ae (ClosedGroupTimeAction.action_ae volume G Q₀ hQ₀ v), hgen,
      ae_restrict_mem measurableSet_Ioo] with t ht hs htI
    rw [ht]
    apply Lp.ext
    have hQt : Q₀ t = f (projIcc 0 T hT.le t) := by
      simp only [Q₀, DiscreteGeneratorIdentification.limitMultiplier, ite_eq_left (show t ∈ Icc 0 T from ⟨htI.1.le, htI.2.le⟩)]
    rw [hQt]
    exact (logarithm_ae G (f (projIcc 0 T hT.le t)) (v t)).trans hs.symm
  have hqae : qlocal =ᵐ[ν] s := LpToLpRestrictCLM_coeFn ℝ (Ioo 0 T) s
  have hdae : D =ᵐ[ν] D₀ := LpToLpRestrictCLM_coeFn ℝ (Ioo 0 T) D₀
  have hD : ∀ᵐ t ∂ν, WeakGradient U (s t) (D t) := by
    filter_upwards [ae_restrict_of_ae hD₀, hg, hdae] with t ht hgs hd
    rw [hd, ← hgs]
    exact ht
  have hqlocal : ∀ᵐ t ∂ν, WeakGradient U (qlocal t) (D t) := by
    filter_upwards [hD, hqae] with t ht hqs
    rw [hqs]
    exact ht
  have hmlocal : ∀ᵐ t ∂ν, (∫ x, qlocal t x ∂domainMeasure U) = 0 := by
    filter_upwards [hmean, hqae] with t ht hqs
    rw [hqs]
    exact ht
  obtain ⟨s₄, hs₄, hfour⟩ := TimeSobolevCritical.exists_four ν c hr qlocal D hqlocal hmlocal
  refine ⟨D, s₄, hD, ?_, ?_, hfour, k, hk, hkl, ?_⟩
  · have hd : ‖D‖ ≤ M := (norm_Lp_toLp_restrict_le (Ioo 0 T) D₀).trans hb₀
    have hsq := (sq_le_sq₀ (norm_nonneg D) (Real.sqrt_nonneg ((C^2+4)*E))).mpr hd
    rwa [Real.sq_sqrt (mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg hT.le (fun _ _ => sq_nonneg _)))] at hsq
  · filter_upwards [hs₄, hqae] with t ht hqs
    rw [hqs] at ht
    exact ht
  · intro W₀
    exact WeakTimeDerivative.map_weak_limit L hDweak W₀

end
end YangMillsUniqueness.SobolevTemporalGenerator
