import YangMillsUniqueness.Spatial.CompactH1Gluing
import YangMillsUniqueness.Spatial.OneFormWeakComponents
import YangMillsUniqueness.Spatial.NonlinearChartRestriction

/-!
# Local H1 representatives yield H1 on an entire compact window

A finite subcover and an actual subordinate smooth partition are
constructed. Its supports are compact because the cover sets are balls.
The cutoff gluing theorem supplies both L2 integrability and the weak
identities. No agreement of arbitrarily chosen derivative representatives
on overlaps is assumed.
-/

namespace YangMillsUniqueness.Spatial.CompactH1Locality
noncomputable section
open MeasureTheory Geometry Set Filter Metric WeakCoulombAlignment HilbertCurvature
open scoped ContDiff Topology ENNReal BigOperators Manifold
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2500000
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {K U : Set Domain}

theorem exists_pair_of_local_balls (hK : IsCompact K) (hU : IsOpen U) (hUK : U ⊆ K)
    (q : Domain → MatrixFiber rank)
    (h : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧
      ∃ a : Lp (MatrixFiber rank) 2 (domainMeasure (ball x r)),
      ∃ d : Lp (CoefficientFiber rank) 2 (domainMeasure (ball x r)),
        a =ᵐ[domainMeasure (ball x r)] q ∧ WeakGradient (ball x r) a d) :
    ∃ A : Lp (MatrixFiber rank) 2 (domainMeasure U),
      ∃ D : Lp (CoefficientFiber rank) 2 (domainMeasure U),
        A =ᵐ[domainMeasure U] q ∧ WeakGradient U A D := by
  classical
  choose r hr a d ha hd using fun x : K => h x.val x.property
  let W := fun x : K => ball x.val (r x)
  have hcover : K ⊆ ⋃ x : K, W x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover W (fun _ => isOpen_ball) hcover
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Domain) hK.isClosed
    (fun k : F => W k.val) (fun _ => isOpen_ball)
    (show K ⊆ ⋃ k : F, W k.val from fun x hx => by
      obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp (hF hx)
      exact mem_iUnion.mpr ⟨⟨k, hk⟩, hxk⟩)
  have hc (k : F) : HasCompactSupport (ρ k) :=
    (isCompact_closedBall k.val.val (r k.val)).of_isClosed_subset (isClosed_tsupport _)
      ((hρ k).trans ball_subset_closedBall)
  letI (k : F) : IsFiniteMeasure (domainMeasure (W k.val)) := by
    dsimp [W]
    infer_instance
  exact CompactH1Gluing.exists_pair (fun k : F => W k.val) (fun _ => isOpen_ball) hU hUK
    ρ hρ hc q (fun k => a k.val) (fun k => d k.val) (fun k => hd k.val) (fun k => ha k.val)

theorem exists_oneForm_of_local_balls (hK : IsCompact K) (hU : IsOpen U) (hUK : U ⊆ K)
    [IsFiniteMeasure (domainMeasure U)] (q : Domain → CoefficientFiber rank)
    (h : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ ∃ z : OneFormH1Space.Space (rank := rank) (ball x r),
      OneFormH1Space.value (ball x r) z =ᵐ[domainMeasure (ball x r)] q) :
    ∃ z : OneFormH1Space.Space (rank := rank) U,
      OneFormH1Space.value U z =ᵐ[domainMeasure U] q := by
  classical
  have hp (i : Fin 4) := exists_pair_of_local_balls hK hU hUK (fun x => q x i) (by
    intro x hx
    obtain ⟨r, hr, z, hz⟩ := h x hx
    refine ⟨r, hr, WeakSobolevClosed.coefficientProjection (ball x r) i (OneFormH1Space.value (ball x r) z),
      OneFormH1Space.row (ball x r) i (OneFormH1Space.derivative (ball x r) z), ?_, OneFormH1Space.weakGradient _ z i⟩
    filter_upwards [WeakSobolevClosed.coefficientProjection_ae (ball x r) i (OneFormH1Space.value (ball x r) z), hz]
      with y hp hq
    exact hp.trans (congrArg (fun v : CoefficientFiber rank => v i) hq))
  choose A D hA hD using hp
  let a := HilbertArrayLp.assemble (domainMeasure U) 2 A
  let d := HilbertArrayLp.assemble (domainMeasure U) 2 D
  have hw (i : Fin 4) : WeakGradient U (WeakSobolevClosed.coefficientProjection U i a) (OneFormH1Space.row U i d) := by
    have h1 : WeakSobolevClosed.coefficientProjection U i a = A i := HilbertArrayLp.project_assemble _ _ A i
    have h2 : OneFormH1Space.row U i d = D i := HilbertArrayLp.project_assemble _ _ D i
    rw [h1, h2]
    exact hD i
  refine ⟨OneFormH1Space.ofWeakGradient U a d hw, ?_⟩
  rw [OneFormH1Space.value_ofWeakGradient]
  filter_upwards [HilbertArrayLp.assemble_ae (domainMeasure U) 2 A, ae_all_iff.mpr hA] with x hx hall
  exact hx.trans (PiLp.ext hall)

end
end YangMillsUniqueness.Spatial.CompactH1Locality
