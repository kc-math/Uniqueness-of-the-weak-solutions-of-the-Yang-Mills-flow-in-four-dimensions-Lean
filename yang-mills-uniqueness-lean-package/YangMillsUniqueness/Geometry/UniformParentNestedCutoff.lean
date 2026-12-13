import YangMillsUniqueness.Geometry.UniformParentCubicRealization
import YangMillsUniqueness.Geometry.GeometricAuxiliaryIntrinsicScalarEnergy
import YangMillsUniqueness.Geometry.ChartScalarTestExtension

/-! Actual nested compact cutoffs on the SAME uniform-parent balls.
The literal phi-squared quartic weight is dominated using a genuine psi
plateau, never by identifying different powers. -/
namespace YangMillsUniqueness.Spatial.NestedBallCurvatureCutoff
noncomputable section
open Set Metric Geometry WeakCoulombAlignment
open scoped ContDiff Topology
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable (b : Domain) (r : ℝ) (hr : 0<r)

def phi : ContDiffBump b where
  rIn := r/2
  rOut := 9*r/16
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

def psi : ContDiffBump b where
  rIn := 5*r/8
  rOut := 11*r/16
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

def eta : ContDiffBump b where
  rIn := 3*r/4
  rOut := 13*r/16
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

theorem phi_support : tsupport (phi b r hr)⊆ball b (5*r/8) := by
  rw [(phi b r hr).tsupport_eq]
  exact closedBall_subset_ball (by change 9*r/16<5*r/8;linarith)
theorem psi_support : tsupport (psi b r hr)⊆ball b (3*r/4) := by
  rw [(psi b r hr).tsupport_eq]
  exact closedBall_subset_ball (by change 11*r/16<3*r/4;linarith)
theorem eta_support : tsupport (eta b r hr)⊆ball b (7*r/8) := by
  rw [(eta b r hr).tsupport_eq]
  exact closedBall_subset_ball (by change 13*r/16<7*r/8;linarith)

theorem phi_support_ball : tsupport (phi b r hr)⊆ball b r :=
  (phi_support b r hr).trans (ball_subset_ball (by linarith))
theorem psi_support_ball : tsupport (psi b r hr)⊆ball b r :=
  (psi_support b r hr).trans (ball_subset_ball (by linarith))
theorem eta_support_ball : tsupport (eta b r hr)⊆ball b r :=
  (eta_support b r hr).trans (ball_subset_ball (by linarith))

theorem phi_one {x : Domain} (hx : x∈closedBall b (r/2)) : phi b r hr x=1 :=
  (phi b r hr).one_of_mem_closedBall hx

theorem psi_one_on_phi {x : Domain} (hx : x∈tsupport (phi b r hr)) : psi b r hr x=1 := by
  apply (psi b r hr).one_of_mem_closedBall
  rw [(phi b r hr).tsupport_eq] at hx
  exact closedBall_subset_closedBall (by change 9*r/16≤5*r/8;linarith) hx

theorem eta_one_on_psi {x : Domain} (hx : x∈tsupport (psi b r hr)) : eta b r hr x=1 := by
  apply (eta b r hr).one_of_mem_closedBall
  rw [(psi b r hr).tsupport_eq] at hx
  exact closedBall_subset_closedBall (by change 11*r/16≤3*r/4;linarith) hx

theorem phi_sq_le_psi_four (x : Domain) : phi b r hr x^2≤psi b r hr x^4 := by
  by_cases hx : x∈tsupport (phi b r hr)
  · rw [psi_one_on_phi b r hr hx,one_pow]
    have h0 : 0≤phi b r hr x := (phi b r hr).nonneg
    have h1 : phi b r hr x≤1 := (phi b r hr).le_one
    nlinarith
  · rw [image_eq_zero_of_notMem_tsupport hx,zero_pow (by norm_num : 2≠0)]
    positivity

theorem weighted_phi_sq_le_psi_four {E : Type*} [NormedAddCommGroup E]
    (F : Domain → E) (x : Domain) :
    phi b r hr x^2*‖F x‖^4≤psi b r hr x^4*‖F x‖^4 :=
  mul_le_mul_of_nonneg_right (phi_sq_le_psi_four b r hr x) (pow_nonneg (norm_nonneg _) _)

end
end YangMillsUniqueness.Spatial.NestedBallCurvatureCutoff

namespace YangMillsUniqueness.Geometry.UniformParentNestedCutoff
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Metric Filter
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)
  (δ : ℝ) (hδ : 0<δ) {T : ℝ} {z : Initial G c}
  (u v : Model.StruweTemporalSolution (setting G c) z T)
local notation "Family" => UniformParentCubicRealization.Family G c δ hδ u v
local notation "center" => UniformParentCubicRealization.center G c δ hδ u v
local notation "radius" => UniformParentCubicRealization.radius G c δ hδ u v
local notation "positive" => UniformParentCubicRealization.positive G c δ hδ u v
local notation "inside" => UniformParentCubicRealization.inside G c δ hδ u v
local notation "domain" => UniformParentCubicRealization.domain G c δ hδ u v

def phi (a : Family) : ContDiffBump (center a) := NestedBallCurvatureCutoff.phi (center a) (radius a) (positive a)
def psi (a : Family) : ContDiffBump (center a) := NestedBallCurvatureCutoff.psi (center a) (radius a) (positive a)
def eta (a : Family) : ContDiffBump (center a) := NestedBallCurvatureCutoff.eta (center a) (radius a) (positive a)

def cutoff (a : Family) (k : Fin 3) : ContDiffBump (center a) :=
  if k=0 then phi G c δ hδ u v a else if k=1 then psi G c δ hδ u v a else eta G c δ hδ u v a

theorem support_ball (a : Family) (k : Fin 3) : tsupport (cutoff G c δ hδ u v a k)⊆ball (center a) (radius a) := by
  unfold cutoff
  split_ifs
  · exact NestedBallCurvatureCutoff.phi_support_ball _ _ _
  · exact NestedBallCurvatureCutoff.psi_support_ball _ _ _
  · exact NestedBallCurvatureCutoff.eta_support_ball _ _ _

theorem psi_one_on_phi (a : Family) {x : Domain} (hx : x∈tsupport (phi G c δ hδ u v a)) :
    psi G c δ hδ u v a x=1 := NestedBallCurvatureCutoff.psi_one_on_phi _ _ _ hx

theorem eta_one_on_psi (a : Family) {x : Domain} (hx : x∈tsupport (psi G c δ hδ u v a)) :
    eta G c δ hδ u v a x=1 := NestedBallCurvatureCutoff.eta_one_on_psi _ _ _ hx

def value (a : Family) (k : Fin 3) : M → ℝ :=
  ChartScalarTestExtension.pullback (CompactBundleCover.centers a.1) (cutoff G c δ hδ u v a k)

theorem support_target (a : Family) (k : Fin 3) : tsupport (cutoff G c δ hδ u v a k)⊆
    (chartAt Domain (CompactBundleCover.centers a.1)).target :=
  (support_ball G c δ hδ u v a k).trans ((inside a).trans (CompactBundleCover.patches a.1).patch_target)

theorem value_smooth (a : Family) (k : Fin 3) :
    ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (value G c δ hδ u v a k) :=
  ChartScalarTestExtension.smooth _ _ (cutoff G c δ hδ u v a k).contDiff
    (cutoff G c δ hδ u v a k).hasCompactSupport (support_target G c δ hδ u v a k)

theorem value_compact (a : Family) (k : Fin 3) : HasCompactSupport (value G c δ hδ u v a k) :=
  ChartScalarTestExtension.compact_support _ _ (cutoff G c δ hδ u v a k).hasCompactSupport
    (support_target G c δ hδ u v a k)

theorem value_range (a : Family) (k : Fin 3) (x : M) : value G c δ hδ u v a k x∈Icc (0 : ℝ) 1 := by
  classical
  by_cases hx : x∈(chartAt Domain (CompactBundleCover.centers a.1)).source
  · rw [value,ChartScalarTestExtension.pullback_of_mem _ _ hx]
    exact ⟨(cutoff G c δ hδ u v a k).nonneg,(cutoff G c δ hδ u v a k).le_one⟩
  · simp only [value,ChartScalarTestExtension.pullback,indicator_of_notMem hx]
    exact ⟨le_rfl,by norm_num⟩

theorem value_support (a : Family) (k : Fin 3) : tsupport (value G c δ hδ u v a k)⊆domain a := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := ChartScalarTestExtension.tsupport_subset (CompactBundleCover.centers a.1) _
    (cutoff G c δ hδ u v a k).hasCompactSupport (support_target G c δ hδ u v a k) hx
  change (chartAt Domain (CompactBundleCover.centers a.1)).symm y∈
    (GeometricBallSmoothEquation.patch G c a.1 (inside a)).region
  exact ⟨y,support_ball G c δ hδ u v a k hy,rfl⟩

/-- The actual stronger r/2 net cover is used, not an assumed plateau cover. -/
theorem phi_covers (x : M) : ∃ a : Family,value G c δ hδ u v a 0 x=1 := by
  let ε := UniformParentCubicRealization.epsilon rank δ
  let hε := UniformParentCubicRealization.epsilon_pos rank hδ
  obtain ⟨i,hsource,hcore⟩ := UniformParentCurvatureNet.core_covers G c x
  obtain ⟨a,ha,hball⟩ := mem_iUnion₂.mp ((UniformParentCurvatureNet.parent G c u v ε hε i).net.covers hcore)
  let a' : Family := ⟨i,⟨a,ha⟩⟩
  refine ⟨a',?_⟩
  rw [value,ChartScalarTestExtension.pullback_of_mem _ _ hsource]
  change NestedBallCurvatureCutoff.phi (center a') (radius a') (positive a')
    (chartAt Domain (CompactBundleCover.centers i) x)=1
  exact NestedBallCurvatureCutoff.phi_one (center a') (radius a') (positive a')
    (mem_closedBall.mpr (le_of_lt hball))

theorem value_phi_sq_le_psi_four (a : Family) (x : M) :
    value G c δ hδ u v a 0 x^2≤value G c δ hδ u v a 1 x^4 := by
  by_cases hx : x∈(chartAt Domain (CompactBundleCover.centers a.1)).source
  · change ChartScalarTestExtension.pullback (CompactBundleCover.centers a.1) (cutoff G c δ hδ u v a 0) x^2≤
      ChartScalarTestExtension.pullback (CompactBundleCover.centers a.1) (cutoff G c δ hδ u v a 1) x^4
    rw [ChartScalarTestExtension.pullback_of_mem _ _ hx,ChartScalarTestExtension.pullback_of_mem _ _ hx]
    change NestedBallCurvatureCutoff.phi (center a) (radius a) (positive a)
      (chartAt Domain (CompactBundleCover.centers a.1) x)^2≤
      NestedBallCurvatureCutoff.psi (center a) (radius a) (positive a)
        (chartAt Domain (CompactBundleCover.centers a.1) x)^4
    exact NestedBallCurvatureCutoff.phi_sq_le_psi_four _ _ _ _
  · simp only [value,ChartScalarTestExtension.pullback,indicator_of_notMem hx,zero_pow (by norm_num : 2≠0),zero_pow (by norm_num : 4≠0),le_refl]

theorem support_multiplicity (k : Fin 3) (x : M) :
    Fintype.card {a : Family // x∈tsupport (value G c δ hδ u v a k)}≤UniformParentCurvatureNet.multiplicityBound G c := by
  let f : {a : Family // x∈tsupport (value G c δ hδ u v a k)} → {a : Family // x∈domain a} :=
    fun a => ⟨a.val,value_support G c δ hδ u v a.val k a.property⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun q : {a : Family // x∈domain a} => q.val) h
  exact (Fintype.card_le_of_injective f hf).trans
    (UniformParentCubicRealization.point_multiplicity G c δ hδ u v x)

theorem weighted_integrable (μ : Measure M) (f : M → ℝ) (hf : Integrable f μ) (a : Family) (k : Fin 3) :
    Integrable (fun x => value G c δ hδ u v a k x^2*f x) μ := by
  have hc := (value_smooth G c δ hδ u v a k).continuous
  exact hf.bdd_mul (c := 1) (hc.pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hr := value_range G c δ hδ u v a k x
    nlinarith [hr.1,hr.2])

/-- Genuine uniform-net plateaus give a lower cover bound with literal squared weights. -/
theorem integral_le_phi_sum (μ : Measure M) (f : M → ℝ) (hf : Integrable f μ) (hpos : ∀ x,0≤f x) :
    (∫ x,f x ∂μ)≤∑ a : Family,∫ x,value G c δ hδ u v a 0 x^2*f x ∂μ := by
  have hi := integrable_finsetSum Finset.univ (fun a _ => weighted_integrable G c δ hδ u v μ f hf a 0)
  have hp (x : M) : f x≤∑ a : Family,value G c δ hδ u v a 0 x^2*f x := by
    obtain ⟨a,ha⟩ := phi_covers G c δ hδ u v x
    have hs := Finset.single_le_sum (s := Finset.univ)
      (f := fun a : Family => value G c δ hδ u v a 0 x^2*f x)
      (fun a _ => mul_nonneg (sq_nonneg _) (hpos x)) (Finset.mem_univ a)
    simpa only [ha,one_pow,one_mul] using hs
  have h := integral_mono hf hi hp
  rw [integral_finsetSum Finset.univ (fun a _ => weighted_integrable G c δ hδ u v μ f hf a 0)] at h
  exact h

/-- The SAME radius-r domain multiplicity bounds every supported squared cutoff sum. -/
theorem weighted_sum_le_multiplicity (μ : Measure M) (f : M → ℝ) (hf : Integrable f μ)
    (hpos : ∀ x,0≤f x) (k : Fin 3) :
    (∑ a : Family,∫ x,value G c δ hδ u v a k x^2*f x ∂μ)≤
      (UniformParentCurvatureNet.multiplicityBound G c : ℝ)*(∫ x,f x ∂μ) := by
  have hm (a : Family) : MeasurableSet (domain a) :=
    (GeometricBallSmoothEquation.patch G c a.1 (inside a)).region_open.measurableSet
  have ha (a : Family) : (∫ x,value G c δ hδ u v a k x^2*f x ∂μ)≤∫ x in domain a,f x ∂μ := by
    rw [←integral_indicator (hm a)]
    apply integral_mono (weighted_integrable G c δ hδ u v μ f hf a k) (hf.integrableOn.integrable_indicator (hm a))
    intro x
    by_cases hx : x∈domain a
    · rw [indicator_of_mem hx]
      have hr := value_range G c δ hδ u v a k x
      have hsq : value G c δ hδ u v a k x^2≤1 := by nlinarith [hr.1,hr.2]
      exact (mul_le_mul_of_nonneg_right hsq (hpos x)).trans_eq (one_mul _)
    · rw [indicator_of_notMem hx]
      change value G c δ hδ u v a k x^2*f x≤0
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (value_support G c δ hδ u v a k h)),zero_pow (by norm_num : 2≠0),zero_mul]
  exact (Finset.sum_le_sum (fun a _ => ha a)).trans
    (GeometricAuxiliaryIntrinsicScalarEnergy.Multiplicity.upper μ domain hm f hf (fun _ => hf.integrableOn) hpos
      (UniformParentCurvatureNet.multiplicityBound G c) (UniformParentCubicRealization.point_multiplicity G c δ hδ u v))

variable (hT : 0<T) (orbitU : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c u i)
  (orbitV : ∀ i,GeometricFiniteTemporalCutoffCover.SmoothOrbit G c v i)

/-- Actual intrinsic Y, not a new energy or a norm-comparison premise. -/
theorem first_energy_bounds (k : Bool) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    GeometricAuxiliaryIntrinsicScalarEnergy.firstEnergy G c δ hδ u v hT orbitU orbitV k t ht≤
      ∑ a : Family,∫ x,value G c δ hδ u v a 0 x^2*
        GeometricAuxiliaryIntrinsicScalarEnergy.firstDensity G c δ hδ u v hT orbitU orbitV k t ht x ∂RiemannianVolume.volume ∧
    ∀ j : Fin 3,(∑ a : Family,∫ x,value G c δ hδ u v a j x^2*
      GeometricAuxiliaryIntrinsicScalarEnergy.firstDensity G c δ hδ u v hT orbitU orbitV k t ht x ∂RiemannianVolume.volume)≤
        (UniformParentCurvatureNet.multiplicityBound G c : ℝ)*
          GeometricAuxiliaryIntrinsicScalarEnergy.firstEnergy G c δ hδ u v hT orbitU orbitV k t ht := by
  let f := GeometricAuxiliaryIntrinsicScalarEnergy.firstDensity G c δ hδ u v hT orbitU orbitV k t ht
  have hf := GeometricAuxiliaryIntrinsicScalarEnergy.first_integrable G c δ hδ u v hT orbitU orbitV k t ht
  have hp (x : M) : 0≤f x := (GeometricAuxiliaryIntrinsicScalarEnergy.density_nonneg G c δ hδ u v hT orbitU orbitV k t ht x).1
  exact ⟨integral_le_phi_sum G c δ hδ u v RiemannianVolume.volume f hf hp,
    fun j => weighted_sum_le_multiplicity G c δ hδ u v RiemannianVolume.volume f hf hp j⟩

/-- Actual intrinsic Z has the SAME uniform weighted cover bounds. -/
theorem second_energy_bounds (k : Bool) (t : Icc (0 : ℝ) T) (ht : 0<(t : ℝ)) :
    GeometricAuxiliaryIntrinsicScalarEnergy.secondEnergy G c δ hδ u v hT orbitU orbitV k t ht≤
      ∑ a : Family,∫ x,value G c δ hδ u v a 0 x^2*
        GeometricAuxiliaryIntrinsicScalarEnergy.secondDensity G c δ hδ u v hT orbitU orbitV k t ht x ∂RiemannianVolume.volume ∧
    ∀ j : Fin 3,(∑ a : Family,∫ x,value G c δ hδ u v a j x^2*
      GeometricAuxiliaryIntrinsicScalarEnergy.secondDensity G c δ hδ u v hT orbitU orbitV k t ht x ∂RiemannianVolume.volume)≤
        (UniformParentCurvatureNet.multiplicityBound G c : ℝ)*
          GeometricAuxiliaryIntrinsicScalarEnergy.secondEnergy G c δ hδ u v hT orbitU orbitV k t ht := by
  let f := GeometricAuxiliaryIntrinsicScalarEnergy.secondDensity G c δ hδ u v hT orbitU orbitV k t ht
  have hf := GeometricAuxiliaryIntrinsicScalarEnergy.second_integrable G c δ hδ u v hT orbitU orbitV k t ht
  have hp (x : M) : 0≤f x := (GeometricAuxiliaryIntrinsicScalarEnergy.density_nonneg G c δ hδ u v hT orbitU orbitV k t ht x).2
  exact ⟨integral_le_phi_sum G c δ hδ u v RiemannianVolume.volume f hf hp,
    fun j => weighted_sum_le_multiplicity G c δ hδ u v RiemannianVolume.volume f hf hp j⟩

end
end YangMillsUniqueness.Geometry.UniformParentNestedCutoff
