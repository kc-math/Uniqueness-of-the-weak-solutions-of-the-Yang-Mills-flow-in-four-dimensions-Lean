import YangMillsUniqueness.Geometry.CocycleWeakCurvatureLimit
import YangMillsUniqueness.Analysis.HilbertWeakCompactness

/-! The actual limsup energy bound used in Struwe's initial trace argument
implies strong curvature convergence. Bounded weak refinements and their
identification are constructed, not assumed. -/
namespace YangMillsUniqueness.Geometry.CocycleCurvatureEnergyUpperLimit
noncomputable section
open Bundle Manifold MeasureTheory Spatial Set Filter Metric
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

private theorem strong_of_weak_upper {H κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {l : Filter κ} {u : κ→H} {v : H}
    (hu : ∀ ε : ℝ,0<ε→∀ᶠ n in l,‖u n‖^2≤‖v‖^2+ε)
    (hw : ∀ Z : H,Tendsto (fun n=>inner ℝ (u n) Z) l (𝓝 (inner ℝ v Z))) :
    Tendsto u l (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hi : Tendsto (fun n=>inner ℝ (u n) v) l (𝓝 (‖v‖^2)) := by
    simpa only [real_inner_self_eq_norm_sq] using hw v
  have he := (Metric.tendsto_nhds.mp hi) (ε^2/4) (by positivity)
  filter_upwards [hu (ε^2/2) (by positivity),he] with n hn hi
  rw [Real.dist_eq,abs_lt] at hi
  rw [dist_eq_norm]
  have hp := norm_sub_sq_real (u n) v
  have hd : ‖u n-v‖^2<ε^2 := by nlinarith
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hd

private theorem strong_of_forced_weak_upper {H κ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {l : Filter κ} [NeBot l]
    {u : κ→H} {v : H} (hu : ∀ ε : ℝ,0<ε→∀ᶠ n in l,‖u n‖^2≤‖v‖^2+ε)
    (hforce : ∀ (g : Filter κ) [NeBot g],g≤l→∀ w : H,
      (∀ Z : H,Tendsto (fun n=>inner ℝ (u n) Z) g (𝓝 (inner ℝ w Z)))→w=v) :
    Tendsto u l (𝓝 v) := by
  have hb : ∀ᶠ n in l,‖u n‖≤‖v‖+1 := by
    filter_upwards [hu 1 (by norm_num)] with n hn
    nlinarith [norm_nonneg (u n),norm_nonneg v]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra he
  have hfreq : ∃ᶠ n in l,ε≤dist (u n) v := by
    simpa only [Filter.Frequently,not_le] using he
  let bad : Filter κ := l⊓𝓟 {n | ε≤dist (u n) v}
  haveI : bad.NeBot := frequently_iff_neBot.mp hfreq
  obtain ⟨F,_hF,g,hg,hgb,hweak⟩ := HilbertWeakCompactness.exists_weak_limit_refinement
    (hb.filter_mono (show bad≤l from inf_le_left))
  letI : g.NeBot := hg
  have hgl : g≤l := hgb.trans (show bad≤l from inf_le_left)
  have hsame : F=v := hforce g hgl F hweak
  rw [hsame] at hweak
  have hstrong := strong_of_weak_upper (fun ε hε=>(hu ε hε).filter_mono hgl) hweak
  have hbad : ∀ᶠ n in g,ε≤dist (u n) v :=
    le_principal_iff.mp (hgb.trans (show bad≤𝓟 {n | ε≤dist (u n) v} from inf_le_right))
  obtain ⟨n,hn⟩ := (hbad.and ((Metric.tendsto_nhds.mp hstrong) ε hε)).exists
  exact (not_lt_of_ge hn.1) hn.2

variable {rank : ℕ} {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M=>TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M=>TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

/-- Actual strong coefficient convergence and the genuine limsup
curvature-energy upper bound force strong intrinsic curvature convergence.
No weak-limit or norm-limit premise is supplied. -/
theorem curvature_tendsto {κ : Type*} {l : Filter κ} [NeBot l]
    (A : κ→Connection G c) (A₀ : Connection G c)
    (ha : Tendsto (fun n=>(setting G c).coefficient (A n)) l (𝓝 ((setting G c).coefficient A₀)))
    (hu : ∀ ε : ℝ,0<ε→∀ᶠ n in l,
      ‖(setting G c).curvature (A n)‖^2≤‖(setting G c).curvature A₀‖^2+ε) :
    Tendsto (fun n=>(setting G c).curvature (A n)) l (𝓝 ((setting G c).curvature A₀)) := by
  apply strong_of_forced_weak_upper hu
  intro g _ hgl F hweak
  exact CocycleWeakCurvatureLimit.curvature_forced G c A A₀ (ha.mono_left hgl) hweak

/-- A genuine eventual energy bound by the initial energy suffices. -/
theorem curvature_tendsto_of_energy_le {κ : Type*} {l : Filter κ} [NeBot l]
    (A : κ→Connection G c) (A₀ : Connection G c)
    (ha : Tendsto (fun n=>(setting G c).coefficient (A n)) l (𝓝 ((setting G c).coefficient A₀)))
    (hu : ∀ᶠ n in l,‖(setting G c).curvature (A n)‖^2≤‖(setting G c).curvature A₀‖^2) :
    Tendsto (fun n=>(setting G c).curvature (A n)) l (𝓝 ((setting G c).curvature A₀)) :=
  curvature_tendsto G c A A₀ ha (fun _ε hε=>hu.mono fun _ hn=>hn.trans (le_add_of_nonneg_right hε.le))

end
end YangMillsUniqueness.Geometry.CocycleCurvatureEnergyUpperLimit
