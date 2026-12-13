import YangMillsUniqueness.Geometry.CompactReferenceDerivative
import YangMillsUniqueness.Geometry.GeometricPhysicalBallPath
import YangMillsUniqueness.Geometry.GeometricBallSmoothEquation
import YangMillsUniqueness.Geometry.ChartMetricEuclideanCover
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! An auxiliary geometric net for D1. This net is separate from the
output-dependent energy-cutoff family. Its point multiplicity constant
depends only on dimension and the fixed canonical parent family. -/
namespace YangMillsUniqueness.Spatial.EuclideanCompactNet
noncomputable section
open MeasureTheory Geometry Set Metric Filter
open WeakCoulombAlignment
open scoped Topology ENNReal BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true

def colors : ℕ := Besicovitch.multiplicity Domain
def bound : ℕ := colors*625

structure Data (K : Set Domain) (r : ℝ) where
  centers : Finset (Fin colors × Domain)
  within : ∀ a∈centers,a.2∈K
  covers : K⊆⋃ a∈centers,ball a.2 (r/2)
  separated : ∀ a∈centers,∀ b∈centers,a.1=b.1 → a≠b → r≤dist a.2 b.2

theorem nonempty_data {K : Set Domain} (hK : IsCompact K) {r : ℝ} (hr : 0<r) : Nonempty (Data K r) := by
  classical
  let Q : Besicovitch.BallPackage K Domain :=
    ⟨Subtype.val,fun _ => r/2,fun _ => by positivity,r/2,fun _ => le_rfl⟩
  obtain ⟨S,hS,hcover⟩ := Besicovitch.exist_disjoint_covering_families
    (Besicovitch.one_lt_goodτ Domain) (Besicovitch.isEmpty_satelliteConfig_multiplicity Domain) Q
  let A := Σ i : Fin colors,{x : K // x∈S i}
  let center : A → Domain := fun a => a.2.val.val
  have hc : K⊆⋃ a : A,ball (center a) (r/2) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover (mem_range_self (⟨x,hx⟩ : K)))
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hi
    exact mem_iUnion.mpr ⟨⟨i,⟨y,hy⟩⟩,hxy⟩
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover (fun a : A => ball (center a) (r/2))
    (fun _ => isOpen_ball) hc
  let f : A → Fin colors × Domain := fun a => (a.1,center a)
  refine ⟨⟨F.image f,?_,?_,?_⟩⟩
  · intro a ha
    obtain ⟨v,_hv,rfl⟩ := Finset.mem_image.mp ha
    exact v.2.val.property
  · intro x hx
    obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp (hF hx)
    exact mem_iUnion₂.mpr ⟨f a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,hxa⟩
  · intro a ha b hb hab hne
    obtain ⟨v,_hv,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w,_hw,rfl⟩ := Finset.mem_image.mp hb
    change v.1=w.1 at hab
    have hvw : v.2.val≠w.2.val := by
      intro he
      exact hne (Prod.ext hab (congrArg Subtype.val he))
    have hwS : w.2.val∈S v.1 := by rw [hab];exact w.2.property
    have hd := (hS v.1) v.2.property hwS hvw
    have hh := (disjoint_closedBall_closedBall_iff (show 0≤r/2 by positivity)
      (show 0≤r/2 by positivity)).mp hd
    change r≤dist v.2.val.val w.2.val.val
    change r/2+r/2<dist v.2.val.val w.2.val.val at hh
    linarith

def choose {K : Set Domain} (hK : IsCompact K) {r : ℝ} (hr : 0<r) : Data K r :=
  Classical.choice (nonempty_data hK hr)

private theorem normalized_injective {r : ℝ} (hr : 0<r) (x : Domain) :
    Function.Injective (fun y : Domain => r⁻¹ • (y-x)) := by
  intro y z he
  have hh := congrArg (fun v : Domain => r • v) he
  simp only [smul_smul,mul_inv_cancel₀ hr.ne',one_smul] at hh
  have hcancel := congrArg (fun v : Domain => v+x) hh
  simpa only [sub_add_cancel] using hcancel

theorem packing_card {r : ℝ} (hr : 0<r) (x : Domain) (s : Finset Domain)
    (hs : ∀ y∈s,‖y-x‖≤2*r)
    (hsep : ∀ y∈s,∀ z∈s,y≠z → r≤‖y-z‖) : s.card≤625 := by
  classical
  let f : Domain → Domain := fun y => r⁻¹ • (y-x)
  have hf := normalized_injective hr x
  have hnorm : ∀ y∈s.image f,‖y‖≤2 := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    change ‖r⁻¹ • (z-x)‖≤2
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr]
    calc
      _ ≤ r⁻¹*(2*r) := mul_le_mul_of_nonneg_left (hs z hz) (inv_nonneg.mpr hr.le)
      _ = 2 := by field_simp
  have hsepn : ∀ y∈s.image f,∀ z∈s.image f,y≠z → 1≤‖y-z‖ := by
    intro y hy z hz hne
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    have hvw : v≠w := fun he => hne (congrArg f he)
    change 1≤‖r⁻¹ • (v-x)-r⁻¹ • (w-x)‖
    rw [←smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr]
    calc
      1 = r⁻¹*r := (inv_mul_cancel₀ hr.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsep v hv w hw hvw) (inv_nonneg.mpr hr.le)
  have hb := Besicovitch.card_le_of_separated (s.image f) hnorm hsepn
  rw [Finset.card_image_of_injective s hf] at hb
  simpa using hb

theorem point_multiplicity {K : Set Domain} {r : ℝ} (hr : 0<r) (D : Data K r) (x : Domain) :
    (D.centers.filter (fun a : Fin colors × Domain => x∈ball a.2 r)).card≤bound := by
  classical
  let T := D.centers.filter (fun a : Fin colors × Domain => x∈ball a.2 r)
  have hc (i : Fin colors) : (T.filter (fun a => a.1=i)).card≤625 := by
    let S := T.filter (fun a => a.1=i)
    have hi : Set.InjOn (Prod.snd : Fin colors × Domain → Domain) S := by
      intro a ha b hb he
      exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) he
    have hnorm : ∀ y∈S.image Prod.snd,‖y-x‖≤2*r := by
      intro y hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
      have hax := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      change dist x a.2<r at hax
      rw [dist_comm,dist_eq_norm] at hax
      have hh : ‖a.2-x‖<r := hax
      linarith
    have hsep : ∀ y∈S.image Prod.snd,∀ z∈S.image Prod.snd,y≠z → r≤‖y-z‖ := by
      intro y hy z hz hne
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
      have haD := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
      have hbD := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
      have heq := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
      simpa only [dist_eq_norm] using D.separated a haD b hbD heq
        (fun he => hne (congrArg Prod.snd he))
    have hb := packing_card hr x (S.image Prod.snd) hnorm hsep
    rwa [Finset.card_image_iff.mpr hi] at hb
  have he : T.card=∑ i : Fin colors,(T.filter (fun a => a.1=i)).card :=
    Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  change T.card≤bound
  rw [he]
  exact (Finset.sum_le_sum (fun i _ => hc i)).trans_eq (by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rfl)

end
end YangMillsUniqueness.Spatial.EuclideanCompactNet

namespace YangMillsUniqueness.Geometry.UniformParentCurvatureNet
noncomputable section
open Bundle Manifold MeasureTheory Set Metric Filter Spatial
open WeakCoulombAlignment ManifoldTangentMetric CocycleWeakFlowSetting
open scoped Bundle ContDiff Topology ENNReal BigOperators Classical
set_option maxSynthPendingDepth 2
set_option autoImplicit false
set_option warningAsError true
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
variable {rank : ℕ} {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace Domain M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M]
  {ι : Type*} (G : ClosedMatrixGroup rank) (c : SmoothPrincipalCocycle.Data (M := M) (ι := ι) G)

local notation "ρ" => CompactReferenceDerivative.partition (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)

def core (i : Index G c) : Set Domain := chartAt Domain (CompactBundleCover.centers i) '' tsupport (ρ i)

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem core_compact (i : Index G c) : IsCompact (core G c i) :=
  (isClosed_tsupport (ρ i)).isCompact.image_of_continuousOn
    ((chartAt Domain (CompactBundleCover.centers i)).continuousOn.mono
      ((CompactReferenceDerivative.partition_regions (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i).trans
        (CompactBundleCover.patches i).region_source))

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem core_subset (i : Index G c) : core G c i⊆(CompactBundleCover.patches i).U := by
  rintro _ ⟨x,hx,rfl⟩
  exact ((CompactBundleCover.patches i).mem_region_iff.mp
    (CompactReferenceDerivative.partition_regions (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i hx)).2

omit [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) Domain (fun x : M => TangentSpace I x)]
  [SecondCountableTopology M] [Nonempty M] in
theorem core_covers (x : M) : ∃ i : Index G c,
    x∈(chartAt Domain (CompactBundleCover.centers i)).source ∧
      chartAt Domain (CompactBundleCover.centers i) x∈core G c i := by
  obtain ⟨i,hi⟩ := (ρ).exists_pos_of_mem (mem_univ x)
  have hx : x∈tsupport (ρ i) := subset_tsupport (ρ i) (ne_of_gt hi)
  have hs := ((CompactBundleCover.patches i).mem_region_iff.mp
    (CompactReferenceDerivative.partition_regions (rank := rank) (E := CocycleCanonicalFrames.Ambient G c) i hx)).1
  exact ⟨i,hs,⟨x,hx,rfl⟩⟩

def multiplicityBound : ℕ := Fintype.card (Index G c)*EuclideanCompactNet.bound

variable {T : ℝ} {z : Initial G c} (u v : Model.StruweTemporalSolution (setting G c) z T) (ε : ℝ)

structure RadiusData (i : Index G c) where
  radius : ℝ
  positive : 0<radius
  inside : ∀ x∈core G c i,ball x radius⊆(CompactBundleCover.patches i).U
  small_left : ∀ x (hx : x∈core G c i),∀ t : Icc (0 : ℝ) T,
    ‖GeometricPhysicalBallPath.curvaturePath G c i (inside x hx) u t‖<ε
  small_right : ∀ x (hx : x∈core G c i),∀ t : Icc (0 : ℝ) T,
    ‖GeometricPhysicalBallPath.curvaturePath G c i (inside x hx) v t‖<ε

variable (hε : 0<ε)

include hε in
theorem nonempty_radius (i : Index G c) : Nonempty (RadiusData G c u v ε i) := by
  letI : NullSingletonClass (volume : Measure Domain) := inferInstance
  letI : NullSingletonClass (domainMeasure (CompactBundleCover.patches i).U) := by
    change NullSingletonClass ((volume : Measure Domain).restrict (CompactBundleCover.patches i).U)
    infer_instance
  letI : IsLocallyFiniteMeasure (domainMeasure (CompactBundleCover.patches i).U) :=
    Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self
  letI : (domainMeasure (CompactBundleCover.patches i).U).Regular := inferInstance
  letI : (domainMeasure (CompactBundleCover.patches i).U).OuterRegular := inferInstance
  let F := fun t : ℝ => CocycleIntrinsicTwoFormL2Space.localValue G c i ((setting G c).curvature (u.connection t))
  let H := fun t : ℝ => CocycleIntrinsicTwoFormL2Space.localValue G c i ((setting G c).curvature (v.connection t))
  have hF : ContinuousOn F (Icc 0 T) :=
    (CocycleIntrinsicTwoFormL2Space.localValue G c i).continuous.comp_continuousOn u.curvature_continuous
  have hH : ContinuousOn H (Icc 0 T) :=
    (CocycleIntrinsicTwoFormL2Space.localValue G c i).continuous.comp_continuousOn v.curvature_continuous
  have hQ := (isCompact_Icc.image_of_continuousOn hF).union (isCompact_Icc.image_of_continuousOn hH)
  obtain ⟨R,hR,hsmall⟩ := UniformLocalCurvature.compact_uniform_small_balls hQ (core_compact G c i) hε
  obtain ⟨δ,hδ,hinside⟩ := (core_compact G c i).exists_thickening_subset_open
    (CompactBundleCover.patches i).open_patch (core_subset G c i)
  let r := min R δ/2
  have hr : 0<r := by dsimp only [r];positivity
  have hrR : r≤R := by dsimp only [r];linarith [min_le_left R δ]
  have hrδ : r≤δ := by dsimp only [r];linarith [min_le_right R δ]
  have hin : ∀ x∈core G c i,ball x r⊆(CompactBundleCover.patches i).U := fun x hx =>
    (ball_subset_ball hrδ).trans ((ball_subset_thickening hx δ).trans hinside)
  have hb (x : Domain) (hx : x∈core G c i) (t : Icc (0 : ℝ) T) :
      ‖OpenBallRestriction.map (hin x hx) 2 (F t)‖<ε ∧
        ‖OpenBallRestriction.map (hin x hx) 2 (H t)‖<ε := by
    have hleft := hsmall x hx (F t) (Or.inl ⟨t,t.property,rfl⟩)
    have hright := hsmall x hx (H t) (Or.inr ⟨t,t.property,rfl⟩)
    have hμ := Measure.restrict_mono_set (domainMeasure (CompactBundleCover.patches i).U)
      (ball_subset_ball hrR : ball x r⊆ball x R)
    have hl := (eLpNorm_mono_measure (F t) hμ).trans_lt hleft
    have hh := (eLpNorm_mono_measure (H t) hμ).trans_lt hright
    have hrestrict : (domainMeasure (CompactBundleCover.patches i).U).restrict (ball x r)=domainMeasure (ball x r) := by
      exact Measure.restrict_restrict_of_subset (hin x hx)
    rw [hrestrict] at hl hh
    constructor
    · apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
      simpa only [ofReal_norm,OpenBallRestriction.enorm_map] using hl
    · apply (ENNReal.ofReal_lt_ofReal_iff hε).mp
      simpa only [ofReal_norm,OpenBallRestriction.enorm_map] using hh
  exact ⟨⟨r,hr,hin,fun x hx t => (hb x hx t).1,fun x hx t => (hb x hx t).2⟩⟩

structure ParentData (i : Index G c) where
  scale : RadiusData G c u v ε i
  net : EuclideanCompactNet.Data (core G c i) scale.radius

def parent (i : Index G c) : ParentData G c u v ε i :=
  let d := Classical.choice (nonempty_radius G c u v ε hε i)
  ⟨d,EuclideanCompactNet.choose (core_compact G c i) d.positive⟩

abbrev Family := Σ i : Index G c,(parent G c u v ε hε i).net.centers

def center (a : Family G c u v ε hε) : Domain := a.2.val.2

def radius (a : Family G c u v ε hε) : ℝ := (parent G c u v ε hε a.1).scale.radius

theorem positive (a : Family G c u v ε hε) : 0<radius G c u v ε hε a :=
  (parent G c u v ε hε a.1).scale.positive

theorem inside (a : Family G c u v ε hε) :
    ball (center G c u v ε hε a) (radius G c u v ε hε a)⊆(CompactBundleCover.patches a.1).U :=
  (parent G c u v ε hε a.1).scale.inside _
    ((parent G c u v ε hε a.1).net.within a.2.val a.2.property)

def domain (a : Family G c u v ε hε) : Set M :=
  (GeometricBallSmoothEquation.patch G c a.1 (inside G c u v ε hε a)).region

theorem small_left (a : Family G c u v ε hε) (t : Icc (0 : ℝ) T) :
    ‖GeometricPhysicalBallPath.curvaturePath G c a.1 (inside G c u v ε hε a) u t‖<ε :=
  (parent G c u v ε hε a.1).scale.small_left _
    ((parent G c u v ε hε a.1).net.within a.2.val a.2.property) t

theorem small_right (a : Family G c u v ε hε) (t : Icc (0 : ℝ) T) :
    ‖GeometricPhysicalBallPath.curvaturePath G c a.1 (inside G c u v ε hε a) v t‖<ε :=
  (parent G c u v ε hε a.1).scale.small_right _
    ((parent G c u v ε hε a.1).net.within a.2.val a.2.property) t

theorem covers (x : M) : ∃ a : Family G c u v ε hε,x∈domain G c u v ε hε a := by
  obtain ⟨i,hsource,hcore⟩ := core_covers G c x
  obtain ⟨a,ha,hball⟩ := mem_iUnion₂.mp ((parent G c u v ε hε i).net.covers hcore)
  have hr := (parent G c u v ε hε i).scale.positive
  have hb : chartAt Domain (CompactBundleCover.centers i) x∈ball a.2 (parent G c u v ε hε i).scale.radius :=
    (ball_subset_ball (show (parent G c u v ε hε i).scale.radius/2≤
      (parent G c u v ε hε i).scale.radius by linarith)) hball
  exact ⟨⟨i,⟨a,ha⟩⟩,(GeometricBallSmoothEquation.patch G c i
    (inside G c u v ε hε ⟨i,⟨a,ha⟩⟩)).mem_region_iff.mpr ⟨hsource,hb⟩⟩

theorem point_multiplicity (x : M) :
    Fintype.card {a : Family G c u v ε hε // x∈domain G c u v ε hε a}≤multiplicityBound G c := by
  classical
  let e : {a : Family G c u v ε hε // x∈domain G c u v ε hε a} ≃
      Σ i : Index G c,{a : (parent G c u v ε hε i).net.centers // x∈domain G c u v ε hε ⟨i,a⟩} := {
    toFun := fun a => ⟨a.val.1,⟨a.val.2,a.property⟩⟩
    invFun := fun a => ⟨⟨a.1,a.2.val⟩,a.2.property⟩
    left_inv := by rintro ⟨⟨i,a⟩,ha⟩;rfl
    right_inv := by rintro ⟨i,⟨a,ha⟩⟩;rfl }
  have hb (i : Index G c) :
      Fintype.card {a : (parent G c u v ε hε i).net.centers // x∈domain G c u v ε hε ⟨i,a⟩}≤
        EuclideanCompactNet.bound := by
    let P := parent G c u v ε hε i
    let S := P.net.centers.filter (fun a : Fin EuclideanCompactNet.colors × Domain =>
      chartAt Domain (CompactBundleCover.centers i) x∈ball a.2 P.scale.radius)
    let f : {a : P.net.centers // x∈domain G c u v ε hε ⟨i,a⟩} → S := fun a => ⟨a.val.val,by
      have hx := (GeometricBallSmoothEquation.patch G c i (inside G c u v ε hε ⟨i,a.val⟩)).mem_region_iff.mp a.property
      exact Finset.mem_filter.mpr ⟨a.val.property,hx.2⟩⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun a : S => a.val) hab
    have hcard := Fintype.card_le_of_injective f hf
    have hpoint := EuclideanCompactNet.point_multiplicity P.scale.positive P.net
      (chartAt Domain (CompactBundleCover.centers i) x)
    exact hcard.trans (by simpa only [Fintype.card_coe] using hpoint)
  calc
    _ = Fintype.card (Σ i : Index G c,{a : (parent G c u v ε hε i).net.centers //
        x∈domain G c u v ε hε ⟨i,a⟩}) := Fintype.card_congr e
    _ = ∑ i : Index G c,Fintype.card {a : (parent G c u v ε hε i).net.centers //
        x∈domain G c u v ε hε ⟨i,a⟩} := Fintype.card_sigma
    _ ≤ ∑ _i : Index G c,EuclideanCompactNet.bound := Finset.sum_le_sum (fun i _ => hb i)
    _ = multiplicityBound G c := by simp [multiplicityBound]


theorem exists_common_lower_radius : ∃ r₀ : ℝ,0<r₀ ∧
    ∀ a : Family G c u v ε hε,r₀≤radius G c u v ε hε a := by
  obtain ⟨i,_hi⟩ := CompactBundleCover.covers (rank := rank) (E := CocycleCanonicalFrames.Ambient G c)
    (Classical.choice (inferInstance : Nonempty M))
  have hne : (Finset.univ : Finset (Index G c)).Nonempty := ⟨i,Finset.mem_univ i⟩
  let r₀ := Finset.univ.inf' hne (fun j : Index G c => (parent G c u v ε hε j).scale.radius)
  refine ⟨r₀,?_,?_⟩
  · exact (Finset.lt_inf'_iff hne).mpr (fun j _ => (parent G c u v ε hε j).scale.positive)
  · intro a
    exact Finset.inf'_le _ (Finset.mem_univ a.1)

end
end YangMillsUniqueness.Geometry.UniformParentCurvatureNet
